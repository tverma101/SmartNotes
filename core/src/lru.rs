//! A small O(1) least-recently-used order for keyed caches.
//!
//! The cache keeps its own value map; this only tracks which key was used
//! least recently so an insertion or a lookup never scans the other keys.

use std::borrow::Borrow;
use std::collections::HashMap;
use std::hash::Hash;

/// Keyed recency order: `touch` moves a key to the newest end and
/// `pop_oldest` removes the least recently used key, both in O(1).
pub(crate) struct Lru<K> {
    indices: HashMap<K, usize>,
    slots: Vec<Slot<K>>,
    free: Vec<usize>,
    oldest: Option<usize>,
    newest: Option<usize>,
}

struct Slot<K> {
    key: K,
    prev: Option<usize>,
    next: Option<usize>,
}

impl<K> Lru<K> {
    pub fn new() -> Self {
        Self {
            indices: HashMap::new(),
            slots: Vec::new(),
            free: Vec::new(),
            oldest: None,
            newest: None,
        }
    }

    pub fn clear(&mut self) {
        self.indices.clear();
        self.slots.clear();
        self.free.clear();
        self.oldest = None;
        self.newest = None;
    }

    #[cfg(test)]
    pub fn is_empty(&self) -> bool {
        self.indices.is_empty()
    }
}

impl<K> Default for Lru<K> {
    fn default() -> Self {
        Self::new()
    }
}

impl<K: Eq + Hash + Clone> Lru<K> {
    /// Moves `key` to the newest end, adding it first if it is not there.
    pub fn touch<Q>(&mut self, key: &Q)
    where
        Q: ?Sized + Eq + Hash + ToOwned<Owned = K>,
        K: Borrow<Q>,
    {
        if let Some(&at) = self.indices.get(key) {
            self.move_newest(at);
        } else {
            let owned = key.to_owned();
            let at = self.place(owned.clone());
            self.indices.insert(owned, at);
            self.attach_newest(at);
        }
    }

    /// Removes `key` from the order. Returns whether it was there.
    pub fn remove<Q>(&mut self, key: &Q) -> bool
    where
        Q: ?Sized + Eq + Hash,
        K: Borrow<Q>,
    {
        let Some(at) = self.indices.remove(key) else {
            return false;
        };
        self.detach(at);
        self.free.push(at);
        true
    }

    /// Removes and returns the least recently used key.
    pub fn pop_oldest(&mut self) -> Option<K> {
        let at = self.oldest?;
        let key = self.slots[at].key.clone();
        self.detach(at);
        self.indices.remove(&key);
        self.free.push(at);
        Some(key)
    }

    /// Keeps only keys for which `keep` returns true.
    pub fn retain(&mut self, mut keep: impl FnMut(&K) -> bool) {
        let mut next = self.oldest;
        while let Some(at) = next {
            next = self.slots[at].next;
            if !keep(&self.slots[at].key) {
                let key = self.slots[at].key.clone();
                self.indices.remove(&key);
                self.detach(at);
                self.free.push(at);
            }
        }
    }

    fn place(&mut self, key: K) -> usize {
        if let Some(at) = self.free.pop() {
            self.slots[at] = Slot { key, prev: None, next: None };
            at
        } else {
            self.slots.push(Slot { key, prev: None, next: None });
            self.slots.len() - 1
        }
    }

    fn move_newest(&mut self, at: usize) {
        if self.newest == Some(at) {
            return;
        }
        self.detach(at);
        self.attach_newest(at);
    }

    fn attach_newest(&mut self, at: usize) {
        self.slots[at].prev = self.newest;
        self.slots[at].next = None;
        if let Some(last) = self.newest {
            self.slots[last].next = Some(at);
        } else {
            self.oldest = Some(at);
        }
        self.newest = Some(at);
    }

    fn detach(&mut self, at: usize) {
        let (prev, next) = (self.slots[at].prev, self.slots[at].next);
        if let Some(prev) = prev {
            self.slots[prev].next = next;
        } else {
            self.oldest = next;
        }
        if let Some(next) = next {
            self.slots[next].prev = prev;
        } else {
            self.newest = prev;
        }
        self.slots[at].prev = None;
        self.slots[at].next = None;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn touches_and_evicts_in_least_recently_used_order() {
        let mut lru = Lru::new();
        for key in [1u64, 2, 3] {
            lru.touch(&key);
        }
        lru.touch(&1u64);
        assert_eq!(lru.pop_oldest(), Some(2));
        assert_eq!(lru.pop_oldest(), Some(3));
        assert_eq!(lru.pop_oldest(), Some(1));
        assert!(lru.is_empty());
        assert_eq!(lru.pop_oldest(), None);
    }

    #[test]
    fn borrowed_string_keys_touch_without_changing_the_order() {
        let mut lru: Lru<String> = Lru::new();
        lru.touch("a");
        lru.touch("b");
        lru.touch("a");
        assert_eq!(lru.pop_oldest().as_deref(), Some("b"));
        assert_eq!(lru.pop_oldest().as_deref(), Some("a"));
    }

    #[test]
    fn remove_retain_and_slot_reuse_stay_consistent() {
        let mut lru: Lru<String> = Lru::new();
        for key in ["note-1", "note-2", "keep"] {
            lru.touch(&key.to_string());
        }
        assert!(lru.remove("note-1"));
        assert!(!lru.remove("note-1"));
        lru.touch(&"note-2".to_string());
        lru.retain(|key| !key.starts_with("note"));
        assert_eq!(lru.pop_oldest().as_deref(), Some("keep"));
        assert!(lru.is_empty());
        lru.touch(&"again".to_string());
        assert_eq!(lru.pop_oldest().as_deref(), Some("again"));
    }
}
