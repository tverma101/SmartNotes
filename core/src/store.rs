//! Notes on disk: one file each, replaced whole so a crash can't leave half a note.
use crate::app::Kit;
use crate::model::{Id, Note};
use crate::settings::Prefs;
use crate::theme::Rgba;
use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::{fs, io};

const VERSION: u8 = 6;
const SHELF: &str = "library.json";

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
#[serde(default)]
pub struct Folder {
    pub id: Id,
    pub name: String,
    pub color: Rgba,
    /// The folder it's inside.
    pub parent: Option<Id>,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Serialize, Deserialize)]
pub enum Sort {
    #[default]
    Edited,
    Made,
    Name,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Serialize, Deserialize)]
pub enum View {
    #[default]
    Grid,
    List,
    Blocks,
}

/// Everything the library remembers besides the notes.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
#[serde(default)]
pub struct Shelf {
    pub folders: Vec<Folder>,
    pub next: Id,
    pub view: View,
    pub sort: Sort,
    /// The other way round.
    pub flipped: bool,
    pub kit: Kit,
    pub prefs: Prefs,
    /// Typed paragraphs each note's writer chose to leave grey, by content key.
    pub ignored: HashMap<Id, Vec<u64>>,
}

pub fn asset(dir: &Path, id: Id) -> PathBuf {
    dir.join(format!("asset-{id}.png"))
}

/// Whether a file name is exactly one of the Android explainer's handoff
/// files: the legacy `explain-save.json`, a consented step's
/// `explain-{id}.json`, or its `explain-{id}-result.json` reply. Exact
/// patterns only, so the sweep can never name a note file.
pub fn is_explainer_handoff(name: &str) -> bool {
    if name == "explain-save.json" {
        return true;
    }
    let Some(rest) = name.strip_prefix("explain-") else { return false };
    let Some(digits) = rest
        .strip_suffix("-result.json")
        .or_else(|| rest.strip_suffix(".json"))
    else {
        return false;
    };
    !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit())
}

/// Removes leftover explainer handoff files from `dir` at startup. A call
/// killed mid-flight leaves its request (and maybe a reply) behind;
/// anything else in the folder is untouched.
pub fn sweep_explainer_handoffs(dir: &Path) {
    let Ok(entries) = fs::read_dir(dir) else { return };
    for entry in entries.flatten() {
        let name = entry.file_name();
        if let Some(name) = name.to_str() {
            if is_explainer_handoff(name) {
                let _ = fs::remove_file(entry.path());
            }
        }
    }
}

fn note_file(dir: &Path, id: Id) -> PathBuf {
    dir.join(format!("note-{id}.bin"))
}

fn write(path: &Path, bytes: &[u8]) -> io::Result<()> {
    let fresh = path.with_extension("new");
    fs::write(&fresh, bytes)?;
    fs::rename(fresh, path)
}

/// Moves a file that will not open out of the way. A second file with the
/// same name must not replace the first, so the names gain `-2`, `-3`, and
/// so on. The first choice keeps the original file name and bytes.
pub(crate) fn set_aside(path: &Path) -> io::Result<()> {
    let mut at = path.with_extension("unreadable");
    let stem = path.file_stem().map_or_else(|| "note".into(), |s| s.to_string_lossy());
    let mut n = 1;
    while at.exists() {
        n += 1;
        at = path.with_file_name(format!("{stem}-{n}.unreadable"));
    }
    fs::rename(path, &at)
}

fn read_note(path: &Path) -> Option<Note> {
    let bytes = fs::read(path).ok()?;
    let mut note = match bytes.split_first()? {
        (&VERSION, rest) => postcard::take_from_bytes::<Note>(rest).ok().map(|(mut n, trailer)| {
            n.corrections = crate::reading::parse_trailer(trailer);
            n
        }),
        // Version 5 notes had no long-division scaffolds.
        (5, rest) => postcard::from_bytes::<v5::Note>(rest).ok().map(Note::from),
        // Version 4 notes had no printed premises or page text layers.
        (4, rest) => postcard::from_bytes::<v4::Note>(rest).ok().map(Note::from),
        // Version 3 notes had no typeset choice on their questions.
        (3, rest) => postcard::from_bytes::<v3::Note>(rest).ok().map(Note::from),
        // Version 2 notes had no completion mark on their questions.
        (2, rest) => postcard::from_bytes::<v2::Note>(rest).ok().map(Note::from),
        (1, rest) => postcard::from_bytes::<old::Note>(rest).ok().map(Note::from),
        _ => None,
    }?;
    // A damaged, older or hand-made file can point ink at a question that
    // is not there. Keep the ink and leave it unassigned, as `place` does
    // for a stroke outside every frame, rather than losing the note.
    let count = note.questions.len();
    for item in note.items_mut() {
        if item.question.is_some_and(|q| q >= count) {
            item.question = None;
        }
    }
    Some(note)
}

fn read_shelf(dir: &Path) -> io::Result<Option<Shelf>> {
    let bytes = match fs::read(dir.join(SHELF)) {
        Ok(bytes) => bytes,
        Err(e) if e.kind() == io::ErrorKind::NotFound => {
            let bytes = match fs::read(dir.join("shelf.bin")) {
                Ok(bytes) => bytes,
                Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
                Err(e) => return Err(e),
            };
            let shelf = match bytes.split_first() {
                Some((1, rest)) => postcard::from_bytes::<old::Shelf>(rest).ok().map(Shelf::from),
                _ => None,
            };
            return Ok(shelf);
        }
        Err(e) => return Err(e),
    };
    let shelf = serde_json::from_slice(&bytes).ok();
    if shelf.is_none() {
        // As with notes, keep what can't be read. If it cannot be moved
        // aside, opening must fail rather than let a later save replace it.
        set_aside(&dir.join(SHELF))?;
    }
    Ok(shelf)
}

pub fn load(dir: &Path) -> io::Result<Option<(Shelf, Vec<Note>)>> {
    fs::create_dir_all(dir)?;
    let shelf = read_shelf(dir)?;
    let mut notes = Vec::new();
    for e in fs::read_dir(dir)?.flatten() {
        let path = e.path();
        let file_name = e.file_name();
        // A name that is not valid UTF-8 still gets the lossy test main
        // gave it, so an unreadable note is set aside below, never skipped.
        let name = match file_name.to_str() {
            Some(s) => std::borrow::Cow::Borrowed(s),
            None => file_name.to_string_lossy(),
        };
        if name.starts_with("note-") && name.ends_with(".bin") {
            match read_note(&path) {
                Some(n) => notes.push(n),
                // Keep what we can't read, out of the way.
                None => {
                    set_aside(&path)?;
                }
            }
        }
    }
    if shelf.is_none() && notes.is_empty() {
        return Ok(None);
    }
    notes.sort_by_key(|n| n.id);
    let mut shelf = shelf.unwrap_or_default();
    shelf.next = shelf.next.max(notes.last().map_or(0, |n| n.id) + 1);
    Ok(Some((shelf, notes)))
}

pub fn save_shelf(dir: &Path, s: &Shelf) -> io::Result<()> {
    write(&dir.join(SHELF), &serde_json::to_vec_pretty(s).map_err(io::Error::other)?)
}

/// A note as it is saved: live items only. Serializing through this view
/// writes the same bytes as cloning a tidied note would, without holding
/// two copies of a large notebook in memory at once.
struct Save<'a>(&'a Note);

/// Live items, in order, as a sequence.
struct Alive<'a>(&'a [crate::model::Item]);

impl Serialize for Alive<'_> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeSeq as _;
        let count = self.0.iter().filter(|i| i.alive).count();
        let mut seq = serializer.serialize_seq(Some(count))?;
        for item in self.0.iter().filter(|i| i.alive) {
            seq.serialize_element(item)?;
        }
        seq.end()
    }
}

impl Serialize for Save<'_> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeStruct as _;
        let n = self.0;
        let mut s = serializer.serialize_struct("Note", 17)?;
        s.serialize_field("id", &n.id)?;
        s.serialize_field("name", &n.name)?;
        s.serialize_field("color", &n.color)?;
        s.serialize_field("folder", &n.folder)?;
        s.serialize_field("starred", &n.starred)?;
        s.serialize_field("edited", &n.edited)?;
        s.serialize_field("made", &n.made)?;
        s.serialize_field("tags", &n.tags)?;
        s.serialize_field("locked", &n.locked)?;
        s.serialize_field("trashed", &n.trashed)?;
        s.serialize_field("template", &n.template)?;
        s.serialize_field("tint", &n.tint)?;
        s.serialize_field("demo", &n.demo)?;
        s.serialize_field("pages", &n.pages)?;
        s.serialize_field("items", &Alive(n.items()))?;
        s.serialize_field("questions", &n.questions)?;
        s.serialize_field("clips", &n.clips)?;
        s.end()
    }
}

/// The statements whose ink is still on this note, for saving. The
/// live note keeps the rest for undo and reading again.
fn live_corrections(n: &Note) -> Vec<crate::reading::Correction> {
    if n.corrections.is_empty() {
        return Vec::new();
    }
    let keys = crate::reading::live_keys(n);
    n.corrections.iter().filter(|c| keys.contains(&c.key)).cloned().collect()
}

pub fn save_note(dir: &Path, n: &Note) -> io::Result<()> {
    let mut bytes = postcard::to_extend(&Save(n), vec![VERSION]).map_err(io::Error::other)?;
    bytes.extend_from_slice(&crate::reading::trailer(&live_corrections(n)));
    write(&note_file(dir, n.id), &bytes)
}

fn pictures(n: &Note) -> Vec<Id> {
    use crate::model::Body;
    let on = n.items().iter().filter_map(|i| if let Body::Picture(id) = i.body { Some(id) } else { None });
    // Built-in pages have no file and keep their number.
    n.pages.iter().filter_map(|p| p.back).chain(on).filter(|&id| id < crate::demo::BUILT_IN).collect()
}

/// Deletes picture files in `dir` that no page or picture item of any
/// note in `notes` references. This runs only when the notes are opened:
/// undo history does not survive reopening, so at that point the saved
/// pages are the only references anything can still hold, and a file no
/// saved page names is a true orphan (a replaced sheet, a canvas from a
/// refused press). While a session runs, replaced pictures stay on
/// disk, because its undo and redo entries may still name them and
/// deleting one would lose the printed page that undo restores.
///
/// A note that would not open is set aside, and nothing can tell which
/// pictures it names. While any note sits set aside nothing is collected,
/// so it can still be recovered whole.
pub fn collect_orphans(dir: &Path, notes: &[Note]) {
    use crate::model::Body;
    let Ok(entries) = fs::read_dir(dir) else { return };
    let entries: Vec<_> = entries.flatten().collect();
    // A set-aside progress history names no pictures, so it never stops
    // the sweep.
    if entries.iter().any(|e| {
        let name = e.file_name();
        let name = name.to_string_lossy();
        name.ends_with(".unreadable") && !name.starts_with("progress")
    }) {
        return;
    }
    let kept: HashSet<Id> = notes
        .iter()
        .flat_map(|n| {
            n.pages.iter().filter_map(|p| p.back).chain(n.items().iter().filter_map(|i| if let Body::Picture(id) = i.body { Some(id) } else { None }))
        })
        .collect();
    for e in entries {
        let name = e.file_name().to_string_lossy().into_owned();
        let Some(id) = name.strip_prefix("asset-").and_then(|s| s.strip_suffix(".png")).and_then(|s| s.parse::<Id>().ok()) else { continue };
        if id < crate::demo::BUILT_IN && !kept.contains(&id) {
            let _ = fs::remove_file(e.path());
        }
    }
}

fn clip(dir: &Path, id: Id) -> PathBuf {
    dir.join(format!("clip-{id}.m4a"))
}

/// Deletes a note and its pictures and recordings, keeping any another note uses.
pub fn remove(dir: &Path, n: &Note, others: &[Note]) {
    let kept: HashSet<Id> = others.iter().flat_map(pictures).chain(others.iter().flat_map(|o| o.clips.iter().map(|c| c.id))).collect();
    let _ = fs::remove_file(note_file(dir, n.id));
    for id in pictures(n).into_iter().filter(|i| !kept.contains(i)) {
        let _ = fs::remove_file(asset(dir, id));
    }
    for c in n.clips.iter().filter(|c| !kept.contains(&c.id)) {
        let _ = fs::remove_file(clip(dir, c.id));
    }
}

/// Every picture the note names, in the order it first names one.
fn picture_order(n: &Note) -> Vec<Id> {
    let mut out: Vec<Id> = Vec::new();
    let mut add = |id: Id| {
        if !out.contains(&id) {
            out.push(id);
        }
    };
    for p in &n.pages {
        if let Some(id) = p.back {
            add(id);
        }
    }
    for i in n.live_items() {
        if let crate::model::Body::Picture(id) = i.body {
            add(id);
        }
    }
    for q in &n.questions {
        if let Some(p) = &q.premise {
            add(p.back);
        }
    }
    out
}

/// What makes two notes the same note: its name, its pages, its live items
/// and its recordings, with every picture and recording number replaced by
/// its place in the note's own lists. Two copies of one note compare equal
/// however their files were numbered, so a backup restored twice is seen as
/// the same note the second time.
#[derive(Serialize)]
struct Content<'a> {
    name: &'a str,
    pages: Vec<crate::model::Page>,
    items: Vec<crate::model::Item>,
    clips: Vec<u32>,
    /// The bytes of each picture, in `picture_order`, so two notes that
    /// differ only in which picture they show are not called the same note.
    pictures: Vec<u64>,
}

fn hash_file(path: &Path) -> u64 {
    use std::hash::{Hash, Hasher};
    let Ok(bytes) = fs::read(path) else { return 0 };
    let mut h = std::collections::hash_map::DefaultHasher::new();
    bytes.hash(&mut h);
    h.finish()
}

/// A key two equal contents must share: the name and the size of each
/// list. It rejects a non-match without reading the note's bytes, and the
/// full content still decides inside a bucket, so a collision cannot call
/// two different notes the same.
fn content_key(n: &Note) -> u64 {
    use std::hash::{Hash, Hasher};
    let mut h = std::collections::hash_map::DefaultHasher::new();
    (n.name.len(), n.pages.len(), n.items().len(), n.clips.len()).hash(&mut h);
    n.name.hash(&mut h);
    h.finish()
}

fn content(dir: &Path, n: &Note) -> Option<(u64, Vec<u8>)> {
    use crate::model::Body;
    let mut c = n.tidy();
    let pics = picture_order(&c);
    let clips: Vec<Id> = c.clips.iter().map(|k| k.id).collect();
    // Built-in pages have no file and keep their number, so two notes that
    // show different built-in sheets stay different notes.
    let pic = |id: Id| {
        if id >= crate::demo::BUILT_IN {
            id
        } else {
            pics.iter().position(|&p| p == id).unwrap_or(usize::MAX) as u64
        }
    };
    let clip = |id: Id| clips.iter().position(|&k| k == id).unwrap_or(usize::MAX) as u64;
    let pictures = pics.iter().map(|&id| hash_file(&asset(dir, id))).collect();
    for p in &mut c.pages {
        p.back = p.back.map(pic);
    }
    for i in c.items_mut() {
        if let Body::Picture(id) = &mut i.body {
            *id = pic(*id);
        }
        if let Some(h) = &mut i.heard {
            h.0 = clip(h.0);
        }
    }
    let clips = c.clips.iter().map(|k| k.seconds).collect();
    let key = content_key(&c);
    let items = std::mem::take(c.items_mut());
    let bytes = postcard::to_stdvec(&Content { name: &c.name, pages: c.pages, items, clips, pictures }).ok()?;
    Some((key, bytes))
}

/// Brings notes from a backup unpacked in `from` into `dir`, beside the ones
/// already there. Returns the ones that are new.
pub fn restore(dir: &Path, from: &Path, shelf: &mut Shelf, have: &[Note]) -> io::Result<Vec<Note>> {
    use crate::model::Body;
    let (theirs, notes) = load(from)?.ok_or_else(|| io::Error::other("not a backup"))?;
    // Compare content, not file numbers: a note restored once has new
    // picture and recording numbers, so a second restore of the same
    // backup must still see it as the note it already has. Each note here
    // is canonicalised once, not once per backup note.
    let have: Vec<Option<(u64, Vec<u8>)>> = have.iter().map(|n| content(dir, n)).collect();
    // A bucket per key, so a backup note is only compared with the notes
    // that could be it. Without this every backup note is compared with
    // every existing one, which is quadratic in the library size.
    let mut by_key: HashMap<u64, Vec<usize>> = HashMap::new();
    for (i, c) in have.iter().enumerate() {
        if let Some((key, _)) = c {
            by_key.entry(*key).or_default().push(i);
        }
    }
    let mut folders: Vec<(Id, Id)> = Vec::new();
    let mut made = Vec::new();
    for mut n in notes {
        let same = content(from, &n);
        let known = same.as_ref().is_some_and(|(key, bytes)| {
            by_key.get(key).is_some_and(|ids| ids.iter().any(|&i| have[i].as_ref().is_some_and(|(_, b)| b == bytes)))
        });
        if known {
            continue;
        }
        let fresh = |shelf: &mut Shelf| {
            shelf.next += 1;
            shelf.next
        };
        // Their numbers may mean something else here, so everything gets a new one.
        let mut swaps: Vec<(Id, Id)> = Vec::new();
        for old in pictures(&n) {
            if swaps.iter().all(|s| s.0 != old) {
                let id = fresh(shelf);
                // A missing picture isn't worth losing the note over.
                let _ = fs::copy(asset(from, old), asset(dir, id));
                swaps.push((old, id));
            }
        }
        let new = |old: Id| swaps.iter().find(|s| s.0 == old).map_or(old, |s| s.1);
        n.pages.iter_mut().for_each(|p| p.back = p.back.map(new));
        // A premise binds to its page picture's number, so it follows the
        // same renumbering (its fingerprint is recomputed to match).
        for q in &mut n.questions {
            if let Some(p) = q.premise.as_mut() {
                p.back = new(p.back);
                let (page, back, layer, region, text) =
                    (p.page, p.back, p.layer, p.region, p.text.clone());
                p.fingerprint = crate::model::premise_hash(page, back, layer, region, &text);
            }
        }
        for i in n.items_mut() {
            if let Body::Picture(id) = &mut i.body {
                *id = new(*id);
            }
        }
        for k in 0..n.clips.len() {
            let (old, id) = (n.clips[k].id, fresh(shelf));
            let _ = fs::copy(clip(from, old), clip(dir, id));
            n.clips[k].id = id;
            n.items_mut().iter_mut().filter_map(|i| i.heard.as_mut()).filter(|h| h.0 == old).for_each(|h| h.0 = id);
        }
        if let Some(f) = n.folder.and_then(|f| theirs.folders.iter().find(|o| o.id == f)) {
            let known = folders.iter().find(|k| k.0 == f.id).map(|k| k.1);
            let id = known.or_else(|| shelf.folders.iter().find(|o| o.name == f.name).map(|o| o.id)).unwrap_or_else(|| {
                let id = fresh(shelf);
                shelf.folders.push(Folder { id, parent: None, ..f.clone() });
                id
            });
            folders.push((f.id, id));
            n.folder = Some(id);
        }
        n.id = fresh(shelf);
        n.unsaved = true;
        made.push(n);
    }
    // The progress history travels with a backup, merged rather than
    // copied over: restoring must not lose lines counted since the
    // backup was made, nor count the same line twice.
    if from.join(crate::progress::FILE).exists() {
        let _ = crate::progress::merge(dir, from);
    }
    Ok(made)
}

/// How much room the notes take up, in bytes.
pub fn room(dir: &Path) -> u64 {
    fs::read_dir(dir).map_or(0, |d| d.flatten().filter_map(|e| e.metadata().ok()).map(|m| m.len()).sum())
}

/// How a note was kept in version 5, before questions could carry a
/// long-division scaffold.
mod v5 {
    use crate::draw::Rect;
    use crate::model::{self, Clip, Id, Script, Template};
    use crate::theme::Rgba;
    use serde::{Deserialize, Serialize};

    #[derive(Serialize, Deserialize)]
    pub struct Question {
        pub frame: Rect,
        pub alive: bool,
        pub script: Option<Script>,
        pub completed: bool,
        pub formatted: bool,
        pub premise: Option<model::Premise>,
    }

    #[derive(Serialize, Deserialize)]
    pub struct Note {
        pub id: Id,
        pub name: String,
        pub color: Rgba,
        pub folder: Option<Id>,
        pub starred: bool,
        pub edited: u64,
        pub made: u64,
        pub tags: Vec<String>,
        pub locked: bool,
        pub trashed: Option<u64>,
        pub template: Template,
        pub tint: u8,
        pub demo: bool,
        pub pages: Vec<model::Page>,
        pub items: Vec<model::Item>,
        pub questions: Vec<Question>,
        pub clips: Vec<Clip>,
    }

    impl From<Note> for model::Note {
        fn from(n: Note) -> Self {
            let mut note = model::Note::blank(n.id, &n.name, n.color);
            note.folder = n.folder;
            note.starred = n.starred;
            note.edited = n.edited;
            note.made = n.made;
            note.tags = n.tags;
            note.locked = n.locked;
            note.trashed = n.trashed;
            note.template = n.template;
            note.tint = n.tint;
            note.demo = n.demo;
            note.pages = n.pages;
            *note.items_mut() = n.items;
            note.questions = n
                .questions
                .into_iter()
                .map(|q| model::Question {
                    frame: q.frame,
                    alive: q.alive,
                    script: q.script,
                    completed: q.completed,
                    formatted: q.formatted,
                    premise: q.premise,
                    division: None,
                })
                .collect();
            note.clips = n.clips;
            note
        }
    }
}

/// How a note was kept in version 4, before questions could carry a
/// printed premise and pages a proven text layer.
mod v4 {
    use crate::draw::Rect;
    use crate::model::{self, Clip, Id, Script, Template};
    use crate::theme::Rgba;
    use serde::{Deserialize, Serialize};

    #[derive(Serialize, Deserialize)]
    pub struct Question { pub frame: Rect, pub alive: bool, pub script: Option<Script>, pub completed: bool, pub formatted: bool }

    #[derive(Serialize, Deserialize)]
    pub struct Page { pub back: Option<Id>, pub starred: bool }

    #[derive(Serialize, Deserialize)]
    pub struct Note {
        pub id: Id,
        pub name: String,
        pub color: Rgba,
        pub folder: Option<Id>,
        pub starred: bool,
        pub edited: u64,
        pub made: u64,
        pub tags: Vec<String>,
        pub locked: bool,
        pub trashed: Option<u64>,
        pub template: Template,
        pub tint: u8,
        pub demo: bool,
        pub pages: Vec<Page>,
        pub items: Vec<model::Item>,
        pub questions: Vec<Question>,
        pub clips: Vec<Clip>,
    }

    impl From<Note> for model::Note {
        fn from(n: Note) -> Self {
            let mut note = model::Note::blank(n.id, &n.name, n.color);
            note.folder = n.folder;
            note.starred = n.starred;
            note.edited = n.edited;
            note.made = n.made;
            note.tags = n.tags;
            note.locked = n.locked;
            note.trashed = n.trashed;
            note.template = n.template;
            note.tint = n.tint;
            note.demo = n.demo;
            note.pages = n
                .pages
                .into_iter()
                .map(|p| model::Page { back: p.back, starred: p.starred, text: None })
                .collect();
            *note.items_mut() = n.items;
            note.questions = n
                .questions
                .into_iter()
                .map(|q| model::Question { frame: q.frame, alive: q.alive, script: q.script, completed: q.completed, formatted: q.formatted, premise: None, division: None })
                .collect();
            note.clips = n.clips;
            note
        }
    }
}

/// How a note was kept in version 3, before each question saved whether it
/// is shown typeset or as ink.
mod v3 {
    use crate::draw::Rect;
    use crate::model::{self, Clip, Id, Script, Template};
    use crate::theme::Rgba;
    use serde::Deserialize;

    #[derive(Deserialize)]
    struct Question { frame: Rect, alive: bool, script: Option<Script>, completed: bool }

    #[derive(Deserialize)]
    struct Page { back: Option<Id>, starred: bool }

    #[derive(Deserialize)]
    pub struct Note {
        id: Id,
        name: String,
        color: Rgba,
        folder: Option<Id>,
        starred: bool,
        edited: u64,
        made: u64,
        tags: Vec<String>,
        locked: bool,
        trashed: Option<u64>,
        template: Template,
        tint: u8,
        demo: bool,
        pages: Vec<Page>,
        items: Vec<model::Item>,
        questions: Vec<Question>,
        clips: Vec<Clip>,
    }

    impl From<Note> for model::Note {
        fn from(n: Note) -> Self {
            let mut note = model::Note::blank(n.id, &n.name, n.color);
            note.folder = n.folder;
            note.starred = n.starred;
            note.edited = n.edited;
            note.made = n.made;
            note.tags = n.tags;
            note.locked = n.locked;
            note.trashed = n.trashed;
            note.template = n.template;
            note.tint = n.tint;
            note.demo = n.demo;
            note.pages = n
                .pages
                .into_iter()
                .map(|p| model::Page { back: p.back, starred: p.starred, text: None })
                .collect();
            *note.items_mut() = n.items;
            note.questions = n
                .questions
                .into_iter()
                .map(|q| model::Question { frame: q.frame, alive: q.alive, script: q.script, completed: q.completed, formatted: false, premise: None, division: None })
                .collect();
            note.clips = n.clips;
            note
        }
    }
}

/// How a question was kept before version 3, when completion was added.
mod v2 {
    use crate::draw::Rect;
    use crate::model::{self, Clip, Id, Script, Template};
    use crate::theme::Rgba;
    use serde::Deserialize;

    #[derive(Deserialize)]
    struct Question { frame: Rect, alive: bool, script: Option<Script> }

    #[derive(Deserialize)]
    struct Page { back: Option<Id>, starred: bool }

    #[derive(Deserialize)]
    pub struct Note {
        id: Id,
        name: String,
        color: Rgba,
        folder: Option<Id>,
        starred: bool,
        edited: u64,
        made: u64,
        tags: Vec<String>,
        locked: bool,
        trashed: Option<u64>,
        template: Template,
        tint: u8,
        demo: bool,
        pages: Vec<Page>,
        items: Vec<model::Item>,
        questions: Vec<Question>,
        clips: Vec<Clip>,
    }

    impl From<Note> for model::Note {
        fn from(n: Note) -> Self {
            let mut note = model::Note::blank(n.id, &n.name, n.color);
            note.folder = n.folder;
            note.starred = n.starred;
            note.edited = n.edited;
            note.made = n.made;
            note.tags = n.tags;
            note.locked = n.locked;
            note.trashed = n.trashed;
            note.template = n.template;
            note.tint = n.tint;
            note.demo = n.demo;
            note.pages = n
                .pages
                .into_iter()
                .map(|p| model::Page { back: p.back, starred: p.starred, text: None })
                .collect();
            *note.items_mut() = n.items;
            note.questions = n
                .questions
                .into_iter()
                .map(|q| model::Question { frame: q.frame, alive: q.alive, script: q.script, completed: false, formatted: false, premise: None, division: None })
                .collect();
            note.clips = n.clips;
            note
        }
    }
}

/// How things were kept before version 2.
mod old {
    use crate::app;
    use crate::draw::Rect;
    use crate::model::{self, Clip, Id, Nib, Point, Reading, Template};
    use crate::shapes::Shape;
    use crate::store::View;
    use crate::theme::Rgba;
    use serde::Deserialize;

    #[derive(Deserialize)]
    enum Body {
        Ink { points: Vec<Point>, nib: Nib, color: Rgba },
        Words { text: String, size: f32, color: Rgba, bold: bool },
        Picture(Id),
    }
    #[derive(Deserialize)]
    struct Item {
        body: Body,
        bounds: Rect,
        alive: bool,
        question: Option<usize>,
        reading: Option<Reading>,
    }
    #[derive(Deserialize)]
    struct Script { lines: Vec<usize>, hint: String, ignored: bool }
    #[derive(Deserialize)]
    struct Question { frame: Rect, alive: bool, script: Option<Script> }
    #[derive(Deserialize)]
    struct Page { back: Option<Id> }
    #[derive(Deserialize)]
    pub struct Note {
        id: Id,
        name: String,
        color: Rgba,
        folder: Option<Id>,
        starred: bool,
        edited: u64,
        trashed: Option<u64>,
        template: Template,
        tint: u8,
        demo: bool,
        pages: Vec<Page>,
        items: Vec<Item>,
        questions: Vec<Question>,
        clips: Vec<Clip>,
    }

    impl From<Note> for model::Note {
        fn from(n: Note) -> Self {
            let item = |i: Item| model::Item {
                body: match i.body {
                    Body::Ink { points, nib, color } => model::Body::Ink { points, nib, color },
                    Body::Words { text, size, color, bold } => model::Body::Words { text, size, color, look: model::Look { bold, ..Default::default() }, ticks: 0 },
                    Body::Picture(id) => model::Body::Picture(id),
                },
                bounds: i.bounds,
                alive: i.alive,
                question: i.question,
                reading: i.reading,
                heard: None,
            };
            let script = |s: Script| model::Script { lines: s.lines, hint: s.hint, answer: String::new(), ignored: s.ignored };
            let mut note = model::Note::blank(n.id, &n.name, n.color);
            note.folder = n.folder;
            note.starred = n.starred;
            note.edited = n.edited;
            note.made = n.edited;
            note.trashed = n.trashed;
            note.template = n.template;
            note.tint = n.tint;
            note.demo = n.demo;
            note.pages = n
                .pages
                .into_iter()
                .map(|p| model::Page { back: p.back, starred: false, text: None })
                .collect();
            *note.items_mut() = n.items.into_iter().map(item).collect();
            note.questions = n
                .questions
                .into_iter()
                .map(|q| model::Question { frame: q.frame, alive: q.alive, script: q.script.map(script), completed: false, formatted: false, premise: None, division: None })
                .collect();
            note.clips = n.clips;
            note
        }
    }

    #[derive(Deserialize)]
    struct Folder {
        id: Id,
        name: String,
        color: Rgba,
    }
    #[derive(Deserialize)]
    struct Kit {
        nib: Nib,
        color: Rgba,
        sizes: [u8; 4],
        marker: Rgba,
        marker_size: u8,
        straight: bool,
        rub: bool,
        rub_size: u8,
        lasso_box: bool,
        shape: Shape,
        words: u8,
        bold: bool,
        finger: bool,
    }
    #[derive(Deserialize)]
    pub struct Shelf {
        folders: Vec<Folder>,
        next: Id,
        view: View,
        by_name: bool,
        kit: Kit,
    }

    impl From<Shelf> for super::Shelf {
        fn from(s: Shelf) -> Self {
            let k = s.kit;
            super::Shelf {
                folders: s.folders.into_iter().map(|f| super::Folder { id: f.id, name: f.name, color: f.color, parent: None }).collect(),
                next: s.next,
                view: s.view,
                sort: if s.by_name { super::Sort::Name } else { super::Sort::Edited },
                kit: app::Kit {
                    nib: k.nib,
                    color: k.color,
                    sizes: k.sizes,
                    marker: k.marker,
                    marker_size: k.marker_size,
                    straight: k.straight,
                    rub: k.rub,
                    rub_size: k.rub_size,
                    lasso_box: k.lasso_box,
                    shape: k.shape,
                    words: k.words,
                    look: model::Look { bold: k.bold, ..Default::default() },
                    finger: k.finger,
                    ..Default::default()
                },
                ..Default::default()
            }
        }
    }
}

#[derive(Clone)]
pub struct Bitmap {
    pub w: u32,
    pub h: u32,
    pub rgba: Vec<u8>,
}

impl Bitmap {
    /// Half the size, for drawing small.
    pub fn half(&self) -> Bitmap {
        let (w, h) = ((self.w / 2).max(1), (self.h / 2).max(1));
        let at = |x: u32, y: u32, c: u32| self.rgba[((y.min(self.h - 1) * self.w + x.min(self.w - 1)) * 4 + c) as usize] as u32;
        let mut rgba = Vec::with_capacity((w * h * 4) as usize);
        for y in 0..h {
            for x in 0..w {
                let (a, b) = (x * 2, y * 2);
                rgba.extend((0..4).map(|c| ((at(a, b, c) + at(a + 1, b, c) + at(a, b + 1, c) + at(a + 1, b + 1, c) + 2) / 4) as u8));
            }
        }
        Bitmap { w, h, rgba }
    }
}

pub fn picture(dir: &Path, id: Id) -> Option<Bitmap> {
    if id >= crate::demo::BUILT_IN {
        return crate::demo::built_in(id);
    }
    let mut d = png::Decoder::new(io::BufReader::new(fs::File::open(asset(dir, id)).ok()?));
    d.set_transformations(png::Transformations::normalize_to_color8() | png::Transformations::ALPHA);
    let mut r = d.read_info().ok()?;
    let mut raw = vec![0; r.output_buffer_size()?];
    let info = r.next_frame(&mut raw).ok()?;
    raw.truncate(info.buffer_size());
    let rgba = match info.color_type {
        png::ColorType::Rgba => raw,
        png::ColorType::Rgb => raw.chunks(3).flat_map(|p| [p[0], p[1], p[2], 255]).collect(),
        png::ColorType::GrayscaleAlpha => raw.chunks(2).flat_map(|p| [p[0], p[0], p[0], p[1]]).collect(),
        png::ColorType::Grayscale => raw.iter().flat_map(|&p| [p, p, p, 255]).collect(),
        png::ColorType::Indexed => return None,
    };
    Some(Bitmap { w: info.width, h: info.height, rgba })
}

/// Removes a staged picture that never became part of a note.
pub fn discard_picture(dir: &Path, id: Id) {
    let _ = fs::remove_file(asset(dir, id));
}

/// Keeps a picture as asset `id`.
pub fn save_picture(dir: &Path, id: Id, b: &Bitmap) -> io::Result<()> {
    save_packed(dir, id, b, png::Compression::Balanced)
}

/// `save_picture` for a page rearranged while the writer waits: quicker to
/// pack and a little bigger, with exactly the same pixels.
pub(crate) fn save_picture_now(dir: &Path, id: Id, b: &Bitmap) -> io::Result<()> {
    save_packed(dir, id, b, png::Compression::Fast)
}

fn save_packed(dir: &Path, id: Id, b: &Bitmap, pack: png::Compression) -> io::Result<()> {
    let mut bytes = Vec::new();
    let mut e = png::Encoder::new(&mut bytes, b.w, b.h);
    e.set_color(png::ColorType::Rgba);
    e.set_compression(pack);
    e.write_header().and_then(|mut w| w.write_image_data(&b.rgba)).map_err(io::Error::other)?;
    write(&asset(dir, id), &bytes)
}

/// A photo of a page laid on a white page, as big as it fits without stretching.
pub fn on_page(b: &Bitmap) -> Bitmap {
    let (pw, ph) = crate::print::PAGE_PX;
    let k = (pw as f32 / b.w as f32).min(ph as f32 / b.h as f32);
    let (w, h) = ((b.w as f32 * k) as u32, (b.h as f32 * k) as u32);
    let (ox, oy) = ((pw - w) / 2, (ph - h) / 2);
    let mut rgba = vec![255u8; (pw * ph * 4) as usize];
    for y in 0..h {
        let sy = ((y as f32 / k) as u32).min(b.h - 1);
        for x in 0..w {
            let sx = ((x as f32 / k) as u32).min(b.w - 1);
            let (s, d) = (((sy * b.w + sx) * 4) as usize, (((y + oy) * pw + x + ox) * 4) as usize);
            let a = b.rgba[s + 3] as u32;
            for c in 0..3 {
                rgba[d + c] = (b.rgba[s + c] as u32 * a / 255 + 255 - a) as u8;
            }
        }
    }
    Bitmap { w: pw, h: ph, rgba }
}

pub fn picture_size(dir: &Path, id: Id) -> Option<(u32, u32)> {
    if id >= crate::demo::BUILT_IN {
        return Some(crate::print::PAGE_PX);
    }
    let r = png::Decoder::new(io::BufReader::new(fs::File::open(asset(dir, id)).ok()?)).read_info().ok()?;
    Some((r.info().width, r.info().height))
}

// ---- dates ----

pub fn now() -> u64 {
    std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(0, |d| d.as_secs())
}

/// Minutes east of UTC. The shell sets SMARTNOTES_TZ.
fn zone() -> i64 {
    std::env::var("SMARTNOTES_TZ").ok().and_then(|s| s.parse().ok()).unwrap_or(0)
}

/// "5:56 PM" today, "Yesterday", or "Dec 3".
pub fn when(t: u64) -> String {
    let local = |t: u64| t as i64 + zone() * 60;
    let (day, today) = (local(t).div_euclid(86400), local(now()).div_euclid(86400));
    match today - day {
        0 => {
            let s = local(t).rem_euclid(86400);
            let (h, m) = (s / 3600, s / 60 % 60);
            format!("{}:{m:02} {}", (h + 11) % 12 + 1, if h < 12 { "AM" } else { "PM" })
        }
        1 => "Yesterday".into(),
        _ => date(t),
    }
}

/// "Dec 3", with the year if it's not recent.
pub fn date(t: u64) -> String {
    let day = (t as i64 + zone() * 60).div_euclid(86400);
    let today = (now() as i64 + zone() * 60).div_euclid(86400);
            // Howard Hinnant's days-to-date.
            let z = day + 719468;
            let era = z.div_euclid(146097);
            let doe = z.rem_euclid(146097);
            let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365;
            let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
            let mp = (5 * doy + 2) / 153;
            let d = doy - (153 * mp + 2) / 5 + 1;
            let m = if mp < 10 { mp + 3 } else { mp - 9 };
            let y = yoe + era * 400 + (m <= 2) as i64;
            let name = ["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"][m as usize - 1];
            if today - day < 300 { format!("{name} {d}") } else { format!("{name} {d}, {y}") }
}

pub fn length(seconds: u32) -> String {
    format!("{}:{:02}", seconds / 60, seconds % 60)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::draw::Rect;
    use crate::model::{Clip, Item, Nib, Point, Question, Script, Template};

    // The version 3 note shape, as files written before formatting existed.
    #[derive(Serialize)]
    struct OldQuestion { frame: Rect, alive: bool, script: Option<Script>, completed: bool }

    // Version 3 pages had no text layer field.
    #[derive(Serialize)]
    struct OldPage { back: Option<Id>, starred: bool }

    #[derive(Serialize)]
    struct OldNote {
        id: Id,
        name: String,
        color: Rgba,
        folder: Option<Id>,
        starred: bool,
        edited: u64,
        made: u64,
        tags: Vec<String>,
        locked: bool,
        trashed: Option<u64>,
        template: Template,
        tint: u8,
        demo: bool,
        pages: Vec<OldPage>,
        items: Vec<Item>,
        questions: Vec<OldQuestion>,
        clips: Vec<Clip>,
    }

    fn temp_folder(name: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!("smartnotes-{name}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    #[test]
    fn notes_that_show_different_built_in_pages_are_not_the_same_note() {
        let dir = temp_folder("content-built-in");
        let note = |back: Id| {
            let mut n = Note::blank(1, "sheet", crate::theme::INK);
            n.pages = vec![crate::model::Page { back: Some(back), ..Default::default() }];
            n
        };
        let first = crate::demo::BUILT_IN;
        assert_ne!(content(&dir, &note(first)), content(&dir, &note(first + 1)));
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn notes_that_show_different_pictures_are_not_the_same_note() {
        let dir = temp_folder("content-pictures");
        fs::write(asset(&dir, 500), b"one").unwrap();
        fs::write(asset(&dir, 501), b"two").unwrap();
        let note = |back: Id| {
            let mut n = Note::blank(1, "sheet", crate::theme::INK);
            n.pages = vec![crate::model::Page { back: Some(back), ..Default::default() }];
            n
        };
        // The same picture under another number is the same note.
        assert_eq!(content(&dir, &note(500)), content(&dir, &note(500)));
        // A different picture is not, even with the same layout.
        assert_ne!(content(&dir, &note(500)), content(&dir, &note(501)));
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn version_three_notes_open_with_formatting_off() {
        let old = OldNote {
            id: 77,
            name: "old note".into(),
            color: crate::theme::INK,
            folder: None,
            starred: false,
            edited: 3,
            made: 2,
            tags: vec!["school".into()],
            locked: false,
            trashed: None,
            template: Template::Blank,
            tint: 0,
            demo: false,
            pages: vec![OldPage { back: None, starred: true }],
            items: vec![],
            questions: vec![OldQuestion { frame: Rect { x: 10.0, y: 20.0, w: 300.0, h: 120.0 }, alive: true, script: None, completed: true }],
            clips: vec![],
        };
        let mut bytes = vec![3u8];
        bytes.extend(postcard::to_stdvec(&old).unwrap());
        let dir = temp_folder("v3-note");
        let path = dir.join("77.note");
        fs::write(&path, &bytes).unwrap();
        let n = read_note(&path).expect("a version 3 note opens");
        assert_eq!(n.name, "old note");
        assert!(n.pages[0].starred);
        assert_eq!(n.tags, ["school"]);
        assert!(n.questions[0].completed);
        assert!(!n.questions[0].formatted, "old notes start as handwriting");
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn the_format_choice_round_trips() {
        let dir = temp_folder("v4-note");
        let mut n = Note::blank(78, "new note", crate::theme::INK);
        n.questions.push(Question { frame: Rect { x: 10.0, y: 20.0, w: 300.0, h: 120.0 },
            alive: true,
            script: None,
            completed: false,
            formatted: true,
            premise: None,
            division: None,
        });
        save_note(&dir, &n).unwrap();
        let path = note_file(&dir, 78);
        assert_eq!(fs::read(&path).unwrap()[0], VERSION);
        let back = read_note(&path).expect("the saved note reopens");
        assert!(back.questions[0].formatted, "the choice is kept");
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn a_version_4_note_opens_without_premises() {
        let dir = temp_folder("v4-file");
        let old = v4::Note {
            id: 55,
            name: "older".into(),
            color: crate::theme::INK,
            folder: None,
            starred: false,
            edited: 2,
            made: 1,
            tags: vec![],
            locked: false,
            trashed: None,
            template: crate::model::Template::Blank,
            tint: 0,
            demo: false,
            pages: vec![v4::Page { back: Some(9), starred: true }],
            items: vec![],
            questions: vec![v4::Question { frame: Rect { x: 10.0, y: 20.0, w: 300.0, h: 120.0 },
                alive: true,
                script: None,
                completed: true,
                formatted: true,
            }],
            clips: vec![],
        };
        let mut bytes = vec![4u8];
        bytes.extend(postcard::to_stdvec(&old).unwrap());
        fs::write(note_file(&dir, 55), bytes).unwrap();
        let back = read_note(&note_file(&dir, 55)).expect("the v4 note reopens");
        assert!(back.questions[0].completed && back.questions[0].formatted);
        assert!(back.questions[0].premise.is_none());
        assert!(back.pages[0].text.is_none() && back.pages[0].starred);
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn a_version_5_note_opens_without_a_scaffold() {
        let dir = temp_folder("v5-file");
        let old = v5::Note {
            id: 56,
            name: "before scaffolds".into(),
            color: crate::theme::INK,
            folder: None,
            starred: false,
            edited: 2,
            made: 1,
            tags: vec![],
            locked: false,
            trashed: None,
            template: crate::model::Template::Blank,
            tint: 0,
            demo: false,
            pages: vec![crate::model::Page { back: Some(9), starred: true, text: None }],
            items: vec![],
            questions: vec![v5::Question {
                frame: Rect { x: 10.0, y: 20.0, w: 300.0, h: 120.0 },
                alive: true,
                script: None,
                completed: true,
                formatted: true,
                premise: None,
            }],
            clips: vec![],
        };
        let mut bytes = vec![5u8];
        bytes.extend(postcard::to_stdvec(&old).unwrap());
        fs::write(note_file(&dir, 56), bytes).unwrap();
        let back = read_note(&note_file(&dir, 56)).expect("the v5 note reopens");
        assert_eq!(back.name, "before scaffolds");
        assert!(back.questions[0].completed && back.questions[0].formatted);
        assert!(back.questions[0].division.is_none());
        assert!(back.pages[0].starred);
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn a_premise_and_page_text_round_trip() {
        let dir = temp_folder("v5-premise");
        let mut n = Note::blank(79, "worksheet", crate::theme::INK);
        n.pages[0].back = Some(42);
        n.pages[0].text = Some(crate::model::PageText { spans: vec![crate::model::SpanText { text: "2x = 4".into(), region: Rect { x: 10.0, y: 20.0, w: 200.0, h: 30.0 },
            }],
            fingerprint: 777,
        });
        n.questions.push(Question { frame: Rect { x: 0.0, y: 0.0, w: 400.0, h: 200.0 },
            alive: true,
            script: None,
            completed: false,
            formatted: false,
            premise: None,
            division: None,
        });
        n.set_premise(0, 0).expect("the row is accepted");
        save_note(&dir, &n).unwrap();
        let back = read_note(&note_file(&dir, 79)).expect("the saved note reopens");
        let premise = back
            .valid_premise(0)
            .expect("the premise survives the round trip");
        assert_eq!(premise.text, "2x = 4");
        assert_eq!(premise.layer, 777);
        let _ = fs::remove_dir_all(&dir);
    }

    /// The clone-free save must write exactly what the tidied clone wrote,
    /// dead items and all the skipped fields included.
    #[test]
    fn saved_bytes_match_the_tidied_note() {
        let ink = |x: f32, alive: bool| {
            let mut i = Item::ink(vec![Point { x, y: 1.0, r: 2.0 }, Point { x: x + 1.0, y: 2.0, r: 2.0 }], Nib::Ball, crate::theme::INK);
            i.alive = alive;
            i
        };
        let mut n = Note::blank(3, "t", crate::theme::INK);
        n.items_mut().push(ink(0.0, true));
        n.items_mut().push(ink(5.0, false));
        n.items_mut().push(ink(9.0, true));
        n.unsaved = true;
        let got = postcard::to_extend(&Save(&n), vec![VERSION]).unwrap();
        let mut want = vec![VERSION];
        want.extend(postcard::to_stdvec(&n.tidy()).unwrap());
        assert_eq!(got, want);
    }

    /// A note file whose name is not valid UTF-8 is matched by its lossy
    /// name and, unreadable, set aside with its bytes intact — never
    /// skipped forever (main's behaviour). Filesystems that refuse such
    /// names outright (APFS) end the test at creation instead.
    #[cfg(unix)]
    #[test]
    fn a_non_utf8_note_name_is_set_aside() {
        use std::ffi::OsStr;
        use std::os::unix::ffi::OsStrExt;
        let dir = std::env::temp_dir().join(format!("smartnotes-nonutf8-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let path = dir.join(OsStr::from_bytes(b"note-\xff.bin"));
        if fs::write(&path, b"garbage").is_err() {
            let _ = fs::remove_dir_all(&dir);
            return;
        }
        let aside = path.with_extension("unreadable");
        assert!(load(&dir).unwrap().is_none(), "nothing readable was loaded");
        assert!(!path.exists(), "the unreadable file is set aside, not left in place");
        assert_eq!(fs::read(&aside).unwrap(), b"garbage");
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn a_set_aside_name_skips_every_taken_one() {
        let dir = temp_folder("set-aside-names");
        let path = dir.join("note-1.bin");
        fs::write(&path, b"third").unwrap();
        fs::write(dir.join("note-1.unreadable"), b"first").unwrap();
        fs::write(dir.join("note-1-2.unreadable"), b"second").unwrap();
        set_aside(&path).unwrap();
        assert_eq!(fs::read(dir.join("note-1.unreadable")).unwrap(), b"first");
        assert_eq!(fs::read(dir.join("note-1-2.unreadable")).unwrap(), b"second");
        assert_eq!(fs::read(dir.join("note-1-3.unreadable")).unwrap(), b"third");
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn an_unreadable_library_is_not_a_missing_one() {
        let dir = temp_folder("shelf-read-error");
        fs::create_dir_all(dir.join(SHELF)).unwrap();
        assert!(load(&dir).is_err(), "a library that cannot be read must stop the load");
        fs::remove_dir_all(dir).unwrap();
    }

    /// Two notes with the same name and the same number of pages, items
    /// and clips share the restore key, so a bucket that already holds one
    /// must still tell the other apart by its bytes.
    #[test]
    fn a_shared_key_does_not_hide_a_different_note() {
        let (from, to) = (temp_folder("same-key-from"), temp_folder("same-key-to"));
        let ink = |x: f32| Item::ink(vec![Point { x, y: 1.0, r: 2.0 }, Point { x: x + 1.0, y: 2.0, r: 2.0 }], Nib::Ball, crate::theme::INK);
        let mut a = Note::blank(1, "sheet", crate::theme::INK);
        a.items_mut().push(ink(10.0));
        let mut b = Note::blank(2, "sheet", crate::theme::INK);
        b.items_mut().push(ink(20.0));
        save_note(&from, &a).unwrap();
        save_note(&from, &b).unwrap();
        let mut shelf = Shelf::default();
        // The library already has `a`, so `b` lands in the same bucket.
        let made = restore(&to, &from, &mut shelf, &[a]).unwrap();
        assert_eq!(made.len(), 1, "only the note the library lacks comes back");
        assert_eq!(made[0].items()[0].points()[0].x, 20.0, "it is the other note");
        let _ = fs::remove_dir_all(from);
        let _ = fs::remove_dir_all(to);
    }

    #[test]
    fn corrections_ride_in_the_trailer_outside_the_note() {
        let dir = temp_folder("reading-trailer");
        let mut n = Note::blank(77, "marked", crate::theme::INK);
        let first = vec![Point { x: 10.0, y: 10.0, r: 2.0 }, Point { x: 60.0, y: 12.0, r: 2.0 }];
        n.items_mut().push(Item::ink(first.clone(), Nib::Ball, crate::theme::INK));
        n.items_mut().push(Item::ink(vec![Point { x: 10.0, y: 110.0, r: 2.0 }, Point { x: 60.0, y: 112.0, r: 2.0 }], Nib::Ball, crate::theme::INK));
        let key = crate::reading::key_of_points(&[first.as_slice()]);
        n.corrections.push(crate::reading::Correction { key, anchor: [10.0, 10.0], text: "9z + 31 = 77".into() });
        save_note(&dir, &n).unwrap();
        let bytes = fs::read(note_file(&dir, 77)).unwrap();
        // A reader that does not know the trailer opens an ordinary
        // note and never sees the statement: it is outside the note,
        // so old code cannot lose the ink over it.
        let (old, rest) = postcard::take_from_bytes::<Note>(&bytes[1..]).unwrap();
        assert_eq!(old.items().len(), 2, "the ink is intact for old readers");
        assert!(old.corrections.is_empty());
        let payload = &bytes[1..bytes.len() - rest.len()];
        assert!(!payload.windows(6).any(|w| w == b"9z + 3"), "no statement inside the note itself, so none in an export");
        // The ordinary door restores it.
        let (_, notes) = load(&dir).unwrap().unwrap();
        assert_eq!(notes[0].corrections.len(), 1);
        assert_eq!(notes[0].corrections[0].text, "9z + 31 = 77");
        // A damaged record drops alone; the note and its good records stand.
        let mut damaged = bytes.clone();
        damaged.extend_from_slice(&999u32.to_le_bytes());
        damaged.extend_from_slice(b"junk");
        fs::write(note_file(&dir, 77), &damaged).unwrap();
        let (_, notes) = load(&dir).unwrap().unwrap();
        assert_eq!(notes[0].items().len(), 2, "the note survives a damaged record");
        assert_eq!(notes[0].corrections.len(), 1, "the good record still stands");
        // And a file written before trailers existed opens unchanged.
        let mut old_bytes = vec![bytes[0]];
        old_bytes.extend_from_slice(payload);
        fs::write(note_file(&dir, 77), &old_bytes).unwrap();
        let (_, notes) = load(&dir).unwrap().unwrap();
        assert_eq!(notes[0].items().len(), 2);
        assert!(notes[0].corrections.is_empty());
        let _ = fs::remove_dir_all(dir);
    }
}
