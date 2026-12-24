//! Equations in x: reading them, and finding where their curves go.
use crate::draw::Rect;
use crate::words::{fraction_after_gap, unspaced};
use std::f64::consts::{E, PI};

#[derive(Clone, Debug)]
enum Node {
    Num(f64),
    X,
    Minus(Box<Node>),
    Pair(char, Box<Node>, Box<Node>),
    Call(Fun, Box<Node>),
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Fun {
    Sin,
    Cos,
    Tan,
    Asin,
    Acos,
    Atan,
    Ln,
    Log,
    Exp,
    Root,
    Abs,
}

const NAMES: [(&str, Fun); 9] =
    [("sqrt", Fun::Root), ("sin", Fun::Sin), ("cos", Fun::Cos), ("tan", Fun::Tan), ("log", Fun::Log), ("exp", Fun::Exp), ("abs", Fun::Abs), ("ln", Fun::Ln), ("√", Fun::Root)];

/// How y goes with x.
#[derive(Clone, Debug)]
pub struct Formula(Node);

/// Where a graph's origin is on the page, and how long 1 is each way.
#[derive(Clone, Copy, Debug)]
pub struct View {
    pub at: [f32; 2],
    pub one: [f32; 2],
}

impl View {
    pub fn put(&self, x: f64, y: f64) -> [f32; 2] {
        [self.at[0] + x as f32 * self.one[0], self.at[1] - (y * self.one[1] as f64).clamp(-1e6, 1e6) as f32]
    }
    pub fn read(&self, p: [f32; 2]) -> [f64; 2] {
        [((p[0] - self.at[0]) / self.one[0]) as f64, ((self.at[1] - p[1]) / self.one[1]) as f64]
    }
}

impl Formula {
    /// Reads "y = x² − 4x + 3". None if it isn't something with a graph.
    pub fn read(text: &str) -> Option<Formula> {
        let s = unspaced(&text.to_lowercase());
        if s.len() > 120 {
            return None;
        }
        let (left, right) = match s.iter().position(|&c| c == '=') {
            Some(k) => (Some(s[..k].iter().collect::<String>()), s[k + 1..].to_vec()),
            None => (None, s),
        };
        match left.as_deref() {
            None | Some("y") | Some("f(x)") | Some("g(x)") | Some("h(x)") => {}
            _ => return None,
        }
        let mut p = Parser { s: right, at: 0, deep: 0, bars: 0 };
        let node = p.add()?;
        if p.at < p.s.len() {
            return None;
        }
        // Without "y =" it has to be clear that it's an equation at all.
        if left.is_none() && (!has(&node, &|n| matches!(n, Node::X)) || matches!(node, Node::X | Node::Minus(_))) {
            return None;
        }
        Some(Formula(node))
    }

    pub fn at(&self, x: f64) -> f64 {
        value(&self.0, x)
    }

    /// Goes up and down for ever, in multiples of π.
    pub fn waves(&self) -> bool {
        has(&self.0, &|n| matches!(n, Node::Call(Fun::Sin | Fun::Cos | Fun::Tan, _)))
    }

    /// Where it crosses or touches the x axis, and where it turns.
    pub fn marks(&self, lo: f64, hi: f64) -> Vec<[f64; 2]> {
        const N: usize = 600;
        let step = (hi - lo) / N as f64;
        // A hair off round numbers, so as not to land right on a pole.
        let xs: Vec<f64> = (0..=N).map(|i| lo + (i as f64 + 0.137) * step).collect();
        let ys: Vec<f64> = xs.iter().map(|&x| self.at(x)).collect();
        let tall = ys.iter().filter(|y| y.is_finite()).fold(0.0f64, |m, y| m.max(y.abs())).max(1e-6);
        let mut out: Vec<[f64; 2]> = Vec::new();
        let mut add = |x: f64, y: f64| {
            // Round numbers come out round.
            let snap = |v: f64| if (v - (v * 24.0).round() / 24.0).abs() < 1e-5 { (v * 24.0).round() / 24.0 } else { v };
            if y.is_finite() && out.iter().all(|p| (p[0] - x).abs() > step * 1.5) {
                out.push([snap(x), snap(y)]);
            }
        };
        for i in 1..N {
            let (a, b, c) = (ys[i - 1], ys[i], ys[i + 1]);
            if !(a.is_finite() && b.is_finite() && c.is_finite()) {
                continue;
            }
            if (b > a && b > c) || (b < a && b < c) {
                let up = if b > a { 1.0 } else { -1.0 };
                let (mut l, mut r) = (xs[i - 1], xs[i + 1]);
                for _ in 0..60 {
                    let (m, n) = (l + (r - l) / 3.0, r - (r - l) / 3.0);
                    if self.at(m) * up < self.at(n) * up { l = m } else { r = n }
                }
                let x = (l + r) / 2.0;
                let y = self.at(x);
                // A real turn is about as high as its neighbours. A pole isn't.
                if y.abs() < 3.0 * (a.abs() + b.abs() + c.abs()) + 1e-3 {
                    add(x, y);
                }
            }
        }
        for i in 0..N {
            let (a, b) = (ys[i], ys[i + 1]);
            if a.is_finite() && b.is_finite() && a * b < 0.0 {
                let (mut l, mut r) = (xs[i], xs[i + 1]);
                for _ in 0..60 {
                    let m = (l + r) / 2.0;
                    if self.at(m) * a > 0.0 { l = m } else { r = m }
                }
                let y = self.at((l + r) / 2.0);
                if y.abs() < 1e-6 * tall.max(1.0) {
                    add((l + r) / 2.0, 0.0);
                }
            }
        }
        out
    }

    /// Its curve inside `b`, in as many pieces as it takes.
    pub fn curve(&self, v: View, b: Rect) -> Vec<Vec<[f32; 2]>> {
        let n = (b.w / 1.5).ceil().max(2.0) as usize;
        let mut out: Vec<Vec<[f32; 2]>> = Vec::new();
        let mut piece: Vec<[f32; 2]> = Vec::new();
        let x = |i: usize| v.read([b.x + b.w * i as f32 / n as f32, 0.0])[0];
        for i in 0..n {
            let (x0, x1) = (x(i), x(i + 1));
            let (y0, y1) = (self.at(x0), self.at(x1));
            let mut seg = None;
            if y0.is_finite() && y1.is_finite() {
                let (p, q) = (v.put(x0, y0), v.put(x1, y1));
                // Steep is fine. Leaping from one end to the other isn't.
                let mid = self.at((x0 + x1) / 2.0);
                let gap = (mid - (y0 + y1) / 2.0).abs();
                let spread = 0.3 * (y1 - y0).abs();
                let leaps = (p[1] - q[1]).abs() > b.h * 0.5 && gap.partial_cmp(&spread) != Some(std::cmp::Ordering::Less);
                if !leaps {
                    seg = clip(p, q, b.y, b.bottom());
                }
            }
            match seg {
                Some((p, q)) => {
                    if piece.last().is_none_or(|l| (l[0] - p[0]).abs() + (l[1] - p[1]).abs() > 0.05) {
                        if piece.len() > 1 {
                            out.push(std::mem::take(&mut piece));
                        }
                        piece = vec![p];
                    }
                    piece.push(q);
                }
                None if piece.len() > 1 => out.push(std::mem::take(&mut piece)),
                None => piece.clear(),
            }
        }
        if piece.len() > 1 {
            out.push(piece);
        }
        out
    }
}

/// The part of a line between two heights.
fn clip(p: [f32; 2], q: [f32; 2], top: f32, low: f32) -> Option<([f32; 2], [f32; 2])> {
    if p[1].max(q[1]) < top || p[1].min(q[1]) > low {
        return None;
    }
    let cut = |a: [f32; 2], b: [f32; 2]| {
        let y = a[1].clamp(top, low);
        if y == a[1] { a } else { [a[0] + (b[0] - a[0]) * (y - a[1]) / (b[1] - a[1]), y] }
    };
    Some((cut(p, q), cut(q, p)))
}

fn has(n: &Node, is: &dyn Fn(&Node) -> bool) -> bool {
    is(n)
        || match n {
            Node::Num(_) | Node::X => false,
            Node::Minus(a) | Node::Call(_, a) => has(a, is),
            Node::Pair(_, a, b) => has(a, is) || has(b, is),
        }
}

fn value(n: &Node, x: f64) -> f64 {
    match n {
        Node::Num(v) => *v,
        Node::X => x,
        Node::Minus(a) => -value(a, x),
        Node::Pair(op, a, b) => {
            let (u, w) = (value(a, x), value(b, x));
            match op {
                '+' => u + w,
                '-' => u - w,
                '*' => u * w,
                '/' => u / w,
                _ => u.powf(w),
            }
        }
        Node::Call(f, a) => {
            let u = value(a, x);
            match f {
                Fun::Sin => u.sin(),
                Fun::Cos => u.cos(),
                Fun::Tan => u.tan(),
                Fun::Asin => u.asin(),
                Fun::Acos => u.acos(),
                Fun::Atan => u.atan(),
                Fun::Ln => u.ln(),
                Fun::Log => u.log10(),
                Fun::Exp => u.exp(),
                Fun::Root => u.sqrt(),
                Fun::Abs => u.abs(),
            }
        }
    }
}

struct Parser {
    s: Vec<char>,
    at: usize,
    deep: u8,
    /// How many | are open.
    bars: u8,
}

impl Parser {
    fn peek(&self) -> Option<char> {
        self.s.get(self.at).copied()
    }
    fn eat(&mut self, any: &str) -> Option<char> {
        let c = self.peek().filter(|c| any.contains(*c))?;
        self.at += 1;
        Some(c)
    }
    fn word(&self, w: &str) -> bool {
        w.chars().enumerate().all(|(i, c)| self.s.get(self.at + i) == Some(&c))
    }
    fn name(&self) -> Option<(usize, Fun)> {
        NAMES.iter().find(|(w, _)| self.word(w)).map(|(w, f)| (w.chars().count(), *f))
    }
    /// Too deep to be anyone's homework.
    fn dive<T>(&mut self, go: impl FnOnce(&mut Self) -> Option<T>) -> Option<T> {
        self.deep += 1;
        let v = if self.deep > 40 { None } else { go(self) };
        self.deep -= 1;
        v
    }
    fn add(&mut self) -> Option<Node> {
        self.dive(|p| {
            let mut v = p.times()?;
            while let Some(c) = p.eat("+-−–") {
                let o = p.times()?;
                v = Node::Pair(if c == '+' { '+' } else { '-' }, v.into(), o.into());
            }
            Some(v)
        })
    }
    fn times(&mut self) -> Option<Node> {
        let mut v = self.sign()?;
        loop {
            if let Some(c) = self.eat("*×·⋅/÷") {
                let o = self.sign()?;
                v = Node::Pair(if "/÷".contains(c) { '/' } else { '*' }, v.into(), o.into());
            } else if self.starts() {
                let o = self.power()?;
                v = Node::Pair('*', v.into(), o.into());
            } else {
                return Some(v);
            }
        }
    }
    /// Whether something to multiply by comes next.
    fn starts(&self) -> bool {
        match self.peek() {
            Some('0'..='9' | '.' | 'x' | 'π' | 'e' | '(') => true,
            Some('|') => self.bars == 0,
            Some(_) => self.name().is_some() || self.word("pi"),
            None => false,
        }
    }
    fn sign(&mut self) -> Option<Node> {
        self.dive(|p| {
            if p.eat("-−–").is_some() {
                return Some(Node::Minus(p.sign()?.into()));
            }
            if p.eat("+").is_some() {
                return p.sign();
            }
            p.power()
        })
    }
    fn power(&mut self) -> Option<Node> {
        let v = self.one()?;
        Some(match self.exponent()? {
            Some(by) => Node::Pair('^', v.into(), by.into()),
            None => v,
        })
    }
    /// "^2" or "²", if there is one.
    fn exponent(&mut self) -> Option<Option<Node>> {
        if self.eat("^").is_some() {
            return self.sign().map(Some);
        }
        Some(self.eat("²³").map(|c| Node::Num(if c == '²' { 2.0 } else { 3.0 })))
    }
    fn one(&mut self) -> Option<Node> {
        if let Some((n, f)) = self.name() {
            self.at += n;
            // sin²x
            let raised = if f == Fun::Root { None } else { self.exponent()? };
            // The gap in "sin^2 3x" ends the power. "sin^2 1/2 x" is unclear.
            if self.eat(" ").is_some() && self.s[self.at..].iter().find(|c| !c.is_ascii_digit()) == Some(&'/') {
                return None;
            }
            // sin^-1 is the inverse, not 1/sin.
            let inverse = matches!(&raised, Some(Node::Minus(by)) if matches!(**by, Node::Num(1.0)));
            let (f, raised) = match f {
                Fun::Sin if inverse => (Fun::Asin, None),
                Fun::Cos if inverse => (Fun::Acos, None),
                Fun::Tan if inverse => (Fun::Atan, None),
                _ => (f, raised),
            };
            let arg = self.dive(|p| p.argument(f))?;
            // "log2(x)" is not log(2) times x.
            if f == Fun::Log && matches!(arg, Node::Num(_)) && self.s[self.at - 1].is_ascii_digit() && self.peek() == Some('(') {
                return None;
            }
            let call = Node::Call(f, arg.into());
            return Some(match raised {
                Some(by) => Node::Pair('^', call.into(), by.into()),
                None => call,
            });
        }
        if self.word("pi") {
            self.at += 2;
            return Some(Node::Num(PI));
        }
        match self.peek()? {
            '(' => {
                self.at += 1;
                let bars = std::mem::take(&mut self.bars);
                let v = self.add()?;
                self.bars = bars;
                self.eat(")")?;
                Some(v)
            }
            '|' => {
                self.at += 1;
                self.bars += 1;
                let v = self.add()?;
                self.bars -= 1;
                self.eat("|")?;
                Some(Node::Call(Fun::Abs, v.into()))
            }
            'x' => {
                self.at += 1;
                Some(Node::X)
            }
            'π' => {
                self.at += 1;
                Some(Node::Num(PI))
            }
            'e' => {
                self.at += 1;
                Some(Node::Num(E))
            }
            '0'..='9' | '.' => {
                let from = self.at;
                while matches!(self.peek(), Some('0'..='9' | '.')) {
                    self.at += 1;
                }
                let s: String = self.s[from..self.at].iter().collect();
                let v: f64 = s.parse().ok()?;
                // 2 1/2
                if let Some((n, d, end)) = fraction_after_gap(&self.s, self.at).filter(|_| !s.contains('.')) {
                    self.at = end;
                    return Some(Node::Num(v + f64::from(n) / f64::from(d)));
                }
                Some(Node::Num(v))
            }
            _ => None,
        }
    }
    /// What a function works on: "(x+1)", or "2x" when it's written without.
    fn argument(&mut self, f: Fun) -> Option<Node> {
        if f == Fun::Root || self.peek() == Some('(') {
            return self.one();
        }
        if self.eat("-−–").is_some() {
            return Some(Node::Minus(self.argument(f)?.into()));
        }
        let mut v = self.power()?;
        while self.starts() && self.name().is_none() && self.peek() != Some('(') {
            let o = self.power()?;
            v = Node::Pair('*', v.into(), o.into());
        }
        Some(v)
    }
}

/// 1, 2 or 5 times a power of ten, at least `v`.
pub fn nice(v: f64) -> f64 {
    let ten = 10f64.powf(v.log10().floor());
    [1.0, 2.0, 5.0, 10.0].into_iter().map(|k| k * ten).find(|k| *k >= v * 0.999).unwrap_or(10.0 * ten)
}

/// A number the way it's written: no trailing zeros, and a proper minus.
pub fn number(v: f64) -> String {
    let s = format!("{v:.3}");
    let s = s.trim_end_matches('0').trim_end_matches('.');
    let s = if s == "-0" { "0" } else { s };
    s.replace('-', "−")
}

/// As `number`, in halves of π.
pub fn in_pi(v: f64) -> String {
    let k = (v / (PI / 2.0)).round() as i64;
    let sign = if k < 0 { "−" } else { "" };
    match k.abs() {
        0 => "0".into(),
        2 => format!("{sign}π"),
        n if n % 2 == 0 => format!("{sign}{}π", n / 2),
        1 => format!("{sign}π/2"),
        n => format!("{sign}{n}π/2"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn at(s: &str, x: f64) -> f64 {
        Formula::read(s).unwrap_or_else(|| panic!("{s}")).at(x)
    }

    #[test]
    fn reads_equations() {
        for (s, x, y) in [
            ("y = x^2 - 4x + 3", 2.0, -1.0),
            ("y=x²−4x+3", 0.0, 3.0),
            ("f(x) = 1/2x", 4.0, 2.0),
            ("y = -x^2", 3.0, -9.0),
            ("y = 2(x+1)(x-1)", 3.0, 16.0),
            ("y = |x - 3| + |x|", 1.0, 3.0),
            ("y = 2|x|", -3.0, 6.0),
            ("y = sin 2x", PI / 4.0, 1.0),
            ("y = sin x cos x", PI / 4.0, 0.5),
            ("y = sin²x + cos^2 x", 0.7, 1.0),
            ("y = sqrt(x)", 9.0, 3.0),
            ("y = √x + 1", 4.0, 3.0),
            ("y = 2^-x", 1.0, 0.5),
            ("y = e^x", 0.0, 1.0),
            ("y = 3", 7.0, 3.0),
            ("y = 2πx", 1.0, 2.0 * PI),
            ("x^2", 3.0, 9.0),
            ("2x", 3.0, 6.0),
            ("y = 1 1/2 x", 2.0, 3.0),
            ("y = x + 2 1/2", 1.0, 3.5),
            ("y = sin 2 1/2 x", 1.0, 2.5f64.sin()),
            ("y = 11/2 x", 2.0, 11.0),
            ("y = 1 000x", 2.0, 2000.0),
            ("y = x^2 - 1 1/2", 2.0, 2.5),
            ("y = sin^2 3x", 1.0, 3f64.sin().powi(2)),
            ("y = sin^2 100x", 1.0, 100f64.sin().powi(2)),
            ("y = sin^-1(x)", 0.5, PI / 6.0),
            ("y = 2cos^(-1) x", 0.5, 2.0 * PI / 3.0),
            ("y = tan^-1 2x", 0.5, PI / 4.0),
            ("y = sin^-2(x)", 1.0, 1f64.sin().powi(-2)),
            ("y = log(2)x", 1.0, 2f64.log10()),
        ] {
            assert!((at(s, x) - y).abs() < 1e-9, "{s}: {}", at(s, x));
        }
    }

    #[test]
    fn leaves_other_writing_alone() {
        for s in ["", "y =", "x", "x-ray", "hello", "3 + 4", "x = 4", "y = ", "y = x +", "y = (x", "2x + 3 = 7", "y = xyz", "exit", "y = |x", "y = x^2 1/2", "y = x^-2 1/2", "y = sin^2 1/2 x", "y = 1/2 3x", "y = 1/2 1/3 x", "y = log2(x)"] {
            assert!(Formula::read(s).is_none(), "{s}");
        }
        assert!(Formula::read(&format!("y = {}x{}", "(".repeat(50), ")".repeat(50))).is_none());
        assert!(Formula::read(&format!("y = {}x", "-".repeat(90))).is_none());
        // Flat chains past the length cap are refused, never walked deep.
        assert!(Formula::read(&format!("y = 1{}", "+1".repeat(5_000))).is_none());
        assert!(Formula::read(&format!("y = x{}", "*x".repeat(5_000))).is_none());
        assert!(Formula::read(&format!("y = 1{}", "+x*2-1".repeat(5_000))).is_none());
    }

    #[test]
    fn finds_roots_and_turns() {
        let mut m = Formula::read("y=x^2-4x+3").unwrap().marks(-10.0, 10.0);
        m.sort_by(|a, b| a[0].total_cmp(&b[0]));
        assert_eq!(m, [[1.0, 0.0], [2.0, -1.0], [3.0, 0.0]]);
        assert!(Formula::read("y=1/x").unwrap().marks(-10.0, 10.0).is_empty());
        assert!(Formula::read("y=tan x").unwrap().marks(-7.0, 7.0).iter().all(|m| m[1] == 0.0));
    }

    #[test]
    fn a_curve_breaks_where_it_should() {
        let v = View { at: [200.0, 150.0], one: [40.0, 40.0] };
        let b = crate::draw::rect(0.0, 0.0, 400.0, 300.0);
        let pieces = |s: &str| Formula::read(s).unwrap().curve(v, b).len();
        assert_eq!(pieces("y=x^2"), 1);
        assert_eq!(pieces("y=1/x"), 2);
        assert_eq!(pieces("y=900x"), 1);
        assert_eq!(pieces("y=ln x"), 1);
        assert_eq!(pieces("y=99"), 0);
    }
}
