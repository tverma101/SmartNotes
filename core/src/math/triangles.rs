//! Triangles from numbers stated in the same box: right-triangle
//! ratios, the sine and cosine laws, and the `1/2 * a * b * sin(C)`
//! area. A `given a = 5, b = 8, C = 60 deg` line scopes every claim in
//! its box, exactly as finite-set definitions and statistics data do;
//! the scope is rebuilt per derivation and never cached. Only exact
//! values are judged: a side or area is decided only when the
//! geometry determines it in radicals this crate reads, an angle only
//! when it is a special turn, and the ambiguous SSA case needs both
//! valid triangles before a claim is green. Contradictory, partial or
//! non-special geometry stays grey.

use std::cmp::Ordering as AlgOrdering;

use super::conics::{parse_surd_text, split_top_commas};
use super::evidence::IntegralEvidence;
use super::exact::{inverse_angle_value, InvKind};
use super::polar::{parse_algebraic_text, parse_turns, sin_cos};
use super::*;
use crate::math::evidence::PrecalcEvidence;

/// Arithmetic spellings for `Algebraic`, matching the rational ones.
trait AlgExt {
    fn times(self, o: Algebraic) -> Option<Algebraic>;
    fn plus(self, o: Algebraic) -> Option<Algebraic>;
    fn minus(self, o: Algebraic) -> Option<Algebraic>;
    fn over(self, o: Algebraic) -> Option<Algebraic>;
}

impl AlgExt for Algebraic {
    fn times(self, o: Algebraic) -> Option<Algebraic> {
        self.mul(o)
    }
    fn plus(self, o: Algebraic) -> Option<Algebraic> {
        self.add(o)
    }
    fn minus(self, o: Algebraic) -> Option<Algebraic> {
        self.sub(o)
    }
    fn over(self, o: Algebraic) -> Option<Algebraic> {
        self.div(o)
    }
}

/// What one `given` assignment fixes: a side length, or an angle in
/// true turns (`angle / 2pi`, so a half turn is `1/2`).
#[derive(Clone, Copy)]
enum GivenVal {
    Side(Algebraic),
    Angle(Rational),
}

/// One fully or partly solved triangle. Sides and angles share the
/// vertex indexing: angle `i` stands opposite side `i`.
#[derive(Clone, Copy, Default)]
struct Solution {
    side: [Option<Algebraic>; 3],
    side_sq: [Option<Algebraic>; 3],
    angle: [Option<Rational>; 3],
}

impl Solution {
    fn blank() -> Solution {
        Solution::default()
    }
}

/// The outcome of solving the stated numbers.
enum Solve {
    /// Every branch the numbers allow (one, or two for SSA).
    Branches(Vec<Solution>),
    /// The numbers do not fix a special-angle triangle exactly.
    Grey,
    /// The numbers contradict each other.
    Invalid,
}

fn rational_sign(q: Rational) -> AlgOrdering {
    if q.numer() < 0 {
        AlgOrdering::Less
    } else if q.is_zero() {
        AlgOrdering::Equal
    } else {
        AlgOrdering::Greater
    }
}

/// Exact sign of `p + q*sqrt(3)` with rational `p` and `q`.
fn sign_over_sqrt3(p: Rational, q: Rational) -> Option<AlgOrdering> {
    if q.is_zero() {
        return Some(rational_sign(p));
    }
    if p.is_zero() {
        return Some(rational_sign(q));
    }
    let ps = rational_sign(p);
    let qs = rational_sign(q);
    if ps == qs {
        return Some(ps);
    }
    let p_sq = p.times(p)?;
    let t_sq = q.times(q)?.times(Rational::from_int(3))?;
    Some(match p_sq.minus(t_sq)? {
        d if d.is_zero() => AlgOrdering::Equal,
        d if rational_sign(d) == AlgOrdering::Greater => ps,
        _ => qs,
    })
}

/// Exact sign of a four-term algebraic value. Split it as
/// `u + sqrt(2)*v` with `u`, `v` in `Q(sqrt(3))`: when the parts
/// disagree in sign, compare `u^2` with `v^2`, which also lies in
/// `Q(sqrt(3))`, so one squaring always decides the order.
fn alg_sign(value: Algebraic) -> Option<AlgOrdering> {
    let c = value.c;
    let su = sign_over_sqrt3(c[0], c[2])?;
    let sv = sign_over_sqrt3(c[1], c[3])?;
    if su == AlgOrdering::Equal {
        return Some(sv);
    }
    if sv == AlgOrdering::Equal || su == sv {
        return Some(su);
    }
    let u_sq_p = c[0].times(c[0])?.plus(c[2].times(c[2])?.times(Rational::from_int(3))?)?;
    let u_sq_q = c[0].times(c[2])?.times(Rational::from_int(2))?;
    let v_sq_p = c[1]
        .times(c[1])?
        .plus(c[3].times(c[3])?.times(Rational::from_int(3))?)?
        .times(Rational::from_int(2))?;
    let v_sq_q = c[1]
        .times(c[3])?
        .times(Rational::from_int(4))?;
    Some(match sign_over_sqrt3(u_sq_p.minus(v_sq_p)?, u_sq_q.minus(v_sq_q)?)? {
        AlgOrdering::Equal => AlgOrdering::Equal,
        AlgOrdering::Greater => su,
        AlgOrdering::Less => sv,
    })
}

fn alg_positive(value: Algebraic) -> bool {
    alg_sign(value) == Some(AlgOrdering::Greater)
}

fn alg_to_surd(value: Algebraic) -> Option<Surd> {
    let c = value.c;
    // `sqrt(2)`, `sqrt(3)` sit at coeff[1], coeff[2]; `sqrt(6)` cannot
    // be one written radical next to a rational part.
    if !c[3].is_zero() {
        return None;
    }
    if !c[1].is_zero() && !c[2].is_zero() {
        return None;
    }
    if !c[1].is_zero() {
        return Surd::from_parts(c[0], c[1], 2);
    }
    if !c[2].is_zero() {
        return Surd::from_parts(c[0], c[2], 3);
    }
    Some(Surd::of_rational(c[0]))
}

fn surd_to_alg(surd: Surd) -> Option<Algebraic> {
    let (a, b, d) = surd.parts();
    let mut out = Algebraic::from_rat(a);
    match d {
        1 => {}
        2 => out.c[1] = b,
        3 => out.c[2] = b,
        6 => out.c[3] = b,
        _ => return None,
    }
    Some(out)
}

/// An inverse-trig branch as true turns: `inverse_angle_value`
/// reports half-turns, so halve them.
fn inverted_turns(kind: InvKind, value: Algebraic) -> Option<Rational> {
    inverse_angle_value(kind, value)
        .and_then(|angle| angle.turns().over(Rational::from_int(2)))
}

fn half_turn() -> Rational {
    Rational::new(1, 2).unwrap_or(Rational::ONE)
}
const SIDES: [char; 3] = ['a', 'b', 'c'];
const ANGLES: [char; 3] = ['A', 'B', 'C'];
/// Fills everything the sine and cosine laws force from the givens of
/// one branch, then validates the result. `None` is a dead branch: a
/// contradiction, a non-positive side, or an angle outside `(0, pi)`.
fn derive(mut sol: Solution) -> Option<Solution> {
    for _ in 0..10 {
        let mut changed = false;
        let set_side = |sol: &mut Solution, i: usize, v: Algebraic| {
            if sol.side[i].is_none() {
                sol.side[i] = Some(v);
                true
            } else {
                false
            }
        };
        let set_sq = |sol: &mut Solution, i: usize, v: Algebraic| {
            if sol.side_sq[i].is_none() {
                sol.side_sq[i] = Some(v);
                true
            } else {
                false
            }
        };
        let set_angle = |sol: &mut Solution, i: usize, v: Rational| {
            if sol.angle[i].is_none() {
                sol.angle[i] = Some(v);
                true
            } else {
                false
            }
        };
        for i in 0..3 {
            if let Some(side) = sol.side[i] {
                let sq = side.times(side)?;
                changed |= set_sq(&mut sol, i, sq);
            }
            if sol.side[i].is_none() {
                if let Some(sq) = sol.side_sq[i] {
                    if let Some(root) = sq.rational().and_then(Algebraic::sqrt_rational) {
                        changed |= set_side(&mut sol, i, root);
                    }
                }
            }
        }
        // Angle sum.
        let known: [Option<Rational>; 3] = sol.angle;
        for i in 0..3 {
            let others: Vec<Rational> = (0..3).filter(|&j| j != i).filter_map(|j| known[j]).collect();
            if others.len() == 2 {
                let rest = half_turn().minus(others[0].plus(others[1])?)?;
                changed |= set_angle(&mut sol, i, rest);
            }
        }
        // Cosine law, forward: the included angle fixes a side.
        for i in 0..3 {
            let (j, k) = ((i + 1) % 3, (i + 2) % 3);
            if let (Some(sj), Some(sk), Some(ang)) = (sol.side[j], sol.side[k], sol.angle[i]) {
                if let Some((_, cos)) = sin_cos(ang) {
                    if let Some(sq) = sj.times(sj).and_then(|x| x.plus(sk.times(sk)?)).and_then(|x| {
                        x.minus(sj.times(sk)?.times(cos)?.times(Algebraic::from_rat(Rational::from_int(2)))?)
                    }) {
                        changed |= set_sq(&mut sol, i, sq);
                    }
                }
            }
        }
        // Cosine law, backward: three sides fix a special angle.
        if sol.side.iter().all(|s| s.is_some()) {
            let sides: Vec<Algebraic> = sol.side.iter().map(|s| s.unwrap()).collect();
            for i in 0..3 {
                let (j, k) = ((i + 1) % 3, (i + 2) % 3);
                let denom = sides[j].times(sides[k])?;
                if denom.is_zero() {
                    return None;
                }
                let numer = sides[j]
                    .times(sides[j])?
                    .plus(sides[k].times(sides[k])?)?
                    .minus(sides[i].times(sides[i])?)?;
                let cos_val = numer.over(denom)?.over(Algebraic::from_rat(Rational::from_int(2)))?;
                if let Some(ang) = inverted_turns(InvKind::Acos, cos_val) {
                    changed |= set_angle(&mut sol, i, ang);
                }
            }
        }
        // Sine law, forward: one known side-angle pair scales the rest.
        let pair = (0..3).find_map(|i| match (sol.side[i], sol.angle[i]) {
            (Some(side), Some(ang)) => Some((i, side, ang)),
            _ => None,
        });
        if let Some((pi, pside, pang)) = pair {
            let (psin, _) = sin_cos(pang)?;
            if !psin.is_zero() {
                if let Some(ratio) = pside.over(psin) {
                    for i in 0..3 {
                        if i != pi {
                            if let Some(ang) = sol.angle[i] {
                                let (sin, _) = sin_cos(ang)?;
                                if let Some(side) = ratio.times(sin) {
                                    changed |= set_side(&mut sol, i, side);
                                }
                            }
                        }
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    // Validation: every determined quantity must agree with every
    // other route to it, sides stay positive, angles stay in range.
    for i in 0..3 {
        if let Some(side) = sol.side[i] {
            if !alg_positive(side) {
                return None;
            }
            if let Some(sq) = sol.side_sq[i] {
                if side.times(side)? != sq {
                    return None;
                }
            }
        }
        if let Some(sq) = sol.side_sq[i] {
            if alg_sign(sq) == Some(AlgOrdering::Less) {
                return None;
            }
        }
        if let Some(ang) = sol.angle[i] {
            if ang.numer() <= 0 || ang.minus(half_turn())?.numer() >= 0 {
                return None;
            }
        }
    }
    if sol.angle.iter().all(|a| a.is_some()) {
        let sum = sol.angle[0].unwrap().plus(sol.angle[1].unwrap())?.plus(sol.angle[2].unwrap())?;
        if sum != half_turn() {
            return None;
        }
    }
    if !consistent(&sol)? {
        return None;
    }
    // A non-special given angle never enters `sin_cos`; when the other
    // two angles came out special and sum correctly the branch stands,
    // but any side that needed the non-special sine stays unknown.
    Some(sol)
}

/// Whether the known parts can belong to one triangle: the sides close,
/// and every side agrees with the cosine law on the angle across from it.
/// `None` when an angle without an exact cosine leaves that unknown.
fn consistent(sol: &Solution) -> Option<bool> {
    let [Some(a), Some(b), Some(c)] = sol.side else { return Some(true) };
    let side = [a, b, c];
    for i in 0..3 {
        let (j, k) = ((i + 1) % 3, (i + 2) % 3);
        if alg_sign(side[j].plus(side[k])?.minus(side[i])?)? != AlgOrdering::Greater {
            return Some(false);
        }
        if let Some(angle) = sol.angle[i] {
            let (_, cos) = sin_cos(angle)?;
            let two = Algebraic::from_rat(Rational::from_int(2));
            let squares = side[j].times(side[j])?.plus(side[k].times(side[k])?)?;
            if squares.minus(two.times(side[j])?.times(side[k])?.times(cos)?)? != side[i].times(side[i])? {
                return Some(false);
            }
        }
    }
    Some(true)
}

/// Solves the stated numbers into every branch they allow.
fn solve(
    side_vals: &[Option<Algebraic>; 3],
    angle_vals: &[Option<Rational>; 3],
    given_angles: &[bool; 3],
    given_sides: &[bool; 3],
) -> Solve {
    let side_count = given_sides.iter().filter(|&&b| b).count();
    let angle_count = given_angles.iter().filter(|&&b| b).count();
    let mut base = Solution::blank();
    base.side = *side_vals;
    base.angle = *angle_vals;
    // Ambiguous SSA: two sides and the angle opposite one of them.
    if side_count == 2 && angle_count == 1 {
        let given_angle = (0..3).find(|&i| given_angles[i]).unwrap();
        let opposite_given = given_sides[given_angle];
        let included = !opposite_given
            && given_sides.iter().enumerate().all(|(i, &g)| g == (i != given_angle));
        if opposite_given && !included {
            let other = (0..3).find(|&i| i != given_angle && given_sides[i]).unwrap();
            let (sin_g, _) = match (base.side[given_angle], base.angle[given_angle]) {
                (Some(_), Some(ang)) => match sin_cos(ang) {
                    Some(sc) => sc,
                    None => return Solve::Grey,
                },
                _ => return Solve::Grey,
            };
            let opp_side = base.side[given_angle].unwrap();
            if opp_side.is_zero() {
                return Solve::Grey;
            }
            let other_side = base.side[other].unwrap();
            let sin_other = match other_side.times(sin_g).and_then(|n| n.over(opp_side)) {
                Some(v) => v,
                None => return Solve::Grey,
            };
            return match sin_other.minus(Algebraic::ONE).and_then(alg_sign) {
                Some(AlgOrdering::Greater) => Solve::Invalid,
                Some(AlgOrdering::Equal) => {
                    let mut branch = base;
                    branch.angle[other] = Some(Rational::new(1, 4).unwrap_or(Rational::ONE));
                    match derive(branch) {
                        Some(sol) => Solve::Branches(vec![sol]),
                        None => Solve::Invalid,
                    }
                }
                Some(AlgOrdering::Less) => {
                    let first = match inverted_turns(InvKind::Asin, sin_other) {
                        Some(v) => v,
                        None => return Solve::Grey,
                    };
                    let mut branches = Vec::new();
                    for cand in [first, half_turn().minus(first).unwrap_or(first)] {
                        // The second branch is the supplement; skip a
                        // duplicate when the angle is a right angle.
                        if cand == first && !branches.is_empty() {
                            continue;
                        }
                        let mut branch = base;
                        branch.angle[other] = Some(cand);
                        // A branch whose angles already fill the triangle is
                        // not one; any other that fails is only unknown.
                        let open = base.angle[given_angle]
                            .and_then(|given| half_turn().minus(given.plus(cand)?))
                            .is_none_or(|rest| rest.numer() > 0);
                        match derive(branch) {
                            Some(sol) => branches.push(sol),
                            None if open => return Solve::Grey,
                            None => {}
                        }
                    }
                    if branches.is_empty() {
                        Solve::Invalid
                    } else {
                        Solve::Branches(branches)
                    }
                }
                None => Solve::Grey,
            };
        }
    }
    match derive(base) {
        Some(sol) => Solve::Branches(vec![sol]),
        None => Solve::Invalid,
    }
}

fn is_triangle_given(line: &str) -> bool {
    let text = line.trim_start();
    let Some(rest) = text.strip_prefix("given") else {
        return false;
    };
    if !(rest.is_empty() || rest.chars().next().is_some_and(|c| c.is_whitespace())) {
        return false;
    }
    // The first assignment names a side or an angle; anything else
    // (`given f(x) = ...`) belongs to the givens lane.
    let first = rest.trim();
    let lhs = first.split('=').next().unwrap_or("").trim();
    let mut chars = lhs.chars();
    matches!(chars.next(), Some(c) if SIDES.contains(&c) || ANGLES.contains(&c)) && chars.next().is_none()
}

/// Reads one `given` line's assignments. `None` is not a triangle
/// given line at all; `Err` is a malformed one.
fn parse_triangle_given(line: &str) -> Option<Result<Vec<(usize, GivenVal)>, StepError>> {
    if !is_triangle_given(line) {
        return None;
    }
    let rest = line.trim_start()[5..].trim();
    if rest.is_empty() {
        return Some(Err(StepError::UnsupportedTriangle));
    }
    let mut out = Vec::new();
    for part in split_top_commas(rest) {
        let part = part.trim();
        if part.is_empty() {
            return Some(Err(StepError::UnsupportedTriangle));
        }
        let (lhs, rhs) = match split_exact_equality(part) {
            Some(pair) => pair,
            None => return Some(Err(StepError::UnsupportedTriangle)),
        };
        let name = lhs.trim();
        let value = rhs.trim();
        let mut chars = name.chars();
        let letter = match (chars.next(), chars.next()) {
            (Some(c), None) => c,
            _ => return Some(Err(StepError::UnsupportedTriangle)),
        };
        if let Some(i) = SIDES.iter().position(|&c| c == letter) {
            let side = match parse_algebraic_text(value) {
                Some(v) if alg_positive(v) => v,
                _ => return Some(Err(StepError::UnsupportedTriangle)),
            };
            out.push((i, GivenVal::Side(side)));
        } else if let Some(i) = ANGLES.iter().position(|&c| c == letter) {
            let turns = match parse_turns(value) {
                Some(t) if t.numer() > 0 && t.minus(half_turn()).is_some_and(|d| d.numer() < 0) => t,
                _ => return Some(Err(StepError::UnsupportedTriangle)),
            };
            out.push((i, GivenVal::Angle(turns)));
        } else {
            return Some(Err(StepError::UnsupportedTriangle));
        }
    }
    Some(Ok(out))
}

/// What a claim line asks about.
#[derive(Clone, Copy)]
enum Target {
    Side(usize),
    SideSq(usize),
    Angle(usize),
    Area,
    /// 0 sin, 1 cos, 2 tan of the indexed angle.
    Ratio(u8, usize),
}

fn parse_claim_target(lhs: &str) -> Option<Target> {
    let text = lhs.trim();
    let lower = text.to_ascii_lowercase();
    if lower == "area" {
        return Some(Target::Area);
    }
    let compact: String = lower.chars().filter(|c| !c.is_whitespace()).collect();
    for (kind, word) in [(0u8, "sin"), (1, "cos"), (2, "tan")] {
        if let Some(inner) = compact.strip_prefix(word).and_then(|r| r.strip_prefix('(')).and_then(|r| r.strip_suffix(')')) {
            let idx = match inner {
                "a" => 0,
                "b" => 1,
                "c" => 2,
                _ => return None,
            };
            return Some(Target::Ratio(kind, idx));
        }
    }
    let original = text;
    let mut chars = original.chars();
    match (chars.next(), chars.next(), chars.next()) {
        (Some(c), None, _) if SIDES.iter().position(|&s| s == c).is_some() => {
            Some(Target::Side(SIDES.iter().position(|&s| s == c).unwrap()))
        }
        (Some(c), None, _) if ANGLES.iter().position(|&s| s == c).is_some() => {
            Some(Target::Angle(ANGLES.iter().position(|&s| s == c).unwrap()))
        }
        (Some(c), Some('^'), Some('2')) if chars.next().is_none() => {
            SIDES.iter().position(|&s| s == c).map(Target::SideSq)
        }
        _ => None,
    }
}

/// Splits a claim line into its target and written value.
fn parse_claim(line: &str) -> Option<(Target, String)> {
    let (lhs, rhs) = split_exact_equality(line.trim())?;
    let target = parse_claim_target(lhs)?;
    Some((target, rhs.trim().to_string()))
}

fn angle_text(turns: Rational) -> String {
    // Whole degrees read naturally; everything else is a multiple of pi.
    let degrees = turns.times(Rational::from_int(360));
    if let Some(deg) = degrees {
        if deg.denom() == 1 {
            return format!("{}\u{00B0}", deg.numer());
        }
    }
    let coeff = turns.times(Rational::from_int(2)).unwrap_or(turns);
    if coeff == Rational::ONE {
        return "pi".to_string();
    }
    if coeff.numer() == 1 && coeff.denom() == 1 {
        return "pi".to_string();
    }
    format!("{}pi", rational_text_pub(coeff))
}

fn rational_text_pub(q: Rational) -> String {
    if q.denom() == 1 {
        q.numer().to_string()
    } else {
        format!("{}/{}", q.numer(), q.denom())
    }
}

/// One branch's exact value for a target, in the shape claims use.
enum Actual {
    Alg(Algebraic),
    Turns(Rational),
}

fn actual_value(sol: &Solution, target: Target) -> Option<Actual> {
    match target {
        Target::Side(i) => sol.side[i].map(Actual::Alg),
        Target::SideSq(i) => sol.side_sq[i].map(Actual::Alg),
        Target::Angle(i) => sol.angle[i].map(Actual::Turns),
        Target::Area => {
            // 1/2 * a * b * sin(C) for any included pair, else Heron.
            for i in 0..3 {
                let (j, k) = ((i + 1) % 3, (i + 2) % 3);
                if let (Some(sj), Some(sk), Some(ang)) = (sol.side[j], sol.side[k], sol.angle[i]) {
                    let (sin, _) = sin_cos(ang)?;
                    let area = sj
                        .times(sk)?
                        .times(sin)?
                        .over(Algebraic::from_rat(Rational::from_int(2)))?;
                    return Some(Actual::Alg(area));
                }
            }
            if let (Some(a), Some(b), Some(c)) = (sol.side[0], sol.side[1], sol.side[2]) {
                let half = a.plus(b)?.plus(c)?;
                let s = half.over(Algebraic::from_rat(Rational::from_int(2)))?;
                let radicand = s
                    .times(s.minus(a)?)?
                    .times(s.minus(b)?)?
                    .times(s.minus(c)?)?;
                return radicand.rational().and_then(Algebraic::sqrt_rational).map(Actual::Alg);
            }
            None
        }
        Target::Ratio(kind, i) => {
            if let Some(ang) = sol.angle[i] {
                let (sin, cos) = sin_cos(ang)?;
                return Some(match kind {
                    0 => Actual::Alg(sin),
                    1 => Actual::Alg(cos),
                    _ => {
                        if cos.is_zero() {
                            return None;
                        }
                        Actual::Alg(sin.over(cos)?)
                    }
                });
            }
            // Right triangle with the right angle at `k`.
            let right = (0..3).find(|&k| sol.angle[k] == Some(Rational::new(1, 4).unwrap_or(Rational::ONE)));
            if let Some(k) = right {
                if i == k {
                    return None;
                }
                let hyp = sol.side[k]?;
                let third = 3 - i - k;
                let value = match kind {
                    0 => sol.side[i]?,
                    1 => sol.side[third]?,
                    _ => {
                        let opp = sol.side[i]?;
                        let adj = sol.side[third]?;
                        if adj.is_zero() {
                            return None;
                        }
                        opp.over(adj)?
                    }
                };
                if kind == 2 {
                    return Some(Actual::Alg(value));
                }
                if hyp.is_zero() {
                    return None;
                }
                return value.over(hyp).map(Actual::Alg);
            }
            None
        }
    }
}

fn actual_text(actual: &Actual) -> String {
    match actual {
        Actual::Alg(a) => a.display(),
        Actual::Turns(t) => angle_text(*t),
    }
}

/// Compares a written claim against one branch's exact value.
/// `None` is incomparable in the exact shapes available.
fn compare_claim(target: Target, claimed_surd: Option<Surd>, claimed_turns: Option<Rational>, actual: &Actual) -> Option<bool> {
    match target {
        Target::Angle(_) => match (claimed_turns, actual) {
            (Some(c), Actual::Turns(t)) => Some(c == *t),
            _ => None,
        },
        _ => {
            let claimed = claimed_surd?;
            match actual {
                Actual::Turns(_) => None,
                Actual::Alg(a) => {
                    if let Some(s) = alg_to_surd(*a) {
                        Some(s == claimed)
                    } else {
                        surd_to_alg(claimed).map(|ca| ca == *a)
                    }
                }
            }
        }
    }
}

/// The numbers stated in one box, scoping every triangle claim in it.
/// Rebuilt per derivation and never cached, like the other scopes.
pub struct TriangleScope {
    side_vals: [Option<Algebraic>; 3],
    angle_vals: [Option<Rational>; 3],
    given_sides: [bool; 3],
    given_angles: [bool; 3],
    given_lines: Vec<usize>,
    given_shape: Vec<bool>,
    bad_lines: Vec<bool>,
    has: bool,
}

impl TriangleScope {
    pub fn new(lines: &[&str]) -> TriangleScope {
        let mut scope = TriangleScope {
            side_vals: [None, None, None],
            angle_vals: [None, None, None],
            given_sides: [false; 3],
            given_angles: [false; 3],
            given_lines: Vec::new(),
            given_shape: lines.iter().map(|l| is_triangle_given(l)).collect(),
            bad_lines: vec![false; lines.len()],
            has: false,
        };
        for (i, line) in lines.iter().enumerate() {
            match parse_triangle_given(line) {
                None => {}
                Some(Err(_)) => {
                    scope.has = true;
                    scope.bad_lines[i] = true;
                }
                Some(Ok(assignments)) => {
                    scope.has = true;
                    scope.given_lines.push(i);
                    for (index, value) in assignments {
                        match value {
                            GivenVal::Side(v) => {
                                if let Some(prev) = scope.side_vals[index] {
                                    if prev != v {
                                        scope.bad_lines[i] = true;
                                    }
                                }
                                scope.side_vals[index] = Some(v);
                                scope.given_sides[index] = true;
                            }
                            GivenVal::Angle(v) => {
                                if let Some(prev) = scope.angle_vals[index] {
                                    if prev != v {
                                        scope.bad_lines[i] = true;
                                    }
                                }
                                scope.angle_vals[index] = Some(v);
                                scope.given_angles[index] = true;
                            }
                        }
                    }
                }
            }
        }
        scope
    }

    /// Whether this box states any triangle numbers.
    pub fn has_givens(&self) -> bool {
        self.has
    }

    /// Whether line `at` opens with `given` in the triangle shape.
    pub fn is_given_line(&self, at: usize) -> bool {
        self.given_shape.get(at).copied().unwrap_or(false)
    }

    /// The error a malformed or conflicting `given` line earns.
    pub fn given_error(&self, at: usize) -> Option<StepError> {
        if self.bad_lines.get(at).copied().unwrap_or(false) {
            Some(StepError::UnsupportedTriangle)
        } else {
            None
        }
    }

    /// The `given` line indices a claim in this box depends on.
    pub fn claim_given_lines(&self, line: &str) -> Vec<usize> {
        if self.claims_line(line) {
            self.given_lines.clone()
        } else {
            Vec::new()
        }
    }

    /// Whether a line is a triangle claim this scope can judge.
    pub fn claims_line(&self, line: &str) -> bool {
        self.has && parse_claim(line).is_some()
    }

    /// Judges one claim line against the stated numbers.
    pub fn check(&self, line: &str) -> Result<MethodCheck, StepError> {
        let (target, rhs) = parse_claim(line).ok_or(StepError::UnsupportedTriangle)?;
        if self.bad_lines.iter().any(|&b| b) || !self.has {
            return Err(StepError::UnsupportedTriangle);
        }
        let branches = match solve(&self.side_vals, &self.angle_vals, &self.given_angles, &self.given_sides) {
            Solve::Branches(b) if !b.is_empty() => b,
            _ => return Err(StepError::UnsupportedTriangle),
        };
        let (claimed_surd, claimed_turns) = match target {
            Target::Angle(_) => {
                let turns = parse_turns(&rhs).ok_or(StepError::UnsupportedTriangle)?;
                if turns.numer() <= 0 {
                    return Err(StepError::UnsupportedTriangle);
                }
                (None, Some(turns))
            }
            _ => (Some(parse_surd_text(&rhs).ok_or(StepError::UnsupportedTriangle)?), None),
        };
        let mut verdicts: Vec<Option<bool>> = Vec::new();
        let mut actuals: Vec<Actual> = Vec::new();
        for sol in &branches {
            match actual_value(sol, target) {
                Some(actual) => {
                    verdicts.push(compare_claim(target, claimed_surd, claimed_turns, &actual));
                    actuals.push(actual);
                }
                None => {
                    verdicts.push(None);
                }
            }
        }
        let determined: Vec<bool> = verdicts.iter().filter_map(|&v| v).collect();
        if determined.is_empty() {
            return Err(StepError::UnsupportedTriangle);
        }
        if determined.iter().any(|&v| v) {
            if verdicts.iter().all(|&v| v == Some(true)) {
                return Ok(MethodCheck::Right);
            }
            return Err(StepError::UnsupportedTriangle);
        }
        if verdicts.iter().any(|&v| v.is_none()) {
            // Another branch is undetermined: the claim may hold there.
            return Err(StepError::UnsupportedTriangle);
        }
        let claimed_text = match target {
            Target::Angle(_) => angle_text(claimed_turns.unwrap()),
            _ => claimed_surd.unwrap().written(),
        };
        let mut texts: Vec<String> = Vec::new();
        for actual in &actuals {
            let text = actual_text(actual);
            if !texts.contains(&text) {
                texts.push(text);
            }
        }
        let name = match target {
            Target::Side(i) => SIDES[i].to_string(),
            Target::SideSq(i) => format!("{}\u{005e}2", SIDES[i]),
            Target::Angle(i) => ANGLES[i].to_string(),
            Target::Area => "area".to_string(),
            Target::Ratio(kind, i) => {
                format!("{}({})", ["sin", "cos", "tan"][kind as usize], ANGLES[i])
            }
        };
        Ok(MethodCheck::Wrong {
            evidence: IntegralEvidence::Precalc(PrecalcEvidence::TriangleValue {
                name,
                actual: texts.join(" or "),
                claimed: claimed_text,
            }),
        })
    }
}

/// Whether a line opens a triangle `given` in this box shape. Free
/// helper for routing guards that have no scope at hand.
pub(super) fn is_given_shape(line: &str) -> bool {
    is_triangle_given(line)
}
