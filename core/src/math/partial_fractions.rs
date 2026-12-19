//! Multi-step partial-fraction decomposition derivations, checked exactly.
//!
//! Students solve partial fractions over several lines:
//!
//! ```text
//! 1/(x^2 - 1) = A/(x - 1) + B/(x + 1)
//! 1 = A(x + 1) + B(x - 1)
//! 1 = (A + B)x + (A - B)
//! A + B = 0
//! A - B = 1
//! A = 1/2
//! B = -1/2
//! 1/(x^2 - 1) = 1/(2(x - 1)) - 1/(2(x + 1))
//! ```
//!
//! Every expression in such a derivation is affine in at most three parameter
//! letters (`A`, `B`, `C`, ...) with coefficients that are exact rational
//! functions of `x`: `f_0(x) + sum_j f_j(x) * p_j`. Clearing denominators
//! gives an exact polynomial identity in `x`, whose coefficients form an exact
//! linear system in the parameters. Every comparison is exact — zero floats,
//! zero sampling, zero guessing.

use super::*;

const MAX_PARAMS: usize = 3;
const MAX_DEPTH: u8 = 48;

/// An affine expression `base + sum_j coeffs[j] * params[j]` over `Q(x)`.
#[derive(Clone, Debug)]
struct Affine {
    base: RationalFunction,
    coeffs: Vec<RationalFunction>,
}

impl Affine {
    fn rf(val: RationalFunction, n: usize) -> Self {
        Affine {
            base: val,
            coeffs: vec![RationalFunction::constant(Rational::ZERO); n],
        }
    }

    fn param(idx: usize, n: usize) -> Self {
        let mut coeffs = vec![RationalFunction::constant(Rational::ZERO); n];
        coeffs[idx] = RationalFunction::constant(Rational::ONE);
        Affine {
            base: RationalFunction::constant(Rational::ZERO),
            coeffs,
        }
    }

    fn as_scalar(&self) -> Option<&RationalFunction> {
        self.coeffs.iter().all(rf_is_zero).then_some(&self.base)
    }

    fn add(&self, o: &Self, sub: bool) -> Result<Self, StepError> {
        let base = self.base.add(&o.base, sub).map_err(StepError::Canon)?;
        let mut coeffs = Vec::with_capacity(self.coeffs.len());
        for (a, b) in self.coeffs.iter().zip(&o.coeffs) {
            coeffs.push(a.add(b, sub).map_err(StepError::Canon)?);
        }
        Ok(Affine { base, coeffs })
    }

    fn neg(&self) -> Result<Self, StepError> {
        let zero = RationalFunction::constant(Rational::ZERO);
        let base = zero.add(&self.base, true).map_err(StepError::Canon)?;
        let mut coeffs = Vec::with_capacity(self.coeffs.len());
        for c in &self.coeffs {
            coeffs.push(zero.add(c, true).map_err(StepError::Canon)?);
        }
        Ok(Affine { base, coeffs })
    }

    fn mul(&self, o: &Self) -> Result<Self, StepError> {
        if let Some(s) = self.as_scalar() {
            return Ok(Affine {
                base: s.mul(&o.base).map_err(StepError::Canon)?,
                coeffs: o
                    .coeffs
                    .iter()
                    .map(|c| s.mul(c).map_err(StepError::Canon))
                    .collect::<Result<_, _>>()?,
            });
        }
        if let Some(s) = o.as_scalar() {
            return Ok(Affine {
                base: self.base.mul(s).map_err(StepError::Canon)?,
                coeffs: self
                    .coeffs
                    .iter()
                    .map(|c| c.mul(s).map_err(StepError::Canon))
                    .collect::<Result<_, _>>()?,
            });
        }
        Err(StepError::NotLinearOrQuadratic)
    }

    fn div(&self, o: &Self) -> Result<Self, StepError> {
        let Some(den) = o.as_scalar() else {
            return Err(StepError::NotLinearOrQuadratic);
        };
        if rf_is_zero(den) {
            return Err(StepError::Canon(CanonError::ZeroDivisor));
        }
        Ok(Affine {
            base: self.base.div(den).map_err(StepError::Canon)?,
            coeffs: self
                .coeffs
                .iter()
                .map(|c| c.div(den).map_err(StepError::Canon))
                .collect::<Result<_, _>>()?,
        })
    }

    fn pow(&self, by: i32) -> Result<Self, StepError> {
        if let Some(s) = self.as_scalar() {
            return Ok(Affine::rf(s.pow(by).map_err(StepError::Canon)?, self.coeffs.len()));
        }
        if by == 1 {
            return Ok(self.clone());
        }
        Err(StepError::NotLinearOrQuadratic)
    }
}

fn rf_is_zero(rf: &RationalFunction) -> bool {
    rf.numerator.is_zero()
}

/// Cleared-denominator polynomial identity `base(x) + sum_j coeffs[j](x)*params[j] = 0`.
#[derive(Clone, Debug)]
pub(crate) struct PartialContext {
    params: Vec<char>,
    lhs_orig: RationalFunction,
    base: Polynomial,
    coeffs: Vec<Polynomial>,
}

impl PartialContext {
    pub(crate) fn params(&self) -> &[char] {
        &self.params
    }

    /// Carries forward the original rational LHS across cleared-denominator
    /// rewrite steps so the final parameter-free decomposition still checks
    /// against the expression being decomposed.
    pub(crate) fn preserve_origin(&mut self, origin: &PartialContext) {
        self.lhs_orig = origin.lhs_orig.clone();
    }

    /// True if `other` is the exact same polynomial identity up to a nonzero
    /// constant rational multiple (e.g. clearing denominators or expanding).
    pub(crate) fn same_identity(&self, other: &PartialContext) -> Result<bool, StepError> {
        if self.params != other.params {
            return Ok(false);
        }
        let pairs: Vec<(&Polynomial, &Polynomial)> = std::iter::once((&self.base, &other.base))
            .chain(self.coeffs.iter().zip(&other.coeffs))
            .collect();
        // Find the first nonzero pair to establish the exact constant scale.
        let Some(&(ref_a, ref_b)) = pairs.iter().find(|(a, b)| !a.is_zero() || !b.is_zero()) else {
            return Ok(true);
        };
        if ref_a.is_zero() || ref_b.is_zero() {
            return Ok(false);
        }
        // Check that ref_a / ref_b is a constant rational.
        if !proportional(ref_a, ref_b).map_err(StepError::Canon)? {
            return Ok(false);
        }
        for (a, b) in pairs {
            let lhs = a.mul(ref_b).map_err(StepError::Canon)?;
            let rhs = b.mul(ref_a).map_err(StepError::Canon)?;
            if lhs != rhs {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Builds the exact linear system obtained by equating each `x^k`
    /// coefficient of `base(x) + sum_j coeffs[j](x)*p_j` to zero.
    /// Returns `None` if the system is inconsistent (e.g. an invalid ansatz).
    fn coeff_system(&self) -> Result<Option<crate::system::System>, StepError> {
        let max_deg = std::iter::once(&self.base)
            .chain(self.coeffs.iter())
            .filter_map(Polynomial::degree)
            .max()
            .unwrap_or(0);
        let mut rows = Vec::new();
        for k in 0..=max_deg {
            let mut row: Vec<Rational> = self.coeffs.iter().map(|p| p.coeff(k)).collect();
            let rhs = self.base.coeff(k).negated().ok_or(StepError::Overflow)?;
            if row.iter().all(|v| v.is_zero()) && rhs.is_zero() {
                continue;
            }
            row.push(rhs);
            rows.push(row);
        }
        if rows.is_empty() {
            return Ok(None);
        }
        let sys = crate::system::from_rows(&self.params, rows)?;
        if sys.is_inconsistent() {
            return Ok(None);
        }
        Ok(Some(sys))
    }

    /// Checks a coefficient-matching or cover-up equation written only in
    /// the parameters (e.g. `A + B = 0`, `1 = 2A`, `A = 1/2`).
    pub(crate) fn check_param_line(&self, line: &str) -> Option<Step> {
        let line_sys = crate::system::over_any(line, &self.params).ok()?;
        let sys = self.coeff_system().ok()??;
        match crate::system::entails(&sys, &line_sys).ok()? {
            None => Some(Step::Right),
            Some(witness) => Some(Step::Wrong {
                counterexample: Counterexample::point(witness),
            }),
        }
    }

    /// Checks a final parameter-free partial-fraction line
    /// (`1/(x^2 - 1) = 1/(2(x - 1)) - 1/(2(x + 1))`) against this context's
    /// original LHS and exact rational equality (including domain roots).
    pub(crate) fn check_final_line(&self, line: &str) -> Option<Step> {
        let (left_s, right_s) = split_exact_equality(line)?;
        let left_e = parse(left_s.trim()).ok()?;
        let right_e = parse(right_s.trim()).ok()?;
        if left_e.has_special() || right_e.has_special() {
            return None;
        }
        let left_rf = RationalFunction::from_expr(&left_e).ok()?;
        let _right_rf = RationalFunction::from_expr(&right_e).ok()?;
        // Verify LHS agrees with the original rational function being decomposed.
        let orig_cross = self
            .lhs_orig
            .numerator
            .mul(&left_rf.denominator)
            .ok()?
            .sub(&left_rf.numerator.mul(&self.lhs_orig.denominator).ok()?)
            .ok()?;
        if !orig_cross.is_zero() {
            return None;
        }
        match check_function_expressions(&left_e, &right_e).ok()? {
            Step::Right => Some(Step::Right),
            Step::Wrong { counterexample } => Some(Step::Wrong { counterexample }),
            Step::Unsupported(_) => None,
        }
    }
}

/// Detects whether a line looks like a parametric partial-fraction equation:
/// contains `x` and 1..=3 standalone parameter letters (e.g. `A, B, C`), with
/// a single top-level `=`. Returns the sorted parameter list.
pub(crate) fn detect_params(line: &str) -> Option<Vec<char>> {
    let text = line.trim();
    if text.len() > MAX_LINE_BYTES || !text.contains('=') {
        return None;
    }
    if text.contains("partial fractions ")
        || text.contains("quotient of ")
        || text.contains("given ")
        || text.contains("data")
        || text.contains("lim")
        || text.contains("int")
        || text.contains("sum")
        || text.contains("sin")
        || text.contains("cos")
        || text.contains("tan")
        || text.contains("log")
        || text.contains("ln")
        || text.contains("sqrt")
        || text.contains(" and ")
        || text.contains(" or ")
    {
        return None;
    }
    let bytes = text.as_bytes();
    let mut has_x = false;
    let mut params = Vec::new();
    for (i, &b) in bytes.iter().enumerate() {
        let c = b as char;
        if !c.is_ascii_alphabetic() {
            continue;
        }
        // Standalone uppercase letters A..=Z (except E, I) are parameters;
        // adjacent letters like `Ax` or `AB` or `Bx` are allowed only when
        // each uppercase letter is a single parameter token.
        if c == 'x' {
            has_x = true;
            continue;
        }
        if c.is_ascii_uppercase() && !matches!(c, 'E' | 'I') {
            if !params.contains(&c) {
                params.push(c);
            }
        } else {
            // Lowercase letter other than 'x' (e.g. 'y', 'a', prose words):
            // avoid claiming ordinary equations or prose.
            let _ = i;
            return None;
        }
    }
    if !has_x || params.is_empty() || params.len() > MAX_PARAMS {
        return None;
    }
    params.sort_unstable();
    Some(params)
}

/// Parses a parametric partial-fraction equation over `params` (or discovers
/// them when `fixed_params` is `None`). Returns `None` if the line isn't one.
pub(crate) fn parse_context(line: &str, fixed_params: Option<&[char]>) -> Option<PartialContext> {
    let params = match fixed_params {
        Some(p) => {
            let detected = detect_params(line)?;
            if detected.iter().any(|c| !p.contains(c)) {
                return None;
            }
            p.to_vec()
        }
        None => detect_params(line)?,
    };
    let (left_s, right_s) = split_exact_equality(line.trim())?;
    let lhs = parse_affine(left_s.trim(), &params).ok()?;
    let rhs = parse_affine(right_s.trim(), &params).ok()?;
    let diff = lhs.add(&rhs, true).ok()?;
    let (base, coeffs) = clear_denominators(&diff).ok()?;
    Some(PartialContext {
        params,
        lhs_orig: lhs.base,
        base,
        coeffs,
    })
}

/// Clears denominators from `diff = base + sum_j coeffs[j]*p_j` using exact
/// polynomial LCMs, then divides out any common polynomial factor across
/// `(base, coeffs)` so unreduced `RationalFunction::add` denominators cancel
/// cleanly.
fn clear_denominators(diff: &Affine) -> Result<(Polynomial, Vec<Polynomial>), StepError> {
    let mut lcm = Polynomial::constant(Rational::ONE);
    for rf in std::iter::once(&diff.base).chain(diff.coeffs.iter()) {
        if rf.numerator.is_zero() {
            continue;
        }
        let g = lcm.gcd_poly(&rf.denominator).map_err(StepError::Canon)?;
        let part = rf.denominator.div_exact(&g).map_err(StepError::Canon)?;
        lcm = lcm.mul(&part).map_err(StepError::Canon)?;
    }
    let scale = |rf: &RationalFunction| -> Result<Polynomial, StepError> {
        if rf.numerator.is_zero() {
            return Ok(Polynomial::constant(Rational::ZERO));
        }
        let factor = lcm.div_exact(&rf.denominator).map_err(StepError::Canon)?;
        rf.numerator.mul(&factor).map_err(StepError::Canon)
    };
    let mut base = scale(&diff.base)?;
    let mut coeffs = diff
        .coeffs
        .iter()
        .map(scale)
        .collect::<Result<Vec<_>, _>>()?;
    let mut common = base.clone();
    for c in &coeffs {
        common = common.gcd_poly(c).map_err(StepError::Canon)?;
    }
    if common.degree().unwrap_or(0) > 0 {
        base = base.div_exact(&common).map_err(StepError::Canon)?;
        for c in &mut coeffs {
            *c = c.div_exact(&common).map_err(StepError::Canon)?;
        }
    }
    Ok((base, coeffs))
}

struct Parser<'a> {
    s: Vec<char>,
    at: usize,
    deep: u8,
    params: &'a [char],
}

fn parse_affine(text: &str, params: &[char]) -> Result<Affine, StepError> {
    let mut p = Parser {
        s: text.chars().collect(),
        at: 0,
        deep: 0,
        params,
    };
    p.space();
    if p.peek().is_none() {
        return Err(StepError::Parse(ParseError::Empty));
    }
    let out = p.expr()?;
    p.space();
    if p.peek().is_some() {
        return Err(StepError::Parse(ParseError::Unexpected(p.peek().unwrap())));
    }
    Ok(out)
}

impl Parser<'_> {
    fn peek(&self) -> Option<char> {
        self.s.get(self.at).copied()
    }

    fn space(&mut self) {
        while self.peek().is_some_and(char::is_whitespace) {
            self.at += 1;
        }
    }

    fn eat(&mut self, c: char) -> bool {
        if self.peek() == Some(c) {
            self.at += 1;
            true
        } else {
            false
        }
    }

    fn enter(&mut self) -> Result<(), StepError> {
        self.deep = self.deep.checked_add(1).ok_or(StepError::Parse(ParseError::TooDeep))?;
        if self.deep > MAX_DEPTH {
            return Err(StepError::Parse(ParseError::TooDeep));
        }
        Ok(())
    }

    fn leave(&mut self) {
        self.deep = self.deep.saturating_sub(1);
    }

    fn expr(&mut self) -> Result<Affine, StepError> {
        let mut left = self.term()?;
        loop {
            self.space();
            match self.peek() {
                Some('+') => {
                    self.at += 1;
                    left = left.add(&self.term()?, false)?;
                }
                Some(c) if "-−–".contains(c) => {
                    self.at += 1;
                    left = left.add(&self.term()?, true)?;
                }
                _ => return Ok(left),
            }
        }
    }

    fn term(&mut self) -> Result<Affine, StepError> {
        let mut left = self.unary()?;
        loop {
            self.space();
            match self.peek() {
                Some(c) if "*×·".contains(c) => {
                    self.at += 1;
                    left = left.mul(&self.unary()?)?;
                }
                Some(c) if "/÷".contains(c) => {
                    self.at += 1;
                    left = left.div(&self.unary()?)?;
                }
                Some(c)
                    if c == '('
                        || c == 'x'
                        || self.params.contains(&c)
                        || c.is_ascii_digit() =>
                {
                    left = left.mul(&self.unary()?)?;
                }
                _ => return Ok(left),
            }
        }
    }

    fn unary(&mut self) -> Result<Affine, StepError> {
        self.enter()?;
        self.space();
        let out = match self.peek() {
            Some('+') => {
                self.at += 1;
                self.unary()
            }
            Some(c) if "-−–".contains(c) => {
                self.at += 1;
                self.unary()?.neg()
            }
            _ => self.power(),
        };
        self.leave();
        out
    }

    fn power(&mut self) -> Result<Affine, StepError> {
        let base = self.primary()?;
        self.space();
        if self.eat('^') {
            self.space();
            let neg = if self.peek().is_some_and(|c| "-−–".contains(c)) {
                self.at += 1;
                self.space();
                true
            } else {
                false
            };
            let braced = self.eat('(');
            let mut val: i32 = 0;
            let mut any = false;
            while let Some(c) = self.peek().filter(char::is_ascii_digit) {
                any = true;
                val = val
                    .checked_mul(10)
                    .and_then(|v| v.checked_add((c as u8 - b'0') as i32))
                    .ok_or(StepError::Overflow)?;
                self.at += 1;
            }
            if !any || (braced && !self.eat(')')) {
                return Err(StepError::Parse(ParseError::UnexpectedEnd));
            }
            let exp = if neg { -val } else { val };
            base.pow(exp)
        } else {
            Ok(base)
        }
    }

    fn primary(&mut self) -> Result<Affine, StepError> {
        self.space();
        let n = self.params.len();
        if self.eat('(') {
            let inner = self.expr()?;
            self.space();
            if !self.eat(')') {
                return Err(StepError::Parse(ParseError::UnexpectedEnd));
            }
            return Ok(inner);
        }
        if self.eat('x') {
            return Ok(Affine::rf(RationalFunction::variable(), n));
        }
        if let Some(c) = self.peek() {
            if let Some(idx) = self.params.iter().position(|&p| p == c) {
                self.at += 1;
                return Ok(Affine::param(idx, n));
            }
            if c.is_ascii_digit() || c == '.' {
                return self.number(n);
            }
            return Err(StepError::Parse(ParseError::Unexpected(c)));
        }
        Err(StepError::Parse(ParseError::UnexpectedEnd))
    }

    fn number(&mut self, n: usize) -> Result<Affine, StepError> {
        let (mut num, mut den) = (0i128, 1i128);
        let mut dot = false;
        let mut digits = 0;
        while let Some(c) = self.peek() {
            match c {
                '0'..='9' => {
                    num = num
                        .checked_mul(10)
                        .and_then(|v| v.checked_add((c as u8 - b'0') as i128))
                        .ok_or(StepError::Overflow)?;
                    if dot {
                        den = den.checked_mul(10).ok_or(StepError::Overflow)?;
                    }
                    digits += 1;
                    self.at += 1;
                }
                '.' if !dot => {
                    dot = true;
                    self.at += 1;
                }
                _ => break,
            }
        }
        if digits == 0 {
            return Err(StepError::Parse(ParseError::Unexpected('.')));
        }
        let r = Rational::new(num, den).ok_or(StepError::Overflow)?;
        Ok(Affine::rf(RationalFunction::constant(r), n))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn multi_step_partial_fraction_derivation_verifies_every_step() {
        let ctx = parse_context("1/(x^2 - 1) = A/(x - 1) + B/(x + 1)", None)
            .expect("setup parses");
        let step1 = parse_context("1 = A(x + 1) + B(x - 1)", Some(ctx.params())).unwrap();
        let step2 = parse_context("1 = (A + B)x + (A - B)", Some(ctx.params())).unwrap();
        let bad = parse_context("1 = A(x + 1) - B(x - 1)", Some(ctx.params())).unwrap();
        assert!(ctx.same_identity(&step1).unwrap());
        assert!(ctx.same_identity(&step2).unwrap());
        assert!(!ctx.same_identity(&bad).unwrap());
        assert_eq!(ctx.check_param_line("A + B = 0"), Some(Step::Right));
        assert_eq!(ctx.check_param_line("A - B = 1"), Some(Step::Right));
        assert_eq!(ctx.check_param_line("1 = 2A"), Some(Step::Right));
        assert_eq!(ctx.check_param_line("A = 1/2"), Some(Step::Right));
        assert_eq!(ctx.check_param_line("B = -1/2"), Some(Step::Right));
        assert!(matches!(ctx.check_param_line("A = -1/2"), Some(Step::Wrong { .. })));
        assert!(matches!(ctx.check_param_line("A - B = -1"), Some(Step::Wrong { .. })));
        assert_eq!(
            ctx.check_final_line("1/(x^2 - 1) = 1/(2(x - 1)) - 1/(2(x + 1))"),
            Some(Step::Right)
        );
        assert!(matches!(
            ctx.check_final_line("1/(x^2 - 1) = 1/(2(x - 1)) + 1/(2(x + 1))"),
            Some(Step::Wrong { .. })
        ));
    }

    #[test]
    fn three_parameter_repeated_and_quadratic_partial_fractions() {
        let ctx = parse_context("(x + 1)/(x*(x^2 + 1)) = A/x + (Bx + C)/(x^2 + 1)", None)
            .expect("setup parses");
        let cleared = parse_context("x + 1 = A(x^2 + 1) + (Bx + C)x", Some(ctx.params())).unwrap();
        assert!(ctx.same_identity(&cleared).unwrap());
        assert_eq!(ctx.check_param_line("A + B = 0"), Some(Step::Right));
        assert_eq!(ctx.check_param_line("C = 1"), Some(Step::Right));
        assert_eq!(ctx.check_param_line("A = 1"), Some(Step::Right));
        assert_eq!(ctx.check_param_line("B = -1"), Some(Step::Right));
        assert!(matches!(ctx.check_param_line("B = 1"), Some(Step::Wrong { .. })));
        assert_eq!(
            ctx.check_final_line("(x + 1)/(x*(x^2 + 1)) = 1/x + (-x + 1)/(x^2 + 1)"),
            Some(Step::Right)
        );
    }

    #[test]
    fn inconsistent_ansatz_does_not_prove_arbitrary_param_lines() {
        let ctx = parse_context("1/(x^2 - 1) = A/(x - 1)", None).expect("parses");
        // No constant A satisfies 1 = A(x+1), so coeff_system must refuse.
        assert_eq!(ctx.check_param_line("A = 99"), None);
    }
}
