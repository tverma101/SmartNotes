use super::*;
use std::cmp::Ordering;

/// The mixed rational-and-trigonometric calculus lane. A canonical form is a
/// rational function whose coefficients are polynomials in `x` and in
/// `sin(x)`, `cos(x)`, reduced by `cos² = 1 - sin²`, optionally times powers
/// of one inverse-trigonometric atom and one square-root atom. Every rule is
/// symbolic and exact; a form outside the bounds is refused, never sampled.
/// The highest supported degree in `x` or in `sin(x)`, counting the constant
/// term, and the highest supported power of an inverse atom.
const MAX_LEN: usize = 17;
const MAX_INV_POW: usize = 6;

/// A polynomial in `x` with exact algebraic coefficients, from the constant
/// term up. The zero polynomial is the empty vector.
type XPoly = Vec<Algebraic>;

fn x_trim(mut values: XPoly) -> XPoly {
    while values.last().is_some_and(|value| value.is_zero()) {
        values.pop();
    }
    values
}

fn x_const(value: Algebraic) -> XPoly {
    x_trim(vec![value])
}

fn x_add(a: &XPoly, b: &XPoly) -> Result<XPoly, StepError> {
    let len = a.len().max(b.len());
    if len > MAX_LEN {
        return Err(StepError::UnsupportedDerivative);
    }
    let mut out = Vec::with_capacity(len);
    for i in 0..len {
        let left = a.get(i).copied().unwrap_or(Algebraic::ZERO);
        let right = b.get(i).copied().unwrap_or(Algebraic::ZERO);
        out.push(left.add(right).ok_or(StepError::Overflow)?);
    }
    Ok(x_trim(out))
}

fn x_neg(a: &XPoly) -> Result<XPoly, StepError> {
    a.iter()
        .map(|value| value.neg().ok_or(StepError::Overflow))
        .collect::<Result<XPoly, _>>()
        .map(x_trim)
}

fn x_mul(a: &XPoly, b: &XPoly) -> Result<XPoly, StepError> {
    if a.is_empty() || b.is_empty() {
        return Ok(Vec::new());
    }
    let len = a.len() + b.len() - 1;
    if len > MAX_LEN {
        return Err(StepError::UnsupportedDerivative);
    }
    let mut out = vec![Algebraic::ZERO; len];
    for (i, left) in a.iter().enumerate() {
        for (j, right) in b.iter().enumerate() {
            let term = left.mul(*right).ok_or(StepError::Overflow)?;
            out[i + j] = out[i + j].add(term).ok_or(StepError::Overflow)?;
        }
    }
    Ok(x_trim(out))
}

fn x_scale(a: &XPoly, factor: Algebraic) -> Result<XPoly, StepError> {
    a.iter()
        .map(|value| value.mul(factor).ok_or(StepError::Overflow))
        .collect::<Result<XPoly, _>>()
        .map(x_trim)
}

/// The exact derivative with respect to `x`.
fn x_derivative(a: &XPoly) -> Result<XPoly, StepError> {
    if a.len() < 2 {
        return Ok(Vec::new());
    }
    let mut out = Vec::with_capacity(a.len() - 1);
    for (power, value) in a.iter().enumerate().skip(1) {
        let factor = Algebraic::from_rat(Rational::from_int(power as i128));
        out.push(value.mul(factor).ok_or(StepError::Overflow)?);
    }
    Ok(x_trim(out))
}

fn x_from_polynomial(poly: &Polynomial) -> XPoly {
    x_trim(poly.coeffs.iter().map(|value| Algebraic::from_rat(*value)).collect())
}

/// The same polynomial with rational coefficients, when every coefficient is
/// rational. Used to ask a written factor for its real roots exactly.
fn x_to_polynomial(values: &XPoly) -> Option<Polynomial> {
    let coeffs = values.iter().map(|value| value.rational()).collect::<Option<Vec<_>>>()?;
    Some(Polynomial::trimmed(coeffs))
}

/// A polynomial in `s = sin(x)` whose coefficients are polynomials in `x`.
type SPoly = Vec<XPoly>;

fn sp_trim(mut values: SPoly) -> SPoly {
    while values.last().is_some_and(|value| value.is_empty()) {
        values.pop();
    }
    values
}

fn sp_add(a: &SPoly, b: &SPoly) -> Result<SPoly, StepError> {
    let len = a.len().max(b.len());
    if len > MAX_LEN {
        return Err(StepError::UnsupportedDerivative);
    }
    let mut out = Vec::with_capacity(len);
    for i in 0..len {
        let left = a.get(i).cloned().unwrap_or_default();
        let right = b.get(i).cloned().unwrap_or_default();
        out.push(x_add(&left, &right)?);
    }
    Ok(sp_trim(out))
}

fn sp_neg(a: &SPoly) -> Result<SPoly, StepError> {
    a.iter().map(x_neg).collect::<Result<SPoly, _>>().map(sp_trim)
}

fn sp_sub(a: &SPoly, b: &SPoly) -> Result<SPoly, StepError> {
    sp_add(a, &sp_neg(b)?)
}

fn sp_mul(a: &SPoly, b: &SPoly) -> Result<SPoly, StepError> {
    if a.is_empty() || b.is_empty() {
        return Ok(Vec::new());
    }
    let len = a.len() + b.len() - 1;
    if len > MAX_LEN {
        return Err(StepError::UnsupportedDerivative);
    }
    let mut out = vec![Vec::new(); len];
    for (i, left) in a.iter().enumerate() {
        for (j, right) in b.iter().enumerate() {
            if left.is_empty() || right.is_empty() {
                continue;
            }
            let term = x_mul(left, right)?;
            out[i + j] = x_add(&out[i + j], &term)?;
        }
    }
    Ok(sp_trim(out))
}

/// Multiplication by `s^by`: zero coefficients inserted at the bottom.
fn sp_shift(a: &SPoly, by: usize) -> SPoly {
    let mut out = vec![Vec::new(); by];
    out.extend(a.iter().cloned());
    sp_trim(out)
}

/// The derivative with respect to `s`.
fn sp_derivative_s(a: &SPoly) -> Result<SPoly, StepError> {
    if a.len() < 2 {
        return Ok(Vec::new());
    }
    let mut out = Vec::with_capacity(a.len() - 1);
    for (power, values) in a.iter().enumerate().skip(1) {
        let factor = Algebraic::from_rat(Rational::from_int(power as i128));
        out.push(x_scale(values, factor)?);
    }
    Ok(sp_trim(out))
}

/// The derivative with respect to `x`, term by term.
fn sp_derivative_x(a: &SPoly) -> Result<SPoly, StepError> {
    a.iter().map(x_derivative).collect::<Result<SPoly, _>>().map(sp_trim)
}

/// A polynomial in `s = sin(x)` and `c = cos(x)` with polynomial-in-`x`
/// coefficients, reduced with `c² = 1 - s²` to the canonical `A + cB` form.
#[derive(Clone, Debug, PartialEq, Eq)]
struct MixedPoly {
    a: SPoly,
    b: SPoly,
}

impl MixedPoly {
    fn zero() -> Self {
        Self { a: Vec::new(), b: Vec::new() }
    }

    fn one() -> Self {
        Self::constant(Algebraic::ONE)
    }

    fn constant(value: Algebraic) -> Self {
        Self {
            a: sp_trim(vec![x_const(value)]),
            b: Vec::new(),
        }
    }

    fn variable_x() -> Self {
        Self {
            a: vec![vec![Algebraic::ZERO, Algebraic::ONE]],
            b: Vec::new(),
        }
    }

    fn from_polynomial(poly: &Polynomial) -> Self {
        Self {
            a: sp_trim(vec![x_from_polynomial(poly)]),
            b: Vec::new(),
        }
    }

    fn from_trig_poly(poly: &TrigPoly) -> Self {
        let lift = |values: &[Algebraic]| {
            sp_trim(values.iter().map(|value| x_const(*value)).collect())
        };
        Self { a: lift(&poly.a), b: lift(&poly.b) }
    }

    fn trimmed(mut self) -> Self {
        self.a = sp_trim(self.a);
        self.b = sp_trim(self.b);
        self
    }

    fn checked(self) -> Result<Self, StepError> {
        let poly = self.trimmed();
        let over = poly.a.len() > MAX_LEN
            || poly.b.len() > MAX_LEN
            || poly
                .a
                .iter()
                .chain(&poly.b)
                .any(|values| values.len() > MAX_LEN);
        if over {
            return Err(StepError::UnsupportedDerivative);
        }
        Ok(poly)
    }

    fn is_zero(&self) -> bool {
        self.a.is_empty() && self.b.is_empty()
    }

    fn is_constant(&self) -> bool {
        self.b.is_empty()
            && self.a.len() <= 1
            && self.a.first().is_none_or(|values| values.len() <= 1)
    }

    fn add(&self, o: &Self) -> Result<Self, StepError> {
        Self { a: sp_add(&self.a, &o.a)?, b: sp_add(&self.b, &o.b)? }.checked()
    }

    fn neg(&self) -> Result<Self, StepError> {
        Ok(Self { a: sp_neg(&self.a)?, b: sp_neg(&self.b)? })
    }

    fn mul(&self, o: &Self) -> Result<Self, StepError> {
        let bd = sp_mul(&self.b, &o.b)?;
        let a = sp_sub(&sp_add(&sp_mul(&self.a, &o.a)?, &bd)?, &sp_shift(&bd, 2))?;
        let b = sp_add(&sp_mul(&self.a, &o.b)?, &sp_mul(&self.b, &o.a)?)?;
        Self { a, b }.checked()
    }

    /// The exact derivative with respect to `x`. With `A` and `B` polynomials
    /// in `x` and `sin(x)`, the `cos(x) B` part differentiates to
    /// `-sin(x) B + cos(x) B'`, and the `cos²` from `B'`'s sine part reduces
    /// with `cos² = 1 - sin²`.
    fn derivative(&self) -> Result<Self, StepError> {
        let a_x = sp_derivative_x(&self.a)?;
        let b_x = sp_derivative_x(&self.b)?;
        let b_s = sp_derivative_s(&self.b)?;
        let reduced = sp_sub(&b_s, &sp_shift(&b_s, 2))?;
        let a = sp_sub(&sp_add(&a_x, &reduced)?, &sp_shift(&self.b, 1))?;
        let b = sp_add(&sp_derivative_s(&self.a)?, &b_x)?;
        Self { a, b }.checked()
    }

    fn cell(&self, in_b: bool, s_pow: usize, x_pow: usize) -> Algebraic {
        let part = if in_b { &self.b } else { &self.a };
        part.get(s_pow)
            .and_then(|values| values.get(x_pow))
            .copied()
            .unwrap_or(Algebraic::ZERO)
    }

}

fn algebraic_pow(base: Algebraic, by: usize) -> Result<Algebraic, StepError> {
    let mut out = Algebraic::ONE;
    for _ in 0..by {
        out = out.mul(base).ok_or(StepError::Overflow)?;
    }
    Ok(out)
}

/// One inverse-trigonometric atom: a principal function of one normalized
/// rational function of `x`. Two atoms are the same only when the kind and
/// the normalized argument agree exactly.
#[derive(Clone, Debug)]
struct InvAtom {
    kind: InvKind,
    arg: RationalFunction,
}

fn inv_atom_eq(a: &InvAtom, b: &InvAtom) -> bool {
    a.kind == b.kind && a.arg.numerator == b.arg.numerator && a.arg.denominator == b.arg.denominator
}

fn merge_inv(
    a: &Option<InvAtom>,
    b: &Option<InvAtom>,
) -> Result<Option<InvAtom>, StepError> {
    Ok(match (a, b) {
        (Some(left), Some(right)) => {
            if !inv_atom_eq(left, right) {
                return Err(StepError::UnsupportedDerivative);
            }
            Some(left.clone())
        }
        (Some(left), None) => Some(left.clone()),
        (None, Some(right)) => Some(right.clone()),
        (None, None) => None,
    })
}

fn merge_sqrt(
    a: &Option<Polynomial>,
    b: &Option<Polynomial>,
) -> Result<Option<Polynomial>, StepError> {
    Ok(match (a, b) {
        (Some(left), Some(right)) => {
            if left != right {
                return Err(StepError::UnsupportedDerivative);
            }
            Some(left.clone())
        }
        (Some(left), None) => Some(left.clone()),
        (None, Some(right)) => Some(right.clone()),
        (None, None) => None,
    })
}

/// A polynomial in one inverse atom and one square-root atom over mixed
/// trig polynomials: `terms[i][j]` multiplies `Inv^i * Sqrt^j`. The square
/// root squared reduces to its radicand polynomial, exactly as `cos²`
/// reduces above.
#[derive(Clone, Debug)]
struct AtomPoly {
    terms: Vec<[MixedPoly; 2]>,
    inv: Option<InvAtom>,
    sqrt: Option<Polynomial>,
}

impl AtomPoly {
    fn zero(inv: Option<InvAtom>, sqrt: Option<Polynomial>) -> Self {
        Self {
            terms: vec![[MixedPoly::zero(), MixedPoly::zero()]],
            inv,
            sqrt,
        }
    }

    fn one() -> Self {
        Self::mixed(MixedPoly::one())
    }

    fn constant(value: Algebraic) -> Self {
        Self::mixed(MixedPoly::constant(value))
    }

    fn mixed(value: MixedPoly) -> Self {
        Self {
            terms: vec![[value, MixedPoly::zero()]],
            inv: None,
            sqrt: None,
        }
    }

    fn inv_term(atom: InvAtom) -> Self {
        Self {
            terms: vec![
                [MixedPoly::zero(), MixedPoly::zero()],
                [MixedPoly::one(), MixedPoly::zero()],
            ],
            inv: Some(atom),
            sqrt: None,
        }
    }

    fn sqrt_term(radicand: Polynomial) -> Self {
        Self {
            terms: vec![[MixedPoly::zero(), MixedPoly::one()]],
            inv: None,
            sqrt: Some(radicand),
        }
    }

    fn trimmed(mut self) -> Self {
        while self.terms.len() > 1
            && self
                .terms
                .last()
                .is_some_and(|pair| pair[0].is_zero() && pair[1].is_zero())
        {
            self.terms.pop();
        }
        self
    }

    fn is_zero(&self) -> bool {
        self.terms
            .iter()
            .all(|pair| pair[0].is_zero() && pair[1].is_zero())
    }

    /// A nonzero constant factor: it excludes no point, so a written-domain
    /// check may skip it.
    fn is_constant_factor(&self) -> bool {
        self.inv.is_none()
            && self.sqrt.is_none()
            && self.terms.len() == 1
            && self.terms[0][1].is_zero()
            && self.terms[0][0].is_constant()
            && !self.terms[0][0].is_zero()
    }

    fn keys(&self) -> Result<(Option<InvAtom>, Option<Polynomial>), StepError> {
        Ok((self.inv.clone(), self.sqrt.clone()))
    }

    fn merged_keys(&self, o: &Self) -> Result<(Option<InvAtom>, Option<Polynomial>), StepError> {
        Ok((merge_inv(&self.inv, &o.inv)?, merge_sqrt(&self.sqrt, &o.sqrt)?))
    }

    fn add(&self, o: &Self) -> Result<Self, StepError> {
        let (inv, sqrt) = self.merged_keys(o)?;
        let len = self.terms.len().max(o.terms.len());
        let mut terms = Vec::with_capacity(len);
        for i in 0..len {
            let mut pair = [MixedPoly::zero(), MixedPoly::zero()];
            for j in 0..2 {
                let left = self
                    .terms
                    .get(i)
                    .map_or_else(MixedPoly::zero, |term| term[j].clone());
                let right = o
                    .terms
                    .get(i)
                    .map_or_else(MixedPoly::zero, |term| term[j].clone());
                pair[j] = left.add(&right)?;
            }
            terms.push(pair);
        }
        Ok(Self { terms, inv, sqrt }.trimmed())
    }

    fn neg(&self) -> Result<Self, StepError> {
        let terms = self
            .terms
            .iter()
            .map(|pair| Ok([pair[0].neg()?, pair[1].neg()?]))
            .collect::<Result<Vec<_>, StepError>>()?;
        Ok(Self {
            terms,
            inv: self.inv.clone(),
            sqrt: self.sqrt.clone(),
        }
        .trimmed())
    }

    fn sub(&self, o: &Self) -> Result<Self, StepError> {
        self.add(&o.neg()?)
    }

    fn mul(&self, o: &Self) -> Result<Self, StepError> {
        let (inv, sqrt) = self.merged_keys(o)?;
        if self.is_zero() || o.is_zero() {
            return Ok(Self::zero(inv, sqrt));
        }
        let len = self.terms.len() + o.terms.len() - 1;
        if len > MAX_INV_POW + 1 {
            return Err(StepError::UnsupportedDerivative);
        }
        let radicand = sqrt
            .as_ref()
            .map(MixedPoly::from_polynomial)
            .unwrap_or_else(MixedPoly::zero);
        let mut terms = vec![[MixedPoly::zero(), MixedPoly::zero()]; len];
        for (i, left) in self.terms.iter().enumerate() {
            for (k, right) in o.terms.iter().enumerate() {
                for (j, left_coeff) in left.iter().enumerate() {
                    for (l, right_coeff) in right.iter().enumerate() {
                        if left_coeff.is_zero() || right_coeff.is_zero() {
                            continue;
                        }
                        let mut coeff = left_coeff.mul(right_coeff)?;
                        let mut parity = j + l;
                        if parity == 2 {
                            coeff = coeff.mul(&radicand)?;
                            parity = 0;
                        }
                        let slot = &mut terms[i + k][parity];
                        *slot = slot.add(&coeff)?;
                    }
                }
            }
        }
        Ok(Self { terms, inv, sqrt }.trimmed())
    }

    fn pow(&self, by: u32) -> Result<Self, StepError> {
        if by > 16 {
            return Err(StepError::UnsupportedDerivative);
        }
        let mut n = by;
        let mut base = self.clone();
        let mut out = Self::one();
        // An all-ones result carries no atom keys; restore this poly's keys
        // so a later multiplication still merges against the right atoms.
        let keys = self.keys()?;
        while n > 0 {
            if n & 1 == 1 {
                out = out.mul(&base)?;
            }
            n >>= 1;
            if n > 0 {
                base = base.mul(&base)?;
            }
        }
        out.inv = keys.0;
        out.sqrt = keys.1;
        Ok(out.trimmed())
    }

    fn cell(&self, inv_pow: usize, parity: usize, in_b: bool, s_pow: usize, x_pow: usize) -> Algebraic {
        self.terms
            .get(inv_pow)
            .map_or(Algebraic::ZERO, |pair| pair[parity].cell(in_b, s_pow, x_pow))
    }

    fn same_keys(&self, o: &Self) -> bool {
        let inv_same = match (&self.inv, &o.inv) {
            (None, None) => true,
            (Some(a), Some(b)) => inv_atom_eq(a, b),
            _ => false,
        };
        inv_same && self.sqrt == o.sqrt
    }

    /// Atom equality for written-factor dedup and coverage.
    fn atom_eq(&self, o: &Self) -> bool {
        self.same_keys(o) && self.terms == o.terms
    }

    /// Whether the two atom polynomials are nonzero scalar multiples.
    fn proportional(&self, o: &Self) -> Result<bool, StepError> {
        if !self.same_keys(o) {
            return Ok(false);
        }
        let terms = self.terms.len().max(o.terms.len());
        let s_len = [self, o]
            .iter()
            .flat_map(|poly| poly.terms.iter().flat_map(|pair| [&pair[0].a, &pair[1].a, &pair[0].b, &pair[1].b]))
            .map(|values| values.len())
            .max()
            .unwrap_or(0);
        let mut scale = None;
        for i in 0..terms {
            for j in 0..2 {
                for in_b in [false, true] {
                    for s_pow in 0..s_len {
                        for x_pow in 0..MAX_LEN {
                            let mine = self.cell(i, j, in_b, s_pow, x_pow);
                            let theirs = o.cell(i, j, in_b, s_pow, x_pow);
                            match scale {
                                None if !mine.is_zero() => {
                                    if theirs.is_zero() {
                                        return Ok(false);
                                    }
                                    scale = Some(theirs.div(mine).ok_or(StepError::Overflow)?);
                                }
                                Some(factor) => {
                                    let expected =
                                        factor.mul(mine).ok_or(StepError::Overflow)?;
                                    if theirs != expected {
                                        return Ok(false);
                                    }
                                }
                                None => {
                                    if !theirs.is_zero() {
                                        return Ok(false);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        Ok(match scale {
            Some(_) => true,
            None => o.is_zero(),
        })
    }
}

fn rf_step(error: CanonError) -> StepError {
    match error {
        CanonError::Overflow => StepError::Overflow,
        CanonError::ZeroDivisor => StepError::Undefined,
        _ => StepError::UnsupportedDerivative,
    }
}

/// The same rational function scaled so its denominator is monic, with the
/// written exclusions cleared. Atom arguments compare by this normal form.
fn normalize_rf(rf: &RationalFunction) -> Result<RationalFunction, StepError> {
    if rf.denominator.is_zero() {
        return Err(StepError::Undefined);
    }
    let scale = rf.denominator.leading();
    Ok(RationalFunction {
        numerator: rf.numerator.divide(scale).map_err(rf_step)?,
        denominator: rf.denominator.divide(scale).map_err(rf_step)?,
        exclusions: Vec::new(),
    })
}

/// A radicand as one polynomial, when the rational function is a polynomial
/// after monic scaling. A genuine quotient radicand stays unsupported.
fn radicand_polynomial(rf: &RationalFunction) -> Result<Polynomial, StepError> {
    let normalized = normalize_rf(rf)?;
    if !normalized.denominator.is_constant() {
        return Err(StepError::UnsupportedDerivative);
    }
    Ok(normalized.numerator)
}

/// A rational function of `x` as a mixed canonical form with no atoms.
fn mixed_from_rf(rf: &RationalFunction) -> MixedCanon {
    MixedCanon {
        num: AtomPoly::mixed(MixedPoly::from_polynomial(&rf.numerator)),
        den: AtomPoly::mixed(MixedPoly::from_polynomial(&rf.denominator)),
    }
}

/// A rational function in `x`, `sin(x)`, `cos(x)`, one inverse atom and one
/// square-root atom, with a nonzero denominator.
#[derive(Clone, Debug)]
pub(super) struct MixedCanon {
    num: AtomPoly,
    den: AtomPoly,
}

impl MixedCanon {
    fn from_atom(num: AtomPoly) -> Self {
        let (inv, sqrt) = (num.inv.clone(), num.sqrt.clone());
        Self {
            num,
            den: AtomPoly { terms: vec![[MixedPoly::one(), MixedPoly::zero()]], inv, sqrt },
        }
    }

    fn mixed(value: MixedPoly) -> Self {
        Self::from_atom(AtomPoly::mixed(value))
    }

    fn constant(value: Algebraic) -> Self {
        Self::from_atom(AtomPoly::constant(value))
    }

    fn zero_with(inv: Option<InvAtom>, sqrt: Option<Polynomial>) -> Self {
        Self::from_atom(AtomPoly::zero(inv, sqrt))
    }

    fn add(&self, o: &Self) -> Result<Self, StepError> {
        Ok(Self {
            num: self.num.mul(&o.den)?.add(&o.num.mul(&self.den)?)?,
            den: self.den.mul(&o.den)?,
        })
    }

    fn neg(&self) -> Result<Self, StepError> {
        Ok(Self { num: self.num.neg()?, den: self.den.clone() })
    }

    fn sub(&self, o: &Self) -> Result<Self, StepError> {
        self.add(&o.neg()?)
    }

    fn mul(&self, o: &Self) -> Result<Self, StepError> {
        Ok(Self { num: self.num.mul(&o.num)?, den: self.den.mul(&o.den)? })
    }

    fn div(&self, o: &Self) -> Result<Self, StepError> {
        if o.num.is_zero() {
            return Err(StepError::Undefined);
        }
        Ok(Self { num: self.num.mul(&o.den)?, den: self.den.mul(&o.num)? })
    }

    fn pow(&self, by: i32) -> Result<Self, StepError> {
        let n = by.unsigned_abs();
        if n > 16 {
            return Err(StepError::UnsupportedDerivative);
        }
        if by == 0 {
            // The constant 1 with the base's holes kept in both parts, so
            // the value is 1 wherever the base is defined and nonzero.
            let denominator = self.num.mul(&self.den)?;
            if denominator.is_zero() {
                return Err(StepError::Undefined);
            }
            return Ok(Self {
                num: denominator.clone(),
                den: denominator,
            });
        }
        if by > 0 {
            return Ok(Self { num: self.num.pow(n)?, den: self.den.pow(n)? });
        }
        if self.num.is_zero() {
            return Err(StepError::Undefined);
        }
        Ok(Self { num: self.den.pow(n)?, den: self.num.pow(n)? })
    }

    fn is_zero(&self) -> bool {
        self.num.is_zero()
    }

    /// Exact equality wherever both sides are defined, by cross
    /// multiplication in the atom ring.
    fn equivalent(&self, o: &Self) -> Result<bool, StepError> {
        Ok(self
            .num
            .mul(&o.den)?
            .sub(&o.num.mul(&self.den)?)?
            .is_zero())
    }

    /// The exact derivative with respect to `x`, by the quotient rule over
    /// atom derivatives.
    fn derivative(&self) -> Result<Self, StepError> {
        let numerator = atom_derivative(&self.num)?;
        let denominator = atom_derivative(&self.den)?;
        let left = numerator.mul(&Self::from_atom(self.den.clone()))?;
        let right = Self::from_atom(self.num.clone()).mul(&denominator)?;
        left.sub(&right)?
            .div(&Self::from_atom(self.den.mul(&self.den)?))
    }
}

/// The derivative of one inverse atom with respect to `x`: `u'/(1+u²)` for
/// arctangent, and `±u'/√(1-u²)` for arcsine and arccosine, with `u` the
/// atom's rational argument.
fn inv_rate(atom: &InvAtom) -> Result<MixedCanon, StepError> {
    let u = &atom.arg;
    let u_derivative = u.derivative().map_err(rf_step)?;
    match atom.kind {
        InvKind::Atan => {
            let square = u.mul(u).map_err(rf_step)?;
            let denom = RationalFunction::constant(Rational::ONE)
                .add(&square, false)
                .map_err(rf_step)?;
            let rate = u_derivative.div(&denom).map_err(rf_step)?;
            Ok(mixed_from_rf(&rate))
        }
        InvKind::Asin | InvKind::Acos => {
            let square = u.mul(u).map_err(rf_step)?;
            let radicand = RationalFunction::constant(Rational::ONE)
                .add(&square, true)
                .map_err(rf_step)?;
            let poly = radicand_polynomial(&radicand)?;
            if poly.is_zero() {
                return Err(StepError::Undefined);
            }
            let mut num = mixed_from_rf(&u_derivative).num;
            if atom.kind == InvKind::Acos {
                num = num.neg()?;
            }
            Ok(MixedCanon { num, den: AtomPoly::sqrt_term(poly) })
        }
    }
}

/// The derivative of the square-root atom: `r'/(2√r)`, written with the atom
/// in the numerator as `(r'/2)·√r / r` so reductions stay polynomial.
fn sqrt_rate(radicand: &Polynomial) -> Result<MixedCanon, StepError> {
    let derivative = radicand.derivative().map_err(rf_step)?;
    let half = derivative
        .divide(Rational::from_int(2))
        .map_err(rf_step)?;
    let mut num = AtomPoly::zero(None, Some(radicand.clone()));
    num.terms[0][1] = MixedPoly::from_polynomial(&half);
    let mut den = AtomPoly::mixed(MixedPoly::from_polynomial(radicand));
    den.sqrt = Some(radicand.clone());
    Ok(MixedCanon { num, den })
}

/// The exact derivative of an atom polynomial, term by term.
fn atom_derivative(poly: &AtomPoly) -> Result<MixedCanon, StepError> {
    let mut total = MixedCanon::zero_with(poly.inv.clone(), poly.sqrt.clone());
    for (inv_pow, pair) in poly.terms.iter().enumerate() {
        for parity in 0..2 {
            let coeff = &pair[parity];
            if coeff.is_zero() {
                continue;
            }
            let mut factor_terms = vec![[MixedPoly::zero(), MixedPoly::zero()]; inv_pow + 1];
            factor_terms[inv_pow][parity] = MixedPoly::one();
            let factor = AtomPoly {
                terms: factor_terms,
                inv: poly.inv.clone(),
                sqrt: poly.sqrt.clone(),
            };
            let factor_canon = MixedCanon::from_atom(factor.clone());
            let plain = factor_canon.mul(&MixedCanon::mixed(coeff.derivative()?))?;
            total = total.add(&plain)?;
            let mut rate = MixedCanon::zero_with(poly.inv.clone(), poly.sqrt.clone());
            if inv_pow > 0 {
                let atom = poly.inv.as_ref().ok_or(StepError::UnsupportedDerivative)?;
                let scale = Algebraic::from_rat(Rational::from_int(inv_pow as i128));
                let mut down_terms = vec![[MixedPoly::zero(), MixedPoly::zero()]; inv_pow];
                down_terms[inv_pow - 1][parity] = MixedPoly::constant(scale);
                let down = MixedCanon::from_atom(AtomPoly {
                    terms: down_terms,
                    inv: poly.inv.clone(),
                    sqrt: poly.sqrt.clone(),
                });
                rate = rate.add(&down.mul(&inv_rate(atom)?)?)?;
            }
            if parity == 1 {
                let radicand = poly.sqrt.as_ref().ok_or(StepError::UnsupportedDerivative)?;
                let mut bare_terms = vec![[MixedPoly::zero(), MixedPoly::zero()]; inv_pow + 1];
                bare_terms[inv_pow][0] = MixedPoly::one();
                let bare = MixedCanon::from_atom(AtomPoly {
                    terms: bare_terms,
                    inv: poly.inv.clone(),
                    sqrt: poly.sqrt.clone(),
                });
                rate = rate.add(&bare.mul(&sqrt_rate(radicand)?)?)?;
            }
            if !rate.is_zero() {
                let atom_part = MixedCanon::mixed(coeff.clone()).mul(&rate)?;
                total = total.add(&atom_part)?;
            }
        }
    }
    Ok(total)
}

/// A written expression in canonical form, with the exact factors behind
/// its written poles and zeros. The factors are what lets a claim prove it
/// was not silently narrowed by cancellation.
struct MixedForm {
    value: MixedCanon,
    poles: Vec<AtomPoly>,
    zeros: Vec<AtomPoly>,
    /// Rational radicands `(num, den)` that must stay `>= 0` (from written
    /// `sqrt(...)` and `asin(...)`/`acos(...)` subexpressions, even if they
    /// later simplify away algebraically, such as `sqrt(x)^2` or `0*asin(x)`).
    nonneg: Vec<(Polynomial, Polynomial)>,
}

fn merge_nonneg(into: &mut Vec<(Polynomial, Polynomial)>, from: Vec<(Polynomial, Polynomial)>) {
    for item in from {
        if !into
            .iter()
            .any(|existing| nonneg_positively_proportional(existing, &item))
        {
            into.push(item);
        }
    }
}

/// Whether `a.0 / a.1 = k * (b.0 / b.1)` for a strictly positive rational `k`.
fn nonneg_positively_proportional(
    a: &(Polynomial, Polynomial),
    b: &(Polynomial, Polynomial),
) -> bool {
    let (Ok(left), Ok(right)) = (a.0.mul(&b.1), b.0.mul(&a.1)) else {
        return false;
    };
    if left.degree() != right.degree() || left.is_zero() {
        return false;
    }
    let Some(scale) = left.leading().over(right.leading()) else {
        return false;
    };
    if scale.numer() <= 0 {
        return false;
    }
    right
        .mul(&Polynomial::constant(scale))
        .is_ok_and(|scaled| scaled == left)
}

fn poly_everywhere_positive(poly: &Polynomial) -> bool {
    if poly.is_zero() {
        return false;
    }
    if poly.is_constant() {
        return poly.coeff(0).numer() > 0;
    }
    if poly.leading().numer() <= 0 || !poly.degree().is_some_and(|d| d % 2 == 0) {
        return false;
    }
    if matches!(poly.real_roots(), Ok(0)) {
        return true;
    }
    // Non-square-free polynomials such as `(1 + x^2)^2` still have no real
    // roots when their square-free part has no real roots.
    let Ok(sf) = poly.squarefree() else {
        return false;
    };
    sf.degree().is_some_and(|d| d % 2 == 0) && matches!(sf.real_roots(), Ok(0))
}

fn nonneg_covered(
    claimed: &[(Polynomial, Polynomial)],
    original: &[(Polynomial, Polynomial)],
) -> bool {
    for req in claimed {
        if poly_everywhere_positive(&req.0) && poly_everywhere_positive(&req.1) {
            continue;
        }
        if original
            .iter()
            .any(|orig| nonneg_positively_proportional(req, orig))
        {
            continue;
        }
        return false;
    }
    true
}

fn merge_factors(into: &mut Vec<AtomPoly>, from: Vec<AtomPoly>) {
    for factor in from {
        if !into.iter().any(|existing| existing.atom_eq(&factor)) {
            into.push(factor);
        }
    }
}

/// The rational function a canonical form denotes, when it is purely
/// rational in `x` with no trigonometric or atom part.
fn pure_rational_rf(value: &MixedCanon) -> Result<RationalFunction, StepError> {
    fn side(poly: &AtomPoly) -> Result<Polynomial, StepError> {
        if poly.inv.is_some() || poly.sqrt.is_some() || poly.terms.len() != 1 {
            return Err(StepError::UnsupportedDerivative);
        }
        let mixed = &poly.terms[0][0];
        if !poly.terms[0][1].is_zero() || !mixed.b.is_empty() || mixed.a.len() > 1 {
            return Err(StepError::UnsupportedDerivative);
        }
        let values = mixed.a.first().cloned().unwrap_or_default();
        x_to_polynomial(&values).ok_or(StepError::UnsupportedDerivative)
    }

    let numerator = side(&value.num)?;
    let denominator = side(&value.den)?;
    if denominator.is_zero() {
        return Err(StepError::Undefined);
    }
    Ok(RationalFunction {
        numerator,
        denominator,
        exclusions: Vec::new(),
    })
}

/// One pending step of the iterative `mixed_form` walk below.
enum MixedWork<'a> {
    Eval(&'a Expr),
    Neg,
    AddSub(bool),
    Mul,
    Div,
    Pow(i32),
    Sqrt,
    /// The normalized argument, read before the argument's own walk so a
    /// refused argument reports the same error the recursive walk did.
    Inv(InvKind, RationalFunction),
}

/// The canonical form of one written expression, computed with an explicit
/// heap stack instead of recursion. A flat sum or product parses to a
/// left-deep tree as deep as its term count, and the recursive walk held a
/// large canonical form in every frame: past a few dozen terms that
/// overflowed a 1 MiB thread in the test profile, aborting the app instead
/// of greying the line. The heap walk evaluates subtrees in the same order
/// and combines them with the same rules, so every intermediate form (and
/// the first error) is exactly the recursive walk's.
fn mixed_form(expr: &Expr) -> Result<MixedForm, StepError> {
    let mut work = vec![MixedWork::Eval(expr)];
    let mut done: Vec<MixedForm> = Vec::new();
    while let Some(step) = work.pop() {
        match step {
            MixedWork::Eval(node) => match node {
                Expr::Neg(inner) => {
                    work.push(MixedWork::Neg);
                    work.push(MixedWork::Eval(inner));
                }
                Expr::Add(left, right) | Expr::Sub(left, right) => {
                    let subtract = matches!(node, Expr::Sub(_, _));
                    work.push(MixedWork::AddSub(subtract));
                    work.push(MixedWork::Eval(right));
                    work.push(MixedWork::Eval(left));
                }
                Expr::Mul(left, right) => {
                    work.push(MixedWork::Mul);
                    work.push(MixedWork::Eval(right));
                    work.push(MixedWork::Eval(left));
                }
                Expr::Div(left, right) => {
                    work.push(MixedWork::Div);
                    work.push(MixedWork::Eval(right));
                    work.push(MixedWork::Eval(left));
                }
                Expr::Pow(base, by) => {
                    work.push(MixedWork::Pow(*by));
                    work.push(MixedWork::Eval(base));
                }
                Expr::Sqrt(inner) => {
                    work.push(MixedWork::Sqrt);
                    work.push(MixedWork::Eval(inner));
                }
                Expr::Asin(arg) => {
                    work.push(MixedWork::Inv(InvKind::Asin, inv_atom_arg(arg)?));
                    work.push(MixedWork::Eval(arg));
                }
                Expr::Acos(arg) => {
                    work.push(MixedWork::Inv(InvKind::Acos, inv_atom_arg(arg)?));
                    work.push(MixedWork::Eval(arg));
                }
                Expr::Atan(arg) => {
                    work.push(MixedWork::Inv(InvKind::Atan, inv_atom_arg(arg)?));
                    work.push(MixedWork::Eval(arg));
                }
                _ => done.push(mixed_leaf(node)?),
            },
            MixedWork::Neg => {
                let form = pop_form(&mut done)?;
                done.push(mixed_neg(form)?);
            }
            MixedWork::AddSub(subtract) => {
                let right = pop_form(&mut done)?;
                let left = pop_form(&mut done)?;
                done.push(mixed_add_sub(left, right, subtract)?);
            }
            MixedWork::Mul => {
                let right = pop_form(&mut done)?;
                let left = pop_form(&mut done)?;
                done.push(mixed_mul(left, right)?);
            }
            MixedWork::Div => {
                let right = pop_form(&mut done)?;
                let left = pop_form(&mut done)?;
                done.push(mixed_div(left, right)?);
            }
            MixedWork::Pow(by) => {
                let form = pop_form(&mut done)?;
                done.push(mixed_pow(form, by)?);
            }
            MixedWork::Sqrt => {
                let form = pop_form(&mut done)?;
                done.push(mixed_sqrt(form)?);
            }
            MixedWork::Inv(kind, atom_arg) => {
                let inner = pop_form(&mut done)?;
                done.push(mixed_inv_form(kind, atom_arg, inner)?);
            }
        }
    }
    debug_assert_eq!(done.len(), 1, "mixed walk ended with surplus forms");
    pop_form(&mut done)
}

fn pop_form(done: &mut Vec<MixedForm>) -> Result<MixedForm, StepError> {
    // Every combining step follows the walks of its own operands, so the
    // stack never runs dry. Grey stays the answer if that ever breaks.
    debug_assert!(!done.is_empty(), "mixed walk popped an empty stack");
    done.pop().ok_or(StepError::UnsupportedDerivative)
}

fn mixed_neg(form: MixedForm) -> Result<MixedForm, StepError> {
    Ok(MixedForm {
        value: form.value.neg()?,
        poles: form.poles,
        zeros: form.zeros,
        nonneg: form.nonneg,
    })
}

fn mixed_add_sub(l: MixedForm, r: MixedForm, subtract: bool) -> Result<MixedForm, StepError> {
    let value = if subtract {
        l.value.sub(&r.value)?
    } else {
        l.value.add(&r.value)?
    };
    let mut poles = l.poles;
    merge_factors(&mut poles, r.poles);
    let mut nonneg = l.nonneg;
    merge_nonneg(&mut nonneg, r.nonneg);
    let zeros = if value.num.is_zero() || value.num.is_constant_factor() {
        Vec::new()
    } else {
        vec![value.num.clone()]
    };
    Ok(MixedForm { value, poles, zeros, nonneg })
}

fn mixed_mul(l: MixedForm, r: MixedForm) -> Result<MixedForm, StepError> {
    let value = l.value.mul(&r.value)?;
    let mut poles = l.poles;
    merge_factors(&mut poles, r.poles);
    let mut zeros = l.zeros;
    merge_factors(&mut zeros, r.zeros);
    let mut nonneg = l.nonneg;
    merge_nonneg(&mut nonneg, r.nonneg);
    Ok(MixedForm { value, poles, zeros, nonneg })
}

fn mixed_div(l: MixedForm, r: MixedForm) -> Result<MixedForm, StepError> {
    let value = l.value.div(&r.value)?;
    let mut poles = l.poles;
    merge_factors(&mut poles, r.poles);
    merge_factors(&mut poles, r.zeros);
    let mut nonneg = l.nonneg;
    merge_nonneg(&mut nonneg, r.nonneg);
    Ok(MixedForm {
        value,
        poles,
        zeros: l.zeros,
        nonneg,
    })
}

fn mixed_pow(f: MixedForm, by: i32) -> Result<MixedForm, StepError> {
    let value = f.value.pow(by)?;
    let mut poles = f.poles;
    if by <= 0 {
        merge_factors(&mut poles, f.zeros.clone());
    }
    let zeros = if by > 0 { f.zeros } else { Vec::new() };
    Ok(MixedForm { value, poles, zeros, nonneg: f.nonneg })
}

fn mixed_sqrt(f: MixedForm) -> Result<MixedForm, StepError> {
    let rf = normalize_rf(&pure_rational_rf(&f.value)?)?;
    if !rf.denominator.is_constant() {
        return Err(StepError::UnsupportedDerivative);
    }
    let radicand = rf.numerator;
    if radicand.is_constant() {
        let rational = radicand
            .coeffs
            .first()
            .copied()
            .unwrap_or(Rational::ZERO);
        let root = Algebraic::sqrt_rational(rational)
            .ok_or(StepError::UnsupportedDerivative)?;
        let zeros = (rational.is_zero()).then(|| f.value.num.clone()).into_iter().collect();
        return Ok(MixedForm {
            value: MixedCanon::constant(root),
            poles: f.poles,
            zeros,
            nonneg: f.nonneg,
        });
    }
    // A radicand that is never positive has no open domain: it is
    // undefined everywhere (`sqrt(-1-x^2)`), or defined only at
    // isolated points (`sqrt(-(x-1)^2)`). Refuse it here so a zero
    // factor cannot erase it on either side of a claim.
    if radicand_positive_somewhere(
        &radicand,
        &Polynomial::constant(Rational::ONE),
    ) != Some(true)
    {
        return Err(StepError::Undefined);
    }
    let mut poles = f.poles;
    merge_factors(&mut poles, vec![f.value.num.clone()]);
    let mut nonneg = f.nonneg;
    merge_nonneg(
        &mut nonneg,
        vec![(radicand.clone(), Polynomial::constant(Rational::ONE))],
    );
    Ok(MixedForm {
        value: MixedCanon::from_atom(AtomPoly::sqrt_term(radicand)),
        poles,
        zeros: vec![f.value.num.clone()],
        nonneg,
    })
}

/// The canonical form of one expression with no `mixed_form` recursion of
/// its own: a number, the variable, or one trigonometric call.
fn mixed_leaf(expr: &Expr) -> Result<MixedForm, StepError> {
    let bare = |value: MixedCanon| MixedForm {
        value,
        poles: Vec::new(),
        zeros: Vec::new(),
        nonneg: Vec::new(),
    };
    match expr {
        Expr::Number(rational) => Ok(bare(MixedCanon::constant(Algebraic::from_rat(
            *rational,
        )))),
        Expr::X => {
            let variable = MixedPoly::variable_x();
            Ok(MixedForm {
                value: MixedCanon::mixed(variable.clone()),
                poles: Vec::new(),
                zeros: vec![AtomPoly::mixed(variable)],
                nonneg: Vec::new(),
            })
        }
        Expr::Sin(arg) | Expr::Cos(arg) => {
            let (multiple, offset) = trig_argument(arg)?;
            let (sin, cos) = sin_cos_m(multiple, offset)?;
            let poly = MixedPoly::from_trig_poly(if matches!(expr, Expr::Sin(_)) {
                &sin
            } else {
                &cos
            });
            Ok(MixedForm {
                value: MixedCanon::mixed(poly.clone()),
                poles: Vec::new(),
                zeros: vec![AtomPoly::mixed(poly)],
                nonneg: Vec::new(),
            })
        }
        Expr::Tan(arg) => {
            let (multiple, offset) = trig_argument(arg)?;
            let (sin, cos) = sin_cos_m(multiple, offset)?;
            let sin = MixedPoly::from_trig_poly(&sin);
            let cos = MixedPoly::from_trig_poly(&cos);
            let value = MixedCanon::mixed(sin.clone()).div(&MixedCanon::mixed(cos.clone()))?;
            Ok(MixedForm {
                value,
                poles: vec![AtomPoly::mixed(cos)],
                zeros: vec![AtomPoly::mixed(sin)],
                nonneg: Vec::new(),
            })
        }
        Expr::Sec(arg) => {
            let (multiple, offset) = trig_argument(arg)?;
            let (_, cos) = sin_cos_m(multiple, offset)?;
            let cos = MixedPoly::from_trig_poly(&cos);
            let value = MixedCanon::constant(Algebraic::ONE).div(&MixedCanon::mixed(cos.clone()))?;
            Ok(MixedForm {
                value,
                poles: vec![AtomPoly::mixed(cos)],
                zeros: Vec::new(),
                nonneg: Vec::new(),
            })
        }
        Expr::Csc(arg) => {
            let (multiple, offset) = trig_argument(arg)?;
            let (sin, _) = sin_cos_m(multiple, offset)?;
            let sin = MixedPoly::from_trig_poly(&sin);
            let value = MixedCanon::constant(Algebraic::ONE).div(&MixedCanon::mixed(sin.clone()))?;
            Ok(MixedForm {
                value,
                poles: vec![AtomPoly::mixed(sin)],
                zeros: Vec::new(),
                nonneg: Vec::new(),
            })
        }
        Expr::Cot(arg) => {
            let (multiple, offset) = trig_argument(arg)?;
            let (sin, cos) = sin_cos_m(multiple, offset)?;
            let sin = MixedPoly::from_trig_poly(&sin);
            let cos = MixedPoly::from_trig_poly(&cos);
            let value = MixedCanon::mixed(cos.clone()).div(&MixedCanon::mixed(sin.clone()))?;
            Ok(MixedForm {
                value,
                poles: vec![AtomPoly::mixed(sin)],
                zeros: vec![AtomPoly::mixed(cos)],
                nonneg: Vec::new(),
            })
        }
        Expr::Pi | Expr::E | Expr::Angle(_, _) | Expr::Exp(_, _) | Expr::Log { .. } => {
            Err(StepError::UnsupportedDerivative)
        }
        _ => Err(StepError::UnsupportedDerivative),
    }
}

/// The odd-multiplicity part of a polynomial: the squarefree product of its
/// irreducible factors occurring an odd number of times. Its real roots are
/// exactly the roots at which the polynomial changes sign.
fn odd_part(poly: &Polynomial) -> Result<Polynomial, StepError> {
    if poly.degree().unwrap_or(0) < 1 {
        return Ok(poly.clone());
    }
    let mut layers: Vec<Polynomial> = Vec::new();
    let mut current = poly.clone();
    loop {
        if current.degree().unwrap_or(0) < 1 {
            break;
        }
        let derivative = current.derivative().map_err(rf_step)?;
        let shared = current.gcd_poly(&derivative).map_err(rf_step)?;
        layers.push(current.div_exact(&shared).map_err(rf_step)?);
        current = shared;
        if layers.len() > poly.degree().unwrap_or(0) + 1 {
            return Err(StepError::UnsupportedDerivative);
        }
    }
    let mut out = Polynomial::constant(Rational::ONE);
    let mut index = 0;
    while index < layers.len() {
        let factor = if index + 1 < layers.len() {
            layers[index].div_exact(&layers[index + 1]).map_err(rf_step)?
        } else {
            layers[index].clone()
        };
        out = out.mul(&factor).map_err(rf_step)?;
        index += 2;
    }
    Ok(out)
}

/// The sign of `numerator / denominator` as `x` tends to minus infinity:
/// `+1` or `-1` for nonzero polynomials.
fn sign_at_minus_inf(numerator: &Polynomial, denominator: &Polynomial) -> i32 {
    let mut sign =
        (numerator.leading().numer().signum() * denominator.leading().numer().signum()) as i32;
    let degrees = numerator.degree().unwrap_or(0) + denominator.degree().unwrap_or(0);
    if degrees % 2 == 1 {
        sign = -sign;
    }
    sign
}

/// Whether a rational radicand is positive somewhere it is defined, which
/// for a continuous radicand is exactly when its domain contains an open
/// interval. `None` means the exact root count could not be decided.
fn radicand_positive_somewhere(
    numerator: &Polynomial,
    denominator: &Polynomial,
) -> Option<bool> {
    if numerator.is_zero() {
        return Some(false);
    }
    if denominator.is_zero() {
        return None;
    }
    if sign_at_minus_inf(numerator, denominator) > 0 {
        return Some(true);
    }
    let product = numerator.mul(denominator).ok()?;
    let odd = odd_part(&product).ok()?.squarefree().ok()?;
    if odd.degree().unwrap_or(0) < 1 {
        return Some(false);
    }
    match odd.real_roots().ok()? {
        0 => Some(false),
        _ => Some(true),
    }
}

/// A Sturm chain for one squarefree polynomial, built without scaling so
/// sign variations at a rational point count its roots in an interval
/// exactly. `None` on overflow or a non-squarefree input.
fn sturm_chain(poly: &Polynomial) -> Option<Vec<Polynomial>> {
    if poly.degree().unwrap_or(0) < 1 {
        return Some(vec![poly.clone()]);
    }
    let mut chain = vec![poly.clone(), poly.derivative().ok()?];
    while chain.last().and_then(|link| link.degree()).unwrap_or(0) > 0 {
        let n = chain.len();
        let remainder = chain[n - 2].div_rem(&chain[n - 1]).ok()?.1;
        if remainder.is_zero() {
            return None;
        }
        chain.push(remainder.neg().ok()?);
    }
    Some(chain)
}

fn sturm_variations(chain: &[Polynomial], at: Rational) -> Option<i32> {
    let mut variations = 0;
    let mut previous = 0;
    for link in chain {
        let sign = link.evaluate(at)?.numer().signum() as i32;
        if sign != 0 {
            if previous != 0 && sign != previous {
                variations += 1;
            }
            previous = sign;
        }
    }
    Some(variations)
}

/// The number of distinct roots of a squarefree polynomial in the open
/// interval `(lo, hi)`; both endpoints must not be roots.
fn sturm_count(chain: &[Polynomial], lo: Rational, hi: Rational) -> Option<usize> {
    let difference = sturm_variations(chain, lo)? - sturm_variations(chain, hi)?;
    usize::try_from(difference).ok()
}

/// A strict rational bound on the modulus of every root of a polynomial.
fn root_bound(poly: &Polynomial) -> Option<Rational> {
    let degree = poly.degree()?;
    let leading = poly.leading();
    if leading.is_zero() {
        return None;
    }
    let mut largest = Rational::ZERO;
    for power in 0..degree {
        let ratio = poly.coeff(power).over(leading)?;
        let magnitude = if ratio.numer() < 0 { ratio.negated()? } else { ratio };
        if compare(magnitude, largest).ok()? == Ordering::Greater {
            largest = magnitude;
        }
    }
    largest.plus(Rational::ONE)
}

/// Whether several rational radicands are simultaneously positive at one
/// point, which is exactly when their common domain contains an open
/// interval. An identically zero radicand imposes no restriction and is
/// dropped. `None` means the exact sign walk could not be completed.
fn radicands_positive_together(
    radicands: &[(Polynomial, Polynomial)],
) -> Option<bool> {
    let active: Vec<&(Polynomial, Polynomial)> =
        radicands.iter().filter(|(numerator, _)| !numerator.is_zero()).collect();
    if active.iter().any(|(_, denominator)| denominator.is_zero()) {
        return None;
    }
    if active.is_empty() {
        return Some(true);
    }
    if active.len() == 1 {
        let (numerator, denominator) = active[0];
        return radicand_positive_somewhere(numerator, denominator);
    }
    let mut signs: Vec<i32> = Vec::with_capacity(active.len());
    let mut odd_parts: Vec<Polynomial> = Vec::with_capacity(active.len());
    for (numerator, denominator) in &active {
        signs.push(sign_at_minus_inf(numerator, denominator));
        let product = numerator.mul(denominator).ok()?;
        odd_parts.push(odd_part(&product).ok()?.squarefree().ok()?);
    }
    if signs.iter().all(|sign| *sign > 0) {
        return Some(true);
    }
    let mut union = Polynomial::constant(Rational::ONE);
    for odd in &odd_parts {
        if odd.degree().unwrap_or(0) < 1 {
            continue;
        }
        if union.degree().unwrap_or(0) < 1 {
            union = odd.clone();
            continue;
        }
        let shared = union.gcd_poly(odd).ok()?;
        union = union.div_exact(&shared).ok()?.mul(odd).ok()?;
    }
    if union.degree().unwrap_or(0) < 1 {
        return Some(false);
    }
    let bound = root_bound(&union)?;
    let lo = bound.negated()?;
    let union_chain = sturm_chain(&union)?;
    let mut odd_chains: Vec<Option<Vec<Polynomial>>> = Vec::with_capacity(odd_parts.len());
    for odd in &odd_parts {
        odd_chains.push(if odd.degree().unwrap_or(0) < 1 {
            None
        } else {
            Some(sturm_chain(odd)?)
        });
    }
    let total = sturm_count(&union_chain, lo, bound)?;
    let mut pending: Vec<(Rational, Rational, usize)> = vec![(lo, bound, total)];
    let mut isolated: Vec<(Rational, Rational)> = Vec::new();
    let mut splits = 0usize;
    while let Some((left, right, count)) = pending.pop() {
        if count == 0 {
            continue;
        }
        if count == 1 {
            isolated.push((left, right));
            continue;
        }
        splits += 1;
        if splits > 8192 {
            return None;
        }
        let mut mid = left.plus(right)?.over(Rational::from_int(2))?;
        let mut guard = 0usize;
        while union.evaluate(mid)? == Rational::ZERO {
            guard += 1;
            if guard > 4096 {
                return None;
            }
            mid = left.plus(mid)?.over(Rational::from_int(2))?;
        }
        let in_left = sturm_count(&union_chain, left, mid)?;
        if in_left > count {
            return None;
        }
        pending.push((left, mid, in_left));
        pending.push((mid, right, count - in_left));
    }
    isolated.sort_by(|a, b| compare(a.0, b.0).unwrap_or(Ordering::Equal));
    for (left, right) in &isolated {
        for (index, chain) in odd_chains.iter().enumerate() {
            let flips = match chain {
                Some(chain) => sturm_count(chain, *left, *right)?,
                None => 0,
            };
            if flips > 1 {
                return None;
            }
            if flips == 1 {
                signs[index] = -signs[index];
            }
        }
        if signs.iter().all(|sign| *sign > 0) {
            return Some(true);
        }
    }
    Some(false)
}

/// The normalized `1 - u²` radicand of one inverse atom, as a numerator
/// and denominator pair.
fn inv_radicand(arg: &RationalFunction) -> Result<(Polynomial, Polynomial), StepError> {
    let square = arg.mul(arg).map_err(rf_step)?;
    let radicand =
        RationalFunction::constant(Rational::ONE).add(&square, true).map_err(rf_step)?;
    let normalized = normalize_rf(&radicand)?;
    Ok((normalized.numerator, normalized.denominator))
}

/// A written side must be defined on some open interval. Collect its
/// inverse and square-root radicands (a zero coefficient does not remove
/// an atom key) and refuse when they are never positive together.
fn ensure_open_domain(form: &MixedForm) -> Result<(), StepError> {
    let mut radicands: Vec<(Polynomial, Polynomial)> = Vec::new();
    let mut atoms: Vec<InvAtom> = Vec::new();
    for atom in [&form.value.num.inv, &form.value.den.inv].into_iter().flatten() {
        if !atoms.iter().any(|existing| inv_atom_eq(existing, atom)) {
            atoms.push(atom.clone());
        }
    }
    for atom in &atoms {
        if atom.kind != InvKind::Atan {
            radicands.push(inv_radicand(&atom.arg)?);
        }
    }
    let mut sqrt_radicands: Vec<Polynomial> = Vec::new();
    for radicand in [&form.value.num.sqrt, &form.value.den.sqrt].into_iter().flatten() {
        if !sqrt_radicands.contains(radicand) {
            sqrt_radicands.push(radicand.clone());
        }
    }
    for radicand in sqrt_radicands {
        radicands.push((radicand, Polynomial::constant(Rational::ONE)));
    }
    for (num, den) in &form.nonneg {
        radicands.push((num.clone(), den.clone()));
    }
    if radicands_positive_together(&radicands) != Some(true) {
        return Err(StepError::Undefined);
    }
    Ok(())
}

/// The written argument of an inverse atom as a normalized rational
/// function, read before the argument's own walk as the recursive walk did.
fn inv_atom_arg(arg: &Expr) -> Result<RationalFunction, StepError> {
    normalize_rf(&RationalFunction::from_expr(arg).map_err(rf_step)?)
}

/// An inverse-trigonometric atom over a rational argument. Arcsine and
/// arccosine also record the `(1 - u²)` factor their derivative excludes;
/// arctangent is defined everywhere its argument is.
fn mixed_inv_form(
    kind: InvKind,
    atom_arg: RationalFunction,
    inner: MixedForm,
) -> Result<MixedForm, StepError> {
    let value = MixedCanon::from_atom(AtomPoly::inv_term(InvAtom {
        kind,
        arg: atom_arg.clone(),
    }));
    let mut poles = inner.poles;
    let mut nonneg = inner.nonneg;
    if kind != InvKind::Atan {
        let (numerator, denominator) = inv_radicand(&atom_arg)?;
        // The normalized radicand decides the domain, not the written
        // argument: a constant reached only after cancellation, such as
        // `asin((x+2)-x)`, and an everywhere-outside argument, such as
        // `asin(2+x^2)`, must be refused here so no zero factor can erase
        // the undefined term. The identically zero radicand (a constant
        // argument of `1` or `-1`) is never positive and refuses with them.
        if radicand_positive_somewhere(&numerator, &denominator) != Some(true) {
            return Err(StepError::Undefined);
        }
        merge_factors(
            &mut poles,
            vec![AtomPoly::mixed(MixedPoly::from_polynomial(&numerator))],
        );
        merge_nonneg(&mut nonneg, vec![(numerator, denominator)]);
    }
    let zeros = match kind {
        InvKind::Acos => {
            let shifted = inner.value.sub(&MixedCanon::constant(Algebraic::ONE))?;
            vec![shifted.num]
        }
        _ => vec![inner.value.num.clone()],
    };
    Ok(MixedForm { value, poles, zeros, nonneg })
}

/// Whether every claimed pole factor is already an original pole factor, or
/// a polynomial factor with no real roots at all. A narrower written domain
/// is the only thing left to hunt an exact witness for.
fn poles_covered(claimed: &[AtomPoly], original: &[AtomPoly]) -> Result<bool, StepError> {
    for factor in claimed {
        if factor.is_constant_factor() {
            continue;
        }
        if original
            .iter()
            .any(|candidate| factor.proportional(candidate).unwrap_or(false))
        {
            continue;
        }
        if pure_x_factor_has_no_real_roots(factor) {
            continue;
        }
        return Ok(false);
    }
    Ok(true)
}

fn pure_x_factor_has_no_real_roots(factor: &AtomPoly) -> bool {
    if factor.inv.is_some()
        || factor.sqrt.is_some()
        || factor.terms.len() != 1
        || !factor.terms[0][1].is_zero()
    {
        return false;
    }
    let mixed = &factor.terms[0][0];
    if !mixed.b.is_empty() || mixed.a.len() > 1 {
        return false;
    }
    let Some(values) = mixed.a.first() else {
        return false;
    };
    let Some(poly) = x_to_polynomial(values) else {
        return false;
    };
    if poly.degree().unwrap_or(0) < 1 {
        return true;
    }
    matches!(poly.real_roots(), Ok(0))
}

/// An exact value at a special angle, as a rational function in `π` with
/// algebraic coefficients. Substituting `x = kπ` turns `x` powers into `π`
/// powers; equality of two such forms is decided coefficient by
/// coefficient, which is exact because `π` is transcendental.
#[derive(Clone, Debug)]
struct PiForm {
    num: XPoly,
    den: XPoly,
}

impl PiForm {
    fn zero() -> Self {
        Self { num: Vec::new(), den: vec![Algebraic::ONE] }
    }

    fn constant(value: Algebraic) -> Self {
        Self { num: x_const(value), den: vec![Algebraic::ONE] }
    }

    fn is_zero(&self) -> bool {
        self.num.is_empty()
    }

    fn is_constant_alg(&self) -> Option<Algebraic> {
        if self.num.len() > 1 || self.den.len() != 1 {
            return None;
        }
        let numerator = self.num.first().copied().unwrap_or(Algebraic::ZERO);
        numerator.div(self.den[0])
    }

    fn add(&self, o: &Self) -> Option<Self> {
        Some(Self {
            num: x_add(&x_mul(&self.num, &o.den).ok()?, &x_mul(&o.num, &self.den).ok()?).ok()?,
            den: x_mul(&self.den, &o.den).ok()?,
        })
    }

    fn mul(&self, o: &Self) -> Option<Self> {
        Some(Self {
            num: x_mul(&self.num, &o.num).ok()?,
            den: x_mul(&self.den, &o.den).ok()?,
        })
    }

    fn div(&self, o: &Self) -> Option<Self> {
        if o.is_zero() {
            return None;
        }
        Some(Self {
            num: x_mul(&self.num, &o.den).ok()?,
            den: x_mul(&self.den, &o.num).ok()?,
        })
    }

    fn pow(&self, by: usize) -> Option<Self> {
        let mut out = Self::constant(Algebraic::ONE);
        for _ in 0..by {
            out = out.mul(self)?;
        }
        Some(out)
    }

    /// `Some(true)` and `Some(false)` are exact equality verdicts;
    /// `None` means the bounded arithmetic could not decide.
    fn eq_cross(&self, o: &Self) -> Option<bool> {
        Some(x_mul(&self.num, &o.den).ok()? == x_mul(&o.num, &self.den).ok()?)
    }

    /// The canonical exact string, such as `-4/π^2`. Never a decimal.
    fn display(&self) -> String {
        let scale = self.den.iter().find(|value| !value.is_zero()).copied();
        let (num, den) = match scale {
            Some(factor) if factor != Algebraic::ONE => {
                let scaled = |values: &XPoly| -> XPoly {
                    values
                        .iter()
                        .map(|value| value.div(factor).unwrap_or(*value))
                        .collect()
                };
                (scaled(&self.num), scaled(&self.den))
            }
            _ => (self.num.clone(), self.den.clone()),
        };
        let numerator = pi_poly_display(&num);
        if den.len() == 1 && den[0] == Algebraic::ONE {
            return numerator;
        }
        let denominator = pi_poly_display(&den);
        let wrap = |text: &str| {
            if text.contains('+') || text.contains(" - ") {
                format!("({text})")
            } else {
                text.to_owned()
            }
        };
        let denominator_text = wrap(&denominator);
        format!("{}/{denominator_text}", wrap(&numerator))
    }
}

fn pi_poly_display(values: &XPoly) -> String {
    let mut out = String::new();
    let mut first = true;
    for (power, coeff) in values.iter().enumerate() {
        if coeff.is_zero() {
            continue;
        }
        let negative = coeff.display().starts_with('-');
        let magnitude = if negative {
            coeff.neg().unwrap_or(*coeff)
        } else {
            *coeff
        };
        let body = match power {
            0 => magnitude.display(),
            1 if magnitude == Algebraic::ONE => "π".to_owned(),
            1 => format!("{}π", magnitude.display()),
            _ if magnitude == Algebraic::ONE => format!("π^{power}"),
            _ => format!("{}π^{power}", magnitude.display()),
        };
        if first {
            if negative {
                out.push('-');
            }
        } else if negative {
            out.push_str(" - ");
        } else {
            out.push_str(" + ");
        }
        out.push_str(&body);
        first = false;
    }
    if first { "0".to_owned() } else { out }
}

fn pi_variable(turns: Rational) -> PiForm {
    PiForm {
        num: x_trim(vec![Algebraic::ZERO, Algebraic::from_rat(turns)]),
        den: vec![Algebraic::ONE],
    }
}

fn pi_eval_polynomial(poly: &Polynomial, x: &PiForm) -> Option<PiForm> {
    let mut total = PiForm::zero();
    for (power, coeff) in poly.coeffs.iter().enumerate() {
        let term = PiForm::constant(Algebraic::from_rat(*coeff)).mul(&x.pow(power)?)?;
        total = total.add(&term)?;
    }
    Some(total)
}

fn pi_eval_mixed(poly: &MixedPoly, x: &PiForm, s: Algebraic, c: Algebraic) -> Option<PiForm> {
    let mut total = PiForm::zero();
    for in_b in [false, true] {
        let part = if in_b { &poly.b } else { &poly.a };
        for (s_pow, coefficients) in part.iter().enumerate() {
            let sine = algebraic_pow(s, s_pow).ok()?;
            for (x_pow, coeff) in coefficients.iter().enumerate() {
                if coeff.is_zero() {
                    continue;
                }
                let mut constant = coeff.mul(sine)?;
                if in_b {
                    constant = constant.mul(c)?;
                }
                let term = PiForm::constant(constant).mul(&x.pow(x_pow)?)?;
                total = total.add(&term)?;
            }
        }
    }
    Some(total)
}

/// Exact atom evaluation at one special angle. A square root of a negative
/// constant, or an arcsine outside its domain, is undefined there; an atom
/// whose value the bounded forms cannot name is unsupported.
enum AtomEval {
    Defined(PiForm),
    Undefined,
    Unsupported,
}

fn pi_eval_atom(poly: &AtomPoly, angle: TrigAngle, s: Algebraic, c: Algebraic) -> AtomEval {
    pi_eval_atom_inner(poly, angle, s, c).unwrap_or(AtomEval::Unsupported)
}

fn pi_eval_atom_inner(
    poly: &AtomPoly,
    angle: TrigAngle,
    s: Algebraic,
    c: Algebraic,
) -> Option<AtomEval> {
    use AtomEval::{Defined, Undefined};
    let x = pi_variable(angle.turns);
    let inv_needed = poly.inv.is_some()
        && poly
            .terms
            .iter()
            .skip(1)
            .any(|pair| !pair[0].is_zero() || !pair[1].is_zero());
    // Definedness is checked whenever an atom key is present, even when
    // every coefficient is zero: a value witness may only cite a point
    // where both sides are defined, so a term such as `0*asin(2+x)` must
    // not be silently skipped. Only the atom's value may be skipped.
    // Arctangent needs no range check: it is defined wherever its
    // argument is, so a skipped value needs only a nonzero denominator.
    let inv_value = match &poly.inv {
        None => PiForm::constant(Algebraic::ONE),
        Some(atom) => {
            let numerator = pi_eval_polynomial(&atom.arg.numerator, &x)?;
            let denominator = pi_eval_polynomial(&atom.arg.denominator, &x)?;
            if denominator.is_zero() {
                return Some(Undefined);
            }
            if atom.kind == InvKind::Atan && !inv_needed {
                PiForm::constant(Algebraic::ONE)
            } else {
                let value = numerator.div(&denominator)?.is_constant_alg()?;
                if atom.kind != InvKind::Atan {
                    if let Some(rational) = value.rational() {
                        let below = matches!(
                            compare(rational, Rational::from_int(-1)),
                            Ok(Ordering::Less)
                        );
                        let above = matches!(
                            compare(rational, Rational::ONE),
                            Ok(Ordering::Greater)
                        );
                        if below || above {
                            return Some(Undefined);
                        }
                    }
                }
                if inv_needed {
                    let principal = inverse_angle_value(atom.kind, value)?;
                    pi_variable(principal.turns)
                } else {
                    PiForm::constant(Algebraic::ONE)
                }
            }
        }
    };
    let sqrt_needed = poly
        .terms
        .iter()
        .any(|pair| !pair[1].is_zero());
    let sqrt_value = match &poly.sqrt {
        None => PiForm::constant(Algebraic::ONE),
        Some(radicand) => {
            let value = pi_eval_polynomial(radicand, &x)?.is_constant_alg()?;
            let rational = value.rational()?;
            if matches!(compare(rational, Rational::ZERO), Ok(Ordering::Less)) {
                return Some(Undefined);
            }
            if sqrt_needed {
                if rational.is_zero() {
                    PiForm::constant(Algebraic::ZERO)
                } else {
                    PiForm::constant(Algebraic::sqrt_rational(rational)?)
                }
            } else {
                PiForm::constant(Algebraic::ONE)
            }
        }
    };
    let mut total = PiForm::zero();
    for (inv_pow, pair) in poly.terms.iter().enumerate() {
        for (parity, coeff_poly) in pair.iter().enumerate() {
            if coeff_poly.is_zero() {
                continue;
            }
            let coeff = pi_eval_mixed(coeff_poly, &x, s, c)?;
            let term = coeff
                .mul(&inv_value.pow(inv_pow)?)?
                .mul(&sqrt_value.pow(parity)?)?;
            total = total.add(&term)?;
        }
    }
    Some(Defined(total))
}

/// Exact evaluation at one special angle, with `x` set to that angle.
enum MixedEval {
    Defined(PiForm),
    Undefined,
    Unsupported,
}

fn eval_canon_pi(canon: &MixedCanon, angle: TrigAngle) -> MixedEval {
    let Some((s, c)) = special_sin_cos(angle.turns) else {
        return MixedEval::Unsupported;
    };
    let (num, den) = (pi_eval_atom(&canon.num, angle, s, c), pi_eval_atom(&canon.den, angle, s, c));
    match (num, den) {
        (AtomEval::Defined(num), AtomEval::Defined(den)) => {
            if den.is_zero() {
                return MixedEval::Undefined;
            }
            match num.div(&den) {
                Some(value) => MixedEval::Defined(value),
                None => MixedEval::Unsupported,
            }
        }
        (AtomEval::Undefined, _) | (_, AtomEval::Undefined) => MixedEval::Undefined,
        _ => MixedEval::Unsupported,
    }
}

/// Exact evaluation at the rational point `x = 0`, the one rational point
/// where the trigonometric values are also exact constants.
enum ZeroEval {
    Defined(Algebraic),
    Undefined,
    Unsupported,
}

fn angle_zero() -> TrigAngle {
    TrigAngle {
        turns: Rational::ZERO,
        unit: AngleUnit::Radians,
    }
}

fn eval_canon_zero(canon: &MixedCanon) -> ZeroEval {
    match eval_canon_pi(canon, angle_zero()) {
        MixedEval::Defined(value) => match value.is_constant_alg() {
            Some(algebraic) => ZeroEval::Defined(algebraic),
            None => ZeroEval::Unsupported,
        },
        MixedEval::Undefined => ZeroEval::Undefined,
        MixedEval::Unsupported => ZeroEval::Unsupported,
    }
}

fn mixed_value_witness(
    derivative: &MixedCanon,
    claimed: &MixedCanon,
) -> Option<DerivativeEvidence> {
    match (eval_canon_zero(derivative), eval_canon_zero(claimed)) {
        (ZeroEval::Defined(actual), ZeroEval::Defined(given)) if actual != given => {
            return Some(DerivativeEvidence::TrigValue {
                at: angle_zero(),
                actual: Box::new(actual),
                claimed: Box::new(given),
            });
        }
        (ZeroEval::Defined(_), ZeroEval::Undefined) => {
            return Some(DerivativeEvidence::Domain {
                at: Rational::ZERO,
            });
        }
        _ => {}
    }
    for angle in trig_witness_angles() {
        if angle.turns.is_zero() {
            continue;
        }
        match (eval_canon_pi(derivative, angle), eval_canon_pi(claimed, angle)) {
            (MixedEval::Defined(actual), MixedEval::Defined(given))
                if actual.eq_cross(&given) == Some(false) =>
            {
                return Some(DerivativeEvidence::MixedTrigValue {
                    at: angle,
                    actual: actual.display(),
                    claimed: given.display(),
                });
            }
            (MixedEval::Defined(_), MixedEval::Undefined) => {
                return Some(DerivativeEvidence::TrigDomain { at: angle });
            }
            _ => {}
        }
    }
    None
}

fn mixed_domain_witness(
    derivative: &MixedCanon,
    claimed: &MixedCanon,
) -> Option<DerivativeEvidence> {
    if matches!(
        (eval_canon_zero(derivative), eval_canon_zero(claimed)),
        (ZeroEval::Defined(_), ZeroEval::Undefined)
    ) {
        return Some(DerivativeEvidence::Domain {
            at: Rational::ZERO,
        });
    }
    for angle in trig_witness_angles() {
        if angle.turns.is_zero() {
            continue;
        }
        if matches!(
            (eval_canon_pi(derivative, angle), eval_canon_pi(claimed, angle)),
            (MixedEval::Defined(_), MixedEval::Undefined)
        ) {
            return Some(DerivativeEvidence::TrigDomain { at: angle });
        }
    }
    None
}

/// Checks a mixed rational-and-trigonometric derivative claim by exact
/// symbolic differentiation. A green verdict needs canonical equality and
/// written-domain coverage; a red verdict names an exact point.
pub(super) fn mixed_derivative_claim(
    expression: &Expr,
    written: &Expr,
) -> Result<DerivativeCheck, StepError> {
    let function = mixed_form(expression)?;
    let claimed = mixed_form(written)?;
    ensure_open_domain(&function)?;
    ensure_open_domain(&claimed)?;
    if function.value.den.is_zero() || claimed.value.den.is_zero() {
        return Err(StepError::Undefined);
    }
    let derivative = function.value.derivative()?;
    let domain = if function.poles.is_empty() {
        DerivativeDomain::AllReals
    } else {
        DerivativeDomain::Unlisted
    };
    // Different atoms (a different square-root radicand, say) can never be
    // equivalent; that refusal routes to the exact-witness hunt instead of
    // greying a claim whose values are provably different at a named point.
    let equal = match derivative.equivalent(&claimed.value) {
        Ok(equal) => equal,
        Err(StepError::UnsupportedDerivative) => false,
        Err(error) => return Err(error),
    };
    if equal {
        if poles_covered(&claimed.poles, &function.poles)?
            && nonneg_covered(&claimed.nonneg, &function.nonneg)
        {
            return Ok(DerivativeCheck::Right { domain });
        }
        return match mixed_domain_witness(&derivative, &claimed.value) {
            Some(evidence) => Ok(DerivativeCheck::Wrong { evidence }),
            None => Err(StepError::UnprovenTrigDomain),
        };
    }
    match mixed_value_witness(&derivative, &claimed.value) {
        Some(evidence) => Ok(DerivativeCheck::Wrong { evidence }),
        None => Err(StepError::UnprovenTrig),
    }
}

/// The canonical mixed form of one written expression, for the limit
/// lane's bounded L'Hôpital path. The caller proves its own preconditions;
/// this is only the conversion the derivative lane already accepts.
pub(super) fn mixed_form_canon(expr: &Expr) -> Result<MixedCanon, StepError> {
    Ok(mixed_form(expr)?.value)
}

/// The exact derivative of a canonical mixed form, for the limit lane.
pub(super) fn mixed_canon_derivative(canon: &MixedCanon) -> Result<MixedCanon, StepError> {
    canon.derivative()
}

/// The exact algebraic value at `x = 0`, the one rational point where the
/// trigonometric values are also exact constants, when defined there.
pub(super) fn mixed_canon_eval_zero(canon: &MixedCanon) -> Option<Algebraic> {
    match eval_canon_zero(canon) {
        ZeroEval::Defined(value) => Some(value),
        ZeroEval::Undefined | ZeroEval::Unsupported => None,
    }
}

/// Whether the canonical form is identically zero.
pub(super) fn mixed_canon_is_zero(canon: &MixedCanon) -> bool {
    canon.is_zero()
}

/// The rational function the form denotes, when it is purely rational.
pub(super) fn mixed_canon_as_rational(canon: &MixedCanon) -> Option<RationalFunction> {
    pure_rational_rf(canon).ok()
}

/// Whether the written expression is defined at `x = 0`: every written pole
/// factor is defined and nonzero there.
pub(super) fn mixed_written_defined_at_zero(expr: &Expr) -> bool {
    let Ok(form) = mixed_form(expr) else {
        return false;
    };
    let angle = angle_zero();
    let Some((sin, cos)) = special_sin_cos(angle.turns) else {
        return false;
    };
    form.poles.iter().all(|pole| {
        matches!(
            pi_eval_atom(pole, angle, sin, cos),
            AtomEval::Defined(value) if !value.is_zero()
        )
    })
}
