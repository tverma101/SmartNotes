use super::derivative::{covers_real_roots, exact_value};
use super::*;

/// A constant logarithm. A prime power keeps its prime factor, so
/// `ln(4) = 2ln(2)` has one key. A rational with more than one prime factor is
/// kept as one opaque exact key: `ln(6)` is never rewritten as
/// `ln(2) + ln(3)`, because that rewrite would need a reciprocal of a sum in
/// forms such as `log_6(x)`. The two spellings are related, so a structural
/// mismatch involving an opaque key is grey, never red.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum ConstantLog {
    Prime(i128),
    Composite(Rational),
}

impl ConstantLog {
    pub(super) fn value(&self) -> Rational {
        match self {
            ConstantLog::Prime(p) => Rational::from_int(*p),
            ConstantLog::Composite(value) => *value,
        }
    }

    fn key(&self) -> String {
        match self {
            ConstantLog::Prime(p) => format!("p{p}"),
            ConstantLog::Composite(value) => {
                format!("c{}/{}", value.numer(), value.denom())
            }
        }
    }

    fn text(&self) -> String {
        format!("ln({})", rational_text(self.value()))
    }
}

/// An exact linear combination of rational numbers and constant logarithms.
/// This is the exponent of an exp atom, and the coefficient of a log atom.
/// Multiplication between two log components is refused: products such as
/// `ln(2)ln(3)` are not needed by the bounded derivative rules and are not
/// proven independent here.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct LogScalar {
    pub(super) rational: Rational,
    pub(super) logs: Vec<(ConstantLog, Rational)>,
}

impl LogScalar {
    fn zero() -> Self {
        LogScalar {
            rational: Rational::ZERO,
            logs: Vec::new(),
        }
    }

    fn rational(value: Rational) -> Self {
        LogScalar {
            rational: value,
            logs: Vec::new(),
        }
    }

    fn is_zero(&self) -> bool {
        self.rational.is_zero() && self.logs.is_empty()
    }

    fn is_rational(&self) -> bool {
        self.logs.is_empty()
    }

    /// Expands any opaque composite key into its primes, combines equal
    /// primes, then re-collapses a multi-prime sum to one primitive composite
    /// key. A coefficient stays outside the key, so `2ln(6)` and `ln(36)`
    /// share one representation. This normalization is what lets `2^x·3^x`
    /// and `6^x` meet, and what keeps a linear log sum from becoming a hidden
    /// equality. Products of logarithms are never created here.
    fn normalize(&mut self) -> Result<(), StepError> {
        let mut primes: Vec<(i128, Rational)> = Vec::new();
        for (key, coefficient) in self.logs.drain(..) {
            match key {
                ConstantLog::Prime(prime) => {
                    add_log_factor(&mut primes, prime, coefficient)?;
                }
                ConstantLog::Composite(value) => {
                    let numerator = factor_positive(value.numer().unsigned_abs())
                        .ok_or(StepError::UnsupportedDerivative)?;
                    let denominator = factor_positive(value.denom().unsigned_abs())
                        .ok_or(StepError::UnsupportedDerivative)?;
                    for (prime, power) in numerator {
                        let power = Rational::from_int(power as i128);
                        add_log_factor(
                            &mut primes,
                            prime,
                            coefficient.times(power).ok_or(StepError::Overflow)?,
                        )?;
                    }
                    for (prime, power) in denominator {
                        let power = Rational::from_int(-(power as i128));
                        add_log_factor(
                            &mut primes,
                            prime,
                            coefficient.times(power).ok_or(StepError::Overflow)?,
                        )?;
                    }
                }
            }
        }
        primes.retain(|(_, coefficient)| !coefficient.is_zero());
        primes.sort_by_key(|(prime, _)| *prime);
        self.logs.clear();
        if primes.is_empty() {
            return Ok(());
        }
        if primes.len() == 1 {
            let (prime, coefficient) = primes[0];
            self.logs.push((ConstantLog::Prime(prime), coefficient));
            return Ok(());
        }
        let mut common_denominator = 1i128;
        for (_, coefficient) in &primes {
            common_denominator =
                lcm(common_denominator, coefficient.denom()).ok_or(StepError::Overflow)?;
        }
        let mut integers = Vec::new();
        let mut divisor = 0i128;
        for (_, coefficient) in &primes {
            let scale = common_denominator / coefficient.denom();
            let integer = coefficient
                .numer()
                .checked_mul(scale)
                .ok_or(StepError::Overflow)?;
            divisor = gcd(divisor, integer).ok_or(StepError::Overflow)?;
            integers.push(integer);
        }
        if divisor == 0 {
            return Ok(());
        }
        let factor = Rational::new(divisor, common_denominator).ok_or(StepError::Overflow)?;
        let mut value = Rational::ONE;
        for ((prime, _), integer) in primes.iter().zip(integers) {
            let power = i32::try_from(integer / divisor).map_err(|_| StepError::Overflow)?;
            value = value
                .times(
                    Rational::from_int(*prime)
                        .pow(power)
                        .ok_or(StepError::Overflow)?,
                )
                .ok_or(StepError::Overflow)?;
        }
        self.logs.push((ConstantLog::Composite(value), factor));
        Ok(())
    }

    fn add(&self, other: &Self) -> Result<Self, StepError> {
        let mut out = self.clone();
        out.rational = out
            .rational
            .plus(other.rational)
            .ok_or(StepError::Overflow)?;
        for (key, value) in &other.logs {
            if let Some((_, current)) = out.logs.iter_mut().find(|(seen, _)| seen == key) {
                *current = current.plus(*value).ok_or(StepError::Overflow)?;
            } else {
                out.logs.push((key.clone(), *value));
            }
        }
        out.normalize()?;
        Ok(out)
    }

    fn neg(&self) -> Result<Self, StepError> {
        let mut out = self.clone();
        out.rational = out.rational.negated().ok_or(StepError::Overflow)?;
        for (_, value) in &mut out.logs {
            *value = value.negated().ok_or(StepError::Overflow)?;
        }
        out.normalize()?;
        Ok(out)
    }

    fn sub(&self, other: &Self) -> Result<Self, StepError> {
        self.add(&other.neg()?)
    }

    fn scale(&self, by: Rational) -> Result<Self, StepError> {
        let mut out = self.clone();
        out.rational = out.rational.times(by).ok_or(StepError::Overflow)?;
        for (_, value) in &mut out.logs {
            *value = value.times(by).ok_or(StepError::Overflow)?;
        }
        out.normalize()?;
        Ok(out)
    }

    fn components(&self) -> Vec<(Option<ConstantLog>, Rational)> {
        let mut out = Vec::new();
        if !self.rational.is_zero() {
            out.push((None, self.rational));
        }
        for (key, value) in &self.logs {
            if !value.is_zero() {
                out.push((Some(key.clone()), *value));
            }
        }
        out
    }

    fn text(&self) -> String {
        let mut pieces = Vec::new();
        if !self.rational.is_zero() {
            pieces.push(rational_text(self.rational));
        }
        for (key, value) in &self.logs {
            let body = if *value == Rational::ONE {
                key.text()
            } else if *value == Rational::from_int(-1) {
                format!("-{}", key.text())
            } else {
                format!("{}·{}", rational_text(*value), key.text())
            };
            pieces.push(body);
        }
        if pieces.is_empty() {
            "0".to_string()
        } else {
            pieces.join(" + ").replace("+ -", "- ")
        }
    }
}

/// One exponential factor, `exp(slope·x + constant)`. All exponential factors
/// in a term multiply into one atom because exp(a)exp(b) = exp(a+b). A
/// constant integer multiple of a constant logarithm is pulled out into the
/// ordinary rational coefficient: `2^(x+1) = 2·2^x`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct ExpAtom {
    pub(super) slope: LogScalar,
    pub(super) constant: LogScalar,
}

impl ExpAtom {
    fn normalized(&self) -> Result<(Rational, Self), StepError> {
        let mut factor = Rational::ONE;
        let mut constant = self.constant.clone();
        let mut kept = Vec::new();
        for (key, value) in constant.logs.drain(..) {
            let whole = value.numer().div_euclid(value.denom());
            if whole != 0 {
                let whole = i32::try_from(whole).map_err(|_| StepError::Overflow)?;
                let powered = key.value().pow(whole).ok_or(StepError::Overflow)?;
                factor = factor.times(powered).ok_or(StepError::Overflow)?;
            }
            let rest = value
                .minus(Rational::from_int(value.numer().div_euclid(value.denom())))
                .ok_or(StepError::Overflow)?;
            if !rest.is_zero() {
                kept.push((key, rest));
            }
        }
        constant.logs = kept;
        constant.normalize()?;
        Ok((
            factor,
            ExpAtom {
                slope: self.slope.clone(),
                constant,
            },
        ))
    }

    fn neg(&self) -> Result<Self, StepError> {
        Ok(ExpAtom {
            slope: self.slope.neg()?,
            constant: self.constant.neg()?,
        })
    }

    fn text(&self) -> String {
        let slope = &self.slope;
        let constant = &self.constant;
        if constant.is_zero() {
            let parts = slope.logs.len() + usize::from(!slope.rational.is_zero());
            if parts == 1 && slope.rational.is_zero() {
                if let Some((key, power)) = slope.logs.first() {
                    let base = rational_text(key.value());
                    if *power == Rational::ONE {
                        return format!("{base}^x");
                    }
                    return format!("{base}^({}x)", rational_text(*power));
                }
            }
            if slope.logs.is_empty() {
                if slope.rational == Rational::ONE {
                    return "e^x".to_string();
                }
                if !slope.rational.is_zero() {
                    return format!("e^({}x)", rational_text(slope.rational));
                }
            }
        }
        if slope.is_zero() {
            return format!("e^({})", constant.text());
        }
        format!("e^({}x + {})", slope.text(), constant.text())
    }
}

/// One logarithmic factor. A variable log keeps a reduced rational-function
/// argument, so `ln(x)` and `ln(2x)` share the `ln(x)` atom with different
/// constant parts. The key does not claim that its argument is positive: that
/// is a written-domain fact, checked separately.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum LogAtom {
    Constant(ConstantLog),
    Variable { num: Polynomial, den: Polynomial },
}

impl LogAtom {
    fn key(&self) -> String {
        match self {
            LogAtom::Constant(key) => key.key(),
            LogAtom::Variable { num, den } => {
                format!("v[{}]/[{}]", polynomial_text(num), polynomial_text(den))
            }
        }
    }

    fn text(&self) -> String {
        match self {
            LogAtom::Constant(key) => key.text(),
            LogAtom::Variable { num, den } => {
                format!("ln({})", ratio_text(num, den))
            }
        }
    }
}

/// One summand: a rational function coefficient times one exponential factor
/// and any number of logarithmic factors.
#[derive(Clone, Debug)]
pub(super) struct Term {
    pub(super) coeff: RationalFunction,
    pub(super) exp: Option<ExpAtom>,
    pub(super) logs: Vec<(LogAtom, i32)>,
}

impl Term {
    fn constant(value: Rational) -> Self {
        Term {
            coeff: RationalFunction::constant(value),
            exp: None,
            logs: Vec::new(),
        }
    }

    fn variable() -> Self {
        Term {
            coeff: RationalFunction::variable(),
            exp: None,
            logs: Vec::new(),
        }
    }

    fn signature_eq(&self, other: &Self) -> bool {
        self.exp == other.exp && self.logs == other.logs
    }

    fn normalize(&mut self) -> Result<(), StepError> {
        self.logs.sort_by_key(|(atom, _)| atom.key());
        let mut merged: Vec<(LogAtom, i32)> = Vec::new();
        for (atom, power) in self.logs.drain(..) {
            if power == 0 {
                continue;
            }
            if let Some((_, current)) = merged.iter_mut().find(|(seen, _)| *seen == atom) {
                *current = current.checked_add(power).ok_or(StepError::Overflow)?;
            } else {
                merged.push((atom, power));
            }
        }
        merged.retain(|(_, power)| *power != 0);
        self.logs = merged;
        if self.coeff.numerator.is_zero() {
            self.coeff = RationalFunction::constant(Rational::ZERO);
        }
        if self
            .exp
            .as_ref()
            .is_some_and(|exp| exp.slope.is_zero() && exp.constant.is_zero())
        {
            self.exp = None;
        }
        Ok(())
    }

    fn mul(&self, other: &Self) -> Result<Self, StepError> {
        let mut coeff = self.coeff.mul(&other.coeff).map_err(StepError::Canon)?;
        let exp = match (&self.exp, &other.exp) {
            (None, None) => None,
            (Some(exp), None) | (None, Some(exp)) => Some(exp.clone()),
            (Some(left), Some(right)) => {
                let combined = ExpAtom {
                    slope: left.slope.add(&right.slope)?,
                    constant: left.constant.add(&right.constant)?,
                };
                let (factor, combined) = combined.normalized()?;
                coeff = coeff
                    .mul(&RationalFunction::constant(factor))
                    .map_err(StepError::Canon)?;
                Some(combined)
            }
        };
        let mut logs = self.logs.clone();
        for (atom, power) in &other.logs {
            if let Some((_, current)) = logs.iter_mut().find(|(seen, _)| seen == atom) {
                *current = current.checked_add(*power).ok_or(StepError::Overflow)?;
            } else {
                logs.push((atom.clone(), *power));
            }
        }
        let mut out = Term { coeff, exp, logs };
        out.normalize()?;
        Ok(out)
    }

    fn inverse(&self) -> Result<Self, StepError> {
        if self.coeff.numerator.is_zero() {
            return Err(StepError::Undefined);
        }
        let mut coeff = RationalFunction::constant(Rational::ONE)
            .div(&self.coeff)
            .map_err(StepError::Canon)?;
        let exp = match &self.exp {
            Some(exp) => {
                let negated = exp.neg()?;
                let (factor, negated) = negated.normalized()?;
                coeff = coeff
                    .mul(&RationalFunction::constant(factor))
                    .map_err(StepError::Canon)?;
                Some(negated)
            }
            None => None,
        };
        let mut out = Term {
            coeff,
            exp,
            logs: self
                .logs
                .iter()
                .map(|(atom, power)| {
                    power
                        .checked_neg()
                        .map(|value| (atom.clone(), value))
                        .ok_or(StepError::Overflow)
                })
                .collect::<Result<Vec<_>, _>>()?,
        };
        out.normalize()?;
        Ok(out)
    }

    fn derivative(&self) -> Result<Symbolic, StepError> {
        let mut out = Symbolic::empty();
        let mut coeff_derivative = self.clone();
        coeff_derivative.coeff = self.coeff.derivative().map_err(StepError::Canon)?;
        out.push(coeff_derivative)?;

        if let Some(exp) = &self.exp {
            for (constant, value) in exp.slope.components() {
                let mut term = self.clone();
                term.coeff = term
                    .coeff
                    .mul(&RationalFunction::constant(value))
                    .map_err(StepError::Canon)?;
                if let Some(constant) = constant {
                    term.logs.push((LogAtom::Constant(constant), 1));
                }
                term.normalize()?;
                out.push(term)?;
            }
        }

        for (index, (atom, power)) in self.logs.iter().enumerate() {
            let LogAtom::Variable { num, den } = atom else {
                continue;
            };
            if *power == 0 {
                continue;
            }
            let function = RationalFunction {
                numerator: num.clone(),
                denominator: den.clone(),
                exclusions: Vec::new(),
            };
            let quotient = function
                .derivative()
                .map_err(StepError::Canon)?
                .div(&function)
                .map_err(StepError::Canon)?;
            let factor = RationalFunction::constant(Rational::from_int(*power as i128))
                .mul(&quotient)
                .map_err(StepError::Canon)?;
            let mut term = self.clone();
            term.coeff = term.coeff.mul(&factor).map_err(StepError::Canon)?;
            term.logs[index].1 -= 1;
            term.normalize()?;
            out.push(term)?;
        }
        out.normalize();
        Ok(out)
    }

    fn eval(&self, at: Rational) -> Option<Rational> {
        let mut value = exact_value(&self.coeff, at)?;
        if let Some(exp) = &self.exp {
            value = value.times(eval_exp(exp, at)?)?;
        }
        for (atom, power) in &self.logs {
            let log = eval_log(atom, at)?;
            value = value.times(log.pow(*power)?)?;
        }
        Some(value)
    }

    fn text(&self) -> String {
        let mut factors = Vec::new();
        let coefficient = rational_function_text(&self.coeff);
        let coefficient_one = self.coeff.numerator.is_constant()
            && self.coeff.numerator.coeff(0) == Rational::ONE
            && self.coeff.denominator.is_constant()
            && self.coeff.denominator.coeff(0) == Rational::ONE;
        if !coefficient_one {
            factors.push(coefficient);
        }
        if let Some(exp) = &self.exp {
            factors.push(exp.text());
        }
        for (atom, power) in &self.logs {
            let body = atom.text();
            factors.push(match *power {
                1 => body,
                -1 => format!("1/{body}"),
                value => format!("{body}^{value}"),
            });
        }
        if factors.is_empty() {
            "1".to_string()
        } else {
            factors.join("·")
        }
    }
}

/// A sum of exact terms and the only symbolic object the lane compares.
#[derive(Clone, Debug, Default)]
pub(super) struct Symbolic {
    pub(super) terms: Vec<Term>,
}

impl Symbolic {
    fn empty() -> Self {
        Symbolic { terms: Vec::new() }
    }

    fn one() -> Self {
        let mut out = Symbolic::empty();
        out.push(Term::constant(Rational::ONE)).unwrap();
        out
    }

    fn from_term(term: Term) -> Self {
        let mut out = Symbolic::empty();
        out.push(term).unwrap();
        out
    }

    fn push(&mut self, mut term: Term) -> Result<(), StepError> {
        term.normalize()?;
        if term.coeff.numerator.is_zero() {
            return Ok(());
        }
        if let Some(existing) = self.terms.iter_mut().find(|seen| seen.signature_eq(&term)) {
            existing.coeff = existing
                .coeff
                .add(&term.coeff, false)
                .map_err(StepError::Canon)?;
            if existing.coeff.numerator.is_zero() {
                self.terms.retain(|seen| !seen.signature_eq(&term));
            }
        } else {
            self.terms.push(term);
            if self.terms.len() > MAX_TERMS {
                return Err(StepError::UnsupportedDerivative);
            }
        }
        Ok(())
    }

    fn add(&self, other: &Self, subtract: bool) -> Result<Self, StepError> {
        let mut out = self.clone();
        for term in &other.terms {
            if subtract {
                let mut negated = term.clone();
                negated.coeff = RationalFunction::constant(Rational::from_int(-1))
                    .mul(&negated.coeff)
                    .map_err(StepError::Canon)?;
                out.push(negated)?;
            } else {
                out.push(term.clone())?;
            }
        }
        out.normalize();
        Ok(out)
    }

    fn neg(&self) -> Result<Self, StepError> {
        Symbolic::empty().add(self, true)
    }

    fn mul(&self, other: &Self) -> Result<Self, StepError> {
        let mut out = Symbolic::empty();
        for left in &self.terms {
            for right in &other.terms {
                out.push(left.mul(right)?)?;
            }
        }
        out.normalize();
        Ok(out)
    }

    fn div(&self, other: &Self) -> Result<Self, StepError> {
        if other.terms.len() != 1 {
            return Err(StepError::UnsupportedDerivative);
        }
        let inverse = other.terms[0].inverse()?;
        let mut out = Symbolic::empty();
        for term in &self.terms {
            out.push(term.mul(&inverse)?)?;
        }
        out.normalize();
        Ok(out)
    }

    fn pow(&self, by: i32) -> Result<Self, StepError> {
        if by == 0 {
            return Ok(Symbolic::one());
        }
        if by.unsigned_abs() > MAX_SYMBOLIC_POWER {
            return Err(StepError::UnsupportedDerivative);
        }
        let base = if by < 0 {
            Symbolic::one().div(self)?
        } else {
            self.clone()
        };
        let mut out = Symbolic::one();
        for _ in 0..by.unsigned_abs() {
            out = out.mul(&base)?;
        }
        Ok(out)
    }

    /// Adds like terms and folds any linear sum of constant logarithms into
    /// the one scalar key the lane uses. `ln(2) + ln(3)` therefore becomes
    /// `ln(6)`, while a product such as `ln(2)·ln(3)` is left alone.
    fn normalize(&mut self) {
        self.terms.retain(|term| !term.coeff.numerator.is_zero());
        let terms = std::mem::take(&mut self.terms);
        struct Group {
            exp: Option<ExpAtom>,
            coeff: Option<RationalFunction>,
            logs: Vec<(ConstantLog, Rational)>,
            original: Vec<Term>,
        }
        let mut groups: Vec<Group> = Vec::new();
        let mut rest = Vec::new();
        for term in terms {
            let candidate = term.logs.len() == 1
                && matches!(term.logs[0].0, LogAtom::Constant(_))
                && term.logs[0].1 == 1;
            if !candidate {
                rest.push(term);
                continue;
            }
            let coefficient = constant_rational(&term.coeff);
            let key = if coefficient.is_some() {
                None
            } else {
                Some(term.coeff.clone())
            };
            let at = groups.iter().position(|group| {
                group.exp == term.exp
                    && match (&group.coeff, &key) {
                        (None, None) => true,
                        (Some(left), Some(right)) => same_function(left, right),
                        _ => false,
                    }
            });
            let at = match at {
                Some(at) => at,
                None => {
                    groups.push(Group {
                        exp: term.exp.clone(),
                        coeff: key,
                        logs: Vec::new(),
                        original: Vec::new(),
                    });
                    groups.len() - 1
                }
            };
            let LogAtom::Constant(constant) = &term.logs[0].0 else {
                unreachable!()
            };
            groups[at]
                .logs
                .push((constant.clone(), coefficient.unwrap_or(Rational::ONE)));
            groups[at].original.push(term);
        }
        for group in groups {
            let mut scalar = LogScalar {
                rational: Rational::ZERO,
                logs: group.logs,
            };
            if scalar.normalize().is_err() {
                rest.extend(group.original);
                continue;
            }
            if scalar.logs.is_empty() && scalar.rational.is_zero() {
                continue;
            }
            if scalar.logs.len() != 1 || !scalar.rational.is_zero() {
                rest.extend(group.original);
                continue;
            }
            let (constant, coefficient) = scalar.logs.remove(0);
            let coeff = match &group.coeff {
                Some(function) => match function.mul(&RationalFunction::constant(coefficient)) {
                    Ok(scaled) => scaled,
                    Err(_) => {
                        rest.extend(group.original);
                        continue;
                    }
                },
                None => RationalFunction::constant(coefficient),
            };
            rest.push(Term {
                coeff,
                exp: group.exp,
                logs: vec![(LogAtom::Constant(constant), 1)],
            });
        }
        self.terms = rest;
        self.terms.retain(|term| !term.coeff.numerator.is_zero());
        self.terms.sort_by_key(|term| term.text());
    }

    fn equivalent(&self, other: &Self) -> Result<bool, StepError> {
        if self.terms.len() != other.terms.len() {
            return Ok(false);
        }
        for term in &self.terms {
            let Some(other) = other.terms.iter().find(|seen| seen.signature_eq(term)) else {
                return Ok(false);
            };
            let left = term
                .coeff
                .numerator
                .mul(&other.coeff.denominator)
                .map_err(StepError::Canon)?;
            let right = other
                .coeff
                .numerator
                .mul(&term.coeff.denominator)
                .map_err(StepError::Canon)?;
            if !left.sub(&right).map_err(StepError::Canon)?.is_zero() {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn derivative(&self) -> Result<Self, StepError> {
        let mut out = Symbolic::empty();
        for term in &self.terms {
            out = out.add(&term.derivative()?, false)?;
        }
        Ok(out)
    }

    fn eval(&self, at: Rational) -> Option<Rational> {
        let mut total = Rational::ZERO;
        for term in &self.terms {
            total = total.plus(term.eval(at)?)?;
        }
        Some(total)
    }

    fn has_variable_log(&self) -> bool {
        self.terms.iter().any(|term| {
            term.logs
                .iter()
                .any(|(atom, _)| matches!(atom, LogAtom::Variable { .. }))
        })
    }

    fn has_negative_variable_log(&self) -> bool {
        self.terms.iter().any(|term| {
            term.logs
                .iter()
                .any(|(atom, power)| *power < 0 && matches!(atom, LogAtom::Variable { .. }))
        })
    }

    /// A structural mismatch is a real difference only when every term is at
    /// most linear in one constant logarithm, with no variable logarithm and
    /// no product of logarithms. Linear log sums are already normalized, so a
    /// composite key is safe here; products and powers above one are not.
    fn safe_for_symbolic_red(&self) -> bool {
        if self.has_variable_log() {
            return false;
        }
        self.terms.iter().all(|term| {
            if let Some(exp) = &term.exp {
                if exp
                    .slope
                    .logs
                    .iter()
                    .any(|(key, _)| matches!(key, ConstantLog::Composite(_)))
                    || exp
                        .constant
                        .logs
                        .iter()
                        .any(|(key, _)| matches!(key, ConstantLog::Composite(_)))
                {
                    return false;
                }
            }
            let mut keys: Vec<&ConstantLog> = Vec::new();
            for (atom, power) in &term.logs {
                let LogAtom::Constant(key) = atom else {
                    return false;
                };
                if matches!(key, ConstantLog::Composite(_)) || power.unsigned_abs() != 1 {
                    return false;
                }
                if !keys.contains(&key) {
                    keys.push(key);
                }
            }
            keys.len() <= 1
        })
    }

    fn text(&self) -> String {
        if self.terms.is_empty() {
            return "0".to_string();
        }
        let mut out = String::new();
        for term in &self.terms {
            let text = term.text();
            if out.is_empty() {
                out = text;
            } else if let Some(rest) = text.strip_prefix('-') {
                out.push_str(" - ");
                out.push_str(rest);
            } else {
                out.push_str(" + ");
                out.push_str(&text);
            }
        }
        out
    }
}

const MAX_TERMS: usize = 96;
const MAX_SYMBOLIC_POWER: u32 = 16;
const MAX_BASE: u128 = 1_000_000;

pub(super) fn polynomial_text(poly: &Polynomial) -> String {
    if poly.is_zero() {
        return "0".to_string();
    }
    let mut pieces = Vec::new();
    for power in (0..=poly.degree().unwrap_or(0)).rev() {
        let value = poly.coeff(power);
        if value.is_zero() {
            continue;
        }
        let negative = value.numer() < 0;
        let value = if negative {
            value.negated().unwrap_or(value)
        } else {
            value
        };
        let body = if power == 0 {
            rational_text(value)
        } else {
            let variable = if power == 1 {
                "x".to_string()
            } else {
                format!("x^{power}")
            };
            if value == Rational::ONE {
                variable
            } else {
                format!("{}·{variable}", rational_text(value))
            }
        };
        if pieces.is_empty() {
            pieces.push(if negative { format!("-{body}") } else { body });
        } else {
            pieces.push(if negative {
                format!("- {body}")
            } else {
                format!("+ {body}")
            });
        }
    }
    pieces.join(" ")
}

fn ratio_text(num: &Polynomial, den: &Polynomial) -> String {
    if den.is_constant() && den.coeff(0) == Rational::ONE {
        polynomial_text(num)
    } else {
        format!("({})/({})", polynomial_text(num), polynomial_text(den))
    }
}

fn rational_function_text(function: &RationalFunction) -> String {
    ratio_text(&function.numerator, &function.denominator)
}

fn constant_rational(function: &RationalFunction) -> Option<Rational> {
    if function.numerator.is_constant()
        && function.denominator.is_constant()
        && function.denominator.coeff(0) == Rational::ONE
    {
        Some(function.numerator.coeff(0))
    } else {
        None
    }
}

fn factor_positive(mut n: u128) -> Option<Vec<(i128, i32)>> {
    if n == 0 || n > MAX_BASE {
        return None;
    }
    let mut factors = Vec::new();
    let mut p = 2u128;
    while p * p <= n {
        if n.is_multiple_of(p) {
            let mut count = 0i32;
            while n.is_multiple_of(p) {
                n /= p;
                count += 1;
            }
            factors.push((i128::try_from(p).ok()?, count));
        }
        p += if p == 2 { 1 } else { 2 };
    }
    if n > 1 {
        factors.push((i128::try_from(n).ok()?, 1));
    }
    Some(factors)
}

fn add_log_factor(
    map: &mut Vec<(i128, Rational)>,
    prime: i128,
    coefficient: Rational,
) -> Result<(), StepError> {
    if coefficient.is_zero() {
        return Ok(());
    }
    if let Some((_, current)) = map.iter_mut().find(|(seen, _)| *seen == prime) {
        *current = current.plus(coefficient).ok_or(StepError::Overflow)?;
    } else {
        map.push((prime, coefficient));
    }
    Ok(())
}

/// The exact constant-log scalar for a positive rational. The normalizer
/// expands the opaque key, so a single prime stays prime and a primitive
/// multi-prime ratio becomes the one composite key.
fn constant_log_scalar(value: Rational) -> Result<LogScalar, StepError> {
    if value.numer() <= 0 || value == Rational::ONE {
        return Err(StepError::Undefined);
    }
    let mut scalar = LogScalar {
        rational: Rational::ZERO,
        logs: vec![(ConstantLog::Composite(value), Rational::ONE)],
    };
    scalar.normalize()?;
    Ok(scalar)
}

fn scalar_symbolic(scalar: &LogScalar) -> Result<Symbolic, StepError> {
    let mut out = Symbolic::empty();
    if !scalar.rational.is_zero() {
        out.push(Term::constant(scalar.rational))?;
    }
    for (key, value) in &scalar.logs {
        out.push(Term {
            coeff: RationalFunction::constant(*value),
            exp: None,
            logs: vec![(LogAtom::Constant(key.clone()), 1)],
        })?;
    }
    out.normalize();
    Ok(out)
}

/// The exact constant part of a natural log of a positive rational.
fn constant_log_symbolic(value: Rational) -> Result<Symbolic, StepError> {
    if value.numer() <= 0 {
        return Err(StepError::Undefined);
    }
    if value == Rational::ONE {
        return Ok(Symbolic::empty());
    }
    scalar_symbolic(&constant_log_scalar(value)?)
}

fn positive_content(poly: &Polynomial) -> Option<Rational> {
    let mut numerator = 0i128;
    let mut denominator = 1i128;
    for value in &poly.coeffs {
        if value.is_zero() {
            continue;
        }
        numerator = gcd(numerator, value.numer())?;
        denominator = lcm(denominator, value.denom())?;
    }
    Rational::new(numerator, denominator)
}

/// Reduces a rational-function log argument to a positive constant part and
/// one canonical variable key. A resulting constant is refused unless it is
/// positive, because a real logarithm has no value there.
fn normalized_log_argument(
    function: &RationalFunction,
) -> Result<(Rational, Option<LogAtom>), StepError> {
    if function.numerator.is_zero() || function.denominator.is_zero() {
        return Err(StepError::Undefined);
    }
    let common = function
        .numerator
        .gcd_poly(&function.denominator)
        .map_err(StepError::Canon)?;
    let mut num = function
        .numerator
        .div_exact(&common)
        .map_err(StepError::Canon)?;
    let mut den = function
        .denominator
        .div_exact(&common)
        .map_err(StepError::Canon)?;
    let leading = den.leading();
    if leading.is_zero() {
        return Err(StepError::Undefined);
    }
    num = num.divide(leading).map_err(StepError::Canon)?;
    den = den.divide(leading).map_err(StepError::Canon)?;
    if num.is_zero() {
        return Err(StepError::Undefined);
    }
    let content = positive_content(&num).ok_or(StepError::Undefined)?;
    num = num.divide(content).map_err(StepError::Canon)?;
    if num.is_constant() && den.is_constant() {
        let value = content
            .times(num.coeff(0))
            .and_then(|value| value.over(den.coeff(0)))
            .ok_or(StepError::Overflow)?;
        if value.numer() <= 0 {
            return Err(StepError::Undefined);
        }
        return Ok((value, None));
    }
    Ok((content, Some(LogAtom::Variable { num, den })))
}

fn log_of_rational(function: &RationalFunction) -> Result<Symbolic, StepError> {
    let (constant, key) = normalized_log_argument(function)?;
    let mut out = constant_log_symbolic(constant)?;
    if let Some(key) = key {
        out.push(Term {
            coeff: RationalFunction::constant(Rational::ONE),
            exp: None,
            logs: vec![(key, 1)],
        })?;
    }
    Ok(out)
}

fn natural_log(argument: &Expr) -> Result<Symbolic, StepError> {
    match argument {
        Expr::E => Ok(Symbolic::one()),
        Expr::Number(value) => constant_log_symbolic(*value),
        Expr::Abs(inner) => {
            // `ln|f|` has the canonical form of `ln f` up to the sign of
            // `f`: the absolute value only widens the domain, so flip the
            // rational function to its positive-leading-coefficient form.
            let mut function = RationalFunction::from_expr(inner)
                .map_err(|_| StepError::UnsupportedDerivative)?;
            if function.denominator.leading().numer() < 0 {
                function.numerator = function
                    .numerator
                    .neg()
                    .map_err(|_| StepError::UnsupportedDerivative)?;
                function.denominator = function
                    .denominator
                    .neg()
                    .map_err(|_| StepError::UnsupportedDerivative)?;
            }
            if function.numerator.leading().numer() < 0 {
                function.numerator = function
                    .numerator
                    .neg()
                    .map_err(|_| StepError::UnsupportedDerivative)?;
            }
            log_of_rational(&function)
        }
        _ => {
            let function = RationalFunction::from_expr(argument)
                .map_err(|_| StepError::UnsupportedDerivative)?;
            log_of_rational(&function)
        }
    }
}

fn log_from_expression(base: &Expr, argument: &Expr) -> Result<Symbolic, StepError> {
    match base {
        Expr::E => natural_log(argument),
        _ => {
            let value = rational_constant(base).ok_or(StepError::UnsupportedDerivative)?;
            if value.numer() <= 0 || value == Rational::ONE {
                return Err(StepError::Undefined);
            }
            let divisor = scalar_symbolic(&constant_log_scalar(value)?)?;
            natural_log(argument)?.div(&divisor)
        }
    }
}

/// Reads an affine expression whose coefficients are exact rational/log
/// constants. A product of two logarithmic constants is refused, and so is
/// any shape that is not affine in `x`.
fn linear_scalar(expr: &Expr) -> Option<(LogScalar, LogScalar)> {
    match expr {
        Expr::Number(value) => Some((LogScalar::zero(), LogScalar::rational(*value))),
        Expr::X => Some((LogScalar::rational(Rational::ONE), LogScalar::zero())),
        Expr::Neg(inner) => {
            let (slope, constant) = linear_scalar(inner)?;
            Some((slope.neg().ok()?, constant.neg().ok()?))
        }
        Expr::Add(a, b) => {
            let (aslope, aconstant) = linear_scalar(a)?;
            let (bslope, bconstant) = linear_scalar(b)?;
            Some((aslope.add(&bslope).ok()?, aconstant.add(&bconstant).ok()?))
        }
        Expr::Sub(a, b) => {
            let (aslope, aconstant) = linear_scalar(a)?;
            let (bslope, bconstant) = linear_scalar(b)?;
            Some((aslope.sub(&bslope).ok()?, aconstant.sub(&bconstant).ok()?))
        }
        Expr::Mul(a, b) => {
            let (aslope, aconstant) = linear_scalar(a)?;
            let (bslope, bconstant) = linear_scalar(b)?;
            let a_constant = aslope.is_zero();
            let b_constant = bslope.is_zero();
            if a_constant && aconstant.is_rational() {
                return Some((
                    bslope.scale(aconstant.rational).ok()?,
                    bconstant.scale(aconstant.rational).ok()?,
                ));
            }
            if b_constant && bconstant.is_rational() {
                return Some((
                    aslope.scale(bconstant.rational).ok()?,
                    aconstant.scale(bconstant.rational).ok()?,
                ));
            }
            // A rational affine factor times a constant logarithmic factor
            // stays affine: `x·ln(6)` and `(2x+1)·ln(2)` are both admitted.
            if a_constant && bslope.is_rational() && bconstant.is_rational() {
                return Some((
                    aconstant.scale(bslope.rational).ok()?,
                    aconstant.scale(bconstant.rational).ok()?,
                ));
            }
            if b_constant && aslope.is_rational() && aconstant.is_rational() {
                return Some((
                    bconstant.scale(aslope.rational).ok()?,
                    bconstant.scale(aconstant.rational).ok()?,
                ));
            }
            None
        }
        Expr::Div(a, b) => {
            let (bslope, bconstant) = linear_scalar(b)?;
            if !bslope.is_zero() || !bconstant.is_rational() || bconstant.rational.is_zero() {
                return None;
            }
            let inverse = Rational::ONE.over(bconstant.rational)?;
            let (aslope, aconstant) = linear_scalar(a)?;
            Some((aslope.scale(inverse).ok()?, aconstant.scale(inverse).ok()?))
        }
        Expr::Pow(base, by) => match by {
            0 => {
                let (slope, mut constant) = linear_scalar(base)?;
                constant.normalize().ok()?;
                if !slope.is_zero() || constant.is_zero() {
                    return None;
                }
                Some((LogScalar::zero(), LogScalar::rational(Rational::ONE)))
            }
            1 => linear_scalar(base),
            _ => {
                let (slope, constant) = linear_scalar(base)?;
                if !slope.is_zero() || !constant.is_rational() {
                    return None;
                }
                Some((
                    LogScalar::zero(),
                    LogScalar::rational(constant.rational.pow(*by)?),
                ))
            }
        },
        Expr::Log { base, arg } => match (base.as_ref(), arg.as_ref()) {
            (Expr::E, Expr::Number(value)) if value.numer() > 0 && *value != Rational::ONE => {
                Some((LogScalar::zero(), constant_log_scalar(*value).ok()?))
            }
            (_, Expr::Number(value)) => {
                let base = rational_constant(base)?;
                let exact = exact_log(base, *value)?;
                Some((LogScalar::zero(), LogScalar::rational(exact)))
            }
            _ => None,
        },
        Expr::E | Expr::Exp(_, _) | Expr::Sqrt(_) | Expr::Abs(_) | Expr::Pi | Expr::Angle(_, _) => None,
        Expr::Sin(_) | Expr::Cos(_) | Expr::Tan(_) | Expr::Sec(_) | Expr::Csc(_) | Expr::Cot(_)
        | Expr::Asin(_) | Expr::Acos(_) | Expr::Atan(_) => {
            None
        }
    }
}

/// Rewrites a logarithm of a closed rational argument to that argument as
/// a number, so `linear_scalar` can read it: `ln(2^2)` becomes `ln(4)`, and
/// `ln(1)` becomes the number `0`, which `linear_scalar` refuses on its own.
/// An undefined argument (a nonpositive value, or one still holding `x`)
/// refuses the whole side.
fn constant_log_expr(expr: &Expr) -> Option<Expr> {
    match expr {
        Expr::Log { base, arg } => {
            let value = arg.constant()?;
            if value.numer() <= 0 {
                return None;
            }
            if matches!(base.as_ref(), Expr::E) && value == Rational::ONE {
                return Some(Expr::Number(Rational::ZERO));
            }
            Some(Expr::Log {
                base: base.clone(),
                arg: Box::new(Expr::Number(value)),
            })
        }
        Expr::Neg(inner) => Some(Expr::Neg(Box::new(constant_log_expr(inner)?))),
        Expr::Add(a, b) => Some(Expr::Add(
            Box::new(constant_log_expr(a)?),
            Box::new(constant_log_expr(b)?),
        )),
        Expr::Sub(a, b) => Some(Expr::Sub(
            Box::new(constant_log_expr(a)?),
            Box::new(constant_log_expr(b)?),
        )),
        Expr::Mul(a, b) => Some(Expr::Mul(
            Box::new(constant_log_expr(a)?),
            Box::new(constant_log_expr(b)?),
        )),
        Expr::Div(a, b) => Some(Expr::Div(
            Box::new(constant_log_expr(a)?),
            Box::new(constant_log_expr(b)?),
        )),
        Expr::Pow(base, by) => Some(Expr::Pow(Box::new(constant_log_expr(base)?), *by)),
        other => Some(other.clone()),
    }
}

/// The exact constant-logarithm value of one side with no variable: a
/// rational plus a folded linear sum of constant logarithms, read through
/// the same `linear_scalar` folding the derivative lane uses, so `ln(2)` +
/// `ln(3)` and `ln(6)` share one normal form. None outside that slice
/// (a product of logarithms, `sqrt`, `pi`, an undefined argument, ...).
fn constant_log_value(expr: &Expr) -> Option<LogScalar> {
    let expr = constant_log_expr(expr)?;
    let (slope, constant) = linear_scalar(&expr)?;
    if !slope.is_zero() {
        return None;
    }
    Some(constant)
}

/// Whether two constant sides have the same exact rational-and-logarithm
/// value, or None when either side is outside the folded slice.
pub(super) fn constant_log_equal(left: &Expr, right: &Expr) -> Option<bool> {
    Some(constant_log_value(left)? == constant_log_value(right)?)
}

/// The canonical exact text of one constant side, such as `ln(6)`, or None
/// outside the folded slice.
pub(super) fn constant_log_text(expr: &Expr) -> Option<String> {
    constant_log_value(expr).map(|value| value.text())
}

fn exp_from_expression(base: &Expr, exponent: &Expr) -> Result<Symbolic, StepError> {
    let (slope, constant) = match base {
        Expr::E => linear_scalar(exponent).ok_or(StepError::UnsupportedDerivative)?,
        _ => {
            let base_value = rational_constant(base).ok_or(StepError::UnsupportedDerivative)?;
            if base_value.numer() <= 0 || base_value == Rational::ONE {
                return Err(StepError::Undefined);
            }
            let (slope, constant) =
                linear_scalar(exponent).ok_or(StepError::UnsupportedDerivative)?;
            if !slope.is_rational() || !constant.is_rational() {
                return Err(StepError::UnsupportedDerivative);
            }
            let base_log = constant_log_scalar(base_value)?;
            (
                base_log.scale(slope.rational)?,
                base_log.scale(constant.rational)?,
            )
        }
    };
    let atom = ExpAtom { slope, constant };
    let (factor, atom) = atom.normalized()?;
    Ok(Symbolic::from_term(Term {
        coeff: RationalFunction::constant(factor),
        exp: Some(atom),
        logs: Vec::new(),
    }))
}

fn symbolic_from_expr(expr: &Expr) -> Result<Symbolic, StepError> {
    match expr {
        Expr::Number(value) => Ok(Symbolic::from_term(Term::constant(*value))),
        Expr::X => Ok(Symbolic::from_term(Term::variable())),
        Expr::E => Ok(Symbolic::from_term(Term {
            coeff: RationalFunction::constant(Rational::ONE),
            exp: Some(ExpAtom {
                slope: LogScalar::zero(),
                constant: LogScalar::rational(Rational::ONE),
            }),
            logs: Vec::new(),
        })),
        Expr::Neg(inner) => symbolic_from_expr(inner)?.neg(),
        Expr::Add(a, b) => symbolic_from_expr(a)?.add(&symbolic_from_expr(b)?, false),
        Expr::Sub(a, b) => symbolic_from_expr(a)?.add(&symbolic_from_expr(b)?, true),
        Expr::Mul(a, b) => symbolic_from_expr(a)?.mul(&symbolic_from_expr(b)?),
        Expr::Div(a, b) => symbolic_from_expr(a)?.div(&symbolic_from_expr(b)?),
        Expr::Pow(base, by) => symbolic_from_expr(base)?.pow(*by),
        Expr::Exp(base, exponent) => exp_from_expression(base, exponent),
        Expr::Log { base, arg } => log_from_expression(base, arg),
        Expr::Sqrt(_) | Expr::Abs(_) | Expr::Pi | Expr::Angle(_, _) => Err(StepError::UnsupportedDerivative),
        Expr::Sin(_) | Expr::Cos(_) | Expr::Tan(_) | Expr::Sec(_) | Expr::Csc(_) | Expr::Cot(_)
        | Expr::Asin(_) | Expr::Acos(_) | Expr::Atan(_) => {
            Err(StepError::UnsupportedDerivative)
        }
    }
}

/// The canonical symbolic form of one written expression, for the limit
/// lane's bounded L'Hôpital path. The caller proves its own preconditions;
/// this is only the conversion the derivative lane already accepts.
pub(super) fn symbolic_form(expr: &Expr) -> Result<Symbolic, StepError> {
    symbolic_from_expr(expr)
}

/// The exact symbolic derivative, for the limit lane.
pub(super) fn symbolic_derivative(form: &Symbolic) -> Result<Symbolic, StepError> {
    form.derivative()
}

/// The exact rational value at `at`, when every term is defined there,
/// including the exclusion polynomials its written divisions introduced.
pub(super) fn symbolic_eval_defined(form: &Symbolic, at: Rational) -> Option<Rational> {
    for term in &form.terms {
        for exclusion in &term.coeff.exclusions {
            if exclusion.evaluate(at).is_none_or(|v| v.is_zero()) {
                return None;
            }
        }
    }
    form.eval(at)
}

/// Whether the canonical form is the zero sum.
pub(super) fn symbolic_is_zero(form: &Symbolic) -> bool {
    form.terms.is_empty()
}

/// The rational function the form denotes, when no exponential or
/// logarithmic factor remains in any term.
pub(super) fn symbolic_as_rational(form: &Symbolic) -> Option<RationalFunction> {
    let mut out = RationalFunction::constant(Rational::ZERO);
    for term in &form.terms {
        if term.exp.is_some() || !term.logs.is_empty() {
            return None;
        }
        out = out.add(&term.coeff, false).ok()?;
    }
    Some(out)
}

/// Whether the written expression is defined at `at`: every written
/// denominator and implied nonzero factor is nonzero there, and every
/// logarithmic argument is positive there. This is the written domain the
/// derivative lane audits, read at one exact point.
pub(super) fn exp_written_defined_at(expr: &Expr, at: Rational) -> bool {
    domain_spec(expr).is_ok_and(|spec| spec.defined_at(at))
}

/// Whether the written expression has a value at every real number, or None
/// when its domain cannot be read.
pub(super) fn exp_written_everywhere(expr: &Expr) -> Option<bool> {
    let spec = domain_spec(expr).ok()?;
    let holes = spec.divisions.iter().chain(&spec.implied_nonzero).any(|p| p.real_roots().is_ok_and(|n| n > 0));
    Some(spec.positive.is_empty() && spec.nonzero.is_empty() && !holes)
}

/// The written domain constraints: polynomial denominators that must be
/// nonzero, log arguments that must be positive, and nonzero factors implied
/// by those positivity constraints. A denominator or a base of a
/// nonpositive power that is not a polynomial is kept symbolically in
/// `nonzero`, because symbolic cancellation must not erase its zeros
/// (a factor such as `ln(x)` still vanishes at `x = 1`).
#[derive(Clone, Debug, Default)]
struct DomainSpec {
    divisions: Vec<Polynomial>,
    positive: Vec<RationalFunction>,
    implied_nonzero: Vec<Polynomial>,
    nonzero: Vec<Symbolic>,
}

impl DomainSpec {
    fn merge(&mut self, other: &Self) -> Result<(), StepError> {
        for poly in &other.divisions {
            add_exclusion(&mut self.divisions, poly).map_err(StepError::Canon)?;
        }
        for function in &other.positive {
            if !self
                .positive
                .iter()
                .any(|seen| same_function(seen, function))
            {
                self.positive.push(function.clone());
            }
        }
        for poly in &other.implied_nonzero {
            add_exclusion(&mut self.implied_nonzero, poly).map_err(StepError::Canon)?;
        }
        for factor in &other.nonzero {
            if !self
                .nonzero
                .iter()
                .any(|seen| seen.equivalent(factor).is_ok_and(|same| same))
            {
                self.nonzero.push(factor.clone());
            }
        }
        Ok(())
    }

    fn add_division(&mut self, poly: &Polynomial) -> Result<(), StepError> {
        if poly.is_zero() {
            return Err(StepError::Undefined);
        }
        add_exclusion(&mut self.divisions, poly).map_err(StepError::Canon)
    }

    fn add_implied(&mut self, poly: &Polynomial) -> Result<(), StepError> {
        if poly.is_zero() {
            return Err(StepError::Undefined);
        }
        add_exclusion(&mut self.implied_nonzero, poly).map_err(StepError::Canon)
    }

    /// Records a non-polynomial denominator or power base that must be
    /// nonzero. A polynomial one is already a division recorded by the
    /// caller. A factor the symbolic lane cannot read is left to that
    /// lane's own refusal, which greys the claim before any verdict.
    fn add_nonzero(&mut self, expr: &Expr) -> Result<(), StepError> {
        if Polynomial::from_expr(expr).is_ok() {
            return Ok(());
        }
        if let Ok(factor) = symbolic_from_expr(expr) {
            if !self
                .nonzero
                .iter()
                .any(|seen| seen.equivalent(&factor).is_ok_and(|same| same))
            {
                self.nonzero.push(factor);
            }
        }
        Ok(())
    }

    fn add_positive(&mut self, function: RationalFunction) -> Result<(), StepError> {
        self.add_implied(&function.numerator)?;
        self.add_implied(&function.denominator)?;
        if !self
            .positive
            .iter()
            .any(|seen| same_function(seen, &function))
        {
            self.positive.push(function);
        }
        Ok(())
    }

    fn defined_at(&self, at: Rational) -> bool {
        for poly in &self.divisions {
            if poly.evaluate(at).is_none_or(|value| value.is_zero()) {
                return false;
            }
        }
        for function in &self.positive {
            if exact_value(function, at).is_none_or(|value| value.numer() <= 0) {
                return false;
            }
        }
        for poly in &self.implied_nonzero {
            if poly.evaluate(at).is_none_or(|value| value.is_zero()) {
                return false;
            }
        }
        for factor in &self.nonzero {
            if factor_zero_or_undefined_at(factor, at) {
                return false;
            }
        }
        true
    }

    fn has_sample(&self) -> bool {
        domain_points().into_iter().any(|at| self.defined_at(at))
    }

    fn forbidden(&self) -> Vec<PolyRef<'_>> {
        let mut out = Vec::new();
        for poly in &self.divisions {
            out.push(poly);
        }
        for poly in &self.implied_nonzero {
            out.push(poly);
        }
        out
    }

    fn domain(&self) -> DerivativeDomain {
        if !self.positive.is_empty() {
            return DerivativeDomain::Unlisted;
        }
        if self
            .nonzero
            .iter()
            .any(|factor| !symbolic_never_zero(factor))
        {
            return DerivativeDomain::Unlisted;
        }
        let mut points = Vec::new();
        let mut unlisted = false;
        for restriction in &self.divisions {
            let squarefree = match restriction.squarefree() {
                Ok(poly) => poly,
                Err(_) => {
                    unlisted = true;
                    continue;
                }
            };
            let real = match squarefree.real_roots() {
                Ok(count) => count,
                Err(_) => {
                    unlisted = true;
                    continue;
                }
            };
            let mut roots = match rational_roots(&squarefree) {
                Ok(roots) => roots,
                Err(_) => {
                    unlisted = true;
                    continue;
                }
            };
            if real > roots.len() {
                unlisted = true;
            }
            points.append(&mut roots);
        }
        if unlisted {
            return DerivativeDomain::Unlisted;
        }
        if points.is_empty() {
            return DerivativeDomain::AllReals;
        }
        if sort_rationals(&mut points).is_err() {
            return DerivativeDomain::Unlisted;
        }
        points.dedup();
        DerivativeDomain::Excludes(points)
    }
}

type PolyRef<'a> = &'a Polynomial;

fn domain_points() -> Vec<Rational> {
    [
        0i128, 1, -1, 2, -2, 3, -3, 4, -4, 5, -5, 6, -6, 8, -8, 10, -10, 16, -16, 100, 101,
    ]
    .into_iter()
    .map(Rational::from_int)
    .chain(
        [
            Rational::new(1, 2),
            Rational::new(-1, 2),
            Rational::new(3, 2),
            Rational::new(-3, 2),
            Rational::new(1, 3),
            Rational::new(-1, 3),
        ]
        .into_iter()
        .flatten(),
    )
    .collect()
}

fn domain_spec(expr: &Expr) -> Result<DomainSpec, StepError> {
    let mut out = DomainSpec::default();
    match expr {
        Expr::Number(_) | Expr::X | Expr::E => {}
        Expr::Abs(inner) => {
            out.merge(&domain_spec(inner)?)?;
        }
        Expr::Neg(inner) | Expr::Sqrt(inner) => {
            if matches!(expr, Expr::Sqrt(_)) {
                return Err(StepError::UnsupportedDerivative);
            }
            out.merge(&domain_spec(inner)?)?;
        }
        Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) => {
            out.merge(&domain_spec(a)?)?;
            out.merge(&domain_spec(b)?)?;
        }
        Expr::Div(a, b) => {
            out.merge(&domain_spec(a)?)?;
            out.merge(&domain_spec(b)?)?;
            if let Ok(poly) = Polynomial::from_expr(b) {
                out.add_division(&poly)?;
            } else {
                out.add_nonzero(b)?;
            }
        }
        Expr::Pow(base, by) => {
            out.merge(&domain_spec(base)?)?;
            if *by <= 0 {
                if let Ok(poly) = Polynomial::from_expr(base) {
                    out.add_division(&poly)?;
                } else {
                    out.add_nonzero(base)?;
                }
            }
        }
        Expr::Exp(base, exponent) => {
            match base.as_ref() {
                Expr::E => {}
                _ => {
                    let value = rational_constant(base).ok_or(StepError::UnsupportedDerivative)?;
                    if value.numer() <= 0 || value == Rational::ONE {
                        return Err(StepError::Undefined);
                    }
                }
            }
            out.merge(&domain_spec(exponent)?)?;
        }
        Expr::Log { base, arg } => {
            match base.as_ref() {
                Expr::E => {}
                _ => {
                    let value = rational_constant(base).ok_or(StepError::UnsupportedDerivative)?;
                    if value.numer() <= 0 || value == Rational::ONE {
                        return Err(StepError::Undefined);
                    }
                }
            }
            out.merge(&domain_spec(arg)?)?;
            match arg.as_ref() {
                Expr::E => {}
                Expr::Number(value) => {
                    if value.numer() <= 0 {
                        return Err(StepError::Undefined);
                    }
                }
                Expr::Abs(inner) => {
                    // `ln|f|` is defined exactly where `f` is defined and
                    // nonzero, so record exclusions, not a positivity demand.
                    let function = RationalFunction::from_expr(inner)
                        .map_err(|_| StepError::UnsupportedDerivative)?;
                    out.add_division(&function.numerator)?;
                    out.add_division(&function.denominator)?;
                }
                _ => {
                    let function = RationalFunction::from_expr(arg)
                        .map_err(|_| StepError::UnsupportedDerivative)?;
                    out.add_positive(function)?;
                }
            }
        }
        Expr::Pi | Expr::Angle(_, _) => return Err(StepError::UnsupportedDerivative),
        Expr::Sin(_) | Expr::Cos(_) | Expr::Tan(_) | Expr::Sec(_) | Expr::Csc(_) | Expr::Cot(_)
        | Expr::Asin(_) | Expr::Acos(_) | Expr::Atan(_) => {
            return Err(StepError::UnsupportedDerivative);
        }
    }
    Ok(out)
}

fn same_function(left: &RationalFunction, right: &RationalFunction) -> bool {
    let Ok(a) = left.numerator.mul(&right.denominator) else {
        return false;
    };
    let Ok(b) = right.numerator.mul(&left.denominator) else {
        return false;
    };
    a.sub(&b).is_ok_and(|difference| difference.is_zero())
}

fn always_positive(function: &RationalFunction) -> bool {
    if function.denominator.degree() != Some(0) {
        return false;
    }
    let Some(denominator) = function.denominator.evaluate(Rational::ZERO) else {
        return false;
    };
    if denominator.numer() <= 0 {
        return false;
    }
    let Some(numerator) = function.numerator.evaluate(Rational::ZERO) else {
        return false;
    };
    if numerator.numer() <= 0 {
        return false;
    }
    if function
        .numerator
        .degree()
        .is_none_or(|degree| degree % 2 != 0)
    {
        return false;
    }
    let leading = function.numerator.leading();
    leading.numer() > 0
        && function
            .numerator
            .real_roots()
            .is_ok_and(|roots| roots == 0)
}

/// Whether a symbolic factor can never be zero: one term with a nonzero
/// constant coefficient, no variable logarithm, and no constant logarithm
/// of 1. An exponential factor never vanishes.
fn symbolic_never_zero(symbolic: &Symbolic) -> bool {
    let [term] = symbolic.terms.as_slice() else {
        return false;
    };
    if !term.coeff.numerator.is_constant()
        || term.coeff.numerator.is_zero()
        || !term.coeff.denominator.is_constant()
    {
        return false;
    }
    term.logs.iter().all(|(atom, power)| match atom {
        LogAtom::Constant(key) => *power == 0 || key.value() != Rational::ONE,
        LogAtom::Variable { .. } => false,
    })
}

/// Whether a symbolic factor is provably zero or undefined at one rational
/// point. Only exact facts count: an evaluated zero, a zero coefficient
/// numerator or denominator, or a variable logarithm whose argument is
/// exactly 1, nonpositive, or undefined there.
fn factor_zero_or_undefined_at(symbolic: &Symbolic, at: Rational) -> bool {
    if symbolic.eval(at) == Some(Rational::ZERO) {
        return true;
    }
    let [term] = symbolic.terms.as_slice() else {
        return false;
    };
    if term.coeff.numerator.evaluate(at) == Some(Rational::ZERO) {
        return true;
    }
    if term.coeff.denominator.evaluate(at) == Some(Rational::ZERO) {
        return true;
    }
    for (atom, power) in &term.logs {
        if *power == 0 {
            continue;
        }
        let LogAtom::Variable { num, den } = atom else {
            continue;
        };
        let (Some(numerator), Some(denominator)) = (num.evaluate(at), den.evaluate(at)) else {
            continue;
        };
        if denominator.is_zero() {
            return true;
        }
        if let Some(argument) = numerator.over(denominator) {
            if argument.numer() <= 0 || argument == Rational::ONE {
                return true;
            }
        }
    }
    false
}

/// Whether every zero of a one-term symbolic factor is already excluded by
/// the body's polynomial restrictions. A variable logarithm with a
/// positive power vanishes exactly where its argument equals 1; a sum of
/// terms is never covered this way.
fn factor_covered_by_forbidden(
    symbolic: &Symbolic,
    forbidden: &[&Polynomial],
) -> Result<bool, StepError> {
    if symbolic_never_zero(symbolic) {
        return Ok(true);
    }
    let [term] = symbolic.terms.as_slice() else {
        return Ok(false);
    };
    if term.coeff.numerator.is_zero() {
        return Ok(false);
    }
    if !covers_real_roots(&term.coeff.numerator, forbidden)? {
        return Ok(false);
    }
    if !covers_real_roots(&term.coeff.denominator, forbidden)? {
        return Ok(false);
    }
    for (atom, power) in &term.logs {
        match atom {
            LogAtom::Constant(key) => {
                if *power != 0 && key.value() == Rational::ONE {
                    return Ok(false);
                }
            }
            LogAtom::Variable { num, den } => {
                if *power < 0 {
                    return Ok(false);
                }
                let difference = num.sub(den).map_err(StepError::Canon)?;
                if !covers_real_roots(&difference, forbidden)? {
                    return Ok(false);
                }
            }
        }
    }
    Ok(true)
}

/// A rational point where the body is defined but a claimed nonzero factor
/// is provably zero or undefined. Candidates are the audit sample points
/// plus the exact rational roots of the factor's coefficient and of each
/// logarithm argument (equal to 1, zero, or undefined).
fn factor_witness(body: &DomainSpec, factor: &Symbolic) -> Option<Rational> {
    let mut candidates = domain_points();
    if let [term] = factor.terms.as_slice() {
        if let Ok(roots) = rational_roots(&term.coeff.numerator) {
            candidates.extend(roots);
        }
        if let Ok(roots) = rational_roots(&term.coeff.denominator) {
            candidates.extend(roots);
        }
        for (atom, _) in &term.logs {
            let LogAtom::Variable { num, den } = atom else {
                continue;
            };
            if let Ok(difference) = num.sub(den) {
                if let Ok(roots) = rational_roots(&difference) {
                    candidates.extend(roots);
                }
            }
            if let Ok(roots) = rational_roots(num) {
                candidates.extend(roots);
            }
            if let Ok(roots) = rational_roots(den) {
                candidates.extend(roots);
            }
        }
    }
    candidates
        .into_iter()
        .find(|at| body.defined_at(*at) && factor_zero_or_undefined_at(factor, *at))
}

struct DomainAudit {
    witness: Option<Rational>,
    covered: bool,
}

fn check_claimed_domain(
    body: &DomainSpec,
    claimed: &DomainSpec,
    claimed_symbolic: &Symbolic,
) -> Result<DomainAudit, StepError> {
    let forbidden = body.forbidden();
    let mut unproven = false;
    for poly in &claimed.divisions {
        if covers_real_roots(poly, &forbidden)? {
            continue;
        }
        if poly.real_roots().is_ok_and(|roots| roots == 0) {
            continue;
        }
        let roots = match rational_roots(poly) {
            Ok(roots) => roots,
            Err(_) => {
                unproven = true;
                continue;
            }
        };
        let mut found = false;
        for at in roots {
            if body.defined_at(at) {
                return Ok(DomainAudit {
                    witness: Some(at),
                    covered: false,
                });
            }
            found = true;
        }
        if !found || poly.real_roots().is_ok_and(|roots| roots > 0) {
            unproven = true;
        }
    }

    for function in &claimed.positive {
        if always_positive(function)
            || body
                .positive
                .iter()
                .any(|seen| same_function(seen, function))
        {
            continue;
        }
        match bad_positive_point(body, function) {
            Some(at) => {
                return Ok(DomainAudit {
                    witness: Some(at),
                    covered: false,
                });
            }
            None => unproven = true,
        }
    }

    for term in &claimed_symbolic.terms {
        for (atom, power) in &term.logs {
            let LogAtom::Variable { num, den } = atom else {
                continue;
            };
            if *power >= 0 {
                continue;
            }
            let difference = num.sub(den).map_err(StepError::Canon)?;
            match difference.real_roots() {
                Ok(0) => {}
                Ok(_) => match rational_roots(&difference) {
                    Ok(roots) => {
                        let mut found = false;
                        for at in roots {
                            if body.defined_at(at) {
                                return Ok(DomainAudit {
                                    witness: Some(at),
                                    covered: false,
                                });
                            }
                            found = true;
                        }
                        if !found {
                            unproven = true;
                        }
                    }
                    Err(_) => unproven = true,
                },
                Err(_) => unproven = true,
            }
        }
    }

    // Non-polynomial denominators and bases of nonpositive powers keep
    // their zeros even when the symbolic side cancels them away. A factor
    // the body already excludes is covered; a factor with an exact rational
    // witness is a missing domain; anything else stays unproven.
    for factor in &claimed.nonzero {
        if body
            .nonzero
            .iter()
            .any(|seen| seen.equivalent(factor).is_ok_and(|same| same))
        {
            continue;
        }
        if let Some(at) = factor_witness(body, factor) {
            return Ok(DomainAudit {
                witness: Some(at),
                covered: false,
            });
        }
        match factor_covered_by_forbidden(factor, &body.forbidden()) {
            Ok(true) => {}
            _ => unproven = true,
        }
    }

    Ok(DomainAudit {
        witness: None,
        covered: !unproven,
    })
}

fn bad_positive_point(body: &DomainSpec, function: &RationalFunction) -> Option<Rational> {
    for at in domain_points() {
        if !body.defined_at(at) {
            continue;
        }
        match exact_value(function, at) {
            Some(value) if value.numer() > 0 => {}
            _ => return Some(at),
        }
    }
    None
}

fn exact_witness(body: &DomainSpec, expected: &Symbolic, claimed: &Symbolic) -> Option<Rational> {
    for at in domain_points() {
        if !body.defined_at(at) {
            continue;
        }
        let (Some(actual), Some(shown)) = (expected.eval(at), claimed.eval(at)) else {
            continue;
        };
        if actual != shown {
            return Some(at);
        }
    }
    None
}

fn eval_exp(exp: &ExpAtom, at: Rational) -> Option<Rational> {
    let exponent = exp.slope.scale(at).ok()?.add(&exp.constant).ok()?;
    if !exponent.rational.is_zero() {
        return None;
    }
    let mut value = Rational::ONE;
    for (key, coefficient) in &exponent.logs {
        if coefficient.denom() != 1 {
            return None;
        }
        let power = i32::try_from(coefficient.numer()).ok()?;
        value = value.times(key.value().pow(power)?)?;
    }
    Some(value)
}

fn eval_log(atom: &LogAtom, at: Rational) -> Option<Rational> {
    match atom {
        LogAtom::Constant(_) => None,
        LogAtom::Variable { num, den } => {
            let numerator = num.evaluate(at)?;
            let denominator = den.evaluate(at)?;
            if denominator.is_zero() {
                return None;
            }
            let value = numerator.over(denominator)?;
            if value == Rational::ONE {
                Some(Rational::ZERO)
            } else {
                None
            }
        }
    }
}

/// Checks one first-derivative claim whose body or written side uses the
/// bounded exponential/logarithmic forms. Correct claims are proven by exact
/// symbolic differentiation and identity comparison. A wrong logarithmic
/// claim needs an exact rational point; a wrong exponential claim may use the
/// canonical symbolic forms only when no opaque or variable logarithm is
/// involved. Everything else stays grey.
pub(super) fn exp_log_derivative_claim(
    body: &Expr,
    written: &Expr,
) -> Result<DerivativeCheck, StepError> {
    let body_domain = domain_spec(body)?;
    if !body_domain.has_sample() {
        return Err(StepError::UnprovenExpLogDomain);
    }
    let claimed_domain = domain_spec(written)?;
    let function = symbolic_from_expr(body)?;
    if function.has_negative_variable_log() {
        return Err(StepError::UnsupportedDerivative);
    }
    let expected = function.derivative()?;
    let claimed = symbolic_from_expr(written)?;
    let domain = body_domain.domain();

    let audit = check_claimed_domain(&body_domain, &claimed_domain, &claimed)?;
    if expected.equivalent(&claimed)? {
        if audit.covered {
            return Ok(DerivativeCheck::Right { domain });
        }
        return audit.witness.map(|at| DerivativeCheck::undefined_at(rational_text(at))).ok_or(StepError::UnprovenExpLogDomain);
    }

    if let Some(at) = exact_witness(&body_domain, &expected, &claimed) {
        let actual = expected.eval(at).ok_or(StepError::Undefined)?;
        let shown = claimed.eval(at).ok_or(StepError::Undefined)?;
        return Ok(DerivativeCheck::Wrong {
            evidence: DerivativeEvidence::Value {
                at,
                actual,
                claimed: shown,
            },
        });
    }

    if expected.safe_for_symbolic_red() && claimed.safe_for_symbolic_red() {
        return Ok(DerivativeCheck::Wrong {
            evidence: DerivativeEvidence::Symbolic {
                expected: expected.text(),
                claimed: claimed.text(),
            },
        });
    }
    if audit.witness.is_some() && super::derivative::proven_apart(body, written) {
        if let Some(evidence) = super::derivative::symbolic_evidence(body, written) {
            return Ok(DerivativeCheck::Wrong { evidence });
        }
    }
    Err(StepError::UnprovenExpLog)
}
