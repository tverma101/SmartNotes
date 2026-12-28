use super::*;

/// The exact value a limit can have.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[allow(clippy::large_enum_variant)]
pub enum LimitValue {
    Finite(Rational),
    /// An exact irrational constant (`e`, `pi/4`, `ln(2)`, a root), kept
    /// in its canonical atom form in `ExactConst`.
    Constant(ExactConst),
    /// An exact expression in a free letter, as in a difference quotient
    /// `lim_{h->0} ((x+h)^2-x^2)/h = 2x`, in canonical text form.
    Symbolic(LimitSymbolic),
    PositiveInfinity,
    NegativeInfinity,
    DoesNotExist,
}

/// Canonical text of a limit that is an expression in a free letter,
/// bounded so `LimitValue` stays copyable. A longer canonical form is
/// refused by its lane rather than truncated.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LimitSymbolic {
    bytes: [u8; 48],
    len: u8,
}

impl LimitSymbolic {
    pub(super) fn new(text: &str) -> Option<Self> {
        let bytes = text.as_bytes();
        if bytes.len() > 48 {
            return None;
        }
        let mut buf = [0u8; 48];
        buf[..bytes.len()].copy_from_slice(bytes);
        Some(Self {
            bytes: buf,
            len: u8::try_from(bytes.len()).ok()?,
        })
    }

    pub fn as_str(&self) -> &str {
        std::str::from_utf8(&self.bytes[..usize::from(self.len)])
            .unwrap_or_default()
    }
}

/// Whether the written expression is defined at a finite approach point.
/// A limit can exist at a hole even when the expression is not continuous
/// there, so continuity is reported separately from the limit's value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Continuity {
    ContinuousAt(Rational),
    NotContinuousAt(Rational),
    /// Continuity is not defined at an infinite approach point.
    AtInfinity,
}

/// One checked limit claim. The claim compares the exact actual limit with
/// the written value; both are kept so a wrong claim reports its exact
/// evidence rather than only a boolean.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LimitClaim {
    pub actual: LimitValue,
    pub claimed: LimitValue,
    pub continuity: Continuity,
}

impl LimitClaim {
    pub fn holds(self) -> bool {
        self.actual == self.claimed
    }
}

/// The exact actual limit, the written claim and continuity at the approach
/// point. Boxed inside a counterexample so a limit verdict does not inflate
/// every algebra step.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct LimitEvidence {
    pub(super) actual: LimitValue,
    pub(super) claimed: LimitValue,
    pub(super) continuity: Continuity,
}

/// Exact evidence for a false claim about quadratic roots or boundaries. An
/// irrational value is kept in its exact form, never as a rounded decimal.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AlgebraicEvidence {
    /// The two exact sides of a false constant claim.
    Values { left: Surd, right: Surd },
    /// The two exact sides of a false constant claim in canonical exact
    /// text, such as `9pi` or `ln(6)`: values with no surd form, kept exact
    /// and never replaced by a decimal.
    ConstantValues { left: String, right: String },
    /// One exact point where the two solution sets differ, and whether the
    /// proven line has it while the written one does not.
    Point { at: Surd, missing: bool },
    /// A root in exact text, such as `e^(1/2)`, that only one of the two lines
    /// has, and whether it is the line above.
    Root { at: String, missing: bool },
}

/// The written domain on which a derivative claim was proven. `Excludes` is
/// the exact sorted list of rational points where the original function is
/// undefined; `Unlisted` means some restriction has real but irrational roots,
/// so the domain is known but cannot be written as a finite rational list.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DerivativeDomain {
    AllReals,
    Excludes(Vec<Rational>),
    Unlisted,
}

/// Exact evidence that a derivative claim is false.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DerivativeEvidence {
    /// The original function is defined at `at`, but the derivative and the
    /// written side have different exact values there.
    Value {
        at: Rational,
        actual: Rational,
        claimed: Rational,
    },
    /// The written side is undefined at `at`, and wherever else it was tried,
    /// where the function is differentiable.
    Domain { at: Rational },
    /// A special trigonometric angle where the derivative and the written side
    /// have different exact algebraic values.
    TrigValue {
        at: TrigAngle,
        actual: Box<Algebraic>,
        claimed: Box<Algebraic>,
    },
    /// A special trigonometric angle where a mixed rational-and-trigonometric
    /// derivative and the written side have different exact values. The values
    /// are canonical strings in the angle's own variable, such as `-4/π^2`;
    /// they are exact forms, never decimals.
    MixedTrigValue {
        at: TrigAngle,
        actual: String,
        claimed: String,
    },
    /// The exact symbolic derivative and the written side are different
    /// expressions. This is used only when both sides are fully normalized
    /// bounded forms with no variable or opaque logarithm, so a structural
    /// difference is a real difference.
    Symbolic { expected: String, claimed: String },
}

/// The exact verdict for one derivative claim.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DerivativeCheck {
    Right { domain: DerivativeDomain },
    /// The written side is the derivative wherever it is defined, but it is
    /// undefined at the exact point in the evidence, an `Undefined`, where
    /// the function is differentiable.
    DomainOnly(Box<TrigEvidence>),
    Wrong { evidence: DerivativeEvidence },
}

impl DerivativeCheck {
    pub(super) fn undefined_at(at: String) -> Self {
        DerivativeCheck::DomainOnly(Box::new(TrigEvidence::Undefined { at }))
    }

    pub fn holds(&self) -> bool {
        matches!(self, DerivativeCheck::Right { .. })
    }
}

/// What a proven trig claim established. A value is an exact algebraic number;
/// an identity is reported with whether its written domain excludes points.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TrigProof {
    Value(Algebraic),
    /// An exact angle, as produced by an inverse trigonometric value.
    Angle(TrigAngle),
    Identity { exclusions: bool },
}

/// Exact evidence that a trig claim is false.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TrigEvidence {
    /// A constant trig expression has one exact value, not the written one.
    Value {
        actual: Algebraic,
        claimed: Algebraic,
    },
    /// At an exact special angle, both sides are defined but differ.
    Identity {
        at: TrigAngle,
        left: Algebraic,
        right: Algebraic,
    },
    /// At an exact special angle, exactly one written side is defined.
    Domain {
        at: TrigAngle,
        left: Option<Algebraic>,
        right: Option<Algebraic>,
    },
    /// Two sides proven equal elsewhere, of which one is undefined at `at`:
    /// a cancelled factor, or a true derivative written with an extra hole.
    Undefined { at: String },
    /// At an exact pair of special angles, both sides are defined but
    /// differ. `at_x` is the angle for `x` and `at_y` the angle for `y` in
    /// a two-angle identity.
    IdentityPair(Box<TrigPairEvidence>),
    /// At an exact pair of special angles, exactly one written side of a
    /// two-angle identity is defined.
    DomainPair(Box<TrigPairDomain>),
    /// An inverse trigonometric value is a different exact angle.
    Angle {
        actual: TrigAngle,
        claimed: TrigAngle,
    },
    /// A bounded trig equation's exact solution set differs. At least one
    /// special angle is missing from the claim or present when it should not
    /// be.
    Solutions {
        missing: Option<TrigAngle>,
        extra: Option<TrigAngle>,
    },
}

impl TrigEvidence {
    pub fn is_identity(&self) -> bool {
        matches!(
            self,
            TrigEvidence::Identity { .. }
                | TrigEvidence::Domain { .. }
                | TrigEvidence::IdentityPair { .. }
                | TrigEvidence::DomainPair { .. }
        )
    }

    pub fn is_solutions(&self) -> bool {
        matches!(self, TrigEvidence::Solutions { .. })
    }
}

/// The exact pair of special angles and side values behind a two-angle
/// identity counterexample where both sides are defined.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TrigPairEvidence {
    pub at_x: TrigAngle,
    pub at_y: TrigAngle,
    pub left: Algebraic,
    pub right: Algebraic,
}

/// The exact pair of special angles and side values behind a two-angle
/// identity counterexample where exactly one written side is defined.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TrigPairDomain {
    pub at_x: TrigAngle,
    pub at_y: TrigAngle,
    pub left: Option<Algebraic>,
    pub right: Option<Algebraic>,
}

/// The exact verdict for one trig claim.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TrigCheck {
    Right(TrigProof),
    /// The sides are proven equal wherever both written sides are defined,
    /// but their written domains differ: at the exact special angle (or
    /// pair) in the evidence, exactly one side is undefined. The evidence
    /// is a `Domain` or `DomainPair`, the same exact witness a false
    /// identity carries, with the defined side's value kept.
    DomainOnly(Box<TrigEvidence>),
    Wrong { evidence: TrigEvidence },
}

/// Exact evidence that a unit claim is false. The strings are canonical
/// quantities in base units, so the evidence carries the dimension and value
/// without turning either into a decimal.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum UnitEvidence {
    /// Both sides have the same dimensions but different exact values.
    Values { actual: String, claimed: String },
    /// The two sides have different exact dimensions.
    Dimensions { actual: String, claimed: String },
    /// One written side tried to add or subtract incompatible dimensions.
    Expression { left: String, right: String },
}

/// The exact verdict for one unit conversion or dimensional arithmetic claim.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum UnitCheck {
    Right,
    Wrong { evidence: UnitEvidence },
}

/// Which absolute or local extremum a claim names.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExtremumKind {
    Maximum,
    Minimum,
}

/// Exact evidence that a bounded calculus application claim is false. The
/// reported points and values are exact; nothing here is a decimal.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ApplicationEvidence {
    /// A tangent claim differs from the exact tangent. The actual tangent at
    /// `at` is `y = slope*x + intercept`.
    Tangent {
        at: Rational,
        slope: Rational,
        intercept: Rational,
    },
    /// A monotonic claim includes an exact point where the function does not
    /// have the claimed direction, or where it is undefined.
    MonotonicExtra { at: Rational, increases: bool },
    /// A local-extremum claim names a point whose derivative is not zero.
    NotCritical { at: Rational, slope: Rational },
    /// The derivative is zero at `at`, but it does not change sign there.
    NoExtremum { at: Rational },
    /// A concavity claim includes an exact point where the function is not
    /// concave the claimed way.
    ConcaveExtra { at: Rational, up: bool },
    /// An inflection claim names a point of the function where the second
    /// derivative does not change sign.
    NoInflection { at: Rational },
    /// A critical-points claim names a point that is not critical.
    CriticalExtra { at: Rational },
    /// The exact absolute extremum on the stated interval is `value`.
    ExtremumValue {
        kind: ExtremumKind,
        value: Rational,
    },
    /// The claimed absolute extremum value is right, but the claimed point
    /// does not attain it.
    ExtremumPoint { at: Rational, value: Rational },
    /// The claimed absolute extremum point is outside the stated interval.
    ExtremumOutside { at: Rational },
    /// The function actually is (or is not) continuous at `at`, against a
    /// worded continuity claim at that exact point.
    Continuity { at: Rational, continuous: bool },
    /// The function actually is (or is not) differentiable at `at`,
    /// against a worded differentiability claim at that exact point.
    Differentiability { at: Rational, differentiable: bool },
}

/// The exact verdict for one tangent, monotonic or extremum claim.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ApplicationCheck {
    Right,
    Wrong { evidence: ApplicationEvidence },
}

/// Exact evidence that an antiderivative, definite integral or area claim is
/// false. Antiderivative evidence is the derivative lane's exact mismatch;
/// definite values are exact rationals.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum IntegralEvidence {
    /// The claimed primitive's exact derivative differs from the integrand.
    Antiderivative(DerivativeEvidence),
    /// A signed definite integral has a different exact value.
    Value { actual: Rational, claimed: Rational },
    /// A signed definite integral has a different exact irrational value,
    /// rendered in canonical `ExactConst` text.
    ValueConst { actual: String, claimed: String },
    /// The integrand blows up at this point of the interval, so there is no
    /// value for the claim to be.
    Unbounded { at: String },
    /// An area claim has a different exact positive area.
    Area { actual: Rational, claimed: Rational },
    /// An improper integral has a different exact convergence verdict.
    Improper(ImproperEvidence),
    /// An integration-method step's written terms differ from the exact value
    /// at this point.
    Method { at: Rational, actual: Rational, claimed: Rational },
    /// An integration-method step's written terms differ from the exact value
    /// at this exact angle.
    MethodTrig { at: TrigAngle, actual: String, claimed: String },
    /// An integration-method step's written terms differ in every form the
    /// exact lane can name only symbolically.
    MethodSymbolic { expected: String, claimed: String },
    /// An integration-method step's written result drops this exact point
    /// from the domain.
    MethodDomain(Rational),
    /// A two-variable claim differs from the exact result; each side is
    /// rendered exactly, and the expected side carries the point it is
    /// evaluated at when the claim is a value.
    TwoVariable { expected: String, claimed: String },
    /// A bracket-vector claim is false with exact evidence.
    Vector(VectorEvidence),
    /// A coordinate-geometry claim is false with exact evidence.
    Coord(CoordEvidence),
    /// A bracket-matrix claim is false with exact evidence.
    Matrix(MatrixEvidence),
    /// The two sides of a two-variable identity differ at this exact point.
    TwoVariableDifference {
        at_x: Rational,
        at_y: Rational,
        actual: Rational,
        claimed: Rational,
    },
    /// The two sides of a two-variable identity are not defined at the same
    /// points, and this exact point is defined on only one side.
    TwoVariableDomain { at_x: Rational, at_y: Rational },
    /// An integration-method step's transformed bounds are not the ones the
    /// substitution maps the original bounds to.
    MethodBounds {
        expected_lo: Rational,
        expected_hi: Rational,
        written_lo: Rational,
        written_hi: Rational,
    },
    /// A precalculus claim (conic, polar, parametric, triangle or
    /// sign-chart lane) is false with exact evidence.
    Precalc(PrecalcEvidence),
    /// An implicit differentiation or related-rates claim is false with
    /// exact evidence: a point on the relation, or the differing terms.
    Implicit(Box<ImplicitEvidence>),
}

/// Exact evidence for a false implicit differentiation or related-rates
/// step. `at` is the exact point on the relation where the step fails (empty
/// when the differing terms themselves are the witness); `expected` and
/// `claimed` render the exact forms compared there.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ImplicitEvidence {
    pub at: Vec<(char, Rational)>,
    pub expected: String,
    pub claimed: String,
}

/// What an improper-integral line claims. A value claim names one finite
/// number; `Converges` claims only that the limiting process has a finite
/// value, and `Diverges` claims that it does not. The infinity claims name
/// the signed direction the integral runs off to, as written `= inf`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ImproperClaim {
    Value(Rational),
    Converges,
    Diverges,
    PositiveInfinity,
    NegativeInfinity,
}

/// The exact verdict for one improper integral. A convergent value is always
/// an exact rational in this bounded lane; a divergent integral has no finite
/// value, so no number is invented for it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ImproperVerdict {
    Converges { value: Rational },
    Diverges,
}

/// Exact evidence that an improper-integral claim is false: the actual
/// convergence verdict and the written claim. The evidence names divergence
/// explicitly, never a principal value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ImproperEvidence {
    Verdict {
        actual: ImproperVerdict,
        claimed: ImproperClaim,
    },
}

/// The exact verdict for one improper-integral claim.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ImproperCheck {
    Right(ImproperVerdict),
    Wrong { evidence: ImproperEvidence },
}

/// The exact verdict for one integration claim. `family` records an explicit
/// `+ C`: it is a claim about the whole family, not one chosen constant.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum IntegralCheck {
    Antiderivative {
        family: bool,
        domain: DerivativeDomain,
    },
    Definite,
    Area,
    Wrong { evidence: IntegralEvidence },
}

/// What a written sequence claim asserts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SequenceClaim {
    Value(Rational),
    Converges,
    Diverges,
}

/// What a written series claim asserts. `Sum` is a claim about the numerical
/// value, not merely convergence.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SeriesClaim {
    Converges,
    ConvergesAbsolutely,
    ConvergesConditionally,
    Diverges,
    Sum(Rational),
}

/// The exact convergence verdict for a series, when the tree can prove one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SeriesVerdict {
    ConvergesAbsolutely,
    ConvergesConditionally,
    Diverges,
}

/// An exact radius of convergence. Only a rational radius or the whole real
/// line is representable; an irrational or unknown radius is refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RadiusValue {
    Finite(Rational),
    Infinite,
}

/// A proven sequence, finite-sum or series result. A series sum is present
/// only when the exact value is known; convergence alone does not invent one.
#[derive(Clone, Debug, PartialEq, Eq)]
#[allow(clippy::large_enum_variant)]
pub enum SeriesResult {
    FiniteSum { value: Rational },
    /// A symbolic finite-sum closed form, proven to hold for every upper
    /// bound at or past the written start.
    ClosedForm { index: char, bound: char },
    Sequence { limit: LimitValue },
    Series {
        verdict: SeriesVerdict,
        sum: Option<Rational>,
    },
    /// An exact Taylor or Maclaurin polynomial, through the written degree.
    Taylor { center: Rational, degree: u32 },
    /// The exact radius of a supported power series.
    PowerSeriesRadius { radius: RadiusValue },
    /// Convergence at an endpoint, judged separately from the radius.
    PowerSeriesEndpoint { at: Rational, verdict: SeriesVerdict },
    /// A sequence nth term, at one index or in general, proven exactly
    /// against the sequence stated in the same box.
    NthTerm { name: char },
}

/// Exact evidence that a sequence, finite sum or series claim is false.
#[derive(Clone, Debug, PartialEq, Eq)]
#[allow(clippy::large_enum_variant)]
pub enum SeriesEvidence {
    /// A finite sum has a different exact value.
    FiniteSum { actual: Rational, claimed: Rational },
    /// A symbolic closed form differs from the exact sum at one integer
    /// upper bound.
    ClosedForm {
        at: i128,
        actual: Rational,
        claimed: Rational,
    },
    /// A sequence has a different exact limit, or converges when divergence
    /// was claimed (and the reverse).
    Sequence {
        actual: LimitValue,
        claimed: SequenceClaim,
    },
    /// A geometric series sum is exact and different from the written value.
    Value { actual: Rational, claimed: Rational },
    /// The proven convergence class differs from the written claim, including
    /// a convergence claim for a divergent series and a divergence claim for
    /// a convergent one.
    Verdict {
        actual: SeriesVerdict,
        claimed: SeriesClaim,
    },
    /// A Taylor polynomial differs first at one coefficient.
    TaylorCoefficient {
        power: usize,
        actual: Rational,
        claimed: Rational,
    },
    /// The written radius differs from the exact radius.
    Radius {
        actual: RadiusValue,
        claimed: RadiusValue,
    },
    /// The endpoint convergence class differs from the written claim.
    Endpoint {
        at: Rational,
        actual: SeriesVerdict,
        claimed: SeriesClaim,
    },
    /// A general nth-term claim differs from the stated general term at one
    /// exact integer index, or a point term differs at its written index.
    NthTerm {
        at: i128,
        actual: Rational,
        claimed: Rational,
    },
    /// A stated common difference or ratio differs from the exact parameter
    /// of the stated sequence.
    NthTermParameter {
        ratio: bool,
        actual: Rational,
        claimed: Rational,
    },
}

/// The exact verdict for one sequence, finite-sum or series claim.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SeriesCheck {
    Right(SeriesResult),
    Wrong { evidence: SeriesEvidence },
}

/// Exact evidence that a Bernoulli or binomial claim is false. `Values`
/// carries the exact expected value and the exact claimed value; `Formula`
/// carries the expected formula and the written formula when a symbolic
/// claim has the right value only by coincidence at the stated probability.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProbabilityEvidence {
    Values { actual: Rational, claimed: Rational },
    Formula { expected: String, claimed: String },
}

/// The exact verdict for one Bernoulli or binomial claim.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProbabilityCheck {
    Right,
    Wrong { evidence: ProbabilityEvidence },
}

/// One descriptive statistic over an explicit rational data list.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StatKind {
    Mean,
    Median,
    Mode,
    Range,
    Q1,
    Q3,
    Iqr,
    LowerFence,
    UpperFence,
    /// The population variance, divided by `n`.
    PopulationVariance,
    /// The sample variance, divided by `n - 1`.
    SampleVariance,
    /// A written `variance` with no stated divisor convention. It is claimed
    /// by this lane so it can never fall through, and it stays grey.
    Variance,
    /// The population standard deviation, the exact square root of the
    /// population variance.
    PopulationStdDev,
    /// The sample standard deviation, the exact square root of the sample
    /// variance.
    SampleStdDev,
    /// A written `standard deviation` with no stated divisor convention. It
    /// is claimed by this lane so it can never fall through, and it stays
    /// grey.
    StdDev,
    /// The mean weighted by one explicit same-length list of rational
    /// weights.
    WeightedMean,
}

impl StatKind {
    /// Whether this statistic depends on the quartile convention. Values
    /// that differ from the median-of-halves result stay grey, because
    /// another convention could explain them.
    pub fn is_quartile_family(self) -> bool {
        matches!(
            self,
            StatKind::Q1
                | StatKind::Q3
                | StatKind::Iqr
                | StatKind::LowerFence
                | StatKind::UpperFence
        )
    }

    pub fn label(self) -> &'static str {
        match self {
            StatKind::Mean => "mean",
            StatKind::Median => "median",
            StatKind::Mode => "mode",
            StatKind::Range => "range",
            StatKind::Q1 => "Q1",
            StatKind::Q3 => "Q3",
            StatKind::Iqr => "IQR",
            StatKind::LowerFence => "lower fence",
            StatKind::UpperFence => "upper fence",
            StatKind::PopulationVariance => "population variance",
            StatKind::SampleVariance => "sample variance",
            StatKind::Variance => "variance",
            StatKind::PopulationStdDev => "population standard deviation",
            StatKind::SampleStdDev => "sample standard deviation",
            StatKind::StdDev => "standard deviation",
            StatKind::WeightedMean => "weighted mean",
        }
    }

    /// Whether the written name states its divisor convention. Variance and
    /// standard deviation without one stay grey rather than guessing `n` or
    /// `n - 1`.
    pub fn has_stated_divisor(self) -> bool {
        !matches!(self, StatKind::Variance | StatKind::StdDev)
    }

    /// Whether this statistic needs a declared weights list.
    pub fn needs_weights(self) -> bool {
        matches!(self, StatKind::WeightedMean)
    }
}

/// Exact evidence that a descriptive-statistics claim is false.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StatsEvidence {
    /// The written value differs from the exact statistic of the data.
    Value {
        statistic: StatKind,
        actual: Rational,
        claimed: Rational,
    },
    /// A fence was written with a multiple of the IQR other than the exact
    /// signed `3/2`. This is wrong under every quartile convention; `fence`
    /// is the correct fence value.
    FenceMultiplier {
        statistic: StatKind,
        expected: Rational,
        claimed: Rational,
        fence: Rational,
    },
}

/// The exact verdict for one descriptive-statistics claim.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StatsCheck {
    Right,
    Wrong { evidence: StatsEvidence },
}

/// One element named in a finite-set claim. Integer and letter elements sort
/// before the one fresh element that stands for everything unnamed.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum DiscreteElement {
    Integer(i128),
    Letter(char),
    Fresh,
}

/// Exact evidence that a discrete claim is false. Every variant is a finite
/// witness: a truth-table assignment, one element in exactly one set, one
/// integer whose residues differ, two exact values, or two exact degrees.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DiscreteEvidence {
    /// At this assignment the two sides of the equivalence differ.
    Logic {
        assignment: Vec<(char, bool)>,
        left: bool,
        right: bool,
    },
    /// At this element and assignment the two sides disagree about
    /// membership. For a subset claim this is an element of the left side
    /// that is not in the right side.
    SetWitness {
        element: DiscreteElement,
        assignment: Vec<(char, bool)>,
        in_left: bool,
        in_right: bool,
    },
    /// At integer `at` the two sides have residues `left` and `right`
    /// modulo `modulus`.
    Congruence {
        at: i128,
        modulus: i128,
        left: i128,
        right: i128,
    },
    /// The two written counting values are different exact rationals.
    Values { left: Rational, right: Rational },
    /// The exact degree of the ratio's numerator exceeds the exact degree
    /// of its denominator, so the ratio grows without bound.
    BigO {
        numerator_degree: i64,
        denominator_degree: i64,
    },
}

/// The exact evidence for a false quotient-and-remainder claim.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DivisionEvidence {
    /// The two sides differ at this exact point.
    Point(Rational),
    /// The remainder's degree is not below the divisor's.
    Degree { remainder: usize, divisor: usize },
    /// The divisor is zero at this point, and the claim does not say so.
    Excluded(Rational),
    /// The claim excludes a point where the divisor is not zero.
    NotExcluded(Rational),
}

/// Why a bracket-vector claim is false. Every case is exact: a component
/// index with both rationals, two written dimensions, or one exact value.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VectorEvidence {
    /// The vectors differ at this 1-based component.
    Component {
        index: usize,
        actual: Rational,
        claimed: Rational,
    },
    /// Two vectors are compared across different dimensions.
    Dimension { actual: usize, claimed: usize },
    /// A claim of one kind is written as the other, as in a dot product
    /// written as a componentwise product vector.
    Vector { actual: String, claimed: String },
    /// One exact value differs, as in a dot product or a squared magnitude.
    Value { actual: Rational, claimed: Rational },
}

/// Why a coordinate-geometry claim is false. Every value is exact: a
/// written value or point, one assignment to the named coordinates, or
/// one point on exactly one of two circles.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CoordEvidence {
    /// One exact scalar value differs, as in a distance or a slope.
    Value { actual: String, claimed: String },
    /// One exact point differs, as in a midpoint.
    Point { actual: String, claimed: String },
    /// The slope is on one side of `undefined` and the claim says the
    /// other: `actual` is the exact slope (or the word `undefined`) and
    /// `claimed` is what the line said.
    UndefinedSlope { actual: String, claimed: String },
    /// Two formula sides differ at this exact assignment to the named
    /// coordinates, with both exact values there.
    Formula {
        at: Vec<(String, Rational)>,
        actual: String,
        claimed: String,
    },
    /// Two formula sides are not defined at the same named-coordinate
    /// assignment, and this exact assignment defines only one side.
    Domain { at: Vec<(String, Rational)> },
    /// Two circle equations differ at this exact point: the point string,
    /// and each equation's left-minus-right value there, one of them zero.
    Circle {
        at: String,
        premise: String,
        claimed: String,
    },
}

/// Why a bracket-matrix claim is false. Every case is exact: the first
/// differing entry with both rationals and the whole expected matrix, or
/// the exact result against the written side when shapes or kinds differ.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MatrixEvidence {
    /// The matrices differ at this 1-based entry; `expected` renders the
    /// exact computed matrix.
    Entry {
        row: usize,
        col: usize,
        actual: Rational,
        claimed: Rational,
        expected: String,
    },
    /// The computed matrix and the written side differ in shape or kind;
    /// both sides are rendered exactly.
    Shape { actual: String, claimed: String },
    /// A determinant claim has a different exact value from the written
    /// scalar.
    Value { actual: Rational, claimed: Rational },
}

/// Exact evidence for one wrong cell of a structured long-division
/// scaffold record (CHK-10). `step` counts work rows from the top of
/// the scaffold, starting at 0. Values are the exact whole numbers the
/// reading and the canonical division give for that cell.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LongDivisionEvidence {
    /// The divisor cell reads zero: division by zero.
    DivisorZero { dividend: i64 },
    /// The claimed quotient differs from the exact quotient.
    Quotient { expected: i64, claimed: i64 },
    /// A bracket product row differs from quotient digit times divisor.
    Product { step: usize, expected: i64, claimed: i64 },
    /// A bracket remainder row differs from the exact remainder with
    /// the next digit brought down (the final remainder on the last row).
    Remainder { step: usize, expected: i64, claimed: i64 },
    /// Work was written in a row after the division had finished.
    ExtraStep { step: usize, claimed: i64 },
    /// A partial-quotients chunk is not a multiple of the divisor.
    ChunkNotMultiple { step: usize, chunk: i64, divisor: i64, remainder: i64 },
    /// A partial-quotients chunk subtracts nothing.
    ChunkZero { step: usize },
    /// A partial-quotients chunk exceeds what remains to divide.
    ChunkTooLarge { step: usize, chunk: i64, remaining: i64 },
    /// A running remainder is not the dividend less the chunks so far.
    RunningRemainder { step: usize, expected: i64, claimed: i64 },
    /// The chunks sum to a different quotient than the one claimed.
    ChunkSum { expected: i64, claimed: i64 },
    /// The claimed final remainder is not what is left.
    FinalRemainder { expected: i64, claimed: i64 },
    /// The claimed final remainder is not below the divisor.
    RemainderTooLarge { claimed: i64, divisor: i64 },
}

/// The exact verdict for one logic, set, congruence, counting or Big-O claim.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DiscreteCheck {
    Right,
    Wrong { evidence: DiscreteEvidence },
}

/// Exact evidence that a precalculus claim is false. Every payload is an
/// exact point or an exact rendered value; nothing here is a decimal.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PrecalcEvidence {
    /// This exact point lies on exactly one of the two conics; each string
    /// is that conic polynomial's exact value at the point.
    ConicPoint {
        at: String,
        premise: String,
        claimed: String,
    },
    /// A conic property (centre, focus, axis length and the like) has this
    /// exact actual value, not the written one.
    ConicValue {
        kind: String,
        actual: String,
        claimed: String,
    },
    /// This exact rectangular point lies on exactly one of the two polar
    /// curves; each string says which side it belongs to.
    PolarPoint {
        at: String,
        premise: String,
        claimed: String,
    },
    /// A polar point conversion names this exact actual value.
    PolarValue { actual: String, claimed: String },
    /// This exact point comes from the parametric curve but does not satisfy
    /// the claimed rectangular equation (or the reverse).
    ParametricPoint {
        at: String,
        premise: String,
        claimed: String,
    },
    /// A triangle quantity has this exact actual value, not the written one.
    TriangleValue {
        name: String,
        actual: String,
        claimed: String,
    },
    /// At this exact sample point the expression is negative, not the
    /// written sign (or the reverse).
    SignSample {
        at: Rational,
        actual: String,
        claimed: String,
    },
    /// This exact endpoint is included or excluded the other way round.
    SignEndpoint {
        at: Rational,
        actual: String,
        claimed: String,
    },
    /// A domain, asymptote or hole claim differs from the exact one.
    RationalClaim {
        kind: String,
        actual: String,
        claimed: String,
    },
}

/// Exact values that satisfy one line but not the other. A one-variable line
/// names `x`; a linear system names every variable in sorted order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Counterexample {
    /// The unknown the student wrote, when proof read it as `x`.
    pub(super) written: Option<char>,
    pub(super) values: Vec<(char, Rational)>,
    /// Two exact numeric sides that differ, for arithmetic claims. Boxed so
    /// the shared counterexample stays pointer-sized enough for `Step`.
    pub(super) sides: Option<Box<(Rational, Rational)>>,
    /// A point the two written expressions cannot both use, and whether they
    /// are proven equal everywhere else.
    pub(super) domain: Option<(Rational, bool)>,
    /// Exact evidence for a false quadratic-root or boundary claim.
    pub(super) algebraic: Option<Box<AlgebraicEvidence>>,
    /// This evidence is for an identity rewrite, not an equation's solutions.
    pub(super) identity: bool,
    /// Exact evidence for a false limit claim.
    pub(super) limit: Option<Box<LimitEvidence>>,
    /// Exact evidence for a false derivative claim.
    pub(super) derivative: Option<Box<DerivativeEvidence>>,
    /// Exact evidence for a false trig value or identity claim.
    pub(super) trig: Option<Box<TrigEvidence>>,
    /// Exact evidence for a false unit conversion or dimensional claim.
    pub(super) unit: Option<Box<UnitEvidence>>,
    /// Exact evidence for a false tangent, monotonic or extremum claim.
    pub(super) application: Option<Box<ApplicationEvidence>>,
    /// Exact evidence for a false antiderivative, definite integral or area.
    pub(super) integral: Option<Box<IntegralEvidence>>,
    /// Exact evidence for a false sequence, finite sum or series claim.
    pub(super) series: Option<Box<SeriesEvidence>>,
    /// Exact evidence for a false Bernoulli or binomial claim.
    pub(super) probability: Option<Box<ProbabilityEvidence>>,
    /// Exact evidence for a false descriptive-statistics claim.
    pub(super) stats: Option<Box<StatsEvidence>>,
    /// Exact evidence for a false logic, set, congruence, counting or
    /// Big-O claim.
    pub(super) discrete: Option<Box<DiscreteEvidence>>,
    /// Exact evidence for a false quotient-and-remainder claim.
    pub(super) division: Option<Box<DivisionEvidence>>,
    /// Exact evidence for one wrong scaffold cell of a long division.
    pub(super) long_division: Option<Box<LongDivisionEvidence>>,
    /// The line's own letter when it is not `x`.
    pub(super) letter: Option<char>,
}


impl Counterexample {
    pub fn division(evidence: DivisionEvidence) -> Self {
        Counterexample {
            written: None,
            values: Vec::new(),
            division: Some(Box::new(evidence)),
            ..Counterexample::x(Rational::ZERO)
        }
    }

    /// Exact evidence for one wrong cell of a structured long division.
    pub fn long_division(evidence: LongDivisionEvidence) -> Self {
        Counterexample {
            written: None,
            values: Vec::new(),
            long_division: Some(Box::new(evidence)),
            ..Counterexample::x(Rational::ZERO)
        }
    }

    pub fn x(value: Rational) -> Self {
        Counterexample {
            written: None,
            values: vec![('x', value)],
            sides: None,
            domain: None,
            algebraic: None,
            identity: false,
            limit: None,
            derivative: None,
            trig: None,
            unit: None,
            application: None,
            integral: None,
            series: None,
            probability: None,
            stats: None,
            discrete: None,
            division: None,
            long_division: None,
            letter: None,
        }
    }

    pub fn point(values: Vec<(char, Rational)>) -> Self {
        Counterexample {
            written: None,
            values,
            sides: None,
            domain: None,
            algebraic: None,
            identity: false,
            limit: None,
            derivative: None,
            trig: None,
            unit: None,
            application: None,
            integral: None,
            series: None,
            probability: None,
            stats: None,
            discrete: None,
            division: None,
            long_division: None,
            letter: None,
        }
    }

    /// Exact evidence for a numeric claim that does not name a variable.
    pub fn numbers(left: Rational, right: Rational) -> Self {
        Counterexample {
            written: None,
            values: Vec::new(),
            sides: Some(Box::new((left, right))),
            domain: None,
            algebraic: None,
            identity: false,
            limit: None,
            derivative: None,
            trig: None,
            unit: None,
            application: None,
            integral: None,
            series: None,
            probability: None,
            stats: None,
            discrete: None,
            division: None,
            long_division: None,
            letter: None,
        }
    }

    /// A rational point where two rewritten expressions have different values.
    pub fn identity(value: Rational) -> Self {
        Counterexample {
            written: None,
            values: vec![('x', value)],
            sides: None,
            domain: None,
            algebraic: None,
            identity: true,
            limit: None,
            derivative: None,
            trig: None,
            unit: None,
            application: None,
            integral: None,
            series: None,
            probability: None,
            stats: None,
            discrete: None,
            division: None,
            long_division: None,
            letter: None,
        }
    }

    /// A rational point that only one of two rewritten expressions can use.
    pub fn domain(value: Rational) -> Self {
        Counterexample {
            written: None,
            values: Vec::new(),
            sides: None,
            domain: Some((value, false)),
            algebraic: None,
            identity: true,
            limit: None,
            derivative: None,
            trig: None,
            unit: None,
            application: None,
            integral: None,
            series: None,
            probability: None,
            stats: None,
            discrete: None,
            division: None,
            long_division: None,
            letter: None,
        }
    }
    /// The same, where the two are proven equal wherever both are defined.
    pub(super) fn hole(value: Rational) -> Self {
        let mut found = Self::domain(value);
        found.domain = Some((value, true));
        found
    }

    /// Why a rewrite that is true wherever both sides are defined is not
    /// simply right: yellow, never red.
    pub(crate) fn true_elsewhere(&self) -> Option<Box<TrigEvidence>> {
        let (at, true) = self.domain? else {
            return None;
        };
        Some(Box::new(TrigEvidence::Undefined { at: rational_text(at) }))
    }


    /// Exact evidence for a false quadratic-root or boundary claim.
    pub fn quadratic(evidence: AlgebraicEvidence) -> Self {
        Counterexample {
            written: None,
            values: Vec::new(),
            sides: None,
            domain: None,
            algebraic: Some(Box::new(evidence)),
            identity: false,
            limit: None,
            derivative: None,
            trig: None,
            unit: None,
            application: None,
            integral: None,
            series: None,
            probability: None,
            stats: None,
            discrete: None,
            division: None,
            long_division: None,
            letter: None,
        }
    }

    /// Exact evidence for a false limit claim.
    pub fn limit(actual: LimitValue, claimed: LimitValue, continuity: Continuity) -> Self {
        Counterexample {
            written: None,
            values: Vec::new(),
            sides: None,
            domain: None,
            algebraic: None,
            identity: false,
            limit: Some(Box::new(LimitEvidence {
                actual,
                claimed,
                continuity,
            })),
            derivative: None,
            trig: None,
            unit: None,
            application: None,
            integral: None,
            series: None,
            probability: None,
            stats: None,
            discrete: None,
            division: None,
            long_division: None,
            letter: None,
        }
    }

    /// Exact evidence for a false derivative claim.
    pub fn derivative(evidence: DerivativeEvidence) -> Self {
        Counterexample {
            written: None,
            values: Vec::new(),
            sides: None,
            domain: None,
            algebraic: None,
            identity: false,
            limit: None,
            derivative: Some(Box::new(evidence)),
            trig: None,
            unit: None,
            application: None,
            integral: None,
            series: None,
            probability: None,
            stats: None,
            discrete: None,
            division: None,
            long_division: None,
            letter: None,
        }
    }

    /// Exact evidence for a false trig value or identity claim.
    pub fn trig(evidence: TrigEvidence) -> Self {
        Counterexample {
            written: None,
            values: Vec::new(),
            sides: None,
            domain: None,
            algebraic: None,
            identity: false,
            limit: None,
            derivative: None,
            trig: Some(Box::new(evidence)),
            unit: None,
            application: None,
            integral: None,
            series: None,
            probability: None,
            stats: None,
            discrete: None,
            division: None,
            long_division: None,
            letter: None,
        }
    }

    /// Exact evidence for a false unit conversion or dimensional claim.
    pub fn unit(evidence: UnitEvidence) -> Self {
        Counterexample {
            written: None,
            values: Vec::new(),
            sides: None,
            domain: None,
            algebraic: None,
            identity: false,
            limit: None,
            derivative: None,
            trig: None,
            unit: Some(Box::new(evidence)),
            application: None,
            integral: None,
            series: None,
            probability: None,
            stats: None,
            discrete: None,
            division: None,
            long_division: None,
            letter: None,
        }
    }

    /// Exact evidence for a false tangent, monotonic or extremum claim.
    pub fn application(evidence: ApplicationEvidence) -> Self {
        Counterexample {
            written: None,
            values: Vec::new(),
            sides: None,
            domain: None,
            algebraic: None,
            identity: false,
            limit: None,
            derivative: None,
            trig: None,
            unit: None,
            application: Some(Box::new(evidence)),
            integral: None,
            series: None,
            probability: None,
            stats: None,
            discrete: None,
            division: None,
            long_division: None,
            letter: None,
        }
    }

    /// Exact evidence for a false antiderivative, definite integral or area.
    pub(crate) fn implicit(evidence: ImplicitEvidence) -> Self {
        let mut out = Self::integral(IntegralEvidence::Implicit(Box::new(evidence.clone())));
        out.values = evidence.at;
        out
    }

    pub fn integral(evidence: IntegralEvidence) -> Self {
        Counterexample {
            written: None,
            values: Vec::new(),
            sides: None,
            domain: None,
            algebraic: None,
            identity: false,
            limit: None,
            derivative: None,
            trig: None,
            unit: None,
            application: None,
            integral: Some(Box::new(evidence)),
            series: None,
            probability: None,
            stats: None,
            discrete: None,
            division: None,
            long_division: None,
            letter: None,
        }
    }

    /// Exact evidence for a false sequence, finite sum or series claim.
    pub fn series(evidence: SeriesEvidence) -> Self {
        Counterexample {
            written: None,
            values: Vec::new(),
            sides: None,
            domain: None,
            algebraic: None,
            identity: false,
            limit: None,
            derivative: None,
            trig: None,
            unit: None,
            application: None,
            integral: None,
            series: Some(Box::new(evidence)),
            probability: None,
            stats: None,
            discrete: None,
            division: None,
            long_division: None,
            letter: None,
        }
    }

    /// Exact evidence for a false Bernoulli or binomial claim.
    pub fn probability(evidence: ProbabilityEvidence) -> Self {
        Counterexample {
            written: None,
            values: Vec::new(),
            sides: None,
            domain: None,
            algebraic: None,
            identity: false,
            limit: None,
            derivative: None,
            trig: None,
            unit: None,
            application: None,
            integral: None,
            series: None,
            probability: Some(Box::new(evidence)),
            stats: None,
            discrete: None,
            division: None,
            long_division: None,
            letter: None,
        }
    }

    /// Exact evidence for a false logic, set, congruence, counting or
    /// Big-O claim.
    pub fn discrete(evidence: DiscreteEvidence) -> Self {
        Counterexample {
            written: None,
            values: Vec::new(),
            sides: None,
            domain: None,
            algebraic: None,
            identity: false,
            limit: None,
            derivative: None,
            trig: None,
            unit: None,
            application: None,
            integral: None,
            series: None,
            discrete: Some(Box::new(evidence)),
            division: None,
            long_division: None,
            stats: None,
            probability: None,
            letter: None,
        }
    }

    /// Exact evidence for a false descriptive-statistics claim.
    pub fn stats(evidence: StatsEvidence) -> Self {
        Counterexample {
            written: None,
            values: Vec::new(),
            sides: None,
            domain: None,
            algebraic: None,
            identity: false,
            limit: None,
            derivative: None,
            trig: None,
            unit: None,
            application: None,
            integral: None,
            series: None,
            probability: None,
            stats: Some(Box::new(evidence)),
            discrete: None,
            division: None,
            long_division: None,
            letter: None,
        }
    }

    /// The letter a one-variable line is written in.
    pub fn letter(&self) -> char {
        self.letter.unwrap_or('x')
    }

    /// The same evidence for a line written in another letter.
    pub(super) fn named(mut self, letter: char) -> Self {
        self.letter = Some(letter);
        for (name, _) in &mut self.values {
            *name = letter;
        }
        self
    }

    pub fn values(&self) -> &[(char, Rational)] {
        &self.values
    }

    /// Blame the unknown the student wrote, not the checker's `x`.
    pub(crate) fn rename_unknown(&mut self, to: char) {
        if to == 'x' {
            return;
        }
        self.written = Some(to);
        for (name, _) in &mut self.values {
            if *name == 'x' {
                *name = to;
            }
        }
    }

    /// The written unknown for this evidence, when it was read as `x`.
    pub fn written_name(&self) -> Option<char> {
        self.written
    }

    pub fn number_pair(&self) -> Option<(Rational, Rational)> {
        self.sides.as_deref().copied()
    }

    /// Where a rewrite changed the written domain.
    pub fn domain_point(&self) -> Option<Rational> {
        self.domain.map(|(at, _)| at)
    }

    /// Exact evidence about a quadratic root or boundary.
    pub fn algebraic(&self) -> Option<&AlgebraicEvidence> {
        self.algebraic.as_deref()
    }

    /// Whether this is evidence about an identity rewrite.
    pub fn is_identity(&self) -> bool {
        self.identity
    }

    /// The exact actual limit and the written claim, for a false limit claim.
    pub fn limit_pair(&self) -> Option<(LimitValue, LimitValue)> {
        self.limit
            .as_ref()
            .map(|evidence| (evidence.actual, evidence.claimed))
    }

    /// Continuity at the approach point of a false limit claim.
    pub fn limit_continuity(&self) -> Option<Continuity> {
        self.limit.as_ref().map(|evidence| evidence.continuity)
    }

    /// Exact evidence for a false derivative claim.
    pub fn derivative_evidence(&self) -> Option<DerivativeEvidence> {
        self.derivative.as_deref().cloned()
    }

    /// Exact evidence for a false trig value or identity claim.
    pub fn trig_evidence(&self) -> Option<&TrigEvidence> {
        self.trig.as_deref()
    }

    /// Exact evidence for a false unit conversion or dimensional claim.
    pub fn unit_evidence(&self) -> Option<&UnitEvidence> {
        self.unit.as_deref()
    }

    /// Exact evidence for a false tangent, monotonic or extremum claim.
    pub fn application_evidence(&self) -> Option<&ApplicationEvidence> {
        self.application.as_deref()
    }

    /// The exact evidence for a false integral claim.
    pub fn integral_evidence(&self) -> Option<&IntegralEvidence> {
        self.integral.as_deref()
    }

    /// The exact evidence for a false sequence, finite sum or series claim.
    pub fn series_evidence(&self) -> Option<&SeriesEvidence> {
        self.series.as_deref()
    }

    /// The exact evidence for a false quotient-and-remainder claim.
    pub fn long_division_evidence(&self) -> Option<&LongDivisionEvidence> {
        self.long_division.as_deref()
    }

    pub fn division_evidence(&self) -> Option<&DivisionEvidence> {
        self.division.as_deref()
    }

    /// The exact evidence for a false Bernoulli or binomial claim.
    pub fn probability_evidence(&self) -> Option<&ProbabilityEvidence> {
        self.probability.as_deref()
    }

    /// Exact evidence for a false descriptive-statistics claim.
    pub fn stats_evidence(&self) -> Option<&StatsEvidence> {
        self.stats.as_deref()
    }

    /// Exact evidence for a false logic, set, congruence, counting or
    /// Big-O claim.
    pub fn discrete_evidence(&self) -> Option<&DiscreteEvidence> {
        self.discrete.as_deref()
    }

    /// Exact evidence for a false precalculus claim.
    pub fn precalc_evidence(&self) -> Option<&PrecalcEvidence> {
        match self.integral.as_deref() {
            Some(IntegralEvidence::Precalc(evidence)) => Some(evidence),
            _ => None,
        }
    }
}

/// The result of checking one written line against the previous line.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Step {
    Right,
    Wrong { counterexample: Counterexample },
    Unsupported(StepError),
}

/// Why a step could not be proven. Every case is a refusal, never a guess.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StepError {
    NoEquals,
    ManyEquals,
    EmptySide,
    Parse(ParseError),
    Canon(CanonError),
    NotLinearOrQuadratic,
    NoRationalRoots,
    Overflow,
    NoCounterexample,
    /// The line claims a nonempty proper subset of the proven solution
    /// set: every value written is a true solution, but the full set is
    /// missing. Nothing written is false, so the line is grey, never red;
    /// only the complete set is green.
    IncompleteSolutions,
    /// A written `±` claim does not hold on both signed readings: one
    /// reading alone was proven, so the line is ambiguous and stays grey.
    MixedBranches,
    /// The line keeps every solution of the one above and adds some that only
    /// squaring, clearing a fraction or joining logarithms lets in. The step
    /// is the usual one, so it is grey: its answers still need trying.
    ExtraSolutions,
    /// A claim about a function is true as far as it goes, but the same is
    /// true at `at`, which it leaves out. Grey: nothing written is false.
    LeavesOut { at: Rational },
    /// The exact value rounded to the places written, joined by `=`. It is
    /// not equal, so never green, but it is no mistake either.
    Rounded,
    /// An equation and an inequality cannot be compared as one step.
    MixedRelations,
    /// A polynomial interval boundary is not rational, so no exact span exists.
    NoRationalBoundary,
    /// A written radical claim is outside the exact quadratic slice, so it
    /// must not fall through to a lane that compares solution sets.
    UnsupportedRadical,
    /// An exact constant claim (pi, a constant logarithm, a fractional
    /// power) is outside the bounded slice, so it must not fall through to
    /// a lane that compares solution sets.
    UnsupportedConstant,
    /// An exact complex-arithmetic claim is outside the bounded slice, so
    /// it must not fall through to a lane that compares solution sets.
    UnsupportedComplex,
    /// A quotient-and-remainder claim is incomplete or malformed.
    DivisionForm,
    /// A long-division scaffold record is incomplete: skipped or
    /// stopped work, an empty cell, or ink outside the scaffold cells.
    LongDivisionForm,
    /// A previous unreadable line left no proven line to check against.
    NoContext,
    /// The reader could not produce a confident, well-formed transcript.
    Unreadable,
    /// Plausible readings of the line exist, but they do not all get the
    /// same verdict, so no mark may be shown.
    AmbiguousReading,
    /// The line is one piece of a written row, so it says nothing alone.
    TornRow,
    /// The checker proved the line wrong, but the reading (or the line it
    /// was judged against) was not certain enough to show red, so no mark
    /// may be shown.
    WeakReading,
    /// The checker proved the line wrong, but the next line recovers from
    /// the last proven line before it, so the wrong may be a misread or
    /// already corrected and no mark may be shown.
    IsolatedWrong,
    /// More disjuncts than the list limit allows.
    ListTooLong,
    /// Two nonempty systems use different variables, so their solution sets
    /// live in different spaces and cannot be compared.
    VariableMismatch,
    /// A numeric claim has no decimal approximation to define its precision.
    UnclearPrecision,
    /// The previous line is an approximation, so it cannot supply exact context.
    ApproximateContext,
    /// An exact operation had no real rational value.
    Undefined,
    /// A numeric line mixes forms that cannot be compared exactly.
    NumericForm,
    /// A two-variable claim is outside the bounded polynomial slice.
    UnsupportedMultivar,
    /// A bracket-vector claim is malformed or outside the exact slice.
    UnsupportedVector,
    /// A bracket-matrix claim is malformed or outside the exact slice.
    UnsupportedMatrix,
    /// A coordinate-geometry claim is malformed or outside the exact slice.
    UnsupportedCoord,
    /// An identity rewrite was compared with an equation or inequality.
    MixedForms,
    /// Limit notation is incomplete or contains an unsupported relation.
    LimitForm,
    /// A limit names a variable other than `x`.
    LimitVariable,
    /// The approach point is not an exact rational or signed infinity.
    LimitPoint,
    /// The claimed limit is not an exact rational, signed infinity or DNE.
    LimitValue,
    /// The limit's expression or shape is outside the exact rational forms.
    UnsupportedLimit,
    /// Derivative notation is incomplete or contains an unsupported relation.
    DerivativeForm,
    /// A derivative names a variable other than `x`.
    DerivativeVariable,
    /// The derivative's expression or shape is outside the exact rational forms.
    UnsupportedDerivative,
    /// Trig notation is incomplete or mixes relation forms.
    TrigForm,
    /// A trig value, angle or identity is outside the exact bounded forms.
    UnsupportedTrig,
    /// A variable trig equality is an equation, not an identity claim.
    TrigEquation,
    /// No exact special-angle witness could be found for a false identity.
    UnprovenTrig,
    /// The two written trig sides cannot be proven to share a domain.
    UnprovenTrigDomain,
    /// The exponential or logarithmic derivative has no exact witness.
    UnprovenExpLog,
    /// The claimed exponential or logarithmic side cannot be proven to share
    /// the original function's written domain.
    UnprovenExpLogDomain,
    /// Unit notation is incomplete or has an unsupported power or operation.
    UnitForm,
    /// A unit symbol is unknown or ambiguous, or the conversion needs
    /// information this checker does not have, such as a density.
    UnsupportedUnit,
    /// A `given` declaration is malformed.
    GivenForm,
    /// A function call names no definition in this box.
    UnknownGiven,
    /// Two definitions for one function name disagree.
    ConflictingGiven,
    /// Given definitions depend on each other.
    CircularGiven,
    /// A given's expression is outside the exact polynomial or rational forms.
    UnsupportedGiven,
    /// Absolute-value notation is incomplete or mixes relation forms.
    AbsForm,
    /// An absolute-value relation is outside a linear argument with a constant
    /// bound.
    UnsupportedAbs,
    /// A tangent, monotonic or extremum claim is incomplete or names another
    /// kind of relation.
    ApplicationForm,
    /// The function, interval or critical points are outside the exact forms
    /// this bounded calculus lane can represent.
    UnsupportedApplication,
    /// Integral notation is incomplete or has an unsupported bound.
    IntegralForm,
    /// The integrand or claimed primitive is outside the exact supported forms.
    UnsupportedIntegral,
    /// The integrand is undefined inside the closed interval, so the
    /// fundamental theorem cannot be applied to a proper integral.
    ImproperIntegral,
    /// A definite integral is proper, so it belongs to the integration lane.
    NotImproper,
    /// Improper-integral notation is incomplete or has an unsupported bound.
    ImproperForm,
    /// The improper integrand or claimed verdict is outside the exact
    /// monomial primitive and rational one-sided-limit forms.
    UnsupportedImproper,
    /// An area claim needs a constant exact sign on the interval.
    UnsupportedArea,
    /// Sequence or series notation is incomplete or mixes claim forms.
    SeriesForm,
    /// A series index is not one admissible letter, or a bound is not an
    /// integer.
    SeriesVariable,
    /// A finite summation range is reversed, or too large to certify.
    SeriesRange,
    /// The sequence, term or claimed value is outside the exact forms.
    UnsupportedSeries,
    /// Sequence context stated in one box disagrees with itself, so no
    /// dependent claim can be decided.
    ConflictingSequence,
    /// Convergence is proven, but the exact sum is not representable here.
    UnsupportedSeriesSum,
    /// A Taylor or Maclaurin claim is malformed.
    TaylorForm,
    /// The degree is negative or outside the exact work limit.
    TaylorRange,
    /// The function, center or claimed polynomial is outside the exact forms.
    UnsupportedTaylor,
    /// A power-series claim is malformed.
    PowerSeriesForm,
    /// The power series or its endpoint is outside the exact supported forms.
    UnsupportedPowerSeries,
    /// Bernoulli or binomial notation is incomplete or has the wrong shape.
    ProbabilityForm,
    /// The model or claim is outside the exact bounded probability forms.
    UnsupportedProbability,
    /// The stated probability is outside [0, 1], or the trial count is not a
    /// bounded nonnegative integer.
    ProbabilityRange,
    /// Two models for one variable disagree.
    ConflictingProbability,
    /// A claim names a variable with no model in this box.
    UnknownProbability,
    /// Descriptive-statistics notation is incomplete or malformed.
    StatsForm,
    /// No single readable data list exists in this box or question.
    StatsContext,
    /// The data do not determine this statistic exactly.
    UnsupportedStats,
    /// Discrete notation is incomplete or mixes claim forms.
    DiscreteForm,
    /// A discrete operator, universe or form is outside the exact bounded
    /// grammar, so no verdict is invented for it.
    UnsupportedDiscrete,
    /// A discrete variable count, element count or argument exceeds the
    /// documented exact work bound.
    DiscreteRange,
    /// Two finite-set definitions for one name in this box disagree.
    ConflictingDiscreteSet,
    /// Two written values for one scalar quantity disagree.
    ConflictingQuantity,
    /// Quantity definitions depend on each other, so no value can be read.
    CircularQuantity,
    /// A formula claim still has two or more names without a value.
    UnresolvedQuantity,
    /// A quantity claim is outside exact arithmetic with values and one formula.
    UnsupportedQuantity,
    /// A conic claim is malformed or outside the exact bounded forms.
    UnsupportedConic,
    /// A polar or parametric claim is malformed or outside the exact
    /// bounded forms.
    UnsupportedPolar,
    /// A triangle claim is malformed, outside the exact bounded forms, or
    /// its givens do not determine the asked quantity exactly.
    UnsupportedTriangle,
    /// A sign-chart or rational-function claim is malformed or outside the
    /// exact bounded forms.
    UnsupportedSignChart,
    /// An implicit differentiation or related-rates step is malformed or
    /// outside the exact bounded forms.
    UnsupportedImplicit,
}
