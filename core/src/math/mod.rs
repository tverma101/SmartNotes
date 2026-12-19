//! Exact one-variable expressions: rational numbers, canonical polynomials,
//! and step checking. No value is ever a float, and unsupported input is a
//! refusal rather than a guess.
//!
//! The implementation is split by checker lane so each rule family can be
//! read and tested on its own: `exact` holds numbers and expression values,
//! `parser` the one grammar every lane shares, `algebra`, `inequality`,
//! `rational_abs`, `quadratic`, `division`, `methods`, `trig`, `trig_solutions`, `trig_two`, `limit`, `derivative`, `exp_log`,
//! `applications`, `integrals`, `improper`, `series`, `taylor`, `discrete`,
//! `units`, `quantities`, `probability`, `stats`, `long_division`, `matrices`,
//! `coord` and `complex` are the lane rules, `relation`
//! equation/inequality parsing, `constants` exact constant claims
//! (polynomials in `pi`, folded constant logarithms, written fractional
//! powers), `quantities` named scalar values, formulas and one-angle trig
//! givens, `evidence` the
//! reported reasons, and `check` the lane
//! classification and dispatch that keeps a line in exactly one lane. Sibling
//! modules reach each other through this facade; only the public items below
//! leave `math`.

use std::cmp::Ordering;

/// A single letter that can name a real unknown. Lowercase `e` and `i` are
/// Euler's number and the imaginary unit; uppercase `E` and `I` stay valid
/// physics quantity names. Every lane uses this one rule.
pub(crate) fn is_unknown_letter(c: char) -> bool {
    c.is_ascii_alphabetic() && !matches!(c, 'e' | 'i')
}

mod algebra;
mod applications;
mod check;
mod complex;
mod constants;
mod coord;
mod derivative;
mod discrete;
mod division;
mod evidence;
mod exact;
mod exp_log;
mod expected;
mod givens;
mod improper;
mod inequality;
mod integrals;
mod limit;
mod long_division;
mod mat172;
mod matrices;
mod methods;
mod mixed_trig;
mod multivar;
mod partial_fractions;
mod parser;
mod percent;
mod probability;
mod proportion;
mod quantities;
mod quadratic;
mod rational_abs;
mod relation;
mod sequence;
mod series;
mod stats;
mod taylor;
mod trig;
mod trig_solutions;
mod trig_two;
mod units;
mod unknown;
mod vectors;

#[cfg(test)]
mod tests;

// Lane implementations share exact types and helpers through this facade.
// The glob re-exports stay inside `math`; only the `pub use` list below is
// reachable from the rest of the crate.
pub(in crate::math) use self::algebra::*;
pub(in crate::math) use self::derivative::exact_value;
pub(in crate::math) use self::exact::*;
pub(in crate::math) use self::exp_log::{
    constant_log_equal, constant_log_text, exp_log_derivative_claim, exp_written_defined_at,
    symbolic_as_rational, symbolic_derivative, symbolic_eval_defined, symbolic_form,
    symbolic_is_zero,
};
pub(in crate::math) use self::inequality::*;
pub(in crate::math) use self::mixed_trig::{
    mixed_canon_as_rational, mixed_canon_derivative, mixed_canon_eval_zero, mixed_canon_is_zero,
    mixed_derivative_claim, mixed_form_canon, mixed_written_defined_at_zero,
};
#[cfg(test)]
pub(in crate::math) use self::limit::negate_limit;
pub(in crate::math) use self::parser::*;
pub(in crate::math) use self::relation::*;
pub(in crate::math) use self::series::{evaluate_term, geometric_form};
pub(in crate::math) use self::trig::*;

pub use self::algebra::{equivalent, CanonError, Polynomial};
pub use self::applications::{application_claim, is_application_claim};
pub use self::improper::{improper_claim, is_improper_claim};
pub use self::integrals::{integral_claim, is_integral_claim};
pub use self::sequence::{is_sequence_claim, is_sequence_subscript, SequenceScope, SequenceVerdict};
pub(crate) use self::sequence::is_sequence_list;
pub use self::series::{is_series_claim, series_claim};
pub use self::taylor::{is_taylor_claim, taylor_claim};
pub use self::check::{
    check_step, is_bounded_trig_equation, is_bounded_trig_solution, is_equation, is_identity,
    is_relation, is_self_contained, is_trig_claim, MAX_LINE_BYTES,
};
pub use self::relation::{
    is_constant_claim, is_radical_claim, plain_arithmetic_claim, plain_polynomial_claim,
};
pub use self::derivative::{derivative_claim, is_derivative};
pub use self::expected::proved_correction;
pub(crate) use self::expected::next_calculus_form;
pub use self::discrete::{
    discrete_claim, is_discrete_claim, is_discrete_definition, is_discrete_set_claim,
    DiscreteScope,
};
pub use self::division::{
    claim as division_claim, is_claim as is_division_claim,
    proved_correction as division_proved_correction, DivisionCheck,
};
pub(crate) use self::partial_fractions::{
    parse_context as parse_partial_context, PartialContext,
};
pub use self::matrices::{claim as matrix_claim, is_claim as is_matrix_claim};
pub use self::methods::{claim as method_claim, is_claim as is_method_claim, MethodCheck};
pub use self::evidence::MatrixEvidence;
pub use self::vectors::{claim as vector_claim, is_claim as is_vector_claim};
pub use self::evidence::VectorEvidence;
pub use self::coord::{
    claim as coord_claim, is_bare_formula as is_coord_formula, is_claim as is_coord_claim,
    is_value_claim as is_coord_value_claim, step_pair as coord_step_pair,
};
pub use self::complex::{claim as complex_claim, is_claim as is_complex_claim};
pub use self::mat172::{claim as mat172_claim, is_claim as is_mat172_claim};
pub use self::evidence::CoordEvidence;
pub use self::multivar::{
    check_identity as two_var_identity, claim as multivar_claim, is_claim as is_multivar_claim,
    is_identity as is_two_var_identity,
};
pub use self::evidence::{
    AlgebraicEvidence, ApplicationCheck, ApplicationEvidence, Continuity, Counterexample,
    DerivativeCheck,
    DerivativeDomain, DerivativeEvidence, DiscreteCheck, DiscreteElement, DiscreteEvidence,
    DivisionEvidence,
    ExtremumKind, ImproperCheck, ImproperClaim, ImproperEvidence, ImproperVerdict, IntegralCheck,
    IntegralEvidence, LimitClaim, LimitValue, LongDivisionEvidence, ProbabilityCheck,
    ProbabilityEvidence, RadiusValue,
    SequenceClaim, SeriesCheck, SeriesClaim, SeriesEvidence, SeriesResult, SeriesVerdict, StatKind,
    StatsCheck, StatsEvidence, Step, StepError, TrigCheck, TrigEvidence, TrigPairDomain,
    TrigPairEvidence, TrigProof, UnitCheck,
    UnitEvidence,
};
pub use self::stats::{is_stats_claim, is_stats_declaration, stats_claim, StatsScope};
pub use self::long_division::{check_bracket, check_partial, parse_cell, CellVerdict, DivKind};
pub use self::exact::{Algebraic, AngleUnit, Expr, Rational, TrigAngle};
pub use self::givens::{is_claim as is_given_claim, is_definition_line, GivenScope};
pub(in crate::math) use self::givens::one_var_definition;
pub use self::probability::{
    is_claim as is_probability_claim, is_model_line as is_probability_model_line, ProbabilityScope,
};
pub use self::quantities::{QuantityLine, QuantityScope};
pub use self::limit::{is_limit, limit_claim};
pub use self::parser::{parse, ParseError};
pub use self::percent::{is_percent_claim, percent_claim};
pub(in crate::math) use self::proportion::{is_proportion_claim, normalize_pair, restore};
pub use self::quadratic::Surd;
pub use self::trig::trig_claim;
pub use self::units::{is_unit_claim, unit_claim};
pub(crate) use self::units::is_one_sided_unit_line;
pub(crate) use self::unknown::{one_unknown, rewrite, rewrite_with_map};
