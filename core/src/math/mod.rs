//! Exact one-variable expressions: rational numbers, canonical polynomials,
//! and step checking. No value is ever a float, and unsupported input is a
//! refusal rather than a guess.
//!
//! The implementation is split by checker lane so each rule family can be
//! read and tested on its own: `exact` holds numbers and expression values,
//! `parser` the one grammar every lane shares, `algebra`, `inequality`,
//! `rational_abs`, `quadratic`, `division`, `methods`, `trig`, `trig_solutions`, `trig_two`, `limit`, `derivative`, `exp_log`,
//! `applications`, `integrals`, `improper`, `series`, `taylor`, `discrete`,
//! `units`, `probability`, `stats`, `long_division`, `matrices`, `coord` and `complex` are the lane rules, `relation`
//! equation/inequality parsing, `constants` exact constant claims
//! (polynomials in `pi`, folded constant logarithms, written fractional
//! powers), `evidence` the reported reasons, and `check` the lane
//! classification and dispatch that keeps a line in exactly one lane. Sibling
//! modules reach each other through this facade; only the public items below
//! leave `math`.

use std::borrow::Cow;
use std::cmp::Ordering;

mod algebra;
mod applications;
mod chains;
mod check;
mod complex;
mod conics;
mod constants;
mod coord;
mod definite;
mod derivative;
mod discrete;
mod division;
mod evidence;
mod exact;
mod exp_log;
mod exp_solve;
mod same;
mod functions;
mod givens;
mod improper;
mod implicit;
mod inequality;
mod integrals;
mod limit;
mod long_division;
mod matrices;
mod methods;
mod mixed_trig;
mod multivar;
mod parser;
mod polar;
mod sign_chart;
mod subscripts;
mod triangles;
mod probability;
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
mod vectors;
mod whole;
mod worded;

#[cfg(test)]
mod tests;

// Lane implementations share exact types and helpers through this facade.
// The glob re-exports stay inside `math`; only the `pub use` list below is
// reachable from the rest of the crate.
pub(in crate::math) use self::algebra::*;
pub(in crate::math) use self::derivative::{
    calc_exprs_equal, derivative_claim_exprs, diff_expr, entire_everywhere, expr_node_count,
    expr_restrictions, exact_value, poly_term_expr, restrictions_all_covered, Restrict,
};
pub(crate) use self::definite::{no_value_at, rounds_to};
pub(crate) use self::exp_solve::{closed_roots, one_root, solves, solves_alone};
pub(crate) use self::subscripts::is_subscript_name;
pub(crate) use self::derivative::{flatten_mul, rebuild_mul, subst_x};
pub(in crate::math) use self::integrals::{ftc_text_parts, plain_bounds};
pub(crate) use self::definite::{antiderivative as definite_antiderivative, definite_expr};
pub(crate) use self::limit::limit_page_step;
pub(crate) use self::integrals::{antiderivative_candidate, const_value};
pub(in crate::math) use self::integrals::poly_to_expr;
pub(in crate::math) use self::exact::*;
pub(in crate::math) use self::exp_log::{
    constant_log_equal, constant_log_text, exp_log_derivative_claim, exp_written_defined_at,
    symbolic_as_rational, symbolic_derivative, symbolic_eval_defined, symbolic_form,
    symbolic_is_zero,
};
pub(in crate::math) use self::inequality::*;
pub(in crate::math) use self::mixed_trig::{
    mixed_canon_as_rational, mixed_canon_derivative, mixed_canon_eval_zero, mixed_canon_is_zero,
    mixed_derivative_claim, mixed_form_canon, mixed_value_witness,
    mixed_written_defined_at_zero,
};
#[cfg(test)]
pub(in crate::math) use self::limit::negate_limit;
pub(in crate::math) use self::parser::*;
pub(in crate::math) use self::relation::*;
pub(in crate::math) use self::series::{evaluate_term, geometric_form};
pub(in crate::math) use self::trig::*;

pub use self::algebra::{equivalent, CanonError, Polynomial};
pub(crate) use self::algebra::{rational_roots, RationalFunction};
pub use self::conics::{conic_property, is_circle_equation, is_conic_equation, is_property_claim as is_conic_property};
pub use self::polar::is_relation_line as is_polar_relation_line;
pub use self::sign_chart::SignChartScope;
pub use self::triangles::TriangleScope;
pub use self::applications::{application_claim, is_application_claim};
pub use self::improper::{improper_claim, is_improper_claim};
pub use self::integrals::{integral_claim, is_integral_claim};
pub use self::sequence::{is_sequence_claim, SequenceScope, SequenceVerdict};
pub use self::series::{is_series_claim, series_claim};
pub use self::taylor::{is_taylor_claim, taylor_claim};
pub(crate) use self::check::sole_letter;
pub use self::check::{
    check_step, is_bounded_trig_equation, is_bounded_trig_solution, is_equation, is_identity,
    is_relation, is_trig_claim, MAX_LINE_BYTES,
};
pub(crate) use self::chains::{names_var, substitute_var};
pub use self::chains::{
    carried_value, chain_claim, chain_continues_after, chain_elements, continuation_claim, du_step,
    is_arithmetic_value, is_bare_chain_question, is_chain_claim, is_chain_continuation,
    is_substitution_line, same_letters, value_of, ChainContext, ChainValue, ChainVerdict,
};
pub use self::relation::{is_constant_claim, is_radical_claim};
pub use self::derivative::{derivative_claim, is_derivative};
pub use self::discrete::{
    discrete_claim, is_discrete_claim, is_discrete_definition, is_discrete_set_claim,
    DiscreteScope,
};
pub use self::division::{claim as division_claim, is_claim as is_division_claim, DivisionCheck};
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
    ExtremumKind, ImplicitEvidence, ImproperCheck, ImproperClaim, ImproperEvidence, ImproperVerdict, IntegralCheck,
    IntegralEvidence, LimitClaim, LimitSymbolic, LimitValue, LongDivisionEvidence, PrecalcEvidence,
    ProbabilityCheck,
    ProbabilityEvidence, RadiusValue,
    SequenceClaim, SeriesCheck, SeriesClaim, SeriesEvidence, SeriesResult, SeriesVerdict, StatKind,
    StatsCheck, StatsEvidence, Step, StepError, TrigCheck, TrigEvidence, TrigPairDomain,
    TrigPairEvidence, TrigProof, UnitCheck,
    UnitEvidence,
};
pub use self::stats::{is_stats_claim, is_stats_declaration, stats_claim, StatsScope};
pub use self::long_division::{check_bracket, check_partial, parse_cell, CellVerdict, DivKind};
pub use self::exact::{Algebraic, AngleUnit, ExactConst, Expr, Rational, TrigAngle};
pub use self::functions::{FunctionScope, FunctionVerdict};
pub use self::subscripts::{SubscriptScope, SubscriptVerdict};
pub use self::givens::{is_claim as is_given_claim, is_definition_line, GivenScope};
pub(in crate::math) use self::givens::one_var_definition;
pub use self::probability::{
    is_claim as is_probability_claim, is_model_line as is_probability_model_line, ProbabilityScope,
};
pub use self::limit::{is_limit, limit_claim};
pub(crate) use self::limit::{parse_limit_target, LimitPoint, LimitSide};
pub(crate) use self::parser::parse_var;
pub use self::parser::{parse, ParseError};
pub use self::quadratic::Surd;
pub use self::implicit::{
    is_differentiated_line as is_implicit_differentiated_line, ImplicitLine, ImplicitScope,
    ImplicitVerdict, ImplicitVerdictKind,
};
pub use self::trig::trig_claim;
pub(crate) use self::trig::same_trig_equation;
pub use self::units::{is_unit_claim, unit_claim};
pub use self::worded::{is_worded_integral_claim, worded_integral_claim};
