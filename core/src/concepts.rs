//! The topics that progress and practice are sorted by. A topic is only a
//! label: it never decides whether a line is right or wrong. The list stops at
//! Calculus 1; later courses join once the checker covers them properly.

use serde::{Deserialize, Serialize};

/// One topic. New topics go at the end, so saved history keeps its meaning.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub enum Concept {
    Arithmetic,
    LinearEquations,
    Expanding,
    Factoring,
    Quadratics,
    Systems,
    Inequalities,
    Exponents,
    Logarithms,
    Trigonometry,
    Geometry,
    Limits,
    Derivatives,
    Integrals,
    Units,
}

impl Concept {
    pub const ALL: [Concept; 15] = [
        Concept::Arithmetic,
        Concept::LinearEquations,
        Concept::Expanding,
        Concept::Factoring,
        Concept::Quadratics,
        Concept::Systems,
        Concept::Inequalities,
        Concept::Exponents,
        Concept::Logarithms,
        Concept::Trigonometry,
        Concept::Geometry,
        Concept::Limits,
        Concept::Derivatives,
        Concept::Integrals,
        Concept::Units,
    ];

    pub fn name(self) -> &'static str {
        match self {
            Concept::Arithmetic => "Arithmetic",
            Concept::LinearEquations => "Linear equations",
            Concept::Expanding => "Expanding",
            Concept::Factoring => "Factoring",
            Concept::Quadratics => "Quadratics",
            Concept::Systems => "Systems of equations",
            Concept::Inequalities => "Inequalities",
            Concept::Exponents => "Exponents and roots",
            Concept::Logarithms => "Logarithms",
            Concept::Trigonometry => "Trigonometry",
            Concept::Geometry => "Coordinate geometry",
            Concept::Limits => "Limits",
            Concept::Derivatives => "Derivatives",
            Concept::Integrals => "Integrals",
            Concept::Units => "Units",
        }
    }
}

#[cfg(test)]
mod tests {
    use super::Concept;

    #[test]
    fn every_topic_is_listed_once_with_its_own_name() {
        let names: std::collections::HashSet<_> = Concept::ALL.iter().map(|c| c.name()).collect();
        assert_eq!(names.len(), Concept::ALL.len());
        assert!(Concept::ALL.windows(2).all(|w| w[0] < w[1]));
    }
}
