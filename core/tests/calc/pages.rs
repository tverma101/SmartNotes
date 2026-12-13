//! Whole pages of calculus, line under line, with the mark each line earns.
//!
//! `G` is proven, `R` is red, `c` is red because of a line above it, `Y` is
//! true only where both sides are defined, and `-` is grey: given, or not
//! settled. A grey line that starts to earn a colour fails here too, so the
//! new mark gets looked at once by a person.

use smartnotes::check::{check, LineState};

fn mark(state: &LineState) -> char {
    match state {
        LineState::Premise | LineState::Unsupported(_) => '-',
        LineState::Wrong { .. } => 'R',
        LineState::Carried { .. } => 'c',
        LineState::ImplicitDomainOnly { .. } | LineState::TrigDomainOnly { .. } => 'Y',
        _ => 'G',
    }
}

#[rustfmt::skip]
const PAGES: &[(&str, &str)] = &[
    // Point values.
    ("-G-G", "y = x^3; dy/dx = 3x^2; x = 2; dy/dx = 12"),
    ("-G-R", "y = x^3; dy/dx = 3x^2; x = 2; dy/dx = 11"),
    ("-G-G", "y = x^3; dy/dx = 3x^2; x = 2; y = 8"),
    ("-G-R", "y = x^3; dy/dx = 3x^2; x = 2; y = 9"),
    ("-G-GG", "y = x^3; dy/dx = 3x^2; x = 2; y = 8; dy/dx = 12"),
    ("--G", "y = x^3; x = 2; dy/dx = 12"),
    ("--GG", "y = x^3; x = 2; dy/dx = 3x^2; dy/dx = 12"),
    ("-G-G", "f(x) = x^2 + 1; f'(x) = 2x; x = 3; f'(x) = 6"),
    ("-G-G", "y = sin(x); y' = cos(x); x = 0; y' = 1"),
    ("-G-G", "y = sin(x); y' = cos(x); x = pi/3; y' = 1/2"),
    ("-G-R", "y = sin(x); y' = cos(x); x = pi/3; y' = 1/3"),
    ("-G-G", "y = sqrt(x); y' = 1/(2 sqrt(x)); x = 4; y' = 1/4"),
    ("-G-G", "y = e^x; y' = e^x; x = 0; y' = 1"),
    ("-G-G", "y = ln(x); y' = 1/x; x = 2; y' = 1/2"),
    // Slope to solve.
    ("-G-GGG", "y = x^3; dy/dx = 3x^2; dy/dx = 12; 3x^2 = 12; x^2 = 4; x = 2 or x = -2"),
    ("-G-GG-", "y = x^3; dy/dx = 3x^2; dy/dx = 12; 3x^2 = 12; x^2 = 4; x = 2"),
    ("-G-GG", "y = x^3; dy/dx = 3x^2; 3x^2 = 12; x^2 = 4; x = 2 or x = -2"),
    ("-G-R", "y = x^3; dy/dx = 3x^2; dy/dx = 12; 3x^2 = 10"),
    ("-G", "y = 3x + 1; dy/dx = 3"),
    ("-R", "y = 3x + 1; dy/dx = 2"),
    ("-R", "y = x^3; dy/dx = 3"),
    ("-G-GG", "f(x) = x^2 - 4x; f'(x) = 2x - 4; f'(x) = 0; 2x - 4 = 0; x = 2"),
    ("-GGGG", "f(x) = x^2 - 4x; f'(x) = 2x - 4; 2x - 4 = 0; x = 2; f(2) = -4"),
    ("-GGR", "f(x) = x^2 - 4x; f'(x) = 2x - 4; 2x - 4 = 0; x = 3"),
    ("---", "f(x) = x^2 - 4; x^2 - 4 = 0; x = 2"),
    ("-GGGG", "y = x^2 - 4x; y' = 2x - 4; 2x - 4 = 0; x = 2; y = -4"),
    ("-GGGR", "y = x^2 - 4x; y' = 2x - 4; 2x - 4 = 0; x = 2; y = 4"),
    // Implicit.
    ("-G--", "x^2 + y^2 = 25; 2x + 2y dy/dx = 0; 2x = 6; x = 3"),
    ("-GGGG", "x^2 + y^2 = 25; 2x + 2y dy/dx = 0; 2y dy/dx = -2x; dy/dx = -2x/(2y); dy/dx = -x/y"),
    ("-GG--", "x^2 + y^2 = 25; 2y dy/dx = -2x; dy/dx = -x/y; dy/dx = 0; x = 0"),
    ("-G-GG-G", "x^2 + y^2 = 25; 2x + 2y dy/dx = 0; x = 3; 3^2 + y^2 = 25; y^2 = 16; y = 4; dy/dx = -3/4"),
    ("---GG", "x^2 + y^2 = 25; x = 3; y = -4; 2x + 2y dy/dx = 0; dy/dx = 3/4"),
    ("---GG", "x^2 + y^2 = 25; x = 3; y = 4; 6 + 8 dy/dx = 0; dy/dx = -3/4"),
    ("---GG", "x^2 + y^2 = 25; x = 3; y = 4; 2(3) + 2(4) dy/dx = 0; dy/dx = -6/8"),
    ("---GR", "x^2 + y^2 = 25; x = 3; y = 4; 2(3) + 2(4) dy/dx = 0; dy/dx = 6/8"),
    ("-G--GG", "V = (4/3)πr³; dV/dt = 4πr² dr/dt; dV/dt = 100; r = 5; 100 = 4π(5)² dr/dt; dr/dt = 1/π"),
    ("-G--GGG", "V = (4/3)πr³; dV/dt = 4πr² dr/dt; dV/dt = 100; r = 5; 100 = 4π(25) dr/dt; dr/dt = 100/(100π); dr/dt = 1/π"),
    ("-G--R", "V = (4/3)πr³; dV/dt = 4πr² dr/dt; dV/dt = 100; r = 5; dr/dt = 2/π"),
    ("-G---G", "x^2 + y^2 = 100; 2x dx/dt + 2y dy/dt = 0; x = 6; y = 8; dx/dt = 2; dy/dt = -3/2"),
    ("-G---GGG", "x^2 + y^2 = 100; 2x dx/dt + 2y dy/dt = 0; x = 6; y = 8; dx/dt = 2; 12(2) + 16 dy/dt = 0; dy/dt = -24/16; dy/dt = -3/2"),
    ("-G---R", "x^2 + y^2 = 100; 2x dx/dt + 2y dy/dt = 0; x = 6; y = 8; dx/dt = 2; dy/dt = 3/2"),
    ("-G--G", "A = πr²; dA/dt = 2πr dr/dt; dr/dt = 3; r = 10; dA/dt = 2π(10)(3) = 60π"),
    ("-G", "A = πr²; dA/dr = 2πr"),
    ("-R", "A = πr²; dA/dr = πr"),
    ("-G--G", "A = s^2; dA/dt = 2s ds/dt; s = 5; ds/dt = 2; dA/dt = 20"),
    ("-R", "A = s^2; dA/dt = 2s"),
    ("-GY", "y^2 = x^3; 2y dy/dx = 3x^2; dy/dx = 3x^2/(2y)"),
    ("-GGG", "x^2 y + y = 4; 2x y + x^2 y' + y' = 0; y'(x^2 + 1) = -2xy; y' = -2xy/(x^2+1)"),
    ("-R", "x^2 y + y = 4; 2x + x^2 y' + y' = 0"),
    ("-GG", "sin(y) = x; cos(y) dy/dx = 1; dy/dx = 1/cos(y)"),
    ("-G", "x + sin(y) = 1; 1 + cos(y) y' = 0"),
    ("-GGG", "e^y = x; e^y dy/dx = 1; dy/dx = 1/e^y; dy/dx = 1/x"),
    ("-G", "e^(x y) = x; e^(xy)(y + x y') = 1"),
    ("-GG", "ln(y) = x; y'/y = 1; y' = y"),
    ("-G", "sqrt(x) + sqrt(y) = 1; 1/(2sqrt(x)) + 1/(2 sqrt(y)) dy/dx = 0"),
    ("-GG", "x = y^2; 1 = 2y dy/dx; dy/dx = 1/(2y)"),
    ("-GG", "x = y^2; 1 = 2y y'; y' = 1/(2y)"),
    // Differentials.
    ("-G--G", "y = x^2; dy = 2x dx; x = 3; dx = 0.1; dy = 0.6"),
    ("-G--R", "y = x^2; dy = 2x dx; x = 3; dx = 0.1; dy = 0.5"),
    // Cone.
    ("--GG--GG", "V = 1/3 pi r^2 h; r = h/2; V = pi h^3/12; dV/dt = pi h^2/4 dh/dt; dV/dt = 2; h = 3; 2 = 9pi/4 dh/dt; dh/dt = 8/(9pi)"),
    ("--R-", "V = 1/3 pi r^2 h; r = h/2; V = pi h^3/6; dV/dt = pi h^2/2 dh/dt"),
    ("--GR", "V = 1/3 pi r^2 h; r = h/2; V = pi h^3/12; dV/dt = pi h^2/2 dh/dt"),
    // Two exercises.
    ("-GG-GG", "x^2 + y^2 = 25; 2x + 2y y' = 0; y' = -x/y; x y = 4; y + x y' = 0; y' = -y/x"),
    ("-GG-GR", "x^2 + y^2 = 25; 2x + 2y y' = 0; y' = -x/y; x y = 4; y + x y' = 0; y' = y/x"),
    ("-GG-G", "x^2 + y^2 = 25; 2x + 2y y' = 0; y' = -x/y; y = x^3; dy/dx = 3x^2"),
    ("-G-GG", "y = x^3; dy/dx = 3x^2; x^2 + y^2 = 25; 2x + 2y y' = 0; y' = -x/y"),
    ("-GG---", "x^2 + y^2 = 25; 2x + 2y y' = 0; y' = -x/y; 2x + 3 = 7; 2x = 4; x = 2"),
    // Working.
    ("--GG-GG", "x^2 + y^2 = 25; x = 3; 9 + y^2 = 25; y^2 = 16; y = 4; 2x + 2y dy/dx = 0; dy/dx = -3/4"),
    ("-----", "x^2 + y^2 = 25; x = 3; 9 + y^2 = 25; y^2 = 15; y = 4"),
    ("--RG-", "x^2 + y^2 = 25; x = 3; y = 5; 2x + 2y dy/dx = 0; dy/dx = -3/5"),
    ("-G-GG--GGGG", "x^2 + y^2 = 100; 2x dx/dt + 2y dy/dt = 0; x = 6; 6^2 + y^2 = 100; y^2 = 64; y = 8; dx/dt = 2; 2(6)(2) + 2(8) dy/dt = 0; 24 + 16 dy/dt = 0; 16 dy/dt = -24; dy/dt = -3/2"),
    ("-G--", "x^2 + y^2 = 25; 2x + 2y dy/dx = 0; y^2 = 16; y = 4 or y = -4"),
    ("-G-GG", "x^2 + y^2 = 25; 2x + 2y dy/dx = 0; x = 3; y^2 = 16; y = 4 or y = -4"),
    // Decimals.
    ("-G---", "V = 4/3 pi r^3; dV/dt = 4 pi r^2 dr/dt; r = 5; dV/dt = 100; dr/dt = 0.32"),
    ("-G--R", "V = 4/3 pi r^3; dV/dt = 4 pi r^2 dr/dt; r = 5; dV/dt = 100; dr/dt = 0.5"),
    ("-G-GR", "V = 4/3 pi r^3; dV/dt = 4 pi r^2 dr/dt; r = 3; V = 36 pi; V = 30 pi"),
    // Optimisation.
    ("-G-", "A = x(20 - x); dA/dx = 20 - 2x; x = 10"),
    ("-GGGG", "A = x(20 - x); dA/dx = 20 - 2x; 20 - 2x = 0; x = 10; A = 100"),
    ("--G-GGGG", "P = 2x + 2y; 2x + 2y = 40; y = 20 - x; A = xy; A = x(20 - x); dA/dx = 20 - 2x; 20 - 2x = 0; x = 10"),
    // Logs.
    ("-GGG", "y = x^x; ln(y) = x ln(x); y'/y = ln(x) + 1; y' = x^x(ln(x) + 1)"),
    ("-GGG", "y = x^x; ln(y) = x ln(x); y'/y = ln(x) + 1; y' = y(ln(x)+1)"),
    ("-GR", "y = x^x; ln(y) = x ln(x); y'/y = ln(x) + x"),
    // Premises and unrelated.
    ("-GG", "2x + 6 = 14; 2x = 8; x = 4"),
    ("--GG", "y = 2x + 1; y = 7; 2x + 1 = 7; x = 3"),
    ("--", "x = 3; y = 4"),
    ("--", "x^2 = 4; dy/dx = 3"),
    ("-G", "tan(θ) = y/50; sec^2(θ) dθ/dt = (1/50) dy/dt"),
    ("-GGG", "x^2 - xy + y^2 = 3; 2x - y - x y' + 2y y' = 0; y'(2y - x) = y - 2x; y' = (y - 2x)/(2y - x)"),
    ("-GGR", "x^2 - xy + y^2 = 3; 2x - y - x y' + 2y y' = 0; y'(2y - x) = y - 2x; y' = (y + 2x)/(2y - x)"),
    ("-GY", "x^3 + y^3 = 6xy; 3x^2 + 3y^2 y' = 6y + 6x y'; y' = (2y - x^2)/(y^2 - 2x)"),
    // Tangents.
    ("-G-GGGGGG", "x^2 - xy + y^2 = 3; dy/dx = (y - 2x)/(2y - x); dy/dx = 0; y - 2x = 0; y = 2x; x^2 - x(2x) + (2x)^2 = 3; 3x^2 = 3; x^2 = 1; x = 1 or x = -1"),
    ("-G-G-", "x^2 - xy + y^2 = 3; dy/dx = (y - 2x)/(2y - x); y - 2x = 0; y = 2x; 3x^2 = 4"),
    ("-G-GGG", "x^2 + y^2 = 25; dy/dx = -x/y; dy/dx = 1; -x/y = 1; y = -x; 2x^2 = 25"),
    ("-G-G", "A = πr²; dA/dr = 2πr; r = 3; dA/dr = 6π"),
    ("-G-R", "A = πr²; dA/dr = 2πr; r = 3; dA/dr = 5π"),
    ("-G-", "S = 2πr² + 2000/r; dS/dr = 4πr - 2000/r²; 4πr - 2000/r² = 0"),
    ("-R", "S = 2πr² + 2000/r; dS/dr = 4πr + 2000/r²"),
    // Two relations first.
    ("--GGG", "x^2 + y^2 = 25; x y = 4; 2x + 2y y' = 0; y + x y' = 0; y' = -y/x"),
    ("--GGGR", "x^2 + y^2 = 25; x y = 4; 2x + 2y y' = 0; y' = -x/y; y + x y' = 0; y' = y/x"),
    ("-G-G-", "2x = 4; x = 2; y = x^2; dy/dx = 2x; dy/dx = 4"),
    ("-G--GG", "tan(θ) = h/50; sec^2(θ) dθ/dt = (1/50) dh/dt; dh/dt = 5; θ = π/4; 2 dθ/dt = 1/10; dθ/dt = 1/20"),
    ("-R", "tan(θ) = h/50; sec^2(θ) dθ/dt = 50 dh/dt"),
    ("-G---", "V = 4/3 pi r^3; dV/dt = 4 pi r^2 dr/dt; r = 5; dr/dt = 2; dV/dt = 628.3"),
    ("-G---", "V = 4/3 pi r^3; dV/dt = 4 pi r^2 dr/dt; r = 5; dr/dt = 2; dV/dt = 4(3.14)(25)(2)"),
    ("--GG-GGGGGGG", "P = 2x + 2y; P = 40; 40 = 2x + 2y; y = 20 - x; A = xy; A = x(20 - x); A = 20x - x^2; dA/dx = 20 - 2x; 20 - 2x = 0; x = 10; y = 10; A = 100"),
    ("-----", "P = 2x + 2y; P = 40; y = 20 + x; A = xy; A = x(20 - x)"),
    ("--RG", "A = xy; y = 20 - x; A = x(20 + x); dA/dx = 20 + 2x"),
    // Question numbers unstated.
    ("-G-Y", "V = (4/3)πr³; dV/dt = 4πr² dr/dt; 100 = 4πr² dr/dt; dr/dt = 25/(πr²)"),
    ("-G-G", "V = (4/3)πr³; dV/dt = 4πr² dr/dt; 100 = 4π(25) dr/dt; dr/dt = 1/π"),
    ("-G-R", "V = (4/3)πr³; dV/dt = 4πr² dr/dt; 100 = 4π(25) dr/dt; dr/dt = 2/π"),
    ("--G", "x^2 + y^2 = 25; 6 + 8 dy/dx = 0; dy/dx = -3/4"),
    ("-R", "x^2 + y^2 = 25; 2x + 2y = 0"),
    ("-R", "x^2 + y^2 = 25; 2x + 2 y' = 0"),
    ("-R", "x^2 + y^2 = 25; dy/dx = -x"),
    ("-GG", "2t = 6; t = 3; 4t = 12"),
    ("-G-GG", "s = 5t^2 + 3; ds/dt = 10t; 10t = 20; t = 2; s = 23"),
    ("----", "h = 40t - 5t^2; v = 40 - 10t; 40 - 10t = 0; t = 4"),
    ("-GGGG", "h = 40t - 5t^2; dh/dt = 40 - 10t; 40 - 10t = 0; t = 4; h = 80"),
    ("-GGGG", "h(t) = 40t - 5t^2; h'(t) = 40 - 10t; 40 - 10t = 0; t = 4; h(4) = 80"),
    ("-GGR", "h(t) = 40t - 5t^2; h'(t) = 40 - 10t; 40 - 10t = 0; t = 5"),
    ("-GY", "sqrt(x) + sqrt(y) = 1; 1/(2sqrt(x)) + 1/(2 sqrt(y)) dy/dx = 0; dy/dx = -sqrt(y)/sqrt(x)"),
    ("-GR", "sqrt(x) + sqrt(y) = 1; 1/(2sqrt(x)) + 1/(2 sqrt(y)) dy/dx = 0; dy/dx = -sqrt(x)/sqrt(y)"),
    ("-G", "y^2 = 16; y = 4 or y = -4"),
    ("-G", "x^2 = 16; x = 4 or x = -4"),
    ("-G", "x^2 = 16; x = ±4"),
    ("-G", "t^2 = 16; t = ±4"),
    ("-G", "t^2 = 16; t = 4, -4"),
    ("-G", "x^2 = 16; x = 4, -4"),
    ("-G", "x^2 = 16; x = 4, x = -4"),
    ("-GG", "t^2 - 5t + 6 = 0; (t-2)(t-3) = 0; t = 2 or t = 3"),
    ("-R", "t^2 - 5t + 6 = 0; t = 2 or t = 4"),
    ("-G", "2t = 6; t = 3"),
    ("-R", "2t = 6; t = 4"),
    ("--", "r^3 = 500/π; r = (500/π)^(1/3)"),
    ("-GGR", "3x + 2 = 11; 3x = 9; x = 3; x^2 = 9"),
    ("---", "h = 40t - 5t^2; 40 - 10t = 0; t = 4"),
    ("--G", "y = 3x + 2; 2x = 6; x = 3"),
];

#[test]
fn every_line_of_a_page_earns_its_mark() {
    let mut off = Vec::new();
    for (marks, page) in PAGES {
        let lines: Vec<&str> = page.split("; ").collect();
        let got: String = check(&lines).lines.iter().map(mark).collect();
        if got != *marks {
            off.push(format!("{page}
  wanted {marks}
  got    {got}"));
        }
    }
    assert!(off.is_empty(), "{}", off.join("
"));
}
