# High-school coverage audit (CHK-43)

**Roadmap:** [#2](https://github.com/tverma101/SmartNotes/issues/2) ·
**Audit issue:** [#203](https://github.com/tverma101/SmartNotes/issues/203)

This page records what the exact checker answers today for ordinary
high-school steps. Every verdict below comes from a test, not from reading
the code by hand: `core/tests/calc/high_school.rs` runs the real
typed-box entry point (`words::checks`) over each step and asserts the
verdict class recorded here. The sync test there fails if this page and the
table drift apart, so update both together.

How to read a row:

- `green` means the checker proved the step right, `red` means it proved it
  wrong, `yellow` means it proved the two sides equal wherever both are
  defined but their written domains differ, and `grey` means it could not
  prove either (premise, unsupported, unmarked, or a partial solution set:
  true solutions only, with the rest missing). Grey is the default
  everywhere in this app.
- A row with `→` is a two-line derivation: the left side is the premise
  line in the box and the right side is the judged line.
- A row with no arrow is a single claim. Self-contained claims (limits,
  derivatives, trig values, unit conversions, sums) are judged on their own
  line. A plain equation claim is judged as a step from itself written as
  the premise, because a lone equation in a typed box is context, not a
  step. Givens (`given f(x) = ...`), probability models and `data` lists
  ride in the same box, as they do for a student.
- Wrong steps are planted wrong on purpose: a sign slip, an off-by-one, a flipped inequality. A correct step coming out
  red, or a wrong step coming out green, would be a bug. None was found
  among the wrong steps. A correct-but-partial solution set is grey
  (incomplete), not red; see [Notable findings](#notable-findings).

## Notable findings

- **No false greens.** Every planted wrong step above is red or grey today,
  never green.
- **Correct-but-partial solutions are grey.** A step that is one true root
  of a quadratic, the positive root in a Pythagoras step, or one solution
  of a bounded trig equation writes nothing false, so it is grey
  (incomplete, with a tip that solutions are missing), never red. Only the
  complete set is green, and a set containing any false solution stays red
  with that exact false solution as the counterexample. This is the owner
  decision in [#210](https://github.com/tverma101/SmartNotes/issues/210),
  now implemented across the equation, quadratic and bounded-trigonometric
  lanes; the three partial rows below flipped from red to grey.
- **One typed-box bug fixed in the audit PR.** A lone unit claim such as
  `100 cm = 1 m` was proven by the derivation checker but never shown in a
  typed box on its own line. `words::checks` now routes lone unit claims
  like every other self-contained claim, with a regression test.

## Arithmetic and fractions

**Summary:** covered. **Next step:** none.

| Step | Verdict today |
| --- | --- |
| 2/3 + 1/6 = 5/6 | green |
| 2/3 + 1/6 = 5/6 → 2/3 + 1/6 = 3/9 | red |
| 12/18 = 2/3 | green |
| 12/18 = 2/3 → 12/18 = 1/3 | red |
| 0.25 + 0.5 = 0.75 | green |
| 50% = 1/2 | green |
| 50% = 1/2 → 50% = 1/5 | red |

## Linear equations

**Summary:** covered. **Next step:** none.

| Step | Verdict today |
| --- | --- |
| 2x + 6 = 14 → 2x = 8 | green |
| 2x + 6 = 14 → 2x = 20 | red |
| 2x + 6 = 14 → x = 4 | green |
| 2x + 6 = 14 → x = 5 | red |
| 2n + 3 = 11 → n = 4 | green |
| 2n + 3 = 11 → n = 5 | red |

## Quadratic equations

**Summary:** covered. A single true root alone is grey (incomplete), not
red. **Next step:** none.

| Step | Verdict today |
| --- | --- |
| x^2 - 5x + 6 = 0 → (x-2)(x-3) = 0 | green |
| x^2 - 5x + 6 = 0 → (x+2)(x+3) = 0 | red |
| (x+2)(x+3) → x^2 + 5x + 6 | green |
| (x+2)(x+3) → x^2 + 5x - 6 | red |
| x^2 - 5x + 6 = 0 → x = 2 or x = 3 | green |
| x^2 - 5x + 6 = 0 → x = 2 | grey |
| x^2 - 2 = 0 → x = sqrt(2) or x = -sqrt(2) | green |

## Systems of equations

**Summary:** covered for small linear systems. The supported typed shapes
are one line joining the equations with `and`, and the same equations on
consecutive lines with the solution judged against the system as a whole.
**Next step:** none.

| Step | Verdict today |
| --- | --- |
| x + y = 5 and x - y = 1 → 2x = 6 and x - y = 1 | green |
| x + y = 5 and x - y = 1 → x = 3 and y = 2 | green |
| x + y = 5 and x - y = 1 → x = 4 and y = 2 | red |
| x + y = 5, then x - y = 1, then x = 3 (three separate lines) | green |
| x + y = 5, then x - y = 1, then x = 3 and y = 2 (three separate lines) | green |
| x + y = 5, then x - y = 1, then x = 3, then y = 2 (four separate lines) | green |
| x + y = 5, then x - y = 1, then 2x = 6 (elimination step) | green |
| x + y = 5, then x - y = 1, then x = 4 (three separate lines) | red |
| x + y = 5, then x - y = 1, then 2x = 7 (elimination step) | red |

## Inequalities

**Summary:** covered, including the sign flip when multiplying by a
negative and compound inequalities. **Next step:** none.

| Step | Verdict today |
| --- | --- |
| 2x < 8 → x < 4 | green |
| -2x > 6 → x < -3 | green |
| -2x > 6 → x > -3 | red |
| 1 < x + 2 < 4 → -1 < x < 2 | green |
| 1 < x + 2 < 4 → -1 < x < 6 | red |
| \|x\| < 3 → -3 < x < 3 | green |

## Proportions and percent

**Summary:** covered for one unknown in a colon proportion, in any slot,
and for exact `a% of b`, percent-change, and increase/decrease claims. Two
names or an unknown on both sides stay grey. **Next step:** none; a bare
`a% of b` has nothing to judge.

| Step | Verdict today |
| --- | --- |
| 2:3 = x:6, then x = 4 | green |
| 2:3 = x:6, then x = 5 | red |
| 3:x = 4:8, then x = 6 | green |
| x:3 = 4:6, then x = 2 | green |
| 2:3 = x/6, then x = 4 | green |
| x/6 = 2:3, then x = 4 | green |
| 2/3 = 4:x, then x = 6 | green |
| a:3 = 4:6, then a = 2 | green |
| theta:3 = 4:6, then theta = 2 | green |
| 2:x = x:8, then x = 4 | grey |
| a:3 = b:6, then a = 2 | grey |
| y:3 = 4:6, then y = 2 | grey |
| 25% of 80 = 20 | green |
| 25% of 80 = 25 | red |
| percent change from 80 to 100 = 25% | green |
| percent change from 100 to 80 = -20% | green |
| percent change from 80 to 100 = 20% | red |
| increase 80 by 25% = 100 | green |
| increase 80 by 25% = 110 | red |
| decrease 80 by 25% = 60 | green |

## Polynomials and rational expressions

**Summary:** covered. An identity rewrite that drops a written exclusion
is yellow, not green: `(x^2-1)/(x-1)` rewritten as `x+1` is true except
at `x = 1`. **Next step:** none.

| Step | Verdict today |
| --- | --- |
| (x+1)^2 → x^2 + 2x + 1 | green |
| (x+1)^2 → x^2 + 1 | red |
| x^2 - 9 → (x-3)(x+3) | green |
| (x^2-1)/(x-1) → x+1 | yellow |
| (x^2-1)/(x-1) = x+1 | green |
| (x^2-1)/(x-1) = x+1 → (x^2-1)/(x-1) = x+2 | red |

## Radicals and surds

**Summary:** partly covered. Correct simplifications and surd arithmetic
are green, the common wrong surd sum is red, and a wrong radical
simplification (`sqrt(50) = 2sqrt(5)`) is red with both exact values.
`sqrt(x^2) = x` stays grey by name because it needs the `x >= 0` side
condition, which no lane here can state.

| Step | Verdict today |
| --- | --- |
| sqrt(50) = 5sqrt(2) | green |
| sqrt(50) = 5sqrt(2) → sqrt(50) = 2sqrt(5) | red |
| 2sqrt(3) + 3sqrt(3) = 5sqrt(3) | green |
| 2sqrt(3) + 3sqrt(3) = 5sqrt(3) → 2sqrt(3) + 3sqrt(3) = 5sqrt(9) | red |
| sqrt(2)*sqrt(8) = 4 | green |
| sqrt(x) = 3 → x = 9 | green |
| sqrt(x^2) = x | grey |

## Exponents and logarithms

**Summary:** partly covered. Exponent equations and log-base equations are
green/red as expected, and fractional-power values and constant-logarithm
claims are now judged on their exact values: `8^(1/3) = 2` and
`ln(2) + ln(3) = ln(6)` are green, with their wrong twins red.

| Step | Verdict today |
| --- | --- |
| 2^3 * 2^4 = 2^7 | green |
| 2^3 * 2^4 = 2^7 → 2^3 * 2^4 = 2^12 | red |
| 10^(-2) = 1/100 | green |
| 8^(1/3) = 2 | green |
| 8^(1/3) = 3 | red |
| 2^x = 16 → x = 4 | green |
| 2^x = 16 → x = 8 | red |
| log_2(x) = 3 → x = 8 | green |
| log_10(x) = 2 → x = 100 | green |
| log_10(100) = 2 | green |
| log_10(100) = 3 | red |
| ln(2) + ln(3) = ln(6) | green |
| ln(2) + ln(3) = ln(5) | red |

## Functions, composition and inverses

**Summary:** covered. Point values, composition, numeric inverse values
through a written branch, symbolic arithmetic of given functions on their
written domains, and inverse-function claims proved by a one-to-one branch
plus both composition identities are covered, with any one-letter definition
parameter read as written (`given f(n) = ...` included). Inverse claims the
slice cannot prove (a quadratic with no branch, a rational body, a radical
claimed side) stay grey. **Next step:** none.

| Step | Verdict today |
| --- | --- |
| given f(x) = x^2 + 1, then f(2) = 5 | green |
| given f(x) = x^2 + 1, then f(2) = 6 | red |
| given f(x) = x + 1 and g(x) = x^2, then f(g(x)) = x^2 + 1 | green |
| given f(x) = x + 1 and g(x) = x^2, then f(g(x)) = 2x^2 | red |
| given f(x) = 2x + 1 with x >= 0, then f^-1(9) = 4 | green |
| given f(x) = 2x + 1 with x >= 0, then f^-1(9) = 5 | red |
| given f(n) = n^2, then f(3) = 9 | green |
| given f(n) = n^2, then f(3) = 8 | red |
| given f(x) = x^2 and g(x) = 2x, then f(x) + g(x) = x^2 + 2x | green |
| given f(x) = x^2 and g(x) = 2x, then f(x) + g(x) = x^2 + 3x | red |
| given f(x) = x^2 and g(x) = 2x, then f(x) - g(x) = x^2 - 2x | green |
| given f(x) = x^2 and g(x) = 2x, then f(x) - g(x) = x^2 + 2x | red |
| given f(x) = x^2 and g(x) = 2x, then f(x)*g(x) = 2x^3 | green |
| given f(x) = x^2 and g(x) = 2x, then f(x)*g(x) = 2x^2 | red |
| given f(x) = x^2 - 1 and g(x) = x - 1, then f(x)/g(x) = (x^2-1)/(x-1) | green |
| given f(x) = x^2 - 1 and g(x) = x - 1, then f(x)/g(x) = x + 1 | yellow |
| given f(x) = 2x + 1 with x >= 0, then f^-1(x) = (x-1)/2 | green |
| given f(x) = 2x + 1 with x >= 0, then f^-1(x) = (x+1)/2 | red |
| given f(x) = x^2, then f^-1(x) = x | grey |

## Sequences and series

**Summary:** covered. Finite sums over any admissible index letter,
symbolic closed forms, geometric series sums, sequence limits and nth-term
claims in student notation (`a_n = ...`) against a listed start, a stated
first term with common difference or ratio, or a given general term are
covered. A list fitting neither an arithmetic nor a geometric pattern states
no general term and stays grey. **Next step:** none.

| Step | Verdict today |
| --- | --- |
| sum_{n=1}^100 n = 5050 | green |
| sum_{n=1}^100 n = 5000 | red |
| sum_{k=1}^n k = n(n+1)/2 | green |
| sum_{k=1}^n k = n(n-1)/2 | red |
| sum_{n=0}^inf (1/2)^n = 2 | green |
| sum_{n=0}^inf (1/2)^n = 3 | red |
| sequence 1/n converges to 0 | green |
| sum_{k=1}^10 k = 55 | green |
| sum_{k=1}^10 k = 54 | red |
| sum_{k=0}^inf (1/2)^k = 2 | green |
| sum_{k=0}^inf (1/2)^k = 3 | red |
| sum_{e=1}^10 e = 55 | grey |
| 2, 5, 8, 11, then a_n = 3n - 1 | green |
| 2, 5, 8, 11, then a_n = 3n | red |
| 3, 6, 12, 24, then a_n = 3*2^(n-1) | green |
| 3, 6, 12, 24, then a_n = 3*2^n | red |
| a_1 = 2 and d = 3, then a_n = 3n - 1 | green |
| a_1 = 2 and d = 3, then a_n = 3n | red |
| a_1 = 3 and r = 2, then a_n = 3*2^(n-1) | green |
| a_1 = 3 and r = 2, then a_n = 3*2^n | red |
| given a(n) = 3n - 1, then a_n = 3n - 1 | green |
| given a(n) = 3n - 1, then a_n = 3n | red |
| 2, 5, 8, 11, then a_2 = 5 | green |
| 2, 5, 8, 11, then a_2 = 6 | red |
| 1, 2, 4, 7, then a_n = n^2 - n + 1 | grey |

## Trigonometry

**Summary:** partly covered. Special-angle values (radians and degrees),
exact one-angle givens (one value for a named angle proves the magnitudes of
the other five functions; a wrong magnitude is red and a quadrant-decided
negative sign is grey), bounded equations with complete solution sets, and
two-angle sum and difference identities written as one line
([#148](https://github.com/tverma101/SmartNotes/issues/148)) are covered.
A bounded equation may name its angle with any one free letter or `theta`.
Writing only an expansion under a bare `sin(x+y)` is not an identity claim
and stays grey. One true angle alone is grey (incomplete), not red; see
[Notable findings](#notable-findings). Domain-only rewrites such as
`tan(x)cos(x) = sin(x)` and the tangent-atom sum formula are yellow
([#224](https://github.com/tverma101/SmartNotes/issues/224)): true wherever
both sides are defined, with the exact point where one side is undefined
named in the tip; a false twin stays red.

| Step | Verdict today |
| --- | --- |
| sin(pi/6) = 1/2 | green |
| sin(pi/6) = 1/3 | red |
| sin(30°) = 1/2 | green |
| sin(30°) = 1/3 | red |
| tan(x)cos(x) = sin(x) | yellow |
| tan(x)cos(x) = cos(x) | red |
| sin(x)^2 + cos(x)^2 = 1 | green |
| sin(x + y) = sin(x)cos(y) + cos(x)sin(y) | green |
| sin(x - y) = sin(x)cos(y) + cos(x)sin(y) | red |
| cos(x + y) = cos(x)cos(y) - sin(x)sin(y) | green |
| tan(x + y) = (tan(x) + tan(y))/(1 - tan(x)tan(y)) | yellow |
| sin(x+y) → sin(x)cos(y) + cos(x)sin(y) | grey |
| sin(x+y) → sin(x)cos(y) - cos(x)sin(y) | grey |
| sin(x) = 1/2 for 0 <= x <= 2pi → x = pi/6 or x = 5pi/6 | green |
| sin(x) = 1/2 for 0 <= x <= 2pi → x = pi/6 | grey |
| sin(x) = 1/2 for 0 <= x <= 2pi → x = pi/6 or x = pi/2 | red |
| sin(theta) = 1/2 for 0 <= theta <= 2pi → theta = pi/6 or theta = 5pi/6 | green |
| sin(theta) = 1/2 for 0 <= theta <= 2pi → theta = pi/6 | grey |
| sin(theta) = 1/2 for 0 <= theta <= 2pi → theta = pi/6 or theta = 7pi/6 | red |
| sin(a)=3/5 → cos(a)=4/5 | grey |
| sin(a)=3/5 → cos(a)=3/5 | red |
| sin(a)=3/5 → tan(a)=3/4 | grey |
| sin(a)=3/5 → cos(a)=-4/5 | grey |
| sin(a)=3/5 → csc(a)=5/3 | green |
| sin A = 3/5 → cos(a)=4/5 | grey |
| sin θ = 3/5 → cos(theta)=4/5 | grey |
| sin(a)=1/2 → cos(a)=sqrt(3)/2 | grey |
| sin(a)=1/2 → cos(a)=sqrt(3)/3 | red |
| sin(a)=1/2 → cos(a)=0.866 | grey |

## Coordinate geometry

**Summary:** covered for two-dimensional distance, midpoint, slope and
circle claims, with concrete or named coordinates. Non-circle conics and
polar coordinates have their own sections below. **Next step:** none.

| Step | Verdict today |
| --- | --- |
| sqrt((4-1)^2 + (6-2)^2) = 5 | green |
| sqrt((4-1)^2 + (6-2)^2) = 6 | red |
| sqrt((x2-x1)^2 + (y2-y1)^2) | green |
| sqrt((x2-x1)^2 + (y2-y1)^2) → sqrt((x2-x1)^2 + (y2-y1)) | red |
| distance((1, 2), (4, 6)) = 5 | green |
| distance((1, 2), (4, 6)) = 6 | red |
| ((1+5)/2, (2+6)/2) = (3, 4) | green |
| ((1+5)/2, (2+6)/2) = (3, 5) | red |
| (6-2)/(4-1) = 4/3 | green |
| slope((1, 2), (4, 6)) = 4/3 | green |
| slope((1, 2), (4, 6)) = 3/4 | red |
| (y2-y1)/(x2-x1) | green |
| (y2-y1)/(x2-x1) → (x2-x1)/(y2-y1) | red |
| y - 2 = 3(x - 1) → y = 3x - 1 | green |
| y - 2 = 3(x - 1) → y = 3x + 1 | red |
| (x-1)^2 + (y-2)^2 = 9 | green |
| (x-1)^2 + (y-2)^2 = 9 → x^2 + y^2 - 2x - 4y - 4 = 0 | green |
| (x-1)^2 + (y-2)^2 = 9 → (x-1)^2 + (y-2)^2 = 16 | red |
| (x-1)^2 + (y-2)^2 = 9 → (x-2)^2 + (y-2)^2 = 9 | red |
| distance((1, 2, 3), (4, 6, 3)) = 5 | green |
| distance((1, 2, 3), (4, 6, 3)) = 6 | red |
| distance((0, 0, 0), (1, 1, 1)) = sqrt(3) | green |
| (x-1)^2 + (y-2)^2 = 9 → x^2 - y^2 = 1 | grey |
| r = 2 + sin(theta) | grey |

## Right triangles and Pythagoras

**Summary:** partly covered. Any one free letter that is not reserved,
and `theta`, may name the unknown, so ordinary algebra in `a` is judged
exactly as in `x`. A box with a given, unit, series, sequence, statistics,
probability, discrete, matrix, vector, coordinate or written-differential
claim keeps its written names. Either root alone is still grey
(incomplete), not red; see [Notable findings](#notable-findings).
**Next step:** none.

| Step | Verdict today |
| --- | --- |
| 3^2 + 4^2 = 5^2 | green |
| x^2 + 3^2 = 5^2 → x = 4 or x = -4 | green |
| a^2 + 3^2 = 5^2 → a = 4 or a = -4 | green |
| a^2 + 3^2 = 5^2 → a = 5 or a = -4 | red |
| x^2 + 3^2 = 5^2 → x = 4 | grey |
| x^2 + 3^2 = 5^2 → x = 6 or x = -6 | red |
| a^2 + 3^2 = 5^2 → a = 4 | grey |
| a^2 + 3^2 = 5^2 → a = -4 | grey |

## Area, perimeter and volume

**Summary:** partly covered. Unit arithmetic is covered (including a lone
unit claim, fixed in the audit PR). Claims whose value is a polynomial in
`pi` with exact rational coefficients are green or red by their
coefficients, with `pi` never replaced by a decimal. A named formula is
checked when the names it uses have exact values from earlier lines; a
formula on its own is a definition and stays grey.

| Step | Verdict today |
| --- | --- |
| 3 m * 4 m = 12 m^2 | green |
| 3 m * 4 m = 13 m^2 | red |
| pi*3^2 = 9pi | green |
| pi*3^2 = 8pi | red |
| pi*2^2*5 = 20pi | green |
| pi*2^2*5 = 21pi | red |
| A = pi*r^2 | grey |
| A = pi*r^2 → r = 3 → A = 9pi | green |
| A = pi*r^2 → r = 3 → A = 18pi | red |
| C = 2*pi*r → r = 3 → C = 6pi | green |
| V = l*w*h → l = 2 → w = 3 → h = 4 → V = 24 | green |
| V = l*w*h → l = 2 → V = 24 | grey |
| r = 3 m → m = 2 → A = pi*r^2 → A = 36pi | grey |
| A = 2x+1 → A = pi*r^2 → r = 3 → A = 9pi | grey |
| A = sqrt(2) → A = pi*r^2 → r = 3 → A = 9pi | grey |
| m = 2 → 2 m = 10 | grey |
| 2*3 + 2*4 = 14 | green |

## Customary units and temperature

**Summary:** covered exactly. US-customary length, mass and liquid volume
convert with exact rational factors, and °C, °F and K convert as affine
temperatures. A wrong value is red; a mass-to-volume conversion stays grey
because the claim states no density. **Next step:** none.

| Step | Verdict today |
| --- | --- |
| 5 ft = 60 in | green |
| 1 lb = 16 oz | green |
| 1 gal = 128 fl oz | green |
| 1 fl oz = 29.5735295625 mL | green |
| 100 °C = 212 °F | green |
| 32 °F = 0 °C | green |
| 5 ft = 2 m | red |
| 1 kg = 1 L | grey |

## Complex numbers

**Summary:** covered for exact arithmetic over the rationals, including
powers of `i`, conjugate products and exact division. Modulus is exact for
any rational parts (`|3+4i| = 5`, `|1+i| = sqrt(2)`), argument is exact for
a special angle (`arg(1+i) = pi/4`), and conjugate is exact for any rational
parts. A non-special argument, complex roots of equations and a bare
variable `i` stay grey by name. **Next step:** none.

| Step | Verdict today |
| --- | --- |
| (1+2i) + (3+4i) = 4+6i | green |
| (1+2i) + (3+4i) = 4+6i → (1+2i) + (3+4i) = 4+5i | red |
| (3+4i) - (1+2i) = 2+2i | green |
| (3+4i) - (1+2i) = 2+2i → (3+4i) - (1+2i) = 2+3i | red |
| (1+i)(1-i) = 2 | green |
| i^2 = -1 | green |
| i^3 = -i | green |
| i^3 = -i → i^3 = i | red |
| (1+2i)(1-2i) = 5 | green |
| (1+i)/(1-i) = i | green |
| (1+i)/(1-i) = i → (1+i)/(1-i) = -i | red |
| \|1+i\| = sqrt(2) | green |
| \|1+i\| = 2 | red |
| \|3+4i\| = 5 | green |
| \|3+4i\| = 6 | red |
| arg(1+i) = pi/4 | green |
| arg(1+i) = pi/3 | red |
| conj(3+4i) = 3-4i | green |
| conj(3+4i) = 3+4i | red |
| i + 1 = 3 | grey |

## Vectors and matrices

**Summary:** covered for bracket vectors (add, dot, scalar multiple) and
for matrices written as nested brackets (add, subtract, scalar multiple,
product including non-square products, determinant, inverse, transpose),
with exact rational entries. A size mismatch, a non-square determinant or
inverse, a singular inverse and augmented systems stay grey.
**Next step:** none.

| Step | Verdict today |
| --- | --- |
| [1, 2] + [3, 4] = [4, 6] | green |
| [1, 2] + [3, 4] = [4, 6] → [1, 2] + [3, 4] = [5, 6] | red |
| [1, 2] . [3, 4] = 11 | green |
| 2*[1, 2] = [2, 4] | green |
| [[1,2],[3,4]] + [[1,1],[1,1]] = [[2,3],[4,5]] | green |
| [[1,2],[3,4]] + [[1,1],[1,1]] = [[2,3],[4,5]] → [[1,2],[3,4]] + [[1,1],[1,1]] = [[3,3],[4,5]] | red |
| [[1,2],[3,4]] - [[1,1],[1,1]] = [[0,1],[2,3]] | green |
| [[1,2],[3,4]] - [[1,1],[1,1]] = [[0,1],[2,3]] → [[1,2],[3,4]] - [[1,1],[1,1]] = [[0,1],[2,4]] | red |
| 2*[[1,2],[3,4]] = [[2,4],[6,8]] | green |
| 2*[[1,2],[3,4]] = [[2,4],[6,8]] → 2*[[1,2],[3,4]] = [[2,4],[6,9]] | red |
| [[1,2],[3,4]] * [[5,6],[7,8]] = [[19,22],[43,50]] | green |
| [[1,2],[3,4]] * [[5,6],[7,8]] = [[19,22],[43,50]] → [[1,2],[3,4]] * [[5,6],[7,8]] = [[19,22],[43,51]] | red |
| det([[1,2],[3,4]]) = -2 | green |
| det([[1,2],[3,4]]) = -2 → det([[1,2],[3,4]]) = 2 | red |
| [[1,2],[3,4]]^-1 = [[-2,1],[3/2,-1/2]] | green |
| [[1,2],[3,4]]^-1 = [[-2,1],[3/2,-1/2]] → [[1,2],[3,4]]^-1 = [[-2,1],[3/2,1/2]] | red |
| [[1,2],[3,4]]^T = [[1,3],[2,4]] | green |
| [[1,2],[3,4]]^T = [[1,3],[2,4]] → [[1,2],[3,4]]^T = [[1,3],[2,5]] | red |
| [[1,2],[2,4]]^-1 = [[0,0],[0,0]] | grey |
| [[1,2],[3,4]] + [[1,1]] = [[2,3],[4,5]] | grey |

## Probability and statistics

**Summary:** covered for explicitly stated Bernoulli and binomial models
and for descriptive statistics over a written list. A bare `variance`
claim stays grey on purpose because it does not say whether the divisor
is `n` or `n - 1`; write `population variance` or `sample variance`.
**Next step:** none.

| Step | Verdict today |
| --- | --- |
| X ~ Binomial(10, 1/2), then E[X] = 5 | green |
| X ~ Binomial(10, 1/2), then E[X] = 6 | red |
| X ~ Binomial(10, 1/2), then P(X = 0) = 1/1024 | green |
| X ~ Binomial(10, 1/2), then P(X <= 0) = 1/1024 | green |
| X ~ Bernoulli(1/4), then E[X] = 1/4 | green |
| mean of [1, 2, 3] = 2 | green |
| mean of [1, 2, 3] = 3 | red |
| data = [2, 3, 3, 7, 10], then median = 3 | green |
| data = [1, 2, 3], then population variance = 2/3 | green |
| data = [1, 2, 3], then population variance = 1 | red |
| data = [1, 2, 3], then variance = 2/3 | grey |

## Conic sections

**Summary:** ellipse, hyperbola and parabola equation-to-equation steps
are judged exactly (standard, general, scaled and completed-square
forms), with centre, vertex, foci, axis lengths, eccentricity,
directrix and asymptote claims read from the conic above. An `xy` term
stays grey. **Next step:** none.

| Step | Verdict today |
| --- | --- |
| x^2/9 + y^2/4 = 1 → 4x^2 + 9y^2 = 36 | green |
| x^2/9 + y^2/4 = 1 → 4x^2 + 9y^2 = 13 | red |
| y = x^2 - 4x + 7 → y = (x-2)^2 + 3 | green |
| x^2/9 + y^2/4 = 1 → centre: (0, 0) | green |
| x^2/9 + y^2/4 = 1 → centre: (1, 0) | red |
| x^2/9 + y^2/4 = 1 → x^2/9 + xy = 1 | grey |

## Polar coordinates and parametric elimination

**Summary:** polar/rectangular point conversion at special angles,
polar/rectangular equation conversion for lines and circles, and
bounded parametric elimination are judged exactly. An elimination that
widens or narrows the curve stays grey unless the stated restriction
matches the image. **Next step:** none.

| Step | Verdict today |
| --- | --- |
| (r, theta) = (2, pi/3) → (x, y) = (1, sqrt(3)) | green |
| (x, y) = (1, sqrt(3)) → (r, theta) = (-2, 4pi/3) | green |
| (r, theta) = (2, pi/3) → (x, y) = (1, 3) | red |
| r = 2cos(theta) → x^2 + y^2 = 2x | green |
| r = 2cos(theta) → x^2 + y^2 = 2y | red |
| x = t + 1 and y = t^2 → y = (x-1)^2 | green |
| x = cos(t) and y = sin(t) → x^2 + y^2 = 1 | green |
| x = t^2 and y = t^4 → y = x^2 | grey |

## Triangles by the sine and cosine laws

**Summary:** side, angle, ratio and area claims are judged from numbers
stated with `given` in the same box, at special angles only. The
ambiguous SSA case is green only when both triangles agree; one valid
answer out of two stays grey. **Next step:** none.

| Step | Verdict today |
| --- | --- |
| given a = 5, b = 8, C = 60 deg, then c^2 = 49 | green |
| given a = 5, b = 8, C = 60 deg, then c = 7 | green |
| given a = 5, b = 8, C = 60 deg, then c = 8 | red |
| given a = 5, b = 8, C = 60 deg, then area = 10sqrt(3) | green |
| given a = 5, b = 5sqrt(3), A = 30 deg, then C = 90 deg | grey |

## Sign charts and rational functions

**Summary:** a `signs:` chart is judged against the box's stated
inequality (breakpoints, interval signs sampled exactly, endpoint
inclusion; a pole is never included, a missing interval stays grey),
and `domain:`, asymptote and `hole:` claims are judged against the
box's given rational function. **Next step:** none.

| Step | Verdict today |
| --- | --- |
| x^2 - x - 6 > 0, then signs: (-inf, -2) +, (-2, 3) -, (3, inf) + | green |
| x^2 - x - 6 > 0, then signs: (-inf, -2) +, (-2, 3) +, (3, inf) + | red |
| x^2 - x - 6 > 0, then signs: (-inf, -2) +, (3, inf) + | grey |
| given f(x) = (x^2 - 1)/(x - 1), then hole: (1, 2) | green |
| given f(x) = (x^2 - 1)/(x - 1), then vertical asymptote: x = 1 | red |

## Introductory calculus

**Summary:** covered for the written claim shapes the lanes document:
limits, first derivatives (polynomial, trigonometric chain rule, `ln`),
antiderivatives, definite integrals and tangent lines. **Next step:**
none.

| Step | Verdict today |
| --- | --- |
| lim_{x->2} (x+1) = 3 | green |
| lim_{x->2} (x+1) = 4 | red |
| lim_{x->0} sin(x)/x = 1 | green |
| d/dx (x^2+1) = 2x | green |
| d/dx (x^2) = 3x | red |
| d/dx (sin(2x)) = 2cos(2x) | green |
| d/dx (sin(2x)) = cos(2x) | red |
| d/dx (ln(x)) = 1/x | green |
| d/dx (ln(x)) = 1/x^2 | red |
| int x^2 dx = x^3/3 | green |
| int x^2 dx = x^3/2 | red |
| int_0^1 x dx = 1/2 | green |
| int_0^1 x dx = 1 | red |
| tangent of x^2 at x = 2 is y = 4x - 4 | green |
| tangent of x^2 at x = 2 is y = 2x - 4 | red |
