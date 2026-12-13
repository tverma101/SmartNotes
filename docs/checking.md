# Checking contract

This is the agreement between reading, checking, hints, and the screen. It says
what may be marked and who may decide. Algorithms and course coverage are
deliberately out of scope.

## Code map

The exact checker lives in `core/src/math/`, one module per concern. `mod.rs`
is the facade: it owns the public API and lets sibling modules share exact
types without reaching into each other's files. `exact.rs` holds rationals,
expression values and special angles; `parser.rs` is the one grammar every
lane shares, and it refuses a line past a fixed node count (1024) or tree
depth (128), with flat chains, minus runs, powers and nesting all spending
from the one depth budget, so a flat chain of tens of thousands of terms
stays grey instead of building a tree too deep to walk on a small stack.
The recursive trig walkers refuse shallower trees still (depth 80 and 48),
because their stack frames are the largest in the checker. The mixed trig
walker instead walks its tree on a heap stack, so it takes the full parser
depth on a 1 MiB thread in every profile. `algebra.rs` holds polynomials, rational functions, solution sets
and identity/equation comparison; `givens.rs` holds question-scoped
function definitions and their exact claims; `inequality.rs`,
`rational_abs.rs`, `trig.rs`, `trig_solutions.rs`, `trig_two.rs`, `limit.rs`, `derivative.rs`, `functions.rs`, `implicit.rs`,
`mixed_trig.rs`,
`exp_log.rs`, `applications.rs`, `integrals.rs`, `improper.rs`, `series.rs`,
`taylor.rs`, `discrete.rs`, `units.rs`, `probability.rs`, `stats.rs`, `coord.rs`,
`conics.rs`, `polar.rs`, `triangles.rs`, `sign_chart.rs`
and `complex.rs` are the lane rules; `relation.rs` parses a written
relation into an equation or inequality; `chains.rs` carries one value
by equals signs and hands each link to its lane; `evidence.rs` holds the reported reasons;
`check.rs` classifies a line into one lane and routes it there; and `tests.rs`
keeps the behavior tests next to the math they cover. A new checker family
gets its own module and a routing arm, not another block in an existing lane.

## One authority

Only the exact checker may turn a math line green, yellow or red. A reader only
transcribes handwriting; a parser only parses typed text; a hint only explains
a verdict the checker already made. None of them may promote a guess into a
verdict. The screen renders the checker's state and never invents one.

An online explanation is in the same place as a hint, only further away:
it may be requested about a step the checker has already proved wrong, it
is labelled as the model's words, and it can never set or change a verdict,
rewrite a step, or mark a question solved. Recognition and checking never
depend on it.

## States

| State | What it means | How it looks |
| --- | --- | --- |
| Not checked | No reading or proof has been attempted for this line. | Grey |
| Reading | A transcript is being produced. There is no verdict yet. | Grey |
| Proven right | The checker proved the line follows from its context. | Green |
| Proven wrong | The checker proved the line does not follow and can give an exact counterexample. | Red |
| True where both sides are defined | The checker proved the two sides equal wherever both written sides are defined, and found an exact point where exactly one side is undefined. | Yellow |
| Unsure | The reading, parse, or proof is incomplete, low confidence, or contested between plausible readings. | Grey |
| Unsupported | The line is outside the math this checker handles. | Grey |

Grey is the default. A wrong-looking line is not red until it is proven wrong.
A right-looking line is not green until it is proven right.

A partial solution set is grey, not red. When a line claims a nonempty
proper subset of the proven solution set — one true root of a quadratic,
the positive root of a Pythagoras equation, one angle of a bounded
trigonometric equation — nothing written is false, so the line is grey
with a tip that solutions are missing. Only the complete set is green:
green always means the full proven equivalence. A claimed set containing
any false solution stays red, with that exact false solution as the
counterexample. Red only ever means that something written is false. An
empty claimed set is not incomplete in this sense: against a nonempty
proven set it keeps a missing witness and stays red. This applies to
equation solution sets in the equation, quadratic-root and
bounded-trigonometric lanes (including an absolute-value equation read
through the same solution sets); inequality steps are unchanged.

One-variable algebra may be written in any letter: `2t = 6` then `t = 3` is
judged as the same lines in `x`, and its counterexample names `t`. Answers may
be listed as `x = 4 or x = -4`, `x = 4, -4`, `x = 4, x = -4` or `x = ±4`.

A domain-only rewrite is yellow, not red. When the checker proves two
sides equal on the common domain of their written forms and finds an exact
point where exactly one side is undefined, nothing written is false where
it is defined, so the line is yellow with a tip naming the point and the
undefined side: `tan(x)cos(x) = sin(x)` is yellow, because the left side is
undefined at `x = pi/2`. Yellow is a checker answer, never a guess: it
needs both the equality proof on the common domain and the exact point. A
false identity, whose sides differ at a point where both are defined,
stays red with its exact witness, and anything unproven stays grey. This
applies to the trigonometric identity lanes, to cancelling in a rational
expression (`(x^2-1)/(x-1)` then `x+1`), and to a true derivative written with
an extra hole (`d/dx (x^2) = 2x^2/x`). A yellow identity or derivative claim
stands alone and neither supplies nor breaks derivation context; a yellow
cancelling step is carried on from, so the lines below it are still judged.

## Trust before colour

A line may be green only when both the reading and the proof are trustworthy:
the reader is confident enough for this input and the checker proves the
relation. A line may be red only when the checker proves a difference and
returns an exact counterexample. If either side is missing, the line stays
grey.

A confident main reading is still not enough on its own. A reader may
return a small bounded set of plausible alternative transcripts for a
line (core keeps at most four). The line is green or red only when the
main reading and every alternative get the same verdict: every reading
proven right (by any right-proof lane), every reading proven wrong, every
reading yellow, or every reading the premise context. If the readings disagree — one proven
and another wrong or unsupported, or one that cannot even be translated
into checker notation — the line stays grey as `AmbiguousReading`,
however confident the main reading was. An alternative that only
respells the main reading, the same transcript after translation, is not
a disagreement. Core checks whole derivations with one line's
alternative substituted, and with adjacent lines' alternatives
substituted together, so an alternative for an earlier line also greys a
later line whose verdict changes under it: a step judged against that
line, or a claim judged against a scope it declares. Only when every
checked reading agrees does the original verdict, with its exact
evidence, stand. The comparison is bounded, and a full 64-line batch with
four readings per line fits. A question that would need more comparisons
is not partly checked: every line in it stays grey.

Red is stricter than green. The reader calls a read sure at a minimum
token probability of 0.90, but a line shows red only when its own read
reaches 0.95 and so does the read of every other line its verdict
depended on. The checker reports those lines with each derivation: for
an algebra step, the proven line or lines it was judged against (every
premise line of a consecutive-line system) — never a
`data` declaration, a set definition or a self-contained line in between,
which do not set that reference; for a scoped statistics or finite-set
claim, every declaration or definition line the claim used, wherever it
sits in the question, before or after the claim; and for a carried line,
its root error as well. A self-contained claim — a limit, an inline
statistic, a literal set claim — depended on no other line, so only its
own read gates it. The references are taken from the main reading,
before any alternative reading greys a line, and each referenced read is
tested whatever that line's displayed state. A carried line whose root
is grey for any reason stays grey too, and a red verdict with unknown
references fails closed. On a public held-out real-handwriting test set,
11.7% of sure reads are misreads, 8.4% of reads at 0.93 or above are, and
6.2% of reads at 0.95 or above are, while about half of the correct sure
reads clear 0.95. A misread red turns correct work red, the worst mark
this app can show, so a proven-wrong line whose own read, or the read of
any line it depended on, stays below 0.95 is grey instead, with a tip
saying the reading is not certain enough to mark it. A reader that
reports no token probability at all — a test fixture that does not
declare one, the desktop external reader — can never show red. Green
has no extra bar: a weak-but-sure read that the checker proves right is
still green, and no colour is created or flipped here — only red can
become grey. Yellow has no bar beyond green's either, but every plausible
reading must be yellow too, exactly as every reading must be green for a
line to show green. These restrictions live in the reader layer, where the
evidence reads arrive: `check()` still reports the pure derivation
states, so typed work and the checkbench are unchanged; the checker only
additionally reports which lines each verdict used.

An isolated wrong line is grey too. The checker judges each line
against the last proven line, so when a wrong line is directly followed
by a recovered line, the recovered line follows from the line before
the wrong one: the wrong may be a misread, or the writer already
corrected it on the next line. Either way the red adds little and may
be false, so that wrong line shows grey, with a tip saying so. Only
the line directly followed by the recovery greys: a wrong line whose
error is carried on by the next line stays red, and the last line
stays red while its reads are strong, because there is no next line
yet. A red handwritten line's tip also names what was read ("read as
..."), so a misread behind a red can be spotted at once.

Unsupported input includes anything the checker cannot represent exactly:
multiple variables outside a small linear system, non-integer powers other
than the parenthesized half powers below and constant fractional powers
whose exact value is rational, division
by zero, malformed input, or math outside the current slice.
It stays grey. The
app does not substitute a floating-point approximation, a model guess, or a
cloud service for a proof. No floating-point value is ever evidence.

A single line is allowed at most 8192 bytes of checker work; spaces before
and after it do not count. A line longer than that is grey as `Overflow` in
every path: the derivation checker, the step checker behind hints, and
typed boxes. In a typed box the long line still counts as a relation, so it
stays inside its run: lines before it keep their marks, the long line
itself is grey, and the line after it loses its context. That includes a
long self-contained claim, such as a limit or a counting line, which within
the budget would leave the chain alone: past the budget it is not read
closely enough to tell what it is. Context lines are the exception. A long
`data` declaration, finite-set definition or set claim is grey where
written, but it is context or a spliced claim rather than a step, so the
algebra chain around it survives. Grey context lines past the budget still supply their box
scope — a model, a declaration, a given definition or a finite-set
definition — so claims reading them are still judged, and every proof stays
exact. The budget is a cheap
pre-filter above the reader's 4096-byte cap, so no realistic line hits it.
It is not a proof limit: parser and algebra caps refuse oversized forms
separately. Verdicts match an uncapped checker for every line within the
budget; only a line past it can lose a verdict, and it loses it toward grey,
never toward green or red without proof. A hint over a line past the budget
stays silent for the same reason.

Exact unit checking covers a small metric allowlist: `m`, `cm`, `mm`, `km`,
`s`, `min`, `h`, `g`, `kg`, `L` and `mL`. Unit powers and compound units are
written with `^`, `*` and `/`, so `m^2`, `cm^3`, `km/h`, `m/s` and `kg/m^3` are
read as exact products of the allowlisted units. Every quantity is reduced to
exact base units (`m`, `kg`, `s`) with a rational coefficient; no unit value is
a float. `100 cm = 1 m`, `1 m^2 = 10000 cm^2`, `1 L = 1000 cm^3`,
`36 km/h = 10 m/s`, `2 m * 3 m = 6 m^2` and `10 m / 2 s = 5 m/s` are green.
Exact decimals are rationals (`3.6 = 18/5`), never rounded measurements.
`≈` joins a value and its rounding: `ln(2) ≈ 0.693`, `sqrt(2) ≈ 1.414`, a
limit, a definite integral, `… = ln(2) ≈ 0.693` and a Newton iterate
(`x_2 ≈ 1.4167`) are green when the decimal is right to the places written and
red when it is not. Joined by `=`, a correctly rounded limit, integral or
iterate is grey with a tip to write `≈`; the next iterate may start from the
rounded one. Under an equation, `x ≈ ±1.414` or `t ≈ 13.86` is read as the
exact answers it rounds and judged as them, so one answer out of two is
still incomplete. `f(4.1) ≈ 2.025` is judged from the definition; on a page
with a tangent line, a value that is near but not rounded stays grey.

Addition and subtraction require equal dimensions. A mismatch between
understood quantities is red with both exact sides, as in `1 m = 1 s` or
`1 m + 1 s = 2 m`; a wrong coefficient in a conversion is also red. A unit
claim is self-contained, like a limit or trig claim: it neither supplies nor
breaks algebra context. Unknown or ambiguous units, non-integer unit powers,
affine conversions such as `°C`/`°F`, named givens, drawings and bare unit
expressions stay grey. Write a space between a number and its unit: `2m = 10`
is ambiguous with `2*m = 10`, and `1 m = 1` could be a variable equation, so
both stay grey instead of becoming a false dimensional mismatch. `m = 2` is
likewise not classified as a unit claim.

Exact equation checking covers one variable. It compares capped real
polynomial and rational solution sets, including written exclusions that
survive cancellation and `or` unions of equations. An equality chain such as
`x = 2 = 2` reads as every adjacent pair holding at once, so it compares as
`x = 2`, and `x = 2 = 3` has no solution. If the sets differ but no
exact rational witness can be found, the line stays grey. A step that
keeps only some of the proven solutions and adds no false one is grey as
incomplete, as described under States. Wider families are
not supported here.

Exact identity checking covers written expression rewrites: two or more
consecutive paragraphs with no relation, such as `(x+1)(x-1)` then `x^2-1`.
Only polynomial and rational expressions are supported; expand, factor and
cancel steps are compared symbolically by cross-multiplying the exact rational
functions, never by sampling. Written divisions carry their exclusions, so
`(x^2-1)/(x-1)` and `x+1` are not interchangeable: the rewrite changes the
domain at `x = 1`, and the line is yellow with that exact point instead of
being called identical. A rewrite that is genuinely different gets one exact rational
point where both sides are defined and their values differ. If the only
difference is at irrational points, or a form contains a radical, logarithm or
written exponent, the line stays grey. Both written lines must name `x`; a
bare constant result, as in `x/x` then `1`, is not an identity line and stays
grey. An expression line is never compared with an equation or inequality:
mixing the forms leaves the step grey, so one written line is never judged by
two lanes.

Exact given checking starts with one-letter function definitions written as
`given f(x) = expression`. The right side must be an exact polynomial or
rational expression in `x`; radicals, logarithms, written exponents and
trigonometric definitions stay grey. A given applies only inside its own typed
box, the unit of one question's typed work. It never crosses into another box,
so a missing definition is grey there rather than borrowed. Definitions may
appear before or after their use in the same box, and changing one recomputes
only that box.

A value claim such as `f(2) = 5` is evaluated exactly at a rational point;
a wrong value is red with both exact values. A composition claim such as
`f(g(x)) = x^2 + 2x + 2` is compared as an exact rational function over its
written domain. Only nested calls and arithmetic combinations of calls
make an identity claim: `f(x) = x` is an
equation to solve, not proof that two functions are identical, so it stays
grey, as does any claim with `x` on only one side.

Symbolic arithmetic of given functions is compared as an identity the same
way. A side built by adding, subtracting, multiplying or dividing given
calls with constants, `x`, brackets and integer powers, as in
`f(x) + g(x)`, `f(x) - g(x)`, `f(x)*g(x)`, `f(x)/g(x)` or `2*f(x)`, claimed
equal to another expression in `x`, is proved by expanding every call to
its definition and comparing the two sides as exact rational functions,
never by sampling. A claim whose combined function differs is red with one
exact rational point where both sides are defined and their values differ.
The written domain is part of the claim: divisions inside a definition and,
for a quotient, the divisor function itself must be nonzero, and those
exclusions survive expansion and cancellation, so a quotient or product
claimed as a simplified expression that drops an exclusion is yellow with the
exact excluded point when that point is rational, and grey when the only
domain difference is at irrational points. Dividing by a function that is
identically zero stays grey. A written branch restricts point and inverse
claims, not this identity comparison, exactly as for composition, and a
definition that calls a restricted name stays grey here too. A bare single
call is not arithmetic, so `f(x) = x^2 + 1` stays grey, as do a missing,
conflicting or circular definition, an inverse call inside the arithmetic,
and any form outside the exact polynomial or rational slice past the
parser, expansion or degree caps.

A definition may state one branch: `given f(x) = x^2, x >= 0`, with `x > a`,
`x <= a` or `x < a` spelled the same way (the wide `≥` and `≤` too) and `a`
an exact rational. A value
claim at a point outside that branch is red with the exact excluded point,
because the function has no value there. An inverse claim `f^-1(9) = 3`, also
written `f^(-1)(9) = 3`, is green only when all three facts are proven: the
claimed value is on the written branch, the body maps it to the written
argument, and the branch makes the body one-to-one. Only a linear body, or a
quadratic body on the side of its vertex, is provably one-to-one. A quadratic
with no written branch keeps both branches and stays grey, and so do cubic and
other bodies, a constant body, a nested inverse argument, and any
branch the slice cannot prove. A variable inverse argument with a numeric
other side stays grey as an equation to solve; with an expression in `x` on
the other side it is the symbolic inverse claim judged below. A wrong inverse value is red with the exact
body value and the written argument. A composition claim such as
`f(g(x)) = (x + 1)^2` is still compared as an exact rational function over the
composed domain; the written branch of `f` restricts point claims and inverse
claims, not that function identity. A definition that calls a restricted name, such as
`given g(x) = f(x)`, inherits a limit this slice does not carry through the
call, so point and inverse claims about `g` stay grey. A one-letter inverse
shape with no matching definition, such as `e^-1(2) = 1`, is claimed by this
lane too and stays grey rather than being guessed at.

Solving for the inverse function itself is checked in the same slice. A
claim `f^-1(x) = expression` (either side, also written `f^(-1)(x)`), where
the inverse argument is exactly `x` and the other side is an expression in
`x`, is green only when all three proofs hold. The body must be a polynomial,
the same slice as the numeric inverse check, so a rational body such as
`1/x` stays grey. The written branch must prove the body one-to-one by the
same rule as above: a linear body always, and a quadratic body only on one
side of its vertex. Both compositions must be the identity as exact
rational functions on their written domains: the body of the claimed
expression is `x`, and the claimed expression of the body is `x`, each
proved symbolically and never by sampling. For example, with
`given f(x) = 2x + 1, x >= 0`, the claim `f^-1(x) = (x-1)/2` is green: the
linear body is one-to-one and both compositions expand to `x`. The claim is
about the inverse expression; with a written branch the true inverse is
that expression restricted to the image of the branch, and the checker
proves the expression on its own written domain rather than a restated
domain for it. When the body is proven one-to-one but a composition
provably differs, the claim is red with the exact point where a composition
differs from `x`; where only their written domains differ it is yellow. Otherwise the
claim stays grey as `UnsupportedGiven`, for a named reason: the body is not
proven one-to-one on its written branch (a quadratic with no branch or a
branch reaching past its vertex, a cubic or other higher body, a constant
body), the body is rational rather than polynomial, the claimed side is
radical or otherwise outside the exact forms (so a quadratic inverse
written with a square root stays grey), the claimed side does not name `x`
or itself uses an inverse call, the inverse argument is not exactly `x`, a
definition is missing, conflicting or circular, the body calls a restricted
name, or a composition identity cannot be decided exactly because the only
domain difference is at irrational points or a cap is reached.

Equations and piecewise definitions with more than one branch stay grey, as
do inverse-function claims outside the conditions above and missing
definitions, conflicting definitions (including two different branches for
one name), circular
definitions, malformed `given` lines, and definitions outside the exact
polynomial or rational forms. A proposed answer is never treated
as a definition; only a line beginning with `given` declares one. Claims are
checked on the fully expanded text, so an expansion past the parser's node
or depth caps stays grey even when each written line is short.

Exact Bernoulli and binomial checking covers explicitly stated models in a
typed box. A model line is `X ~ Bernoulli(p)` or `X ~ Binomial(n, p)`, where
`X` is one letter, `p` is an exact rational in `[0, 1]` (a fraction, an exact
decimal or a percent), and `n` is an integer from 0 through 64. Like a
`given`, a model applies only inside its own box, may be written before or
after its claims, and is never inferred from a proposed answer. Repeating the
identical model is harmless; two different models for one variable, a
probability outside `[0, 1]`, a non-integer or oversized `n`, and unreadable
parameters are grey where written, and dependent claims stay grey with the
same reason. This lane is typed work: reader transcripts do not yet carry
`~`, `Bernoulli`, `E[X]` or `P(X <= k)` reliably, so handwritten probability
lines stay grey rather than being guessed at.

Claims are `E[X] = ...` (or `E(X) = ...`), `Var(X) = ...`, and
`P(X = k) = ...` with `<`, `<=`, `>` or `>=` for cumulative events. The
checker proves the exact expectation and variance (`p` and `p(1-p)` for
Bernoulli, `np` and `np(1-p)` for binomial) and the exact mass or cumulative
probability by checked rational arithmetic: binomial coefficients and powers
are exact integers and fractions, never floats, and there is no normal
approximation or tail table. `p = 0` and `p = 1` are exact edge cases, and an
event outside `0..n` has probability `0` or `1` as the range dictates. A
wrong value is red with both exact sides.

A claimed side may be a number, an exact arithmetic expression, a formula in
the parameters `n`, `p` and `q` (with `q = 1 - p`, and `n` absent for
Bernoulli), a `binom(a, b)` coefficient, or a nested event such as
`P(X >= 1) = 1 - P(X = 0)`. A numeric claim is judged by its exact value. A
claim that is symbolic in `p` must also be the right formula in `p`: swapped
powers or a wrong moment formula are red with the expected formula even when
they coincide numerically at the stated probability, as `n*q` does for the
mean at `p = 1/2`. Symbolic forms that mix nested events with parameters, and
forms beyond the degree-16 cap on exact symbolic comparison in `algebra.rs`
(symbolic mass only to `n <= 16`; numeric mass is unaffected), stay grey when
their value coincides rather than being guessed right. Overflow in
any exact coefficient, power or sum stays grey, and so does an undefined
form such as `0^0` or a division by zero, even where the model would make it
look like `1`. An event bound `k` must be an exact integer expression without
`p`, `q` or a nested event, so `P(X = np)` stays grey. A claimed side longer
than 1,024 characters stays grey. Probability lines for a
variable with a model in the box are claimed by this lane before any other, so
no line is judged twice; a bare `E(x)` or `P(x)` call with no model for its
variable belongs to the givens lane instead. Like givens, they do not supply
context to an algebra chain.

Exact limit checking covers one-variable polynomial and rational functions
written as `lim_{x->a} expression = value`, with `->` or `→`, and an optional
one-sided suffix such as `lim_{x->2+}`. The approach point must be an exact
rational, `inf` or `-inf`; the claimed value must be an exact rational, an
exact constant built from `e`, `pi`, `ln` and roots, signed infinity, `DNE` or
`does not exist`. The spellings `\infty`, `∞` and `\lim` are read, as is the
braceless `lim x->2 expression = value` when it is unambiguous. A claimed
value may also be an untidy constant such as `cos(1/3)` or `2*2^(1/3)`: it is
compared with the body's value by an exact canonical form, and a rigorous
interval separation of the two constants proves them different. Direct substitution, removable holes,
poles, opposite one-sided behavior and limits at infinity are decided by exact
rational polynomial arithmetic. The checker cancels every written factor of
`x - a` from the numerator and denominator, so a pole's sign and order are
exact; it never substitutes first or samples points. An exact irrational
approach point such as `pi/2` or `e` is judged by the body's value there:
the value must be exact, or every domain condition (a denominator clear of
zero, a logarithm or square root argument strictly positive, a tangent
argument clear of its poles) must hold strictly at the point, proved by
exact arithmetic or by rigorous rational interval bounds with safe error
margins. A body built of continuous operations on those conditions has the
substituted value as its limit, so for example
`lim_{x->2/3} cos(x-1) = cos(1/3)` and `lim_{x->pi} x^2 e^(x-2) = pi^2 e^(pi-2)`
are green and their false twins are red. Points that
are not exact constants, and malformed notation, stay grey. The approach
letter may be any letter; it is read as the variable.

At a finite approach point, a body built from rational expressions in `x`
and one square root of a linear polynomial is also decided exactly. The
checker rationalizes by the exact conjugate in `Q[x]` adjoined with that
one square root, proves the radicand positive on the required side of a
punctured neighborhood (a zero radicand value admits only the one-sided
limit from the side where the linear radicand is positive), and requires
every written denominator to be a nonzero function there, which its exact
norm polynomial decides. For example `lim_{x->1} (sqrt(x)-1)/(x-1) = 1/2`
and `lim_{x->0} x/(sqrt(x+4)-2) = 4` are green, and a wrong claim such as
`lim_{x->1} (sqrt(x)-1)/(x-1) = 1/3` is red with the exact value `1/2`.
A radicand that is not positive on the required side, a zero-function
denominator, and any radical limit no lane can decide stay grey; a
continuous radical body whose radicand is positive at the point is
decided by exact substitution with its exact root value instead.

At an infinite end, and at a finite point for a factored body, each
factor is classified exactly — a constant, a vanishing power, a logarithm, an
exponential, or bounded oscillation — and combined in the proved order:
exponentials over powers over logarithms. So `lim_{x->inf} ln(x)/x = 0`,
`lim_{x->inf} e^x/x^2 = inf` and `lim_{x->0+} ln(x) = -inf` are green, and
`(1+1/x)^x` tends to `e`, with `(1+a/x)^(bx)` tending to `e^(ab)`. A vanishing
factor times a bounded factor is `0` by squeeze, as in
`lim_{x->0} x sin(1/x) = 0`. An exponential body `b^e` is decided by its
exponent's limit when the base is a positive constant, by the limit of
`(b-1)e` when the base tends to `1`, and otherwise by the limit of `e·ln(b)`,
which requires the base positive near the approach. So
`lim_{x->0} (1+x)^(1/x) = e`, `lim_{x->0+} x^x = 1`,
`lim_{x->inf} x^(1/x) = 1` and `lim_{x->inf} 2^x/3^x = 0` are green, the last
by combining the equal exponents into the one base `2/3`. At an infinite
end, `sqrt(P) - R` for a quadratic `P` and a rational `R` is decided by
growth order, with the exact conjugate quotient when the growths cancel,
so `lim_{x->inf} (sqrt(x^2+x)-x) = 1/2` is green. At an infinite end a sum of
classified terms is decided by its dominant growth: finite and bounded terms
never outweigh a strictly faster one, so `lim_{x->inf} x^2-|x-2| = inf` and
`lim_{x->inf} -x+(2x+1)^(3/2)+1 = inf` are green, while a sum whose growths
cancel, or a lone bounded oscillation of a growing argument such as
`sin(x)`, has no limit and a finite claim is red. A growing term
times a proven unit-bounded oscillation is squeezed by the dominant
growth, so `lim_{x->inf} (2x + x sin(x)) = inf` is green; the
oscillation must be proven bounded (sines and cosines under products,
powers and absolute values), never sampled. Absolute values are read on each side of the
point, so `lim_{x->0} |x|/x = DNE` with one-sided values `1` and `-1`. A
difference quotient `lim_{h->0} (f(x+h)-f(x))/h` for a rational, square-root,
sine, cosine or exponential `f` is the derivative, built by the exact
symbolic differentiator, with the free letter kept symbolic: the answer may be
`2x`, and a constant claim is judged at exact points of the letter. A body
continuous at a finite point is decided by exact substitution there, provided
every restricted-domain part (a square root, a logarithm, an inverse sine) is
defined on the required side near the point.

A finite-point quotient `f/g` of forms the derivative lane differentiates
exactly — rational, bounded `e` and `ln` forms, and bounded trigonometric
or mixed forms — is decided by at most three exact L'Hôpital steps. Each
step requires both parts to be defined at the point and to vanish there
exactly, and requires the denominator derivative to have no zero in a
punctured neighborhood. That zero-free requirement is proven in two
different ways, according to the denominator derivative's family. When it
is rational, the proof rests on its exact rational canonical form: a
nonzero numerator polynomial has only isolated zeros, so a punctured
neighborhood avoiding them (and its denominator's zeros) exists. For the
other supported derivative families — `e` and `ln` forms, and trigonometric
or mixed forms — there is no such rational form to inspect; the proof is a
nonzero exact value at the approach point together with continuity there,
on the neighborhood where the form's finitely many rational denominators
and domain factors stay nonzero. The derivative quotient is then taken by
the same exact lanes. For example
`lim_{x->0} (e^x-1-x)/x^2 = 1/2` and `lim_{x->0} sin(2x)/x = 2` are green.
A quotient that is not `0/0` is still decided when its factors classify
exactly at the point: a nonzero numerator over a vanishing denominator is
a pole whose one-sided infinities follow from the proved signs, so
`lim_{x->0} -cos(x-2)/x = DNE` and `lim_{x->0} (e^x+1)/x = DNE` are green. A
denominator derivative that vanishes
identically or cannot be proven nonzero near the point, a limit needing
more than three steps, and an irrational derivative-quotient limit all
stay grey, and no divergent value is ever manufactured from an unproven
step.

The documented special limit is `lim_{x->0} sin(x)/x = 1`, with its exact
preconditions: the approach point is 0, the body is exactly `sin(x)/x` or
`sin x/x`, and the angle is in radians, the only angle unit this checker
admits. Other trigonometric quotients are decided only through the
bounded L'Hôpital steps above, never inferred.

A correct limit reports whether the written expression is defined at a finite
approach point. Thus `lim_{x->1} (x^2-1)/(x-1) = 2` is green with the note that
the expression is undefined at `x = 1`, so it is not continuous there, while
`lim_{x->2} (3x+1) = 7` reports continuity. A wrong claim reports the exact
actual limit and the written claim, for example `the limit is 2, not 3`; a
`DNE` claim is compared exactly, not treated as missing evidence.

A limit claim is a self-contained assertion, not a rewrite step. It is checked
even when it is the first line, it does not supply context to an algebra
derivation, and it neither breaks nor carries an earlier algebra error. A line
that mixes a limit with an algebra relation is grey rather than judged by two
lanes.

Exact derivative checking covers one first-derivative claim written as
`d/dx body = expression`, with `(d/dx)`, `\frac{d}{dx}` and the reader's
`((d)/(dx))` form also accepted. The letter may be any single letter
(`d/dt (t^2+3t) = 2t+3`, `d/dr (pi r^2) = 2 pi r`): the body and the
claimed side are read in that letter, `pi` is a constant, and a body
written in another letter stays grey. The body and the claimed side may be
polynomial or rational expressions in `x`, trigonometric expressions built
from `sin`, `cos`, `tan`, `sec`, `csc` and `cot` with the arguments documented
below, or a mixed rational-and-trigonometric form from the bounded lane
documented there. The derivative is built symbolically by the power, sum, product and
quotient rules. The elementary trigonometric rules are applied symbolically:
`sin' = cos`, `cos' = -sin`, `tan' = sec²`, `sec' = sec tan`,
`csc' = -csc cot` and `cot' = -csc²`. A supported linear argument contributes
its exact constant chain factor, so `d/dx (sin(2x)) = 2cos(2x)`. No value is
sampled and no float is ever evidence. Polynomial and rational sides are
compared as exact rational functions; trigonometric sides are compared as
exact rational functions of `sin x` and `cos x`, cross-multiplied and reduced
with `sin²x + cos²x = 1`. `d/dx (x^2+1) = 2x` and
`d/dx (sin(x)^2 + cos(x)^2) = 0` are green; `d/dx (x^2) = 3x` and
`d/dx (sin(2x)) = cos(2x)` are red with an exact point and values, as are sign
and chain-factor mistakes.

The claim is proven on the original written function's domain, not on the
whole real line. Written divisions keep their exclusions, so
`d/dx ((x^2-1)/(x-1)) = 1` is green only on `x != 1`, and
`d/dx (1/x) = -1/x^2` is green only on `x != 0`. Trigonometric `tan` and `sec`
carry the exclusions where `cos` is zero, and `csc` and `cot` carry the
exclusions where `sin` is zero; those exclusions are tracked as written factors,
not guessed from samples. A trigonometric derivative therefore reports its
domain as unlisted rather than pretending the exclusions are a finite rational
list. The claimed side must be defined everywhere the original function is;
otherwise a claim that is right elsewhere is yellow with the exact point, as in
`d/dx (sin(x)) = cos(x) + 0/sin(x)`, which is undefined at `x = 0` where the
derivative exists. A claimed side that is restricted at a point the original
function also excludes is not a mismatch. If the claimed side is narrower only
at a point the checker cannot name exactly, the line stays grey rather than
turning green or red, as with `d/dx (sin(x)) = cos(x) + 0/(sin(x)-1/3)`.

Bounded exponential and logarithmic derivatives are checked in the same
symbolic lane. An exponential base must be `e` or a positive rational other
than `1`, and its exponent an affine expression in `x` with rational or
constant-logarithm coefficients. The rules are applied symbolically:
`d/dx (e^u) = e^u u'`, `d/dx (a^u) = a^u ln(a) u'`,
`d/dx (ln(u)) = u'/u` and `d/dx (log_a(u)) = u'/(u ln(a))` for a rational
base. Integer powers, sums, products and quotients by a single term are
supported. `d/dx (2^x) = 2^x ln(2)`, `d/dx (e^(2x)) = 2e^(2x)`,
`d/dx (ln(x)) = 1/x` and `d/dx (log_10(x)) = 1/(x ln(10))` are green.
Small integer powers and products combine exactly, so `2^x·3^x` and `6^x`
meet, and `2^(x+1) = 2·2^x` is normalized by pulling the integer constant
out of the exponent. Constant bases and log arguments are factored within a
bounded exact search; a value outside that bound stays grey rather than being
approximated.

A logarithm's argument must be parenthesized. A bare form such as `ln 2x`
is ambiguous, so it is refused rather than guessed as either `ln(2x)` or
`(ln 2)x`; write `ln(2x)`, `ln(2)·x` or `x·ln(2)` instead.

A constant logarithm is kept as an exact key, never a decimal. A prime power
keeps its prime factor, so `ln(4) = 2ln(2)` and `ln(8) = 3ln(2)`. A linear sum
of constant logarithms is folded back into one primitive key, so
`ln(2)+ln(3)` and `ln(6)` meet, as do `2ln(2)+ln(3)` and `ln(12)`. Products
of logarithms such as `ln(2)ln(3)`, and a variable logarithm whose argument is
not a rational function, are outside this bounded lane and stay grey. `e` is
never treated as a decimal approximation, and no logarithm is ever rounded to
make a comparison succeed.

A written `ln(u)` requires `u > 0`. The positivity condition is tracked as a
domain constraint, not assumed: the derivative is proven only on that
original written domain, and the reported domain is unlisted when the domain
is a positivity interval rather than a finite list of excluded rational
points. The claimed side must be defined everywhere the original is; a
right claim with a denominator or logarithm that becomes undefined inside the
original domain is yellow with an exact rational point, as in
`d/dx (ln(x)) = 1/x + 0/(x-1)`, while `d/dx (ln(x)) = 1/(x ln(x))` is a
different function and red. If the
narrower point is irrational or otherwise cannot be named exactly, the line
stays grey rather than turning green or red.

A wrong logarithmic claim is red only with an exact rational witness; for
example `d/dx (ln(x)) = 2/x` is red at `x = 1`, and
`d/dx (ln(x)) = 1/x^2` is red at `x = 2`. A wrong exponential claim whose
symbolic forms differ in a proven way is red with the exact derivative and
the written side; for example `d/dx (2^x) = 2^x` is red. A form whose remaining
difference involves a logarithmic product, a variable logarithm, or a
non-affine exponent stays grey instead. `ln(ln(x))` and `ln(sin(x))` are
checked by differentiating the composition exactly, so
`d/dx (ln(cos(x))) = -tan(x)` and `d/dx (ln(ln(x))) = 1/(x ln(x))` are
green. A claim missing its chain factor, such as
`d/dx (2^(x^2)) = 2^(x^2) ln(2)`, stays grey rather than red, because no
exact witness in the bounded set separates it.

Only the first derivative is supported. Prime and Leibniz notation (`f'(x)`,
`dy/dx`) need a page-level function definition and stay grey here. Written
exponents outside the bounded affine exponential forms above stay grey; they
still need an exact symbolic rule representation and are never approximated
from a plot or a sample. Trigonometric derivative arguments are `x`, a small
integer multiple such as `2x` or `3x`, `x` plus a special offset such as
`x + pi/2`, or a polynomial such as `x^2` taken with the chain factor.
Affine arguments with rational coefficients, offsets and halves are
checked with their exact constant chain factor, so
`d/dx (sin(x+1)) = cos(x+1)`, `d/dx (cos(x/2)) = -sin(x/2)/2` and
`d/dx (sin(3x-2)) = 3cos(3x-2)` are green, and a missing factor is red.
Products of an exponential with a trigonometric factor are checked the
same way, so `d/dx (e^x sin(x)) = e^x(sin(x)+cos(x))` is green. An absolute
value is differentiated away from its kink, so
`d/dx |x| = x/|x|` is green on its written domain. Powers of a trigonometric function may
be written `sin^2(x)` or `sec^2(x)` (never `sin^-1(x)`, which stays the
inverse), and a bare argument `sin x` or `ln x` is read as usual where it is
unambiguous. A bare signed variable after `^` reads as a negative power
(`e^-x`, `x^-1`), so `d/dx (e^-x) = -e^-x` and `int e^-x dx = -e^-x + C`
are green; a signed digit keeps its exact integer meaning, so
`2^-1 = 1/2` still holds exactly. Fractional powers such as `d/dx (x^(2/3)) = (2/3) x^(-1/3)`,
`x^x`, and inverse trigonometric functions of a polynomial or a scaled `x`,
such as `asin(2x)`, are checked by the same exact lanes. So is the first
fundamental theorem form: `d/dx (int_0^x t^2 dt) = x^2`, with the chain
factor for an inner bound such as `int_0^(x^2)`. The integrand need not
have an elementary antiderivative: `d/dx (int_0^x e^(t^2) dt) = e^(x^2)`
and, through the chain rule, `d/dx (int_0^(x^2) e^(t^2) dt) = 2x e^(x^4)`
are green, and swapped limits negate, as in
`d/dx (int_x^1 1/t dt) = -1/x`. A claimed answer missing an inner
bound's chain factor, such as `d/dx (int_0^(x^2) sin(t) dt) =
sin(x^2)`, is red with the exact derivative named when the integrand
is proven continuous on the whole spanned interval. A bound sitting
on a singularity of the
integrand, such as `int_0^x 1/t dt`, stays grey.

Mixed rational-and-trigonometric derivatives are checked in their own
bounded lane: rational functions of `x` times polynomials in `sin(x)` and
`cos(x)`, differentiated by the exact product, quotient and chain rules and
compared after reduction with `sin² + cos² = 1`. Thus
`d/dx (x*sin(x)) = sin(x) + x*cos(x)` and
`d/dx (sin(x)/x) = (x*cos(x)-sin(x))/x^2` are green, keeping the written
`x != 0` domain, while `d/dx (sin(x)/x) = cos(x)/x` is red at the exact
special angle where the values differ. One inverse-trigonometric atom, and
one square-root atom over a polynomial radicand, may also appear. The
inverse atom's argument is rational; for `asin` and `acos` the excluded
`1 - u²` factor must also reduce to a polynomial, so `asin(x/(1+x))` stays
grey. An `asin` or `acos` atom, and a square-root atom, is refused when
its normalized radicand — `1 - u²` for the inverse atom, the polynomial
under the root for the square root — is never positive where it is
defined, and a claim is refused when either side's domain contains no
open interval: such a term is undefined everywhere it matters, so it
stays grey even behind a zero factor, as in `0*asin(2)`,
`0*asin((x+2)-x)` and `0*asin(2+x^2)`, and a radicand that only touches
zero at isolated points, such as `-(x-1)^2`, is refused the same way.
Green is claimed only on an open interval where both sides are defined.
`atan` takes any rational argument and is defined wherever that argument
is, so `d/dx (atan(x)) = 1/(1+x^2)` is green on all reals. A derivative
answer proportional to a power of sine or cosine with the same zero set
counts as the same derivative on the written domain, so
`d/dx (tan(x)) = 1/(1-sin(x)^2)` is green next to `sec(x)^2`.
`d/dx (asin(x)) = 1/sqrt(1-x^2)` is green with its domain unlisted, and
`d/dx (sqrt(x)) = 1/(2sqrt(x))` is green. Degrees stay where they were
written: a trigonometric argument carrying a degree suffix is not silently
read as radians and stays grey. Two different inverse atoms, two different
radicands, a quotient radicand, degrees over the supported bounds, or a
difference no exact witness in the bounded set can separate all stay grey;
never sampled and never a float. Antiderivatives of these forms follow from
the same lane by exact differentiation, so
`int sin(x)^2 dx = x/2 - sin(2x)/4` is green and a wrong coefficient such as
`sin(2x)/3` is red with the exact point. Mixed identities that merely
rewrite a bare-`x` product stay grey; only derivatives and antiderivatives
of mixed forms are judged. A derivative claim is
self-contained: it is checked even as the first line, it does not supply
context to an algebra derivation, and it neither breaks nor carries an earlier
algebra error. A line that mixes a derivative with algebra or a limit is grey
rather than judged by two lanes.

A named function stated bare in a box is context for the lines under it,
exactly as a `given` is in a typed box. The first statement of a name
(`f(x) = ...`, and a bare `y = ...` or `A = ...` once a later line
differentiates it) is a premise, never marked right or wrong. Later lines
are judged against that statement alone: a derivative line (`f'(x)`,
`f''(x)`, `dy/dx`, `d^2y/dx^2`, `y'`, `A'`, `dA/dx`, with any parameter
letter) is expanded and handed to the derivative lane, a value line
(`f(2) = 5`, and composites such as an average rate
`(f(3) - f(1))/(3 - 1)`) to exact evaluation, a limit naming the function
to the limit lane, and an identity of two statements of one name to the
identity lane. A second statement equal to the first is a proved
rewriting; a provably different one that still names the parameter is
red with the exact point, while one that does not asks where the function
has that value. `f(x) = 5`, `f(x) = g(x)` and `f'(c) = 4` are read as the
equation they stand for, which starts a derivation of its own; `f'(x) = 4`
is read so when its derivative is already stated or the line under it
solves it, and as a claim about the whole derivative otherwise. A derivative line after a function with
no stated derivative is judged from the function itself, and a second
derivative is never proved from a wrong first one: it is carried from
the wrong line when it follows it, and recovered when it is right
against the function. Setting a stated derivative to zero
(`f'(x) = 0`, or the derivative written out) starts an ordinary
equation derivation, so the work under it is judged step by step by the
equation lane; jumping straight from `dA/dx = ...` to a solution skips
that step and stays grey. A tangent or linearisation line is judged
only when the box itself fixes the point, by an `f'(a)` line or by words
such as `tangent at x = 3:`; it is compared with the exact tangent of
the defined function at that point, carried from a wrong `f'(a)` value
when it uses that value. An integral definition
(`F(x) = int_0^x t^2 dt`) is context whose derivative is the integrand
at the bound, by the fundamental theorem. An initial value problem
(a stated `f'(x) = ...` and `f(a) = ...` with no function yet) judges
its final statement by differentiating it and by the stated value; a
wrong constant or a wrong derivative is red with the exact witness.
Lines owned by other lanes keep their owners: a bare `y = ...` or
`A = ...` with no differentiating line under it is still an equation, a
conic, a set or a probability claim exactly as before, and a name a
`given` line already defines stays with the givens lane, branch
restrictions included. Every verdict here names the defining lines it
used, and no function claim is ever cached without them.

Bounded calculus applications are checked exactly on explicit functions and
intervals. A tangent claim is written `tangent of f at x = a is y = mx + b`
(or `tangent to`). The function must be a polynomial or rational function in
`x`, `a` must be in its written domain, and the claimed right side must be
linear. The derivative is taken symbolically and evaluated exactly at `a`; a
wrong line is red with the exact slope and intercept. A point where the
function or its derivative is undefined, including a written hole or pole, is
grey rather than a zero slope.

Whole pages of working are followed line by line. A derivative chained
to a value (`f'(x) = 3x^2-3 = 0`) is judged as a derivative, then asks
where it is that value, so the critical points under it are proved or
red. Only points where the function has a value count: under
`f(x) = x^2 - 8ln(x)` the line `x = 2` is whole and `x = 2 or x = -2` still has
one to throw out. Likewise a name for a derivative (`v(t) = s'(t)`, `a(t) = v'(t) = 6t-12`,
`v = dh/dt = 40-10t`) is read as that derivative throughout the page.
A comparison at a point (`f''(1) = 6 > 0`) is judged against the exact
value there. The limit definition page (`f'(x) = lim_{h->0} ...` with
`= lim ...` continuations) is judged step by step exactly for rational
bodies. Two statements on one line (`y = u^3, u = 2x+1`) both stand,
so the chain rule through the named inside function is followed. The
mean value form `f'(c) = (f(b)-f(a))/(b-a)`, chained to its average
slope or not, and the linearisation formula `L(x) = f(a)+f'(a)(x-a)`
at a written point are judged as written. A solve line right after the
mean value form (`c = 1`, or several values) is judged point by point:
each named point must lie strictly between the two ends with the exact
derivative there equal to the average slope, so an endpoint, an outside
point or a wrong slope is red. The slope set equal to that average
(`3c^2 - 1 = 3`) is judged too, and the page may end on just the answers
inside the interval. Application claims on a page may name a
defined function (`f is increasing on ...`, `f(x) + 1 is ...`); the name
is then read with its definition's own words before judging. Shorthand
wordings of the same claims are read the same way, normalised into the
forms above before judging: the subject may be a bare name without its
auxiliary (`f increasing on ...`, `f has a local maximum of 2 at
x = -1`, `f(-1) = 2 is a local max`) or may be left out entirely when
exactly one function is defined on the page (`critical points at
x = ...`, `local max at x = ...`, `relative min at ...`, `max at
(-1, 2)`, `inflection point (0, 0)`, `point of inflection at x = ...`),
and with two or more definitions such a line stays grey. Intervals may
join with `and`, `or`, a comma, `U` or `∪`, `∞` reads as `inf`, and a
region may be written as inequalities (`concave up for x > 0`,
`increasing when x < -1 or x > 1`). A signed derivative is the
monotonicity or concavity claim for that region (`f'(x) < 0 on
(-1, 1)`, `f''(x) > 0 on (0, inf)`), so a true part of the full region
stays grey there with a point left out. Continuity and
differentiability at a point may be said or denied in words (`f is
continuous at x = 1`, `not differentiable at x = 0`): for a rational
function these are exactly the definedness of the function and of its
derivative, and for other bodies the limit lane's continuity verdict
at the point decides. An absolute extremum may state its interval on
the definition (`f(x) = ... on [a, b]`) or on its own line, and then
reads `absolute max = 2 at x = 2` or `abs max 2 at x = 2`. A
linearisation spelled out in numbers (`L(x) = 2 + (x-4)/4 at x = 4`)
is judged against the page's one other function by its exact value
and slope there, and `tangent line at x = ...:` reads as the tangent
prefix above. An `area =`, `A =` or `average value = ... int ... dx =
value` chain judges the integral it spells out. None of these shapes
reads ordinary prose: a line is taken only when its whole tail is a
point, a list of points, intervals or inequalities in the forms
above, so sentences stay unmarked in a typed box.

A monotonicity claim is written `<f> increases on <inequality>` or
`decreases on <inequality>`, with the interval as exact rational inequalities
(`x > 2`, `2 < x < 5`, `x < 0 or x > 0`), as interval notation (`(1, inf)`,
`(-inf, -1) or (1, inf)`, `[0, inf)`), or `all real x`. The derivative's
sign regions are built from exact rational roots of its numerator, denominator
and every written exclusion; a real root that is irrational refuses the claim,
so no interval is guessed. A critical endpoint may be written open or closed.
A claim that includes a point with the wrong sign, or spans a domain hole, is
red with that exact point; a claim that omits part of the complete region is
true as far as it goes, so it stays grey and names a point it leaves out. A function whose derivative is identically
zero is grey: strict and non-strict monotonicity cannot be distinguished.

A concavity claim is written `<f> is concave up|down on <interval>` (or
`when <inequality>`). The exact sign of the second derivative is built the
same way as a monotonic region, from exact rational roots. A claimed point
with the opposite sign, or where the function is not defined, is red with
that exact point; a region left out of the claim keeps it grey, with a
point it leaves out. A zero of the second derivative is a boundary convention,
never a witness either way, so `x^4` is concave up on the whole line. A
function whose second derivative is identically zero stays grey.

Inflection points are written `<f> has an inflection point at x = a` (or
several points). The complete exact set is every rational root of the
second derivative where the function is defined and the second derivative
changes sign there, decided by root multiplicity. A named point with no
sign change is red, a missing inflection point keeps the line grey, and a point where
the function is not defined stays grey. Critical points are written
`<f> has critical points at x = ...`. The complete exact set is every
rational root of the derivative where the function is defined, plus every
point where the function is defined but the derivative is not; a hole is
never critical. An extra point is red; a missing one keeps the line grey.
An irrational root on any boundary refuses the list rather than guessing.

Local extrema are written `<f> has a minimum|maximum at x = a` (optionally
`local`). The derivative must be exactly zero at `a`; a nonzero derivative is
red with its exact slope. The sign on each side is decided by the multiplicity
of the root, not by sampling: an odd multiplicity changes sign and gives the
claimed extremum, an even multiplicity is red as no extremum. A point where
the function or its derivative is undefined is grey.

Absolute extrema are written `<f> on [a, b] has maximum|minimum value at
x = c` with exact rational endpoints. The checker requires the function to be
defined on the whole closed interval, enumerates the endpoints and every
exact critical point inside it, evaluates exactly, and compares the claimed
value and point. A pole, a degenerate interval, or a real critical point with
an irrational coordinate refuses the claim; a wrong value is red with the
exact extremum, and a right value at a point that does not attain it is red
with the exact value there. A claimed point outside `[a, b]` is red even when
the function happens to take the same value there. Word problems, objective functions that are not
written, non-differentiable pieces, radicals and trigonometric or exponential
functions are outside this lane and stay grey. These claims are
self-contained: they are checked even as the first line, they neither supply
nor break algebra context, and no line is judged by two lanes.

Implicit differentiation, related rates, differentials and logarithmic
differentiation are checked as derivations in `implicit.rs`. A page is split
into exercises: each differentiated line (`dy/dx`, `y'`, `dV/dt`, `dx`,
`ln(y) = …`) is tied to the relation above it that it differentiates, so two
exercises in one box, or two relations written first, never mix. A lone
relation, a page with an integral on it and a plain function the
one-variable lanes read (`y = x^3`, `dy/dx = 3x^2`) keep their own lanes.

Each derivative is its own unknown. The relation is differentiated exactly
into one linear form in those unknowns, over polynomials and rational
functions with `π`, `e`, roots, sines, cosines, logarithms and written powers
kept as exact symbols. A line is green when it is a nonzero multiple of that
form modulo the relation, so a solved form (`dy/dx = -x/y`) and any scaling
of it both hold. Solving for the rate on the circle is green, because the
points it loses have no rate; where a point of the relation really is lost
(`y^2 = x^3` at the origin) the line is yellow. Taking logarithms is yellow
where a side can be negative, and green for `y = x^x`, which cannot.

Stated numbers are context: `(3, 4)`, `x = 3`, `dr/dt = 2`, `dx = 0.1`, only
for the lines under them. A value under them is green or red by exact
substitution, as is a value for a letter once the others are known. A
decimal within a last place of the exact value may be a rounded one and
stays grey, as does `3.14` worked in for `π`. Numbers put in that the page
never states (`100 = 4π(25) dr/dt`) are taken as written and the lines under
them are worked from them.

The algebra beside a derivation is followed too: putting one equation into
another (`V = π h^3/12` from `V = π r^2 h/3` and `r = h/2`), solving for a
letter (`y^2 = 16`, `y = ±4`), and setting the rate to a number (`y = 2x` for
a level tangent). The set-up above a plain function, as in an optimisation
question, is read here and the function by its own lane.

A wrong line is red only with a witness: an exact point of the relation, the
differing exact values, or, when roots or angles leave no handy point,
several points of the relation trapped by a sign change at which outward
rounded bounds keep the two rates apart (`implicit/bounds.rs`). Without one it
is grey. Second implicit derivatives and base-ten logarithms are not read.

Exact integration checking covers three written claims. An antiderivative is
`int f dx = F` or `∫ f dx = F`; it is proven by differentiating `F` exactly
and comparing the result with `f`. A constant offset therefore never makes a
correct answer wrong. A trailing `+ C` (or `+ c`) is recorded as the whole
family only when the primitive is proven defined everywhere the integrand
is; a `C` anywhere else stays grey rather than being silently dropped.
`ln|x| + C` for `1/x` is green, and `-1/x + C` for `1/x^2` is green because
the primitive has the same pole. `ln(x) + C` for `1/x` stays grey, because
each interval carries its own constant and the primitive is undefined for
`x < 0` where the integrand is defined. The same primitive without `+ C` is
accepted on its written domain. Chain-rule antiderivatives are proven by
the same differentiation, so `int 2x/(x^2+1) dx = ln(x^2+1) + C`,
`int x cos(x^2) dx = sin(x^2)/2 + C`, `int x e^(x^2) dx = e^(x^2)/2 + C`,
`int sin(2x+1) dx = -cos(2x+1)/2 + C` and the absolute-value primitive
`int |x| dx = x|x|/2 + C` are green. A definite integral is
`int_a^b f dx = value` with exact bounds and value (rationals or exact
constants in `e`, `pi`, `ln` and roots), or the same
bounds written immediately attached with whitespace before the integrand,
as in `∫0^1 f dx`: glued or otherwise ambiguous attached bounds stay grey
rather than being read as an antiderivative integrand. A definite value is
proven by an exact antiderivative and by the integrand's continuity across the
interval; if either is unproven the claim stays grey. The antiderivative is
searched for by the usual methods (the table, substitution, parts, powers of
sine and cosine, a quadratic underneath, a half disc, growing waves), and
whatever is found counts only once differentiating it gives the integrand back.
Continuity is proven with interval arithmetic that rounds outwards, never by
sampling points. An absolute value is split where its inside changes sign, so
its kink does not block the fundamental theorem. So
`int_0^(pi/4) sec(x)^2 dx = 1`, `int_0^4 sqrt(x) dx = 16/3`,
`int_0^(pi/2) x cos(x) dx = pi/2 - 1` and `int_(-1)^2 |x| dx = 5/2` are green.
The checked value is `F(b) - F(a)`, so reversed bounds are signed and equal
bounds are zero. Bounds may also be written `\int_{a}^{b}`, and the variable may
be any letter that matches its `d`. A decimal that is the exact value rounded
stays grey: it is neither exact nor wrong.

An average value `1/(b-a) int_a^b f dx = value`, or
`average value of f on [a,b] = value`, is checked the same way. An area claim is
`area under f from a to b = value`; it is the positive area, never the signed
integral, and is checked only when the integrand has one proven sign on the
interval. If the integrand is proven to grow without bound inside the interval,
no value can be right, and the claim is wrong with that point named. Any other
hole or undefined point makes the claim grey: the fundamental theorem is never
applied across one, and cancellation never erases a singularity. Bounds or
values that are not exact constants and sign-changing area integrands stay
grey. Integration claims are
self-contained and are never judged by another lane.

One value may be carried down the page by equals signs. A bare question
line such as `lim_{x->3} (x^2-9)/(x-3)`, `d/dx (x^2 + 3x)`,
`int (x^2 + 1) dx` or `3 + 4*2` is context, never marked right, and each
following `= ...` line is judged against that question, not only against
its neighbour, so one wrong line does not turn later correct lines red:
the usual wrong, carried and recovered states apply. A chain in one
line, `a = b = c`, is green only when every link is proven, red when any
link is proven false, and grey otherwise. An operator may stand on both
sides: limit against limit, integral against integral with the same
bounds, a derivative against a sum of derivatives, and constant
multiples pulled out, as in `d/dx (x^2 + 3x) = d/dx (x^2) + d/dx (3x)`.
A limit link is judged by the limit lane on each side, so
`lim (x^2-9)/(x-3) = lim (x+3)` is true although the functions differ at
3; this is also how a L'Hôpital step is judged, and if either limit is
beyond the lane the step stays grey. Definite integrals may evaluate
through `[F(x)]_a^b` or `F(x)|_a^b` in the reader's and typed spellings,
including the sized `\big|` forms; the brackets are judged by the same
antiderivative and bounds rules as a definite claim. Worked
u-substitution is context: `u = ...` is never marked, `du = ... dx` is
judged against its definition, and integrals in the new variable, with
changed definite bounds or a pulled-out constant, are judged by reading
them back through the definition. The two integrands may hold roots,
exponentials, logarithms and trigonometric functions: they are compared
exactly, never by sampling. A `=` line whose question is unknown
or grey stays grey, and an unrelated line in between ends the chain.
Every link is handed to the existing limit, derivative, integral,
identity and arithmetic lanes; nothing is sampled or floated.

Exact improper-integral checking is the separate lane for an infinite endpoint
or an integrand pole. A claim is `int_a^b f dx = value`, `int_a^b f dx converges`
or `int_a^b f dx diverges`, with `a` and `b` exact rationals or signed infinity.
The integrand must be rational over a monomial denominator, with no other
written exclusion. With exactly one infinite end, an everywhere-defined
non-rational integrand is also judged: a candidate antiderivative is proved
by exact differentiation (a missing constant factor is read off the exact
derivative evidence and re-proved), and each end is measured by its exact
limit through the limit lane, so `int_0^inf e^(-x) dx = 1` is green and a
divergent exponential tail is red against any finite value. An oscillating
limit at infinity or an irrational value stays grey. The interval is split at every infinite endpoint and at
`x = 0`; each piece is measured by its own exact one-sided primitive limit. Any
divergent piece makes the whole integral divergent, so two divergent pieces
are never cancelled into a principal value. Reversed bounds negate the exact
value, and a zero-width interval at a pole stays grey rather than erasing the
singularity. Power-law tails are exact: `int_1^inf 1/x^p dx` has the exact
value `1/(p-1)` for integer `p > 1` and diverges for `p <= 1`. Endpoint poles
such as `int_0^1 1/x^2 dx` diverge, while removable written holes such as
`0/x` or `x/x` keep their exact limiting value. Every claimed `converges`,
`diverges` or finite value is compared with that verdict; a divergence is never
presented as a finite number. A claim of `= inf` or `= -inf` is green
exactly when the primitive's dominant end term proves divergence to
that sign, so `int_0^1 1/x dx = inf` is green; where the direction is
not proven (a transcendental primitive with no dominant term, or
divergence at both ends) the signed claim stays grey.

Grey boundary: fractional endpoint powers such as `1/sqrt(x)` need a
half-integer primitive the tree does not represent; non-monomial
denominators, partial fractions, integrals no exact antiderivative lane
proves, bounds or values that are not exact constants, `DNE` and approximate
notation stay grey in this lane. A finite `1/x` interval without a pole is
proper and belongs to the integration lane, where `ln|x|` is its primitive.
This lane is self-contained and no line is judged by two lanes.

Exact sequence and series checking covers finite sums, infinite series and
sequence limits. A finite sum is `sum_{n=a}^b f = value` with integer bounds
and at most 10,000 terms; every index is evaluated exactly, so a wrong value is
red with the exact sum, while a reversed bound, an undefined term or a
non-rational claimed value stays grey. A symbolic closed form is
`sum_{i=a}^b f(i) = F(b)`: a fixed integer start `a`, an index `i`, a
variable upper bound `b`, a term that is a polynomial in `i` with rational
coefficients and a claimed form that is a polynomial in `b` with rational
coefficients, both of degree at most 8. The claim is proven by exact
polynomial identity — the empty sum `F(a - 1)` is exactly zero and
`F(k) - F(k - 1)` is exactly `f(k)` — never by sampling, so
`sum_{k=1}^n k^2 = n(n+1)(2n+1)/6` and
`sum_{k=2}^n k = n(n+1)/2 - 1` are green. A wrong coefficient or a missing
empty-sum offset is red with one exact integer upper bound and both exact
values: `sum_{k=1}^n k = n(n-1)/2` is red at `n = 1`, and
`sum_{k=2}^n k = n(n+1)/2` is red at `n = 2`. A variable lower bound, a
factorial or otherwise non-polynomial term, a non-polynomial claimed form
such as `2^n`, a different free letter on the two sides, a sum whose bound
letter is also its index, and a degree over 8 stay grey. The index and the
bound are single letters other than `x`, the parser's variable, and `e`,
Euler's number; a letter a unit name owns, such as `m`, is read by the unit
lane before this one and so stays grey. A claimed form that does not mention
the bound is still a constant polynomial in it, so `sum_{k=1}^n k = 15` is
red at `n = 1` as an identity claim, never read as solving for `n`. The
numeric finite-sum lane binds any admissible index letter inside the term by
the same rule, as in `sum_{k=1}^{10} k = 55`, and sums exactly over its range;
an index or bound letter `e` is Euler's number, never the summation index,
so `sum_{e=1}^{10} e = 55` stays grey, and a literal `x` in the summand still
refuses the lane. A series sum is
`sum_{i=a}^inf f = value` over any admissible index letter, as in
`sum_{k=0}^inf (1/2)^k = 2`; it is proven only for the geometric family
`c*r^n` with rational `c`, `r` and `|r| < 1`, whose exact sum is
`c*r^a/(1-r)`. A convergence claim is
`sum_{n=a}^inf f converges`, `converges absolutely`, `converges conditionally`
or `diverges`. Provable verdicts come from that geometric family, the p-series
`1/n^p` with integer `p >= 1` (convergent for `p > 1`, divergent for `p = 1`),
the canonical alternating p-series `(-1)^(n+1)/n^p` or `(-1)^n/n^p`
(conditionally convergent for `p = 1`, absolutely convergent for `p > 1`),
the exact ratio test, or the term test, which can prove only divergence from
an exact nonzero or infinite limit. The ratio test covers a rational function
times a geometric factor with a rational ratio, such as `n^2/2^n` or
`2^n/n`: the shifted ratio `a_{n+1}/a_n` is formed by exact polynomial
shifting and its limit at infinity is taken exactly, so below 1 proves
absolute convergence and above 1 proves divergence. A ratio limit of exactly
1 proves nothing and stays grey unless another rule above proves the verdict,
so a shifted p-series such as `1/(n+1)^2` stays grey. The telescoping family
`c/((n+d)(n+d+k))` for an exact rational shift `d` and a positive integer
step `k` at most 16 is proven by exact partial-sum algebra: with
`G(n) = (c/k)(1/(n+d) + ... + 1/(n+d+k-1))` the identity
`a_n = G(n) - G(n+1)` is verified exactly, the endpoint limit of `G` is 0,
and the sum is `G(a)`, as in `sum_{n=1}^inf 1/(n(n+1)) = 1`. A sequence claim
is `sequence f converges to value`, `sequence f converges` or
`sequence f diverges`, using the exact rational or geometric limit. A valid
convergence proof never supplies a guessed sum: when convergence is proven
but the exact sum is not representable, as for `1/n^2`, `n^2/2^n` or the
alternating `1/n`, the line stays grey. Partial sums are never evidence.
Within the supported rational-times-geometric family a root test adds no
coverage: the `n`-th root of an eventually nonzero rational factor tends to
1, so the exact root limit is the same geometric magnitude. Comparison,
integral and other root tests, general rational terms with a zero term
limit, unknown closed forms, and irrational or unrepresentable values stay
grey. A finite hole at an index at or after the start makes the
written series undefined and grey rather than silently judged on its tail.
These claims are self-contained and no line is judged by two lanes.

A sequence nth-term claim is judged against sequence context stated in the
same box or question, never across boxes. A claim is a subscript line with a
one-letter name other than `x`: a general claim `a_n = F(n)`, whose index is
one letter other than `x` and `e` (braces around the subscript are allowed),
or a point claim `a_m = value` at one integer index `m`. Context takes four
forms. A listed start is a line of comma-separated exact rationals, as in
`2, 5, 8, 11`, whose first listed value is the first term. A stated term is a
point line `a_s = value`; stated terms at index 0 or 1 together with the
common difference line `d = value` state an arithmetic sequence, and together
with the ratio line `r = value`, with `r` nonzero, state a geometric one. A
`given a(p) = body` definition with parameter `p` states the general term
directly when the body is an exact polynomial or geometric form in `p`. Every
context source in the box must state the same exact general term: disagreement
between sources is conflicting context and every dependent claim stays grey.
A listed start states a general term only when the whole list fits one family
exactly, every difference equal or every ratio equal with all terms nonzero;
a two-term list that fits both families with different continuations states
no general term, and a constant list states the constant term. A list that
fits neither family states no general term, and the checker never guesses a
pattern from it. A general claim is green only on exact identity with the
stated general term, polynomial coefficients compared exactly or the
geometric coefficient and ratio compared exactly, never on matching the
listed points alone. A wrong general claim is red at the first exact index
from the sequence start where the written and stated values differ, with
both values: after `2, 5, 8, 11`, `a_n = 3n` is red at `n = 1`, where the
stated term is 2 and the written value is 3. A difference of two polynomials
is searched only over enough consecutive indices to guarantee a differing
point, and any other exact form is judged only when one exact differing
index is found; without a proven identity or a witness the claim stays grey.
A point claim is judged by exact substitution: the term comes from a stated
term at that index, from its listed position, or from the stated general
term evaluated exactly at that index, and a wrong value is red with the
index and both values. An index the context does not decide stays grey.
Stated-term, `d` and `r` lines are dual: judged when context from other lines
decides them, otherwise they are unmarked context, and a listed start is
always unmarked context. Recursive forms naming an earlier term, an index
letter `x` or `e`, a literal `x` in the formula, a stated ratio of 0, a term
undefined at the written index, and values past the exact bounds stay grey.

Exact Taylor and power-series checking covers finite Taylor/Maclaurin
polynomials and a bounded set of power series. A Taylor claim is
`taylor f(x) at a degree k = P(x)`; a Maclaurin claim is
`maclaurin f(x) degree k = P(x)`. The center must be an exact rational, the
degree an integer from 0 through 12, and every coefficient is computed from
the exact derivatives of the written function, never from a sampled value.
Supported functions are polynomials and rational functions at a rational
center where they are defined, and the documented Maclaurin families `e^x`,
`sin(x)`, `cos(x)`, `ln(1+x)`, `1/(1-x)` and `1/(1+x)` at center 0, each also
at an affine-scaled argument with a nonzero exact rational scale: `e^(2x)`,
`sin(2x)`, `cos(x/2)`, `ln(1+2x)` and `1/(1-2x)` scale the power-`p`
coefficient by the scale's `p`-th power exactly, so
`maclaurin sin(2x) degree 3 = 2x - 4x^3/3` is proven. The claimed polynomial is
expanded and compared coefficient by coefficient; a wrong coefficient, an
omitted factorial or a changed center is red with the exact coefficient. A
Taylor line asserts only the finite polynomial, not equality with the original
function; an equality-with-function, remainder or error-bound claim stays
grey. A nonzero center for an exponential, trigonometric or logarithmic family
would need an exact transcendental value, so it stays grey, as do a shifted
argument such as `sin(2x+1)`, an unsupported function, an irrational center
and an undefined center.

A power-series radius is written `power series for f(x) has radius R`.
Supported radii are exact: a polynomial or `e^(ax)`, `sin(ax)` or `cos(ax)`
has infinite radius for any nonzero rational scale `a`, while `ln(1+ax)`,
`1/(1-ax)` and `1/(1+ax)` have radius `1/|a|`, so
`power series for ln(1+2x) has radius 1/2` is proven. The radius is checked
separately from endpoint behavior. An endpoint is written
`power series for f(x) converges at x = a`, `converges absolutely`,
`converges conditionally` or `diverges at x = a`, and is judged only at the
finite boundary (`x = 1/a` or `x = -1/a` for a scaled family, `x = 1` or
`x = -1` at unit scale). For `ln(1+ax)`, `x = 1/a` is conditionally convergent
and `x = -1/a` is divergent; the geometric series diverge at both endpoints.
An entire series has no finite endpoint, so such a claim is grey. Unknown
radii, endpoints or functions stay grey; no decimal is substituted for an
exact radius or endpoint.

Exact trigonometric checking covers values and identities of `sin`, `cos`,
`tan`, `sec`, `csc` and `cot`. A value claim such as `sin(pi/6) = 1/2` is
evaluated at an exact special angle: the angle may be written in radians or
degrees, and it must be a multiple of `pi/6` or `pi/4` up to a small bound
(with any number of full turns allowed). Values live in the exact field
`Q(sqrt(2), sqrt(3))`, so `sin(pi/4) = sqrt(2)/2` and `cos(pi/6) = sqrt(3)/2`
are proven without a float. A rational value may also be written as a
terminating decimal, as in `sin(pi/6) = 0.5`. An angle outside the special set
or a decimal claimed against an irrational exact value stays grey; it is never
rounded and never called wrong. `tan(pi/2)`, `sec(90°)` and the other
undefined special angles are grey, not red.

Inverse trigonometric values use the principal branches. `asin`, `arcsin`,
`acos`, `arccos`, `atan` and `arctan` name the inverse functions directly,
and `sin^-1(`, `cos^-1(`, `tan^-1(` with the superscript `⁻¹` form mean the
same; `sin(x)^-1` keeps its reciprocal reading because the marker follows
the argument, not the name. An inverse value is compared only when its
argument is an exact special sine, cosine or tangent: `asin(1/2) = pi/6`,
`acos(1/2) = pi/3` and `atan(1) = pi/4` are green, and `asin(1/2) = pi/3` is
red with the two exact angles. A non-special argument such as `asin(1/3)`,
an undefined input such as `asin(2)`, or a bare radian amount such as
`asin(1/2) = 30` has no exact proof either way and stays grey. A bare
number is never read as radians, and an inverse value is not compared in
degrees: `asin(1/2) = 30°` stays grey even though forward values such as
`sin(30°) = 1/2` accept degrees.

An identity claim rewrites both sides into exact rational functions of
`sin t` and `cos t` for the same argument. Supported arguments are `x`, a
small integer multiple (`2x`, `3x`), and `x` plus a special offset
(`x + pi/2`, `x + pi`); no other argument is inferred. The two sides are
compared by cross-multiplying the exact trigonometric polynomials and
cancelling the Pythagorean relation `sin² t + cos² t = 1`; no angle is
sampled and no float is evidence. Thus `sin(x)^2 + cos(x)^2 = 1`,
`1 - cos(x)^2 = sin(x)^2`, `sin(2x) = 2sin(x)cos(x)`,
`cos(x + pi) = -cos(x)`, `tan(x) = sin(x)/cos(x)` and `1 + tan(x)^2 = sec(x)^2`
are proven. A rewrite that changes only the written domain, such as
`sin(x)/sin(x) = 1` or `tan(x)cos(x) = sin(x)`, is yellow with the exact
angle where one side is undefined, naming the side that is undefined
there; the checker never calls it identical, and never red, because the
sides agree wherever both are defined. A domain-only rewrite with no
exact angle where exactly one side is undefined stays grey, never yellow
on the equality proof alone. A false identity is red only when both
sides carry trigonometric structure, or one side is constant and the other has
at least two trigonometric terms; it then names an exact special angle where
both sides are defined and differ (`sin(x)=cos(x)` is red at `x = 0`). A
single trigonometric term equal to a constant, such as `sin(x) = 1/2` or
`tan(x) = 1`, is an equation, not an identity claim, and stays grey.

A two-angle identity rewrites both sides into exact rational functions of
`sin x`, `cos x`, `sin y` and `cos y`. The shared parser accepts one
variable only, so this lane reads its own bounded expressions in `x` and
`y`. Supported arguments are `x` and `y` with the same bounds as above (a
small integer multiple and a special offset), and `x + y` or `x - y` with
unit coefficients and no offset, in either order and with either sign. A
sum or difference atom is expanded with the exact sum rules into the four
symbols, each angle is reduced with `sin² + cos² = 1` separately, and the
sides are compared by cross-multiplication; no angle is sampled and no
float is evidence. Thus `sin(x + y) = sin(x)cos(y) + cos(x)sin(y)`,
`sin(x - y) = sin(x)cos(y) - cos(x)sin(y)`,
`cos(x + y) = cos(x)cos(y) - sin(x)sin(y)`, and the tangent sum identity
`tan(x + y) = (sin(x)cos(y) + cos(x)sin(y))/(cos(x)cos(y) - sin(x)sin(y))`
on its written domain are proven. The written denominators are tracked
exactly as in one angle: an identity is green only when the denominators
are proportional, and a rewrite that only changes the written domain, such
as `(sin(x + y)cos(y))/cos(y) = sin(x + y)`, is yellow with the exact pair of
special angles where one side is undefined and the other is defined. The
tangent form written with tangent atoms,
`tan(x + y) = (tan(x) + tan(y))/(1 - tan(x)tan(y))`, narrows that domain:
its right side is undefined at `x = pi/6`, `y = pi/2`, where `tan(x + y)`
is defined, so it is yellow at that pair, mirroring `tan(x)cos(x) = sin(x)`
in one angle. A false identity is red only with an exact pair of special
angles where both sides are defined and differ, as the sign swap
`sin(x - y) = sin(x)cos(y) + cos(x)sin(y)` is red at `x = 0`, `y = pi/6`.
Three or more angles, any other argument (such as `x + 2y`, `2x + 2y` or
`x + y + pi/2`), a bare `x` or `y` polynomial term mixed into the identity,
and a false identity with no exact special-angle pair witness stay grey,
never red on appearance, and a single sum term against a constant remains
an equation rather than an identity claim.

Bounded trigonometric equations are solved exactly on an explicit finite
interval. A line such as `sin(x) = 1/2 for 0 <= x <= 2pi` is a premise, and the
next line must repeat it or claim the complete finite solution set as
`x = angle` or an `or` list of such equalities. The equation body must be
`sin`, `cos` or `tan` of `x`; the claimed value and the interval endpoints must
be exact special angles in the same unit as the argument. Radian angles are
written as whole multiples of `pi` (`pi/6`, `5pi/6`) and degree angles carry a
degree suffix (`30°`, `150°`); a bare radian amount such as `2` is not an exact
multiple of `pi` and is grey, never approximated. The checker takes the exact
base angles where the function attains the claimed value and adds whole
periods (`2pi` for sine and cosine, `pi` for tangent) that land inside the
interval. Endpoint inclusion is part of the set, and a tangent pole is not a
solution. A claim that adds a non-solution or crosses the
unit boundary is red with the exact extra angle. A claim that only omits
solutions — a lost period on a wider interval included — is grey as
incomplete, never red, because every angle written is a true solution. Mixed units, a
non-special value such as `sin(x) = 1/3`, a non-linear argument such as
`sin(2x)`, other trigonometric functions such as `sec`, an equation without
`for <interval>`, a reversed or variable endpoint, any general periodic family
such as `x = pi/4 + kpi`, and an interval with more than 128 solutions stay
grey. General families are refused because their parameter restrictions and
equivalence are not represented, and no inverse-trigonometric rule is used
here, so no principal range is ever substituted for a global inverse. The
bounded exercise is self-contained: it neither supplies nor breaks an algebra
derivation, it keeps its own first-mistake root, and it ends when any other
kind of claim is written between the equation and its solution set.

Trigonometric equations outside that bounded lane are not solved. Arguments
that are not linear with a supported multiple or special offset
(`sin(x^2)`, `sin(x + 1)`, `cos(x/2)`), an irrational or non-special solution,
and any form that mixes trigonometric terms with algebra, a limit or a
derivative stay grey. A trig claim is
self-contained: it is checked even as the first line, it does not supply
context to an algebra derivation, and it neither breaks nor carries an earlier
algebra error. A yellow identity is self-contained in the same way.

Exact numeric derivations cover arithmetic without a variable: integers,
fractions, terminating decimals, percentages and ratios. A line such as
`1/2 + 1/4 = 3/4` is compared by its exact value, not by solving an equation
with no variable; `=` is exact equality. Ratios compare as exact fractions, so
`2:3 = 4:6` holds and `3:4 = 0.75` is refused because a ratio and a scalar are
different forms. Percentages are exact: `12.5% = 1/8`.

A rounded line uses `≈` and writes the approximation as a plain decimal. The
written decimal places define the precision, and the rule is round to nearest
with a tie going away from zero. Thus `1/3 ≈ 0.333` and `1/8 ≈ 0.13` are
proven; `1/3 ≈ 0.334` is wrong with the exact sides `1/3` and `167/500`;
`1/3 ≈ 1/3` stays grey because no decimal states a precision. At most one `≈`
is accepted per line. A rounded line is valid evidence for its own claim, but
it cannot supply exact context to a later exact line: the next line stays
grey. Repeating decimals or expressions such as `1/3 ≈ 1 ÷ 3` do not define
precision and stay grey.

A wrong numeric claim reports its two exact sides, for example `1/2 ≠ 3/5`.
Undefined operations, bare integer tautologies that belong to the equation
solver, mixing a numeric claim with a variable equation, and forms outside this
arithmetic stay grey. Numeric checking changes verdict meaning, so cached
reader results use a new checker version.

Exact radical and exponential checking is deliberately bounded. One radical
term may be isolated against a linear polynomial rest on either side, so
`sqrt(x) + 1 = 2` compares as `x = 1` and `2*sqrt(x+1) + 1 = 7` as `x = 8`;
two different radicands square against each other only when the polynomial
rests already agree. Squaring is followed by an exact domain and
sign check, so an extraneous root such as `x = 0` in `sqrt(x+1) = x-1` is
removed. A parenthesized constant exponent with denominator two desugars
through the principal square root, so `x^(1/2) = 2` compares as `x = 4` and
`x^(3/2) = 8` as `x = 4`, with the square root's domain kept; an exponent
that reduces to an integer stays an integer power. A bare decimal exponent
such as `x^0.5` and every other denominator stay grey. Written exponents must have a positive constant base other than 1 and
a linear exponent; `2^x = 8` and `4^x = 8` are exact. One power term may also carry a constant coefficient and offset, so
`2^x + 1 = 9` compares as `x = 3` and `2^x - 1 = 7` as `x = 3`; same-base
powers whose exponents differ by a constant fold exactly, as in
`2^x + 2^(x+1) = 12`. The offset must cancel to a constant and that constant
over the coefficient must be an exact rational power of the base here; the
solver below takes the rest. A compound exponent is written in parentheses, as in `2^(x+1)`;
arithmetic outside the parentheses is not parsed as part of the exponent,
and layouts outside the bounded solver stay grey. A logarithm must have a
positive constant base other than 1 and a linear or quadratic argument; its
domain is checked at every candidate root, so
`log_2(x) = log_2(x^2)` keeps only `x = 1`. Same-base logarithm sums and
differences combine into one product of argument powers, so
`log_2(x+3) + log_2(x-1) = 5` compares as `x = 5`, with every argument
required positive at the candidate; mixed bases stay grey. Irrational values, negative or
undefined domains, zero powers of a variable, nested radicals, variable bases, and any other shape are refused rather
than approximated. Because the exact value at
a candidate may be irrational, only equations whose candidates are rational
and whose domains are decidable by rational arithmetic are proven.

An equation these lanes leave is solved by factoring when it has an
exponential or a logarithm. A power of `e` is never zero, so
`(1-x)e^(-x) = 0` gives `x = 1`. Terms with one shared polynomial factor
split, so `2x ln(x) + x = 0` gives `x = e^(-1/2)` and not `x = 0`, where the
logarithm has no value. `e^x = 5` gives `x = ln(5)`, and a quadratic in `e^x`
or `ln(x)` is solved when its roots are rational. Each root is exact, as a
polynomial's root or a closed value. Two closed values are equal only when
they have one symbolic form, and a written root is red only when interval
arithmetic proves it is none of the true ones. A decimal that rounds to a
root is grey as rounded.

An equation with one square root, above or below a line, is read over that
root as `(a + b sqrt(u))/d`, with `a`, `b`, `d` and `u` polynomials. Its
candidates are the shared roots of `a` and `b` and the roots of `a^2 - b^2 u`,
rational or `p + q sqrt(n)`. Interval arithmetic settles the sign at each one
and whether the line has a value there; if it cannot, the line stays grey. So
`1 - 1/sqrt(x) = 0` gives `x = 1`, `(4-2x^2)/sqrt(4-x^2) = 0` gives both square
roots of 2 and not `x = 2`, and `x/sqrt(x^2+1) = 1/2` gives only the positive
root. An equation with two different roots is left to the lanes above. Under
a polynomial of any degree, a written `p + q sqrt(n)` is tried by its least
polynomial, and the list is whole when it counts every real root.

Squaring both sides, clearing a fraction or joining logarithms can let in a
root the equation above does not have, as `x + 2 = x^2` does under
`sqrt(x + 2) = x`. That step is grey and says to try each answer. So is the
full list of answers to the squared equation. A lone answer that fails the
first equation is red.

Exact inequality checking covers one variable with rational interval
boundaries: linear inequalities, chained comparisons such as `1 < x <= 3`,
`or` unions, and polynomial inequalities whose boundary roots are all rational.
`!=` and `≠` compare as the exact complement of the equality roots, so
`x != 2` is `x < 2 or x > 2` and `x^2 != 4` excludes both `2` and `-2`; a
not-equal boundary that is irrational, such as in `x^2 != 2`, stays grey,
because not-equal is outside the exact-root slice below.
Top-level `and` intersects supported inequalities, so `x < 1 and x > 0` is
`0 < x < 1` and `and` binds tighter than `or`. Equality and inequality
conjuncts never mix in one `and`, and mixed equation/inequality steps stay
grey. Strictness and endpoints are compared exactly, so `x < 2` and `x <= 2` differ at
`x = 2`. Mixed equation/inequality steps and any input outside this slice stay
grey. Typed inequality paragraphs join the same derivation chain as typed
equations.

Exact quadratic roots are read as `a + b*sqrt(d)` with a square-free integer
radicand `d` and rational `a` and `b`, in the written forms this slice reads:
`sqrt(8)/2`, `2^(1/2)` and `sqrt(2)` are one value, and so are `sqrt(1/2)`,
`1/sqrt(2)` and `sqrt(2)/2`. Comparisons and ordering use exact rational
arithmetic, never a rounded decimal: `sqrt(2) = 1.414` is red with both exact
values, and `sqrt(2) < 3/2` is green. A written radical that reduces to a
rational is still judged exactly, so `sqrt(2)/sqrt(2) = 1`, `sqrt(2)^2 = 2` and
`sqrt(4) = 2` are green; a claim with no radical at all belongs to the exact
numeric lane. Equality between two single-radicand values is decidable even
when their radicands differ (distinct square-free radicands above one are
independent over the rationals), so `sqrt(50) = 2sqrt(5)` is red with both
exact values (`5√2` and `2√5`), and the same decision negated judges
`sqrt(2) != sqrt(3)`. An ordering between different radicands is not decided
here. A sum of two different radicands, such as `sqrt(2) + sqrt(3) = sqrt(5)`,
a radicand above the supported bound, a written union of two constant claims
and an equality chain of them are outside this slice and stay grey, never
right. A power of a radical is read up to the eighth power.

An exact constant claim with no variable is a self-contained exercise,
judged on its own exact values like a radical claim: it neither supplies
nor breaks algebra context around it. A written fractional power of a
constant whose exact value is rational folds to that rational at parse
time, so `8^(1/3) = 2`, `16^(1/4) = 2` and `27^(2/3) = 9` are green and a
wrong twin such as `8^(1/3) = 3` is red with the exact values `2` and `3`;
a fractional power whose value is irrational, and any fractional power of
a variable beyond the half powers, keep their refusal and stay grey.
Constant logarithms fold through the same exact folding the derivative
lane uses, so `ln(2) + ln(3) = ln(6)`, `2ln(2) + ln(3) = ln(12)` and
`ln(4) = 2ln(2)` are green, `ln(2) = 0.693` is red with the exact sides
`ln(2)` and `693/1000`, and a written-base claim whose value is its exact
power, such as `log_10(100) = 2`, is compared as that rational. A product
of logarithms and an ordering between logarithms stay grey. A polynomial
in `pi` with exact rational coefficients is compared coefficient by
coefficient, so `pi*3^2 = 9pi` and `pi*2^2*5 = 20pi` are green and a
differing coefficient is red with both exact forms; `pi` is never replaced
by a decimal, and an ordering that would need a bound on `pi` stays grey.
`sqrt(x^2) = x` holds only for `x >= 0`, a side condition no lane here can
state, so it stays grey by name and is never green unconditionally. Any
other exact constant claim outside these forms is grey as an unsupported
constant claim, never compared by solution sets against itself.

Exact complex arithmetic covers single equality claims over the rationals
with the imaginary unit `i`. Each side is read as an exact value `a + bi`
with rational `a` and `b`, built from integers, fractions and terminating
decimals with `+`, `-`, `*`, `/`, parentheses, implicit multiplication as in
`2i` and `(1+i)(1-i)`, and integer powers whose absolute exponent is at most
64. Addition, subtraction, multiplication and division are exact, so
`(1+2i) + (3+4i) = 4+6i`, `(1+i)(1-i) = 2`, `(1+i)/(1-i) = i`, `i^2 = -1` and
`i^3 = -i` are green, a conjugate product such as `(1+2i)(1-2i) = 5` is green,
and a wrong twin such as `(1+2i) + (3+4i) = 4+5i` is red with both exact
sides. Division by `0 + 0i` is undefined and stays grey, as does any overflow
or `0^0`.

Only the shapes above read `i` as the imaginary unit: the `i` must carry a
coefficient, a power, a product or a division, as in `2i`, `i^2` and `1/i`. A
bare `i` with none of those, as in `i + 1 = 3`, is not claimed here and stays
grey, and so does every other use of the letter: an index as in
`sum_{i=1}^n i`, a function name as in `i(2)`, a subscript, or an `i` beside
another variable as in `x + i = 2`. Those lines keep the verdict their own
lane gives them; this lane never changes their meaning. Complex roots of
equations, as in `x^2 + 1 = 0` answered with `x = i`, stay grey because the
equation lanes compare real solution sets. Modulus and argument claims,
written with bars as in `|1 + i| = 2` or as `arg(1 + i)`, stay grey by name:
no exact modulus or argument is represented here, and neither is ever
approximated. A `conj(...)` spelling, and radicals, logarithms, trigonometric
forms, `pi` and `e` beside `i`, also stay grey, as do equality chains, a
not-equal sign and every ordering. A complex claim is self-contained, like a
constant claim: it is judged on its own line, green or red without a line
above it, and it neither supplies nor breaks algebra context around it.

A quadratic equation such as `x^2 = 2` or `x^2 - 4x + 1 = 0` is compared with
a written solution set of exact points: `x = sqrt(2) or x = -sqrt(2)`, in any
order and with repeats, is the same set, and a lost root alone is grey as
incomplete (`x = sqrt(2)` alone misses `-√2` but writes nothing false); a
set that also adds a false value is red with that exact false value as
the witness. A written decimal is
never taken as a root. A quadratic inequality is compared with exact interval
chains and rays, so `x^2 < 2` is `-sqrt(2) < x < sqrt(2)`, `x^2 <= 2` is the
closed chain, and `x^2 - 2 >= 0` is `x <= -sqrt(2) or x >= sqrt(2)`. Strictness
is preserved (`x^2 < 2` against the closed chain is red at `-√2`), and a
repeated root is one point. A witness is always exact and may be algebraic,
as in `x = 1 + √2`.

Broader algebraic degrees stay grey: an equation whose numerator has degree
three or more, a variable not-equal claim, a line mixing an equation with an inequality,
and a radicand outside the supported bound are all refused rather than
approximated. So is a quadratic whose roots the slice cannot write exactly.
A reversed chain such as `sqrt(2) >= x >= -sqrt(2)`, and a conjunction of two
rays such as `x <= sqrt(2) and x >= -sqrt(2)`, stay grey here even though the
rational lane reads those shapes; write the chain in increasing order.
An equation and an inequality are never one step here either, whatever the
bounds: `x^2 <= 2` against `x = sqrt(2)`, `x^2 = 2 and x > 0` against
`x = sqrt(2)`, and an equation whose solution set is intervals against a
written interval chain all stay grey, exactly as the rational lane refuses
them. A gap whose midpoint cannot be formed exactly
refuses the comparison instead of skipping it, so a huge bound never turns a
different set green.

Integration-method steps are self-contained too, so one line states the whole
method result and is judged on its own:

- `by parts int f dx = A - int B dx` holds when `A' - B = f` on the written
domain, which the exact derivative lane decides. The `+` form is judged the
same way. A sign swap is red at an exact point, in a rational, exponential or
trigonometric step alike.
- `partial fractions R = S` holds when `R - S` is the zero rational function
and both sides are written with the same excluded points. A wrong sign is red
at an exact point, and a dropped excluded point is red at that point.
- `substitution u = g(x) in int f dx = int h du` holds when `h` at `g(x)`,
times `g'`, gives `f` exactly. In the transformed integral `u` is the only
variable. A definite form also proves its bounds: the written limits must be
`g` of the original ones, in that order; bounds are written `int_a^b` or as
an attached `int a^b` pair, exactly as the integral lane reads them. This slice takes a linear `g` and
polynomial `f` and `h` only, so a missing differential factor and a wrong
bound are both red with an exact point or an exact bound.

Unsupported methods, a non-linear substitution, a rational integrand in a
substitution, a decomposition with an irrational excluded point and any form
that omits its side conditions stay grey. So do a definite by-parts step, a
substitution that writes bounds on one side only, a transformed integrand
written in `x`, and a decomposition whose left side has no denominator. A
method step is never compared with another lane's line.

A bounded two-variable slice reads exact polynomials in `x` and `y`, with
rational coefficients and a power of at most 8 in each variable. Four forms
are judged on their own line:

- `partial dx of f = g` and `partial dy of f = g` compare the exact partial
derivative with the written one. A wrong one is red and shows both
polynomials exactly.
- `gradient of f at (a, b) = (p, q)` compares the two partial derivatives at
the written exact point, so a wrong component is red and shows both values
and the point.
- `directional derivative of f at (a, b) along (u, v) = value` compares the
exact dot product with the written direction, and only when that direction is
a unit vector. A direction that is not a unit vector stays grey, because the
line does not say whether it is normalised, and the checker never picks that
convention for the writer.
- `double integral of f over x from a to b and y from c to d = value`
integrates exactly over the written rectangle. A region is never inferred and
the bounds are never replaced. Both bound pairs must be written; the value of
a rectangle integral does not depend on the order the two pairs are written
in, so either order is accepted.

Everything outside that slice stays grey: a function that is not a
polynomial, a negative or large power, a division by a variable, an
incomplete point or rectangle, and any line that mixes a form with another
lane.

A bracket-vector claim is self-contained, so one line states the whole
result and is judged on its own. Components are exact rationals, up to five
of them, and these forms are read: `[1, 2] = [1, 2]`, `[1, 2] + [3, 4]`,
`3*[1, 2]`, the dot product `[1, 2] . [3, 4]`, the crossed product
`[1, 2, 3] x [4, 5, 6]` (also written with `×`) in three dimensions, and the magnitude `|[3, 4]|` or
`|[3, 4]|^2`. Square brackets always mean a vector here and never a set; a
set is written with braces. Spacing around an operator is free, so
`[1,2]+[3,4]` reads the same as `[1, 2] + [3, 4]`. Subtraction is outside
this slice, so `[1, 2] - [3, 4]` stays grey. A wrong component is red with
its 1-based index and both exact values, two vectors of different dimensions
are red with both dimensions,
and a dot product written as a componentwise product is red with the exact
value and the written vector. A magnitude is judged only when its exact
squared norm is a rational square: an irrational norm and a rounded decimal
both stay grey, while a squared magnitude is exact. A variable component, a
dot or crossed product across mismatched dimensions, more than five
components, a malformed list and any overflow stay grey.

A bracket-matrix claim is self-contained exactly as a bracket-vector claim
is, so one line states the whole result and is judged on its own. A matrix
is written as nested brackets, `[[1, 2], [3, 4]]`, with exact rational
entries (whole numbers or `a/b`, with a sign) like a vector's components.
Each row is one bracketed list, every row has the same number of entries,
and the slice reads at most five rows and five entries in a row. These
forms are read, each with exactly one equality and at most one operation:
a bare equality `[[1, 2], [3, 4]] = [[1, 2], [3, 4]]`; addition
`[[1, 2], [3, 4]] + [[1, 1], [1, 1]] = [[2, 3], [4, 5]]`; subtraction
`[[1, 2], [3, 4]] - [[1, 1], [1, 1]] = [[0, 1], [2, 3]]` (the vector lane
above refuses subtraction, but a matrix subtraction is defined entry by
entry, so it is read); scalar multiplication written on either side,
`2*[[1, 2], [3, 4]] = [[2, 4], [6, 8]]` or `[[1, 2], [3, 4]]*2`, including
a negated matrix `-[[1, 2], [3, 4]]`; and the matrix product
`[[1, 2], [3, 4]] * [[1, 0], [0, 1]] = [[1, 2], [3, 4]]`, also written with
`×`. Spacing around operators and commas is free. Nested brackets always
mean a matrix here and never a vector of vectors; a one-row matrix such as
`[[1, 2]]` is a matrix, not the vector `[1, 2]`, and the two kinds never
compare as the same claim. A correct claim is green. When the computed
result and the written matrix have the same shape, a wrong entry is red
with the first differing entry in row order, both exact values there, and
the exact expected matrix. When the written side has a different shape, or
is a vector or a single value where a matrix is required, the claim is red
with the exact result and the written side. An operation whose sizes do
not fit stays grey rather than red or green: adding or subtracting matrices
of different shapes, and multiplying matrices whose inner dimensions
differ, have no result to compare with, so they are refused. Determinants
(written `det([[1, 2], [3, 4]])` or with bars `|[[1, 2], [3, 4]]|`),
inverses `[[1, 2], [3, 4]]^-1`, transposes, matrix division, chains such as
`A + B + C`, a matrix added to a scalar, and the dot operator between
matrices all stay grey by name, as do systems written as augmented
matrices. A ragged matrix whose rows differ in length, a variable or
decimal entry, more than five rows or entries, a malformed bracket list
and any overflow stay grey too. A matrix line is never compared with a
non-matrix line, so mixing the two kinds is grey rather than judged by
two lanes.

A coordinate-geometry claim is self-contained exactly as a bracket-vector
claim is, so one line states its whole result; a circle equation is the
exception, because one circle line is a premise and the step is judged
against the circle above it. The lane carries its own reader for `x` and
`y` together with the named coordinates `x1`, `x2`, `y1` and `y2`, written
plainly, underscored or with subscript digits, and never changes the shared
parser. A distance claim is a whole square root over a sum of two squared
differences, a `distance(P, Q)` or `distance between P and Q` side, or
either of those against its claimed value: green when the exact values
agree (an irrational distance is matched as the exact surd, so
`distance((0, 0), (2, 2)) = 2sqrt(2)` is green), and red with the exact
value when they do not. A slope claim is a quotient of two differences
`(y2-y1)/(x2-x1)`, a `slope(P, Q)` side, or `undefined` for two points
sharing an `x`: red with the exact slope, or with the word `undefined`
when a finite slope is claimed for a vertical pair. A midpoint claim is a
point pair whose components are `(a + b) / 2`, a `midpoint(P, Q)` side, or
two concrete points: red with the exact point. With named coordinates,
identities are cross-multiplied exact rational functions and a whole
square root is compared by its radicand, so the formula written with the
points in either order is the same formula; a wrong formula is red only
at an exact assignment to `x1`, `x2`, `y1` and `y2` where both sides are
defined and differ, or where exactly one side is defined. A bare distance
or slope formula on consecutive lines is compared the same way. A circle
step such as `(x-1)^2 + (y-2)^2 = 9` followed by `x^2 + y^2 - 2x - 4y - 4 =
0` is judged as the same conic: both sides become polynomials in `x` and
`y`, and the steps match exactly when one is a nonzero rational multiple
of the other. A wrong centre or radius is red at one exact point on
exactly one of the two circles. Three-dimensional points, a circle equation
written with named centre coordinates, a circle with no real points, and
a square root nested inside a larger expression all stay grey by name.
Non-circle conics and polar coordinates are judged by their own lanes
below; circles stay with this lane.

Two expressions in `x` and `y` written on consecutive lines are compared as
an identity, exactly as one-variable rewrites are: `(x+y)^2` then
`x^2 + 2xy + y^2` is green. The two sides are cross-multiplied as rational
functions, so a wrong expansion is red at an exact point where both sides
are defined and differ, and a rewrite that drops a written excluded line
(such as cancelling `x + y`) is red at an exact point where only one side is
defined. A witness comes from a fixed exact grid, never from a sample or a
float, so the same two lines always give the same point; when no point of the
grid shows the difference, the lines stay grey instead of turning red on
appearance. A line with a relation operator is never read this way, so the
linear-system lane keeps every equation it has today.

A boxed definition may take two arguments: `given f(x, y) = x^2 + y` is
context for its own box, and `f(2, 3) = 7` is judged at the exact point.
A wrong value is red with both exact values. The body must be one rational
function in `x` and `y`, with no written branch and no call to another name,
so a missing, conflicting, circular or unsupported definition stays grey,
as does a point where the body is undefined and a claim this slice cannot
read exactly.

Two forms are safe but conservative here, and stay grey rather than guess: a
pair of written domains whose denominators differ by more than a nonzero
constant, even when the two domains are in fact equal, and a false identity
whose difference is nonzero at no point of the fixed grid. The grid is small
on purpose: one exact witness is proof, and a missing witness is never
appearance.

Conic sections are judged in `conics.rs`. An ellipse, hyperbola or
parabola step such as `x^2/9 + y^2/4 = 1` followed by `4x^2 + 9y^2 = 36`,
or `y = x^2 - 4x + 7` followed by `y = (x-2)^2 + 3`, is green when the two
equations are nonzero rational multiples of one another as written
polynomials, in standard, general, scaled or completed-square form. A
rewrite with the wrong constant is red at one exact point on exactly one of
the two curves. Two curves with different squares, or two separate
`y = ...` lines, may be a system or the next graph in a list, so the second
one starts fresh instead of being marked wrong.
After a conic, property claims are read in exact radicals with `:` or
`=` as the separator: `centre:`/`center:`, `vertex:`/`vertices:`, `focus:`/`foci:`,
`major axis length:`, `minor axis length:`, `transverse axis length:`,
`conjugate axis length:`, `eccentricity:`, `directrix:`/`directrices:` and
`asymptote:`/`asymptotes:`. A singular word claims a member of the set
(one focus of an ellipse); a plural word claims the whole set, except that
naming all four ends of an ellipse as its vertices is grey, because books
differ. Each claim is judged alone against the nearest conic above, and one
about a wrong equation stays grey. A wrong property is red with the exact
actual value. Circles keep the coordinate
lane above, an `xy` term stays grey, and a degenerate or
non-proportional pair with no exact witness in the shapes read stays
grey rather than turning red on appearance. Property values are exact
one-radical surds; anything wider stays grey.

Polar and parametric steps are judged in `polar.rs`. Labelled points
convert at special angles only (`(r, theta) = (2, pi/3)` then
`(x, y) = (1, sqrt(3))`), with the angle a multiple of pi, in degrees
with `deg` or the degree sign, or bare zero; the reverse accepts every
equivalent polar name of the same point, negative radius and whole
turns included, because the check is the two exact equations
`x = r cos(theta)` and `y = r sin(theta)`. Polar equations `r = k`,
`r = a cos(theta) + b sin(theta)`, `theta = c`, `r cos(theta) = k` and
`r sin(theta) = k` convert to the matching rectangular line or circle
(`r = 2cos(theta)` then `x^2 + y^2 = 2x`). Parametric elimination reads
`x = ... and y = ...` in one parameter `t`: a linear side substituted
into a quadratic other side, an even quadratic with an even quartic,
and the sine/cosine ellipse (`x = cos(t) and y = sin(t)` then
`x^2 + y^2 = 1`). An elimination that widens or narrows the curve is
grey unless the claimed restriction matches the image exactly. A wrong
step is red only at an exact algebraic point on exactly one curve. A
line that could be a fact about something else, such as `r = 4` under a
circle that is not centred on the origin, is never marked wrong. A
lone polar equation with no rectangular partner in the box is context,
not a verdict.

Triangle claims are judged in `triangles.rs` from numbers stated in the
same box. A `given a = 5, b = 8, C = 60 deg` line scopes side (`a`,
`b`, `c`), squared-side (`c^2`), angle (`A`, `B`, `C`), area and
`sin`/`cos`/`tan` of an angle claims in its box, exactly as finite-set
definitions and statistics data scope theirs, and the scope is rebuilt
per derivation and never cached. The stated numbers are solved by the
sine and cosine laws and `1/2 * a * b * sin(C)`, exact at special
angles only and in the radicals the checker reads; a decimal written
with `=` is judged exactly as elsewhere, so it is not equal to an
irrational exact value. The ambiguous SSA case enumerates both
triangles: green only when every valid triangle agrees, grey for one
valid answer out of two, and red with both exact values when neither
matches. A correct claim the numbers do not decide, contradictory or
malformed givens, numbers that make no triangle, and conflicting
restatements stay grey.

Sign charts and rational-function claims are judged in
`sign_chart.rs`. A `signs:` line partitions the number line into
intervals with claimed signs (`(-inf, -2) +, (-2, 3) -, (3, inf) +`,
infinity also read as the infinity glyph); it is judged against the
one inequality stated in the same box. Its breakpoints must be exactly
the expression's roots and poles, every boundary rational or the chart
stays grey; each interval's sign is sampled at one exact rational
point, and a false sign is red at that sample. A square bracket claims its
endpoint, so it is wrong at a pole or where the inequality is strict. Open
ends claim nothing about the point itself. A chart missing an interval or a
breakpoint is grey, never red. The solution line after a chart is
compared with the exact solution set of the stated inequality. For the
one rational function given in the box (`given f(x) = ...`), `domain:`,
`vertical asymptote:`/`vertical asymptotes:`, `horizontal asymptote:`
and `hole:`/`holes:` claims are judged with written exclusions kept,
so a cancelled factor is a hole and still leaves the domain, poles are
what remains in the denominator after cancelling, and the horizontal
asymptote comes from the degrees. A singular claim names one member;
a plural claim names the whole set. Two different stated inequalities
or two different given functions make these claims grey.

Polynomial division claims are self-contained, so one line states the whole
result: `quotient of P by D is Q remainder R`, with any exact point where the
divisor is zero written after it as `for x != r` (several points join with
`and`). All four parts are one-variable polynomials with rational
coefficients, and the checker proves three things by exact polynomial
arithmetic only: `P = D*Q + R` as an identity, `deg R < deg D` with `D` not
the zero polynomial, and that every exact point where `D` vanishes is
written, with no other point excluded. A wrong quotient is red at an exact
point where the two sides differ, a remainder that is not smaller than the
divisor is red with both degrees, a dropped divisor zero is red at that
point, and an invented exclusion is red at the point it names. A zero
divisor, a missing remainder, a variable other than `x`, a divisor with an
irrational zero, a degree past the polynomial cap and overflow all stay
grey. A division claim is checked on its own, like an integral claim, so one
finished division in its own box is green or red without a line above it. A
degree past the polynomial cap stays grey: the identity is refused before it
is multiplied out. A division claim is never compared with another lane's
line.

Rational inequalities are checked by exact sign intervals over their written
denominator. Every written denominator zero and every written exclusion is a
boundary even after a numerator factor cancels, so `(x^2-1)/(x-1) > 0` is
`-1 < x < 1 or x > 1`, not every `x > -1`; the hole at `x = 1` is reported as
an exact counterexample. Zero powers of `x` keep their `x = 0` exclusion, and
`1/(x^2-2) < 0` stays grey because its only boundaries are irrational. Strict
and inclusive endpoints are preserved, repeated roots are handled by the same
sign chart, and `or` unions and chained comparisons use the existing exact
interval machinery.

Absolute values are checked for one linear expression with a linear bound.
`|2x-3| = 5` is solved as both branches, `2x-3 = 5` and `2x-3 = -5`, and a
missing branch such as `x = 4` is red with `x = -1` as the exact witness.
`|x-1| < 2` becomes the exact interval `-1 < x < 3`; `|x| > 2` becomes
`x < -2 or x > 2`; a negative bound correctly yields no solutions or all reals
depending on the relation. When a branch is an identity, the solution is the
exact condition where the bound is non-negative: `|x| = x` is `x >= 0`,
`|x-1| = 1-x` is `x <= 1`, and `|x| = -2x + 1` is the single point `x = 1/3`
because the other branch's condition fails there. The endpoint belongs to a
closed half-line, so `|x| = x` against `x > 0` is red at `x = 0`. Nested or
multiple absolute values, a quadratic inside the bars, a variable denominator
on either side, and bounds containing unsupported special functions stay grey.
Absolute-value and rational lines are reconciled with ordinary solution-set
and interval lines through the same exact representations, so a correct
solution written as plain equations is still compared, while an equation and
an inequality are never treated as one step.

Exact linear-system checking covers one to four equations in one to three
variables, joined by `and` on one line: `x + y = 3 and x - y = 1` is compared
with a unique solution line such as `x = 2 and y = 1`, a parameterized line such
as `y = 3 - x`, or `0 = 1` for no solutions. The checker reduces each system to
exact rational reduced row-echelon form, so parameterized solutions are compared
as whole affine solution sets, never by sampling or approximation. An
underdetermined system is therefore never equal to a single point. Two
inconsistent systems both have the empty solution set and compare equal; a
point claimed as the solution of an inconsistent system is wrong at that point.
Systems with different variable sets, more than three variables or four
equations, inequalities, products of variables, non-integer powers, and written
division by a variable stay grey. A system line joins the same derivation chain
as typed equations; a one-variable line and a multi-variable line are not
comparable and stay grey.

The same system written on consecutive lines is judged as a whole. While the
equations joined so far do not determine their variables, a further equation
that does not follow from them, still holds together with them, or that first
names a further variable is another premise of the system and stays grey:
whether such a line is a second equation or a wrong step cannot be told apart,
so it is never guessed red. A line that contradicts the equations so far is
never taken as a premise: it is judged against them, red at an exact point,
exactly as a wrong rewrite is today, so an inconsistent system written line
by line keeps its pairwise meaning. An equivalent rewrite in between is
still proven exactly as before. Once the
joined equations determine every variable, each following line is judged
against the whole system instead of the line above: it is green when every
point of the system satisfies it, so a partial solution such as `x = 3`, an
elimination step such as `2x = 6` and the full solution line are all green
after `x + y = 5` and `x - y = 1`, and it is red at an exact point of the
system that it excludes otherwise, as `x = 4` is red at `(3, 2)`. A red mark
here depends on every premise line of the system. An underdetermined context
never entails a particular point, and an inconsistent one-line premise keeps
its empty-set meaning above: a claimed point is wrong at that point, and an
inconsistent line follows from it. The bounds are the lane bounds over the
whole run — at most three variables and four equations across the premise
lines and the judged line — and a run naming one variable never takes this
path, so one-variable derivations keep their pairwise meaning exactly.

Exact discrete checking (`discrete.rs`) covers bounded claims whose truth
turns on a finite witness space: propositional equivalences, finite-set
claims, integer congruences, concrete counting values, and polynomial or
rational Big-O bounds. A claim is self-contained: it is checked even as the
first line, it does not supply algebra context, and it neither breaks nor is
carried by an algebra derivation around it. A self-contained claim written
first therefore leaves following algebra without context, exactly as a limit
first does; a valid set definition written first is context, so the algebra
line after it is the premise. Nothing is sampled and no float
is used; a red mark carries a finite witness (a truth-table assignment, one
element in exactly one set, one integer with differing residues, the two
exact values, or the two exact ratio degrees), and anything past a bound or
outside the grammar below stays grey.

Propositional logic claims are equivalences checked over every assignment
of their variables, at most 10 variables. Variables are single letters, and
the operators are `¬` or `~` (not), `∧` or `&` (and), `∨` or `|` (or), `→`
or `->` (implies), and `↔`, `⇔` or `<->` (iff), with the words `not`,
`true` and `false` also accepted and `⊤`/`⊥` for the constants. Precedence
is not, then and, then or, then implies (right-associative), then iff, so
`p ∨ q ∧ r` reads as `p ∨ (q ∧ r)`. Only a top-level equivalence is a claim:
a bare formula such as `p ∧ q` or `p → q` is not checked, multi-letter
propositions such as `pq` are refused, and more than 10 variables stay grey
as past the truth-table bound. `(p ∧ q) ↔ (q ∧ p)` is green; `¬(p ∧ q) ↔
(¬p ∧ ¬q)` is red at `p = true, q = false`.

Finite sets use integer or single-lowercase-letter elements in literals such as
`{1, 2, 3}`, with `∪` (union), `∩` (intersection) and `∖` (difference);
intersection and difference bind tighter than union and associate to the
left, and postfix complement is written `A'`, `A^c` or `A^{c}`. Set names
are single uppercase letters and `∅` (or `{}`) is the empty set. An uppercase
letter is a set name, not an element, so `{A} = {A}` stays grey. Equality
claims are identities: they are green only when the same elements belong to
both sides for every candidate element and every membership assignment of
the named sets, so `A ∪ B = B ∪ A` is green and `A ∪ B = A ∩ B` is red with
a fresh element and the assignment that separates the sides. `⊆` is the
only subset spelling: strict `⊂`/`⊃` stay grey because their convention is
ambiguous. A subset claim between unconstrained sets, such as `A ⊆ B`, is
grey: it is a claim about particular unknown sets, not a law, so it can be
neither proven nor refuted; a subset law such as `A ∩ B ⊆ A` is green, and a
false finite inclusion such as `{1,2} ⊆ {1,3}` is red at element `2`.
Complement is always relative to a universe `U` defined in the same typed
box, as in `U = {1,2,3}` followed by `{1}' = {2,3}`; without that line the
claim stays grey. A box may define sets with `Name = literal-expression`
where the right side uses literals only. Definitions never cross boxes,
two different definitions of one name in a box stay grey wherever the name
is used, and a definition line itself is context, not a graded claim. At
most 64 elements may appear across one claim and at most 8 undefined set
names may occur; past those bounds the claim stays grey.

Congruence claims have the form `lhs ≡ rhs (mod m)` with integer-polynomial
sides in one variable written `x` (or `n`, read as `x`). The modulus must be
a positive integer up to 10^9: zero, negative and fractional moduli stay
grey, as does a missing `(mod m)` suffix. For moduli up to 512 the claim is
decided over every residue class, so `x^2 + x ≡ 0 (mod 2)` is green even
though its coefficients are not even. Past 512 a claim is proven only when
every coefficient of the difference is divisible by the modulus, refuted
when a residue up to 512 already differs, and otherwise grey; `3x ≡ x (mod
2)` is green, `2x ≡ x (mod 2)` is red at `1`, and `x/2 ≡ 0 (mod 2)` stays
grey because the coefficients are not integers. A congruence or Big-O side
or modulus past 128 characters, or nested past 64 brackets, stays grey
before it ever reaches the shared parser conversion, whose recursion per
written operator would otherwise overflow the stack on a hostile line.

Counting claims compare exact values built from integers with `+`, `-`,
`*`, `/`, integer powers, postfix `!`, `factorial(n)`, `C(n,k)` or
`binom(n,k)` (also `choose(n,k)`), and `P(n,k)` or `perm(n,k)`. Factorial
binds tighter than power, so `5!^2` is `(5!)^2` and `2^3!` is `2^(3!)`;
operators are never implicit, so write `2*C(5,2)`, not `2C(5,2)`. All
arguments must be concrete nonnegative integers: symbolic arguments such as
`C(n,1) = n`, fractional or negative arguments, and division by zero stay
grey. `C(n,k)` and `P(n,k)` with `k > n` are `0` by the standard convention,
and that case is decided before the bound below, so `C(5,20000) = 0` is
green. Arithmetic is checked `i128`; only `k` (for `C(n,k)`, the smaller of
`k` and `n-k`) and the factorial argument are bounded, at 10000, while `n`
itself is not: `C(20000,2) = 199990000` is green. A value that overflows stays grey
instead of wrapping, so `34!` is grey while `C(5,2) = 10` is green and
`C(5,2) = 12` is red with both exact values. A second consecutive postfix
`!`, as in `3!!`, stays grey rather than claiming either the double-factorial
or the iterated reading; write `(3!)!` for the iteration, and `0^0` stays
grey here as everywhere else in the checker.

Big-O claims are written `f ∈ O(g)` or `f in O(g)` where both sides are
polynomials or rational functions in one variable, written `n` or `x` and
spelled the same way on both sides. The claim is decided by exact degrees:
with the ratio `f/g` written over a common denominator, the claim holds
exactly when the numerator degree does not exceed the denominator degree,
so `3n^2+2n+1 ∈ O(n^2)` is green and `n^3 ∈ O(n^2)` is red with degrees
`3` over `2`. The zero term is in `O(0)`; a nonzero term against `O(0)`
stays grey. Exponential, logarithmic and radical terms such as `2^n ∈
O(n^5)` or `sqrt(n) ∈ O(n)` stay grey, as does a bound in a different
variable. Finite numeric sums such as `sum_{n=1}^5 n = 15` remain with the
series lane above, and so do the symbolic closed forms over a variable
bound that the series lane proves exactly.
Exact descriptive statistics covers mean, median, unique mode, range,
median-of-halves quartiles Q1 and Q3, the interquartile range, the
1.5×IQR fences, population and sample variance, population and sample
standard deviation, and the weighted mean, over one explicit list of exact
rational values.
Decimals are exact rationals (`0.1` is `1/10`), never floating-point
measurements, so no tolerance is ever applied. A list may be written
inline in the claim, `mean of [2, 3, 3, 7, 10] = (2+3+3+7+10)/5 = 5`, or
declared once per typed box or handwritten question, `data = [2, 3, 3, 7,
10]` followed by `mean = 5`; then the declaration may sit before or after
its claims, and is itself unmarked context. Repeating the same exact
list is one context, but a missing, malformed, conflicting, empty or
overlong (more than 512 values) list leaves every scoped claim grey, and
a list never crosses a box or question. Editing the list recomputes only
its dependents. Every element and every link of the value chain is
bounded exact arithmetic in the shared parser grammar (fractions,
decimals, percentages, `+ - * /`, integer powers and implicit
multiplication); a variable, an `≈` link, another
relation, or `0^0` anywhere in the list makes the claim grey. In a chain,
`Q1`, `Q3` and `IQR` tokens stand for their exact values from the same
list, so `IQR = Q3 - Q1 = 4` and `upper fence = Q3 + 1.5*IQR = 25/2` are
checked link by link.

The mode exists only when one value occurs most often and more than
once; tied modes and all-distinct data stay grey. Quartiles need at
least four values and use median-of-halves (with an odd count the overall
median is in neither half); too few values stay grey. A wrong mean,
median, mode or range is red with the exact expected and claimed values.
A quartile-family value that differs from the median-of-halves result
stays grey, because another convention could explain it; the one
quartile-family claim that is red is a fence written with an IQR multiple
other than the signed `3/2`, with the exact fence reported. Overflow in
any exact computation stays grey. Statistics lines neither supply nor
break the algebra chain around them, in typed boxes and handwritten
questions alike; a handwritten list must still be read confidently, or
the claims stay grey like any low-confidence reading.

Variance and standard deviation name their divisor convention. A
`population variance` divides the exact sum of squared deviations by `n`;
a `sample variance` divides it by `n - 1` and needs at least two values. A
bare `variance` or `standard deviation` does not say whether the divisor is
`n` or `n - 1`, so it is claimed by this lane and stays grey. A standard
deviation is proven only when the exact variance is the square of a
rational, so `population standard deviation` of `[0, 2]` is `1`, while an
irrational one stays grey and a rounded decimal claim is never a value.
The planted `n` versus `n - 1` swap is red with both exact rational values.

A weighted mean needs one explicit same-length rational weights list,
`weights = [1, 3]`, declared once per typed box or handwritten question
alongside the data list, and then `data = [2, 4]` with `weights = [3, 1]`
gives the exact weighted mean `5/2`. Weights applied to the wrong
positions are red with the exact value those weights give. A missing,
malformed, conflicting or different-length weights list, an empty data
list, a zero total weight and any exact overflow stay grey. Weights never
change a statistic that does not use them. Inferential statistics and any
data not written explicitly are outside this slice.

## Context and corrections

The first line of an algebra derivation is a premise, not correct work. It
supplies context; it does not earn a green mark by itself. A self-contained
limit, derivative or trigonometric claim is the exception: it is a complete
assertion with its own exact value, so it is checked even as a lone line and
does not become context.

After a self-contained claim, such as a derivative or a limit, the next
equation in a variable starts its own derivation: `d/dx (x^2 - 4x) = 2x - 4`,
then `2x - 4 = 0`, then `x = 2`. A bare value (`x = 1`) or a line of plain
arithmetic there starts nothing and stays grey, because the values listed
after it do not follow from it.

Each following line is checked against the latest proven line. When a line is
proven wrong, later lines are compared with that last proven line, not with the
wrong line. A corrected line can recover and become green against the last
proven line. Continued work that still follows the earlier mistake is
*carried*: it is marked as dependent on the root error, not as a new root
error. An unsupported or unreadable line breaks that chain and turns
nothing green. One grey does not break it: a partial solution set (one
true root, one true angle) is grey as incomplete, but later lines are
still checked against the last proven line. Writing the complete set
next is green against that proven line; work that continues the partial
set stays grey. A partial set is not an error, so a later false value is
red as its own root, never carried from the partial line.

## Counterexamples

A red mark must come with exact evidence: a value of the variable that
satisfies one line but not the other, written as an exact rational. For a
system the evidence is an exact point, naming every variable. For a limit the
evidence is the exact actual limit (a rational, an exact constant, a
symbolic answer, signed infinity or `DNE`)
against the written claim, plus whether the expression was defined at the
point. For a derivative the evidence is either an exact point where the
original function is defined and the two sides have different rational values,
or an exact point where the claimed side is undefined but the original
function is defined. A trigonometric derivative uses the same rule at an exact
special angle, with exact algebraic values or the exact angle where the claimed
side is undefined. For a trigonometric value the evidence is the two exact
algebraic values. For a trigonometric identity it is an exact special angle
where both sides are defined and differ, or where exactly one written side is
defined. For a two-angle trigonometric identity it is an exact pair of
special angles, one for `x` and one for `y`, with the same rule. For a
discrete claim the evidence is a truth-table assignment where
the sides differ, one element in exactly one set (with the membership
assignment for named sets), one integer whose residues differ modulo the
written modulus, the two exact counting values, or the two exact ratio
degrees for Big-O. "It looks different" is not evidence. If no exact evidence is
available, the line is grey.

For example, `2x+6=14` and `2x+3=14` differ at `x=4`: it satisfies the first
and not the second. `x²=9` and `x=3 or x=-4` differ at `x=-4`: it satisfies
the second line but not the first. Dropping `-3` alone is not this kind of
evidence: `x²=9` then `x=3` writes nothing false and is grey as incomplete,
not red.

## Live checking

In an open note the app reads grouped pen ink in a question, after the pen
pauses — and, while **Check math as you write** is on, loose pen ink grouped
without a box (see below). Its states use the same table and colours above; they live with the open
note, are never saved, and an edit clears the edited question's. A sibling
whose ink did not move keeps its marks; one that an edit shifted, for example
by making room, is checked again. Leaving the note clears them all. Opening a note with a reader available schedules a fresh check of
its handwritten questions. Undoing a worksheet's done mark keeps the marks.
A reply for different ink is dropped, and that question is read again once its ink rests. No reader means no handwriting is read, and
typed text, pictures and worksheet print never enter the reader; a line the writer types and confirms themselves (below) is still checked. A live
transcript can mark lines but does not close a question as solved.

Both shells drive the same core batch loop. `App::pump_reader` hands out one
settled question at a time; a transport that cannot accept a batch retires it
as unsure instead of wedging the loop, and the shell only carries the batch off
the UI thread. Each reader declares one transcript format for every line: a
local reader on `LineReader::format`, a shell transport on `BatchSink::format`.
Core reads that declaration once per batch and translates every returned line
with it; a reply carries its text and confidence, never a notation of its own,
so no row can claim another. The desktop transport is the optional local reader program. The
Android `reader-fixture` feature is a test-only deterministic worker over
generated ink; an ordinary Android build has no reader and stays grey.

Alternatives travel with the reads, not beside them. Whether a line was
read on the cached path or returned in a batch, core translates a line's
alternatives with the same declared format and applies the same
agreement check above before any mark is rendered. A contested line
keeps the grey question shape; it never takes the check or the cross of
any single reading.

A small shape beside each live line tells proven, wrong, carried, unsure,
pending and unavailable apart without relying on colour. Tapping a line opens a read-only card: a wrong
line shows its exact counterexample and, when the checker proves one, the same
bounded repair a typed hint would offer; a carried line names its root, and a
grey line says whether the reader is missing, the ink unreadable or the math
unsupported. The card never edits ink or closes the box, and
it closes when the line is checked again or the note is left. Its reading row,
below, is the one place the card offers a restatement of the line itself.

### Saying what you wrote

A misread line used to be a dead end: the card showed the reading and the
writer could do nothing about it. Now the card of any handwritten line that
was read — right, wrong, carried or grey — shows the reading as typeset maths
(plain text when it will not set), labelled quietly, with a small pen control,
“Fix reading”. The row stays under the hint and the answer and only ever
repeats the writer’s own line, so it cannot leak the answer. “Fix reading”
(or “Type this line” when the ink could not be read) opens one typed line
right under the ink, prefilled with the reading and set as maths live as it
is typed, through the same typing path as typed maths boxes. Done or Enter
accepts; Escape, Back or tapping away cancels and changes nothing; an empty
line takes an earlier statement back and the reader’s own reading returns.
When the reader returned alternatives for the line, up to three of them sit
above the typed line as one-tap chips.

The typed line is reachable for unread ink too. In a question box, through
the line’s grey mark and its card. For loose ink, which shows nothing when
unread, a one-line lasso selection offers “Check this line”, and spreading
two fingers astride the line’s bottom edge opens it too — the same spread
that asks for help on a decided line, told apart from zooming because the
fingers separate away from the edge, mostly vertically. No mark is added to
unread loose ink: words, doodles and diagrams still show nothing.

A confirmed line is the writer’s statement, not a guess. It goes through
exactly the same checker path as a read line, at full certainty, and the
lines after it are judged again in its light. It belongs to the strokes
themselves — a hash of each point’s place relative to the line’s corner, in
stroke order — not to a line number, so it survives moving the ink, making
room, editing other lines, undo and redo, copying, page moves and saving and
reopening. When that line’s strokes change — a stroke added, erased or split —
the statement no longer resolves and the reader reads the line afresh. Two
lines written stroke for stroke identical share a key; the statement binds
to the nearest of them, and a statement exactly between two such lines binds
to neither, so it never lands on the wrong line. The work lives in
`core/src/reading.rs`. Statements also work with no reader at all: a typed
line is checked on the spot, boxed or loose, on builds that have no reader.

Statements are saved with the note, as length-prefixed records in a trailer
after the note’s own bytes, outside the note payload. Old notes open
unchanged; code that does not know the trailer reads the note exactly as
before and cannot lose the ink over it; a damaged record drops alone and the
note and its sound records stand. Because statements sit outside the
payload, they are never in exported PDFs or other exports. Verdicts are
still never saved. Making or taking back a statement is one undo step.

### Loose handwriting, without a box

While **Check math as you write** is on (the default, in the SmartNotes AI
settings) and a line reader is available, pen ink that belongs to no drawn box
is grouped into automatic questions by `auto.rs` and read and checked through
exactly the same path as boxed ink: same reader, same checker, same confidence
gates, same ambiguity agreement and the same bar for red. There is no second
path to a verdict. Automatic questions are derived from the ink and cached by
ink fingerprint in memory; they are never saved, so the note format does not
change and no undo step is made. Grouping runs only when ink settles, only
changed groups are re-read, and stale replies for changed ink are dropped, as
for boxes.

Grouping is sequential and local. Lines are considered in reading order; a line
joins the closest still-open question above it when their columns overlap and
the vertical gap is not a clear blank line, and otherwise starts a new
question. When unsure whether two pieces belong together they are kept apart:
a missing link stays grey, where a false link could turn a line red. Because
the pass never revises a question already closed above, writing below or
beside cannot regroup or renumber what is above it, and a correction written
directly under a wrong line stays in that line's question. A page is bounded
(48 automatic questions, 16 lines in a question, 256 loose lines); ink past
the bound is not read loosely. A question number written at the start of a
line — one or two digits, then “.” or “)”, then a blank — is set aside before
checking: on a question's first line it is stripped, and on a later line it
starts a fresh derivation only when what follows it contains an “=”. Where the
transcript cannot separate the number reliably from the mathematics (a spaced
decimal such as “1. 5x” is the standing example), the number is fed to the
checker as written and the line ordinarily stays grey rather than risk a
false verdict.

An automatic question is invisible until the checker has decided a line. There
is no box, bar, number chip, card or grey stretch, and no room is reserved. Only
a decided line — proven right or proven wrong — gets the usual small mark
beside its ink, and the usual tap and spread feedback works on those lines.
Words, doodles, diagrams, graph sketches and unreadable ink show nothing at
all. Automatic verdicts never change the worksheet or completed counts, the
question tray, exports, or the “tap a number to work on one” flow.

Loose checking never runs on an imported PDF or photo page, on ink inside or
overlapping a drawn box, on graph sketches, in the scripted demo, or in a
locked or trashed note. Drawing a box over loose ink hands that ink to the box
(box wins), in the same single undo step as drawing any box. With the setting
off, nothing is derived and nothing is read. With no reader available, loose
ink is not read on its own, but it is still grouped when the writer types a
line themselves, so the statement above can be checked.

With **Answer sums as I write** on (off by default, beside the typed “Work out
sums” switch), a confident handwritten line that ends in a bare “=” after a
complete numeric expression — “12 × 4 =” — shows the answer in soft grey
typeset text just after the “=”, in boxes and loose alike. The value comes from
`words::answer`, the same evaluation behind typed sums, and is shown only when
every alternative reading of the line gives the same answer. It is never shown
for a variable, a partial expression, a division by zero or a guess. The answer
is a drawn hint, not ink and not a verdict: it is not saved, exported or
selectable, it carries no green or red, it disappears the moment the line
changes or anything is written after the “=”, and it is not drawn when there is
no room beside the line without covering existing ink.

## Worksheet progress

Progress is what the writer marked done, not what a checker proved and not a
count of boxes that contain ink. A question's menu has one reversible
`Done` action; its mark is saved with the note and survives an edit,
undo/redo, page reorder, leaving the note and reopening. A backup restores it
too. The library says `N of M marked done` for real worksheets (a scripted
demo is not one), and a finished question carries a small tick rather than a
colour alone.

Checker status is shown separately at the foot of that menu: `Not checked yet` while a
reader is available but has not answered, `Checking unavailable` when the build
has no reader, `Work proven` only from exact checker results, `A line is wrong`
or `Some lines stay grey` otherwise. Pending and unavailable lines carry their
own shapes beside the ink. No transcript, grey line or intermediate equality
marks a question done, and marking one done never claims its printed prompt was
verified.

## Printed premises

Printed worksheet text may serve as the first line of a question only when
both its text and its role are verified; otherwise print is never context
and the student's first ink line stays a premise of its own.

Text is verified only from a born-digital PDF's own text layer: the exact
characters the file carries, tied to the page and region they were shown
in. A page offers nothing when its text cannot be proven exactly — scanned
or image-only pages, OCR or otherwise invisible layers, glyphs that cannot
be mapped to Unicode, unknown widths, rotated or mirrored text, and rows
whose extraction is ambiguous (overlapping rows, or one baseline carrying
columns far apart) are all rejected row by row.

Role is verified only by the writer's explicit act: tapping a printed row
inside a question frame and choosing "use as premise". Rows labelled
Answer, Solution, Key or Example, rows in a worked-example block, and rows
outside the frame are refused even then. Nothing printed is a premise
without that act.

An accepted premise is bound to its source page, its exact region, a
fingerprint of the page picture and of the text layer, and the frame that
contains it. Replacing the page, re-importing the PDF, moving the region
or the frame, or removing the premise drops the binding and the question
is checked from ink again. The premise reaches the checker as the previous
line at full certainty — it is file text, not a reading — and is translated
through the reader's format like ink, so print in a script the reader
cannot carry stays grey. If the premise does not parse as supported math,
the ink after it stays grey: never right or wrong without a checker's
answer.

## Hints

A hint is generated only after the checker has already proved a line wrong.
The generator tries a small, bounded set of repairs to that line, such as
flipping a sign, correcting a number, or swapping an operation. Every
candidate is run through the exact checker; an unproven repair is never shown.
If no repair is proven, the hint is the generic “check this step.” Hints point
at the repaired span and never change the green, red or grey state.

A typed derivation offers the same card when its red mark or the paragraph
itself is tapped, with the same message and the same optional answer. Editing
the line closes or refreshes the card; ignoring it mutes that paragraph to grey
without touching its text. That choice is saved with the note and retires when
the ignored paragraph itself is edited, so it cannot colour a different line.

### Steps under a line

`core/src/worked.rs` works out the rest of a problem from a line, and every
step it returns has been through the checker: each follows from the one before
and from the page above. A line it cannot finish gives no steps, and then none
of the gestures below do anything to it. One kind of line is shown although it
is not plainly right: after both sides are squared, or a root is cleared from
below, the lines may carry an answer too many. The step says so, and the last
one tries each answer and is proved.

- **Spreading two fingers** on a line unfolds the steps under it
  (`core/src/unfold.rs`). How far they spread decides how many show; all the
  way shows them down to the answer. Under a wrong line the first row says
  where to look, the next is the line as it should have read, and the rest go
  on from there. Between two right lines only the work skipped between them
  shows. On a computer, pinching on the trackpad over a line does the same;
  away from one, or once every step shows, it zooms.
- **Tapping a line and dragging it down** pulls its answer out from under it
  (`core/src/pull.rs`). A wrong line shows how it should read, with the changed
  part in green. A right line says what the step did and shows where the
  problem ends. A starting line, or a question ending in `=`, says how to
  begin and shows the answer. Resting a finger on the line first works as well
  as the tap. Typed lines do the same, and with the text tool a mouse or a pen
  drags them without the tap.

The question in front also shows one small dot beside its number for each step
left, counted from its last line while that line is right. The dots are
neutral: they say nothing of what the steps are, and no dots means only that
no way on is proved.

Both gestures follow the fingers, go back if let go early, and are only drawn: they are
never saved, exported or read back as work. A plain drag still scrolls, and
the pen still writes: dots and strokes on a judged line are ink.

## Evidence and versioning

Every verdict is tied to the exact input it was computed from, the reader,
transcript-format and checker versions, and the ordered context used to prove
it. If any of those change, the old verdict is stale and the line returns to
grey until it is checked again. A cache may reuse a result only when all of
that identity matches. A reader that changes the notation it declares changes
that identity, so its recorded lines are read and proven again. Alternatives
belong to the same identity: a proof is reused only when the main transcripts
and their alternatives all match, because the verdict depends on whether the
readings agree.

Verdicts are not notes. They are recomputed or safely cached. Losing a cache
must never change a note, and a stale green or red mark must never survive a
change to its input or context.

## What a reader may return

A reader returns a transcript, a confidence or uncertainty detail, the
notation it declares, and any spans it could not read. It does not return
right or wrong. A low-confidence transcript is not proof and never becomes a
verdict. For a confident line a reader may also return a bounded set of
plausible alternative transcripts in the same notation; core caps the set
(at most four per line), translates each alternative, and shows a verdict
only when the readings agree, as above. Alternatives never carry a verdict
of their own, and a reader that returns none simply offers its main reading
only. A user-placed long-division scaffold (CHK-10, below) is the one
exception to one transcript per line: each of its cells is sent as a
small line input of its own and judged as a whole number, so a cell's
role comes from where the user put it, never from the ink's appearance.

A transcript is either already in checker notation (`Exact`) or in the
bounded recognized notation `Latex`, which `core` translates once for every
shell. Translation preserves grouping and signs: `2^{x+1}` becomes
`2^(x+1)` and is never read as `2^x+1`; an unbraced exponent or subscript
binds one written token, so `2^3` and `2^x` stay exact while `2^12`,
`2^1 2` and `12^34` are refused rather than read as a longer exponent;
`\frac{a}{b}` becomes `(a)/(b)` and `\frac{d}{dx}` becomes the derivative
operator; a script after a fraction groups the whole fraction, so
`\frac{x}{2}^2` becomes `((x)/(2))^2` and is never read as `x/2^2`;
`\frac{\sin(x)}{x}` becomes `sin(x)/x`, the one special limit's spelling;
`\sqrt{a}` becomes `sqrt(a)`; `\int_{a}^{b}` becomes
`int_a^b`, `\lim_{x\to a}` becomes `lim_{x->a}` (a one-sided `^+` stays
inside the braces), and `\sum_{n=a}^{b}` becomes `sum_{n=a}^{b}`;
`\sin`, `\cos`, `\tan`, `\sec`, `\csc` and `\cot` take the argument as
written (parenthesized, braced, or one bare token at a clear boundary),
with a power before the argument belonging to the function and `^{-1}`
on `\sin`/`\cos`/`\tan` spelling the inverse name; `\ln` likewise, and
`\log_{b}` becomes `log_(b)`; `\cdot` and `\times` become `*`, `\div`
becomes `/`, `\le`/`\leq` and `\ge`/`\geq` become `<=`/`>=`,
`\ne`/`\neq` become `≠` (judged as not-equal over the supported
polynomial relations, grey where the boundary is not rational),
`\approx` becomes `≈`, `\to` becomes `->`, `\infty` becomes `inf`, `\pi`
becomes `pi`, other Greek letters and `\pm`, `\partial`, `\prod`,
`\binom` and `\iint` keep spellings no lane judges yet, so they stay
grey; `\left`/`\right` brackets keep their bracket (including `[...]` and
absolute-value bars, also `\lvert`/`\rvert`), `^\circ` and `\degree`
become `°`, primes pass through, spacing commands become one space,
and `\mathrm`/`\operatorname`/`\text` wrappers spell word-only
contents bare (letters, digits, spaces, and plain punctuation, with
`/` in `\mathrm` for compound units such as `m/s`). Declared `Latex`
spacing between digits is only formatting and is joined, by plain
spaces or a spacing command, so `1\,000` reads as `1 000`, except a
spaced digit run ending at a fraction slash, which is a mixed number
and refuses (`2 1/2` never reads as `21/2`); spacing
anywhere else is kept (inside a wrapper it is meaning), so separate
tokens are never merged. An unknown command, a stray or unbalanced
brace, an unbalanced `array` environment, a third script after
`\int`/`\sum` bounds, a wrapper holding checker syntax, a line over
4096 bytes, nesting over 64 groups deep, an argument that is not
explicit, a bare argument the next token would extend (`\sin x^2`,
`\sin 2x`), an integer written against a fraction in braces or after
a slash, or a command where
a token boundary is not guaranteed refuses the whole line. Implicit
multiplication before `\sqrt` (`3\sqrt{2}`) and a limit approaching through
a variable other than `x` (`\lim_{y\to2}`) stay grey, as the typed spellings
do. A sum over an index other than `n` (`\sum_{k=1}^{5}`) is translated and
judged exactly as the typed spelling is.
That line and every line after it in the chain stay grey, never
guessed. The typed-input grammar is unchanged except that a unit
exponent may be parenthesized (`m^(2)`), as transcripts spell it.

## Long division (CHK-10)

Whole-number long division is checked only inside a scaffold the user
places: with the Question tool, drag a rectangle inside a boxed question
about the size of the working, and drag the same rectangle again to
remove it. The scaffold's cells are fixed by the app: the divisor at
lower left, the dividend at upper left, a quotient row across the top,
and eight work rows below (standard bracket), or work rows of chunk
over running remainder with a final quotient and remainder row
(partial quotients). Write one whole number in each cell. The app reads
each cell on its own through the same reader seam, so a cell's role
comes from where the user put it, never from guessing what the ink
looks like, and each cell's number is compared as a whole, not digit by
digit.

In the bracket layout, place value, each multiply and subtract step,
each bring-down and the final quotient and remainder must match
exactly. In partial quotients, each chunk must be a positive multiple
of the divisor no larger than the amount left, the running remainders
must stay nonnegative and keep falling, the chunks must sum to the
claimed quotient, and the final remainder must be below the divisor.
A divisor of zero is red, as is a final remainder at or above the
divisor, and a wrong number is red at its own row with the reason
named. A record that is not complete, or whose reading stays ambiguous
between the reader's alternatives, is grey, never red; missing cells
are never filled in by guessing. Numbers are capped at 15 digits and
the working at eight rows; beyond that the scaffold does not judge.
Decimal and polynomial long division are outside this lane (polynomial
division is the typed claim above).

## Examples

| Lines | Expected |
| --- | --- |
| `2x+6=14`, then `2x=8`, then `x=4` | Green, green |
| `2(x+3)=14`, then `2x+3=14` | Red, with `x=4` as the counterexample |
| `x²=9`, then `x=3` | Grey: incomplete, `-3` is missing but nothing written is false |
| `x²=9`, then `x=3 or x=-4` | Red, with `x=-4` as the false solution |
| `2x+6=14`, then `sin(x)=0` | Grey: unsupported |
| `lim_{x->1} (x^2-1)/(x-1) = 2` | Green, with `x = 1` named as a hole |
| `lim_{x->1} (x^2-1)/(x-1) = 3` | Red: the limit is `2`, not `3` |
| `lim_{x->0} sin(2x)/x = 2` | Green, by one bounded L'Hôpital step |
| `lim_{x->1} (sqrt(x)-1)/(x-1) = 1/2` | Green, by exact rationalization |
| `lim_{x->1} (sqrt(x)-1)/(x-1) = 1/3` | Red: the limit is `1/2`, not `1/3` |
| `lim_{x->0} (e^x-1-x)/x^2 = 1/2` | Green, by two bounded L'Hôpital steps |
| `lim_{x->1} sqrt(x^2+1) = 1` | Red: the limit is `sqrt(2)`, not `1` |
| `sin(pi/6) = 1/2` | Green, exact rational value |
| `sin(pi/4) = 0.707` | Grey: no exact equality with an irrational value |
| `sin(x)^2 + cos(x)^2 = 1` | Green, proven symbolically |
| `sin(x) = cos(x)` | Red at `x = 0`, an exact differing angle |
| `sin(x) = 1/2` | Grey: an equation, not an identity claim |
| `given f(x) = x^2 + 1`, then `f(2) = 5` | Green: exact function value |
| `given f(x) = x^2`, then `f(x) = x` | Grey: an equation, not an identity claim |
| `f(2) = 5` in a box with no definition | Grey: no given in this box |
| `given f(x) = x^2, x >= 0`, then `f^-1(9) = 3` | Green: the branch makes the inverse unique |
| `given f(x) = x^2, x >= 0`, then `f^-1(9) = -3` | Red: `-3` is outside the written branch |
| `given f(x) = x^2`, then `f^-1(4) = 2` | Grey: two branches, so no unique inverse |
| `data = [2, 3, 3, 7, 10]`, then `mean = 5` | Green: exact mean of the box list |
| `mean of [1, 2, 3] = 3` | Red: the exact mean is `2`, not `3` |
| `Q1 of [1, 2, 3, 4, 5, 6, 7, 8] = 11/4` | Grey: another quartile convention could explain it |
| `upper fence of [1, 2, 3, 4, 5, 6, 7, 8] = Q3 + IQR = 21/2` | Red: the fence multiple is `1`, not `3/2` |
| `mode of [1, 2, 2, 3, 3] = 2` | Grey: tied modes |
| `(x^2-1)/(x-1) > 0`, then `x > -1` | Red at `x = 1`: the cancelled denominator still excludes it |
| `1/x < 2`, then `x < 0 or x > 1/2` | Green: exact rational sign intervals |
| `sqrt(x)+1=2`, then `x=1` | Green: the radical term is isolated |
| `2^x+1=9`, then `x=3` | Green: the power term is isolated |
| `2^x+1=8`, then `x=2` | Grey: 7 is not a power of 2 |
| `log_2(x+3)+log_2(x-1)=5`, then `x=5` | Green: one-base log sum, extraneous root filtered |
| `x^(1/2)=2`, then `x=4` | Green: half power through the principal square root |
| `x!=2`, then `x<2 or x>2` | Green: exact complement |
| `x=2=2`, then `x=2` | Green: equality chain intersects |
| `x<1 and x>0`, then `0<x<1` | Green: conjunction intersects |
| `|2x-3| = 5`, then `x = 4 or x = -1` | Green: both absolute-value branches |
| `|2x-3| = 5`, then `x = 4` | Grey: incomplete, the `-1` branch is missing but nothing written is false |
| `|x| < -2`, then `x < 0` | Red: a negative strict bound has no solutions |
| `|x| = x`, then `x >= 0` | Green: the identity branch is an exact half-line |
| `|x| = x`, then `x > 0` | Red at `x = 0`: the boundary belongs to the solution |
| `d/dx (tan(x)) = sec(x)^2` | Green, with the unlisted tangent domain |
| `d/dx (sin(2x)) = cos(2x)` | Red: chain factor is `2`, proven at `x = 0` |
| `d/dx (sin(x)) = cos(x) + 0/sin(x)` | Yellow: true, but the claimed side is undefined at `x = 0` |
| `(p ∧ q) ↔ (q ∧ p)` | Green: every assignment agrees |
| `¬(p ∧ q) ↔ (¬p ∧ ¬q)` | Red at `p = true, q = false` |
| `{1,2} ∪ {3} = {1,2,3}` | Green: the same finite set |
| `U = {1,2,3}`, then `{1}' = {2,3}` | Green: complement in this box's universe |
| `{1}' = {2,3}` with no universe | Grey: complement needs `U` |
| `17 ≡ 5 (mod 6)` | Green: residues are equal |
| `C(5,2) = 10` | Green: exact count |
| `n^3 ∈ O(n^2)` | Red: degree `3` over degree `2` grows without bound |
| `asin(1/2) = pi/6` | Green, exact principal angle |
| `asin(2) = pi/2` | Grey: undefined input, never red |
| `d/dx (x*sin(x)) = sin(x) + x*cos(x)` | Green, exact product rule |
| `d/dx (sin(x)/x) = cos(x)/x` | Red at an exact special angle |
| `int sin(x)^2 dx = x/2 - sin(2x)/4` | Green, proven by differentiation |
| `sum_{n=1}^inf n^2/2^n converges` | Green: exact ratio limit `1/2`, no sum claimed |
| `sum_{n=1}^inf 2^n/n converges` | Red: exact ratio limit `2` proves divergence |
| `sum_{n=1}^inf 1/(n(n+1)) = 1` | Green: exact telescoping partial sums |
| `maclaurin sin(2x) degree 3 = 2x - 4x^3/3` | Green: scaled coefficients are exact |
| `power series for ln(1+2x) has radius 1/2` | Green: the radius scales by `1/2` |
| A low-confidence reading of a correct line | Grey |
| The first line of a derivation | Grey context, not green |

## Non-goals

This contract does not add cloud checking, accounts, sending note data away, a
second device, converting stored ink into text, adaptive dashboards, graph
checking, or broad course coverage. Printed worksheet prompts are not context
until their text and role are both verified as above; a guessed prompt
must never affect a verdict.
