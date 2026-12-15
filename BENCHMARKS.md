# Sapya benchmarks

Measurements are dated and kept as they were run, including the
caveats. Newer entries supersede older ones; old entries stay so the
curve is visible. Unless stated otherwise, runs are on one capped
device (~1.5 shared vCPU), Sapya is a single dependency-free C++23
binary (~6.4 MB), and "closed" is structural: the result contains no
unevaluated integral.

## 2026-12-14 — Timofeev integrals vs. free CAS

All 705 Timofeev indefinite integrals (numeric parameters fixed, so
every engine gets identical inputs), 10 s timeout per integral.
Competitors ran as persistent processes (pure evaluation time, no
per-case startup — generous to them); Sapya's time is the whole
table run. Timeout cases count as exactly 10 s, so competitor
totals are floors. Other work was running on the same device during
several measurements, inflating absolute times unevenly; closure
counts are unaffected except possibly borderline timeouts.

| CAS | Closed | Not closed | Timeouts (10 s) | Errors | Sum of case times |
|---|---|---|---|---|---|
| **Sapya** | **705/705 (100%)** | 0 | 0 | 0 | **3.89 s** (whole table) |
| FriCAS 1.3.10 | 659/705 (93.5%) | 22 | 20 | 4 | 328.1 s |
| Giac 1.9.0 | 606/705 (86.0%) | 88 | 8 | 3 | 181.2 s |
| Maxima 5.46.0 | 586/705 (83.1%) | 107 | 10 | 2 | 191.7 s |
| SymPy 1.12 | 438/705 (62.1%) | 129 | 137 | 1 | 2,266.9 s |

Honest caveats, next to the table where they belong:

- A longer timeout would let the other engines close some of their
  timeout cases. The gap is not only the cap: explicit refusals are
  22 (FriCAS), 88 (Giac), 107 (Maxima) and 129 (SymPy).
- Correctness/branch of the other engines' returned forms was not
  numerically verified; the structural criterion is the same one
  used for Sapya. Sapya's forms additionally pass derivative checks
  over the full table and an external mpmath check at 30 digits
  (697 verified on the real line, 0 failures, 8 formal-complex
  integrands verified in the complex plane instead).
- Sapya also closes **705/705 with the original symbolic parameters
  kept** (2026-12-14); the table above uses the numeric-parameter
  ruler for all five engines.
- The `e^(mx)·R(trig)` family is not closed by any of the four
  competitors here; Sapya closes it via a hypergeometric 2F1 node
  with analytic continuation.
- SageMath is deliberately absent: it is a distribution bundling,
  among others, SymPy/Maxima/Giac, and delegates integration to
  those engines. Naming the engines measured is more honest than
  reporting a Sage score.

Sapya's table time history on this device: ~32 s at 705/705
(2026-12-13) → 3.89 s after a five-item speed plan (2026-12-14),
repeated at 3.82–3.89 s in the following rounds with identical
results.

## 2026-12-14 — Grade-A proxy (Abbasi-style, our methodology)

Nasser Abbasi's CAS Integration Tests grade closed forms A/B/C/F by
size relative to an optimal form. Our proxy applies the same idea
with our own optimal-size reference, so treat it as an internal
ruler, not an official Abbasi grade.

| Date | A | B | C | F | Closed |
|---|---|---|---|---|---|
| 2026-12-12 | 482 (68.4%) | — | — | — | 602/705 |
| 2026-12-13 | 496 (70.4%) | 143 | 0 | 66 | 639/705 |
| 2026-12-14 | 524 (74.3%) | 172 | 9 | 0 | **705/705** |
| 2026-12-14 | 572 (81.1%) | 124 | 9 | 0 | **705/705** |
| 2026-12-15 | **636 (90.2%)** | 60 | 9 | 0 | **705/705** |

The 90% A target (635/705) was met on 2026-12-15 after freezing
new coverage rules and slimming B/C forms only (572 → 610 → 618 →
632 → 636, no net A→B, Timofeev 705/705 throughout). The remaining
~10% is left for when more mechanisms exist (elliptic/trilog/
generic Rubi-style rules); part of the remaining excess is
correctness spelling (`ln|·|`, the F(0)=0 constant, branch floors),
not bloat, and is deliberately not removed for score.

## 2026-12-15 — Independent integral suites

Twelve classic suites (Moses, Hearn, Stewart, Apostol, Charlwood,
Welz, Bronstein, Jeffrey, Wester, …), numeric parameters, same
structural criterion. Aggregate **1,688/1,827 (92.4%)**, up from
1,504/1,827 (82.3%) on 2026-12-13 and 1,588/1,827 (86.9%) on
2026-12-14, with 0 parser errors and 0 derivative divergences.
Fully closed suites: Timofeev, Stewart, Moses, Jeffrey and
Hebisch. The remaining 139 are concentrated in the adversarial
suites (Charlwood/Bondarenko/Welz), where the medium step
(trilog/Clausen, denesting) and the structural step (an elliptic
integral node) are still open.

## 2026-12-15 — Definite-integral battery

A battery of 36 classic definite integrals (Gaussian, Catalan,
Fresnel, zeta/Bose, endpoint singularities, parameters, oscillatory
improper integrals) scores **36/36**. It initially scored 31/36:
all 5 failures were oscillatory improper integrals — e.g.
∫₀^∞ sin(x)/x returned 5.0945 instead of π/2, because the
x = base + s/(1−s) map aliased the tail in the quadrature and the
partial result was returned silently on budget exhaustion (the
precise mode failed too, so it was not a precision issue). Fixed
the same day with period-block summation (frequency read from the
symbolic tree) plus Richardson extrapolation in 1/X; ∫₀^∞ sin(x)/x
now returns π/2 to ~1e-14 in both modes, with Timofeev 705/705 and
the grade-A proxy unchanged. Known remaining debt, recorded rather
than hidden: a divergent oscillatory integral such as ∫₀^∞ sin(x)
still returns garbage from the old path instead of refusing.

## 2026-12-14 — 200-case generalisation suite (not neutral)

A 200-case suite generated around two families that used to hang
Sapya — `atan(sqrt(x))/(sqrt(x)*(a+b*x))` (60), `e^(mx)*R(trig)`
(70), `e^(mx)/sqrt(e^(nx)-1)` (35) and neighbours (35), fixed seed
20261214 — first used as a generalisation gate for the speed fix
(baseline: 118 closed, 45 timeouts, 654.8 s; after the fix: 131
closed, 0 timeouts, 2.04 s). Same suite, same 10 s timeout:

| CAS | Closed | Timeouts | Sum |
|---|---|---|
| **Sapya** | **131** | 0 | **2.04 s** |
| Maxima 5.46.0 | 79 | 4 | 109.6 s |
| FriCAS 1.3.10 | 62 | 0 | 7.71 s |
| Giac 1.9.0 | 51 | 0 | 7.89 s |
| SymPy 1.12 | 48 | 73 | 1,136.8 s |

This suite was born from Sapya's own bug families, so it is **not**
a neutral sample of integration; it measures generalisation in
those families. Family A is Maxima's (33/60 vs Sapya's 6/60 — the
general `a≠b` dilog case is a known Sapya coverage debt, refused
quickly instead of hanging).

## 2026-12-13 — Abbasi ODE suite (28,076 equations)

Symbolic general solutions verified: **2,767/28,076 (9.9%)**. On the
subset that fits the current numeric interface (linear constant
coefficient + templated forcing, 6,812 equations = 24.3% of the
suite), Sapya answered 6,812/6,812 correctly against a reference
integrator — a per-instance numeric check on a subset, **not**
comparable to the symbolic percentages published for Maple
(96.6%), Mathematica (95.4%) and SymPy (71.5%). Target: ≥80%
symbolic; the path runs through the nonlinear first-order block.

## 2026-12-13 — Full Rubi suite estimate (sampled)

The full Rubi suite is 73,380 problems; Timofeev's 705 are ~1% of
it. A 4,000-problem sample estimated Sapya at ~34.7% numeric and
~17.6% symbolic over categories 1–8. Generic symbolic families are
the open frontier; this entry will be replaced by full runs as
coverage grows.

## 2026-12-14 — Scalar evaluation vs. ExprTk

Expression-evaluation benchmark (15 expressions, same device):
Sapya 1.062× ExprTk scalar (8/15 wins), 2.82× in batch-of-16 mode
(14/15). ExprTk is the fastest C++ expression parser in its
published benchmark; this is the numeric-kernel ruler, separate
from the symbolic results above.

