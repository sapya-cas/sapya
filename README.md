<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/sapya-star-face-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/sapya-star-face-light.svg">
    <img src="assets/sapya-star-face-light.svg" alt="Sapya star" width="160">
  </picture>
</p>

# Sapya

**Sapya** (pronounced *sah-PEE-ah*, from Tupi-Guarani *sapy'a* —
"suddenly, in an instant") is a fast, dependency-free computer
algebra engine written in C++23. It evaluates expressions
numerically at bytecode speed and, when it can, finds closed-form
antiderivatives, solutions and simplifications symbolically —
falling back to high-accuracy quadrature when it cannot, and saying
so honestly. Side conditions travel with every symbolic result as
separate data, never buried in the printed form.

Two design pillars:

1. **Completeness** — one engine for everyday calculation, research
   integrals, ODEs, linear algebra, transforms and statistics.
2. **Speed** — a single binary, no external dependencies, only the
   C++ standard library; portable by design (no per-architecture
   SIMD intrinsics — the compiler vectorises).

## Status

First public release: **0.1.0**. Measured coverage as of
31/12/2026 (methods and caveats in [BENCHMARKS.md](BENCHMARKS.md)):

- **Integration:** 705/705 closed forms on the Timofeev test set
  (the 705 indefinite integrals from the Rubi test suite), both
  with parameters fixed numerically and with the original symbolic
  parameters kept; 637/705 (90.4%) at grade A under a lean-form
  proxy for the Abbasi grading (a proxy, not the official grade);
  1,688/1,827 (92.4%) across twelve independent integral suites.
- **ODEs:** 18,799/28,076 (66.9%) symbolic coverage on the Abbasi
  ODE suite, counting only residual-verified explicit solutions —
  implicit or parametric forms are not counted as solved. This
  front returns after the debut, aiming at 80%.
- **Elsewhere:** algebraic core (factorisation, Groebner bases,
  polynomial systems), multivariable calculus with exact critical
  points, LAPACK-grade eigenvalues and matrix functions,
  transforms, and numeric statistics are in; statistics and the
  full Rubi suite are the known thin fronts.

Every closed form is verified before it is accepted (derivative
checks against the integrand, residual checks for ODE solutions),
and a clean error is always preferred to a plausible wrong answer.

## Build

Requires a C++23 compiler (g++ or clang++). No dependencies.

```sh
sh build.sh        # produces ./calc
./calc --selftest  # symbolic vs numeric sanity checks
./calc --help      # full function list
```

## Command line

```sh
./calc "2+3*4"                    # 14
./calc "int(x^2,0,1)"             # 0.333333333333333
./calc "int(x^2*sin(x),1)" 1      # integral from 0 to x, at x=1
./calc "solve(a*x+b,-inf,inf)"    # -(b/a), conditions: a != 0
./calc "dsolve(a*y+b)"            # C1*exp(a*x)-b/a, conditions: a != 0
./calc --assume "a>0" "simplify(abs(a))"   # a
```

Expressions are evaluated at `x` (default 0). `int(f,1)` is the
antiderivative/integral from 0 to `x`; `int(f,1,a,b)` is the
definite integral. Unknown identifiers become symbolic parameters,
and results print in symbolic form with their validity conditions
when needed (`--set a=2` binds a parameter, `--assume "a>0"`
declares its sign).

## Python

The same engine ships as a Python package over a small C ABI,
loaded through `ctypes` — standard library only, no Python
dependencies. Symbolic results keep their free parameters and
carry their side conditions as separate data:

```python
import sapya

r = sapya.eval("solve(a*x+b,-inf,inf)")
r.text        # '-(b/a)'
r.conditions  # ('a != 0',)

sapya.eval("sin(x)", x=1).value               # 0.8414709848078965
list(sapya.eval_many("sin(x)", [0.0, 1.0]))   # [0.0, 0.8414709848078965]
```

Packaging: a Linux x86_64 wheel (generic `x86-64-v2`,
manylinux_2_39 as built — glibc 2.39 or newer) carrying the
compiled engine, and a source distribution that compiles the
C++23 engine at install time. Python 3.9 or newer. See
`python/README.md` for the full API.

## Expression limits (0.1.0)

To keep the engine safe to embed — a hostile or accidental input must
never crash the host process, including a Python interpreter with a
small stack — the parser enforces a few size limits. Exceeding one is
a clean error naming the limit, never a crash or a wrong answer:

- **Nesting: 64 levels** of parentheses or function calls. This is
  the limit with real teeth: a high-degree polynomial in Horner form
  nests one level per degree, so degree 80 in Horner form is refused
  (degree 64 works), and so are deep continued fractions and nested
  radicals. Grouping does not help here, because grouping does not
  reduce depth. Raising this ceiling safely is queued for after the
  debut release.
- **Expression tree depth: 256 levels.** This is what a long flat,
  ungrouped chain hits first: a sum or product of 256 terms/factors
  evaluates, 257 is refused. Here grouping *is* the workaround — a
  balanced grouping keeps the tree shallow, and a grouped sum of
  16,384 terms evaluates fine. Long sign chains hit the same depth
  limit (255 signs evaluate, 256 are refused).
- Parser-level backstops behind those two: a single flat chain is
  capped at **4,096 terms/factors** and sign/exponent recursion at
  **512 levels**, so pathological or generated input is refused
  before it can endanger the host stack.

Ordinary expressions are unaffected: speed and results on everyday
input are exactly what the benchmarks measure, and breadth is fine
as long as long chains are grouped.

Branch conventions: where a real-valued function has a complex
principal value, the numeric result is its real part — for
example `dilog(2)` returns Re Li2(2) = 2.46740110027234, with
the imaginary part (−π·ln 2) not reported. Symbolic results
keep their side conditions, so the domain where a form is
valid is always stated.

## AI assistance

This project was developed with substantial AI assistance: the
engine was designed, implemented and tested in pair-programming
sessions between the author and an AI assistant, with every result
verified against independent references (mpmath at 30–40 digits,
derivative checks, full-table regression gates). The author
directs the project, sets the targets and approves every change
that lands.

## Licence

Apache-2.0. See `LICENSE`.
