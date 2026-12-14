<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/sapya-star-face-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/sapya-star-face-light.svg">
    <img src="assets/sapya-star-face-light.svg" alt="Sapya star" width="160">
  </picture>
</p>

# Sapya

**Sapya** (pronounced *sah-PEE-ah*, from Tupi-Guarani *sapy'a* —
"suddenly, in an instant") is a fast, dependency-free computer algebra
engine written in C++23. It evaluates expressions numerically at
bytecode speed and, when it can, finds closed-form antiderivatives,
solutions and simplifications symbolically — falling back to
high-accuracy quadrature when it cannot, and saying so honestly.

Two design pillars:

1. **Completeness** — one engine for everyday calculation, research
   integrals, ODEs, linear algebra, transforms and statistics.
2. **Speed** — a single ~6 MB binary, no external dependencies, only
   the C++ standard library.

## Status

Pre-release. The integration core currently solves **705/705** of the
Timofeev test set (the 705 indefinite integrals from the Rubi test
suite) in closed form, both with numeric parameters and with the
original symbolic parameters kept. Work is ongoing: algebraic core,
nonlinear ODEs, statistics and product polish are still in progress.

## Benchmark: Timofeev integrals vs. free CAS

All 705 Timofeev integrals (numeric parameters), same machine
(~1.5 shared vCPU), 10 s timeout per integral, structural criterion
(closed form = no unevaluated integral in the result), December 2026.
Competitors ran as persistent processes (pure evaluation time, no
per-case startup — generous to them); Sapya's time is the full table
run. Timeout cases count as 10 s, so competitor totals are floors.
Parallel load during measurement inflates absolute times; the
closed-form counts are unaffected except possibly borderline timeouts.

| CAS | Closed | Timeouts (10 s) | Total time |
|---|---|---|---|
| **Sapya** | **705/705** | 0 | **3.8 s** |
| FriCAS 1.3.10 | 659/705 | 20 | 328 s |
| Giac 1.9.0 | 606/705 | 8 | 181 s |
| Maxima 5.46.0 | 586/705 | 10 | 192 s |
| SymPy 1.12 | 438/705 | 137 | 2,267 s |

Caveats, honestly: this is one test set, with numeric parameters;
competitors also solve the general symbolic case when they close, and
with a larger timeout some of their timeouts would close at the cost
of minutes. Sapya also closes 705/705 with symbolic parameters kept.
On a separate 200-case suite built around two families that used to
hang Sapya (a deliberately unfavourable-to-us selection), Sapya
closed 131 cases in 2.0 s with no timeouts, vs. Maxima 79, FriCAS 62,
Giac 51 and SymPy 48.

Full dated measurements (grade-A proxy, independent suites, ODE suite,
full-Rubi sampling): see [BENCHMARKS.md](BENCHMARKS.md).

## Build

Requires a C++23 compiler (g++ or clang++). No dependencies.

```sh
sh build.sh        # produces ./calc
./calc --selftest  # symbolic vs numeric sanity checks
```

## Usage

```sh
./calc "2+3*4"                       # 14
./calc "int(x^2,1)" 2                # integral of x^2 from 0 to 2 = 2.666...
./calc "int(exp(x)/(1-cos(x)),1)" 1  # closed form via hypergeometric 2F1
./calc "int(x^2*sin(x),1)" 1 200000  # also benchmarks ns/eval
./calc --help                        # full function list
```

Expressions are evaluated at `x` (default 0). `int(f,1)` is the
antiderivative/integral from 0 to `x`; unknown identifiers become
symbolic parameters, and results print in symbolic form with their
validity conditions when needed (`--assume a>0` declares signs).

## AI assistance

This project was developed with substantial AI assistance: the engine
was designed, implemented and tested in pair-programming sessions
between the author and an AI assistant, with every result verified
against independent references (mpmath at 30–40 digits, derivative
checks, full-table regression gates). The author directs the project,
sets the targets and approves every change that lands.

## Licence

Apache-2.0. See `LICENSE`.
