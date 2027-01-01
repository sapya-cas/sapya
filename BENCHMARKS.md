# Sapya 0.1.0 — benchmarks and coverage

Measured 31/12/2026 on the frozen 0.1.0 binary. Every number below
states what kind of coverage it is; a clean refusal is never counted
as a success, and implicit or parametric ODE forms are not counted
as solved.

## Method and limitations

- Machine: x86_64 AMD EPYC 9D25 with a ~1.5 shared-CPU cap. Absolute
  times do not transfer to other machines; same-machine ratios do.
- Integration acceptance uses a staged derivative scan (a dense scan
  is available via `CALC_SCAN_DENSE=1`; declared residual risk: a
  narrow divergence visible only in F′ while f stays smooth).
- The grade-A figure is our own lean-form proxy for the Abbasi
  grading, not an official Abbasi grade.
- Comparisons against SymEngine and NumPy are asymmetric: Sapya is
  timed through its CLI (process start, ~2.0 ms, included) against
  in-process library calls.
- The ExprTk baseline was archived on the same machine in an earlier
  window.

## Coverage

- **Timofeev integrals, numeric** (705 cases, parameters fixed):
  **705/705 closed forms**, 0 quadratures, 0 errors, derivative
  check (`d/dx`) with 0 divergences. Three runs byte-identical,
  median 55.71 s for the whole table on the machine above.
- **Timofeev integrals, symbolic** (original parameters kept):
  **705/705 closed forms**, 0 open, 0 errors/timeouts.
- **Grade-A proxy** (lean form, Abbasi-style): **A 637 / B 59 / C 9
  (90.4%)**; median leaf-count ratio 1.0, p90 1.86.
- **Twelve independent integral suites:** **1,688/1,827 (92.4%)**.
  A retest of the 268 previously pending cases on the frozen binary
  left the same 139 unsolved, set-identical to the earlier run
  (previously closed cases were not rechecked in that part).
- **Abbasi ODE suite:** **18,799/28,076 (66.9%)** symbolic coverage,
  counting only residual-verified explicit solutions (measured
  26/12/2026; not remeasured on the frozen binary). This front
  returns after the debut, aiming at 80%.

## Speed

- Scalar/batch expression evaluation vs ExprTk (15 expressions,
  median of 3 runs): geometric-mean ratio **scalar 1.055× (8/15
  faster), batch(16) 2.881× (14/15)**.
- Python wrapper on the frozen library: `eval` 24.0 µs/call
  (parse + eval), `eval_many` 56.8 ns/eval.
- Matrices vs NumPy 1.26.4 (seeded, n = 4/8/16): symmetric eig
  max|diff| ≤ 1.6e-14, svd ≤ 4.9e-15, det relative ≤ 5.7e-15,
  cond relative ≤ 2.9e-14.

## Known weak spots (declared, not hidden)

- `expand` of `(x+a+b+c)^15` takes a 41.0 ms CLI median on an idle
  machine (38.8 ms symbolic parse+solve) against 1.15 ms for
  SymEngine in-process — a known regression, queued for after the
  debut. Older, faster expand timings must not be quoted for 0.1.0.
- The wheel is `manylinux_2_39` (glibc 2.39 or newer), generic
  `x86-64-v2`; the source distribution builds anywhere a C++23
  compiler is available.
- Expression nesting is capped at 64 levels in 0.1.0 (a degree-80
  Horner form is refused cleanly); raising the ceiling safely is
  queued for after the debut.
- Statistics is the thinnest front (numeric distributions, nothing
  symbolic yet), and full-Rubi symbolic coverage is ~17.6% — the
  Timofeev subset is not the whole Rubi suite.

## Self-checks on the frozen binary

- `--selftest`: 464 checks, 0 failures, worst error 1.4e-15.
- `--vmtest`: exit code 0.
- `--rand 500`: checksum 1.43063e+08, largest relative difference
  1.86e-12.
