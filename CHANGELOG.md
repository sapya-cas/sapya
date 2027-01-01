# Changelog

All notable changes to Sapya are recorded here.

## 0.1.0 — 2027-01-01

### Added

- Python front end over the engine's C ABI through `ctypes`
  (standard library only, no Python dependencies):
  `sapya.eval` returning a `Result` with the symbolic or numeric
  `text`, side `conditions` as separate data, the float `value`
  when the result is a plain number, and `is_symbolic`;
  `sapya.eval_many` for batch numeric evaluation in one call;
  `set`/`assume` parameter binding, per-call quadrature `tol` and
  long-double `precise` mode; engine failures as `SapyaError`,
  while genuinely infinite/NaN results come back as that float.
- Type stubs (`sapya/__init__.pyi` with the PEP 561 `py.typed`
  marker) covering the whole public surface.
- Packaging: a Linux x86_64 wheel (generic `x86-64-v2`,
  manylinux_2_39 as built) carrying the compiled engine, and a
  source distribution that compiles the C++23 engine at install
  time. Python 3.9 or newer.
- Full Apache-2.0 licence text (`LICENSE`).

### Engine, as measured at the debut

- Symbolic integration: 705/705 on the Timofeev test set, both
  with parameters fixed numerically and with parameters kept
  symbolic (side conditions reported separately); 637/705 (90.4%) at
  grade A under a lean-form proxy for the Abbasi grading.
- 1,688/1,827 (92.4%) across twelve independent integral suites.
- Symbolic ODE coverage 18,799/28,076 (66.9%) on the Abbasi ODE
  suite, counting only residual-verified explicit solutions
  (implicit/parametric forms are not counted as solved);
  this front returns after the debut, aiming at 80%.
- The engine is dependency-free C++23 (standard library only),
  reentrant, and safe to call from several Python threads in
  parallel with no global lock.

### Known limits

- The wheel needs glibc 2.39 or newer; a more compatible wheel
  needs a build environment with an older glibc.
- Wheel and source-distribution installs are verified in clean
  virtual environments at the debut cut.
- Other platforms than Linux x86_64 are future packaging work.
