# Sapya

A fast, dependency-free computer algebra engine, written in C++23
(standard library only), with a Python front end over its C ABI
through `ctypes` — no Python dependencies either. Symbolic results
keep their free parameters and carry their side conditions as
separate data, never buried in the printed form.

```python
import sapya

r = sapya.eval("solve(a*x+b,-inf,inf)")
r.text        # '-(b/a)'
r.conditions  # ('a != 0',)

sapya.eval("sin(x)", x=1).value               # 0.8414709848078965
list(sapya.eval_many("sin(x)", [0.0, 1.0]))   # [0.0, 0.8414709848078965]
```

## Status and installation

Sapya 0.1.0 ships as a Linux x86_64 wheel (generic `x86-64-v2`,
manylinux_2_39 as built — glibc 2.39 or newer) and a source
distribution that compiles the engine at install time and needs
a C++23 compiler (g++ by default). Python 3.9 or newer. Other
platforms are future packaging work; the engine itself is
portable C++23 with no external dependencies.

Branch conventions: where a real-valued function has a complex
principal value, the numeric result is its real part — for
example `dilog(2)` returns Re Li2(2) = 2.46740110027234, with
the imaginary part (−π·ln 2) not reported. Symbolic results
keep their side conditions, so the domain where a form is
valid is always stated.

For development against a locally built `libsapya.so`, point the
`SAPYA_LIB` environment variable at it; otherwise the package loads
the shared library shipped beside it (wheel layout), then
`../../libsapya.so` relative to the package (source-tree layout).
An explicit `SAPYA_LIB` that cannot be loaded — or that loads but
is not a Sapya library — raises `ImportError` and never falls back
to a different engine silently; an empty `SAPYA_LIB` counts as
unset.

## Evaluating expressions

`sapya.eval(expr, x=0.0, *, set=None, assume=None, tol=None,
precise=False)` evaluates one expression and returns a `Result`.
`x` is the evaluation point; it is ignored for symbolic results,
which keep their free parameters.

### Result

- `text` — the symbolic form, or the numeric value formatted as the
  command-line engine formats it. `str(result)` is `text`.
- `conditions` — the side conditions as a tuple of separate strings,
  e.g. `('a != 0',)` above (`Result` is immutable and hashable, so
  the conditions are a tuple, not a list). Conditions can accompany
  a numeric result too: `sapya.eval("int(1/x)", x=1.1).conditions`
  is `('x != 0',)`.
- `value` — the result as a Python `float` when it is a plain
  number, else `None`. `float(result)` returns it and raises
  `TypeError` for a symbolic result.
- `is_symbolic` — `text` is a symbolic form with free parameters.

`Result` fields are validated at construction — `text` must be a
string, `conditions` an ordered iterable of strings (a mapping or
set is rejected rather than iterated by keys or reordered),
`value` a float or `None` (other numeric types coerce;
`bool`/`str` are rejected), `is_symbolic` a bool agreeing with
`value` — so the immutability and hashability above hold for every
field, not just `conditions`, and `str(result)`/`float(result)`
cannot fail on a mistyped field.

### Parameters and assumptions

`set` binds symbolic parameters, as a mapping, as one
`"name=value"` string, or as an iterable of such strings:

```python
sapya.eval("a*x", x=3, set={"a": 2})
sapya.eval("a*x", x=3, set="a=2")
sapya.eval("a*x", x=3, set=["a=2"])
```

Mapping values may be `int`, `float` (passed at full precision) or
`str`; `bool` values are rejected, despite `bool` being an `int`
subclass, since binding a parameter to `True` is a programming
error, not the number 1. Every entry is grammar-checked before it
reaches the engine: the name must be an identifier and the value a
numeric literal consumed in full, so `set={"a": "junk"}` raises
`ValueError` instead of silently binding `a=0`, and `"a=1/3"` is
rejected rather than binding `a=1`. Reserved names the parser
never resolves as parameters (`x`, `y`, `z`, `yp`, `w`, `pi`,
`e`, `inf`, `y1`..`y99`) are likewise rejected rather than
binding a dead parameter, as are finite literals outside the
long-double range (`"a=1e9999"` would silently bind `inf`;
write `inf` explicitly if that is meant). `assume` adds assumptions, as one string
or an iterable of them: `assume="a>0"`, `assume=["a>b", "a+b>0"]`.
A bare assumption about a reserved name (`"x>0"`, `"a>pi"`) is
likewise rejected rather than assuming a dead parameter — write
`"a > pi"` (spaced, so it parses as an expression) for the
constant. A set/frozenset `set`/`assume` is rejected too: entries
would apply in hash order, so `set={"a=2", "a=3"}` could bind
either value from run to run — pass an ordered iterable (or a
mapping for `set`) instead.

`tol` sets the quadrature tolerance (positive and finite — an
infinite tolerance would silently accept any quadrature error
estimate; the engine default applies when omitted). `precise=True`
selects long-double evaluation: `Result.text` then carries the
extra digits, while
`value` stays a Python float. Scalar arguments are type-checked
rather than silently misread: `x` and `tol` must be numbers (not
`bool`/`str`), mapping keys in `set` must be `str`, and
precise must be bool — `precise="false"` raises `TypeError`
instead of enabling long-double evaluation by truthiness.

### Batch evaluation

`sapya.eval_many(expr, xs, *, set=None, assume=None, tol=None)`
evaluates an expression at every point of `xs` in one call —
vectorised inside the engine where its tape applies — and returns an
`array('d')` of the same length. The expression must be numeric at
those points: free parameters, free `y`/`z`, or unbound conditions
raise `SapyaError` rather than silently producing NaNs. Bool/str
elements, a mapping `xs` (whose keys would otherwise iterate as
points), a set/frozenset `xs` (unordered, while the result array
is positional) and byte containers (`bytes`/`bytearray`, whose
byte values would otherwise iterate as points) raise `TypeError`;
passing an `array('d')` skips that
element scan — no element scan is needed, since its elements are
already doubles — and is the fastest input for large batches. An
empty `xs` returns an empty array; its bindings are still
type-checked, though the engine is not asked to validate them.

### Errors

Engine failures raise `sapya.SapyaError`, whose message is the
engine's own. A result that is genuinely infinite or NaN in the
engine (`exp(1000)`, `log(-1)`) is not an error: it comes back as
that float, exactly as the command-line engine prints it.

### Threading

The engine is reentrant — its state lives in the call, not in
globals — and `ctypes` releases the GIL around each call, so
`eval`/`eval_many` from several Python threads run in parallel with
no global lock. Tolerance and precision are per call, so concurrent
calls cannot race on configuration either.

`sapya.__version__` reports the engine version. The package ships
type stubs (`sapya/__init__.pyi`, with the PEP 561 `py.typed`
marker), so `eval`/`eval_many`/`Result` are fully typed for
checkers and editors.

## Licence and provenance

Apache-2.0 (see `LICENSE`). Sapya is developed with AI assistance;
the name comes from Tupi-Guarani *sapy'a*, "suddenly; an instant".
