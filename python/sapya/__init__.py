"""Sapya -- a fast, dependency-free computer algebra engine.

Python front end over the engine's C ABI (``sapya_capi.h``) through
``ctypes``: standard library only, mirroring the engine itself.

    >>> import sapya
    >>> r = sapya.eval("solve(a*x+b,-inf,inf)")
    >>> r.text
    '-(b/a)'
    >>> r.conditions
    ('a != 0',)
    >>> sapya.eval("sin(x)", x=1).value
    0.8414709848078965
    >>> list(sapya.eval_many("sin(x)", [0.0, 1.0]))
    [0.0, 0.8414709848078965]

Semantics are the engine's, unchanged: ``x`` is the evaluation point,
``set`` binds symbolic parameters (the CLI ``--set``), ``assume`` adds
assumptions (the CLI ``--assume``).  Engine failures raise
:class:`SapyaError` with the engine's message; a result that is
genuinely ``inf``/``nan`` in the engine (``exp(1000)``, ``log(-1)``)
comes back as that float, exactly as the CLI prints it.

Threading: the engine is reentrant and ``ctypes`` releases the GIL
around the call, so concurrent ``eval``/``eval_many`` from Python
threads run in parallel with no global lock.

The shared library is located via, in order: the ``SAPYA_LIB``
environment variable, ``libsapya.so`` next to this package (the wheel
layout), and ``../../libsapya.so`` relative to it (the source tree).
An explicit ``SAPYA_LIB`` that cannot be loaded (or is not a Sapya
library) raises :class:`ImportError` instead of silently falling
back to a different engine.
"""

from __future__ import annotations

import ctypes
import os
import re
from array import array
from dataclasses import dataclass
from decimal import Decimal, InvalidOperation
from typing import Iterable, Mapping, Optional, Union

__all__ = ["eval", "eval_many", "Result", "SapyaError", "__version__"]


class SapyaError(Exception):
    """The engine refused the expression; str() is its message."""


@dataclass(frozen=True)
class Result:
    """One evaluation.

    ``text`` is the symbolic form, or the numeric value formatted like
    the CLI.  ``conditions`` holds the side conditions as a tuple of
    separate strings (never parsed out of ``text``; they may accompany a
    numeric result too, e.g. ``x != 0`` for ``int(1/x)`` -- the CLI
    suppresses that line in numeric mode, the ABI does not).
    ``value`` is the float
    when the result is a plain number, else ``None``; ``is_symbolic``
    says ``text`` is a symbolic form with free parameters.  Fields
    are validated at construction (``text`` str, ``conditions`` a
    tuple of str -- a mapping or set is rejected rather than
    iterated by keys or reordered --, ``value`` a float or ``None`` -- other numeric
    types coerce -- and ``is_symbolic`` bool, agreeing with
    ``value``), so a ``Result`` is immutable and hashable all the
    way down and ``str()``/``float()`` cannot fail on field types.
    """

    text: str
    conditions: tuple
    value: Optional[float]
    is_symbolic: bool

    def __post_init__(self) -> None:
        # Frozen must mean immutable all the way down, and every
        # field must mean what its type says: a list value would
        # stay mutable through the frozen shell and make the
        # Result unhashable, an int value would break float()
        # itself (__float__ must return a float), and
        # is_symbolic="false" would misread as symbolic by
        # truthiness.  Validate/coerce here, at construction,
        # instead of failing or misreading at use time.
        if not isinstance(self.text, str):
            raise TypeError(
                f"text must be str, got {type(self.text).__name__}")
        if isinstance(self.conditions, (str, bytes, Mapping,
                                        set, frozenset)):
            # A mapping would iterate its keys, a set would lose
            # the conditions' order: both silent misreads, as
            # with assume/xs containers.
            raise TypeError(
                "conditions must be an iterable of str, not "
                f"{type(self.conditions).__name__}")
        try:
            conditions = tuple(self.conditions)
        except TypeError:
            raise TypeError(
                "conditions must be an iterable of str, not "
                f"{type(self.conditions).__name__}") from None
        for condition in conditions:
            if not isinstance(condition, str):
                raise TypeError(
                    "conditions must be str, got "
                    f"{type(condition).__name__}")
        object.__setattr__(self, "conditions", conditions)
        if self.value is not None:
            if isinstance(self.value, (bool, str, bytes)):
                raise TypeError(
                    "value must be a number or None, not "
                    f"{type(self.value).__name__}")
            # Other numeric types (int, Fraction, Decimal) coerce,
            # as with x; complex and containers raise TypeError.
            object.__setattr__(self, "value", float(self.value))
        if not isinstance(self.is_symbolic, bool):
            raise TypeError(
                "is_symbolic must be bool, got "
                f"{type(self.is_symbolic).__name__}")
        # The engine never mixes the two: a symbolic form has no
        # float value, a plain number always has one.
        if self.is_symbolic != (self.value is None):
            raise ValueError(
                "is_symbolic and value disagree: a symbolic result "
                "has value None, a numeric result has a float value")

    def __str__(self) -> str:
        return self.text

    def __float__(self) -> float:
        if self.value is None:
            raise TypeError(f"symbolic result has no float value: {self.text}")
        return self.value


class _CResult(ctypes.Structure):
    _fields_ = [
        ("text", ctypes.c_char_p),
        ("conditions", ctypes.c_char_p),
        ("error", ctypes.c_char_p),
        ("value", ctypes.c_double),
        ("has_value", ctypes.c_int),
        ("is_symbolic", ctypes.c_int),
    ]


def _load_library() -> ctypes.CDLL:
    here = os.path.dirname(os.path.abspath(__file__))
    explicit = os.environ.get("SAPYA_LIB")
    # An explicit override is a statement of intent: if it cannot
    # be loaded, falling back to the bundled library would silently
    # run a different engine than the one asked for.  Only the
    # default search falls through from candidate to candidate.
    # An empty SAPYA_LIB counts as unset, as in most shells.
    candidates = [explicit] if explicit else [
        os.path.join(here, "libsapya.so"),
        os.path.join(here, "..", "..", "libsapya.so"),
    ]
    errors = []
    for path in candidates:
        path = os.path.normpath(path)
        try:
            lib = ctypes.CDLL(path)
            # A loadable but wrong .so must fail here, as a load
            # error, not later as a bare AttributeError on first
            # use (and the next candidate deserves its chance).
            missing = [name for name in (
                "sapya_eval", "sapya_eval_many", "sapya_free_result",
                "sapya_free", "sapya_version")
                if not hasattr(lib, name)]
            if missing:
                raise OSError(
                    "not a Sapya library, missing symbols: "
                    + ", ".join(missing))
            return lib
        except OSError as exc:  # keep looking; report all at the end
            errors.append(f"{path}: {exc}")
    if explicit:
        raise ImportError(
            "could not load the Sapya shared library from "
            "SAPYA_LIB; not falling back to another library. "
            "Tried: " + "; ".join(errors)
        )
    raise ImportError(
        "could not load the Sapya shared library (libsapya.so); "
        "set SAPYA_LIB to its path. Tried: " + "; ".join(errors)
    )


_lib = _load_library()
_lib.sapya_eval.restype = ctypes.POINTER(_CResult)
_lib.sapya_eval.argtypes = [
    ctypes.c_char_p, ctypes.c_double,
    ctypes.POINTER(ctypes.c_char_p), ctypes.c_size_t,
    ctypes.POINTER(ctypes.c_char_p), ctypes.c_size_t,
    ctypes.c_double, ctypes.c_int,
]
_lib.sapya_eval_many.restype = ctypes.c_int
_lib.sapya_eval_many.argtypes = [
    ctypes.c_char_p, ctypes.POINTER(ctypes.c_double), ctypes.c_size_t,
    ctypes.POINTER(ctypes.c_double),
    ctypes.POINTER(ctypes.c_char_p), ctypes.c_size_t,
    ctypes.POINTER(ctypes.c_char_p), ctypes.c_size_t,
    ctypes.c_double, ctypes.POINTER(ctypes.c_char_p),
]
_lib.sapya_free_result.restype = None
_lib.sapya_free_result.argtypes = [ctypes.POINTER(_CResult)]
_lib.sapya_free.restype = None
_lib.sapya_free.argtypes = [ctypes.c_void_p]
_lib.sapya_version.restype = ctypes.c_char_p
_lib.sapya_version.argtypes = []

__version__ = _lib.sapya_version().decode()


def _encode(text: str, what: str) -> bytes:
    if not isinstance(text, str):
        raise TypeError(f"{what} must be str, got {type(text).__name__}")
    if "\0" in text:
        raise ValueError(f"{what} must not contain NUL")
    return text.encode()


def _str_array(items) -> tuple:
    """list[str] -> (c_char_p array or None, count), bytes kept alive
    by the array's own references for the duration of the call."""
    if not items:
        return None, 0
    encoded = [_encode(s, "set/assume entry") for s in items]
    return (ctypes.c_char_p * len(encoded))(*encoded), len(encoded)


# One set entry, exactly as the engine can consume it: a parser
# identifier (parser.hpp: [A-Za-z_][A-Za-z0-9_]*) and a numeric
# literal strtold consumes in full -- decimal, hex float or
# inf (nan matches the shape, then _check_set_value rejects it).  Since round 993 the ABI/CLI check this at the origin too;
# this guard stays so the error names the entry before the call
# ("a=junk", "a=2junk" and "a=1/3" must never bind 0, 2 and 1).
_SET_ENTRY = re.compile(
    r"\s*([A-Za-z_][A-Za-z0-9_]*)\s*=\s*"
    r"([+-]?(?:inf(?:inity)?|nan(?:\([A-Za-z0-9_]*\))?"
    r"|0[xX](?:[0-9a-fA-F]+(?:\.[0-9a-fA-F]*)?|\.[0-9a-fA-F]+)"
    r"(?:[pP][+-]?\d+)?"
    r"|(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?))\s*",
    re.IGNORECASE,
)


# Names the parser never resolves as parameters (parser.hpp
# atom()): the variable, scoped variables and the constants.
# Binding one would be a dead parameter the expression silently
# ignores.  A bare function name ("sin") IS a parameter in the
# grammar, and so are "v" and "y100", so they stay allowed.
_RESERVED = frozenset(
    {"x", "y", "z", "yp", "w", "pi", "e", "inf"})
_RESERVED_YN = re.compile(r"y\d{1,2}")

# A finite literal outside the long-double range would become
# inf (above the max) or 0 (nonzero, below half the smallest
# subnormal); the ABI rejects that since round 993, and this
# guard names it first.  Explicit inf stays allowed; nan is
# rejected (round 1000: it is the unbound-parameter sentinel).
_LD_MAX = Decimal("1.18973149535723176502e4932")
_LD_MIN_HALF = Decimal("1.82259976594123730127e-4951")


def _check_set_value(entry: str, value: str) -> None:
    body = value.lstrip("+-").lower()
    if body.startswith("nan"):
        # Round 1000: NaN is the engine's unbound-parameter
        # sentinel, so a nan binding silently vanished and the
        # result came back symbolic.  Reject it here (and the
        # ABI/CLI do too); inf still binds and evaluates.
        raise ValueError(
            f"set value cannot be nan in {entry!r}: a nan binding "
            f"cannot be represented; leave the parameter unbound "
            f"for a symbolic result")
    if body.startswith("inf"):
        return
    if body.startswith("0x"):
        mant, _, exp = body[2:].partition("p")
        digits = mant.replace(".", "")
        if not digits.strip("0"):
            return
        if exp and (len(exp.lstrip("+-")) > 7
                    or abs(int(exp)) > 4 * len(value) + 17000):
            magnitude = Decimal(0) if exp.startswith("-") \
                else Decimal("Infinity")
        else:
            shift = (int(exp) if exp else 0) \
                - 4 * len(mant.partition(".")[2])
            magnitude = Decimal(int(digits, 16)) * Decimal(2) ** shift
    else:
        if not body.partition("e")[0].replace(".", "").strip("0"):
            return
        try:
            magnitude = abs(Decimal(value))
        except InvalidOperation:
            # Exponent too large even for Decimal: its sign decides,
            # the mantissa string being far too short to offset it.
            exponent = body.rpartition("e")[2]
            magnitude = Decimal(0) if exponent.startswith("-") \
                else Decimal("Infinity")
    if magnitude > _LD_MAX:
        raise ValueError(
            f"set value overflows long double in {entry!r}; "
            f"use inf explicitly if that is meant")
    if magnitude < _LD_MIN_HALF:
        raise ValueError(
            f"set value underflows long double to 0 in {entry!r}")


def _set_entry(entry) -> str:
    if not isinstance(entry, str):
        raise TypeError(
            f"set entry must be str, got {type(entry).__name__}")
    match = _SET_ENTRY.fullmatch(entry)
    if match is None:
        raise ValueError(
            f"set entry must be 'name=value' with a numeric value, "
            f"got {entry!r}")
    name, value = match.group(1), match.group(2)
    if name in _RESERVED or _RESERVED_YN.fullmatch(name):
        raise ValueError(
            f"set name {name!r} is reserved by the parser and "
            f"cannot be bound as a parameter")
    _check_set_value(entry, value)
    # Normalise away surrounding space: the ABI would otherwise
    # keep it in the parameter name, binding a dead parameter.
    return f"{name}={value}"


def _set_items(bindings) -> list:
    if bindings is None:
        return []
    if isinstance(bindings, Mapping):
        items = []
        for name, value in bindings.items():
            if not isinstance(name, str):
                raise TypeError(
                    f"set name must be str, got {type(name).__name__}"
                )
            if isinstance(value, bool) or not isinstance(
                value, (int, float, str)
            ):
                raise TypeError(
                    f"set value for {name!r} must be int, float or str"
                )
            # repr keeps full float precision (repr(0.1) round-trips).
            items.append(_set_entry(
                f"{name}={value!r}" if isinstance(value, float)
                else f"{name}={value}"))
        return items
    if isinstance(bindings, str):
        return [_set_entry(bindings)]
    if isinstance(bindings, (bytes, bytearray, memoryview,
                             set, frozenset)):
        # A set/frozenset would apply entries in hash order, so
        # {"a=2", "a=3"} would bind whichever came last that run;
        # byte containers would iterate ints, not entries.  The
        # order-loss misread rejected for conditions/xs.
        raise TypeError(
            "set must be a mapping, a string or an ordered "
            f"iterable of strings, not {type(bindings).__name__}")
    try:
        entries = list(bindings)
    except TypeError:
        raise TypeError(
            "set must be a mapping, a string or an ordered "
            "iterable of strings, not "
            f"{type(bindings).__name__}") from None
    return [_set_entry(entry) for entry in entries]


# The ABI routes a bare "name<op>0", "name<op>name" or
# "name<op>number" assumption straight to assumeParam/assumeRel,
# which create a parameter of that name without the parser ever
# resolving it -- so "x>0" and "a>pi" would declare assumptions
# about a dead parameter ("a>pi" does not mean a exceeds the
# constant pi).  Reject reserved names in exactly those forms;
# compound or spaced forms ("a+pi>0", "a > pi") reach the parser,
# where pi is the constant, and stay allowed.
_ASSUME_BARE = re.compile(
    r"([A-Za-z_][A-Za-z0-9_]*)(?:>=|<=|!=|>|<)([\s\S]+)")
_IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")
_ASSUME_NUM = re.compile(
    r"\s*[+-]?(?:0[xX](?:[0-9a-fA-F]+(?:\.[0-9a-fA-F]*)?"
    r"|\.[0-9a-fA-F]+)(?:[pP][+-]?\d+)?"
    r"|(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?)")


def _assume_entry(entry) -> str:
    if not isinstance(entry, str):
        raise TypeError(
            f"assume entry must be str, got {type(entry).__name__}")
    match = _ASSUME_BARE.fullmatch(entry)
    if match is not None:
        lhs, rhs = match.group(1), match.group(2)
        # Mirror the ABI routing: bare only when the right side is
        # "0", a bare name, or a number finite as a double
        # (strtold skips leading space, hence "x> 0" is bare too).
        bare_rhs = rhs == "0" or _IDENT.fullmatch(rhs) is not None
        if not bare_rhs and _ASSUME_NUM.fullmatch(rhs) is not None:
            try:
                value = float.fromhex(rhs) if "0x" in rhs.lower() \
                    else float(rhs)
            except OverflowError:
                value = float("inf")
            bare_rhs = value == value and abs(value) != float("inf")
        if bare_rhs:
            for name in (lhs, rhs):
                if name in _RESERVED or name == "nan" or _RESERVED_YN.fullmatch(name):
                    raise ValueError(
                        f"assume name {name!r} is reserved by the "
                        f"parser and cannot be assumed as a "
                        f"parameter; write it as an expression "
                        f"(e.g. 'a > pi') if the constant is meant")
    return entry


def _assume_items(assume) -> list:
    if assume is None:
        return []
    if isinstance(assume, str):
        return [_assume_entry(assume)]
    if isinstance(assume, (Mapping, bytes, bytearray, memoryview,
                           set, frozenset)):
        # A mapping would iterate its keys, a set/frozenset would
        # apply assumptions in hash order, byte containers would
        # iterate ints: all silent misreads, as with set/xs.
        raise TypeError(
            "assume must be a string or an ordered iterable of "
            f"strings, not {type(assume).__name__}")
    try:
        items = list(assume)
    except TypeError:
        raise TypeError(
            "assume must be a string or an ordered iterable of "
            f"strings, not {type(assume).__name__}") from None
    return [_assume_entry(entry) for entry in items]


def _tol_value(tol) -> float:
    if tol is None:
        return 0.0  # ABI: <= 0 keeps the engine default
    if isinstance(tol, (bool, str, bytes)):
        raise TypeError("tol must be a positive and finite number, "
                        "not bool/str")
    tol = float(tol)
    # Finite matters: an infinite tol would reach the engine as
    # kTol=inf and make quadrature accept any error estimate.
    if not 0.0 < tol < float("inf"):
        raise ValueError("tol must be positive and finite")
    return tol


def _x_value(x) -> float:
    # bool is an int subclass and float("2") parses: both would be
    # silent misreads of a programming error, as with set/tol.
    # Other numeric types (Fraction, Decimal, numpy scalars) keep
    # working through float().  inf/nan stay allowed: x is an
    # evaluation point, and the engine defines its semantics there.
    if isinstance(x, (bool, str, bytes)):
        raise TypeError(f"x must be a number, not {type(x).__name__}")
    return float(x)


def _precise_value(precise) -> int:
    # Truthiness must not enable precise mode: precise="false"
    # is a programming error, not a request for long double.
    if not isinstance(precise, bool):
        raise TypeError(
            f"precise must be bool, got {type(precise).__name__}")
    return 1 if precise else 0


def _points_array(xs) -> array:
    """xs -> array('d'), rejecting silent misreads: a mapping would
    iterate its keys as points, a set/frozenset would lose the
    point order the positional result array corresponds to, byte
    containers (bytes/bytearray/byte-format memoryview) would
    iterate byte values as points, and bool/str elements would
    convert to 1.0/parse.  An array('d') is already doubles -- no
    bool/str can hide in it -- so it takes the no-scan fast path
    (copied at C speed); other iterables pay one C-speed type
    census."""
    if isinstance(xs, array) and xs.typecode == "d":
        return array("d", xs)
    if isinstance(xs, (str, bytes, bytearray, Mapping,
                       set, frozenset)) or (
            isinstance(xs, memoryview)
            and xs.format in ("B", "b", "c")):
        raise TypeError(
            f"xs must be an ordered iterable of numbers, not "
            f"{type(xs).__name__}")
    try:
        items = list(xs)
    except TypeError:
        raise TypeError(
            "xs must be an iterable of numbers, not "
            f"{type(xs).__name__}") from None
    if {bool, str, bytes} & set(map(type, items)):
        raise TypeError("xs elements must be numbers, not bool/str")
    return array("d", items)


def eval(expr: str, x: float = 0.0, *, set=None, assume=None,
         tol: Optional[float] = None, precise: bool = False) -> Result:
    """Evaluate ``expr`` at ``x`` (``x`` is ignored for symbolic
    results, which keep their free parameters).

    ``set`` binds parameters: a mapping ``{"a": 2}``, one
    ``"name=value"`` string, or an iterable of such strings; the
    name must be an identifier the parser resolves as a parameter
    (``x``/``y``/``z``/``yp``/``w``/``pi``/``e``/``inf``/``y1``..
    ``y99`` are reserved and raise :class:`ValueError`) and the
    value a numeric literal consumed in full within the
    long-double range (``"a=junk"`` raises instead of silently
    binding ``a=0``; ``"a=1e9999"`` raises instead of silently
    binding ``inf`` -- write ``inf`` explicitly for that).
    ``assume`` is one assumption string or
    an iterable of them (``"a>0"``, ``"a>b"``, ``"a+b>0"``); a bare
    assumption about a reserved name (``"x>0"``, ``"a>pi"``) raises
    :class:`ValueError` instead of assuming a dead parameter --
    write ``"a > pi"`` for the constant.  A set/frozenset `set`/`assume`
    raises :class:`TypeError`: entries would apply in hash order,
    so ``{"a=2", "a=3"}`` could bind either value from run to run.
    ``tol``
    is the quadrature tolerance (positive and finite; the engine
    default applies when omitted); ``precise`` selects long-double
    evaluation (the CLI ``--precise``; ``Result.text`` then carries
    the extra digits, ``value`` stays a Python float).  ``x`` must
    be a number (not bool/str) and ``precise`` must be bool --
    silent misreads raise :class:`TypeError` instead.

    Raises :class:`SapyaError` on any engine failure.
    """
    set_arr, n_set = _str_array(_set_items(set))
    assume_arr, n_assume = _str_array(_assume_items(assume))
    ptr = _lib.sapya_eval(
        _encode(expr, "expr"), _x_value(x),
        set_arr, n_set, assume_arr, n_assume,
        _tol_value(tol), _precise_value(precise),
    )
    if not ptr:
        raise SapyaError("engine returned no result")
    try:
        r = ptr.contents
        error = r.error.decode() if r.error else ""
        if error:
            raise SapyaError(error)
        conditions = r.conditions.decode() if r.conditions else ""
        return Result(
            text=r.text.decode() if r.text else "",
            conditions=tuple(conditions.split("\n")) if conditions else (),
            value=r.value if r.has_value else None,
            is_symbolic=bool(r.is_symbolic),
        )
    finally:
        _lib.sapya_free_result(ptr)


def eval_many(expr: str, xs: Iterable[float], *, set=None, assume=None,
              tol: Optional[float] = None) -> array:
    """Evaluate ``expr`` at every point of ``xs``, in batch.

    Returns an ``array('d')`` of the same length.  The expression must
    be numeric at those points: free parameters, free ``y``/``z`` or
    unbound conditions raise :class:`SapyaError` rather than silently
    producing NaNs.  This is the fast path -- one call for the whole
    batch, vectorised inside the engine where the tape applies;
    passing an ``array('d')`` also skips the element type scan.
    Bool/str elements, a mapping ``xs``, a set/frozenset ``xs``
    (its order is not the caller's, and the result is positional)
    and byte containers raise :class:`TypeError`.
    An empty ``xs`` returns an empty array; its bindings are still
    type-checked, though the engine does not validate them.
    """
    points = _points_array(xs)
    out = array("d", bytes(8 * len(points)))
    if not points:
        # An empty batch is a no-op by contract, but its inputs are
        # still type-checked here (binding entry types, expr type,
        # tol) so a programming error does not pass silently.  The
        # engine is not asked to validate binding semantics.
        _str_array(_set_items(set))
        _str_array(_assume_items(assume))
        _encode(expr, "expr")
        _tol_value(tol)
        return out
    set_arr, n_set = _str_array(_set_items(set))
    assume_arr, n_assume = _str_array(_assume_items(assume))
    error = ctypes.c_char_p()
    rc = _lib.sapya_eval_many(
        _encode(expr, "expr"),
        (ctypes.c_double * len(points)).from_buffer(points), len(points),
        (ctypes.c_double * len(out)).from_buffer(out),
        set_arr, n_set, assume_arr, n_assume,
        _tol_value(tol), ctypes.byref(error),
    )
    if rc != 0:
        message = error.value.decode() if error.value else "eval_many failed"
        if error.value:
            _lib.sapya_free(error)
        raise SapyaError(message)
    return out
