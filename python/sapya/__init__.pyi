"""Type stubs for the Sapya Python front end.

Mirrors ``sapya/__init__.py`` exactly: the same names, signatures and
defaults.  ``set`` binds parameters (a mapping of ``int``/``float``/
``str`` values, one ``"name=value"`` string, or an iterable of them;
entries are grammar-checked -- malformed, reserved-name
(``x``/``y``/``z``/``yp``/``w``/``pi``/``e``/``inf``/``y1``..``y99``)
or out-of-long-double-range entries raise ``ValueError``);
``assume`` is one assumption string or an iterable of them (a bare
assumption about a reserved name, ``"x>0"``/``"a>pi"``, raises
``ValueError``; ``"a > pi"`` is the constant).  A set/frozenset `set`/`assume`
raises ``TypeError`` (entries would apply in hash order).  Engine
failures raise :class:`SapyaError`; a genuinely infinite/NaN engine
result comes back as that float.
"""

from array import array
from dataclasses import dataclass
from typing import Iterable, Mapping, Optional, Union

__all__ = ["eval", "eval_many", "Result", "SapyaError", "__version__"]

__version__: str

_SetValue = Union[int, float, str]
_Set = Union[Mapping[str, _SetValue], str, Iterable[str]]
_Assume = Union[str, Iterable[str]]

class SapyaError(Exception):
    """The engine refused the expression; str() is its message."""

@dataclass(frozen=True)
class Result:
    """One evaluation.

    ``conditions`` holds the side conditions as a tuple of separate
    strings and
    may accompany a numeric result too.  ``value`` is the float when
    the result is a plain number, else ``None``; ``is_symbolic`` says
    ``text`` is a symbolic form with free parameters.  Fields are
    validated at construction, so a ``Result`` is immutable and
    hashable all the way down.
    """

    text: str
    conditions: tuple[str, ...]
    value: Optional[float]
    is_symbolic: bool
    def __post_init__(self) -> None: ...
    def __str__(self) -> str: ...
    def __float__(self) -> float: ...

def eval(
    expr: str,
    x: float = ...,
    *,
    set: Optional[_Set] = ...,
    assume: Optional[_Assume] = ...,
    tol: Optional[float] = ...,
    precise: bool = ...,
) -> Result:
    """Evaluate ``expr`` at ``x`` (ignored for symbolic results).

    ``tol`` is the quadrature tolerance (positive and finite;
    engine default when omitted); ``precise`` selects long-double
    evaluation, with the extra digits in ``Result.text``.  ``x``
    must be a number (not bool/str) and precise must be bool.
    Raises :class:`SapyaError` on any engine failure.
    """
    ...

def eval_many(
    expr: str,
    xs: Iterable[float],
    *,
    set: Optional[_Set] = ...,
    assume: Optional[_Assume] = ...,
    tol: Optional[float] = ...,
) -> array[float]:
    """Evaluate ``expr`` at every point of ``xs``, in batch.

    Returns an ``array('d')`` of the same length.  The expression
    must be numeric at those points: free parameters, free ``y``/``z``
    or unbound conditions raise :class:`SapyaError`.  Bool/str
    elements, a mapping/set/frozenset ``xs`` and byte containers
    raise ``TypeError``.  An empty ``xs``
    returns an empty array, with bindings still type-checked
    (the engine does not validate them).
    """
    ...
