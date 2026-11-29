"""Exact algebraic number fields with pure-rational sign decisions and mpmath.iv certification.

Provides:
- QSqrt3: Q(sqrt(3))
- QSqrt23: Q(sqrt(2), sqrt(3))
- QuadExtQSqrt3: K = Q(sqrt(3))(sqrt(Delta)) for positive nonsquare Delta in Q(sqrt(3))

All equality tests and sign() comparisons are 100% exact rational arithmetic
(zero floating-point heuristics). Independent mpmath.iv interval evaluation is
provided for cross-certification and numerical display.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
import math
from typing import Union

import mpmath as mp

ScalarLike = Union[int, Fraction]


def _is_rational_square(q: Fraction) -> bool:
    if q < 0:
        return False
    rn = math.isqrt(q.numerator)
    rd = math.isqrt(q.denominator)
    return rn * rn == q.numerator and rd * rd == q.denominator


def _rational_sqrt(q: Fraction) -> Fraction | None:
    if q < 0:
        return None
    rn = math.isqrt(q.numerator)
    rd = math.isqrt(q.denominator)
    if rn * rn == q.numerator and rd * rd == q.denominator:
        return Fraction(rn, rd)
    return None


@lru_cache(maxsize=256)
def _is_square_in_qsqrt3(a: Fraction, b: Fraction) -> bool:
    """Exact decision: is a + b*sqrt(3) > 0 a square (s + t*sqrt(3))^2 in Q(sqrt(3))?"""
    if b == 0:
        return _is_rational_square(a) or _is_rational_square(a / 3)
    r = _rational_sqrt(a * a - 3 * b * b)
    if r is None:
        return False
    # Need s^2 = (a +- r)/2 and 3 t^2 = (a -+ r)/2 both rational squares
    for s2, t2_3 in (((a + r) / 2, (a - r) / 2), ((a - r) / 2, (a + r) / 2)):
        if _is_rational_square(s2) and _is_rational_square(t2_3 / 3):
            return True
    return False


def _frac(x: ScalarLike) -> Fraction:
    if isinstance(x, Fraction):
        return x
    if isinstance(x, int):
        return Fraction(x, 1)
    raise TypeError(f"Expected int or Fraction, got {type(x).__name__}")


def _sign_qsqrt2(a: Fraction, b: Fraction) -> int:
    """Exact sign of a + b*sqrt(2) for rational a, b."""
    if a == 0 and b == 0:
        return 0
    if a >= 0 and b >= 0:
        return 1
    if a <= 0 and b <= 0:
        return -1
    diff = a * a - 2 * b * b
    if diff == 0:
        raise ValueError("Irrationality violation: a^2 == 2*b^2 for nonzero rationals")
    if a > 0:
        return 1 if diff > 0 else -1
    return -1 if diff > 0 else 1


@dataclass(frozen=True)
class QSqrt3:
    """Exact element a + b*sqrt(3) in Q(sqrt(3))."""

    a: Fraction
    b: Fraction = Fraction(0)

    def __post_init__(self) -> None:
        object.__setattr__(self, "a", _frac(self.a))
        object.__setattr__(self, "b", _frac(self.b))

    @classmethod
    def coerce(cls, x: Union["QSqrt3", ScalarLike]) -> "QSqrt3":
        if isinstance(x, cls):
            return x
        return cls(_frac(x), Fraction(0))

    @classmethod
    def sqrt3(cls) -> "QSqrt3":
        return cls(Fraction(0), Fraction(1))

    def is_zero(self) -> bool:
        return self.a == 0 and self.b == 0

    def sign(self) -> int:
        if self.a == 0 and self.b == 0:
            return 0
        if self.a >= 0 and self.b >= 0:
            return 1
        if self.a <= 0 and self.b <= 0:
            return -1
        diff = self.a * self.a - 3 * self.b * self.b
        if diff == 0:
            raise ValueError("Irrationality violation: a^2 == 3*b^2 for nonzero rationals")
        if self.a > 0:
            return 1 if diff > 0 else -1
        return -1 if diff > 0 else 1

    def conj(self) -> "QSqrt3":
        return QSqrt3(self.a, -self.b)

    def norm(self) -> Fraction:
        return self.a * self.a - 3 * self.b * self.b

    def __neg__(self) -> "QSqrt3":
        return QSqrt3(-self.a, -self.b)

    def __add__(self, other: Union["QSqrt3", ScalarLike]) -> "QSqrt3":
        o = QSqrt3.coerce(other)
        return QSqrt3(self.a + o.a, self.b + o.b)

    def __radd__(self, other: ScalarLike) -> "QSqrt3":
        return QSqrt3.coerce(other) + self

    def __sub__(self, other: Union["QSqrt3", ScalarLike]) -> "QSqrt3":
        o = QSqrt3.coerce(other)
        return QSqrt3(self.a - o.a, self.b - o.b)

    def __rsub__(self, other: ScalarLike) -> "QSqrt3":
        return QSqrt3.coerce(other) - self

    def __mul__(self, other: Union["QSqrt3", ScalarLike]) -> "QSqrt3":
        o = QSqrt3.coerce(other)
        return QSqrt3(self.a * o.a + 3 * self.b * o.b, self.a * o.b + self.b * o.a)

    def __rmul__(self, other: ScalarLike) -> "QSqrt3":
        return QSqrt3.coerce(other) * self

    def inv(self) -> "QSqrt3":
        n = self.norm()
        if n == 0:
            raise ZeroDivisionError("Division by zero in QSqrt3")
        return QSqrt3(self.a / n, -self.b / n)

    def __truediv__(self, other: Union["QSqrt3", ScalarLike]) -> "QSqrt3":
        return self * QSqrt3.coerce(other).inv()

    def __rtruediv__(self, other: ScalarLike) -> "QSqrt3":
        return QSqrt3.coerce(other) * self.inv()

    def __lt__(self, other: Union["QSqrt3", ScalarLike]) -> bool:
        return (self - QSqrt3.coerce(other)).sign() < 0

    def __le__(self, other: Union["QSqrt3", ScalarLike]) -> bool:
        return (self - QSqrt3.coerce(other)).sign() <= 0

    def __gt__(self, other: Union["QSqrt3", ScalarLike]) -> bool:
        return (self - QSqrt3.coerce(other)).sign() > 0

    def __ge__(self, other: Union["QSqrt3", ScalarLike]) -> bool:
        return (self - QSqrt3.coerce(other)).sign() >= 0

    def to_mpf(self, dps: int = 50) -> mp.mpf:
        with mp.workdps(dps):
            return mp.mpf(self.a.numerator) / mp.mpf(self.a.denominator) + (
                mp.mpf(self.b.numerator) / mp.mpf(self.b.denominator)
            ) * mp.sqrt(3)

    def to_iv(self, dps: int = 80):
        with mp.workdps(dps):
            iv = mp.iv
            old_dps = iv.dps
            iv.dps = dps
            try:
                qa = iv.mpf(self.a.numerator) / iv.mpf(self.a.denominator)
                qb = iv.mpf(self.b.numerator) / iv.mpf(self.b.denominator)
                return qa + qb * iv.sqrt(3)
            finally:
                iv.dps = old_dps

    def __float__(self) -> float:
        return float(self.to_mpf(30))

    def __repr__(self) -> str:
        return f"QSqrt3({self.a}, {self.b})"


@dataclass(frozen=True)
class QSqrt23:
    """Exact element a + b*sqrt(2) + c*sqrt(3) + d*sqrt(6) in Q(sqrt(2), sqrt(3))."""

    a: Fraction
    b: Fraction = Fraction(0)
    c: Fraction = Fraction(0)
    d: Fraction = Fraction(0)

    def __post_init__(self) -> None:
        object.__setattr__(self, "a", _frac(self.a))
        object.__setattr__(self, "b", _frac(self.b))
        object.__setattr__(self, "c", _frac(self.c))
        object.__setattr__(self, "d", _frac(self.d))

    @classmethod
    def coerce(cls, x: Union["QSqrt23", ScalarLike]) -> "QSqrt23":
        if isinstance(x, cls):
            return x
        return cls(_frac(x))

    @classmethod
    def sqrt2(cls) -> "QSqrt23":
        return cls(0, 1, 0, 0)

    @classmethod
    def sqrt3(cls) -> "QSqrt23":
        return cls(0, 0, 1, 0)

    @classmethod
    def sqrt6(cls) -> "QSqrt23":
        return cls(0, 0, 0, 1)

    def is_zero(self) -> bool:
        return self.a == 0 and self.b == 0 and self.c == 0 and self.d == 0

    def sign(self) -> int:
        su = _sign_qsqrt2(self.a, self.b)
        sv = _sign_qsqrt2(self.c, self.d)
        if sv == 0:
            return su
        if su == 0 or su == sv:
            return sv
        # Compare u^2 vs 3*v^2 inside Q(sqrt(2)):
        # u^2 = (a^2 + 2 b^2) + (2ab) sqrt(2)
        # 3 v^2 = (3 c^2 + 6 d^2) + (6cd) sqrt(2)
        p = self.a * self.a + 2 * self.b * self.b - 3 * self.c * self.c - 6 * self.d * self.d
        q = 2 * self.a * self.b - 6 * self.c * self.d
        sd = _sign_qsqrt2(p, q)
        if sd == 0:
            raise ValueError("Linear independence violation in Q(sqrt(2), sqrt(3))")
        return (1 if sd > 0 else -1) if su > 0 else (-1 if sd > 0 else 1)

    def __neg__(self) -> "QSqrt23":
        return QSqrt23(-self.a, -self.b, -self.c, -self.d)

    def __add__(self, other: Union["QSqrt23", ScalarLike]) -> "QSqrt23":
        o = QSqrt23.coerce(other)
        return QSqrt23(self.a + o.a, self.b + o.b, self.c + o.c, self.d + o.d)

    def __radd__(self, other: ScalarLike) -> "QSqrt23":
        return QSqrt23.coerce(other) + self

    def __sub__(self, other: Union["QSqrt23", ScalarLike]) -> "QSqrt23":
        o = QSqrt23.coerce(other)
        return QSqrt23(self.a - o.a, self.b - o.b, self.c - o.c, self.d - o.d)

    def __rsub__(self, other: ScalarLike) -> "QSqrt23":
        return QSqrt23.coerce(other) - self

    def __mul__(self, other: Union["QSqrt23", ScalarLike]) -> "QSqrt23":
        o = QSqrt23.coerce(other)
        r0 = self.a * o.a + 2 * self.b * o.b + 3 * self.c * o.c + 6 * self.d * o.d
        r1 = self.a * o.b + self.b * o.a + 3 * (self.c * o.d + self.d * o.c)
        r2 = self.a * o.c + self.c * o.a + 2 * (self.b * o.d + self.d * o.b)
        r3 = self.a * o.d + self.d * o.a + self.b * o.c + self.c * o.b
        return QSqrt23(r0, r1, r2, r3)

    def __rmul__(self, other: ScalarLike) -> "QSqrt23":
        return QSqrt23.coerce(other) * self

    def inv(self) -> "QSqrt23":
        if self.is_zero():
            raise ZeroDivisionError("Division by zero in QSqrt23")
        # x = u + v*sqrt(3); conj_3(x) = u - v*sqrt(3)
        c3 = QSqrt23(self.a, self.b, -self.c, -self.d)
        # x * c3 = p + q*sqrt(2)
        p = self.a * self.a + 2 * self.b * self.b - 3 * self.c * self.c - 6 * self.d * self.d
        q = 2 * self.a * self.b - 6 * self.c * self.d
        denom = p * p - 2 * q * q
        if denom == 0:
            raise ZeroDivisionError("Degenerate norm in QSqrt23")
        inv_pq = QSqrt23(p / denom, -q / denom, 0, 0)
        return c3 * inv_pq

    def __truediv__(self, other: Union["QSqrt23", ScalarLike]) -> "QSqrt23":
        return self * QSqrt23.coerce(other).inv()

    def __rtruediv__(self, other: ScalarLike) -> "QSqrt23":
        return QSqrt23.coerce(other) * self.inv()

    def __lt__(self, other: Union["QSqrt23", ScalarLike]) -> bool:
        return (self - QSqrt23.coerce(other)).sign() < 0

    def __le__(self, other: Union["QSqrt23", ScalarLike]) -> bool:
        return (self - QSqrt23.coerce(other)).sign() <= 0

    def __gt__(self, other: Union["QSqrt23", ScalarLike]) -> bool:
        return (self - QSqrt23.coerce(other)).sign() > 0

    def __ge__(self, other: Union["QSqrt23", ScalarLike]) -> bool:
        return (self - QSqrt23.coerce(other)).sign() >= 0

    def to_mpf(self, dps: int = 50) -> mp.mpf:
        with mp.workdps(dps):
            s2 = mp.sqrt(2)
            s3 = mp.sqrt(3)
            s6 = mp.sqrt(6)
            return (
                mp.mpf(self.a.numerator) / mp.mpf(self.a.denominator)
                + (mp.mpf(self.b.numerator) / mp.mpf(self.b.denominator)) * s2
                + (mp.mpf(self.c.numerator) / mp.mpf(self.c.denominator)) * s3
                + (mp.mpf(self.d.numerator) / mp.mpf(self.d.denominator)) * s6
            )

    def to_iv(self, dps: int = 80):
        with mp.workdps(dps):
            iv = mp.iv
            old_dps = iv.dps
            iv.dps = dps
            try:
                s2 = iv.sqrt(2)
                s3 = iv.sqrt(3)
                s6 = iv.sqrt(6)
                return (
                    iv.mpf(self.a.numerator) / iv.mpf(self.a.denominator)
                    + (iv.mpf(self.b.numerator) / iv.mpf(self.b.denominator)) * s2
                    + (iv.mpf(self.c.numerator) / iv.mpf(self.c.denominator)) * s3
                    + (iv.mpf(self.d.numerator) / iv.mpf(self.d.denominator)) * s6
                )
            finally:
                iv.dps = old_dps

    def __float__(self) -> float:
        return float(self.to_mpf(30))


@dataclass(frozen=True)
class QuadExtQSqrt3:
    """Exact element u + v*sqrt(delta) in K = Q(sqrt(3))(sqrt(delta)).

    Requires delta in QSqrt3 to be strictly positive and nonsquare in Q(sqrt(3)).
    """

    u: QSqrt3
    v: QSqrt3
    delta: QSqrt3

    def __post_init__(self) -> None:
        u = QSqrt3.coerce(self.u)
        v = QSqrt3.coerce(self.v)
        d = QSqrt3.coerce(self.delta)
        if d.sign() <= 0:
            raise ValueError(f"Quadratic extension requires delta > 0, got {d}")
        if _is_square_in_qsqrt3(d.a, d.b):
            raise ValueError(f"Quadratic extension requires delta nonsquare in Q(sqrt(3)), got {d}")
        object.__setattr__(self, "u", u)
        object.__setattr__(self, "v", v)
        object.__setattr__(self, "delta", d)

    def _coerce(self, other: Union["QuadExtQSqrt3", QSqrt3, ScalarLike]) -> "QuadExtQSqrt3":
        if isinstance(other, QuadExtQSqrt3):
            if other.delta != self.delta:
                raise ValueError("Cannot combine QuadExtQSqrt3 elements with different delta")
            return other
        return QuadExtQSqrt3(QSqrt3.coerce(other), QSqrt3(0), self.delta)

    @classmethod
    def from_qsqrt3(cls, x: Union[QSqrt3, ScalarLike], delta: QSqrt3) -> "QuadExtQSqrt3":
        return cls(QSqrt3.coerce(x), QSqrt3(0), delta)

    @classmethod
    def sqrt_delta(cls, delta: QSqrt3) -> "QuadExtQSqrt3":
        return cls(QSqrt3(0), QSqrt3(1), delta)

    def is_zero(self) -> bool:
        return self.u.is_zero() and self.v.is_zero()

    def sign(self) -> int:
        su = self.u.sign()
        sv = self.v.sign()
        if sv == 0:
            return su
        if su == 0 or su == sv:
            return sv
        diff = self.u * self.u - self.v * self.v * self.delta
        sd = diff.sign()
        if sd == 0:
            raise ValueError(
                "Zero norm encountered: delta is a square in Q(sqrt(3)), violating field assumption"
            )
        return (1 if sd > 0 else -1) if su > 0 else (-1 if sd > 0 else 1)

    def __neg__(self) -> "QuadExtQSqrt3":
        return QuadExtQSqrt3(-self.u, -self.v, self.delta)

    def __add__(self, other: Union["QuadExtQSqrt3", QSqrt3, ScalarLike]) -> "QuadExtQSqrt3":
        o = self._coerce(other)
        return QuadExtQSqrt3(self.u + o.u, self.v + o.v, self.delta)

    def __radd__(self, other: Union[QSqrt3, ScalarLike]) -> "QuadExtQSqrt3":
        return self._coerce(other) + self

    def __sub__(self, other: Union["QuadExtQSqrt3", QSqrt3, ScalarLike]) -> "QuadExtQSqrt3":
        o = self._coerce(other)
        return QuadExtQSqrt3(self.u - o.u, self.v - o.v, self.delta)

    def __rsub__(self, other: Union[QSqrt3, ScalarLike]) -> "QuadExtQSqrt3":
        return self._coerce(other) - self

    def __mul__(self, other: Union["QuadExtQSqrt3", QSqrt3, ScalarLike]) -> "QuadExtQSqrt3":
        o = self._coerce(other)
        nu = self.u * o.u + self.v * o.v * self.delta
        nv = self.u * o.v + self.v * o.u
        return QuadExtQSqrt3(nu, nv, self.delta)

    def __rmul__(self, other: Union[QSqrt3, ScalarLike]) -> "QuadExtQSqrt3":
        return self._coerce(other) * self

    def inv(self) -> "QuadExtQSqrt3":
        denom = self.u * self.u - self.v * self.v * self.delta
        if denom.is_zero():
            raise ZeroDivisionError("Division by zero (or square delta) in QuadExtQSqrt3")
        return QuadExtQSqrt3(self.u / denom, (-self.v) / denom, self.delta)

    def __truediv__(self, other: Union["QuadExtQSqrt3", QSqrt3, ScalarLike]) -> "QuadExtQSqrt3":
        return self * self._coerce(other).inv()

    def __rtruediv__(self, other: Union[QSqrt3, ScalarLike]) -> "QuadExtQSqrt3":
        return self._coerce(other) * self.inv()

    def __lt__(self, other: Union["QuadExtQSqrt3", QSqrt3, ScalarLike]) -> bool:
        return (self - self._coerce(other)).sign() < 0

    def __le__(self, other: Union["QuadExtQSqrt3", QSqrt3, ScalarLike]) -> bool:
        return (self - self._coerce(other)).sign() <= 0

    def __gt__(self, other: Union["QuadExtQSqrt3", QSqrt3, ScalarLike]) -> bool:
        return (self - self._coerce(other)).sign() > 0

    def __ge__(self, other: Union["QuadExtQSqrt3", QSqrt3, ScalarLike]) -> bool:
        return (self - self._coerce(other)).sign() >= 0

    def to_mpf(self, dps: int = 50) -> mp.mpf:
        with mp.workdps(dps):
            return self.u.to_mpf(dps) + self.v.to_mpf(dps) * mp.sqrt(self.delta.to_mpf(dps))

    def to_iv(self, dps: int = 80):
        with mp.workdps(dps):
            iv = mp.iv
            old_dps = iv.dps
            iv.dps = dps
            try:
                return self.u.to_iv(dps) + self.v.to_iv(dps) * iv.sqrt(self.delta.to_iv(dps))
            finally:
                iv.dps = old_dps

    def __float__(self) -> float:
        return float(self.to_mpf(30))
