"""Exact Q(sqrt(3), sqrt(11)) construction of Pfender's 11-vertex 4-chromatic penny graph G11.

Attributed to Flo Pfender (2012), minimality n_min(chi=4) = 11 argued by Paul Wollan,
photographed/popularized by David Eppstein (Aug 2017, Wikimedia Commons File:Penny_graph.jpg).

Structure: Two 6-vertex 4-triangle fans F4 (spanning 240 deg around centers v4, v1) sharing
apex v0 and closed by unit edge v3-v2, realizing a (sqrt(3), sqrt(3), 1) triangle with both
fans flipped outward. Every coordinate lies exactly in QuadExtQSqrt3(delta=QSqrt3(11)).
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Tuple

from ..fields import QSqrt3, QuadExtQSqrt3


@dataclass(frozen=True)
class G11Construction:
    names: list[str]
    coords: list[Tuple[QuadExtQSqrt3, QuadExtQSqrt3]]
    full_edges: list[Tuple[int, int]]


def _rot60_exact(
    x: QuadExtQSqrt3, y: QuadExtQSqrt3, sign: int
) -> Tuple[QuadExtQSqrt3, QuadExtQSqrt3]:
    """Rotate (x, y) by sign * 60 degrees exactly over Q(sqrt(3))(sqrt(11))."""
    c60 = QSqrt3(Fraction(1, 2), 0)
    s60 = QSqrt3(0, Fraction(sign, 2))
    return x * c60 - y * s60, x * s60 + y * c60


def build_g11_exact() -> G11Construction:
    """Return exact Q(sqrt(3), sqrt(11)) coordinates and 19 unit-distance edges for G11."""
    delta = QSqrt3(11, 0)

    def lift(q: QSqrt3 | int | Fraction) -> QuadExtQSqrt3:
        return QuadExtQSqrt3.from_qsqrt3(q, delta)

    s11 = QuadExtQSqrt3.sqrt_delta(delta)
    s3 = lift(QSqrt3.sqrt3())
    zero = lift(0)
    half = lift(Fraction(1, 2))

    v0 = (zero, half * s11)
    v3 = (-half, zero)
    v2 = (half, zero)

    # Left fan center v4: M_L + (1/2) * n_L
    # M_L = (-1/4, sqrt(11)/4); outward normal n_L = (-sqrt(11)/(2*sqrt(3)), 1/(2*sqrt(3)))
    #     = (-sqrt(3)*sqrt(11)/6, sqrt(3)/6)
    v4_x = lift(Fraction(-1, 4)) - lift(Fraction(1, 12)) * s3 * s11
    v4_y = lift(Fraction(1, 4)) * s11 + lift(Fraction(1, 12)) * s3
    v4 = (v4_x, v4_y)

    # Right fan center v1: reflection of v4 across y-axis
    v1 = (-v4_x, v4_y)

    # Step 4 times by +60 deg around v4 starting from eL0 = v0 - v4
    eL = (v0[0] - v4[0], v0[1] - v4[1])
    assert (eL[0] * eL[0] + eL[1] * eL[1] - 1).is_zero()
    rimL = [v0]
    cur = eL
    for _ in range(4):
        cur = _rot60_exact(cur[0], cur[1], +1)
        rimL.append((v4[0] + cur[0], v4[1] + cur[1]))
    # Exact closure check: rimL[4] == v3
    assert (rimL[4][0] - v3[0]).is_zero() and (rimL[4][1] - v3[1]).is_zero()

    # Step 4 times by -60 deg around v1 starting from eR0 = v0 - v1
    eR = (v0[0] - v1[0], v0[1] - v1[1])
    assert (eR[0] * eR[0] + eR[1] * eR[1] - 1).is_zero()
    rimR = [v0]
    cur = eR
    for _ in range(4):
        cur = _rot60_exact(cur[0], cur[1], -1)
        rimR.append((v1[0] + cur[0], v1[1] + cur[1]))
    assert (rimR[4][0] - v2[0]).is_zero() and (rimR[4][1] - v2[1]).is_zero()

    named = [
        ("v0", v0),
        ("v4", v4),
        ("u0", rimL[1]),
        ("u1", rimL[2]),
        ("u2", rimL[3]),
        ("v3", v3),
        ("v1", v1),
        ("w0", rimR[1]),
        ("w1", rimR[2]),
        ("w2", rimR[3]),
        ("v2", v2),
    ]
    names = [nm for nm, _ in named]
    coords = [pt for _, pt in named]

    full_edges: list[Tuple[int, int]] = []
    for i in range(len(coords)):
        xi, yi = coords[i]
        for j in range(i + 1, len(coords)):
            xj, yj = coords[j]
            if ((xi - xj) * (xi - xj) + (yi - yj) * (yi - yj) - 1).is_zero():
                full_edges.append((i, j))

    return G11Construction(names=names, coords=coords, full_edges=full_edges)
