"""Exact Q(sqrt(2), sqrt(3)) construction of the 17-vertex 4-vertex-critical penny graph G17.

Obtained from Chung-Graham/Pach G19 by replacing the 3 bottom vertices (A1, A2, A3) with the
single interior lattice point C_mid = (0, 0), reducing vertex count from 19 to 17 while
preserving exact Q(sqrt(2), sqrt(3)) coordinates, minimum non-edge distance 2 - sqrt(2/3),
chromatic number chi = 4, and 4-vertex-criticality (every 16-vertex induced subgraph is 3-colorable).
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Tuple

from ..fields import QSqrt23


@dataclass(frozen=True)
class G17Construction:
    names: list[str]
    coords: list[Tuple[QSqrt23, QSqrt23]]
    full_edges: list[Tuple[int, int]]


def build_g17_exact() -> G17Construction:
    """Return exact Q(sqrt(2), sqrt(3)) coordinates and unit-distance edges for G17."""
    s2 = QSqrt23.sqrt2()
    s3 = QSqrt23.sqrt3()
    s6 = QSqrt23.sqrt6()
    half = Fraction(1, 2)

    named_coords: list[Tuple[str, QSqrt23, QSqrt23]] = [
        # Row B: y = -sqrt(3)/2
        ("B1", QSqrt23(Fraction(-3, 2)), -half * s3),
        ("B2", QSqrt23(-half), -half * s3),
        ("B3", QSqrt23(half), -half * s3),
        ("B4", QSqrt23(Fraction(3, 2)), -half * s3),
        # Row C: y = 0 (including C_mid = (0, 0)!)
        ("C1", QSqrt23(-2), QSqrt23(0)),
        ("C2", QSqrt23(-1), QSqrt23(0)),
        ("C_mid", QSqrt23(0), QSqrt23(0)),
        ("C3", QSqrt23(1), QSqrt23(0)),
        ("C4", QSqrt23(2), QSqrt23(0)),
        # Row D: y = +sqrt(3)/2
        ("D1", QSqrt23(Fraction(-3, 2)), half * s3),
        ("D2", QSqrt23(Fraction(3, 2)), half * s3),
        # Top edge p, q
        ("p", QSqrt23(-half), half * s3 + s2),
        ("q", QSqrt23(half), half * s3 + s2),
        # Tilted 60-deg rhombi vertices
        ("L_out", QSqrt23(-1) - Fraction(1, 6) * s6, half * (s3 + s2) + Fraction(1, 6) * s3),
        ("L_in", QSqrt23(-1) + Fraction(1, 6) * s6, half * (s3 + s2) - Fraction(1, 6) * s3),
        ("R_out", QSqrt23(1) + Fraction(1, 6) * s6, half * (s3 + s2) + Fraction(1, 6) * s3),
        ("R_in", QSqrt23(1) - Fraction(1, 6) * s6, half * (s3 + s2) - Fraction(1, 6) * s3),
    ]

    names = [nm for nm, _, _ in named_coords]
    coords = [(x, y) for _, x, y in named_coords]

    full_edges: list[Tuple[int, int]] = []
    for i in range(len(coords)):
        xi, yi = coords[i]
        for j in range(i + 1, len(coords)):
            xj, yj = coords[j]
            if ((xi - xj) * (xi - xj) + (yi - yj) * (yi - yj) - 1).is_zero():
                full_edges.append((i, j))

    return G17Construction(names=names, coords=coords, full_edges=full_edges)
