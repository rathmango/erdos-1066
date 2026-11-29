"""Exact Q(sqrt(2), sqrt(3)) construction of the 19-vertex Chung–Graham / Pach graph G19 (6/19)."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Tuple

from ..fields import QSqrt23


@dataclass(frozen=True)
class G19Construction:
    names: list[str]
    coords: list[Tuple[QSqrt23, QSqrt23]]
    full_edges: list[Tuple[int, int]]
    fig1_drawn_edges: list[Tuple[int, int]]
    omitted_fig1_contacts: list[Tuple[str, str]]
    six_triangle_cover_minus_q: list[Tuple[str, str, str]]


def build_g19_exact() -> G19Construction:
    """Return exact Q(sqrt(2), sqrt(3)) coordinates and edge sets for G19."""
    s2 = QSqrt23.sqrt2()
    s3 = QSqrt23.sqrt3()
    s6 = QSqrt23.sqrt6()
    half = Fraction(1, 2)

    named_coords: list[Tuple[str, QSqrt23, QSqrt23]] = [
        # Row A: y = -sqrt(3)
        ("A1", QSqrt23(-1), -s3),
        ("A2", QSqrt23(0), -s3),
        ("A3", QSqrt23(1), -s3),
        # Row B: y = -sqrt(3)/2
        ("B1", QSqrt23(Fraction(-3, 2)), -half * s3),
        ("B2", QSqrt23(-half), -half * s3),
        ("B3", QSqrt23(half), -half * s3),
        ("B4", QSqrt23(Fraction(3, 2)), -half * s3),
        # Row C: y = 0
        ("C1", QSqrt23(-2), QSqrt23(0)),
        ("C2", QSqrt23(-1), QSqrt23(0)),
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
    idx = {nm: i for i, nm in enumerate(names)}
    coords = [(x, y) for _, x, y in named_coords]

    # Exact unit-distance pairs (34 edges)
    full_edges: list[Tuple[int, int]] = []
    for i in range(len(coords)):
        xi, yi = coords[i]
        for j in range(i + 1, len(coords)):
            xj, yj = coords[j]
            if ((xi - xj) * (xi - xj) + (yi - yj) * (yi - yj) - 1).is_zero():
                full_edges.append((i, j))

    omitted = [("B2", "B3"), ("B2", "C2"), ("B3", "C3")]
    omitted_idx = {(min(idx[a], idx[b]), max(idx[a], idx[b])) for a, b in omitted}
    fig1_edges = [e for e in full_edges if e not in omitted_idx]

    six_tris = [
        ("L_out", "p", "L_in"),
        ("D1", "C1", "C2"),
        ("B1", "B2", "A1"),
        ("A2", "A3", "B3"),
        ("B4", "C3", "C4"),
        ("R_in", "R_out", "D2"),
    ]

    return G19Construction(
        names=names,
        coords=coords,
        full_edges=full_edges,
        fig1_drawn_edges=fig1_edges,
        omitted_fig1_contacts=omitted,
        six_triangle_cover_minus_q=six_tris,
    )
