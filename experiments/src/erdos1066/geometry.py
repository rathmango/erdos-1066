"""Exact, interval-certified, and high-precision penny-graph geometric verification."""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any, Iterable, Optional, Sequence, Tuple

import mpmath as mp
import numpy as np


def canonical_edges(edges: Iterable[Tuple[int, int]]) -> list[Tuple[int, int]]:
    return sorted({(min(u, v), max(u, v)) for u, v in edges if u != v})


@dataclass
class PennyAuditResult:
    """Complete audit report for a planar point configuration as a penny graph."""

    n_vertices: int
    n_pairs: int
    violations: list[Tuple[int, int, float]]
    unit_edges: list[Tuple[int, int]]
    min_non_edge_dist: Optional[float]
    min_non_edge_pairs: list[Tuple[int, int]]
    min_non_edge_sq_exact: Any = None
    expected_edges_match: Optional[bool] = None
    accidental_edges: list[Tuple[int, int]] = field(default_factory=list)
    missing_edges: list[Tuple[int, int]] = field(default_factory=list)
    certification_mode: str = "exact"

    @property
    def is_valid(self) -> bool:
        return len(self.violations) == 0


def verify_penny_graph_exact(
    coords: Sequence[Tuple[Any, Any]],
    expected_edges: Optional[Iterable[Tuple[int, int]]] = None,
    cross_check_iv: bool = False,
    iv_dps: int = 80,
) -> PennyAuditResult:
    """Verify a penny graph using exact algebraic arithmetic (QSqrt3 / QSqrt23 / QuadExtQSqrt3).

    Every pair (i, j) is classified into d < 1, d == 1, or d > 1 using exact rational sign().
    Optionally cross-checks every nonzero sign against mpmath.iv interval arithmetic.
    """
    n = len(coords)
    violations: list[Tuple[int, int, float]] = []
    unit_edges: list[Tuple[int, int]] = []
    min_d2 = None
    min_pairs: list[Tuple[int, int]] = []

    for i in range(n):
        xi, yi = coords[i]
        for j in range(i + 1, n):
            xj, yj = coords[j]
            dx = xi - xj
            dy = yi - yj
            d2 = dx * dx + dy * dy
            diff = d2 - 1
            s = diff.sign()

            if cross_check_iv and s != 0:
                iv_val = diff.to_iv(iv_dps)
                if s > 0 and not (iv_val > 0):
                    raise AssertionError(f"Interval cross-check failed for pair ({i}, {j}): {iv_val}")
                if s < 0 and not (iv_val < 0):
                    raise AssertionError(f"Interval cross-check failed for pair ({i}, {j}): {iv_val}")

            if s < 0:
                violations.append((i, j, float(d2) ** 0.5))
            elif s == 0:
                unit_edges.append((i, j))
            else:
                if min_d2 is None:
                    min_d2 = d2
                    min_pairs = [(i, j)]
                else:
                    cmp = (d2 - min_d2).sign()
                    if cmp < 0:
                        min_d2 = d2
                        min_pairs = [(i, j)]
                    elif cmp == 0:
                        min_pairs.append((i, j))

    min_dist = float(mp.sqrt(min_d2.to_mpf(50))) if min_d2 is not None else None

    expected_match: Optional[bool] = None
    accidental: list[Tuple[int, int]] = []
    missing: list[Tuple[int, int]] = []
    if expected_edges is not None:
        exp_set = set(canonical_edges(expected_edges))
        act_set = set(unit_edges)
        accidental = sorted(act_set - exp_set)
        missing = sorted(exp_set - act_set)
        expected_match = len(accidental) == 0 and len(missing) == 0

    return PennyAuditResult(
        n_vertices=n,
        n_pairs=n * (n - 1) // 2,
        violations=violations,
        unit_edges=unit_edges,
        min_non_edge_dist=min_dist,
        min_non_edge_pairs=min_pairs,
        min_non_edge_sq_exact=min_d2,
        expected_edges_match=expected_match,
        accidental_edges=accidental,
        missing_edges=missing,
        certification_mode="exact+iv" if cross_check_iv else "exact",
    )


def verify_penny_graph_mp(
    coords: Sequence[Tuple[mp.mpf, mp.mpf]],
    dps: int = 50,
    unit_tol: Optional[mp.mpf] = None,
    expected_edges: Optional[Iterable[Tuple[int, int]]] = None,
) -> PennyAuditResult:
    """High-precision mpmath penny-graph verification (for algebraic rings / transcendental angles)."""
    with mp.workdps(dps):
        tol = unit_tol if unit_tol is not None else mp.mpf("1e-25")
        n = len(coords)
        violations: list[Tuple[int, int, float]] = []
        unit_edges: list[Tuple[int, int]] = []
        min_d: Optional[mp.mpf] = None
        min_pairs: list[Tuple[int, int]] = []

        for i in range(n):
            xi, yi = coords[i]
            for j in range(i + 1, n):
                xj, yj = coords[j]
                d = mp.hypot(xi - xj, yi - yj)
                if d < 1 - tol:
                    violations.append((i, j, float(d)))
                elif abs(d - 1) <= tol:
                    unit_edges.append((i, j))
                else:
                    if min_d is None or d < min_d - tol:
                        min_d = d
                        min_pairs = [(i, j)]
                    elif abs(d - min_d) <= tol:
                        min_pairs.append((i, j))

        expected_match: Optional[bool] = None
        accidental: list[Tuple[int, int]] = []
        missing: list[Tuple[int, int]] = []
        if expected_edges is not None:
            exp_set = set(canonical_edges(expected_edges))
            act_set = set(unit_edges)
            accidental = sorted(act_set - exp_set)
            missing = sorted(exp_set - act_set)
            expected_match = len(accidental) == 0 and len(missing) == 0

        return PennyAuditResult(
            n_vertices=n,
            n_pairs=n * (n - 1) // 2,
            violations=violations,
            unit_edges=unit_edges,
            min_non_edge_dist=float(min_d) if min_d is not None else None,
            min_non_edge_pairs=min_pairs,
            min_non_edge_sq_exact=None,
            expected_edges_match=expected_match,
            accidental_edges=accidental,
            missing_edges=missing,
            certification_mode=f"mpmath(dps={dps}, tol={float(tol):.1e})",
        )


def verify_penny_graph_float(
    coords: np.ndarray,
    unit_tol: float = 1e-6,
    expected_edges: Optional[Iterable[Tuple[int, int]]] = None,
) -> PennyAuditResult:
    """Fast vectorized float64 screening (non-certifying; follow up with exact/mpmath!)."""
    pts = np.asarray(coords, dtype=np.float64)
    n = pts.shape[0]
    diff = pts[:, None, :] - pts[None, :, :]
    dist = np.sqrt(np.sum(diff * diff, axis=-1))
    iu, ju = np.triu_indices(n, k=1)
    dvals = dist[iu, ju]

    viol_mask = dvals < 1.0 - unit_tol
    unit_mask = np.abs(dvals - 1.0) <= unit_tol
    non_mask = dvals > 1.0 + unit_tol

    violations = [
        (int(iu[k]), int(ju[k]), float(dvals[k])) for k in np.flatnonzero(viol_mask)
    ]
    unit_edges = [(int(iu[k]), int(ju[k])) for k in np.flatnonzero(unit_mask)]

    min_dist: Optional[float] = None
    min_pairs: list[Tuple[int, int]] = []
    if np.any(non_mask):
        non_idx = np.flatnonzero(non_mask)
        min_dist = float(np.min(dvals[non_idx]))
        close = non_idx[dvals[non_idx] <= min_dist + 1e-9]
        min_pairs = [(int(iu[k]), int(ju[k])) for k in close]

    expected_match: Optional[bool] = None
    accidental: list[Tuple[int, int]] = []
    missing: list[Tuple[int, int]] = []
    if expected_edges is not None:
        exp_set = set(canonical_edges(expected_edges))
        act_set = set(unit_edges)
        accidental = sorted(act_set - exp_set)
        missing = sorted(exp_set - act_set)
        expected_match = len(accidental) == 0 and len(missing) == 0

    return PennyAuditResult(
        n_vertices=n,
        n_pairs=n * (n - 1) // 2,
        violations=violations,
        unit_edges=unit_edges,
        min_non_edge_dist=min_dist,
        min_non_edge_pairs=min_pairs,
        expected_edges_match=expected_match,
        accidental_edges=accidental,
        missing_edges=missing,
        certification_mode=f"float64_screen(tol={unit_tol:.1e})",
    )
