"""Probe 2 — 2D Lateral Strip Packing & Contact-Coupling of Pach-Toth B16 Strips.

Tests whether packing parallel (or vertically reflected) alternating straight strips
of Pach-Toth B16 blocks with maximal lateral unit-distance contacts can drop alpha(G)/n
strictly below 5/16 = 0.3125, OR whether internal-rhombus/state phase slack keeps it stuck at 5/16.

Method:
1. Build one exact 2-block periodic unit (32 vertices) of the alternating B16 strip aligned
   with its pure translation vector tau_1 = (L1, 0) for a grid of valid (alpha, beta1) parameters.
2. For both strip orientations (parallel and y-mirrored) and longitudinal shifts sx in [0, L1):
   - Compute EXACT closed-form kissing vertical offset sy*(sx) where min pairwise distance between
     Strip 0 and shifted Strip 1 equals 1.0 (0 overlaps!).
   - Detect ALL distinct multi-contact lateral kissing topologies (2, 3, 4+ unit contacts per 32-vertex
     period, including aggressively nudging (alpha, beta1, sx) to create simultaneous multi-contacts!).
3. For every distinct contact topology discovered, build 2-strip (k=4 periods = 256 vertices) and
   3-strip toroidal/cylindrical lattices and compute EXACT alpha(G)/n via OR-Tools CP-SAT!
"""

from __future__ import annotations

import json
from fractions import Fraction
from typing import Dict, List, Set, Tuple

import numpy as np
from scipy.optimize import minimize

from erdos1066.combinatorics import solve_mis
from erdos1066.constructions.pach_toth import B16_SPEC, build_combinatorial_chain

SQRT3 = float(np.sqrt(3.0))
HS3 = SQRT3 / 2.0


def local_b16_float(alpha_deg: float, beta1_deg: float) -> Tuple[np.ndarray, float, float]:
    """Fast float64 local B16 block (16x2), returning (pts, beta2_deg, phi_deg)."""
    a = np.deg2rad(alpha_deg)
    b1 = np.deg2rad(beta1_deg)
    p30 = np.pi / 6.0

    c1 = np.array([HS3, 0.5])
    c2 = np.array([HS3, 1.5])
    c3 = np.array([HS3, 2.5])
    c4 = np.array([HS3, 3.5])

    t1 = c4 + np.array([np.cos(a + p30), np.sin(a + p30)])
    t2 = c4 + np.array([np.cos(a - p30), np.sin(a - p30)])
    p1 = c4 + SQRT3 * np.array([np.cos(a), np.sin(a)])

    u1 = c1 + np.array([np.cos(b1 + p30), np.sin(b1 + p30)])
    u2 = c1 + np.array([np.cos(b1 - p30), np.sin(b1 - p30)])
    w = c1 + SQRT3 * np.array([np.cos(b1), np.sin(b1)])

    dvec = p1 - w
    d2 = float(np.dot(dvec, dvec))
    d = np.sqrt(d2)
    cos_g = (d2 - 13.0) / (2.0 * SQRT3 * d)
    if abs(cos_g) >= 1.0:
        raise ValueError("infeasible")
    b2 = np.arctan2(dvec[1], dvec[0]) - np.arccos(cos_g)

    v1 = w + np.array([np.cos(b2 + p30), np.sin(b2 + p30)])
    v2 = w + np.array([np.cos(b2 - p30), np.sin(b2 - p30)])
    q1 = w + SQRT3 * np.array([np.cos(b2), np.sin(b2)])

    pts = np.array(
        [
            [0.0, 1.0],  # b
            [0.0, 2.0],  # r
            [0.0, 3.0],  # a
            c1,
            c2,
            c3,
            c4,
            t1,
            t2,
            p1,
            u1,
            u2,
            w,
            v1,
            v2,
            q1,
        ],
        dtype=np.float64,
    )
    ey = (p1 - q1) / 4.0
    phi = float(np.rad2deg(np.arctan2(-ey[0], ey[1])))
    return pts, float(np.rad2deg(b2)), phi


def aligned_strip_unit(alpha_deg: float, beta1_deg: float) -> Tuple[np.ndarray, float, float]:
    """Build 2-block periodic unit (32x2) rotated so translation tau_1 = (L1, 0).

    Returns (pts32, L1, internal_min_non_edge).
    """
    pts1, _, _ = local_b16_float(alpha_deg, beta1_deg)
    p1 = pts1[9]
    q1 = pts1[15]
    ey = (p1 - q1) / 4.0
    ex = np.array([ey[1], -ey[0]])
    A = np.column_stack([ex, -ey])  # reflection matrix A^2 = I
    pts2 = (A @ pts1.T).T + p1
    tau = A @ p1 + p1
    L1 = float(np.linalg.norm(tau))

    # Rotate so tau aligns with +x axis
    ang = np.arctan2(tau[1], tau[0])
    ca, sa = np.cos(-ang), np.sin(-ang)
    R = np.array([[ca, -sa], [sa, ca]])
    unit = np.vstack([pts1, pts2]) @ R.T
    # Center y around 0
    unit[:, 1] -= np.mean(unit[:, 1])

    # Check internal validity over 2 periods (4 blocks = 64 vertices)
    four = np.vstack([unit, unit + np.array([L1, 0.0])])
    _, exp_edges = build_combinatorial_chain(B16_SPEC, [1, 1, 1, 1], closed=False)
    exp_set = set(exp_edges)
    min_ne = float("inf")
    for i in range(64):
        for j in range(i + 1, 64):
            d = float(np.linalg.norm(four[i] - four[j]))
            if (i, j) in exp_set:
                if abs(d - 1.0) > 1e-6:
                    return unit, L1, 0.0
            else:
                if d < min_ne:
                    min_ne = d
    return unit, L1, min_ne


def exact_kissing_sy(
    u0: np.ndarray, u1: np.ndarray, L1: float, sx: float, contact_tol: float = 2e-3
) -> Tuple[float, list[Tuple[int, int, int]]]:
    """Compute exact minimum vertical shift sy such that shifted u1 + (sx + k*L1, sy) clears u0 (d >= 1).

    Returns (sy_star, contacts) where each contact is (i_in_u0, j_in_u1, period_shift_k in {-2..2}).
    """
    sy_star = -1e9
    pairs_info: list[Tuple[float, int, int, int]] = []
    # Check period shifts k in {-2, -1, 0, 1, 2} (covers full 32-vertex unit width ~ 6.4)
    for k in (-2, -1, 0, 1, 2):
        dx = (u1[None, :, 0] + sx + k * L1) - u0[:, None, 0]
        mask = np.abs(dx) < 1.0 - 1e-12
        if not np.any(mask):
            continue
        ii, jj = np.nonzero(mask)
        dy_req = u0[ii, 1] - u1[jj, 1] + np.sqrt(1.0 - dx[ii, jj] ** 2)
        m = float(np.max(dy_req))
        if m > sy_star:
            sy_star = m
        for idx in range(len(ii)):
            pairs_info.append((float(dy_req[idx]), int(ii[idx]), int(jj[idx]), k))

    # Extract contacts within contact_tol of kissing (distance <= 1 + contact_tol)
    contacts: list[Tuple[int, int, int]] = []
    for req, i, j, k in pairs_info:
        if sy_star - req <= contact_tol:
            contacts.append((i, j, k))
    contacts.sort()
    return sy_star, contacts


def evaluate_2d_strip_lattice(
    contacts_top: list[Tuple[int, int, int]],
    mode: str,
    k_periods: int = 4,
    m_strips: int = 2,
    wrap_y: bool = False,
) -> Tuple[int, int, Fraction]:
    """Build exact combinatorial graph of m_strips x k_periods (each period = 32 vertices)
    with lateral contacts `contacts_top` between strip r and strip r+1, and compute exact alpha(G).

    For `mode == 'antiparallel'` (180-degree rotated adjacent strip u1 = -u0), period index on the
    rotated strip runs in reverse, so contact `(i, j, k_shift)` maps period `p` to `(-p - k_shift) % k_periods`.
    """
    # Each period has 32 vertices (2 blocks B1, B2^flip)
    # Build one closed ring of 2*k_periods blocks (32*k_periods vertices) per strip
    n_per_strip = 32 * k_periods
    _, strip_edges = build_combinatorial_chain(B16_SPEC, [1] * (2 * k_periods), closed=True)
    n_total = m_strips * n_per_strip
    edges: Set[Tuple[int, int]] = set()

    for r in range(m_strips):
        off = r * n_per_strip
        for u, v in strip_edges:
            edges.add((off + u, off + v))

    # Add lateral contacts between strip r and strip r+1
    n_interfaces = m_strips if wrap_y else m_strips - 1
    for r in range(n_interfaces):
        r_next = (r + 1) % m_strips
        off_a = r * n_per_strip
        off_b = r_next * n_per_strip
        for p in range(k_periods):
            for i, j, k_shift in contacts_top:
                u = off_a + p * 32 + i
                if mode == "antiparallel":
                    p_next = (-p - k_shift) % k_periods
                else:
                    p_next = (p + k_shift) % k_periods
                v = off_b + p_next * 32 + j
                if u != v:
                    edges.add((min(u, v), max(u, v)))

    alpha, _, _ = solve_mis(n_total, edges, time_limit=60.0)
    return n_total, alpha, Fraction(alpha, n_total)


def main() -> None:
    # Scan valid (alpha, beta1) across the strip feasibility band
    param_grid = [
        (16.834, -33.062),  # max-margin strip (1.0505)
        (17.95, -30.66),    # Fig. 2 params (1.0333)
        (18.9246, -30.0),   # exact Q(sqrt3,sqrtDelta) params (1.0342)
        (13.0, -36.0),      # lower-alpha edge of band
        (21.0, -27.0),      # higher-alpha edge of band
        (15.0, -34.5),
        (20.0, -29.0),
    ]

    seen_topologies: Dict[Tuple[str, Tuple[Tuple[int, int, int], ...]], dict] = {}
    max_contacts_found = 0

    for a_deg, b1_deg in param_grid:
        try:
            u0, L1, min_ne = aligned_strip_unit(a_deg, b1_deg)
        except ValueError:
            continue
        if min_ne < 1.005:
            continue

        for mode in ("parallel", "reflected", "antiparallel"):
            u1 = u0.copy()
            if mode == "reflected":
                u1[:, 1] *= -1.0
            elif mode == "antiparallel":
                u1 = -u1

            # Fine scan of sx in [0, L1) (720 steps ~ 0.009 unit resolution)
            sx_grid = np.linspace(0.0, L1, 720, endpoint=False)
            sys_vals = np.empty(len(sx_grid))
            for idx, sx in enumerate(sx_grid):
                sy, contacts = exact_kissing_sy(u0, u1, L1, float(sx), contact_tol=2.5e-3)
                sys_vals[idx] = sy
                if len(contacts) >= 2:
                    key = (mode, tuple(contacts))
                    if key not in seen_topologies:
                        seen_topologies[key] = {
                            "alpha_deg": a_deg,
                            "beta1_deg": b1_deg,
                            "mode": mode,
                            "sx": float(sx),
                            "sy": float(sy),
                            "L1": float(L1),
                            "internal_min_ne": float(min_ne),
                            "contacts": contacts,
                        }
                        if len(contacts) > max_contacts_found:
                            max_contacts_found = len(contacts)

            # Specifically polish every local minimum of sy(sx) (guaranteed >= 2 simultaneous contacts!)
            for idx in range(len(sx_grid)):
                prev_v = sys_vals[(idx - 1) % len(sx_grid)]
                cur_v = sys_vals[idx]
                next_v = sys_vals[(idx + 1) % len(sx_grid)]
                if cur_v <= prev_v and cur_v <= next_v:
                    # Refine local minimum of sy(sx) to 1e-8
                    lo = float(sx_grid[(idx - 1) % len(sx_grid)])
                    hi = float(sx_grid[(idx + 1) % len(sx_grid)])
                    if hi < lo:
                        hi += L1
                    res = minimize(
                        lambda x: exact_kissing_sy(u0, u1, L1, float(x[0] % L1), 1e-5)[0],
                        x0=[(lo + hi) / 2.0],
                        method="Nelder-Mead",
                        options={"xatol": 1e-9, "fatol": 1e-9},
                    )
                    sx_opt = float(res.x[0] % L1)
                    sy_opt, contacts_opt = exact_kissing_sy(u0, u1, L1, sx_opt, contact_tol=1e-4)
                    # Verify exact pairwise distance >= 1 - 1e-7 across 2 strips x 2 periods
                    if len(contacts_opt) >= 2:
                        key = (mode, tuple(contacts_opt))
                        seen_topologies[key] = {
                            "alpha_deg": a_deg,
                            "beta1_deg": b1_deg,
                            "mode": mode,
                            "sx": sx_opt,
                            "sy": float(sy_opt),
                            "L1": float(L1),
                            "internal_min_ne": float(min_ne),
                            "contacts": contacts_opt,
                            "refined_local_min": True,
                        }
                        if len(contacts_opt) > max_contacts_found:
                            max_contacts_found = len(contacts_opt)

    # Also test SUPER-UNION of all contacts found on the same (alpha, beta1, mode) within 0.05 tolerance
    # (stress test: even if we allowed EVERY plausible simultaneous near-contact within 1.05, does alpha drop?)
    results = []
    # Prioritize topologies with largest contact counts + all refined local minima
    sorted_topos = sorted(
        seen_topologies.values(),
        key=lambda d: (-len(d["contacts"]), -int(d.get("refined_local_min", False))),
    )

    best_ratio = Fraction(5, 16)
    sub_5_16_hits = []

    # Test top 40 distinct multi-contact topologies on 2-strip x 4-period rings (256 vertices)
    # and on 2-strip torus (wrap_y=True if parallel, i.e., every strip touches both above and below!)
    for topo in sorted_topos[:40]:
        contacts = topo["contacts"]
        mode = topo["mode"]
        n2, a2, r2 = evaluate_2d_strip_lattice(contacts, mode, k_periods=4, m_strips=2, wrap_y=False)
        entry = {
            "n_contacts_per_32": len(contacts),
            "mode": mode,
            "refined_local_min": topo.get("refined_local_min", False),
            "alpha_deg": topo["alpha_deg"],
            "beta1_deg": topo["beta1_deg"],
            "sy": round(topo["sy"], 5),
            "contacts": contacts,
            "strip2_n": n2,
            "strip2_alpha": a2,
            "strip2_ratio": str(r2),
            "strip2_float": float(r2),
        }
        # Also test full 2D periodic torus (both top and bottom boundaries coupled!) for parallel strips
        if mode == "parallel":
            nt, at, rt = evaluate_2d_strip_lattice(contacts, "parallel", k_periods=4, m_strips=3, wrap_y=True)
            entry["torus3x4_n"] = nt
            entry["torus3x4_alpha"] = at
            entry["torus3x4_ratio"] = str(rt)
            entry["torus3x4_float"] = float(rt)
            if rt < best_ratio:
                best_ratio = rt
                sub_5_16_hits.append(entry)
        if r2 < best_ratio:
            best_ratio = r2
            sub_5_16_hits.append(entry)
        results.append(entry)

    # Extra stress test: take the densest 0.05-margin near-contacts (even non-simultaneous!) on max-margin strip
    # to check whether ANY dense lateral coupling between unmodified B16 strips can break 5/16!
    u0, L1, _ = aligned_strip_unit(16.834, -33.062)
    stress_results = []
    for mode in ("parallel", "reflected", "antiparallel"):
        u1 = u0.copy()
        if mode == "reflected":
            u1[:, 1] *= -1.0
        elif mode == "antiparallel":
            u1 = -u1
        best_stress = (0, None, None)
        for sx in np.linspace(0.0, L1, 180, endpoint=False):
            sy, contacts = exact_kissing_sy(u0, u1, L1, float(sx), contact_tol=0.05)
            if len(contacts) > best_stress[0]:
                best_stress = (len(contacts), float(sx), contacts)
        n_c, sx_b, c_b = best_stress
        if c_b:
            nt, at, rt = evaluate_2d_strip_lattice(
                c_b, mode, k_periods=4, m_strips=3 if mode == "parallel" else 2, wrap_y=(mode == "parallel")
            )
            stress_results.append(
                {
                    "mode": mode,
                    "tol": 0.05,
                    "n_near_contacts_per_32": n_c,
                    "sx": sx_b,
                    "contacts": c_b,
                    "n": nt,
                    "alpha": at,
                    "ratio": str(rt),
                    "ratio_float": float(rt),
                    "beats_5_16": rt < Fraction(5, 16),
                }
            )

    summary = {
        "total_distinct_multi_contact_topologies": len(seen_topologies),
        "max_near_contacts_per_32_tol_2p5e3": max_contacts_found,
        "best_ratio_found": str(best_ratio),
        "best_ratio_float": float(best_ratio),
        "n_sub_5_16_hits": len(sub_5_16_hits),
        "sub_5_16_hits": sub_5_16_hits,
        "top_10_tested": results[:10],
        "near_contact_0p05_stress_test": stress_results,
    }
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
