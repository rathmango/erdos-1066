"""Probe 1 — Small-n Extremal & Minimum chi=4 Penny Graph Census (n <= 18).

Searches for:
  1. Smallest penny graph with chi(G) = 4 (current known record from our Cycle 3 test: G17, n=17!).
  2. Smallest penny graph with alpha(G) < ceil(n/3) (current known record: G19, n=19, alpha=6 < 7).
  3. Any standalone small penny graph with alpha(G)/n < 5/16 (e.g., n=13 alpha=4, n=16 alpha=5).

Engines:
  - Engine 1A: Single A2-polyiamond P (n_p = 4..11) + 1-rhombus + 1-edge (n = n_p + 3 in 7..14).
  - Engine 1B: Single A2-polyiamond P (n_p = 4..11) + 2-rhombi + 1-edge (n = n_p + 6 in 10..17, generalizes G17/G19!).
  - Engine 1C: Single A2-polyiamond P (n_p = 4..9) + 2-rhombi + 1 free Y-stopper vertex (n = n_p + 7 in 11..16).
  - Engine 1D: Two-patch / 3-rhombus + free-vertex Y-stopper clashes (n = 10..16).
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from typing import Dict, List, Sequence, Set, Tuple

import numpy as np

from erdos1066.combinatorics import solve_chromatic_number, solve_mis, solve_vd3
from erdos1066.geometry import verify_penny_graph_float
from erdos1066.realizer import realize_penny_graph

sys.path.insert(0, str(Path(__file__).resolve().parent))
from probe_3a_polyiamonds import (
    HS3,
    SQRT3,
    eis_dist2,
    eis_to_xy,
    enumerate_polyiamonds_by_vertices,
)


def eis_color(p: Tuple[int, int]) -> int:
    """Canonical Z_3 coloring of Eisenstein lattice A2: c(a + b*omega) = (a - b) mod 3."""
    return (p[0] - p[1]) % 3


def check_1rhombus_1edge_geometry(
    poly: Sequence[Tuple[int, int]], u_idx: int, v_idx: int
) -> Tuple[bool, float, Optional[np.ndarray]]:
    """Exact closed-form geometric check: attach 1 rhombus at u (tip p at dist sqrt(3) from u)
    with unit edge p-v (dist 1 from v). Only 2 discrete solutions for p (circle intersection)!
    """
    pts = np.array([eis_to_xy(a, b) for a, b in poly], dtype=np.float64)
    u, v = pts[u_idx], pts[v_idx]
    dv = v - u
    d2 = float(np.dot(dv, dv))
    d = np.sqrt(d2)
    # Circle(u, sqrt(3)) intersects Circle(v, 1) iff sqrt(3)-1 <= d <= sqrt(3)+1
    if d < SQRT3 - 1.0 + 1e-9 or d > SQRT3 + 1.0 - 1e-9:
        return False, 0.0, None
    # Law of cosines at u: cos(gam) = (d^2 + 3 - 1) / (2 * sqrt(3) * d)
    cos_g = (d2 + 2.0) / (2.0 * SQRT3 * d)
    if abs(cos_g) >= 1.0:
        return False, 0.0, None
    th = np.arctan2(dv[1], dv[0])
    gam = np.arccos(cos_g)
    p30 = np.pi / 6.0

    best_min = 0.0
    best_coords = None
    for sgn in (-1.0, +1.0):
        ang = th + sgn * gam
        p = u + SQRT3 * np.array([np.cos(ang), np.sin(ang)])
        t1 = u + np.array([np.cos(ang + p30), np.sin(ang + p30)])
        t2 = u + np.array([np.cos(ang - p30), np.sin(ang - p30)])
        all_pts = np.vstack([pts, [t1, t2, p]])
        diff = all_pts[:, None, :] - all_pts[None, :, :]
        dist = np.sqrt(np.sum(diff * diff, axis=-1))
        np.fill_diagonal(dist, 10.0)
        m = float(np.min(dist))
        if m > best_min:
            best_min = m
            best_coords = all_pts
    return best_min >= 1.0 - 1e-6, best_min, best_coords


def check_2rhombi_1edge_geometry(
    poly: Sequence[Tuple[int, int]], u_idx: int, v_idx: int, n_alpha: int = 180
) -> Tuple[bool, float, Optional[np.ndarray]]:
    """Exact 1D scan over angle alpha of rhombus at u (tip p); tip q of rhombus at v solves
    ||q - v|| = sqrt(3) and ||q - p|| = 1 in exact closed form (2 branches)!
    """
    pts = np.array([eis_to_xy(a, b) for a, b in poly], dtype=np.float64)
    u, v = pts[u_idx], pts[v_idx]
    if np.linalg.norm(v - u) > 2.0 * SQRT3 + 1.0 - 1e-6:
        return False, 0.0, None

    p30 = np.pi / 6.0
    best_min = 0.0
    best_coords = None

    for a_i in range(n_alpha):
        alpha = 2.0 * np.pi * a_i / n_alpha
        p = u + SQRT3 * np.array([np.cos(alpha), np.sin(alpha)])
        t1 = u + np.array([np.cos(alpha + p30), np.sin(alpha + p30)])
        t2 = u + np.array([np.cos(alpha - p30), np.sin(alpha - p30)])
        # Quick clear of rhombus 1 against poly
        if (
            np.min(np.linalg.norm(pts - t1, axis=1)) < 0.995
            or np.min(np.linalg.norm(pts - t2, axis=1)) < 0.995
            or np.min(np.linalg.norm(pts - p, axis=1)) < 0.995
        ):
            continue

        dv = p - v
        d2 = float(np.dot(dv, dv))
        d = np.sqrt(d2)
        if d < SQRT3 - 1.0 + 1e-9 or d > SQRT3 + 1.0 - 1e-9:
            continue
        cos_g = (d2 + 2.0) / (2.0 * SQRT3 * d)
        if abs(cos_g) >= 1.0:
            continue
        th = np.arctan2(dv[1], dv[0])
        gam = np.arccos(cos_g)
        for sgn in (-1.0, +1.0):
            beta = th + sgn * gam
            q = v + SQRT3 * np.array([np.cos(beta), np.sin(beta)])
            s1 = v + np.array([np.cos(beta + p30), np.sin(beta + p30)])
            s2 = v + np.array([np.cos(beta - p30), np.sin(beta - p30)])
            all_pts = np.vstack([pts, [t1, t2, p, s1, s2, q]])
            diff = all_pts[:, None, :] - all_pts[None, :, :]
            dist = np.sqrt(np.sum(diff * diff, axis=-1))
            np.fill_diagonal(dist, 10.0)
            m = float(np.min(dist))
            if m > best_min:
                best_min = m
                best_coords = all_pts
                if m > 1.005:
                    # Wait: keep scanning a bit or return valid immediately? Return valid once verified!
                    pass

    return best_min >= 1.0 - 1e-5, best_min, best_coords


def check_2rhombi_ystopper_geometry(
    poly: Sequence[Tuple[int, int]], u_idx: int, v_idx: int, w_idx: int, n_alpha: int = 120
) -> Tuple[bool, float, Optional[np.ndarray]]:
    """Engine 1C: Attach rhombus 1 at u (tip p), rhombus 2 at v (tip q), and free Y-stopper vertex y
    touching w (in poly), p, and q! Wait: for chi=4, need {c(u), c(v), c(w)} = {0, 1, 2} (ALL 3 DISTINCT COLORS!!).
    Parameterize y on the unit circle around w: y = w + e(phi), then p is intersection of Circle(u, sqrt3) & Circle(y, 1),
    and q is intersection of Circle(v, sqrt3) & Circle(y, 1) — EXACT 1D SCAN over phi!!
    """
    pts = np.array([eis_to_xy(a, b) for a, b in poly], dtype=np.float64)
    u, v, w = pts[u_idx], pts[v_idx], pts[w_idx]
    if np.linalg.norm(u - w) > SQRT3 + 2.0 or np.linalg.norm(v - w) > SQRT3 + 2.0:
        return False, 0.0, None

    p30 = np.pi / 6.0
    best_min = 0.0
    best_coords = None

    for k in range(n_alpha):
        phi = 2.0 * np.pi * k / n_alpha
        y = w + np.array([np.cos(phi), np.sin(phi)])
        # y must clear all vertices of poly except w (where dist == 1)
        dists_y = np.linalg.norm(pts - y, axis=1)
        if np.min(dists_y) < 1.0 - 1e-6:
            continue

        # Solve p on Circle(u, sqrt3) cap Circle(y, 1)
        du = y - u
        du2 = float(np.dot(du, du))
        du_n = np.sqrt(du2)
        if du_n < SQRT3 - 1.0 + 1e-9 or du_n > SQRT3 + 1.0 - 1e-9:
            continue
        cos_gu = (du2 + 2.0) / (2.0 * SQRT3 * du_n)
        if abs(cos_gu) >= 1.0:
            continue
        thu = np.arctan2(du[1], du[0])
        gamu = np.arccos(cos_gu)

        # Solve q on Circle(v, sqrt3) cap Circle(y, 1)
        dv = y - v
        dv2 = float(np.dot(dv, dv))
        dv_n = np.sqrt(dv2)
        if dv_n < SQRT3 - 1.0 + 1e-9 or dv_n > SQRT3 + 1.0 - 1e-9:
            continue
        cos_gv = (dv2 + 2.0) / (2.0 * SQRT3 * dv_n)
        if abs(cos_gv) >= 1.0:
            continue
        thv = np.arctan2(dv[1], dv[0])
        gamv = np.arccos(cos_gv)

        for su in (-1.0, +1.0):
            au = thu + su * gamu
            p = u + SQRT3 * np.array([np.cos(au), np.sin(au)])
            t1 = u + np.array([np.cos(au + p30), np.sin(au + p30)])
            t2 = u + np.array([np.cos(au - p30), np.sin(au - p30)])
            for sv in (-1.0, +1.0):
                av = thv + sv * gamv
                q = v + SQRT3 * np.array([np.cos(av), np.sin(av)])
                s1 = v + np.array([np.cos(av + p30), np.sin(av + p30)])
                s2 = v + np.array([np.cos(av - p30), np.sin(av - p30)])
                all_pts = np.vstack([pts, [y, t1, t2, p, s1, s2, q]])
                diff = all_pts[:, None, :] - all_pts[None, :, :]
                dist = np.sqrt(np.sum(diff * diff, axis=-1))
                np.fill_diagonal(dist, 10.0)
                m = float(np.min(dist))
                if m > best_min:
                    best_min = m
                    best_coords = all_pts

    return best_min >= 1.0 - 1e-5, best_min, best_coords


def main() -> None:
    polys = enumerate_polyiamonds_by_vertices(max_n=11)
    print("Polyiamonds up to n_p=11:", {k: len(v) for k, v in polys.items()}, flush=True)

    hits_chi4: list[dict] = []
    hits_sub_third: list[dict] = []
    best_by_n: Dict[int, dict] = {}

    def record_hit(engine: str, coords: np.ndarray, meta: dict) -> None:
        aud = verify_penny_graph_float(coords, unit_tol=1e-4)
        if not aud.is_valid:
            return
        n = len(coords)
        chi, _ = solve_chromatic_number(n, aud.unit_edges)
        if chi < 4:
            return
        alpha, _, _ = solve_mis(n, aud.unit_edges)
        vd3, _, _, _ = solve_vd3(n, aud.unit_edges)
        rec = {
            "engine": engine,
            "n": n,
            "m": len(aud.unit_edges),
            "alpha": alpha,
            "ratio": str(Fraction(alpha, n)),
            "ratio_float": float(Fraction(alpha, n)),
            "chi": chi,
            "vd3": vd3,
            "min_ne": round(aud.min_non_edge_dist, 6),
            "beats_one_third": alpha < (n + 2) // 3,
            "beats_5_16": Fraction(alpha, n) < Fraction(5, 16),
            "meta": meta,
            "coords": np.round(coords, 8).tolist(),
        }
        hits_chi4.append(rec)
        if rec["beats_one_third"]:
            hits_sub_third.append(rec)
        if n not in best_by_n or (rec["ratio_float"], -rec["min_ne"]) < (best_by_n[n]["ratio_float"], -best_by_n[n]["min_ne"]):
            best_by_n[n] = rec

    # Engine 1A: 1-rhombus + 1-edge (n = n_p + 3, for n_p = 4..11 -> n = 7..14)
    print("Running Engine 1A (1-rhombus + 1-edge, n=7..14)...", flush=True)
    e1a_tested = 0
    for n_p in range(4, 12):
        for p_idx, poly in enumerate(polys[n_p]):
            colors = [eis_color(p) for p in poly]
            for u in range(n_p):
                for v in range(n_p):
                    if u == v or colors[u] != colors[v]:
                        continue
                    e1a_tested += 1
                    ok, m, coords = check_1rhombus_1edge_geometry(poly, u, v)
                    if ok and coords is not None:
                        record_hit("1A_1rh_1edge", coords, {"n_p": n_p, "p_idx": p_idx, "u": u, "v": v})
    print(f"  1A done: tested={e1a_tested}, chi4_hits={len(hits_chi4)}", flush=True)

    # Engine 1B: 2-rhombi + 1-edge (n = n_p + 6, for n_p = 4..11 -> n = 10..17)
    print("Running Engine 1B (2-rhombi + 1-edge, n=10..17)...", flush=True)
    e1b_tested = 0
    for n_p in range(4, 12):
        # Stop scanning larger n_p only after checking up to 10 (n<=16) + 11 (n=17)!
        for p_idx, poly in enumerate(polys[n_p]):
            colors = [eis_color(p) for p in poly]
            for u, v in combinations(range(n_p), 2):
                if colors[u] != colors[v]:
                    continue
                d2 = eis_dist2(poly[u], poly[v])
                # Filter impossible distances (d2 > (2*sqrt3+1)^2 ~ 19.9)
                if d2 > 19 or d2 < 3:
                    continue
                e1b_tested += 1
                ok, m, coords = check_2rhombi_1edge_geometry(poly, u, v, n_alpha=90)
                if ok and coords is not None:
                    # Refine with 360 steps
                    ok2, m2, coords2 = check_2rhombi_1edge_geometry(poly, u, v, n_alpha=360)
                    if ok2 and coords2 is not None:
                        record_hit("1B_2rh_1edge", coords2, {"n_p": n_p, "p_idx": p_idx, "u": u, "v": v, "d2": d2})
        print(f"    1B n_p={n_p} (n={n_p+6}) done, total chi4_hits={len(hits_chi4)}", flush=True)

    # Engine 1C: 2-rhombi + 1 free Y-stopper (n = n_p + 7, for n_p = 4..9 -> n = 11..16)
    print("Running Engine 1C (2-rhombi + free Y-stopper, n=11..16)...", flush=True)
    e1c_tested = 0
    for n_p in range(4, 10):
        for p_idx, poly in enumerate(polys[n_p]):
            colors = [eis_color(p) for p in poly]
            by_col = [[i for i in range(n_p) if colors[i] == c] for c in range(3)]
            if not all(by_col):
                continue
            for w in range(n_p):
                cw = colors[w]
                c_other = [c for c in range(3) if c != cw]
                for u in by_col[c_other[0]]:
                    for v in by_col[c_other[1]]:
                        e1c_tested += 1
                        ok, m, coords = check_2rhombi_ystopper_geometry(poly, u, v, w, n_alpha=72)
                        if ok and coords is not None:
                            ok2, m2, coords2 = check_2rhombi_ystopper_geometry(poly, u, v, w, n_alpha=360)
                            if ok2 and coords2 is not None:
                                record_hit("1C_2rh_ystopper", coords2, {"n_p": n_p, "p_idx": p_idx, "u": u, "v": v, "w": w})
        print(f"    1C n_p={n_p} (n={n_p+7}) done, total chi4_hits={len(hits_chi4)}", flush=True)

    summary = {
        "n_min_chi4_found": min(best_by_n.keys()) if best_by_n else None,
        "n_min_sub_third_found": min((h["n"] for h in hits_sub_third), default=None),
        "total_chi4_hits": len(hits_chi4),
        "total_sub_third_hits": len(hits_sub_third),
        "best_by_n": {
            n: {k: v for k, v in rec.items() if k != "coords"} for n, rec in sorted(best_by_n.items())
        },
        "smallest_chi4_full": best_by_n[min(best_by_n.keys())] if best_by_n else None,
        "sub_third_hits": hits_sub_third[:10],
    }
    with open("/tmp/probe_1_out.json", "w") as f:
        json.dump(summary, f, indent=2)
    print(json.dumps({k: v for k, v in summary.items() if k != "smallest_chi4_full"}, indent=2))
    if summary["smallest_chi4_full"]:
        sf = summary["smallest_chi4_full"]
        print("SMALLEST CHI=4 PENNY GRAPH FOUND:", {k: v for k, v in sf.items() if k != "coords"})


if __name__ == "__main__":
    main()
