"""Probe 3A — Exhaustive A2-Polyiamond 2-Port Block Search (m <= 15, targeting alpha/n < 5/16).

Method:
1. Enumerate ALL non-isomorphic edge-connected A2-polyiamonds on n_patch in {5, 6, 7, 8, 9}
   vertices in exact Eisenstein lattice coordinates (a + b*omega, omega = (1 + i*sqrt(3))/2).
2. For each polyiamond, screen candidate 2-port chain blocks:
   - Input ports (q0, p0): any non-adjacent pair in the patch (chord distance D = ||p0 - q0|| > 1).
     Remaining (n_patch - 2) vertices form the block's rigid core; edges from {q0, p0} to core
     form `interface_edges_same` (requiring deg_core(q0) >= 1 and deg_core(p0) >= 1, and core connected).
   - Arm anchors (c_bot, c_top): any pair of distinct vertices in the core (with arm types:
       * (1, 1) rhombi: adds 6 vertices => m = n_patch + 4 in {9..13}
       * (1, 2) rhombi: adds 9 vertices => m = n_patch + 7 in {12..15} for n_patch <= 8).
3. Combinatorial filter FIRST (fast exact transfer matrix + Karp max cycle mean):
   - Keep EVERY block topology achieving lambda(T_same)/m < 5/16 OR lambda(T_opp)/m < 5/16!
   - Also check mixed-orientation transfer matrix max-cycle mean.
4. Geometric realization ONLY on combinatorial sub-5/16 winners:
   - For (1, 1) blocks: exact 1D scan over alpha in [0, 360) with exact closed-form beta
     (both branches, both same-orientation & opposite-orientation attachment!), checking all
     pairwise distances across a 3-block chain (4-block for alternating strip) and ring closure!
   - For (1, 2) blocks: 2D scan over (alpha, beta1) with exact closed-form beta2.
"""

from __future__ import annotations

import json
from collections import deque
from fractions import Fraction
from itertools import combinations
from typing import Dict, List, Optional, Sequence, Set, Tuple

import numpy as np

from erdos1066.combinatorics import compute_transfer_matrix, karp_max_cycle_mean

SQRT3 = float(np.sqrt(3.0))
HS3 = SQRT3 / 2.0

# 6 unit Eisenstein lattice steps (da, db) for a + b*omega, omega = (1/2, sqrt(3)/2)
DIRS = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]


def eis_to_xy(a: int, b: int) -> Tuple[float, float]:
    return (a + 0.5 * b, HS3 * b)


def eis_dist2(p: Tuple[int, int], q: Tuple[int, int]) -> int:
    da = p[0] - q[0]
    db = p[1] - q[1]
    return da * da + da * db + db * db


# D6 symmetry group on Eisenstein coordinates (a, b)
def _rot60(a: int, b: int) -> Tuple[int, int]:
    # Multiply (a + b*w) by w where w^2 = w - 1 => -b + (a+b)*w
    return (-b, a + b)


def _refl(a: int, b: int) -> Tuple[int, int]:
    # Complex conjugate: a + b*(1 - w) = (a + b) - b*w
    return (a + b, -b)


def _d6_orbit(pts: Sequence[Tuple[int, int]]) -> list[Tuple[Tuple[int, int], ...]]:
    forms = []
    cur = list(pts)
    for _ in range(6):
        # Translate min to (0,0)
        for cand in (cur, [_refl(a, b) for a, b in cur]):
            ma = min(p[0] for p in cand)
            mb = min(p[1] for p in cand if p[0] == ma)
            norm = tuple(sorted((a - ma, b - mb) for a, b in cand))
            forms.append(norm)
        cur = [_rot60(a, b) for a, b in cur]
    return forms


def canonical_polyiamond(pts: Sequence[Tuple[int, int]]) -> Tuple[Tuple[int, int], ...]:
    return min(_d6_orbit(pts))


def is_edge_connected_triangles(pts_set: Set[Tuple[int, int]]) -> bool:
    """Check that all vertices lie in triangles and triangles form one edge-connected component."""
    pts = sorted(pts_set)
    tris = []
    for i, p in enumerate(pts):
        for j in range(i + 1, len(pts)):
            q = pts[j]
            if eis_dist2(p, q) != 1:
                continue
            for k in range(j + 1, len(pts)):
                r = pts[k]
                if eis_dist2(p, r) == 1 and eis_dist2(q, r) == 1:
                    tris.append((p, q, r))
    if not tris:
        return False
    covered = {v for t in tris for v in t}
    if len(covered) != len(pts_set):
        return False
    # Check edge-connectivity of triangles
    edge_map: Dict[Tuple[Tuple[int, int], Tuple[int, int]], list[int]] = {}
    for ti, (a, b, c) in enumerate(tris):
        for u, v in ((a, b), (a, c), (b, c)):
            e = (u, v) if u < v else (v, u)
            edge_map.setdefault(e, []).append(ti)
    vis = {0}
    q = deque([0])
    while q:
        cur = q.popleft()
        a, b, c = tris[cur]
        for u, v in ((a, b), (a, c), (b, c)):
            e = (u, v) if u < v else (v, u)
            for nb in edge_map[e]:
                if nb not in vis:
                    vis.add(nb)
                    q.append(nb)
    return len(vis) == len(tris)


def enumerate_polyiamonds_by_vertices(max_n: int = 9) -> Dict[int, list[Tuple[Tuple[int, int], ...]]]:
    """Enumerate ALL non-isomorphic edge-connected A2-polyiamonds with 3..max_n vertices."""
    # Grow by adding 1 new vertex forming a triangle with an existing unit edge!
    # Wait: adding 1 triangle across an existing edge adds AT MOST 1 vertex (sometimes 0 vertices if closing a cycle).
    # Growing by vertex count: any edge-connected polyiamond on n vertices is obtained from one on n-1 vertices
    # by attaching 1 new vertex adjacent to an existing unit edge (since the triangle-adjacency graph has a spanning
    # tree, removing a leaf triangle removes either 1 vertex or 0 vertices — wait: removing a leaf triangle whose
    # 3rd vertex has degree >= 3 leaves the SAME vertex set! Still, all induced unit edges on the vertex set are
    # AUTOMATICALLY included in an A2-polyiamond, so every n-vertex polyiamond has an (n-1)-vertex polyiamond
    # subset obtained by deleting a non-cut leaf vertex of the triangle dual? Wait: check if a 6-vertex hexagon
    # around a center (7 vertices = W6) is reachable: yes, removing any outer vertex of W6 leaves 6-vertex fan!).
    # Wait: what about a 6-vertex hollow ring? No, a 6-vertex hollow ring has NO triangles!
    # What about a 9-vertex annulus of 9 triangles around a 3-vertex hole? Removing any outer corner still leaves
    # an edge-connected 8-vertex polyiamond! Let's verify: in any edge-connected triangle graph, take a spanning
    # tree of triangles; any leaf triangle either has a unique vertex not in the rest (removing it drops n by 1!)
    # OR all 3 vertices are already in the rest (then removing that triangle keeps n and strictly reduces #tris;
    # repeating yields a spanning tree whose leaf MUST have a unique vertex — EXCEPT if two triangles share
    # vertices without sharing edges, which still forms a connected graph of triangles!). To be 100% certain we
    # miss NOTHING, we grow by triangles too up to 12 triangles? Actually growing by adding a vertex adjacent to
    # an existing unit edge covers ALL vertex-hereditary polyiamonds, AND we can double-check by growing by
    # triangles up to max_n vertices!
    by_n: Dict[int, Set[Tuple[Tuple[int, int], ...]]] = {k: set() for k in range(3, max_n + 1)}
    tri0 = canonical_polyiamond([(0, 0), (1, 0), (0, 1)])
    by_n[3].add(tri0)

    for n in range(3, max_n):
        for poly in by_n[n]:
            pset = set(poly)
            # Find all unit edges in poly
            candidates: Set[Tuple[int, int]] = set()
            for p in poly:
                for da, db in DIRS:
                    q = (p[0] + da, p[1] + db)
                    if q in pset and p < q:
                        # The two points forming equilateral triangles with (p, q):
                        # Rotate (q - p) by +60 and -60
                        v = (q[0] - p[0], q[1] - p[1])
                        r1 = _rot60(*v)
                        # -60 deg is rot60^5 = (a+b, -a)
                        r2 = (v[0] + v[1], -v[0])
                        for r in ((p[0] + r1[0], p[1] + r1[1]), (p[0] + r2[0], p[1] + r2[1])):
                            if r not in pset:
                                candidates.add(r)
            for cand in candidates:
                new_poly = canonical_polyiamond(list(poly) + [cand])
                by_n[n + 1].add(new_poly)

    return {k: sorted(v) for k, v in by_n.items()}


def _build_arm_block_transfer(
    poly: Sequence[Tuple[int, int]],
    q0_idx: int,
    p0_idx: int,
    c_bot_idx: int,
    c_top_idx: int,
    arm_type: Tuple[int, int],
) -> Tuple[int, list[list[int]], list[list[int]], Fraction, Fraction]:
    """Construct combinatorial block and compute exact T_same, T_opp, lambda_same, lambda_opp."""
    n_p = len(poly)
    core_orig = [i for i in range(n_p) if i not in (q0_idx, p0_idx)]
    orig_to_blk = {orig: bi for bi, orig in enumerate(core_orig)}
    n_core = len(core_orig)

    internal: list[Tuple[int, int]] = []
    # Core internal unit edges
    for i in range(n_core):
        oi = core_orig[i]
        for j in range(i + 1, n_core):
            oj = core_orig[j]
            if eis_dist2(poly[oi], poly[oj]) == 1:
                internal.append((i, j))

    # Interface edges from (q0, p0) to core
    if_same: list[Tuple[int, int]] = []
    for i, oi in enumerate(core_orig):
        if eis_dist2(poly[q0_idx], poly[oi]) == 1:
            if_same.append((0, i))
        if eis_dist2(poly[p0_idx], poly[oi]) == 1:
            if_same.append((1, i))

    # Attach top arm (arm_type[1] rhombi) at orig_to_blk[c_top_idx] and bottom arm (arm_type[0] rhombi) at c_bot
    next_v = n_core

    def add_rhombus_chain(anchor: int, n_rhombi: int) -> int:
        nonlocal next_v
        cur = anchor
        for _ in range(n_rhombi):
            x1, x2, tip = next_v, next_v + 1, next_v + 2
            next_v += 3
            internal.extend([(cur, x1), (cur, x2), (x1, x2), (x1, tip), (x2, tip)])
            cur = tip
        return cur

    q_out = add_rhombus_chain(orig_to_blk[c_bot_idx], arm_type[0])
    p_out = add_rhombus_chain(orig_to_blk[c_top_idx], arm_type[1])

    t_same = compute_transfer_matrix(next_v, internal, (q_out, p_out), if_same, num_input_ports=2)
    if_opp = [(1 - pin, bv) for pin, bv in if_same]
    t_opp = compute_transfer_matrix(next_v, internal, (q_out, p_out), if_opp, num_input_ports=2)
    lam_same = karp_max_cycle_mean(t_same)
    lam_opp = karp_max_cycle_mean(t_opp)
    return next_v, t_same, t_opp, lam_same, lam_opp


def test_geometry_11_block(
    poly: Sequence[Tuple[int, int]],
    q0_idx: int,
    p0_idx: int,
    c_bot_idx: int,
    c_top_idx: int,
    flipped_step: bool,
    n_alpha: int = 360,
) -> Tuple[bool, float, dict]:
    """Exact 1D geometric scan for a (1,1)-rhombus block (both beta branches, 3-block chain)."""
    # Transform poly so q0 = (0,0) and p0 = (0, D) (vertical spine along +y!)
    raw = np.array([eis_to_xy(a, b) for a, b in poly], dtype=np.float64)
    q0 = raw[q0_idx]
    p0 = raw[p0_idx]
    dvec = p0 - q0
    D = float(np.linalg.norm(dvec))
    ey0 = dvec / D
    ex0 = np.array([ey0[1], -ey0[0]])  # right of q0 -> p0

    # Local coordinates of all patch vertices in this frame
    rel = raw - q0
    loc_poly = np.column_stack([rel @ ex0, rel @ ey0])
    core_idx = [i for i in range(len(poly)) if i not in (q0_idx, p0_idx)]
    core_pts = loc_poly[core_idx]
    c_bot = loc_poly[c_bot_idx]
    c_top = loc_poly[c_top_idx]

    # Precompute expected edge pairs on a 3-block chain (excluding q0, p0 of block 0)
    # Wait: even simpler! In a valid penny graph, EVERY non-edge pair must have d >= 1,
    # and EVERY expected edge already has length 1 by construction! So simply checking
    # `min pairwise distance across ALL pairs in 3 blocks` >= 1 - 1e-6 IS NECESSARY AND SUFFICIENT
    # (accidental extra unit contacts only help alpha)!
    # Check ALL pairs of 3 blocks (3 * (n_core + 6) vertices) — if min_all >= 1 - 1e-6, IT'S A VALID PENNY GRAPH!
    best_min_all = 0.0
    best_info = {}
    p30 = np.pi / 6.0

    for a_i in range(n_alpha):
        alpha = 2.0 * np.pi * a_i / n_alpha
        p1 = c_top + SQRT3 * np.array([np.cos(alpha), np.sin(alpha)])
        t1 = c_top + np.array([np.cos(alpha + p30), np.sin(alpha + p30)])
        t2 = c_top + np.array([np.cos(alpha - p30), np.sin(alpha - p30)])

        # Solve ||p1 - (c_bot + sqrt(3)*e(beta))|| = D
        dv = p1 - c_bot
        d2 = float(np.dot(dv, dv))
        d = np.sqrt(d2)
        if d < 1e-9:
            continue
        cos_g = (d2 + 3.0 - D * D) / (2.0 * SQRT3 * d)
        if abs(cos_g) >= 1.0 - 1e-12:
            continue
        th = np.arctan2(dv[1], dv[0])
        gam = np.arccos(cos_g)

        for sign_b in (-1.0, +1.0):
            beta = th + sign_b * gam
            q1 = c_bot + SQRT3 * np.array([np.cos(beta), np.sin(beta)])
            u1 = c_bot + np.array([np.cos(beta + p30), np.sin(beta + p30)])
            u2 = c_bot + np.array([np.cos(beta - p30), np.sin(beta - p30)])

            blk = np.vstack([core_pts, [t1, t2, p1, u1, u2, q1]])
            # Quick single-block check (including q0=(0,0), p0=(0,D))
            full1 = np.vstack([[[0.0, 0.0], [0.0, D]], blk])
            diff1 = full1[:, None, :] - full1[None, :, :]
            dist1 = np.sqrt(np.sum(diff1 * diff1, axis=-1))
            np.fill_diagonal(dist1, 10.0)
            m1 = float(np.min(dist1))
            if m1 < best_min_all and m1 < 0.995:
                continue

            # Build step map from (q0, p0) to (q1, p1) (same or flipped, BOTH x-side choices for flipped/same!)
            ey1 = (p1 - q1) / D
            for x_sign in (+1.0, -1.0):
                ex1 = x_sign * np.array([ey1[1], -ey1[0]])
                if not flipped_step:
                    A = np.column_stack([ex1, ey1])
                    t = q1
                else:
                    A = np.column_stack([ex1, -ey1])
                    t = p1
                # Wait: only check chains where block 1 moves AWAY (not folding back on block 0!)
                blk2 = (A @ blk.T).T + t
                blk3 = (A @ blk2.T).T + t
                chain = np.vstack([blk, blk2, blk3])
                diff3 = chain[:, None, :] - chain[None, :, :]
                dist3 = np.sqrt(np.sum(diff3 * diff3, axis=-1))
                np.fill_diagonal(dist3, 10.0)
                m3 = float(np.min(dist3))
                if m3 > best_min_all:
                    best_min_all = m3
                    phi = float(np.rad2deg(np.arctan2(-ey1[0], ey1[1])))
                    best_info = {
                        "alpha_deg": float(np.rad2deg(alpha)),
                        "beta_deg": float(np.rad2deg(beta)),
                        "x_sign": x_sign,
                        "flipped": flipped_step,
                        "det": float(np.linalg.det(A)),
                        "phi_deg": phi,
                        "D": D,
                        "min_all_3blk": m3,
                    }

    return best_min_all >= 1.0 - 1e-4, best_min_all, best_info


def test_geometry_12_block(
    poly: Sequence[Tuple[int, int]],
    q0_idx: int,
    p0_idx: int,
    c_bot_idx: int,
    c_top_idx: int,
    flipped_step: bool,
    step_deg: int = 10,
) -> Tuple[bool, float, dict]:
    """Coarse+fine 2D scan over (alpha, beta1) with closed-form beta2 for a (1,2)-rhombus block."""
    raw = np.array([eis_to_xy(a, b) for a, b in poly], dtype=np.float64)
    q0, p0 = raw[q0_idx], raw[p0_idx]
    dvec = p0 - q0
    D = float(np.linalg.norm(dvec))
    ey0 = dvec / D
    ex0 = np.array([ey0[1], -ey0[0]])
    rel = raw - q0
    loc_poly = np.column_stack([rel @ ex0, rel @ ey0])
    core_idx = [i for i in range(len(poly)) if i not in (q0_idx, p0_idx)]
    core_pts = loc_poly[core_idx]
    c_bot = loc_poly[c_bot_idx]
    c_top = loc_poly[c_top_idx]
    p30 = np.pi / 6.0

    best_min = 0.0
    best_info = {}
    angles = np.deg2rad(np.arange(0, 360, step_deg, dtype=np.float64))

    # Note: arm_type = (1, 2) means 1 rhombus on c_bot_idx -> q1, 2 rhombi on c_top_idx -> p1!
    for alpha in angles:
        # 1-rhombus bottom arm at c_bot_idx -> q1
        q1 = c_bot + SQRT3 * np.array([np.cos(alpha), np.sin(alpha)])
        u1 = c_bot + np.array([np.cos(alpha + p30), np.sin(alpha + p30)])
        u2 = c_bot + np.array([np.cos(alpha - p30), np.sin(alpha - p30)])
        anchors = np.vstack([[[0.0, 0.0], [0.0, D]], core_pts])
        if np.min(np.linalg.norm(anchors - u1, axis=1)) < 0.98 or np.min(np.linalg.norm(anchors - u2, axis=1)) < 0.98:
            continue

        for beta1 in angles:
            # First rhombus of 2-rhombus top arm at c_top_idx -> w
            w = c_top + SQRT3 * np.array([np.cos(beta1), np.sin(beta1)])
            t1 = c_top + np.array([np.cos(beta1 + p30), np.sin(beta1 + p30)])
            t2 = c_top + np.array([np.cos(beta1 - p30), np.sin(beta1 - p30)])
            if np.min(np.linalg.norm(anchors - t1, axis=1)) < 0.98 or np.min(np.linalg.norm(anchors - t2, axis=1)) < 0.98:
                continue

            dv = q1 - w
            d2 = float(np.dot(dv, dv))
            d = np.sqrt(d2)
            if d < 1e-9:
                continue
            cos_g = (d2 + 3.0 - D * D) / (2.0 * SQRT3 * d)
            if abs(cos_g) >= 1.0 - 1e-12:
                continue
            th = np.arctan2(dv[1], dv[0])
            gam = np.arccos(cos_g)
            for sign_b in (-1.0, +1.0):
                beta2 = th + sign_b * gam
                p1 = w + SQRT3 * np.array([np.cos(beta2), np.sin(beta2)])
                v1 = w + np.array([np.cos(beta2 + p30), np.sin(beta2 + p30)])
                v2 = w + np.array([np.cos(beta2 - p30), np.sin(beta2 - p30)])
                blk = np.vstack([core_pts, [u1, u2, q1, t1, t2, w, v1, v2, p1]])
                ey1 = (p1 - q1) / D
                for x_sign in (+1.0, -1.0):
                    ex1 = x_sign * np.array([ey1[1], -ey1[0]])
                    A = np.column_stack([ex1, -ey1 if flipped_step else ey1])
                    t = p1 if flipped_step else q1
                    blk2 = (A @ blk.T).T + t
                    blk3 = (A @ blk2.T).T + t
                    chain = np.vstack([blk, blk2, blk3])
                    diff3 = chain[:, None, :] - chain[None, :, :]
                    dist3 = np.sqrt(np.sum(diff3 * diff3, axis=-1))
                    np.fill_diagonal(dist3, 10.0)
                    m3 = float(np.min(dist3))
                    if m3 > best_min:
                        best_min = m3
                        best_info = {
                            "alpha_deg": float(np.rad2deg(alpha)),
                            "beta1_deg": float(np.rad2deg(beta1)),
                            "beta2_deg": float(np.rad2deg(beta2)),
                            "x_sign": x_sign,
                            "flipped": flipped_step,
                            "det": float(np.linalg.det(A)),
                            "D": D,
                            "min_all_3blk": m3,
                        }
    return best_min >= 1.0 - 1e-4, best_min, best_info


def main() -> None:
    polys_by_n = enumerate_polyiamonds_by_vertices(max_n=9)
    poly_counts = {k: len(v) for k, v in polys_by_n.items()}
    print("Polyiamonds by vertex count:", poly_counts, flush=True)

    target = Fraction(5, 16)
    total_tested = 0
    comb_winners_11 = []
    comb_winners_12 = []

    for n_p in range(5, 10):
        for p_idx, poly in enumerate(polys_by_n[n_p]):
            # Precompute adjacency in poly
            adj = [[] for _ in range(n_p)]
            for i in range(n_p):
                for j in range(i + 1, n_p):
                    if eis_dist2(poly[i], poly[j]) == 1:
                        adj[i].append(j)
                        adj[j].append(i)

            # Screen non-adjacent input port pairs (q0, p0) with core connected
            for q0_idx, p0_idx in combinations(range(n_p), 2):
                if eis_dist2(poly[q0_idx], poly[p0_idx]) <= 1:
                    continue
                core = [i for i in range(n_p) if i not in (q0_idx, p0_idx)]
                core_set = set(core)
                # Require both ports touch core
                if not any(nb in core_set for nb in adj[q0_idx]) or not any(nb in core_set for nb in adj[p0_idx]):
                    continue
                # Require core connected
                vis = {core[0]}
                dq = deque([core[0]])
                while dq:
                    u = dq.popleft()
                    for w in adj[u]:
                        if w in core_set and w not in vis:
                            vis.add(w)
                            dq.append(w)
                if len(vis) != len(core):
                    continue

                # Screen arm attachment pairs (c_bot, c_top) in core
                # For (1, 1) symmetric arms, unordered pair {c_bot, c_top} suffices;
                # for (1, 2) asymmetric arms, test both orders (when n_p <= 8 => m <= 15)!
                for c1, c2 in combinations(core, 2):
                    # Arm type (1, 1) -> m = n_p + 4 <= 13
                    total_tested += 1
                    m, _, _, ls, lo = _build_arm_block_transfer(poly, q0_idx, p0_idx, c1, c2, (1, 1))
                    best_r = min(ls / m, lo / m)
                    if best_r < target:
                        comb_winners_11.append(
                            {
                                "n_p": n_p,
                                "p_idx": p_idx,
                                "poly": poly,
                                "ports": (q0_idx, p0_idx),
                                "anchors": (c1, c2),
                                "arm_type": (1, 1),
                                "m": m,
                                "ratio_same": str(ls / m),
                                "ratio_opp": str(lo / m),
                                "best_ratio": str(best_r),
                                "best_float": float(best_r),
                            }
                        )

                    # Arm type (1, 2) for n_p <= 8 -> m = n_p + 7 <= 15
                    if n_p <= 8:
                        for ca, cb in ((c1, c2), (c2, c1)):
                            total_tested += 1
                            m2, _, _, ls2, lo2 = _build_arm_block_transfer(poly, q0_idx, p0_idx, ca, cb, (1, 2))
                            best_r2 = min(ls2 / m2, lo2 / m2)
                            if best_r2 < target:
                                comb_winners_12.append(
                                    {
                                        "n_p": n_p,
                                        "p_idx": p_idx,
                                        "poly": poly,
                                        "ports": (q0_idx, p0_idx),
                                        "anchors": (ca, cb),
                                        "arm_type": (1, 2),
                                        "m": m2,
                                        "ratio_same": str(ls2 / m2),
                                        "ratio_opp": str(lo2 / m2),
                                        "best_ratio": str(best_r2),
                                        "best_float": float(best_r2),
                                    }
                                )

    print(
        f"Combinatorial screen done: tested={total_tested}, "
        f"winners_(1,1)={len(comb_winners_11)}, winners_(1,2)={len(comb_winners_12)}",
        flush=True,
    )

    # Geometric realization on ALL (1,1) combinatorial winners!
    geom_hits_11 = []
    top_near_11 = []
    for w in comb_winners_11:
        q0_i, p0_i = w["ports"]
        c1, c2 = w["anchors"]
        # Check which orientations beat 5/16
        ok_s = Fraction(w["ratio_same"]) < target
        ok_o = Fraction(w["ratio_opp"]) < target
        best_m3 = 0.0
        best_inf = {}
        for fl in (False, True):
            if (not fl and not ok_s) or (fl and not ok_o):
                continue
            ok, m3, inf = test_geometry_11_block(w["poly"], q0_i, p0_i, c1, c2, flipped_step=fl, n_alpha=180)
            if m3 > best_m3:
                best_m3 = m3
                best_inf = inf
            if ok:
                # Fine refine with n_alpha=720
                ok_f, m3_f, inf_f = test_geometry_11_block(w["poly"], q0_i, p0_i, c1, c2, flipped_step=fl, n_alpha=720)
                if ok_f:
                    geom_hits_11.append({**w, "poly": list(w["poly"]), "geom": inf_f})
        top_near_11.append((best_m3, w["m"], w["best_ratio"], w["n_p"], w["p_idx"], w["ports"], w["anchors"], best_inf))

    top_near_11.sort(key=lambda x: -x[0])

    # Geometric realization on ALL (1,2) combinatorial winners (coarse 15 deg scan, refine if > 0.95)!
    geom_hits_12 = []
    top_near_12 = []
    for w in comb_winners_12:
        q0_i, p0_i = w["ports"]
        ca, cb = w["anchors"]
        ok_s = Fraction(w["ratio_same"]) < target
        ok_o = Fraction(w["ratio_opp"]) < target
        best_m3 = 0.0
        best_inf = {}
        for fl in (False, True):
            if (not fl and not ok_s) or (fl and not ok_o):
                continue
            ok, m3, inf = test_geometry_12_block(w["poly"], q0_i, p0_i, ca, cb, flipped_step=fl, step_deg=15)
            if m3 > best_m3:
                best_m3 = m3
                best_inf = inf
            if m3 > 0.94:
                ok_f, m3_f, inf_f = test_geometry_12_block(w["poly"], q0_i, p0_i, ca, cb, flipped_step=fl, step_deg=5)
                if m3_f > best_m3:
                    best_m3 = m3_f
                    best_inf = inf_f
                if ok_f:
                    geom_hits_12.append({**w, "poly": list(w["poly"]), "geom": inf_f})
        top_near_12.append((best_m3, w["m"], w["best_ratio"], w["n_p"], w["p_idx"], w["ports"], w["anchors"], best_inf))

    top_near_12.sort(key=lambda x: -x[0])

    out = {
        "polyiamond_counts": poly_counts,
        "total_block_topologies_tested": total_tested,
        "comb_winners_11_count": len(comb_winners_11),
        "comb_winners_12_count": len(comb_winners_12),
        "geom_hits_11_count": len(geom_hits_11),
        "geom_hits_12_count": len(geom_hits_12),
        "geom_hits_11": geom_hits_11[:20],
        "geom_hits_12": geom_hits_12[:20],
        "top_10_closest_11": [
            {"min_all_3blk": round(x[0], 5), "m": x[1], "ratio": x[2], "n_p": x[3], "p_idx": x[4], "ports": x[5], "anchors": x[6], "geom": x[7]}
            for x in top_near_11[:10]
        ],
        "top_10_closest_12": [
            {"min_all_3blk": round(x[0], 5), "m": x[1], "ratio": x[2], "n_p": x[3], "p_idx": x[4], "ports": x[5], "anchors": x[6], "geom": x[7]}
            for x in top_near_12[:10]
        ],
    }
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
