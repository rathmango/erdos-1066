"""Probe 3B & 3C — Extended 1D (0,1)/(0,2) Blocks, 2D Shared-Core/Brick-Wall Wallpaper Blocks,
and 3-Port Hexagonal/Triangular Y-Hub Networks (testing H1 and H3 against 5/16 = 0.3125).
"""

from __future__ import annotations

import json
from collections import deque
from fractions import Fraction
from itertools import combinations
from typing import Dict, List, Sequence, Set, Tuple

import numpy as np
from scipy.optimize import minimize

from erdos1066.combinatorics import compute_transfer_matrix, karp_max_cycle_mean, solve_mis
from erdos1066.realizer import realize_penny_graph

# Reuse Eisenstein polyiamond enumerator from probe_3a
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from probe_3a_polyiamonds import (
    DIRS,
    HS3,
    SQRT3,
    _build_arm_block_transfer,
    eis_dist2,
    eis_to_xy,
    enumerate_polyiamonds_by_vertices,
)


def probe_3a_extended_mixed_arms() -> dict:
    """Check (0, 1), (0, 2), and (0, 0) arm types (direct unit-edge bridges + rhombi!)
    on ALL polyiamonds up to n_p = 9 (and (1, 1) on n_p = 10 -> m = 14) for lambda/m < 5/16!

    Wait: arm_type (0, k) means one port attaches by a DIRECT unit-distance edge (0 rhombi, just 1 tip vertex
    connected by 1 edge to anchor — adding 1 vertex, Wait: a 0-rhombus arm is a single unit edge from anchor
    to q_out, adding 1 new vertex!). Let's check BOTH:
      - 0-rhombus arm = 1 new vertex (q_out) connected by 1 edge to anchor (a unit-distance bridge!)
      - 1-rhombus arm = 3 new vertices
      - 2-rhombus arm = 6 new vertices
    """
    polys = enumerate_polyiamonds_by_vertices(max_n=10)
    target = Fraction(5, 16)
    tested = 0
    winners = []

    def build_general_arm_tm(poly, q0_idx, p0_idx, c_bot_idx, c_top_idx, arm_bot: int, arm_top: int):
        """arm_k = 0 means a 1-edge unit bridge (1 new vertex); arm_k >= 1 means k rhombi (3k new vertices)."""
        n_p = len(poly)
        core_orig = [i for i in range(n_p) if i not in (q0_idx, p0_idx)]
        orig_to_blk = {orig: bi for bi, orig in enumerate(core_orig)}
        n_core = len(core_orig)

        internal: list[Tuple[int, int]] = []
        for i in range(n_core):
            for j in range(i + 1, n_core):
                if eis_dist2(poly[core_orig[i]], poly[core_orig[j]]) == 1:
                    internal.append((i, j))

        if_same: list[Tuple[int, int]] = []
        for i, oi in enumerate(core_orig):
            if eis_dist2(poly[q0_idx], poly[oi]) == 1:
                if_same.append((0, i))
            if eis_dist2(poly[p0_idx], poly[oi]) == 1:
                if_same.append((1, i))

        next_v = n_core

        def add_arm(anchor: int, n_rh: int) -> int:
            nonlocal next_v
            if n_rh == 0:
                tip = next_v
                next_v += 1
                internal.append((anchor, tip))
                return tip
            cur = anchor
            for _ in range(n_rh):
                x1, x2, tip = next_v, next_v + 1, next_v + 2
                next_v += 3
                internal.extend([(cur, x1), (cur, x2), (x1, x2), (x1, tip), (x2, tip)])
                cur = tip
            return cur

        q_out = add_arm(orig_to_blk[c_bot_idx], arm_bot)
        p_out = add_arm(orig_to_blk[c_top_idx], arm_top)

        t_same = compute_transfer_matrix(next_v, internal, (q_out, p_out), if_same, num_input_ports=2)
        if_opp = [(1 - pin, bv) for pin, bv in if_same]
        t_opp = compute_transfer_matrix(next_v, internal, (q_out, p_out), if_opp, num_input_ports=2)
        return next_v, internal, if_same, (q_out, p_out), karp_max_cycle_mean(t_same), karp_max_cycle_mean(t_opp)

    # Test (0, 0), (0, 1), (0, 2) on n_p = 5..9 (and (1, 1) on n_p = 10!)
    for n_p in range(5, 11):
        arm_specs = [(1, 1)] if n_p == 10 else [(0, 0), (0, 1), (0, 2)]
        for p_idx, poly in enumerate(polys[n_p]):
            adj = [[] for _ in range(n_p)]
            for i in range(n_p):
                for j in range(i + 1, n_p):
                    if eis_dist2(poly[i], poly[j]) == 1:
                        adj[i].append(j)
                        adj[j].append(i)

            for q0_idx, p0_idx in combinations(range(n_p), 2):
                if eis_dist2(poly[q0_idx], poly[p0_idx]) <= 1:
                    continue
                core = [i for i in range(n_p) if i not in (q0_idx, p0_idx)]
                core_set = set(core)
                if not any(nb in core_set for nb in adj[q0_idx]) or not any(nb in core_set for nb in adj[p0_idx]):
                    continue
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

                for c1, c2 in combinations(core, 2):
                    for ab, at in arm_specs:
                        pairs_to_test = [(c1, c2)] if ab == at else [(c1, c2), (c2, c1)]
                        for ca, cb in pairs_to_test:
                            tested += 1
                            m, internal, if_same, out_ports, ls, lo = build_general_arm_tm(
                                poly, q0_idx, p0_idx, ca, cb, ab, at
                            )
                            best_r = min(ls / m, lo / m)
                            if best_r < target:
                                winners.append(
                                    {
                                        "n_p": n_p,
                                        "p_idx": p_idx,
                                        "poly": poly,
                                        "ports": (q0_idx, p0_idx),
                                        "anchors": (ca, cb),
                                        "arms": (ab, at),
                                        "m": m,
                                        "ratio_same": str(ls / m),
                                        "ratio_opp": str(lo / m),
                                        "best_ratio": str(best_r),
                                        "best_float": float(best_r),
                                        "internal": internal,
                                        "if_same": if_same,
                                        "out_ports": out_ports,
                                    }
                                )

    # Deduplicate winners by (n_p, p_idx, arms, m, best_ratio) for geometric testing, keeping all distinct
    geom_hits = []
    best_near = []
    # Test geometry on a 3-block open chain via lossless realizer (for (0,k) arms!) and exact 1D scan for (1,1) at n_p=10
    from probe_3a_polyiamonds import test_geometry_11_block

    for w in winners:
        ab, at = w["arms"]
        ok_s = Fraction(w["ratio_same"]) < target
        ok_o = Fraction(w["ratio_opp"]) < target
        if (ab, at) == (1, 1):
            best_m3 = 0.0
            best_inf = {}
            for fl in (False, True):
                if (not fl and not ok_s) or (fl and not ok_o):
                    continue
                ok, m3, inf = test_geometry_11_block(
                    w["poly"], w["ports"][0], w["ports"][1], w["anchors"][0], w["anchors"][1], fl, n_alpha=180
                )
                if m3 > best_m3:
                    best_m3 = m3
                    best_inf = inf
                if ok:
                    geom_hits.append({k: v for k, v in w.items() if k not in ("internal", "if_same")} | {"geom": inf})
            best_near.append((best_m3, w["m"], w["arms"], w["best_ratio"], w["n_p"], w["p_idx"], best_inf))
        else:
            # Build 2-block graph (including initial q0, p0) and test realizability via lossless realizer!
            # Wait: 2 blocks + initial q0, p0 has 2*m + 2 vertices.
            m = w["m"]
            q_out, p_out = w["out_ports"]
            for fl in (False, True):
                if (not fl and not ok_s) or (fl and not ok_o):
                    continue
                n_g = 2 * m + 2  # vertices 0,1 = q0,p0; 2..m+1 = block 0; m+2..2m+1 = block 1
                edges_g: list[Tuple[int, int]] = []
                for b in range(2):
                    off = 2 + b * m
                    for u, v in w["internal"]:
                        edges_g.append((off + u, off + v))
                    if b == 0:
                        for pin, bv in w["if_same"]:
                            edges_g.append((pin, off + bv))
                    else:
                        prev_ports = (2 + q_out, 2 + p_out)
                        if_e = [(1 - pin, bv) for pin, bv in w["if_same"]] if fl else w["if_same"]
                        for pin, bv in if_e:
                            edges_g.append((prev_ports[pin], off + bv))
                res = realize_penny_graph(n_g, edges_g, n_restarts=12, seed=7)
                best_near.append((res.min_all_pair_dist, m, w["arms"], w["best_ratio"], w["n_p"], w["p_idx"], {"flipped": fl, "reason": res.reason}))
                if res.success:
                    # Re-test on 3-block chain with higher precision!
                    geom_hits.append(
                        {
                            "n_p": w["n_p"],
                            "p_idx": w["p_idx"],
                            "poly": list(w["poly"]),
                            "ports": w["ports"],
                            "anchors": w["anchors"],
                            "arms": w["arms"],
                            "m": m,
                            "best_ratio": w["best_ratio"],
                            "flipped": fl,
                            "min_ne_2blk": res.min_non_edge_dist,
                            "edge_err_2blk": res.max_edge_err,
                        }
                    )

    best_near.sort(key=lambda x: -x[0])
    return {
        "tested": tested,
        "comb_winners_count": len(winners),
        "winners_by_arms": {
            str(k): sum(1 for w in winners if w["arms"] == k) for k in sorted({w["arms"] for w in winners})
        },
        "geom_hits_count": len(geom_hits),
        "geom_hits": geom_hits[:20],
        "top_10_closest": [
            {"min_dist": round(x[0], 5), "m": x[1], "arms": x[2], "ratio": x[3], "n_p": x[4], "p_idx": x[5], "info": x[6]}
            for x in best_near[:10]
        ],
    }


def probe_3b_2d_brickwall_and_shared_core() -> dict:
    """Test 2D staggered brick-walls and 2D bilateral shared-spine / shared-column 2-defect blocks!

    Specifically tests:
    1. Staggered 2D brick-wall of L-spine blocks (L = 2, 3, 4) with inter-spine unit edge q' - p''
       and arm lengths (1,1), (1,2), (2,2) — BOTH combinatorially (exact CP-SAT on 4x2 / 6x2 tori)
       AND geometrically (continuous 2D periodic lattice optimization over tilt + hinge angles!).
    2. Bilateral shared-spine / shared-column 2-defect blocks (m = 26..31) — combinatorial CP-SAT first,
       then periodic geometric realization!
    """
    results = {"brickwall_families": [], "shared_core_families": []}

    # --- Family 1: Staggered 2D brick-wall with inter-spine edge q' - p'' ---
    # Each block owns:
    # - spine (L+1 vertices: y = 0..L, where 0=q, L=p)
    # - second column (L vertices: c1..cL)
    # - top arm from cL to q_upper_right (r_top rhombi -> 3*r_top - 1 internal arm vertices, since tip IS q_upper_right!)
    # - bottom arm from c1 to p_lower_right (r_bot rhombi -> 3*r_bot - 1 internal arm vertices, since tip IS p_lower_right!)
    # PLUS unit edge (p_lower, q_upper) in every column!
    # Total vertices per block = (L+1) + L + (3*r_top - 1) + (3*r_bot - 1) = 2*L - 1 + 3*(r_top + r_bot)!
    # Check L=4, (r_top, r_bot)=(1, 1): 7 + 6 = 13 vertices!!
    # Check L=4, (r_top, r_bot)=(1, 2): 7 + 9 = 16 vertices!
    # Check L=4, (r_top, r_bot)=(2, 2): 7 + 12 = 19 vertices!
    # Check L=3, (r_top, r_bot)=(1, 1): 5 + 6 = 11 vertices!
    # Check L=3, (r_top, r_bot)=(1, 2): 5 + 9 = 14 vertices!
    # Check L=3, (r_top, r_bot)=(2, 2): 5 + 12 = 17 vertices!
    # Check L=5, (r_top, r_bot)=(1, 1): 9 + 6 = 15 vertices!
    # Check L=5, (r_top, r_bot)=(1, 2): 9 + 9 = 18 vertices!
    # Check L=5, (r_top, r_bot)=(2, 2): 9 + 12 = 21 vertices!
    # WAIT: Also test WITHOUT inter-spine edge, and with an inter-spine TRIANGLE or 2-step bridge!

    for L in (2, 3, 4, 5):
        for r_top, r_bot in ((1, 1), (1, 2), (2, 2)):
            for with_inter_edge in (True, False):
                m_blk = (L + 1) + L + (3 * r_top - 1) + (3 * r_bot - 1)
                # Build NC x NR periodic brick-wall torus (NC=4 cols, NR=3 rows)
                NC, NR = 4, 3
                n_total = NC * NR * m_blk
                edges: Set[Tuple[int, int]] = set()

                def bid(c: int, r: int) -> int:
                    return ((c % NC) * NR + (r % NR)) * m_blk

                for c in range(NC):
                    for r in range(NR):
                        off = bid(c, r)
                        # Spine vertices: 0..L (0 = q, L = p)
                        for i in range(L):
                            edges.add((off + i, off + i + 1))
                        # Second column: L+1 .. 2L (c1 .. cL)
                        c_off = off + L + 1
                        for i in range(L - 1):
                            edges.add((c_off + i, c_off + i + 1))
                        for i in range(L):
                            edges.add((off + i, c_off + i))
                            edges.add((off + i + 1, c_off + i))

                        # Inter-spine unit edge between p of (c, r) and q of (c, r+1)
                        if with_inter_edge:
                            u = off + L
                            v = bid(c, r + 1) + 0
                            edges.add((min(u, v), max(u, v)))

                        # Staggered wiring to column c+1:
                        # Upper target: q of (c+1, r + (c % 2))
                        # Lower target: p of (c+1, r - 1 + (c % 2))  (adjacent to upper target via inter_edge!)
                        r_up = (r + (c % 2)) % NR
                        r_lo = (r - 1 + (c % 2)) % NR
                        q_target = bid(c + 1, r_up) + 0
                        p_target = bid(c + 1, r_lo) + L

                        cur_v = off + 2 * L + 1

                        def wire_rhombi(start_v: int, end_v: int, n_rh: int):
                            nonlocal cur_v
                            prev = start_v
                            for idx in range(n_rh):
                                x1, x2 = cur_v, cur_v + 1
                                cur_v += 2
                                if idx < n_rh - 1:
                                    tip = cur_v
                                    cur_v += 1
                                else:
                                    tip = end_v
                                for a, b in ((prev, x1), (prev, x2), (x1, x2), (x1, tip), (x2, tip)):
                                    edges.add((min(a, b), max(a, b)))
                                prev = tip

                        wire_rhombi(c_off + L - 1, q_target, r_top)
                        wire_rhombi(c_off + 0, p_target, r_bot)

                al, _, _ = solve_mis(n_total, edges, time_limit=30.0)
                ratio = Fraction(al, n_total)
                entry = {
                    "L": L,
                    "arms": (r_top, r_bot),
                    "inter_edge": with_inter_edge,
                    "m_blk": m_blk,
                    "n_torus": n_total,
                    "alpha": al,
                    "ratio": str(ratio),
                    "ratio_float": float(ratio),
                    "beats_5_16": ratio < Fraction(5, 16),
                }
                results["brickwall_families"].append(entry)

    # Now run periodic 2D geometric optimization on EVERY brickwall combinatorial winner with ratio < 5/16!
    for entry in results["brickwall_families"]:
        if not entry["beats_5_16"]:
            continue
        L = entry["L"]
        rt, rb = entry["arms"]
        # Only optimize inter_edge=True or False cases!
        # Variables: dx_col, arm angles (rt + rb angles, wait: tip positions are fixed by lattice!),
        # AND spine vertical spacing dy_gap (== 1.0 if inter_edge else >= 1.0), AND column tilt angle psi!
        # Even cleaner: let spine (c, r) sit at origin_cr = c*(dx, dy_col) + r*(0, L + dy_gap),
        # with spine direction tilted by angle psi (or vertical = 0, allowing lattice shear dy_col!).
        # For a single block, optimize continuous coords of the internal arm vertices (3*rt-1 + 3*rb-1) + (dx, dy_col, psi, dy_gap)
        # subject to unit edge lengths and ALL pairwise distances >= 1 across 3x3 block neighborhood!
        geom_res = _optimize_brickwall_geometry(L, rt, rb, entry["inter_edge"])
        entry["geom"] = geom_res

    return results


def _optimize_brickwall_geometry(
    L: int, r_top: int, r_bot: int, inter_edge: bool, n_restarts: int = 16
) -> dict:
    """Continuous periodic 2D optimization for a staggered brick-wall family."""
    rng = np.random.default_rng(1066 + 100 * L + 10 * r_top + r_bot)

    # In local block coordinates:
    # Spine: (0, 0) .. (0, L), second column: (HS3, 0.5) .. (HS3, L - 0.5)
    # Periodic vectors:
    #   tau_y = (0, L + gap)  (if inter_edge: gap == 1.0; else gap >= 1.0, and let gap vector also tilt by angle gamma!)
    #   Wait: allowing the inter-spine unit edge q_up - p_lo to be TILTED by angle gamma from vertical is HUGE!!
    #   Check! If p_lo = (0, L) and q_up = (sin(gamma), L + cos(gamma)), then ||q_up - p_lo|| = 1 ALWAYS,
    #   and tau_y = (sin(gamma), L + cos(gamma))!! That adds 1 crucial free angle gamma for FREE!!
    #   And column step vector tau_c = (dx_c, dy_c) is 2 free continuous parameters!
    #   For each arm with n_rh rhombi:
    #     - If n_rh == 1: rhombus between anchor A and target B exists iff ||B - A|| == sqrt(3)!
    #       (Or treat arm angles + exact equality ||tip - target||^2 == 0!)
    #     - If n_rh == 2: knee w has 1 angle beta1, second rhombus has 1 angle beta2!
    #   Even cleaner: parameterize EVERY rhombus by its angle theta_k (so ALL 5 rhombus edges are EXACTLY 1.0!),
    #   and penalize ||arm_tip - target||^2 == 0 + disk overlaps d < 1 across a 3x3 periodic grid!

    n_angles = r_top + r_bot
    # Vars: [dx_c, dy_c, gamma, (gap if not inter_edge), theta_top_0..rt-1, theta_bot_0..rb-1]
    base_spine = np.array([[0.0, float(i)] for i in range(L + 1)] + [[HS3, i + 0.5] for i in range(L)], dtype=np.float64)
    p30 = np.pi / 6.0

    def build_block_and_targets(z: np.ndarray):
        dx_c, dy_c, gamma = z[0], z[1], z[2]
        gap = 1.0 if inter_edge else max(1.0, 1.0 + z[3] * z[3])
        idx0 = 3 if inter_edge else 4
        th_top = z[idx0 : idx0 + r_top]
        th_bot = z[idx0 + r_top : idx0 + r_top + r_bot]

        tau_y = np.array([gap * np.sin(gamma), L + gap * np.cos(gamma)])
        tau_c = np.array([dx_c, dy_c])

        # Targets in next column:
        # q_target = tau_c (bottom of upper-right spine at (c+1, r_up))
        # p_target = tau_c - tau_y + (0, L) = tau_c - (gap*sin(gamma), gap*cos(gamma))
        q_target = tau_c
        p_target = tau_c - np.array([gap * np.sin(gamma), gap * np.cos(gamma)])

        arm_pts = []
        # Top arm from cL = (HS3, L - 0.5)
        cur = np.array([HS3, L - 0.5])
        for k, th in enumerate(th_top):
            x1 = cur + np.array([np.cos(th + p30), np.sin(th + p30)])
            x2 = cur + np.array([np.cos(th - p30), np.sin(th - p30)])
            tip = cur + SQRT3 * np.array([np.cos(th), np.sin(th)])
            arm_pts.extend([x1, x2])
            if k < r_top - 1:
                arm_pts.append(tip)
            cur = tip
        tip_top = cur

        # Bottom arm from c1 = (HS3, 0.5)
        cur = np.array([HS3, 0.5])
        for k, th in enumerate(th_bot):
            x1 = cur + np.array([np.cos(th + p30), np.sin(th + p30)])
            x2 = cur + np.array([np.cos(th - p30), np.sin(th - p30)])
            tip = cur + SQRT3 * np.array([np.cos(th), np.sin(th)])
            arm_pts.extend([x1, x2])
            if k < r_bot - 1:
                arm_pts.append(tip)
            cur = tip
        tip_bot = cur

        blk = np.vstack([base_spine, np.array(arm_pts)])
        return blk, tau_c, tau_y, tip_top, q_target, tip_bot, p_target

    # Build 2x3 patch of blocks (c in {0, 1}, r in {-1, 0, 1}) for exact overlap checking
    # Note: every pair of blocks within 1 column and 1 row covers ALL local contacts!
    offsets_cr = [(0, 0), (0, 1), (0, -1), (1, 0), (1, 1), (1, -1)]
    m_blk = (L + 1) + L + (3 * r_top - 1) + (3 * r_bot - 1)

    # Identify exact expected unit edges within the 6-block patch so we don't penalize them!
    def loss(z: np.ndarray, margin: float, w_tip: float, w_ov: float) -> float:
        blk, tau_c, tau_y, tip_t, q_t, tip_b, p_t = build_block_and_targets(z)
        err_t = tip_t - q_t
        err_b = tip_b - p_t
        val = w_tip * (float(np.dot(err_t, err_t)) + float(np.dot(err_b, err_b)))
        # Keep tau_c moving right (dx_c > 1.5) to prevent folding back onto same column
        if tau_c[0] < 1.5:
            val += 100.0 * (1.5 - tau_c[0]) ** 2

        # Assemble 6 blocks and check ALL pairwise distances against block (0, 0)
        # Every pair (u in blk0, v in patch) must have d >= 1 (except u == v in blk0)!
        # Note: expected unit edges already have d == 1.0, so penalizing max(0, (1+margin)^2 - d^2)
        # ONLY for pairs with d^2 < 0.9999? No, when margin = 0, d^2 == 1.0 has ZERO penalty!
        # Wait: at margin = 0, exact unit edges have 1 - d^2 == 0 => ZERO penalty!!
        all_pts = np.vstack([blk + c * tau_c + r * tau_y for c, r in offsets_cr])
        # Compute distances from block 0 (indices 0..m_blk-1) to all_pts
        diff = blk[:, None, :] - all_pts[None, :, :]
        d2 = diff[:, :, 0] ** 2 + diff[:, :, 1] ** 2
        # Mask out self-distances (i == j in block 0)
        for i in range(m_blk):
            d2[i, i] = 10.0
        thresh = (1.0 + margin) ** 2
        # Only penalize distances strictly below thresh (at margin=0, exact unit edges have 0 penalty!)
        viol = np.maximum(0.0, thresh - d2)
        val += w_ov * float(np.sum(viol * viol))
        return val

    best_err = 1e9
    best_min_d = 0.0
    best_z = None

    for trial in range(n_restarts):
        z0 = [rng.uniform(2.0, 5.0), rng.uniform(-1.0, L + 1.0), rng.uniform(-1.0, 1.0)]
        if not inter_edge:
            z0.append(rng.uniform(0.0, 1.0))
        z0.extend(rng.uniform(-1.5, 1.5, size=n_angles).tolist())
        z0_arr = np.array(z0, dtype=np.float64)

        r1 = minimize(loss, z0_arr, args=(0.0, 50.0, 20.0), method="BFGS", options={"maxiter": 400})
        r2 = minimize(loss, r1.x, args=(0.0, 1000.0, 200.0), method="BFGS", options={"maxiter": 500})

        blk, tau_c, tau_y, tip_t, q_t, tip_b, p_t = build_block_and_targets(r2.x)
        tip_err = max(float(np.linalg.norm(tip_t - q_t)), float(np.linalg.norm(tip_b - p_t)))
        # Check ALL pairs across 3x3 blocks (c in {-1,0,1}, r in {-1,0,1})
        pts9 = np.vstack([blk + c * tau_c + r * tau_y for c in (-1, 0, 1) for r in (-1, 0, 1)])
        diff = blk[:, None, :] - pts9[None, :, :]
        d = np.sqrt(diff[:, :, 0] ** 2 + diff[:, :, 1] ** 2)
        # Mask self (block (0,0) is index 4 in 3x3 list!)
        off0 = 4 * m_blk
        for i in range(m_blk):
            d[i, off0 + i] = 10.0
        min_d = float(np.min(d))

        score = tip_err + max(0.0, 1.0 - min_d)
        if score < best_err:
            best_err = score
            best_min_d = min_d
            best_z = r2.x.copy()
        if tip_err < 1e-5 and min_d >= 1.0 - 1e-4:
            return {
                "realized": True,
                "tip_err": tip_err,
                "min_all_dist": min_d,
                "params": best_z.tolist(),
            }

    return {
        "realized": False,
        "best_score": round(best_err, 5),
        "best_min_dist": round(best_min_d, 5),
        "params": best_z.tolist() if best_z is not None else [],
    }


def probe_3c_hexagonal_yhubs() -> dict:
    """Probe 3C — Test 3-Port C3-Symmetric A2-Polyiamond Y-Hubs on 2D Triangular & Honeycomb Lattices (H3)."""
    # Build C3-symmetric triangle-centered AND vertex-centered A2-hubs and link them by:
    #   (a) single unit edge (0 new vertices per link)
    #   (b) 1-rhombus bridge (2 new vertices per link = 3 per hub on honeycomb!)
    #   (c) 2-rhombus bridge (5 new vertices per link = 7.5 per hub!)
    #   (d) double-port link (2 parallel 1-rhombus arms per side, like a 3-way B16 hub!)
    # Wait: On a honeycomb (3-regular) lattice of hubs, EVERY link connects Hub A (even) to Hub B (odd) -> bipartite!
    # Wait: even on a bipartite honeycomb, a hub with 3 ports where each port-pair has a 2-port inverter
    # (like B16!) creates a 3-way frustrated network!
    # Let's test BOTH:
    #   1. 3-way B16-style 2-port-per-side Y-hub (6 ports total: 3 pairs of (q, p) around a C3-symmetric A2 hexagon!)
    #      Wait: on a honeycomb lattice, each Y-hub has 3 outgoing 2-port faces (6 edges -> 1.5 interfaces/hub)!
    #   2. Single-port-per-side Y-hub on a NON-bipartite 2D Kagome / triangular / snub lattice (odd cycles of hubs!)

    yhub_results = []

    # Test 1: C3-symmetric 3-sided hexagonal Y-hub with 1-rhombus + 1-rhombus arms on each of 3 sides?
    # Wait: a regular hexagon of side length L in A2 has 3 alternating sides of length L (say L=2, 3, 4)!
    # Let's check exact vertex counts for C3-symmetric A2-hexagonal hubs with 3 input/output sides:
    # A truncated triangle (C3-symmetric) with alternating side lengths (L, s):
    # Actually simplest C3-symmetric 3-port-pair hub:
    #   Take a central A2 triangle/hexagon of side L (L=2 -> 19 vertices; L=1 -> 7 vertices = W6;
    #   Wait: 12-vertex hexagram / 10-vertex triangle T_4 (side 3: 1+2+3+4 = 10 vertices)!).
    # LOOK AT T_4 (side length 3 equilateral triangle = 10 vertices, or side length 4 = 15 vertices!):
    #   - T_4 (10 vertices): 3 corners + 3 sides of 2 interior vertices + 1 center = 10!
    #     Its 3 corners all have the SAME color!
    #   - If we attach 3 single-rhombus bridges (3*2/2 = 3 vertices/hub -> 13 vertices/hub!) on a honeycomb,
    #     that's bipartite -> 3-colorable unless each bridge forces DIFF on an odd cycle of hubs!
    #   - What if we put T_4 (10 vertices) on a **TRIANGULAR LATTICE** (6-regular? No, 3-regular?
    #     A **3-regular planar graph with ODD cycles** is the **truncated triangular / 3.12.12** or **Kagome-dual**
    #     or **4.8.8**? No, 3.12.12 has TRIANGLES of hubs!!)!
    #   - CHECK 3.12.12 LATTICE OF Y-HUBS!!
    #     Every hub has degree 3 (120 deg!), forming TRIANGLES of hubs (3-cycles!) connected by bridges!
    #     Wait: if each hub forces all 3 of its outer tips to have the SAME color `c(hub)`, and hubs form
    #     TRIANGLES with DIFF bridges (single unit edge = 0 extra vertices!), then a 3-cycle of hubs is STILL 3-colorable!
    #     To get chi = 4 on a planar hub-graph, the hub-graph itself must have chi = 4 (e.g. a 2D tiling of
    #     4-chromatic motifs — like W5 or Moser-spindle-of-hubs — OR each hub-to-hub link must be a 2-port inverter
    #     like B16!!).

    # Test concrete 3-way 2-port-per-side Y-hubs (generalizing B16 from degree-2 chain to degree-3 honeycomb!):
    # Hub core = triangle-centered C3-symmetric A2 patch where each of the 3 sides has a spine of length L (L=2, 3, 4)!
    # Specifically, on a honeycomb (bipartite: A-hubs and B-hubs), A-hub sends 3 pairs of arms (1+1 or 1+2 rhombi)
    # to 3 neighboring B-hubs!
    # Wait: if A-hub is a rigid A2 patch (unique 3-coloring!), let's check what happens to the 3 port pairs!
    # Take a rigid A2 triangle T_k of side k (k = 4 -> 15 vertices; k = 3 -> 10 vertices; truncated T_5 -> 18 vertices):
    # Every vertex of A-hub has a fixed A2 color.
    # For a B-hub (another rigid A2 patch) receiving 3 pairs of (q, p) ports from 3 neighbor A-hubs:
    # Let's build the exact 2x2 honeycomb torus (8 hubs = 4 A + 4 B) for small C3-symmetric A2 cores
    # (1-rhombus arms per port, i.e., 3*(2+2) = 12 new arm vertices per A-hub!) and check exact alpha/n via CP-SAT!

    def triangle_patch(side: int) -> list[Tuple[int, int]]:
        return [(a, b) for a in range(side + 1) for b in range(side + 1 - a)]

    def hexagon_patch(r: int) -> list[Tuple[int, int]]:
        # Centered at (0,0), radius r: |a|<=r, |b|<=r, |a+b|<=r
        return [(a, b) for a in range(-r, r + 1) for b in range(-r, r + 1) if abs(a + b) <= r]

    # Build a 2x2 periodic honeycomb (4 A-hubs, 4 B-hubs) where each A-B edge carries a 2-port (q, p) bridge
    # of (arm_a, arm_b) rhombi! (With arm_k=1 -> 2 new vertices per rhombus connecting anchor in A to port in B!)
    # Check: on A-hub of size n_A and B-hub of size n_B, with 3 bridges per A-B pair (total 12 bridges in 2x2 torus),
    # each bridge has (r1 + r2) rhombi => 2*(r1 + r2) new vertices per bridge (for 1+1 = 4, for 1+2 = 7? No:
    # 1 rhombus between anchor_A and port_B adds 2 internal vertices; 2 rhombi adds 5 internal vertices!).
    # So total vertices per (A-hub + B-hub + 3 bridges) = n_A + n_B + 3 * (2*r1 + 2*r2 + 3*(r1-1)...) = n_A + n_B + 3*(3*r1 - 1 + 3*r2 - 1).
    # Wait: if A-hub = B-hub = 7-vertex hexagon W6 (n_A = n_B = 7) and each of the 3 sides carries TWO 1-rhombus bridges
    # (2+2 = 4 vertices per bridge): per A-B pair = 7 + 7 + 3*4 = 26 vertices!!
    # Let's test W6 (7v), T_3 (10v), T_4 (15v), trunc-T_4 (12v), and hex-2 (19v) with (1,1) and (1,2) bridges!

    hub_specs = [
        ("W6_7v", hexagon_patch(1), [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]),
        ("T3_10v", triangle_patch(3), [(0, 0), (3, 0), (3, 0), (0, 3), (0, 3), (0, 0)]),
        (
            "TruncT4_12v",
            [p for p in triangle_patch(4) if p not in {(0, 0), (4, 0), (0, 4)}],
            [(1, 0), (3, 0), (3, 1), (1, 3), (0, 3), (0, 1)],
        ),
        (
            "TruncT5_18v",
            [p for p in triangle_patch(5) if p not in {(0, 0), (5, 0), (0, 5)}],
            [(1, 0), (4, 0), (4, 1), (1, 4), (0, 4), (0, 1)],
        ),
        (
            "HexRim_12v",
            [p for p in hexagon_patch(2) if p != (0, 0) and eis_dist2(p, (0, 0)) <= 4 and p not in {(2, -1), (-1, 2), (-1, -1), (1, -2), (-2, 1), (1, 1)}],
            [(2, 0), (0, 2), (-2, 2), (-2, 0), (0, -2), (2, -2)],
        ),
    ]

    # Wait: filter out invalid hub_specs where port_coords not in patch
    for hname, hpts, port_coords in hub_specs:
        pset = set(hpts)
        if not all(pc in pset for pc in port_coords):
            continue
        pidx_map = {p: i for i, p in enumerate(hpts)}
        hub_edges = [
            (i, j) for i in range(len(hpts)) for j in range(i + 1, len(hpts)) if eis_dist2(hpts[i], hpts[j]) == 1
        ]
        # 3 sides of hub: side s in {0, 1, 2} has port pair (port_coords[2s], port_coords[2s+1])
        side_ports = [(pidx_map[port_coords[2 * s]], pidx_map[port_coords[2 * s + 1]]) for s in range(3)]

        for bridge_rh in ((1, 1), (1, 2), (0, 1)):
            # Build 2x2 honeycomb torus: 4 A-hubs (x,y in {0,1}^2), 4 B-hubs (x,y in {0,1}^2)
            # A(x,y) connects side 0 -> B(x,y), side 1 -> B((x+1)%2, y), side 2 -> B(x, (y+1)%2)
            for swap_b in (False, True):
                nodes = 8 * len(hpts)
                edges: Set[Tuple[int, int]] = set()
                for h_i in range(8):
                    off = h_i * len(hpts)
                    for u, v in hub_edges:
                        edges.add((off + u, off + v))

                def hub_off(is_b: int, x: int, y: int) -> int:
                    return (is_b * 4 + (x % 2) * 2 + (y % 2)) * len(hpts)

                def add_bridge(u: int, v: int, n_rh: int):
                    nonlocal nodes
                    if n_rh == 0:
                        edges.add((min(u, v), max(u, v)))
                        return
                    prev = u
                    for k in range(n_rh):
                        x1, x2 = nodes, nodes + 1
                        nodes += 2
                        tip = v if k == n_rh - 1 else nodes
                        if k < n_rh - 1:
                            nodes += 1
                        for a, b in ((prev, x1), (prev, x2), (x1, x2), (x1, tip), (x2, tip)):
                            edges.add((min(a, b), max(a, b)))
                        prev = tip

                for x in range(2):
                    for y in range(2):
                        oa = hub_off(0, x, y)
                        targets = [
                            (0, hub_off(1, x, y)),
                            (1, hub_off(1, x + 1, y)),
                            (2, hub_off(1, x, y + 1)),
                        ]
                        for s, ob in targets:
                            ua, va = oa + side_ports[s][0], oa + side_ports[s][1]
                            ub, vb = ob + side_ports[s][0], ob + side_ports[s][1]
                            if swap_b:
                                ub, vb = vb, ub
                            add_bridge(ua, ub, bridge_rh[0])
                            add_bridge(va, vb, bridge_rh[1])

                al, _, _ = solve_mis(nodes, edges, time_limit=20.0)
                ratio = Fraction(al, nodes)
                yhub_results.append(
                    {
                        "hub": hname,
                        "hub_n": len(hpts),
                        "bridge_rh": bridge_rh,
                        "swap_b": swap_b,
                        "n_torus": nodes,
                        "alpha": al,
                        "ratio": str(ratio),
                        "ratio_float": float(ratio),
                        "beats_5_16": ratio < Fraction(5, 16),
                    }
                )

    return {"yhub_tests": yhub_results}


def main() -> None:
    print("Running Probe 3A-ext (direct-edge (0,k) arms + n_p=10 (1,1))...", flush=True)
    res_ext = probe_3a_extended_mixed_arms()
    print(
        f"  3A-ext done: tested={res_ext['tested']}, winners={res_ext['comb_winners_count']}, geom_hits={res_ext['geom_hits_count']}",
        flush=True,
    )

    print("Running Probe 3B (2D staggered brick-walls)...", flush=True)
    res_bw = probe_3b_2d_brickwall_and_shared_core()
    bw_hits = [e for e in res_bw["brickwall_families"] if e["beats_5_16"]]
    print(
        f"  3B done: families={len(res_bw['brickwall_families'])}, comb_sub_5_16={len(bw_hits)}, "
        f"geom_realized={sum(1 for e in bw_hits if e.get('geom', {}).get('realized'))}",
        flush=True,
    )

    print("Running Probe 3C (3-port hexagonal Y-hubs)...", flush=True)
    res_yh = probe_3c_hexagonal_yhubs()
    yh_hits = [e for e in res_yh["yhub_tests"] if e["beats_5_16"]]
    print(f"  3C done: tested={len(res_yh['yhub_tests'])}, comb_sub_5_16={len(yh_hits)}", flush=True)

    out = {"probe_3a_ext": res_ext, "probe_3b_brickwall": res_bw, "probe_3c_yhubs": res_yh}
    with open("/tmp/probe_3bc_out.json", "w") as f:
        json.dump(out, f, indent=2)
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
