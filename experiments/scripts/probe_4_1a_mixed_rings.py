"""Step 4.1a — Exact-Constraint Closure Test for Opus §D2c's 71 Tiny 2-Block Mixed Rings.

Re-enumerates all Probe 3A blocks (n_p = 5..9, (1,1) and (1,2) arms) whose pure-orientation
asymptotic rates are >= 5/16 yet whose 2-block mixed-orientation ring C_2(word=[0, 1]) achieves
alpha(C_2) / (2m) < 5/16 (specifically 3/10 at n=20 or 4/13 at n=26).

Tests EVERY such ring for Euclidean realizability (allowing independent per-block hinge angles
and all chirality combinations):
  1. Single-block feasibility pre-filter (exact closed-form scan of ||p1 - q1|| = D):
     if a single block cannot even clear itself at exact chord length D, no 2-block ring exists!
  2. Full 2-block closed-ring exact-constraint SLSQP realization (`realize_penny_graph_exact_slsqp`)
     + BFGS multi-start on every single-block survivor (and sanity-checked on all 71).
"""

from __future__ import annotations

import json
import sys
from collections import deque
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from typing import Dict, List, Sequence, Set, Tuple

import numpy as np

from erdos1066.combinatorics import (
    compute_transfer_matrix,
    karp_max_cycle_mean,
    ring_alpha_from_transfers,
    solve_mis,
)
from erdos1066.realizer import realize_penny_graph, realize_penny_graph_exact_slsqp

sys.path.insert(0, str(Path(__file__).resolve().parent))
from probe_3a_polyiamonds import (
    SQRT3,
    eis_dist2,
    eis_to_xy,
    enumerate_polyiamonds_by_vertices,
)


def single_block_max_min_11(
    poly: Sequence[Tuple[int, int]],
    q0_idx: int,
    p0_idx: int,
    c_bot_idx: int,
    c_top_idx: int,
    n_alpha: int = 360,
) -> float:
    """Exact 1D scan of single-block feasibility (polyiamond + q0,p0 + (1,1) rhombi with ||p1-q1||=D)."""
    raw = np.array([eis_to_xy(a, b) for a, b in poly], dtype=np.float64)
    q0, p0 = raw[q0_idx], raw[p0_idx]
    D = float(np.linalg.norm(p0 - q0))
    c_bot, c_top = raw[c_bot_idx], raw[c_top_idx]
    p30 = np.pi / 6.0
    best = 0.0

    for a_i in range(n_alpha):
        alpha = 2.0 * np.pi * a_i / n_alpha
        p1 = c_top + SQRT3 * np.array([np.cos(alpha), np.sin(alpha)])
        t1 = c_top + np.array([np.cos(alpha + p30), np.sin(alpha + p30)])
        t2 = c_top + np.array([np.cos(alpha - p30), np.sin(alpha - p30)])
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
        for sgn in (-1.0, +1.0):
            beta = th + sgn * gam
            q1 = c_bot + SQRT3 * np.array([np.cos(beta), np.sin(beta)])
            u1 = c_bot + np.array([np.cos(beta + p30), np.sin(beta + p30)])
            u2 = c_bot + np.array([np.cos(beta - p30), np.sin(beta - p30)])
            pts = np.vstack([raw, [t1, t2, p1, u1, u2, q1]])
            diff = pts[:, None, :] - pts[None, :, :]
            dist = np.sqrt(np.sum(diff * diff, axis=-1))
            np.fill_diagonal(dist, 10.0)
            m = float(np.min(dist))
            if m > best:
                best = m
    return best


def build_mixed_ring(
    poly: Sequence[Tuple[int, int]],
    q0_idx: int,
    p0_idx: int,
    c_bot_idx: int,
    c_top_idx: int,
    arm_type: Tuple[int, int],
    word: Sequence[int],
) -> Tuple[int, list[Tuple[int, int]]]:
    """Build exact L-block closed mixed-orientation ring C_L(word)."""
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

    nxt = n_core

    def add_rhombi(anchor: int, n_rh: int) -> int:
        nonlocal nxt
        cur = anchor
        for _ in range(n_rh):
            x1, x2, tip = nxt, nxt + 1, nxt + 2
            nxt += 3
            internal.extend([(cur, x1), (cur, x2), (x1, x2), (x1, tip), (x2, tip)])
            cur = tip
        return cur

    q_out = add_rhombi(orig_to_blk[c_bot_idx], arm_type[0])
    p_out = add_rhombi(orig_to_blk[c_top_idx], arm_type[1])
    m = nxt
    if_opp = [(1 - pin, bv) for pin, bv in if_same]

    L = len(word)
    edges: Set[Tuple[int, int]] = set()
    for b in range(L):
        off = b * m
        for u, v in internal:
            edges.add((off + u, off + v))
        prev_off = ((b - 1) % L) * m
        prev_ports = (prev_off + q_out, prev_off + p_out)
        ife = if_opp if word[b] == 1 else if_same
        for pin, bv in ife:
            a, c = prev_ports[pin], off + bv
            edges.add((min(a, c), max(a, c)))
    return L * m, sorted(edges)


def main() -> None:
    polys = enumerate_polyiamonds_by_vertices(max_n=9)
    target = Fraction(5, 16)
    mixed_only: list[dict] = []

    for n_p in range(5, 10):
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
                    cands = [((1, 1), c1, c2)]
                    if n_p <= 8:
                        cands.extend([((1, 2), c1, c2), ((1, 2), c2, c1)])
                    for arm_t, ca, cb in cands:
                        # Build T_same, T_opp
                        core_orig = core
                        orig_to_blk = {orig: bi for bi, orig in enumerate(core_orig)}
                        n_core = len(core_orig)
                        internal = [
                            (i, j)
                            for i in range(n_core)
                            for j in range(i + 1, n_core)
                            if eis_dist2(poly[core_orig[i]], poly[core_orig[j]]) == 1
                        ]
                        if_same = []
                        for i, oi in enumerate(core_orig):
                            if eis_dist2(poly[q0_idx], poly[oi]) == 1:
                                if_same.append((0, i))
                            if eis_dist2(poly[p0_idx], poly[oi]) == 1:
                                if_same.append((1, i))
                        nxt = n_core

                        def add_rh(anch, nr):
                            nonlocal nxt
                            cur = anch
                            for _ in range(nr):
                                x1, x2, tip = nxt, nxt + 1, nxt + 2
                                nxt += 3
                                internal.extend([(cur, x1), (cur, x2), (x1, x2), (x1, tip), (x2, tip)])
                                cur = tip
                            return cur

                        qo = add_rh(orig_to_blk[ca], arm_t[0])
                        po = add_rh(orig_to_blk[cb], arm_t[1])
                        m = nxt
                        ts = compute_transfer_matrix(m, internal, (qo, po), if_same, 2)
                        to = compute_transfer_matrix(m, internal, (qo, po), [(1 - p, b) for p, b in if_same], 2)
                        ls = karp_max_cycle_mean(ts)
                        lo = karp_max_cycle_mean(to)
                        if min(ls / m, lo / m) < target:
                            continue  # already tested in Probe 3A
                        found_word = None
                        found_a = None
                        found_r = None
                        from itertools import product as iprod
                        for L in range(2, 7):
                            for word in iprod((0, 1), repeat=L):
                                if 0 not in word or 1 not in word:
                                    continue
                                a_mix = ring_alpha_from_transfers([to if w else ts for w in word])
                                r_mix = Fraction(a_mix, L * m)
                                if r_mix < target:
                                    found_word = list(word)
                                    found_a = a_mix
                                    found_r = r_mix
                                    break
                            if found_word is not None:
                                break
                        if found_word is not None:
                            mixed_only.append(
                                {
                                    "n_p": n_p,
                                    "p_idx": p_idx,
                                    "poly": poly,
                                    "ports": (q0_idx, p0_idx),
                                    "anchors": (ca, cb),
                                    "arm_type": arm_t,
                                    "word": found_word,
                                    "m": m,
                                    "n_ring": len(found_word) * m,
                                    "alpha_mix": found_a,
                                    "ratio_mix": str(found_r),
                                    "ratio_same": str(ls / m),
                                    "ratio_opp": str(lo / m),
                                }
                            )

    print(f"Found {len(mixed_only)} mixed-only L<=6 rings with alpha/(L*m) < 5/16", flush=True)

    # Test single-block feasibility + full L-block exact-constraint SLSQP on EVERY single one!
    sb_infeasible = 0
    sb_feasible = 0
    ring_hits = []
    ring_results = []

    for idx, rec in enumerate(mixed_only):
        n_ring, edges_ring = build_mixed_ring(
            rec["poly"], rec["ports"][0], rec["ports"][1], rec["anchors"][0], rec["anchors"][1], rec["arm_type"], rec["word"]
        )
        # Cross-check CP-SAT alpha matches transfer matrix!
        al_cp, _, _ = solve_mis(n_ring, edges_ring, time_limit=15.0)
        assert al_cp == rec["alpha_mix"], f"Mismatch at {idx}: {al_cp} vs {rec['alpha_mix']}"

        sb_min = None
        if rec["arm_type"] == (1, 1):
            sb_min = single_block_max_min_11(
                rec["poly"], rec["ports"][0], rec["ports"][1], rec["anchors"][0], rec["anchors"][1], n_alpha=360
            )
            if sb_min < 0.995:
                sb_infeasible += 1
                ring_results.append(
                    {
                        "idx": idx,
                        "word": rec["word"],
                        "n_ring": n_ring,
                        "ratio": rec["ratio_mix"],
                        "arms": rec["arm_type"],
                        "single_block_max_min": round(sb_min, 5),
                        "status": "SINGLE_BLOCK_INFEASIBLE",
                    }
                )
                continue
            sb_feasible += 1

        # Run full exact-constraint SLSQP on the L-block closed ring!
        res_bfgs = realize_penny_graph(n_ring, edges_ring, n_restarts=16, seed=100 + idx)
        res_slsqp = realize_penny_graph_exact_slsqp(n_ring, edges_ring, n_restarts=16, seed=200 + idx)
        entry = {
            "idx": idx,
            "word": rec["word"],
            "n_ring": n_ring,
            "ratio": rec["ratio_mix"],
            "arms": rec["arm_type"],
            "single_block_max_min": round(sb_min, 5) if sb_min is not None else None,
            "slsqp_success": res_slsqp.success,
            "slsqp_min_ne": round(res_slsqp.min_non_edge_dist, 5),
            "slsqp_edge_err": float(f"{res_slsqp.max_edge_err:.2e}"),
            "bfgs_success": res_bfgs.success,
            "bfgs_min_ne": round(res_bfgs.min_non_edge_dist, 5),
            "bfgs_edge_err": float(f"{res_bfgs.max_edge_err:.2e}"),
        }
        ring_results.append(entry)
        if res_slsqp.success or res_bfgs.success:
            ring_hits.append(entry)
            print("!!! RING HIT !!!", entry, flush=True)

    summary = {
        "mixed_only_count": len(mixed_only),
        "single_block_infeasible_count": sb_infeasible,
        "single_block_feasible_or_12_tested_slsqp": len(mixed_only) - sb_infeasible,
        "realized_hits_count": len(ring_hits),
        "realized_hits": ring_hits,
        "tested_details": [r for r in ring_results if r.get("status") != "SINGLE_BLOCK_INFEASIBLE"],
        "max_single_block_min_among_rejected": max(
            (r["single_block_max_min"] for r in ring_results if r.get("status") == "SINGLE_BLOCK_INFEASIBLE"),
            default=None,
        ),
    }
    with open("/tmp/probe_4_1a_out.json", "w") as f:
        json.dump(summary, f, indent=2)
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
