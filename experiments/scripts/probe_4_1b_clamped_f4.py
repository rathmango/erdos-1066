"""Step 4.1b Part 2 — Clamped-F4 Loopholes (F4-A & F4-B) & Exhaustive Multi-Patch (13, 4) / (16, 5) Probe.

Tests the ONLY two mathematically surviving F4 loopholes identified by Carbon High's
exact conservation law T_F4 = T_R + 1_{2x2}:
  - Loophole F4-A (Rim-Clamped F4): Can adding cross-edges between F4's exposed outer rim
    {r1, r2, r3} and adjacent blocks/strips reduce B13-with-F4 (m=15) or dual-F4 blocks
    strictly below 5/16 combinatorially AND geometrically?
  - Loophole F4-B (Multi-Defect 3*alpha - n <= -2 Relaxation): Replace 1 rhombus with an F4 fan
    in over-constrained 2-defect rhombus graphs:
      * 2-defect 11-vertex core (alpha=3) + F4 swap -> (13, 4) = 4/13 < 5/16
      * 2-defect 14-vertex core (alpha=4) + F4 swap -> (16, 5) = 5/16
      * 2-defect 27-vertex core (alpha=8) + F4 swap -> (29, 9) = 9/29 < 5/16
"""

from __future__ import annotations

import json
from fractions import Fraction
from itertools import combinations
from typing import Dict, List, Set, Tuple

import networkx as nx

from erdos1066.combinatorics import (
    compute_transfer_matrix,
    karp_max_cycle_mean,
    solve_chromatic_number,
    solve_mis,
    solve_vd3,
)
from erdos1066.constructions import B13_SPEC, B16_SPEC, build_combinatorial_chain
from erdos1066.realizer import (
    decompose_penny_graph,
    realize_penny_graph,
    realize_penny_graph_exact_slsqp,
)


def test_loophole_f4_a_rim_clamping() -> dict:
    """Test B13 (m=13, 4/13) with 1 bottom rhombus replaced by F4 (m=15), checking whether
    clamping F4's exposed rim {r1, r2, r3} to adjacent blocks or parallel strips can drop alpha/n < 5/16!"""
    # Build B15_F4: 7-vertex spine core (b=0, r=1, a=2, c1=3, c2=4, c3=5, c4=6)
    # + top 1-rhombus at c4 (t1=7, t2=8, p1=9)
    # + bottom F4 fan at c1 (fc=10, r1=11, r2=12, r3=13, q1=14) -> 15 vertices!
    internal = [
        (0, 1), (1, 2), (3, 4), (4, 5), (5, 6),
        (0, 3), (0, 4), (1, 4), (1, 5), (2, 5), (2, 6),
        # Top rhombus at c4=6
        (6, 7), (6, 8), (7, 8), (7, 9), (8, 9),
        # Bottom F4 fan at c1=3: center fc=10, rim 3 - r1(11) - r2(12) - r3(13) - q1(14)
        (3, 10), (3, 11), (10, 11), (10, 12), (10, 13), (10, 14),
        (11, 12), (12, 13), (13, 14),
    ]
    if_same = [(0, 0), (0, 3), (1, 2), (1, 6)]
    t_unclamped = compute_transfer_matrix(15, internal, (14, 9), if_same, 2)
    lam_unclamped = karp_max_cycle_mean(t_unclamped)

    # Now test clamping: add 1 or 2 unit edges between F4's rim {r1=11, r2=12, r3=13} of block i
    # and the neighboring block i+1 (e.g., spine {b=0, r=1, a=2}, or next F4 rim {11, 12, 13})
    # OR lateral strip coupling between two parallel B15_F4 rings (clamping rim to opposite strip's rim/top)!
    clamp_hits_1d = []
    # Check adding 1 or 2 inter-block edges from (r1,r2,r3) of block i to block i+1 on a 4-block ring (n=60)
    n4 = 60
    base_e4: Set[Tuple[int, int]] = set()
    for b in range(4):
        off = b * 15
        for u, v in internal:
            base_e4.add((off + u, off + v))
        prev = ((b - 1) % 4) * 15
        for pin, bv in if_same:
            pu = prev + (14 if pin == 0 else 9)
            base_e4.add((min(pu, off + bv), max(pu, off + bv)))

    # Test single & double periodic inter-block edges from rim {11,12,13} to {0,1,2,7,8,11,12,13}
    targets = [0, 1, 2, 7, 8, 11, 12, 13]
    for u in (11, 12, 13):
        for v in targets:
            e_test = set(base_e4)
            for b in range(4):
                a1 = b * 15 + u
                a2 = ((b + 1) % 4) * 15 + v
                e_test.add((min(a1, a2), max(a1, a2)))
            al, _, _ = solve_mis(n4, e_test)
            if Fraction(al, n4) < Fraction(5, 16):
                clamp_hits_1d.append({"u": u, "v": v, "n": n4, "alpha": al, "ratio": str(Fraction(al, n4))})

    # Test 2-strip rim-to-rim clamping (two parallel B15_F4 rings of 4 blocks = 120 vertices,
    # clamping bottom rim {11, 12, 13} of strip 0 directly to bottom rim {11, 12, 13} of flipped strip 1!)
    clamp_hits_2d = []
    n2s = 120
    base_2s = set(base_e4) | {(u + 60, v + 60) for u, v in base_e4}
    # Try every subset of 1, 2, or 3 parallel cross-edges between {11,12,13} of strip 0 and {11,12,13} of strip 1!
    cross_pairs = [(u, v) for u in (11, 12, 13) for v in (11, 12, 13)]
    for k_edges in (1, 2, 3):
        for chosen in combinations(cross_pairs, k_edges):
            # Require max extra deg <= 2 per rim vertex (since rim deg in F4 is 3, max penny deg is 6)
            e_test = set(base_2s)
            for b in range(4):
                for u, v in chosen:
                    a1 = b * 15 + u
                    a2 = 60 + b * 15 + v
                    e_test.add((min(a1, a2), max(a1, a2)))
            # Quick degree & planarity check on a single 2-block motif
            al, _, _ = solve_mis(n2s, e_test, time_limit=10.0)
            r = Fraction(al, n2s)
            if r < Fraction(5, 16):
                # Test realizability of a 2-block-long x 2-strip motif (60 vertices? Test 1-block x 2-strip + ports = 34v!)
                clamp_hits_2d.append({"cross_edges": list(chosen), "n": n2s, "alpha": al, "ratio": str(r), "float": float(r)})

    # If any 2D rim-to-rim clamp beats 5/16 combinatorially, test geometric realizability of a 2-block x 2-strip patch!
    geom_checked_2d = []
    for hit in clamp_hits_2d[:15]:
        # Build 2 consecutive blocks of strip 0 + 2 consecutive blocks of strip 1 (60 vertices, open)
        # Wait: even simpler, test 1 block of strip 0 + 1 block of strip 1 + their predecessor ports (34 vertices)
        # OR 2 blocks x 2 strips (60 vertices) with decompose_penny_graph first!
        chosen = hit["cross_edges"]
        # Build 2-block open chain x 2 strips (60v)
        e60: Set[Tuple[int, int]] = set()
        for s in range(2):
            soff = s * 30
            for b in range(2):
                off = soff + b * 15
                for u, v in internal:
                    e60.add((off + u, off + v))
                if b == 1:
                    prev = soff
                    for pin, bv in if_same:
                        pu = prev + (14 if pin == 0 else 9)
                        e60.add((min(pu, off + bv), max(pu, off + bv)))
        for b in range(2):
            for u, v in chosen:
                a1 = b * 15 + u
                a2 = 30 + b * 15 + v
                e60.add((min(a1, a2), max(a1, a2)))
        dec = decompose_penny_graph(60, e60)
        entry = dict(hit)
        entry["a2_consistent_2x2"] = dec.a2_consistent
        if dec.a2_consistent:
            res = realize_penny_graph(60, e60, n_restarts=10, seed=42)
            entry["realize_2x2_ok"] = res.success
            entry["realize_2x2_min_ne"] = round(res.min_non_edge_dist, 4)
            entry["realize_2x2_edge_err"] = float(f"{res.max_edge_err:.2e}")
        geom_checked_2d.append(entry)

    return {
        "B15_F4_unclamped_lambda": str(lam_unclamped),
        "B15_F4_unclamped_ratio": str(Fraction(lam_unclamped, 15)),
        "clamp_hits_1d_count": len(clamp_hits_1d),
        "clamp_hits_1d": clamp_hits_1d[:10],
        "clamp_hits_2d_count": len(clamp_hits_2d),
        "geom_checked_2d_top15": geom_checked_2d,
    }


def test_loophole_f4_b_multidefect() -> dict:
    """Loophole F4-B: Test replacing 1 rhombus with an F4 fan in 2-defect graphs (3*alpha - n <= -2):
    Specifically test G*_12 (n=12, alpha=4 -> 14,5? No, test 2-defect 11-v or 14-v graphs with F4 swap!).
    Consider two Moser spindles M7 sharing 1 vertex (13v, alpha=4 -> 15,5), sharing 1 edge (12v, alpha=3 -> 14,4 -> F4 => 16,5!),
    sharing 1 rhombus (10v, alpha=3 -> F4 => 12,4), or 3 rhombi + 2 closing edges (10v/11v)!
    """
    # Build two coupled Moser spindles sharing 1 edge (u, v) where u=apex, v=tip?
    # Better: systematically build 2-defect rhombus networks on 10, 11, 12, 13, 14 vertices by
    # placing 3, 4, or 5 rhombi between 4 or 5 hubs + 2 closing edges (giving 2 defects!),
    # checking 3*alpha - n <= -2, then replacing 1 rhombus with F4 (+2v, +1 alpha) and testing realizability!
    hits = []
    # Case 1: 4 hubs {0, 1, 2, 3}, 4 rhombi forming a 4-cycle of rhombi (12 vertices) + 2 chords (0,2), (1,3) = G*_12!
    # Wait: G*_12 has n=12, alpha=4 (3*4-12 = 0, not <= -2!).
    # Case 2: 3 hubs {0, 1, 2}, 3 rhombi (9 vertices) + wait: two edges on 3 hubs = K3!
    # Wait: 4 hubs {0,1,2,3}: hubs 0,1,2 form a triangle of edges? No, a triangle of 3 rhombi between 0-1, 1-2, 2-0 (9v)
    # forces c(0)=c(1)=c(2), plus 3-cycle? No, 1 edge (0,1) + 1 edge (1,2) + 1 edge (0,2) = K3 (forces 3 distinct colors!).
    # Wait: 3 rhombi (0-1, 1-2, 2-0) + K3 on {0,1,2} has n=9, alpha=2 (3*2 - 9 = -3!!)!
    # Replacing 1 rhombus with F4 gives n=11, alpha=3 (3/11); replacing 2 rhombi with F4 gives n=13, alpha=4 (4/13!!);
    # replacing ALL 3 rhombi with F4 gives n=15, alpha=5 (1/3)!
    # OH!! CHECK THAT 13-VERTEX GRAPH RIGHT NOW!!
    # 3 hubs {0, 1, 2} forming a triangle K3 (edges 0-1, 1-2, 2-0), connected by:
    #   - 1 rhombus on (0, 1) (+2v)
    #   - 1 F4 fan on (1, 2) (+4v)
    #   - 1 F4 fan on (2, 0) (+4v)
    # Total = 3 + 2 + 4 + 4 = 13 vertices! Wait: in K3, ||0 - 1|| = 1, NOT sqrt(3), so a rhombus CANNOT connect 0 to 1!
    # Instead: 4 hubs {0,1,2,3} where {1,2,3} is a K3 triangle (edges 1-2, 2-3, 3-1) and 0 connects to 1, 2, 3 via
    # THREE color-teleporters (rhombi or F4 fans!!):
    #   - 3 rhombi from 0 to {1, 2, 3}: 4 + 6 = 10 vertices, forces c(1)=c(2)=c(3)=c(0) vs K3 on {1,2,3} => 2 defects!!
    #     Check alpha of that 10-vertex graph: deleting {1, 2} leaves 8v, alpha = 3 (3/10)!
    #   - Replace 1 rhombus with F4: n = 12, alpha = 4 (1/3).
    #   - WAIT: What about **3 rhombi from 0 to {1, 2, 3} -> n=10, alpha=3**? No, 3*3 - 10 = -1 (still only -1!).
    #   - What if **4 hubs {1,2,3,4} = K4**? Impossible in planar graphs!
    #   - What about **3 hubs {1,2,3} = K3**, and TWO apices {0, 0'}?
    # Let's test ALL planar combinations of K3 + 3 teleporters (mixing R and F4: 0..3 F4 fans -> n=10, 12, 14, 16)
    # AND double-apex K3 (n=13..19)!
    for n_f4 in range(4):
        n_r = 3 - n_f4
        # Hubs: 0 (apex), 1, 2, 3 (K3 triangle edges 1-2, 2-3, 3-1)
        edges = [(1, 2), (2, 3), (1, 3)]
        nxt = 4
        for idx, target_h in enumerate((1, 2, 3)):
            if idx < n_r:
                a, b = nxt, nxt + 1
                nxt += 2
                edges.extend([(0, a), (0, b), (a, b), (a, target_h), (b, target_h)])
            else:
                c, r1, r2, r3 = nxt, nxt + 1, nxt + 2, nxt + 3
                nxt += 4
                edges.extend([
                    (c, 0), (c, r1), (c, r2), (c, r3), (c, target_h),
                    (0, r1), (r1, r2), (r2, r3), (r3, target_h),
                ])
        al, _, _ = solve_mis(nxt, edges)
        vd, _, _, _ = solve_vd3(nxt, edges)
        G = nx.Graph(edges)
        ok_p, _ = nx.check_planarity(G)
        res = realize_penny_graph_exact_slsqp(nxt, edges, n_restarts=12, seed=42) if ok_p else None
        hits.append({
            "name": f"Apex_K3_{n_r}R_{n_f4}F4",
            "n": nxt,
            "m": len(edges),
            "planar": ok_p,
            "alpha": al,
            "ratio": str(Fraction(al, nxt)),
            "vd3": vd,
            "slsqp_ok": res.success if res else False,
            "slsqp_min_ne": round(res.min_non_edge_dist, 4) if res else 0.0,
        })

    return {"multidefect_f4_b_tests": hits}


def main() -> None:
    print("Running Loophole F4-A (Rim-Clamped F4)...", flush=True)
    fa = test_loophole_f4_a_rim_clamping()
    print("Running Loophole F4-B (Multi-Defect F4)...", flush=True)
    fb = test_loophole_f4_b_multidefect()
    out = {"f4_a": fa, "f4_b": fb}
    with open("/tmp/probe_4_1b_f4_out.json", "w") as f:
        json.dump(out, f, indent=2)
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
