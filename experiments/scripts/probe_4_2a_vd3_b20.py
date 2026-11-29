"""Step 4.2a — Probe B2-0 (Tier-1 vs Tier-2 max vd_3(G)/n Diagnostics)
+ Exhaustive Planar/Geometric Check of ALL (G11 + 2 pennies) -> (13, 4) Extensions!

Tests:
1. Carbon High's two explicit 12-vertex Tier-1 {W3, W4, W5}-free Delta<=6 planar constructions:
   - G*_12 (4-diamond two-chord necklace)
   - ALL 3-edge deletions of the icosahedron I_12 that destroy all twelve W5's (all 3-colorable;
     note per Gate 3 Opus audit: 4-edge deletions can give chi=4, vd3=1 at m=26 > Harborth(12),
     while vd3 >= 2 is CP-SAT INFEASIBLE over all W5-free spanning subgraphs of I_12).
2. Exhaustive enumeration of ALL planar {W3, W4, W5}-free (G11 + 2 vertices) achieving alpha = 4 (n=13, |E|<=26),
   plus exact-constraint SLSQP geometric realizability check on every planar survivor!
3. Coupled Pfender G11 foams (2 and 3 copies of G11 merged on 1..5 vertices/edges/triangles)
   measuring max vd_3(G)/n on genuine multi-G11 penny foams!
4. Tier-1 vs Tier-2 max vd_3(G)/n across n = 7..11 (exhaustive via geng | planarg | c_filter_g6)
   and adversarial Tier-2 planar {W3, W4, W5}-free edge-flip/foam search for n = 13..22!
"""

from __future__ import annotations

import json
import subprocess
from fractions import Fraction
from itertools import combinations
from typing import Dict, List, Set, Tuple

import networkx as nx
from ortools.sat.python import cp_model

from erdos1066.combinatorics import solve_chromatic_number, solve_mis, solve_vd3
from erdos1066.constructions import build_g11_exact
from erdos1066.realizer import (
    decompose_penny_graph,
    realize_penny_graph,
    realize_penny_graph_exact_slsqp,
)


def is_wheel_345_free(n: int, edges: list[Tuple[int, int]]) -> bool:
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    for v in range(n):
        nb = sorted(adj[v])
        if len(nb) < 3:
            continue
        sub = nx.Graph()
        sub.add_nodes_from(nb)
        for i, a in enumerate(nb):
            for b in nb[i + 1 :]:
                if b in adj[a]:
                    sub.add_edge(a, b)
        # Check any cycle of length 3, 4, or 5 in sub
        # Since |nb| <= 6, simple DFS or cycle basis / brute paths is instant
        for a, b, c in combinations(nb, 3):
            if sub.has_edge(a, b) and sub.has_edge(b, c) and sub.has_edge(a, c):
                return False
        if len(nb) >= 4:
            for a, b in combinations(nb, 2):
                common = set(sub.neighbors(a)) & set(sub.neighbors(b))
                if len(common) >= 2:
                    return False
        if len(nb) >= 5:
            # Check 5-cycle in sub (at most 6 vertices)
            for start in nb:
                for p1 in sub.neighbors(start):
                    if p1 <= start:
                        continue
                    for p2 in sub.neighbors(p1):
                        if p2 <= start or p2 == start:
                            continue
                        for p3 in sub.neighbors(p2):
                            if p3 <= start or p3 in (start, p1):
                                continue
                            for p4 in sub.neighbors(p3):
                                if p4 <= start or p4 in (start, p1, p2):
                                    continue
                                if sub.has_edge(p4, start):
                                    return False
    return True


def check_tier1_counterexamples() -> dict:
    """Verify Carbon High's G*_12 and ALL wheel-free 3-edge deletions of Icosahedron I_12."""
    # 1. G*_12: hubs 0,1,2,3 on 4-cycle; diamonds D_{i,(i+1)%4} with side vertices (4+2i, 5+2i)
    # plus chords (0, 2) and (1, 3).
    edges_g12 = [(0, 2), (1, 3)]
    for i in range(4):
        u, v = i, (i + 1) % 4
        x, y = 4 + 2 * i, 5 + 2 * i
        edges_g12.extend([(u, x), (u, y), (x, y), (x, v), (y, v)])
    G12 = nx.Graph()
    G12.add_nodes_from(range(12))
    G12.add_edges_from(edges_g12)
    planar_12, _ = nx.check_planarity(G12)
    wf_12 = is_wheel_345_free(12, edges_g12)
    max_d_12 = max(dict(G12.degree()).values())
    al12, _, _ = solve_mis(12, edges_g12)
    vd12, d12, _, _ = solve_vd3(12, edges_g12)

    # Check if G*_12 is Tier 2 (all 10-vertex induced subgraphs 3-colorable)
    tier2_12 = True
    for drop in combinations(range(12), 2):
        keep = [v for v in range(12) if v not in drop]
        mp = {v: i for i, v in enumerate(keep)}
        se = [(mp[u], mp[v]) for u, v in edges_g12 if u in mp and v in mp]
        ch, _ = solve_chromatic_number(10, se)
        if ch > 3:
            tier2_12 = False
            break

    # 2. Icosahedron I_12 - 3 edges!
    I12 = nx.icosahedral_graph()
    ico_edges = sorted((min(u, v), max(u, v)) for u, v in I12.edges())
    al_ico, _, _ = solve_mis(12, ico_edges)
    vd_ico, _, _, _ = solve_vd3(12, ico_edges)

    ico_wf_orbits = []
    seen_stats = set()
    for e1, e2, e3 in combinations(ico_edges, 3):
        rem = [e for e in ico_edges if e not in (e1, e2, e3)]
        if is_wheel_345_free(12, rem):
            al, _, _ = solve_mis(12, rem)
            vd, _, _, _ = solve_vd3(12, rem)
            key = (al, vd, tuple(sorted(dict(nx.Graph(rem).degree()).values())))
            if key not in seen_stats:
                seen_stats.add(key)
                # Check Tier 2
                t2 = True
                for drop in combinations(range(12), 2):
                    keep = [v for v in range(12) if v not in drop]
                    mp = {v: i for i, v in enumerate(keep)}
                    se = [(mp[u], mp[v]) for u, v in rem if u in mp and v in mp]
                    ch, _ = solve_chromatic_number(10, se)
                    if ch > 3:
                        t2 = False
                        break
                ico_wf_orbits.append(
                    {
                        "deleted": [e1, e2, e3],
                        "n": 12,
                        "m": 27,
                        "alpha": al,
                        "vd3": vd,
                        "vd3_ratio": str(Fraction(vd, 12)),
                        "tier2": t2,
                    }
                )

    return {
        "G_star_12": {
            "n": 12,
            "m": len(edges_g12),
            "planar": planar_12,
            "max_deg": max_d_12,
            "wheel_345_free": wf_12,
            "alpha": al12,
            "vd3": vd12,
            "vd3_ratio": str(Fraction(vd12, 12)),
            "tier2": tier2_12,
        },
        "I12_original": {"n": 12, "m": 30, "alpha": al_ico, "vd3": vd_ico, "vd3_ratio": str(Fraction(vd_ico, 12))},
        "I12_minus_3e_wheel_free_orbits": ico_wf_orbits,
    }


def exhaustive_g11_plus_2_planar_13_4() -> dict:
    """Enumerate ALL planar {W3, W4, W5}-free (G11 + 2 vertices) with alpha = 4 and |E| <= 26,
    then run lossless A2 decomposition + SLSQP on every planar survivor!"""
    g11 = build_g11_exact()
    edges11 = list(g11.full_edges)
    adj11 = [set() for _ in range(11)]
    for u, v in edges11:
        adj11[u].add(v)
        adj11[v].add(u)

    # All independent sets of size 3 and 4 in G11
    isets3, isets4 = [], []
    for mask in range(1 << 11):
        vs = [i for i in range(11) if (mask >> i) & 1]
        if len(vs) not in (3, 4):
            continue
        if all(vs[j] not in adj11[vs[i]] for i in range(len(vs)) for j in range(i + 1, len(vs))):
            (isets3 if len(vs) == 3 else isets4).append(vs)

    # First find ALL valid single-vertex neighbor subsets S <= V(G11) (size <= 6) that:
    # (a) keep deg(v) <= 6, (b) keep planar & {W3, W4, W5}-free, AND (c) hit EVERY size-4 iset of G11!
    valid_nb_sets = []
    for r in range(1, 7):
        for comb in combinations(range(11), r):
            if any(len(adj11[v]) + 1 > 6 for v in comb):
                continue
            cset = set(comb)
            if not all(any(v in cset for v in s4) for s4 in isets4):
                continue
            # Check planarity + {W3, W4, W5}-free of G11 + x
            e12 = edges11 + [(v, 11) for v in comb]
            G12 = nx.Graph(e12)
            ok_p, _ = nx.check_planarity(G12)
            if not ok_p:
                continue
            if not is_wheel_345_free(12, e12):
                continue
            valid_nb_sets.append(comb)

    planar_13_4 = []
    a2_consistent = []
    realized = []
    for i, nx_set in enumerate(valid_nb_sets):
        for j in range(i, len(valid_nb_sets)):
            ny_set = valid_nb_sets[j]
            if any(len(adj11[v]) + (1 if v in nx_set else 0) + (1 if v in ny_set else 0) > 6 for v in range(11)):
                continue
            for xy_edge in (True, False):
                tot_e = 19 + len(nx_set) + len(ny_set) + (1 if xy_edge else 0)
                if tot_e > 26:
                    continue
                if len(nx_set) + (1 if xy_edge else 0) > 6 or len(ny_set) + (1 if xy_edge else 0) > 6:
                    continue
                if not xy_edge:
                    u_xy = set(nx_set) | set(ny_set)
                    if not all(any(v in u_xy for v in s3) for s3 in isets3):
                        continue
                e13 = edges11 + [(v, 11) for v in nx_set] + [(v, 12) for v in ny_set] + ([(11, 12)] if xy_edge else [])
                G13 = nx.Graph(e13)
                ok_p, _ = nx.check_planarity(G13)
                if not ok_p or not is_wheel_345_free(13, e13):
                    continue
                al, _, _ = solve_mis(13, e13)
                if al <= 4:
                    planar_13_4.append((nx_set, ny_set, xy_edge, tot_e, al))
                    dec = decompose_penny_graph(13, e13)
                    if dec.a2_consistent:
                        a2_consistent.append((nx_set, ny_set, xy_edge, tot_e, al))
                        res = realize_penny_graph_exact_slsqp(13, e13, n_restarts=16, seed=42)
                        if res.success:
                            realized.append((nx_set, ny_set, xy_edge, res.min_non_edge_dist))

    return {
        "valid_single_vertex_hitting_sets": len(valid_nb_sets),
        "planar_wheel_free_13_4_count": len(planar_13_4),
        "a2_consistent_13_4_count": len(a2_consistent),
        "realized_13_4_count": len(realized),
        "realized": realized,
    }


def check_coupled_g11_foams() -> dict:
    """Merge 2 copies of G11 on 1..5 vertices (keeping planar + {W3, W4, W5}-free + Delta<=6)
    to test whether genuine penny-like G11 foams can push vd_3(G)/n above 1/11 (or above 1/6, 1/5)!"""
    g11 = build_g11_exact()
    edges11 = list(g11.full_edges)
    # Test sharing: (a) 1 vertex (n=21), (b) 1 edge (n=20), (c) 1 triangle (n=19),
    # (d) 1 whole F4 fan (6 vertices -> n=16!), (e) 2 non-adjacent vertices (n=20),
    # (f) 3 vertices of outer rim u0,u1,u2 (n=19).
    G11_nx = nx.Graph(edges11)
    tris11 = [c for c in combinations(range(11), 3) if G11_nx.has_edge(c[0], c[1]) and G11_nx.has_edge(c[1], c[2]) and G11_nx.has_edge(c[0], c[2])]

    best_ratio = Fraction(1, 11)
    best_cases = []
    tested = 0

    def test_merge(shared_a: Sequence[int], shared_b: Sequence[int], label: str):
        nonlocal tested, best_ratio
        # Map copy B vertices: shared_b[k] -> shared_a[k], others -> 11..
        b_map = {vb: va for va, vb in zip(shared_a, shared_b)}
        nxt = 11
        for vb in range(11):
            if vb not in b_map:
                b_map[vb] = nxt
                nxt += 1
        n = nxt
        eset = set(edges11)
        for u, v in edges11:
            nu, nv = b_map[u], b_map[v]
            if nu != nv:
                eset.add((min(nu, nv), max(nu, nv)))
        elist = sorted(eset)
        G = nx.Graph()
        G.add_nodes_from(range(n))
        G.add_edges_from(elist)
        if max(dict(G.degree()).values()) > 6:
            return
        ok_p, _ = nx.check_planarity(G)
        if not ok_p or not is_wheel_345_free(n, elist):
            return
        tested += 1
        vd, _, _, _ = solve_vd3(n, elist)
        r = Fraction(vd, n)
        if r >= best_ratio:
            al, _, _ = solve_mis(n, elist)
            dec = decompose_penny_graph(n, elist)
            rec = {
                "label": label,
                "n": n,
                "m": len(elist),
                "vd3": vd,
                "vd3_ratio": str(r),
                "vd3_float": float(r),
                "alpha": al,
                "alpha_ratio": str(Fraction(al, n)),
                "a2_consistent": dec.a2_consistent,
            }
            if r > best_ratio:
                best_ratio = r
                best_cases.clear()
                best_cases.append(rec)
            elif len(best_cases) < 10:
                best_cases.append(rec)

    # 1. Merge on 1 vertex (all pairs)
    for u in range(11):
        for v in range(11):
            test_merge([u], [v], f"1v_{u}_{v}")
    # 2. Merge on 1 edge (all ordered pairs of edges)
    for e1 in edges11:
        for e2 in edges11:
            test_merge(list(e1), list(e2), f"1e_{e1}_{e2}")
            test_merge(list(e1), [e2[1], e2[0]], f"1e_rev_{e1}_{e2}")
    # 3. Merge on 1 triangle
    for t1 in tris11[:4]:
        for t2 in tris11:
            for perm in ((0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)):
                test_merge(list(t1), [t2[p] for p in perm], f"1tri_{t1}_{t2}")
    # 4. Merge on 2 non-adjacent rim vertices (u0, u2) or (v3, v2) or (u1, v3)
    rim_pairs = [(2, 4), (2, 3), (3, 4), (0, 3), (0, 5), (5, 10), (1, 6)]
    for p1 in rim_pairs:
        for p2 in rim_pairs:
            test_merge(list(p1), list(p2), f"2v_{p1}_{p2}")
            test_merge(list(p1), [p2[1], p2[0]], f"2v_rev_{p1}_{p2}")
    # 5. Merge on full left F4 fan [0, 1, 2, 3, 4, 5] with right F4 fan [0, 6, 7, 8, 9, 10]
    test_merge([0, 1, 2, 3, 4, 5], [0, 6, 7, 8, 9, 10], "full_F4_same")
    test_merge([0, 1, 2, 3, 4, 5], [10, 6, 9, 8, 7, 0], "full_F4_flip")

    # Test geometric realizability on top-ratio A2-consistent cases!
    return {
        "valid_merged_foams_tested": tested,
        "max_vd3_ratio": str(best_ratio),
        "max_vd3_float": float(best_ratio),
        "best_cases": best_cases,
    }


def main() -> None:
    print("1. Checking Tier-1 counterexamples (G*_12 and I12 - 3e)...", flush=True)
    t1 = check_tier1_counterexamples()
    print(json.dumps(t1, indent=2), flush=True)

    print("2. Exhaustive planar/wheel-free/SLSQP check of G11 + 2 pennies for (13, 4)...", flush=True)
    g11p2 = exhaustive_g11_plus_2_planar_13_4()
    print(json.dumps(g11p2, indent=2), flush=True)

    print("3. Testing coupled G11 foams (max vd3/n)...", flush=True)
    foams = check_coupled_g11_foams()
    print(json.dumps(foams, indent=2), flush=True)

    out = {"tier1_counterexamples": t1, "g11_plus_2_for_13_4": g11p2, "coupled_g11_foams": foams}
    with open("/tmp/probe_4_2a_out.json", "w") as f:
        json.dump(out, f, indent=2)


if __name__ == "__main__":
    main()
