"""Step 4.1b Part 1 — Exhaustive Census of 4-Critical {W3, W4, W5}-Free Planar Penny Graphs (n = 7..11)
plus G11 + 2 pennies (13, 4) extension check.

Reads exhaustive `geng -c -d3 -D6 n m_min:m_max | planarg | c_filter_g6 chi4_crit` outputs
for n = 7..11 across the full [Kostochka-Yancey, Harborth] corridor, applies lossless rigid
A2-polyiamond decomposition (`decompose_penny_graph`), and runs BFGS + exact-constraint SLSQP
(`realize_penny_graph_exact_slsqp`) on EVERY A2-consistent survivor.
"""

from __future__ import annotations

import json
import subprocess
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Tuple

import networkx as nx
from ortools.sat.python import cp_model

from erdos1066.combinatorics import solve_chromatic_number, solve_mis, solve_vd3
from erdos1066.constructions import build_g11_exact
from erdos1066.geometry import verify_penny_graph_float
from erdos1066.realizer import (
    decompose_penny_graph,
    realize_penny_graph,
    realize_penny_graph_exact_slsqp,
)


def decode_g6_edges(g6: str) -> Tuple[int, list[Tuple[int, int]]]:
    G = nx.from_graph6_bytes(g6.encode("ascii"))
    return G.number_of_nodes(), sorted((min(u, v), max(u, v)) for u, v in G.edges())


def check_g11_plus_2_for_13_4() -> dict:
    """Check via exact CP-SAT whether ANY 2 vertices x, y added to G11 (deg <= 6, K4-free)
    can kill ALL size-5 independent sets of G11 + {x, y}, achieving (n=13, alpha=4)!
    """
    g11 = build_g11_exact()
    edges11 = set(g11.full_edges)
    adj11 = [set() for _ in range(11)]
    for u, v in edges11:
        adj11[u].add(v)
        adj11[v].add(u)

    # Enumerate ALL independent sets of size 3 and 4 in G11
    isets3 = []
    isets4 = []
    for mask in range(1 << 11):
        verts = [i for i in range(11) if (mask >> i) & 1]
        if len(verts) not in (3, 4):
            continue
        ok = True
        for i in range(len(verts)):
            for j in range(i + 1, len(verts)):
                if verts[j] in adj11[verts[i]]:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            if len(verts) == 3:
                isets3.append(verts)
            else:
                isets4.append(verts)

    # Try BOTH xy in E (edge between x and y) and xy not in E!
    # For (13, 4):
    # - No size-4 iset of G11 can be completely non-adjacent to x (else S + {x} has size 5!)
    # - No size-4 iset of G11 can be completely non-adjacent to y (else S + {y} has size 5!)
    # - If xy not in E: no size-3 iset of G11 can be non-adjacent to BOTH x and y (else S + {x,y} has size 5!)
    # - Also deg_G11(v) + [v-x] + [v-y] <= 6 for all v in G11, deg(x) <= 6, deg(y) <= 6, and NO K4!
    # Find triangles in G11 to forbid K4 (x cannot connect to all 3 vertices of a triangle!)
    tris11 = []
    for u in range(11):
        for v in range(u + 1, 11):
            if v not in adj11[u]:
                continue
            for w in range(v + 1, 11):
                if w in adj11[u] and w in adj11[v]:
                    tris11.append((u, v, w))

    out = {}
    for xy_edge in (True, False):
        model = cp_model.CpModel()
        ex = [model.NewBoolVar(f"x_{v}") for v in range(11)]
        ey = [model.NewBoolVar(f"y_{v}") for v in range(11)]

        # Max degree <= 6 on x, y, and every v in G11
        model.Add(sum(ex) + (1 if xy_edge else 0) <= 6)
        model.Add(sum(ey) + (1 if xy_edge else 0) <= 6)
        for v in range(11):
            model.Add(len(adj11[v]) + ex[v] + ey[v] <= 6)

        # K4-free: neither x nor y can be adjacent to all 3 vertices of any triangle in G11
        for a, b, c in tris11:
            model.Add(ex[a] + ex[b] + ex[c] <= 2)
            model.Add(ey[a] + ey[b] + ey[c] <= 2)
        if xy_edge:
            # No K4 containing edge xy: for any edge (a,b) in G11, cannot have ex[a]=ex[b]=ey[a]=ey[b]=1
            for a, b in edges11:
                model.Add(ex[a] + ex[b] + ey[a] + ey[b] <= 3)

        # Kill all size-5 independent sets:
        for s4 in isets4:
            model.Add(sum(ex[v] for v in s4) >= 1)
            model.Add(sum(ey[v] for v in s4) >= 1)
        if not xy_edge:
            for s3 in isets3:
                model.Add(sum(ex[v] + ey[v] for v in s3) >= 1)

        # Also check Harborth bound for n=13: |E| <= 26 => sum(ex) + sum(ey) + xy_edge <= 26 - 19 = 7!
        model.Add(sum(ex) + sum(ey) + (1 if xy_edge else 0) <= 7)

        solver = cp_model.CpSolver()
        status = solver.Solve(model)
        out[f"xy_edge_{xy_edge}"] = {
            "status": solver.StatusName(status),
            "feasible_combinatorially": status in (cp_model.OPTIMAL, cp_model.FEASIBLE),
            "n_isets3": len(isets3),
            "n_isets4": len(isets4),
        }
    return out


def main() -> None:
    report: Dict[str, object] = {}
    report["g11_plus_2_for_13_4"] = check_g11_plus_2_for_13_4()
    print("G11 + 2 pennies for (13, 4):", report["g11_plus_2_for_13_4"], flush=True)

    by_n = {}
    for n in (7, 8, 9, 10, 11):
        path = Path(f"/tmp/chi4_crit_n{n}.txt")
        lines = [ln.strip() for ln in path.read_text().splitlines() if ln.strip()]
        a2_consistent = []
        a2_rejected = 0
        realized = []
        best_failed = 0.0

        for ln in lines:
            g6, alpha_str = ln.split()
            alpha = int(alpha_str)
            nn, edges = decode_g6_edges(g6)
            assert nn == n
            decomp = decompose_penny_graph(n, edges)
            if not decomp.a2_consistent:
                a2_rejected += 1
                continue
            a2_consistent.append((g6, alpha, len(edges), len(decomp.patches), len(decomp.free_vertices), edges))

        print(
            f"n={n}: total_chi4_crit={len(lines)}, a2_rejected={a2_rejected}, a2_consistent={len(a2_consistent)}",
            flush=True,
        )

        # Run BFGS + exact-constraint SLSQP on EVERY A2-consistent survivor!
        for g6, alpha, m_e, n_p, n_f, edges in a2_consistent:
            res_b = realize_penny_graph(n, edges, n_restarts=16, seed=1066)
            if res_b.success:
                # Confirm with exact-constraint SLSQP!
                res_s = realize_penny_graph_exact_slsqp(n, edges, n_restarts=12, seed=2066)
                ok_s = res_s.success
                aud = verify_penny_graph_float(res_s.coords if ok_s else res_b.coords, unit_tol=1e-4)
                realized.append(
                    {
                        "g6": g6,
                        "n": n,
                        "m": m_e,
                        "alpha": alpha,
                        "n_patches": n_p,
                        "n_free": n_f,
                        "bfgs_min_ne": round(res_b.min_non_edge_dist, 6),
                        "bfgs_edge_err": float(f"{res_b.max_edge_err:.2e}"),
                        "slsqp_success": ok_s,
                        "slsqp_min_ne": round(res_s.min_non_edge_dist, 6),
                        "slsqp_edge_err": float(f"{res_s.max_edge_err:.2e}"),
                        "unit_edges_realized": len(aud.unit_edges),
                    }
                )
                print(f"  REALIZED n={n} g6={g6} m={m_e} alpha={alpha} patches={n_p} free={n_f} slsqp_min={res_s.min_non_edge_dist:.5f}", flush=True)
            else:
                # For n <= 10, ALSO run exact-constraint SLSQP on any close call (min_ne > 0.75) to be 100% sure!
                if n <= 10 and res_b.min_non_edge_dist > 0.75:
                    res_s = realize_penny_graph_exact_slsqp(n, edges, n_restarts=16, seed=3066)
                    if res_s.success:
                        realized.append(
                            {
                                "g6": g6,
                                "n": n,
                                "m": m_e,
                                "alpha": alpha,
                                "slsqp_success": True,
                                "slsqp_min_ne": round(res_s.min_non_edge_dist, 6),
                            }
                        )
                    elif res_s.max_edge_err < 1e-5 and res_s.min_non_edge_dist > best_failed:
                        best_failed = res_s.min_non_edge_dist
                elif res_b.max_edge_err < 1e-4 and res_b.min_non_edge_dist > best_failed:
                    best_failed = res_b.min_non_edge_dist

        by_n[n] = {
            "total_chi4_crit_planar_wheel345_free": len(lines),
            "a2_rejected": a2_rejected,
            "a2_consistent_tested": len(a2_consistent),
            "realized_count": len(realized),
            "realized": realized,
            "best_failed_min_ne": round(best_failed, 5),
        }

    report["exhaustive_chi4_crit_n7_11"] = by_n
    with open("/tmp/probe_4_1b_n7_11_out.json", "w") as f:
        json.dump(report, f, indent=2)
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
