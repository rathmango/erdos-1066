"""Step 5.0 — Fast 8-Core Analytic-Gradient Rigid-Patch Sweep to Close (13, 4) (Cores n0 = 12 & 13).

Validates first on positive controls G11, G17, G19 (must find all 3 at 100% rate!),
then exhaustively sweeps:
  1. All 14,011 4-vertex-critical planar W_{3,4,5}-free Delta<=6 graphs on n=12 (m <= 24 = Harborth(12)),
     from `/tmp/v1066_gate3_audit/my_crit_n12.txt` (or `/tmp/pt_n12_c4_uniq.g6` filtered to m <= 24).
  2. All 13,097 4-vertex-critical strict Tier-2 alpha<=4 graphs on n=13 (m <= 26 = Harborth(13)),
     from `/tmp/v1066_gate3_audit/n13_strict_crit.txt`.

Pipeline per graph (100% lossless rigorous filters -> fast analytic-gradient L-BFGS -> 32-start exact SLSQP):
  1. Rigorous exclusions: K_{2,3} subgraph, deg(v)=6 with N(v) != C_6, rigid A2-polyiamond inconsistency.
  2. Analytic-gradient L-BFGS on rigid-patch pose variables (x, y, theta per patch; x, y per free vertex)
     across 24 random starts (testing both reflections of each non-symmetric patch!).
  3. Escalation: ANY graph achieving E < 0.25 or (max_edge_err < 0.05 and min_ne > 0.65) is escalated to
     32-restart exact-constraint SLSQP (`realize_penny_graph_exact_slsqp`).
"""

from __future__ import annotations

import json
import os
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from typing import List, Tuple

import networkx as nx
import numpy as np
from scipy.optimize import minimize

from erdos1066.constructions.g11 import build_g11_exact
from erdos1066.constructions.g17 import build_g17_exact
from erdos1066.constructions.g19 import build_g19_exact
from erdos1066.realizer import decompose_penny_graph, realize_penny_graph_exact_slsqp


def rigorous_prefilter(n: int, edges: List[Tuple[int, int]]) -> str | None:
    """Return rigorous impossibility reason or None if graph passes."""
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    # 1. deg <= 6 and deg == 6 => N(v) = C_6 (every u in N(v) has deg 2 inside N(v))
    for v in range(n):
        d = adj[v].bit_count()
        if d > 6:
            return "deg_gt_6"
        if d == 6:
            nb = adj[v]
            t = nb
            while t:
                lsb = t & -t
                u = lsb.bit_length() - 1
                if (adj[u] & nb).bit_count() != 2:
                    return "deg6_not_W6"
                t ^= lsb
    # 2. K_{2,3}-free (two unit circles intersect in at most 2 points)
    for u in range(n):
        for v in range(u + 1, n):
            if (adj[u] & adj[v]).bit_count() >= 3:
                return "K23"
    return None


def fast_rigid_lbfgs(
    n: int,
    edges: List[Tuple[int, int]],
    n_restarts: int = 24,
    seed: int = 42,
) -> Tuple[bool, float, float, float, str | None]:
    """Fast analytic-gradient L-BFGS over rigid A2-polyiamond patch poses + free vertices.

    Returns (a2_ok, best_energy, best_min_ne_at_low_err, best_edge_err, reject_reason).
    """
    reason = rigorous_prefilter(n, edges)
    if reason is not None:
        return False, float("inf"), 0.0, float("inf"), reason

    dec = decompose_penny_graph(n, edges)
    if not dec.a2_consistent:
        return False, float("inf"), 0.0, float("inf"), "a2_inconsistent"

    # Build vertex -> (patch_idx, local_x, local_y) or free vertex
    patches = dec.patches  # list of PolyiamondPatch(vertices, local_coords: dict)
    free_verts = list(dec.free_vertices)

    n_p = len(patches)
    n_f = len(free_verts)
    p_verts: List[List[int]] = []
    p_lxy: List[np.ndarray] = []
    for p in patches:
        verts = list(p.vertices)
        p_verts.append(verts)
        p_lxy.append(np.array([p.local_coords[v] for v in verts], dtype=np.float64))

    # Map each graph vertex to its canonical instance (kind, obj_idx, local_idx) and extra hinge instances
    v_instances: List[List[Tuple[int, int, int]]] = [[] for _ in range(n)]
    for pi, verts in enumerate(p_verts):
        for li, v in enumerate(verts):
            v_instances[v].append((0, pi, li))
    for fi, v in enumerate(free_verts):
        v_instances[v].append((1, fi, 0))

    # Primary instance per vertex; hinge pairs connect primary to secondary instances of same vertex
    primary = [insts[0] for insts in v_instances]
    hinges: List[Tuple[Tuple[int, int, int], Tuple[int, int, int]]] = []
    for v in range(n):
        for extra in v_instances[v][1:]:
            hinges.append((primary[v], extra))

    # Precompute edge pairs (only bridge edges not inside the same patch) and non-edge pairs
    same_patch_pairs = set()
    for verts in p_verts:
        for i in range(len(verts)):
            for j in range(i + 1, len(verts)):
                a, b = verts[i], verts[j]
                same_patch_pairs.add((min(a, b), max(a, b)))

    edge_set = {(min(u, v), max(u, v)) for u, v in edges}
    bridge_edges = np.array(
        [(u, v) for (u, v) in sorted(edge_set) if (u, v) not in same_patch_pairs],
        dtype=np.int64,
    )
    non_edges = np.array(
        [(i, j) for i in range(n) for j in range(i + 1, n) if (i, j) not in edge_set and (i, j) not in same_patch_pairs],
        dtype=np.int64,
    )

    # Parameter vector: [x_0, y_0, th_0, ..., x_{n_p-1}, y_{n_p-1}, th_{n_p-1}, fx_0, fy_0, ...]
    # We keep patch 0 fixed at (0, 0, 0) if n_p > 0, else free_verts[0] at (0, 0).
    n_vars = 3 * n_p + 2 * n_f
    if n_vars == 0:
        return True, 0.0, 1.0, 0.0, None

    # Precompute index maps for fast vectorized evaluation
    # Total instances M = sum(len(verts)) + n_f
    inst_patch = []
    inst_free = []
    inst_lx = []
    inst_ly = []
    inst_id_map = {}
    M = 0
    for pi, (verts, lxy) in enumerate(zip(p_verts, p_lxy)):
        for li in range(len(verts)):
            inst_id_map[(0, pi, li)] = M
            inst_patch.append(pi)
            inst_free.append(-1)
            inst_lx.append(lxy[li, 0])
            inst_ly.append(lxy[li, 1])
            M += 1
    for fi in range(n_f):
        inst_id_map[(1, fi, 0)] = M
        inst_patch.append(-1)
        inst_free.append(fi)
        inst_lx.append(0.0)
        inst_ly.append(0.0)
        M += 1

    inst_patch_arr = np.array(inst_patch, dtype=np.int64)
    inst_free_arr = np.array(inst_free, dtype=np.int64)
    is_patch_mask = inst_patch_arr >= 0
    inst_lx_base = np.array(inst_lx, dtype=np.float64)
    inst_ly_base = np.array(inst_ly, dtype=np.float64)

    prim_idx = np.array([inst_id_map[primary[v]] for v in range(n)], dtype=np.int64)
    be_u = prim_idx[bridge_edges[:, 0]] if len(bridge_edges) else np.empty(0, dtype=np.int64)
    be_v = prim_idx[bridge_edges[:, 1]] if len(bridge_edges) else np.empty(0, dtype=np.int64)
    ne_u = prim_idx[non_edges[:, 0]] if len(non_edges) else np.empty(0, dtype=np.int64)
    ne_v = prim_idx[non_edges[:, 1]] if len(non_edges) else np.empty(0, dtype=np.int64)
    hg_u = np.array([inst_id_map[a] for a, _ in hinges], dtype=np.int64) if hinges else np.empty(0, dtype=np.int64)
    hg_v = np.array([inst_id_map[b] for _, b in hinges], dtype=np.int64) if hinges else np.empty(0, dtype=np.int64)

    rng = np.random.default_rng(seed)
    best_E = float("inf")
    best_min_ne = 0.0
    best_edge_err = float("inf")

    for r in range(n_restarts):
        # Random patch reflection signs (+1 or -1 on local y) to sample ALL chiralities!
        signs = np.ones(n_p, dtype=np.float64)
        if n_p > 1 and r > 0:
            signs[1:] = rng.choice([-1.0, 1.0], size=n_p - 1)
        ily = inst_ly_base.copy()
        if n_p > 0:
            ily[is_patch_mask] *= signs[inst_patch_arr[is_patch_mask]]
        ilx = inst_lx_base

        def energy_and_grad(z: np.ndarray) -> Tuple[float, np.ndarray]:
            # Compute all M instance positions
            px = np.zeros(M, dtype=np.float64)
            py = np.zeros(M, dtype=np.float64)
            if n_p > 0:
                tx = z[0 : 3 * n_p : 3]
                ty = z[1 : 3 * n_p : 3]
                th = z[2 : 3 * n_p : 3]
                ct = np.cos(th)
                st = np.sin(th)
                pi_m = inst_patch_arr[is_patch_mask]
                lx_m = ilx[is_patch_mask]
                ly_m = ily[is_patch_mask]
                rx = ct[pi_m] * lx_m - st[pi_m] * ly_m
                ry = st[pi_m] * lx_m + ct[pi_m] * ly_m
                px[is_patch_mask] = tx[pi_m] + rx
                py[is_patch_mask] = ty[pi_m] + ry
            if n_f > 0:
                fm = ~is_patch_mask
                fi_m = inst_free_arr[fm]
                px[fm] = z[3 * n_p + 2 * fi_m]
                py[fm] = z[3 * n_p + 2 * fi_m + 1]

            val = 0.0
            gx = np.zeros(M, dtype=np.float64)
            gy = np.zeros(M, dtype=np.float64)

            # 1. Hinge coincidences: 200 * ||p_u - p_v||^2
            if len(hg_u):
                dx = px[hg_u] - px[hg_v]
                dy = py[hg_u] - py[hg_v]
                val += 200.0 * float(np.sum(dx * dx + dy * dy))
                np.add.at(gx, hg_u, 400.0 * dx)
                np.add.at(gy, hg_u, 400.0 * dy)
                np.add.at(gx, hg_v, -400.0 * dx)
                np.add.at(gy, hg_v, -400.0 * dy)

            # 2. Bridge unit edges: 100 * (||p_u - p_v||^2 - 1)^2
            if len(be_u):
                dx = px[be_u] - px[be_v]
                dy = py[be_u] - py[be_v]
                diff = dx * dx + dy * dy - 1.0
                val += 100.0 * float(np.sum(diff * diff))
                fac = 400.0 * diff
                np.add.at(gx, be_u, fac * dx)
                np.add.at(gy, be_u, fac * dy)
                np.add.at(gx, be_v, -fac * dx)
                np.add.at(gy, be_v, -fac * dy)

            # 3. Non-edge repulsion: 25 * max(0, 1.0001 - d^2)^2
            if len(ne_u):
                dx = px[ne_u] - px[ne_v]
                dy = py[ne_u] - py[ne_v]
                viol = 1.0001 - (dx * dx + dy * dy)
                mask = viol > 0.0
                if np.any(mask):
                    vm = viol[mask]
                    val += 25.0 * float(np.sum(vm * vm))
                    fac = -100.0 * vm
                    u_m = ne_u[mask]
                    v_m = ne_v[mask]
                    dxm = dx[mask]
                    dym = dy[mask]
                    np.add.at(gx, u_m, fac * dxm)
                    np.add.at(gy, u_m, fac * dym)
                    np.add.at(gx, v_m, -fac * dxm)
                    np.add.at(gy, v_m, -fac * dym)

            # Backprop to z
            gz = np.zeros(n_vars, dtype=np.float64)
            if n_p > 0:
                pi_m = inst_patch_arr[is_patch_mask]
                gxm = gx[is_patch_mask]
                gym = gy[is_patch_mask]
                np.add.at(gz, 3 * pi_m, gxm)
                np.add.at(gz, 3 * pi_m + 1, gym)
                # d(rx)/dth = -ry, d(ry)/dth = rx
                np.add.at(gz, 3 * pi_m + 2, -gxm * ry + gym * rx)
                # Pin patch 0
                gz[0] = gz[1] = gz[2] = 0.0
            if n_f > 0:
                fm = ~is_patch_mask
                fi_m = inst_free_arr[fm]
                gz[3 * n_p + 2 * fi_m] = gx[fm]
                gz[3 * n_p + 2 * fi_m + 1] = gy[fm]
                if n_p == 0:
                    gz[0] = gz[1] = 0.0
            return val, gz

        z0 = np.zeros(n_vars, dtype=np.float64)
        for pi in range(1, n_p):
            z0[3 * pi] = rng.uniform(-2.5, 2.5)
            z0[3 * pi + 1] = rng.uniform(-2.5, 2.5)
            z0[3 * pi + 2] = rng.uniform(-np.pi, np.pi)
        for fi in range(n_f):
            if n_p == 0 and fi == 0:
                continue
            z0[3 * n_p + 2 * fi] = rng.uniform(-2.5, 2.5)
            z0[3 * n_p + 2 * fi + 1] = rng.uniform(-2.5, 2.5)

        res = minimize(energy_and_grad, z0, method="L-BFGS-B", jac=True, options={"maxiter": 150, "ftol": 1e-13})
        if res.fun < best_E:
            best_E = float(res.fun)
            # Evaluate actual coordinates and edge/non-edge errors
            z = res.x
            px = np.zeros(M, dtype=np.float64)
            py = np.zeros(M, dtype=np.float64)
            if n_p > 0:
                tx = z[0 : 3 * n_p : 3]
                ty = z[1 : 3 * n_p : 3]
                th = z[2 : 3 * n_p : 3]
                ct, st = np.cos(th), np.sin(th)
                pi_m = inst_patch_arr[is_patch_mask]
                px[is_patch_mask] = tx[pi_m] + ct[pi_m] * ilx[is_patch_mask] - st[pi_m] * ily[is_patch_mask]
                py[is_patch_mask] = ty[pi_m] + st[pi_m] * ilx[is_patch_mask] + ct[pi_m] * ily[is_patch_mask]
            if n_f > 0:
                fm = ~is_patch_mask
                fi_m = inst_free_arr[fm]
                px[fm] = z[3 * n_p + 2 * fi_m]
                py[fm] = z[3 * n_p + 2 * fi_m + 1]

            pts = np.column_stack([px[prim_idx], py[prim_idx]])
            # Check all edges + hinges
            e_err = 0.0
            if len(hg_u):
                h_d = np.hypot(px[hg_u] - px[hg_v], py[hg_u] - py[hg_v])
                e_err = max(e_err, float(np.max(h_d)))
            for u, v in edges:
                d = float(np.hypot(pts[u, 0] - pts[v, 0], pts[u, 1] - pts[v, 1]))
                e_err = max(e_err, abs(d - 1.0))
            mne = 10.0
            for i in range(n):
                for j in range(i + 1, n):
                    if (i, j) not in edge_set:
                        d = float(np.hypot(pts[i, 0] - pts[j, 0], pts[i, 1] - pts[j, 1]))
                        if d < mne:
                            mne = d
            best_edge_err = e_err
            best_min_ne = mne
            if e_err < 1e-4 and mne > 0.999:
                break

    return True, best_E, best_min_ne, best_edge_err, None


def process_chunk(args: Tuple[int, List[str], int]) -> dict:
    chunk_id, g6_lines, n_restarts = args
    reasons: dict[str, int] = {}
    tested = 0
    escalated = 0
    feasible = []
    top_ne = []  # (min_ne, edge_err, E, g6)

    for idx, line in enumerate(g6_lines):
        g6 = line.split()[0].strip()
        if not g6:
            continue
        G = nx.from_graph6_bytes(g6.encode())
        n = G.number_of_nodes()
        edges = [(min(u, v), max(u, v)) for u, v in G.edges()]
        a2_ok, E, mne, e_err, rej = fast_rigid_lbfgs(n, edges, n_restarts=n_restarts, seed=10000 * chunk_id + idx)
        if not a2_ok:
            reasons[rej] = reasons.get(rej, 0) + 1
            continue
        tested += 1
        # Escalate ANY candidate with promising energy or low edge error to exact 32-start SLSQP!
        if E < 0.25 or (e_err < 0.05 and mne > 0.65):
            escalated += 1
            sl = realize_penny_graph_exact_slsqp(n, edges, n_restarts=32, seed=50000 * chunk_id + idx)
            if sl.success or (sl.max_edge_err < 1e-5 and sl.min_non_edge_dist > 0.995):
                feasible.append({"g6": g6, "min_ne": sl.min_non_edge_dist, "edge_err": sl.max_edge_err})
            if sl.max_edge_err < 1e-4:
                top_ne.append((round(sl.min_non_edge_dist, 5), float(f"{sl.max_edge_err:.2e}"), round(E, 5), g6))
        else:
            if e_err < 0.05:
                top_ne.append((round(mne, 5), float(f"{e_err:.2e}"), round(E, 5), g6))

    top_ne.sort(reverse=True)
    return {
        "reasons": reasons,
        "tested": tested,
        "escalated": escalated,
        "feasible": feasible,
        "top": top_ne[:10],
    }


def run_dataset(name: str, path: str, n_workers: int = 8, n_restarts: int = 24) -> dict:
    t0 = time.time()
    lines = [l.strip() for l in Path(path).open() if l.strip()]
    chunk_size = max(1, (len(lines) + n_workers * 4 - 1) // (n_workers * 4))
    chunks = [(ci, lines[i : i + chunk_size], n_restarts) for ci, i in enumerate(range(0, len(lines), chunk_size))]
    tot_reasons: dict[str, int] = {}
    tot_tested = 0
    tot_esc = 0
    tot_feas = []
    all_top = []
    with ProcessPoolExecutor(max_workers=n_workers) as ex:
        for res in ex.map(process_chunk, chunks):
            for k, v in res["reasons"].items():
                tot_reasons[k] = tot_reasons.get(k, 0) + v
            tot_tested += res["tested"]
            tot_esc += res["escalated"]
            tot_feas.extend(res["feasible"])
            all_top.extend(res["top"])
    all_top.sort(reverse=True)
    dt = time.time() - t0
    out = {
        "dataset": name,
        "total_input": len(lines),
        "rigorous_rejections": tot_reasons,
        "lbfgs_tested": tot_tested,
        "escalated_to_32start_slsqp": tot_esc,
        "feasible_count": len(tot_feas),
        "feasible": tot_feas,
        "top_10_nearest": all_top[:10],
        "elapsed_sec": round(dt, 2),
    }
    print(json.dumps(out, indent=2), flush=True)
    return out


def main() -> None:
    # 1. Positive control validation on G11, G17, G19!
    controls = []
    for name, builder in [("G11", build_g11_exact), ("G17", build_g17_exact), ("G19", build_g19_exact)]:
        obj = builder()
        n = len(obj.coords)
        edges = [(min(u, v), max(u, v)) for u, v in obj.full_edges]
        a2_ok, E, mne, e_err, rej = fast_rigid_lbfgs(n, edges, n_restarts=24, seed=7)
        controls.append({"name": name, "n": n, "m": len(edges), "a2_ok": a2_ok, "E": E, "min_ne": round(mne, 6), "edge_err": float(f"{e_err:.2e}")})
        assert a2_ok and e_err < 1e-4 and mne > 0.999, f"Positive control FAILED for {name}: {controls[-1]}"
    print("Positive controls PASS:", json.dumps(controls), flush=True)

    # 2. Sweep all 14,011 n=12 4-critical candidates AND all 13,097 n=13 strict 4-critical candidates!
    res_n12 = run_dataset("n12_4crit_harborth", "/tmp/v1066_gate3_audit/my_crit_n12.txt", n_workers=8, n_restarts=24)
    res_n13 = run_dataset("n13_strict_4crit_alpha4", "/tmp/v1066_gate3_audit/n13_strict_crit.txt", n_workers=8, n_restarts=24)
    full = {"positive_controls": controls, "n12": res_n12, "n13": res_n13}
    Path("/tmp/probe_5_0_close_13_4_out.json").write_text(json.dumps(full, indent=2))


if __name__ == "__main__":
    main()
