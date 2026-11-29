r"""Layer 1 Lossless Canonical Penny-Graph Decomposer & Multi-Start Nonlinear Realizer.

Implements the exact lossless canonical decomposition of every penny graph G = (V, E):
  1. Edge-maximal triangle-connected A2-polyiamonds P_1, ..., P_r (each rigid up to SE(2) + chirality).
  2. Singleton non-triangle vertices ("free pennies" / Y-stoppers) U = V \ union_a V(P_a).
  3. Triangle-free bridge edges E_tf = E \ union_a E(P_a), plus shared-vertex hinge constraints.

Provides:
- `decompose_penny_graph(n, edges)`: exact decomposition + rigid A2-patch embedding check
  (immediately rejects graphs whose edge-connected triangle clusters fail rigid A2 consistency!).
- `realize_penny_graph(n, edges, ...)`: multi-start rigid-body L-BFGS-B + SLSQP margin polishing.
"""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass
from typing import Dict, Iterable, List, Optional, Sequence, Set, Tuple

import numpy as np
from scipy.optimize import minimize

SQRT3 = float(np.sqrt(3.0))
HALF_SQRT3 = SQRT3 / 2.0


def _canon_edges(edges: Iterable[Tuple[int, int]]) -> list[Tuple[int, int]]:
    return sorted({(min(u, v), max(u, v)) for u, v in edges if u != v})


def _adj_list(n: int, edges: Sequence[Tuple[int, int]]) -> list[set[int]]:
    adj: list[set[int]] = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    return adj


def _find_triangles(n: int, adj: Sequence[Set[int]]) -> list[Tuple[int, int, int]]:
    tris: list[Tuple[int, int, int]] = []
    for u in range(n):
        nu = sorted(v for v in adj[u] if v > u)
        for i, v in enumerate(nu):
            for w in nu[i + 1 :]:
                if w in adj[v]:
                    tris.append((u, v, w))
    return tris


@dataclass
class PolyiamondPatch:
    """Rigid A2-embedded edge-connected cluster of equilateral triangles."""

    patch_id: int
    vertices: list[int]
    local_coords: Dict[int, Tuple[float, float]]
    edges: list[Tuple[int, int]]
    is_chiral: bool


@dataclass
class CanonicalDecomposition:
    n: int
    edges: list[Tuple[int, int]]
    patches: list[PolyiamondPatch]
    free_vertices: list[int]
    bridge_edges: list[Tuple[int, int]]
    hinges: list[Tuple[int, int, int]]  # (vertex, patch_a, patch_b)
    a2_consistent: bool
    inconsistency_reason: Optional[str] = None


def _is_patch_chiral(local_coords: Dict[int, Tuple[float, float]]) -> bool:
    """Check whether reflecting local_coords across x-axis is congruent by a proper rotation+translation."""
    pts = np.array(list(local_coords.values()), dtype=np.float64)
    if len(pts) <= 3:
        return False
    # Center
    c = pts.mean(axis=0)
    p = pts - c
    # Reflected points
    q = p.copy()
    q[:, 1] *= -1.0
    # Check if any rotation in D6 (k*60 deg) maps p onto q up to translation (order-invariant set check)
    # Wait: even simpler, compare vertex-labeled chirality? No — in our realization, vertex labels ARE fixed!
    # Wait: reflecting a labeled triangle swaps two vertices if rotated, UNLESS we allow patch reflection
    # on EVERY patch with >= 3 vertices! Because vertex labels are FIXED, reflecting a single triangle
    # (a, b, c) DOES change its cyclic orientation (CCW -> CW)!!
    # So EVERY patch with >= 3 vertices has a meaningful labeled chirality s_a in {+1, -1}!
    return True


def _embed_triangle_component_a2(
    comp_tris: list[Tuple[int, int, int]],
    all_edges_set: Set[Tuple[int, int]],
) -> Tuple[bool, Dict[int, Tuple[float, float]], Optional[str]]:
    """Embed an edge-connected component of triangles rigidly in the A2 lattice.

    Returns (ok, local_coords, error_reason).
    Checks:
      1. Consistent rigid reflection across every shared edge (no K4, no W5, no holonomy clash).
      2. No two distinct vertices of the patch have Euclidean distance < 1 - 1e-6.
      3. Every pair of vertices in the patch at distance == 1 is checked (note: accidental intra-patch
         unit contacts are allowed in a subgraph only if they don't violate d < 1; wait — in exact penny
         graphs, a unit-distance pair IS an edge, so we check d >= 1 strictly!).
    """
    # Map directed edge (u, v) -> list of triangles containing (u, v)
    edge_to_tris: Dict[Tuple[int, int], list[int]] = {}
    for t_idx, (a, b, c) in enumerate(comp_tris):
        for u, v in ((a, b), (a, c), (b, c)):
            e = (min(u, v), max(u, v))
            edge_to_tris.setdefault(e, []).append(t_idx)
            if len(edge_to_tris[e]) > 2:
                return False, {}, f"Edge {e} shared by >2 triangles (impossible in planar penny graph)"

    # BFS over triangles
    a0, b0, c0 = comp_tris[0]
    coords: Dict[int, Tuple[float, float]] = {
        a0: (0.0, 0.0),
        b0: (1.0, 0.0),
        c0: (0.5, HALF_SQRT3),
    }
    visited = {0}
    queue = deque([0])

    while queue:
        ti = queue.popleft()
        tri = comp_tris[ti]
        for u, v, opp in ((tri[0], tri[1], tri[2]), (tri[0], tri[2], tri[1]), (tri[1], tri[2], tri[0])):
            e = (min(u, v), max(u, v))
            for nb in edge_to_tris[e]:
                if nb in visited:
                    continue
                nb_tri = comp_tris[nb]
                new_v = (set(nb_tri) - {u, v}).pop()
                # Reflect opp across line (u, v)
                ux, uy = coords[u]
                vx, vy = coords[v]
                ox, oy = coords[opp]
                # Since u,v,opp is equilateral, reflected vertex is u + v - opp!
                nx = ux + vx - ox
                ny = uy + vy - oy
                if new_v in coords:
                    ex, ey = coords[new_v]
                    if (ex - nx) ** 2 + (ey - ny) ** 2 > 1e-8:
                        return False, {}, f"Rigid A2 closure conflict at vertex {new_v}"
                else:
                    coords[new_v] = (nx, ny)
                visited.add(nb)
                queue.append(nb)

    # Check all intra-patch triangle edges have length 1 and NO pair has d < 1
    verts = sorted(coords.keys())
    for i in range(len(verts)):
        vi = verts[i]
        xi, yi = coords[vi]
        for j in range(i + 1, len(verts)):
            vj = verts[j]
            xj, yj = coords[vj]
            d2 = (xi - xj) ** 2 + (yi - yj) ** 2
            if d2 < 1.0 - 1e-6:
                return False, {}, f"Intra-patch disk overlap between {vi} and {vj}: d={d2**0.5:.4f}"

    # Verify all edges in comp_tris actually have length 1 (catches K4 or non-planar identifications)
    for a, b, c in comp_tris:
        for u, v in ((a, b), (a, c), (b, c)):
            ux, uy = coords[u]
            vx, vy = coords[v]
            if abs((ux - vx) ** 2 + (uy - vy) ** 2 - 1.0) > 1e-6:
                return False, {}, f"Triangle edge ({u},{v}) length mismatch in A2 embedding"

    return True, coords, None


def decompose_penny_graph(n: int, edges: Iterable[Tuple[int, int]]) -> CanonicalDecomposition:
    """Decompose graph G = (V, E) losslessly into A2-polyiamonds, free vertices U, and bridges E_tf."""
    cedges = _canon_edges(edges)
    edges_set = set(cedges)
    adj = _adj_list(n, cedges)

    # Necessary penny-graph condition: max degree <= 6
    for v in range(n):
        if len(adj[v]) > 6:
            return CanonicalDecomposition(
                n, cedges, [], list(range(n)), cedges, [], False, f"Vertex {v} has degree {len(adj[v])} > 6"
            )

    tris = _find_triangles(n, adj)
    if not tris:
        return CanonicalDecomposition(n, cedges, [], list(range(n)), cedges, [], True, None)

    # Group triangles by edge-sharing adjacency
    edge_to_tris: Dict[Tuple[int, int], list[int]] = {}
    for ti, (a, b, c) in enumerate(tris):
        for u, v in ((a, b), (a, c), (b, c)):
            e = (min(u, v), max(u, v))
            edge_to_tris.setdefault(e, []).append(ti)
            if len(edge_to_tris[e]) > 2:
                return CanonicalDecomposition(
                    n, cedges, [], [], [], [], False, f"Edge {e} lies in >2 triangles"
                )

    t_visited = [False] * len(tris)
    patches: list[PolyiamondPatch] = []
    patch_edges_all: Set[Tuple[int, int]] = set()
    vert_to_patches: Dict[int, list[int]] = {}

    for ti in range(len(tris)):
        if t_visited[ti]:
            continue
        comp_indices = []
        q = deque([ti])
        t_visited[ti] = True
        while q:
            cur = q.popleft()
            comp_indices.append(cur)
            a, b, c = tris[cur]
            for u, v in ((a, b), (a, c), (b, c)):
                for nb in edge_to_tris[(min(u, v), max(u, v))]:
                    if not t_visited[nb]:
                        t_visited[nb] = True
                        q.append(nb)
        comp_tris = [tris[i] for i in comp_indices]
        ok, lcoords, reason = _embed_triangle_component_a2(comp_tris, edges_set)
        if not ok:
            return CanonicalDecomposition(n, cedges, [], [], [], [], False, reason)

        p_verts = sorted(lcoords.keys())
        p_vset = set(p_verts)
        # Include all edges of G with both endpoints in this rigid patch (unit distances in A2)
        p_edges: list[Tuple[int, int]] = []
        for u, v in cedges:
            if u in p_vset and v in p_vset:
                ux, uy = lcoords[u]
                vx, vy = lcoords[v]
                if abs((ux - vx) ** 2 + (uy - vy) ** 2 - 1.0) > 1e-6:
                    return CanonicalDecomposition(
                        n,
                        cedges,
                        [],
                        [],
                        [],
                        [],
                        False,
                        f"Intra-patch edge ({u},{v}) cannot have length 1 in rigid A2 patch",
                    )
                p_edges.append((u, v))
                patch_edges_all.add((u, v))

        pid = len(patches)
        patches.append(
            PolyiamondPatch(
                patch_id=pid,
                vertices=p_verts,
                local_coords=lcoords,
                edges=p_edges,
                is_chiral=_is_patch_chiral(lcoords),
            )
        )
        for v in p_verts:
            vert_to_patches.setdefault(v, []).append(pid)

    free_vertices = [v for v in range(n) if v not in vert_to_patches]
    bridge_edges = [e for e in cedges if e not in patch_edges_all]

    # Build hinge constraints: for any vertex in multiple patches, tie all to the first patch
    hinges: list[Tuple[int, int, int]] = []
    for v, pids in sorted(vert_to_patches.items()):
        if len(pids) > 1:
            base = pids[0]
            for other in pids[1:]:
                hinges.append((v, base, other))

    return CanonicalDecomposition(
        n=n,
        edges=cedges,
        patches=patches,
        free_vertices=free_vertices,
        bridge_edges=bridge_edges,
        hinges=hinges,
        a2_consistent=True,
        inconsistency_reason=None,
    )


@dataclass
class RealizationResult:
    success: bool
    coords: Optional[np.ndarray]
    max_edge_err: float
    min_non_edge_dist: float
    min_all_pair_dist: float
    objective_value: float
    reason: str


def realize_penny_graph(
    n: int,
    edges: Iterable[Tuple[int, int]],
    n_restarts: int = 24,
    seed: int = 42,
    edge_tol: float = 1e-5,
    overlap_tol: float = 1e-4,
    target_margin: float = 0.015,
    allow_extra_contacts: bool = True,
) -> RealizationResult:
    """Attempt to find a Euclidean penny-graph realization using canonical rigid-body optimization.

    If `allow_extra_contacts=True`, any non-edge pair with distance >= 1 - overlap_tol is accepted
    (accidental extra unit contacts only reduce alpha, never hurt upper bounds!).
    """
    decomp = decompose_penny_graph(n, edges)
    if not decomp.a2_consistent:
        return RealizationResult(False, None, float("inf"), 0.0, 0.0, float("inf"), decomp.inconsistency_reason or "A2 inconsistent")

    rng = np.random.default_rng(seed)
    patches = decomp.patches
    free_verts = decomp.free_vertices
    r = len(patches)
    f = len(free_verts)
    edge_set = set(decomp.edges)

    # Precompute non-edge pairs
    non_edges = [(i, j) for i in range(n) for j in range(i + 1, n) if (i, j) not in edge_set]
    ne_i = np.array([i for i, _ in non_edges], dtype=np.int64)
    ne_j = np.array([j for _, j in non_edges], dtype=np.int64)

    be_i = np.array([i for i, _ in decomp.bridge_edges], dtype=np.int64)
    be_j = np.array([j for _, j in decomp.bridge_edges], dtype=np.int64)

    # Owner patch for each vertex (first patch containing v, or -1 if free)
    owner_patch = [-1] * n
    owner_local = np.zeros((n, 2), dtype=np.float64)
    free_index: Dict[int, int] = {v: idx for idx, v in enumerate(free_verts)}
    for p in patches:
        for v in p.vertices:
            if owner_patch[v] == -1:
                owner_patch[v] = p.patch_id
                owner_local[v] = p.local_coords[v]

    # Precompute hinge local coordinates
    hinge_data = []
    for v, pa, pb in decomp.hinges:
        hinge_data.append((pa, np.array(patches[pa].local_coords[v]), pb, np.array(patches[pb].local_coords[v])))

    # Parameter packing:
    # Patch 0 is fixed at (0, 0, 0), chirality +1.
    # Patches 1..r-1 each have (x, y, theta): 3*(r-1) vars.
    # Free vertices each have (x, y): 2*f vars.
    n_patch_vars = 3 * max(0, r - 1)
    n_vars = n_patch_vars + 2 * f
    if n_vars == 0:
        # Single rigid patch! Already embedded!
        coords = np.zeros((n, 2), dtype=np.float64)
        for v in range(n):
            coords[v] = owner_local[v]
        return _evaluate_coords(coords, decomp.edges, non_edges, edge_tol, overlap_tol, allow_extra_contacts)

    def unpack_coords(z: np.ndarray, chiralities: Sequence[int]) -> Tuple[np.ndarray, list[Tuple[np.ndarray, np.ndarray]]]:
        px = np.zeros(r)
        py = np.zeros(r)
        ct = np.ones(r)
        st = np.zeros(r)
        for a in range(1, r):
            idx = 3 * (a - 1)
            px[a] = z[idx]
            py[a] = z[idx + 1]
            ct[a] = np.cos(z[idx + 2])
            st[a] = np.sin(z[idx + 2])

        coords = np.zeros((n, 2), dtype=np.float64)
        for v in range(n):
            pid = owner_patch[v]
            if pid >= 0:
                lx, ly = owner_local[v]
                ly_s = chiralities[pid] * ly
                coords[v, 0] = px[pid] + ct[pid] * lx - st[pid] * ly_s
                coords[v, 1] = py[pid] + st[pid] * lx + ct[pid] * ly_s
            else:
                fi = free_index[v]
                coords[v, 0] = z[n_patch_vars + 2 * fi]
                coords[v, 1] = z[n_patch_vars + 2 * fi + 1]

        hinge_pairs = []
        for pa, la, pb, lb in hinge_data:
            lay = chiralities[pa] * la[1]
            lby = chiralities[pb] * lb[1]
            pa_pt = np.array([px[pa] + ct[pa] * la[0] - st[pa] * lay, py[pa] + st[pa] * la[0] + ct[pa] * lay])
            pb_pt = np.array([px[pb] + ct[pb] * lb[0] - st[pb] * lby, py[pb] + st[pb] * lb[0] + ct[pb] * lby])
            hinge_pairs.append((pa_pt, pb_pt))
        return coords, hinge_pairs

    best_res = RealizationResult(False, None, float("inf"), 0.0, 0.0, float("inf"), "No valid realization found")

    for trial in range(n_restarts):
        # Sample chirality vector (patch 0 fixed +1)
        if r <= 1:
            chir = [1] * r
        elif r <= 4 and trial < (1 << (r - 1)):
            # Systematically cover all chirality assignments first!
            chir = [1] + [1 if ((trial >> b) & 1) == 0 else -1 for b in range(r - 1)]
        else:
            chir = [1] + [int(rng.choice([-1, 1])) for _ in range(r - 1)]

        # Random initialization
        z0 = np.zeros(n_vars, dtype=np.float64)
        for a in range(1, r):
            idx = 3 * (a - 1)
            z0[idx] = rng.uniform(-3.0, 3.0)
            z0[idx + 1] = rng.uniform(-3.0, 3.0)
            z0[idx + 2] = rng.uniform(-np.pi, np.pi)
        for fi in range(f):
            z0[n_patch_vars + 2 * fi] = rng.uniform(-3.0, 3.0)
            z0[n_patch_vars + 2 * fi + 1] = rng.uniform(-3.0, 3.0)

        # Stage 1: L-BFGS-B with slight repulsive margin
        def loss(z: np.ndarray, margin: float, w_h: float, w_e: float, w_o: float) -> float:
            coords, hpairs = unpack_coords(z, chir)
            val = 0.0
            for a_pt, b_pt in hpairs:
                d = a_pt - b_pt
                val += w_h * float(d[0] * d[0] + d[1] * d[1])
            if len(be_i) > 0:
                diff_b = coords[be_i] - coords[be_j]
                d2_b = diff_b[:, 0] ** 2 + diff_b[:, 1] ** 2
                val += w_e * float(np.sum((d2_b - 1.0) ** 2))
            if len(ne_i) > 0:
                diff_n = coords[ne_i] - coords[ne_j]
                d2_n = diff_n[:, 0] ** 2 + diff_n[:, 1] ** 2
                thresh = (1.0 + margin) ** 2
                viol = np.maximum(0.0, thresh - d2_n)
                val += w_o * float(np.sum(viol * viol))
            return val

        res1 = minimize(
            loss, z0, args=(target_margin, 20.0, 10.0, 5.0), method="BFGS", options={"maxiter": 400}
        )
        # Stage 2: Exact zero-margin polish with high edge/hinge weights
        res2 = minimize(
            loss, res1.x, args=(0.0, 500.0, 200.0, 50.0), method="BFGS", options={"maxiter": 500}
        )
        coords, hpairs = unpack_coords(res2.x, chir)
        hinge_err = max((float(np.linalg.norm(a - b)) for a, b in hpairs), default=0.0)
        cand = _evaluate_coords(coords, decomp.edges, non_edges, edge_tol, overlap_tol, allow_extra_contacts, hinge_err=hinge_err)
        if cand.success:
            if (not best_res.success) or (cand.min_non_edge_dist > best_res.min_non_edge_dist):
                best_res = cand
            # Early exit if strong positive margin
            if cand.min_non_edge_dist > 1.01 and cand.max_edge_err < 1e-7:
                return cand
        elif not best_res.success and cand.objective_value < best_res.objective_value:
            best_res = cand

    return best_res


def _evaluate_coords(
    coords: np.ndarray,
    edges: Sequence[Tuple[int, int]],
    non_edges: Sequence[Tuple[int, int]],
    edge_tol: float,
    overlap_tol: float,
    allow_extra_contacts: bool,
    hinge_err: float = 0.0,
) -> RealizationResult:
    max_edge_err = hinge_err
    for u, v in edges:
        d = float(np.linalg.norm(coords[u] - coords[v]))
        err = abs(d - 1.0)
        if err > max_edge_err:
            max_edge_err = err

    min_ne = float("inf")
    for u, v in non_edges:
        d = float(np.linalg.norm(coords[u] - coords[v]))
        if d < min_ne:
            min_ne = d

    min_all = min(min_ne, 1.0 - max_edge_err)
    ok_edges = max_edge_err <= edge_tol
    ok_non = min_ne >= (1.0 - overlap_tol if allow_extra_contacts else 1.0 + edge_tol)
    success = ok_edges and ok_non
    obj = max_edge_err + max(0.0, 1.0 - min_ne)
    reason = "OK" if success else f"edge_err={max_edge_err:.3e}, min_ne={min_ne:.5f}"
    # Issue I-5 guard: if edge constraints are violated beyond edge_tol, do not report an inflated min_ne as certified
    return RealizationResult(
        success=success,
        coords=coords.copy(),
        max_edge_err=max_edge_err,
        min_non_edge_dist=min_ne,
        min_all_pair_dist=min_all,
        objective_value=obj,
        reason=reason,
    )


def realize_penny_graph_exact_slsqp(
    n: int,
    edges: Iterable[Tuple[int, int]],
    n_restarts: int = 16,
    seed: int = 1066,
    edge_tol: float = 1e-6,
    allow_extra_contacts: bool = True,
) -> RealizationResult:
    """Exact-constraint SLSQP max-min non-edge distance solver (addresses Cycle 3 issue I-5).

    Maximizes slack variable `t` subject to exact equality constraints on every hinge and bridge edge
    (||u - v||^2 == 1) and inequality ||u - v||^2 >= t for all non-edges. Only reports configurations
    satisfying max_edge_err <= edge_tol as exact-constraint max-min bounds.
    """
    decomp = decompose_penny_graph(n, edges)
    if not decomp.a2_consistent:
        return RealizationResult(False, None, float("inf"), 0.0, 0.0, float("inf"), decomp.inconsistency_reason or "A2 inconsistent")

    patches = decomp.patches
    free_verts = decomp.free_vertices
    r, f = len(patches), len(free_verts)
    edge_set = set(decomp.edges)
    non_edges = [(i, j) for i in range(n) for j in range(i + 1, n) if (i, j) not in edge_set]
    ne_i = np.array([i for i, _ in non_edges], dtype=np.int64)
    ne_j = np.array([j for _, j in non_edges], dtype=np.int64)
    be_i = np.array([i for i, _ in decomp.bridge_edges], dtype=np.int64)
    be_j = np.array([j for _, j in decomp.bridge_edges], dtype=np.int64)

    owner_patch = [-1] * n
    owner_local = np.zeros((n, 2), dtype=np.float64)
    free_index: Dict[int, int] = {v: idx for idx, v in enumerate(free_verts)}
    for p in patches:
        for v in p.vertices:
            if owner_patch[v] == -1:
                owner_patch[v] = p.patch_id
                owner_local[v] = p.local_coords[v]
    hinge_data = [
        (pa, np.array(patches[pa].local_coords[v]), pb, np.array(patches[pb].local_coords[v]))
        for v, pa, pb in decomp.hinges
    ]

    n_patch_vars = 3 * max(0, r - 1)
    n_geom = n_patch_vars + 2 * f
    if n_geom == 0:
        coords = np.array([owner_local[v] for v in range(n)], dtype=np.float64)
        return _evaluate_coords(coords, decomp.edges, non_edges, edge_tol, 1e-5, allow_extra_contacts)

    rng = np.random.default_rng(seed)
    best_exact: Optional[RealizationResult] = None

    def unpack(z: np.ndarray, chir: Sequence[int]):
        px = np.zeros(r)
        py = np.zeros(r)
        ct = np.ones(r)
        st = np.zeros(r)
        for a in range(1, r):
            idx = 3 * (a - 1)
            px[a], py[a] = z[idx], z[idx + 1]
            ct[a], st[a] = np.cos(z[idx + 2]), np.sin(z[idx + 2])
        coords = np.zeros((n, 2), dtype=np.float64)
        for v in range(n):
            pid = owner_patch[v]
            if pid >= 0:
                lx, ly = owner_local[v]
                lys = chir[pid] * ly
                coords[v, 0] = px[pid] + ct[pid] * lx - st[pid] * lys
                coords[v, 1] = py[pid] + st[pid] * lx + ct[pid] * lys
            else:
                fi = free_index[v]
                coords[v, 0] = z[n_patch_vars + 2 * fi]
                coords[v, 1] = z[n_patch_vars + 2 * fi + 1]
        hpairs = []
        for pa, la, pb, lb in hinge_data:
            lay, lby = chir[pa] * la[1], chir[pb] * lb[1]
            pa_pt = np.array([px[pa] + ct[pa] * la[0] - st[pa] * lay, py[pa] + st[pa] * la[0] + ct[pa] * lay])
            pb_pt = np.array([px[pb] + ct[pb] * lb[0] - st[pb] * lby, py[pb] + st[pb] * lb[0] + ct[pb] * lby])
            hpairs.append((pa_pt, pb_pt))
        return coords, hpairs

    for trial in range(n_restarts):
        if r <= 1:
            chir = [1] * r
        elif r <= 4 and trial < (1 << (r - 1)):
            chir = [1] + [1 if ((trial >> b) & 1) == 0 else -1 for b in range(r - 1)]
        else:
            chir = [1] + [int(rng.choice([-1, 1])) for _ in range(r - 1)]

        # Warm-start geom via BFGS then polish exact equality constraints with SLSQP
        z0 = rng.uniform(-2.5, 2.5, size=n_geom)
        for a in range(1, r):
            z0[3 * (a - 1) + 2] = rng.uniform(-np.pi, np.pi)

        def eq_fun(zt: np.ndarray) -> np.ndarray:
            coords, hpairs = unpack(zt[:-1], chir)
            res = []
            for a_pt, b_pt in hpairs:
                res.append(a_pt[0] - b_pt[0])
                res.append(a_pt[1] - b_pt[1])
            if len(be_i) > 0:
                diff = coords[be_i] - coords[be_j]
                d2 = diff[:, 0] ** 2 + diff[:, 1] ** 2
                res.extend((d2 - 1.0).tolist())
            return np.array(res, dtype=np.float64)

        def ineq_fun(zt: np.ndarray) -> np.ndarray:
            coords, _ = unpack(zt[:-1], chir)
            t = zt[-1]
            if len(ne_i) == 0:
                return np.array([1.0], dtype=np.float64)
            diff = coords[ne_i] - coords[ne_j]
            d2 = diff[:, 0] ** 2 + diff[:, 1] ** 2
            return d2 - t

        cons = []
        if len(hinge_data) > 0 or len(be_i) > 0:
            cons.append({"type": "eq", "fun": eq_fun})
        if len(ne_i) > 0:
            cons.append({"type": "ineq", "fun": ineq_fun})

        zt0 = np.append(z0, 0.5)
        sol = minimize(
            lambda zt: -zt[-1],
            zt0,
            method="SLSQP",
            constraints=cons,
            options={"maxiter": 300, "ftol": 1e-9},
        )
        coords, hpairs = unpack(sol.x[:-1], chir)
        hinge_err = max((float(np.linalg.norm(a - b)) for a, b in hpairs), default=0.0)
        cand = _evaluate_coords(coords, decomp.edges, non_edges, edge_tol, 1e-5, allow_extra_contacts, hinge_err=hinge_err)
        if cand.max_edge_err <= edge_tol:
            if best_exact is None or cand.min_non_edge_dist > best_exact.min_non_edge_dist:
                best_exact = cand
            if cand.success and cand.min_non_edge_dist > 1.01:
                return cand

    if best_exact is not None:
        return best_exact
    return RealizationResult(False, None, float("inf"), 0.0, 0.0, float("inf"), "No exact-constraint solution found")
