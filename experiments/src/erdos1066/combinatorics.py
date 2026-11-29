"""Exact combinatorial solvers (OR-Tools CP-SAT, SciPy LP, max-plus transfer matrices).

Implements:
- solve_mis: exact maximum independent set alpha(G)
- solve_chromatic_number: exact chi(G) (up to max_k, planar penny graphs satisfy chi <= 4)
- solve_vd3: exact 3-colorability vertex-deletion number vd_3(G)
- solve_small_set_expansion: min |N(S)| over independent sets S of size s
- solve_proper_subset_deletion_ceiling: exact Dinkelbach mu*(G) = max |S|/|S u N(S)| (proper S u N(S) != V)
- solve_clique_odd_cycle_lp: fractional clique-LP (triangles+edges) and rank-1 + odd-cycle LP (C5, C7)
- compute_transfer_matrix & karp_max_cycle_mean: exact p-port max-plus transfer analysis
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from typing import Dict, Iterable, List, Optional, Sequence, Set, Tuple

import numpy as np
from ortools.sat.python import cp_model
from scipy.optimize import linprog

NEG_INF = -10**9


def _adj_list(n: int, edges: Iterable[Tuple[int, int]]) -> list[set[int]]:
    adj: list[set[int]] = [set() for _ in range(n)]
    for u, v in edges:
        if u != v:
            adj[u].add(v)
            adj[v].add(u)
    return adj


def _canon_edges(edges: Iterable[Tuple[int, int]]) -> list[Tuple[int, int]]:
    return sorted({(min(u, v), max(u, v)) for u, v in edges if u != v})


def _find_triangles(n: int, adj: list[set[int]]) -> list[Tuple[int, int, int]]:
    tris: list[Tuple[int, int, int]] = []
    for u in range(n):
        nu = [v for v in adj[u] if v > u]
        for i, v in enumerate(nu):
            for w in nu[i + 1 :]:
                if w in adj[v]:
                    tris.append((u, v, w) if v < w else (u, w, v))
    tris.sort()
    return tris


def solve_mis(
    n: int,
    edges: Iterable[Tuple[int, int]],
    time_limit: float = 60.0,
    num_workers: int = 8,
) -> Tuple[int, list[int], str]:
    """Compute exact independence number alpha(G) and witness set via CP-SAT."""
    cedges = _canon_edges(edges)
    adj = _adj_list(n, cedges)
    model = cp_model.CpModel()
    x = [model.NewBoolVar(f"x_{i}") for i in range(n)]

    # Clique cuts from triangles speed up CP-SAT dramatically on penny graphs.
    tris = _find_triangles(n, adj)
    tri_edges: set[Tuple[int, int]] = set()
    for a, b, c in tris:
        model.Add(x[a] + x[b] + x[c] <= 1)
        tri_edges.add((a, b))
        tri_edges.add((a, c))
        tri_edges.add((b, c))
    for u, v in cedges:
        if (u, v) not in tri_edges:
            model.Add(x[u] + x[v] <= 1)

    model.Maximize(sum(x))
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = num_workers
    status = solver.Solve(model)
    status_name = solver.StatusName(status)
    if status != cp_model.OPTIMAL:
        raise RuntimeError(f"MIS solver did not prove optimality: {status_name}")
    witness = [i for i in range(n) if solver.Value(x[i]) == 1]
    # Independent feasibility self-check:
    wset = set(witness)
    for u, v in cedges:
        if u in wset and v in wset:
            raise AssertionError(f"Invalid independent set witness: edge ({u},{v})")
    return len(witness), witness, status_name


def solve_chromatic_number(
    n: int,
    edges: Iterable[Tuple[int, int]],
    max_k: int = 4,
    time_limit: float = 60.0,
) -> Tuple[int, list[int]]:
    """Compute exact chromatic number chi(G) <= max_k and an explicit proper coloring."""
    cedges = _canon_edges(edges)
    if n == 0:
        return 0, []
    if not cedges:
        return 1, [0] * n
    adj = _adj_list(n, cedges)
    tris = _find_triangles(n, adj)

    for k in range(2, max_k + 1):
        if k == 2 and tris:
            continue
        model = cp_model.CpModel()
        c = [model.NewIntVar(0, k - 1, f"c_{i}") for i in range(n)]
        for u, v in cedges:
            model.Add(c[u] != c[v])
        # Symmetry breaking on first triangle or first edge
        if tris:
            a, b, d = tris[0]
            model.Add(c[a] == 0)
            model.Add(c[b] == 1)
            if k >= 3:
                model.Add(c[d] == 2)
        else:
            u, v = cedges[0]
            model.Add(c[u] == 0)
            model.Add(c[v] == 1)

        solver = cp_model.CpSolver()
        solver.parameters.max_time_in_seconds = time_limit
        solver.parameters.num_search_workers = 8
        status = solver.Solve(model)
        if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            coloring = [int(solver.Value(c[i])) for i in range(n)]
            for u, v in cedges:
                if coloring[u] == coloring[v]:
                    raise AssertionError(f"Invalid coloring on edge ({u},{v})")
            return k, coloring
        if status != cp_model.INFEASIBLE:
            raise RuntimeError(f"Coloring check for k={k} inconclusive: {solver.StatusName(status)}")

    raise RuntimeError(f"Graph not {max_k}-colorable")


def solve_vd3(
    n: int,
    edges: Iterable[Tuple[int, int]],
    time_limit: float = 120.0,
    num_workers: int = 8,
) -> Tuple[int, list[int], Dict[int, int], str]:
    """Compute exact 3-colorability vertex-deletion number vd_3(G) = min |D| s.t. chi(G - D) <= 3."""
    cedges = _canon_edges(edges)
    adj = _adj_list(n, cedges)
    tris = _find_triangles(n, adj)

    model = cp_model.CpModel()
    col = [[model.NewBoolVar(f"col_{v}_{c}") for c in range(3)] for v in range(n)]
    deleted = [model.NewBoolVar(f"del_{v}") for v in range(n)]

    for v in range(n):
        model.Add(col[v][0] + col[v][1] + col[v][2] + deleted[v] == 1)

    for u, v in cedges:
        for c in range(3):
            model.Add(col[u][c] + col[v][c] <= 1)

    # Strengthened triangle cuts: at most 1 vertex of a triangle can take each color
    for a, b, d in tris:
        for c in range(3):
            model.Add(col[a][c] + col[b][c] + col[d][c] <= 1)

    model.Minimize(sum(deleted))
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = num_workers
    status = solver.Solve(model)
    status_name = solver.StatusName(status)
    if status != cp_model.OPTIMAL:
        raise RuntimeError(f"vd3 solver did not prove optimality: {status_name}")

    del_set = [v for v in range(n) if solver.Value(deleted[v]) == 1]
    coloring: Dict[int, int] = {}
    for v in range(n):
        if solver.Value(deleted[v]) == 0:
            for c in range(3):
                if solver.Value(col[v][c]) == 1:
                    coloring[v] = c
                    break
    # Self-check proper 3-coloring of G - D
    for u, v in cedges:
        if u in coloring and v in coloring and coloring[u] == coloring[v]:
            raise AssertionError(f"Invalid vd3 residual 3-coloring on edge ({u},{v})")
    return len(del_set), del_set, coloring, status_name


def _closed_neighborhood_clique_cuts(
    n: int, adj: list[set[int]], tris: list[Tuple[int, int, int]]
) -> list[list[Tuple[int, ...]]]:
    """For each vertex v, find cliques K <= N[v] (triangles and maximal edges in N[v])
    to strengthen u[v] >= sum_{w in K} x[w] in CP-SAT/MILP formulations."""
    cuts: list[list[Tuple[int, ...]]] = [[] for _ in range(n)]
    tri_set = set(tris)
    for v in range(n):
        nv = adj[v]
        # Triangles containing v, or triangles wholly inside N(v)
        used_verts: set[int] = set()
        used_edges: set[Tuple[int, int]] = set()
        nv_sorted = sorted(nv)
        # Triangles containing v
        for i, a in enumerate(nv_sorted):
            for b in nv_sorted[i + 1 :]:
                if b in adj[a]:
                    tri = tuple(sorted((v, a, b)))
                    cuts[v].append(tri)
                    used_verts.update(tri)
                    used_edges.add((min(v, a), max(v, a)))
                    used_edges.add((min(v, b), max(v, b)))
                    used_edges.add((a, b))
        # Any triangle strictly inside N(v) (rare in K4-free penny graphs, included for completeness)
        for i, a in enumerate(nv_sorted):
            for j in range(i + 1, len(nv_sorted)):
                b = nv_sorted[j]
                if b not in adj[a]:
                    continue
                for c in nv_sorted[j + 1 :]:
                    if c in adj[a] and c in adj[b]:
                        tri = (a, b, c)
                        if tri in tri_set:
                            cuts[v].append(tri)
                            used_verts.update(tri)
        # Edges (v, a) not in any triangle containing v
        for a in nv_sorted:
            e = (min(v, a), max(v, a))
            if e not in used_edges:
                cuts[v].append(e)
                used_verts.update(e)
        if v not in used_verts:
            cuts[v].append((v,))
    return cuts


@dataclass
class ExpansionEntry:
    size_s: int
    min_neighbors: int
    expansion_ratio: Fraction
    deletion_ratio: Fraction
    witness_s: list[int]
    witness_n: list[int]


def solve_small_set_expansion(
    n: int,
    edges: Iterable[Tuple[int, int]],
    max_s: int = 12,
    proper_only: bool = True,
    time_limit_per_s: float = 30.0,
) -> Dict[int, ExpansionEntry]:
    """For each s = 1..max_s, compute min |N(S)| over independent sets S of size s."""
    cedges = _canon_edges(edges)
    adj = _adj_list(n, cedges)
    tris = _find_triangles(n, adj)
    nb_cuts = _closed_neighborhood_clique_cuts(n, adj, tris)
    results: Dict[int, ExpansionEntry] = {}

    for s in range(1, max_s + 1):
        model = cp_model.CpModel()
        x = [model.NewBoolVar(f"x_{i}") for i in range(n)]
        u = [model.NewBoolVar(f"u_{i}") for i in range(n)]  # 1 iff in S union N(S)

        tri_edges: set[Tuple[int, int]] = set()
        for a, b, c in tris:
            model.Add(x[a] + x[b] + x[c] <= 1)
            tri_edges.add((a, b))
            tri_edges.add((a, c))
            tri_edges.add((b, c))
        for a, b in cedges:
            if (a, b) not in tri_edges:
                model.Add(x[a] + x[b] <= 1)

        model.Add(sum(x) == s)
        for v in range(n):
            for clq in nb_cuts[v]:
                model.Add(u[v] >= sum(x[w] for w in clq))
        if proper_only:
            model.Add(sum(u) <= n - 1)

        model.Minimize(sum(u))
        solver = cp_model.CpSolver()
        solver.parameters.max_time_in_seconds = time_limit_per_s
        solver.parameters.num_search_workers = 8
        status = solver.Solve(model)
        if status == cp_model.INFEASIBLE:
            break
        if status != cp_model.OPTIMAL:
            raise RuntimeError(f"Expansion solver failed at s={s}: {solver.StatusName(status)}")

        ws = [v for v in range(n) if solver.Value(x[v]) == 1]
        ws_set = set(ws)
        wn = sorted({w for v in ws for w in adj[v]} - ws_set)
        min_nb = len(wn)
        if len(ws) + min_nb != int(solver.ObjectiveValue()):
            raise AssertionError("Objective mismatch in small-set expansion")
        results[s] = ExpansionEntry(
            size_s=s,
            min_neighbors=min_nb,
            expansion_ratio=Fraction(min_nb, s),
            deletion_ratio=Fraction(s, s + min_nb),
            witness_s=ws,
            witness_n=wn,
        )

    return results


@dataclass
class ProperDeletionResult:
    mu_star: Fraction
    witness_s: list[int]
    witness_n: list[int]
    iterations: int


def solve_proper_subset_deletion_ceiling(
    n: int,
    edges: Iterable[Tuple[int, int]],
    time_limit_per_iter: float = 120.0,
    num_workers: int = 8,
    uncovered_representatives: Optional[Sequence[int]] = None,
) -> ProperDeletionResult:
    """Compute exact mu*(G) = max { |S| / |S u N(S)| : S indep, S != empty, S u N(S) != V }.

    Uses exact rational Dinkelbach fractional optimization via OR-Tools CP-SAT with
    strengthened closed-neighborhood clique cuts u[v] >= sum_{w in K} x[w].
    If `uncovered_representatives` is provided (e.g., one block of a vertex/block-transitive graph),
    symmetry is broken via sum_{v in reps} u[v] <= len(reps) - 1.
    """
    cedges = _canon_edges(edges)
    adj = _adj_list(n, cedges)
    tris = _find_triangles(n, adj)
    nb_cuts = _closed_neighborhood_clique_cuts(n, adj, tris)
    tri_edges: set[Tuple[int, int]] = set()
    for a, b, c in tris:
        tri_edges.add((a, b))
        tri_edges.add((a, c))
        tri_edges.add((b, c))

    # Tight warm-start: pick a vertex v0 (from reps if given) and solve MIS on G - N[v0]
    reps = list(uncovered_representatives) if uncovered_representatives is not None else list(range(n))
    best_ratio = Fraction(0, 1)
    best_s: list[int] = []
    best_n: list[int] = []
    for v0 in reps[: min(len(reps), 16)]:
        forb = adj[v0] | {v0}
        rem = [i for i in range(n) if i not in forb]
        if not rem:
            continue
        rem_map = {old: idx for idx, old in enumerate(rem)}
        sub_edges = [(rem_map[a], rem_map[b]) for a, b in cedges if a in rem_map and b in rem_map]
        _, sub_w, _ = solve_mis(len(rem), sub_edges, time_limit=10.0)
        ws = [rem[i] for i in sub_w]
        ws_set = set(ws)
        wn = sorted({w for v in ws for w in adj[v]} - ws_set)
        if len(ws) > 0 and len(ws) + len(wn) <= n - 1:
            r = Fraction(len(ws), len(ws) + len(wn))
            if r > best_ratio:
                best_ratio, best_s, best_n = r, ws, wn
    if best_ratio == 0:
        raise ValueError("Graph has no proper nonempty S u N(S) subset")

    iters = 0
    while True:
        iters += 1
        p = best_ratio.numerator
        q = best_ratio.denominator

        model = cp_model.CpModel()
        x = [model.NewBoolVar(f"x_{i}") for i in range(n)]
        u = [model.NewBoolVar(f"u_{i}") for i in range(n)]

        for a, b, c in tris:
            model.Add(x[a] + x[b] + x[c] <= 1)
        for a, b in cedges:
            if (a, b) not in tri_edges:
                model.Add(x[a] + x[b] <= 1)

        model.Add(sum(x) >= 1)
        for v in range(n):
            for clq in nb_cuts[v]:
                model.Add(u[v] >= sum(x[w] for w in clq))
        model.Add(sum(u) <= n - 1)
        if uncovered_representatives is not None:
            model.Add(sum(u[v] for v in reps) <= len(reps) - 1)

        # Warm-start hint from current best solution
        ws_set = set(best_s)
        wn_set = set(best_n)
        for v in range(n):
            model.AddHint(x[v], 1 if v in ws_set else 0)
            model.AddHint(u[v], 1 if (v in ws_set or v in wn_set) else 0)

        model.Maximize(q * sum(x) - p * sum(u))

        solver = cp_model.CpSolver()
        solver.parameters.max_time_in_seconds = time_limit_per_iter
        solver.parameters.num_search_workers = num_workers
        status = solver.Solve(model)
        if status != cp_model.OPTIMAL:
            raise RuntimeError(
                f"Dinkelbach iteration {iters} failed to prove optimality: {solver.StatusName(status)}"
            )
        obj = int(round(solver.ObjectiveValue()))
        if obj <= 0:
            return ProperDeletionResult(
                mu_star=best_ratio,
                witness_s=best_s,
                witness_n=best_n,
                iterations=iters,
            )

        ws = [v for v in range(n) if solver.Value(x[v]) == 1]
        ws_set = set(ws)
        for a, b in cedges:
            if a in ws_set and b in ws_set:
                raise AssertionError("Invalid independent set in Dinkelbach step")
        wn = sorted({w for v in ws for w in adj[v]} - ws_set)
        assert len(ws) + len(wn) <= n - 1
        new_ratio = Fraction(len(ws), len(ws) + len(wn))
        assert new_ratio > best_ratio
        best_ratio = new_ratio
        best_s = ws
        best_n = wn


def _find_induced_c5(n: int, adj: list[set[int]]) -> list[Tuple[int, ...]]:
    """Enumerate all induced 5-cycles in G (fast on sparse bounded-degree penny graphs)."""
    cycles: set[Tuple[int, ...]] = set()
    for v0 in range(n):
        for v1 in adj[v0]:
            if v1 <= v0:
                continue
            for v2 in adj[v1]:
                if v2 <= v0 or v2 == v0 or v2 in adj[v0]:
                    continue
                for v3 in adj[v2]:
                    if v3 <= v0 or v3 in (v0, v1) or v3 in adj[v0] or v3 in adj[v1]:
                        continue
                    for v4 in adj[v3]:
                        if v4 <= v0 or v4 in (v0, v1, v2):
                            continue
                        if v4 in adj[v0] and v4 not in adj[v1] and v4 not in adj[v2]:
                            # Canonical orientation with smallest neighbor of v0 first
                            if v1 < v4:
                                cycles.add((v0, v1, v2, v3, v4))
                            else:
                                cycles.add((v0, v4, v3, v2, v1))
    return sorted(cycles)


def _extract_odd_simple_cycle(walk: Sequence[int]) -> list[int]:
    """Extract a simple odd cycle from an odd closed walk `walk` (with walk[0] == walk[-1]).

    Because edge weights are nonnegative, erasing any even closed subwalk or keeping an
    odd closed subwalk never increases total weight.
    """
    verts = list(walk[:-1])  # length is odd, edge exists between verts[i] and verts[(i+1)%L]
    while len(verts) % 2 == 1:
        pos: Dict[int, int] = {}
        found_repeat = False
        for idx, v in enumerate(verts):
            if v in pos:
                i = pos[v]
                sub_a = verts[i:idx]
                sub_b = verts[:i] + verts[idx:]
                # Exactly one of sub_a, sub_b has odd length
                verts = sub_a if len(sub_a) % 2 == 1 else sub_b
                found_repeat = True
                break
            pos[v] = idx
        if not found_repeat:
            return verts
    raise AssertionError("Failed to extract odd simple cycle from odd closed walk")


def _separate_violated_odd_cycle(
    n: int, adj: list[set[int]], x: np.ndarray, tol: float = 1e-6
) -> Optional[list[int]]:
    """Exact polynomial-time separation of odd-cycle inequalities sum_{v in C} x_v <= (|C|-1)/2.

    For edge weights w(u, v) = max(0, 1 - x_u - x_v) >= 0 (valid when x satisfies edge cuts),
    an odd cycle C violates sum_{v in C} x_v <= (|C|-1)/2 iff sum_{e in C} w(e) < 1.
    Finds minimum-weight odd closed walk via Dijkstra on the bipartite double cover and
    decomposes any non-simple walk into a simple odd sub-cycle of no greater weight.
    """
    import heapq

    best_weight = 1.0 - tol
    best_cycle: Optional[list[int]] = None

    for s in range(n):
        # State: (vertex, parity in {0, 1})
        dist = [[float("inf"), float("inf")] for _ in range(n)]
        parent: list[list[Optional[int]]] = [[None, None] for _ in range(n)]
        dist[s][0] = 0.0
        pq: list[Tuple[float, int, int]] = [(0.0, s, 0)]
        while pq:
            d, u, par = heapq.heappop(pq)
            if d > dist[u][par] or d >= best_weight:
                continue
            if u == s and par == 1:
                walk = [s]
                cur_u, cur_p = u, par
                while not (cur_u == s and cur_p == 0):
                    prev_u = parent[cur_u][cur_p]
                    assert prev_u is not None
                    cur_u, cur_p = prev_u, 1 - cur_p
                    walk.append(cur_u)
                cyc = _extract_odd_simple_cycle(walk)
                if len(cyc) >= 3 and len(cyc) % 2 == 1:
                    lhs = float(np.sum(x[cyc]))
                    if lhs > (len(cyc) - 1) / 2.0 + tol:
                        best_weight = d
                        best_cycle = cyc
                break
            npar = 1 - par
            for v in adj[u]:
                w = max(0.0, 1.0 - float(x[u]) - float(x[v]))
                nd = d + w
                if nd < dist[v][npar] and nd < best_weight:
                    dist[v][npar] = nd
                    parent[v][npar] = u
                    heapq.heappush(pq, (nd, v, npar))
    return best_cycle


@dataclass
class LPRelaxationReport:
    alpha_clique_lp: float
    alpha_odd_cycle_lp: float
    n_triangles: int
    n_c5: int
    n_odd_cycle_cuts_added: int
    clique_dual_sum: float


def solve_clique_odd_cycle_lp(n: int, edges: Iterable[Tuple[int, int]]) -> LPRelaxationReport:
    """Solve (1) clique-LP (triangles + non-triangle edges) and (2) exact odd-cycle LP (all odd cycles via cutting planes)."""
    cedges = _canon_edges(edges)
    adj = _adj_list(n, cedges)
    tris = _find_triangles(n, adj)
    tri_edges: set[Tuple[int, int]] = set()
    rows: list[list[float]] = []
    rhs: list[float] = []

    for a, b, c in tris:
        row = [0.0] * n
        row[a] = row[b] = row[c] = 1.0
        rows.append(row)
        rhs.append(1.0)
        tri_edges.add((a, b))
        tri_edges.add((a, c))
        tri_edges.add((b, c))
    for u, v in cedges:
        if (u, v) not in tri_edges:
            row = [0.0] * n
            row[u] = row[v] = 1.0
            rows.append(row)
            rhs.append(1.0)

    c_obj = -np.ones(n)
    bounds = [(0.0, 1.0)] * n

    res_clique = linprog(c_obj, A_ub=np.array(rows), b_ub=np.array(rhs), bounds=bounds, method="highs")
    if not res_clique.success:
        raise RuntimeError(f"Clique LP failed: {res_clique.message}")
    alpha_clique = float(-res_clique.fun)

    # Add induced C5 cuts first, then dynamically separate any violated odd cycle
    c5s = _find_induced_c5(n, adj)
    for cyc in c5s:
        row = [0.0] * n
        for v in cyc:
            row[v] = 1.0
        rows.append(row)
        rhs.append(2.0)

    cuts_added = 0
    while True:
        res_odd = linprog(c_obj, A_ub=np.array(rows), b_ub=np.array(rhs), bounds=bounds, method="highs")
        if not res_odd.success:
            raise RuntimeError(f"Odd-cycle LP failed: {res_odd.message}")
        viol = _separate_violated_odd_cycle(n, adj, res_odd.x)
        if viol is None:
            alpha_odd = float(-res_odd.fun)
            break
        row = [0.0] * n
        for v in viol:
            row[v] = 1.0
        rows.append(row)
        rhs.append((len(viol) - 1) / 2.0)
        cuts_added += 1

    return LPRelaxationReport(
        alpha_clique_lp=alpha_clique,
        alpha_odd_cycle_lp=alpha_odd,
        n_triangles=len(tris),
        n_c5=len(c5s),
        n_odd_cycle_cuts_added=cuts_added,
        clique_dual_sum=alpha_clique,
    )


def compute_transfer_matrix(
    block_n: int,
    internal_edges: Iterable[Tuple[int, int]],
    output_ports: Sequence[int],
    interface_edges: Iterable[Tuple[int, int]],
    num_input_ports: int,
) -> list[list[int]]:
    """Compute exact 2^p x 2^q max-plus transfer matrix T[u_mask][v_mask].

    - `internal_edges`: edges within block vertices 0..block_n-1.
    - `output_ports`: indices in 0..block_n-1 whose occupancy defines column mask v_mask
      (bit j corresponds to output_ports[j]).
    - `interface_edges`: pairs (prev_port_idx, block_vertex) where prev_port_idx in 0..num_input_ports-1
      and block_vertex in 0..block_n-1.
    """
    n_in = 1 << num_input_ports
    n_out = 1 << len(output_ports)
    int_edges = _canon_edges(internal_edges)
    if_list = list(interface_edges)
    out_ports = list(output_ports)

    # Pre-solve via exact CP-SAT (or brute force when block_n <= 18)
    T = [[NEG_INF for _ in range(n_out)] for _ in range(n_in)]
    if block_n <= 18:
        adj_mask = [0] * block_n
        for a, b in int_edges:
            adj_mask[a] |= 1 << b
            adj_mask[b] |= 1 << a

        # Forbidden block vertices per input mask
        forbid_by_u = [0] * n_in
        for u_mask in range(n_in):
            f = 0
            for pin, bv in if_list:
                if (u_mask >> pin) & 1:
                    f |= 1 << bv
            forbid_by_u[u_mask] = f

        # Enumerate all internal independent sets once via DFS
        isets: list[Tuple[int, int, int]] = []  # (mask, size, out_mask)
        out_bit = {v: i for i, v in enumerate(out_ports)}

        def dfs(idx: int, mask: int, banned: int, sz: int, om: int) -> None:
            if idx == block_n:
                isets.append((mask, sz, om))
                return
            dfs(idx + 1, mask, banned, sz, om)
            if not ((banned >> idx) & 1):
                nom = om | (1 << out_bit[idx]) if idx in out_bit else om
                dfs(idx + 1, mask | (1 << idx), banned | adj_mask[idx], sz + 1, nom)

        dfs(0, 0, 0, 0, 0)
        for u_mask in range(n_in):
            forb = forbid_by_u[u_mask]
            row = T[u_mask]
            for mask, sz, om in isets:
                if (mask & forb) == 0 and sz > row[om]:
                    row[om] = sz
        return T

    # Fallback CP-SAT for larger blocks
    for u_mask in range(n_in):
        forb = {bv for pin, bv in if_list if (u_mask >> pin) & 1}
        for v_mask in range(n_out):
            model = cp_model.CpModel()
            x = [model.NewBoolVar(f"x_{i}") for i in range(block_n)]
            for a, b in int_edges:
                model.Add(x[a] + x[b] <= 1)
            for bv in forb:
                model.Add(x[bv] == 0)
            for j, ov in enumerate(out_ports):
                model.Add(x[ov] == ((v_mask >> j) & 1))
            model.Maximize(sum(x))
            solver = cp_model.CpSolver()
            status = solver.Solve(model)
            if status == cp_model.OPTIMAL:
                T[u_mask][v_mask] = int(round(solver.ObjectiveValue()))
    return T


def max_plus_matmul(A: Sequence[Sequence[int]], B: Sequence[Sequence[int]]) -> list[list[int]]:
    m = len(A)
    k = len(B)
    n = len(B[0])
    C = [[NEG_INF for _ in range(n)] for _ in range(m)]
    for i in range(m):
        for j in range(n):
            best = NEG_INF
            for r in range(k):
                if A[i][r] > NEG_INF // 2 and B[r][j] > NEG_INF // 2:
                    val = A[i][r] + B[r][j]
                    if val > best:
                        best = val
            C[i][j] = best
    return C


def karp_max_cycle_mean(T: Sequence[Sequence[int]]) -> Fraction:
    """Compute exact maximum cycle mean lambda(T) via Karp's theorem."""
    n = len(T)
    # dp[k][v] = max weight of a walk of length k ending at v (from any start)
    dp = [[NEG_INF] * n for _ in range(n + 1)]
    for v in range(n):
        dp[0][v] = 0
    for k in range(1, n + 1):
        for u in range(n):
            if dp[k - 1][u] <= NEG_INF // 2:
                continue
            for v in range(n):
                if T[u][v] > NEG_INF // 2:
                    val = dp[k - 1][u] + T[u][v]
                    if val > dp[k][v]:
                        dp[k][v] = val

    best: Optional[Fraction] = None
    for v in range(n):
        if dp[n][v] <= NEG_INF // 2:
            continue
        min_over_k: Optional[Fraction] = None
        for k in range(n):
            if dp[k][v] > NEG_INF // 2:
                ratio = Fraction(dp[n][v] - dp[k][v], n - k)
                if min_over_k is None or ratio < min_over_k:
                    min_over_k = ratio
        if min_over_k is not None:
            if best is None or min_over_k > best:
                best = min_over_k
    if best is None:
        raise ValueError("Transfer matrix has no directed cycle")
    return best


def ring_alpha_from_transfers(T_list: Sequence[Sequence[Sequence[int]]]) -> int:
    """Exact max-plus trace tr(T_1 * T_2 * ... * T_k) = alpha(C_k)."""
    acc = [list(row) for row in T_list[0]]
    for T in T_list[1:]:
        acc = max_plus_matmul(acc, T)
    return max(acc[i][i] for i in range(len(acc)))


def open_chain_alpha_from_transfers(T_list: Sequence[Sequence[Sequence[int]]]) -> int:
    """Exact open-chain alpha(O_k) with unconstrained free initial interface (u_mask = 0)."""
    acc = [list(row) for row in T_list[0]]
    for T in T_list[1:]:
        acc = max_plus_matmul(acc, T)
    return max(acc[0])


def solve_ring_proper_deletion_dp(
    block_n: int,
    internal_edges: Iterable[Tuple[int, int]],
    output_ports: Tuple[int, int],
    interface_edges_same: Sequence[Tuple[int, int]],
    orientation_word: Sequence[int],
) -> ProperDeletionResult:
    """Exact O(k) transfer-matrix DP for mu*(C_k) on a 2-port closed block ring.

    Each of the two interface ports (q_prev, p_prev) has a 3-ary state:
      0 = not in S and not yet covered in predecessor block
      1 = not in S, already covered in predecessor block
      2 = in S (hence already covered)
    Giving 9 boundary states x 2 flags (has_uncovered_vertex in {0, 1}) = 18 DP states.
    Every vertex of the k*block_n ring is charged exactly once: block i charges its
    (block_n - 2) non-output vertices plus the 2 finalized predecessor ports (q_prev, p_prev).
    Uses exact rational Dinkelbach iteration on the 18-state max-plus ring trace.
    """
    if block_n > 18:
        raise ValueError("DP enumerator expects block_n <= 18")
    q_out, p_out = output_ports
    if q_out == p_out:
        raise ValueError(f"solve_ring_proper_deletion_dp requires distinct output_ports, got {output_ports}")
    out_set = {q_out, p_out}
    for _, bv in interface_edges_same:
        if bv in out_set:
            raise ValueError(
                f"solve_ring_proper_deletion_dp requires interface edges to avoid output_ports {output_ports}, got target {bv}"
            )
    int_edges = _canon_edges(internal_edges)
    adj_mask = [0] * block_n
    for a, b in int_edges:
        adj_mask[a] |= 1 << b
        adj_mask[b] |= 1 << a

    non_out = [v for v in range(block_n) if v != q_out and v != p_out]

    # Enumerate all internal independent sets of the block once
    isets: list[Tuple[int, int]] = []  # (mask, size)

    def dfs(idx: int, mask: int, banned: int, sz: int) -> None:
        if idx == block_n:
            isets.append((mask, sz))
            return
        dfs(idx + 1, mask, banned, sz)
        if not ((banned >> idx) & 1):
            dfs(idx + 1, mask | (1 << idx), banned | adj_mask[idx], sz + 1)

    dfs(0, 0, 0, 0)

    # Precompute valid transitions per orientation (0 = same, 1 = opp)
    # State encoding: s = 3 * sq + sp in 0..8
    def build_transitions(flipped: int):
        if_edges = (
            [(1 - pin, bv) for pin, bv in interface_edges_same]
            if flipped
            else list(interface_edges_same)
        )
        port_nb = [0, 0]
        for pin, bv in if_edges:
            port_nb[pin] |= 1 << bv

        # transitions[s_in] = list of (s_out, sz_S, delta_U, mask)
        # Keep Pareto-undominated (sz_S, delta_U) per (s_in, s_out)
        by_pair: Dict[Tuple[int, int], Dict[int, Tuple[int, int]]] = {}
        for sq in range(3):
            for sp in range(3):
                s_in = 3 * sq + sp
                forb = (port_nb[0] if sq == 2 else 0) | (port_nb[1] if sp == 2 else 0)
                for mask, sz in isets:
                    if mask & forb:
                        continue
                    # Compute outgoing state for (q_out, p_out)
                    tq = 2 if ((mask >> q_out) & 1) else (1 if (mask & adj_mask[q_out]) else 0)
                    tp = 2 if ((mask >> p_out) & 1) else (1 if (mask & adj_mask[p_out]) else 0)
                    s_out = 3 * tq + tp

                    # Compute covered vertices charged to this block:
                    # 1. Predecessor ports q_prev, p_prev
                    cov_q_prev = 1 if (sq >= 1 or (mask & port_nb[0])) else 0
                    cov_p_prev = 1 if (sp >= 1 or (mask & port_nb[1])) else 0
                    # 2. Internal non-output vertices
                    cov_int = 0
                    for v in non_out:
                        in_s = (mask >> v) & 1
                        nb_int = mask & adj_mask[v]
                        nb_q = (sq == 2) and ((port_nb[0] >> v) & 1)
                        nb_p = (sp == 2) and ((port_nb[1] >> v) & 1)
                        if in_s or nb_int or nb_q or nb_p:
                            cov_int += 1
                    delta_u = cov_q_prev + cov_p_prev + cov_int

                    key = (s_in, s_out)
                    bucket = by_pair.setdefault(key, {})
                    # For a fixed delta_u, only max sz matters
                    prev = bucket.get(delta_u)
                    if prev is None or sz > prev[0]:
                        bucket[delta_u] = (sz, mask)

        trans: list[list[Tuple[int, int, int, int]]] = [[] for _ in range(9)]
        for (s_in, s_out), bucket in by_pair.items():
            for delta_u, (sz, mask) in bucket.items():
                trans[s_in].append((s_out, sz, delta_u, mask))
        return trans

    trans_by_ori = [build_transitions(0), build_transitions(1)]
    k = len(orientation_word)

    def solve_weighted(p: int, q: int) -> Tuple[int, list[int]]:
        """Maximize q*|S| - p*|S u N(S)| s.t. |S u N(S)| <= k*block_n - 1 (uncov flag == 1)."""
        best_val = NEG_INF
        best_masks: list[int] = []

        # Fix starting state s0 in 0..8 and run k-step DP over (state, uncov_flag)
        for s0 in range(9):
            dp = [[NEG_INF, NEG_INF] for _ in range(9)]
            parent: list[list[list[Optional[Tuple[int, int, int]]]]] = [
                [[None, None] for _ in range(9)] for _ in range(k)
            ]
            dp[s0][0] = 0

            for step in range(k):
                ori = orientation_word[step]
                trans = trans_by_ori[ori]
                ndp = [[NEG_INF, NEG_INF] for _ in range(9)]
                for s_in in range(9):
                    for unc in (0, 1):
                        cur = dp[s_in][unc]
                        if cur <= NEG_INF // 2:
                            continue
                        for s_out, sz, delta_u, mask in trans[s_in]:
                            nunc = 1 if (unc == 1 or delta_u < block_n) else 0
                            val = cur + q * sz - p * delta_u
                            if val > ndp[s_out][nunc]:
                                ndp[s_out][nunc] = val
                                parent[step][s_out][nunc] = (s_in, unc, mask)
                dp = ndp

            if dp[s0][1] > best_val:
                best_val = dp[s0][1]
                # Reconstruct masks
                masks = [0] * k
                cur_s, cur_u = s0, 1
                for step in range(k - 1, -1, -1):
                    info = parent[step][cur_s][cur_u]
                    assert info is not None
                    prev_s, prev_u, mask = info
                    masks[step] = mask
                    cur_s, cur_u = prev_s, prev_u
                best_masks = masks

        return best_val, best_masks

    # Build full adjacency for exact independent witness verification
    n_total = k * block_n
    full_edges: set[Tuple[int, int]] = set()
    for i in range(k):
        off = i * block_n
        for u, v in int_edges:
            full_edges.add((off + u, off + v))
        prev_off = ((i - 1) % k) * block_n
        prev_ports = (prev_off + q_out, prev_off + p_out)
        if_edges = (
            [(1 - pin, bv) for pin, bv in interface_edges_same]
            if orientation_word[i]
            else list(interface_edges_same)
        )
        for pin, bv in if_edges:
            a, b = prev_ports[pin], off + bv
            if a != b:
                full_edges.add((min(a, b), max(a, b)))
    adj_full = _adj_list(n_total, full_edges)

    # Initialize Dinkelbach from a genuine proper single-vertex witness (min-degree vertex)
    best_v = min(range(n_total), key=lambda v: len(adj_full[v]))
    if len(adj_full[best_v]) + 1 >= n_total:
        raise ValueError("Ring has no proper nonempty S u N(S) subset")
    best_s = [best_v]
    best_n = sorted(adj_full[best_v])
    best_ratio = Fraction(1, 1 + len(best_n))
    iters = 0
    while True:
        iters += 1
        p = best_ratio.numerator
        q = best_ratio.denominator
        obj, masks = solve_weighted(p, q)
        if obj <= 0:
            return ProperDeletionResult(
                mu_star=best_ratio,
                witness_s=best_s,
                witness_n=best_n,
                iterations=iters,
            )
        ws: list[int] = []
        for i, mask in enumerate(masks):
            off = i * block_n
            for v in range(block_n):
                if (mask >> v) & 1:
                    ws.append(off + v)
        ws_set = set(ws)
        for a, b in full_edges:
            if a in ws_set and b in ws_set:
                raise AssertionError(f"DP produced invalid independent set on edge ({a},{b})")
        wn = sorted({w for v in ws for w in adj_full[v]} - ws_set)
        assert len(ws) >= 1 and len(ws) + len(wn) <= n_total - 1
        new_ratio = Fraction(len(ws), len(ws) + len(wn))
        assert new_ratio > best_ratio
        best_ratio = new_ratio
        best_s = ws
        best_n = wn
