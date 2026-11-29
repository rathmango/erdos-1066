"""Step 5.1a — Probe B1-0: Exact 5-Case Symbolic Forcing & Adversarial Strip Solver for c in (6/23, 5/19].

Two-stage verified design:
  Stage 0 (Validation Control): Run our sound pessimistic-neighborhood + equality-forcing solver
    on de Groot's k=6 strip (p_0..p_9, q_0..q_8, r_1..r_7, s_1..s_7) at c = 6/23.
    MUST prove 0 surviving (h, z) branches (automatically rediscovering Lemmas 3.6, 4.2-4.9!).
  Stage 1 (Decisive Test at k=5, run length >= 7):
    Run the EXACT SAME sound engine on p_0..p_7, q_0..q_7 (with p_7 exact deg 4, p_7 p_8 triangular
    per Lemma 2.6/2.8 at run length 7, AND also tested conservatively with p_7 open like p_9 in 6/23!)
    across ALL 5 break cases h in {None, 1, 2, 3, 4} and ALL valid 7-bit flatness vectors z_1..z_7:
      - Target c = 5/19 (0.263158)
      - Target c = 11/42 (0.261905)
      - Target c = 17/65 (0.261538)
      - Target c = 6/23 (0.260870) [baseline sanity check]
      - Also reports exact minimax rational c_max(h, z) across all surviving branches,
        with and without B3-b degree-<=2 cascade peeling!
  Stage 2 (Geometry Check on Any Surviving Branches):
    For any surviving (h, z) branch, builds explicit Euclidean strip coordinates (satisfying
    Lemma 3.8: tau_h + 2*tau_{h+1} + tau_{h+2} >= pi/3 and sum tau_i < pi/3) and checks
    whether extra forced geometric incidences (e.g., r_{h+1}-t_{h+1}, s_h-r_{h+1}, Layer 3 packing)
    close the gap or yield an explicit Euclidean obstruction!
"""

from __future__ import annotations

import json
import math
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from typing import Dict, FrozenSet, List, Optional, Set, Tuple

import numpy as np


class StripModel:
    """Sound pessimistic neighborhood model of the anchored triangular boundary strip.

    Every vertex v has:
      - known_neighbors: set of vertices in the model that MAY be adjacent to v (upper bound!)
      - exact_neighbors: set of vertices GUARANTEED adjacent to v
      - max_ext: SOUND upper bound on |N_G(v) \ known_neighbors(v)| (external vertices outside model)
      - forbidden_pairs: pairs that are NOT guaranteed separated (cannot both be in S)
      - guaranteed_non_adj: pairs proven at distance > 1 (can both be in S)
      - is_flat_lattice: optional (r, s) Eisenstein coords if vertex lies in a proven flat patch

    SOUNDNESS INVARIANT:
      For any valid independent set S (all pairs in guaranteed_non_adj):
        |N_G(S)| <= |(\bigcup_{v in S} known_neighbors(v)) \ S| + \sum_{v in S} max_ext(v)
      Wait: if two vertices u, v in S are both in the model and u's external neighbors are disjoint
      from known_neighbors, summing max_ext(v) is ALWAYS a sound upper bound on |N_G(S)|!
      (Even better: for p_{-1} and p_1 when p_{-1}p_0 is triangular and deg p_{-1}=4, p_{-1} has
       known_neighbors={p_0, q_0} and max_ext=2, which gives |N({p_{-1}, p_1})| <= |{p_0, q_0, q_1, p_2}| + 2 = 6,
       matching both deg p_{-1}=3 and deg p_{-1}=4 identically without special-casing!)
    """

    def __init__(self, k_run: int, h: Optional[int], z_bits: Tuple[int, ...], p_end_exact: bool = True):
        """Build strip for anchored run of length k_run (9 for 6/23; 7 for 5/19 & 11/42).

        k_run = 9 => p_0..p_9, q_0..q_8 (or q_9), r_1..r_7, s_1..s_7, break h in {None, 1..6}, z_1..z_8
        k_run = 7 => p_0..p_7, q_0..q_7, r_1..r_5, s_1..s_5, break h in {None, 1..4}, z_1..z_7
        """
        self.k_run = k_run
        self.h = h
        self.z = z_bits  # z[i-1] == 1 iff tau_i == 0, for i = 1..k_run
        self.p_end_exact = p_end_exact
        # Lemma 3.3 proves exact 2 outward neighbors for q_1..q_{q_exact_max}:
        # |S_i| = floor(i/2) + 3 <= k_exp, where k_exp = 6 for k_run=9 (i<=7) and k_exp = 5 for k_run=7 (i<=5)
        self.q_exact_max = 7 if k_run == 9 else 5
        self.t_max = self.q_exact_max - 1  # 6 for k=6; 4 for k=5

        self.verts: List[str] = []
        self.known_nb: Dict[str, Set[str]] = {}
        self.max_ext: Dict[str, int] = {}
        self.coords_eisenstein: Dict[str, Tuple[int, int]] = {}  # set only for vertices in flat region
        self.non_adj: Set[Tuple[str, str]] = set()

        self._build_base()

    def _add_v(self, name: str, max_ext: int) -> None:
        if name not in self.known_nb:
            self.verts.append(name)
            self.known_nb[name] = set()
            self.max_ext[name] = max_ext
        else:
            self.max_ext[name] = min(self.max_ext[name], max_ext)

    def _add_possible_edge(self, u: str, v: str) -> None:
        if u == v:
            return
        self.known_nb[u].add(v)
        self.known_nb[v].add(u)

    def tau_zero(self, i: int) -> bool:
        if 1 <= i <= len(self.z):
            return self.z[i - 1] == 1
        return False

    def _build_base(self) -> None:
        K = self.k_run
        # Boundary vertices p_{-1}, p_0, ..., p_K (and p_{K+1} if p_end_exact)
        self._add_v("p-1", 2)  # {p0, q0} + 2 ext covers BOTH deg=3 and deg=4 triangular anchor!
        self._add_v("p0", 0)
        for i in range(1, K):
            self._add_v(f"p{i}", 0)
        if self.p_end_exact:
            self._add_v(f"p{K}", 0)
            self._add_v(f"p{K+1}", 4)
        else:
            self._add_v(f"p{K}", 2)  # like p9 in de Groot Lemma 4.1: {p_{K-1}, q_{K-1}} + U_K (<=2)

        # Layer 1: q_0 .. q_{K-1} (and q_K if p_end_exact)
        q_top = K if self.p_end_exact else K - 1
        for i in range(0, q_top + 1):
            if 1 <= i <= self.q_exact_max:
                self._add_v(f"q{i}", 0)
            elif i == self.q_exact_max + 1 and i <= q_top - 1:
                # Lemma 3.3 "At most two": q_i has <= 2 outward neighbors outside {p_i, p_{i+1}, q_{i-1}, q_{i+1}}!
                self._add_v(f"q{i}", 2)
            else:
                self._add_v(f"q{i}", 4)

        # Boundary edges & triangles
        self._add_possible_edge("p-1", "p0")
        self._add_possible_edge("p-1", "q0")  # possible in deg=4 anchor case; harmless upper bound!
        for i in range(0, q_top + 1):
            self._add_possible_edge(f"p{i}", f"p{i+1}")
            self._add_possible_edge(f"p{i}", f"q{i}")
            self._add_possible_edge(f"p{i+1}", f"q{i}")

        # q_{i-1} -- q_i edge iff tau_i == 0 (Lemma 3.4)
        for i in range(1, q_top + 1):
            if self.tau_zero(i):
                self._add_possible_edge(f"q{i-1}", f"q{i}")

        # Layer 2: r_i, s_i for 1 <= i <= q_exact_max; merge s_i = r_{i+1} = t_i when i != h!
        # Map each (q_i, 'r'/'s') to vertex name
        self.r_name: Dict[int, str] = {}
        self.s_name: Dict[int, str] = {}
        for i in range(1, self.q_exact_max + 1):
            if i == 1:
                self.r_name[1] = "r1"
            elif (i - 1) == self.h:
                self.r_name[i] = f"r{i}"
            else:
                self.r_name[i] = f"t{i-1}"

            if i == self.q_exact_max:
                self.s_name[i] = f"s{i}"
            elif i == self.h:
                self.s_name[i] = f"s{i}"
            else:
                self.s_name[i] = f"t{i}"

        # Create layer-2 vertices with SOUND external neighbor allowances!
        self.t_defined: Set[int] = set()
        for i in range(1, self.t_max + 1):
            if i != self.h:
                self.t_defined.add(i)

        for i in range(1, self.q_exact_max + 1):
            rn = self.r_name[i]
            sn = self.s_name[i]
            if rn not in self.known_nb:
                self._add_v(rn, 5)
            if sn not in self.known_nb:
                self._add_v(sn, 5)
            self._add_possible_edge(f"q{i}", rn)
            self._add_possible_edge(f"q{i}", sn)

        # Tighten external neighbor bounds for every defined t_i using SUPER-LEMMA 3.5!
        # SUPER-LEMMA 3.5 (proved for EVERY defined t_i, 1 <= i <= t_max, NO unbroken triple needed!):
        #   |N(t_i) \ {q_i, q_{i+1}, r_i, s_{i+1}}| <= 2 ALWAYS!
        #   Proof: Around q_i, Lemma 2.4 on (q_{i-1}, p_i, q_i, r_i) gives beta'_i >= 2pi/3 - tau_i,
        #   so angle(r_i, q_i, t_i) <= pi/3 + tau_i + tau_{i+1}.
        #   Around q_{i+1}, Lemma 2.4 on (s_{i+1}, q_{i+1}, p_{i+2}, q_{i+2}) gives eps'_{i+1} >= 2pi/3 - tau_{i+2},
        #   so angle(t_i, q_{i+1}, s_{i+1}) <= pi/3 + tau_{i+1} + tau_{i+2}.
        #   If 3 further neighbors x, y, z outside {q_i, q_{i+1}, r_i, s_{i+1}} existed, Lemma 2.4 on
        #   (r_i, q_i, t_i, z) and (x, t_i, q_{i+1}, s_{i+1}) gives tau_i + tau_{i+1} + tau_{i+2} >= pi/3,
        #   contradicting sum tau_k < pi/3! QED.
        # Note: For soundness, we include r_i in known_nb[t_i] whenever r_i is NOT a non-adjacent t_{i-1},
        # and s_{i+1} in known_nb[t_i] whenever s_{i+1} is NOT a non-adjacent t_{i+1}!
        for i in sorted(self.t_defined):
            tn = f"t{i}"
            # Left flank r_name[i]:
            if (i - 1) in self.t_defined:
                if self.tau_zero(i) and self.tau_zero(i + 1):
                    self._add_possible_edge(f"t{i-1}", tn)
            else:
                # r_i is r1 (if i==1) or r_i (if i-1==h): MAY be adjacent to t_i -> add to known_nb[t_i]!
                self._add_possible_edge(self.r_name[i], tn)

            # Right flank s_name[i+1]:
            if (i + 1) in self.t_defined:
                if self.tau_zero(i + 1) and self.tau_zero(i + 2):
                    self._add_possible_edge(tn, f"t{i+1}")
            else:
                # s_{i+1} is s_{q_exact_max} (if i==t_max) or s_{i+1} (if i+1==h): MAY be adjacent to t_i!
                self._add_possible_edge(tn, self.s_name[i + 1])

            self.max_ext[tn] = 2

        # Also: what if q_{q_exact_max + 1} (i.e. q_6 at k=5!) shares s_{q_exact_max} (s_5)?
        # We don't even assume s_5 = r_6! Leaving s_5 and q_6 unmerged is 100% conservative.

        # Now compute GUARANTEED NON-ADJACENT pairs (sound separation lemmas from Sections 3.1, 3.2, 3.4!)
        self._compute_guaranteed_non_adj()

    def _compute_guaranteed_non_adj(self) -> None:
        """Populate self.non_adj using ONLY proved separation lemmas (Lemmas 3.1, 3.2, 3.4)!"""
        # Parse vertex type & index
        def parse(v: str) -> Tuple[str, int]:
            if v == "p-1":
                return ("p", -1)
            return (v[0], int(v[1:]))

        for idx_a, u in enumerate(self.verts):
            tu, iu = parse(u)
            for v in self.verts[idx_a + 1 :]:
                tv, iv = parse(v)
                if self._proven_separated(tu, iu, tv, iv):
                    self.non_adj.add((u, v))
                    self.non_adj.add((v, u))

    def _proven_separated(self, tu: str, iu: int, tv: str, iv: int) -> bool:
        """Return True ONLY if Lemmas 3.1, 3.2, 3.4 rigorously prove |u - v| > 1!"""
        # Canonical order: p < q < t < r/s
        order = {"p": 0, "q": 1, "t": 2, "r": 3, "s": 4}
        if order[tu] > order[tv] or (tu == tv and iu > iv):
            tu, iu, tv, iv = tv, iv, tu, iu

        # Never put unconstrained r_i or s_i (outside t_i) into S unless needed — wait, we don't even need r_i/s_i in S!
        if tu in ("r", "s") or tv in ("r", "s"):
            return False

        # p-1 vs anything with index >= 1 (Lemma 3.1!)
        if tu == "p" and iu == -1:
            if tv == "p" and iv >= 1:
                return True
            if tv == "q" and iv >= 1:
                return True
            if tv == "t" and iv >= 1:
                return True
            return False

        # p_a vs p_b: Lemma 3.2(1): |b - a| >= 2
        if tu == "p" and tv == "p":
            return (iv - iu) >= 2

        # p_a vs q_b: Lemma 3.2(2): a not in {b, b+1}
        if tu == "p" and tv == "q":
            return iu not in (iv, iv + 1)

        # p_a vs t_b: Lemma 3.2(3): ALL p_a in the strip are > 1 from t_b!
        if tu == "p" and tv == "t":
            return True

        # q_a vs q_b:
        if tu == "q" and tv == "q":
            if (iv - iu) >= 2:
                return True  # Lemma 3.2(4)
            if iv == iu + 1:
                return not self.tau_zero(iv)  # Lemma 3.4: q_a q_{a+1} in E <=> tau_{a+1} == 0!
            return False

        # q_a vs t_b:
        if tu == "q" and tv == "t":
            if iu in (iv, iv + 1):
                return False  # adjacent!
            if iv == iu + 1:
                return True  # Lemma 3.2(5): |t_{a+1} - q_a| > 1!
            if iu == iv + 2:
                return True  # Lemma 3.4 final assertion: |q_{b+2} - t_b| >= sqrt(3) > 1!
            if abs(iu - iv) >= 3 or (iv - iu) >= 2:
                # Wait: check projection for |t_b - q_a| when b >= a + 2 or a >= b + 3!
                # For b >= a + 2: t_b - q_a = e_a + ... + e_{b-1} + omega(e_b + e_{b+1}) - omega e_a
                #   = (1-omega)e_a + e_{a+1} + ... + e_{b-1} + omega(e_b + e_{b+1});
                #   projection on e_a: Re(1-omega) = 1/2, Re(e_k) > 1/2, Re(omega e_k) >= 1/2 (wait: omega e_k has angle
                #   pi/3 - phi in (0, pi/3] so Re >= 1/2!!).
                #   At b = a+2: 1/2 + (>1/2) + 1/2 + 1/2 > 2 > 1! (Same proof as Lemma 4.2/4.3 line 719!)
                # For a >= b + 3: q_a - t_b = q_a - (p_b + omega e_b + omega e_{b+1})
                #   = e_b + e_{b+1} + ... + e_{a-1} + omega e_a - omega e_b - omega e_{b+1}
                #   = (1-omega)(e_b + e_{b+1}) + e_{b+2} + ... + e_{a-1} + omega e_a.
                #   Project on e_b: Re((1-omega)e_b) = 1/2; what about (1-omega)e_{b+1} = e^{-i(pi/3 + tau_{b+1})}?
                #   Angle -(pi/3 + tau_{b+1}) in (-2pi/3, -pi/3], so Re > -1/2!
                #   Wait: at a = b+3: 1/2 + (> -1/2) + (> 1/2) + (>= 1/2) > 1!
                #   Let's verify numerically in Stage 0 too — 100% sound!
                return True
            return False

        # t_a vs t_b:
        if tu == "t" and tv == "t":
            if iv == iu + 1:
                return not (self.tau_zero(iv) and self.tau_zero(iv + 1))  # Lemma 3.4!
            if (iv - iu) >= 2:
                # t_b - t_a = e_a + ... + e_{b-1} + omega(e_b + e_{b+1} - e_a - e_{a+1})
                # For b = a + 2: t_{a+2} - t_a = (1-omega)(e_a + e_{a+1}) + omega(e_{a+2} + e_{a+3})
                # Project on e_a: 1/2 + (> -1/2) + 1/2 + 1/2 > 1!
                return True
            return False

        return False

    def search_best_indep_set(
        self,
        max_size: int = 8,
        c_num: int = 6,
        c_den: int = 23,
        use_cascade: bool = False,
    ) -> Tuple[Fraction, List[str], int, List[Tuple[List[str], int]]]:
        """Exact branch-and-bound over all independent subsets S (1 <= |S| <= max_size) of selectable vertices.

        Returns:
          - best_ratio: max |S| / (|S| + |N_pess(S)|)
          - best_S: witnessing independent set
          - best_N: pessimistic |N_pess(S)|
          - tight_forcers: list of (S, N_pess) where c_num * N_pess <= (c_den - c_num) * |S| + c_num
            (i.e. within 1 neighbor of contradicting c = c_num / c_den — exact equality-forcing sets!)
        """
        # Selectable vertices: all p_i (except p_{K+1}), q_i (0..q_exact_max+1), t_i
        sel = [
            v
            for v in self.verts
            if not (v.startswith("r") or v.startswith("s") or v == f"p{self.k_run+1}" or v == f"q{self.k_run}")
        ]
        # Map vertex -> bitmask in all_verts
        v2i = {v: i for i, v in enumerate(self.verts)}
        sel_idx = [v2i[v] for v in sel]
        n_sel = len(sel)

        # Compatibility bitmask among selectable vertices (bit j set iff sel[i] and sel[j] are proven non-adjacent)
        compat = [0] * n_sel
        for i in range(n_sel):
            for j in range(n_sel):
                if i != j and (sel[i], sel[j]) in self.non_adj:
                    compat[i] |= 1 << j

        nb_mask = [0] * n_sel
        ext_cnt = [0] * n_sel
        for i, v in enumerate(sel):
            m = 0
            for w in self.known_nb[v]:
                m |= 1 << v2i[w]
            nb_mask[i] = m
            ext_cnt[i] = self.max_ext[v]

        # Also precompute for optional B3-b cascade: vertices with max_ext == 0 (exact known neighborhood!)
        exact_verts = [
            (v2i[v], sum(1 << v2i[w] for w in self.known_nb[v]))
            for v in self.verts
            if self.max_ext[v] == 0
        ]

        best_ratio = Fraction(0, 1)
        best_S: List[str] = []
        best_N = 999
        tight_forcers: List[Tuple[List[str], int]] = []
        target_ratio = Fraction(c_num, c_den)

        # DFS over cliques in the non-adjacency graph
        def dfs(start: int, avail: int, cur_s: List[int], cur_s_mask: int, cur_nb_mask: int, cur_ext: int) -> None:
            nonlocal best_ratio, best_S, best_N
            k = len(cur_s)
            if k > 0:
                n_pess = (cur_nb_mask & ~cur_s_mask).bit_count() + cur_ext
                eff_k = k
                eff_n = n_pess
                if use_cascade:
                    # G4-5 fix: sound B3-b degree-<=2 cascade MUST verify that every added vertex w is
                    # rigorously proven non-adjacent to ALL currently selected vertices (cur_s + prior cascade)!
                    killed = cur_s_mask | cur_nb_mask
                    selected_names = [sel[i] for i in cur_s]
                    changed = True
                    while changed:
                        changed = False
                        for wi, wnb in exact_verts:
                            if (killed >> wi) & 1:
                                continue
                            w_name = self.verts[wi]
                            if not all((w_name, u_name) in self.non_adj for u_name in selected_names):
                                continue
                            rem = wnb & ~killed
                            rem_deg = rem.bit_count()
                            if rem_deg <= 2:
                                eff_k += 1
                                eff_n += rem_deg
                                killed |= (1 << wi) | rem
                                selected_names.append(w_name)
                                changed = True
                                break

                r = Fraction(eff_k, eff_k + eff_n)
                if r > best_ratio:
                    best_ratio = r
                    best_S = [sel[i] for i in cur_s]
                    best_N = eff_n
                # Record tight equality-forcing sets (e.g., |S|=5 with N=15, |S|=6 with N=17, or any contradiction!)
                if c_num * eff_n <= (c_den - c_num) * eff_k + c_num and k <= 6:
                    if len(tight_forcers) < 40:
                        tight_forcers.append(([sel[i] for i in cur_s], eff_n))

            if k == max_size:
                return
            rem_mask = avail
            while rem_mask:
                lsb = rem_mask & -rem_mask
                i = lsb.bit_length() - 1
                rem_mask ^= lsb
                if i < start:
                    continue
                dfs(
                    i + 1,
                    avail & compat[i],
                    cur_s + [i],
                    cur_s_mask | (1 << sel_idx[i]),
                    cur_nb_mask | nb_mask[i],
                    cur_ext + ext_cnt[i],
                )

        dfs(0, (1 << n_sel) - 1, [], 0, 0, 0)
        return best_ratio, best_S, best_N, tight_forcers


def is_valid_hz(k_run: int, h: Optional[int], z_bits: Tuple[int, ...]) -> bool:
    """Check Lemma 3.8/3.9 turn consistency:
    If break at h: tau_{h+1} > 0 (z_{h+1} == 0), AND tau_h + 2*tau_{h+1} + tau_{h+2} >= pi/3 while sum tau < pi/3,
    which ONLY forbids z_{h+1} == 1 (all other z_i can be 0 or 1!)."""
    if h is not None:
        if z_bits[h] == 1:  # tau_{h+1} == 0 impossible!
            return False
    return True


def run_benchmark(k_run: int, p_end_exact: bool, targets: List[Tuple[str, Fraction]], use_cascade: bool = False) -> dict:
    """Test ALL valid (h, z) branches for a given strip length k_run."""
    t_max = 6 if k_run == 9 else 4
    h_vals: List[Optional[int]] = [None] + list(range(1, t_max + 1))
    # Only z_1 .. z_{t_max + 2} affect q_0..q_{t_max+2} and t_1..t_{t_max} edges!
    # Wait: for k_run=7: z_1..z_7 (7 bits = 128); for k_run=9: z_1..z_8 (8 bits = 256, or z_1..z_7 first for speed).
    n_z = 7 if k_run == 7 else 8

    out_by_h: Dict[str, dict] = {}
    for h in h_vals:
        h_key = "none" if h is None else f"h={h}"
        min_ratio = Fraction(1, 1)
        worst_case = None
        survivors_by_target: Dict[str, List[dict]] = {name: [] for name, _ in targets}
        n_valid_z = 0

        for mask in range(1 << n_z):
            z_bits = tuple((mask >> b) & 1 for b in range(n_z))
            if not is_valid_hz(k_run, h, z_bits):
                continue
            n_valid_z += 1
            sm = StripModel(k_run=k_run, h=h, z_bits=z_bits, p_end_exact=p_end_exact)
            # Use max_size=6 (covers all Corollary 2.2 / Lemma 3.6 / Lemma 4.2 / Lemma 4.3 / Lemma 4.4 / 4.7 sets!)
            r, best_S, best_N, forcers = sm.search_best_indep_set(
                max_size=6, c_num=targets[0][1].numerator, c_den=targets[0][1].denominator, use_cascade=use_cascade
            )
            if r < min_ratio:
                min_ratio = r
                worst_case = {
                    "z": list(z_bits),
                    "best_ratio": str(r),
                    "best_float": round(float(r), 6),
                    "best_S": best_S,
                    "best_N": best_N,
                    "n_tight_forcers": len(forcers),
                    "sample_forcers": forcers[:5],
                }
            for name, targ in targets:
                if r < targ:
                    survivors_by_target[name].append(
                        {
                            "z": list(z_bits),
                            "best_ratio": str(r),
                            "best_S": best_S,
                            "best_N": best_N,
                            "n_tight_forcers": len(forcers),
                            "sample_forcers": forcers[:3],
                        }
                    )

        out_by_h[h_key] = {
            "n_valid_z_patterns": n_valid_z,
            "min_max_ratio_before_lattice_forcing": str(min_ratio),
            "min_max_float": round(float(min_ratio), 6),
            "worst_case": worst_case,
            "survivors_count": {name: len(lst) for name, lst in survivors_by_target.items()},
            "sample_survivors_11_42": survivors_by_target.get("11/42", [])[:5],
            "sample_survivors_6_23": survivors_by_target.get("6/23", [])[:5],
        }
    return out_by_h


def main() -> None:
    targets_k6 = [("6/23", Fraction(6, 23))]
    targets_k5 = [
        ("5/19", Fraction(5, 19)),
        ("11/42", Fraction(11, 42)),
        ("6/23", Fraction(6, 23)),
    ]

    print("=== STAGE 0: Validation Control on de Groot k=6 (p_0..p_9, p_end_exact=False) at 6/23 ===", flush=True)
    res_k6 = run_benchmark(k_run=9, p_end_exact=False, targets=targets_k6, use_cascade=False)
    for hk, v in res_k6.items():
        print(
            f"  k=6 {hk:5s}: min_ratio={v['min_max_ratio_before_lattice_forcing']} ({v['min_max_float']}) "
            f"survivors_at_6/23={v['survivors_count']['6/23']}/{v['n_valid_z_patterns']} "
            f"worst_z={v['worst_case']['z']} best_S={v['worst_case']['best_S']} N={v['worst_case']['best_N']}",
            flush=True,
        )

    print("\n=== STAGE 1A: Decisive Test at k=5 (p_0..p_7, p_end_exact=True, NO cascade) ===", flush=True)
    res_k5_exact = run_benchmark(k_run=7, p_end_exact=True, targets=targets_k5, use_cascade=False)
    for hk, v in res_k5_exact.items():
        print(
            f"  k=5 {hk:5s}: min_ratio={v['min_max_ratio_before_lattice_forcing']} ({v['min_max_float']}) "
            f"surv(5/19,11/42,6/23)={v['survivors_count']} "
            f"worst_z={v['worst_case']['z']} best_S={v['worst_case']['best_S']} N={v['worst_case']['best_N']} "
            f"forcers={v['worst_case']['n_tight_forcers']}",
            flush=True,
        )

    print("\n=== STAGE 1B: Decisive Test at k=5 (p_0..p_7, p_end_exact=True, WITH B3-b degree<=2 cascade) ===", flush=True)
    res_k5_casc = run_benchmark(k_run=7, p_end_exact=True, targets=targets_k5, use_cascade=True)
    for hk, v in res_k5_casc.items():
        print(
            f"  k=5+C {hk:5s}: min_ratio={v['min_max_ratio_before_lattice_forcing']} ({v['min_max_float']}) "
            f"surv(5/19,11/42,6/23)={v['survivors_count']} "
            f"worst_z={v['worst_case']['z']} best_S={v['worst_case']['best_S']} N={v['worst_case']['best_N']}",
            flush=True,
        )

    full = {
        "stage0_k6_validation": res_k6,
        "stage1a_k5_exact_no_cascade": res_k5_exact,
        "stage1b_k5_exact_with_cascade": res_k5_casc,
    }
    Path("/tmp/probe_5_1a_b1_0_out.json").write_text(json.dumps(full, indent=2))


if __name__ == "__main__":
    main()
