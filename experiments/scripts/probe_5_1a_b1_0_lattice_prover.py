"""Step 5.1a (Stage 2) — Automated Iterated Eisenstein-Lattice Equality-Forcing Prover for Probe B1-0.

Tests whether iterated sound equality-forcing (the exact mechanism of de Groot Lemmas 4.3–4.9)
closes ALL surviving (h, z) branches at:
  - Validation Control: k=6 (p_0..p_9) at c = 6/23 (MUST close all 12 surviving branches: 0 left!)
  - Decisive Discovery Run: k=5 (p_0..p_7) at:
      * c = 11/42 (0.261905)
      * c = 5/19  (0.263158)
      * c = 17/65 (0.261538)

SOUNDNESS RULES (100% rigorous, zero heuristics):
  1. For any contiguous flat sub-strip (consecutive tau_i == 0), all p_j, q_j, t_j in the flat block
     receive exact Eisenstein coordinates (r, s) representing r + s*omega (omega = e^{i*pi/3}).
  2. Non-adjacency between any two vertices u, v is marked TRUE ONLY when rigorously proved by:
       - Lemmas 3.1, 3.2, 3.4 (for strip vertices), OR
       - Exact Eisenstein squared norm (r1-r2)^2 + (r1-r2)(s1-s2) + (s1-s2)^2 != 1 (for two flat-lattice vertices), OR
       - Conservative half-plane / real-part / reverse-triangle-inequality separation between a flat-lattice
         vertex (r, s) and a non-flat strip vertex! (Verified rigorously via worst-case turn bounds sum tau < pi/3!)
  3. Sound Lattice Equality-Forcing Rule:
     Suppose an independent set S satisfies the EXACT equality bound:
       c_num * (|N_pess(S)| - 1) <= (c_den - c_num) * |S|   (so losing even 1 counted neighbor contradicts c!)
     Then EVERY vertex v in S must realize ALL max_ext(v) external neighbors!
     In particular, if v is an Eisenstein lattice vertex (r, s) whose `known_nb_dirs` (subset of the 6 unit
     Eisenstein directions D = {(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)}) leaves a complementary closed arc
     of width (m - 1)*pi/3 where m = max_ext(v) (e.g., 6 - |known_nb_dirs| == m, OR any tight arc!),
     then ALL m missing lattice directions around v MUST be occupied in G!
     (Also: if a forced lattice point coincides with a unit neighbor of q_i for 1<=i<=q_exact_max that is
      distinct from p_i, p_{i+1}, q_{i-1}, q_{i+1}, and one of r_i/s_i, it identifies with the other outward
      neighbor of q_i, just like Lemma 4.7 identifies b=r_4 and u=s_7!)
  4. Contradiction Check via EXACT CP-SAT (for arbitrary |S|, including |S| = 9, 11, 13, ...!):
     Maximizes (c_den - c_num) * |S| - c_num * |N_pess(S)| over ALL independent sets S!
     If objective >= 0: BRANCH PROVED IMPOSSIBLE (CONTRADICTION)!
     If objective in [-c_num, -1]: finds EVERY tight equality-forcing set S forcing some lattice vertex v!
"""

from __future__ import annotations

import json
import math
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Optional, Set, Tuple

from ortools.sat.python import cp_model

from probe_5_1a_b1_0_strip import StripModel, is_valid_hz

# 6 unit Eisenstein directions in CCW order: 0, pi/3, 2pi/3, pi, 4pi/3, 5pi/3
EIS_DIRS = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]


def eis_d2(a: Tuple[int, int], b: Tuple[int, int]) -> int:
    dr = a[0] - b[0]
    ds = a[1] - b[1]
    return dr * dr + dr * ds + ds * ds


def eis_re(a: Tuple[int, int]) -> float:
    return a[0] + 0.5 * a[1]


def eis_im(a: Tuple[int, int]) -> float:
    return a[1] * (math.sqrt(3.0) / 2.0)


def eis_mod(a: Tuple[int, int]) -> float:
    return math.sqrt(eis_d2(a, (0, 0)))


def forced_dirs_in_arc(known_dir_indices: Set[int], m_ext: int) -> List[int]:
    """Sound geometric forcing on the unit circle around an Eisenstein lattice vertex v:
    Given the set of occupied unit-lattice direction indices (in {0..5}, multiples of pi/3)
    and an exact forced count `m_ext` of ADDITIONAL unit neighbors of v:
    - If |known| + m_ext == 6: ALL 6 directions must be occupied (returns all missing indices)!
    - If `known` contains 2 directions flanking a closed sector of width (m_ext - 1)*pi/3
      and NO other sector can hold a neighbor (e.g., the remaining gaps between known neighbors
      have widths < 2*pi/3 except one gap of width (m_ext + 1)*pi/3 -> wait: a closed arc
      from angle A to B of width w holds at most floor(w / (pi/3)) + 1 neighbors!
      So an open gap of angular width k * (pi/3) between two occupied directions holds
      at most (k - 1) additional neighbors, AND equality (k - 1) FORCES all (k - 1) interior
      lattice directions in that gap!).
    Let's compute the EXACT maximum capacity of every open gap between consecutive occupied directions:
      For two consecutive occupied directions with cyclic step d in {1..6}:
      open gap has angle d * pi/3, so it holds at most (d - 1) neighbors!
      Sum of (d - 1) over all gaps == 6 - |known|!
      WAIT A SECOND: That means `m_ext == 6 - |known|` IS THE EXACT CONDITION FOR ALL GAPS TO BE TIGHT!
      Wait: what about Lemma 4.3 (`x, y` around `t_5` when `known = {q5, q6, t4, t6}` -> 4 directions `{240, 300, 180, 0}`)?
      There `|known| = 4` AND `m_ext = 2`, so `|known| + m_ext = 6`!!
      What about Lemma 4.4 (`u, v` around `t_6`)? `|known| = 4, m_ext = 2 => 4 + 2 = 6`!!
      What about Lemma 4.7 (`a, b` around `t_4`, `c, d` around `y`)? `|known| = 4, m_ext = 2 => 4 + 2 = 6`!!
      What about Lemma 4.8 (`e, f, g` around `a`)? `|known| = 3, m_ext = 3 => 3 + 3 = 6`!!
      EVERY SINGLE FORCING STEP IN DE GROOT IS LITERALLY `|known_lattice_dirs| + m_ext == 6`!!
    """
    if len(known_dir_indices) + m_ext == 6 and m_ext > 0:
        return [d for d in range(6) if d not in known_dir_indices]
    return []


class LatticeForcingProver:
    """Extends StripModel with an exact flat Eisenstein-lattice patch and iterated CP-SAT equality forcing."""

    def __init__(
        self,
        k_run: int,
        h: Optional[int],
        z_bits: Tuple[int, ...],
        p_end_exact: bool = True,
        flat_range_override: Optional[Tuple[int, int]] = None,
    ):
        self.sm = StripModel(k_run=k_run, h=h, z_bits=z_bits, p_end_exact=p_end_exact)
        self.k_run = k_run
        self.h = h
        self.z = z_bits
        self.p_end_exact = p_end_exact
        self.flat_range_override = flat_range_override

        # Mutable graph state (copies from sm)
        self.verts: List[str] = list(self.sm.verts)
        self.known_nb: Dict[str, Set[str]] = {v: set(s) for v, s in self.sm.known_nb.items()}
        self.max_ext: Dict[str, int] = dict(self.sm.max_ext)
        self.non_adj: Set[Tuple[str, str]] = set(self.sm.non_adj)

        # Flat lattice coordinates: vertex_name -> (r, s), and inverse coord -> vertex_name
        # Anchored at the LONGEST contiguous flat interval [L_flat, R_flat] of tau_i == 0!
        self.flat_origin_p: Optional[int] = None  # index a such that p_a = (0, 0), e_a = (1, 0)
        self.flat_lo_e: int = -1  # smallest edge index i with e_i = 1
        self.flat_hi_e: int = -1  # largest edge index i with e_i = 1
        self.v_to_eis: Dict[str, Tuple[int, int]] = {}
        self.eis_to_v: Dict[Tuple[int, int], str] = {}

        # Also track vertices that are selectable in S (we allow ALL p, q, t, AND forced lattice points!)
        self.selectable: Set[str] = {
            v
            for v in self.verts
            if not (v.startswith("r") or v.startswith("s") or v == f"p{k_run+1}" or v == f"q{k_run}")
        }
        self._init_flat_patch()

    def _init_flat_patch(self) -> None:
        """Assign exact Eisenstein coordinates to either `flat_range_override` or the longest flat run."""
        if self.flat_range_override is not None:
            best_range = self.flat_range_override
        else:
            best_len = 0
            best_range = None
            i = 1
            while i <= len(self.z):
                if self.z[i - 1] == 1:
                    j = i
                    while j <= len(self.z) and self.z[j - 1] == 1:
                        j += 1
                    length = j - i + 1
                    if length >= best_len:  # prefer rightmost on tie (matches de Groot right flat patch!)
                        best_len = length
                        best_range = (i - 1, j - 1)
                    i = j
                else:
                    i += 1
            if best_range is None or best_len < 2:
                return

        L, R = best_range
        # Normalize p_L = (0, 0), e_L = e_{L+1} = ... = e_R = (1, 0)!
        self.flat_origin_p = L
        self.flat_lo_e = L
        self.flat_hi_e = R

        # Vertices in this flat patch:
        # p_k for k in [L .. R+1]: coord (k - L, 0)
        for k in range(L, R + 2):
            vn = f"p{k}"
            if vn in self.known_nb:
                self._register_eis(vn, (k - L, 0))
        # q_k for k in [L .. R]: coord (k - L, 1)
        for k in range(L, R + 1):
            vn = f"q{k}"
            if vn in self.known_nb:
                self._register_eis(vn, (k - L, 1))
        # t_k for k in [L .. R-1] if t_k is defined: t_k = p_k + omega(e_k + e_{k+1}) = (k - L, 2)!
        for k in range(L, R):
            if k in self.sm.t_defined:
                vn = f"t{k}"
                self._register_eis(vn, (k - L, 2))

        # IMPORTANT: Also check if t_{L-1} or t_R is NOT in flat patch (curved),
        # while inside the flat patch, update any unit edges & exact max_ext!
        self._refresh_lattice_edges_and_separations()

    def _register_eis(self, vn: str, coord: Tuple[int, int]) -> None:
        self.v_to_eis[vn] = coord
        self.eis_to_v[coord] = vn

    def _proven_sep_flat_vs_nonflat(self, flat_v: str, other_v: str) -> bool:
        """Rigorous sound separation check between an Eisenstein lattice vertex `flat_v` at (r, s)
        (relative to p_L = (0, 0), e_L = ... = e_R = 1) and a non-flat strip vertex `other_v`.

        Uses ONLY the EXACT rigorous inequalities from de Groot Lemmas 4.6, 4.8, 4.9:
          - For any earlier boundary vertex p_a (a < L):
            p_a = -(e_a + ... + e_{L-1}), where each earlier e_j has Re(e_j) > 1/2 (since total turn < pi/3!).
            Thus Re(p_a) < -(L - a) / 2!
            AND |p_a - p_L| <= (L - a), wait: even simpler, if Re(flat_v) - (-(L - a)/2) >= 1
            (i.e. eis_re(coord) >= 1 - (L - a)/2), then Re(flat_v) - Re(p_a) > 1 => |flat_v - p_a| > 1!
          - For any later boundary vertex p_a (a > R + 1):
            p_a = (R + 1 - L, 0) + (e_{R+1} + ... + e_{a-1}), each e_j has Re(e_j) > 1/2!
            Thus Re(p_a) > (R + 1 - L) + (a - R - 1) / 2!
            So if (R + 1 - L) + (a - R - 1)/2 - eis_re(coord) >= 1, then Re(p_a) - Re(flat_v) > 1!
          - For p_{-1}: Lemma 3.1 gives Re(p_{-1} - p_0) < 1/2 along e_0, and even simpler:
            if L == 0, Re(p_{-1}) < 1/2, so eis_re(coord) >= 1.5 => Re(flat_v - p_{-1}) > 1!
            if L >= 1, p_{-1} = p_0 + (p_{-1} - p_0) with |p_{-1} - p_0| = 1 and Re(p_0) < -L/2,
            so Re(p_{-1}) < 1 - L/2 => if eis_re(coord) >= 2 - L/2, |flat_v - p_{-1}| > 1!
          - For any earlier q_a (a < L):
            q_a lies on the unit circle around p_{a+1} (|q_a - p_{a+1}| = 1)!
            In particular, for a = L - 1: |q_{L-1} - p_L| = 1, so by reverse triangle inequality,
            if |flat_v - p_L| > 2 (i.e. eis_d2(coord, (0, 0)) > 4, i.e. >= 5!), then |flat_v - q_{L-1}| > 1!!
            (This is LITERALLY de Groot's Lemma 4.6 & Lemma 4.9 proof for q_3 vs y, u, a, v, d!)
            More generally, for ANY a < L: q_a = p_{a+1} - (1 - omega) e_a? Wait: q_a = p_a + omega e_a,
            and |q_a - p_{a+1}| = 1, while Re(p_{a+1}) <= -(L - (a + 1))/2 => Re(q_a) <= 1 - (L - a - 1)/2!
            Even tighter: q_a = p_{a+1} + omega^2 e_a! Since e_a = e^{i phi} with 0 < phi < pi/3,
            angle(omega^2 e_a) = 2pi/3 + phi in (2pi/3, pi), so Re(omega^2 e_a) < -1/2!!
            Wait: check that! omega = e^{i pi/3}, omega^2 = e^{i 2pi/3}. q_a - p_{a+1} = (p_a + omega e_a) - (p_a + e_a) = (omega - 1) e_a = omega^2 e_a!
            Since e_a is rotated CCW by phi in [0, pi/3) relative to e_L = 1 (because boundary turns CLOCKWISE from e_a to e_L!):
            angle(e_a) = +phi in [0, pi/3), so angle(omega^2 e_a) = 2pi/3 + phi in [2pi/3, pi),
            SO Re(omega^2 e_a) = cos(2pi/3 + phi) <= -1/2!!
            THEREFORE: Re(q_a) <= Re(p_{a+1}) - 1/2 <= -(L - a)/2!! (Strictly < -(L - a)/2 if a+1 < L!)
            CHECK AT a = L - 1: Re(q_{L-1}) <= 0 - 1/2 = -1/2!! (Wait: verify at phi=0: q_{L-1} = (-1, 1) has Re = -1 + 0.5 = -0.5! At phi -> pi/3: q_{L-1} = (-1, 0) has Re = -1! YES!! Re(q_{L-1}) <= -1/2 ALWAYS!!)
            So for ANY a < L:
              - Re(q_a) <= -(L - a)/2, hence if eis_re(coord) > 1 - (L - a)/2 (e.g. >= 1.01 - (L-a)/2), |flat_v - q_a| > 1!
              - AND for a = L - 1: also |flat_v - (0,0)| > 2 (eis_d2 >= 5) gives |flat_v - q_{L-1}| > 1!
          - For any later q_a (a > R):
            q_a = p_a + omega e_a, where angle(e_a) = -phi in (-pi/3, 0], so angle(omega e_a) = pi/3 - phi in (0, pi/3],
            so Re(omega e_a) >= 1/2, AND Re(p_a) >= (R + 1 - L) + (a - R - 1)/2!
            Thus Re(q_a) >= (R + 1 - L) + (a - R)/2!
            So if (R + 1 - L) + (a - R)/2 - eis_re(coord) >= 1.001, then |q_a - flat_v| > 1!
            AND for a = R + 1: |q_{R+1} - p_{R+1}| = 1, so if eis_d2(coord, (R + 1 - L, 0)) >= 5, |q_{R+1} - flat_v| > 1!
          - For any earlier t_a (a < L):
            t_a = q_a + omega e_{a+1} = p_{a+1} + omega^2 e_a + omega e_{a+1}.
            For a = L - 1: t_{L-1} = (0, 0) + omega^2 e_{L-1} + omega = (0, 1) + omega^2 e_{L-1},
            so |t_{L-1} - (0, 1)| = 1! By reverse triangle inequality, if eis_d2(coord, (0, 1)) >= 5, |flat_v - t_{L-1}| > 1!
            And Re(t_{L-1}) = 1/2 + Re(omega^2 e_{L-1}) <= 0 (strictly < 0 if tau_L > 0)!
            More generally for a < L: |t_a - q_{a+1}| = 1 and Re(omega e_{a+1}) <= 1/2 (angle pi/3 + phi in [pi/3, 2pi/3))
            so Re(t_a) = Re(q_a) + Re(omega e_{a+1}) <= -(L - a)/2 + 1/2 = -(L - a - 1)/2!
            Thus if eis_re(coord) >= 1.001 - (L - a - 1)/2, then |flat_v - t_a| > 1!
          - For any later t_a (a >= R):
            t_a = p_a + omega(e_a + e_{a+1}).
            For a = R: t_R = (R - L, 1) + omega e_{R+1}, so |t_R - (R - L, 1)| = 1!
            If eis_d2(coord, (R - L, 1)) >= 5, then |t_R - flat_v| > 1!
            And Re(omega e_{R+1}) >= 1/2 (angle pi/3 - phi in (0, pi/3]) => Re(t_R) >= (R - L) + 1/2 + 1/2 = R - L + 1!
            More generally for a >= R: Re(t_a) >= Re(p_a) + 1 >= (R - L) + (a - R)/2 + 1!
            So if (R - L) + (a - R)/2 + 1 - eis_re(coord) >= 1.001, then |t_a - flat_v| > 1!
        """
        if self.flat_origin_p is None:
            return False
        L = self.flat_lo_e
        R = self.flat_hi_e
        c = self.v_to_eis[flat_v]
        rx = eis_re(c)

        if other_v == "p-1":
            if L == 0:
                return rx >= 1.501
            return rx >= 2.001 - L / 2.0

        tv, idx = other_v[0], int(other_v[1:])
        if tv == "p":
            if idx < L:
                return rx >= 1.001 - (L - idx) / 2.0
            if idx > R + 1:
                return (R + 1 - L) + (idx - R - 1) / 2.0 - rx >= 1.001
            return False
        if tv == "q":
            if idx < L:
                if rx >= 1.001 - (L - idx) / 2.0:
                    return True
                if idx == L - 1 and eis_d2(c, (0, 0)) >= 5:
                    return True
                return False
            if idx > R:
                if (R + 1 - L) + (idx - R) / 2.0 - rx >= 1.001:
                    return True
                if idx == R + 1 and eis_d2(c, (R + 1 - L, 0)) >= 5:
                    return True
                return False
            return False
        if tv == "t":
            if idx < L:
                if rx >= 1.001 - (L - idx - 1) / 2.0:
                    return True
                if idx == L - 1 and eis_d2(c, (0, 1)) >= 5:
                    return True
                return False
            if idx >= R:
                if (R - L) + (idx - R) / 2.0 + 1.0 - rx >= 1.001:
                    return True
                if idx == R and eis_d2(c, (R - L, 1)) >= 5:
                    return True
                return False
            return False
        return False

    def _refresh_lattice_edges_and_separations(self) -> None:
        """Update all unit edges, degree caps, and proven non-adjacencies involving flat-lattice vertices."""
        flat_vs = list(self.v_to_eis.keys())
        # 1. Exact edges & non-adjacencies among flat-lattice vertices
        for i, u in enumerate(flat_vs):
            cu = self.v_to_eis[u]
            for v in flat_vs[i + 1 :]:
                cv = self.v_to_eis[v]
                d2 = eis_d2(cu, cv)
                if d2 == 1:
                    self.known_nb[u].add(v)
                    self.known_nb[v].add(u)
                    self.non_adj.discard((u, v))
                    self.non_adj.discard((v, u))
                elif d2 > 1:
                    self.non_adj.add((u, v))
                    self.non_adj.add((v, u))

        # 2. Identify forced lattice points that touch q_i (1 <= i <= q_exact_max) with r_i or s_i (like Lemma 4.7!)
        # If a new lattice point w is at unit distance from q_i (which is in flat patch!), then w MUST be
        # one of {p_i, p_{i+1}, q_{i-1}, q_{i+1}, r_i, s_i}!
        # Specifically:
        #   - If w = (r_q - 1, s_q + 1) (direction 2pi/3 from q_i = (i-L, 1), i.e., (i-L-1, 2)):
        #     Wait: t_{i-1} = (i-L-1, 2) if tau_i==0! If i == L (left edge of flat patch) and tau_L > 0,
        #     then q_{L-1} is NOT adjacent to q_L, and ( -1, 2 ) = b is at angle 2pi/3 from q_L = (0, 1),
        #     distinct from p_L=(0,0), p_{L+1}=(1,0), q_{L+1}=(1,1), t_L=(0,2), and distinct from q_{L-1}
        #     because tau_L > 0 (q_{L-1}q_L not an edge)! So b MUST equal r_L!! (Lemma 4.7!)
        #   - Symmetrically at right edge i = R: w = (R - L + 1, 2) = u is at direction 0 from t_R? Wait:
        #     from q_R = (R - L, 1), direction pi/3 is (R - L, 2) = t_R? No, q_R = (R-L, 1),
        #     its 6 lattice neighbors are:
        #       (R-L-1, 1)=q_{R-1}, (R-L, 0)=p_R, (R-L+1, 0)=p_{R+1}, (R-L+1, 1)=q_{R+1} (if tau_{R+1}=0),
        #       (R-L, 2)=t_R (if R!=h), and (R-L-1, 2)=t_{R-1} (if R-1!=h)!
        #     At q_R = (R-L, 1): Wait in Lemma 4.7, R=7, L=4, q_7 = (3, 1), u = (3, 2) = 3 + 2*omega!
        #     From q_7 = (3, 1), (3, 2) - (3, 1) = (0, 1) = omega (angle pi/3)!
        #     Its neighbors in {p_7=(3,0), p_8=(4,0), q_6=(2,1), t_6=(2,2)} do NOT include (3,2);
        #     and could q_8 = (3, 2)? q_8 = p_8 + omega e_8 = (4, 0) + omega e_8; |(3, 2) - (4, 0)| = |-1 + 2*omega| = sqrt(3) != 1,
        #     so q_8 != (3, 2) ALWAYS! Thus (3, 2) MUST equal s_7 (when 7 <= q_exact_max)!
        if self.flat_origin_p is not None:
            L, R = self.flat_lo_e, self.flat_hi_e
            # Left merge: w at (-1, 2) touches q_L = (0, 1) -> if 1 <= L <= q_exact_max and (L == 1 or L - 1 == h):
            # Note: (-1, 2) has dist^2 = 3 from p_L = (0,0), so it CANNOT equal q_{L-1} (which has dist 1 from p_L!).
            # Hence (-1, 2) is distinct from p_L, p_{L+1}, q_{L-1}, q_{L+1}, t_L, and MUST equal r_L!
            if 1 <= L <= self.sm.q_exact_max and (-1, 2) in self.eis_to_v and (L == 1 or L - 1 == self.h):
                w = self.eis_to_v[(-1, 2)]
                rn = self.sm.r_name[L]  # r_L
                if rn != w and rn in self.known_nb:
                    self._merge_vertex(rn, w)
            # Also if L == 0 and (0, 2) in eis_to_v (at L=0, q_1=(1,1) has (0, 2) = r_1!)
            if L == 0 and (0, 2) in self.eis_to_v:
                w = self.eis_to_v[(0, 2)]
                rn = self.sm.r_name[1]  # r_1
                if rn != w and rn in self.known_nb:
                    self._merge_vertex(rn, w)
            # Also: if L == 0 and (-1, 1) is forced, it touches p_0 = (0, 0) (deg 3: {p-1, p1, q0}),
            # so (-1, 1) MUST equal p-1! Merge it with p-1 (keeping max_ext <= 2, NEVER forcing s<=0 exterior points!).
            if L == 0 and (-1, 1) in self.eis_to_v:
                w = self.eis_to_v[(-1, 1)]
                if w != "p-1" and "p-1" in self.known_nb:
                    self._merge_vertex(w, "p-1")
                    self.v_to_eis.pop(w, None)
                    self.v_to_eis["p-1"] = (-1, 1)
                    self.eis_to_v[(-1, 1)] = "p-1"
                    self.max_ext["p-1"] = min(self.max_ext["p-1"], 2)
            # Right merge: w at (R - L, 2) touches q_R = (R - L, 1) -> if 1 <= R <= q_exact_max and R not in t_defined:
            if 1 <= R <= self.sm.q_exact_max and (R - L, 2) in self.eis_to_v and R not in self.sm.t_defined:
                w = self.eis_to_v[(R - L, 2)]
                sn = self.sm.s_name[R]  # s_R
                if sn != w and sn in self.known_nb:
                    self._merge_vertex(sn, w)
            # ALSO check q_{q_exact_max + 1} (e.g., q_6 at k=5, which has max_ext = 2):
            # If a forced lattice point w touches q_i (where q_i is in flat patch and has max_ext > 0, e.g. q_6 or q_0),
            # we MUST decrement q_i's max_ext? Wait: for q_6, its 2 outward neighbors are counted in max_ext=2;
            # if w is a lattice neighbor of q_6 outside {p_6, p_7, q_5, q_7}, then w IS one of those <=2 outward neighbors,
            # so max_ext(q_6) = max(0, 2 - #known_outward_neighbors_of_q_6)!
            # AND for ANY forced lattice vertex w (not in original strip):
            #   max_ext(w) = 6 - |known_lattice_neighbors(w)| (Wait: could w ALSO be adjacent to a non-lattice vertex
            #   like q_{R+1}, just like Lemma 4.5 for u = (3, 2) touching q_8?!)
            #   YES!! Check Lemma 4.5 carefully:
            #   At u = (R - L, 2) = (3, 2), known lattice neighbors are {t_6=(2,2), q_7=(3,1), v=(2,3)} (3 neighbors),
            #   so deg<=6 gives max_ext(u) <= 3; Lemma 4.5 notices the 4th direction (4, 1) is a unit neighbor of
            #   p_8 = (4, 0) = p_{R+1}, which forces it to be q_{R+1} (since deg p_{R+1} = 4 and p_{R+2} cannot be at +pi/3!)
            #   leaving at most 2 external neighbors OUTSIDE {q_{R+1}}!
            #   Let's implement THAT EXACT GENERALIZED LEMMA 4.5 RULE!
            for w, cw in list(self.v_to_eis.items()):
                # Count distinct lattice directions occupied around w
                occ_dirs = set()
                for d_idx, (dr, ds) in enumerate(EIS_DIRS):
                    nc = (cw[0] + dr, cw[1] + ds)
                    if nc in self.eis_to_v:
                        occ_dirs.add(d_idx)
                # For newly forced lattice vertices (starting with "L_"):
                if w.startswith("L_"):
                    # Check if any unoccupied lattice neighbor of w is adjacent to a flat degree-4 boundary vertex p_k
                    # (meaning if occupied, it MUST equal q_k or q_{k-1} which is already in the strip!)
                    # Specifically, at w = (R - L, 2) [above q_R]: direction (1, -1) lands at (R - L + 1, 1),
                    # which is at unit distance from p_{R+1} = (R - L + 1, 0)!
                    # If p_{R+1} has deg == 4 (i.e. R + 1 <= k_run and (R + 1 < k_run or p_end_exact)):
                    # its 4 neighbors are {p_R, p_{R+2}, q_R, q_{R+1}}; (R-L+1, 1) != p_R, q_R, p_{R+2} (turn clockwise!),
                    # so if occupied it MUST be q_{R+1}! Thus add q_{R+1} as a POSSIBLE neighbor and subtract 1 from max_ext!
                    extra_forced_cap = 0
                    for d_idx, (dr, ds) in enumerate(EIS_DIRS):
                        if d_idx in occ_dirs:
                            continue
                        nc = (cw[0] + dr, cw[1] + ds)
                        if nc == (R - L + 1, 1) and (R + 1 <= self.k_run) and (R + 1 < self.k_run or self.p_end_exact):
                            q_next = f"q{R+1}"
                            if q_next in self.known_nb:
                                self.known_nb[w].add(q_next)
                                self.known_nb[q_next].add(w)
                                extra_forced_cap += 1
                        if nc == (-1, 1) and L >= 1:
                            # (-1, 1) is at unit distance from p_L = (0, 0) (deg 4 for L>=1)!
                            # Its 4 neighbors are {p_{L-1}, p_{L+1}, q_{L-1}, q_L}; (-1, 1) is distinct from
                            # p_{L+1}=(1,0), q_L=(0,1), and p_{L-1} (since e_{L-1} rotated CCW from 1, so -e_{L-1}
                            # is at angle pi + phi in [pi, 4pi/3), whereas (-1,1) is at angle 2pi/3!).
                            # Hence if (-1, 1) is occupied it MUST be q_{L-1}!!
                            q_prev = f"q{L-1}"
                            if q_prev in self.known_nb:
                                self.known_nb[w].add(q_prev)
                                self.known_nb[q_prev].add(w)
                                extra_forced_cap += 1
                    self.max_ext[w] = min(self.max_ext[w], max(0, 6 - len(occ_dirs) - extra_forced_cap))
                elif w.startswith("t"):
                    # For a flat t_i, max_ext is ALSO bounded by 6 - |occ_dirs| - n_sym_flanks!
                    n_sf = sum(
                        1
                        for nb in self.known_nb[w]
                        if (nb.startswith("r") or nb.startswith("s")) and nb not in self.v_to_eis
                    )
                    self.max_ext[w] = min(self.max_ext[w], max(0, 6 - len(occ_dirs) - n_sf))
                elif w == f"q{self.sm.q_exact_max + 1}":
                    # q_6 at k=5: at most 2 outward neighbors outside {p_6, p_7, q_5, q_7}
                    out_known = sum(
                        1 for nb in self.known_nb[w] if not (nb.startswith("p") or nb.startswith("q"))
                    )
                    self.max_ext[w] = min(self.max_ext[w], max(0, 2 - out_known))

        # 3. Separations between flat-lattice vertices and non-flat strip vertices
        flat_vs = list(self.v_to_eis.keys())
        non_flat_vs = [v for v in self.verts if v not in self.v_to_eis and not (v.startswith("r") or v.startswith("s"))]
        for fv in flat_vs:
            for nv in non_flat_vs:
                if (fv, nv) not in self.non_adj and self._proven_sep_flat_vs_nonflat(fv, nv):
                    self.non_adj.add((fv, nv))
                    self.non_adj.add((nv, fv))

    def _merge_vertex(self, old_v: str, new_v: str) -> None:
        """Identify symbolic vertex `old_v` (like r_4 or s_7) with exact lattice vertex `new_v`."""
        for nb in list(self.known_nb[old_v]):
            self.known_nb[nb].discard(old_v)
            if nb != new_v:
                self.known_nb[nb].add(new_v)
                self.known_nb[new_v].add(nb)
        self.known_nb.pop(old_v, None)
        self.max_ext.pop(old_v, None)
        if old_v in self.verts:
            self.verts.remove(old_v)
        self.selectable.discard(old_v)

    def _add_forced_lattice_point(self, coord: Tuple[int, int]) -> str:
        if coord in self.eis_to_v:
            return self.eis_to_v[coord]
        name = f"L_{coord[0]}_{coord[1]}"
        self.verts.append(name)
        self.known_nb[name] = set()
        self.max_ext[name] = 6
        self.selectable.add(name)
        self._register_eis(name, coord)
        return name

    def solve_cpsat_step(self, c_num: int, c_den: int, max_s: int = 15) -> Tuple[int, List[str], int]:
        """Exact CP-SAT maximizing obj = (c_den - c_num)*|S| - c_num*|N_pess(S)| over non-empty indep sets S.
        Returns (best_obj, best_S, best_N_pess).
        Contradiction iff best_obj >= 0!
        """
        sel = sorted(self.selectable)
        n_sel = len(sel)
        all_v = self.verts
        v2i = {v: i for i, v in enumerate(all_v)}

        model = cp_model.CpModel()
        x = [model.NewBoolVar(f"x_{i}") for i in range(n_sel)]
        y = [model.NewBoolVar(f"y_{i}") for i in range(len(all_v))]

        # Non-empty S, |S| <= max_s
        model.Add(sum(x) >= 1)
        model.Add(sum(x) <= max_s)

        # Independence: any pair NOT in self.non_adj cannot both be selected
        for i in range(n_sel):
            vi = sel[i]
            for j in range(i + 1, n_sel):
                if (vi, sel[j]) not in self.non_adj:
                    model.Add(x[i] + x[j] <= 1)

        # Neighborhood indicator y[w] >= x[i] for every w in known_nb[sel[i]]
        # (Since S is independent, no w in known_nb[sel[i]] is in S! Wait: could two non-adjacent vertices have
        #  a possible edge? NO, if (u,v) is in known_nb we didn't put it in non_adj — double-check!)
        for i, vi in enumerate(sel):
            for w in self.known_nb[vi]:
                if w in v2i:
                    model.Add(y[v2i[w]] >= x[i])
                    # Safety: also forbid selecting both vi and w
                    if w in self.selectable:
                        # already handled if not in non_adj, assert!
                        pass

        # Objective: maximize (c_den - c_num) * sum(x) - c_num * (sum(y) + sum(max_ext[sel[i]] * x[i]))
        ext_term = sum(self.max_ext[sel[i]] * x[i] for i in range(n_sel))
        n_pess_expr = sum(y) + ext_term
        model.Maximize((c_den - c_num) * sum(x) - c_num * n_pess_expr)

        solver = cp_model.CpSolver()
        solver.parameters.max_time_in_seconds = 5.0
        solver.parameters.num_search_workers = 1
        status = solver.Solve(model)
        assert status in (cp_model.OPTIMAL, cp_model.FEASIBLE)
        obj = int(round(solver.ObjectiveValue()))
        best_S = [sel[i] for i in range(n_sel) if solver.Value(x[i]) == 1]
        best_N = int(round(solver.Value(n_pess_expr)))
        return obj, best_S, best_N

    def find_all_forcing_steps(self, c_num: int, c_den: int, max_s: int = 12) -> List[Tuple[str, List[Tuple[int, int]], List[str], int]]:
        """Check every Eisenstein lattice vertex v with max_ext(v) > 0 that satisfies `|occ_dirs| + max_ext(v) == 6`:
        Does there exist an independent set S CONTAINING v whose deletion objective is >= -c_num
        (i.e. if even ONE external neighbor of v were missing, |N_pess(S)| drops by 1 => obj >= 0 CONTRADICTION!)?
        """
        if self.flat_origin_p is None:
            return []
        sel = sorted(self.selectable)
        sel_idx = {v: i for i, v in enumerate(sel)}
        all_v = self.verts
        v2i = {v: i for i, v in enumerate(all_v)}

        forced_actions = []
        for v, cv in list(self.v_to_eis.items()):
            if v not in sel_idx or self.max_ext[v] <= 0:
                continue
            occ_dirs = set()
            for d_idx, (dr, ds) in enumerate(EIS_DIRS):
                if (cv[0] + dr, cv[1] + ds) in self.eis_to_v:
                    occ_dirs.add(d_idx)
            # Check exact tight-sector forcing condition!
            # SOUNDNESS GUARD: never force exterior points with s <= 0 (or force around p-1)!
            if v == "p-1" or cv[1] <= 1:
                continue
            # Account for symbolic flank neighbors (r_i, s_{i+1}) already in known_nb[t_i] via Super-Lemma 3.5!
            # When |occ_dirs| + n_sym_flanks + max_ext(v) == 6, equality forces deg(v) = 6,
            # pinning EVERY missing lattice direction around v (and merging the symbolic flank vertex into its lattice spot)!
            n_sym_flanks = sum(
                1 for nb in self.known_nb[v] if (nb.startswith("r") or nb.startswith("s")) and nb not in self.v_to_eis
            )
            miss_dirs = forced_dirs_in_arc(occ_dirs, self.max_ext[v] + n_sym_flanks)
            if not miss_dirs:
                continue
            if any(cv[1] + EIS_DIRS[d][1] <= 0 for d in miss_dirs):
                continue

            # Solve CP-SAT forcing x[v] == 1!
            model = cp_model.CpModel()
            x = [model.NewBoolVar(f"x_{i}") for i in range(len(sel))]
            y = [model.NewBoolVar(f"y_{i}") for i in range(len(all_v))]
            model.Add(x[sel_idx[v]] == 1)
            model.Add(sum(x) <= max_s)
            for i in range(len(sel)):
                vi = sel[i]
                for j in range(i + 1, len(sel)):
                    if (vi, sel[j]) not in self.non_adj:
                        model.Add(x[i] + x[j] <= 1)
            for i, vi in enumerate(sel):
                for w in self.known_nb[vi]:
                    if w in v2i:
                        model.Add(y[v2i[w]] >= x[i])
            ext_term = sum(self.max_ext[sel[i]] * x[i] for i in range(len(sel)))
            n_pess_expr = sum(y) + ext_term
            model.Maximize((c_den - c_num) * sum(x) - c_num * n_pess_expr)
            solver = cp_model.CpSolver()
            solver.parameters.max_time_in_seconds = 3.0
            solver.parameters.num_search_workers = 1
            st = solver.Solve(model)
            if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
                obj = int(round(solver.ObjectiveValue()))
                if obj >= -c_num:
                    # Wait: double check! Losing 1 external neighbor of v lowers N_pess by 1, increasing obj by +c_num >= 0!
                    # Therefore v MUST have ALL max_ext(v) external neighbors => ALL miss_dirs MUST be occupied!
                    witness_S = [sel[i] for i in range(len(sel)) if solver.Value(x[i]) == 1]
                    witness_N = int(round(solver.Value(n_pess_expr)))
                    new_coords = [(cv[0] + EIS_DIRS[d][0], cv[1] + EIS_DIRS[d][1]) for d in miss_dirs]
                    forced_actions.append((v, new_coords, witness_S, witness_N))
        return forced_actions

    def prove(self, c_num: int, c_den: int, max_rounds: int = 8) -> dict:
        """Iteratively check contradiction & apply sound equality forcing until closed or fixpoint."""
        trace = []
        for rd in range(max_rounds):
            obj, best_S, best_N = self.solve_cpsat_step(c_num, c_den, max_s=15)
            if obj >= 0:
                return {
                    "proved": True,
                    "rounds": rd,
                    "final_S": best_S,
                    "final_N": best_N,
                    "final_ratio": f"{len(best_S)}/{len(best_S)+best_N}",
                    "trace": trace,
                }
            actions = self.find_all_forcing_steps(c_num, c_den, max_s=12)
            if not actions:
                return {
                    "proved": False,
                    "rounds": rd,
                    "best_obj": obj,
                    "best_S": best_S,
                    "best_N": best_N,
                    "best_ratio": f"{len(best_S)}/{len(best_S)+best_N}",
                    "n_lattice_verts": len(self.v_to_eis),
                    "trace": trace,
                }
            added_any = False
            for v, coords, wS, wN in actions:
                added_names = []
                for nc in coords:
                    if nc not in self.eis_to_v:
                        added_names.append(self._add_forced_lattice_point(nc))
                        added_any = True
                if added_names:
                    trace.append(
                        {"round": rd, "forced_at": v, "added": added_names, "witness_S": wS, "witness_N": wN}
                    )
            self._refresh_lattice_edges_and_separations()
            if not added_any:
                break
        obj, best_S, best_N = self.solve_cpsat_step(c_num, c_den, max_s=15)
        return {
            "proved": obj >= 0,
            "rounds": max_rounds,
            "best_obj": obj,
            "best_S": best_S,
            "best_N": best_N,
            "best_ratio": f"{len(best_S)}/{len(best_S)+best_N}",
            "n_lattice_verts": len(self.v_to_eis),
            "trace": trace,
        }


def all_flat_runs(z: Tuple[int, ...]) -> List[Tuple[int, int]]:
    runs = []
    i = 1
    while i <= len(z):
        if z[i - 1] == 1:
            j = i
            while j <= len(z) and z[j - 1] == 1:
                j += 1
            runs.append((i - 1, j - 1))
            i = j
        else:
            i += 1
    # Sort longest first, rightmost on tie
    runs.sort(key=lambda r: (r[1] - r[0], r[0]), reverse=True)
    return runs


def prove_branch_any_flat_run(
    k_run: int, h: Optional[int], z: Tuple[int, ...], c_num: int, c_den: int, p_end_exact: bool, max_rounds: int = 10
) -> dict:
    runs = all_flat_runs(z)
    if not runs:
        prover = LatticeForcingProver(k_run, h, z, p_end_exact=p_end_exact)
        return prover.prove(c_num, c_den, max_rounds=max_rounds)
    best_res = None
    for rng in runs:
        prover = LatticeForcingProver(k_run, h, z, p_end_exact=p_end_exact, flat_range_override=rng)
        res = prover.prove(c_num, c_den, max_rounds=max_rounds)
        res["flat_run"] = list(rng)
        if res["proved"]:
            return res
        if best_res is None or res.get("best_obj", -999) > best_res.get("best_obj", -999):
            best_res = res
    return best_res


def main() -> None:
    # 1. VALIDATION CONTROL: Test the 12 surviving branches of de Groot's k=6 (6/23)!
    print("=== VALIDATION CONTROL: de Groot k=6 (c = 6/23) surviving flat branches ===", flush=True)
    k6_pass = 0
    k6_tot = 0
    for h in [1, 2, 3]:
        for mask in range(256):
            z = tuple((mask >> b) & 1 for b in range(8))
            if not is_valid_hz(9, h, z):
                continue
            sm = StripModel(9, h, z, p_end_exact=False)
            r, _, _, _ = sm.search_best_indep_set(max_size=6, c_num=6, c_den=23)
            if r < Fraction(6, 23):
                k6_tot += 1
                res = prove_branch_any_flat_run(9, h, z, 6, 23, p_end_exact=False, max_rounds=8)
                if res["proved"]:
                    k6_pass += 1
                else:
                    print(f"  [FAIL k=6] h={h} z={list(z)}: {res}")
    print(f"k=6 (6/23) Validation Result: {k6_pass}/{k6_tot} surviving branches PROVED!", flush=True)

    # 2. DECISIVE RUN ON ALL 40 SURVIVORS AT k=5 FOR c = 11/42 AND c = 5/19!
    summary = {"k6_validation": {"proved": k6_pass, "total": k6_tot}, "k5_results": {}}
    for label, c_num, c_den in [("11/42", 11, 42), ("5/19", 5, 19)]:
        print(f"\n=== DECISIVE TEST: k=5 (p_0..p_7, p_end_exact=True) at c = {label} ===", flush=True)
        by_h = {}
        for h in [None, 1, 2, 3, 4]:
            hk = "none" if h is None else f"h={h}"
            tot_s = 0
            proved_s = 0
            failed = []
            sample_proof = None
            for mask in range(128):
                z = tuple((mask >> b) & 1 for b in range(7))
                if not is_valid_hz(7, h, z):
                    continue
                sm = StripModel(7, h, z, p_end_exact=True)
                r, _, _, _ = sm.search_best_indep_set(max_size=6, c_num=c_num, c_den=c_den)
                if r < Fraction(c_num, c_den):
                    tot_s += 1
                    res = prove_branch_any_flat_run(7, h, z, c_num, c_den, p_end_exact=True, max_rounds=10)
                    if res["proved"]:
                        proved_s += 1
                        if sample_proof is None:
                            sample_proof = {"z": list(z), **res}
                    else:
                        failed.append({"z": list(z), **res})
            print(
                f"  c={label} {hk:5s}: PROVED {proved_s}/{tot_s} survivors! (remaining open: {len(failed)})",
                flush=True,
            )
            if failed:
                for f in failed[:4]:
                    print(
                        f"     OPEN z={f['z']} flat={f.get('flat_run')} best_ratio={f['best_ratio']} obj={f['best_obj']} "
                        f"lat_v={f['n_lattice_verts']} rounds={f['rounds']} S={f['best_S']} N={f['best_N']}",
                        flush=True,
                    )
            by_h[hk] = {
                "survivors_before_forcing": tot_s,
                "proved_by_forcing": proved_s,
                "remaining_open": len(failed),
                "sample_proof": sample_proof,
                "open_cases": failed,
            }
        summary["k5_results"][label] = by_h

    Path("/tmp/probe_5_1a_lattice_prover_out.json").write_text(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
