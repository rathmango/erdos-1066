r"""Step 6A.3 (Part 2) — Zero-Shared-Code Independent Standalone Verifier for `cert_5_19.json`.

Closes Opus Gate 4 Issue `G4-6` completely:
  - ZERO imports from `probe_5_1a_b1_0_strip.py`, `probe_5_1a_b1_0_lattice_prover.py`,
    or `probe_5_1a_prove_5_19.py` (uses ONLY Python standard library!).
  - Reconstructs EVERY leaf's axiomatic graph model completely from scratch from the
    mathematical axioms proved in `docs/PROOF_5_19.md` (de Groot §§2–3 at k=5, Lemma A,
    Lemma B & B-sep, Re/reverse-triangle flat-vs-nonflat separations, generalized Lemma 4.5,
    Lemma C pair overlap, Lemma D1, and Lemma D2 with G4-1 strictly fixed).
  - Independently enumerates the complete exhaustive partition of all 384 valid (h, z) states
    into 912 leaves (verifying zero missing and zero extra leaves).
  - Replays EVERY SINGLE forcing step (checking independence, neighborhood upper bound,
    tight-6 lattice forcing, zero symbolic-flank sharing, and exact Lemma D2 preconditions)
    and EVERY SINGLE final contradiction witness (5 * N <= 14 * |S|) from scratch!
  - Computes a canonical compressed case-tree summary (grouping don't-care z-bits) for
    human inspection in `docs/PROOF_5_19.md`.
"""

from __future__ import annotations

import json
import math
from collections import defaultdict
from pathlib import Path
from typing import Dict, FrozenSet, List, Optional, Set, Tuple

# 6 unit Eisenstein directions in CCW order: 0, 60, 120, 180, 240, 300 deg
DIRS: Tuple[Tuple[int, int], ...] = ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))


def eis_norm2(a: Tuple[int, int], b: Tuple[int, int]) -> int:
    dr = a[0] - b[0]
    ds = a[1] - b[1]
    return dr * dr + dr * ds + ds * ds


def eis_real(a: Tuple[int, int]) -> float:
    return a[0] + 0.5 * a[1]


class AxiomaticStripState:
    """From-scratch axiomatic model of a k=5 strip leaf (ZERO shared code with prover)."""

    def __init__(
        self,
        h: Optional[int],
        z: Tuple[int, ...],
        flat_run: Optional[Tuple[int, int]],
        sr_adj: Optional[bool],
        eL: Optional[bool],
        eR: Optional[bool],
        rigid_sub: Optional[str],
    ):
        assert len(z) == 7
        if h is not None:
            assert h in (1, 2, 3, 4) and z[h] == 0, f"Invalid (h={h}, z={z}): Lemma 3.9 requires tau_{{h+1}} > 0"
        self.h = h
        self.z = z
        self.flat_run = flat_run
        self.sr_adj = sr_adj
        self.eL = eL
        self.eR = eR
        self.rigid_sub = rigid_sub

        self.verts: Set[str] = set()
        self.nb: Dict[str, Set[str]] = {}
        self.ext: Dict[str, int] = {}
        self.non_adj: Set[Tuple[str, str]] = set()
        self.sel: Set[str] = set()

        self.v2c: Dict[str, Tuple[int, int]] = {}
        self.c2v: Dict[Tuple[int, int], str] = {}
        self.r_name: Dict[int, str] = {}
        self.s_name: Dict[int, str] = {}
        self.t_def: Set[int] = {i for i in range(1, 5) if i != h}

        # Dynamic Lemma D2 state flags
        self.has_y_Y1 = False
        self.has_wstar = False
        self.has_x1 = False
        self.has_y1_nt = False

        self._build_axiomatic_base()
        if self.flat_run is not None:
            self._init_flat_patch(self.flat_run[0], self.flat_run[1])
        self._apply_lemma_b_and_split()
        self._refresh_all()

    def _add_v(self, v: str, cap: int) -> None:
        if v not in self.verts:
            self.verts.add(v)
            self.nb[v] = set()
            self.ext[v] = cap
        else:
            self.ext[v] = min(self.ext[v], cap)

    def _edge(self, u: str, v: str) -> None:
        if u != v:
            self.nb[u].add(v)
            self.nb[v].add(u)

    def _sep(self, u: str, v: str) -> None:
        if u != v:
            self.non_adj.add((u, v))
            self.non_adj.add((v, u))

    def _unsep(self, u: str, v: str) -> None:
        self.non_adj.discard((u, v))
        self.non_adj.discard((v, u))

    def _z0(self, i: int) -> bool:
        return 1 <= i <= 7 and self.z[i - 1] == 1

    def _build_axiomatic_base(self) -> None:
        # Axiom 1 (de Groot §§2–3 at k=5, run length 7): p_{-1}..p_8, q_0..q_7
        self._add_v("p-1", 2)  # deg 3 or deg 4 triangular => N(p_{-1}) <= {p_0, q_0} + 2 ext
        for i in range(8):
            self._add_v(f"p{i}", 0)  # deg p_0 = 3; deg p_1..p_7 = 4
        self._add_v("p8", 4)

        for i in range(8):
            if 1 <= i <= 5:
                self._add_v(f"q{i}", 0)  # Lemma 3.3: exact 2 outward neighbors
            elif i == 6:
                self._add_v("q6", 2)  # Lemma 3.3: at most 2 outward neighbors
            else:
                self._add_v(f"q{i}", 4)

        self._edge("p-1", "p0")
        self._edge("p-1", "q0")
        for i in range(8):
            self._edge(f"p{i}", f"p{i+1}")
            self._edge(f"p{i}", f"q{i}")
            self._edge(f"p{i+1}", f"q{i}")
        for i in range(1, 8):
            if self._z0(i):
                self._edge(f"q{i-1}", f"q{i}")

        # Outward neighbors r_1..r_5, s_1..s_5 with t_i = s_i = r_{i+1} for i != h
        for i in range(1, 6):
            self.r_name[i] = "r1" if i == 1 else (f"r{i}" if i - 1 == self.h else f"t{i-1}")
            self.s_name[i] = "s5" if i == 5 else (f"s{i}" if i == self.h else f"t{i}")
            self._add_v(self.r_name[i], 5)
            self._add_v(self.s_name[i], 5)
            self._edge(f"q{i}", self.r_name[i])
            self._edge(f"q{i}", self.s_name[i])

        # Axiom 2 (Lemma A / Super-Lemma 3.5): |N(t_i) \ {q_i, q_{i+1}, r_i, s_{i+1}}| <= 2
        for i in sorted(self.t_def):
            ti = f"t{i}"
            if (i - 1) in self.t_def:
                if self._z0(i) and self._z0(i + 1):
                    self._edge(f"t{i-1}", ti)
            else:
                self._edge(self.r_name[i], ti)
            if (i + 1) in self.t_def:
                if self._z0(i + 1) and self._z0(i + 2):
                    self._edge(ti, f"t{i+1}")
            else:
                self._edge(ti, self.s_name[i + 1])
            self.ext[ti] = 2

        # Selectable base vertices (excludes unconstrained r*, s*, p8, q7)
        for v in self.verts:
            if not (v.startswith(("r", "s")) or v in ("p8", "q7")):
                self.sel.add(v)

        # Axiom 1 separations (de Groot Lemmas 3.1, 3.2, 3.4)
        def parse(v: str) -> Tuple[str, int]:
            return ("p", -1) if v == "p-1" else (v[0], int(v[1:]))

        order = {"p": 0, "q": 1, "t": 2, "r": 3, "s": 4}
        vlist = sorted(self.verts)
        for idx, u in enumerate(vlist):
            tu, iu = parse(u)
            for v in vlist[idx + 1 :]:
                tv, iv = parse(v)
                a_t, a_i, b_t, b_i = (tu, iu, tv, iv)
                if order[a_t] > order[b_t] or (a_t == b_t and a_i > b_i):
                    a_t, a_i, b_t, b_i = b_t, b_i, a_t, a_i
                if a_t in ("r", "s") or b_t in ("r", "s"):
                    continue
                sep = False
                if a_t == "p" and a_i == -1:
                    sep = b_i >= 1
                elif a_t == "p" and b_t == "p":
                    sep = (b_i - a_i) >= 2
                elif a_t == "p" and b_t == "q":
                    sep = a_i not in (b_i, b_i + 1)
                elif a_t == "p" and b_t == "t":
                    sep = True
                elif a_t == "q" and b_t == "q":
                    sep = (b_i - a_i) >= 2 or (b_i == a_i + 1 and not self._z0(b_i))
                elif a_t == "q" and b_t == "t":
                    sep = a_i not in (b_i, b_i + 1)
                elif a_t == "t" and b_t == "t":
                    sep = (b_i - a_i) >= 2 or (b_i == a_i + 1 and not (self._z0(b_i) and self._z0(b_i + 1)))
                if sep:
                    self._sep(u, v)

    def _init_flat_patch(self, L: int, R: int) -> None:
        # Verify [L, R] is genuinely flat: z[i - 1] == 1 for ALL i in L+1..R!
        assert 0 <= L < R <= 7
        for i in range(L + 1, R + 1):
            assert self._z0(i), f"Claimed flat_run [{L}, {R}] is NOT flat at tau_{i} (z={self.z})!"
        for k in range(L, R + 2):
            if f"p{k}" in self.verts:
                self._reg_coord(f"p{k}", (k - L, 0))
        for k in range(L, R + 1):
            if f"q{k}" in self.verts:
                self._reg_coord(f"q{k}", (k - L, 1))
        for k in range(L, R):
            if k in self.t_def:
                self._reg_coord(f"t{k}", (k - L, 2))

    def _reg_coord(self, v: str, c: Tuple[int, int]) -> None:
        self.v2c[v] = c
        self.c2v[c] = v

    def _apply_lemma_b_and_split(self) -> None:
        if self.h not in (2, 3) or self.sr_adj is None:
            return
        sh, rhp1 = f"s{self.h}", f"r{self.h + 1}"
        tL, tR = f"t{self.h - 1}", f"t{self.h + 1}"
        # Axiom 3 (Lemma B): |N(s_h) \ {q_h, t_{h-1}, r_{h+1}}| <= 2 and mirror for r_{h+1}
        self.ext[sh] = min(self.ext[sh], 2)
        self.ext[rhp1] = min(self.ext[rhp1], 2)
        self.sel.add(sh)
        self.sel.add(rhp1)
        if self.eL is False:
            self.nb[sh].discard(tL)
            self.nb[tL].discard(sh)
            self._sep(sh, tL)
        else:
            self._edge(sh, tL)
        if self.eR is False:
            self.nb[rhp1].discard(tR)
            self.nb[tR].discard(rhp1)
            self._sep(rhp1, tR)
        else:
            self._edge(rhp1, tR)
        if self.sr_adj:
            self._edge(sh, rhp1)
        else:
            self._sep(sh, rhp1)

        # Axiom 3 (Lemma B-sep): s_h separated from all p*, q* (except q_h), t* (except t_{h-1}); mirror for r_{h+1}
        for v in self.verts:
            if v.startswith(("p", "q", "t")):
                if v not in (f"q{self.h}", tL):
                    self._sep(sh, v)
                if v not in (f"q{self.h + 1}", tR):
                    self._sep(rhp1, v)

        # Rigid pinning onto flat patch when eL=True or eR=True
        if self.flat_run is not None:
            L, _ = self.flat_run
            if self.eL is True and f"q{self.h}" in self.v2c and tL in self.v2c:
                c_s = (self.h - L, 2)
                if c_s not in self.c2v:
                    self._reg_coord(sh, c_s)
            if self.eR is True and f"q{self.h + 1}" in self.v2c and tR in self.v2c:
                c_r = (self.h - L, 2)
                if c_r not in self.c2v:
                    self._reg_coord(rhp1, c_r)

    def _merge(self, old_v: str, new_v: str) -> None:
        for w in list(self.nb[old_v]):
            self.nb[w].discard(old_v)
            if w != new_v:
                self._edge(w, new_v)
        self.nb.pop(old_v, None)
        self.ext.pop(old_v, None)
        self.verts.discard(old_v)
        self.sel.discard(old_v)

    def _flat_sep_nonflat(self, fv: str, nv: str) -> bool:
        assert self.flat_run is not None
        L, R = self.flat_run
        c = self.v2c[fv]
        rx = eis_real(c)
        if nv == "p-1":
            return rx >= (1.501 if L == 0 else 2.001 - L / 2.0)
        tv, idx = nv[0], int(nv[1:])
        if tv == "p":
            if idx < L:
                return rx >= 1.001 - (L - idx) / 2.0
            if idx > R + 1:
                return (R + 1 - L) + (idx - R - 1) / 2.0 - rx >= 1.001
            return False
        if tv == "q":
            if idx < L:
                return rx >= 1.001 - (L - idx) / 2.0 or (idx == L - 1 and eis_norm2(c, (0, 0)) >= 5)
            if idx > R:
                return (R + 1 - L) + (idx - R) / 2.0 - rx >= 1.001 or (
                    idx == R + 1 and eis_norm2(c, (R + 1 - L, 0)) >= 5
                )
            return False
        if tv == "t":
            if idx < L:
                return rx >= 1.001 - (L - idx - 1) / 2.0 or (idx == L - 1 and eis_norm2(c, (0, 1)) >= 5)
            if idx >= R:
                return (R - L) + (idx - R) / 2.0 + 1.0 - rx >= 1.001 or (
                    idx == R and eis_norm2(c, (R - L, 1)) >= 5
                )
            return False
        return False

    def _refresh_all(self) -> None:
        # 1. Exact Eisenstein distances among flat-lattice vertices
        fvs = sorted(self.v2c.keys())
        for i, u in enumerate(fvs):
            cu = self.v2c[u]
            for v in fvs[i + 1 :]:
                d2 = eis_norm2(cu, self.v2c[v])
                if d2 == 1:
                    self._edge(u, v)
                    self._unsep(u, v)
                elif d2 > 1:
                    self._sep(u, v)

        if self.flat_run is not None:
            L, R = self.flat_run
            # Sound lattice-flank identifications (de Groot Lemma 4.7)
            if 1 <= L <= 5 and (-1, 2) in self.c2v and (L == 1 or L - 1 == self.h):
                w = self.c2v[(-1, 2)]
                rn = self.r_name[L]
                if rn != w and rn in self.verts:
                    self._merge(rn, w)
            if L == 0 and (0, 2) in self.c2v:
                w = self.c2v[(0, 2)]
                if "r1" != w and "r1" in self.verts:
                    self._merge("r1", w)
            if 1 <= R <= 5 and (R - L, 2) in self.c2v and R not in self.t_def:
                w = self.c2v[(R - L, 2)]
                sn = self.s_name[R]
                if sn != w and sn in self.verts:
                    self._merge(sn, w)
            if L <= 5 <= R and (5 - L, 2) in self.c2v:
                w = self.c2v[(5 - L, 2)]
                if "s5" != w and "s5" in self.verts:
                    self._merge("s5", w)

            # Update max_ext of lattice vertices (generalized Lemma 4.5, Lemma A, q_6)
            for w, cw in list(self.v2c.items()):
                occ = {d for d, (dr, ds) in enumerate(DIRS) if (cw[0] + dr, cw[1] + ds) in self.c2v}
                if w.startswith("L_"):
                    extra_cap = 0
                    for d, (dr, ds) in enumerate(DIRS):
                        if d in occ:
                            continue
                        nc = (cw[0] + dr, cw[1] + ds)
                        if nc == (R - L + 1, 1) and R + 1 <= 7 and f"q{R+1}" in self.verts:
                            self._edge(w, f"q{R+1}")
                            extra_cap += 1
                        if nc == (-1, 1) and L >= 1 and f"q{L-1}" in self.verts:
                            self._edge(w, f"q{L-1}")
                            extra_cap += 1
                    self.ext[w] = min(self.ext[w], max(0, 6 - len(occ) - extra_cap))
                elif w.startswith("t"):
                    n_sf = sum(1 for u in self.nb[w] if u.startswith(("r", "s")) and u not in self.v2c)
                    self.ext[w] = min(self.ext[w], max(0, 6 - len(occ) - n_sf))
                elif w == "q6":
                    out_k = sum(1 for u in self.nb[w] if not u.startswith(("p", "q")))
                    self.ext[w] = min(self.ext[w], max(0, 2 - out_k))

            # Clean q_h / q_{h+1} from pinned break vertices r_{h+1} / s_h (since tau_{h+1} > 0!)
            if self.h in (2, 3) and self.sr_adj is not None:
                if L == self.h + 1 and (-1, 2) in self.c2v:
                    w = self.c2v[(-1, 2)]
                    qh = f"q{self.h}"
                    self.nb[w].discard(qh)
                    self.nb[qh].discard(w)
                    self._sep(w, qh)
                    extra_k = sum(1 for u in self.nb[w] if u not in (f"q{self.h+1}", f"t{self.h+1}", f"s{self.h}"))
                    occ = sum(1 for dr, ds in DIRS if (-1 + dr, 2 + ds) in self.c2v)
                    sr_c = 1 if f"s{self.h}" in self.nb[w] else 0
                    self.ext[w] = max(0, min(6 - occ - sr_c, 2 - extra_k))
                if R == self.h and (R - L, 2) in self.c2v:
                    w = self.c2v[(R - L, 2)]
                    qhp1 = f"q{self.h + 1}"
                    self.nb[w].discard(qhp1)
                    self.nb[qhp1].discard(w)
                    self._sep(w, qhp1)
                    extra_k = sum(1 for u in self.nb[w] if u not in (f"q{self.h}", f"t{self.h-1}", f"r{self.h+1}"))
                    occ = sum(1 for dr, ds in DIRS if (R - L + dr, 2 + ds) in self.c2v)
                    sr_c = 1 if f"r{self.h+1}" in self.nb[w] else 0
                    self.ext[w] = max(0, min(6 - occ - sr_c, 2 - extra_k))

                # Axiom 6 (Lemma D1 Parts 1-2 — proved analytically over ALL tau_5 in [0, pi/3); unused Part 3 omitted from TCB):
                if self.h == 3 and self.sr_adj and self.eL and self.eR and R == 3 and (3 - L, 3) in self.c2v:
                    w23 = self.c2v[(3 - L, 3)]
                    if "r4" in self.verts:
                        self._sep("r4", w23)
                        self.ext["r4"] = min(self.ext["r4"], 1)

                # Re-separations for symbolic s_h / r_{h+1} vs flat-lattice vertices (G5-4a proved; unused G5-4b rigid-special deleted!)
                sh, rhp1 = f"s{self.h}", f"r{self.h + 1}"
                for fv, c in self.v2c.items():
                    rx = eis_real(c)
                    if sh in self.verts and sh not in self.v2c:
                        if L == self.h + 1 and rx >= 1.0:
                            self._sep(fv, sh)
                        elif L > self.h + 1 and rx >= 2.001 - (L - self.h) / 2.0:
                            self._sep(fv, sh)
                    if rhp1 in self.verts and rhp1 not in self.v2c:
                        if R == self.h and rx <= (R - L):
                            self._sep(fv, rhp1)
                        elif R < self.h and (R + 1 - L) + (self.h + 1 - R) / 2.0 - 1.0 - rx >= 1.001:
                            self._sep(fv, rhp1)

            # Flat vs non-flat strip separations
            non_flat = [v for v in self.verts if v not in self.v2c and not v.startswith(("r", "s"))]
            for fv in self.v2c:
                for nv in non_flat:
                    if (fv, nv) not in self.non_adj and self._flat_sep_nonflat(fv, nv):
                        self._sep(fv, nv)

        # Axiom 7 (Lemma D2 dynamic caps — certified in certify_5_19_intervals.py, G4-1, G5-5, G5-6 fixed!)
        if self.has_y_Y1:
            self.ext["s2"] = min(self.ext["s2"], 1)
            if (-1, 3) in self.c2v and (-1, 4) in self.c2v and (0, 3) in self.c2v:
                self.ext[self.c2v[(-1, 3)]] = min(self.ext[self.c2v[(-1, 3)]], 1)
        if self.has_wstar:
            self.ext["s2"] = min(self.ext["s2"], 0 if self.has_x1 else 1)
            # Exact analytic Lemma 4.2 cap: whenever w* and {r3, t3, L_{0,3}} exist, deg(L_{-1,3}) <= 5
            # (3 extra neighbors would uniquely pin L_{-2,3} within 0.2918 < 1 of w*!)
            if (-1, 3) in self.c2v and (0, 3) in self.c2v:
                wm13 = self.c2v[(-1, 3)]
                occ_m13 = sum(1 for dr, ds in DIRS if (-1 + dr, 3 + ds) in self.c2v)
                self.ext[wm13] = min(self.ext[wm13], max(0, 5 - occ_m13))
            if self.has_x1:
                if (-2, 4) in self.c2v and (-1, 3) in self.c2v:
                    self.ext["r90"] = min(self.ext["r90"], 1)
                elif (-1, 3) in self.c2v:
                    self.ext["r90"] = min(self.ext["r90"], 2)
                if self.rigid_sub in ("Y2b", "Zt_b"):
                    self.ext["t1"] = min(self.ext["t1"], 1)
            for fv, c in self.v2c.items():
                if fv != "r3" and c != (-2, 3):
                    self._sep("r90", fv)
            if self.has_x1:
                for fv in self.v2c:
                    self._sep("r91", fv)
        if self.has_y1_nt:
            self.ext["t3"] = 0
            self.ext["r3"] = 0
            for fv, c in self.v2c.items():
                if fv != "r3" and c not in ((-1, 3), (-1, 4), (-2, 3), (-2, 4)):
                    self._sep("r95", fv)

    def _pair_savings(self) -> List[Tuple[str, str, int]]:
        # Axiom 5 (Lemma C — certified by Cert 10 in certify_5_19_intervals.py)
        if (
            self.h == 2
            and self.sr_adj is True
            and self.eL is True
            and self.eR is True
            and self.z[1] == 1
            and self.z[3] == 1
            and self.z[4] == 0
        ):
            if (
                "t3" in self.sel
                and "t4" in self.sel
                and ("t3", "t4") in self.non_adj
                and self.ext["t3"] == 2
                and self.ext["t4"] == 2
            ):
                return [("t3", "t4", 1)]
        return []

    def check_witness(
        self, S: List[str], N_claimed: int, is_final: bool, forcing_target: Optional[str] = None
    ) -> None:
        assert len(S) >= 1 and len(set(S)) == len(S), f"Invalid S: {S}"
        S_set = set(S)
        if forcing_target is not None:
            assert forcing_target in S_set, f"Forcing target {forcing_target} not in wS={S}"
        for i in range(len(S)):
            u = S[i]
            assert u in self.sel, f"{u} is not selectable!"
            for j in range(i + 1, len(S)):
                v = S[j]
                assert (u, v) in self.non_adj, f"UNSOUND: ({u}, {v}) not proven separated!"
                assert v not in self.nb[u], f"UNSOUND: ({u}, {v}) are adjacent!"
        nb_u: Set[str] = set()
        ext_u = 0
        for u in S:
            nb_u |= self.nb[u]
            ext_u += self.ext[u]
        assert nb_u.isdisjoint(S_set), f"UNSOUND: S meets N(S): {nb_u & S_set}"
        sav = 0
        for u1, u2, sv in self._pair_savings():
            if forcing_target in (u1, u2):
                continue
            if u1 in S_set and u2 in S_set:
                sav += sv
        N_calc = len(nb_u) + ext_u - sav
        assert N_calc == N_claimed, f"N mismatch: independent {N_calc} != cert {N_claimed} for S={S}"
        if is_final:
            assert 5 * N_calc <= 14 * len(S), f"Final inequality failed: 5*{N_calc} > 14*{len(S)}"
        else:
            assert 5 * (N_calc - 1) <= 14 * len(S), f"Forcing inequality failed: 5*({N_calc}-1) > 14*{len(S)}"

    def verify_round_step(self, step: dict) -> List[Tuple[str, object]]:
        """Phase A: Verify ALL preconditions and witnesses of `step` against the immutable pre-round state.
        Returns a list of state-mutation actions to be committed in Phase B after all round steps are verified."""
        rule = step["rule"]
        if rule == "lattice_force":
            at = step["at"]
            wS = step["wS"]
            wN = step["wN"]
            self.check_witness(wS, wN, is_final=False, forcing_target=at)
            assert at in self.v2c and at != "p-1"
            cv = self.v2c[at]
            assert cv[1] >= 2, f"Refusing lattice force at s={cv[1]} <= 1 ({at})"
            occ = {d for d, (dr, ds) in enumerate(DIRS) if (cv[0] + dr, cv[1] + ds) in self.c2v}
            sym_flanks = [u for u in self.nb[at] if u.startswith(("r", "s")) and u not in self.v2c]
            # Crucial soundness check: NO symbolic flank of `at` may be covered by another vertex in wS!
            for sf in sym_flanks:
                for other in wS:
                    if other != at:
                        assert sf not in self.nb[other], f"UNSOUND flank sharing: {sf} covered by {other} in wS={wS}"
            assert len(occ) + len(sym_flanks) + self.ext[at] == 6, (
                f"Not tight-6 at {at}: occ={len(occ)}, sf={len(sym_flanks)}, ext={self.ext[at]}"
            )
            miss_coords = [(cv[0] + DIRS[d][0], cv[1] + DIRS[d][1]) for d in range(6) if d not in occ]
            assert all(c[1] > 0 for c in miss_coords)
            return [("lattice", (miss_coords, step["added"]))]

        elif rule == "D2_Y1_force_y_r3":
            assert self.rigid_sub == "Y1" and (-1, 3) in self.c2v and self.ext["r3"] == 1
            self.check_witness(step["wS"], step["wN"], is_final=False, forcing_target="r3")
            return [("D2_Y1", None)]

        elif rule == "D2_Y2_force_wstar":
            assert self.rigid_sub in ("Y2a", "Y2b") and (-1, 3) in self.c2v and self.ext["r3"] == 1
            self.check_witness(step["wS"], step["wN"], is_final=False, forcing_target="r3")
            return [("D2_wstar", None)]

        elif rule in ("D2_Y2a_force_x1", "D2_Y2b_force_x1", "D2_Zt_a_force_x1", "D2_Zt_b_force_x1"):
            assert self.has_wstar and not self.has_x1 and self.ext["s2"] == 1
            self.check_witness(step["wS"], step["wN"], is_final=False, forcing_target="s2")
            return [("D2_x1", self.rigid_sub in ("Y2b", "Zt_b"))]

        elif rule in ("D2_Z_notouch_force_wstar_y1", "D2_Zt_a_force_wstar_Lm13", "D2_Zt_b_force_wstar_Lm13"):
            assert not self.has_wstar and self.ext["s2"] == 2 and self.ext["r3"] == 2
            self.check_witness(step["wS_s2"], step["wN_s2"], is_final=False, forcing_target="s2")
            self.check_witness(step["wS_r3"], step["wN_r3"], is_final=False, forcing_target="r3")
            return [("D2_Z", rule)]
        else:
            raise AssertionError(f"Unknown trace rule: {rule}")

    def commit_round_actions(self, actions: List[Tuple[str, object]]) -> None:
        """Phase B: Commit all verified actions for the current round, then refresh edges/caps/separations."""
        for kind, payload in actions:
            if kind == "lattice":
                miss_coords, expected_added = payload  # type: ignore[misc]
                added_names = []
                for nc in miss_coords:
                    if nc not in self.c2v:
                        nm = f"L_{nc[0]}_{nc[1]}"
                        self._add_v(nm, 6)
                        self.sel.add(nm)
                        self._reg_coord(nm, nc)
                        added_names.append(nm)
                assert set(added_names) == set(expected_added), (
                    f"Added mismatch: {added_names} vs {expected_added}"
                )
            elif kind == "D2_Y1":
                self.has_y_Y1 = True
                # Base cap 6 - |nb| = 4 unconditionally by Delta(G) <= 6 (G5-6)
                self._add_v("r99", 4)
                self._edge("r99", "r3")
                self._edge("r99", "L_-1_3")
                self.sel.add("r99")
                self._sep("r99", "s2")
                for v in self.verts:
                    if v not in ("r99", "r3", "L_-1_3", "s2") and not v.startswith(("r1", "s5")):
                        if v not in self.v2c or self.v2c[v] not in ((-2, 3), (-2, 4)):
                            self._sep("r99", v)
            elif kind == "D2_wstar":
                self._install_wstar()
            elif kind == "D2_x1":
                self._install_x1(adj_wstar=bool(payload))
            elif kind == "D2_Z":
                rule = str(payload)
                self._install_wstar()
                if rule == "D2_Z_notouch_force_wstar_y1":
                    assert self.rigid_sub == "Z_notouch"
                    self.has_y1_nt = True
                    # Base cap 6 - |nb| = 5 unconditionally by Delta(G) <= 6 (G5-6)
                    self._add_v("r95", 5)
                    self._edge("r95", "r3")
                    self.sel.add("r95")
                    for v in self.verts:
                        if v not in ("r95", "r3") and not v.startswith("r9"):
                            if v not in self.v2c or self.v2c[v] not in ((-1, 3), (-1, 4), (-2, 3), (-2, 4)):
                                self._sep("r95", v)
                    # G4-1 strictly enforced: (r95, r90) is NOT separated!
                else:
                    assert self.rigid_sub in ("Zt_a", "Zt_b")
                    if (-1, 3) not in self.c2v:
                        self._add_v("L_-1_3", 6)
                        self.sel.add("L_-1_3")
                        self._reg_coord("L_-1_3", (-1, 3))
        self._refresh_all()

    def _install_wstar(self) -> None:
        self.has_wstar = True
        # Base cap 6 - |nb| = 4 unconditionally by Delta(G) <= 6 (fixes BOTH G5-5 in Z_notouch and G5-6!)
        self._add_v("r90", 4)
        self._edge("r90", "s2")
        self._edge("r90", "r3")
        self.sel.add("r90")
        for v in self.verts:
            if v not in ("r90", "s2", "r3") and not v.startswith("r9"):
                if v not in self.v2c or self.v2c[v] != (-2, 3):
                    self._sep("r90", v)

    def _install_x1(self, adj_wstar: bool) -> None:
        self.has_x1 = True
        # Base cap 6 - |nb| = 4 unconditionally by Delta(G) <= 6 (G5-6)
        self._add_v("r91", 4)
        self._edge("r91", "s2")
        if adj_wstar:
            self._edge("r91", "r90")
        else:
            self._edge("r91", "t1")
        self.sel.add("r91")
        for v in self.verts:
            if v != "r91" and v not in self.nb["r91"] and v not in ("r1", "p-1", "p0", "q0"):
                self._sep("r91", v)


def parse_bucket_spec(bname: str) -> Tuple[Optional[int], Optional[bool], Optional[bool], Optional[bool], Optional[str]]:
    if bname == "h=none":
        return None, None, None, None, None
    if bname == "h=1":
        return 1, None, None, None, None
    if bname == "h=4":
        return 4, None, None, None, None
    if bname.startswith("h=2 rigid D2 ("):
        sub = bname[len("h=2 rigid D2 (") : -1]
        return 2, True, True, True, sub
    if bname == "h=2 sr=1 eL=True eR=True (direct/Lemma C)":
        return 2, True, True, True, None
    parts = bname.split()
    h = int(parts[0].split("=")[1])
    sr = bool(int(parts[1].split("=")[1]))
    eL_s = parts[2].split("=")[1]
    eR_s = parts[3].split("=")[1]
    eL = None if eL_s == "None" else (eL_s == "True")
    eR = None if eR_s == "None" else (eR_s == "True")
    return h, sr, eL, eR, None


def compress_z_patterns(z_strs: List[str]) -> List[str]:
    """Exact Quine-McCluskey prime-implicant / iterative pairing compression of binary 7-bit strings."""
    cur: Set[str] = set(z_strs)
    while True:
        used: Set[str] = set()
        nxt: Set[str] = set()
        lst = sorted(cur)
        for i in range(len(lst)):
            for j in range(i + 1, len(lst)):
                a, b = lst[i], lst[j]
                diffs = [k for k in range(len(a)) if a[k] != b[k]]
                if len(diffs) == 1 and a[diffs[0]] in "01" and b[diffs[0]] in "01":
                    k = diffs[0]
                    nxt.add(a[:k] + "*" + a[k + 1 :])
                    used.add(a)
                    used.add(b)
        for s in cur:
            if s not in used:
                nxt.add(s)
        if nxt == cur:
            return sorted(cur)
        cur = nxt


def verify_certificate_file(cert_path: Path) -> dict:
    data = json.loads(cert_path.read_text())
    buckets = data["k5_proof_5_19_certificates"]

    # 1. Independently build expected exhaustive 912-leaf partition of ALL 384 valid (h, z) states!
    expected_keys: Set[Tuple[str, str]] = set()
    for h in [None, 1, 2, 3, 4]:
        for mask in range(128):
            z = tuple((mask >> b) & 1 for b in range(7))
            if h is not None and z[h] == 1:
                continue
            zkey = "".join(map(str, z))
            if h in (None, 1, 4):
                bn = "h=none" if h is None else f"h={h}"
                expected_keys.add((bn, zkey))
            elif h == 3:
                for sr, eL, eR in [(0, None, None), (1, False, False), (1, False, True), (1, True, False), (1, True, True)]:
                    expected_keys.add((f"h=3 sr={sr} eL={eL} eR={eR}", zkey))
            elif h == 2:
                for sr, eL, eR in [(0, None, None), (1, False, False), (1, False, True), (1, True, False)]:
                    expected_keys.add((f"h=2 sr={sr} eL={eL} eR={eR}", zkey))
                if z[1] == 1 and z[2] == 0 and z[3] == 1 and z[4] == 1:
                    subs = ["Y1", "Y2a", "Y2b"] if z[5] == 0 else ["Z_notouch", "Zt_a", "Zt_b"]
                    for sub in subs:
                        expected_keys.add((f"h=2 rigid D2 ({sub})", zkey))
                else:
                    expected_keys.add(("h=2 sr=1 eL=True eR=True (direct/Lemma C)", zkey))

    actual_keys: Set[Tuple[str, str]] = set()
    for bname, leaves in buckets.items():
        for zkey in leaves:
            actual_keys.add((bname, zkey))

    assert actual_keys == expected_keys, (
        f"Leaf partition mismatch! missing={len(expected_keys - actual_keys)}, extra={len(actual_keys - expected_keys)}"
    )
    assert len(actual_keys) == 912

    # 2. Independently replay ALL 912 leaves from scratch!
    n_forcing_steps = 0
    n_round0 = 0
    n_forced_leaves = 0
    motif_groups: Dict[Tuple, List[str]] = defaultdict(list)

    for bname, leaves in sorted(buckets.items()):
        h, sr, eL, eR, rsub = parse_bucket_spec(bname)
        for zkey, rec in sorted(leaves.items()):
            assert rec["proved"] is True, f"Unproved leaf {bname} {zkey}"
            z = tuple(int(ch) for ch in zkey)
            fr = tuple(rec["flat_run"]) if rec["flat_run"] is not None else None
            st = AxiomaticStripState(h=h, z=z, flat_run=fr, sr_adj=sr, eL=eL, eR=eR, rigid_sub=rsub)

            # Group trace steps by round (matching simultaneous round refresh!)
            trace = rec["trace"]
            if not trace:
                n_round0 += 1
            else:
                n_forced_leaves += 1
            rounds_map: Dict[int, List[dict]] = defaultdict(list)
            for step in trace:
                rounds_map[step["round"]].append(step)
            for rd in sorted(rounds_map):
                # Phase A: Verify every step in Round `rd` against the exact pre-round state
                # (Wait: note in D2_Y2a/Y2b/Zt_a/Zt_b, x1 may be forced in the same round right after w* is installed
                #  inside prove_certified! Handle lattice_force simultaneously first, then sequential D2 steps!)
                lat_steps = [s for s in rounds_map[rd] if s["rule"] == "lattice_force"]
                d2_steps = [s for s in rounds_map[rd] if s["rule"] != "lattice_force"]
                lat_actions: List[Tuple[str, object]] = []
                for step in lat_steps:
                    lat_actions.extend(st.verify_round_step(step))
                    n_forcing_steps += 1
                if lat_actions:
                    # Commit lattice additions (do NOT refresh yet if D2 steps ran before refresh in prover,
                    # actually verify D2 steps against current state matching prover order!)
                    st.commit_round_actions(lat_actions)
                for step in d2_steps:
                    d2_acts = st.verify_round_step(step)
                    n_forcing_steps += 1
                    st.commit_round_actions(d2_acts)

            st.check_witness(rec["final_S"], rec["final_N"], is_final=True)

            # Record motif for canonical compressed case tree
            trace_sig = tuple((s["round"], s["rule"], s["at"], tuple(sorted(s["added"]))) for s in trace)
            motif_key = (bname, fr, trace_sig, tuple(rec["final_S"]), rec["final_N"])
            motif_groups[motif_key].append(zkey)

    # 3. Compress canonical motifs by collapsing don't-care z-bits
    compressed_table = []
    for (bname, fr, trace_sig, fS, fN), z_list in sorted(
        motif_groups.items(), key=lambda kv: (kv[0][0], kv[0][1] or (-1, -1), kv[0][2], kv[0][3], kv[0][4])
    ):
        patterns = compress_z_patterns(z_list)
        compressed_table.append({
            "bucket": bname,
            "z_patterns": patterns,
            "leaf_count": len(z_list),
            "flat_run": list(fr) if fr is not None else None,
            "n_forcing_steps": len(trace_sig),
            "final_S": list(fS),
            "final_N": fN,
            "ratio": f"{len(fS)}/{len(fS) + fN}",
        })

    return {
        "verified": True,
        "leaves_verified": len(actual_keys),
        "round0_leaves": n_round0,
        "forced_leaves": n_forced_leaves,
        "forcing_steps_verified": n_forcing_steps,
        "canonical_motifs": len(compressed_table),
        "compressed_case_tree": compressed_table,
    }


def main() -> None:
    cert_path = Path(__file__).resolve().parent.parent / "certificates" / "cert_5_19.json"
    summary = verify_certificate_file(cert_path)
    print(
        f"STANDALONE ZERO-SHARED-CODE VERIFIER PASSED: "
        f"{summary['leaves_verified']}/912 leaves "
        f"({summary['round0_leaves']} Round-0 + {summary['forced_leaves']} forced, "
        f"{summary['forcing_steps_verified']} forcing steps verified, "
        f"compressed to {summary['canonical_motifs']} canonical proof motifs)!",
        flush=True,
    )
    Path("/tmp/verify_cert_5_19_standalone_out.json").write_text(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
