module

public import Erdos1066.Lower19_72_OuterGeomDischarge
public import Erdos1066.Lower19_72_OuterS3Exec

@[expose] public section

/-!
# Outer-Boundary Clean Run with Merged Apices (`v10` merged-`t` executor layer)

`OuterCleanV10.CleanV10Inv` keeps every clean column in the `p/q` model: merged rhombus apices
`t_k` and interior upper flanks are complement-charged neighbors of `q_k`. This file adds the
*merged-`t`* run layer: the invariant `MergedTCore` / `MergedTRunInv` allows a deferred merged
apex `tPrev`, an open right flank `sPrev` and an open left flank `rCur`, so that the genuine
`v10` column transitions (`t_ex`, `s_km1_op`, `r_k_op`, `close_t_now`, `te`, `q_ext_k`) can be
executed with their exact `RunColStep` parameters.

## Mechanism: the reserved set `U`

All upper vertices that a later column wants to treat as a merged apex or an open flank are kept
in a *reserved set* `U`: members of `U` are unprocessed, un-charged, not deferred, and
`RunCompl` is only required outside `Wx ∪ runFutureSet ∪ U`. Reservation is the zero-cost
`preSwap` (`eraseChargedRun`, `soundPool10_preSwap`) and is performed once (`mergedTCore_reserve`).
Every column step consumes its `tCur` / `sNext` / `rCurNext` from `U`; separation of reserved
vertices from closed processed vertices is then a *consequence* of `RunFrontierCov`
(`MergedTCore.reserved_far`), not a per-step hypothesis.

## Contents

* **Section 0:** private membership / interval-separation helpers.
* **Section 1:** `V10ColState`; shared upper neighbor of two consecutive apices
  (`mergedApex`, `shared_upper_eq_mergedApex`, `shared_upper_unique`); degree-6 bounds on `te`
  (`ext_card_add_le_six`, `te_le_four`, `te_le_three`, `te_le_two`).
* **Section 2:** interval-level invariant `MergedTCore`, conversions from / to
  `CleanV10Core`, reservation, the column datum `MergedTColData` and the general column step
  `mergedTCore_step` (ALL `RunColStep` fields proved from the invariant and the datum).
* **Section 3:** window-level `MergedTRunInv`, entries `mergedT_init_fromFrontier`,
  `mergedT_init_fromM1`, column step `mergedT_col_step`, exits `mergedT_extract_std`,
  `mergedT_extract_m1In`, `mergedT_extract_open6` (general, with open `tPrev` / `sPrev`) and
  `mergedT_extract_open6Compl`.
* **Section 4:** fixed-point engine `FixPoolTable` with Boolean checker `closedOK`
  (`checkFixEdge` on every listed transition), run theorem `mergedT_fixpoint_run`, exits
  `mergedT_fixpoint_exit_std`, `mergedT_fixpoint_exit_open6`, and the single-interval long-run
  elimination `mergedT_fixpoint_refute_single`.
* **Section 5:** `m5i` corner bridge with merged-`t` clean sides `m5i_corner_mergedT`.

## Explicit inputs that are NOT discharged here

* the per-column geometric datum `MergedTColData` (which vertices of `U` are consumed, the
  neighbor set of the merged apex, non-adjacency of flanks to the next apices, the external
  counts `te`, `q_ext_k`);
* `ReserveOK` at reservation time (reserved vertices are not adjacent to processed vertices
  other than the active apex / merged apex);
* ownership (`OwnedBefore`) of a merged apex entering `proc` (`htown` of `mergedT_col_step`);
* the `std` / `m1In` exits are the *flushed* exits (`tPrev = sPrev = none`, `U = ∅`: the last
  merged apex is closed with `close_t_now` or one conservative column); only the `open6` exit is
  general in `tPrev` / `sPrev`;
* corner / defect composition: only the `m5i` corner bridge `m5i_corner_mergedT` (Section 5,
  flushed merged-`t` left side → corner → merged-`t` right side with a fresh reservation) is
  stated here. The unified `WinInv2 → WinInv2` executors `m5i_mergedT_winInv2_step_*`,
  `mnti_mergedT_winInv2_step_*` and the `A5` / `Ant` / `m5e` / `mnte` bridges are NOT stated in
  this file; they are reachable only by flushing to `CleanV10Inv` (`MergedTRunInv.toClean`) and
  applying the existing `OuterCornerBridge` / `OuterMntiExec` / `OuterGeomDischarge` executors.
-/

namespace Erdos1066.Lower19_72.OuterMergedT

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.GeomBook
open Erdos1066.Lower19_72.ConeChord
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.CertCheck
open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPRun (DP10 RunFrontier SoundDP10 RunColStep insOpt)
open Erdos1066.Lower19_72.DPM1
open Erdos1066.Lower19_72.DPBridge
open Erdos1066.Lower19_72.DPCorner
open Erdos1066.Lower19_72.DPRuleCheck hiding poolCloseS13
open Erdos1066.Lower19_72.DPPeriodicity
open Erdos1066.Lower19_72.DPEval
open Erdos1066.Lower19_72.OuterDecomp
open Erdos1066.Lower19_72.OuterChord
open Erdos1066.Lower19_72.OuterInterval
open Erdos1066.Lower19_72.OuterStripGeo
open Erdos1066.Lower19_72.OuterColGeo
open Erdos1066.Lower19_72.OuterClose
open Erdos1066.Lower19_72.OuterChordBridge
open Erdos1066.Lower19_72.OuterExactOffset
open Erdos1066.Lower19_72.OuterWindowBridge
open Erdos1066.Lower19_72.OuterWindowSound
open Erdos1066.Lower19_72.OuterWindowChord
open Erdos1066.Lower19_72.OuterStepBridge
open Erdos1066.Lower19_72.OuterRunBridge
open Erdos1066.Lower19_72.OuterCertRunner
open Erdos1066.Lower19_72.OuterIntervalDP
open Erdos1066.Lower19_72.OuterPreSwap
open Erdos1066.Lower19_72.OuterPrefixDAG
open Erdos1066.Lower19_72.OuterCertVerifier
open Erdos1066.Lower19_72.OuterChordCert
open Erdos1066.Lower19_72.OuterChordWindow
open Erdos1066.Lower19_72.OuterChordApply
open Erdos1066.Lower19_72.OuterRunFix
open Erdos1066.Lower19_72.OuterGeomBridge
open Erdos1066.Lower19_72.OuterWindowExec
open Erdos1066.Lower19_72.OuterWindowSteps
open Erdos1066.Lower19_72.OuterWindowTrans
open Erdos1066.Lower19_72.OuterColSteps
open Erdos1066.Lower19_72.OuterStripExec
open Erdos1066.Lower19_72.OuterStripRun
open Erdos1066.Lower19_72.OuterIntraSep
open Erdos1066.Lower19_72.OuterDispatch
open Erdos1066.Lower19_72.OuterCleanRun
open Erdos1066.Lower19_72.OuterMidCorner
open Erdos1066.Lower19_72.OuterCleanV10
open Erdos1066.Lower19_72.OuterGeomDischarge

/-! ## Section 0: Local Membership Helpers & Interval Separation -/

private lemma mt_mem_insOpt {o : Option Plane} {s : Finset Plane} {x : Plane} :
    x ∈ insOpt o s ↔ o = some x ∨ x ∈ s := by
  classical
  cases o with
  | none => simp [insOpt]
  | some v => simp [insOpt, eq_comm]

private lemma mt_mem_runDeferred {M : MinimalCounterexample19_72} (F : RunFrontier M) (x : Plane) :
    x ∈ runDeferred F ↔
      x = F.pPrev ∨ x = F.qPrev ∨ F.tPrev = some x ∨ F.sPrev = some x ∨ F.rCur = some x ∨
        F.rNext = some x := by
  classical
  simp [runDeferred, mt_mem_insOpt]

/-- `p_{j₁}` vs `q_{j₂}` (`j₁ + 1 ≤ j₂ < D`). -/
private lemma mt_pq_right {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {j₁ j₂ : ℕ} (h12 : j₁ + 1 ≤ j₂) (hj2 : j₂ < intLen C r) :
    dist (ivP C r j₁) (ivQ C r j₂) ≠ 1 ∧ ivP C r j₁ ≠ ivQ C r j₂ :=
  (interval_p_q_dist_gt_one_right C r hT h12 hj2).2

/-- `q_{j₁}` vs `p_{j₂}` (`j₁ + 2 ≤ j₂ ≤ D`). -/
private lemma mt_pq_left {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {j₁ j₂ : ℕ} (h12 : j₁ + 2 ≤ j₂) (hj2 : j₂ ≤ intLen C r) :
    dist (ivQ C r j₁) (ivP C r j₂) ≠ 1 ∧ ivQ C r j₁ ≠ ivP C r j₂ :=
  (interval_p_q_dist_gt_one_left C r hT h12 hj2).2

/-- `q_{j₁}` vs `q_{j₂}` (`j₁ + 2 ≤ j₂ < D`). -/
private lemma mt_qq_sep {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {j₁ j₂ : ℕ} (h12 : j₁ + 2 ≤ j₂) (hj2 : j₂ < intLen C r) :
    dist (ivQ C r j₁) (ivQ C r j₂) ≠ 1 ∧ ivQ C r j₁ ≠ ivQ C r j₂ :=
  (interval_q_q_dist_gt_one C r hT h12 hj2).2

/-- `p_{j₁}` vs `p_{j₂}` (`j₁ + 2 ≤ j₂ ≤ D`). -/
private lemma mt_pp_sep {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) {j₁ j₂ : ℕ} (h12 : j₁ + 2 ≤ j₂) (hj2 : j₂ ≤ intLen C r) :
    dist (ivP C r j₁) (ivP C r j₂) ≠ 1 ∧ ivP C r j₁ ≠ ivP C r j₂ :=
  (interval_p_p_dist_gt_one C r h12 hj2).2

/-- Distinct boundary vertices `p_{j₁} ≠ p_{j₂}` (`j₁ < j₂ ≤ D + 1`). -/
private lemma mt_ivP_ne {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) {j₁ j₂ : ℕ} (h : j₁ < j₂) (h2 : j₂ ≤ intLen C r + 1) :
    ivP C r j₁ ≠ ivP C r j₂ := by
  have hD5 := intLen_add_five_le_verts_length C r
  intro heq
  have hidx : intVert C r j₁ = intVert C r j₂ := C.poly.v_inj heq
  have hsh : intVert C r j₂ = shiftVert C (intVert C r j₁) (j₂ - j₁) := by
    show shiftVert C (deg3Idx C r) j₂ = shiftVert C (shiftVert C (deg3Idx C r) j₁) (j₂ - j₁)
    rw [shiftVert_add]; congr 1; omega
  refine shiftVert_ne_self_of_pos_lt C (intVert C r j₁) (by omega : 1 ≤ j₂ - j₁) (by omega) ?_
  rw [← hsh]; exact hidx.symm

/-- `p_j ≠ q_j`, `p_{j+1} ≠ q_j`. -/
private lemma mt_ivQ_ne_base {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (j : ℕ) :
    ivQ C r j ≠ ivP C r j ∧ ivQ C r j ≠ ivP C r (j + 1) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hd := (ivQ_dists C r j).1
    rw [h, dist_self] at hd; norm_num at hd
  · have hd := (ivQ_dists C r j).2
    rw [h, dist_self] at hd; norm_num at hd

/-- Exact neighbor set of a degree-4 tri-tri interval vertex `p_{m+1}`. -/
private lemma mt_nb_deg4 {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (m : ℕ)
    (hdeg : (unitNbs M.X (ivP C r (m + 1))).card = 4)
    (htri0 : isTriEdge M.X C (intVert C r m))
    (htri1 : isTriEdge M.X C (intVert C r (m + 1))) :
    unitNbs M.X (ivP C r (m + 1)) =
      {ivP C r m, ivP C r (m + 2), ivQ C r m, ivQ C r (m + 1)} := by
  have h := (deg4_tri_tri_unitNbs C (intVert C r (m + 1)) hdeg
    (by rw [prev_intVert_succ]; exact htri0) htri1).2.2.2.2.2.2.2
  rw [prev_intVert_succ, next_intVert] at h
  exact h

/-- Distinctness of the remaining reserved vertices from the new column `(p_{m+1}, q_{m+1})`. -/
private lemma mt_fut_succ_ne {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6) {E m : ℕ}
    (hE : E ≤ intLen C r)
    (h1 : ivP C r (m + 1) ≠ ivP C r (m + 2)) (h2 : ivQ C r (m + 1) ≠ ivP C r (m + 2))
    (h3 : ivQ C r (m + 2) ≠ ivQ C r (m + 1))
    {y : Plane} (hy : y ∈ runFutureSet C r E (m + 1)) :
    y ≠ ivP C r (m + 1) ∧ y ≠ ivQ C r (m + 1) := by
  obtain ⟨-, hj | hj⟩ := (mem_runFutureSet_iff C r E (m + 1)).mp hy
  · obtain ⟨j, hj1, hjE, rfl⟩ := hj
    by_cases hj2 : j = m + 2
    · subst hj2; exact ⟨h1.symm, h2.symm⟩
    · exact ⟨(mt_pp_sep C r (by omega) (by omega)).2.symm,
        (mt_pq_left C r hT (by omega) (by omega)).2.symm⟩
  · obtain ⟨j, hj1, hjE, rfl⟩ := hj
    refine ⟨(mt_pq_right C r hT (by omega) (by omega)).2.symm, ?_⟩
    by_cases hj2 : j = m + 2
    · subst hj2; exact h3
    · exact (mt_qq_sep C r hT (by omega) (by omega)).2.symm

/-- Processed set of the next frontier of a column step. -/
private lemma mt_colProc_iff {M : MinimalCounterexample19_72} {F : RunFrontier M}
    {a b c d e f g h i j : Bool} {te qe : Nat}
    (S : RunColStep F a b c d e f g h i j te qe) (v : Plane) :
    v ∈ S.nextFrontier.proc ↔ v = S.pK ∨ v = S.qK ∨ S.tCur = some v ∨ v ∈ F.proc := by
  classical
  show v ∈ DPRun.colNextProc F S.pK S.qK S.tCur ↔ _
  simp [DPRun.colNextProc, mt_mem_insOpt]

/-- Charged set of the next frontier of a column step with no next-left flank. -/
private lemma mt_colCharged_iff {M : MinimalCounterexample19_72} {F : RunFrontier M}
    {a b c d e f g h i cl : Bool} {te qe : Nat}
    (S : RunColStep F a b c d e f g h i cl te qe) (hrNN : S.rNextNext = none) (v : Plane) :
    v ∈ S.nextFrontier.charged ↔
      ((cl = true ∧ S.tCur = some v) ∨ F.sPrev = some v ∨ F.rCur = some v ∨ F.tPrev = some v ∨
        v = F.pPrev ∨ v = F.qPrev ∨ v ∈ F.charged) ∧
      ¬ (S.sNext = some v ∨ S.rCurNext = some v) := by
  classical
  show v ∈ DPRun.colNextCharged F S.tCur cl \ DPRun.colFlanks S.sNext S.rCurNext S.rNextNext ↔ _
  rw [hrNN]
  cases cl <;> simp [DPRun.colNextCharged, DPRun.colFlanks, mt_mem_insOpt]

/-- Deferred merged apex of the next frontier of a column step. -/
private lemma mt_colTPrev_iff {M : MinimalCounterexample19_72} {F : RunFrontier M}
    {a b c d e f g h i cl : Bool} {te qe : Nat}
    (S : RunColStep F a b c d e f g h i cl te qe) (v : Plane) :
    S.nextFrontier.tPrev = some v ↔ cl = false ∧ S.tCur = some v := by
  show (if cl = true then none else S.tCur) = some v ↔ _
  cases cl <;> simp

/-- Deferred set of the next frontier of a column step with no next-left flank. -/
private lemma mt_colDeferred_iff {M : MinimalCounterexample19_72} {F : RunFrontier M}
    {a b c d e f g h i cl : Bool} {te qe : Nat}
    (S : RunColStep F a b c d e f g h i cl te qe) (hrNN : S.rNextNext = none) (v : Plane) :
    v ∈ runDeferred S.nextFrontier ↔
      v = S.pK ∨ v = S.qK ∨ (cl = false ∧ S.tCur = some v) ∨ S.sNext = some v ∨
        S.rCurNext = some v := by
  classical
  rw [mt_mem_runDeferred, mt_colTPrev_iff]
  show v = S.pK ∨ v = S.qK ∨ (cl = false ∧ S.tCur = some v) ∨ S.sNext = some v ∨
    S.rCurNext = some v ∨ S.rNextNext = some v ↔ _
  rw [hrNN]
  simp

private lemma mt_blockOf_succ (la t : Nat) : blockOf la (t + 1) = blockOf la t + 1 := by
  by_cases hla : la = 1 <;> simp [blockOf, hla]

/-- `blockOf rule.la t` is a valid block index for every `t < rule.nodes.length`. -/
private lemma mt_blockOf_lt {nodeGeom : Nat → GeomBlockSpec} {rule : RuleSpec} {t : Nat}
    (ht : t < rule.nodes.length) :
    blockOf rule.la t < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length := by
  rw [ruleBlocks_length]; by_cases h1 : rule.la = 1 <;> simp [blockOf, h1] <;> omega

/-! ## Section 1: `v10` Column States, Shared Upper Neighbor, `te` Bounds -/

/-- **`v10` column state** of a clean apex `q_k`: which upper slots (left `L`, right `R`) carry an
upper neighbor, and whether a further external neighbor is present.
`st2 = "2"` (both slots), `st1L = "1L"`, `st1R = "1R"`, `st1X = "1X"` (one external neighbor in
no slot), `st0 = "0"`, `st3 = "3"` (both slots plus one external neighbor). -/
inductive V10ColState where
  | st2 | st1L | st1R | st1X | st0 | st3
  deriving DecidableEq, Repr

namespace V10ColState

/-- The left upper slot of `q_k` is occupied. -/
def hasL : V10ColState → Bool
  | st2 => true | st1L => true | st3 => true | _ => false

/-- The right upper slot of `q_k` is occupied. -/
def hasR : V10ColState → Bool
  | st2 => true | st1R => true | st3 => true | _ => false

/-- External count `q_ext_k` of the apex itself (`1` for `"1X"` and `"3"`). -/
def qExt : V10ColState → Nat
  | st1X => 1 | st3 => 1 | _ => 0

/-- State `"3"`. -/
def is3 : V10ColState → Bool
  | st3 => true | _ => false

/-- A merged apex `t_{k-1}` between columns `k-1` and `k` may exist only when the right slot of
`q_{k-1}` and the left slot of `q_k` are both occupied. -/
def mayMerge (a b : V10ColState) : Bool := a.hasR && b.hasL

/-- Open right flank flag `s_{k-1}`: right slot occupied and not merged. -/
def sOp (a : V10ColState) (t_ex : Bool) : Bool := a.hasR && !t_ex

/-- Open left flank flag `r_k`: left slot occupied and not merged. -/
def rOp (b : V10ColState) (t_ex : Bool) : Bool := b.hasL && !t_ex

theorem sOp_false_of_merge (a : V10ColState) : a.sOp true = false := by
  simp [sOp]

theorem rOp_false_of_merge (b : V10ColState) : b.rOp true = false := by
  simp [rOp]

end V10ColState

/-- The rhombus vertex `q_j + q_{j+1} - p_{j+1}` over the edge `q_j q_{j+1}`: the only possible
position of a merged apex `t_j`. -/
noncomputable def mergedApex {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (j : ℕ) : Plane :=
  ivQ C r j + ivQ C r (j + 1) - ivP C r (j + 1)

/-- **Shared upper neighbor of two consecutive apices.** On a monotone interval, a common unit
neighbor of `q_j` and `q_{j+1}` other than `p_{j+1}` is the rhombus vertex `mergedApex C r j`. -/
theorem shared_upper_eq_mergedApex {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6) {j : ℕ}
    (hj : j + 1 < intLen C r) {u : Plane}
    (h1 : dist (ivQ C r j) u = 1) (h2 : dist (ivQ C r (j + 1)) u = 1)
    (hne : u ≠ ivP C r (j + 1)) : u = mergedApex C r j := by
  have hqq := (ivQ_succ_dist_ge_one C r hT hj).2
  have hc1 : dist (ivQ C r j) (ivP C r (j + 1)) = 1 := by
    rw [dist_comm]; exact (ivQ_dists C r j).2
  have hc2 : dist (ivQ C r (j + 1)) (ivP C r (j + 1)) = 1 := by
    rw [dist_comm]; exact (ivQ_dists C r (j + 1)).1
  rcases unit_common_nb_eq_or_rhombus hc1 hc2 h1 h2 hqq with h | h
  · exact absurd h hne
  · exact h

/-- **Uniqueness of the merged apex `t_j`.** Two common unit neighbors of `q_j`, `q_{j+1}` other
than `p_{j+1}` coincide. -/
theorem shared_upper_unique {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6) {j : ℕ}
    (hj : j + 1 < intLen C r) {u v : Plane}
    (hu1 : dist (ivQ C r j) u = 1) (hu2 : dist (ivQ C r (j + 1)) u = 1)
    (hune : u ≠ ivP C r (j + 1))
    (hv1 : dist (ivQ C r j) v = 1) (hv2 : dist (ivQ C r (j + 1)) v = 1)
    (hvne : v ≠ ivP C r (j + 1)) : u = v := by
  rw [shared_upper_eq_mergedApex C r hT hj hu1 hu2 hune,
    shared_upper_eq_mergedApex C r hT hj hv1 hv2 hvne]

/-- **Degree-6 budget of an external count.** If `S` is a set of unit neighbors of `t` disjoint
from the counted set `ch`, then `|N(t) ∩ ch| + |S| ≤ 6`. -/
theorem ext_card_add_le_six (M : MinimalCounterexample19_72) {t : Plane} (ht : t ∈ M.X)
    {ch S : Finset Plane} (hS : S ⊆ unitNbs M.X t) (hdis : Disjoint S ch) :
    (unitNbs M.X t ∩ ch).card + S.card ≤ 6 := by
  classical
  have h1 : (unitNbs M.X t ∩ ch) ∪ S ⊆ unitNbs M.X t :=
    Finset.union_subset Finset.inter_subset_left hS
  have h2 : Disjoint (unitNbs M.X t ∩ ch) S :=
    (hdis.mono_right Finset.inter_subset_right).symm
  have h3 := Finset.card_le_card h1
  rw [Finset.card_union_of_disjoint h2] at h3
  exact h3.trans (M.deg_le_six ht)

/-- `te ≤ 4`: the two parents `a`, `b` of a merged apex are never counted. -/
theorem te_le_four (M : MinimalCounterexample19_72) {t a b : Plane} (ht : t ∈ M.X)
    {ch : Finset Plane} (ha : a ∈ unitNbs M.X t) (hb : b ∈ unitNbs M.X t) (hab : a ≠ b)
    (hac : a ∉ ch) (hbc : b ∉ ch) : (unitNbs M.X t ∩ ch).card ≤ 4 := by
  classical
  have h := ext_card_add_le_six M ht (ch := ch) (S := {a, b})
    (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact ha
        · exact hb)
    (by rw [Finset.disjoint_left]; intro x hx hc
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hac hc
        · exact hbc hc)
  rw [Finset.card_pair hab] at h
  omega

/-- `te ≤ 3`: three pairwise distinct uncounted neighbors (the two parents and e.g. the previous
merged apex or an open flank). -/
theorem te_le_three (M : MinimalCounterexample19_72) {t a b c : Plane} (ht : t ∈ M.X)
    {ch : Finset Plane} (ha : a ∈ unitNbs M.X t) (hb : b ∈ unitNbs M.X t)
    (hc : c ∈ unitNbs M.X t) (hab : a ≠ b) (hac' : a ≠ c) (hbc' : b ≠ c)
    (hac : a ∉ ch) (hbc : b ∉ ch) (hcc : c ∉ ch) : (unitNbs M.X t ∩ ch).card ≤ 3 := by
  classical
  have h := ext_card_add_le_six M ht (ch := ch) (S := {a, b, c})
    (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact ha
        · exact hb
        · exact hc)
    (by rw [Finset.disjoint_left]; intro x hx hx'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hac hx'
        · exact hbc hx'
        · exact hcc hx')
  have h3 : ({a, b, c} : Finset Plane).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac']), Finset.card_pair hbc']
  omega

/-- `te ≤ 2`: four pairwise distinct uncounted neighbors (the two parents and both neighboring
merged apices / reserved upper vertices). -/
theorem te_le_two (M : MinimalCounterexample19_72) {t a b c d : Plane} (ht : t ∈ M.X)
    {ch : Finset Plane} (ha : a ∈ unitNbs M.X t) (hb : b ∈ unitNbs M.X t)
    (hc : c ∈ unitNbs M.X t) (hd : d ∈ unitNbs M.X t)
    (hab : a ≠ b) (hac' : a ≠ c) (had' : a ≠ d) (hbc' : b ≠ c) (hbd' : b ≠ d) (hcd' : c ≠ d)
    (hac : a ∉ ch) (hbc : b ∉ ch) (hcc : c ∉ ch) (hdc : d ∉ ch) :
    (unitNbs M.X t ∩ ch).card ≤ 2 := by
  classical
  have h := ext_card_add_le_six M ht (ch := ch) (S := {a, b, c, d})
    (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact ha
        · exact hb
        · exact hc
        · exact hd)
    (by rw [Finset.disjoint_left]; intro x hx hx'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact hac hx'
        · exact hbc hx'
        · exact hcc hx'
        · exact hdc hx')
  have h4 : ({a, b, c, d} : Finset Plane).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac', had']),
      Finset.card_insert_of_notMem (by simp [hbc', hbd']), Finset.card_pair hcd']
  omega

/-! ## Section 2: Interval-Level Invariant `MergedTCore` and the General Column Step -/

/-- **Interval-level merged-`t` run invariant after column `m`** (`pPrev = p_m`, `qPrev = q_m`)
of interval `r`, with end index `E`, extra reserved set `Wx` and reserved upper set `U`.
Generalizes `CleanV10Core` (which is the case `tPrev = sPrev = none`, `U = ∅`):

* `htPrev_spec`: a deferred merged apex `t_{m-1}` is outside `Wx` and all its neighbors are the
  active apex `q_m`, charged, or reserved;
* `hsPrev_spec` / `hrCur_spec`: an open right flank `s_{m-1}` / left flank `r_m` is outside the
  reserved sets and not adjacent to the next apex `q_{m+1}`;
* `hcompl`: complement coverage outside `Wx ∪ runFutureSet C r E m ∪ U`;
* `hU`: reserved upper vertices are unprocessed, un-charged, not deferred and outside the other
  reserved sets;
* the remaining fields are those of `CleanV10Core` (`hproc_ch` exempts the deferred apex). -/
structure MergedTCore {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (E m : ℕ) (Wx U : Finset Plane) (F : RunFrontier M) : Prop where
  hm_pos : 1 ≤ m
  hm_end : m + 2 ≤ E
  hend : E ≤ intLen C r
  hcov : RunFrontierCov C F (intVert C r m)
  hqPrev : F.qPrev = ivQ C r m
  hrNext_spec : F.rNext = none
  htPrev_spec : ∀ t0, F.tPrev = some t0 →
    t0 ∉ Wx ∧ unitNbs M.X t0 ⊆ insert F.qPrev (F.charged ∪ U)
  hsPrev_spec : ∀ u, F.sPrev = some u →
    u ∉ Wx ∧ u ∉ runFutureSet C r E m ∧ dist (ivQ C r (m + 1)) u ≠ 1
  hrCur_spec : ∀ u, F.rCur = some u →
    u ∉ Wx ∧ u ∉ runFutureSet C r E m ∧ dist (ivQ C r (m + 1)) u ≠ 1
  hpPrev_nbs : unitNbs M.X F.pPrev ⊆ insert (ivP C r (m + 1)) (insert F.qPrev F.charged)
  hcompl : RunCompl F (Wx ∪ runFutureSet C r E m ∪ U)
  hfresh : ∀ y ∈ runFutureSet C r E m, y ∉ F.proc ∧ y ∉ F.charged
  hU : ∀ u ∈ U, u ∈ M.X ∧ u ∉ F.proc ∧ u ∉ F.charged ∧ u ∉ runDeferred F ∧ u ∉ Wx ∧
    u ∉ runFutureSet C r E m
  hWx_sep : ∀ y ∈ Wx, (∀ j, j + 2 ≤ E → dist (ivQ C r j) y ≠ 1 ∧ ivQ C r j ≠ y) ∧
    (∀ j, j ≤ E → ivP C r j ≠ y)
  hWx_ch : ∀ y ∈ Wx, y ∉ F.charged
  hproc_ch : ∀ x ∈ F.proc, x ≠ F.pPrev → x ≠ F.qPrev → F.tPrev ≠ some x →
    x ∈ F.charged ∨ ∀ j, m ≤ j → j < E → dist x (ivQ C r j) ≠ 1

/-- The active boundary vertex of a `MergedTCore` frontier is `p_m`. -/
theorem MergedTCore.hpPrev {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {E m : ℕ} {Wx U : Finset Plane} {F : RunFrontier M}
    (h : MergedTCore C r E m Wx U F) : F.pPrev = ivP C r m :=
  h.hcov.hpPrev

/-- A closed processed vertex is never adjacent to an un-charged, non-deferred vertex. -/
theorem MergedTCore.closed_far {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {E m : ℕ} {Wx U : Finset Plane} {F : RunFrontier M}
    (h : MergedTCore C r E m Wx U F) {x : Plane} (hx : x ∈ F.proc)
    (hact : ¬ runIsActive F x) {y : Plane} (hyX : y ∈ M.X) (hyc : y ∉ F.charged)
    (hyd : y ∉ runDeferred F) : dist x y ≠ 1 := by
  intro hd
  rcases Finset.mem_union.mp
    (h.hcov.hcov_inner x hx hact (Finset.mem_filter.mpr ⟨hyX, hd⟩)) with hc | hdf
  · exact hyc hc
  · exact hyd hdf

/-- Reserved run vertices are not deferred. -/
theorem MergedTCore.fut_not_deferred {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {E m : ℕ} {Wx U : Finset Plane} {F : RunFrontier M}
    (h : MergedTCore C r E m Wx U F) {y : Plane} (hy : y ∈ runFutureSet C r E m) :
    y ∉ runDeferred F := by
  intro hdf
  rcases (mt_mem_runDeferred F y).mp hdf with h1 | h1 | h1 | h1 | h1 | h1
  · exact (h.hfresh y hy).1 (h1 ▸ F.hp_mem)
  · exact (h.hfresh y hy).1 (h1 ▸ F.hq_mem)
  · exact (h.hfresh y hy).1 (F.ht_mem y h1).1
  · exact (h.hsPrev_spec y h1).2.1 hy
  · exact (h.hrCur_spec y h1).2.1 hy
  · rw [h.hrNext_spec] at h1; cases h1

/-- Under `MergedTCore`, a closed processed vertex is never adjacent to a reserved run vertex. -/
theorem MergedTCore.sep_future {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {E m : ℕ} {Wx U : Finset Plane} {F : RunFrontier M}
    (h : MergedTCore C r E m Wx U F) {x : Plane} (hx : x ∈ F.proc)
    (hact : ¬ runIsActive F x) {y : Plane} (hy : y ∈ runFutureSet C r E m) : dist x y ≠ 1 :=
  h.closed_far hx hact ((mem_runFutureSet_iff C r E m).mp hy).1 (h.hfresh y hy).2
    (h.fut_not_deferred hy)

/-- **Separation of reserved upper vertices.** A processed neighbor of a reserved vertex `u ∈ U`
is the active apex `q_m` or the deferred merged apex `t_{m-1}`. -/
theorem MergedTCore.reserved_far {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {E m : ℕ} {Wx U : Finset Plane} {F : RunFrontier M}
    (h : MergedTCore C r E m Wx U F) {u : Plane} (hu : u ∈ U) {x : Plane} (hx : x ∈ F.proc)
    (hd : dist x u = 1) : x = F.qPrev ∨ F.tPrev = some x := by
  classical
  obtain ⟨huX, huP, huC, huD, -, huF⟩ := h.hU u hu
  by_cases hxq : x = F.qPrev
  · exact Or.inl hxq
  by_cases hxt : F.tPrev = some x
  · exact Or.inr hxt
  exfalso
  by_cases hxp : x = F.pPrev
  · have hmem : u ∈ unitNbs M.X F.pPrev :=
      Finset.mem_filter.mpr ⟨huX, by rw [← hxp]; exact hd⟩
    have h3 := h.hpPrev_nbs hmem
    simp only [Finset.mem_insert] at h3
    rcases h3 with h3 | h3 | h3
    · exact huF (by rw [h3]; exact ivP_mem_runFutureSet C r le_rfl (by have := h.hm_end; omega))
    · exact huP (by rw [h3]; exact F.hq_mem)
    · exact huC h3
  · refine h.closed_far hx ?_ huX huC huD hd
    rintro (h1 | h1 | h1)
    · exact hxp h1
    · exact hxq h1
    · exact hxt h1

/-- Every unit neighbor of a remaining apex `q_j` (`m ≤ j < E`) is reserved (`Wx`, run, `U`),
deferred, or already charged. -/
theorem MergedTCore.q_nbs {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {E m : ℕ} {Wx U : Finset Plane} {F : RunFrontier M}
    (hinv : MergedTCore C r E m Wx U F) {j : ℕ} (hj : m ≤ j) (hj' : j < E)
    {v : Plane} (hv : v ∈ unitNbs M.X (ivQ C r j)) :
    v ∈ Wx ∨ v ∈ runFutureSet C r E m ∨ v ∈ U ∨ v ∈ runDeferred F ∨ v ∈ F.charged := by
  classical
  have hvX : v ∈ M.X := (Finset.mem_filter.mp hv).1
  have hdv : dist (ivQ C r j) v = 1 := (Finset.mem_filter.mp hv).2
  by_cases hvWx : v ∈ Wx
  · exact Or.inl hvWx
  by_cases hvW : v ∈ runFutureSet C r E m
  · exact Or.inr (Or.inl hvW)
  by_cases hvU : v ∈ U
  · exact Or.inr (Or.inr (Or.inl hvU))
  by_cases hvP : v ∈ F.proc
  · by_cases hvp : v = F.pPrev
    · exact Or.inr (Or.inr (Or.inr (Or.inl ((mt_mem_runDeferred F v).mpr (Or.inl hvp)))))
    by_cases hvq : v = F.qPrev
    · exact Or.inr (Or.inr (Or.inr (Or.inl ((mt_mem_runDeferred F v).mpr (Or.inr (Or.inl hvq))))))
    by_cases hvt : F.tPrev = some v
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        ((mt_mem_runDeferred F v).mpr (Or.inr (Or.inr (Or.inl hvt)))))))
    rcases hinv.hproc_ch v hvP hvp hvq hvt with hc | hfar
    · exact Or.inr (Or.inr (Or.inr (Or.inr hc)))
    · exact absurd (by rwa [dist_comm]) (hfar j hj hj')
  · have hcd := hinv.hcompl v hvX (fun h => by
      rcases Finset.mem_union.mp h with h | h
      · rcases Finset.mem_union.mp h with h | h
        · exact hvWx h
        · exact hvW h
      · exact hvU h) hvP
    rcases Finset.mem_union.mp hcd with hc | hd
    · exact Or.inr (Or.inr (Or.inr (Or.inr hc)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hd)))

/-- **`CleanV10Core` is the `t`-free, flank-free, reservation-free case of `MergedTCore`.** -/
theorem mergedTCore_of_clean {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {E m : ℕ} {Wx : Finset Plane} {F : RunFrontier M}
    (h : CleanV10Core C r E m Wx F) : MergedTCore C r E m Wx ∅ F where
  hm_pos := h.hm_pos
  hm_end := h.hm_end
  hend := h.hend
  hcov := h.hcov
  hqPrev := h.hqPrev
  hrNext_spec := h.hrNext_spec
  htPrev_spec := fun t0 h0 => by rw [h.htPrev_spec] at h0; cases h0
  hsPrev_spec := fun u h0 => by rw [h.hsPrev_spec] at h0; cases h0
  hrCur_spec := fun u h0 => ⟨(h.hrCur_spec u h0).1, (h.hrCur_spec u h0).2.1,
    (h.hrCur_spec u h0).2.2.2⟩
  hpPrev_nbs := h.hpPrev_nbs
  hcompl := by rw [Finset.union_empty]; exact h.hcompl
  hfresh := h.hfresh
  hU := fun u hu => absurd hu (Finset.notMem_empty u)
  hWx_sep := h.hWx_sep
  hWx_ch := h.hWx_ch
  hproc_ch := fun x hx hp hq _ => h.hproc_ch x hx hp hq

/-- **Flushed `MergedTCore` is `CleanV10Core`.** With no deferred merged apex, no open right
flank and an empty reserved set, the invariant is the `v10` clean-run invariant (the degree-4
hypothesis on `p_{m+1}` recovers the non-adjacency of a pending left flank to `p_{m+1}`). -/
theorem MergedTCore.toClean {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {E m : ℕ} {Wx : Finset Plane} {F : RunFrontier M}
    (h : MergedTCore C r E m Wx ∅ F) (ht : F.tPrev = none) (hs : F.sPrev = none)
    (hdeg1 : (unitNbs M.X (ivP C r (m + 1))).card = 4)
    (htri0 : isTriEdge M.X C (intVert C r m))
    (htri1 : isTriEdge M.X C (intVert C r (m + 1))) : CleanV10Core C r E m Wx F where
  hm_pos := h.hm_pos
  hm_end := h.hm_end
  hend := h.hend
  hcov := h.hcov
  hqPrev := h.hqPrev
  htPrev_spec := ht
  hsPrev_spec := hs
  hrNext_spec := h.hrNext_spec
  hrCur_spec := fun u h0 => by
    classical
    refine ⟨(h.hrCur_spec u h0).1, (h.hrCur_spec u h0).2.1, ?_, (h.hrCur_spec u h0).2.2⟩
    intro hd
    have hmem : u ∈ unitNbs M.X (ivP C r (m + 1)) :=
      Finset.mem_filter.mpr ⟨(F.hr_sub u h0).1, hd⟩
    rw [mt_nb_deg4 C r m hdeg1 htri0 htri1] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    have hE := h.hm_end
    rcases hmem with h1 | h1 | h1 | h1
    · exact (F.hr_sub u h0).2.1 (by rw [h1, ← h.hpPrev]; exact F.hp_mem)
    · exact (h.hrCur_spec u h0).2.1
        (by rw [h1]; exact ivP_mem_runFutureSet C r (by omega) (by omega))
    · exact (F.hr_sub u h0).2.1 (by rw [h1, ← h.hqPrev]; exact F.hq_mem)
    · exact (h.hrCur_spec u h0).2.1
        (by rw [h1]; exact ivQ_mem_runFutureSet C r le_rfl (by omega) htri1)
  hpPrev_nbs := h.hpPrev_nbs
  hcompl := by have := h.hcompl; rwa [Finset.union_empty] at this
  hfresh := h.hfresh
  hWx_sep := h.hWx_sep
  hWx_ch := h.hWx_ch
  hproc_ch := fun x hx hp hq => h.hproc_ch x hx hp hq (by rw [ht]; exact fun h0 => by cases h0)

/-- **Admissibility of a reservation `R`** on a merged-`t` run frontier: every `u ∈ R` is an
unprocessed, non-deferred vertex outside `Wx` and the reserved run set, whose processed
neighbors are at most the active apex `q_m` and the deferred merged apex. -/
def ReserveOK {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (E m : ℕ) (Wx : Finset Plane) (F : RunFrontier M)
    (R : Finset Plane) : Prop :=
  ∀ u ∈ R, u ∈ M.X ∧ u ∉ F.proc ∧ u ∉ runDeferred F ∧ u ∉ Wx ∧ u ∉ runFutureSet C r E m ∧
    ∀ x ∈ F.proc, x ≠ F.qPrev → F.tPrev ≠ some x → dist x u ≠ 1

/-- **Reservation (`mergedTCore_reserve`).** Un-charging an admissible set `R` (zero-cost
`preSwap`) keeps the pool sound and re-establishes `MergedTCore` with reserved set `U ∪ R`. -/
theorem mergedTCore_reserve {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {E m : ℕ} {Wx U : Finset Plane} {F : RunFrontier M}
    {P : List DP10} (h : MergedTCore C r E m Wx U F) (hP : SoundPool10 F P)
    {R : Finset Plane} (hR : ReserveOK C r E m Wx F R) :
    MergedTCore C r E m Wx (U ∪ R) (eraseChargedRun F R) ∧
      SoundPool10 (eraseChargedRun F R) P := by
  classical
  have hch : ∀ v, v ∈ (eraseChargedRun F R).charged ↔ v ∈ F.charged ∧ v ∉ R := fun v =>
    Finset.mem_sdiff
  have hprocR : ∀ v ∈ F.proc, v ∉ R := fun v hv hvR => (hR v hvR).2.1 hv
  have hdefer : runDeferred (eraseChargedRun F R) = runDeferred F := rfl
  have hfarR : ∀ x ∈ F.proc, x ≠ F.qPrev → F.tPrev ≠ some x →
      ∀ v ∈ unitNbs M.X x, v ∉ R := by
    intro x hx hxq hxt v hv hvR
    exact (hR v hvR).2.2.2.2.2 x hx hxq hxt (Finset.mem_filter.mp hv).2
  refine ⟨?_, soundPool10_preSwap R hP⟩
  refine
    { hm_pos := h.hm_pos
      hm_end := h.hm_end
      hend := h.hend
      hcov := ⟨h.hcov.hpPrev, h.hcov.hpPrev2_proc,
        (hch _).mpr ⟨h.hcov.hpPrev2_ch, hprocR _ h.hcov.hpPrev2_proc⟩, ?_⟩
      hqPrev := h.hqPrev
      hrNext_spec := h.hrNext_spec
      htPrev_spec := ?_
      hsPrev_spec := h.hsPrev_spec
      hrCur_spec := h.hrCur_spec
      hpPrev_nbs := ?_
      hcompl := ?_
      hfresh := fun y hy => ⟨(h.hfresh y hy).1, fun hc => (h.hfresh y hy).2 ((hch y).mp hc).1⟩
      hU := ?_
      hWx_sep := h.hWx_sep
      hWx_ch := fun y hy hc => h.hWx_ch y hy ((hch y).mp hc).1
      hproc_ch := ?_ }
  · -- coverage of closed vertices
    intro x hx hact v hv
    have hact' : ¬ runIsActive F x := hact
    rw [hdefer]
    rcases Finset.mem_union.mp (h.hcov.hcov_inner x hx hact' hv) with hc | hd
    · refine Finset.mem_union_left _ ((hch v).mpr ⟨hc, ?_⟩)
      exact hfarR x hx (fun h1 => hact' (Or.inr (Or.inl h1)))
        (fun h1 => hact' (Or.inr (Or.inr h1))) v hv
    · exact Finset.mem_union_right _ hd
  · -- deferred merged apex
    intro t0 h0
    refine ⟨(h.htPrev_spec t0 h0).1, ?_⟩
    intro v hv
    have h3 := (h.htPrev_spec t0 h0).2 hv
    rcases Finset.mem_insert.mp h3 with h3 | h3
    · exact Finset.mem_insert.mpr (Or.inl h3)
    · refine Finset.mem_insert_of_mem ?_
      rcases Finset.mem_union.mp h3 with h3 | h3
      · by_cases hvR : v ∈ R
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ hvR)
        · exact Finset.mem_union_left _ ((hch v).mpr ⟨h3, hvR⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ h3)
  · -- neighbors of `p_m`
    intro v hv
    have h3 := h.hpPrev_nbs hv
    simp only [Finset.mem_insert] at h3 ⊢
    rcases h3 with h3 | h3 | h3
    · exact Or.inl h3
    · exact Or.inr (Or.inl h3)
    · refine Or.inr (Or.inr ((hch v).mpr ⟨h3, ?_⟩))
      exact hfarR F.pPrev F.hp_mem F.hpq_ne (fun h1 => (F.ht_mem _ h1).2.2.1 rfl) v hv
  · -- complement coverage
    intro v hvX hvW hvP
    have hvR : v ∉ R := fun hr =>
      hvW (Finset.mem_union_right _ (Finset.mem_union_right _ hr))
    have hcd := h.hcompl v hvX (fun hw => by
      rcases Finset.mem_union.mp hw with hw | hw
      · exact hvW (Finset.mem_union_left _ hw)
      · exact hvW (Finset.mem_union_right _ (Finset.mem_union_left _ hw))) hvP
    rw [hdefer]
    rcases Finset.mem_union.mp hcd with hc | hd
    · exact Finset.mem_union_left _ ((hch v).mpr ⟨hc, hvR⟩)
    · exact Finset.mem_union_right _ hd
  · -- reserved vertices
    intro u hu
    rw [hdefer]
    rcases Finset.mem_union.mp hu with hu | hu
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.hU u hu
      exact ⟨h1, h2, fun hc => h3 ((hch u).mp hc).1, h4, h5, h6⟩
    · obtain ⟨h1, h2, h3, h4, h5, -⟩ := hR u hu
      exact ⟨h1, h2, fun hc => ((hch u).mp hc).2 hu, h3, h4, h5⟩
  · -- closed processed vertices
    intro x hx hxp hxq hxt
    rcases h.hproc_ch x hx hxp hxq hxt with hc | hfar
    · exact Or.inl ((hch x).mpr ⟨hc, hprocR x hx⟩)
    · exact Or.inr hfar

/-- **Geometric datum of one merged-`t` column step** `m → m + 1` (columns
`(p_{m+1}, q_{m+1})`), with merged apex `tCur = t_m` (common upper neighbor of `q_m`,
`q_{m+1}`), open right flank `sNext = s_m` of `q_m`, open left flank `rCurNext = r_{m+1}` of
`q_{m+1}`, and next reserved set `U'`:

* `hU'_sub`, `hU_split`: the reserved set shrinks exactly by the consumed vertices;
* `htCur`: a merged apex is reserved, and excludes both open flanks (`v10`:
  `s_km1_op = has_R ∧ ¬t_ex`, `r_k_op = has_L ∧ ¬t_ex`);
* `htCur_nbs`: every neighbor of `t_m` is one of its parents `q_m`, `q_{m+1}`, the previous
  merged apex, charged, or (unless `close_t_now`) still reserved;
* `htCur_ext`, `hqK_ext`: the external counts `te`, `q_ext_k`;
* `hsNext`, `hrNext`: the flanks are reserved and not adjacent to the neighboring apices;
* `hqPrev_U'`, `htPrev_U'`: the closing vertices `q_m`, `t_{m-1}` have no reserved neighbor
  left. -/
structure MergedTColData {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (m : ℕ) (U U' : Finset Plane) (F : RunFrontier M)
    (close_t_now : Bool) (te qe : ℕ) (tCur sNext rCurNext : Option Plane) : Prop where
  hU'_sub : U' ⊆ U
  hU_split : ∀ u ∈ U, u ∈ U' ∨ tCur = some u ∨ sNext = some u ∨ rCurNext = some u
  htCur : ∀ t, tCur = some t → t ∈ U ∧ t ∉ U' ∧ sNext = none ∧ rCurNext = none
  htCur_nbs : ∀ t, tCur = some t →
    unitNbs M.X t ⊆ insert (ivQ C r (m + 1)) (insert (ivQ C r m)
      (insOpt F.tPrev (F.charged ∪ (if close_t_now = true then ∅ else U'))))
  htCur_ext : ∀ t, tCur = some t → (unitNbs M.X t ∩ F.charged).card ≤ te
  hsNext : ∀ u, sNext = some u →
    u ∈ U ∧ u ∉ U' ∧ dist (ivQ C r (m + 1)) u ≠ 1 ∧ dist (ivQ C r (m + 2)) u ≠ 1
  hrNext : ∀ u, rCurNext = some u →
    u ∈ U ∧ u ∉ U' ∧ dist (ivQ C r m) u ≠ 1 ∧ (∀ t0, F.tPrev = some t0 → dist t0 u ≠ 1) ∧
      dist (ivQ C r (m + 2)) u ≠ 1
  hqPrev_U' : ∀ u ∈ U', dist (ivQ C r m) u ≠ 1
  htPrev_U' : ∀ t0, F.tPrev = some t0 → ∀ u ∈ U', dist t0 u ≠ 1
  hqK_ext : (unitNbs M.X (ivQ C r (m + 1)) ∩ F.charged).card ≤ qe

/-- **Merged-`t` Column Step (`mergedTCore_step`), interval level.**
From `MergedTCore C r E m Wx U F` with `m + 3 ≤ E`, a degree-4 vertex `p_{m+1}`, triangular
edges `m`, `m + 1` and a column datum `MergedTColData`, constructs the `RunColStep` adding
column `(p_{m+1}, q_{m+1})` with the given merged apex / flanks — ALL geometric fields proved —
with the exact `v10` flags
`t_km2_ex = F.tPrev.isSome`, `t_ex = tCur.isSome`, `u_s = u_r = false`,
`s_km2_op = F.sPrev.isSome`, `s_km1_op = sNext.isSome`, `r_km1_op = F.rCur.isSome`,
`r_k_op = rCurNext.isSome`, arbitrary `st_km1_is3`, `close_t_now`, and re-establishes
`MergedTCore` at `m + 1` with reserved set `U'`. -/
theorem mergedTCore_step {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {E m : ℕ} {Wx U U' : Finset Plane} {F : RunFrontier M} {P : List DP10}
    (hinv : MergedTCore C r E m Wx U F) (hP : SoundPool10 F P) (hmE : m + 3 ≤ E)
    (hdeg1 : (unitNbs M.X (ivP C r (m + 1))).card = 4)
    (htri0 : isTriEdge M.X C (intVert C r m))
    (htri1 : isTriEdge M.X C (intVert C r (m + 1)))
    (st_km1_is3 close_t_now : Bool) (te qe : ℕ) (tCur sNext rCurNext : Option Plane)
    (hD : MergedTColData C r m U U' F close_t_now te qe tCur sNext rCurNext) :
    ∃ S : RunColStep F st_km1_is3 F.tPrev.isSome tCur.isSome false false F.sPrev.isSome
        sNext.isSome F.rCur.isSome rCurNext.isSome close_t_now te qe,
      S.pK = ivP C r (m + 1) ∧ S.qK = ivQ C r (m + 1) ∧ S.tCur = tCur ∧ S.sNext = sNext ∧
      S.rCurNext = rCurNext ∧
      MergedTCore C r E (m + 1) Wx U' S.nextFrontier ∧
      SoundPool10 S.nextFrontier
        (poolStepCol10 st_km1_is3 F.tPrev.isSome tCur.isSome false false F.sPrev.isSome
          sNext.isSome F.rCur.isSome rCurNext.isSome close_t_now te qe P) := by
  classical
  have hE := hinv.hend
  have hpPrev : F.pPrev = ivP C r m := hinv.hpPrev
  have hqPrev : F.qPrev = ivQ C r m := hinv.hqPrev
  have hnbK := mt_nb_deg4 C r m hdeg1 htri0 htri1
  have hPK_fut : ivP C r (m + 1) ∈ runFutureSet C r E m :=
    ivP_mem_runFutureSet C r le_rfl (by omega)
  have hQK_fut : ivQ C r (m + 1) ∈ runFutureSet C r E m :=
    ivQ_mem_runFutureSet C r le_rfl (by omega) htri1
  have hPN_fut : ivP C r (m + 2) ∈ runFutureSet C r E m :=
    ivP_mem_runFutureSet C r (by omega) (by omega)
  have hQK_X : ivQ C r (m + 1) ∈ M.X := ((mem_runFutureSet_iff C r E m).mp hQK_fut).1
  have hPKN : ivP C r (m + 1) ≠ ivP C r (m + 2) := mt_ivP_ne C r (by omega) (by omega)
  have hQN_QK : ivQ C r (m + 2) ≠ ivQ C r (m + 1) :=
    (ivQ_succ_dist_ge_one C r hT (j := m + 1) (by omega)).2.symm
  have hQK_ne_PK : ivQ C r (m + 1) ≠ ivP C r (m + 1) := (mt_ivQ_ne_base C r (m + 1)).1
  have hQK_ne_PN : ivQ C r (m + 1) ≠ ivP C r (m + 2) := (mt_ivQ_ne_base C r (m + 1)).2
  have hP0_QK : dist (ivP C r m) (ivQ C r (m + 1)) ≠ 1 :=
    (mt_pq_right C r hT (by omega) (by omega)).1
  -- reserved vertices
  have hUX : ∀ u ∈ U, u ∈ M.X := fun u hu => (hinv.hU u hu).1
  have hUproc : ∀ u ∈ U, u ∉ F.proc := fun u hu => (hinv.hU u hu).2.1
  have hUch : ∀ u ∈ U, u ∉ F.charged := fun u hu => (hinv.hU u hu).2.2.1
  have hUdef : ∀ u ∈ U, u ∉ runDeferred F := fun u hu => (hinv.hU u hu).2.2.2.1
  have hUWx : ∀ u ∈ U, u ∉ Wx := fun u hu => (hinv.hU u hu).2.2.2.2.1
  have hUfut : ∀ u ∈ U, u ∉ runFutureSet C r E m := fun u hu => (hinv.hU u hu).2.2.2.2.2
  have hU_ne : ∀ u ∈ U, u ≠ ivP C r (m + 1) ∧ u ≠ ivQ C r (m + 1) := fun u hu =>
    ⟨fun h => hUfut u hu (by rw [h]; exact hPK_fut),
     fun h => hUfut u hu (by rw [h]; exact hQK_fut)⟩
  have htU : ∀ t, tCur = some t → t ∈ U := fun t ht => (hD.htCur t ht).1
  have hflU : ∀ v, sNext = some v ∨ rCurNext = some v → v ∈ U := by
    rintro v (h | h)
    · exact (hD.hsNext v h).1
    · exact (hD.hrNext v h).1
  have ht_nofl : ∀ t, tCur = some t → ¬ (sNext = some t ∨ rCurNext = some t) := by
    rintro t ht (h | h)
    · rw [(hD.htCur t ht).2.2.1] at h; cases h
    · rw [(hD.htCur t ht).2.2.2] at h; cases h
  -- neighbors of `p_{m+1}`
  have hpK_far : ∀ v, v ∈ M.X → v ∉ F.proc → v ∉ runFutureSet C r E m →
      dist (ivP C r (m + 1)) v ≠ 1 := by
    intro v hvX hvP hvF hd
    have hmem : v ∈ unitNbs M.X (ivP C r (m + 1)) := Finset.mem_filter.mpr ⟨hvX, hd⟩
    rw [hnbK] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h
    · exact hvP (by rw [h, ← hpPrev]; exact F.hp_mem)
    · exact hvF (by rw [h]; exact hPN_fut)
    · exact hvP (by rw [h, ← hqPrev]; exact F.hq_mem)
    · exact hvF (by rw [h]; exact hQK_fut)
  -- neighbors of the deferred merged apex `t_{m-1}`
  have htP_nb : ∀ t0, F.tPrev = some t0 → ∀ v, v ∈ M.X → dist t0 v = 1 →
      v = F.qPrev ∨ v ∈ F.charged ∨ v ∈ U := by
    intro t0 h0 v hvX hd
    have h3 := (hinv.htPrev_spec t0 h0).2 (Finset.mem_filter.mpr ⟨hvX, hd⟩)
    rcases Finset.mem_insert.mp h3 with h3 | h3
    · exact Or.inl h3
    · rcases Finset.mem_union.mp h3 with h3 | h3
      · exact Or.inr (Or.inl h3)
      · exact Or.inr (Or.inr h3)
  have htP_fut : ∀ t0, F.tPrev = some t0 → ∀ y ∈ runFutureSet C r E m, dist t0 y ≠ 1 := by
    intro t0 h0 y hy hd
    rcases htP_nb t0 h0 y ((mem_runFutureSet_iff C r E m).mp hy).1 hd with h | h | h
    · exact (hinv.hfresh y hy).1 (by rw [h]; exact F.hq_mem)
    · exact (hinv.hfresh y hy).2 h
    · exact hUfut y h hy
  -- neighbors of the new merged apex `t_m`
  have htC_nb : ∀ t, tCur = some t → ∀ v, v ∈ unitNbs M.X t →
      v = ivQ C r (m + 1) ∨ v = ivQ C r m ∨ F.tPrev = some v ∨ v ∈ F.charged ∨
        (close_t_now = false ∧ v ∈ U') := by
    intro t ht v hv
    have h := hD.htCur_nbs t ht hv
    rw [Finset.mem_insert, Finset.mem_insert, mt_mem_insOpt, Finset.mem_union] at h
    rcases h with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · by_cases hc : close_t_now = true
      · simp only [hc, ↓reduceIte] at h
        exact absurd h (Finset.notMem_empty v)
      · simp only [hc] at h
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨(Bool.not_eq_true _).mp hc, h⟩)))
  have htC_notDef : ∀ t, tCur = some t → ∀ u, u ∈ M.X → u ∉ F.proc → u ∉ F.charged →
      u ∉ U → u ∉ runFutureSet C r E m → dist t u ≠ 1 := by
    intro t ht u huX huP huC huU huF hd
    rcases htC_nb t ht u (Finset.mem_filter.mpr ⟨huX, hd⟩) with h | h | h | h | h
    · exact huF (by rw [h]; exact hQK_fut)
    · exact huP (by rw [h, ← hqPrev]; exact F.hq_mem)
    · exact huP (F.ht_mem u h).1
    · exact huC h
    · exact huU (hD.hU'_sub h.2)
  -- the column step
  let S : RunColStep F st_km1_is3 F.tPrev.isSome tCur.isSome false false F.sPrev.isSome
      sNext.isSome F.rCur.isSome rCurNext.isSome close_t_now te qe :=
    { pK := ivP C r (m + 1)
      qK := ivQ C r (m + 1)
      tCur := tCur
      sNext := sNext
      rCurNext := rCurNext
      rNextNext := none
      ht_prev_eq := rfl
      ht_cur_eq := rfl
      hs_prev_eq := rfl
      hr_cur_eq := rfl
      hs_next_eq := rfl
      hr_next_eq := rfl
      hrn_next_eq := rfl
      hpK_X := C.mem_X _
      hqK_X := hQK_X
      hpK_fresh := hinv.hfresh _ hPK_fut
      hqK_fresh := ⟨(hinv.hfresh _ hQK_fut).1, (hinv.hfresh _ hQK_fut).2, hQK_ne_PK⟩
      htCur_fresh := fun t ht =>
        ⟨hUX t (htU t ht), hUproc t (htU t ht), hUch t (htU t ht), (hU_ne t (htU t ht)).1,
          (hU_ne t (htU t ht)).2⟩
      hpK_nbs_proc := by
        intro x hx hd
        by_contra hne
        have hmem : x ∈ unitNbs M.X (ivP C r (m + 1)) :=
          Finset.mem_filter.mpr ⟨F.hproc_sub hx, by rw [dist_comm]; exact hd⟩
        rw [hnbK] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h | h
        · exact hne (Or.inl (by rw [h, hpPrev]))
        · exact (hinv.hfresh _ hPN_fut).1 (by rw [← h]; exact hx)
        · exact hne (Or.inr (by rw [h, hqPrev]))
        · exact (hinv.hfresh _ hQK_fut).1 (by rw [← h]; exact hx)
      hqK_nbs_proc := by
        intro x hx hd
        by_contra hxq
        by_cases hxp : x = F.pPrev
        · rw [hxp, hpPrev] at hd; exact hP0_QK hd
        · by_cases hxt : F.tPrev = some x
          · exact htP_fut x hxt _ hQK_fut hd
          · refine hinv.sep_future hx ?_ hQK_fut hd
            rintro (h1 | h1 | h1)
            · exact hxp h1
            · exact hxq h1
            · exact hxt h1
      htCur_nbs_proc := fun t ht x hx hd => hinv.reserved_far (htU t ht) hx hd
      htCur_not_pK := fun t ht =>
        hpK_far t (hUX t (htU t ht)) (hUproc t (htU t ht)) (hUfut t (htU t ht))
      hpK_ext := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv
        obtain ⟨hnb, hch⟩ := Finset.mem_inter.mp hv
        have hch' : v ∈ F.charged := (Finset.mem_sdiff.mp hch).1
        rw [hnbK] at hnb
        simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
        rcases hnb with rfl | rfl | rfl | rfl
        · exact F.hp_not_ch (hpPrev ▸ hch')
        · exact (hinv.hfresh _ hPN_fut).2 hch'
        · exact F.hq_not_ch (hqPrev ▸ hch')
        · exact (hinv.hfresh _ hQK_fut).2 hch'
      hqK_ext := le_trans (Finset.card_le_card
        (Finset.inter_subset_inter (Finset.Subset.refl _) Finset.sdiff_subset)) hD.hqK_ext
      htCur_ext := fun t ht => le_trans (Finset.card_le_card
        (Finset.inter_subset_inter (Finset.Subset.refl _) Finset.sdiff_subset))
        (hD.htCur_ext t ht)
      hpPrev_not_qK := by rw [hpPrev]; exact hP0_QK
      hpPrev_not_tCur := fun t ht hd => by
        rcases hinv.reserved_far (htU t ht) F.hp_mem hd with h | h
        · exact F.hpq_ne h
        · exact (F.ht_mem _ h).2.2.1 rfl
      htPrev_not_pK := fun t0 h0 hd =>
        hpK_far t0 (F.hproc_sub (F.ht_mem t0 h0).1)
          (fun _ => by
            have hmem : t0 ∈ unitNbs M.X (ivP C r (m + 1)) :=
              Finset.mem_filter.mpr ⟨F.hproc_sub (F.ht_mem t0 h0).1, by rw [dist_comm]; exact hd⟩
            rw [hnbK] at hmem
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h | h | h | h
            · exact (F.ht_mem t0 h0).2.2.1 (by rw [h, hpPrev])
            · exact (hinv.hfresh _ hPN_fut).1 (by rw [← h]; exact (F.ht_mem t0 h0).1)
            · exact (F.ht_mem t0 h0).2.2.2 (by rw [h, hqPrev])
            · exact (hinv.hfresh _ hQK_fut).1 (by rw [← h]; exact (F.ht_mem t0 h0).1))
          (fun hf => (hinv.hfresh _ hf).1 (F.ht_mem t0 h0).1)
          (by rw [dist_comm]; exact hd)
      htPrev_not_qK := fun t0 h0 => htP_fut t0 h0 _ hQK_fut
      hsPrev_not_pKqK := fun u h =>
        ⟨hpK_far u (F.hs_sub u h).1 (F.hs_sub u h).2.1 (hinv.hsPrev_spec u h).2.1,
          (hinv.hsPrev_spec u h).2.2,
          fun _ t ht => htC_notDef t ht u (F.hs_sub u h).1 (F.hs_sub u h).2.1 (F.hs_sub u h).2.2
            (fun hu => hUdef u hu ((mt_mem_runDeferred F u).mpr
              (Or.inr (Or.inr (Or.inr (Or.inl h))))))
            (hinv.hsPrev_spec u h).2.1⟩
      hrCur_not_pKqK := fun u h =>
        ⟨hpK_far u (F.hr_sub u h).1 (F.hr_sub u h).2.1 (hinv.hrCur_spec u h).2.1,
          (hinv.hrCur_spec u h).2.2,
          fun _ t ht => htC_notDef t ht u (F.hr_sub u h).1 (F.hr_sub u h).2.1 (F.hr_sub u h).2.2
            (fun hu => hUdef u hu ((mt_mem_runDeferred F u).mpr
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
            (hinv.hrCur_spec u h).2.1⟩
      hnext_flanks := by
        refine ⟨?_, ?_, fun _ h => by cases h⟩
        · intro u hu
          obtain ⟨huU, -, hq1, -⟩ := hD.hsNext u hu
          have htn : tCur = none := by
            cases htc : tCur with
            | none => rfl
            | some t => rw [(hD.htCur t htc).2.2.1] at hu; cases hu
          have hproc : ∀ x, x ∈ DPRun.colNextProc F (ivP C r (m + 1)) (ivQ C r (m + 1)) tCur ↔
              x = ivP C r (m + 1) ∨ x = ivQ C r (m + 1) ∨ x ∈ F.proc := by
            intro x; rw [htn]; simp [DPRun.colNextProc, mt_mem_insOpt]
          refine ⟨hUX u huU, ?_, ?_⟩
          · intro hmem
            rcases (hproc u).mp hmem with h | h | h
            · exact (hU_ne u huU).1 h
            · exact (hU_ne u huU).2 h
            · exact hUproc u huU h
          · intro x hx hd
            rcases (hproc x).mp hx with h | h | h
            · rw [h] at hd
              exact absurd hd (hpK_far u (hUX u huU) (hUproc u huU) (hUfut u huU))
            · rw [h] at hd; exact absurd hd hq1
            · rcases hinv.reserved_far huU h hd with h' | h'
              · exact Or.inl h'
              · exact Or.inr (Or.inl h')
        · intro u hu
          obtain ⟨huU, -, hq0, ht0, -⟩ := hD.hrNext u hu
          have htn : tCur = none := by
            cases htc : tCur with
            | none => rfl
            | some t => rw [(hD.htCur t htc).2.2.2] at hu; cases hu
          have hproc : ∀ x, x ∈ DPRun.colNextProc F (ivP C r (m + 1)) (ivQ C r (m + 1)) tCur ↔
              x = ivP C r (m + 1) ∨ x = ivQ C r (m + 1) ∨ x ∈ F.proc := by
            intro x; rw [htn]; simp [DPRun.colNextProc, mt_mem_insOpt]
          refine ⟨hUX u huU, ?_, ?_⟩
          · intro hmem
            rcases (hproc u).mp hmem with h | h | h
            · exact (hU_ne u huU).1 h
            · exact (hU_ne u huU).2 h
            · exact hUproc u huU h
          · intro x hx hd
            rcases (hproc x).mp hx with h | h | h
            · rw [h] at hd
              exact absurd hd (hpK_far u (hUX u huU) (hUproc u huU) (hUfut u huU))
            · exact Or.inl h
            · exfalso
              rcases hinv.reserved_far huU h hd with h' | h'
              · rw [h', hqPrev] at hd; exact hq0 hd
              · exact ht0 x h' hd
      hnew_ne_old_flanks :=
        ⟨(fun u h =>
            ⟨(fun h' => (hinv.hrCur_spec u h).2.1 (by rw [h']; exact hPK_fut)),
             (fun h' => (hinv.hrCur_spec u h).2.1 (by rw [h']; exact hQK_fut)),
             (fun t ht h' => hUdef t (htU t ht) ((mt_mem_runDeferred F t).mpr
               (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h' ▸ h))))))))⟩),
         (fun u h =>
            ⟨(fun h' => (hinv.hsPrev_spec u h).2.1 (by rw [h']; exact hPK_fut)),
             (fun h' => (hinv.hsPrev_spec u h).2.1 (by rw [h']; exact hQK_fut)),
             (fun t ht h' => hUdef t (htU t ht) ((mt_mem_runDeferred F t).mpr
               (Or.inr (Or.inr (Or.inr (Or.inl (h' ▸ h)))))))⟩)⟩ }
  -- membership in the next frontier
  have hproc' : ∀ v, v ∈ S.nextFrontier.proc ↔
      v = ivP C r (m + 1) ∨ v = ivQ C r (m + 1) ∨ tCur = some v ∨ v ∈ F.proc :=
    fun v => mt_colProc_iff S v
  have hch' : ∀ v, v ∈ S.nextFrontier.charged ↔
      ((close_t_now = true ∧ tCur = some v) ∨ F.sPrev = some v ∨ F.rCur = some v ∨
        F.tPrev = some v ∨ v = F.pPrev ∨ v = F.qPrev ∨ v ∈ F.charged) ∧
      ¬ (sNext = some v ∨ rCurNext = some v) :=
    fun v => mt_colCharged_iff S rfl v
  have hdef' : ∀ v, v ∈ runDeferred S.nextFrontier ↔
      v = ivP C r (m + 1) ∨ v = ivQ C r (m + 1) ∨ (close_t_now = false ∧ tCur = some v) ∨
        sNext = some v ∨ rCurNext = some v :=
    fun v => mt_colDeferred_iff S rfl v
  have htp' : ∀ v, S.nextFrontier.tPrev = some v ↔ close_t_now = false ∧ tCur = some v :=
    fun v => mt_colTPrev_iff S v
  -- lifting of old charged / deferred vertices
  have hlift : ∀ v, v ∈ F.charged ∨ v ∈ runDeferred F → v ∈ S.nextFrontier.charged := by
    intro v hv
    have hvU : v ∉ U := by
      rcases hv with hv | hv
      · exact fun hu => hUch v hu hv
      · exact fun hu => hUdef v hu hv
    refine (hch' v).mpr ⟨?_, fun hf => hvU (hflU v hf)⟩
    rcases hv with hv | hv
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hv)))))
    · rcases (mt_mem_runDeferred F v).mp hv with h | h | h | h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · rw [hinv.hrNext_spec] at h; cases h
  have hlow : ∀ v, v ∈ S.nextFrontier.charged →
      tCur = some v ∨ v ∈ F.charged ∨ v ∈ runDeferred F := by
    intro v hv
    rcases ((hch' v).mp hv).1 with h | h | h | h | h | h | h
    · exact Or.inl h.2
    · exact Or.inr (Or.inr ((mt_mem_runDeferred F v).mpr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inr (Or.inr ((mt_mem_runDeferred F v).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    · exact Or.inr (Or.inr ((mt_mem_runDeferred F v).mpr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr ((mt_mem_runDeferred F v).mpr (Or.inl h)))
    · exact Or.inr (Or.inr ((mt_mem_runDeferred F v).mpr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inl h)
  have hch_p : F.pPrev ∈ S.nextFrontier.charged :=
    hlift _ (Or.inr ((mt_mem_runDeferred F _).mpr (Or.inl rfl)))
  have hch_q : F.qPrev ∈ S.nextFrontier.charged :=
    hlift _ (Or.inr ((mt_mem_runDeferred F _).mpr (Or.inr (Or.inl rfl))))
  have hch_t0 : ∀ {v}, F.tPrev = some v → v ∈ S.nextFrontier.charged := fun h =>
    hlift _ (Or.inr ((mt_mem_runDeferred F _).mpr (Or.inr (Or.inr (Or.inl h)))))
  have hch_old : ∀ {v}, v ∈ F.charged → v ∈ S.nextFrontier.charged := fun h =>
    hlift _ (Or.inl h)
  have hdefP : ivP C r (m + 1) ∈ runDeferred S.nextFrontier := (hdef' _).mpr (Or.inl rfl)
  have hdefQ : ivQ C r (m + 1) ∈ runDeferred S.nextFrontier :=
    (hdef' _).mpr (Or.inr (Or.inl rfl))
  -- consumed reserved vertices are charged or deferred
  have hUcons : ∀ v ∈ U, v ∉ U' →
      v ∈ S.nextFrontier.charged ∪ runDeferred S.nextFrontier := by
    intro v hvU hvU'
    rcases hD.hU_split v hvU with h | h | h | h
    · exact absurd h hvU'
    · by_cases hc : close_t_now = true
      · exact Finset.mem_union_left _ ((hch' v).mpr ⟨Or.inl ⟨hc, h⟩, ht_nofl v h⟩)
      · exact Finset.mem_union_right _
          ((hdef' v).mpr (Or.inr (Or.inr (Or.inl ⟨(Bool.not_eq_true _).mp hc, h⟩))))
    · exact Finset.mem_union_right _ ((hdef' v).mpr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Finset.mem_union_right _ ((hdef' v).mpr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  have hrn : ∀ u, F.rNext = some u → S.rCurNext = some u := fun u h => by
    rw [hinv.hrNext_spec] at h; cases h
  have hcomplS : RunCompl S.nextFrontier (Wx ∪ runFutureSet C r E m ∪ U) :=
    runCompl_stepCol S hinv.hcompl hrn
  -- coverage of the closing vertices `p_m`, `q_m`, `t_{m-1}` (and `t_m` if closed now)
  have hpPrev_cov : unitNbs M.X F.pPrev ⊆ S.nextFrontier.charged ∪ runDeferred S.nextFrontier := by
    intro v hv
    have h3 := hinv.hpPrev_nbs hv
    simp only [Finset.mem_insert] at h3
    rcases h3 with rfl | rfl | h3
    · exact Finset.mem_union_right _ hdefP
    · exact Finset.mem_union_left _ hch_q
    · exact Finset.mem_union_left _ (hch_old h3)
  have hqPrev_cov : unitNbs M.X F.qPrev ⊆ S.nextFrontier.charged ∪ runDeferred S.nextFrontier := by
    intro v hv
    rw [hqPrev] at hv
    have hdv : dist (ivQ C r m) v = 1 := (Finset.mem_filter.mp hv).2
    rcases hinv.q_nbs le_rfl (by omega) hv with h | h | h | h | h
    · exact absurd hdv ((hinv.hWx_sep v h).1 m (by omega)).1
    · obtain ⟨-, hj | hj⟩ := (mem_runFutureSet_iff C r E m).mp h
      · obtain ⟨j, h1, h2, rfl⟩ := hj
        by_cases hj1 : j = m + 1
        · subst hj1; exact Finset.mem_union_right _ hdefP
        · exact absurd hdv (mt_pq_left C r hT (by omega) (by omega)).1
      · obtain ⟨j, h1, h2, rfl⟩ := hj
        by_cases hj1 : j = m + 1
        · subst hj1; exact Finset.mem_union_right _ hdefQ
        · exact absurd hdv (mt_qq_sep C r hT (by omega) (by omega)).1
    · by_cases hvU' : v ∈ U'
      · exact absurd hdv (hD.hqPrev_U' v hvU')
      · exact hUcons v h hvU'
    · exact Finset.mem_union_left _ (hlift v (Or.inr h))
    · exact Finset.mem_union_left _ (hch_old h)
  have htPrev_cov : ∀ t0, F.tPrev = some t0 →
      unitNbs M.X t0 ⊆ S.nextFrontier.charged ∪ runDeferred S.nextFrontier := by
    intro t0 h0 v hv
    rcases htP_nb t0 h0 v (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hv).2 with h | h | h
    · rw [h]; exact Finset.mem_union_left _ hch_q
    · exact Finset.mem_union_left _ (hch_old h)
    · by_cases hvU' : v ∈ U'
      · exact absurd (Finset.mem_filter.mp hv).2 (hD.htPrev_U' t0 h0 v hvU')
      · exact hUcons v h hvU'
  have htCur_closed_cov : close_t_now = true → ∀ t, S.tCur = some t →
      unitNbs M.X t ⊆ S.nextFrontier.charged ∪ runDeferred S.nextFrontier := by
    intro hc t ht v hv
    rcases htC_nb t ht v hv with h | h | h | h | h
    · rw [h]; exact Finset.mem_union_right _ hdefQ
    · rw [h, ← hqPrev]; exact Finset.mem_union_left _ hch_q
    · exact Finset.mem_union_left _ (hch_t0 h)
    · exact Finset.mem_union_left _ (hch_old h)
    · rw [hc] at h; exact absurd h.1 (by simp)
  obtain ⟨hcov', hP'⟩ := outer_stepRunCol_cov C hinv.hcov hP S
    (by rw [next_intVert])
    (fun u h => by rw [hinv.hrNext_spec] at h; cases h)
    hpPrev_cov hqPrev_cov htPrev_cov htCur_closed_cov
  rw [next_intVert] at hcov'
  refine ⟨S, rfl, rfl, rfl, rfl, rfl, ?_, hP'⟩
  refine
    { hm_pos := by omega
      hm_end := by omega
      hend := hE
      hcov := hcov'
      hqPrev := rfl
      hrNext_spec := rfl
      htPrev_spec := ?_
      hsPrev_spec := ?_
      hrCur_spec := ?_
      hpPrev_nbs := ?_
      hcompl := ?_
      hfresh := ?_
      hU := ?_
      hWx_sep := hinv.hWx_sep
      hWx_ch := ?_
      hproc_ch := ?_ }
  · -- the new deferred merged apex
    intro t0 h0
    obtain ⟨hc, ht⟩ := (htp' t0).mp h0
    refine ⟨hUWx t0 (htU t0 ht), ?_⟩
    intro v hv
    rcases htC_nb t0 ht v hv with h | h | h | h | h
    · rw [h]; exact Finset.mem_insert_self _ _
    · rw [h, ← hqPrev]
      exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hch_q)
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (hch_t0 h))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (hch_old h))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ h.2)
  · -- the new open right flank
    intro u hu
    have hu' : sNext = some u := hu
    obtain ⟨huU, -, -, hq2⟩ := hD.hsNext u hu'
    exact ⟨hUWx u huU, fun hf => hUfut u huU (runFutureSet_anti C r E (Nat.le_succ m) hf), hq2⟩
  · -- the new open left flank
    intro u hu
    have hu' : rCurNext = some u := hu
    obtain ⟨huU, -, -, -, hq2⟩ := hD.hrNext u hu'
    exact ⟨hUWx u huU, fun hf => hUfut u huU (runFutureSet_anti C r E (Nat.le_succ m) hf), hq2⟩
  · -- neighbors of `p_{m+1}`
    intro v hv
    have hv' : v ∈ unitNbs M.X (ivP C r (m + 1)) := hv
    rw [hnbK] at hv'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
    rcases hv' with rfl | rfl | rfl | rfl
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hpPrev ▸ hch_p))
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hqPrev ▸ hch_q))
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  · -- complement coverage with the shrunken reserved sets
    intro v hvX hvW hvP
    have hvWx : v ∉ Wx := fun h =>
      hvW (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hvF1 : v ∉ runFutureSet C r E (m + 1) := fun h =>
      hvW (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hvU' : v ∉ U' := fun h => hvW (Finset.mem_union_right _ h)
    by_cases hvU : v ∈ U
    · exact hUcons v hvU hvU'
    by_cases hvm : v ∈ runFutureSet C r E m
    · exfalso
      obtain ⟨-, hj | hj⟩ := (mem_runFutureSet_iff C r E m).mp hvm
      · obtain ⟨j, h1, h2, rfl⟩ := hj
        by_cases hj1 : j = m + 1
        · subst hj1; exact hvP ((hproc' _).mpr (Or.inl rfl))
        · exact hvF1 (ivP_mem_runFutureSet C r (by omega) h2)
      · obtain ⟨j, h1, h2, rfl⟩ := hj
        by_cases hj1 : j = m + 1
        · subst hj1; exact hvP ((hproc' _).mpr (Or.inr (Or.inl rfl)))
        · exact hvF1 ((mem_runFutureSet_iff C r E (m + 1)).mpr
            ⟨hvX, Or.inr ⟨j, by omega, h2, rfl⟩⟩)
    · refine hcomplS v hvX (fun h => ?_) hvP
      rcases Finset.mem_union.mp h with h | h
      · rcases Finset.mem_union.mp h with h | h
        · exact hvWx h
        · exact hvm h
      · exact hvU h
  · -- freshness of the remaining reserved run vertices
    intro y hy
    have hym : y ∈ runFutureSet C r E m := runFutureSet_anti C r E (Nat.le_succ m) hy
    have hyF := hinv.hfresh y hym
    have hne := mt_fut_succ_ne C r hT hE hPKN hQK_ne_PN hQN_QK hy
    refine ⟨fun hp => ?_, fun hc => ?_⟩
    · rcases (hproc' y).mp hp with h | h | h | h
      · exact hne.1 h
      · exact hne.2 h
      · exact hUfut y (htU y h) hym
      · exact hyF.1 h
    · rcases hlow y hc with h | h | h
      · exact hUfut y (htU y h) hym
      · exact hyF.2 h
      · exact hinv.fut_not_deferred hym h
  · -- the remaining reserved upper vertices
    intro u hu
    have huU : u ∈ U := hD.hU'_sub hu
    refine ⟨hUX u huU, fun hp => ?_, fun hc => ?_, fun hd => ?_, hUWx u huU,
      fun hf => hUfut u huU (runFutureSet_anti C r E (Nat.le_succ m) hf)⟩
    · rcases (hproc' u).mp hp with h | h | h | h
      · exact (hU_ne u huU).1 h
      · exact (hU_ne u huU).2 h
      · exact (hD.htCur u h).2.1 hu
      · exact hUproc u huU h
    · rcases hlow u hc with h | h | h
      · exact (hD.htCur u h).2.1 hu
      · exact hUch u huU h
      · exact hUdef u huU h
    · rcases (hdef' u).mp hd with h | h | h | h | h
      · exact (hU_ne u huU).1 h
      · exact (hU_ne u huU).2 h
      · exact (hD.htCur u h.2).2.1 hu
      · exact (hD.hsNext u h).2.1 hu
      · exact (hD.hrNext u h).2.1 hu
  · -- `Wx` stays uncharged
    intro y hy hc
    rcases hlow y hc with h | h | h
    · exact hUWx y (htU y h) hy
    · exact hinv.hWx_ch y hy h
    · rcases (mt_mem_runDeferred F y).mp h with h | h | h | h | h | h
      · rw [hpPrev] at h; exact (hinv.hWx_sep y hy).2 m (by omega) h.symm
      · rw [hqPrev] at h; exact ((hinv.hWx_sep y hy).1 m (by omega)).2 h.symm
      · exact (hinv.htPrev_spec y h).1 hy
      · exact (hinv.hsPrev_spec y h).1 hy
      · exact (hinv.hrCur_spec y h).1 hy
      · rw [hinv.hrNext_spec] at h; cases h
  · -- closed processed vertices
    intro x hx hxp hxq hxt
    rcases (hproc' x).mp hx with h | h | h | hxF
    · exact absurd h hxp
    · exact absurd h hxq
    · by_cases hc : close_t_now = true
      · exact Or.inl ((hch' x).mpr ⟨Or.inl ⟨hc, h⟩, ht_nofl x h⟩)
      · exact absurd ((htp' x).mpr ⟨(Bool.not_eq_true _).mp hc, h⟩) hxt
    · by_cases hxp0 : x = F.pPrev
      · exact Or.inl (hxp0 ▸ hch_p)
      · by_cases hxq0 : x = F.qPrev
        · exact Or.inl (hxq0 ▸ hch_q)
        · by_cases hxt0 : F.tPrev = some x
          · exact Or.inl (hch_t0 hxt0)
          · rcases hinv.hproc_ch x hxF hxp0 hxq0 hxt0 with hc | hfar
            · exact Or.inl (hch_old hc)
            · exact Or.inr (fun j h1 h2 => hfar j (by omega) h2)

/-! ## Section 3: Window-Level Invariant `MergedTRunInv`, Entries, Column Step, Exits -/

/-- Ownership of `p_j` (`j + 2 ≤ D`) by the current block. -/
private lemma mt_own_p {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {j : Nat} (hjD : j + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t)) :
    ∃ (i : Nat) (_hi : i < blockOf rule.la t + 1)
      (hbl : i < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length) (kL : EndKind),
      LeftEndpoint C (winBaseIdx C r0 rule.la)
        (winOffExt C r0 rule.la rule.nodes.length i)
        (winOffExt C r0 rule.la rule.nodes.length (i + 1))
        ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[i]'hbl) kL
        (ivP C (cycShift (numIntervals_pos C) r0 t) j) :=
  ⟨blockOf rule.la t, Nat.lt_succ_self _, mt_blockOf_lt ht, .deep,
    interval_p_leftDeep hg ht hnm1 hjD⟩

/-- Ownership of `q_j` (`j + 2 ≤ D`) by the current block. -/
private lemma mt_own_q {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {j : Nat} (hjD : j + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (htri : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j)) :
    ∃ (i : Nat) (_hi : i < blockOf rule.la t + 1)
      (hbl : i < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length) (kL : EndKind),
      LeftEndpoint C (winBaseIdx C r0 rule.la)
        (winOffExt C r0 rule.la rule.nodes.length i)
        (winOffExt C r0 rule.la rule.nodes.length (i + 1))
        ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[i]'hbl) kL
        (ivQ C (cycShift (numIntervals_pos C) r0 t) j) :=
  ⟨blockOf rule.la t, Nat.lt_succ_self _, mt_blockOf_lt ht, .deep,
    interval_q_leftDeep hg ht hnm1 hjD htri⟩

/-- **Ownership of a merged apex.** On a block with `hasT = true`, the rhombus vertex
`mergedApex … j` over two consecutive triangular edges with walk-angle gap `≤ π/3` is a `.deep`
`LeftEndpoint` (`tApex`) of the current block: this discharges the ownership input `htown` of
`mergedT_col_step` for `tCur = some (mergedApex … m)`. -/
theorem mergedApex_owned {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    {j : Nat} (hjD : j + 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (htri0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (htri1 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (j + 1)))
    (hang : walkAngle C (winBaseIdx C r0 rule.la)
        (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + j) -
      walkAngle C (winBaseIdx C r0 rule.la)
        (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + (j + 1)) ≤ Real.pi / 3) :
    ∃ (i : Nat) (_hi : i < blockOf rule.la t + 1)
      (hbl : i < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length) (kL : EndKind),
      LeftEndpoint C (winBaseIdx C r0 rule.la)
        (winOffExt C r0 rule.la rule.nodes.length i)
        (winOffExt C r0 rule.la rule.nodes.length (i + 1))
        ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[i]'hbl) kL
        (mergedApex C (cycShift (numIntervals_pos C) r0 t) j) :=
  ⟨blockOf rule.la t, Nat.lt_succ_self _, mt_blockOf_lt ht, .deep,
    interval_tApex_leftDeep hg ht hnm1 hhasT hjD htri0 htri1 hang⟩

/-- **Window-level merged-`t` run invariant**: `MergedTCore` on interval `cycShift r0 t` with the
reserved set `cleanWx` and reserved upper set `U`, plus the `OwnedBefore` ownership of the
processed set by blocks `≤ blockOf la t`. -/
structure MergedTRunInv {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (nodeGeom : Nat → GeomBlockSpec) (r0 : Fin (numIntervals C)) (rule : RuleSpec)
    (t endIdx m : Nat) (U : Finset Plane) (F : RunFrontier M) : Prop where
  core : MergedTCore C (cycShift (numIntervals_pos C) r0 t) endIdx m
    (cleanWx C nodeGeom r0 rule t) U F
  hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
    (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F.proc

/-- `CleanV10Inv` is the flushed case of `MergedTRunInv`. -/
theorem mergedTRunInv_of_clean {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    {t E m : ℕ} {F : RunFrontier M} (h : CleanV10Inv C nodeGeom r0 rule t E m F) :
    MergedTRunInv C nodeGeom r0 rule t E m ∅ F :=
  ⟨mergedTCore_of_clean h.core, h.hown⟩

/-- **Flushing (`MergedTRunInv.toClean`).** With no deferred merged apex, no open right flank
and an empty reserved set, `MergedTRunInv` is `CleanV10Inv`; every existing `CleanV10Inv`
consumer (exits, corner / defect bridges of `OuterCornerBridge`, `OuterMntiExec`,
`OuterGeomDischarge`) applies to the flushed merged-`t` run. -/
theorem MergedTRunInv.toClean {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    {t E m : ℕ} {F : RunFrontier M} (h : MergedTRunInv C nodeGeom r0 rule t E m ∅ F)
    (htP : F.tPrev = none) (hsP : F.sPrev = none)
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1))).card = 4)
    (htri0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) m))
    (htri1 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 1))) :
    CleanV10Inv C nodeGeom r0 rule t E m F :=
  ⟨h.core.toClean htP hsP hdeg1 htri0 htri1, h.hown⟩

/-- **Window-level reservation (`mergedT_reserve`).** -/
theorem mergedT_reserve {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    {t E m : ℕ} {U : Finset Plane} {F : RunFrontier M} {P : List DP10}
    (h : MergedTRunInv C nodeGeom r0 rule t E m U F) (hP : SoundPool10 F P) {R : Finset Plane}
    (hR : ReserveOK C (cycShift (numIntervals_pos C) r0 t) E m (cleanWx C nodeGeom r0 rule t) F R) :
    MergedTRunInv C nodeGeom r0 rule t E m (U ∪ R) (eraseChargedRun F R) ∧
      SoundPool10 (eraseChargedRun F R) P := by
  obtain ⟨hcore, hP'⟩ := mergedTCore_reserve h.core hP hR
  exact ⟨⟨hcore, h.hown⟩, hP'⟩

/-- **Merged-`t` Run Entry from a Standard Junction (`mergedT_init_fromFrontier`).**
`_prep_non_m1` + `initRunFromFrontier` for EVERY entry mode `em_in` (`em_in = 1`, `t > 0`: a
pending `s`-flank adjacent to `q_1` becomes the left flank `r_1`, with `hq12` reduced to
`RhombusFree12`), followed by the reservation of the upper set `R`. The first column itself is
the conservative `CleanV10` column (`q_ext_1 ≤ 3`); merged apices start at column `2`. -/
theorem mergedT_init_fromFrontier {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {Fs : Frontier M} {P : List DP13} {tL_in : Bool} {em_in : Nat}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in (.std Fs))
    (hP : SoundPool13 Fs P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.std Fs))
    (hD : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card = 4)
    (hdeg2 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 2)).card = 4)
    (htri : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (hrh : em_in = 1 → t ≠ 0 → RhombusFree12 C (cycShift (numIntervals_pos C) r0 t))
    (R : Finset Plane)
    (hR : ∀ F1 : RunFrontier M, CleanV10Inv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 1 F1 →
      ReserveOK C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t)) 1 (cleanWx C nodeGeom r0 rule t) F1 R) :
    ∃ (has_L1 : Bool) (q1 : ℕ) (F1 : RunFrontier M),
      (has_L1 = true → em_in = 1 ∧ t ≠ 0) ∧ q1 ≤ 3 ∧ F1.rCur.isSome = has_L1 ∧
      F1.tPrev = none ∧ F1.sPrev = none ∧
      MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 1 R F1 ∧
      SoundPool10 F1 (poolInitRunFromFrontier tL_in tL_in has_L1 q1
        (poolPrepNonM1 tL_in true (t == 0) em_in P)) := by
  obtain ⟨has_L1, q1, F1, hL, hq1, hr1, hinv1, hP1⟩ :=
    cleanV10_firstCol_std_of_rhombusFree hg hcf ht hnm1 hcov hP hinv hD hdeg1 hdeg2 htri hrh
  obtain ⟨hres, hP2⟩ := mergedT_reserve (mergedTRunInv_of_clean hinv1) hP1 (hR F1 hinv1)
  rw [Finset.empty_union] at hres
  exact ⟨has_L1, q1, eraseChargedRun F1 R, hL, hq1, hr1, hinv1.core.htPrev_spec,
    hinv1.core.hsPrev_spec, hres, hP2⟩

/-- **Merged-`t` Run Entry after an `M1` Edge (`mergedT_init_fromM1`).** `cleanV10_init_fromM1`
(both `in_m1_sel = false` and `true`) followed by the reservation of the upper set `R`. -/
theorem mergedT_init_fromM1 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {Fm : M1OutFrontier M} {P : List DP14} {em_in : Nat}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.m1 Fm))
    (hD : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card = 4)
    (hdeg2 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 2)).card = 4)
    (htri : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (in_m1_sel st1_is_2 : Bool) (qb_ext : ℕ)
    (hqb : in_m1_sel = true →
      (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) \
        {ivP C (cycShift (numIntervals_pos C) r0 t) 0, ivP C (cycShift (numIntervals_pos C) r0 t) 1, ivQ C (cycShift (numIntervals_pos C) r0 t) 1}).card ≤ qb_ext)
    (R : Finset Plane)
    (hR : ∀ F1 : RunFrontier M, CleanV10Inv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 1 F1 →
      ReserveOK C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t)) 1 (cleanWx C nodeGeom r0 rule t) F1 R) :
    ∃ (q_ext1 : ℕ) (F1 : RunFrontier M), q_ext1 ≤ 3 ∧ F1.rCur = none ∧
      F1.tPrev = none ∧ F1.sPrev = none ∧
      MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 1 R F1 ∧
      SoundPool10 F1 (poolInitRunFromM1 in_m1_sel false st1_is_2 q_ext1 qb_ext P) := by
  obtain ⟨q1, F1, hq1, hr1, hinv1, hP1⟩ :=
    cleanV10_init_fromM1 hg hcf ht hnm1 hcov hP hinv hD hdeg1 hdeg2 htri in_m1_sel st1_is_2
      qb_ext hqb
  obtain ⟨hres, hP2⟩ := mergedT_reserve (mergedTRunInv_of_clean hinv1) hP1 (hR F1 hinv1)
  rw [Finset.empty_union] at hres
  exact ⟨q1, eraseChargedRun F1 R, hq1, hr1, hinv1.core.htPrev_spec, hinv1.core.hsPrev_spec,
    hres, hP2⟩

/-- **Merged-`t` Column Step (`mergedT_col_step`), window level.**
Advances `MergedTRunInv … m U F` to `MergedTRunInv … (m + 1) U' F'` across the degree-4
tri-tri vertex `p_{m+1}` for ANY column datum `MergedTColData` (merged apex `tCur`, open flanks
`sNext`, `rCurNext`, `close_t_now`, `te`, `q_ext_k`), constructing the `RunColStep` with the
exact `v10` flags and advancing `SoundPool10` through `poolStepCol10`. The only window-level
input is the ownership `htown` of a merged apex entering `proc` (see `mergedApex_owned`). -/
theorem mergedT_col_step {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {E m : ℕ} {U U' : Finset Plane} {F : RunFrontier M} {P : List DP10}
    (hinv : MergedTRunInv C nodeGeom r0 rule t E m U F) (hP : SoundPool10 F P) (hmE : m + 3 ≤ E)
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1))).card = 4)
    (htri0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) m))
    (htri1 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 1)))
    (st_km1_is3 close_t_now : Bool) (te qe : ℕ) (tCur sNext rCurNext : Option Plane)
    (hD : MergedTColData C (cycShift (numIntervals_pos C) r0 t) m U U' F close_t_now te qe tCur sNext rCurNext)
    (htown : ∀ t', tCur = some t' →
      ∃ (i : Nat) (_hi : i < blockOf rule.la t + 1)
      (hbl : i < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length) (kL : EndKind),
      LeftEndpoint C (winBaseIdx C r0 rule.la)
        (winOffExt C r0 rule.la rule.nodes.length i)
        (winOffExt C r0 rule.la rule.nodes.length (i + 1))
        ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[i]'hbl) kL t') :
    ∃ S : RunColStep F st_km1_is3 F.tPrev.isSome tCur.isSome false false F.sPrev.isSome
        sNext.isSome F.rCur.isSome rCurNext.isSome close_t_now te qe,
      S.tCur = tCur ∧ S.sNext = sNext ∧ S.rCurNext = rCurNext ∧
      MergedTRunInv C nodeGeom r0 rule t E (m + 1) U' S.nextFrontier ∧
      SoundPool10 S.nextFrontier
        (poolStepCol10 st_km1_is3 F.tPrev.isSome tCur.isSome false false F.sPrev.isSome
          sNext.isSome F.rCur.isSome rCurNext.isSome close_t_now te qe P) := by
  classical
  have hT := hg.hT_bound t ht hnm1
  obtain ⟨S, hSp, hSq, hSt, hSs, hSr, hcore, hP'⟩ :=
    mergedTCore_step C _ hT hinv.core hP hmE hdeg1 htri0 htri1 st_km1_is3 close_t_now te qe
      tCur sNext rCurNext hD
  have hE := hinv.core.hend
  refine ⟨S, hSt, hSs, hSr, ⟨hcore, ?_⟩, hP'⟩
  intro x hx
  rcases (mt_colProc_iff S x).mp hx with h | h | h | h
  · rw [h, hSp]; exact Or.inr (mt_own_p hg ht hnm1 (by omega))
  · rw [h, hSq]; exact Or.inr (mt_own_q hg ht hnm1 (by omega) htri1)
  · rw [hSt] at h; exact Or.inr (htown x h)
  · exact hinv.hown x h

/-- **Merged-`t` Run Exit to a Standard Junction (`mergedT_extract_std`), flushed.**
At the last column `m = D - 2` with no deferred merged apex / right flank and an empty reserved
set, closes `p_{D-1}` and lands on the end junction `p_D`, restoring
`WinInv2 … em_out (t + 1) (.std F')` for `em_out = 0` (closed) and `em_out = 1` (`keep_s`, with
the right flank witness `s_M`). -/
theorem mergedT_extract_std {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {E m : ℕ} {F : RunFrontier M} {P : List DP10}
    (hinv : MergedTRunInv C nodeGeom r0 rule t E m ∅ F) (hP : SoundPool10 F P)
    (htP : F.tPrev = none) (hsP : F.sPrev = none)
    (hE : E = m + 2) (hED : E = intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1))).card = 4)
    (htri0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) m))
    (htri1 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 1)))
    (sM : Option Plane) (leave_s : Bool)
    (hsM : ∀ sm, sM = some sm →
      sm ∈ F.charged ∧ sm ∉ F.proc ∧ sm ≠ ivP C (cycShift (numIntervals_pos C) r0 t) (m + 3) ∧ dist (ivQ C (cycShift (numIntervals_pos C) r0 t) m) sm = 1)
    (M_ge_2 st3 : Bool) {em_out : Nat} (hem2 : em_out ≠ 2)
    (hem1 : em_out ≠ 1 → leave_s = false ∨ sM = none) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F') ∧
      SoundJuncPool (.std F')
        (.std (poolExtractRunToFrontier M_ge_2 false sM.isSome F.rCur.isSome false st3
          leave_s 0 P)) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') :=
  cleanV10_extract_std hg hcf ht hnm1 (hinv.toClean htP hsP hdeg1 htri0 htri1) hP hE hED hdeg1
    htri0 htri1 sM leave_s hsM M_ge_2 st3 hem2 hem1

/-- **Merged-`t` Run Exit into an `M1` Junction (`mergedT_extract_m1In`), flushed** (`em_out = 2`). -/
theorem mergedT_extract_m1In {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht1 : t + 1 < rule.nodes.length)
    (hm1_next : (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true)
    {E m : ℕ} {F : RunFrontier M} {P : List DP10}
    (hinv : MergedTRunInv C nodeGeom r0 rule t E m ∅ F) (hP : SoundPool10 F P)
    (htP : F.tPrev = none) (hsP : F.sPrev = none)
    (hE : E = m + 2) (hED : E = intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1))).card = 4)
    (htri0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) m))
    (htri1 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 1)))
    (M_ge_2 : Bool) :
    ∃ Fmi' : M1InFrontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In Fmi') ∧
      SoundJuncPool (.m1In Fmi')
        (.std (poolExtractRunToM1In M_ge_2 false false F.rCur.isSome false true P)) ∧
      WinInv2 C nodeGeom r0 rule 2 (t + 1) (.m1In Fmi') :=
  cleanV10_extract_m1In hg ht hnm1 ht1 hm1_next (hinv.toClean htP hsP hdeg1 htri0 htri1) hP hE
    hED hdeg1 htri0 htri1 M_ge_2

/-- **Merged-`t` Run Exit to an Open-Left Corner Frontier (`mergedTCore_extract_open6`),
interval level, GENERAL** in the deferred merged apex `tPrev` and the open flanks: the remaining
reserved set is exactly the (optional) right flank `sM` of the last apex, for every `L4`
(`L4_ge_2`), `has_R_km2`, `has_L_km1` matching the frontier. -/
theorem mergedTCore_extract_open6 {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) {E m : ℕ} {Wx U : Finset Plane} {F : RunFrontier M}
    {P : List DP10} (hinv : MergedTCore C r E m Wx U F) (hP : SoundPool10 F P)
    (sM : Option Plane) (hsM : ∀ u, sM = some u → u ∈ U) (hUs : ∀ u ∈ U, sM = some u)
    {L4_ge_2 has_R_km2 has_L_km1 : Bool}
    (hs_eq : F.sPrev.isSome = (L4_ge_2 && has_R_km2 && !F.tPrev.isSome))
    (hr_eq : F.rCur.isSome = (has_L_km1 && !F.tPrev.isSome)) :
    ∃ F' : Open6Frontier M false,
      F'.proc = F.proc ∧ F'.pM = ivP C r m ∧ F'.qM = some (ivQ C r m) ∧ F'.sM = sM ∧
      Open6Cov C F' (intVert C r m) ∧
      SoundPool6 F'
        (poolExtractRunToOpen6 L4_ge_2 has_R_km2 sM.isSome has_L_km1 F.tPrev.isSome P) := by
  classical
  have hspec : ∀ u, sM = some u →
      u ∈ M.X ∧ u ∉ F.proc ∧
      (∀ x ∈ F.proc, dist x u = 1 → x = F.qPrev ∨ F.tPrev = some x ∨ u ∈ F.charged) := by
    intro u hu
    refine ⟨(hinv.hU u (hsM u hu)).1, (hinv.hU u (hsM u hu)).2.1, fun x hx hd => ?_⟩
    rcases hinv.reserved_far (hsM u hu) hx hd with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have hdrop : ∀ u, F.rNext = some u → ∀ x ∈ F.proc, ¬ runIsActive F x → dist x u ≠ 1 := by
    intro u hu; rw [hinv.hrNext_spec] at hu; cases hu
  have htcov : ∀ t0, F.tPrev = some t0 →
      unitNbs M.X t0 ⊆ insert F.pPrev (insert F.qPrev
        (insOpt sM (insOpt F.tPrev (insOpt F.sPrev (insOpt F.rCur F.charged))))) := by
    intro t0 h0 v hv
    have h3 := (hinv.htPrev_spec t0 h0).2 hv
    simp only [Finset.mem_insert, mt_mem_insOpt]
    rcases Finset.mem_insert.mp h3 with h3 | h3
    · exact Or.inr (Or.inl h3)
    · rcases Finset.mem_union.mp h3 with h3 | h3
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h3)))))
      · exact Or.inr (Or.inr (Or.inl (hUs v h3)))
  obtain ⟨F', h1, h2, h3, h4, hcov, hP'⟩ :=
    outer_extractRunToOpen6_cov C (L4_ge_2 := L4_ge_2) (has_R_km2 := has_R_km2)
      (has_R_km1 := sM.isSome) (has_L_km1 := has_L_km1) (t_km2_ex := F.tPrev.isSome)
      hinv.hcov hP sM hs_eq hr_eq rfl rfl hspec hdrop htcov
  exact ⟨F', h1, by rw [h2, hinv.hpPrev], by rw [h3, hinv.hqPrev], h4, hcov, hP'⟩

/-- **Merged-`t` Run Exit to an Open-Left Corner Frontier (`mergedT_extract_open6`), window
level, GENERAL** in `tPrev` / `sPrev` / `rCur`, with the transported `OwnedBefore` ownership. -/
theorem mergedT_extract_open6 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    {t E m : ℕ} {U : Finset Plane} {F : RunFrontier M} {P : List DP10}
    (hinv : MergedTRunInv C nodeGeom r0 rule t E m U F) (hP : SoundPool10 F P)
    (sM : Option Plane) (hsM : ∀ u, sM = some u → u ∈ U) (hUs : ∀ u ∈ U, sM = some u)
    {L4_ge_2 has_R_km2 has_L_km1 : Bool}
    (hs_eq : F.sPrev.isSome = (L4_ge_2 && has_R_km2 && !F.tPrev.isSome))
    (hr_eq : F.rCur.isSome = (has_L_km1 && !F.tPrev.isSome)) :
    ∃ F' : Open6Frontier M false,
      F'.proc = F.proc ∧ F'.pM = ivP C (cycShift (numIntervals_pos C) r0 t) m ∧ F'.qM = some (ivQ C (cycShift (numIntervals_pos C) r0 t) m) ∧ F'.sM = sM ∧
      Open6Cov C F' (intVert C (cycShift (numIntervals_pos C) r0 t) m) ∧
      SoundPool6 F'
        (poolExtractRunToOpen6 L4_ge_2 has_R_km2 sM.isSome has_L_km1 F.tPrev.isSome P) ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
    (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F'.proc := by
  obtain ⟨F', h1, h2, h3, h4, hcov, hP'⟩ :=
    mergedTCore_extract_open6 C _ hinv.core hP sM hsM hUs hs_eq hr_eq
  exact ⟨F', h1, h2, h3, h4, hcov, hP', by rw [h1]; exact hinv.hown⟩

/-- **Merged-`t` Run Exit with `Open6Compl` (`mergedT_extract_open6Compl`), flushed.** The
`Open6Compl` input of the corner / defect steps (`mid5_corner_compl`, `midnt_stepA_compl`), with
reserved set `cleanWx ∪ runFutureSet`, for every `L4` (`L4_ge_2`). -/
theorem mergedT_extract_open6Compl {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    {t E m : ℕ} {F : RunFrontier M} {P : List DP10}
    (hinv : MergedTRunInv C nodeGeom r0 rule t E m ∅ F) (hP : SoundPool10 F P)
    (htP : F.tPrev = none) (hsP : F.sPrev = none)
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1))).card = 4)
    (htri0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) m))
    (htri1 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 1)))
    (L4_ge_2 : Bool) :
    ∃ F' : Open6Frontier M false,
      F'.proc = F.proc ∧ F'.pM = ivP C (cycShift (numIntervals_pos C) r0 t) m ∧ F'.qM = some (ivQ C (cycShift (numIntervals_pos C) r0 t) m) ∧ F'.sM = none ∧
      (∀ v, v ∈ F'.charged ↔ F.rCur = some v ∨ v ∈ F.charged) ∧
      Open6Cov C F' (intVert C (cycShift (numIntervals_pos C) r0 t) m) ∧
      Open6Compl F' (cleanWx C nodeGeom r0 rule t ∪ runFutureSet C (cycShift (numIntervals_pos C) r0 t) E m) ∧
      SoundPool6 F' (poolExtractRunToOpen6 L4_ge_2 false false F.rCur.isSome false P) ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
    (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F'.proc :=
  Erdos1066.Lower19_72.OuterCornerBridge.cleanV10_extract_open6Compl
    (hinv.toClean htP hsP hdeg1 htri0 htri1) hP L4_ge_2

/-! ## Section 4: Fixed-Point Engine (`FixPoolTable`, `closedOK`) and Long-Run Elimination -/

/-- **Finite fixed-point pool table.** `pools[c]` is the `DP10` pool of control state `c`
(`poolAt c = []` outside the table) and `edges` lists the allowed column transitions
`(c₁, c₂, p)`: from control state `c₁` to `c₂` with `v10` column parameters `p`. -/
structure FixPoolTable where
  pools : List (List DP10)
  edges : List (Nat × Nat × RunColParams)

/-- Pool of control state `c`. -/
def FixPoolTable.poolAt (T : FixPoolTable) (c : Nat) : List DP10 := T.pools.getD c []

/-- **Boolean closure checker:** `checkFixEdge` holds on every listed transition, i.e. the pool
family is a post-fixed-point of the `v10` column step. -/
def FixPoolTable.closedOK (T : FixPoolTable) : Bool :=
  T.edges.all fun e => checkFixEdge T.poolAt e.1 e.2.1 e.2.2

theorem FixPoolTable.edge_sound {T : FixPoolTable} (h : T.closedOK = true) {c₁ c₂ : Nat}
    {p : RunColParams} (he : (c₁, c₂, p) ∈ T.edges) :
    checkFixEdge T.poolAt c₁ c₂ p = true :=
  List.all_eq_true.mp h (c₁, c₂, p) he

/-- `soundPool10_of_checkFixEdge` with the column parameters given up to equality. -/
theorem soundPool10_of_checkFixEdge_eq {M : MinimalCounterexample19_72} {F : RunFrontier M}
    {a b c d e f g h i j : Bool} {te qe : ℕ}
    (S : RunColStep F a b c d e f g h i j te qe) {poolAt : Nat → List DP10} {c₁ c₂ : Nat}
    {p : RunColParams} (hp : p = ⟨a, b, c, d, e, f, g, h, i, j, te, qe⟩)
    (hP : SoundPool10 F (poolAt c₁)) (hchk : checkFixEdge poolAt c₁ c₂ p = true) :
    SoundPool10 S.nextFrontier (poolAt c₂) := by
  subst hp
  exact soundPool10_of_checkFixEdge (p := ⟨a, b, c, d, e, f, g, h, i, j, te, qe⟩) S hP hchk

/-- **Merged-`t` column trajectory.** Stage `k` is the run frontier after `k` columns;
column `k` (from stage `k` to stage `k + 1`) consumes the merged apex `tC k` and the flanks
`sN k`, `rN k`; `tP k`, `sP k`, `rC k` are the deferred apex / flanks AT stage `k`;
`U k` is the reserved set and `ctrl k` the control state at stage `k`. -/
structure MergedTTraj where
  U : ℕ → Finset Plane
  ctrl : ℕ → ℕ
  st3 : ℕ → Bool
  cl : ℕ → Bool
  te : ℕ → ℕ
  qe : ℕ → ℕ
  tC : ℕ → Option Plane
  sN : ℕ → Option Plane
  rN : ℕ → Option Plane
  tP : ℕ → Option Plane
  sP : ℕ → Option Plane
  rC : ℕ → Option Plane

/-- The `v10` column parameters of column `k` of a trajectory. -/
def MergedTTraj.params (τ : MergedTTraj) (k : ℕ) : RunColParams :=
  ⟨τ.st3 k, (τ.tP k).isSome, (τ.tC k).isSome, false, false, (τ.sP k).isSome, (τ.sN k).isSome,
    (τ.rC k).isSome, (τ.rN k).isSome, τ.cl k, τ.te k, τ.qe k⟩

/-- Consistency of the deferred data of a trajectory over the first `L` columns. -/
structure MergedTTraj.Linked (τ : MergedTTraj) (L : ℕ) : Prop where
  htP : ∀ k < L, τ.tP (k + 1) = if τ.cl k = true then none else τ.tC k
  hsP : ∀ k < L, τ.sP (k + 1) = τ.sN k
  hrC : ∀ k < L, τ.rC (k + 1) = τ.rN k

/-- Run invariant at stage `k` of a trajectory starting after column `m₀`. -/
def MergedTStage {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (nodeGeom : Nat → GeomBlockSpec) (r0 : Fin (numIntervals C)) (rule : RuleSpec)
    (t E m₀ : ℕ) (τ : MergedTTraj) (k : ℕ) (F : RunFrontier M) : Prop :=
  MergedTRunInv C nodeGeom r0 rule t E (m₀ + k) (τ.U k) F ∧ F.tPrev = τ.tP k ∧ F.sPrev = τ.sP k ∧
    F.rCur = τ.rC k

/-- **Arbitrary-Length Merged-`t` Fixed-Point Run (`mergedT_fixpoint_run`).** For EVERY `L`,
`L` consecutive merged-`t` columns along a trajectory whose control transitions are edges of a
`closedOK` table carry `(MergedTStage, SoundPool10 (poolAt (ctrl k)))` from stage `0` to stage
`L` — no length cutoff. -/
theorem mergedT_fixpoint_run {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (T : FixPoolTable) (hT : T.closedOK = true) (τ : MergedTTraj) (L : ℕ)
    {E m₀ : ℕ} {F₀ : RunFrontier M}
    (h₀ : MergedTStage C nodeGeom r0 rule t E m₀ τ 0 F₀) (hP₀ : SoundPool10 F₀ (T.poolAt (τ.ctrl 0)))
    (hLE : m₀ + L + 2 ≤ E)
    (hdeg : ∀ k < L, (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m₀ + k + 1))).card = 4)
    (htri : ∀ k ≤ L, isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (m₀ + k)))
    (hlink : τ.Linked L)
    (hdata : ∀ k < L, ∀ F : RunFrontier M, MergedTStage C nodeGeom r0 rule t E m₀ τ k F →
      MergedTColData C (cycShift (numIntervals_pos C) r0 t) (m₀ + k) (τ.U k) (τ.U (k + 1)) F (τ.cl k) (τ.te k) (τ.qe k)
        (τ.tC k) (τ.sN k) (τ.rN k))
    (htown : ∀ k < L, ∀ t', τ.tC k = some t' →
      ∃ (i : Nat) (_hi : i < blockOf rule.la t + 1)
      (hbl : i < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length) (kL : EndKind),
      LeftEndpoint C (winBaseIdx C r0 rule.la)
        (winOffExt C r0 rule.la rule.nodes.length i)
        (winOffExt C r0 rule.la rule.nodes.length (i + 1))
        ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[i]'hbl) kL t')
    (hedge : ∀ k < L, (τ.ctrl k, τ.ctrl (k + 1), τ.params k) ∈ T.edges) :
    ∃ F : RunFrontier M, MergedTStage C nodeGeom r0 rule t E m₀ τ L F ∧
      SoundPool10 F (T.poolAt (τ.ctrl L)) := by
  have key : ∀ k, k ≤ L → ∃ F : RunFrontier M, MergedTStage C nodeGeom r0 rule t E m₀ τ k F ∧
      SoundPool10 F (T.poolAt (τ.ctrl k)) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨F₀, h₀, hP₀⟩
    | succ k ih =>
      intro hk
      have hk' : k < L := by omega
      obtain ⟨F, hst, hP⟩ := ih (by omega)
      obtain ⟨hinv, h1, h2, h3⟩ := hst
      obtain ⟨S, hSt, hSs, hSr, hinv', -⟩ :=
        mergedT_col_step hg ht hnm1 hinv hP (by omega) (hdeg k hk') (htri k (by omega))
          (htri (k + 1) (by omega)) (τ.st3 k) (τ.cl k) (τ.te k) (τ.qe k) (τ.tC k) (τ.sN k)
          (τ.rN k) (hdata k hk' F ⟨hinv, h1, h2, h3⟩) (htown k hk')
      refine ⟨S.nextFrontier, ⟨hinv', ?_, ?_, ?_⟩, ?_⟩
      · show (if τ.cl k = true then none else S.tCur) = _
        rw [hSt, hlink.htP k hk']
      · show S.sNext = _
        rw [hSs, hlink.hsP k hk']
      · show S.rCurNext = _
        rw [hSr, hlink.hrC k hk']
      · exact soundPool10_of_checkFixEdge_eq S
          (by unfold MergedTTraj.params; rw [h1, h2, h3]) hP (T.edge_sound hT (hedge k hk'))
  exact key L le_rfl

/-- **Length-Independent Merged-`t` Exit to a Standard Junction (`mergedT_fixpoint_exit_std`).**
A `closedOK` fixed-point run of ANY length `L` ending flushed at the last column
`m₀ + L = D - 2`, followed by `mergedT_extract_std` and a Boolean exit domination check
(`poolLeBool`) into `P_exit`, restores `(JuncCov, SoundJuncPool, WinInv2 … em_out (t + 1))`. -/
theorem mergedT_fixpoint_exit_std {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (T : FixPoolTable) (hT : T.closedOK = true) (τ : MergedTTraj) (L : ℕ)
    {E m₀ : ℕ} {F₀ : RunFrontier M}
    (h₀ : MergedTStage C nodeGeom r0 rule t E m₀ τ 0 F₀) (hP₀ : SoundPool10 F₀ (T.poolAt (τ.ctrl 0)))
    (hE : E = m₀ + L + 2) (hED : E = intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg : ∀ k ≤ L, (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m₀ + k + 1))).card = 4)
    (htri : ∀ k ≤ L + 1, isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (m₀ + k)))
    (hlink : τ.Linked L)
    (hdata : ∀ k < L, ∀ F : RunFrontier M, MergedTStage C nodeGeom r0 rule t E m₀ τ k F →
      MergedTColData C (cycShift (numIntervals_pos C) r0 t) (m₀ + k) (τ.U k) (τ.U (k + 1)) F (τ.cl k) (τ.te k) (τ.qe k)
        (τ.tC k) (τ.sN k) (τ.rN k))
    (htown : ∀ k < L, ∀ t', τ.tC k = some t' →
      ∃ (i : Nat) (_hi : i < blockOf rule.la t + 1)
      (hbl : i < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length) (kL : EndKind),
      LeftEndpoint C (winBaseIdx C r0 rule.la)
        (winOffExt C r0 rule.la rule.nodes.length i)
        (winOffExt C r0 rule.la rule.nodes.length (i + 1))
        ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[i]'hbl) kL t')
    (hedge : ∀ k < L, (τ.ctrl k, τ.ctrl (k + 1), τ.params k) ∈ T.edges)
    (hflushU : τ.U L = ∅) (hflushT : τ.tP L = none) (hflushS : τ.sP L = none)
    (sM : Option Plane) (leave_s : Bool)
    (hsM : ∀ F : RunFrontier M, MergedTStage C nodeGeom r0 rule t E m₀ τ L F → ∀ sm, sM = some sm →
      sm ∈ F.charged ∧ sm ∉ F.proc ∧ sm ≠ ivP C (cycShift (numIntervals_pos C) r0 t) (m₀ + L + 3) ∧
        dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (m₀ + L)) sm = 1)
    (M_ge_2 st3 : Bool) {em_out : Nat} (hem2 : em_out ≠ 2)
    (hem1 : em_out ≠ 1 → leave_s = false ∨ sM = none)
    (P_exit : List DP13)
    (hexit : poolLeBool DP13.leBool P_exit
      (poolExtractRunToFrontier M_ge_2 false sM.isSome (τ.rC L).isSome false st3 leave_s 0
        (T.poolAt (τ.ctrl L))) = true) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F') ∧
      SoundJuncPool (.std F') (.std P_exit) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') := by
  obtain ⟨F, hst, hP⟩ :=
    mergedT_fixpoint_run hg ht hnm1 T hT τ L h₀ hP₀ (by omega)
      (fun k hk => hdeg k (by omega)) (fun k hk => htri k (by omega)) hlink hdata htown hedge
  have hsMF := hsM F hst
  obtain ⟨hinv, h1, h2, h3⟩ := hst
  rw [hflushU] at hinv
  obtain ⟨F', hcov, hsound, hwin⟩ :=
    mergedT_extract_std hg hcf ht hnm1 hinv hP (by rw [h1, hflushT]) (by rw [h2, hflushS]) hE hED
      (hdeg L le_rfl) (htri L (by omega)) (htri (L + 1) le_rfl) sM leave_s hsMF M_ge_2 st3 hem2
      hem1
  rw [h3] at hsound
  exact ⟨F', hcov, SoundPool13.of_poolLeBool hexit hsound, hwin⟩

/-- **Length-Independent Merged-`t` Exit to an Open-Left Corner Frontier
(`mergedT_fixpoint_exit_open6`).** A `closedOK` fixed-point run of ANY length `L`, followed by the
GENERAL open-left extraction (`mergedT_extract_open6`: deferred merged apex, open flanks and
right flank `sM` allowed, every `L4`) and the Boolean exit domination check of
`OuterDispatch.runFix_refute_open6` into `P_exit : List DP6`. -/
theorem mergedT_fixpoint_exit_open6 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (T : FixPoolTable) (hT : T.closedOK = true) (τ : MergedTTraj) (L : ℕ)
    {E m₀ : ℕ} {F₀ : RunFrontier M}
    (h₀ : MergedTStage C nodeGeom r0 rule t E m₀ τ 0 F₀) (hP₀ : SoundPool10 F₀ (T.poolAt (τ.ctrl 0)))
    (hLE : m₀ + L + 2 ≤ E)
    (hdeg : ∀ k < L, (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m₀ + k + 1))).card = 4)
    (htri : ∀ k ≤ L, isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (m₀ + k)))
    (hlink : τ.Linked L)
    (hdata : ∀ k < L, ∀ F : RunFrontier M, MergedTStage C nodeGeom r0 rule t E m₀ τ k F →
      MergedTColData C (cycShift (numIntervals_pos C) r0 t) (m₀ + k) (τ.U k) (τ.U (k + 1)) F (τ.cl k) (τ.te k) (τ.qe k)
        (τ.tC k) (τ.sN k) (τ.rN k))
    (htown : ∀ k < L, ∀ t', τ.tC k = some t' →
      ∃ (i : Nat) (_hi : i < blockOf rule.la t + 1)
      (hbl : i < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length) (kL : EndKind),
      LeftEndpoint C (winBaseIdx C r0 rule.la)
        (winOffExt C r0 rule.la rule.nodes.length i)
        (winOffExt C r0 rule.la rule.nodes.length (i + 1))
        ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[i]'hbl) kL t')
    (hedge : ∀ k < L, (τ.ctrl k, τ.ctrl (k + 1), τ.params k) ∈ T.edges)
    (sM : Option Plane) (hsM : ∀ u, sM = some u → u ∈ τ.U L) (hUs : ∀ u ∈ τ.U L, sM = some u)
    {L4_ge_2 has_R_km2 has_L_km1 : Bool}
    (hs_eq : (τ.sP L).isSome = (L4_ge_2 && has_R_km2 && !(τ.tP L).isSome))
    (hr_eq : (τ.rC L).isSome = (has_L_km1 && !(τ.tP L).isSome))
    (P_exit : List DP6)
    (hexit : (T.poolAt (τ.ctrl L)).all (fun d =>
      P_exit.any (fun w =>
        DP6.leBool w (extractRunToOpen6 L4_ge_2 has_R_km2 sM.isSome has_L_km1
          (τ.tP L).isSome d))) = true) :
    ∃ (F : RunFrontier M) (F' : Open6Frontier M false),
      MergedTStage C nodeGeom r0 rule t E m₀ τ L F ∧
      F'.proc = F.proc ∧ F'.pM = ivP C (cycShift (numIntervals_pos C) r0 t) (m₀ + L) ∧ F'.qM = some (ivQ C (cycShift (numIntervals_pos C) r0 t) (m₀ + L)) ∧
      F'.sM = sM ∧ Open6Cov C F' (intVert C (cycShift (numIntervals_pos C) r0 t) (m₀ + L)) ∧ SoundPool6 F' P_exit ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
    (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F'.proc := by
  obtain ⟨F, hst, d, hd_mem, hd_snd⟩ :=
    mergedT_fixpoint_run hg ht hnm1 T hT τ L h₀ hP₀ hLE hdeg htri hlink hdata htown hedge
  obtain ⟨hinv, h1, h2, h3⟩ := hst
  obtain ⟨F', e1, e2, e3, e4, hcov, hP', hown⟩ :=
    mergedT_extract_open6 (P := [d]) hinv ⟨d, List.mem_singleton_self d, hd_snd⟩ sM hsM hUs
      (L4_ge_2 := L4_ge_2) (has_R_km2 := has_R_km2) (has_L_km1 := has_L_km1)
      (by rw [h2, h1]; exact hs_eq) (by rw [h3, h1]; exact hr_eq)
  rw [h1] at hP'
  have hd' : SoundDP6 F'
      (extractRunToOpen6 L4_ge_2 has_R_km2 sM.isSome has_L_km1 (τ.tP L).isSome d) := by
    obtain ⟨y, hy, hys⟩ := hP'
    rw [poolExtractRunToOpen6, paretoMap_singleton, List.mem_singleton] at hy
    exact hy ▸ hys
  obtain ⟨w, hw_mem, hle⟩ := List.any_eq_true.mp (List.all_eq_true.mp hexit d hd_mem)
  exact ⟨F, F', ⟨hinv, h1, h2, h3⟩, e1, e2, e3, e4, hcov,
    ⟨w, hw_mem, SoundDP6.mono_leBool hle hd'⟩, hown⟩

/-- **Single-Interval Long-Run Elimination (`mergedT_fixpoint_refute_single`).** If the exit
pool `P_exit` of a `closedOK` merged-`t` fixed-point run of ANY length closes to `≥ 0` at
`ra = none` (`closeJuncPoolNonNeg (.std P_exit) true 0 = true`), the configuration is
contradictory: no `MinimalCounterexample19_72` contains such an interval. -/
theorem mergedT_fixpoint_refute_single {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (T : FixPoolTable) (hT : T.closedOK = true) (τ : MergedTTraj) (L : ℕ)
    {E m₀ : ℕ} {F₀ : RunFrontier M}
    (h₀ : MergedTStage C nodeGeom r0 rule t E m₀ τ 0 F₀) (hP₀ : SoundPool10 F₀ (T.poolAt (τ.ctrl 0)))
    (hE : E = m₀ + L + 2) (hED : E = intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg : ∀ k ≤ L, (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m₀ + k + 1))).card = 4)
    (htri : ∀ k ≤ L + 1, isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (m₀ + k)))
    (hlink : τ.Linked L)
    (hdata : ∀ k < L, ∀ F : RunFrontier M, MergedTStage C nodeGeom r0 rule t E m₀ τ k F →
      MergedTColData C (cycShift (numIntervals_pos C) r0 t) (m₀ + k) (τ.U k) (τ.U (k + 1)) F (τ.cl k) (τ.te k) (τ.qe k)
        (τ.tC k) (τ.sN k) (τ.rN k))
    (htown : ∀ k < L, ∀ t', τ.tC k = some t' →
      ∃ (i : Nat) (_hi : i < blockOf rule.la t + 1)
      (hbl : i < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length) (kL : EndKind),
      LeftEndpoint C (winBaseIdx C r0 rule.la)
        (winOffExt C r0 rule.la rule.nodes.length i)
        (winOffExt C r0 rule.la rule.nodes.length (i + 1))
        ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[i]'hbl) kL t')
    (hedge : ∀ k < L, (τ.ctrl k, τ.ctrl (k + 1), τ.params k) ∈ T.edges)
    (hflushU : τ.U L = ∅) (hflushT : τ.tP L = none) (hflushS : τ.sP L = none)
    (sM : Option Plane) (leave_s : Bool)
    (hsM : ∀ F : RunFrontier M, MergedTStage C nodeGeom r0 rule t E m₀ τ L F → ∀ sm, sM = some sm →
      sm ∈ F.charged ∧ sm ∉ F.proc ∧ sm ≠ ivP C (cycShift (numIntervals_pos C) r0 t) (m₀ + L + 3) ∧
        dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (m₀ + L)) sm = 1)
    (M_ge_2 st3 : Bool) {em_out : Nat} (hem2 : em_out ≠ 2)
    (hem1 : em_out ≠ 1 → leave_s = false ∨ sM = none)
    (P_exit : List DP13)
    (hexit : poolLeBool DP13.leBool P_exit
      (poolExtractRunToFrontier M_ge_2 false sM.isSome (τ.rC L).isSome false st3 leave_s 0
        (T.poolAt (τ.ctrl L))) = true)
    (hclose : closeJuncPoolNonNeg (.std P_exit) true 0 = true) : False := by
  obtain ⟨F', hcov, hsound, -⟩ :=
    mergedT_fixpoint_exit_std hg hcf ht hnm1 T hT τ L h₀ hP₀ hE hED hdeg htri hlink hdata htown
      hedge hflushU hflushT hflushS sM leave_s hsM M_ge_2 st3 hem2 hem1 P_exit hexit
  exact outer_runFix_refute_none C (cycShift (numIntervals_pos C) r0 (t + 1)) hcov hsound hclose

/-! ## Section 5: `m5i` Corner with Merged-`t` Clean Sides -/

/-- **`m5i` corner bridge with merged-`t` clean sides (`m5i_corner_mergedT`), window level.**
From a flushed merged-`t` run at column `m` (left clean side), across the degree-4 vertex
`p_{m+1}` and the degree-5 tri-tri corner `p_{m+2}` with fifth neighbor `u_5`
(`OuterCornerBridge.m5i_corner_cleanV10`: every `L4` via `L4_ge_2`, both adjacency flags
`adj_L`, `adj_R`), to a merged-`t` run at the corner column `m + 2` with a fresh reserved set
`R` for the right clean side. -/
theorem m5i_corner_mergedT {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {E m : ℕ} {F : RunFrontier M} {P : List DP10}
    (hinv : MergedTRunInv C nodeGeom r0 rule t E m ∅ F) (hP : SoundPool10 F P)
    (htP : F.tPrev = none) (hsP : F.sPrev = none)
    (hmE : m + 4 ≤ E)
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1))).card = 4)
    (hdeg_c : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 2))).card = 5)
    (htri0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) m))
    (htri1 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 1)))
    (htri2 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 2)))
    (u5 : Plane) {adj_L adj_R : Bool}
    (hu5_nbs : unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 2)) =
      {ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1), ivP C (cycShift (numIntervals_pos C) r0 t) (m + 3), ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1), ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2), u5})
    (hu5_ne : u5 ≠ ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1) ∧ u5 ≠ ivP C (cycShift (numIntervals_pos C) r0 t) (m + 2) ∧ u5 ≠ ivP C (cycShift (numIntervals_pos C) r0 t) (m + 3) ∧
      u5 ≠ ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1) ∧ u5 ≠ ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2))
    (hu5_not_pL : dist u5 (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1)) ≠ 1)
    (hu5_not_pR : dist u5 (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 3)) ≠ 1)
    (hu5_adjL : dist u5 (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)) = 1 ↔ adj_L = true)
    (hu5_adjR : dist u5 (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2)) = 1 ↔ adj_R = true)
    (hqq : dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)) (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2)) ≠ 1)
    (hu5_proc : u5 ∉ F.proc)
    (hu5_old : ∀ x ∈ F.proc, dist x u5 ≠ 1)
    (hu5_Wx : ∀ y ∈ cleanWx C nodeGeom r0 rule t, y ≠ u5 ∧ dist u5 y ≠ 1)
    (hu5_pR : ∀ j, m + 4 ≤ j → j ≤ E → dist u5 (ivP C (cycShift (numIntervals_pos C) r0 t) j) ≠ 1)
    (hu5_qR : ∀ j, m + 3 ≤ j → j < E → dist u5 (ivQ C (cycShift (numIntervals_pos C) r0 t) j) ≠ 1)
    (L4_ge_2 : Bool) (R : Finset Plane)
    (hR : ∀ F1 : RunFrontier M, CleanV10Inv C nodeGeom r0 rule t E (m + 2) F1 →
      ReserveOK C (cycShift (numIntervals_pos C) r0 t) E (m + 2) (cleanWx C nodeGeom r0 rule t) F1 R) :
    ∃ (q_ext_k qR1_ext : ℕ) (F1 : RunFrontier M),
      q_ext_k ≤ 4 ∧
      (dist (ivQ C (cycShift (numIntervals_pos C) r0 t) m) (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)) = 1 → q_ext_k ≤ 3) ∧
      qR1_ext ≤ 4 ∧ F1.rCur = none ∧ F1.tPrev = none ∧ F1.sPrev = none ∧
      MergedTRunInv C nodeGeom r0 rule t E (m + 2) R F1 ∧
      SoundPool10 F1
        (poolBridgeMid5ToRun false false adj_L adj_R false false
          ((if adj_L && adj_R then 5 else 4) - (if adj_L then 1 else 0) -
            (if adj_R then 1 else 0) - (if false then 1 else 0) - (if false then 1 else 0))
          qR1_ext
          (poolExtractRunToOpen6 L4_ge_2 false false false false
            (poolStepCol10 false false false false false false false F.rCur.isSome false false 0
              q_ext_k P))) := by
  obtain ⟨qe, qR, F1, h1, h2, h3, hr, hinv1, hP1⟩ :=
    Erdos1066.Lower19_72.OuterCornerBridge.m5i_corner_cleanV10 hg ht hnm1
      (hinv.toClean htP hsP hdeg1 htri0 htri1) hP hmE hdeg1 hdeg_c htri0 htri1 htri2 u5 hu5_nbs
      hu5_ne hu5_not_pL hu5_not_pR hu5_adjL hu5_adjR hqq hu5_proc hu5_old hu5_Wx hu5_pR hu5_qR
      L4_ge_2
  obtain ⟨hres, hP2⟩ := mergedT_reserve (mergedTRunInv_of_clean hinv1) hP1 (hR F1 hinv1)
  rw [Finset.empty_union] at hres
  exact ⟨qe, qR, eraseChargedRun F1 R, h1, h2, h3, hr, hinv1.core.htPrev_spec,
    hinv1.core.hsPrev_spec, hres, hP2⟩

/-! ## Axiom Audit -/

#print axioms shared_upper_eq_mergedApex
#print axioms shared_upper_unique
#print axioms ext_card_add_le_six
#print axioms te_le_four
#print axioms te_le_three
#print axioms te_le_two
#print axioms MergedTCore.closed_far
#print axioms MergedTCore.sep_future
#print axioms MergedTCore.reserved_far
#print axioms MergedTCore.q_nbs
#print axioms mergedTCore_of_clean
#print axioms MergedTCore.toClean
#print axioms mergedTCore_reserve
#print axioms mergedTCore_step
#print axioms mergedApex_owned
#print axioms mergedTRunInv_of_clean
#print axioms MergedTRunInv.toClean
#print axioms mergedT_reserve
#print axioms mergedT_init_fromFrontier
#print axioms mergedT_init_fromM1
#print axioms mergedT_col_step
#print axioms mergedT_extract_std
#print axioms mergedT_extract_m1In
#print axioms mergedTCore_extract_open6
#print axioms mergedT_extract_open6
#print axioms mergedT_extract_open6Compl
#print axioms FixPoolTable.edge_sound
#print axioms soundPool10_of_checkFixEdge_eq
#print axioms mergedT_fixpoint_run
#print axioms mergedT_fixpoint_exit_std
#print axioms mergedT_fixpoint_exit_open6
#print axioms mergedT_fixpoint_refute_single
#print axioms m5i_corner_mergedT

end Erdos1066.Lower19_72.OuterMergedT
