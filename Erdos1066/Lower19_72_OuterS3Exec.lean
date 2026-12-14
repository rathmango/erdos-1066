module

public import Erdos1066.Lower19_72_OuterCleanRun
public import Erdos1066.Lower19_72_OuterMidCorner
public import Erdos1066.Lower19_72_OuterS3Bridge

@[expose] public section

/-!
# End-to-End `WinInv2` Executors: Plain Defect Shapes & Shift-Potential Clean Runs (`19 / 72`)

Fully proved layer (no placeholders, no compiled-evaluation shortcuts, no new axioms) on top of
`OuterCleanRun`, `OuterMidCorner` and `OuterS3Bridge`.

1. **Section 1 (side-condition dischargers of `OuterMidCorner` Section 3):**
   * `ivQ_succ_ne`: adjacent apexes are distinct (`hapex`);
   * `plainK_subset_unitNbs`, `card_plainK`, `plainK_ext_le`: the static degree-type bound `hext`
     from the degree of `p_{k+1}` and the triangle flags of its two edges;
   * `plainWjunc` / `plainW_junc` / `plainWjunc_fut`: the canonical reserved set
     `plainWint ∪ (futureSelSet … (b + 1) ∩ N(p_D))` is a `PlainW` set containing every
     future-selectable neighbor of `p_D` (`hW_fut`). When the last edge is triangular this is
     unconditional; when it is not, the only residual input is `JuncThirdSep` (the third neighbor
     of the degree-3 junction `p_D` is not adjacent to an interior boundary vertex).
2. **Section 2 (plain defect executors):** `plainShape_std_exec` / `plainShape_m1_exec`
   (`WinInv2 … em_in t F → WinInv2 … em_out (t + 1) (.std F')` for an interval described by a
   list of triangle flags and a list of interior degrees, ANY length `D ≥ 2`), and the explicit
   pools of the short kinds `E5_5`, `E5_nt`, `Ent_5`, `Ent_nt` (`k = 0, 1`), `A5`, `Ant`
   (`D = 3`), `m5e`, `mnte` (`L4 = 1`).
3. **Section 3 (shift-potential clean runs, `S3_hi_4quad`):** `ShiftPotTable` (finite normalized
   `DP10` shift-potential automaton with the `Bool` checks `stepOK`, `potOK`, `initOK` / `entryOK`,
   `exitOK13`, `exitOK6`), `shiftPot_cleanRun` (induction over ANY number of clean columns on
   `CleanRunInv`), the exits `shiftPot_cleanStrip_exit_std` / `_exit_m1In` /
   `shiftPot_cleanLeft_open6`, and the end-to-end executors
   * `s3_cleanStrip_winInv2_step`: standard junction → standard junction, EVERY `D ≥ 2`
     (`D ≥ 3` through the table, `D = 2` through `cleanStrip_D2_winInv2_step`), one
     length-independent output pool `P_out`;
   * `s3_cleanStrip_winInv2_step_m1In`: standard junction → `M1` junction, every `D ≥ 3`;
   * `s3_cleanStrip_winInv2_step_fromM1`: `M1` junction → standard junction, every `D ≥ 3`
     (keeps the two residual frontier inputs `hq0`, `hqL` of `cleanRunInv_init_fromM1`).
   The table `T` is a parameter: no concrete `S3_hi_4quad` table is instantiated in this file.

## Scope: what is NOT proved here

* **Run-pool form of the long defect kinds** (`A5` / `Ant` with `D ≥ 4`, `m5e` / `mnte` with
  `L4 ≥ 2`, `E5` / `Ent` with `k ≥ 2`): these are covered for every length by
  `defectKind_std_exec`, but with the plain-chain pool `poolPlainShape`, not with the clean-run
  pool of the `v10` reference. `CleanRunCore` can only be started at the degree-3 junction of an
  all-triangular interval and only be extracted at a degree-3 junction, and
  `right_defect_stepLast_finish` needs a `PlainMid` frontier, so the run-based composition is not
  available from the imported lemmas.
* **Interior corners `m5i` / `mnti`** (and the single-defect `S3_hi_4quad` shapes): no executor.
  `cleanRunCore_step` needs the next boundary vertex to have degree `4`, so the clean column
  adjacent to the corner cannot be produced, and `cleanRunInv_extract_open6` does not provide the
  `Open6Compl` input of `mid5_corner_compl` / `midnt_*`. `shiftPot_cleanLeft_open6` is the
  arbitrary-length left half up to that gap.
* **`M1` entry with a triangular first edge** for the plain executors: `plainShape_m1_exec`
  requires `t0 = false` (the `left_defect_step0_m1` frontier with a non-empty `preSet` is not a
  `PlainMid` frontier).
* **Non-triangular last edge** (`E5_nt`, `Ent_nt`, `mnte`): the plain executors keep the residual
  hypothesis `JuncThirdSep` (vacuous for a triangular last edge, `juncThird_of_lastTri`).
-/

namespace Erdos1066.Lower19_72.OuterS3Exec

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
open Erdos1066.Lower19_72.OuterS3Bridge

/-! ## Section 1: Dischargers for the Side Conditions of the Plain Defect Steps -/

/-- **Adjacent apexes are distinct (`hapex`).** Inside an interval with `intTEff ≤ 5π/6`, the
apexes `q_k`, `q_{k+1}` over two consecutive edges never coincide (`k + 2 ≤ D`): `q_{k+1}` is a
unit neighbor of `p_{k+2}` while `q_k` is not. -/
theorem ivQ_succ_ne {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {k : ℕ} (hk : k + 2 ≤ intLen C r) : ivQ C r k ≠ ivQ C r (k + 1) := by
  intro h
  refine (interval_p_q_dist_gt_one_left C r hT (j₁ := k) (j₂ := k + 2) (by omega) hk).2.1 ?_
  show dist (ivQ C r k) (ivP C r (k + 2)) = 1
  rw [h, dist_comm]
  exact (ivQ_dists C r (k + 1)).2

/-- The modeled neighbors `plainK … k` of `p_{k+1}` are unit neighbors of `p_{k+1}`. -/
theorem plainK_subset_unitNbs {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r0 : Fin (numIntervals C)} {t : Nat} {e : ℕ → Bool}
    (he : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      (e j = true ↔ isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j)))
    {k : ℕ} (hk : k + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t)) :
    plainK C r0 t e k ⊆
      unitNbs M.X (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) := by
  classical
  intro v hv
  rcases mem_plainK.mp hv with rfl | rfl | ⟨hek, rfl⟩ | ⟨hek, rfl⟩
  · exact Finset.mem_filter.mpr ⟨C.mem_X _, by rw [dist_comm]; exact ivP_edge C _ k⟩
  · exact Finset.mem_filter.mpr ⟨C.mem_X _, ivP_edge C _ (k + 1)⟩
  · exact Finset.mem_filter.mpr ⟨ivQ_mem_X C _ ((he k (by omega)).mp hek), (ivQ_dists C _ k).2⟩
  · exact Finset.mem_filter.mpr
      ⟨ivQ_mem_X C _ ((he (k + 1) (by omega)).mp hek), (ivQ_dists C _ (k + 1)).1⟩

/-- **Cardinality of the modeled neighbor set:** `|plainK … k| = 2 + [e k] + [e (k+1)]`. -/
theorem card_plainK {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r0 : Fin (numIntervals C)} {t : Nat}
    (hT : intTEff C (cycShift (numIntervals_pos C) r0 t) ≤ 5 * Real.pi / 6) (e : ℕ → Bool)
    {k : ℕ} (hk : k + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t)) :
    (plainK C r0 t e k).card = 2 + (e k).toNat + (e (k + 1)).toNat := by
  classical
  have hab : ivP C (cycShift (numIntervals_pos C) r0 t) k ≠
      ivP C (cycShift (numIntervals_pos C) r0 t) (k + 2) :=
    (interval_p_p_dist_gt_one C _ (j₁ := k) (j₂ := k + 2) (by omega) hk).2.2
  have hac : ivP C (cycShift (numIntervals_pos C) r0 t) k ≠
      ivQ C (cycShift (numIntervals_pos C) r0 t) k := fun h => by
    have h1 := (ivQ_dists C (cycShift (numIntervals_pos C) r0 t) k).1
    rw [← h, dist_self] at h1; norm_num at h1
  have had : ivP C (cycShift (numIntervals_pos C) r0 t) k ≠
      ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 1) :=
    (interval_p_q_dist_gt_one_right C _ hT (j₁ := k) (j₂ := k + 1) (by omega) (by omega)).2.2
  have hbc : ivP C (cycShift (numIntervals_pos C) r0 t) (k + 2) ≠
      ivQ C (cycShift (numIntervals_pos C) r0 t) k :=
    (interval_p_q_dist_gt_one_left C _ hT (j₁ := k) (j₂ := k + 2) (by omega) hk).2.2.symm
  have hbd : ivP C (cycShift (numIntervals_pos C) r0 t) (k + 2) ≠
      ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 1) := fun h => by
    have h1 := (ivQ_dists C (cycShift (numIntervals_pos C) r0 t) (k + 1)).2
    rw [show ivP C (cycShift (numIntervals_pos C) r0 t) (k + 1 + 1) =
      ivP C (cycShift (numIntervals_pos C) r0 t) (k + 2) from rfl, ← h, dist_self] at h1
    norm_num at h1
  have hcd := ivQ_succ_ne C _ hT hk
  unfold plainK
  cases e k <;> cases e (k + 1) <;>
    simp [insOpt, Finset.card_insert_of_notMem, hab, hac, had, hbc, hbd, hcd]

/-- **Static degree-type bound (`hext`) from the degree of `p_{k+1}`:**
`deg(p_{k+1}) ≤ ext + 2 + [e k] + [e (k+1)]` gives `|N(p_{k+1}) \ plainK … k| ≤ ext`
(`ext = 1` for a degree-5 tri-tri or a degree-4 non-tri vertex, `0` for degree-4 tri-tri). -/
theorem plainK_ext_le {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r0 : Fin (numIntervals C)} {t : Nat}
    (hT : intTEff C (cycShift (numIntervals_pos C) r0 t) ≤ 5 * Real.pi / 6) {e : ℕ → Bool}
    (he : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      (e j = true ↔ isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j)))
    {k : ℕ} (hk : k + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t)) {ext : ℕ}
    (hdeg : (unitNbs M.X (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1)))).card ≤
      ext + 2 + (e k).toNat + (e (k + 1)).toNat) :
    (unitNbs M.X (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) \
      plainK C r0 t e k).card ≤ ext := by
  classical
  rw [Finset.card_sdiff_of_subset (plainK_subset_unitNbs he hk), card_plainK hT e hk]
  omega

/-- A `.deep` left endpoint of a non-`M1` block and the `.p1` right endpoint of the NEXT block
are never a modeled pair. -/
lemma nonModeled_deep_p1 (blocks : List GeomBlockSpec) {i : Nat} (hi : i < blocks.length)
    (hnm : (blocks[i]'hi).isM1 = false) : NonModeledPair blocks i (i + 1) .deep .p1 := by
  unfold NonModeledPair
  have hbi : blocks.getD i defaultBlockSpec = blocks[i]'hi := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  simp only [↓reduceIte, hbi, hnm]
  cases (blocks.getD (i + 1) defaultBlockSpec).isM1 <;> simp

/-- The boundary vertex `p_{D+1}` just past the end junction of interval `t` is the `.p1`
`RightEndpoint` of the next block (whenever that block exists in the window). -/
lemma interval_pSucc_rightP1 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    {t : Nat} (ht : t < rule.nodes.length)
    (hnext : blockOf rule.la t + 1 < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length) :
    RightEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1 + 1))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t + 1]'hnext) .p1
      (ivP C (cycShift (numIntervals_pos C) r0 t)
        (intLen C (cycShift (numIntervals_pos C) r0 t) + 1)) := by
  have hstep := winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) ht
  have hoff : winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1) + 1 ≤
      winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1 + 1) := by
    by_cases h : t + 1 < rule.nodes.length
    · have h1 := winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) h
      rw [blockOf_succ] at h1
      have h2 := intLen_pos C (cycShift (numIntervals_pos C) r0 (t + 1))
      omega
    · have ht1 : t + 1 = rule.nodes.length := by omega
      have hb : blockOf rule.la rule.nodes.length = blockOf rule.la t + 1 := by
        rw [← ht1, blockOf_succ]
      have h1 := winOffExt_ra_succ C r0 rule.la rule.nodes.length
      rw [hb] at h1
      omega
  show RightEndpoint C _ _ _ _ .p1 (C.poly.v (intVert C _ _))
  rw [intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le
    (intLen C (cycShift (numIntervals_pos C) r0 t) + 1),
    show winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) +
        (intLen C (cycShift (numIntervals_pos C) r0 t) + 1) =
      winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1) + 1 from by omega]
  exact RightEndpoint.p1 hoff

/-- **Neighbors of the end junction over a triangular last edge:** if the last edge `d = D - 1`
of interval `r` is triangular, the degree-3 junction `p_D` has exactly the neighbors
`p_{D-1}`, `p_{D+1}`, `q_{D-1}`. -/
theorem endJunc_nbs_of_tri {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) {d : ℕ} (hd : d + 1 = intLen C r)
    (htri : isTriEdge M.X C (intVert C r d)) :
    unitNbs M.X (ivP C r (d + 1)) = {ivP C r d, ivP C r (d + 2), ivQ C r d} := by
  have hdeg : (unitNbs M.X (C.poly.v (intVert C r (d + 1)))).card = 3 := by
    rw [hd, intVert_last]; exact deg3Idx_deg C _
  have htriE : isTriEdge M.X C (C.poly.prev (intVert C r (d + 1))) := by
    rw [prev_intVert_succ]; exact htri
  have h := (deg3_unitNbs_of_tri_in C (intVert C r (d + 1)) hdeg htriE).2.2.2.2
  rw [prev_intVert_succ, next_intVert] at h
  exact h

/-- **Residual junction separation (`JuncThirdSep`).** Every future-selectable neighbor `v` of the
end junction `p_D` of interval `t` other than `p_{D-1}`, `p_{D+1}` is not adjacent to an interior
boundary vertex `p_{k+1}` (`k + 2 ≤ D`). It is only needed when the last edge of the interval is
NOT triangular (then `v` is the third neighbor of the degree-3 junction `p_D`). -/
def JuncThirdSep {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (nodeGeom : Nat → GeomBlockSpec) (r0 : Fin (numIntervals C)) (rule : RuleSpec) (t : Nat) :
    Prop :=
  ∀ d, d + 1 = intLen C (cycShift (numIntervals_pos C) r0 t) →
  ∀ v ∈ futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)),
    dist (C.poly.v (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)))) v = 1 →
    v ≠ ivP C (cycShift (numIntervals_pos C) r0 t) d →
    v ≠ ivP C (cycShift (numIntervals_pos C) r0 t) (d + 2) →
    ∀ k, k + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) →
      dist (ivP C (cycShift (numIntervals_pos C) r0 t) (k + 1)) v ≠ 1

/-- **Canonical junction-aware reserved set (`plainWjunc`):** the interior set `plainWint` of
interval `t` together with the future-selectable neighbors of its end junction `p_D`. -/
noncomputable def plainWjunc {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (nodeGeom : Nat → GeomBlockSpec) (r0 : Fin (numIntervals C)) (rule : RuleSpec) (t : Nat) :
    Finset Plane := by
  classical
  exact plainWint C r0 t ∪
    (futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1))).filter
      (fun v => dist (C.poly.v (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)))) v = 1)

/-- **`hW_fut` for `plainWjunc`:** every future-selectable neighbor of `p_D` is reserved. -/
theorem plainWjunc_fut {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (nodeGeom : Nat → GeomBlockSpec) (r0 : Fin (numIntervals C)) (rule : RuleSpec) (t : Nat) :
    ∀ v ∈ futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)),
      dist (C.poly.v (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)))) v = 1 →
      v ∈ plainWjunc C nodeGeom r0 rule t := by
  classical
  intro v hv hd
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hd⟩)

/-- **`PlainW` for `plainWjunc` (`plainW_junc`).** The interior clause is `plainW_of_future`; for a
future-selectable neighbor `v` of `p_D`: `v = p_{D-1}` is interior, `v = p_{D+1}` is separated
from `p_{D-1}` by `dist_prev_next_ne_one` and from the deeper `p_{k+1}` by `WindowChordFree`
(`.deep` × `.p1`), and otherwise `v = q_{D-1}` (triangular last edge) or `JuncThirdSep` applies. -/
theorem plainW_junc {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hthird : (nodeGeom (rule.nodes[t]'ht)).tL = false → JuncThirdSep C nodeGeom r0 rule t) :
    PlainW C r0 t (plainWjunc C nodeGeom r0 rule t) := by
  classical
  have hint : PlainW C r0 t (plainWint C r0 t ∪ ∅) :=
    plainW_of_future hg ht hnm1 ∅ (fun v hv => absurd hv (Finset.notMem_empty v))
  refine plainW_of_future hg ht hnm1 _ ?_
  intro v hv k hk hdk
  obtain ⟨hvfut, hdD⟩ := Finset.mem_filter.mp hv
  obtain ⟨d, hd⟩ : ∃ d, d + 1 = intLen C (cycShift (numIntervals_pos C) r0 t) :=
    ⟨intLen C (cycShift (numIntervals_pos C) r0 t) - 1, by omega⟩
  have hjunc : intVert C (cycShift (numIntervals_pos C) r0 t) (d + 1) =
      deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)) := by
    rw [hd, intVert_last, cycNext_eq_cycShift_one, cycShift_add]
  by_cases h1 : v = ivP C (cycShift (numIntervals_pos C) r0 t) d
  · exact hint.hadj v (Finset.mem_union_left _ (mem_plainWint.mpr (Or.inl ⟨d, by omega, h1⟩)))
      k hk hdk
  by_cases h2 : v = ivP C (cycShift (numIntervals_pos C) r0 t) (d + 2)
  · exfalso
    by_cases hkd : k + 1 = d
    · have h := dist_prev_next_ne_one C (intVert C (cycShift (numIntervals_pos C) r0 t) (d + 1))
      rw [prev_intVert_succ, next_intVert] at h
      subst hkd
      rw [h2] at hdk
      exact h hdk
    · obtain ⟨-, j, hj, -, hle, -⟩ := (mem_futureSelSet_iff C _ _ _ _).mp hvfut
      rw [blockOf_succ] at hle
      have hnext : blockOf rule.la t + 1 <
          (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length := by omega
      have hb := blockOf_lt_length nodeGeom ht
      have hbm1 : ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'hb).isM1 =
          false := by
        rw [ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht]; exact hnm1
      have hp1 := interval_pSucc_rightP1 (C := C) (nodeGeom := nodeGeom) (r0 := r0) ht hnext
      rw [← hd] at hp1
      have h := hcf (i := blockOf rule.la t) (j := blockOf rule.la t + 1) (Nat.lt_succ_self _)
        hnext (interval_p_leftDeep hg ht hnm1 (j := k + 1) (by omega)) hp1
        (nonModeled_deep_p1 _ hb hbm1)
      exact h.2.1 (by rw [← h2]; exact hdk)
  cases htL : (nodeGeom (rule.nodes[t]'ht)).tL with
  | false => exact absurd hdk (hthird htL d hd v hvfut hdD h1 h2 k hk)
  | true =>
    have htri : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) d) := by
      have h := (hg.hmatch t ht).2.2.2.2.2.2.2.1 htL
      rw [← intVert_last C (cycShift (numIntervals_pos C) r0 t), ← hd, prev_intVert_succ] at h
      exact h
    have hnb : v ∈ unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (d + 1)) := by
      refine Finset.mem_filter.mpr ⟨((mem_futureSelSet_iff C _ _ _ _).mp hvfut).1, ?_⟩
      show dist (C.poly.v (intVert C _ (d + 1))) v = 1
      rw [hjunc]; exact hdD
    rw [endJunc_nbs_of_tri C _ hd htri] at hnb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
    rcases hnb with h | h | h
    · exact absurd h h1
    · exact absurd h h2
    · exact hint.hadj v
        (Finset.mem_union_left _ (mem_plainWint.mpr (Or.inr ⟨d, by omega, htri, h⟩))) k hk hdk

/-- `JuncThirdSep` is not needed for an interval whose last edge is triangular. -/
theorem plainW_junc_of_tri {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (htL : (nodeGeom (rule.nodes[t]'ht)).tL = true) :
    PlainW C r0 t (plainWjunc C nodeGeom r0 rule t) :=
  plainW_junc hg hcf ht hnm1 (fun h => absurd (htL.symm.trans h) (by decide))

/-! ## Section 2: Plain Defect Executors on `WinInv2` (Any Length `D ≥ 2`) -/

/-- A standard `WinInv2` frontier with closed `sCur` may be re-indexed to any outgoing edge mode
`em' ≠ 2`. -/
lemma winInv2_std_reindex {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    {em em' t : Nat} {F' : Frontier M}
    (h : WinInv2 C nodeGeom r0 rule em t (.std F')) (hem : em ≠ 1) (hem2 : em' ≠ 2) :
    WinInv2 C nodeGeom r0 rule em' t (.std F') :=
  winInv2_std_of_sNone hem2 (h.hs_of_ne1 hem F' rfl) h.hinv

/-- Triangle-flag function of a flag list (`false` beyond the list). -/
def flagFn (es : List Bool) : ℕ → Bool := fun j => es.getD j false

/-- External-degree function of a plain shape: for the interior vertex `p_j` (`1 ≤ j`),
`ext j = deg(p_j) - 2 - [e (j-1)] - [e j]` (`1` for degree-5 tri-tri and degree-4 non-tri
vertices, `0` for degree-4 tri-tri vertices). -/
def extFn (es : List Bool) (degs : List ℕ) : ℕ → ℕ := fun j =>
  degs.getD (j - 1) 0 - 2 - (es.getD (j - 1) false).toNat - (es.getD j false).toNat

/-- **Plain shape of an interval:** `es` lists the triangle flags of the `D = es.length` edges and
`degs` the degrees of the interior boundary vertices `p_1 … p_{D-1}`. -/
structure PlainShape {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (es : List Bool) (degs : List ℕ) : Prop where
  hlen : intLen C r = es.length
  htri : ∀ j, j < intLen C r → (flagFn es j = true ↔ isTriEdge M.X C (intVert C r j))
  hdeg : ∀ k, k + 2 ≤ intLen C r → (unitNbs M.X (ivP C r (k + 1))).card = degs.getD k 0

/-- Pure-kernel pool transition of a plain shape (all `D = es.length` edges by plain steps):
`D - 1` chained `poolStepPlain13` steps (`plainChainPool`) followed by the final junction step
with `ext_next = 0`. -/
def poolPlainShape (es : List Bool) (degs : List ℕ) (qa : Bool) (P : List DP13) : List DP13 :=
  DPEval.poolStepPlain13 0 (flagFn es (es.length - 1)) (flagFn es (es.length - 2)) false
    (plainChainPool (extFn es degs) (flagFn es) qa P (es.length - 1))

/-- The static bound `hext` of every interior vertex of a `PlainShape`. -/
theorem PlainShape.hext {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r0 : Fin (numIntervals C)} {t : Nat} {es : List Bool} {degs : List ℕ}
    (hsh : PlainShape C (cycShift (numIntervals_pos C) r0 t) es degs)
    (hT : intTEff C (cycShift (numIntervals_pos C) r0 t) ≤ 5 * Real.pi / 6) :
    ∀ k, k + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) →
      (unitNbs M.X (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) \
        plainK C r0 t (flagFn es) k).card ≤ extFn es degs (k + 1) := by
  intro k hk
  refine plainK_ext_le hT hsh.htri hk ?_
  have h := hsh.hdeg k hk
  rw [show (unitNbs M.X (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1)))).card =
    degs.getD k 0 from h]
  simp only [extFn, flagFn, Nat.add_sub_cancel]
  omega

/-- **Plain Shape Executor from a Standard Junction (`plainShape_std_exec`).**
For a non-`M1` interval `t` with `PlainShape … es degs` (ANY length `D = es.length ≥ 2`), entered
from a standard junction frontier with no pending `s`-flank:
`WinInv2 … em_in t (.std Fs) → WinInv2 … em_out (t + 1) (.std F')` (`em_out ≠ 2`) with the pool
`poolPlainShape es degs tL_in (poolPrepNonM1 …)`. ALL side conditions of
`plain_defect_exec_std` are discharged: `hext` from the degrees, `hapex` from `ivQ_succ_ne`,
`PlainW` / `hW_fut` from `plainW_junc` / `plainWjunc_fut` (the residual `JuncThirdSep` is only
needed when the last edge is not triangular). -/
theorem plainShape_std_exec {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {Fs : Frontier M} {P : List DP13} {tL_in : Bool} {em_in em_out : Nat}
    (hem : em_in ≠ 1 ∨ t = 0) (hem2 : em_out ≠ 2)
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in (.std Fs))
    (hP : SoundPool13 Fs P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.std Fs))
    {es : List Bool} {degs : List ℕ}
    (hsh : PlainShape C (cycShift (numIntervals_pos C) r0 t) es degs) (hD : 2 ≤ es.length)
    (hthird : (nodeGeom (rule.nodes[t]'ht)).tL = false → JuncThirdSep C nodeGeom r0 rule t) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)))
        (flagFn es (es.length - 1)) (.std F') ∧
      SoundJuncPool (.std F')
        (.std (poolPlainShape es degs tL_in
          (poolPrepNonM1 tL_in (flagFn es 0) (t == 0) em_in P))) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') := by
  have hT := hg.hT_bound t ht hnm1
  obtain ⟨k, hk⟩ : ∃ k, es.length = k + 2 := ⟨es.length - 2, by omega⟩
  have hkD : k + 2 = intLen C (cycShift (numIntervals_pos C) r0 t) := by rw [hsh.hlen, hk]
  obtain ⟨F', hJ, hPool, hW⟩ :=
    plain_defect_exec_std hg hcf ht hnm1 hem hcov hP hinv
      (plainW_junc hg hcf ht hnm1 hthird) (plainWjunc_fut C nodeGeom r0 rule t) hsh.htri
      (fun j hj _ _ => ivQ_succ_ne C _ hT hj) (extFn es degs) (hsh.hext hT) hkD
  have h1 : es.length - 1 = k + 1 := by omega
  have h2 : es.length - 2 = k := by omega
  refine ⟨F', ?_, ?_, winInv2_std_reindex hW (by decide) hem2⟩
  · rw [h1]; exact hJ
  · unfold poolPlainShape; rw [h1, h2]; exact hPool

/-- **Plain Shape Executor from an `M1` Junction with `t0 = false` (`plainShape_m1_exec`).**
Same as `plainShape_std_exec` for an interval reached through an `M1` edge whose first edge is not
triangular (`winInv2_prep_nonM1_m1`, `qa_in = false`). -/
theorem plainShape_m1_exec {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht0f : (nodeGeom (rule.nodes[t]'ht)).t0 = false)
    {Fm : M1OutFrontier M} {P : List DP14} {em_in em_out : Nat} (hem2 : em_out ≠ 2)
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.m1 Fm))
    {es : List Bool} {degs : List ℕ}
    (hsh : PlainShape C (cycShift (numIntervals_pos C) r0 t) es degs) (hD : 2 ≤ es.length)
    (hthird : (nodeGeom (rule.nodes[t]'ht)).tL = false → JuncThirdSep C nodeGeom r0 rule t) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)))
        (flagFn es (es.length - 1)) (.std F') ∧
      SoundJuncPool (.std F')
        (.std (poolPlainShape es degs false
          (paretoMap DP13.leBool (fun d => (closeM1NonTri d).chargeXp 1) P))) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') := by
  have hT := hg.hT_bound t ht hnm1
  obtain ⟨k, hk⟩ : ∃ k, es.length = k + 2 := ⟨es.length - 2, by omega⟩
  have hkD : k + 2 = intLen C (cycShift (numIntervals_pos C) r0 t) := by rw [hsh.hlen, hk]
  obtain ⟨F', hJ, hPool, hW⟩ :=
    plain_defect_exec_m1 hg hcf ht hnm1 ht0f hcov hP hinv
      (plainW_junc hg hcf ht hnm1 hthird) (plainWjunc_fut C nodeGeom r0 rule t) hsh.htri
      (fun j hj _ _ => ivQ_succ_ne C _ hT hj) (extFn es degs) (hsh.hext hT) hkD
  have h1 : es.length - 1 = k + 1 := by omega
  have h2 : es.length - 2 = k := by omega
  refine ⟨F', ?_, ?_, winInv2_std_reindex hW (by decide) hem2⟩
  · rw [h1]; exact hJ
  · unfold poolPlainShape; rw [h1, h2]; exact hPool

/-- The eight defect kinds executed by plain steps. -/
inductive DefectKind where
  | E5_5 | E5_nt | Ent_5 | Ent_nt | A5 | Ant | m5e | mnte

/-- Triangle flags of the edges of a defect kind with size parameter `n` (`D = n + 3`):
`E*` kinds have `k = n` clean interior vertices between their two end defects, `A5` / `Ant` have
`D = n + 3`, `m5e` / `mnte` have `L4 = n + 1`. -/
def DefectKind.flags : DefectKind → ℕ → List Bool
  | .E5_5, n => List.replicate (n + 3) true
  | .E5_nt, n => List.replicate (n + 2) true ++ [false]
  | .Ent_5, n => false :: List.replicate (n + 2) true
  | .Ent_nt, n => false :: (List.replicate (n + 1) true ++ [false])
  | .A5, n => List.replicate (n + 3) true
  | .Ant, n => false :: List.replicate (n + 2) true
  | .m5e, n => List.replicate (n + 3) true
  | .mnte, n => List.replicate (n + 2) true ++ [false]

/-- Degrees of the interior boundary vertices `p_1 … p_{D-1}` of a defect kind. -/
def DefectKind.degs : DefectKind → ℕ → List ℕ
  | .E5_5, n => 5 :: (List.replicate n 4 ++ [5])
  | .E5_nt, n => 5 :: (List.replicate n 4 ++ [4])
  | .Ent_5, n => 4 :: (List.replicate n 4 ++ [5])
  | .Ent_nt, n => 4 :: (List.replicate n 4 ++ [4])
  | .A5, n => 5 :: List.replicate (n + 1) 4
  | .Ant, n => List.replicate (n + 2) 4
  | .m5e, n => List.replicate (n + 1) 4 ++ [5]
  | .mnte, n => List.replicate (n + 2) 4

lemma DefectKind.flags_length (K : DefectKind) (n : ℕ) : (K.flags n).length = n + 3 := by
  cases K <;> simp [DefectKind.flags]

/-- **End-to-End Defect Kind Executor from a Standard Junction (`defectKind_std_exec`):**
`E5_5`, `E5_nt`, `Ent_5`, `Ent_nt` (`k = n`), `A5`, `Ant` (`D = n + 3`), `m5e`, `mnte`
(`L4 = n + 1`) for EVERY `n`, executed by plain steps. -/
theorem defectKind_std_exec {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {Fs : Frontier M} {P : List DP13} {tL_in : Bool} {em_in em_out : Nat}
    (hem : em_in ≠ 1 ∨ t = 0) (hem2 : em_out ≠ 2)
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in (.std Fs))
    (hP : SoundPool13 Fs P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.std Fs))
    (K : DefectKind) (n : ℕ)
    (hsh : PlainShape C (cycShift (numIntervals_pos C) r0 t) (K.flags n) (K.degs n))
    (hthird : (nodeGeom (rule.nodes[t]'ht)).tL = false → JuncThirdSep C nodeGeom r0 rule t) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)))
        (flagFn (K.flags n) ((K.flags n).length - 1)) (.std F') ∧
      SoundJuncPool (.std F')
        (.std (poolPlainShape (K.flags n) (K.degs n) tL_in
          (poolPrepNonM1 tL_in (flagFn (K.flags n) 0) (t == 0) em_in P))) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') :=
  plainShape_std_exec hg hcf ht hnm1 hem hem2 hcov hP hinv hsh
    (by rw [DefectKind.flags_length]; omega) hthird

/-- **End-to-End Defect Kind Executor from an `M1` Junction (`defectKind_m1_exec`):** the kinds
whose first edge is not triangular (`Ent_5`, `Ent_nt`, `Ant`; `t0 = false`) entered through an
`M1` edge. -/
theorem defectKind_m1_exec {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht0f : (nodeGeom (rule.nodes[t]'ht)).t0 = false)
    {Fm : M1OutFrontier M} {P : List DP14} {em_in em_out : Nat} (hem2 : em_out ≠ 2)
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.m1 Fm))
    (K : DefectKind) (n : ℕ)
    (hsh : PlainShape C (cycShift (numIntervals_pos C) r0 t) (K.flags n) (K.degs n))
    (hthird : (nodeGeom (rule.nodes[t]'ht)).tL = false → JuncThirdSep C nodeGeom r0 rule t) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)))
        (flagFn (K.flags n) ((K.flags n).length - 1)) (.std F') ∧
      SoundJuncPool (.std F')
        (.std (poolPlainShape (K.flags n) (K.degs n) false
          (paretoMap DP13.leBool (fun d => (closeM1NonTri d).chargeXp 1) P))) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') :=
  plainShape_m1_exec hg hcf ht hnm1 ht0f hem2 hcov hP hinv hsh
    (by rw [DefectKind.flags_length]; omega) hthird

/-! ### Explicit pools of the short kinds (`v10` reference: `_run_body`) -/

/-- `E5_5`, `k = 0` (`D = 3`, degrees `5, 5`): `ext = 1, 1, 0`. -/
theorem poolPlainShape_E5_5_k0 (qa : Bool) (P : List DP13) :
    poolPlainShape (DefectKind.E5_5.flags 0) (DefectKind.E5_5.degs 0) qa P =
      DPEval.poolStepPlain13 0 true true false
        (DPEval.poolStepPlain13 1 true true false
          (DPEval.poolStepPlain13 1 true qa (qa && true) P)) := rfl

/-- `E5_5`, `k = 1` (`D = 4`, degrees `5, 4, 5`): `ext = 1, 0, 1, 0`. -/
theorem poolPlainShape_E5_5_k1 (qa : Bool) (P : List DP13) :
    poolPlainShape (DefectKind.E5_5.flags 1) (DefectKind.E5_5.degs 1) qa P =
      DPEval.poolStepPlain13 0 true true false
        (DPEval.poolStepPlain13 1 true true false
          (DPEval.poolStepPlain13 0 true true false
            (DPEval.poolStepPlain13 1 true qa (qa && true) P))) := rfl

/-- `E5_nt`, `k = 0` (`D = 3`, last edge non-triangular): `ext = 1, 1, 0`. -/
theorem poolPlainShape_E5_nt_k0 (qa : Bool) (P : List DP13) :
    poolPlainShape (DefectKind.E5_nt.flags 0) (DefectKind.E5_nt.degs 0) qa P =
      DPEval.poolStepPlain13 0 false true false
        (DPEval.poolStepPlain13 1 true true false
          (DPEval.poolStepPlain13 1 true qa (qa && true) P)) := rfl

/-- `E5_nt`, `k = 1` (`D = 4`): `ext = 1, 0, 1, 0`. -/
theorem poolPlainShape_E5_nt_k1 (qa : Bool) (P : List DP13) :
    poolPlainShape (DefectKind.E5_nt.flags 1) (DefectKind.E5_nt.degs 1) qa P =
      DPEval.poolStepPlain13 0 false true false
        (DPEval.poolStepPlain13 1 true true false
          (DPEval.poolStepPlain13 0 true true false
            (DPEval.poolStepPlain13 1 true qa (qa && true) P))) := rfl

/-- `Ent_5`, `k = 0` (`D = 3`, first edge non-triangular): `ext = 1, 1, 0`. -/
theorem poolPlainShape_Ent_5_k0 (qa : Bool) (P : List DP13) :
    poolPlainShape (DefectKind.Ent_5.flags 0) (DefectKind.Ent_5.degs 0) qa P =
      DPEval.poolStepPlain13 0 true true false
        (DPEval.poolStepPlain13 1 true false false
          (DPEval.poolStepPlain13 1 false qa (qa && false) P)) := rfl

/-- `Ent_5`, `k = 1` (`D = 4`): `ext = 1, 0, 1, 0`. -/
theorem poolPlainShape_Ent_5_k1 (qa : Bool) (P : List DP13) :
    poolPlainShape (DefectKind.Ent_5.flags 1) (DefectKind.Ent_5.degs 1) qa P =
      DPEval.poolStepPlain13 0 true true false
        (DPEval.poolStepPlain13 1 true true false
          (DPEval.poolStepPlain13 0 true false false
            (DPEval.poolStepPlain13 1 false qa (qa && false) P))) := rfl

/-- `Ent_nt`, `k = 0` (`D = 3`, first and last edges non-triangular): `ext = 1, 1, 0`. -/
theorem poolPlainShape_Ent_nt_k0 (qa : Bool) (P : List DP13) :
    poolPlainShape (DefectKind.Ent_nt.flags 0) (DefectKind.Ent_nt.degs 0) qa P =
      DPEval.poolStepPlain13 0 false true false
        (DPEval.poolStepPlain13 1 true false false
          (DPEval.poolStepPlain13 1 false qa (qa && false) P)) := rfl

/-- `Ent_nt`, `k = 1` (`D = 4`): `ext = 1, 0, 1, 0`. -/
theorem poolPlainShape_Ent_nt_k1 (qa : Bool) (P : List DP13) :
    poolPlainShape (DefectKind.Ent_nt.flags 1) (DefectKind.Ent_nt.degs 1) qa P =
      DPEval.poolStepPlain13 0 false true false
        (DPEval.poolStepPlain13 1 true true false
          (DPEval.poolStepPlain13 0 true false false
            (DPEval.poolStepPlain13 1 false qa (qa && false) P))) := rfl

/-- `A5`, `D = 3` (degrees `5, 4`): `ext = 1, 0, 0`. -/
theorem poolPlainShape_A5_D3 (qa : Bool) (P : List DP13) :
    poolPlainShape (DefectKind.A5.flags 0) (DefectKind.A5.degs 0) qa P =
      DPEval.poolStepPlain13 0 true true false
        (DPEval.poolStepPlain13 0 true true false
          (DPEval.poolStepPlain13 1 true qa (qa && true) P)) := rfl

/-- `Ant`, `D = 3` (first edge non-triangular, degrees `4, 4`): `ext = 1, 0, 0`. -/
theorem poolPlainShape_Ant_D3 (qa : Bool) (P : List DP13) :
    poolPlainShape (DefectKind.Ant.flags 0) (DefectKind.Ant.degs 0) qa P =
      DPEval.poolStepPlain13 0 true true false
        (DPEval.poolStepPlain13 0 true false false
          (DPEval.poolStepPlain13 1 false qa (qa && false) P)) := rfl

/-- `m5e`, `L4 = 1` (`D = 3`, degrees `4, 5`): `ext = 0, 1, 0`. -/
theorem poolPlainShape_m5e_L1 (qa : Bool) (P : List DP13) :
    poolPlainShape (DefectKind.m5e.flags 0) (DefectKind.m5e.degs 0) qa P =
      DPEval.poolStepPlain13 0 true true false
        (DPEval.poolStepPlain13 1 true true false
          (DPEval.poolStepPlain13 0 true qa (qa && true) P)) := rfl

/-- `mnte`, `L4 = 1` (`D = 3`, last edge non-triangular, degrees `4, 4`): `ext = 0, 1, 0`. -/
theorem poolPlainShape_mnte_L1 (qa : Bool) (P : List DP13) :
    poolPlainShape (DefectKind.mnte.flags 0) (DefectKind.mnte.degs 0) qa P =
      DPEval.poolStepPlain13 0 false true false
        (DPEval.poolStepPlain13 1 true true false
          (DPEval.poolStepPlain13 0 true qa (qa && true) P)) := rfl

/-! ## Section 3: Shift-Potential Clean Runs of Arbitrary Length on `WinInv2` -/

/-- **Finite normalized `DP10` shift-potential automaton** for conservative clean-run columns:
states `0 … n - 1` with normalized tables `dp u`, potentials `pot u`, and a transition
`next u qe = (u', g)` for every external apex count `qe ≤ 3`. -/
structure ShiftPotTable where
  n : ℕ
  dp : ℕ → DP10
  pot : ℕ → Int
  next : ℕ → ℕ → ℕ × Int

namespace ShiftPotTable

/-- Potential lower bound (`NEG` underflow guard) of every state. -/
def potOK (T : ShiftPotTable) : Bool :=
  (List.range T.n).all fun u => decide (-100000 ≤ T.pot u)

/-- Per-step shift-potential closure: for every state `u` and every `qe ≤ 3`, the successor
`(u', g) = next u qe` is a state, `dp u'` shifted by `g` is dominated by the conservative column
step of `dp u`, and `pot u' ≤ pot u + g`. -/
def stepOK (T : ShiftPotTable) : Bool :=
  (List.range T.n).all fun u => (List.range 4).all fun qe =>
    decide ((T.next u qe).1 < T.n) &&
    (DP10.leShiftBool (T.next u qe).2 (T.dp (T.next u qe).1)
        (DP10.stepCol false false false false false false false false false false 0 qe (T.dp u)) &&
      decide (T.pot (T.next u qe).1 ≤ T.pot u + (T.next u qe).2))

/-- Entry check of a concrete `DP10` pool: every table is dominated by a shifted state. -/
def entryOK (T : ShiftPotTable) (P : List DP10) : Bool :=
  P.all fun d => (List.range T.n).any fun u => DP10.leShiftBool (T.pot u) (T.dp u) d

/-- Entry check for every first-column external count `q1 ≤ 3`. -/
def initOK (T : ShiftPotTable) (P0 : ℕ → List DP10) : Bool :=
  (List.range 4).all fun q1 => T.entryOK (P0 q1)

/-- Exit check into a `DP13` pool: `P_out` dominates the extraction of every shifted state. -/
def exitOK13 (T : ShiftPotTable) (ex : DP10 → DP13) (P_out : List DP13) : Bool :=
  (List.range T.n).all fun u =>
    P_out.any fun w => DP13.leBool w (ex (DP10.shift (T.pot u) (T.dp u)))

/-- Exit check into a `DP6` pool (open-left corner frontier). -/
def exitOK6 (T : ShiftPotTable) (ex : DP10 → DP6) (P_out : List DP6) : Bool :=
  (List.range T.n).all fun u =>
    P_out.any fun w => DP6.leBool w (ex (DP10.shift (T.pot u) (T.dp u)))

theorem pot_spec {T : ShiftPotTable} (h : T.potOK = true) {u : ℕ} (hu : u < T.n) :
    -100000 ≤ T.pot u := by
  unfold potOK at h
  exact of_decide_eq_true (List.all_eq_true.mp h u (List.mem_range.mpr hu))

theorem step_spec {T : ShiftPotTable} (h : T.stepOK = true) {u qe : ℕ} (hu : u < T.n)
    (hq : qe < 4) :
    (T.next u qe).1 < T.n ∧
    DP10.leShiftBool (T.next u qe).2 (T.dp (T.next u qe).1)
      (DP10.stepCol false false false false false false false false false false 0 qe (T.dp u)) =
        true ∧
    T.pot (T.next u qe).1 ≤ T.pot u + (T.next u qe).2 := by
  unfold stepOK at h
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp h u (List.mem_range.mpr hu)) qe
    (List.mem_range.mpr hq)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  exact ⟨h1.1, h1.2.1, h1.2.2⟩

/-- A sound entry pool passing `entryOK` yields a sound shifted state. -/
theorem entry_sound {M : MinimalCounterexample19_72} {T : ShiftPotTable} {F : RunFrontier M}
    {P : List DP10} (hP : SoundPool10 F P) (h : T.entryOK P = true) :
    ∃ u, u < T.n ∧ SoundDP10 F (DP10.shift (T.pot u) (T.dp u)) := by
  obtain ⟨u, hu, hs⟩ := shiftPot_init_of_pool (initStates := List.range T.n) hP h
  exact ⟨u, List.mem_range.mp hu, hs⟩

end ShiftPotTable

/-- **Arbitrary-Length Shift-Potential Clean Run (`shiftPot_cleanRun`).** `L` conservative
clean-run column steps `m → m + L` (ANY `L ∈ ℕ`) keep a shifted automaton state sound:
`SoundDP10 F (shift (pot u) (dp u))` at column `m` gives `SoundDP10 F' (shift (pot u') (dp u'))`
at column `m + L` for some state `u'`, together with `CleanRunInv`. -/
theorem shiftPot_cleanRun {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (T : ShiftPotTable) (hstep : T.stepOK = true) (hpot : T.potOK = true) {E : ℕ} (L : ℕ) :
    ∀ {m : ℕ} {F : RunFrontier M} {u : ℕ},
      CleanRunInv C nodeGeom r0 rule t E m F → u < T.n →
      SoundDP10 F (DP10.shift (T.pot u) (T.dp u)) → m + L + 2 ≤ E →
      (∀ j, m + 1 ≤ j → j ≤ m + L + 1 →
        (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4) →
      (∀ j, m ≤ j → j ≤ m + L + 1 →
        isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j)) →
      ∃ (F' : RunFrontier M) (u' : ℕ), u' < T.n ∧
        CleanRunInv C nodeGeom r0 rule t E (m + L) F' ∧
        SoundDP10 F' (DP10.shift (T.pot u') (T.dp u')) := by
  induction L with
  | zero =>
    intro m F u hinv hu hs _ _ _
    exact ⟨F, u, hu, hinv, hs⟩
  | succ n ih =>
    intro m F u hinv hu hs hmE hdeg htri
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, qe, S, -, hqe, hflags, hinv1, -⟩ :=
      cleanRunInv_step hg ht hnm1 hinv (P := [DP10.shift (T.pot u) (T.dp u)])
        ⟨_, by simp, hs⟩ (by omega)
        (hdeg (m + 1) le_rfl (by omega)) (hdeg (m + 2) (by omega) (by omega))
        (htri m le_rfl (by omega)) (htri (m + 1) (by omega) (by omega))
        (htri (m + 2) (by omega) (by omega))
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hflags
    obtain ⟨hu1, hle, hpot1⟩ := T.step_spec hstep hu (show qe < 4 by omega)
    have hs1 : SoundDP10 S.nextFrontier
        (DP10.shift (T.pot (T.next u qe).1) (T.dp (T.next u qe).1)) :=
      SoundDP10.mono_shift hpot1 (SoundDP10.stepCol_of_leShift S (T.pot_spec hpot hu) hs hle)
    obtain ⟨F', u', hu', hinv', hs'⟩ := ih hinv1 hu1 hs1 (by omega)
      (fun j h1 h2 => hdeg j (by omega) (by omega))
      (fun j h1 h2 => htri j (by omega) (by omega))
    exact ⟨F', u', hu', by rw [show m + (n + 1) = m + 1 + n by omega]; exact hinv', hs'⟩

/-- **Shift-potential clean strip, from the first column to the last one.** From the first clean
column (`CleanRunInv … D 1 F1`, entry pool `P1` passing `entryOK`) of a clean strip of ARBITRARY
length `D ≥ 3`, reaches the last column `D - 2` with a sound shifted automaton state. -/
theorem shiftPot_cleanStrip_run {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (T : ShiftPotTable) (hstep : T.stepOK = true) (hpot : T.potOK = true)
    {F1 : RunFrontier M} {P1 : List DP10}
    (hinv1 : CleanRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 1 F1)
    (hP1 : SoundPool10 F1 P1) (hentry : T.entryOK P1 = true)
    (hD : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg : ∀ j, 1 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4)
    (htri : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j)) :
    ∃ (F2 : RunFrontier M) (u : ℕ), u < T.n ∧
      CleanRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t))
        (1 + (intLen C (cycShift (numIntervals_pos C) r0 t) - 3)) F2 ∧
      SoundDP10 F2 (DP10.shift (T.pot u) (T.dp u)) := by
  obtain ⟨u0, hu0, hs0⟩ := T.entry_sound hP1 hentry
  exact shiftPot_cleanRun hg ht hnm1 T hstep hpot (intLen C (cycShift (numIntervals_pos C) r0 t) - 3) hinv1 hu0 hs0 (by omega)
    (fun j h1 h2 => hdeg j (by omega) (by omega)) (fun j h1 h2 => htri j (by omega))

/-- **Shift-Potential Clean Strip Exit to a Standard Junction.** From the first clean column of
a clean strip of ARBITRARY length `D ≥ 3`: `WinInv2 … em_out (t + 1) (.std F')` (`em_out ≠ 2`)
with `SoundJuncPool (.std F') (.std P_out)` for any `P_out` passing `exitOK13`. -/
theorem shiftPot_cleanStrip_exit_std {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (T : ShiftPotTable) (hstep : T.stepOK = true) (hpot : T.potOK = true)
    {F1 : RunFrontier M} {P1 : List DP10}
    (hinv1 : CleanRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 1 F1)
    (hP1 : SoundPool10 F1 P1) (hentry : T.entryOK P1 = true)
    (hD : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg : ∀ j, 1 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4)
    (htri : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (M_ge_2 st3 : Bool) {em_out : Nat} (hem2 : em_out ≠ 2) {P_out : List DP13}
    (hexit : T.exitOK13
      (extractRunToFrontier M_ge_2 false false false false st3 false 0) P_out = true) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F') ∧
      SoundJuncPool (.std F') (.std P_out) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') := by
  obtain ⟨F2, u, hu, hinv2, hs2⟩ :=
    shiftPot_cleanStrip_run hg ht hnm1 T hstep hpot hinv1 hP1 hentry hD hdeg htri
  obtain ⟨F', hJ, hPool, hW⟩ :=
    cleanRunInv_extract_std hg hcf ht hnm1 hinv2 (P := [DP10.shift (T.pot u) (T.dp u)])
      ⟨_, by simp, hs2⟩ (by omega) rfl
      (hdeg _ (by omega) (by omega)) (htri _ (by omega)) (htri _ (by omega)) M_ge_2 st3 hem2
  refine ⟨F', hJ, ?_, hW⟩
  have hx : SoundDP13 F' (extractRunToFrontier M_ge_2 false false false false st3 false 0
      (DP10.shift (T.pot u) (T.dp u))) := by
    have h : SoundPool13 F' (poolExtractRunToFrontier M_ge_2 false false false false st3 false 0
        [DP10.shift (T.pot u) (T.dp u)]) := hPool
    unfold poolExtractRunToFrontier at h
    rw [paretoMap_singleton] at h
    obtain ⟨w, hw, hsw⟩ := h
    rw [List.mem_singleton] at hw
    exact hw ▸ hsw
  unfold ShiftPotTable.exitOK13 at hexit
  obtain ⟨w, hw_mem, hle⟩ :=
    List.any_eq_true.mp (List.all_eq_true.mp hexit u (List.mem_range.mpr hu))
  show SoundPool13 F' P_out
  exact ⟨w, hw_mem, SoundDP13.mono_leBool hle hx⟩

/-- **Shift-Potential Clean Strip Exit into an `M1` Junction (`em_out = 2`).** -/
theorem shiftPot_cleanStrip_exit_m1In {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht1 : t + 1 < rule.nodes.length)
    (hm1_next : (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true)
    (T : ShiftPotTable) (hstep : T.stepOK = true) (hpot : T.potOK = true)
    {F1 : RunFrontier M} {P1 : List DP10}
    (hinv1 : CleanRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 1 F1)
    (hP1 : SoundPool10 F1 P1) (hentry : T.entryOK P1 = true)
    (hD : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg : ∀ j, 1 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4)
    (htri : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (M_ge_2 : Bool) {P_out : List DP13}
    (hexit : T.exitOK13 (extractRunToM1In M_ge_2 false false false false true) P_out = true) :
    ∃ Fmi' : M1InFrontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In Fmi') ∧
      SoundJuncPool (.m1In Fmi') (.std P_out) ∧
      WinInv2 C nodeGeom r0 rule 2 (t + 1) (.m1In Fmi') := by
  obtain ⟨F2, u, hu, hinv2, hs2⟩ :=
    shiftPot_cleanStrip_run hg ht hnm1 T hstep hpot hinv1 hP1 hentry hD hdeg htri
  obtain ⟨F', hJ, hPool, hW⟩ :=
    cleanRunInv_extract_m1In hg ht hnm1 ht1 hm1_next hinv2
      (P := [DP10.shift (T.pot u) (T.dp u)]) ⟨_, by simp, hs2⟩ (by omega) rfl
      (hdeg _ (by omega) (by omega)) (htri _ (by omega)) (htri _ (by omega)) M_ge_2
  refine ⟨F', hJ, ?_, hW⟩
  have hx : SoundM1In F' (extractRunToM1In M_ge_2 false false false false true
      (DP10.shift (T.pot u) (T.dp u))) := by
    have h : SoundPoolM1In F' (poolExtractRunToM1In M_ge_2 false false false false true
        [DP10.shift (T.pot u) (T.dp u)]) := hPool
    unfold poolExtractRunToM1In at h
    rw [paretoMap_singleton] at h
    obtain ⟨w, hw, hsw⟩ := h
    rw [List.mem_singleton] at hw
    exact hw ▸ hsw
  unfold ShiftPotTable.exitOK13 at hexit
  obtain ⟨w, hw_mem, hle⟩ :=
    List.any_eq_true.mp (List.all_eq_true.mp hexit u (List.mem_range.mpr hu))
  show SoundPoolM1In F' P_out
  exact ⟨w, hw_mem, SoundM1In.mono_leBool hle hx⟩

/-- **Shift-Potential Clean Left Half Exiting into an `Open6Frontier` (`shiftPot_cleanLeft_open6`).**
`L` further clean columns (ANY `L ∈ ℕ`) from a sound shifted state at column `m`, followed by the
open-left extraction at column `m + L`: the entry frontier of the `mid5` / `midnt` corners with
`SoundPool6 F' P_out` for any `P_out` passing `exitOK6`. -/
theorem shiftPot_cleanLeft_open6 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (T : ShiftPotTable) (hstep : T.stepOK = true) (hpot : T.potOK = true)
    {E m : ℕ} (L : ℕ) {F : RunFrontier M} {P : List DP10}
    (hinv : CleanRunInv C nodeGeom r0 rule t E m F)
    (hP : SoundPool10 F P) (hentry : T.entryOK P = true)
    (hmE : m + L + 2 ≤ E)
    (hdeg : ∀ j, m + 1 ≤ j → j ≤ m + L + 1 →
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4)
    (htri : ∀ j, m ≤ j → j ≤ m + L + 1 →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (L4_ge_2 : Bool) {P_out : List DP6}
    (hexit : T.exitOK6 (extractRunToOpen6 L4_ge_2 false false false false) P_out = true) :
    ∃ F' : Open6Frontier M false,
      F'.pM = ivP C (cycShift (numIntervals_pos C) r0 t) (m + L) ∧
      F'.qM = some (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + L)) ∧ F'.sM = none ∧
      Open6Cov C F' (intVert C (cycShift (numIntervals_pos C) r0 t) (m + L)) ∧
      SoundPool6 F' P_out ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F'.proc := by
  obtain ⟨u0, hu0, hs0⟩ := T.entry_sound hP hentry
  obtain ⟨F2, u, hu, hinv2, hs2⟩ :=
    shiftPot_cleanRun hg ht hnm1 T hstep hpot L hinv hu0 hs0 hmE hdeg htri
  obtain ⟨F', -, hpM, hqM, hsM, hcov, hPool, hown⟩ :=
    cleanRunInv_extract_open6 hinv2 (P := [DP10.shift (T.pot u) (T.dp u)])
      ⟨_, by simp, hs2⟩ L4_ge_2
  refine ⟨F', hpM, hqM, hsM, hcov, ?_, hown⟩
  have hx : SoundDP6 F' (extractRunToOpen6 L4_ge_2 false false false false
      (DP10.shift (T.pot u) (T.dp u))) := by
    have h := hPool
    unfold poolExtractRunToOpen6 at h
    rw [paretoMap_singleton] at h
    obtain ⟨w, hw, hsw⟩ := h
    rw [List.mem_singleton] at hw
    exact hw ▸ hsw
  unfold ShiftPotTable.exitOK6 at hexit
  obtain ⟨w, hw_mem, hle⟩ :=
    List.any_eq_true.mp (List.all_eq_true.mp hexit u (List.mem_range.mpr hu))
  exact ⟨w, hw_mem, SoundDP6.mono_leBool hle hx⟩

/-! ### End-to-end `WinInv2` executors of the clean strip (`S3_hi_4quad`, every `D ≥ 2`) -/

theorem ShiftPotTable.init_spec {T : ShiftPotTable} {P0 : ℕ → List DP10}
    (h : T.initOK P0 = true) {q1 : ℕ} (hq : q1 ≤ 3) : T.entryOK (P0 q1) = true := by
  unfold ShiftPotTable.initOK at h
  exact List.all_eq_true.mp h q1 (List.mem_range.mpr (by omega))

/-- The residual `JuncThirdSep` input of the plain executors is vacuous when the last edge of the
interval is triangular. -/
theorem juncThird_of_lastTri {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (htri : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t) - 1))) :
    (nodeGeom (rule.nodes[t]'ht)).tL = false → JuncThirdSep C nodeGeom r0 rule t := by
  intro htL
  exfalso
  have hm := hg.hmatch t ht
  have hpos : 1 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) := le_trans hm.2.1 hm.2.2.1
  obtain ⟨d, hd⟩ : ∃ d, d + 1 = intLen C (cycShift (numIntervals_pos C) r0 t) := ⟨intLen C (cycShift (numIntervals_pos C) r0 t) - 1, by omega⟩
  have h := hm.2.2.2.2.2.2.2.2 htL hnm1
  rw [← intVert_last C (cycShift (numIntervals_pos C) r0 t), ← hd, prev_intVert_succ] at h
  have hd' : intLen C (cycShift (numIntervals_pos C) r0 t) - 1 = d := by omega
  rw [hd'] at htri
  exact h htri

/-- **First clean column from a standard junction.** -/
theorem cleanStrip_firstCol_std {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hnext : blockOf rule.la t + 1 < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length)
    {Fs : Frontier M} {P : List DP13} {tL_in : Bool} {em_in : Nat}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in (.std Fs))
    (hP : SoundPool13 Fs P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.std Fs))
    (hem_in : em_in ≠ 1 ∨ t = 0)
    (hD : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg : ∀ j, 1 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4)
    (htri : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j)) :
    ∃ (q1 : ℕ) (F1 : RunFrontier M), q1 ≤ 3 ∧
      CleanRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 1 F1 ∧
      SoundPool10 F1 (poolInitRunFromFrontier tL_in tL_in false q1
        (poolPrepNonM1 tL_in true (t == 0) em_in P)) := by
  have ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = true := by
    by_contra hne
    have hf : (nodeGeom (rule.nodes[t]'ht)).t0 = false := by simpa using hne
    exact (hg.hmatch t ht).2.2.2.2.2.2.1 hf hnm1
      (intVert_zero C (cycShift (numIntervals_pos C) r0 t) ▸ htri 0 (by omega))
  obtain ⟨F0, -, -, -, hs_em, hs_t0, hq_some, hP0, hpb⟩ :=
    winInv2_prep_nonM1_std hg hcf ht hnm1 (t0_cur := true) (is_first := (t == 0)) ht0.symm rfl
      hcov hP hinv
  have hs0 : F0.sCur = none := hem_in.elim hs_em hs_t0
  obtain ⟨q1, F1, hq1, hinv1, hP1⟩ :=
    cleanRunInv_init_fromFrontier hg hcf ht hnm1 hnext hpb hP0 hs0 hD
      (hdeg 1 le_rfl (by omega)) (hdeg 2 (by omega) (by omega)) htri
  rw [hq_some] at hP1
  exact ⟨q1, F1, hq1, hinv1, hP1⟩

/-- **Clean strip of length `D = 2` by plain steps.** -/
theorem cleanStrip_D2_winInv2_step {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {Fs : Frontier M} {P : List DP13} {tL_in : Bool} {em_in em_out : Nat}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in (.std Fs))
    (hP : SoundPool13 Fs P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.std Fs))
    (hem_in : em_in ≠ 1 ∨ t = 0) (hem2 : em_out ≠ 2)
    (hD : intLen C (cycShift (numIntervals_pos C) r0 t) = 2)
    (hdeg : ∀ j, 1 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4)
    (htri : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j)) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F') ∧
      SoundJuncPool (.std F')
        (.std (poolPlainShape [true, true] [4] tL_in
          (poolPrepNonM1 tL_in true (t == 0) em_in P))) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') := by
  have hsh : PlainShape C (cycShift (numIntervals_pos C) r0 t) [true, true] [4] := by
    refine ⟨hD, ?_, ?_⟩
    · intro j hj
      have hj' : j = 0 ∨ j = 1 := by omega
      rcases hj' with rfl | rfl
      · exact ⟨fun _ => htri 0 hj, fun _ => rfl⟩
      · exact ⟨fun _ => htri 1 hj, fun _ => rfl⟩
    · intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      exact hdeg 1 le_rfl (by omega)
  exact plainShape_std_exec hg hcf ht hnm1 hem_in hem2 hcov hP hinv hsh (by simp)
    (juncThird_of_lastTri hg ht hnm1 (htri _ (by omega)))

/-- **Shift-Potential `S3_hi_4quad` Clean Strip Executor on `WinInv2`, EVERY Length `D ≥ 2`
(`s3_cleanStrip_winInv2_step`).** For a non-`M1` interval `t` with all interior boundary vertices
of degree `4` and all edges triangular, entered from a standard junction frontier with no pending
`s`-flank: `WinInv2 … em_in t (.std Fs) → WinInv2 … em_out (t + 1) (.std F')` (`em_out ≠ 2`) with
`SoundJuncPool (.std F') (.std P_out)` for ONE length-independent output pool `P_out`, given the
pure-kernel checks of a shift-potential table `T` (`stepOK`, `potOK`, `initOK`, `exitOK13`; used
for `D ≥ 3`) and the domination of the two-step plain pool by `P_out` (used for `D = 2`). The
successor block is only required for `D ≥ 3`. -/
theorem s3_cleanStrip_winInv2_step {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {Fs : Frontier M} {P : List DP13} {tL_in : Bool} {em_in em_out : Nat}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in (.std Fs))
    (hP : SoundPool13 Fs P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.std Fs))
    (hem_in : em_in ≠ 1 ∨ t = 0) (hem2 : em_out ≠ 2)
    (hD : 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hnext : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) →
      blockOf rule.la t + 1 < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length)
    (hdeg : ∀ j, 1 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4)
    (htri : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (T : ShiftPotTable) (hstep : T.stepOK = true) (hpot : T.potOK = true)
    (M_ge_2 st3 : Bool) {P_out : List DP13}
    (hinit : T.initOK (fun q1 => poolInitRunFromFrontier tL_in tL_in false q1
      (poolPrepNonM1 tL_in true (t == 0) em_in P)) = true)
    (hexit : T.exitOK13
      (extractRunToFrontier M_ge_2 false false false false st3 false 0) P_out = true)
    (hD2 : (poolPlainShape [true, true] [4] tL_in
        (poolPrepNonM1 tL_in true (t == 0) em_in P)).all
      (fun d => P_out.any fun w => DP13.leBool w d) = true) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F') ∧
      SoundJuncPool (.std F') (.std P_out) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') := by
  by_cases h3 : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t)
  · obtain ⟨q1, F1, hq1, hinv1, hP1⟩ :=
      cleanStrip_firstCol_std hg hcf ht hnm1 (hnext h3) hcov hP hinv hem_in h3 hdeg htri
    exact shiftPot_cleanStrip_exit_std hg hcf ht hnm1 T hstep hpot hinv1 hP1
      (T.init_spec hinit hq1) h3 hdeg htri M_ge_2 st3 hem2 hexit
  · obtain ⟨F', hJ, hPool, hW⟩ :=
      cleanStrip_D2_winInv2_step hg hcf ht hnm1 hcov hP hinv hem_in hem2 (by omega) hdeg htri
    refine ⟨F', hJ, ?_, hW⟩
    have hPool' : SoundPool13 F' (poolPlainShape [true, true] [4] tL_in
        (poolPrepNonM1 tL_in true (t == 0) em_in P)) := hPool
    obtain ⟨d, hd_mem, hd_snd⟩ := hPool'
    obtain ⟨w, hw_mem, hle⟩ := List.any_eq_true.mp (List.all_eq_true.mp hD2 d hd_mem)
    show SoundPool13 F' P_out
    exact ⟨w, hw_mem, SoundDP13.mono_leBool hle hd_snd⟩

/-- **Shift-Potential Clean Strip Executor into an `M1` Junction, EVERY Length `D ≥ 3`
(`s3_cleanStrip_winInv2_step_m1In`).** Same as `s3_cleanStrip_winInv2_step` when the next node is
an `M1` edge: `WinInv2 … em_in t (.std Fs) → WinInv2 … 2 (t + 1) (.m1In Fmi')`. -/
theorem s3_cleanStrip_winInv2_step_m1In {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht1 : t + 1 < rule.nodes.length)
    (hm1_next : (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true)
    (hnext : blockOf rule.la t + 1 < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length)
    {Fs : Frontier M} {P : List DP13} {tL_in : Bool} {em_in : Nat}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in (.std Fs))
    (hP : SoundPool13 Fs P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.std Fs))
    (hem_in : em_in ≠ 1 ∨ t = 0)
    (hD : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg : ∀ j, 1 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4)
    (htri : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (T : ShiftPotTable) (hstep : T.stepOK = true) (hpot : T.potOK = true)
    (M_ge_2 : Bool) {P_out : List DP13}
    (hinit : T.initOK (fun q1 => poolInitRunFromFrontier tL_in tL_in false q1
      (poolPrepNonM1 tL_in true (t == 0) em_in P)) = true)
    (hexit : T.exitOK13 (extractRunToM1In M_ge_2 false false false false true) P_out = true) :
    ∃ Fmi' : M1InFrontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In Fmi') ∧
      SoundJuncPool (.m1In Fmi') (.std P_out) ∧
      WinInv2 C nodeGeom r0 rule 2 (t + 1) (.m1In Fmi') := by
  obtain ⟨q1, F1, hq1, hinv1, hP1⟩ :=
    cleanStrip_firstCol_std hg hcf ht hnm1 hnext hcov hP hinv hem_in hD hdeg htri
  exact shiftPot_cleanStrip_exit_m1In hg ht hnm1 ht1 hm1_next T hstep hpot hinv1 hP1
    (T.init_spec hinit hq1) hD hdeg htri M_ge_2 hexit

/-- **Shift-Potential Clean Strip Executor Entered through an `M1` Edge, EVERY Length `D ≥ 3`
(`s3_cleanStrip_winInv2_step_fromM1`).** `WinInv2 … em_in t (.m1 Fm) →
WinInv2 … em_out (t + 1) (.std F')`. The two frontier hypotheses `hq0`, `hqL` are exactly the
residual inputs of `cleanRunInv_init_fromM1`. -/
theorem s3_cleanStrip_winInv2_step_fromM1 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hnext : blockOf rule.la t + 1 < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length)
    {Fm : M1OutFrontier M} {P : List DP14} {em_in em_out : Nat}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.m1 Fm))
    (hem2 : em_out ≠ 2)
    (hD : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg : ∀ j, 1 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4)
    (htri : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (hq0 : ivQ C (cycShift (numIntervals_pos C) r0 t) 0 ∉ Fm.proc ∧
      ∀ x ∈ Fm.proc, dist x (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) = 1 →
        x = Fm.pCur ∨ Fm.qLeft = some x)
    (hqL : ∀ q, Fm.qLeft = some q →
      q ≠ ivQ C (cycShift (numIntervals_pos C) r0 t) 0 ∧
      q ≠ ivP C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t) + 1) ∧
      q ∉ runFutureSet C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t)) 0 ∧
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 1) q ≠ 1)
    (T : ShiftPotTable) (hstep : T.stepOK = true) (hpot : T.potOK = true)
    (st1_is_2 : Bool) (qb_ext : ℕ) (M_ge_2 st3 : Bool) {P_out : List DP13}
    (hinit : T.initOK (fun q1 => poolInitRunFromM1 false false st1_is_2 q1 qb_ext P) = true)
    (hexit : T.exitOK13
      (extractRunToFrontier M_ge_2 false false false false st3 false 0) P_out = true) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F') ∧
      SoundJuncPool (.std F') (.std P_out) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') := by
  obtain ⟨q1, F1, hq1, hinv1, hP1⟩ :=
    cleanRunInv_init_fromM1 hg hcf ht hnm1 hnext hcov hP hinv hD
      (hdeg 1 le_rfl (by omega)) (hdeg 2 (by omega) (by omega)) htri hq0 hqL st1_is_2 qb_ext
  exact shiftPot_cleanStrip_exit_std hg hcf ht hnm1 T hstep hpot hinv1 hP1
    (T.init_spec hinit hq1) hD hdeg htri M_ge_2 st3 hem2 hexit

end Erdos1066.Lower19_72.OuterS3Exec
