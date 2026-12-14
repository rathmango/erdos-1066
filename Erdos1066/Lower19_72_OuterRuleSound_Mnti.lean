module

public import Erdos1066.Lower19_72_OuterRuleSound_M5i
public import Erdos1066.Lower19_72_OuterRuleSound_MntiRun
public import Erdos1066.Lower19_72_CertRule_Mnti
import all Erdos1066.Lower19_72_OuterClassify
import all Erdos1066.Lower19_72_OuterV10SubExec2

@[expose] public section

set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

/-!
# Step 5 (family 7): `Mnti` step soundness

* `mntiL_traj` / `mntiR_traj`: zero-defect frozen trajectories are paths of
  `CertRuleMnti.mnti_table`.
* `step_mnti`: per-edge step soundness for the interior non-triangular-edge corner family
  (`L4 = 0` or `1 ≤ L4`, `R4 = 0` or `1 ≤ R4`, standard or `M1` entry, all `em_out` exits).
-/

namespace Erdos1066.Lower19_72.OuterClassify
open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.GeomBook
open Erdos1066.Lower19_72.CertCheck
open Erdos1066.Lower19_72.OuterCertFast
open Erdos1066.Lower19_72.OuterCertRunner
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.OuterWindowBridge
open Erdos1066.Lower19_72.OuterWindowTrans
open Erdos1066.Lower19_72.OuterWindowExec
open Erdos1066.Lower19_72.OuterWindowSound
open Erdos1066.Lower19_72.OuterChordCert
open Erdos1066.Lower19_72.OuterChordWindow
open Erdos1066.Lower19_72.OuterNodeSpec
open Erdos1066.Lower19_72.OuterDecomp
open Erdos1066.Lower19_72.OuterInterval
open Erdos1066.Lower19_72.OuterTurnBridge
open Erdos1066.Lower19_72.OuterPentagonCredits
open Erdos1066.Lower19_72.OuterCrossJunc
open Erdos1066.Lower19_72.OuterClassifyBase
open Erdos1066.Lower19_72.OuterClassifyFine
open Erdos1066.Lower19_72.OuterV6Classes
open Erdos1066.Lower19_72.OuterGeomDischarge
open Erdos1066.Lower19_72.OuterCleanRun
open Erdos1066.Lower19_72.OuterMergedT
open Erdos1066.Lower19_72.OuterV10Geom
open Erdos1066.Lower19_72.OuterV10Exact
open Erdos1066.Lower19_72.OuterV10Traj
open Erdos1066.Lower19_72.OuterV10Exec
open Erdos1066.Lower19_72.OuterV10ExecRun
open Erdos1066.Lower19_72.OuterRunFix
open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPRun (DP10 State10 RunFrontier SoundDP10 RunColStep insOpt insOpt_subset notMem_insOpt colNextProc colNextCharged colFlanks)
open Erdos1066.Lower19_72.DPBridge
open Erdos1066.Lower19_72.DPCorner
open Erdos1066.Lower19_72.DPRuleCheck hiding poolCloseS13
open Erdos1066.Lower19_72.DPEval
open Erdos1066.Lower19_72.OuterM1Credits
open Erdos1066.Lower19_72.OuterLawA
open Erdos1066.Lower19_72.OuterMntiM1Geom
open Erdos1066.Lower19_72.OuterMntiPack
open Erdos1066.Lower19_72.OuterClose
open Erdos1066.Lower19_72.OuterStripGeo
open Erdos1066.Lower19_72.OuterColGeo
open Erdos1066.Lower19_72.OuterChord
open Erdos1066.Lower19_72.OuterCornerGeo
open Erdos1066.Lower19_72.OuterExactOffset
open Erdos1066.Lower19_72.OuterIntraSep
open Erdos1066.Lower19_72.OuterV10CornerCompose
open Erdos1066.Lower19_72.OuterV10Corners
open Erdos1066.Lower19_72.OuterV10ExecWin
open Erdos1066.Lower19_72.OuterV10SubExec
open Erdos1066.Lower19_72.OuterV10SubExec2
open Erdos1066.Lower19_72.OuterClassifyGeom hiding effectiveFirst effectiveLast effectiveLast_compatible effectiveLast_transition effectiveLast_branches
open Erdos1066.Lower19_72.CertRuleNat
open Erdos1066.Lower19_72.CertRuleFast
open Erdos1066.Lower19_72.CertRule
open Erdos1066.Lower19_72.OuterRuleSound
open Erdos1066.Lower19_72.CertRuleMnti
open Erdos1066.Lower19_72.OuterWinInv3
open Erdos1066.Lower19_72.OuterStripExec
open Erdos1066.Lower19_72.OuterStripRun
open Erdos1066.Lower19_72.OuterWindowChord
open Erdos1066.Lower19_72.DPM1
open Erdos1066.Lower19_72.CertRuleBase
open Erdos1066.Lower19_72.OuterWindowSteps
open Erdos1066.Lower19_72.OuterWindowRefute
open Erdos1066.Lower19_72.OuterRunBridge
open Erdos1066.Lower19_72.OuterCleanV10
open Erdos1066.Lower19_72.OuterMergedTExec
open Erdos1066.Lower19_72.OuterMidCorner hiding blockOf_lt_length blockOf_succ
open Erdos1066.Lower19_72.OuterS3Exec


section MntiHelpers

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X} {r : Fin (numIntervals C)}

/-- A zero-defect frozen trajectory is a path in the `L` part of `mnti_table`. -/
lemma mntiL_traj {iid n : ℕ} {S : ℕ → FrozenState} {B : ℕ → FrozenBranch} {c : ℕ → V10ColState}
    (hn : n ≤ 22) (h0 : mntiL_gidOf 1 (S 0) < mntiL_NG)
    (hz : ∀ k < n, FZ (S k)) (hc : ∀ k, k + 1 < n → c (k + 1) ≠ .st3)
    (htr : ∀ k, k + 1 < n → (B k, S (k + 1)) ∈ frozenTransitions 0 (S k) (k + 2) (c (k + 1))) :
    (∀ k < n, mntiL_gidOf (k + 1) (S k) < mntiL_NG) ∧
    (∀ k, k + 1 < n → (mntiL_gidOf (k + 1) (S k), mntiL_gidOf (k + 1 + 1) (S (k + 1)),
        (B k).params (S k) (c (k + 1))) ∈ (mnti_table iid).edges) := by
  have hlt : ∀ k < n, mntiL_gidOf (k + 1) (S k) < mntiL_NG := by
    intro k hk; induction k with
    | zero => exact h0
    | succ m ih =>
      exact (mntiL_step_mem (iid := iid) (ih (by omega)) (by omega) (hc m hk) (hz m (by omega))
        (htr m hk)).1
  exact ⟨hlt, fun k hk =>
    (mntiL_step_mem (hlt k (by omega)) (by omega) (hc k hk) (hz k (by omega)) (htr k hk)).2.2⟩

/-- A zero-defect frozen trajectory is a path in the `R` part of `mnti_table`. -/
lemma mntiR_traj {iid n l4 : ℕ} {is33 lf : Bool} {S : ℕ → FrozenState} {B : ℕ → FrozenBranch}
    {c : ℕ → V10ColState}
    (hl4 : l4 ≤ 22) (hn : n ≤ mnti_maxR is33 l4 lf) (h0 : mntiR_gidOf is33 lf l4 1 (S 0) < mnti_NG)
    (hz : ∀ k < n, FZ (S k)) (hc : ∀ k, k + 1 < n → c (k + 1) ≠ .st3)
    (htr : ∀ k, k + 1 < n → (B k, S (k + 1)) ∈ frozenTransitions 0 (S k) (k + 2) (c (k + 1))) :
    (∀ k < n, mntiR_gidOf is33 lf l4 (k + 1) (S k) < mnti_NG) ∧
    (∀ k, k + 1 < n → (mntiR_gidOf is33 lf l4 (k + 1) (S k),
        mntiR_gidOf is33 lf l4 (k + 1 + 1) (S (k + 1)),
        (B k).params (S k) (c (k + 1))) ∈ (mnti_table iid).edges) := by
  have hlt : ∀ k < n, mntiR_gidOf is33 lf l4 (k + 1) (S k) < mnti_NG := by
    intro k hk; induction k with
    | zero => exact h0
    | succ m ih =>
      exact (mntiR_step_mem (iid := iid) (ih (by omega)) hl4 (by omega) (hc m hk) (hz m (by omega))
        (htr m hk)).1
  exact ⟨hlt, fun k hk =>
    (mntiR_step_mem (hlt k (by omega)) hl4 (by omega) (hc k hk) (hz k (by omega)) (htr k hk)).2.2⟩

/-- Canon ids of `mnti` nodes whose expected left / right flank is `none`. -/
def mntiNoneLCids : List ℕ := [328, 329, 336, 337, 338, 339, 340, 341]
def mntiNoneRCids : List ℕ := [330, 331, 336, 342, 343, 344, 345, 346]

def metaChkMntiNone (m : V10NodeMeta) : Bool :=
  (!(mntiNoneLCids.contains m.canonId) || m.flL == .none) &&
    (!(mntiNoneRCids.contains m.canonId) || m.flR == .none)

theorem metaChkMntiNone_all : v10ExpectedRows.all metaChkMntiNone = true := by decide

lemma mntiCanon_lf_false {is33 rf : Bool} {L4 R4 cid : ℕ}
    (h : mntiCanon is33 false rf L4 R4 = some cid) : mntiNoneLCids.contains cid = true := by
  cases is33 <;> cases rf
  · simp [mntiCanon, mntiTable, v10Lookup] at h
  all_goals
    exact (v10Lookup_spec (P := fun c => mntiNoneLCids.contains c = true) (Q := fun _ _ => True) h
      (by decide)).1

lemma mntiCanon_rf_false {is33 lf : Bool} {L4 R4 cid : ℕ}
    (h : mntiCanon is33 lf false L4 R4 = some cid) : mntiNoneRCids.contains cid = true := by
  cases is33 <;> cases lf
  · simp [mntiCanon, mntiTable, v10Lookup] at h
  all_goals
    exact (v10Lookup_spec (P := fun c => mntiNoneRCids.contains c = true) (Q := fun _ _ => True) h
      (by decide)).1

lemma mntiCanon_isCid {is33 lf rf : Bool} {L4 R4 cid : ℕ}
    (h : mntiCanon is33 lf rf L4 R4 = some cid) : mnti_isCid cid = true := by
  cases is33 <;> cases lf <;> cases rf
  · simp [mntiCanon, mntiTable, v10Lookup] at h
  all_goals
    exact (v10Lookup_spec (P := fun c => mnti_isCid c = true) (Q := fun _ _ => True) h
      (by decide)).1

lemma mnti_noneL_not_mergeable {tR : FlankTagV9} {n : ℕ} (hn : n < 510)
    (hc : mntiNoneLCids.contains (v10DPCanon n) = true)
    (hmg : FlankTagV9.mergeable tR (V10ExpectedMeta n).flL.tag = true) : False := by
  have hcon : mntiNoneLCids.contains (V10ExpectedMeta n).canonId = true := hc
  have hrow := meta_all_of_rows metaChkMntiNone_all hn
  unfold metaChkMntiNone at hrow
  rw [hcon] at hrow
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hrow
  rw [hrow.1] at hmg
  cases tR <;> simp [V10FlankMeta.tag, FlankTagV9.mergeable] at hmg

lemma mnti_noneR_not_mergeable {tL : FlankTagV9} {n : ℕ} (hn : n < 510)
    (hc : mntiNoneRCids.contains (v10DPCanon n) = true)
    (hmg : FlankTagV9.mergeable (V10ExpectedMeta n).flR.tag tL = true) : False := by
  have hcon : mntiNoneRCids.contains (V10ExpectedMeta n).canonId = true := hc
  have hrow := meta_all_of_rows metaChkMntiNone_all hn
  unfold metaChkMntiNone at hrow
  rw [hcon] at hrow
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hrow
  rw [hrow.2] at hmg
  cases tL <;> simp [V10FlankMeta.tag, FlankTagV9.mergeable] at hmg

lemma flag_bound_not_both {p q : Prop} (dp : Decidable p) (dq : Decidable q) (h : ¬ (p ∧ q)) :
    ¬ (@decide p dp = true ∧ @decide q dq = true) := fun hh =>
  h ⟨@of_decide_eq_true _ dp hh.1, @of_decide_eq_true _ dq hh.2⟩

/-- Last right-sub-strip column of `mnti` sits inside the corresponding `v10Upper`. -/
lemma mnti_U_last_sub {L4 R4 : ℕ} (hR4 : 1 ≤ R4) {wB : Plane}
    (ctxR : SubStripCtx C r (L4 + 1) R4) (hRctx : MntiRightCtx C r L4 R4 wB ctxR) :
    ctxR.U ⟨R4 - 1, by omega⟩ ⊆ v10Upper C r (L4 + 1 + R4) := by
  have hUe := hRctx.2 ⟨R4 - 1, by omega⟩
  dsimp only at hUe
  rw [hUe]
  split_ifs with h1
  · rw [show L4 + 1 + R4 = L4 + 2 by omega]; exact Finset.erase_subset _ _
  · exact Finset.subset_of_eq (congrArg (v10Upper C r) (by omega))

/-- For `2 ≤ R4` the last right-sub-strip column of `mnti` is the full apex column. -/
lemma mnti_U_last_eq {L4 R4 : ℕ} (hR2 : 2 ≤ R4) {wB : Plane}
    (ctxR : SubStripCtx C r (L4 + 1) R4) (hRctx : MntiRightCtx C r L4 R4 wB ctxR) :
    ctxR.U ⟨R4 - 1, by omega⟩ = apexUpper C r (L4 + R4) := by
  have hUe := hRctx.2 ⟨R4 - 1, by omega⟩
  dsimp only at hUe
  rw [hUe, if_neg (by omega), show L4 + 1 + (R4 - 1) + 1 = L4 + R4 + 1 by omega, v10Upper_succ]

/-- Exit corner hypothesis of the `mnti` `M1In` executor from the `em = 2` junction fact. -/
lemma mnti_corner_qB {L4 R4 : ℕ} (hR4 : 1 ≤ R4) {wA wB : Plane}
    (hD : intLen C r = L4 + R4 + 3) (d : MntiCornerData C r L4 wA wB)
    (ctxR : SubStripCtx C r (L4 + 1) R4)
    (hsmallR : ctxR.subConc 0 (R4 + 1) < 600 * ddeg)
    (hRctx : MntiRightCtx C r L4 R4 wB ctxR)
    (sOpt : Option Plane)
    (hs2 : (cornerUpperL_gen C r (intLen C r - 3) \
      (match sOpt with | none => ∅ | some s => {s})).card ≤ 1)
    (hs1 : ∀ s, sOpt = some s →
      s ∈ apexUpper C r (intLen C r - 3) ∩ cornerUpperL_gen C r (intLen C r - 3)) :
    (cornerUpperL_gen C r (intLen C r - 3)).card ≤ 1 ∨
      ((cornerUpperL_gen C r (intLen C r - 3)).card ≤ 2 ∧
        ∀ sm, subRightSlot ctxR false false (R4 - 1) = some sm →
          dist (ivQ C r (L4 + 1 + R4 + 1)) sm = 1) := by
  classical
  cases sOpt with
  | none => left; simpa using hs2
  | some s =>
    right
    obtain ⟨hsU, hsC⟩ := Finset.mem_inter.mp (hs1 s rfl)
    refine ⟨?_, ?_⟩
    · have hsub : cornerUpperL_gen C r (intLen C r - 3) ⊆
          (cornerUpperL_gen C r (intLen C r - 3) \ {s}) ∪ {s} := by
        intro x hx; by_cases hxs : x = s
        · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hxs)
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, by simpa using hxs⟩)
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 : (cornerUpperL_gen C r (intLen C r - 3) \ {s}).card ≤ 1 := hs2
      rw [Finset.card_singleton] at h1; omega
    · intro sm hsm
      have hn3 : intLen C r - 3 = L4 + R4 := by omega
      rw [hn3] at hsU hsC
      have hsC' : s ∈ apexUpper C r (L4 + R4 + 1) := Finset.mem_of_mem_erase hsC
      have hd : dist (ivQ C r (L4 + R4 + 2)) s = 1 :=
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hsC').1).2
      have hne : s ≠ ivP C r (L4 + R4 + 2) := by
        intro he
        refine (Finset.mem_sdiff.mp hsU).2 ?_
        rw [he]
        simp [ivP]
      have hsU' : s ∈ ctxR.U ⟨R4 - 1, by omega⟩ := by
        have hUe := hRctx.2 ⟨R4 - 1, by omega⟩
        dsimp only at hUe
        rw [hUe]
        split_ifs with h1
        · rw [v10Upper_succ]
          refine Finset.mem_erase.mpr ⟨fun he => ?_, by
            rwa [show L4 + R4 = L4 + 1 by omega] at hsU⟩
          have hfar := mnti_data_hwB_qR ctxR.hT d (j := L4 + 3) le_rfl (by omega)
          rw [show L4 + R4 + 2 = L4 + 3 by omega, he, dist_comm] at hd
          linarith
        · rw [show L4 + 1 + (R4 - 1) + 1 = L4 + R4 + 1 by omega, v10Upper_succ]; exact hsU
      have hlt' : R4 - 1 < R4 := by omega
      have hτ : ctxR.τ ⟨R4 - 1 + 1, Nat.succ_lt_succ hlt'⟩ =
          intConc C r (L4 + 1 + (R4 - 1) + 1) := by
        have h := hRctx.1 ⟨R4 - 1 + 1, Nat.succ_lt_succ hlt'⟩
        dsimp only at h
        rw [if_neg (by omega)] at h
        exact h.trans (congrArg (intConc C r) (by omega))
      have hsm_eq := sub_last_rightSlot_shared ctxR hsmallR hlt' (by omega) hτ (by omega) hsU'
        (by rw [show L4 + 1 + (R4 - 1) + 2 = L4 + R4 + 2 by omega]; exact hd)
        (by rw [show L4 + 1 + (R4 - 1) + 2 = L4 + R4 + 2 by omega]; exact hne) hsm
      rw [hsm_eq, show L4 + 1 + R4 + 1 = L4 + R4 + 2 by omega]; exact hd

end MntiHelpers

section MntiStep

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
  {nodeGeom : ℕ → GeomBlockSpec} {I em : Fin (numIntervals C) → ℕ}
  {r0 : Fin (numIntervals C)} {rule : RuleSpec}
  {t eid pid_in pid_out em_in em_out : ℕ} {is_first : Bool}

/-- Common exit of the `mnti` right sub-strip run (all three `em_out` values). -/
theorem mnti_exit
    (X : StepCtx C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
    (hnm1 : (nodeGeom (rule.nodes[t]'X.ht)).isM1 = false)
    (hnmE : ¬ IsM1Edge C (cycShift (numIntervals_pos C) r0 t))
    {L4 R4 : ℕ} (hR4 : 1 ≤ R4)
    (hD : intLen C (cycShift (numIntervals_pos C) r0 t) = L4 + R4 + 3)
    {wA wB : Plane} (d : MntiCornerData C (cycShift (numIntervals_pos C) r0 t) L4 wA wB)
    (ctxR : SubStripCtx C (cycShift (numIntervals_pos C) r0 t) (L4 + 1) R4)
    (hsmallR : ctxR.subConc 0 (R4 + 1) < 600 * ddeg)
    (hRctx : MntiRightCtx C (cycShift (numIntervals_pos C) r0 t) L4 R4 wB ctxR)
    (hdegB : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (L4 + 1 + R4 + 1))).card = 4)
    (htriB : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (L4 + 1 + R4 + 1)))
    {anchor base : Finset Plane} {G : RunFrontier M} {P : List DP10}
    (hEsep : SubEntrySep C (cycShift (numIntervals_pos C) r0 t)
      (intLen C (cycShift (numIntervals_pos C) r0 t)) ctxR false false anchor)
    (hWx : SubRunWxSep C (cycShift (numIntervals_pos C) r0 t) ctxR
      (intLen C (cycShift (numIntervals_pos C) r0 t)) (cleanWx C nodeGeom r0 rule t))
    (H : SubRunReady C (cycShift (numIntervals_pos C) r0 t) ctxR false false anchor base (R4 - 1) G)
    (W : SubRunWinInv C (cycShift (numIntervals_pos C) r0 t) ctxR false false
      (intLen C (cycShift (numIntervals_pos C) r0 t)) (R4 - 1) (cleanWx C nodeGeom r0 rule t) ∅
      anchor G)
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) G.proc)
    (hPG : AnchoredPrepay.SoundPool10Pre anchor (subEntryPending ctxR false false) G base
      (subActivePending ctxR false false (R4 - 1)) P)
    (hcard : em_out = 1 → 2 ≤ R4 ∧ (ctxR.U ⟨R4 - 1, by omega⟩).card = 2)
    {A : List DP13} (hpo : poolGet pid_out = (.std A, true))
    {S : FrozenState} (hS : subEffRawState ctxR false (R4 - 1) = S)
    (hx0 : em_out = 0 → poolLeBool DP13.leBool A
      (poolExtractRunToFrontier (decide (2 ≤ R4)) S.prevPrev.hasR S.prev.hasR S.prev.hasL S.merged
        false false 0 P) = true)
    (hx1 : em_out = 1 → poolLeBool DP13.leBool A
      (poolExtractRunToFrontier (decide (2 ≤ R4)) S.prevPrev.hasR S.prev.hasR S.prev.hasL S.merged
        false true 0 P) = true)
    (hx2 : em_out = 2 → poolLeBool DP13.leBool A
      (poolExtractRunToM1In (decide (2 ≤ R4)) S.prevPrev.hasR S.prev.hasR S.prev.hasL S.merged
        false P) = true) :
    ∃ F' : JuncFrontier M,
      JuncCovV2 C (cycShift (numIntervals_pos C) r0 (t + 1)) (poolGet pid_out).2 F' ∧
      SoundJuncPoolV2 C (cycShift (numIntervals_pos C) r0 (t + 1)) F' (poolGet pid_out).1 ∧
      WinInv3V2 C nodeGeom r0 rule pid_out em_out (t + 1) F' := by
  subst hS
  have hpo1 : (poolGet pid_out).1 = .std A := by rw [hpo]
  have hpo2 : (poolGet pid_out).2 = true := by rw [hpo]
  have hE_eq : L4 + 1 + R4 + 2 = intLen C (cycShift (numIntervals_pos C) r0 t) := by omega
  have hle2 := X.em_out_le
  obtain rfl | rfl | rfl : em_out = 0 ∨ em_out = 1 ∨ em_out = 2 := by omega
  · obtain ⟨F', h1, h2, h3⟩ := subRunWin_extract_std_v2 X.hg X.hcf X.ht hnm1 ctxR hsmallR hR4 false
      hE_eq hdegB htriB hEsep hWx H W hown hPG false (em_out := 0) (pid_out := pid_out)
      (by decide) (fun _ => Or.inl rfl) (fun h => absurd h (by decide))
    exact ⟨.std F', by rw [hpo2]; exact h1,
      by rw [hpo1]; exact SoundPool13.of_poolLeBool (hx0 rfl) h2, h3⟩
  · obtain ⟨_, _, _, hTJ, hCl, hClN, ⟨w, hw⟩, _⟩ := X.em1_out rfl
    obtain ⟨hR2, hc2⟩ := hcard rfl
    have hn3 : intLen C (cycShift (numIntervals_pos C) r0 t) - 3 = L4 + R4 := by omega
    have hwU : w ∈ ctxR.U ⟨R4 - 1, by omega⟩ := by
      rw [mnti_U_last_eq hR2 ctxR hRctx, ← hn3]; exact (Finset.mem_inter.mp hw).1
    obtain ⟨F', h1, h2, h3⟩ := subRunWin_extract_std_v2 X.hg X.hcf X.ht hnm1 ctxR hsmallR hR4 false
      hE_eq hdegB htriB hEsep hWx H W hown hPG true (em_out := 1) (pid_out := pid_out)
      (by decide) (fun h => absurd rfl h)
      (fun _ _ _ sm _ => ⟨hc2, hCl, hTJ, hClN, w, hwU, (Finset.mem_inter.mp hw).2⟩)
    exact ⟨.std F', by rw [hpo2]; exact h1,
      by rw [hpo1]; exact SoundPool13.of_poolLeBool (hx1 rfl) h2, h3⟩
  · obtain ⟨ht1, hm1n, hdl, sOpt, hs1, hs2⟩ := X.em2_out rfl hnmE
    obtain ⟨Fmi, h1, h2, h3⟩ := subRunWin_extract_m1In_v2 X.hg X.hcf X.ht hnm1 ht1 hm1n hdl ctxR
      hsmallR hR4 false hE_eq (mnti_U_last_sub hR4 ctxR hRctx) hdegB htriB (pid_out := pid_out)
      hEsep hWx H W hown hPG (fun _ h => by cases h) false (fun h => by cases h)
      (fun _ => mnti_corner_qB hR4 hD d ctxR hsmallR hRctx sOpt hs2 hs1)
    have hmonoM1 : ∀ {wB : Plane} {Fx : M1InFrontier M} {Q : List DP13},
        SoundPoolM1InV2 wB Fx Q → poolLeBool DP13.leBool A Q = true →
        SoundPoolM1InV2 wB Fx A := fun ⟨d, hd, hs⟩ hle =>
      let ⟨w, hw, hdw⟩ := List.any_eq_true.mp (List.all_eq_true.mp hle d hd)
      ⟨w, hw, SoundM1InV2.mono_leBool hdw hs⟩
    exact ⟨.m1In Fmi, by rw [hpo2]; exact h1,
      by
        rw [hpo1]
        exact hmonoM1 (wB := m1ActualB C (cycShift (numIntervals_pos C) r0 (t + 1))) (Fx := Fmi)
          h2 (hx2 rfl), h3⟩

/-- **Family 7 (`Mnti`)**: per-edge step soundness of the interior non-triangular-edge corner
nodes. -/
theorem step_mnti
    (X : StepCtx C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
    {r : Fin (numIntervals C)} (hr : r = cycShift (numIntervals_pos C) r0 t)
    {is33 lf rf : Bool} {L4 R4 : ℕ} {wA wB : Plane}
    (hcan : mntiCanon is33 lf rf L4 R4 = some (v10DPCanon (rule.nodes[t]'X.ht)))
    (hfam : IntervalNodeFamily C r .mnti)
    (hD : intLen C r = L4 + R4 + 3) (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (d : MntiCornerData C r L4 wA wB) (h33 : is33 = true ↔ IsOnly33 C r L4 wA wB)
    (hsub : MntiH2Matches C r lf rf L4 R4 wA wB)
    (hlfS : lf = true → 2 ≤ L4 ∧ LFreeAt C r)
    (hrfS : rf = true → 2 ≤ R4 ∧ RFreeAt C r (intLen C r - 3)) :
    StepGoal C nodeGeom r0 rule t pid_in pid_out em_in em_out := by
  classical
  subst hr
  intro F hcov hP hinv
  have hd := ddeg_pos
  have hT_56 : intTEff C (cycShift (numIntervals_pos C) r0 t) ≤ 5 * Real.pi / 6 :=
    intTEff_le_five_pi_div_six hT
  have hdeg_clean : ∀ j, 1 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4 := by
    cases hfam with
    | mnti _ _ _ _ hdeg4 _ =>
      intro j hj1 hj2; have h4 := hdeg4 ⟨j - 1, by omega⟩
      simpa only [show j - 1 + 1 = j by omega] using h4
  have htri : ∀ j < intLen C (cycShift (numIntervals_pos C) r0 t), j ≠ L4 + 1 →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j) := by
    cases hfam with
    | mnti _ e _ _ _ hnt =>
      intro j hj hjne
      have he_eq : e.val = L4 + 1 := by
        by_contra hne
        exact absurd (hnt.2 ⟨L4 + 1, by omega⟩ (fun h => hne (congrArg Fin.val h).symm)) d.hnt
      have hne' : (⟨j, hj⟩ : Fin (intLen C (cycShift (numIntervals_pos C) r0 t))) ≠ e :=
        fun h => by have := congrArg Fin.val h; dsimp only at this; omega
      exact hnt.2 ⟨j, hj⟩ hne'
  have htriF : isTriEdge M.X C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) := by
    simpa only [← intVert_zero] using htri 0 (by omega) (by omega)
  have htriLast : isTriEdge M.X C (C.poly.prev (deg3Idx C
      (cycNext (numIntervals_pos C) (cycShift (numIntervals_pos C) r0 t)))) := by
    rw [intLastEdge_eq]
    exact htri (intLen C (cycShift (numIntervals_pos C) r0 t) - 1) (by omega) (by omega)
  have hcleanL : ∀ j < L4, CleanAt C (cycShift (numIntervals_pos C) r0 t) j := fun j hj =>
    ⟨hdeg_clean (j + 1) (by omega) (by omega), htri (j + 1) (by omega) (by omega),
      htri j (by omega) (by omega)⟩
  have hcleanR : ∀ j, 1 ≤ j → j ≤ R4 →
      CleanAt C (cycShift (numIntervals_pos C) r0 t) (L4 + 1 + j) := fun j hj1 hj2 =>
    ⟨hdeg_clean (L4 + 1 + j + 1) (by omega) (by omega),
     htri (L4 + 1 + j + 1) (by omega) (by omega), htri (L4 + 1 + j) (by omega) (by omega)⟩
  have hsum_le := mnti_subConc_sum_le hT_56 hD htriF htriLast d hcleanL hcleanR
  have hnm1 : (nodeGeom (rule.nodes[t]'X.ht)).isM1 = false := by
    by_contra h
    exact (X.hg.hm1_nt t X.ht (by simpa using h)).2.2 htriF
  have hcid := mntiCanon_isCid hcan
  have hcid0 : v10DPCanon (rule.nodes[t]'X.ht) ≠ 0 := by
    intro h0; rw [h0] at hcid; revert hcid; decide
  have hhasT := X.hasT_of hcid0 hnm1
  have hnmE : ¬ IsM1Edge C (cycShift (numIntervals_pos C) r0 t) := fun h => by
    have := h.1; omega
  have hnot_m1In := X.not_m1In hnm1 hinv
  obtain ⟨hiid, hpin, hem, hfirst, A, hpo, hall⟩ := mnti_edge_sound X.heid X.hspec hcid
  obtain ⟨hl4_hi, hr4_hi, hL0x, hLext, hStepA, hR0x, hR1x⟩ := hall is33 lf rf L4 R4 hcan
  have hlf_em1 : em_in = 1 → lf = true := by
    intro h1
    by_contra hne
    have hlf0 : lf = false := by simpa using hne
    subst hlf0
    exact mnti_noneL_not_mergeable X.node_lt (mntiCanon_lf_false hcan)
      (X.em1_in h1).2.2.2.2.2.2.2.2
  have hrf_em1 : em_out = 1 → rf = true := by
    intro h1
    by_contra hne
    have hrf0 : rf = false := by simpa using hne
    subst hrf0
    exact mnti_noneR_not_mergeable X.node_lt (mntiCanon_rf_false hcan)
      (X.em1_out h1).2.2.2.2.2.2.2
  -- `lowA` / `lowB` selection
  obtain ⟨lowA, lowB, hlowA, hlowB, h33m, hn33m⟩ : ∃ lowA lowB : Bool,
      (lowA = true →
        (mntiOutA C (cycShift (numIntervals_pos C) r0 t) L4 wA wB).card ≤ 2) ∧
      (lowB = true →
        (mntiOutB C (cycShift (numIntervals_pos C) r0 t) L4 wA wB).card ≤ 2) ∧
      (is33 = true → lowA = false ∧ lowB = false) ∧ (is33 = false → lowA ≠ lowB) := by
    by_cases h : is33 = true
    · exact ⟨false, false, (fun h => by cases h), (fun h => by cases h), fun _ => ⟨rfl, rfl⟩,
        fun h' => absurd (h.symm.trans h') (by decide)⟩
    · have hn : ¬ IsOnly33 C (cycShift (numIntervals_pos C) r0 t) L4 wA wB :=
        fun ho => h (h33.mpr ho)
      rcases OuterMntiM1Geom.not_isOnly33_iff.mp hn with hA | hB
      · exact ⟨true, false, fun _ => hA, (fun h => by cases h), fun h' => absurd h' h,
          fun _ => by decide⟩
      · exact ⟨false, true, (fun h => by cases h), fun _ => hB, fun h' => absurd h' h,
          fun _ => by decide⟩
  have c33L : is33 = true →
      ∀ (dL : Decidable (dist wA (ivQ C (cycShift (numIntervals_pos C) r0 t) L4) = 1))
        (dW : Decidable (dist wA wB = 1)), ¬ (@decide _ dL = true ∧ @decide _ dW = true) :=
    fun h dL dW => flag_bound_not_both dL dW (mnti_only33_not_both_flags d (h33.mp h)).1
  have c33R : is33 = true →
      ∀ (dR : Decidable (dist wB (ivQ C (cycShift (numIntervals_pos C) r0 t) (L4 + 2)) = 1))
        (dW : Decidable (dist wA wB = 1)), ¬ (@decide _ dR = true ∧ @decide _ dW = true) :=
    fun h dR dW => flag_bound_not_both dR dW (fun hh =>
      (mnti_only33_not_both_flags d (h33.mp h)).2 ⟨hh.1, by rw [dist_comm]; exact hh.2⟩)
  -- Left phase hypotheses
  have hLeft0_std : L4 = 0 → ∀ P13, (poolGet pid_in).1 = .std P13 →
      poolLeBool DP6.leBool (mnti_open6 (mnti_edgeIid.get eid) L4 lf false)
        (poolFrontierToOpen6L0 (poolGet pid_in).2
          (poolPrepNonM1 (poolGet pid_in).2 true (t == 0) em_in P13)) = true := by
    intro hL0 P13 hJp
    obtain ⟨hlf0, hs, _⟩ := hL0x hL0
    have h := hs P13 (poolGet pid_in).2 (by rw [← hJp])
    rw [X.hfirst] at h
    rw [hL0, hlf0]; exact h
  have hLeft0_m1 : L4 = 0 → ∀ P14, (poolGet pid_in).1 = JuncPool.m1 P14 →
      poolLeBool DP6.leBool (mnti_open6 (mnti_edgeIid.get eid) L4 lf false)
        (poolM1OutToOpen6L0 P14) = true := by
    intro hL0 P14 hJp
    obtain ⟨hlf0, _, hm⟩ := hL0x hL0
    rw [hL0, hlf0]; exact hm P14 (poolGet pid_in).2 (by rw [← hJp])
  have hinit_std : ∀ c1 : V10ColState, c1 ≠ .st1L → c1 ≠ .st3 →
      ∀ P13 : List DP13, (poolGet pid_in).1 = .std P13 →
      poolLeBool DP10.leBool ((mnti_table (mnti_edgeIid.get eid)).poolAt
          (mntiL_gidOf 1 (frozenInit c1)))
        (poolInitRunFromFrontier (poolGet pid_in).2 (poolGet pid_in).2 c1.hasL c1.qExt
          (poolPrepNonM1 (poolGet pid_in).2 true (t == 0) em_in P13)) = true := by
    intro c1 h1 h3 P13 hJp
    have hpin' : poolGet (mnti_inpPin.get (mnti_edgeIid.get eid)) =
        (.std P13, (poolGet pid_in).2) := by rw [hpin, ← hJp]
    have h := (mntiL_init_std hiid hpin' c1 h1 h3).2
    rw [hem, hfirst, X.hfirst] at h
    exact h
  have hinit_m1 : ∀ c1 : V10ColState, c1 ≠ .st1L → c1 ≠ .st3 →
      ∀ P14, (poolGet pid_in).1 = JuncPool.m1 P14 →
      poolLeBool DP10.leBool ((mnti_table (mnti_edgeIid.get eid)).poolAt
          (mntiL_gidOf 1 (frozenInit c1)))
        (poolInitRunFromM1 (em_in == 2) c1.hasL (decide (c1 = .st2)) c1.qExt
          (if c1 = .st2 then 1 else 2) P14) = true := by
    intro c1 h1 h3 P14 hJp
    have hpin' : poolGet (mnti_inpPin.get (mnti_edgeIid.get eid)) =
        (.m1 P14, (poolGet pid_in).2) := by rw [hpin, ← hJp]
    have h := (mntiL_init_m1 hiid hpin' c1 h1 h3).2
    rw [hem] at h
    exact h
  have hg0 : ∀ c1 : V10ColState, c1 ≠ .st1L → c1 ≠ .st3 →
      mntiL_gidOf 1 (frozenInit c1) < mntiL_NG := by
    intro c1 h1 h3
    rcases hJ : poolGet pid_in with ⟨Jp, tl⟩
    cases Jp with
    | std P13 => exact (mntiL_init_std hiid (hpin.symm ▸ hJ) c1 h1 h3).1
    | m1 P14 => exact (mntiL_init_m1 hiid (hpin.symm ▸ hJ) c1 h1 h3).1
  have hLeft1 : 1 ≤ L4 →
      ∃ (ctxL : SubStripCtx C (cycShift (numIntervals_pos C) r0 t) 0 L4) (T_L : FixPoolTable)
        (ctrlL : ℕ → ℕ),
        ctxL.subConc 0 (L4 + 1) < 600 * ddeg ∧
        MntiLeftCtx C (cycShift (numIntervals_pos C) r0 t) L4 wA ctxL ∧
        (em_in = 1 → t ≠ 0 → ctxL.subColState 0 = .st2 ∧ 2 ≤ L4) ∧
        (∀ P14, (poolGet pid_in).1 = JuncPool.m1 P14 → (em_in == 2) = true →
          em_in = 2 ∧ (CertRule.poolGet pid_in).1 = .m1 P14 ∧
          IsM1Edge C (cycShift (numIntervals_pos C) r0 (t - 1)) ∧
          OuterM1Credits.m1Delta C (cycShift (numIntervals_pos C) r0 (t - 1)) ≤ Real.pi / 3 ∧
          ∃ sOpt : Option Plane,
            (∀ s, sOpt = some s → ∀ h0 : 0 < L4, s ∈ ctxL.U ⟨0, h0⟩) ∧
            (cornerUpperR_gen C (cycShift (numIntervals_pos C) r0 (t - 1)) \
              (match sOpt with | none => ∅ | some s => {s})).card ≤ 1) ∧
        T_L.closedOK = true ∧
        (∀ P13, (poolGet pid_in).1 = .std P13 →
          poolLeBool DP10.leBool (T_L.poolAt (ctrlL 0))
            (poolInitRunFromFrontier (poolGet pid_in).2 (poolGet pid_in).2
              (ctxL.subColState 0).hasL (ctxL.subColState 0).qExt
              (poolPrepNonM1 (poolGet pid_in).2 true (t == 0) em_in P13)) = true) ∧
        (∀ P14, (poolGet pid_in).1 = JuncPool.m1 P14 →
          poolLeBool DP10.leBool (T_L.poolAt (ctrlL 0))
            (poolInitRunFromM1 (em_in == 2) (ctxL.subColState 0).hasL
              (decide (ctxL.subColState 0 = .st2)) (ctxL.subColState 0).qExt
              (if ctxL.subColState 0 = .st2 then 1 else 2) P14) = true) ∧
        (∀ k < L4 - 1,
          (ctrlL k, ctrlL (k + 1),
            (ctxL.subRawBranch k).params (ctxL.subRawState k) (ctxL.subColState (k + 1))) ∈
              T_L.edges) ∧
        poolLeBool DP6.leBool
          (mnti_open6 (mnti_edgeIid.get eid) L4 lf (ctxL.subColState (L4 - 1)).hasR)
          (poolExtractRunToOpen6 (decide (2 ≤ L4)) (ctxL.subRawState (L4 - 1)).prevPrev.hasR
            (ctxL.subColState (L4 - 1)).hasR (ctxL.subRawState (L4 - 1)).prev.hasL
            (ctxL.subRawState (L4 - 1)).merged (T_L.poolAt (ctrlL (L4 - 1)))) = true := by
    intro hL1
    obtain ⟨ctxL, hLctx, htL0, hlf_eq⟩ := hsub.2.1 hL1
    have hsmallL : ctxL.subConc 0 (L4 + 1) < 600 * ddeg := by
      have heqL : ctxL.subConc 0 (L4 + 1) =
          (SubStripCtx.ofMntiLeft hT_56 hL1 d hcleanL).subConc 0 (L4 + 1) := by
        unfold SubStripCtx.subConc; apply Finset.sum_congr rfl; intro j _
        simp only [hLctx.1 j]; rfl
      have hnnR : 0 ≤ if hR : 1 ≤ R4 then
          (SubStripCtx.ofMntiRight hT_56 hR hD d hcleanR).subConc 0 (R4 + 1) else 0 := by
        split_ifs with hR; exact subStrip_subConc_nonneg _; exact le_rfl
      simp only [hL1, ↓reduceDIte] at hsum_le; push_cast at hT; linarith
    have hlf_m : lf = (decide (2 ≤ L4) && !(ctxL.subRawState (L4 - 1)).leftBusy) := by
      rw [hlf_eq]; by_cases h2 : 2 ≤ L4
      · simp only [h2, decide_true, Bool.true_and]; unfold FrozenState.leftFree
        rw [decide_eq_true h2, Bool.true_and]
      · simp [h2]
    have hcL0_1L := sub_colState_zero_ne_st1L ctxL hL1
    have hcL0_3 := ctxL.sub_colState_ne_st3 hsmallL 0
    have e1 : L4 - 1 + 1 = L4 := by omega
    obtain ⟨hLlt, hLedges⟩ := mntiL_traj (iid := mnti_edgeIid.get eid) (n := L4)
      (S := ctxL.subRawState) (B := ctxL.subRawBranch) (c := ctxL.subColState) hl4_hi
      (hg0 (ctxL.subColState 0) hcL0_1L hcL0_3)
      (fun k hk => sub_raw_FZ ctxL hsmallL hk htL0)
      (fun k _ => ctxL.sub_colState_ne_st3 hsmallL (k + 1))
      (fun k hk => sub_raw_tr ctxL hsmallL hk htL0)
    have hsh_in : em_in = 1 → t ≠ 0 → ctxL.subColState 0 = .st2 ∧ 2 ≤ L4 := by
      intro h1 _
      obtain ⟨hL2, hLF⟩ := hlfS (hlf_em1 h1)
      have hU : ctxL.U ⟨0, by omega⟩ = apexUpper C (cycShift (numIntervals_pos C) r0 t) 0 := by
        have h := hLctx.2 ⟨0, by omega⟩
        dsimp only at h
        rw [h, if_pos (by omega), v10Upper_succ]
      have hle := ctxL.sub_col_card_le_two hsmallL ⟨0, by omega⟩
      refine ⟨(ctxL.sub_colState_st2_iff hsmallL (by omega)).mpr ?_, hL2⟩
      rw [hU] at hle ⊢
      have := hLF.2.2; omega
    have hsel_info : ∀ P14, (poolGet pid_in).1 = JuncPool.m1 P14 → (em_in == 2) = true →
        em_in = 2 ∧ (CertRule.poolGet pid_in).1 = .m1 P14 ∧
        IsM1Edge C (cycShift (numIntervals_pos C) r0 (t - 1)) ∧
        OuterM1Credits.m1Delta C (cycShift (numIntervals_pos C) r0 (t - 1)) ≤ Real.pi / 3 ∧
        ∃ sOpt : Option Plane,
          (∀ s, sOpt = some s → ∀ h0 : 0 < L4, s ∈ ctxL.U ⟨0, h0⟩) ∧
          (cornerUpperR_gen C (cycShift (numIntervals_pos C) r0 (t - 1)) \
            (match sOpt with | none => ∅ | some s => {s})).card ≤ 1 := by
      intro P14 hJp hsel
      have he2 : em_in = 2 := beq_iff_eq.mp hsel
      obtain ⟨hpos, hm, hdl, sOpt, hs1, hs2⟩ := X.em2_in he2 hnmE
      have hnext : cycNext (numIntervals_pos C) (cycShift (numIntervals_pos C) r0 (t - 1)) =
          cycShift (numIntervals_pos C) r0 t := by
        rw [← cycShift_succ_rs]; congr 1; omega
      refine ⟨he2, hJp, hm, hdl, sOpt, fun s hs _ => ?_, hs2⟩
      obtain ⟨hsu, hsc⟩ := Finset.mem_inter.mp (hs1 s hs)
      exact mnti_sel_mem_U0 hL1 d ctxL hLctx hnext hm hsu hsc
    have hsL_eq : (ctxL.subRawState (L4 - 1)).prev.hasR = (ctxL.subColState (L4 - 1)).hasR :=
      congrArg V10ColState.hasR (ctxL.subRawState_prev (L4 - 1))
    have hopen : poolLeBool DP6.leBool
        (mnti_open6 (mnti_edgeIid.get eid) L4 lf (ctxL.subColState (L4 - 1)).hasR)
        (poolExtractRunToOpen6 (decide (2 ≤ L4)) (ctxL.subRawState (L4 - 1)).prevPrev.hasR
          (ctxL.subColState (L4 - 1)).hasR (ctxL.subRawState (L4 - 1)).prev.hasL
          (ctxL.subRawState (L4 - 1)).merged
          ((mnti_table (mnti_edgeIid.get eid)).poolAt
            (mntiL_gidOf (L4 - 1 + 1) (ctxL.subRawState (L4 - 1))))) = true := by
      have hlt := hLlt (L4 - 1) (by omega)
      rw [e1] at hlt ⊢
      have h := hLext hL1 (ctxL.subRawState (L4 - 1)) (sub_raw_FZ ctxL hsmallL (by omega) htL0) hlt
        hlf_m
      rw [hsL_eq] at h
      exact h
    exact ⟨ctxL, mnti_table (mnti_edgeIid.get eid),
      fun k => mntiL_gidOf (k + 1) (ctxL.subRawState k), hsmallL, hLctx, hsh_in, hsel_info,
      mnti_closedOK _, hinit_std _ hcL0_1L hcL0_3, hinit_m1 _ hcL0_1L hcL0_3,
      fun k hk => hLedges k (by omega), hopen⟩
  obtain ⟨L0, hL0eq, Fopen, hL0_sM, hI, hownO, hPO, hOpen_tR⟩ :=
    mnti_open_v2 X.hg X.hcf X.ht hnm1 hhasT d hdeg_clean htri hcov hP hinv hnot_m1In (em_in == 2)
      (fun b => mnti_open6 (mnti_edgeIid.get eid) L4 lf b) hLeft0_std hLeft0_m1 hLeft1
  obtain ⟨hPmid_ne, hR0c, hR1c⟩ :=
    mnti_run_v2 X.hg X.hcf X.ht hnm1 hhasT hD d hL0eq hL0_sM hI hownO
      (fun b => mnti_open6 (mnti_edgeIid.get eid) L4 lf b) hPO (fun h => hOpen_tR h)
      lowA lowB hlowA hlowB
      (fun aw => mnti_midNt (mnti_edgeIid.get eid) is33 L4 lf lowA aw)
      (by
        intro rt aqL aw has_sL sa hz hsa hne
        exact hStepA lowA lowB aw aqL has_sL sa
          (fun h => ⟨(h33m h).1, (h33m h).2, c33L h _ _⟩) hn33m hz hsa hne)
  by_cases hR0 : R4 = 0
  · obtain ⟨hem0, hclose⟩ := hR0x hR0
    obtain ⟨G, hGcov, hGP, hGinv2⟩ := hR0c hR0
    subst hem0
    refine ⟨.std G, by rw [hpo]; exact hGcov, ?_,
      winInv3V2_of_winInv3_std_ne1 (by decide) (winInv3_of_winInv2_em_ne1 (by decide) hGinv2)⟩
    rw [hpo]
    exact SoundPool13.of_poolLeBool
      (hclose lowA lowB _ _ (fun h => ⟨(h33m h).1, (h33m h).2, c33R h _ _⟩) hn33m hPmid_ne) hGP
  · have hR1 : 1 ≤ R4 := by omega
    obtain ⟨hrmax, hBr, hRext⟩ := hR1x hR1
    obtain ⟨ctxR, hRctx, htR0, hrf_eq⟩ := hsub.2.2.2 hR1
    have hsmallR : ctxR.subConc 0 (R4 + 1) < 600 * ddeg := by
      have heqR : ctxR.subConc 0 (R4 + 1) =
          (SubStripCtx.ofMntiRight hT_56 hR1 hD d hcleanR).subConc 0 (R4 + 1) := by
        unfold SubStripCtx.subConc; apply Finset.sum_congr rfl; intro j _
        simp only [hRctx.1 j]; rfl
      have hnnL : 0 ≤ if hL : 1 ≤ L4 then
          (SubStripCtx.ofMntiLeft hT_56 hL d hcleanL).subConc 0 (L4 + 1) else 0 := by
        split_ifs with hL; exact subStrip_subConc_nonneg _; exact le_rfl
      simp only [hR1, ↓reduceDIte] at hsum_le; push_cast at hT; linarith
    have hcR0_3 := ctxR.sub_colState_ne_st3 hsmallR 0
    have hra : ∀ (dp : Decidable (∃ u, subLeftSlot ctxR false false 0 = some u ∧
        dist wB u = 1)), @decide _ dp = true → (ctxR.subColState 0).hasL = true := by
      intro dp h
      obtain ⟨u, hu, _⟩ := @of_decide_eq_true _ dp h
      have hi := sub_leftSlot_isSome ctxR false false (by omega : 0 < R4)
      rw [hu, subEffCol_false] at hi
      exact hi.symm
    have hrf_st2 : rf = (decide (2 ≤ R4) && decide ((ctxR.subRawState (R4 - 1)).prev = .st2)) := by
      rw [hrf_eq, ctxR.subRawState_prev (R4 - 1)]
      by_cases h2 : 2 ≤ R4
      · simp only [h2, decide_true, Bool.true_and]; unfold FrozenState.rightFree
        rw [decide_eq_true h2, Bool.true_and, ctxR.subRawState_prev (R4 - 1), htR0]; simp
      · simp [h2]
    have e2 : R4 - 1 + 1 = R4 := by omega
    have hgR0 := (hBr lowA lowB _ false false (ctxR.subColState 0) hcR0_3 (fun h => by cases h)
      (fun h => ⟨(h33m h).1, (h33m h).2, fun hh => by cases hh.1⟩) hn33m hPmid_ne).1
    obtain ⟨hRlt, hRedges⟩ := mntiR_traj (iid := mnti_edgeIid.get eid) (n := R4) (is33 := is33)
      (l4 := L4) (lf := lf)
      (S := ctxR.subRawState) (B := ctxR.subRawBranch) (c := ctxR.subColState)
      hl4_hi hrmax hgR0
      (fun k hk => sub_raw_FZ ctxR hsmallR hk htR0)
      (fun k _ => ctxR.sub_colState_ne_st3 hsmallR (k + 1))
      (fun k hk => sub_raw_tr ctxR hsmallR hk htR0)
    obtain ⟨anchor, nextBase, GR, hEsep, hWx, hRG, hWG, hown, hPG⟩ :=
      hR1c hR1 ctxR hsmallR hRctx (mnti_table (mnti_edgeIid.get eid)) (mnti_closedOK _)
        (fun k => mntiR_gidOf is33 lf L4 (k + 1) (ctxR.subRawState k))
        (by
          intro ra eHi extWb
          exact (hBr lowA lowB _ _ ra (ctxR.subColState 0) hcR0_3 (hra _)
            (fun h => ⟨(h33m h).1, (h33m h).2, c33R h _ _⟩) hn33m hPmid_ne).2)
        (fun k hk => hRedges k (by omega))
    have hRlt' := hRlt (R4 - 1) (by omega)
    rw [e2] at hRlt'
    obtain ⟨hx0, hx1, hx2⟩ := hRext (ctxR.subRawState (R4 - 1))
      (sub_raw_FZ ctxR hsmallR (by omega) htR0) hRlt' hrf_st2
    have hPG' : AnchoredPrepay.SoundPool10Pre anchor (subEntryPending ctxR false false) GR nextBase
        (subActivePending ctxR false false (R4 - 1))
        ((mnti_table (mnti_edgeIid.get eid)).poolAt
          (mntiR_gidOf is33 lf L4 R4 (ctxR.subRawState (R4 - 1)))) := by
      have h := hPG
      simp only [e2] at h
      exact h
    have hcard : em_out = 1 → 2 ≤ R4 ∧ (ctxR.U ⟨R4 - 1, by omega⟩).card = 2 := by
      intro h1
      have hrft := hrf_em1 h1
      have hR2 := (hrfS hrft).1
      have hst : (ctxR.subRawState (R4 - 1)).prev = .st2 := by
        rw [hrf_st2] at hrft
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hrft
        exact hrft.2
      rw [ctxR.subRawState_prev (R4 - 1)] at hst
      exact ⟨hR2, (ctxR.sub_colState_st2_iff hsmallR (by omega)).mp hst⟩
    exact mnti_exit X hnm1 hnmE hR1 hD d ctxR hsmallR hRctx
      (hdeg_clean (L4 + 1 + R4 + 1) (by omega) (by omega))
      (htri (L4 + 1 + R4 + 1) (by omega) (by omega)) hEsep hWx hRG hWG hown hPG' hcard hpo
      (subEffRawState_false ctxR (R4 - 1)) hx0 hx1 hx2

end MntiStep

end Erdos1066.Lower19_72.OuterClassify
