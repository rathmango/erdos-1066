module

public import Erdos1066.Lower19_72_OuterRuleSound_DirectClean
public import Erdos1066.Lower19_72_OuterRuleSound_M5iRun
public import Erdos1066.Lower19_72_CertRule_M5i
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
# Step 5 (family 6): `M5i` step soundness

* `m5iL_traj` / `m5iR_traj`: zero-defect frozen trajectories are paths of `CertRuleM5i.m5i_table`.
* `step_m5i`: per-edge step soundness for the interior degree-5 corner family (`deg(u5) ≤ 5`
  budget and `deg(u5) = 6` hexagon, standard or `M1` entry, all three `em_out` exits).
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
open Erdos1066.Lower19_72.CertRuleM5i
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

section M5iHelpers

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X} {r : Fin (numIntervals C)}

/-- Zero-defect invariant bundle of a frozen state. -/
abbrev FZ (s : FrozenState) : Prop :=
  s.rClosed = 0 ∧ s.rTele = 0 ∧ s.has60 = false ∧ s.age = 0 ∧ s.atR.val = 0

lemma frozenInit_FZ {c : V10ColState} (h3 : c ≠ .st3) : FZ (frozenInit c) := by
  cases c <;> first | exact absurd rfl h3 | exact ⟨rfl, rfl, rfl, rfl, rfl⟩

lemma sub_raw_FZ {off sz : ℕ} (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) {k : ℕ} (hk : k < sz)
    (htot : (ctx.subRawState (sz - 1)).total = 0) : FZ (ctx.subRawState k) := by
  have h0 : (ctx.subRawState k).total = 0 := by
    have := ctx.subRawState_total_mono hsmall (show k ≤ sz - 1 by omega) (by omega); omega
  have hinv := subRawState_cap0_inv ctx hsmall hk h0
  exact ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, by simp [hinv.2.2.2.2]⟩

lemma sub_raw_tr {off sz : ℕ} (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) {k : ℕ} (hk : k + 1 < sz)
    (htot : (ctx.subRawState (sz - 1)).total = 0) :
    (ctx.subRawBranch k, ctx.subRawState (k + 1)) ∈
      frozenTransitions 0 (ctx.subRawState k) (k + 2) (ctx.subColState (k + 1)) := by
  have hk0 : (ctx.subRawState k).total = 0 := by
    have := ctx.subRawState_total_mono hsmall (show k ≤ sz - 1 by omega) (by omega); omega
  have hk1 : (ctx.subRawState (k + 1)).total = 0 := by
    have := ctx.subRawState_total_mono hsmall (show k + 1 ≤ sz - 1 by omega) (by omega); omega
  have htr := subNormState_transition ctx hsmall (cap := 0) (n := k) hk (Nat.le_of_eq hk1)
  rwa [subNormState_cap0_eq ctx hk0, subNormState_cap0_eq ctx hk1] at htr

lemma sub_pinL_col0_ne_st3 {off sz : ℕ} (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) : subEffCol ctx true false 0 ≠ .st3 := by
  unfold subEffCol; dsimp only; have := ctx.sub_colState_ne_st3 hsmall 0
  split_ifs <;> first | decide | exact this

lemma sub_pinL_FZ {off sz : ℕ} (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg)
    (htot : (ctx.subRawState (sz - 1)).total = 0) :
    ∀ k < sz, FZ (subEffRawState ctx true k) := by
  intro k hk
  induction k with
  | zero => rw [sub_pinL_init_eq ctx hsmall]; exact frozenInit_FZ (sub_pinL_col0_ne_st3 ctx hsmall)
  | succ m ih =>
    exact CertRuleTails.frozenTransitions0_inv (ih (by omega))
      (sub_pinL_transition_cap0 ctx hsmall (k := m) hk htot)

/-- A zero-defect frozen trajectory is a path in the `L` part of `m5i_table`. -/
lemma m5iL_traj {iid n : ℕ} {S : ℕ → FrozenState} {B : ℕ → FrozenBranch} {c : ℕ → V10ColState}
    (hn : n ≤ 23) (h0 : m5iL_gidOf 1 (S 0) < m5iL_NG)
    (hz : ∀ k < n, FZ (S k)) (hc : ∀ k, k + 1 < n → c (k + 1) ≠ .st3)
    (htr : ∀ k, k + 1 < n → (B k, S (k + 1)) ∈ frozenTransitions 0 (S k) (k + 2) (c (k + 1))) :
    (∀ k < n, m5iL_gidOf (k + 1) (S k) < m5iL_NG) ∧
    (∀ k, k + 1 < n → (m5iL_gidOf (k + 1) (S k), m5iL_gidOf (k + 1 + 1) (S (k + 1)),
        (B k).params (S k) (c (k + 1))) ∈ (m5i_table iid).edges) := by
  have hlt : ∀ k < n, m5iL_gidOf (k + 1) (S k) < m5iL_NG := by
    intro k hk; induction k with
    | zero => exact h0
    | succ m ih =>
      exact (m5iL_step_mem (iid := iid) (ih (by omega)) (by omega) (hc m hk) (hz m (by omega))
        (htr m hk)).1
  exact ⟨hlt, fun k hk =>
    (m5iL_step_mem (hlt k (by omega)) (by omega) (hc k hk) (hz k (by omega)) (htr k hk)).2.2⟩

/-- A zero-defect frozen trajectory is a path in the `R` part of `m5i_table`. -/
lemma m5iR_traj {iid n l4 : ℕ} {lf : Bool} {S : ℕ → FrozenState} {B : ℕ → FrozenBranch}
    {c : ℕ → V10ColState}
    (hl4 : l4 ≤ 23) (hn : n ≤ m5i_maxR l4 lf) (h0 : m5iR_gidOf lf l4 1 (S 0) < m5i_NG)
    (hz : ∀ k < n, FZ (S k)) (hc : ∀ k, k + 1 < n → c (k + 1) ≠ .st3)
    (htr : ∀ k, k + 1 < n → (B k, S (k + 1)) ∈ frozenTransitions 0 (S k) (k + 2) (c (k + 1))) :
    (∀ k < n, m5iR_gidOf lf l4 (k + 1) (S k) < m5i_NG) ∧
    (∀ k, k + 1 < n → (m5iR_gidOf lf l4 (k + 1) (S k), m5iR_gidOf lf l4 (k + 1 + 1) (S (k + 1)),
        (B k).params (S k) (c (k + 1))) ∈ (m5i_table iid).edges) := by
  have hlt : ∀ k < n, m5iR_gidOf lf l4 (k + 1) (S k) < m5i_NG := by
    intro k hk; induction k with
    | zero => exact h0
    | succ m ih =>
      exact (m5iR_step_mem (iid := iid) (ih (by omega)) hl4 (by omega) (hc m hk) (hz m (by omega))
        (htr m hk)).1
  exact ⟨hlt, fun k hk =>
    (m5iR_step_mem (hlt k (by omega)) hl4 (by omega) (hc k hk) (hz k (by omega)) (htr k hk)).2.2⟩

/-- Canon ids of `m5i` nodes whose expected left / right flank is `none`. -/
def m5iNoneLCids : List ℕ := [311, 312]
def m5iNoneRCids : List ℕ := [313, 314]

def metaChkM5iNone (m : V10NodeMeta) : Bool :=
  (!(m5iNoneLCids.contains m.canonId) || m.flL == .none) &&
    (!(m5iNoneRCids.contains m.canonId) || m.flR == .none)

theorem metaChkM5iNone_all : v10ExpectedRows.all metaChkM5iNone = true := by decide

lemma m5iCanon_lf_false {rf : Bool} {L4 R4 cid : ℕ} (h : m5iCanon false rf L4 R4 = some cid) :
    m5iNoneLCids.contains cid = true := by
  cases rf
  · simp [m5iCanon, m5iTable, v10Lookup] at h
  · exact (v10Lookup_spec (P := fun c => m5iNoneLCids.contains c = true) (Q := fun _ _ => True) h
      (by decide)).1

lemma m5iCanon_rf_false {lf : Bool} {L4 R4 cid : ℕ} (h : m5iCanon lf false L4 R4 = some cid) :
    m5iNoneRCids.contains cid = true := by
  cases lf
  · simp [m5iCanon, m5iTable, v10Lookup] at h
  · exact (v10Lookup_spec (P := fun c => m5iNoneRCids.contains c = true) (Q := fun _ _ => True) h
      (by decide)).1

lemma m5iCanon_isCid {lf rf : Bool} {L4 R4 cid : ℕ} (h : m5iCanon lf rf L4 R4 = some cid) :
    m5i_isCid cid = true := by
  cases lf <;> cases rf
  · simp [m5iCanon, m5iTable, v10Lookup] at h
  all_goals
    exact (v10Lookup_spec (P := fun c => m5i_isCid c = true) (Q := fun _ _ => True) h
      (by decide)).1

lemma m5i_noneL_not_mergeable {tR : FlankTagV9} {n : ℕ} (hn : n < 510)
    (hc : m5iNoneLCids.contains (v10DPCanon n) = true)
    (hmg : FlankTagV9.mergeable tR (V10ExpectedMeta n).flL.tag = true) : False := by
  have hcon : m5iNoneLCids.contains (V10ExpectedMeta n).canonId = true := hc
  have hrow := meta_all_of_rows metaChkM5iNone_all hn
  unfold metaChkM5iNone at hrow
  rw [hcon] at hrow
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hrow
  rw [hrow.1] at hmg
  cases tR <;> simp [V10FlankMeta.tag, FlankTagV9.mergeable] at hmg

lemma m5i_noneR_not_mergeable {tL : FlankTagV9} {n : ℕ} (hn : n < 510)
    (hc : m5iNoneRCids.contains (v10DPCanon n) = true)
    (hmg : FlankTagV9.mergeable (V10ExpectedMeta n).flR.tag tL = true) : False := by
  have hcon : m5iNoneRCids.contains (V10ExpectedMeta n).canonId = true := hc
  have hrow := meta_all_of_rows metaChkM5iNone_all hn
  unfold metaChkM5iNone at hrow
  rw [hcon] at hrow
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hrow
  rw [hrow.2] at hmg
  cases tL <;> simp [V10FlankMeta.tag, FlankTagV9.mergeable] at hmg

/-- Un-pinning the left flank does not remove a right slot. -/
lemma subRightSlot_unpinL {off sz : ℕ} (ctx : SubStripCtx C r off sz) (pinL : Bool) (i : ℕ)
    {sm : Plane} (h : subRightSlot ctx pinL false i = some sm) :
    subRightSlot ctx false false i = some sm := by
  cases pinL with
  | false => exact h
  | true =>
    unfold subRightSlot at h ⊢
    by_cases h1 : i < sz
    · rw [dif_pos h1] at h ⊢
      by_cases h2 : (subEffCol ctx true false i).hasR = true
      · rw [if_pos h2] at h
        have h3 : (subEffCol ctx false false i).hasR = true := by
          rw [subEffCol_false]
          unfold subEffCol at h2
          dsimp only at h2
          split_ifs at h2 with ha hb
          · exact absurd h2 (by decide)
          · exact absurd hb.2.1 (by decide)
          · exact h2
        rw [if_pos h3]; exact h
      · rw [if_neg h2] at h; exact absurd h (by simp)
    · rw [dif_neg h1] at h; exact absurd h (by simp)

/-- Last right-sub-strip column of `m5i` sits inside the corresponding `v10Upper`. -/
lemma m5i_U_last_sub {L4 R4 : ℕ} (hR4 : 1 ≤ R4) {u5 : Plane}
    (ctxL : SubStripCtx C r 0 L4) (ctxR : SubStripCtx C r L4 R4)
    (hM5 : M5iSubCtx C r L4 R4 u5 ctxL ctxR) :
    ctxR.U ⟨R4 - 1, by omega⟩ ⊆ v10Upper C r (L4 + R4) := by
  have hUe := hM5.2.2.2.2 ⟨R4 - 1, by omega⟩
  dsimp only at hUe
  rw [hUe]
  split_ifs with h1
  · rw [show L4 + R4 = L4 + 1 by omega]; exact Finset.erase_subset _ _
  · exact Finset.subset_of_eq (congrArg (v10Upper C r) (by omega))

/-- Exit corner hypothesis of the `m5i` `M1In` executor from the `em = 2` junction fact. -/
lemma m5i_corner_qB {L4 R4 : ℕ} (hR4 : 1 ≤ R4) {u5 : Plane}
    (hD : intLen C r = L4 + R4 + 2) (d : M5CornerData C r L4 u5)
    (ctxL : SubStripCtx C r 0 L4) (ctxR : SubStripCtx C r L4 R4)
    (hsmallR : ctxR.subConc 0 (R4 + 1) < 600 * ddeg)
    (hM5 : M5iSubCtx C r L4 R4 u5 ctxL ctxR) (pinL : Bool)
    (sOpt : Option Plane)
    (hs2 : (cornerUpperL_gen C r (intLen C r - 3) \
      (match sOpt with | none => ∅ | some s => {s})).card ≤ 1)
    (hs1 : ∀ s, sOpt = some s →
      s ∈ apexUpper C r (intLen C r - 3) ∩ cornerUpperL_gen C r (intLen C r - 3)) :
    (cornerUpperL_gen C r (intLen C r - 3)).card ≤ 1 ∨
      ((cornerUpperL_gen C r (intLen C r - 3)).card ≤ 2 ∧
        ∀ sm, subRightSlot ctxR pinL false (R4 - 1) = some sm →
          dist (ivQ C r (L4 + R4 + 1)) sm = 1) := by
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
      have hsm' := subRightSlot_unpinL ctxR pinL (R4 - 1) hsm
      have hn3 : intLen C r - 3 = L4 + R4 - 1 := by omega
      rw [hn3] at hsU hsC
      have hsC' : s ∈ apexUpper C r (L4 + R4 - 1 + 1) := Finset.mem_of_mem_erase hsC
      have hd : dist (ivQ C r (L4 + R4 + 1)) s = 1 := by
        have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hsC').1).2
        rwa [show L4 + R4 - 1 + 1 + 1 = L4 + R4 + 1 by omega] at this
      have hne : s ≠ ivP C r (L4 + R4 + 1) := by
        intro he
        refine (Finset.mem_sdiff.mp hsU).2 ?_
        rw [show L4 + R4 - 1 + 2 = L4 + R4 + 1 by omega, he]
        simp [ivP]
      have hsU' : s ∈ ctxR.U ⟨R4 - 1, by omega⟩ := by
        have hUe := hM5.2.2.2.2 ⟨R4 - 1, by omega⟩
        dsimp only at hUe
        rw [hUe]
        split_ifs with h1
        · rw [v10Upper_succ]
          refine Finset.mem_erase.mpr ⟨fun he => ?_, by
            rwa [show L4 + R4 - 1 = L4 by omega] at hsU⟩
          have hfar := (m5_corner_far_right ctxL.hT d).2 (L4 + 2) le_rfl (by omega)
          rw [show L4 + R4 + 1 = L4 + 2 by omega, he, dist_comm] at hd
          linarith
        · rw [show L4 + (R4 - 1) + 1 = L4 + R4 - 1 + 1 by omega, v10Upper_succ]; exact hsU
      have hlt' : R4 - 1 < R4 := by omega
      have hτ : ctxR.τ ⟨R4 - 1 + 1, Nat.succ_lt_succ hlt'⟩ = intConc C r (L4 + (R4 - 1) + 1) := by
        have h := hM5.2.2.2.1 ⟨R4 - 1 + 1, Nat.succ_lt_succ hlt'⟩
        dsimp only at h
        rw [if_neg (by omega)] at h
        rw [h, Nat.add_assoc]
      have hsm_eq := sub_last_rightSlot_shared ctxR hsmallR hlt' (by omega) hτ (by omega) hsU'
        (by rw [show L4 + (R4 - 1) + 2 = L4 + R4 + 1 by omega]; exact hd)
        (by rw [show L4 + (R4 - 1) + 2 = L4 + R4 + 1 by omega]; exact hne) hsm'
      rw [hsm_eq]; exact hd

end M5iHelpers

section M5iStep

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
  {nodeGeom : ℕ → GeomBlockSpec} {I em : Fin (numIntervals C) → ℕ}
  {r0 : Fin (numIntervals C)} {rule : RuleSpec}
  {t eid pid_in pid_out em_in em_out : ℕ} {is_first : Bool}

/-- Common exit of the `m5i` right sub-strip run (all three `em_out` values). -/
theorem m5i_exit
    (X : StepCtx C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
    (hnm1 : (nodeGeom (rule.nodes[t]'X.ht)).isM1 = false)
    (hnmE : ¬ IsM1Edge C (cycShift (numIntervals_pos C) r0 t))
    {L4 R4 : ℕ} (hL4 : 1 ≤ L4) (hR4 : 1 ≤ R4)
    (hD : intLen C (cycShift (numIntervals_pos C) r0 t) = L4 + R4 + 2)
    {u5 : Plane} (d : M5CornerData C (cycShift (numIntervals_pos C) r0 t) L4 u5)
    (ctxL : SubStripCtx C (cycShift (numIntervals_pos C) r0 t) 0 L4)
    (ctxR : SubStripCtx C (cycShift (numIntervals_pos C) r0 t) L4 R4)
    (hsmallR : ctxR.subConc 0 (R4 + 1) < 600 * ddeg)
    (hM5 : M5iSubCtx C (cycShift (numIntervals_pos C) r0 t) L4 R4 u5 ctxL ctxR)
    (hdeg_clean : ∀ j, 1 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) → j ≠ L4 + 1 →
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4)
    (htri : ∀ j < intLen C (cycShift (numIntervals_pos C) r0 t),
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (pinL : Bool) {anchor base : Finset Plane} {G : RunFrontier M} {P : List DP10}
    (hEsep : SubEntrySep C (cycShift (numIntervals_pos C) r0 t)
      (intLen C (cycShift (numIntervals_pos C) r0 t)) ctxR pinL false anchor)
    (hWx : SubRunWxSep C (cycShift (numIntervals_pos C) r0 t) ctxR
      (intLen C (cycShift (numIntervals_pos C) r0 t)) (cleanWx C nodeGeom r0 rule t))
    (H : SubRunReady C (cycShift (numIntervals_pos C) r0 t) ctxR pinL false anchor base (R4 - 1) G)
    (W : SubRunWinInv C (cycShift (numIntervals_pos C) r0 t) ctxR pinL false
      (intLen C (cycShift (numIntervals_pos C) r0 t)) (R4 - 1) (cleanWx C nodeGeom r0 rule t) ∅
      anchor G)
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) G.proc)
    (hPG : AnchoredPrepay.SoundPool10Pre anchor (subEntryPending ctxR pinL false) G base
      (subActivePending ctxR pinL false (R4 - 1)) P)
    (hr0 : R4 = 1 → pinL = true → ∀ u0, subLeftSlot ctxR pinL false 0 = some u0 →
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (L4 + 2)) u0 ≠ 1)
    (hcard : em_out = 1 → (ctxR.U ⟨R4 - 1, by omega⟩).card = 2)
    {A : List DP13} (hpo : poolGet pid_out = (.std A, true))
    {S : FrozenState} (hS : subEffRawState ctxR pinL (R4 - 1) = S)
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
  have hdegB := hdeg_clean (L4 + R4 + 1) (by omega) (by omega) (by omega)
  have htriB := htri (L4 + R4 + 1) (by omega)
  have hle2 := X.em_out_le
  obtain rfl | rfl | rfl : em_out = 0 ∨ em_out = 1 ∨ em_out = 2 := by omega
  · obtain ⟨F', h1, h2, h3⟩ := subRunWin_extract_std_v2 X.hg X.hcf X.ht hnm1 ctxR hsmallR hR4 pinL
      hD.symm hdegB htriB hEsep hWx H W hown hPG false (em_out := 0) (pid_out := pid_out)
      (by decide) (fun _ => Or.inl rfl) (fun h => absurd h (by decide))
    exact ⟨.std F', by rw [hpo2]; exact h1,
      by rw [hpo1]; exact SoundPool13.of_poolLeBool (hx0 rfl) h2, h3⟩
  · obtain ⟨_, _, _, hTJ, hCl, hClN, ⟨w, hw⟩, _⟩ := X.em1_out rfl
    obtain ⟨F', h1, h2, h3⟩ := subRunWin_extract_std_v2 X.hg X.hcf X.ht hnm1 ctxR hsmallR hR4 pinL
      hD.symm hdegB htriB hEsep hWx H W hown hPG true (em_out := 1) (pid_out := pid_out)
      (by decide) (fun h => absurd rfl h)
      (fun _ _ _ sm _ => ⟨hcard rfl, hCl, hTJ, hClN, w,
        m5i_shared_exit_mem_U hR4 hD d ctxL ctxR hM5 hTJ hCl hClN (Finset.mem_inter.mp hw).1
          (Finset.mem_inter.mp hw).2, (Finset.mem_inter.mp hw).2⟩)
    exact ⟨.std F', by rw [hpo2]; exact h1,
      by rw [hpo1]; exact SoundPool13.of_poolLeBool (hx1 rfl) h2, h3⟩
  · obtain ⟨ht1, hm1n, hdl, sOpt, hs1, hs2⟩ := X.em2_out rfl hnmE
    obtain ⟨Fmi, h1, h2, h3⟩ := subRunWin_extract_m1In_v2 X.hg X.hcf X.ht hnm1 ht1 hm1n hdl ctxR
      hsmallR hR4 pinL hD.symm (m5i_U_last_sub hR4 ctxL ctxR hM5) hdegB htriB (pid_out := pid_out)
      hEsep hWx H W hown hPG hr0 false (fun h => by cases h)
      (fun _ => m5i_corner_qB hR4 hD d ctxL ctxR hsmallR hM5 pinL sOpt hs2 hs1)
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

/-- **Family 6 (`M5i`)**: per-edge step soundness of the interior degree-5 corner nodes. -/
theorem step_m5i
    (X : StepCtx C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
    {r : Fin (numIntervals C)} (hr : r = cycShift (numIntervals_pos C) r0 t)
    {lf rf : Bool} {L4 R4 : ℕ} {u5 : Plane}
    (hcan : m5iCanon lf rf L4 R4 = some (v10DPCanon (rule.nodes[t]'X.ht)))
    (hfam : IntervalNodeFamily C r .m5i) (hL4 : 1 ≤ L4) (hR4 : 1 ≤ R4)
    (hD : intLen C r = L4 + R4 + 2) (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (d : M5CornerData C r L4 u5)
    (hsub : M5iH2Matches C r lf rf L4 R4 u5)
    (hlfS : lf = true → (L4 = 1 ∧ Mid5LawAL C r u5) ∨ (2 ≤ L4 ∧ LFreeAt C r)) :
    StepGoal C nodeGeom r0 rule t pid_in pid_out em_in em_out := by
  subst hr
  intro F hcov hP hinv
  have hd := ddeg_pos
  obtain ⟨ctxL, ctxR, hM5, htL0, htR0, hlf_eq, hrf_eq⟩ := hsub
  have hnnL := subStrip_subConc_nonneg ctxL
  have hnnR := subStrip_subConc_nonneg ctxR
  have hsmallL : ctxL.subConc 0 (L4 + 1) < 600 * ddeg := by push_cast at hT; linarith [hM5.1]
  have hsmallR : ctxR.subConc 0 (R4 + 1) < 600 * ddeg := by push_cast at hT; linarith [hM5.1]
  have hdeg_clean : ∀ j, 1 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) → j ≠ L4 + 1 →
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4 := by
    cases hfam with
    | m5i _ c _ _ h5 _ =>
      intro j hj1 hj2 hjne
      have hc_eq : c.val = L4 := by
        by_contra hne
        have h4 := h5.2 ⟨L4, by omega⟩ (fun h => hne (congrArg Fin.val h).symm)
        change (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (L4 + 1))).card = 4 at h4
        have h5' := d.hdeg; omega
      have hne' : (⟨j - 1, by omega⟩ :
          Fin (intLen C (cycShift (numIntervals_pos C) r0 t) - 1)) ≠ c := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      have h4 := h5.2 ⟨j - 1, by omega⟩ hne'
      simpa only [show j - 1 + 1 = j by omega] using h4
  have htri : ∀ j < intLen C (cycShift (numIntervals_pos C) r0 t),
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j) := by
    cases hfam with
    | m5i _ _ _ _ _ htri' => intro j hj; exact htri' ⟨j, hj⟩
  have hlf_lb : (!(ctxL.subRawState (L4 - 1)).leftBusy) = lf := by
    rw [hlf_eq]
    by_cases h1 : L4 = 1
    · subst h1; simp [SubStripCtx.subRawState, frozenInit]
    · simp only [h1, ↓reduceIte]; unfold FrozenState.leftFree
      rw [decide_eq_true (show 2 ≤ L4 by omega), Bool.true_and]
  have hrf_st2 : rf = decide ((ctxR.subRawState (R4 - 1)).prev = .st2) := by
    rw [hrf_eq, ctxR.subRawState_prev (R4 - 1)]
    by_cases h1 : R4 = 1
    · subst h1; simp
    · simp only [h1, ↓reduceIte]; unfold FrozenState.rightFree
      rw [decide_eq_true (show 2 ≤ R4 by omega), Bool.true_and, ctxR.subRawState_prev (R4 - 1), htR0]
      simp
  have htri0 : isTriEdge M.X C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) := by
    have := htri 0 (by omega); rwa [intVert_zero] at this
  have hnm1 : (nodeGeom (rule.nodes[t]'X.ht)).isM1 = false := by
    by_contra h
    exact (X.hg.hm1_nt t X.ht (by simpa using h)).2.2 htri0
  have hcid := m5iCanon_isCid hcan
  have hcid0 : v10DPCanon (rule.nodes[t]'X.ht) ≠ 0 := by
    intro h0; rw [h0] at hcid; revert hcid; decide
  have hhasT := X.hasT_of hcid0 hnm1
  have hnmE : ¬ IsM1Edge C (cycShift (numIntervals_pos C) r0 t) := fun h => by
    have := h.1; omega
  have hnot_m1In := X.not_m1In hnm1 hinv
  obtain ⟨hiid, hpin, hem, hfirst, A, hpo, hall⟩ := m5i_edge_sound X.heid X.hspec hcid
  obtain ⟨hl4_lo, hl4_hi, hr4_lo, hr4_hi, hrmax, hLext, hBr, hRext⟩ := hall lf rf L4 R4 hcan
  have hlf_em1 : em_in = 1 → lf = true := by
    intro h1
    by_contra hne
    have hlf0 : lf = false := by simpa using hne
    subst hlf0
    exact m5i_noneL_not_mergeable X.node_lt (m5iCanon_lf_false hcan)
      (X.em1_in h1).2.2.2.2.2.2.2.2
  have hrf_em1 : em_out = 1 → rf = true := by
    intro h1
    by_contra hne
    have hrf0 : rf = false := by simpa using hne
    subst hrf0
    exact m5i_noneR_not_mergeable X.node_lt (m5iCanon_rf_false hcan)
      (X.em1_out h1).2.2.2.2.2.2.2
  have hsh_in : em_in = 1 → t ≠ 0 → ctxL.subColState 0 = .st2 := by
    intro h1 _
    have hlft := hlf_em1 h1
    rcases hlfS hlft with ⟨hL1, _⟩ | ⟨hL2, hLF⟩
    · rw [hlf_eq, if_pos hL1] at hlft
      exact of_decide_eq_true hlft
    · have hU : ctxL.U ⟨0, by omega⟩ = apexUpper C (cycShift (numIntervals_pos C) r0 t) 0 := by
        have h := hM5.2.2.1 ⟨0, by omega⟩
        dsimp only at h
        rw [h, if_pos (by omega), v10Upper_succ]
      have hle := ctxL.sub_col_card_le_two hsmallL ⟨0, by omega⟩
      refine (ctxL.sub_colState_st2_iff hsmallL (by omega)).mpr ?_
      rw [hU] at hle ⊢
      have := hLF.2.2; omega
  have hcard : em_out = 1 → (ctxR.U ⟨R4 - 1, by omega⟩).card = 2 := by
    intro h1
    have hrft := hrf_em1 h1
    rw [hrf_st2, ctxR.subRawState_prev (R4 - 1)] at hrft
    exact (ctxR.sub_colState_st2_iff hsmallR (by omega)).mp (of_decide_eq_true hrft)
  have hsel_info : ∀ P14, (poolGet pid_in).1 = JuncPool.m1 P14 → (em_in == 2) = true →
      em_in = 2 ∧ (CertRule.poolGet pid_in).1 = .m1 P14 ∧
      IsM1Edge C (cycShift (numIntervals_pos C) r0 (t - 1)) ∧
      OuterM1Credits.m1Delta C (cycShift (numIntervals_pos C) r0 (t - 1)) ≤ Real.pi / 3 ∧
      ∃ sOpt : Option Plane,
        (∀ s, sOpt = some s → s ∈ ctxL.U ⟨0, by omega⟩) ∧
        (cornerUpperR_gen C (cycShift (numIntervals_pos C) r0 (t - 1)) \
          (match sOpt with | none => ∅ | some s => {s})).card ≤ 1 := by
    intro P14 hJp hsel
    have he2 : em_in = 2 := beq_iff_eq.mp hsel
    obtain ⟨hpos, hm, hdl, sOpt, hs1, hs2⟩ := X.em2_in he2 hnmE
    have hnext : cycNext (numIntervals_pos C) (cycShift (numIntervals_pos C) r0 (t - 1)) =
        cycShift (numIntervals_pos C) r0 t := by
      rw [← cycShift_succ_rs]; congr 1; omega
    refine ⟨he2, hJp, hm, hdl, sOpt, fun s hs => ?_, hs2⟩
    obtain ⟨hsu, hsc⟩ := Finset.mem_inter.mp (hs1 s hs)
    exact m5i_sel_mem_U0 hL4 d ctxL ctxR hM5 (fun j hj => htri j (by omega)) hnext hm hsu hsc
  have hinit_std : ∀ c1 : V10ColState, c1 ≠ .st1L → c1 ≠ .st3 →
      ∀ P13 : List DP13, (poolGet pid_in).1 = .std P13 →
      poolLeBool DP10.leBool ((m5i_table (m5i_edgeIid.get eid)).poolAt
          (m5iL_gidOf 1 (frozenInit c1)))
        (poolInitRunFromFrontier (poolGet pid_in).2 (poolGet pid_in).2 c1.hasL c1.qExt
          (poolPrepNonM1 (poolGet pid_in).2 true (t == 0) em_in P13)) = true := by
    intro c1 h1 h3 P13 hJp
    have hpin' : poolGet (m5i_inpPin.get (m5i_edgeIid.get eid)) =
        (.std P13, (poolGet pid_in).2) := by rw [hpin, ← hJp]
    have h := (m5iL_init_std hiid hpin' c1 h1 h3).2
    rw [hem, hfirst, X.hfirst] at h
    exact h
  have hinit_m1 : ∀ c1 : V10ColState, c1 ≠ .st1L → c1 ≠ .st3 →
      ∀ P14, (poolGet pid_in).1 = JuncPool.m1 P14 →
      poolLeBool DP10.leBool ((m5i_table (m5i_edgeIid.get eid)).poolAt
          (m5iL_gidOf 1 (frozenInit c1)))
        (poolInitRunFromM1 (em_in == 2) c1.hasL (decide (c1 = .st2)) c1.qExt
          (if c1 = .st2 then 1 else 2) P14) = true := by
    intro c1 h1 h3 P14 hJp
    have hpin' : poolGet (m5i_inpPin.get (m5i_edgeIid.get eid)) =
        (.m1 P14, (poolGet pid_in).2) := by rw [hpin, ← hJp]
    have h := (m5iL_init_m1 hiid hpin' c1 h1 h3).2
    rw [hem] at h
    exact h
  have hg0 : ∀ c1 : V10ColState, c1 ≠ .st1L → c1 ≠ .st3 →
      m5iL_gidOf 1 (frozenInit c1) < m5iL_NG := by
    intro c1 h1 h3
    rcases hJ : poolGet pid_in with ⟨Jp, tl⟩
    cases Jp with
    | std P13 => exact (m5iL_init_std hiid (hpin.symm ▸ hJ) c1 h1 h3).1
    | m1 P14 => exact (m5iL_init_m1 hiid (hpin.symm ▸ hJ) c1 h1 h3).1
  have hcL0_1L := sub_colState_zero_ne_st1L ctxL hL4
  have hcL0_3 := ctxL.sub_colState_ne_st3 hsmallL 0
  have e1 : L4 - 1 + 1 = L4 := by omega
  have e2 : R4 - 1 + 1 = R4 := by omega
  -- Unpinned left trajectory
  obtain ⟨hLlt, hLedges⟩ := m5iL_traj (iid := m5i_edgeIid.get eid) (n := L4)
    (S := ctxL.subRawState) (B := ctxL.subRawBranch) (c := ctxL.subColState) hl4_hi
    (hg0 (ctxL.subColState 0) hcL0_1L hcL0_3)
    (fun k hk => sub_raw_FZ ctxL hsmallL hk htL0)
    (fun k _ => ctxL.sub_colState_ne_st3 hsmallL (k + 1))
    (fun k hk => sub_raw_tr ctxL hsmallL hk htL0)
  by_cases hdeg6 : (unitNbs M.X u5).card = 6
  · -- Hexagon case
    obtain ⟨hLq, hRq, hgL0, hgR0, hconc, sL, rR, wTop, hsL_U, hrR_U, hsL_u, hrR_u, hRslot, hLslot,
        hpinR_ang, hpinR_q0, hr0ne, hnbs6⟩ :=
      m5i_hex_pin_flanks hL4 hR4 hD d ctxL hsmallL ctxR hsmallR hM5 hdeg_clean htri hdeg6
    have hhasR_L : (subEffCol ctxL false true (L4 - 1)).hasR = true := by
      rw [← sub_rightSlot_isSome ctxL false true (by omega : L4 - 1 < L4), hRslot]; rfl
    have hhasL_R : (subEffCol ctxR true false 0).hasL = true := by
      rw [← sub_leftSlot_isSome ctxR true false (by omega : 0 < R4), hLslot]; rfl
    have hcR0_ne3 := sub_pinL_col0_ne_st3 ctxR hsmallR
    have hR_init0 := sub_pinL_init_eq ctxR hsmallR
    have hRtraj := fun hne : m5i_open6 (m5i_edgeIid.get eid) L4 lf true ≠ [] =>
      m5iR_traj (iid := m5i_edgeIid.get eid) (n := R4) (l4 := L4) (lf := lf)
        (S := subEffRawState ctxR true) (B := ctxR.subRawBranch) (c := ctxR.subColState)
        hl4_hi hrmax
        (by
          rw [hR_init0]
          exact (hBr true true true true true true (subEffCol ctxR true false 0) hcR0_ne3
            (fun _ => rfl) (fun _ => hhasL_R) (fun _ => ⟨rfl, hhasL_R, rfl, rfl, rfl, rfl⟩) hne).1)
        (sub_pinL_FZ ctxR hsmallR htR0)
        (fun k _ => ctxR.sub_colState_ne_st3 hsmallR (k + 1))
        (fun k hk => sub_pinL_transition_cap0 ctxR hsmallR (k := k) hk htR0)
    have hinitR : m5i_open6 (m5i_edgeIid.get eid) L4 lf true ≠ [] →
        poolLeBool DP10.leBool ((m5i_table (m5i_edgeIid.get eid)).poolAt
            (m5iR_gidOf lf L4 (0 + 1) (subEffRawState ctxR true 0)))
          (poolBridgeMid5ToRun true true true true true true 1
            (subEffCol ctxR true false 0).qExt (m5i_open6 (m5i_edgeIid.get eid) L4 lf true)) =
          true := by
      intro hne
      rw [hR_init0]
      have hb := (hBr true true true true true true (subEffCol ctxR true false 0) hcR0_ne3
        (fun _ => rfl) (fun _ => hhasL_R) (fun _ => ⟨rfl, hhasL_R, rfl, rfl, rfl, rfl⟩) hne).2
      simp only [hhasL_R, ↓reduceIte] at hb
      exact hb
    have hrf_eff : rf = decide ((subEffRawState ctxR true (R4 - 1)).prev = .st2) := by
      rw [hrf_st2]; apply decide_eq_decide.mpr
      cases hR : R4 - 1 with
      | zero =>
        cases hc : ctxR.subColState 0 <;>
          simp [subEffRawState, subEffCol, hc, ctxR.subRawState_prev 0]
      | succ m => cases m <;> rfl
    -- common finish of the hexagon case
    have hfinish : ∀ (ctrlL : ℕ → ℕ),
        (∀ P13 : List DP13, (poolGet pid_in).1 = .std P13 →
          poolLeBool DP10.leBool ((m5i_table (m5i_edgeIid.get eid)).poolAt (ctrlL 0))
            (poolInitRunFromFrontier (poolGet pid_in).2 (poolGet pid_in).2
              (subEffCol ctxL false true 0).hasL (subEffCol ctxL false true 0).qExt
              (poolPrepNonM1 (poolGet pid_in).2 true (t == 0) em_in P13)) = true) →
        (∀ P14, (poolGet pid_in).1 = JuncPool.m1 P14 →
          poolLeBool DP10.leBool ((m5i_table (m5i_edgeIid.get eid)).poolAt (ctrlL 0))
            (poolInitRunFromM1 (em_in == 2) (subEffCol ctxL false true 0).hasL
              (decide (subEffCol ctxL false true 0 = .st2)) (subEffCol ctxL false true 0).qExt
              (if subEffCol ctxL false true 0 = .st2 then 1 else 2) P14) = true) →
        (∀ k < L4 - 1, (ctrlL k, ctrlL (k + 1),
          (ctxL.subRawBranch k).params (ctxL.subRawState k) (subEffCol ctxL false true (k + 1))) ∈
            (m5i_table (m5i_edgeIid.get eid)).edges) →
        poolLeBool DP6.leBool (m5i_open6 (m5i_edgeIid.get eid) L4 lf true)
          (poolExtractRunToOpen6 (decide (2 ≤ L4)) (ctxL.subRawState (L4 - 1)).prevPrev.hasR
            (subEffCol ctxL false true (L4 - 1)).hasR (ctxL.subRawState (L4 - 1)).prev.hasL
            (ctxL.subRawState (L4 - 1)).merged
            ((m5i_table (m5i_edgeIid.get eid)).poolAt (ctrlL (L4 - 1)))) = true →
        ∃ F' : JuncFrontier M,
          JuncCovV2 C (cycShift (numIntervals_pos C) r0 (t + 1)) (poolGet pid_out).2 F' ∧
          SoundJuncPoolV2 C (cycShift (numIntervals_pos C) r0 (t + 1)) F' (poolGet pid_out).1 ∧
          WinInv3V2 C nodeGeom r0 rule pid_out em_out (t + 1) F' := by
      intro ctrlL hiS hiM hsL hop
      obtain ⟨anchor, nextBase, GR, hEsep, hWx, hRG, hWG, hown, hPG, hPne⟩ :=
        m5i_run_hex_v2 X.hg X.hcf X.ht hnm1 hhasT hL4 hR4 hD d ctxL hsmallL ctxR hsmallR hM5
          hdeg_clean htri hcov hP hinv hnot_m1In hsh_in (em_in == 2) hsel_info hdeg6
          (m5i_table (m5i_edgeIid.get eid)) (m5i_closedOK _) ctrlL
          (fun k => m5iR_gidOf lf L4 (k + 1) (subEffRawState ctxR true k))
          (m5i_open6 (m5i_edgeIid.get eid) L4 lf true) hiS hiM hsL hop hinitR
          (fun hne k hk => (hRtraj hne).2 k (by omega))
      have hRlt := (hRtraj hPne).1 (R4 - 1) (by omega)
      rw [e2] at hRlt
      obtain ⟨hx0, hx1, hx2⟩ := hRext (subEffRawState ctxR true (R4 - 1))
        (sub_pinL_FZ ctxR hsmallR htR0 (R4 - 1) (by omega)) hRlt hrf_eff
      have hPG' : AnchoredPrepay.SoundPool10Pre anchor (subEntryPending ctxR true false) GR nextBase
          (subActivePending ctxR true false (R4 - 1))
          ((m5i_table (m5i_edgeIid.get eid)).poolAt
            (m5iR_gidOf lf L4 R4 (subEffRawState ctxR true (R4 - 1)))) := by
        have h := hPG
        simp only [e2] at h
        exact h
      exact m5i_exit X hnm1 hnmE hL4 hR4 hD d ctxL ctxR hsmallR hM5 hdeg_clean htri true hEsep hWx
        hRG hWG hown hPG'
        (fun _ _ u0 hu0 => by
          have := hLslot.symm.trans hu0; cases this; exact hr0ne)
        hcard hpo rfl hx0 hx1 hx2
    by_cases hL1 : L4 = 1
    · have h2 : L4 - 1 = 0 := by omega
      have hcL0_ne1L : subEffCol ctxL false true 0 ≠ .st1L := by
        cases hc : ctxL.subColState 0 <;>
          first | exact absurd hc hcL0_1L | simp [subEffCol, hc, hL1]
      have hcL0_ne3 : subEffCol ctxL false true 0 ≠ .st3 := by
        cases hc : ctxL.subColState 0 <;>
          first | exact absurd hc hcL0_3 | simp [subEffCol, hc, hL1]
      have hlb_eq : (!(frozenInit (subEffCol ctxL false true 0)).leftBusy) = lf := by
        rw [hlf_eq]; simp only [hL1, ↓reduceIte]
        cases hc : ctxL.subColState 0 <;> simp [frozenInit, subEffCol, hc, hL1]
      have hgid1 : ∀ s, m5iL_gidOf L4 s = m5iL_gidOf 1 s := fun s => by rw [hL1]
      have hhasR_0 : (subEffCol ctxL false true 0).hasR = true := by rwa [h2] at hhasR_L
      refine hfinish (fun _ => m5iL_gidOf 1 (frozenInit (subEffCol ctxL false true 0)))
        (hinit_std _ hcL0_ne1L hcL0_ne3) (hinit_m1 _ hcL0_ne1L hcL0_ne3)
        (fun k hk => by omega) ?_
      have h := hLext (frozenInit (subEffCol ctxL false true 0)) (frozenInit_FZ hcL0_ne3)
        (by rw [hgid1]; exact hg0 _ hcL0_ne1L hcL0_ne3) hlb_eq.symm
      have h1 : (subEffCol ctxL false true 0).hasL = (ctxL.subRawState 0).prev.hasL := by
        rw [ctxL.subRawState_prev 0]
        cases hc : ctxL.subColState 0 <;> simp [subEffCol, hc, hL1, V10ColState.hasL]
      have hprev_eq : (frozenInit (subEffCol ctxL false true 0)).prev =
          subEffCol ctxL false true 0 := rfl
      have hpp_eq : (frozenInit (subEffCol ctxL false true 0)).prevPrev.hasR =
          (ctxL.subRawState 0).prevPrev.hasR := rfl
      have hmrg_eq : (frozenInit (subEffCol ctxL false true 0)).merged =
          (ctxL.subRawState 0).merged := rfl
      rw [hgid1, hprev_eq, hhasR_0, h1, hpp_eq, hmrg_eq] at h
      rw [h2, hhasR_0]
      exact h
    · have hL2 : 2 ≤ L4 := by omega
      have hpin := sub_pinR_last_transition ctxL hsmallL hL2 htL0
      set cLast := subEffCol ctxL false true (L4 - 1) with hcLast_def
      set sLast := frozenNormalize 0 (frozenAdvance (ctxL.subRawState (L4 - 2)) L4 cLast
        (ctxL.subRawBranch (L4 - 2))) with hsLast_def
      have hcLast_ne3 : cLast ≠ .st3 := by
        dsimp only [cLast]
        cases hc : ctxL.subColState (L4 - 1) <;>
          first
          | exact absurd hc (ctxL.sub_colState_ne_st3 hsmallL (L4 - 1))
          | simp [subEffCol, hc, show L4 - 1 + 1 = L4 by omega]
      have hlast_st := m5iL_step_mem (iid := m5i_edgeIid.get eid) (s' := sLast)
        (b := ctxL.subRawBranch (L4 - 2)) (hLlt (L4 - 2) (by omega)) (by omega) hcLast_ne3
        (sub_raw_FZ ctxL hsmallL (by omega) htL0)
        (by simpa only [show L4 - 2 + 1 + 1 = L4 by omega] using hpin.1)
      rw [show L4 - 2 + 1 + 1 = L4 by omega] at hlast_st
      have hhasL_eq : sLast.prev.hasL = (ctxL.subRawState (L4 - 1)).prev.hasL := by
        rw [hpin.2.2.1, ctxL.subRawState_prev (L4 - 1)]
        dsimp only [cLast]; cases hc : ctxL.subColState (L4 - 1) <;>
          simp [subEffCol, hc, show L4 - 1 + 1 = L4 by omega, V10ColState.hasL]
      have hcL0_eq : subEffCol ctxL false true 0 = ctxL.subColState 0 := by
        unfold subEffCol; simp [show 0 + 1 ≠ L4 by omega]
      have hc0 : (if (0 : ℕ) < L4 - 1 then m5iL_gidOf (0 + 1) (ctxL.subRawState 0)
          else m5iL_gidOf L4 sLast) = m5iL_gidOf 1 (frozenInit (ctxL.subColState 0)) := by
        rw [if_pos (by omega)]; rfl
      have hcE : (if L4 - 1 < L4 - 1 then m5iL_gidOf (L4 - 1 + 1) (ctxL.subRawState (L4 - 1))
          else m5iL_gidOf L4 sLast) = m5iL_gidOf L4 sLast := by
        rw [if_neg (by omega)]
      refine hfinish (fun k => if k < L4 - 1 then m5iL_gidOf (k + 1) (ctxL.subRawState k)
          else m5iL_gidOf L4 sLast)
        (fun P13 hJp => by
          show poolLeBool DP10.leBool ((m5i_table (m5i_edgeIid.get eid)).poolAt
            (if (0 : ℕ) < L4 - 1 then m5iL_gidOf (0 + 1) (ctxL.subRawState 0)
              else m5iL_gidOf L4 sLast)) _ = true
          rw [hc0, hcL0_eq]; exact hinit_std _ hcL0_1L hcL0_3 P13 hJp)
        (fun P14 hJp => by
          show poolLeBool DP10.leBool ((m5i_table (m5i_edgeIid.get eid)).poolAt
            (if (0 : ℕ) < L4 - 1 then m5iL_gidOf (0 + 1) (ctxL.subRawState 0)
              else m5iL_gidOf L4 sLast)) _ = true
          rw [hc0, hcL0_eq]; exact hinit_m1 _ hcL0_1L hcL0_3 P14 hJp)
        (fun k hk => ?_) ?_
      · show ((if k < L4 - 1 then m5iL_gidOf (k + 1) (ctxL.subRawState k) else m5iL_gidOf L4 sLast),
          (if k + 1 < L4 - 1 then m5iL_gidOf (k + 1 + 1) (ctxL.subRawState (k + 1))
            else m5iL_gidOf L4 sLast),
          (ctxL.subRawBranch k).params (ctxL.subRawState k) (subEffCol ctxL false true (k + 1))) ∈
            (m5i_table (m5i_edgeIid.get eid)).edges
        rw [if_pos hk]
        by_cases hk2 : k + 1 < L4 - 1
        · have hc_eq : subEffCol ctxL false true (k + 1) = ctxL.subColState (k + 1) := by
            unfold subEffCol; simp [show k + 1 + 1 ≠ L4 by omega]
          rw [if_pos hk2, hc_eq]
          exact hLedges k (by omega)
        · have hk_eq : k = L4 - 2 := by omega
          subst hk_eq
          rw [if_neg hk2, show L4 - 2 + 1 = L4 - 1 by omega]
          rw [show L4 - 2 + 1 = L4 - 1 by omega] at hlast_st
          exact hlast_st.2.2
      · show poolLeBool DP6.leBool (m5i_open6 (m5i_edgeIid.get eid) L4 lf true)
          (poolExtractRunToOpen6 (decide (2 ≤ L4)) (ctxL.subRawState (L4 - 1)).prevPrev.hasR
            cLast.hasR (ctxL.subRawState (L4 - 1)).prev.hasL (ctxL.subRawState (L4 - 1)).merged
            ((m5i_table (m5i_edgeIid.get eid)).poolAt
              (if L4 - 1 < L4 - 1 then m5iL_gidOf (L4 - 1 + 1) (ctxL.subRawState (L4 - 1))
                else m5iL_gidOf L4 sLast))) = true
        rw [hcE]
        have h := hLext sLast hlast_st.2.1 hlast_st.1
          (by rw [hpin.2.2.2.2.1]; exact hlf_lb.symm)
        rw [hhasL_eq, hpin.2.2.1, hhasR_L, hpin.2.1, hpin.2.2.2.1] at h
        rw [hhasR_L]
        exact h
  · -- Budget case
    have hdeg5 : (unitNbs M.X u5).card ≤ 5 := by
      have := M.deg_le_six (m5_u5_mem_X d); omega
    have hsA : ∀ (dp : Decidable (∃ s, subRightSlot ctxL false false (L4 - 1) = some s ∧
        dist u5 s = 1)), @decide _ dp = true → (ctxL.subColState (L4 - 1)).hasR = true := by
      intro dp h
      obtain ⟨s, hs, _⟩ := @of_decide_eq_true _ dp h
      have hi := sub_rightSlot_isSome ctxL false false (by omega : L4 - 1 < L4)
      rw [hs, subEffCol_false] at hi
      exact hi.symm
    have hrA : ∀ (dp : Decidable (∃ u, subLeftSlot ctxR false false 0 = some u ∧
        dist u5 u = 1)), @decide _ dp = true → (ctxR.subColState 0).hasL = true := by
      intro dp h
      obtain ⟨u, hu, _⟩ := @of_decide_eq_true _ dp h
      have hi := sub_leftSlot_isSome ctxR false false (by omega : 0 < R4)
      rw [hu, subEffCol_false] at hi
      exact hi.symm
    have hcR0_3 := ctxR.sub_colState_ne_st3 hsmallR 0
    have hRtraj := fun hne : m5i_open6 (m5i_edgeIid.get eid) L4 lf
        (ctxL.subColState (L4 - 1)).hasR ≠ [] =>
      m5iR_traj (iid := m5i_edgeIid.get eid) (n := R4) (l4 := L4) (lf := lf)
        (S := ctxR.subRawState) (B := ctxR.subRawBranch) (c := ctxR.subColState)
        hl4_hi hrmax
        (hBr (ctxL.subColState (L4 - 1)).hasR false false false false false (ctxR.subColState 0)
          hcR0_3 (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) hne).1
        (fun k hk => sub_raw_FZ ctxR hsmallR hk htR0)
        (fun k _ => ctxR.sub_colState_ne_st3 hsmallR (k + 1))
        (fun k hk => sub_raw_tr ctxR hsmallR hk htR0)
    have hsL_eq : (ctxL.subRawState (L4 - 1)).prev.hasR = (ctxL.subColState (L4 - 1)).hasR :=
      congrArg V10ColState.hasR (ctxL.subRawState_prev (L4 - 1))
    have hopen : poolLeBool DP6.leBool
        (m5i_open6 (m5i_edgeIid.get eid) L4 lf (ctxL.subColState (L4 - 1)).hasR)
        (poolExtractRunToOpen6 (decide (2 ≤ L4)) (ctxL.subRawState (L4 - 1)).prevPrev.hasR
          (ctxL.subColState (L4 - 1)).hasR (ctxL.subRawState (L4 - 1)).prev.hasL
          (ctxL.subRawState (L4 - 1)).merged
          ((m5i_table (m5i_edgeIid.get eid)).poolAt
            (m5iL_gidOf (L4 - 1 + 1) (ctxL.subRawState (L4 - 1))))) = true := by
      have hlt := hLlt (L4 - 1) (by omega)
      rw [e1] at hlt ⊢
      have h := hLext (ctxL.subRawState (L4 - 1)) (sub_raw_FZ ctxL hsmallL (by omega) htL0) hlt
        hlf_lb.symm
      rw [hsL_eq] at h
      exact h
    obtain ⟨anchor, nextBase, GR, hEsep, hWx, hRG, hWG, hown, hPG, hPne⟩ :=
      m5i_run_budget_v2 X.hg X.hcf X.ht hnm1 hhasT hL4 hR4 hD d ctxL hsmallL ctxR hsmallR hM5
        hdeg_clean htri hcov hP hinv hnot_m1In hsh_in (em_in == 2) hsel_info hdeg5
        (m5i_table (m5i_edgeIid.get eid)) (m5i_closedOK _)
        (fun k => m5iL_gidOf (k + 1) (ctxL.subRawState k))
        (fun k => m5iR_gidOf lf L4 (k + 1) (ctxR.subRawState k))
        (m5i_open6 (m5i_edgeIid.get eid) L4 lf (ctxL.subColState (L4 - 1)).hasR)
        (hinit_std _ hcL0_1L hcL0_3) (hinit_m1 _ hcL0_1L hcL0_3)
        (fun k hk => hLedges k (by omega)) hopen
        (by
          intro rt adjL adjR sAdj rAdj extU5 hne
          have hb := (hBr (ctxL.subColState (L4 - 1)).hasR adjL adjR sAdj rAdj false
            (ctxR.subColState 0) hcR0_3 (hsA _) (hrA _) (fun h => by cases h) hne).2
          simp only [Bool.false_eq_true, ↓reduceIte] at hb
          exact hb)
        (fun hne k hk => (hRtraj hne).2 k (by omega))
    have hRlt := (hRtraj hPne).1 (R4 - 1) (by omega)
    rw [e2] at hRlt
    obtain ⟨hx0, hx1, hx2⟩ := hRext (ctxR.subRawState (R4 - 1))
      (sub_raw_FZ ctxR hsmallR (by omega) htR0) hRlt hrf_st2
    have hPG' : AnchoredPrepay.SoundPool10Pre anchor (subEntryPending ctxR false false) GR nextBase
        (subActivePending ctxR false false (R4 - 1))
        ((m5i_table (m5i_edgeIid.get eid)).poolAt
          (m5iR_gidOf lf L4 R4 (ctxR.subRawState (R4 - 1)))) := by
      have h := hPG
      simp only [e2] at h
      exact h
    exact m5i_exit X hnm1 hnmE hL4 hR4 hD d ctxL ctxR hsmallR hM5 hdeg_clean htri false hEsep hWx
      hRG hWG hown hPG' (fun _ h => by cases h) hcard hpo (subEffRawState_false ctxR (R4 - 1))
      hx0 hx1 hx2

end M5iStep

end Erdos1066.Lower19_72.OuterClassify
