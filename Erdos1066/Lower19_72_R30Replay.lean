module

public import Erdos1066.Lower19_72_R30Base
public import Erdos1066.Lower19_72_OuterRuleSound_Ch2A
public import Erdos1066.Lower19_72_OuterRuleSound_Ch2B
public import Erdos1066.Lower19_72_OuterRuleSound_Mnti
public import Erdos1066.Lower19_72_R30Helpers

@[expose] public section

open G3bRoute Erdos1066.Lower19_72
-- DirectClean lines 11–15
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
-- DirectClean lines 28–104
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
open Erdos1066.Lower19_72.DPRun (DP10 State10 RunFrontier SoundDP10 RunColStep insOpt insOpt_subset notMem_insOpt)
open Erdos1066.Lower19_72.DPM1
open Erdos1066.Lower19_72.DPBridge
open Erdos1066.Lower19_72.DPCorner
open Erdos1066.Lower19_72.DPEval
open Erdos1066.Lower19_72.DPRuleCheck hiding poolCloseS13
open Erdos1066.Lower19_72.CertRuleBase
open Erdos1066.Lower19_72.OuterDecomp
open Erdos1066.Lower19_72.OuterPentagonCredits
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
open Erdos1066.Lower19_72.OuterWindowRefute
open Erdos1066.Lower19_72.OuterWindowExec
open Erdos1066.Lower19_72.OuterWindowSteps
open Erdos1066.Lower19_72.OuterWindowTrans
open Erdos1066.Lower19_72.OuterStripExec
open Erdos1066.Lower19_72.OuterStripRun
open Erdos1066.Lower19_72.OuterCleanRun
open Erdos1066.Lower19_72.OuterMergedT
open Erdos1066.Lower19_72.OuterTurnBridge
open Erdos1066.Lower19_72.OuterCrossJunc
open Erdos1066.Lower19_72.OuterLawA
open Erdos1066.Lower19_72.OuterM1Credits
open Erdos1066.Lower19_72.OuterClassifyBase
open Erdos1066.Lower19_72.OuterClassifyFine
open Erdos1066.Lower19_72.OuterDispatch
open Erdos1066.Lower19_72.OuterCleanV10
open Erdos1066.Lower19_72.OuterGeomDischarge
open Erdos1066.Lower19_72.OuterIntraSep
open Erdos1066.Lower19_72.OuterV10Geom
open Erdos1066.Lower19_72.OuterV10Exact
open Erdos1066.Lower19_72.OuterV10Traj
open Erdos1066.Lower19_72.OuterV10Exec
open Erdos1066.Lower19_72.OuterV10ExecRun
open Erdos1066.Lower19_72.OuterV10Corners
open Erdos1066.Lower19_72.OuterV10CornerCompose
open Erdos1066.Lower19_72.OuterWinInv3
open Erdos1066.Lower19_72.OuterV10ExecWin
open Erdos1066.Lower19_72.OuterV10SubExec
open Erdos1066.Lower19_72.OuterV10SubExec2
open Erdos1066.Lower19_72.OuterClassifyGeom hiding effectiveFirst effectiveLast EndKind
open Erdos1066.Lower19_72.OuterMidCorner
open Erdos1066.Lower19_72.OuterMntiExec
open Erdos1066.Lower19_72.OuterS3Exec
open Erdos1066.Lower19_72.CertData
open Erdos1066.Lower19_72.CertRule
open Erdos1066.Lower19_72.OuterNodeSpec
open Erdos1066.Lower19_72.CertRuleTails
open Erdos1066.Lower19_72.OuterRuleSound
-- DirectClean lines 158–235
namespace G3bRoute.ContextB

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
  {nodeGeom : ℕ → GeomBlockSpec} {I em : Fin (numIntervals C) → ℕ}
  {r0 : Fin (numIntervals C)} {rule : RuleSpec}
  {t eid pid_in pid_out em_in em_out : ℕ} {is_first : Bool}

lemma sem (X : G3bRoute.ContextB C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first) :
    G3b.SemB C (cycShift (numIntervals_pos C) r0 t) (rule.nodes[t]'X.ht) := by
  have h := X.hfacts.sem (cycShift (numIntervals_pos C) r0 t)
  rwa [X.hI t X.ht] at h

lemma node_lt (X : G3bRoute.ContextB C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first) :
    rule.nodes[t]'X.ht < 510 := X.sem.1

lemma geom_eq (X : G3bRoute.ContextB C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first) :
    nodeGeom (rule.nodes[t]'X.ht) = (V10ExpectedMeta (rule.nodes[t]'X.ht)).geom :=
  X.hgeomEq _ X.node_lt

lemma em_in_le (X : G3bRoute.ContextB C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first) :
    em_in ≤ 2 := by
  rcases Nat.eq_zero_or_pos t with h0 | hpos
  · rw [X.hem_in0 h0]; omega
  · rw [X.hem_in hpos]; exact X.hfacts.em_le _

lemma em_out_le (X : G3bRoute.ContextB C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first) :
    em_out ≤ 2 := by
  by_cases h : t + 1 < rule.nodes.length
  · rw [X.hem_out h]; exact X.hfacts.em_le _
  · rw [X.hem_last (by have := X.ht; omega)]; omega

/-- A nonzero outgoing `em` forces a next node in the window. -/
lemma next_lt_of_em_out (X : G3bRoute.ContextB C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
    (h : em_out ≠ 0) : t + 1 < rule.nodes.length := by
  by_contra hlt
  exact h (X.hem_last (by have := X.ht; omega))

lemma pos_of_em_in (X : G3bRoute.ContextB C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
    (h : em_in ≠ 0) : 0 < t := by
  by_contra hlt
  exact h (X.hem_in0 (by omega))

/-- Outgoing-junction `em = 1` facts. -/
lemma em1_out (X : G3bRoute.ContextB C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
    (h : em_out = 1) :
    let r := cycShift (numIntervals_pos C) r0 t
    3 ≤ intLen C r ∧ ¬ IsM1Edge C r ∧ ¬ IsM1Edge C (cycNext (numIntervals_pos C) r) ∧
    TriJunction C r ∧ CleanAt C r (intLen C r - 2) ∧
    CleanAt C (cycNext (numIntervals_pos C) r) 0 ∧
    (∃ w, w ∈ apexUpper C r (intLen C r - 3) ∩ apexUpper C (cycNext (numIntervals_pos C) r) 0) ∧
    FlankTagV9.mergeable (V10ExpectedMeta (rule.nodes[t]'X.ht)).flR.tag
      (V10ExpectedMeta (I (cycNext (numIntervals_pos C) r))).flL.tag = true := by
  have hlt := X.next_lt_of_em_out (by omega)
  have h1 := X.hfacts.em1 (cycShift (numIntervals_pos C) r0 t) (by rw [← X.hem_out hlt]; exact h)
  rw [X.hI t X.ht] at h1
  exact h1

/-- Incoming-junction `em = 1` facts (stated at the previous interval). -/
lemma em1_in (X : G3bRoute.ContextB C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
    (h : em_in = 1) :
    0 < t ∧
    let rp := cycShift (numIntervals_pos C) r0 (t - 1)
    let r := cycShift (numIntervals_pos C) r0 t
    3 ≤ intLen C rp ∧ ¬ IsM1Edge C rp ∧ ¬ IsM1Edge C r ∧
    TriJunction C rp ∧ CleanAt C rp (intLen C rp - 2) ∧ CleanAt C r 0 ∧
    (∃ w, w ∈ apexUpper C rp (intLen C rp - 3) ∩ apexUpper C r 0) ∧
    FlankTagV9.mergeable (V10ExpectedMeta (I rp)).flR.tag
      (V10ExpectedMeta (rule.nodes[t]'X.ht)).flL.tag = true := by
  have hpos := X.pos_of_em_in (by omega)
  refine ⟨hpos, ?_⟩
  have h1 := X.hfacts.em1 (cycShift (numIntervals_pos C) r0 (t - 1)) (by rw [← X.hem_in hpos]; exact h)
  have hnext : cycNext (numIntervals_pos C) (cycShift (numIntervals_pos C) r0 (t - 1)) =
      cycShift (numIntervals_pos C) r0 t := by
    rw [← cycShift_succ_rs]; congr 1; omega
  rw [hnext, X.hI t X.ht] at h1
  exact h1

end G3bRoute.ContextB
-- DirectClean lines 260–360
namespace G3bRoute.ContextB

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
  {nodeGeom : ℕ → GeomBlockSpec} {I em : Fin (numIntervals C) → ℕ}
  {r0 : Fin (numIntervals C)} {rule : RuleSpec}
  {t eid pid_in pid_out em_in em_out : ℕ} {is_first : Bool}

lemma node_lt' (X : G3bRoute.ContextB C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
    {t' : ℕ} (ht' : t' < rule.nodes.length) : rule.nodes[t']'ht' < 510 := by
  have h := X.hfacts.sem (cycShift (numIntervals_pos C) r0 t')
  rw [X.hI t' ht'] at h
  exact h.1

/-- An `M1` edge inside the window carries an `M1` node. -/
lemma isM1_of_edge (X : G3bRoute.ContextB C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
    {t' : ℕ} (ht' : t' < rule.nodes.length)
    (h : IsM1Edge C (cycShift (numIntervals_pos C) r0 t')) :
    (nodeGeom (rule.nodes[t']'ht')).isM1 = true := by
  have hlt := X.node_lt' ht'
  have hgeom := X.hgeomEq _ hlt
  have hrow := meta_all_of_rows metaChkNonM1_all hlt
  have hns := X.hnosink _ (List.getElem_mem ht')
  have hmatch := X.hg.hmatch t' ht'
  rw [hgeom] at hmatch ⊢
  by_contra hne
  have hm : (V10ExpectedMeta (rule.nodes[t']'ht')).isM1 = false := by
    simpa [V10NodeMeta.geom] using hne
  simp only [metaChkNonM1, hns, hm, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at hrow
  rcases hrow with ht0 | hd
  · exact h.2 (hmatch.2.2.2.2.2.1 ht0)
  · have h3 : (V10ExpectedMeta (rule.nodes[t']'ht')).dMin ≤
        intLen C (cycShift (numIntervals_pos C) r0 t') := hmatch.2.2.1
    have h1 := h.1
    omega

/-- Nodes other than `triD1`/`M1` carry `hasT`. -/
lemma hasT_of (X : G3bRoute.ContextB C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
    (hc0 : v10DPCanon (rule.nodes[t]'X.ht) ≠ 0)
    (hnm1 : (nodeGeom (rule.nodes[t]'X.ht)).isM1 = false) :
    (nodeGeom (rule.nodes[t]'X.ht)).hasT = true := by
  have hrow := meta_all_of_rows metaChkHasT_all X.node_lt
  rw [X.geom_eq] at hnm1 ⊢
  have hm : (V10ExpectedMeta (rule.nodes[t]'X.ht)).isM1 = false := hnm1
  have hc : ((V10ExpectedMeta (rule.nodes[t]'X.ht)).canonId == 0) = false := by
    apply beq_false_of_ne; exact hc0
  simp only [metaChkHasT, hm, hc, Bool.or_false] at hrow
  exact hrow

/-- Outgoing `em = 2` junction out of a non-`M1` interval: the next node is a small-`δ` `M1`
edge whose left corner is broken. -/
lemma em2_out (X : G3bRoute.ContextB C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
    (h : em_out = 2) (hnm : ¬ IsM1Edge C (cycShift (numIntervals_pos C) r0 t)) :
    ∃ ht1 : t + 1 < rule.nodes.length,
      (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true ∧
      OuterM1Credits.m1Delta C (cycShift (numIntervals_pos C) r0 (t + 1)) ≤ Real.pi / 3 ∧
      ∃ sOpt : Option Plane,
        (∀ s, sOpt = some s →
          s ∈ apexUpper C (cycShift (numIntervals_pos C) r0 t)
              (intLen C (cycShift (numIntervals_pos C) r0 t) - 3) ∩
            cornerUpperL_gen C (cycShift (numIntervals_pos C) r0 t)
              (intLen C (cycShift (numIntervals_pos C) r0 t) - 3)) ∧
        (cornerUpperL_gen C (cycShift (numIntervals_pos C) r0 t)
            (intLen C (cycShift (numIntervals_pos C) r0 t) - 3) \
          (match sOpt with | none => ∅ | some s => {s})).card ≤ 1 := by
  have hlt := X.next_lt_of_em_out (by omega)
  have h2 := X.hfacts.em2 (cycShift (numIntervals_pos C) r0 t) (by rw [← X.hem_out hlt]; exact h)
  rcases h2 with ⟨hm, _, hd, hs⟩ | ⟨hm, _⟩
  · rw [← cycShift_succ_rs] at hm hd
    exact ⟨hlt, X.isM1_of_edge hlt hm, hd, hs⟩
  · exact absurd hm hnm

/-- Incoming `em = 2` junction into a non-`M1` interval. -/
lemma em2_in (X : G3bRoute.ContextB C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
    (h : em_in = 2) (hnm : ¬ IsM1Edge C (cycShift (numIntervals_pos C) r0 t)) :
    0 < t ∧ IsM1Edge C (cycShift (numIntervals_pos C) r0 (t - 1)) ∧
      OuterM1Credits.m1Delta C (cycShift (numIntervals_pos C) r0 (t - 1)) ≤ Real.pi / 3 ∧
      ∃ sOpt : Option Plane,
        (∀ s, sOpt = some s →
          s ∈ apexUpper C (cycShift (numIntervals_pos C) r0 t) 0 ∩
            cornerUpperR_gen C (cycShift (numIntervals_pos C) r0 (t - 1))) ∧
        (cornerUpperR_gen C (cycShift (numIntervals_pos C) r0 (t - 1)) \
          (match sOpt with | none => ∅ | some s => {s})).card ≤ 1 := by
  have hpos := X.pos_of_em_in (by omega)
  have h2 := X.hfacts.em2 (cycShift (numIntervals_pos C) r0 (t - 1)) (by rw [← X.hem_in hpos]; exact h)
  have hnext : cycNext (numIntervals_pos C) (cycShift (numIntervals_pos C) r0 (t - 1)) =
      cycShift (numIntervals_pos C) r0 t := by
    rw [← cycShift_succ_rs]; congr 1; omega
  rw [hnext] at h2
  rcases h2 with ⟨hm, _⟩ | ⟨hm, _, hd, hs⟩
  · exact absurd hm hnm
  · exact ⟨hpos, hm, hd, hs⟩

/-- The incoming frontier of a non-`M1` node is never an `M1In` frontier. -/
lemma not_m1In (_X : G3bRoute.ContextB C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
    (hnm1 : (nodeGeom (rule.nodes[t]'_X.ht)).isM1 = false) {F : JuncFrontier M}
    (hinv : WinInv3V2 C nodeGeom r0 rule pid_in em_in t F) : ∀ Fmi, F ≠ .m1In Fmi := by
  intro Fmi hF
  obtain ⟨⟨_, hm⟩, _⟩ := hinv.hinv.hm1In Fmi hF
  rw [hnm1] at hm; cases hm

end G3bRoute.ContextB
namespace G3bRoute.ContextB
-- DirectClean lines 3310–3336
variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
  {nodeGeom : ℕ → GeomBlockSpec} {I em : Fin (numIntervals C) → ℕ}
  {r0 : Fin (numIntervals C)} {rule : RuleSpec}
  {t eid pid_in pid_out em_in em_out : ℕ} {is_first : Bool}

/-- An interval of length `≥ 2` carries a non-`M1` node. -/
lemma nm1_of_len (X : ContextB C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
    (h : 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t)) :
    (nodeGeom (rule.nodes[t]'X.ht)).isM1 = false := by
  by_contra hne
  have h1 := (X.hg.hmatch t X.ht).2.2.2.2.1 (by simpa using hne)
  omega

/-- The `t0` flag of a non-`M1` node is the triangle flag of the first edge. -/
lemma t0_eq (X : ContextB C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
    (hnm1 : (nodeGeom (rule.nodes[t]'X.ht)).isM1 = false) {b : Bool}
    (hb : b = true ↔ isTriEdge M.X C (deg3Idx C (cycShift (numIntervals_pos C) r0 t))) :
    (nodeGeom (rule.nodes[t]'X.ht)).t0 = b := by
  have hm := X.hg.hmatch t X.ht
  cases hx : (nodeGeom (rule.nodes[t]'X.ht)).t0 with
  | true => exact (hb.mpr (hm.2.2.2.2.2.1 hx)).symm
  | false =>
    cases b with
    | false => rfl
    | true => exact absurd (hb.mp rfl) (hm.2.2.2.2.2.2.1 hx hnm1)


end G3bRoute.ContextB
namespace Erdos1066.Lower19_72.OuterRuleSound
-- DirectClean lines 474–559
section DirectSteps

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
  {nodeGeom : ℕ → GeomBlockSpec} {I em : Fin (numIntervals C) → ℕ}
  {r0 : Fin (numIntervals C)} {rule : RuleSpec}
  {t eid pid_in pid_out em_in em_out : ℕ} {is_first : Bool}

/-- Family 1a: an `M1` node. -/
theorem step_direct_m1B
    (X : G3bRoute.ContextB C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
    (hm1 : (V10ExpectedMeta (rule.nodes[t]'X.ht)).isM1 = true) :
    StepGoal C nodeGeom r0 rule t pid_in pid_out em_in em_out := by
  intro F hcov hP hinv
  have hn := X.node_lt
  have hcid : v10DPCanon (rule.nodes[t]'X.ht) = 95 ∨ v10DPCanon (rule.nodes[t]'X.ht) = 251 ∨
      v10DPCanon (rule.nodes[t]'X.ht) = 253 := by
    have h := meta_all_of_rows metaChkDirect_all hn
    unfold metaChkDirect at h
    simp only [hm1, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at h
    unfold v10DPCanon
    rcases h with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  obtain ⟨hpo, hle⟩ := direct_m1_edge_ok X.heid X.hspec hcid
  have hgm1 : (nodeGeom (rule.nodes[t]'X.ht)).isM1 = true := by rw [X.geom_eq]; exact hm1
  have hem2_info : em_out = 2 → (poolGet pid_in).2 = true ∨ (t = 0 ∧ rule.la = 0 ∧ pid_out = 9) := by
    intro he2
    have hc := chkM1Em2_all X.heid
    unfold chkM1Em2 at hc
    rw [X.hspec] at hc
    have hif : ((v10DPCanon (rule.nodes[t]'X.ht) == 95 || v10DPCanon (rule.nodes[t]'X.ht) == 251 ||
        v10DPCanon (rule.nodes[t]'X.ht) == 253) && em_out == 2) = true := by
      have he2' : (em_out == 2) = true := by simp [he2]
      rcases hcid with h | h | h <;> simp [h, he2']
    simp only [hif, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
    rcases hc with h | ⟨hf, hp9⟩
    · exact Or.inl h
    · have ht0 : t = 0 := by
        rw [X.hfirst] at hf; simpa using hf
      by_cases htl : (poolGet pid_in).2 = true
      · exact Or.inl htl
      · exact Or.inr ⟨ht0, X.hla0 ht0 (by simpa using htl), hp9⟩
  obtain ⟨F', h1, h2, h3⟩ := winInv3V2_step_M1 X.hg X.hcf X.ht hgm1 X.hfirst hem2_info hpo hle
    hcov hP hinv
  exact ⟨.m1 F', h1, h2, h3⟩

/-- Family 1b: a `triD1` node (`cid = 0`). -/
theorem step_direct_triD1B
    (X : G3bRoute.ContextB C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
    (hcid : v10DPCanon (rule.nodes[t]'X.ht) = 0)
    (hfam : IntervalNodeFamily C (cycShift (numIntervals_pos C) r0 t) .triD1) :
    StepGoal C nodeGeom r0 rule t pid_in pid_out em_in em_out := by
  intro F hcov hP hinv
  have hl1 : intLen C (cycShift (numIntervals_pos C) r0 t) = 1 := by cases hfam; assumption
  have htri : isTriEdge M.X C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) := by
    cases hfam; assumption
  have hspec := X.hspec
  rw [hcid] at hspec
  obtain ⟨hem0, hpo, hle⟩ := direct_triD1_edge_ok X.heid hspec
  have hnm1 : (nodeGeom (rule.nodes[t]'X.ht)).isM1 = false := by
    by_contra h
    have h' : (nodeGeom (rule.nodes[t]'X.ht)).isM1 = true := by simpa using h
    exact (X.hg.hm1_nt t X.ht h').2.2 htri
  have hmatch := X.hg.hmatch t X.ht
  have ht0 : (nodeGeom (rule.nodes[t]'X.ht)).t0 = true := by
    by_contra h
    have h' : (nodeGeom (rule.nodes[t]'X.ht)).t0 = false := by simpa using h
    exact hmatch.2.2.2.2.2.2.1 h' hnm1 htri
  have htL : (nodeGeom (rule.nodes[t]'X.ht)).tL = true := by
    by_contra h
    have h' : (nodeGeom (rule.nodes[t]'X.ht)).tL = false := by simpa using h
    have hnt := hmatch.2.2.2.2.2.2.2.2 h' hnm1
    have h1 := intLen_eq_one_next_eq C (cycShift (numIntervals_pos C) r0 t) hl1
    rw [← cycNext_eq_cycShift_one] at h1
    rw [← h1, C.poly.prev_next] at hnt
    exact hnt htri
  obtain ⟨F', h1, h2, h3⟩ := winInv3V2_step_triD1 X.hg X.hcf X.ht hl1 htri hnm1 ht0 htL X.hfirst
    hpo hle hcov hP hinv
  rw [hem0]
  exact ⟨.std F', h1, h2, h3⟩

end DirectSteps


end Erdos1066.Lower19_72.OuterRuleSound
-- DirectClean lines 561–624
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
open Erdos1066.Lower19_72.DPRun (DP10 State10)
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
open Erdos1066.Lower19_72.CertRuleTails
open Erdos1066.Lower19_72.CertRuleClean01
open Erdos1066.Lower19_72.CertRule
open Erdos1066.Lower19_72.OuterRuleSound
-- DirectClean lines 1619–1621
section Clean01Step

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
-- DirectClean lines 1771–2007
variable {nodeGeom : ℕ → GeomBlockSpec} {I em : Fin (numIntervals C) → ℕ}
  {r0 : Fin (numIntervals C)} {rule : RuleSpec}
  {t eid pid_in pid_out em_in em_out : ℕ} {is_first : Bool}

/-- Generic `Clean01` step for a clean `h ≤ 1` node whose trajectory leaf is a certificate target. -/
theorem step_clean01_h01B
    (X : G3bRoute.ContextB C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
    {r : Fin (numIntervals C)} (hr : r = cycShift (numIntervals_pos C) r0 t)
    (hS : CleanStrip C r) (hD7 : 7 ≤ intLen C r) (hD25 : intLen C r ≤ 25)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hno3 : ∀ m < intLen C r - 2, v10ColState C r (m + 1) ≠ .st3)
    (htot : (v10RawState C r (intLen C r - 3)).total ≤ 1)
    (hH01 : clean01_isH01Cid (v10DPCanon (rule.nodes[t]'X.ht)) = true)
    (hlf : em_in = 1 → LFreeAt C r)
    (htgt : clean01_gidOf (intLen C r - 3) (c01SF C r) (c01P2 C r (intLen C r - 3))
        (c01Ok C r (intLen C r - 3)) < clean01_NG →
      ((c01SF C r).rClosed ≤ 1 ∧ (c01SF C r).rTele = 0 ∧ (c01SF C r).has60 = false ∧
        -1 ≤ (c01SF C r).age) →
      clean01_gidOf (intLen C r - 3) (c01SF C r) (c01P2 C r (intLen C r - 3))
        (c01Ok C r (intLen C r - 3)) ∈ clean01_tgtNodes.get (v10DPCanon (rule.nodes[t]'X.ht))) :
    StepGoal C nodeGeom r0 rule t pid_in pid_out em_in em_out := by
  subst hr
  intro F hcov hP hinv
  have hD4 : 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) := by omega
  have htri0 : isTriEdge M.X C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) := by
    have := hS.htri 0 (by omega); rwa [intVert_zero] at this
  have hnm1 : (nodeGeom (rule.nodes[t]'X.ht)).isM1 = false := by
    by_contra h
    exact (X.hg.hm1_nt t X.ht (by simpa using h)).2.2 htri0
  obtain ⟨hmulti, hmnte, _, hcid0⟩ := h01_cid_facts hH01
  have hhasT := X.hasT_of hcid0 hnm1
  have hnmE : ¬ IsM1Edge C (cycShift (numIntervals_pos C) r0 t) := fun h => by
    have := h.1; omega
  obtain ⟨hiid, hpin, hem, hfirst, ⟨A, hpo⟩, hemout, hall⟩ :=
    clean01_edge_multi_sound X.heid X.hspec hmulti
  rw [hH01] at hemout
  simp only [↓reduceIte] at hemout
  have hc1 := r30_effectiveFirst_ne_st1L (v10ColState C (cycShift (numIntervals_pos C) r0 t) 1)
  have hc3 := r30_effectiveFirst_ne_st3 (hno3 0 (by omega))
  have hg0 : clean01_gidOf 0 (frozenInit (effectiveFirst
      (v10ColState C (cycShift (numIntervals_pos C) r0 t) 1))) false false < clean01_NG := by
    rcases hJ : poolGet pid_in with ⟨Jp, tl⟩
    cases Jp with
    | std P13 => exact (clean01_init_std hiid (hpin.symm ▸ hJ) _ hc1 hc3).1
    | m1 P14 => exact (clean01_init_m1 hiid (hpin.symm ▸ hJ) _ hc1 hc3).1
  obtain ⟨hc0, hstep, hfin, hcL, hltL, hinvF⟩ :=
    clean01_run hS hD4 (by omega) hno3 htot hg0 (clean01_edgeIid.get eid)
  have hmem := htgt hltL hinvF
  have hex := hall _ hmem hltL
  obtain ⟨_, hs_eq, _, _⟩ := clean01_decode_state hltL (by omega) hinvF.1 hinvF.2.1 hinvF.2.2.1
    hinvF.2.2.2
  dsimp only at hex
  rw [← hs_eq] at hex
  have his3 : (c01SF C (cycShift (numIntervals_pos C) r0 t)).prev.is3 = false :=
    c01SF_is3 hno3 hD4
  have hpo1 : (poolGet pid_out).1 = .std A := by rw [hpo]
  have hpo2 : (poolGet pid_out).2 = true := by rw [hpo]; simp [hmnte]
  have hstd13 : poolGetStd13 pid_out = A := by unfold poolGetStd13; rw [hpo]
  rw [hstd13] at hex
  have hnot_m1In := X.not_m1In hnm1 hinv
  have hlfree : em_in = 1 → 0 < t →
      LFreeAt C (cycShift (numIntervals_pos C) r0 t) ∧
      v10ColState C (cycShift (numIntervals_pos C) r0 t) 1 = .st2 := fun h1 _ => by
    have hL := hlf h1
    refine ⟨hL, c01_col_st2_of_card ?_ (hno3 0 (by omega))⟩
    rw [v10Upper_succ]; exact hL.2.2
  have hreal := r30_hReal_le_three_of_lt_1200 hS (by omega) hT
  have hsel_info : ∀ Fm P14, F = JuncFrontier.m1 Fm → (poolGet pid_in).1 = JuncPool.m1 P14 →
      decide (em_in = 2) = true →
      em_in = 2 ∧ (CertRule.poolGet pid_in).1 = .m1 P14 ∧
      IsM1Edge C (cycShift (numIntervals_pos C) r0 (t - 1)) ∧
      OuterM1Credits.m1Delta C (cycShift (numIntervals_pos C) r0 (t - 1)) ≤ Real.pi / 3 ∧
      ∃ sOpt : Option Plane,
        (∀ s, sOpt = some s → s ∈ v10Upper C (cycShift (numIntervals_pos C) r0 t) 1) ∧
        (cornerUpperR_gen C (cycShift (numIntervals_pos C) r0 (t - 1)) \
          (match sOpt with | none => ∅ | some s => {s})).card ≤ 1 := by
    intro Fm P14 _ hJp hsel
    have he2 : em_in = 2 := of_decide_eq_true hsel
    obtain ⟨_, hm, hd, sOpt, hs1, hs2⟩ := X.em2_in he2 hnmE
    refine ⟨he2, hJp, hm, hd, sOpt, fun s hs => ?_, hs2⟩
    rw [v10Upper_succ]; exact (Finset.mem_inter.mp (hs1 s hs)).1
  have hinit_std : ∀ P13 : List DP13, (poolGet pid_in).1 = .std P13 →
      poolLeBool DP10.leBool ((clean01_table (clean01_edgeIid.get eid)).poolAt
          (c01Ctrl C (cycShift (numIntervals_pos C) r0 t) 0))
        (poolInitRunFromFrontier (poolGet pid_in).2 (poolGet pid_in).2
          (effectiveFirst (v10ColState C (cycShift (numIntervals_pos C) r0 t) 1)).hasL
          (effectiveFirst (v10ColState C (cycShift (numIntervals_pos C) r0 t) 1)).qExt
          (poolPrepNonM1 (poolGet pid_in).2 true (t == 0) em_in P13)) = true := by
    intro P13 hJp
    have hpin' : poolGet (clean01_inpPin.get (clean01_edgeIid.get eid)) =
        (.std P13, (poolGet pid_in).2) := by rw [hpin, ← hJp]
    have h := (clean01_init_std hiid hpin' _ hc1 hc3).2
    rw [hem, hfirst, X.hfirst] at h
    rw [hc0]; exact h
  have hinit_m1 : ∀ P14, (poolGet pid_in).1 = JuncPool.m1 P14 →
      poolLeBool DP10.leBool ((clean01_table (clean01_edgeIid.get eid)).poolAt
          (c01Ctrl C (cycShift (numIntervals_pos C) r0 t) 0))
        (poolInitRunFromM1 (decide (em_in = 2))
          (effectiveFirst (v10ColState C (cycShift (numIntervals_pos C) r0 t) 1)).hasL
          (decide (v10ColState C (cycShift (numIntervals_pos C) r0 t) 1 = .st2))
          (effectiveFirst (v10ColState C (cycShift (numIntervals_pos C) r0 t) 1)).qExt
          (if v10ColState C (cycShift (numIntervals_pos C) r0 t) 1 = .st2 then 1 else 2) P14) = true := by
    intro P14 hJp
    have hpin' : poolGet (clean01_inpPin.get (clean01_edgeIid.get eid)) =
        (.m1 P14, (poolGet pid_in).2) := by rw [hpin, ← hJp]
    have h := (clean01_init_m1 hiid hpin' _ hc1 hc3).2
    rw [hem] at h
    simp only [r30_effectiveFirst_st2_iff] at h
    rw [hc0]; exact h
  have hk : ∀ e, clean01_cidKind (v10DPCanon (rule.nodes[t]'X.ht)) e =
      (if e == 2 then 2 else if e == 1 then 1 else 0) := fun e => by
    unfold clean01_cidKind; rw [hH01]; rfl
  rw [hk] at hex
  obtain rfl | rfl | rfl : em_out = 0 ∨ em_out = 1 ∨ em_out = 2 := by omega
  · -- `em_out = 0`
    have hex0 : poolLeBool DP13.leBool A (poolExtractRunToFrontier true
        (c01SF C (cycShift (numIntervals_pos C) r0 t)).prevPrev.hasR
        (c01SF C (cycShift (numIntervals_pos C) r0 t)).prev.hasR
        (c01SF C (cycShift (numIntervals_pos C) r0 t)).prev.hasL
        (c01SF C (cycShift (numIntervals_pos C) r0 t)).merged
        (c01SF C (cycShift (numIntervals_pos C) r0 t)).prev.is3 false 0
        ((clean01_table (clean01_edgeIid.get eid)).poolAt
          (c01Ctrl C (cycShift (numIntervals_pos C) r0 t)
            (intLen C (cycShift (numIntervals_pos C) r0 t) - 4 + 1)))) = true := by
      rw [his3, hcL]; exact hex
    obtain ⟨F', h1, h2, h3⟩ := clean_v10_exec_ctrl_std_v2 X.hg X.hcf X.ht hnm1 hhasT hcov hP hinv
      hnot_m1In hlfree hS (by omega) hreal (cap := 1) (decide (em_in = 2))
      (fun Fm P14 hF hJp hsel => hsel_info Fm P14 hF hJp hsel)
      (clean01_table (clean01_edgeIid.get eid)) (clean01_closedOK _)
      (c01Ctrl C (cycShift (numIntervals_pos C) r0 t)) hstep (fun _ => hfin) A
      (em_out := 0) (pid_out := pid_out) (by decide) false (fun _ => rfl)
      (fun h => absurd h (by decide))
      (fun Fs P13 _ hJp => ⟨fun h3 => absurd h3 (by omega), fun _ => hinit_std P13 hJp⟩)
      (fun Fm P14 _ hJp => ⟨fun h3 => absurd h3 (by omega), fun _ => hinit_m1 P14 hJp⟩)
      (fun _ => hex0)
    exact ⟨.std F', by rw [hpo2]; exact h1, by rw [hpo1]; exact h2, h3⟩
  · -- `em_out = 1`
    have hex1 : poolLeBool DP13.leBool A (poolExtractRunToFrontier true
        (c01SF C (cycShift (numIntervals_pos C) r0 t)).prevPrev.hasR
        (c01SF C (cycShift (numIntervals_pos C) r0 t)).prev.hasR
        (c01SF C (cycShift (numIntervals_pos C) r0 t)).prev.hasL
        (c01SF C (cycShift (numIntervals_pos C) r0 t)).merged
        (c01SF C (cycShift (numIntervals_pos C) r0 t)).prev.is3 true 0
        ((clean01_table (clean01_edgeIid.get eid)).poolAt
          (c01Ctrl C (cycShift (numIntervals_pos C) r0 t)
            (intLen C (cycShift (numIntervals_pos C) r0 t) - 4 + 1)))) = true := by
      rw [his3, hcL]; exact hex
    have hj := X.em1_out rfl
    obtain ⟨F', h1, h2, h3⟩ := clean_v10_exec_ctrl_std_v2 X.hg X.hcf X.ht hnm1 hhasT hcov hP hinv
      hnot_m1In hlfree hS (by omega) hreal (cap := 1) (decide (em_in = 2))
      (fun Fm P14 hF hJp hsel => hsel_info Fm P14 hF hJp hsel)
      (clean01_table (clean01_edgeIid.get eid)) (clean01_closedOK _)
      (c01Ctrl C (cycShift (numIntervals_pos C) r0 t)) hstep (fun _ => hfin) A
      (em_out := 1) (pid_out := pid_out) (by decide) true (fun h => absurd rfl h)
      (fun _ _ u _ => ⟨hj.2.2.2.1, hj.2.2.2.2.2.2.1, hj.2.2.2.2.2.1⟩)
      (fun Fs P13 _ hJp => ⟨fun h3 => absurd h3 (by omega), fun _ => hinit_std P13 hJp⟩)
      (fun Fm P14 _ hJp => ⟨fun h3 => absurd h3 (by omega), fun _ => hinit_m1 P14 hJp⟩)
      (fun _ => hex1)
    exact ⟨.std F', by rw [hpo2]; exact h1, by rw [hpo1]; exact h2, h3⟩
  · -- `em_out = 2`
    have hex2 : poolLeBool DP13.leBool A (poolExtractRunToM1In true
        (c01SF C (cycShift (numIntervals_pos C) r0 t)).prevPrev.hasR
        (c01SF C (cycShift (numIntervals_pos C) r0 t)).prev.hasR
        (c01SF C (cycShift (numIntervals_pos C) r0 t)).prev.hasL
        (c01SF C (cycShift (numIntervals_pos C) r0 t)).merged
        (c01SF C (cycShift (numIntervals_pos C) r0 t)).prev.is3
        ((clean01_table (clean01_edgeIid.get eid)).poolAt
          (c01Ctrl C (cycShift (numIntervals_pos C) r0 t)
            (intLen C (cycShift (numIntervals_pos C) r0 t) - 4 + 1)))) = true := by
      rw [his3, hcL]; exact hex
    obtain ⟨ht1, hm1n, hdn, sOpt, hs1, hs2⟩ := X.em2_out rfl hnmE
    obtain ⟨F', h1, h2, h3⟩ := clean_v10_exec_ctrl_m1In_v2 X.hg X.hcf X.ht hnm1 hhasT ht1 hm1n hdn
      hcov hP hinv hnot_m1In hlfree hS (by omega) hreal (cap := 1) (decide (em_in = 2))
      (fun Fm P14 hF hJp hsel => hsel_info Fm P14 hF hJp hsel)
      (clean01_table (clean01_edgeIid.get eid)) (clean01_closedOK _)
      (c01Ctrl C (cycShift (numIntervals_pos C) r0 t)) hstep (fun _ => hfin) A
      (pid_out := pid_out) (corner_qB_of_em2 hS (by omega) sOpt hs2 hs1)
      (fun Fs P13 _ hJp => ⟨fun h3 => absurd h3 (by omega), fun _ => hinit_std P13 hJp⟩)
      (fun Fm P14 _ hJp => ⟨fun h3 => absurd h3 (by omega), fun _ => hinit_m1 P14 hJp⟩)
      (fun _ => hex2)
    exact ⟨.m1In F', by rw [hpo2]; exact h1, by rw [hpo1]; exact h2, h3⟩

/-- Family 2, clean `h = 0` nodes. -/
theorem step_cleanH0B
    (X : G3bRoute.ContextB C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
    (hc : cleanH0Canon (intLen C (cycShift (numIntervals_pos C) r0 t)) =
      some (v10DPCanon (rule.nodes[t]'X.ht)))
    (hS : CleanStrip C (cycShift (numIntervals_pos C) r0 t))
    (hT : intTEff C (cycShift (numIntervals_pos C) r0 t) < ((1200 : ℤ) : ℝ) * ddeg)
    (hno3 : ∀ m < intLen C (cycShift (numIntervals_pos C) r0 t) - 2,
      v10ColState C (cycShift (numIntervals_pos C) r0 t) (m + 1) ≠ .st3)
    (htot : (v10RawState C (cycShift (numIntervals_pos C) r0 t)
      (intLen C (cycShift (numIntervals_pos C) r0 t) - 3)).total = 0)
    (hlf : (v10RawState C (cycShift (numIntervals_pos C) r0 t)
      (intLen C (cycShift (numIntervals_pos C) r0 t) - 3)).leftFree
        (intLen C (cycShift (numIntervals_pos C) r0 t) - 2) = true)
    (hrf : (v10RawState C (cycShift (numIntervals_pos C) r0 t)
      (intLen C (cycShift (numIntervals_pos C) r0 t) - 3)).rightFree
        (intLen C (cycShift (numIntervals_pos C) r0 t) - 2) = true)
    (hLF : LFreeAt C (cycShift (numIntervals_pos C) r0 t)) :
    StepGoal C nodeGeom r0 rule t pid_in pid_out em_in em_out := by
  have hD : 7 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) ∧
      intLen C (cycShift (numIntervals_pos C) r0 t) ≤ 25 ∧
      clean01_isH01Cid (v10DPCanon (rule.nodes[t]'X.ht)) = true := by
    rcases cleanH0Canon_cases hc with ⟨hD, hcid⟩ | ⟨hD, hcid⟩ | ⟨hD, hcid⟩ | ⟨hD, hcid⟩ <;>
      exact ⟨by omega, by omega, by rw [hcid]; decide⟩
  exact step_clean01_h01B X rfl hS hD.1 hD.2.1 hT hno3 (by omega) hD.2.2 (fun _ => hLF)
    (fun hlt hinvF => c01_h0_tgt hS (by omega) (by omega) htot hlt hinvF hc hlf hrf)

/-- Family 2, clean `h = 1` nodes. -/
theorem step_cleanH1B
    (X : G3bRoute.ContextB C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
    {cls : H1Cls}
    (hc : cleanH1Canon cls (intLen C (cycShift (numIntervals_pos C) r0 t)) =
      some (v10DPCanon (rule.nodes[t]'X.ht)))
    (hS : CleanStrip C (cycShift (numIntervals_pos C) r0 t))
    (hT : intTEff C (cycShift (numIntervals_pos C) r0 t) < ((1200 : ℤ) : ℝ) * ddeg)
    (hno3 : ∀ m < intLen C (cycShift (numIntervals_pos C) r0 t) - 2,
      v10ColState C (cycShift (numIntervals_pos C) r0 t) (m + 1) ≠ .st3)
    (htot : (v10RawState C (cycShift (numIntervals_pos C) r0 t)
      (intLen C (cycShift (numIntervals_pos C) r0 t) - 3)).total ≤ 1)
    (hcls : H1ClsMatches C (cycShift (numIntervals_pos C) r0 t) cls)
    (hfl : cls.flL = .plain → LFreeAt C (cycShift (numIntervals_pos C) r0 t))
    (hL1 : cls = .L_1tau → L1TauAt C (cycShift (numIntervals_pos C) r0 t)) :
    StepGoal C nodeGeom r0 rule t pid_in pid_out em_in em_out := by
  obtain ⟨hH01, hD7, hD25, _⟩ := cleanH1Canon_bounds hc
  refine step_clean01_h01B X rfl hS hD7 hD25 hT hno3 htot hH01 (fun h1 => ?_)
    (fun hlt hinvF => (c01_h1_tgt hS hno3 htot hlt hinvF hc hcls).resolve_right
      (fun hlr => c01_lr_refute hS (by omega) (by omega) hT hno3 htot hlr))
  have hj := (X.em1_in h1).2
  have hne := h1_flL_ne_none X.node_lt hc hj.2.2.2.2.2.2.2
  cases cls <;> first
    | exact absurd rfl hne
    | exact hfl rfl
    | exact (hL1 rfl).1

end Clean01Step
-- DirectClean lines 2011–2013
section Clean01End

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
-- DirectClean lines 2039–2045
lemma em1_in_noneLB {nodeGeom : ℕ → GeomBlockSpec} {I em : Fin (numIntervals C) → ℕ}
    {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    {t eid pid_in pid_out em_in em_out : ℕ} {is_first : Bool}
    (X : G3bRoute.ContextB C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
    (h1 : em_in = 1)
    (hc : endNoneLCids.contains (v10DPCanon (rule.nodes[t]'X.ht)) = true) : False :=
  noneL_not_mergeable X.node_lt hc (X.em1_in h1).2.2.2.2.2.2.2.2
-- DirectClean lines 2403–2736
end Clean01End

/-! ### Clean01 end-defect step (`m5e` / `mnte`) -/

section Clean01EndStep

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
  {nodeGeom : ℕ → GeomBlockSpec} {I em : Fin (numIntervals C) → ℕ}
  {r0 : Fin (numIntervals C)} {rule : RuleSpec}
  {t eid pid_in pid_out em_in em_out : ℕ} {is_first : Bool}

/-- Family 2, end-defect nodes `m5e` (`etL = true`) / `mnte` (`etL = false`), `D = n + 2`. -/
theorem step_clean01_endB
    (X : G3bRoute.ContextB C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
    {etL : Bool} {n : ℕ}
    (hfam : IntervalNodeFamily C (cycShift (numIntervals_pos C) r0 t)
      (if etL then EndKind.m5e else EndKind.mnte).familyTag)
    (hD : intLen C (cycShift (numIntervals_pos C) r0 t) = n + 2)
    (hT : intTEff C (cycShift (numIntervals_pos C) r0 t) < ((1200 : ℤ) : ℝ) * ddeg)
    (hkind : (if etL then clean01_isM5eCid (v10DPCanon (rule.nodes[t]'X.ht))
      else clean01_isMnteCid (v10DPCanon (rule.nodes[t]'X.ht))) = true)
    (hn : (n = 1 ∧ clean01_isD3Cid (v10DPCanon (rule.nodes[t]'X.ht)) = true) ∨
      (5 ≤ n ∧ n ≤ 25 ∧ clean01_isMultiCid (v10DPCanon (rule.nodes[t]'X.ht)) = true))
    (hlf : em_in = 1 → 5 ≤ n ∧ LFreeAt C (cycShift (numIntervals_pos C) r0 t))
    (htgt : 5 ≤ n → ∃ ctx : SubStripCtx C (cycShift (numIntervals_pos C) r0 t) 0 (n - 1),
      (∀ j : Fin (n - 1 + 1), ctx.τ j = intConc C (cycShift (numIntervals_pos C) r0 t) j.val) ∧
      (∀ i : Fin (n - 1), ctx.U i = v10Upper C (cycShift (numIntervals_pos C) r0 t) (i.val + 1)) ∧
      ∀ p2 o12, C01SubFinal ctx p2 o12 →
        clean01_gidOf (n - 1 - 1) (frozenNormalize 1 (ctx.subRawState (n - 1 - 1))) p2 o12 ∈
          clean01_tgtNodes.get (v10DPCanon (rule.nodes[t]'X.ht))) :
    StepGoal C nodeGeom r0 rule t pid_in pid_out em_in em_out := by
  intro F hcov hP hinv
  have hd := ddeg_pos
  have hek_or : (if etL then EndKind.m5e else EndKind.mnte) = .m5e ∨
      (if etL then EndKind.m5e else EndKind.mnte) = .mnte := by cases etL <;> simp
  have htL_eq : (if etL then EndKind.m5e else EndKind.mnte).tL = etL := by cases etL <;> rfl
  obtain ⟨hD3, hdeg_clean, htri, hdefect, hetL, hge⟩ := r30_endKind_m5e_mnte_geom hek_or hfam
  rw [htL_eq] at hetL
  have htri0 : isTriEdge M.X C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) := by
    have := htri 0 (by omega); rwa [intVert_zero] at this
  have hnm1 : (nodeGeom (rule.nodes[t]'X.ht)).isM1 = false := by
    by_contra h
    exact (X.hg.hm1_nt t X.ht (by simpa using h)).2.2 htri0
  obtain ⟨hH01, hM5, hMn, hcid0⟩ := end_cid_kind hkind
  have hhasT := X.hasT_of hcid0 hnm1
  have hnmE : ¬ IsM1Edge C (cycShift (numIntervals_pos C) r0 t) := fun h => by
    have := h.1; omega
  have hnot_m1In := X.not_m1In hnm1 hinv
  rcases hn with ⟨hn1, hd3⟩ | ⟨hn5, hn25, hmulti⟩
  · -- `D = 3`
    have hlfree : em_in = 1 → 0 < t →
        LFreeAt C (cycShift (numIntervals_pos C) r0 t) ∧
        v10ColState C (cycShift (numIntervals_pos C) r0 t) 1 = .st2 := fun h1 _ =>
      absurd (hlf h1).1 (by omega)
    rcases hJ : poolGet pid_in with ⟨Jp, tl⟩
    have hJ1 : (poolGet pid_in).1 = Jp := by rw [hJ]
    have hJ2 : (poolGet pid_in).2 = tl := by rw [hJ]
    cases Jp with
    | std P13 =>
      obtain ⟨hem0, hfirst, A, hpo, hle⟩ := clean01_edge_d3_std X.heid X.hspec hd3 hJ
      subst hem0
      rw [hM5] at hpo hle
      rw [X.hfirst] at hle hfirst
      obtain ⟨G, h1, h2, h3⟩ := end_defect_v10_v2 X.hg X.hcf X.ht hnm1 hhasT hD3 hdeg_clean htri
        hdefect etL hetL (pid_out := pid_out) hcov hP hinv hnot_m1In hlfree false
        (fun _ _ h => by cases h) A
        (fun _ P13' hJp => by
          have e := hJ1.symm.trans hJp
          cases e
          rw [hJ2]
          exact ⟨hfirst.imp id (fun hf => beq_iff_eq.mp hf), hle⟩)
        (fun _ P14 hJp => by rw [hJ1] at hJp; cases hJp)
        (fun h4 => absurd h4 (by omega))
      have hpo1 : (poolGet pid_out).1 = .std A := by rw [hpo]
      have hpo2 : (poolGet pid_out).2 = etL := by rw [hpo]
      exact ⟨.std G, by rw [hpo2]; exact h1, by rw [hpo1]; exact h2, h3⟩
    | m1 P14 =>
      obtain ⟨hem0, A, hpo, hle⟩ := clean01_edge_d3_m1 X.heid X.hspec hd3 hJ
      subst hem0
      rw [hM5] at hpo hle
      obtain ⟨G, h1, h2, h3⟩ := end_defect_v10_v2 X.hg X.hcf X.ht hnm1 hhasT hD3 hdeg_clean htri
        hdefect etL hetL (pid_out := pid_out) hcov hP hinv hnot_m1In hlfree false
        (fun _ _ h => by cases h) A
        (fun _ P13' hJp => by rw [hJ1] at hJp; cases hJp)
        (fun _ P14' hJp => by
          have e := hJ1.symm.trans hJp
          cases e
          exact hle)
        (fun h4 => absurd h4 (by omega))
      have hpo1 : (poolGet pid_out).1 = .std A := by rw [hpo]
      have hpo2 : (poolGet pid_out).2 = etL := by rw [hpo]
      exact ⟨.std G, by rw [hpo2]; exact h1, by rw [hpo1]; exact h2, h3⟩
  · -- `D ≥ 7`
    obtain ⟨hiid, hpin, hem, hfirst, ⟨A, hpo⟩, hemout, hall⟩ :=
      clean01_edge_multi_sound X.heid X.hspec hmulti
    rw [hH01] at hemout
    simp only [Bool.false_eq_true, ↓reduceIte] at hemout
    subst hemout
    obtain ⟨ctx, hτ, hU, htgt'⟩ := htgt hn5
    have hsz_eq : n - 1 = intLen C (cycShift (numIntervals_pos C) r0 t) - 3 := by omega
    have hsmall : ctx.subConc 0 (n - 1 + 1) < 600 * ddeg := by
      have hcc := r30_subConc_le_cleanConc ctx (by omega)
        (fun j => by rw [Nat.zero_add]; exact hτ j)
        (fun j => by
          rw [Nat.zero_add]
          exact ⟨hdeg_clean (j.val + 1) (by omega) (by omega),
            htri (j.val + 1) (by omega), htri j.val (by omega)⟩)
      push_cast at hT; linarith
    have hne1L := r30_sub_colState_zero_ne_st1L ctx (by omega)
    have hne3 := ctx.sub_colState_ne_st3 hsmall 0
    have hg0 : clean01_gidOf 0 (frozenInit (ctx.subColState 0)) false false < clean01_NG := by
      rcases hJ : poolGet pid_in with ⟨Jp, tl⟩
      cases Jp with
      | std P13 => exact (clean01_init_std hiid (hpin.symm ▸ hJ) _ hne1L hne3).1
      | m1 P14 => exact (clean01_init_m1 hiid (hpin.symm ▸ hJ) _ hne1L hne3).1
    obtain ⟨ctrl, p2, o12, hc0, hstep, hcL, hF⟩ :=
      c01sub_run ctx hsmall (by omega) (by omega) hg0 (clean01_edgeIid.get eid)
    have hmem := htgt' p2 o12 hF
    have hltL := hF.1
    have hinvF := hF.2.1
    have hex := hall _ hmem hltL
    obtain ⟨_, hs_eq, _, _⟩ := clean01_decode_state hltL (by omega) hinvF.1 hinvF.2.1 hinvF.2.2.1
      hinvF.2.2.2
    dsimp only at hex
    rw [← hs_eq] at hex
    have hkd : clean01_cidKind (v10DPCanon (rule.nodes[t]'X.ht)) 0 = if etL then 3 else 4 := by
      unfold clean01_cidKind; rw [hH01, hM5]; cases etL <;> rfl
    rw [hkd] at hex
    have hpo1 : (poolGet pid_out).1 = .std A := by rw [hpo]
    have hpo2 : (poolGet pid_out).2 = etL := by rw [hpo, hMn]; simp
    have hstd13 : poolGetStd13 pid_out = A := by unfold poolGetStd13; rw [hpo]
    rw [hstd13] at hex
    have hexU : poolLeBool DP13.leBool A
        (poolStepPlain13 0 etL true false
          (poolExtractRunToFrontier true
            (ctx.subRawState (n - 1 - 1)).prevPrev.hasR (ctx.subRawState (n - 1 - 1)).prev.hasR
            (ctx.subRawState (n - 1 - 1)).prev.hasL (ctx.subRawState (n - 1 - 1)).merged
            false false 1
            ((clean01_table (clean01_edgeIid.get eid)).poolAt
              (clean01_gidOf (n - 1 - 1) (frozenNormalize 1 (ctx.subRawState (n - 1 - 1))) p2 o12)))) = true := by
      have e := r30_frozenNormalize_fields 1 (ctx.subRawState (n - 1 - 1))
      rw [← e.1, ← e.2.1, ← e.2.2.1]
      cases etL <;> exact hex
    have hlfree : em_in = 1 → 0 < t →
        LFreeAt C (cycShift (numIntervals_pos C) r0 t) ∧
        v10ColState C (cycShift (numIntervals_pos C) r0 t) 1 = .st2 := fun h1 _ => by
      have hL := (hlf h1).2
      refine ⟨hL, (v10ColState_st2_iff 1).mpr ?_⟩
      have hle : (v10Upper C (cycShift (numIntervals_pos C) r0 t) 1).card ≤ 2 := by
        have h := ctx.sub_col_card_le_two hsmall ⟨0, by omega⟩
        rwa [hU ⟨0, by omega⟩] at h
      have hge2 : 2 ≤ (v10Upper C (cycShift (numIntervals_pos C) r0 t) 1).card := by
        have h := hL.2.2; rwa [← v10Upper_succ] at h
      omega
    have hsel_info : ∀ P14, (poolGet pid_in).1 = JuncPool.m1 P14 → decide (em_in = 2) = true →
        em_in = 2 ∧ (CertRule.poolGet pid_in).1 = .m1 P14 ∧
        IsM1Edge C (cycShift (numIntervals_pos C) r0 (t - 1)) ∧
        OuterM1Credits.m1Delta C (cycShift (numIntervals_pos C) r0 (t - 1)) ≤ Real.pi / 3 ∧
        ∃ sOpt : Option Plane,
          (∀ s, sOpt = some s → s ∈ v10Upper C (cycShift (numIntervals_pos C) r0 t) 1) ∧
          (cornerUpperR_gen C (cycShift (numIntervals_pos C) r0 (t - 1)) \
            (match sOpt with | none => ∅ | some s => {s})).card ≤ 1 := by
      intro P14 hJp hsel
      have he2 : em_in = 2 := of_decide_eq_true hsel
      obtain ⟨_, hm, hdl, sOpt, hs1, hs2⟩ := X.em2_in he2 hnmE
      refine ⟨he2, hJp, hm, hdl, sOpt, fun s hs => ?_, hs2⟩
      rw [v10Upper_succ]; exact (Finset.mem_inter.mp (hs1 s hs)).1
    have hinit_std : ∀ P13 : List DP13, (poolGet pid_in).1 = .std P13 →
        poolLeBool DP10.leBool ((clean01_table (clean01_edgeIid.get eid)).poolAt (ctrl 0))
          (poolInitRunFromFrontier (poolGet pid_in).2 (poolGet pid_in).2
            (ctx.subColState 0).hasL (ctx.subColState 0).qExt
            (poolPrepNonM1 (poolGet pid_in).2 true (t == 0) em_in P13)) = true := by
      intro P13 hJp
      have hpin' : poolGet (clean01_inpPin.get (clean01_edgeIid.get eid)) =
          (.std P13, (poolGet pid_in).2) := by rw [hpin, ← hJp]
      have h := (clean01_init_std hiid hpin' _ hne1L hne3).2
      rw [hem, hfirst, X.hfirst] at h
      rw [hc0]; exact h
    have hinit_m1 : ∀ P14, (poolGet pid_in).1 = JuncPool.m1 P14 →
        poolLeBool DP10.leBool ((clean01_table (clean01_edgeIid.get eid)).poolAt (ctrl 0))
          (poolInitRunFromM1 (decide (em_in = 2)) (ctx.subColState 0).hasL
            (decide (ctx.subColState 0 = .st2)) (ctx.subColState 0).qExt
            (if ctx.subColState 0 = .st2 then 1 else 2) P14) = true := by
      intro P14 hJp
      have hpin' : poolGet (clean01_inpPin.get (clean01_edgeIid.get eid)) =
          (.m1 P14, (poolGet pid_in).2) := by rw [hpin, ← hJp]
      have h := (clean01_init_m1 hiid hpin' _ hne1L hne3).2
      rw [hem] at h
      rw [hc0]; exact h
    obtain ⟨G, h1, h2, h3⟩ := end_defect_v10_v2 X.hg X.hcf X.ht hnm1 hhasT hD3 hdeg_clean htri
      hdefect etL hetL (pid_out := pid_out) hcov hP hinv hnot_m1In hlfree (decide (em_in = 2))
      hsel_info A
      (fun h3 => absurd h3 (by omega)) (fun h3 => absurd h3 (by omega))
      (fun _ => by
        rw [← hsz_eq]
        refine ⟨ctx, clean01_table (clean01_edgeIid.get eid), ctrl, hsmall, hU, clean01_closedOK _,
          hinit_std, hinit_m1, hstep, ?_⟩
        rw [decide_eq_true (by omega : 2 ≤ n - 1), hcL]
        exact hexU)
    exact ⟨.std G, by rw [hpo2]; exact h1, by rw [hpo1]; exact h2, h3⟩

end Clean01EndStep

/-! ### Clean01 end-defect steps from the node semantics (`m5e` / `mnte`) -/

section Clean01EndWrap

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
  {nodeGeom : ℕ → GeomBlockSpec} {I em : Fin (numIntervals C) → ℕ}
  {r0 : Fin (numIntervals C)} {rule : RuleSpec}
  {t eid pid_in pid_out em_in em_out : ℕ} {is_first : Bool}

/-- Family 2, `endH2` nodes of kind `m5e` / `mnte`. -/
theorem step_endH2_mB
    (X : G3bRoute.ContextB C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
    {etL fl : Bool} {n : ℕ}
    (hc : endH2Canon (if etL then EndKind.m5e else EndKind.mnte) fl n =
      some (v10DPCanon (rule.nodes[t]'X.ht)))
    (hfam : IntervalNodeFamily C (cycShift (numIntervals_pos C) r0 t)
      (if etL then EndKind.m5e else EndKind.mnte).familyTag)
    (hD : intLen C (cycShift (numIntervals_pos C) r0 t) =
      (if etL then EndKind.m5e else EndKind.mnte).lenOf n)
    (hT : intTEff C (cycShift (numIntervals_pos C) r0 t) < ((900 : ℤ) : ℝ) * ddeg)
    (hsub : EndH2Matches C (cycShift (numIntervals_pos C) r0 t)
      (if etL then EndKind.m5e else EndKind.mnte) fl n)
    (hfl : (if etL then EndKind.m5e else EndKind.mnte).h2FlL fl = .plain →
      LFreeAt C (cycShift (numIntervals_pos C) r0 t)) :
    StepGoal C nodeGeom r0 rule t pid_in pid_out em_in em_out := by
  have hd := ddeg_pos
  obtain ⟨hkind, hn⟩ := endH2Canon_facts hc
  have hlen_eq : (if etL then EndKind.m5e else EndKind.mnte).lenOf n = n + 2 := by
    cases etL <;> rfl
  have hD_n := hD.trans hlen_eq
  refine step_clean01_endB X hfam hD_n (by push_cast at hT ⊢; linarith) hkind
    (hn.imp (fun h => ⟨h.1, h.2.1⟩) (fun h => ⟨h.1, h.2.1, h.2.2.1⟩)) (fun h1 => ?_) (fun hn5 => ?_)
  · rcases hn with ⟨_, _, hnone⟩ | ⟨hn5, _, _, hflT⟩
    · exact (em1_in_noneLB X h1 hnone).elim
    · exact ⟨hn5, hfl (by rw [hflT]; cases etL <;> rfl)⟩
  · have hn25 : n ≤ 25 := by rcases hn with ⟨h1, _⟩ | ⟨_, h, _⟩ <;> omega
    obtain ⟨ctx0, hEctx0, htot0', hfl0'⟩ := hsub.2 (by omega)
    have hcast_ctx : ∃ ctx : SubStripCtx C (cycShift (numIntervals_pos C) r0 t) 0 (n - 1),
        (∀ j : Fin (n - 1 + 1), ctx.τ j = intConc C (cycShift (numIntervals_pos C) r0 t) j.val) ∧
        (∀ i : Fin (n - 1), ctx.U i = v10Upper C (cycShift (numIntervals_pos C) r0 t) (i.val + 1)) ∧
        (ctx.subRawState (n - 1 - 1)).total = 0 ∧
        fl = (ctx.subRawState (n - 1 - 1)).leftFree (n - 1) := by
      cases etL <;> exact ⟨ctx0, fun j => by simpa [EndKind.subOff] using hEctx0.1 j,
        fun i => by simpa [EndKind.subOff] using hEctx0.2 i, htot0', hfl0'⟩
    obtain ⟨ctx, hτ, hU, htot0, hfl_eq⟩ := hcast_ctx
    exact ⟨ctx, hτ, hU, fun p2 o12 hF => (c01sub_tgt ctx hn5 hn25 hF etL _).1 fl htot0 hfl_eq hc⟩

/-- Family 2, `endH3Set` nodes of kind `m5e` / `mnte`. -/
theorem step_endH3Set_mB
    (X : G3bRoute.ContextB C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
    {etL : Bool} {n : ℕ}
    (hc : endH3SetCanon (if etL then EndKind.m5e else EndKind.mnte) n =
      some (v10DPCanon (rule.nodes[t]'X.ht)))
    (hfam : IntervalNodeFamily C (cycShift (numIntervals_pos C) r0 t)
      (if etL then EndKind.m5e else EndKind.mnte).familyTag)
    (hD : intLen C (cycShift (numIntervals_pos C) r0 t) =
      (if etL then EndKind.m5e else EndKind.mnte).lenOf n)
    (hT : intTEff C (cycShift (numIntervals_pos C) r0 t) < ((1200 : ℤ) : ℝ) * ddeg)
    (hsub : 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) →
      ∃ ctx : SubStripCtx C (cycShift (numIntervals_pos C) r0 t)
          (if etL then EndKind.m5e else EndKind.mnte).subOff
          ((if etL then EndKind.m5e else EndKind.mnte).subSz n),
        EndSubCtx C (cycShift (numIntervals_pos C) r0 t)
          (if etL then EndKind.m5e else EndKind.mnte) n ctx ∧
        (ctx.subRawState ((if etL then EndKind.m5e else EndKind.mnte).subSz n - 1)).total ≤ 1) :
    StepGoal C nodeGeom r0 rule t pid_in pid_out em_in em_out := by
  obtain ⟨hkind, hnone, hn⟩ := endH3SetCanon_facts hc
  have hlen_eq : (if etL then EndKind.m5e else EndKind.mnte).lenOf n = n + 2 := by
    cases etL <;> rfl
  have hD_n := hD.trans hlen_eq
  refine step_clean01_endB X hfam hD_n hT hkind hn
    (fun h1 => (em1_in_noneLB X h1 hnone).elim) (fun hn5 => ?_)
  have hn25 : n ≤ 25 := by rcases hn with ⟨h1, _⟩ | ⟨_, h, _⟩ <;> omega
  obtain ⟨ctx0, hEctx0, _⟩ := hsub (by omega)
  have hcast_ctx : ∃ ctx : SubStripCtx C (cycShift (numIntervals_pos C) r0 t) 0 (n - 1),
      (∀ j : Fin (n - 1 + 1), ctx.τ j = intConc C (cycShift (numIntervals_pos C) r0 t) j.val) ∧
      (∀ i : Fin (n - 1), ctx.U i = v10Upper C (cycShift (numIntervals_pos C) r0 t) (i.val + 1)) := by
    cases etL <;> exact ⟨ctx0, fun j => by simpa [EndKind.subOff] using hEctx0.1 j,
      fun i => by simpa [EndKind.subOff] using hEctx0.2 i⟩
  obtain ⟨ctx, hτ, hU⟩ := hcast_ctx
  exact ⟨ctx, hτ, hU, fun p2 o12 hF => (c01sub_tgt ctx hn5 hn25 hF etL _).2.1 hc⟩

/-- Family 2, `endH3Cls` nodes of kind `m5e` / `mnte`. -/
theorem step_endH3Cls_mB
    (X : G3bRoute.ContextB C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
    {etL : Bool} {cls : H3Cls} {n : ℕ}
    (hc : endH3ClsCanon (if etL then EndKind.m5e else EndKind.mnte) cls n =
      some (v10DPCanon (rule.nodes[t]'X.ht)))
    (hfam : IntervalNodeFamily C (cycShift (numIntervals_pos C) r0 t)
      (if etL then EndKind.m5e else EndKind.mnte).familyTag)
    (hD : intLen C (cycShift (numIntervals_pos C) r0 t) =
      (if etL then EndKind.m5e else EndKind.mnte).lenOf n)
    (hT : intTEff C (cycShift (numIntervals_pos C) r0 t) < ((1200 : ℤ) : ℝ) * ddeg)
    (hsub : 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) →
      ∃ ctx : SubStripCtx C (cycShift (numIntervals_pos C) r0 t)
          (if etL then EndKind.m5e else EndKind.mnte).subOff
          ((if etL then EndKind.m5e else EndKind.mnte).subSz n),
        EndSubCtx C (cycShift (numIntervals_pos C) r0 t)
          (if etL then EndKind.m5e else EndKind.mnte) n ctx ∧
        EndH3ClsMatches C (cycShift (numIntervals_pos C) r0 t)
          (if etL then EndKind.m5e else EndKind.mnte) n ctx cls)
    (hflP : (if etL then EndKind.m5e else EndKind.mnte).h3FlL cls = .plain →
      LFreeAt C (cycShift (numIntervals_pos C) r0 t))
    (hflT : (if etL then EndKind.m5e else EndKind.mnte).h3FlL cls = .twoTau (-265) →
      H3OneTwoTauL C (cycShift (numIntervals_pos C) r0 t)) :
    StepGoal C nodeGeom r0 rule t pid_in pid_out em_in em_out := by
  obtain ⟨hkind, hn5, hn25, hmulti, hnone, _⟩ := endH3ClsCanon_facts hc
  have hlen_eq : (if etL then EndKind.m5e else EndKind.mnte).lenOf n = n + 2 := by
    cases etL <;> rfl
  have hD_n := hD.trans hlen_eq
  refine step_clean01_endB X hfam hD_n hT hkind (Or.inr ⟨hn5, hn25, hmulti⟩)
    (fun h1 => ⟨hn5, ?_⟩) (fun _ => ?_)
  · cases cls with
    | r0 => exact (em1_in_noneLB X h1 (hnone rfl)).elim
    | tau_bf => exact (hflT (by cases etL <;> rfl)).1
    | free_bf => exact hflP (by cases etL <;> rfl)
    | free_1x => exact hflP (by cases etL <;> rfl)
  · obtain ⟨ctx0, hEctx0, hcls0⟩ := hsub (by omega)
    have hcast_ctx : ∃ ctx : SubStripCtx C (cycShift (numIntervals_pos C) r0 t) 0 (n - 1),
        (∀ j : Fin (n - 1 + 1), ctx.τ j = intConc C (cycShift (numIntervals_pos C) r0 t) j.val) ∧
        (∀ i : Fin (n - 1), ctx.U i = v10Upper C (cycShift (numIntervals_pos C) r0 t) (i.val + 1)) ∧
        EndH3ClsMatches C (cycShift (numIntervals_pos C) r0 t) .m5e n ctx cls := by
      cases etL
      · exact ⟨ctx0, fun j => by simpa [EndKind.subOff] using hEctx0.1 j,
          fun i => by simpa [EndKind.subOff] using hEctx0.2 i, hcls0⟩
      · exact ⟨ctx0, fun j => by simpa [EndKind.subOff] using hEctx0.1 j,
          fun i => by simpa [EndKind.subOff] using hEctx0.2 i, hcls0⟩
    obtain ⟨ctx, hτ, hU, hcls⟩ := hcast_ctx
    exact ⟨ctx, hτ, hU, fun p2 o12 hF => (c01sub_tgt ctx hn5 hn25 hF etL _).2.2 cls hcls hc⟩

end Clean01EndWrap
-- DirectClean lines 2740–2744
section EndASub

open Erdos1066.Lower19_72.CertRuleEndA

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X} {r : Fin (numIntervals C)}
-- DirectClean lines 2755–2770
lemma em1_out_noneRB {nodeGeom : ℕ → GeomBlockSpec} {I em : Fin (numIntervals C) → ℕ}
    {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    {t eid pid_in pid_out em_in em_out : ℕ} {is_first : Bool}
    (X : G3bRoute.ContextB C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
    (h1 : em_out = 1)
    (hc : endNoneRCids.contains (v10DPCanon (rule.nodes[t]'X.ht)) = true) : False := by
  have hmg := (X.em1_out h1).2.2.2.2.2.2.2
  have hcon : endNoneRCids.contains (V10ExpectedMeta (rule.nodes[t]'X.ht)).canonId = true := hc
  have hrow := meta_all_of_rows metaChkEndNoneR_all X.node_lt
  unfold metaChkEndNoneR at hrow
  rw [hcon] at hrow
  simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at hrow
  rw [hrow] at hmg
  generalize (V10ExpectedMeta (I (cycNext (numIntervals_pos C)
    (cycShift (numIntervals_pos C) r0 t)))).flL.tag = tg at hmg
  cases tg <;> simp [V10FlankMeta.tag, FlankTagV9.mergeable] at hmg
-- DirectClean lines 3098–3098
end EndASub
-- DirectClean lines 3310–3313
variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
  {nodeGeom : ℕ → GeomBlockSpec} {I em : Fin (numIntervals C) → ℕ}
  {r0 : Fin (numIntervals C)} {rule : RuleSpec}
  {t eid pid_in pid_out em_in em_out : ℕ} {is_first : Bool}
-- DirectClean lines 3339–3902
section EndAStep

open Erdos1066.Lower19_72.CertRuleEndA

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
  {nodeGeom : ℕ → GeomBlockSpec} {I em : Fin (numIntervals C) → ℕ}
  {r0 : Fin (numIntervals C)} {rule : RuleSpec}
  {t eid pid_in pid_out em_in em_out : ℕ} {is_first : Bool}

/-- Family 3, end-defect nodes `A5` (`et0 = true`) / `Ant` (`et0 = false`), `D = n`. -/
theorem step_endA_aB
    (X : G3bRoute.ContextB C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
    {et0 : Bool}
    (hfam : IntervalNodeFamily C (cycShift (numIntervals_pos C) r0 t)
      (if et0 then EndKind.a5 else EndKind.ant).familyTag)
    (hT : intTEff C (cycShift (numIntervals_pos C) r0 t) < ((1200 : ℤ) : ℝ) * ddeg)
    (hkind : (if et0 then endA_isA5Cid (v10DPCanon (rule.nodes[t]'X.ht))
      else endA_isAntCid (v10DPCanon (rule.nodes[t]'X.ht))) = true)
    (hn : (intLen C (cycShift (numIntervals_pos C) r0 t) = 3 ∧
        endA_isD3ACid (v10DPCanon (rule.nodes[t]'X.ht)) = true) ∨
      (7 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) ∧
        intLen C (cycShift (numIntervals_pos C) r0 t) ≤ 27 ∧
        endA_isMultiCid (v10DPCanon (rule.nodes[t]'X.ht)) = true))
    (hrf : em_out = 1 → 7 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) →
      RFreeAt C (cycShift (numIntervals_pos C) r0 t)
        (intLen C (cycShift (numIntervals_pos C) r0 t) - 3))
    (htgt : 7 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) →
      ∃ ctx : SubStripCtx C (cycShift (numIntervals_pos C) r0 t) 1
          (intLen C (cycShift (numIntervals_pos C) r0 t) - 3),
        (∀ j : Fin (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 + 1),
          ctx.τ j = intConc C (cycShift (numIntervals_pos C) r0 t) (1 + j.val)) ∧
        (∀ i : Fin (intLen C (cycShift (numIntervals_pos C) r0 t) - 3),
          ctx.U i = v10Upper C (cycShift (numIntervals_pos C) r0 t) (1 + i.val + 1)) ∧
        ∀ p2, ctx.subConc 0 (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 + 1) < 600 * ddeg →
          EndASubFinal ctx p2 →
          endA_gidOf (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 - 1)
            (frozenNormalize 1
              (ctx.subRawState (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 - 1))) p2 ∈
            endA_tgtNodes.get (v10DPCanon (rule.nodes[t]'X.ht))) :
    StepGoal C nodeGeom r0 rule t pid_in pid_out em_in em_out := by
  intro F hcov hP hinv
  have hd := ddeg_pos
  have hek_or : (if et0 then EndKind.a5 else EndKind.ant) = .a5 ∨
      (if et0 then EndKind.a5 else EndKind.ant) = .ant := by cases et0 <;> simp
  have ht0_eq : (if et0 then EndKind.a5 else EndKind.ant).t0 = et0 := by cases et0 <;> rfl
  obtain ⟨hD3, hdeg1, hdeg_clean, htri, hge⟩ := r30_endKind_a5_ant_geom hek_or hfam
  rw [ht0_eq] at hdeg1
  have hnm1 := X.nm1_of_len (by omega)
  have ht0 : (nodeGeom (rule.nodes[t]'X.ht)).t0 = et0 :=
    X.t0_eq hnm1 (by rw [← intVert_zero]; exact endKind_a5_ant_t0 hfam)
  obtain ⟨hDEc, hEt0, hTl, hcid0⟩ := endA_a_cid_kind hkind
  have hhasT := X.hasT_of hcid0 hnm1
  have hnmE : ¬ IsM1Edge C (cycShift (numIntervals_pos C) r0 t) := fun h => by
    have := h.1; omega
  have hnot_m1In := X.not_m1In hnm1 hinv
  rcases hn with ⟨hn3, hd3⟩ | ⟨hn7, hn27, hmulti⟩
  · -- `D = 3`
    rcases hJ : poolGet pid_in with ⟨Jp, tl⟩
    have hJ1 : (poolGet pid_in).1 = Jp := by rw [hJ]
    have hJ2 : (poolGet pid_in).2 = tl := by rw [hJ]
    cases Jp with
    | std P13 =>
      obtain ⟨hem0, hfirst, A, hpo, hle⟩ :=
        endA_edge_d3_std X.heid X.hspec (by rw [hd3]; rfl) hJ
      subst hem0
      rw [hDEc, hEt0] at hle
      simp only [Bool.false_eq_true, ↓reduceIte] at hle
      rw [hTl] at hpo
      rw [X.hfirst] at hle hfirst
      obtain ⟨G, h1, h2, h3⟩ := a5_ant_v10_v2 X.hg X.hcf X.ht hnm1 hhasT et0 ht0 hD3 hdeg1
        hdeg_clean htri hcov hP hinv hnot_m1In
        (fun _ _ => hfirst.imp id (fun hf => beq_iff_eq.mp hf)) A (em_out := 0)
        (pid_out := pid_out) (by decide) false
        (fun _ P13' hJp => by
          have e := hJ1.symm.trans hJp
          cases e
          rw [hJ2]
          exact ⟨rfl, hle⟩)
        (fun _ P14 hJp => by rw [hJ1] at hJp; cases hJp)
        (fun h4 => absurd h4 (by omega))
      have hpo1 : (poolGet pid_out).1 = .std A := by rw [hpo]
      have hpo2 : (poolGet pid_out).2 = true := by rw [hpo]
      exact ⟨.std G, by rw [hpo2]; exact h1, by rw [hpo1]; exact h2, h3⟩
    | m1 P14 =>
      obtain ⟨hem0, A, hpo, hle⟩ := endA_edge_d3_m1 X.heid X.hspec (by rw [hd3]; rfl) hJ
      subst hem0
      rw [hDEc, hEt0] at hle
      simp only [Bool.false_eq_true, ↓reduceIte] at hle
      rw [hTl] at hpo
      obtain ⟨G, h1, h2, h3⟩ := a5_ant_v10_v2 X.hg X.hcf X.ht hnm1 hhasT et0 ht0 hD3 hdeg1
        hdeg_clean htri hcov hP hinv hnot_m1In
        (fun P13' hJp => by rw [hJ1] at hJp; cases hJp) A (em_out := 0)
        (pid_out := pid_out) (by decide) false
        (fun _ P13' hJp => by rw [hJ1] at hJp; cases hJp)
        (fun _ P14' hJp => by
          have e := hJ1.symm.trans hJp
          cases e
          exact ⟨rfl, hle⟩)
        (fun h4 => absurd h4 (by omega))
      have hpo1 : (poolGet pid_out).1 = .std A := by rw [hpo]
      have hpo2 : (poolGet pid_out).2 = true := by rw [hpo]
      exact ⟨.std G, by rw [hpo2]; exact h1, by rw [hpo1]; exact h2, h3⟩
  · -- `D ≥ 7`
    obtain ⟨hiid, hpin, hem, hfirst, het0c, hemin, ⟨A, hpo⟩, hemout, hall⟩ :=
      endA_edge_multi_sound X.heid X.hspec hmulti
    rw [hDEc] at hemout
    simp only [Bool.false_eq_true, ↓reduceIte] at hemout
    rw [hEt0] at het0c
    rw [hTl] at hpo
    obtain ⟨ctx, hτ, hU, htgt'⟩ := htgt hn7
    have hsmall : ctx.subConc 0 (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 + 1) <
        600 * ddeg := by
      have hcc := r30_subConc_le_cleanConc ctx (by omega) hτ
        (fun j => ⟨hdeg_clean (1 + j.val + 1) (by omega) (by omega),
          htri (1 + j.val + 1) (by omega) (by omega), htri (1 + j.val) (by omega) (by omega)⟩)
      push_cast at hT; linarith
    have hne1L := r30_sub_colState_zero_ne_st1L ctx (by omega)
    have hne3 := ctx.sub_colState_ne_st3 hsmall 0
    have hg0 : endA_gidOf 0 (frozenInit (ctx.subColState 0)) false < endA_NG := by
      rcases hJ : poolGet pid_in with ⟨Jp, tl⟩
      cases Jp with
      | std P13 => exact (endA_init_std hiid (hpin.symm ▸ hJ) _ hne1L hne3).1
      | m1 P14 => exact (endA_init_m1 hiid (hpin.symm ▸ hJ) _ hne1L hne3).1
    obtain ⟨ctrl, p2, hc0, hstep, hcL, hF⟩ :=
      endA_sub_run ctx hsmall (by omega) (by omega) hg0 (endA_edgeIid.get eid)
    have hmem := htgt' p2 hsmall hF
    have hltL := hF.1
    have hinvF := hF.2.1
    have hex := hall _ hmem hltL
    obtain ⟨hk_eq, hs_eq, _⟩ := endA_decode_state hltL (by omega) hinvF.1 hinvF.2.1 hinvF.2.2.1
      hinvF.2.2.2
    dsimp only at hex
    rw [← hs_eq, ← hk_eq] at hex
    have hpo1 : (poolGet pid_out).1 = .std A := by rw [hpo]
    have hpo2 : (poolGet pid_out).2 = true := by rw [hpo]
    have hstd13 : poolGetStd13 pid_out = A := by unfold poolGetStd13; rw [hpo]
    rw [hstd13, decide_eq_true (by omega :
      1 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) - 3 - 1)] at hex
    have e := r30_frozenNormalize_fields 1
      (ctx.subRawState (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 - 1))
    have hem_in' : ∀ P13 : List DP13, (poolGet pid_in).1 = JuncPool.std P13 → em_in ≠ 1 ∨ t = 0 := by
      intro P13 hJp
      have h := hemin P13 (poolGet pid_in).2 (by rw [← hJp])
      rw [X.hfirst] at h
      exact h.imp id (fun hf => beq_iff_eq.mp hf)
    have hinit_std : ∀ P13 : List DP13, (poolGet pid_in).1 = .std P13 →
        poolLeBool DP10.leBool ((endA_table (endA_edgeIid.get eid)).poolAt (ctrl 0))
          (poolInitRunFromFrontier et0 false (ctx.subColState 0).hasL (ctx.subColState 0).qExt
            (poolStepPlain13 1 et0 (poolGet pid_in).2 ((poolGet pid_in).2 && et0)
              (poolPrepNonM1 (poolGet pid_in).2 et0 (t == 0) em_in P13))) = true := by
      intro P13 hJp
      have hpin' : poolGet (endA_inpPin.get (endA_edgeIid.get eid)) =
          (.std P13, (poolGet pid_in).2) := by rw [hpin, ← hJp]
      have h := (endA_init_std hiid hpin' _ hne1L hne3).2
      rw [het0c, hem, hfirst, X.hfirst] at h
      rw [hc0]; exact h
    have hinit_m1 : ∀ P14, (poolGet pid_in).1 = JuncPool.m1 P14 →
        poolLeBool DP10.leBool ((endA_table (endA_edgeIid.get eid)).poolAt (ctrl 0))
          (poolInitRunFromFrontier et0 false (ctx.subColState 0).hasL (ctx.subColState 0).qExt
            (if et0 then poolStepA5FromM1 P14
              else poolStepPlain13 1 false false false
                (DPEval.poolChargeXp13 1 (poolCloseM1NonTri P14)))) = true := by
      intro P14 hJp
      have hpin' : poolGet (endA_inpPin.get (endA_edgeIid.get eid)) =
          (.m1 P14, (poolGet pid_in).2) := by rw [hpin, ← hJp]
      have h := (endA_init_m1 hiid hpin' _ hne1L hne3).2
      rw [het0c] at h
      rw [hc0]; exact h
    have hnotDE : ∀ eo, endA_cidKind (v10DPCanon (rule.nodes[t]'X.ht)) eo =
        if eo == 2 then 2 else if eo == 1 then 1 else 0 := by
      intro eo; unfold endA_cidKind; rw [hDEc]; rfl
    rcases (by omega : em_out = 0 ∨ em_out = 1 ∨ em_out = 2) with h0 | h1 | h2
    · subst h0
      rw [hnotDE] at hex
      have hexU : poolLeBool DP13.leBool A
          (poolExtractRunToFrontier true
            (ctx.subRawState (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 - 1)).prevPrev.hasR
            (ctx.subRawState (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 - 1)).prev.hasR
            (ctx.subRawState (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 - 1)).prev.hasL
            (ctx.subRawState (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 - 1)).merged
            false false 0
            ((endA_table (endA_edgeIid.get eid)).poolAt
              (endA_gidOf (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 - 1)
                (frozenNormalize 1
                  (ctx.subRawState (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 - 1)))
                p2))) = true := by
        rw [← e.1, ← e.2.1, ← e.2.2.1]; exact hex
      obtain ⟨G, g1, g2, g3⟩ := a5_ant_v10_v2 X.hg X.hcf X.ht hnm1 hhasT et0 ht0 hD3 hdeg1
        hdeg_clean htri hcov hP hinv hnot_m1In hem_in' A (em_out := 0)
        (pid_out := pid_out) (by decide) false
        (fun h3 => absurd h3 (by omega)) (fun h3 => absurd h3 (by omega))
        (fun _ => ⟨ctx, endA_table (endA_edgeIid.get eid), ctrl, hsmall, hU, endA_closedOK _,
          hinit_std, hinit_m1, hstep, fun _ => Or.inl rfl, fun h => absurd h (by decide), by
            rw [decide_eq_true (by omega :
              2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) - 3), hcL]
            exact hexU⟩)
      exact ⟨.std G, by rw [hpo2]; exact g1, by rw [hpo1]; exact g2, g3⟩
    · subst h1
      rw [hnotDE] at hex
      have hexU : poolLeBool DP13.leBool A
          (poolExtractRunToFrontier true
            (ctx.subRawState (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 - 1)).prevPrev.hasR
            (ctx.subRawState (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 - 1)).prev.hasR
            (ctx.subRawState (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 - 1)).prev.hasL
            (ctx.subRawState (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 - 1)).merged
            false true 0
            ((endA_table (endA_edgeIid.get eid)).poolAt
              (endA_gidOf (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 - 1)
                (frozenNormalize 1
                  (ctx.subRawState (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 - 1)))
                p2))) = true := by
        rw [← e.1, ← e.2.1, ← e.2.2.1]; exact hex
      obtain ⟨_, _, _, hTJ, hCl, hClN, ⟨w, hw⟩, _⟩ := X.em1_out rfl
      have hRF := hrf rfl hn7
      have hUeq : v10Upper C (cycShift (numIntervals_pos C) r0 t)
          (intLen C (cycShift (numIntervals_pos C) r0 t) - 2) =
          apexUpper C (cycShift (numIntervals_pos C) r0 t)
            (intLen C (cycShift (numIntervals_pos C) r0 t) - 3) := by
        rw [← v10Upper_succ]; congr 1; omega
      have hle2 : (v10Upper C (cycShift (numIntervals_pos C) r0 t)
          (intLen C (cycShift (numIntervals_pos C) r0 t) - 2)).card ≤ 2 := by
        have h := ctx.sub_col_card_le_two hsmall
          ⟨intLen C (cycShift (numIntervals_pos C) r0 t) - 3 - 1, by omega⟩
        rw [hU] at h
        have hidx : 1 + (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 - 1) + 1 =
            intLen C (cycShift (numIntervals_pos C) r0 t) - 2 := by omega
        dsimp only at h; rwa [hidx] at h
      have hge2 : 2 ≤ (v10Upper C (cycShift (numIntervals_pos C) r0 t)
          (intLen C (cycShift (numIntervals_pos C) r0 t) - 2)).card := by
        rw [hUeq]; exact hRF.2.2.2
      obtain ⟨G, g1, g2, g3⟩ := a5_ant_v10_v2 X.hg X.hcf X.ht hnm1 hhasT et0 ht0 hD3 hdeg1
        hdeg_clean htri hcov hP hinv hnot_m1In hem_in' A (em_out := 1)
        (pid_out := pid_out) (by decide) true
        (fun h3 => absurd h3 (by omega)) (fun h3 => absurd h3 (by omega))
        (fun _ => ⟨ctx, endA_table (endA_edgeIid.get eid), ctrl, hsmall, hU, endA_closedOK _,
          hinit_std, hinit_m1, hstep, fun h => absurd rfl h,
          fun _ _ _ sm _ => ⟨by omega, hCl, hTJ, hClN, w,
            by rw [hUeq]; exact (Finset.mem_inter.mp hw).1, (Finset.mem_inter.mp hw).2⟩, by
            rw [decide_eq_true (by omega :
              2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) - 3), hcL]
            exact hexU⟩)
      exact ⟨.std G, by rw [hpo2]; exact g1, by rw [hpo1]; exact g2, g3⟩
    · subst h2
      rw [hnotDE] at hex
      have hexU : poolLeBool DP13.leBool A
          (poolExtractRunToM1In true
            (ctx.subRawState (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 - 1)).prevPrev.hasR
            (ctx.subRawState (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 - 1)).prev.hasR
            (ctx.subRawState (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 - 1)).prev.hasL
            (ctx.subRawState (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 - 1)).merged
            false
            ((endA_table (endA_edgeIid.get eid)).poolAt
              (endA_gidOf (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 - 1)
                (frozenNormalize 1
                  (ctx.subRawState (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 - 1)))
                p2))) = true := by
        rw [← e.1, ← e.2.1, ← e.2.2.1]; exact hex
      obtain ⟨ht1, hm1n, hdl, sOpt, hs1, hs2⟩ := X.em2_out rfl hnmE
      obtain ⟨Fmi, g1, g2, g3⟩ := a5_ant_v10_m1In_v2 X.hg X.hcf X.ht hnm1 hhasT ht1 hm1n hdl et0
        ht0 (by omega) hdeg1 hdeg_clean htri hcov hP hinv hnot_m1In hem_in' ctx hsmall hU
        (endA_table (endA_edgeIid.get eid)) (endA_closedOK _) ctrl hinit_std hinit_m1
        (fun k hk => hstep k (by omega))
        (corner_qB_of_em2_sub (by omega) ctx hsmall hτ hU sOpt hs2 hs1) A (pid_out := pid_out)
        (by
          rw [decide_eq_true (by omega :
            2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) - 3), hcL]
          exact hexU)
      exact ⟨.m1In Fmi, by rw [hpo2]; exact g1, by rw [hpo1]; exact g2, g3⟩


/-- Family 3, `endH2` nodes of kind `A5` / `Ant`. -/
theorem step_endH2_aB
    (X : G3bRoute.ContextB C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
    {et0 fl : Bool} {n : ℕ}
    (hc : endH2Canon (if et0 then EndKind.a5 else EndKind.ant) fl n = some (v10DPCanon (rule.nodes[t]'X.ht)))
    (hfam : IntervalNodeFamily C (cycShift (numIntervals_pos C) r0 t) (if et0 then EndKind.a5 else EndKind.ant).familyTag)
    (hD : intLen C (cycShift (numIntervals_pos C) r0 t) = (if et0 then EndKind.a5 else EndKind.ant).lenOf n)
    (hT : intTEff C (cycShift (numIntervals_pos C) r0 t) < ((900 : ℤ) : ℝ) * ddeg)
    (hsub : EndH2Matches C (cycShift (numIntervals_pos C) r0 t) (if et0 then EndKind.a5 else EndKind.ant) fl n)
    (hfr : (if et0 then EndKind.a5 else EndKind.ant).h2FlR fl = .plain → RFreeAt C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t) - 3)) :
    StepGoal C nodeGeom r0 rule t pid_in pid_out em_in em_out := by
  have hd := ddeg_pos
  obtain ⟨hkind, hn⟩ := endH2Canon_facts_a hc
  have hlen_eq : (if et0 then EndKind.a5 else EndKind.ant).lenOf n = n := by cases et0 <;> rfl
  have hD_n := hD.trans hlen_eq
  subst hD_n
  refine step_endA_aB X hfam (by push_cast at hT ⊢; linarith) hkind
    (hn.imp id (fun h => ⟨h.1, h.2.1, h.2.2.1⟩)) (fun _ h7 => ?_) (fun h7 => ?_)
  · rcases hn with ⟨h3, _⟩ | ⟨_, _, _, hflT⟩
    · omega
    · exact hfr (by rw [hflT]; cases et0 <;> rfl)
  · have hn27 : intLen C (cycShift (numIntervals_pos C) r0 t) ≤ 27 := by rcases hn with ⟨h1, _⟩ | ⟨_, h, _⟩ <;> omega
    obtain ⟨ctx0, hEctx0, htot0', hfl0'⟩ := hsub.2 (by omega)
    have hcast_ctx : ∃ ctx : SubStripCtx C (cycShift (numIntervals_pos C) r0 t) 1 (intLen C (cycShift (numIntervals_pos C) r0 t) - 3),
        (∀ j : Fin (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 + 1), ctx.τ j = intConc C (cycShift (numIntervals_pos C) r0 t) (1 + j.val)) ∧
        (∀ i : Fin (intLen C (cycShift (numIntervals_pos C) r0 t) - 3), ctx.U i = v10Upper C (cycShift (numIntervals_pos C) r0 t) (1 + i.val + 1)) ∧
        (ctx.subRawState (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 - 1)).total = 0 ∧
        fl = (ctx.subRawState (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 - 1)).rightFree (intLen C (cycShift (numIntervals_pos C) r0 t) - 3) := by
      cases et0 <;> exact ⟨ctx0, hEctx0.1, hEctx0.2, htot0', hfl0'⟩
    obtain ⟨ctx, hτ, hU, htot0, hfl_eq⟩ := hcast_ctx
    exact ⟨ctx, hτ, hU, fun p2 hsm hF =>
      (endA_sub_tgt_a ctx hsm h7 hn27 hF et0 _).1 fl htot0 hfl_eq hc⟩

/-- Family 3, `endH3Set` nodes of kind `A5` / `Ant`. -/
theorem step_endH3Set_aB
    (X : G3bRoute.ContextB C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
    {et0 : Bool} {n : ℕ}
    (hc : endH3SetCanon (if et0 then EndKind.a5 else EndKind.ant) n = some (v10DPCanon (rule.nodes[t]'X.ht)))
    (hfam : IntervalNodeFamily C (cycShift (numIntervals_pos C) r0 t) (if et0 then EndKind.a5 else EndKind.ant).familyTag)
    (hD : intLen C (cycShift (numIntervals_pos C) r0 t) = (if et0 then EndKind.a5 else EndKind.ant).lenOf n)
    (hT : intTEff C (cycShift (numIntervals_pos C) r0 t) < ((1200 : ℤ) : ℝ) * ddeg)
    (hsub : 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) →
      ∃ ctx : SubStripCtx C (cycShift (numIntervals_pos C) r0 t) (if et0 then EndKind.a5 else EndKind.ant).subOff ((if et0 then EndKind.a5 else EndKind.ant).subSz n),
        EndSubCtx C (cycShift (numIntervals_pos C) r0 t) (if et0 then EndKind.a5 else EndKind.ant) n ctx ∧ (ctx.subRawState ((if et0 then EndKind.a5 else EndKind.ant).subSz n - 1)).total ≤ 1) :
    StepGoal C nodeGeom r0 rule t pid_in pid_out em_in em_out := by
  obtain ⟨hkind, hnone, hn⟩ := endH3SetCanon_facts_a hc
  have hlen_eq : (if et0 then EndKind.a5 else EndKind.ant).lenOf n = n := by cases et0 <;> rfl
  have hD_n := hD.trans hlen_eq
  subst hD_n
  refine step_endA_aB X hfam hT hkind hn
    (fun h1 _ => (em1_out_noneRB X h1 hnone).elim) (fun h7 => ?_)
  have hn27 : intLen C (cycShift (numIntervals_pos C) r0 t) ≤ 27 := by rcases hn with ⟨h1, _⟩ | ⟨_, h, _⟩ <;> omega
  obtain ⟨ctx0, hEctx0, _⟩ := hsub (by omega)
  have hcast_ctx : ∃ ctx : SubStripCtx C (cycShift (numIntervals_pos C) r0 t) 1 (intLen C (cycShift (numIntervals_pos C) r0 t) - 3),
      (∀ j : Fin (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 + 1), ctx.τ j = intConc C (cycShift (numIntervals_pos C) r0 t) (1 + j.val)) ∧
      (∀ i : Fin (intLen C (cycShift (numIntervals_pos C) r0 t) - 3), ctx.U i = v10Upper C (cycShift (numIntervals_pos C) r0 t) (1 + i.val + 1)) := by
    cases et0 <;> exact ⟨ctx0, hEctx0.1, hEctx0.2⟩
  obtain ⟨ctx, hτ, hU⟩ := hcast_ctx
  exact ⟨ctx, hτ, hU, fun p2 hsm hF => (endA_sub_tgt_a ctx hsm h7 hn27 hF et0 _).2.1 hc⟩

/-- Family 3, `endH3Cls` nodes of kind `A5` / `Ant`. -/
theorem step_endH3Cls_aB
    (X : G3bRoute.ContextB C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
    {et0 : Bool} {cls : H3Cls} {n : ℕ}
    (hc : endH3ClsCanon (if et0 then EndKind.a5 else EndKind.ant) cls n = some (v10DPCanon (rule.nodes[t]'X.ht)))
    (hfam : IntervalNodeFamily C (cycShift (numIntervals_pos C) r0 t) (if et0 then EndKind.a5 else EndKind.ant).familyTag)
    (hD : intLen C (cycShift (numIntervals_pos C) r0 t) = (if et0 then EndKind.a5 else EndKind.ant).lenOf n)
    (hT : intTEff C (cycShift (numIntervals_pos C) r0 t) < ((1200 : ℤ) : ℝ) * ddeg)
    (hsub : 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) →
      ∃ ctx : SubStripCtx C (cycShift (numIntervals_pos C) r0 t) (if et0 then EndKind.a5 else EndKind.ant).subOff ((if et0 then EndKind.a5 else EndKind.ant).subSz n),
        EndSubCtx C (cycShift (numIntervals_pos C) r0 t) (if et0 then EndKind.a5 else EndKind.ant) n ctx ∧ EndH3ClsMatches C (cycShift (numIntervals_pos C) r0 t) (if et0 then EndKind.a5 else EndKind.ant) n ctx cls)
    (hflP : (if et0 then EndKind.a5 else EndKind.ant).h3FlR cls = .plain → RFreeAt C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t) - 3))
    (hflT : (if et0 then EndKind.a5 else EndKind.ant).h3FlR cls = .twoTau (-265) → 5 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) ∧ H3OneTwoTauR C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t) - 5)) :
    StepGoal C nodeGeom r0 rule t pid_in pid_out em_in em_out := by
  obtain ⟨hkind, hn7, hn27, hmulti, hnone⟩ := endH3ClsCanon_facts_a hc
  have hlen_eq : (if et0 then EndKind.a5 else EndKind.ant).lenOf n = n := by cases et0 <;> rfl
  have hD_n := hD.trans hlen_eq
  subst hD_n
  refine step_endA_aB X hfam hT hkind (Or.inr ⟨hn7, hn27, hmulti⟩)
    (fun h1 _ => ?_) (fun h7 => ?_)
  · cases cls with
    | r0 => exact (em1_out_noneRB X h1 (hnone rfl)).elim
    | tau_bf =>
      have h := (hflT (by cases et0 <;> rfl)).2.1
      have e : intLen C (cycShift (numIntervals_pos C) r0 t) - 5 + 2 = intLen C (cycShift (numIntervals_pos C) r0 t) - 3 := by omega
      rw [e] at h; exact h
    | free_bf => exact hflP (by cases et0 <;> rfl)
    | free_1x => exact hflP (by cases et0 <;> rfl)
  · obtain ⟨ctx0, hEctx0, hcls0⟩ := hsub (by omega)
    have hcast_ctx : ∃ ctx : SubStripCtx C (cycShift (numIntervals_pos C) r0 t) 1 (intLen C (cycShift (numIntervals_pos C) r0 t) - 3),
        (∀ j : Fin (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 + 1), ctx.τ j = intConc C (cycShift (numIntervals_pos C) r0 t) (1 + j.val)) ∧
        (∀ i : Fin (intLen C (cycShift (numIntervals_pos C) r0 t) - 3), ctx.U i = v10Upper C (cycShift (numIntervals_pos C) r0 t) (1 + i.val + 1)) ∧
        EndH3ClsMatches C (cycShift (numIntervals_pos C) r0 t) .a5 (intLen C (cycShift (numIntervals_pos C) r0 t)) ctx cls := by
      cases et0
      · exact ⟨ctx0, hEctx0.1, hEctx0.2, hcls0⟩
      · exact ⟨ctx0, hEctx0.1, hEctx0.2, hcls0⟩
    obtain ⟨ctx, hτ, hU, hcls⟩ := hcast_ctx
    exact ⟨ctx, hτ, hU, fun p2 hsm hF =>
      (endA_sub_tgt_a ctx hsm h7 hn27 hF et0 _).2.2 cls hcls hc⟩

/-- Family 3, double-end nodes (`D = k + 3`, defects at both ends). -/
theorem step_doubleEndB
    (X : G3bRoute.ContextB C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
    {t0 tL : Bool} {k : ℕ}
    (hc : doubleEndCanon t0 tL k = some (v10DPCanon (rule.nodes[t]'X.ht)))
    (hDE : DoubleEnd C (cycShift (numIntervals_pos C) r0 t)) (hD : intLen C (cycShift (numIntervals_pos C) r0 t) = k + 3)
    (hThi : intTEff C (cycShift (numIntervals_pos C) r0 t) < ((1500 : ℤ) : ℝ) * ddeg)
    (hflags : IntervalFlags C (cycShift (numIntervals_pos C) r0 t) false t0 tL) :
    StepGoal C nodeGeom r0 rule t pid_in pid_out em_in em_out := by
  intro F hcov hP hinv
  have hd := ddeg_pos
  obtain ⟨⟨hDEc, hEt0, hTl, hcid0⟩, hk⟩ := doubleEndCanon_facts hc
  have hnm1 := X.nm1_of_len (by omega)
  have ht0 : (nodeGeom (rule.nodes[t]'X.ht)).t0 = t0 := X.t0_eq hnm1 hflags.ht0
  have hhasT := X.hasT_of hcid0 hnm1
  have hnot_m1In := X.not_m1In hnm1 hinv
  have hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card ≤ 4 + (if t0 then 1 else 0) := by
    have ht0_iff : t0 = true ↔ isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) 0) := by
      simpa only [intVert_zero] using hflags.ht0
    rcases hDE.hleft with ⟨ht, h5⟩ | ⟨hnt, h4⟩
    · rw [ht0_iff.mpr ht]; change (unitNbs M.X (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) 1))).card ≤ 5; omega
    · have hf : t0 = false := by cases ht : t0; rfl; exact absurd (ht0_iff.mp ht) hnt
      rw [hf]; change (unitNbs M.X (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) 1))).card ≤ 4; omega
  have hdeg_clean : ∀ j, 2 ≤ j → j + 1 < intLen C (cycShift (numIntervals_pos C) r0 t) → (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4 :=
    fun j hj1 hj2 => hDE.hdeg j hj1 (by omega)
  have htri : ∀ j, 1 ≤ j → j + 1 < intLen C (cycShift (numIntervals_pos C) r0 t) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j) :=
    fun j hj1 hj2 => hDE.htri j hj1 (by omega)
  have hdefect : EndDefectAt C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t) - 1) := by
    rcases hDE.hright with ⟨ht, h5⟩ | ⟨_, h4⟩
    · exact Or.inr ⟨ht, Nat.le_of_eq h5⟩
    · exact Or.inl (Nat.le_of_eq h4)
  have hetL : tL = true ↔ isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t) - 1)) := by
    rw [← intLastEdge_eq]; exact hflags.htL
  rcases hk with ⟨hk0, hK0⟩ | ⟨hk2, hk22, hmulti⟩
  · -- `k = 0`, `D = 3`
    subst hk0
    rcases hJ : poolGet pid_in with ⟨Jp, tl⟩
    have hJ1 : (poolGet pid_in).1 = Jp := by rw [hJ]
    have hJ2 : (poolGet pid_in).2 = tl := by rw [hJ]
    cases Jp with
    | std P13 =>
      obtain ⟨hem0, hfirst, A, hpo, hle⟩ :=
        endA_edge_d3_std X.heid X.hspec (by rw [hK0, Bool.or_true]) hJ
      subst hem0
      rw [hDEc, hEt0, hTl] at hle
      simp only [↓reduceIte] at hle
      rw [hTl] at hpo
      rw [X.hfirst] at hle hfirst
      obtain ⟨G, h1, h2, h3⟩ := double_defect_v10_v2 X.hg X.hcf X.ht hnm1 hhasT t0 tL ht0
        (by omega) (by omega) hdeg1 hdeg_clean htri hdefect hetL hcov hP hinv hnot_m1In
        (fun _ _ => hfirst.imp id (fun hf => beq_iff_eq.mp hf)) A (pid_out := pid_out)
        (fun _ P13' hJp => by
          have e := hJ1.symm.trans hJp
          cases e
          rw [hJ2]
          exact hle)
        (fun _ P14 hJp => by rw [hJ1] at hJp; cases hJp)
        (fun h5 => absurd h5 (by omega))
      have hpo1 : (poolGet pid_out).1 = .std A := by rw [hpo]
      have hpo2 : (poolGet pid_out).2 = tL := by rw [hpo]
      exact ⟨.std G, by rw [hpo2]; exact h1, by rw [hpo1]; exact h2, h3⟩
    | m1 P14 =>
      obtain ⟨hem0, A, hpo, hle⟩ :=
        endA_edge_d3_m1 X.heid X.hspec (by rw [hK0, Bool.or_true]) hJ
      subst hem0
      rw [hDEc, hEt0, hTl] at hle
      simp only [↓reduceIte] at hle
      rw [hTl] at hpo
      obtain ⟨G, h1, h2, h3⟩ := double_defect_v10_v2 X.hg X.hcf X.ht hnm1 hhasT t0 tL ht0
        (by omega) (by omega) hdeg1 hdeg_clean htri hdefect hetL hcov hP hinv hnot_m1In
        (fun P13' hJp => by rw [hJ1] at hJp; cases hJp) A (pid_out := pid_out)
        (fun _ P13' hJp => by rw [hJ1] at hJp; cases hJp)
        (fun _ P14' hJp => by
          have e := hJ1.symm.trans hJp
          cases e
          exact hle)
        (fun h5 => absurd h5 (by omega))
      have hpo1 : (poolGet pid_out).1 = .std A := by rw [hpo]
      have hpo2 : (poolGet pid_out).2 = tL := by rw [hpo]
      exact ⟨.std G, by rw [hpo2]; exact h1, by rw [hpo1]; exact h2, h3⟩
  · -- `k ≥ 2`, `D ≥ 5`
    obtain ⟨hiid, hpin, hem, hfirst, het0c, hemin, ⟨A, hpo⟩, hemout, hall⟩ :=
      endA_edge_multi_sound X.heid X.hspec hmulti
    rw [hDEc] at hemout
    simp only [↓reduceIte] at hemout
    subst hemout
    rw [hEt0] at het0c
    rw [hTl] at hpo
    have hfam := r30_doubleEnd_family_doubleDefect hDE hThi
    have hge := family_intTEff_ge_cleanConc hfam
    have hclean_lt : cleanConc C (cycShift (numIntervals_pos C) r0 t) < (300 : ℝ) * ddeg := by
      simp only [FamilyTag.baseW] at hge; push_cast at hge hThi; linarith
    have hT_le : intTEff C (cycShift (numIntervals_pos C) r0 t) ≤ 5 * Real.pi / 6 := by
      have hpi := pi_div_three_eq_ddeg; push_cast at hThi; linarith
    have hclAt : ∀ j, j ≤ intLen C (cycShift (numIntervals_pos C) r0 t) - 4 → CleanAt C (cycShift (numIntervals_pos C) r0 t) (1 + j) := fun j hj =>
      ⟨hdeg_clean (1 + j + 1) (by omega) (by omega), htri (1 + j + 1) (by omega) (by omega),
        htri (1 + j) (by omega) (by omega)⟩
    obtain ⟨ctx, hτ, hU⟩ : ∃ ctx : SubStripCtx C (cycShift (numIntervals_pos C) r0 t) 1 (intLen C (cycShift (numIntervals_pos C) r0 t) - 4),
        (∀ j : Fin (intLen C (cycShift (numIntervals_pos C) r0 t) - 4 + 1), ctx.τ j = intConc C (cycShift (numIntervals_pos C) r0 t) (1 + j.val)) ∧
        (∀ i : Fin (intLen C (cycShift (numIntervals_pos C) r0 t) - 4), ctx.U i = v10Upper C (cycShift (numIntervals_pos C) r0 t) (1 + i.val + 1)) :=
      ⟨SubStripCtx.ofCleanWin hT_le (off := 1) (sz := intLen C (cycShift (numIntervals_pos C) r0 t) - 4) (by omega) hclAt,
        fun _ => rfl, fun _ => rfl⟩
    have hcc : ctx.subConc 0 (intLen C (cycShift (numIntervals_pos C) r0 t) - 4 + 1) ≤ cleanConc C (cycShift (numIntervals_pos C) r0 t) :=
      r30_subConc_le_cleanConc ctx (by omega) hτ (fun j => hclAt j.val (by omega))
    have hsmall : ctx.subConc 0 (intLen C (cycShift (numIntervals_pos C) r0 t) - 4 + 1) < 600 * ddeg := by linarith
    have htot0 : (ctx.subRawState (intLen C (cycShift (numIntervals_pos C) r0 t) - 4 - 1)).total = 0 := by
      have hle1 := ctx.sub_raw_total_le_one hsmall (by omega : intLen C (cycShift (numIntervals_pos C) r0 t) - 4 - 1 < intLen C (cycShift (numIntervals_pos C) r0 t) - 4)
      by_contra hne
      have h1 : (ctx.subRawState (intLen C (cycShift (numIntervals_pos C) r0 t) - 4 - 1)).total = 1 := by omega
      have h300 := (subStrip_subConc_ge_credit hsmall (by omega) h1).1
      linarith
    have hne1L := r30_sub_colState_zero_ne_st1L ctx (by omega)
    have hne3 := ctx.sub_colState_ne_st3 hsmall 0
    have hg0 : endA_gidOf 0 (frozenInit (ctx.subColState 0)) false < endA_NG := by
      rcases hJ : poolGet pid_in with ⟨Jp, tl⟩
      cases Jp with
      | std P13 => exact (endA_init_std hiid (hpin.symm ▸ hJ) _ hne1L hne3).1
      | m1 P14 => exact (endA_init_m1 hiid (hpin.symm ▸ hJ) _ hne1L hne3).1
    obtain ⟨ctrl, p2, hc0, hstep, hcL, hF⟩ :=
      endA_sub_run ctx hsmall (by omega) (by omega) hg0 (endA_edgeIid.get eid)
    have hmem := endA_sub_tgt_de ctx (by omega) (by omega) hF htot0 t0 tL _
      (by rw [show intLen C (cycShift (numIntervals_pos C) r0 t) - 4 + 1 = k by omega]; exact hc)
    have hltL := hF.1
    have hinvF := hF.2.1
    have hex := hall _ hmem hltL
    obtain ⟨hk_eq, hs_eq, _⟩ := endA_decode_state hltL (by omega) hinvF.1 hinvF.2.1 hinvF.2.2.1
      hinvF.2.2.2
    dsimp only at hex
    rw [← hs_eq, ← hk_eq] at hex
    have hpo1 : (poolGet pid_out).1 = .std A := by rw [hpo]
    have hpo2 : (poolGet pid_out).2 = tL := by rw [hpo]
    have hstd13 : poolGetStd13 pid_out = A := by unfold poolGetStd13; rw [hpo]
    have hm2 : decide (1 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) - 4 - 1) = decide (2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) - 4) :=
      decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
    rw [hstd13, hm2] at hex
    have e := r30_frozenNormalize_fields 1 (ctx.subRawState (intLen C (cycShift (numIntervals_pos C) r0 t) - 4 - 1))
    have hem_in' : ∀ P13 : List DP13, (poolGet pid_in).1 = JuncPool.std P13 → em_in ≠ 1 ∨ t = 0 := by
      intro P13 hJp
      have h := hemin P13 (poolGet pid_in).2 (by rw [← hJp])
      rw [X.hfirst] at h
      exact h.imp id (fun hf => beq_iff_eq.mp hf)
    have hinit_std : ∀ P13 : List DP13, (poolGet pid_in).1 = .std P13 →
        poolLeBool DP10.leBool ((endA_table (endA_edgeIid.get eid)).poolAt (ctrl 0))
          (poolInitRunFromFrontier t0 false (ctx.subColState 0).hasL (ctx.subColState 0).qExt
            (poolStepPlain13 1 t0 (poolGet pid_in).2 ((poolGet pid_in).2 && t0)
              (poolPrepNonM1 (poolGet pid_in).2 t0 (t == 0) em_in P13))) = true := by
      intro P13 hJp
      have hpin' : poolGet (endA_inpPin.get (endA_edgeIid.get eid)) =
          (.std P13, (poolGet pid_in).2) := by rw [hpin, ← hJp]
      have h := (endA_init_std hiid hpin' _ hne1L hne3).2
      rw [het0c, hem, hfirst, X.hfirst] at h
      rw [hc0]; exact h
    have hinit_m1 : ∀ P14, (poolGet pid_in).1 = JuncPool.m1 P14 →
        poolLeBool DP10.leBool ((endA_table (endA_edgeIid.get eid)).poolAt (ctrl 0))
          (poolInitRunFromFrontier t0 false (ctx.subColState 0).hasL (ctx.subColState 0).qExt
            (if t0 then poolStepA5FromM1 P14
              else poolStepPlain13 1 false false false
                (DPEval.poolChargeXp13 1 (poolCloseM1NonTri P14)))) = true := by
      intro P14 hJp
      have hpin' : poolGet (endA_inpPin.get (endA_edgeIid.get eid)) =
          (.m1 P14, (poolGet pid_in).2) := by rw [hpin, ← hJp]
      have h := (endA_init_m1 hiid hpin' _ hne1L hne3).2
      rw [het0c] at h
      rw [hc0]; exact h
    have hexU : poolLeBool DP13.leBool A
        (poolStepPlain13 0 tL true false
          (poolExtractRunToFrontier (decide (2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) - 4))
            (ctx.subRawState (intLen C (cycShift (numIntervals_pos C) r0 t) - 4 - 1)).prevPrev.hasR
            (ctx.subRawState (intLen C (cycShift (numIntervals_pos C) r0 t) - 4 - 1)).prev.hasR
            (ctx.subRawState (intLen C (cycShift (numIntervals_pos C) r0 t) - 4 - 1)).prev.hasL
            (ctx.subRawState (intLen C (cycShift (numIntervals_pos C) r0 t) - 4 - 1)).merged
            false false 1
            ((endA_table (endA_edgeIid.get eid)).poolAt
              (endA_gidOf (intLen C (cycShift (numIntervals_pos C) r0 t) - 4 - 1)
                (frozenNormalize 1 (ctx.subRawState (intLen C (cycShift (numIntervals_pos C) r0 t) - 4 - 1))) p2)))) = true := by
      rw [← e.1, ← e.2.1, ← e.2.2.1]
      cases tL
      · have hkind : endA_cidKind (v10DPCanon (rule.nodes[t]'X.ht)) 0 = 4 := by
          unfold endA_cidKind; rw [hDEc, hTl]; rfl
        rw [hkind] at hex; exact hex
      · have hkind : endA_cidKind (v10DPCanon (rule.nodes[t]'X.ht)) 0 = 3 := by
          unfold endA_cidKind; rw [hDEc, hTl]; rfl
        rw [hkind] at hex; exact hex
    obtain ⟨G, g1, g2, g3⟩ := double_defect_v10_v2 X.hg X.hcf X.ht hnm1 hhasT t0 tL ht0
      (by omega) (by omega) hdeg1 hdeg_clean htri hdefect hetL hcov hP hinv hnot_m1In hem_in' A
      (pid_out := pid_out)
      (fun h3 => absurd h3 (by omega)) (fun h3 => absurd h3 (by omega))
      (fun _ => ⟨ctx, endA_table (endA_edgeIid.get eid), ctrl, hsmall, hU, endA_closedOK _,
        hinit_std, hinit_m1, hstep, by rw [hcL]; exact hexU⟩)
    exact ⟨.std G, by rw [hpo2]; exact g1, by rw [hpo1]; exact g2, g3⟩

end EndAStep

end Erdos1066.Lower19_72.OuterClassify
-- Ch2B lines 10–15
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
-- Ch2B lines 29–260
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
open Erdos1066.Lower19_72.DPRun (DP10 State10)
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
open Erdos1066.Lower19_72.CertRuleTails
open Erdos1066.Lower19_72.CertRuleClean01
open Erdos1066.Lower19_72.CertRule
open Erdos1066.Lower19_72.OuterRuleSound


section CleanCtrlStep

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
  {nodeGeom : ℕ → GeomBlockSpec} {I em : Fin (numIntervals C) → ℕ}
  {r0 : Fin (numIntervals C)} {rule : RuleSpec}
  {t eid pid_in pid_out em_in em_out : ℕ} {is_first : Bool}

/-- Generic clean-strip step: a control-table run of the frozen trajectory with dominated
initial pools and dominating exit extraction gives the per-edge V2 step goal. -/
theorem step_clean_ctrlB
    (X : G3bRoute.ContextB C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
    {r : Fin (numIntervals C)} (hr : r = cycShift (numIntervals_pos C) r0 t)
    (hS : CleanStrip C r) (hD3 : 3 ≤ intLen C r)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hcid0 : v10DPCanon (rule.nodes[t]'X.ht) ≠ 0)
    (hlf : em_in = 1 → LFreeAt C r ∧ v10ColState C r 1 = .st2)
    {cap : ℕ} (T : FixPoolTable) (hTok : T.closedOK = true) (ctrl : ℕ → ℕ)
    (hstep : ∀ k < intLen C r - 4, (ctrl k, ctrl (k + 1),
      (v10RawBranch C r k).params (v10EffectiveRawState C r k) (v10ColState C r (k + 2))) ∈ T.edges)
    (hfin : 4 ≤ intLen C r → (ctrl (intLen C r - 4), ctrl (intLen C r - 4 + 1),
      (frozenFinishBranch (v10EffectiveState C r cap (intLen C r - 4))
        (v10RawBranch C r (intLen C r - 4))).params (v10EffectiveState C r cap (intLen C r - 4))
        (effectiveLast (v10ColState C r (intLen C r - 4 + 2)))) ∈ T.edges)
    {A : List DP13} (hpo : poolGet pid_out = (.std A, true))
    (hinit_std : ∀ P13 : List DP13, (poolGet pid_in).1 = .std P13 →
      (intLen C r = 3 → ∃ G0 : List DP10,
        poolLeBool DP10.leBool G0 (poolInitRunFromFrontier (poolGet pid_in).2 (poolGet pid_in).2
          (effectiveLast (effectiveFirst (v10ColState C r 1))).hasL
          (effectiveLast (effectiveFirst (v10ColState C r 1))).qExt
          (poolPrepNonM1 (poolGet pid_in).2 true (t == 0) em_in P13)) = true ∧
        (em_out = 0 → poolLeBool DP13.leBool A (poolExtractRunToFrontier false false
          (effectiveLast (effectiveFirst (v10ColState C r 1))).hasR
          (effectiveLast (effectiveFirst (v10ColState C r 1))).hasL false
          (effectiveLast (effectiveFirst (v10ColState C r 1))).is3 false 0 G0) = true) ∧
        (em_out = 1 → poolLeBool DP13.leBool A (poolExtractRunToFrontier false false
          (effectiveLast (effectiveFirst (v10ColState C r 1))).hasR
          (effectiveLast (effectiveFirst (v10ColState C r 1))).hasL false
          (effectiveLast (effectiveFirst (v10ColState C r 1))).is3 true 0 G0) = true) ∧
        (em_out = 2 → poolLeBool DP13.leBool A (poolExtractRunToM1In false false
          (effectiveLast (effectiveFirst (v10ColState C r 1))).hasR
          (effectiveLast (effectiveFirst (v10ColState C r 1))).hasL false
          (effectiveLast (effectiveFirst (v10ColState C r 1))).is3 G0) = true)) ∧
      (4 ≤ intLen C r → poolLeBool DP10.leBool (T.poolAt (ctrl 0))
        (poolInitRunFromFrontier (poolGet pid_in).2 (poolGet pid_in).2
          (effectiveFirst (v10ColState C r 1)).hasL (effectiveFirst (v10ColState C r 1)).qExt
          (poolPrepNonM1 (poolGet pid_in).2 true (t == 0) em_in P13)) = true))
    (hinit_m1 : ∀ P14 : List DPM1.DP14, (poolGet pid_in).1 = .m1 P14 →
      (intLen C r = 3 → ∃ G0 : List DP10,
        poolLeBool DP10.leBool G0 (poolInitRunFromM1 (decide (em_in = 2))
          (effectiveLast (effectiveFirst (v10ColState C r 1))).hasL
          (decide (v10ColState C r 1 = .st2))
          (effectiveLast (effectiveFirst (v10ColState C r 1))).qExt
          (if v10ColState C r 1 = .st2 then 1 else 2) P14) = true ∧
        (em_out = 0 → poolLeBool DP13.leBool A (poolExtractRunToFrontier false false
          (effectiveLast (effectiveFirst (v10ColState C r 1))).hasR
          (effectiveLast (effectiveFirst (v10ColState C r 1))).hasL false
          (effectiveLast (effectiveFirst (v10ColState C r 1))).is3 false 0 G0) = true) ∧
        (em_out = 1 → poolLeBool DP13.leBool A (poolExtractRunToFrontier false false
          (effectiveLast (effectiveFirst (v10ColState C r 1))).hasR
          (effectiveLast (effectiveFirst (v10ColState C r 1))).hasL false
          (effectiveLast (effectiveFirst (v10ColState C r 1))).is3 true 0 G0) = true) ∧
        (em_out = 2 → poolLeBool DP13.leBool A (poolExtractRunToM1In false false
          (effectiveLast (effectiveFirst (v10ColState C r 1))).hasR
          (effectiveLast (effectiveFirst (v10ColState C r 1))).hasL false
          (effectiveLast (effectiveFirst (v10ColState C r 1))).is3 G0) = true)) ∧
      (4 ≤ intLen C r → poolLeBool DP10.leBool (T.poolAt (ctrl 0))
        (poolInitRunFromM1 (decide (em_in = 2))
          (effectiveFirst (v10ColState C r 1)).hasL (decide (v10ColState C r 1 = .st2))
          (effectiveFirst (v10ColState C r 1)).qExt
          (if v10ColState C r 1 = .st2 then 1 else 2) P14) = true))
    (hexit : 4 ≤ intLen C r →
      let fS := frozenNormalize cap (frozenAdvance (v10EffectiveState C r cap (intLen C r - 4))
        (intLen C r - 4 + 2) (effectiveLast (v10ColState C r (intLen C r - 4 + 2)))
        (frozenFinishBranch (v10EffectiveState C r cap (intLen C r - 4))
          (v10RawBranch C r (intLen C r - 4))))
      (em_out = 0 → poolLeBool DP13.leBool A (poolExtractRunToFrontier true fS.prevPrev.hasR
        fS.prev.hasR fS.prev.hasL fS.merged fS.prev.is3 false 0
        (T.poolAt (ctrl (intLen C r - 4 + 1)))) = true) ∧
      (em_out = 1 → poolLeBool DP13.leBool A (poolExtractRunToFrontier true fS.prevPrev.hasR
        fS.prev.hasR fS.prev.hasL fS.merged fS.prev.is3 true 0
        (T.poolAt (ctrl (intLen C r - 4 + 1)))) = true) ∧
      (em_out = 2 → poolLeBool DP13.leBool A (poolExtractRunToM1In true fS.prevPrev.hasR
        fS.prev.hasR fS.prev.hasL fS.merged fS.prev.is3
        (T.poolAt (ctrl (intLen C r - 4 + 1)))) = true)) :
    StepGoal C nodeGeom r0 rule t pid_in pid_out em_in em_out := by
  subst hr
  intro F hcov hP hinv
  have htri0 : isTriEdge M.X C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) := by
    have := hS.htri 0 (by omega); rwa [intVert_zero] at this
  have hnm1 : (nodeGeom (rule.nodes[t]'X.ht)).isM1 = false := by
    by_contra h
    exact (X.hg.hm1_nt t X.ht (by simpa using h)).2.2 htri0
  have hhasT := X.hasT_of hcid0 hnm1
  have hnmE : ¬ IsM1Edge C (cycShift (numIntervals_pos C) r0 t) := fun h => by
    have := h.1; omega
  have hpo1 : (poolGet pid_out).1 = .std A := by rw [hpo]
  have hpo2 : (poolGet pid_out).2 = true := by rw [hpo]
  have hnot_m1In := X.not_m1In hnm1 hinv
  have hlfree : em_in = 1 → 0 < t →
      LFreeAt C (cycShift (numIntervals_pos C) r0 t) ∧
      v10ColState C (cycShift (numIntervals_pos C) r0 t) 1 = .st2 := fun h1 _ => hlf h1
  have hreal := r30_hReal_le_three_of_lt_1200 hS (by omega) hT
  have hsel_info : ∀ Fm P14, F = JuncFrontier.m1 Fm → (poolGet pid_in).1 = JuncPool.m1 P14 →
      decide (em_in = 2) = true →
      em_in = 2 ∧ (CertRule.poolGet pid_in).1 = .m1 P14 ∧
      IsM1Edge C (cycShift (numIntervals_pos C) r0 (t - 1)) ∧
      OuterM1Credits.m1Delta C (cycShift (numIntervals_pos C) r0 (t - 1)) ≤ Real.pi / 3 ∧
      ∃ sOpt : Option Plane,
        (∀ s, sOpt = some s → s ∈ v10Upper C (cycShift (numIntervals_pos C) r0 t) 1) ∧
        (cornerUpperR_gen C (cycShift (numIntervals_pos C) r0 (t - 1)) \
          (match sOpt with | none => ∅ | some s => {s})).card ≤ 1 := by
    intro Fm P14 _ hJp hsel
    have he2 : em_in = 2 := of_decide_eq_true hsel
    obtain ⟨_, hm, hd, sOpt, hs1, hs2⟩ := X.em2_in he2 hnmE
    refine ⟨he2, hJp, hm, hd, sOpt, fun s hs => ?_, hs2⟩
    rw [v10Upper_succ]; exact (Finset.mem_inter.mp (hs1 s hs)).1
  have hem_le := X.em_out_le
  obtain rfl | rfl | rfl : em_out = 0 ∨ em_out = 1 ∨ em_out = 2 := by omega
  · -- `em_out = 0`
    obtain ⟨F', h1, h2, h3⟩ := clean_v10_exec_ctrl_std_v2G X.hg X.hcf X.ht hnm1 hhasT hcov hP hinv
      hnot_m1In hlfree hS hD3 hreal (cap := cap) (decide (em_in = 2))
      (fun Fm P14 hF hJp hsel => hsel_info Fm P14 hF hJp hsel)
      T hTok ctrl hstep hfin A
      (em_out := 0) (pid_out := pid_out) (by decide) false (fun _ => rfl)
      (fun h => absurd h (by decide))
      (fun Fs P13 _ hJp => ⟨fun h3 => by
          obtain ⟨G0, hG, hE⟩ := (hinit_std P13 hJp).1 h3
          exact ⟨G0, hG, hE.1 rfl⟩, (hinit_std P13 hJp).2⟩)
      (fun Fm P14 _ hJp => ⟨fun h3 => by
          obtain ⟨G0, hG, hE⟩ := (hinit_m1 P14 hJp).1 h3
          exact ⟨G0, hG, hE.1 rfl⟩, (hinit_m1 P14 hJp).2⟩)
      (fun h4 => (hexit h4).1 rfl)
    exact ⟨.std F', by rw [hpo2]; exact h1, by rw [hpo1]; exact h2, h3⟩
  · -- `em_out = 1`
    have hj := X.em1_out rfl
    obtain ⟨F', h1, h2, h3⟩ := clean_v10_exec_ctrl_std_v2G X.hg X.hcf X.ht hnm1 hhasT hcov hP hinv
      hnot_m1In hlfree hS hD3 hreal (cap := cap) (decide (em_in = 2))
      (fun Fm P14 hF hJp hsel => hsel_info Fm P14 hF hJp hsel)
      T hTok ctrl hstep hfin A
      (em_out := 1) (pid_out := pid_out) (by decide) true (fun h => absurd rfl h)
      (fun _ _ u _ => ⟨hj.2.2.2.1, hj.2.2.2.2.2.2.1, hj.2.2.2.2.2.1⟩)
      (fun Fs P13 _ hJp => ⟨fun h3 => by
          obtain ⟨G0, hG, hE⟩ := (hinit_std P13 hJp).1 h3
          exact ⟨G0, hG, hE.2.1 rfl⟩, (hinit_std P13 hJp).2⟩)
      (fun Fm P14 _ hJp => ⟨fun h3 => by
          obtain ⟨G0, hG, hE⟩ := (hinit_m1 P14 hJp).1 h3
          exact ⟨G0, hG, hE.2.1 rfl⟩, (hinit_m1 P14 hJp).2⟩)
      (fun h4 => (hexit h4).2.1 rfl)
    exact ⟨.std F', by rw [hpo2]; exact h1, by rw [hpo1]; exact h2, h3⟩
  · -- `em_out = 2`
    obtain ⟨ht1, hm1n, hdn, sOpt, hs1, hs2⟩ := X.em2_out rfl hnmE
    obtain ⟨F', h1, h2, h3⟩ := clean_v10_exec_ctrl_m1In_v2G X.hg X.hcf X.ht hnm1 hhasT ht1 hm1n hdn
      hcov hP hinv hnot_m1In hlfree hS hD3 hreal (cap := cap) (decide (em_in = 2))
      (fun Fm P14 hF hJp hsel => hsel_info Fm P14 hF hJp hsel)
      T hTok ctrl hstep hfin A
      (pid_out := pid_out) (corner_qB_of_em2 hS (by omega) sOpt hs2 hs1)
      (fun Fs P13 _ hJp => ⟨fun h3 => by
          obtain ⟨G0, hG, hE⟩ := (hinit_std P13 hJp).1 h3
          exact ⟨G0, hG, hE.2.2 rfl⟩, (hinit_std P13 hJp).2⟩)
      (fun Fm P14 _ hJp => ⟨fun h3 => by
          obtain ⟨G0, hG, hE⟩ := (hinit_m1 P14 hJp).1 h3
          exact ⟨G0, hG, hE.2.2 rfl⟩, (hinit_m1 P14 hJp).2⟩)
      (fun h4 => (hexit h4).2.2 rfl)
    exact ⟨.m1In F', by rw [hpo2]; exact h1, by rw [hpo1]; exact h2, h3⟩

end CleanCtrlStep
-- Ch2B lines 732–734
section Ch2BStep

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
-- Ch2B lines 809–931
variable {nodeGeom : ℕ → GeomBlockSpec} {I em : Fin (numIntervals C) → ℕ}
  {r0 : Fin (numIntervals C)} {rule : RuleSpec}
  {t eid pid_in pid_out em_in em_out : ℕ} {is_first : Bool}

/-- **Family 5 (`Ch2B`).** -/
theorem step_ch2BB
    (X : G3bRoute.ContextB C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
    {r : Fin (numIntervals C)} (hr : r = cycShift (numIntervals_pos C) r0 t)
    {lf rf : Bool} {Lm Rm : ℕ}
    (hcid : ch2BCanon lf rf Lm Rm = some (v10DPCanon (rule.nodes[t]'X.ht)))
    (hS : CleanStrip C r) (hD : intLen C r = Lm + Rm + 3)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hcol3 : Col3At C r Lm) (hfirst : ∀ m < Lm, v10ColState C r (m + 1) ≠ .st3)
    (hch2b : Ch2BMatchesV2 C r lf rf Lm Rm)
    (hlfF : lf = true → 2 ≤ Lm ∧ LFreeAt C r) :
    StepGoal C nodeGeom r0 rule t pid_in pid_out em_in em_out := by
  obtain ⟨hisCid, hLm19, hRm19, hRmLim⟩ := ch2BCanon_bounds hcid
  have hcid0 : v10DPCanon (rule.nodes[t]'X.ht) ≠ 0 := by
    intro h0; rw [h0] at hisCid; exact absurd hisCid (by decide)
  have hlf : em_in = 1 → LFreeAt C r ∧ v10ColState C r 1 = .st2 := by
    intro h1
    have hj := (X.em1_in h1).2
    have hlft := ch2B_lf_of_mergeable X.node_lt hcid hj.2.2.2.2.2.2.2
    obtain ⟨hLm2, hLF⟩ := hlfF hlft
    refine ⟨hLF, c01_col_st2_of_card ?_ (hfirst 0 (by omega))⟩
    rw [v10Upper_succ]; exact hLF.2.2
  obtain ⟨hiid, hpin, hem, hfirstE, A, hpo, hall⟩ :=
    CertRuleCh2B.ch2B_edge_sound X.heid X.hspec hisCid
  have hc1 := r30_effectiveFirst_ne_st1L (v10ColState C r 1)
  have hg0 : (if effectiveFirst (v10ColState C r 1) = .st3
        then CertRuleCh2B.ch2B_gidPost 0 0 false false (frozenInit .st3)
        else CertRuleCh2B.ch2B_gidPre 1 (frozenInit (effectiveFirst (v10ColState C r 1)))) <
      CertRuleCh2B.ch2B_NG := by
    rcases hJ : poolGet pid_in with ⟨Jp, tl⟩
    cases Jp with
    | std P13 => exact (CertRuleCh2B.ch2B_init_std hiid (hpin.symm ▸ hJ) _ hc1).1
    | m1 P14 => exact (CertRuleCh2B.ch2B_init_m1 hiid (hpin.symm ▸ hJ) _ hc1).1
  have hinitS : ∀ P13 : List DP13, (poolGet pid_in).1 = .std P13 →
      poolLeBool DP10.leBool ((CertRuleCh2B.ch2B_table (CertRuleCh2B.ch2B_edgeIid.get eid)).poolAt
          (if effectiveFirst (v10ColState C r 1) = .st3
            then CertRuleCh2B.ch2B_gidPost 0 0 false false (frozenInit .st3)
            else CertRuleCh2B.ch2B_gidPre 1 (frozenInit (effectiveFirst (v10ColState C r 1)))))
        (poolInitRunFromFrontier (poolGet pid_in).2 (poolGet pid_in).2
          (effectiveFirst (v10ColState C r 1)).hasL (effectiveFirst (v10ColState C r 1)).qExt
          (poolPrepNonM1 (poolGet pid_in).2 true (t == 0) em_in P13)) = true := by
    intro P13 hJp
    have hpin' : poolGet (CertRuleCh2B.ch2B_inpPin.get (CertRuleCh2B.ch2B_edgeIid.get eid)) =
        (.std P13, (poolGet pid_in).2) := by rw [hpin, ← hJp]
    have h := (CertRuleCh2B.ch2B_init_std hiid hpin' _ hc1).2
    rw [hem, hfirstE, X.hfirst] at h
    exact h
  have hinitM : ∀ P14, (poolGet pid_in).1 = JuncPool.m1 P14 →
      poolLeBool DP10.leBool ((CertRuleCh2B.ch2B_table (CertRuleCh2B.ch2B_edgeIid.get eid)).poolAt
          (if effectiveFirst (v10ColState C r 1) = .st3
            then CertRuleCh2B.ch2B_gidPost 0 0 false false (frozenInit .st3)
            else CertRuleCh2B.ch2B_gidPre 1 (frozenInit (effectiveFirst (v10ColState C r 1)))))
        (poolInitRunFromM1 (decide (em_in = 2))
          (effectiveFirst (v10ColState C r 1)).hasL (decide (v10ColState C r 1 = .st2))
          (effectiveFirst (v10ColState C r 1)).qExt
          (if v10ColState C r 1 = .st2 then 1 else 2) P14) = true := by
    intro P14 hJp
    have hpin' : poolGet (CertRuleCh2B.ch2B_inpPin.get (CertRuleCh2B.ch2B_edgeIid.get eid)) =
        (.m1 P14, (poolGet pid_in).2) := by rw [hpin, ← hJp]
    have h := (CertRuleCh2B.ch2B_init_m1 hiid hpin' _ hc1).2
    rw [hem] at h
    simp only [r30_effectiveFirst_st2_iff] at h
    exact h
  by_cases hD4 : 4 ≤ intLen C r
  · have hch2b' : Ch2BMatches C r lf
        (decide (2 ≤ Rm) && decide (v10ColState C r (intLen C r - 2) = .st2)) Lm Rm :=
      ⟨hch2b.1, hch2b.2.1, hch2b.2.2.1, hch2b.2.2.2.1, rfl⟩
    obtain ⟨T, ctrl, p1x, hTok, hTpool, hc0, hstep, hfin, hcL, hltL, hcntF, hagF, hprevF, hageF⟩ :=
      ch2B_run hS hD hD4 hT hcol3 hfirst hch2b' hLm19 hRm19 hRmLim
        (CertRuleCh2B.ch2B_edgeIid.get eid) hg0
    have hmem := ch2B_tgt_mem hltL hLm19 hRm19 hcntF hagF
      (by rw [decide_eq_decide.mpr hprevF, hageF]; exact hch2b.2.2.2.2) hcid
    have hex := hall _ hmem
    obtain ⟨_, hlmE, hrmE, _, _, hsE⟩ :=
      CertRuleCh2B.ch2B_decode_post hltL hLm19 hRm19 hcntF hagF
    simp only [hlmE, hrmE, ← hsE] at hex
    have hex := hex hltL
    have hm2 : decide (1 ≤ Lm + Rm) = true := decide_eq_true (by omega)
    rw [hm2] at hex
    refine step_clean_ctrlB X hr hS (by omega) hT hcid0 hlf (cap := 2) T hTok ctrl hstep
      (fun _ => hfin) hpo
      (fun P13 hJp => ⟨fun h3 => absurd h3 (by omega), fun _ => by
        rw [hc0, hTpool _ hg0]; exact hinitS P13 hJp⟩)
      (fun P14 hJp => ⟨fun h3 => absurd h3 (by omega), fun _ => by
        rw [hc0, hTpool _ hg0]; exact hinitM P14 hJp⟩)
      (fun _ => ?_)
    rw [hcL, hTpool _ hltL]
    exact hex
  · have hLm0 : Lm = 0 := by omega
    have hRm0 : Rm = 0 := by omega
    subst hLm0; subst hRm0
    have hcol1 : v10ColState C r 1 = .st3 := ch2B_col_st3 hS (by omega) hcol3
    have hlfv : lf = false := by have h := hch2b.2.2.2.1; simpa using h
    have hrfv : rf = false := by have h := hch2b.2.2.2.2; simpa using h
    subst hlfv; subst hrfv
    have hc1e : effectiveFirst (v10ColState C r 1) = .st3 := by rw [hcol1]; rfl
    simp only [hc1e, ↓reduceIte] at hg0 hinitS hinitM
    have hcnt0 : Cap2CntInv (frozenInit .st3) := by simp [frozenInit, V10ColState.is3, Cap2CntInv]
    have hag0 : -1 ≤ (frozenInit V10ColState.st3).age := by simp [frozenInit]
    have hmem := ch2B_tgt_mem hg0 (by omega) (by omega) hcnt0 hag0 (by simp) hcid
    have hex := hall _ hmem
    obtain ⟨_, hlmE, hrmE, _, _, hsE⟩ :=
      CertRuleCh2B.ch2B_decode_post hg0 (by omega) (by omega) hcnt0 hag0
    simp only [hlmE, hrmE, ← hsE] at hex
    have hex := hex hg0
    refine step_clean_ctrlB X hr hS (by omega) hT hcid0 hlf (cap := 2)
      (CertRuleCh2B.ch2B_table (CertRuleCh2B.ch2B_edgeIid.get eid)) (CertRuleCh2B.ch2B_closedOK _)
      (fun _ => 0) (fun k hk => absurd hk (by omega)) (fun h4 => absurd h4 (by omega)) hpo
      (fun P13 hJp => ⟨fun _ => ⟨(CertRuleCh2B.ch2B_table (CertRuleCh2B.ch2B_edgeIid.get eid)).poolAt
          (CertRuleCh2B.ch2B_gidPost 0 0 false false (frozenInit .st3)), ?_, ?_⟩,
        fun h4 => absurd h4 (by omega)⟩)
      (fun P14 hJp => ⟨fun _ => ⟨(CertRuleCh2B.ch2B_table (CertRuleCh2B.ch2B_edgeIid.get eid)).poolAt
          (CertRuleCh2B.ch2B_gidPost 0 0 false false (frozenInit .st3)), ?_, ?_⟩,
        fun h4 => absurd h4 (by omega)⟩)
      (fun h4 => absurd h4 (by omega))
    · rw [hc1e]; exact hinitS P13 hJp
    · rw [hc1e]; exact hex
    · rw [hc1e]; exact hinitM P14 hJp
    · rw [hc1e]; exact hex
-- Ch2B lines 992–994
end Ch2BStep

end Erdos1066.Lower19_72.OuterClassify
-- Ch2A lines 29–92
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
open Erdos1066.Lower19_72.DPRun (DP10 State10)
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
open Erdos1066.Lower19_72.CertRuleTails
open Erdos1066.Lower19_72.CertRuleClean01
open Erdos1066.Lower19_72.CertRule
open Erdos1066.Lower19_72.OuterRuleSound
-- Ch2A lines 1396–1398
section Ch2AStep

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
-- Ch2A lines 1427–1543
variable {nodeGeom : ℕ → GeomBlockSpec} {I em : Fin (numIntervals C) → ℕ}
  {r0 : Fin (numIntervals C)} {rule : RuleSpec}
  {t eid pid_in pid_out em_in em_out : ℕ} {is_first : Bool}

/-- **Family 4 (`Ch2A`).** -/
theorem step_ch2AB
    (X : G3bRoute.ContextB C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
    {r : Fin (numIntervals C)} (hr : r = cycShift (numIntervals_pos C) r0 t)
    {cls : Ch2ACls}
    (hcid : ch2ACanon cls (intLen C r) = some (v10DPCanon (rule.nodes[t]'X.ht)))
    (hS : CleanStrip C r) (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hno3 : ∀ m < intLen C r - 2, v10ColState C r (m + 1) ≠ .st3)
    (htot : (v10RawState C r (intLen C r - 3)).total ≤ 2)
    (hcls : Ch2AClsMatches C r cls) (hnd : Ch2ANoTwoBangDisjoint C r)
    (hlfP : cls.flL = .plain → LFreeAt C r)
    (hl1 : (cls = .L_d2b_1tau ∨ cls = .LR_d2b_TF ∨ cls = .LR_d2b_TT) → L1TauAt C r) :
    StepGoal C nodeGeom r0 rule t pid_in pid_out em_in em_out := by
  obtain ⟨hisCid, hD7, hD42, _⟩ := ch2ACanon_bounds hcid
  have hD4 : 4 ≤ intLen C r := by omega
  have Xc : Ch2ACtx C r cls (v10DPCanon (rule.nodes[t]'X.ht)) :=
    ⟨hS, hD4, hT, hno3, htot, hcls, hnd, hcid⟩
  have hcid0 : v10DPCanon (rule.nodes[t]'X.ht) ≠ 0 := by
    intro h0; rw [h0] at hisCid; exact absurd hisCid (by decide)
  have hlf : em_in = 1 → LFreeAt C r ∧ v10ColState C r 1 = .st2 := by
    intro h1
    have hj := (X.em1_in h1).2
    have hne := ch2A_flL_ne_none X.node_lt hcid hj.2.2.2.2.2.2.2
    have hLF : LFreeAt C r := by
      cases cls <;> first
        | exact absurd rfl hne
        | exact hlfP rfl
        | exact (hl1 (Or.inl rfl)).1
        | exact (hl1 (Or.inr (Or.inl rfl))).1
        | exact (hl1 (Or.inr (Or.inr rfl))).1
    refine ⟨hLF, c01_col_st2_of_card ?_ (hno3 0 (by omega))⟩
    rw [v10Upper_succ]; exact hLF.2.2
  obtain ⟨hiid, hpin, hem, hfirstE, A, hpo, hall⟩ :=
    CertRuleCh2A.ch2A_edge_sound X.heid X.hspec hisCid
  have hc1 := r30_effectiveFirst_ne_st1L (v10ColState C r 1)
  have hc3 := r30_effectiveFirst_ne_st3 (hno3 0 (by omega))
  have hG0 : c2Gid C r 0 = CertRuleCh2A.ch2A_gidOf 0
      (frozenInit (effectiveFirst (v10ColState C r 1))) 0 0 0 false := by
    show CertRuleCh2A.ch2A_gidOf 0 (c2St C r 0) 0 0 0 false = _
    rw [Xc.st0]
  have hg0 : c2Gid C r 0 < CertRuleCh2A.ch2A_NG := by
    rw [hG0]
    rcases hJ : poolGet pid_in with ⟨Jp, tl⟩
    cases Jp with
    | std P13 => exact (CertRuleCh2A.ch2A_init_std hiid (hpin.symm ▸ hJ) _ hc1 hc3).1
    | m1 P14 => exact (CertRuleCh2A.ch2A_init_m1 hiid (hpin.symm ▸ hJ) _ hc1 hc3).1
  have hinitS : ∀ P13 : List DP13, (poolGet pid_in).1 = .std P13 →
      poolLeBool DP10.leBool ((CertRuleCh2A.ch2A_table (CertRuleCh2A.ch2A_edgeIid.get eid)).poolAt
          (c2Gid C r 0))
        (poolInitRunFromFrontier (poolGet pid_in).2 (poolGet pid_in).2
          (effectiveFirst (v10ColState C r 1)).hasL (effectiveFirst (v10ColState C r 1)).qExt
          (poolPrepNonM1 (poolGet pid_in).2 true (t == 0) em_in P13)) = true := by
    intro P13 hJp
    have hpin' : poolGet (CertRuleCh2A.ch2A_inpPin.get (CertRuleCh2A.ch2A_edgeIid.get eid)) =
        (.std P13, (poolGet pid_in).2) := by rw [hpin, ← hJp]
    have h := (CertRuleCh2A.ch2A_init_std hiid hpin' _ hc1 hc3).2
    rw [hem, hfirstE, X.hfirst] at h
    rw [hG0]; exact h
  have hinitM : ∀ P14, (poolGet pid_in).1 = JuncPool.m1 P14 →
      poolLeBool DP10.leBool ((CertRuleCh2A.ch2A_table (CertRuleCh2A.ch2A_edgeIid.get eid)).poolAt
          (c2Gid C r 0))
        (poolInitRunFromM1 (decide (em_in = 2))
          (effectiveFirst (v10ColState C r 1)).hasL (decide (v10ColState C r 1 = .st2))
          (effectiveFirst (v10ColState C r 1)).qExt
          (if v10ColState C r 1 = .st2 then 1 else 2) P14) = true := by
    intro P14 hJp
    have hpin' : poolGet (CertRuleCh2A.ch2A_inpPin.get (CertRuleCh2A.ch2A_edgeIid.get eid)) =
        (.m1 P14, (poolGet pid_in).2) := by rw [hpin, ← hJp]
    have h := (CertRuleCh2A.ch2A_init_m1 hiid hpin' _ hc1 hc3).2
    rw [hem] at h
    simp only [r30_effectiveFirst_st2_iff] at h
    rw [hG0]; exact h
  obtain ⟨T, ctrl, hTok, hTpool, hc0, hedge, hltL, hmem, f1, f2, f3, f4⟩ :=
    Xc.run (CertRuleCh2A.ch2A_edgeIid.get eid) hg0
  have hex := hall _ hmem hltL
  rw [f1, f2, f3, f4] at hex
  have hprev : (c2SF C r).prev = effectiveLast (v10ColState C r (intLen C r - 4 + 2)) := by
    unfold c2SF; rw [(r30_frozenNormalize_fields 2 _).2.1]; rfl
  have his3 : (c2SF C r).prev.is3 = false := by
    rw [hprev]
    have hne := r30_effectiveLast_ne_st3 (hno3 (intLen C r - 4 + 1) (by omega))
    cases hv : effectiveLast (v10ColState C r (intLen C r - 4 + 2)) <;>
      first | rfl | exact absurd hv hne
  refine step_clean_ctrlB X hr hS (by omega) hT hcid0 hlf (cap := 2) T hTok ctrl
    (fun k hk => ?_) (fun _ => ?_) hpo
    (fun P13 hJp => ⟨fun h3 => absurd h3 (by omega), fun _ => by
      rw [hc0, hTpool _ hg0]; exact hinitS P13 hJp⟩)
    (fun P14 hJp => ⟨fun h3 => absurd h3 (by omega), fun _ => by
      rw [hc0, hTpool _ hg0]; exact hinitM P14 hJp⟩)
    (fun _ => ?_)
  · have h := hedge k (by omega)
    rw [c2Br_lt hk, c2St_le (by omega), c2Col_lt hk] at h
    have hp_eq : (v10RawBranch C r k).params (v10EffectiveState C r 2 k) (v10ColState C r (k + 2)) =
        (v10RawBranch C r k).params (v10EffectiveRawState C r k) (v10ColState C r (k + 2)) :=
      r30_frozenNormalize_params 2 _ _ _
    rw [hp_eq] at h; exact h
  · have h := hedge (intLen C r - 4) le_rfl
    rw [c2Br_last, c2St_le le_rfl, c2Col_last] at h; exact h
  · show (em_out = 0 → poolLeBool DP13.leBool A (poolExtractRunToFrontier true
        (c2SF C r).prevPrev.hasR (c2SF C r).prev.hasR (c2SF C r).prev.hasL (c2SF C r).merged
        (c2SF C r).prev.is3 false 0 (T.poolAt (ctrl (intLen C r - 4 + 1)))) = true) ∧
      (em_out = 1 → poolLeBool DP13.leBool A (poolExtractRunToFrontier true
        (c2SF C r).prevPrev.hasR (c2SF C r).prev.hasR (c2SF C r).prev.hasL (c2SF C r).merged
        (c2SF C r).prev.is3 true 0 (T.poolAt (ctrl (intLen C r - 4 + 1)))) = true) ∧
      (em_out = 2 → poolLeBool DP13.leBool A (poolExtractRunToM1In true
        (c2SF C r).prevPrev.hasR (c2SF C r).prev.hasR (c2SF C r).prev.hasL (c2SF C r).merged
        (c2SF C r).prev.is3 (T.poolAt (ctrl (intLen C r - 4 + 1)))) = true)
    rw [his3, hTpool _ hltL]
    exact hex

end Ch2AStep

end Erdos1066.Lower19_72.OuterClassify
-- M5i lines 26–101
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
-- M5i lines 343–856
section M5iStep

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
  {nodeGeom : ℕ → GeomBlockSpec} {I em : Fin (numIntervals C) → ℕ}
  {r0 : Fin (numIntervals C)} {rule : RuleSpec}
  {t eid pid_in pid_out em_in em_out : ℕ} {is_first : Bool}

/-- Common exit of the `m5i` right sub-strip run (all three `em_out` values). -/
theorem m5i_exitB
    (X : G3bRoute.ContextB C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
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
theorem step_m5iB
    (X : G3bRoute.ContextB C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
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
    · rw [hlf_eq, ite_eq_left hL1] at hlft
      exact of_decide_eq_true hlft
    · have hU : ctxL.U ⟨0, by omega⟩ = apexUpper C (cycShift (numIntervals_pos C) r0 t) 0 := by
        have h := hM5.2.2.1 ⟨0, by omega⟩
        dsimp only at h
        rw [h, ite_eq_left (by omega), v10Upper_succ]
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
  have hcL0_1L := r30_sub_colState_zero_ne_st1L ctxL hL4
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
      r30_m5i_hex_pin_flanks hL4 hR4 hD d ctxL hsmallL ctxR hsmallR hM5 hdeg_clean htri hdeg6
    have hhasR_L : (subEffCol ctxL false true (L4 - 1)).hasR = true := by
      rw [← sub_rightSlot_isSome ctxL false true (by omega : L4 - 1 < L4), hRslot]; rfl
    have hhasL_R : (subEffCol ctxR true false 0).hasL = true := by
      rw [← sub_leftSlot_isSome ctxR true false (by omega : 0 < R4), hLslot]; rfl
    have hcR0_ne3 := sub_pinL_col0_ne_st3 ctxR hsmallR
    have hR_init0 := r30_sub_pinL_init_eq ctxR hsmallR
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
        (fun k hk => r30_sub_pinL_transition_cap0 ctxR hsmallR (k := k) hk htR0)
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
      exact m5i_exitB X hnm1 hnmE hL4 hR4 hD d ctxL ctxR hsmallR hM5 hdeg_clean htri true hEsep hWx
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
      have hpin := r30_sub_pinR_last_transition ctxL hsmallL hL2 htL0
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
        rw [ite_eq_left (by omega)]; rfl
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
        rw [ite_eq_left hk]
        by_cases hk2 : k + 1 < L4 - 1
        · have hc_eq : subEffCol ctxL false true (k + 1) = ctxL.subColState (k + 1) := by
            unfold subEffCol; simp [show k + 1 + 1 ≠ L4 by omega]
          rw [ite_eq_left hk2, hc_eq]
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
      have := M.deg_le_six (r30_m5_u5_mem_X d); omega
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
    exact m5i_exitB X hnm1 hnmE hL4 hR4 hD d ctxL ctxR hsmallR hM5 hdeg_clean htri false hEsep hWx
      hRG hWG hown hPG' (fun _ h => by cases h) hcard hpo (subEffRawState_false ctxR (R4 - 1))
      hx0 hx1 hx2

end M5iStep

end Erdos1066.Lower19_72.OuterClassify
-- Mnti lines 27–102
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
-- Mnti lines 291–727
section MntiStep

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
  {nodeGeom : ℕ → GeomBlockSpec} {I em : Fin (numIntervals C) → ℕ}
  {r0 : Fin (numIntervals C)} {rule : RuleSpec}
  {t eid pid_in pid_out em_in em_out : ℕ} {is_first : Bool}

/-- Common exit of the `mnti` right sub-strip run (all three `em_out` values). -/
theorem mnti_exitB
    (X : G3bRoute.ContextB C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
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
theorem step_mntiB
    (X : G3bRoute.ContextB C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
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
    have hcL0_1L := r30_sub_colState_zero_ne_st1L ctxL hL1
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
        rw [h, ite_eq_left (by omega), v10Upper_succ]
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
    exact mnti_exitB X hnm1 hnmE hR1 hD d ctxR hsmallR hRctx
      (hdeg_clean (L4 + 1 + R4 + 1) (by omega) (by omega))
      (htri (L4 + 1 + R4 + 1) (by omega) (by omega)) hEsep hWx hRG hWG hown hPG' hcard hpo
      (subEffRawState_false ctxR (R4 - 1)) hx0 hx1 hx2

end MntiStep

end Erdos1066.Lower19_72.OuterClassify
