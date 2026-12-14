module

public import Erdos1066.Lower19_72_OuterRuleSound_Exits
public import Erdos1066.Lower19_72_OuterRuleSound_EndExec
public import Erdos1066.Lower19_72_OuterRuleSound_ClassGeom
public import Erdos1066.Lower19_72_OuterRuleSound_Tables
import all Erdos1066.Lower19_72_OuterClassify

@[expose] public section

set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Step 5 (families 1–3): per-edge step soundness for `Direct`, `Clean01`, `EndA`

* `StepGoal` / `StepCtx`: the common per-edge obligation under
  `JuncCovV2` / `SoundJuncPoolV2` / `WinInv3V2` and its alignment context.
* `step_direct_m1`, `step_direct_triD1`: family 1 (`Direct`).
* `step_cleanH0`, `step_cleanH1`, end-defect `m5e` / `mnte` steps: family 2 (`Clean01`).
* `A5` / `Ant` / double-end steps: family 3 (`EndA`).
-/

namespace Erdos1066.Lower19_72.OuterRuleSound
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

/-! ## Part A: step framework -/

lemma cycShift_succ_rs {K : ℕ} (hK : 0 < K) (r0 : Fin K) (m : ℕ) :
    cycShift hK r0 (m + 1) = cycNext hK (cycShift hK r0 m) := by
  ext; simp [cycShift, cycNext, Nat.add_assoc]

/-- Row-wise table fact transfer: a Boolean check on all 510 expected rows holds at each node. -/
theorem meta_all_of_rows {P : V10NodeMeta → Bool} (h : v10ExpectedRows.all P = true)
    {n : ℕ} (hn : n < 510) : P (V10ExpectedMeta n) = true := by
  unfold V10ExpectedMeta
  have hlen : n < v10ExpectedRows.length := by rw [v10ExpectedRows_length]; exact hn
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
  exact List.all_eq_true.mp h _ (List.getElem_mem hlen)

/-- Per-edge V2 step goal. -/
def StepGoal {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (nodeGeom : ℕ → GeomBlockSpec) (r0 : Fin (numIntervals C)) (rule : RuleSpec)
    (t pid_in pid_out em_in em_out : ℕ) : Prop :=
  ∀ F : JuncFrontier M,
    JuncCovV2 C (cycShift (numIntervals_pos C) r0 t) (poolGet pid_in).2 F →
    SoundJuncPoolV2 C (cycShift (numIntervals_pos C) r0 t) F (poolGet pid_in).1 →
    WinInv3V2 C nodeGeom r0 rule pid_in em_in t F →
    ∃ F' : JuncFrontier M,
      JuncCovV2 C (cycShift (numIntervals_pos C) r0 (t + 1)) (poolGet pid_out).2 F' ∧
      SoundJuncPoolV2 C (cycShift (numIntervals_pos C) r0 (t + 1)) F' (poolGet pid_out).1 ∧
      WinInv3V2 C nodeGeom r0 rule pid_out em_out (t + 1) F'

/-- Alignment context of one certified edge inside a rule window. -/
structure StepCtx {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (nodeGeom : ℕ → GeomBlockSpec) (I em : Fin (numIntervals C) → ℕ)
    (r0 : Fin (numIntervals C)) (rule : RuleSpec)
    (t eid pid_in pid_out em_in em_out : ℕ) (is_first : Bool) : Prop where
  hg : RuleWindowGeom C nodeGeom r0 rule
  hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
    (winOffExt C r0 rule.la rule.nodes.length)
    (ruleBlocks nodeGeom rule.la rule.ra rule.nodes)
  ht : t < rule.nodes.length
  hfirst : is_first = (t == 0)
  hem_in0 : t = 0 → em_in = 0
  hem_in : 0 < t → em_in = em (cycShift (numIntervals_pos C) r0 (t - 1))
  hem_out : t + 1 < rule.nodes.length → em_out = em (cycShift (numIntervals_pos C) r0 t)
  hem_last : t + 1 = rule.nodes.length → em_out = 0
  hI : ∀ t' (h : t' < rule.nodes.length),
    I (cycShift (numIntervals_pos C) r0 t') = rule.nodes[t']'h
  hfacts : AsgFacts C I em
  hgeomEq : ∀ n < 510, nodeGeom n = (V10ExpectedMeta n).geom
  hla0 : t = 0 → (poolGet pid_in).2 = false → rule.la = 0
  hnosink : ∀ n ∈ rule.nodes, (V10ExpectedMeta n).isSink = false
  heid : eid < E_edges
  hspec : edgeSpec eid =
    some (pid_in, v10DPCanon (rule.nodes[t]'ht), em_in, em_out, is_first, pid_out)

namespace StepCtx

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
  {nodeGeom : ℕ → GeomBlockSpec} {I em : Fin (numIntervals C) → ℕ}
  {r0 : Fin (numIntervals C)} {rule : RuleSpec}
  {t eid pid_in pid_out em_in em_out : ℕ} {is_first : Bool}

lemma sem (X : StepCtx C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first) :
    NodeSemanticsV10V2 C (cycShift (numIntervals_pos C) r0 t) (rule.nodes[t]'X.ht) := by
  have h := X.hfacts.sem (cycShift (numIntervals_pos C) r0 t)
  rwa [X.hI t X.ht] at h

lemma node_lt (X : StepCtx C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first) :
    rule.nodes[t]'X.ht < 510 := X.sem.1

lemma geom_eq (X : StepCtx C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first) :
    nodeGeom (rule.nodes[t]'X.ht) = (V10ExpectedMeta (rule.nodes[t]'X.ht)).geom :=
  X.hgeomEq _ X.node_lt

lemma em_in_le (X : StepCtx C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first) :
    em_in ≤ 2 := by
  rcases Nat.eq_zero_or_pos t with h0 | hpos
  · rw [X.hem_in0 h0]; omega
  · rw [X.hem_in hpos]; exact X.hfacts.em_le _

lemma em_out_le (X : StepCtx C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first) :
    em_out ≤ 2 := by
  by_cases h : t + 1 < rule.nodes.length
  · rw [X.hem_out h]; exact X.hfacts.em_le _
  · rw [X.hem_last (by have := X.ht; omega)]; omega

/-- A nonzero outgoing `em` forces a next node in the window. -/
lemma next_lt_of_em_out (X : StepCtx C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
    (h : em_out ≠ 0) : t + 1 < rule.nodes.length := by
  by_contra hlt
  exact h (X.hem_last (by have := X.ht; omega))

lemma pos_of_em_in (X : StepCtx C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
    (h : em_in ≠ 0) : 0 < t := by
  by_contra hlt
  exact h (X.hem_in0 (by omega))

/-- Outgoing-junction `em = 1` facts. -/
lemma em1_out (X : StepCtx C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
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
lemma em1_in (X : StepCtx C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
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

end StepCtx


/-! ### Table facts and junction lemmas shared by all clean-run families -/

/-- Non-`M1`, non-sink nodes either start with a triangle or have `dMin ≥ 2`. -/
def metaChkNonM1 (m : V10NodeMeta) : Bool :=
  m.isSink || m.isM1 || m.t0 || decide (2 ≤ m.dMin)

theorem metaChkNonM1_all : v10ExpectedRows.all metaChkNonM1 = true := by decide

/-- Every node other than `triD1` and `M1` has `hasT`. -/
def metaChkHasT (m : V10NodeMeta) : Bool :=
  m.hasT || m.canonId == 0 || m.isM1

theorem metaChkHasT_all : v10ExpectedRows.all metaChkHasT = true := by decide

/-- Canon ids of the clean-`h1` classes with no left flank (`r0`, `L_02tau_*`). -/
def h1NoneLCids : List ℕ := [15, 31, 47, 69, 17, 35, 51, 75, 19, 37, 53, 77]

def metaChkH1NoneL (m : V10NodeMeta) : Bool :=
  !(h1NoneLCids.contains m.canonId) || m.flL == .none

theorem metaChkH1NoneL_all : v10ExpectedRows.all metaChkH1NoneL = true := by decide

namespace StepCtx

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
  {nodeGeom : ℕ → GeomBlockSpec} {I em : Fin (numIntervals C) → ℕ}
  {r0 : Fin (numIntervals C)} {rule : RuleSpec}
  {t eid pid_in pid_out em_in em_out : ℕ} {is_first : Bool}

lemma node_lt' (X : StepCtx C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
    {t' : ℕ} (ht' : t' < rule.nodes.length) : rule.nodes[t']'ht' < 510 := by
  have h := X.hfacts.sem (cycShift (numIntervals_pos C) r0 t')
  rw [X.hI t' ht'] at h
  exact h.1

/-- An `M1` edge inside the window carries an `M1` node. -/
lemma isM1_of_edge (X : StepCtx C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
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
lemma hasT_of (X : StepCtx C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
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
lemma em2_out (X : StepCtx C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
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
lemma em2_in (X : StepCtx C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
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
lemma not_m1In (_X : StepCtx C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
    (hnm1 : (nodeGeom (rule.nodes[t]'_X.ht)).isM1 = false) {F : JuncFrontier M}
    (hinv : WinInv3V2 C nodeGeom r0 rule pid_in em_in t F) : ∀ Fmi, F ≠ .m1In Fmi := by
  intro Fmi hF
  obtain ⟨⟨_, hm⟩, _⟩ := hinv.hinv.hm1In Fmi hF
  rw [hnm1] at hm; cases hm

end StepCtx
/-! ## Part B: family 1 (`Direct`) -/

/-- Table facts used by the `Direct` family. -/
def metaChkDirect (m : V10NodeMeta) : Bool :=
  !m.isM1 || (m.canonId == 95 || m.canonId == 251 || m.canonId == 253)

theorem metaChkDirect_all : v10ExpectedRows.all metaChkDirect = true := by decide

/-- Kernel check: an `M1` edge leaving with `em_out = 2` either enters with a left-triangle junction
or is the first edge of the path landing in pool `9`. -/
def chkM1Em2 (eid : Nat) : Bool :=
  match edgeSpec eid with
  | none => true
  | some (pid_in, cid, _, em_out, is_first, pid_out) =>
    if (cid == 95 || cid == 251 || cid == 253) && em_out == 2 then
      (poolGet pid_in).2 || (is_first && pid_out == 9)
    else true

private theorem m1em2_chk_0 : checkRangeAll chkM1Em2 0 100 = true := Eq.refl true
private theorem m1em2_chk_1 : checkRangeAll chkM1Em2 100 100 = true := Eq.refl true
private theorem m1em2_chk_2 : checkRangeAll chkM1Em2 200 100 = true := Eq.refl true
private theorem m1em2_chk_3 : checkRangeAll chkM1Em2 300 100 = true := Eq.refl true
private theorem m1em2_chk_4 : checkRangeAll chkM1Em2 400 100 = true := Eq.refl true
private theorem m1em2_chk_5 : checkRangeAll chkM1Em2 500 100 = true := Eq.refl true
private theorem m1em2_chk_6 : checkRangeAll chkM1Em2 600 100 = true := Eq.refl true
private theorem m1em2_chk_7 : checkRangeAll chkM1Em2 700 100 = true := Eq.refl true
private theorem m1em2_chk_8 : checkRangeAll chkM1Em2 800 100 = true := Eq.refl true
private theorem m1em2_chk_9 : checkRangeAll chkM1Em2 900 100 = true := Eq.refl true
private theorem m1em2_chk_10 : checkRangeAll chkM1Em2 1000 100 = true := Eq.refl true
private theorem m1em2_chk_11 : checkRangeAll chkM1Em2 1100 100 = true := Eq.refl true
private theorem m1em2_chk_12 : checkRangeAll chkM1Em2 1200 100 = true := Eq.refl true
private theorem m1em2_chk_13 : checkRangeAll chkM1Em2 1300 100 = true := Eq.refl true
private theorem m1em2_chk_14 : checkRangeAll chkM1Em2 1400 100 = true := Eq.refl true
private theorem m1em2_chk_15 : checkRangeAll chkM1Em2 1500 100 = true := Eq.refl true
private theorem m1em2_chk_16 : checkRangeAll chkM1Em2 1600 100 = true := Eq.refl true
private theorem m1em2_chk_17 : checkRangeAll chkM1Em2 1700 100 = true := Eq.refl true
private theorem m1em2_chk_18 : checkRangeAll chkM1Em2 1800 100 = true := Eq.refl true
private theorem m1em2_chk_19 : checkRangeAll chkM1Em2 1900 100 = true := Eq.refl true
private theorem m1em2_chk_20 : checkRangeAll chkM1Em2 2000 100 = true := Eq.refl true
private theorem m1em2_chk_21 : checkRangeAll chkM1Em2 2100 100 = true := Eq.refl true
private theorem m1em2_chk_22 : checkRangeAll chkM1Em2 2200 100 = true := Eq.refl true
private theorem m1em2_chk_23 : checkRangeAll chkM1Em2 2300 100 = true := Eq.refl true
private theorem m1em2_chk_24 : checkRangeAll chkM1Em2 2400 100 = true := Eq.refl true
private theorem m1em2_chk_25 : checkRangeAll chkM1Em2 2500 100 = true := Eq.refl true
private theorem m1em2_chk_26 : checkRangeAll chkM1Em2 2600 100 = true := Eq.refl true
private theorem m1em2_chk_27 : checkRangeAll chkM1Em2 2700 100 = true := Eq.refl true
private theorem m1em2_chk_28 : checkRangeAll chkM1Em2 2800 100 = true := Eq.refl true
private theorem m1em2_chk_29 : checkRangeAll chkM1Em2 2900 100 = true := Eq.refl true
private theorem m1em2_chk_30 : checkRangeAll chkM1Em2 3000 100 = true := Eq.refl true
private theorem m1em2_chk_31 : checkRangeAll chkM1Em2 3100 100 = true := Eq.refl true
private theorem m1em2_chk_32 : checkRangeAll chkM1Em2 3200 100 = true := Eq.refl true
private theorem m1em2_chk_33 : checkRangeAll chkM1Em2 3300 100 = true := Eq.refl true
private theorem m1em2_chk_34 : checkRangeAll chkM1Em2 3400 100 = true := Eq.refl true
private theorem m1em2_chk_35 : checkRangeAll chkM1Em2 3500 100 = true := Eq.refl true
private theorem m1em2_chk_36 : checkRangeAll chkM1Em2 3600 100 = true := Eq.refl true
private theorem m1em2_chk_37 : checkRangeAll chkM1Em2 3700 100 = true := Eq.refl true
private theorem m1em2_chk_38 : checkRangeAll chkM1Em2 3800 100 = true := Eq.refl true
private theorem m1em2_chk_39 : checkRangeAll chkM1Em2 3900 100 = true := Eq.refl true
private theorem m1em2_chk_40 : checkRangeAll chkM1Em2 4000 100 = true := Eq.refl true
private theorem m1em2_chk_41 : checkRangeAll chkM1Em2 4100 100 = true := Eq.refl true
private theorem m1em2_chk_42 : checkRangeAll chkM1Em2 4200 100 = true := Eq.refl true
private theorem m1em2_chk_43 : checkRangeAll chkM1Em2 4300 100 = true := Eq.refl true
private theorem m1em2_chk_44 : checkRangeAll chkM1Em2 4400 100 = true := Eq.refl true
private theorem m1em2_chk_45 : checkRangeAll chkM1Em2 4500 34 = true := Eq.refl true

theorem chkM1Em2_all {eid : Nat} (hlt : eid < E_edges) : chkM1Em2 eid = true := by
  by_cases h0 : eid < 100; · exact checkRangeAll_sound m1em2_chk_0 (by omega) h0
  by_cases h1 : eid < 200; · exact checkRangeAll_sound m1em2_chk_1 (by omega) h1
  by_cases h2 : eid < 300; · exact checkRangeAll_sound m1em2_chk_2 (by omega) h2
  by_cases h3 : eid < 400; · exact checkRangeAll_sound m1em2_chk_3 (by omega) h3
  by_cases h4 : eid < 500; · exact checkRangeAll_sound m1em2_chk_4 (by omega) h4
  by_cases h5 : eid < 600; · exact checkRangeAll_sound m1em2_chk_5 (by omega) h5
  by_cases h6 : eid < 700; · exact checkRangeAll_sound m1em2_chk_6 (by omega) h6
  by_cases h7 : eid < 800; · exact checkRangeAll_sound m1em2_chk_7 (by omega) h7
  by_cases h8 : eid < 900; · exact checkRangeAll_sound m1em2_chk_8 (by omega) h8
  by_cases h9 : eid < 1000; · exact checkRangeAll_sound m1em2_chk_9 (by omega) h9
  by_cases h10 : eid < 1100; · exact checkRangeAll_sound m1em2_chk_10 (by omega) h10
  by_cases h11 : eid < 1200; · exact checkRangeAll_sound m1em2_chk_11 (by omega) h11
  by_cases h12 : eid < 1300; · exact checkRangeAll_sound m1em2_chk_12 (by omega) h12
  by_cases h13 : eid < 1400; · exact checkRangeAll_sound m1em2_chk_13 (by omega) h13
  by_cases h14 : eid < 1500; · exact checkRangeAll_sound m1em2_chk_14 (by omega) h14
  by_cases h15 : eid < 1600; · exact checkRangeAll_sound m1em2_chk_15 (by omega) h15
  by_cases h16 : eid < 1700; · exact checkRangeAll_sound m1em2_chk_16 (by omega) h16
  by_cases h17 : eid < 1800; · exact checkRangeAll_sound m1em2_chk_17 (by omega) h17
  by_cases h18 : eid < 1900; · exact checkRangeAll_sound m1em2_chk_18 (by omega) h18
  by_cases h19 : eid < 2000; · exact checkRangeAll_sound m1em2_chk_19 (by omega) h19
  by_cases h20 : eid < 2100; · exact checkRangeAll_sound m1em2_chk_20 (by omega) h20
  by_cases h21 : eid < 2200; · exact checkRangeAll_sound m1em2_chk_21 (by omega) h21
  by_cases h22 : eid < 2300; · exact checkRangeAll_sound m1em2_chk_22 (by omega) h22
  by_cases h23 : eid < 2400; · exact checkRangeAll_sound m1em2_chk_23 (by omega) h23
  by_cases h24 : eid < 2500; · exact checkRangeAll_sound m1em2_chk_24 (by omega) h24
  by_cases h25 : eid < 2600; · exact checkRangeAll_sound m1em2_chk_25 (by omega) h25
  by_cases h26 : eid < 2700; · exact checkRangeAll_sound m1em2_chk_26 (by omega) h26
  by_cases h27 : eid < 2800; · exact checkRangeAll_sound m1em2_chk_27 (by omega) h27
  by_cases h28 : eid < 2900; · exact checkRangeAll_sound m1em2_chk_28 (by omega) h28
  by_cases h29 : eid < 3000; · exact checkRangeAll_sound m1em2_chk_29 (by omega) h29
  by_cases h30 : eid < 3100; · exact checkRangeAll_sound m1em2_chk_30 (by omega) h30
  by_cases h31 : eid < 3200; · exact checkRangeAll_sound m1em2_chk_31 (by omega) h31
  by_cases h32 : eid < 3300; · exact checkRangeAll_sound m1em2_chk_32 (by omega) h32
  by_cases h33 : eid < 3400; · exact checkRangeAll_sound m1em2_chk_33 (by omega) h33
  by_cases h34 : eid < 3500; · exact checkRangeAll_sound m1em2_chk_34 (by omega) h34
  by_cases h35 : eid < 3600; · exact checkRangeAll_sound m1em2_chk_35 (by omega) h35
  by_cases h36 : eid < 3700; · exact checkRangeAll_sound m1em2_chk_36 (by omega) h36
  by_cases h37 : eid < 3800; · exact checkRangeAll_sound m1em2_chk_37 (by omega) h37
  by_cases h38 : eid < 3900; · exact checkRangeAll_sound m1em2_chk_38 (by omega) h38
  by_cases h39 : eid < 4000; · exact checkRangeAll_sound m1em2_chk_39 (by omega) h39
  by_cases h40 : eid < 4100; · exact checkRangeAll_sound m1em2_chk_40 (by omega) h40
  by_cases h41 : eid < 4200; · exact checkRangeAll_sound m1em2_chk_41 (by omega) h41
  by_cases h42 : eid < 4300; · exact checkRangeAll_sound m1em2_chk_42 (by omega) h42
  by_cases h43 : eid < 4400; · exact checkRangeAll_sound m1em2_chk_43 (by omega) h43
  by_cases h44 : eid < 4500; · exact checkRangeAll_sound m1em2_chk_44 (by omega) h44
  exact checkRangeAll_sound m1em2_chk_45 (by omega) (by unfold E_edges at hlt; omega)

section DirectSteps

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
  {nodeGeom : ℕ → GeomBlockSpec} {I em : Fin (numIntervals C) → ℕ}
  {r0 : Fin (numIntervals C)} {rule : RuleSpec}
  {t eid pid_in pid_out em_in em_out : ℕ} {is_first : Bool}

/-- Family 1a: an `M1` node. -/
theorem step_direct_m1
    (X : StepCtx C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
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
theorem step_direct_triD1
    (X : StepCtx C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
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

/-! ## Part C: family 2 (`Clean01`) — the cap-1 clean run on `clean01_table` -/

section Clean01Run

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X} {r : Fin (numIntervals C)}

/-- Final cap-1 frozen state of a clean strip (after `effectiveLast` and the finish branch). -/
noncomputable def c01SF (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : FrozenState :=
  frozenNormalize 1 (frozenAdvance (v10EffectiveState C r 1 (intLen C r - 4)) (intLen C r - 4 + 2)
    (effectiveLast (v10ColState C r (intLen C r - 4 + 2)))
    (frozenFinishBranch (v10EffectiveState C r 1 (intLen C r - 4)) (v10RawBranch C r (intLen C r - 4))))

/-- The `p2` control flag along the cap-1 trajectory. -/
noncomputable def c01P2 (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : ℕ → Bool
  | 0 => false
  | k + 1 =>
    if k < intLen C r - 4 then
      clean01_nextP2 (v10EffectiveState C r 1 k) (v10EffectiveState C r 1 (k + 1))
        (v10ColState C r (k + 2)) (v10RawBranch C r k) (c01P2 C r k)
    else
      clean01_nextP2 (v10EffectiveState C r 1 (intLen C r - 4)) (c01SF C r)
        (effectiveLast (v10ColState C r (intLen C r - 4 + 2)))
        (frozenFinishBranch (v10EffectiveState C r 1 (intLen C r - 4)) (v10RawBranch C r (intLen C r - 4)))
        (c01P2 C r k)

/-- The `ok12` control flag along the cap-1 trajectory. -/
noncomputable def c01Ok (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : ℕ → Bool
  | 0 => false
  | k + 1 =>
    if k < intLen C r - 4 then
      clean01_nextOk12 k (v10EffectiveState C r 1 k) (v10EffectiveState C r 1 (k + 1))
        (v10ColState C r (k + 2)) (v10RawBranch C r k) (c01Ok C r k)
    else
      clean01_nextOk12 (intLen C r - 4) (v10EffectiveState C r 1 (intLen C r - 4)) (c01SF C r)
        (effectiveLast (v10ColState C r (intLen C r - 4 + 2)))
        (frozenFinishBranch (v10EffectiveState C r 1 (intLen C r - 4)) (v10RawBranch C r (intLen C r - 4)))
        (c01Ok C r k)

/-- The control word (graph node of `clean01_table`) along the trajectory. -/
noncomputable def c01Ctrl (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (k : ℕ) : ℕ :=
  if k ≤ intLen C r - 4 then
    clean01_gidOf k (v10EffectiveState C r 1 k) (c01P2 C r k) (c01Ok C r k)
  else
    clean01_gidOf (intLen C r - 3) (c01SF C r) (c01P2 C r (intLen C r - 3)) (c01Ok C r (intLen C r - 3))

lemma c01P2_succ_lt {k : ℕ} (hk : k < intLen C r - 4) :
    c01P2 C r (k + 1) = clean01_nextP2 (v10EffectiveState C r 1 k) (v10EffectiveState C r 1 (k + 1))
      (v10ColState C r (k + 2)) (v10RawBranch C r k) (c01P2 C r k) := by
  simp only [c01P2, hk, ↓reduceIte]

lemma c01P2_succ_ge {k : ℕ} (hk : ¬ k < intLen C r - 4) :
    c01P2 C r (k + 1) = clean01_nextP2 (v10EffectiveState C r 1 (intLen C r - 4)) (c01SF C r)
      (effectiveLast (v10ColState C r (intLen C r - 4 + 2)))
      (frozenFinishBranch (v10EffectiveState C r 1 (intLen C r - 4)) (v10RawBranch C r (intLen C r - 4)))
      (c01P2 C r k) := by
  simp only [c01P2, hk, ↓reduceIte]

lemma c01Ok_succ_lt {k : ℕ} (hk : k < intLen C r - 4) :
    c01Ok C r (k + 1) = clean01_nextOk12 k (v10EffectiveState C r 1 k) (v10EffectiveState C r 1 (k + 1))
      (v10ColState C r (k + 2)) (v10RawBranch C r k) (c01Ok C r k) := by
  simp only [c01Ok, hk, ↓reduceIte]

lemma c01Ok_succ_ge {k : ℕ} (hk : ¬ k < intLen C r - 4) :
    c01Ok C r (k + 1) = clean01_nextOk12 (intLen C r - 4) (v10EffectiveState C r 1 (intLen C r - 4)) (c01SF C r)
      (effectiveLast (v10ColState C r (intLen C r - 4 + 2)))
      (frozenFinishBranch (v10EffectiveState C r 1 (intLen C r - 4)) (v10RawBranch C r (intLen C r - 4)))
      (c01Ok C r k) := by
  simp only [c01Ok, hk, ↓reduceIte]

/-- Raw totals stay `≤ 1` along a clean `h ≤ 1` strip. -/
lemma c01_tot_all (hS : CleanStrip C r) (hD4 : 4 ≤ intLen C r)
    (htot : (v10RawState C r (intLen C r - 3)).total ≤ 1) :
    ∀ k ≤ intLen C r - 3, (v10RawState C r k).total ≤ 1 := fun k hk =>
  (v10RawState_total_mono hS hk (by omega)).trans htot

/-- Cap-1 effective transitions along a clean `h ≤ 1` strip. -/
lemma c01_tr_all (hS : CleanStrip C r) (hD4 : 4 ≤ intLen C r)
    (htot : (v10RawState C r (intLen C r - 3)).total ≤ 1) :
    ∀ k < intLen C r - 3,
      (v10RawBranch C r k, v10EffectiveState C r 1 (k + 1)) ∈
        frozenTransitions 1 (v10EffectiveState C r 1 k) (k + 2) (v10ColState C r (k + 2)) := fun k hk =>
  v10_effective_transition_of_total hS (by omega) (c01_tot_all hS hD4 htot k (by omega))
    (c01_tot_all hS hD4 htot (k + 1) (by omega))
    (fun _ _ => clean_v10_raw_branch_set60_false_of_le1 hS (by omega)
      (c01_tot_all hS hD4 htot (k + 1) (by omega)))

/-- The last effective state equals the normalised raw advance. -/
lemma c01_fin_eq (hS : CleanStrip C r) (hD4 : 4 ≤ intLen C r)
    (htot : (v10RawState C r (intLen C r - 3)).total ≤ 1) :
    v10EffectiveState C r 1 (intLen C r - 3) =
      frozenNormalize 1 (frozenAdvance (v10EffectiveState C r 1 (intLen C r - 4)) (intLen C r - 4 + 2)
        (v10ColState C r (intLen C r - 4 + 2)) (v10RawBranch C r (intLen C r - 4))) := by
  have htr_n := c01_tr_all hS hD4 htot (intLen C r - 4) (by omega)
  unfold frozenTransitions at htr_n; split_ifs at htr_n
  · simp only [List.mem_map, List.mem_filter] at htr_n
    obtain ⟨b0, _, hp⟩ := htr_n; obtain ⟨rfl, hs⟩ := Prod.mk.inj hp
    rw [show intLen C r - 3 = intLen C r - 4 + 1 by omega]; exact hs.symm
  · simp at htr_n

/-- Finish-step facts for the last column. -/
lemma c01_fin_props (hS : CleanStrip C r) (hD4 : 4 ≤ intLen C r)
    (htot : (v10RawState C r (intLen C r - 3)).total ≤ 1) :
    (frozenFinishBranch (v10EffectiveState C r 1 (intLen C r - 4)) (v10RawBranch C r (intLen C r - 4)),
        c01SF C r) ∈
      frozenTransitions 1 (v10EffectiveState C r 1 (intLen C r - 4)) (intLen C r - 4 + 2)
        (effectiveLast (v10ColState C r (intLen C r - 4 + 2))) ∧
    (c01SF C r).total = (v10EffectiveState C r 1 (intLen C r - 3)).total ∧
    (c01SF C r).leftBusy = (v10EffectiveState C r 1 (intLen C r - 3)).leftBusy ∧
    (c01SF C r).age = (v10EffectiveState C r 1 (intLen C r - 3)).age ∧
    ((c01SF C r).prev = .st2 ↔ (v10EffectiveState C r 1 (intLen C r - 3)).prev = .st2) ∧
    ((c01SF C r).prevPrev = (v10EffectiveState C r 1 (intLen C r - 3)).prevPrev) ∧
    ((c01SF C r).prev = .st2 → (c01SF C r).merged = (v10EffectiveState C r 1 (intLen C r - 3)).merged) := by
  have hfin_raw : (v10RawBranch C r (intLen C r - 4),
      frozenNormalize 1 (frozenAdvance (v10EffectiveState C r 1 (intLen C r - 4)) (intLen C r - 4 + 2)
        (v10ColState C r (intLen C r - 4 + 2)) (v10RawBranch C r (intLen C r - 4)))) ∈
      frozenTransitions 1 (v10EffectiveState C r 1 (intLen C r - 4)) (intLen C r - 4 + 2)
        (v10ColState C r (intLen C r - 4 + 2)) := by
    rw [← c01_fin_eq hS hD4 htot, show intLen C r - 3 = intLen C r - 4 + 1 by omega]
    exact c01_tr_all hS hD4 htot (intLen C r - 4) (by omega)
  have h := finish_last_state_props hfin_raw
  rw [c01_fin_eq hS hD4 htot]
  exact h

/-- **Clean01 table run.** The cap-1 trajectory of a clean `h ≤ 1` strip is a path in every
`clean01_table iid`, ending in a decodable graph node. -/
theorem clean01_run (hS : CleanStrip C r) (hD4 : 4 ≤ intLen C r) (hD26 : intLen C r ≤ 26)
    (hno3 : ∀ m < intLen C r - 2, v10ColState C r (m + 1) ≠ .st3)
    (htot : (v10RawState C r (intLen C r - 3)).total ≤ 1)
    (hg0 : clean01_gidOf 0 (frozenInit (effectiveFirst (v10ColState C r 1))) false false < clean01_NG)
    (iid : ℕ) :
    c01Ctrl C r 0 = clean01_gidOf 0 (frozenInit (effectiveFirst (v10ColState C r 1))) false false ∧
    (∀ k < intLen C r - 4, (c01Ctrl C r k, c01Ctrl C r (k + 1),
        (v10RawBranch C r k).params (v10EffectiveRawState C r k) (v10ColState C r (k + 2))) ∈
          (clean01_table iid).edges) ∧
    (c01Ctrl C r (intLen C r - 4), c01Ctrl C r (intLen C r - 4 + 1),
      (frozenFinishBranch (v10EffectiveState C r 1 (intLen C r - 4)) (v10RawBranch C r (intLen C r - 4))).params
        (v10EffectiveState C r 1 (intLen C r - 4))
        (effectiveLast (v10ColState C r (intLen C r - 4 + 2)))) ∈ (clean01_table iid).edges ∧
    c01Ctrl C r (intLen C r - 4 + 1) =
      clean01_gidOf (intLen C r - 3) (c01SF C r) (c01P2 C r (intLen C r - 3)) (c01Ok C r (intLen C r - 3)) ∧
    clean01_gidOf (intLen C r - 3) (c01SF C r) (c01P2 C r (intLen C r - 3)) (c01Ok C r (intLen C r - 3)) <
      clean01_NG ∧
    ((c01SF C r).rClosed ≤ 1 ∧ (c01SF C r).rTele = 0 ∧ (c01SF C r).has60 = false ∧ -1 ≤ (c01SF C r).age) := by
  have htot_all := c01_tot_all hS hD4 htot
  have htr_all := c01_tr_all hS hD4 htot
  have hinv : ∀ k ≤ intLen C r - 4,
      clean01_gidOf k (v10EffectiveState C r 1 k) (c01P2 C r k) (c01Ok C r k) < clean01_NG ∧
      ((v10EffectiveState C r 1 k).rClosed ≤ 1 ∧ (v10EffectiveState C r 1 k).rTele = 0 ∧
       (v10EffectiveState C r 1 k).has60 = false ∧ -1 ≤ (v10EffectiveState C r 1 k).age) := by
    intro k hk; induction k with
    | zero =>
      rw [v10_effective_init_eq (htot_all 0 (by omega))]
      refine ⟨hg0, ?_⟩
      have hne3 := effectiveFirst_ne_st3 (hno3 0 (by omega))
      cases hc : effectiveFirst (v10ColState C r 1) <;> simp_all [frozenInit, V10ColState.is3]
    | succ j ih =>
      obtain ⟨hlt, hrc, hrt, hh6, hag⟩ := ih (by omega)
      have hst := clean01_step_mem (iid := iid) hlt (by omega) (hno3 (j + 1) (by omega)) hrc hrt hh6 hag
        (htr_all j (by omega))
      rw [c01P2_succ_lt (by omega), c01Ok_succ_lt (by omega)]
      exact ⟨hst.1, hst.2.1⟩
  have hfin_props := c01_fin_props hS hD4 htot
  obtain ⟨hlt_n, hrc_n, hrt_n, hh6_n, hag_n⟩ := hinv (intLen C r - 4) le_rfl
  have hfin_step := clean01_step_mem (iid := iid) hlt_n (by omega)
    (effectiveLast_ne_st3 (hno3 (intLen C r - 4 + 1) (by omega)))
    hrc_n hrt_n hh6_n hag_n hfin_props.1
  have hL1 : intLen C r - 3 = intLen C r - 4 + 1 := by omega
  have hp2L : c01P2 C r (intLen C r - 3) = clean01_nextP2 (v10EffectiveState C r 1 (intLen C r - 4)) (c01SF C r)
      (effectiveLast (v10ColState C r (intLen C r - 4 + 2)))
      (frozenFinishBranch (v10EffectiveState C r 1 (intLen C r - 4)) (v10RawBranch C r (intLen C r - 4)))
      (c01P2 C r (intLen C r - 4)) := by
    rw [hL1, c01P2_succ_ge (by omega)]
  have hokL : c01Ok C r (intLen C r - 3) = clean01_nextOk12 (intLen C r - 4)
      (v10EffectiveState C r 1 (intLen C r - 4)) (c01SF C r)
      (effectiveLast (v10ColState C r (intLen C r - 4 + 2)))
      (frozenFinishBranch (v10EffectiveState C r 1 (intLen C r - 4)) (v10RawBranch C r (intLen C r - 4)))
      (c01Ok C r (intLen C r - 4)) := by
    rw [hL1, c01Ok_succ_ge (by omega)]
  have hctrl_last : c01Ctrl C r (intLen C r - 4 + 1) =
      clean01_gidOf (intLen C r - 3) (c01SF C r) (c01P2 C r (intLen C r - 3)) (c01Ok C r (intLen C r - 3)) := by
    unfold c01Ctrl; rw [if_neg (by omega)]
  have hgL : clean01_gidOf (intLen C r - 3) (c01SF C r) (c01P2 C r (intLen C r - 3)) (c01Ok C r (intLen C r - 3)) =
      clean01_gidOf (intLen C r - 4 + 1) (c01SF C r)
        (clean01_nextP2 (v10EffectiveState C r 1 (intLen C r - 4)) (c01SF C r)
          (effectiveLast (v10ColState C r (intLen C r - 4 + 2)))
          (frozenFinishBranch (v10EffectiveState C r 1 (intLen C r - 4)) (v10RawBranch C r (intLen C r - 4)))
          (c01P2 C r (intLen C r - 4)))
        (clean01_nextOk12 (intLen C r - 4) (v10EffectiveState C r 1 (intLen C r - 4)) (c01SF C r)
          (effectiveLast (v10ColState C r (intLen C r - 4 + 2)))
          (frozenFinishBranch (v10EffectiveState C r 1 (intLen C r - 4)) (v10RawBranch C r (intLen C r - 4)))
          (c01Ok C r (intLen C r - 4))) := by
    rw [hp2L, hokL, ← hL1]
  refine ⟨?_, ?_, ?_, hctrl_last, ?_, ?_⟩
  · unfold c01Ctrl; rw [if_pos (Nat.zero_le _), v10_effective_init_eq (htot_all 0 (by omega))]; rfl
  · intro k hk
    obtain ⟨hlt_k, hrc_k, hrt_k, hh6_k, hag_k⟩ := hinv k (by omega)
    have he := (clean01_step_mem (iid := iid) hlt_k (by omega) (hno3 (k + 1) (by omega)) hrc_k hrt_k hh6_k hag_k
      (htr_all k (by omega))).2.2
    have hp_eq : (v10RawBranch C r k).params (v10EffectiveState C r 1 k) (v10ColState C r (k + 2)) =
        (v10RawBranch C r k).params (v10EffectiveRawState C r k) (v10ColState C r (k + 2)) :=
      frozenNormalize_params 1 _ _ _
    rw [hp_eq] at he
    unfold c01Ctrl
    rw [if_pos (by omega), if_pos (by omega), c01P2_succ_lt hk, c01Ok_succ_lt hk]
    exact he
  · rw [hctrl_last, hgL]
    unfold c01Ctrl; rw [if_pos le_rfl]
    exact hfin_step.2.2
  · rw [hgL]; exact hfin_step.1
  · exact hfin_step.2.1

end Clean01Run

/-! ### Flag specifications for the Clean01 run -/

section Clean01Spec

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X} {r : Fin (numIntervals C)}

lemma clean01_nextP2_eq (s s' : FrozenState) (c : V10ColState) (b : FrozenBranch) (p2 : Bool) :
    clean01_nextP2 s s' c b p2 = clean1_nextP2 s s' c b p2 := by
  unfold clean01_nextP2 clean1_nextP2
  by_cases h0 : s'.total = 0
  · simp [h0]
  · by_cases h1 : s.total = 0 ∧ s'.total = 1
    · simp [h1.1, h1.2]
    · have h1' : (s.total == 0 && s'.total == 1) = false := by
        simpa [Bool.and_eq_false_iff] using h1
      simp [h0, h1, h1']

lemma clean01_nextOk12_eq (k : ℕ) (s s' : FrozenState) (c : V10ColState) (b : FrozenBranch) (o : Bool) :
    clean01_nextOk12 k s s' c b o = clean1_nextOk12 k s s' c b o := by
  unfold clean01_nextOk12 clean1_nextOk12
  by_cases h0 : s'.total = 0
  · simp [h0]
  · by_cases h1 : s.total = 0 ∧ s'.total = 1
    · simp [h1.1, h1.2]
    · have h1' : (s.total == 0 && s'.total == 1) = false := by
        simpa [Bool.and_eq_false_iff] using h1
      simp [h0, h1, h1']

/-- One-step equation of the `p2` flag in terms of raw totals. -/
lemma c01P2_step (hS : CleanStrip C r) (hD4 : 4 ≤ intLen C r)
    (htot : (v10RawState C r (intLen C r - 3)).total ≤ 1) {j : ℕ} (hj : j < intLen C r - 3) :
    c01P2 C r (j + 1) =
      if (v10RawState C r (j + 1)).total = 0 then false
      else if (v10RawState C r j).total = 0 ∧ (v10RawState C r (j + 1)).total = 1 then
        decide ((v10EffectiveState C r 1 j).prev = .st2) &&
        decide ((if j < intLen C r - 4 then v10ColState C r (j + 2)
          else effectiveLast (v10ColState C r (j + 2))) = .st2) &&
        decide ((if j < intLen C r - 4 then v10RawBranch C r j
          else frozenFinishBranch (v10EffectiveState C r 1 j) (v10RawBranch C r j)).budget = .absent) &&
        decide ((v10EffectiveState C r 1 j).inOneX.val = 0)
      else c01P2 C r j := by
  have htot_all := c01_tot_all hS hD4 htot
  have htot_j : (v10EffectiveState C r 1 j).total = (v10RawState C r j).total :=
    v10_effective_state_total (htot_all j (by omega))
  by_cases hjn : j < intLen C r - 4
  · have h1 := v10_effective_state_total (C := C) (r := r) (cap := 1) (htot_all (j + 1) (by omega))
    rw [c01P2_succ_lt hjn, clean01_nextP2_eq]
    simp only [hjn, ↓reduceIte, clean1_nextP2, htot_j, h1]
  · have hj_eq : j = intLen C r - 4 := by omega
    have h1 : (c01SF C r).total = (v10RawState C r (j + 1)).total := by
      rw [(c01_fin_props hS hD4 htot).2.1, show j + 1 = intLen C r - 3 by omega]
      exact v10_effective_state_total (htot_all _ le_rfl)
    rw [c01P2_succ_ge hjn, clean01_nextP2_eq, ← hj_eq]
    simp only [lt_self_iff_false, ↓reduceIte, clean1_nextP2, htot_j, h1]

/-- One-step equation of the `ok12` flag in terms of raw totals. -/
lemma c01Ok_step (hS : CleanStrip C r) (hD4 : 4 ≤ intLen C r)
    (htot : (v10RawState C r (intLen C r - 3)).total ≤ 1) {j : ℕ} (hj : j < intLen C r - 3) :
    c01Ok C r (j + 1) =
      if (v10RawState C r (j + 1)).total = 0 then false
      else if (v10RawState C r j).total = 0 ∧ (v10RawState C r (j + 1)).total = 1 then
        decide (j = 1) && !(v10EffectiveState C r 1 j).leftBusy &&
        decide ((v10EffectiveState C r 1 j).prev = .st2) &&
        decide ((if j < intLen C r - 4 then v10ColState C r (j + 2)
          else effectiveLast (v10ColState C r (j + 2))) = .st2) &&
        decide ((if j < intLen C r - 4 then v10RawBranch C r j
          else frozenFinishBranch (v10EffectiveState C r 1 j) (v10RawBranch C r j)).budget = .absent) &&
        decide ((v10EffectiveState C r 1 j).inOneX.val = 0)
      else c01Ok C r j := by
  have htot_all := c01_tot_all hS hD4 htot
  have htot_j : (v10EffectiveState C r 1 j).total = (v10RawState C r j).total :=
    v10_effective_state_total (htot_all j (by omega))
  by_cases hjn : j < intLen C r - 4
  · have h1 := v10_effective_state_total (C := C) (r := r) (cap := 1) (htot_all (j + 1) (by omega))
    rw [c01Ok_succ_lt hjn, clean01_nextOk12_eq]
    simp only [hjn, ↓reduceIte, clean1_nextOk12, htot_j, h1]
  · have hj_eq : j = intLen C r - 4 := by omega
    have h1 : (c01SF C r).total = (v10RawState C r (j + 1)).total := by
      rw [(c01_fin_props hS hD4 htot).2.1, show j + 1 = intLen C r - 3 by omega]
      exact v10_effective_state_total (htot_all _ le_rfl)
    rw [c01Ok_succ_ge hjn, clean01_nextOk12_eq, ← hj_eq]
    simp only [lt_self_iff_false, ↓reduceIte, clean1_nextOk12, htot_j, h1]

/-- The Boolean pipe-2 test at step `j` (both for an interior step and for the finish step). -/
lemma c01_pipe2_bool (hS : CleanStrip C r) (hD4 : 4 ≤ intLen C r) {j : ℕ} (hj : j < intLen C r - 3) :
    (decide ((v10EffectiveState C r 1 j).prev = .st2) &&
        decide ((if j < intLen C r - 4 then v10ColState C r (j + 2)
          else effectiveLast (v10ColState C r (j + 2))) = .st2) &&
        decide ((if j < intLen C r - 4 then v10RawBranch C r j
          else frozenFinishBranch (v10EffectiveState C r 1 j) (v10RawBranch C r j)).budget = .absent) &&
        decide ((v10EffectiveState C r 1 j).inOneX.val = 0)) = true ↔ IsPipe2Step C r j :=
  v10_isPipe2_iff_bool (C := C) (r := r) (cap := 1) (k := j)
    (if j < intLen C r - 4 then v10ColState C r (j + 2) else effectiveLast (v10ColState C r (j + 2)))
    (if j < intLen C r - 4 then v10RawBranch C r j
      else frozenFinishBranch (v10EffectiveState C r 1 j) (v10RawBranch C r j))
    (by split_ifs <;> simp) (by split_ifs <;> simp) (v10RawBranch_spec hS (by omega)).1

/-- `p2` records whether the unique `0 → 1` defect jump was a pipe-2 step. -/
lemma c01P2_spec (hS : CleanStrip C r) (hD4 : 4 ≤ intLen C r)
    (htot : (v10RawState C r (intLen C r - 3)).total ≤ 1) :
    ∀ k ≤ intLen C r - 3, c01P2 C r k = true ↔
      ∃ k₀ < k, (v10RawState C r k₀).total = 0 ∧ (v10RawState C r (k₀ + 1)).total = 1 ∧
        IsPipe2Step C r k₀ := by
  have htot_all := c01_tot_all hS hD4 htot
  intro k hk; induction k with
  | zero => simp [c01P2]
  | succ j ih =>
    rw [c01P2_step hS hD4 htot (by omega)]
    by_cases h1z : (v10RawState C r (j + 1)).total = 0
    · simp only [h1z, ↓reduceIte, Bool.false_eq_true, false_iff, not_exists]
      intro k₀ ⟨hk₀, _, h1k, _⟩
      have := v10RawState_total_mono hS (show k₀ + 1 ≤ j + 1 by omega) (by omega)
      omega
    · have h1_eq : (v10RawState C r (j + 1)).total = 1 := by have := htot_all (j + 1) (by omega); omega
      by_cases h0z : (v10RawState C r j).total = 0
      · simp only [h0z, h1_eq, and_self, ↓reduceIte]
        have hiff := c01_pipe2_bool hS hD4 (j := j) (by omega)
        exact hiff.trans ⟨fun hp => ⟨j, Nat.lt_succ_self _, h0z, h1_eq, hp⟩, fun ⟨k₀, hk₀, h0k, h1k, hp⟩ => by
          have heq : k₀ = j := by
            by_contra hne
            have := v10RawState_total_mono hS (show k₀ + 1 ≤ j by omega) (by omega)
            omega
          subst heq; exact hp⟩
      · simp only [h1z, h0z, false_and, ↓reduceIte]
        rw [ih (by omega)]
        constructor
        · rintro ⟨k₀, hk₀, h0k, h1k, hp⟩; exact ⟨k₀, by omega, h0k, h1k, hp⟩
        · rintro ⟨k₀, hk₀, h0k, h1k, hp⟩
          have hne : k₀ ≠ j := fun h => h0z (h ▸ h0k)
          exact ⟨k₀, by omega, h0k, h1k, hp⟩

lemma c01P2_iff (hS : CleanStrip C r) (hD4 : 4 ≤ intLen C r)
    (htot : (v10RawState C r (intLen C r - 3)).total ≤ 1) :
    c01P2 C r (intLen C r - 3) = true ↔ ∃ k₀, V10H1Pipe2 C r k₀ := by
  rw [c01P2_spec hS hD4 htot _ le_rfl]
  constructor
  · rintro ⟨k₀, hk₀, h0, h1, hp⟩; exact ⟨k₀, by omega, h0, h1, hp⟩
  · rintro ⟨k₀, hk₀, h0, h1, hp⟩; exact ⟨k₀, by omega, h0, h1, hp⟩

private lemma bool6_iff (a b d1 d2 d3 d4 : Bool) :
    (a && b && d1 && d2 && d3 && d4) = true ↔
      (a = true ∧ b = true ∧ (d1 && d2 && d3 && d4) = true) := by
  cases a <;> cases b <;> cases d1 <;> cases d2 <;> cases d3 <;> cases d4 <;> decide

/-- `ok12` records that the unique defect jump was a pipe-2 step at index `1` with a free left flank. -/
lemma c01Ok_spec (hS : CleanStrip C r) (hD4 : 4 ≤ intLen C r)
    (htot : (v10RawState C r (intLen C r - 3)).total ≤ 1) :
    ∀ k ≤ intLen C r - 3, c01Ok C r k = true ↔
      (1 < k ∧ (v10RawState C r 1).total = 0 ∧ (v10RawState C r 2).total = 1 ∧
        IsPipe2Step C r 1 ∧ (v10RawState C r 1).leftBusy = false) := by
  have htot_all := c01_tot_all hS hD4 htot
  intro k hk; induction k with
  | zero => simp [c01Ok]
  | succ j ih =>
    rw [c01Ok_step hS hD4 htot (by omega)]
    by_cases h1z : (v10RawState C r (j + 1)).total = 0
    · simp only [h1z, ↓reduceIte, Bool.false_eq_true, false_iff]
      rintro ⟨hj1, _, h2, _, _⟩
      have := v10RawState_total_mono hS (show 2 ≤ j + 1 by omega) (by omega)
      omega
    · have h1_eq : (v10RawState C r (j + 1)).total = 1 := by have := htot_all (j + 1) (by omega); omega
      by_cases h0z : (v10RawState C r j).total = 0
      · simp only [h0z, h1_eq, and_self, ↓reduceIte, one_ne_zero]
        rw [bool6_iff, c01_pipe2_bool hS hD4 (j := j) (by omega)]
        simp only [decide_eq_true_eq, Bool.not_eq_true']
        have hlb := (v10_effective_state_fields (C := C) (r := r) 1 j).1
        constructor
        · rintro ⟨hj1, hlbf, hp⟩
          subst hj1
          exact ⟨by omega, h0z, h1_eq, hp, by rw [← hlb]; exact hlbf⟩
        · rintro ⟨hj1, h10, h21, hp, hlbf⟩
          have hj_eq : j = 1 := by
            by_contra hne
            have := v10RawState_total_mono hS (show 2 ≤ j by omega) (by omega)
            omega
          subst hj_eq
          exact ⟨rfl, by rw [hlb]; exact hlbf, hp⟩
      · simp only [h1z, h0z, false_and, ↓reduceIte]
        rw [ih (by omega)]
        constructor
        · rintro ⟨hj1, h⟩; exact ⟨by omega, h⟩
        · rintro ⟨hj1, h10, h⟩
          have hne : j ≠ 1 := fun h' => h0z (h' ▸ h10)
          exact ⟨by omega, h10, h⟩

/-- Total of the final state. -/
lemma c01_tot_sF (hS : CleanStrip C r) (hD4 : 4 ≤ intLen C r)
    (htot : (v10RawState C r (intLen C r - 3)).total ≤ 1) :
    (c01SF C r).total = (v10RawState C r (intLen C r - 3)).total := by
  rw [(c01_fin_props hS hD4 htot).2.1]
  exact v10_effective_state_total (c01_tot_all hS hD4 htot _ le_rfl)

/-- Left-free bit of the final state. -/
lemma c01_lf_sF (hS : CleanStrip C r) (hD4 : 4 ≤ intLen C r)
    (htot : (v10RawState C r (intLen C r - 3)).total ≤ 1) :
    (!(c01SF C r).leftBusy) = (v10RawState C r (intLen C r - 3)).leftFree (intLen C r - 2) := by
  have h1 : (v10RawState C r (intLen C r - 3)).leftFree (intLen C r - 2) =
      !(v10RawState C r (intLen C r - 3)).leftBusy := by
    unfold FrozenState.leftFree; simp [show 2 ≤ intLen C r - 2 by omega]
  rw [h1, (c01_fin_props hS hD4 htot).2.2.1,
    (v10_effective_state_fields (C := C) (r := r) 1 (intLen C r - 3)).1]

/-- Right-free bit of the final state. -/
lemma c01_rf_sF (hS : CleanStrip C r) (hD4 : 4 ≤ intLen C r)
    (htot : (v10RawState C r (intLen C r - 3)).total ≤ 1) :
    (decide ((c01SF C r).prev = .st2) &&
      (decide ((c01SF C r).total = 0) || decide (2 ≤ (c01SF C r).age))) =
      (v10RawState C r (intLen C r - 3)).rightFree (intLen C r - 2) := by
  have hfp := c01_fin_props hS hD4 htot
  have hfl := v10_effective_state_flanks (C := C) (r := r) (cap := 1) (n := intLen C r - 3)
    (cols := intLen C r - 2) (c01_tot_all hS hD4 htot _ le_rfl)
  rw [← hfl.2]
  unfold FrozenState.rightFree
  rw [decide_eq_true (show 2 ≤ intLen C r - 2 by omega), Bool.true_and,
    decide_eq_decide.mpr hfp.2.2.2.2.1, hfp.2.1, hfp.2.2.2.1]

end Clean01Spec

/-! ### Geometric `1τ` flank ↔ control-flag bridges for the Clean01 run -/

section Clean01Geom

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X} {r : Fin (numIntervals C)}

lemma c01_col_st2_of_card {j : ℕ} (h2 : 2 ≤ (v10Upper C r j).card)
    (h3 : v10ColState C r j ≠ .st3) : v10ColState C r j = .st2 := by
  classical
  unfold v10ColState at h3 ⊢
  split_ifs at h3 ⊢ <;> first | rfl | omega | exact absurd rfl h3

lemma c01_inOneX_zero {k : ℕ} (h : v10ColState C r (k + 1) = .st2) :
    (v10RawState C r k).inOneX = 0 := by
  cases k with
  | zero => rfl
  | succ k =>
    have h' : v10ColState C r (k + 2) = .st2 := h
    rw [v10RawState_succ]
    unfold frozenAdvance frozenNextOneX
    simp [h']

/-- A geometric free pair in a clean strip is a pipe-2 step of the raw trajectory. -/
lemma c01_pipe2_of_freePair (hS : CleanStrip C r) {k : ℕ} (hend : k + 4 ≤ intLen C r)
    (hfp : FreePairAt C r k) (hc1 : v10ColState C r (k + 1) ≠ .st3)
    (hc2 : v10ColState C r (k + 2) ≠ .st3) : IsPipe2Step C r k := by
  obtain ⟨_, _, _, hcA, hcB, hdisj⟩ := hfp
  have h1 : v10ColState C r (k + 1) = .st2 :=
    c01_col_st2_of_card (by rw [v10Upper_succ]; exact hcA) hc1
  have h2 : v10ColState C r (k + 2) = .st2 :=
    c01_col_st2_of_card (by rw [show k + 2 = (k + 1) + 1 from rfl, v10Upper_succ]; exact hcB) hc2
  have hnm : ¬ MergedAt C r (k + 1) :=
    (not_merged_iff_upper_disjoint hS (by omega) (by omega)).mpr
      (by rw [v10Upper_succ, v10Upper_succ]; exact hdisj)
  have hbr := congrArg V10Route.budget (v10RawBranch_spec hS hend).2
  change (v10RawBranch C r k).budget = _ at hbr
  have hne : (v10RouteAt C r (k + 1)).budget.exists = false := by
    by_contra h; exact hnm ((v10RouteAt_exists_iff (k + 1)).mp (by simpa using h))
  refine ⟨h1, h2, ?_, c01_inOneX_zero h1⟩
  rw [hbr]
  cases hb : (v10RouteAt C r (k + 1)).budget <;> simp_all [FrozenBudget.exists]

/-- A pipe-2 step raises the raw total; under `h ≤ 1` it is the `0 → 1` jump. -/
lemma c01_pipe2_jump (hS : CleanStrip C r) {k : ℕ} (hend : k + 4 ≤ intLen C r)
    (hp2 : IsPipe2Step C r k) (hle : (v10RawState C r (k + 1)).total ≤ 1) :
    (v10RawState C r k).total = 0 ∧ (v10RawState C r (k + 1)).total = 1 := by
  have hb := (v10RawBranch_spec hS hend).1
  obtain ⟨h1, h2, hbud, hx0⟩ := hp2
  have hp : (v10RawState C r k).prev = .st2 := (v10RawState_prev k).trans h1
  have he0 : (frozenEntry (v10RawState C r k) (k + 2) .st2).add = 0 := by
    unfold frozenEntry; simp [hx0, hp]
  unfold frozenBranches at hb; dsimp only at hb
  rw [h2, hp] at hb
  simp only [reduceCtorEq, ite_false, ite_true, and_self, he0, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hb
  rcases hb with hEq | hEq | hEq
  · have := congrArg FrozenBranch.budget hEq; rw [hbud] at this; cases this
  · have hadd : (v10RawBranch C r k).addTele = 1 := by
      have := congrArg FrozenBranch.addTele hEq; simpa [he0] using this
    change (frozenAdvance (v10RawState C r k) (k + 2) (v10ColState C r (k + 2))
      (v10RawBranch C r k)).total ≤ 1 at hle
    change _ ∧ (frozenAdvance (v10RawState C r k) (k + 2) (v10ColState C r (k + 2))
      (v10RawBranch C r k)).total = 1
    unfold frozenAdvance FrozenState.total runDefect at hle ⊢
    simp only [h2, reduceCtorEq, ↓reduceIte, hadd] at hle ⊢
    cases h6 : (v10RawState C r k).has60 <;> cases hs6 : (v10RawBranch C r k).set60 <;>
      simp [h6, hs6] at hle ⊢ <;> omega
  · have := congrArg FrozenBranch.budget hEq; rw [hbud] at this; cases this

/-- Geometric `L_1tau` forces the `ok12` and `p2` control flags. -/
lemma c01_L1_of_tau (hS : CleanStrip C r) (hD7 : 7 ≤ intLen C r)
    (hno3 : ∀ m < intLen C r - 2, v10ColState C r (m + 1) ≠ .st3)
    (htot : (v10RawState C r (intLen C r - 3)).total ≤ 1) (hL : L1TauAt C r) :
    c01Ok C r (intLen C r - 3) = true ∧ c01P2 C r (intLen C r - 3) = true := by
  have hD4 : 4 ≤ intLen C r := by omega
  have htot_all := c01_tot_all hS hD4 htot
  obtain ⟨hLF, hfp⟩ := hL
  have hc1 : v10ColState C r 1 = .st2 :=
    c01_col_st2_of_card (by rw [show (1 : ℕ) = 0 + 1 from rfl, v10Upper_succ]; exact hLF.2.2)
      (hno3 0 (by omega))
  have hp2 : IsPipe2Step C r 1 :=
    c01_pipe2_of_freePair hS (by omega) hfp (hno3 1 (by omega)) (hno3 2 (by omega))
  obtain ⟨h10, h21⟩ := c01_pipe2_jump hS (by omega) hp2 (htot_all 2 (by omega))
  have hlb : (v10RawState C r 1).leftBusy = false := by
    rw [v10_raw_branch_at_k0_busy hS hD4 h10 (hno3 0 (by omega)) (hno3 1 (by omega))]
    simp [hc1]
  exact ⟨(c01Ok_spec hS hD4 htot _ le_rfl).mpr ⟨by omega, h10, h21, hp2, hlb⟩,
    (c01P2_spec hS hD4 htot _ le_rfl).mpr ⟨1, by omega, h10, h21, hp2⟩⟩

/-- The `ok12` control flag forces geometric `L_1tau`. -/
lemma c01_tau_of_L1 (hS : CleanStrip C r) (hD5 : 5 ≤ intLen C r)
    (hno3 : ∀ m < intLen C r - 2, v10ColState C r (m + 1) ≠ .st3)
    (htot : (v10RawState C r (intLen C r - 3)).total ≤ 1)
    (hok : c01Ok C r (intLen C r - 3) = true) : L1TauAt C r := by
  have hD4 : 4 ≤ intLen C r := by omega
  obtain ⟨_, h10, h21, hp2, hlb⟩ := (c01Ok_spec hS hD4 htot _ le_rfl).mp hok
  have hbusy := v10_raw_branch_at_k0_busy hS hD4 h10 (hno3 0 (by omega)) (hno3 1 (by omega))
  rw [hlb] at hbusy
  have hc1 : v10ColState C r 1 = .st2 := by
    by_contra hne
    simp [hne] at hbusy
  exact hp2.l1TauAt hS hD5 hc1

/-- Ages after the unique pipe-2 jump count the steps (capped at `3`). -/
lemma c01_age_after_jump (hS : CleanStrip C r) (hD4 : 4 ≤ intLen C r)
    (hno3 : ∀ m < intLen C r - 2, v10ColState C r (m + 1) ≠ .st3)
    (htot : (v10RawState C r (intLen C r - 3)).total ≤ 1) {k₀ : ℕ}
    (h1 : (v10RawState C r (k₀ + 1)).total = 1) (hp2 : IsPipe2Step C r k₀) :
    ∀ m, k₀ + 1 + m ≤ intLen C r - 3 → (v10RawState C r (k₀ + 1 + m)).age = min 3 (m : ℤ) := by
  have htot_all := c01_tot_all hS hD4 htot
  intro m; induction m with
  | zero =>
    intro hm
    have := (hp2.age_zero hS (by omega)).1
    simpa using this
  | succ m ih =>
    intro hm
    have ihm := ih (by omega)
    have htj : (v10RawState C r (k₀ + 1 + m)).total = 1 := by
      have h1' := v10RawState_total_mono hS (show k₀ + 1 ≤ k₀ + 1 + m by omega) (by omega)
      have h2' := htot_all (k₀ + 1 + m) (by omega)
      omega
    have htj1 : (v10RawState C r (k₀ + 1 + m + 1)).total = 1 := by
      have h1' := v10RawState_total_mono hS (show k₀ + 1 ≤ k₀ + 1 + m + 1 by omega) (by omega)
      have h2' := htot_all (k₀ + 1 + m + 1) (by omega)
      omega
    have hh6 : (v10RawState C r (k₀ + 1 + m)).has60 = false := by
      have h := htj; unfold FrozenState.total runDefect at h
      cases hh : (v10RawState C r (k₀ + 1 + m)).has60 with
      | false => rfl
      | true => simp [hh] at h; omega
    have hstep := v10_raw_same_total_age_step hS (k := k₀ + 1 + m) (by omega)
      (hno3 (k₀ + 1 + m + 1) (by omega))
      (by rw [v10RawState_prev]; exact hno3 (k₀ + 1 + m) (by omega))
      (by omega) (by omega) hh6
      (clean_v10_raw_branch_set60_false_of_le1 hS (by omega) (by omega))
    rw [show k₀ + 1 + (m + 1) = k₀ + 1 + m + 1 from rfl, hstep, ihm]
    push_cast; omega

lemma c01_eff_prevPrev {n : ℕ} (h2 : 2 ≤ n) :
    (v10EffectiveState C r 1 n).prevPrev = (v10RawState C r n).prevPrev := by
  unfold v10EffectiveState v10EffectiveRawState
  rw [(frozenNormalize_fields 1 _).1]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rfl

/-- After the jump, a further `st2 → st2` step under `h ≤ 1` is the merged (`two`) branch. -/
lemma c01_two_branch (hS : CleanStrip C r) {n : ℕ} (hend : n + 4 ≤ intLen C r)
    (hc1 : v10ColState C r (n + 1) = .st2) (hc2 : v10ColState C r (n + 2) = .st2)
    (h1 : (v10RawState C r n).total = 1) (h2 : (v10RawState C r (n + 1)).total ≤ 1) :
    (v10RawState C r (n + 1)).merged = true := by
  have hb := (v10RawBranch_spec hS hend).1
  have hno60 := clean_v10_raw_branch_set60_false_of_le1 hS hend h2
  have hp : (v10RawState C r n).prev = .st2 := (v10RawState_prev n).trans hc1
  have hx0 := c01_inOneX_zero hc1
  have he0 : (frozenEntry (v10RawState C r n) (n + 2) .st2).add = 0 := by
    unfold frozenEntry; simp [hx0, hp]
  unfold frozenBranches at hb; dsimp only at hb
  rw [hc2, hp] at hb
  simp only [reduceCtorEq, ite_false, ite_true, and_self, he0, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hb
  rcases hb with hEq | hEq | hEq
  · change (frozenAdvance (v10RawState C r n) (n + 2) (v10ColState C r (n + 2))
      (v10RawBranch C r n)).merged = true
    simp [frozenAdvance, hEq, FrozenBudget.exists]
  · exfalso
    have hadd : (v10RawBranch C r n).addTele = 1 := by
      have := congrArg FrozenBranch.addTele hEq; simpa [he0] using this
    change (frozenAdvance (v10RawState C r n) (n + 2) (v10ColState C r (n + 2))
      (v10RawBranch C r n)).total ≤ 1 at h2
    unfold frozenAdvance FrozenState.total runDefect at h2
    unfold FrozenState.total runDefect at h1
    simp only [hc2, reduceCtorEq, ↓reduceIte, hadd, hno60, Bool.or_false] at h2
    cases h6 : (v10RawState C r n).has60 <;> simp [h6] at h1 h2 <;> omega
  · exfalso
    have := congrArg FrozenBranch.set60 hEq
    rw [hno60] at this; simp at this

/-- Geometric `R_1tau` forces the final-state signature of the `R_1tau` control class. -/
lemma c01_R1_of_tau (hS : CleanStrip C r) (hD7 : 7 ≤ intLen C r)
    (hno3 : ∀ m < intLen C r - 2, v10ColState C r (m + 1) ≠ .st3)
    (htot : (v10RawState C r (intLen C r - 3)).total ≤ 1)
    (hR : R1TauAt C r (intLen C r - 5)) :
    c01P2 C r (intLen C r - 3) = true ∧ (c01SF C r).age = 1 ∧ (c01SF C r).prevPrev = .st2 ∧
      (c01SF C r).prev = .st2 ∧ (c01SF C r).merged = true := by
  have hD4 : 4 ≤ intLen C r := by omega
  have htot_all := c01_tot_all hS hD4 htot
  have hfp_fin := c01_fin_props hS hD4 htot
  have hfields := v10_effective_state_fields (C := C) (r := r) 1 (intLen C r - 3)
  obtain ⟨hfp, hRF⟩ := hR
  have e1 : intLen C r - 5 + 1 = intLen C r - 4 := by omega
  have e2 : intLen C r - 5 + 2 = intLen C r - 3 := by omega
  have e3 : intLen C r - 3 + 1 = intLen C r - 2 := by omega
  have hp2 : IsPipe2Step C r (intLen C r - 5) :=
    c01_pipe2_of_freePair hS (by omega) hfp (hno3 (intLen C r - 5) (by omega))
      (by rw [show intLen C r - 5 + 2 = (intLen C r - 4) + 1 by omega]; exact hno3 (intLen C r - 4) (by omega))
  obtain ⟨h0, h1⟩ := c01_pipe2_jump hS (by omega) hp2 (htot_all (intLen C r - 5 + 1) (by omega))
  have hcL : v10ColState C r (intLen C r - 3) = .st2 := by rw [← e2]; exact hp2.2.1
  have hcLast : v10ColState C r (intLen C r - 2) = .st2 := by
    have hcard : 2 ≤ (v10Upper C r (intLen C r - 3 + 1)).card := by
      rw [v10Upper_succ, ← e2]; exact hRF.2.2.2
    rw [← e3]
    exact c01_col_st2_of_card hcard (hno3 (intLen C r - 3) (by omega))
  have hage_raw : (v10RawState C r (intLen C r - 3)).age = 1 := by
    have h := c01_age_after_jump hS hD4 hno3 htot h1 hp2 1 (by omega)
    rw [show intLen C r - 5 + 1 + 1 = intLen C r - 3 by omega] at h
    rw [h]; norm_num
  have hprev_raw : (v10RawState C r (intLen C r - 3)).prev = .st2 := by
    rw [v10RawState_prev, e3]; exact hcLast
  have hprev : (c01SF C r).prev = .st2 := hfp_fin.2.2.2.2.1.mpr (hfields.2.2.2.2.2.mpr hprev_raw)
  have hpp_raw : (v10RawState C r (intLen C r - 3)).prevPrev = .st2 := by
    have := v10RawState_prevPrev (C := C) (r := r) (intLen C r - 4)
    rw [show intLen C r - 4 + 1 = intLen C r - 3 by omega] at this
    rw [this]; exact hcL
  have hmerged_raw : (v10RawState C r (intLen C r - 3)).merged = true := by
    have h := c01_two_branch hS (n := intLen C r - 4) (by omega)
      (by rw [show intLen C r - 4 + 1 = intLen C r - 3 by omega]; exact hcL)
      (by rw [show intLen C r - 4 + 2 = intLen C r - 2 by omega]; exact hcLast)
      (by rw [← e1]; exact h1)
      (by rw [show intLen C r - 4 + 1 = intLen C r - 3 by omega]; exact htot)
    rwa [show intLen C r - 4 + 1 = intLen C r - 3 by omega] at h
  refine ⟨(c01P2_spec hS hD4 htot _ le_rfl).mpr ⟨intLen C r - 5, by omega, h0, h1, hp2⟩, ?_, ?_, hprev, ?_⟩
  · rw [hfp_fin.2.2.2.1, hfields.2.2.1, hage_raw]
  · rw [hfp_fin.2.2.2.2.2.1, c01_eff_prevPrev (by omega), hpp_raw]
  · rw [hfp_fin.2.2.2.2.2.2 hprev, hfields.2.2.2.2.1, hmerged_raw]

/-- The `R_1tau` control signature forces geometric `R_1tau`. -/
lemma c01_tau_of_R1 (hS : CleanStrip C r) (hD7 : 7 ≤ intLen C r)
    (hno3 : ∀ m < intLen C r - 2, v10ColState C r (m + 1) ≠ .st3)
    (htot : (v10RawState C r (intLen C r - 3)).total ≤ 1)
    (hp2 : c01P2 C r (intLen C r - 3) = true) (hage : (c01SF C r).age = 1)
    (hprev : (c01SF C r).prev = .st2) : R1TauAt C r (intLen C r - 5) := by
  have hD4 : 4 ≤ intLen C r := by omega
  have hfp_fin := c01_fin_props hS hD4 htot
  have hfields := v10_effective_state_fields (C := C) (r := r) 1 (intLen C r - 3)
  obtain ⟨k₀, hk₀, h0, h1, hp⟩ := (c01P2_spec hS hD4 htot _ le_rfl).mp hp2
  have hage_raw : (v10RawState C r (intLen C r - 3)).age = 1 := by
    rw [← hfields.2.2.1, ← hfp_fin.2.2.2.1]; exact hage
  have ha := c01_age_after_jump hS hD4 hno3 htot h1 hp (intLen C r - 3 - (k₀ + 1)) (by omega)
  rw [show k₀ + 1 + (intLen C r - 3 - (k₀ + 1)) = intLen C r - 3 by omega, hage_raw] at ha
  have hk_eq : k₀ = intLen C r - 5 := by omega
  subst hk_eq
  have hprev_raw : (v10RawState C r (intLen C r - 3)).prev = .st2 :=
    hfields.2.2.2.2.2.mp (hfp_fin.2.2.2.2.1.mp hprev)
  rw [v10RawState_prev, show intLen C r - 3 + 1 = intLen C r - 2 by omega] at hprev_raw
  exact hp.r1TauAt hS (by omega) hprev_raw

end Clean01Geom

/-! ### Target-node membership for clean `H0` / `H1` nodes -/

section Clean01Tgt

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X} {r : Fin (numIntervals C)}

lemma cleanH1Canon_bounds {cls : H1Cls} {D cid : ℕ} (h : cleanH1Canon cls D = some cid) :
    clean01_isH01Cid cid = true ∧ 7 ≤ D ∧ D ≤ 25 ∧
      (cls ≠ .mid_bf → cls ≠ .mid_1x → D = 7 ∨ D = 8 ∨ D = 9 ∨ D = 15) := by
  unfold cleanH1Canon at h
  have := v10Lookup_spec h (P := fun c => clean01_isH01Cid c = true)
    (Q := fun _ y => 7 ≤ y ∧ y ≤ 25 ∧
      (cls ≠ .mid_bf → cls ≠ .mid_1x → y = 7 ∨ y = 8 ∨ y = 9 ∨ y = 15))
    (by cases cls <;> decide)
  exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2⟩

lemma cleanH0Canon_cases {D cid : ℕ} (h : cleanH0Canon D = some cid) :
    (D = 7 ∧ cid = 3) ∨ (D = 8 ∧ cid = 6) ∨ (D = 9 ∧ cid = 9) ∨ (D = 15 ∧ cid = 12) := by
  unfold cleanH0Canon at h
  split at h <;> simp_all

/-- Right-free predicate of a frozen state (Prop form). -/
def c01RF (s : FrozenState) : Prop := s.prev = .st2 ∧ (s.total = 0 ∨ 2 ≤ s.age)

lemma c01RF_bool (s : FrozenState) :
    (decide (s.prev == .st2) && (decide (s.total == 0) || decide (2 ≤ s.age))) = true ↔ c01RF s := by
  simp [c01RF]

lemma h1ClsOf_r0 {k : ℕ} {s : FrozenState} {p2 o12 : Bool} (h0 : s.total = 0) :
    clean01_h1ClsOf k s p2 o12 = some .r0 := by
  simp [clean01_h1ClsOf, h0]

lemma c01RF_pos {s : FrozenState} (h0 : s.total ≠ 0) (hRF : c01RF s) :
    s.prev = .st2 ∧ 2 ≤ s.age := by
  obtain ⟨hp, h | h⟩ := hRF
  · exact absurd h h0
  · exact ⟨hp, h⟩

lemma h1ClsOf_mid {k : ℕ} {s : FrozenState} {p2 o12 : Bool} (h0 : s.total ≠ 0)
    (hlb : s.leftBusy = false) (hRF : c01RF s) :
    clean01_h1ClsOf k s p2 o12 = some (if p2 then .mid_bf else .mid_1x) := by
  obtain ⟨hp, ha⟩ := c01RF_pos h0 hRF
  simp [clean01_h1ClsOf, h0, hlb, hp, ha]

lemma h1ClsOf_R {k : ℕ} {s : FrozenState} {p2 o12 : Bool} (h0 : s.total ≠ 0)
    (hlb : s.leftBusy = false) (hRF : ¬ c01RF s) :
    clean01_h1ClsOf k s p2 o12 =
      some (if (4 ≤ k ∧ s.age = 1 ∧ s.prevPrev = .st2 ∧ s.prev = .st2 ∧ s.merged = true ∧ p2 = true)
        then .R_1tau else if p2 then .R_02tau_bf else .R_02tau_1x) := by
  by_cases hp : s.prev = .st2
  · have ha : ¬ 2 ≤ s.age := fun ha => hRF ⟨hp, Or.inr ha⟩
    simp [clean01_h1ClsOf, h0, hlb, hp, ha, and_assoc]
  · simp [clean01_h1ClsOf, h0, hlb, hp]

lemma h1ClsOf_L {k : ℕ} {s : FrozenState} {p2 o12 : Bool} (h0 : s.total ≠ 0)
    (hlb : s.leftBusy = true) (hRF : c01RF s) :
    clean01_h1ClsOf k s p2 o12 =
      some (if (4 ≤ k ∧ o12 = true ∧ p2 = true) then .L_1tau
        else if p2 then .L_02tau_bf else .L_02tau_1x) := by
  obtain ⟨hp, ha⟩ := c01RF_pos h0 hRF
  simp [clean01_h1ClsOf, h0, hlb, hp, ha, and_assoc]

lemma h1ClsOf_none {k : ℕ} {s : FrozenState} {p2 o12 : Bool} (h0 : s.total ≠ 0)
    (hlb : s.leftBusy = true) (hRF : ¬ c01RF s) :
    clean01_h1ClsOf k s p2 o12 = none := by
  by_cases hp : s.prev = .st2
  · have ha : ¬ 2 ≤ s.age := fun ha => hRF ⟨hp, Or.inr ha⟩
    simp [clean01_h1ClsOf, h0, hlb, hp, ha]
  · simp [clean01_h1ClsOf, h0, hlb, hp]

/-- The `H0` / `H1` components of the kernel-checked target completeness. -/
lemma clean01_tgt_parts {g : ℕ} (hg : g < clean01_NG) (hk : clean01_gK.get g ≠ 0) :
    (∀ cid, (clean01_gFS.get g).total = 0 → (clean01_gFS.get g).leftBusy = false →
        (clean01_gFS.get g).prev = .st2 →
        cleanH0Canon (clean01_gK.get g + 3) = some cid → g ∈ clean01_tgtNodes.get cid) ∧
    (∀ cls cid, clean01_h1ClsOf (clean01_gK.get g) (clean01_gFS.get g) (clean01_gP2.get g)
          (clean01_gOk12.get g) = some cls →
        cleanH1Canon cls (clean01_gK.get g + 3) = some cid → g ∈ clean01_tgtNodes.get cid) ∧
    (clean01_h1ClsOf (clean01_gK.get g) (clean01_gFS.get g) (clean01_gP2.get g)
          (clean01_gOk12.get g) = none →
        (clean01_gK.get g = 4 → (clean01_gFS.get g).prev ≠ .st1R → g ∈ clean01_tgtNodes.get 15) ∧
        ((clean01_gK.get g = 5 ∨ clean01_gK.get g = 6 ∨ clean01_gK.get g = 12) →
          g ∈ clean01_lrNodes)) := by
  have hT := clean01_tgt_complete hg
  unfold clean01_checkTgtOne at hT
  have hk' : (clean01_gK.get g == 0) = false := by simpa using hk
  simp only [hk', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hT
  obtain ⟨⟨⟨⟨hH0, hH1⟩, _⟩, _⟩, _⟩ := hT
  have hmem : ∀ (l : List ℕ), (l.any fun x => Nat.beq x g) = true → g ∈ l := by
    intro l h
    obtain ⟨x, hx, hxg⟩ := List.any_eq_true.mp h
    have := Nat.eq_of_beq_eq_true hxg; subst this; exact hx
  refine ⟨?_, ?_, ?_⟩
  · intro cid ht hl hp hc
    simp only [ht, hl, hp, hc, beq_self_eq_true, Bool.not_false, Bool.and_self, ↓reduceIte] at hH0
    exact hmem _ hH0
  · intro cls cid hcls hc
    simp only [hcls, hc] at hH1
    exact hmem _ hH1
  · intro hnone
    simp only [hnone] at hH1
    refine ⟨fun h4 hp => ?_, fun h56 => ?_⟩
    · have hpb : ((clean01_gFS.get g).prev != .st1R) = true := by simpa using hp
      simp only [h4, beq_self_eq_true, hpb, Bool.and_self, ↓reduceIte] at hH1
      exact hmem _ hH1
    · have hk4 : (clean01_gK.get g == 4) = false := by
        rcases h56 with h | h | h <;> simp [h]
      have hk56 : (clean01_gK.get g == 5 || clean01_gK.get g == 6 || clean01_gK.get g == 12) = true := by
        rcases h56 with h | h | h <;> simp [h]
      simp only [hk4, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hk56] at hH1
      exact hmem _ hH1

end Clean01Tgt


/-! ### Exact class match: semantic `H0`/`H1` class ⇒ certificate target node -/

section Clean01Match

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X} {r : Fin (numIntervals C)}

lemma c01SF_prev (C : OuterBoundary M.X) (r : Fin (numIntervals C)) :
    (c01SF C r).prev = effectiveLast (v10ColState C r (intLen C r - 4 + 2)) := by
  unfold c01SF; rw [(frozenNormalize_fields 1 _).2.1]; rfl

lemma c01SF_prev_ne_st1R (C : OuterBoundary M.X) (r : Fin (numIntervals C)) :
    (c01SF C r).prev ≠ .st1R := by
  rw [c01SF_prev]; cases v10ColState C r (intLen C r - 4 + 2) <;> simp [effectiveLast]

lemma c01SF_prev_ne_st3 (hno3 : ∀ m < intLen C r - 2, v10ColState C r (m + 1) ≠ .st3)
    (hD4 : 4 ≤ intLen C r) : (c01SF C r).prev ≠ .st3 := by
  rw [c01SF_prev]; exact effectiveLast_ne_st3 (hno3 (intLen C r - 4 + 1) (by omega))

lemma c01RF_capAge (s : FrozenState) : c01RF (capAge s) ↔ c01RF s := by
  show s.prev = .st2 ∧ (s.total = 0 ∨ 2 ≤ min s.age 2) ↔ s.prev = .st2 ∧ (s.total = 0 ∨ 2 ≤ s.age)
  rw [le_min_iff]; simp

lemma c01_rClosed_eq_total {s : FrozenState} (hrt : s.rTele = 0) (hh6 : s.has60 = false) :
    s.rClosed = s.total := by
  simp [FrozenState.total, runDefect, hrt, hh6]

/-- The H1 semantic class of the strip is the class of the certificate node reached by the
cap-1 trajectory; the both-flanks-busy `r0` class of length `8, 9, 15` lands in `clean01_lrNodes`. -/
theorem c01_h1_tgt (hS : CleanStrip C r)
    (hno3 : ∀ m < intLen C r - 2, v10ColState C r (m + 1) ≠ .st3)
    (htot : (v10RawState C r (intLen C r - 3)).total ≤ 1)
    (hlt : clean01_gidOf (intLen C r - 3) (c01SF C r) (c01P2 C r (intLen C r - 3))
      (c01Ok C r (intLen C r - 3)) < clean01_NG)
    (hinvF : (c01SF C r).rClosed ≤ 1 ∧ (c01SF C r).rTele = 0 ∧ (c01SF C r).has60 = false ∧
      -1 ≤ (c01SF C r).age)
    {cls : H1Cls} {cid : ℕ} (hcanon : cleanH1Canon cls (intLen C r) = some cid)
    (hcls : H1ClsMatches C r cls) :
    clean01_gidOf (intLen C r - 3) (c01SF C r) (c01P2 C r (intLen C r - 3))
        (c01Ok C r (intLen C r - 3)) ∈ clean01_tgtNodes.get cid ∨
      clean01_gidOf (intLen C r - 3) (c01SF C r) (c01P2 C r (intLen C r - 3))
        (c01Ok C r (intLen C r - 3)) ∈ clean01_lrNodes := by
  obtain ⟨_, hD7, hD25, hD_non⟩ := cleanH1Canon_bounds hcanon
  have hD4 : 4 ≤ intLen C r := by omega
  obtain ⟨hrc, hrt, hh6, hag⟩ := hinvF
  obtain ⟨hk_eq, hs_eq, hp2_eq, ho12_eq⟩ := clean01_decode_state hlt (by omega) hrc hrt hh6 hag
  have hk_ne : clean01_gK.get (clean01_gidOf (intLen C r - 3) (c01SF C r) (c01P2 C r (intLen C r - 3))
      (c01Ok C r (intLen C r - 3))) ≠ 0 := by rw [← hk_eq]; omega
  obtain ⟨_, hH1, hNone⟩ := clean01_tgt_parts hlt hk_ne
  rw [← hk_eq, ← hs_eq, ← hp2_eq, ← ho12_eq] at hH1 hNone
  rw [show intLen C r - 3 + 3 = intLen C r by omega] at hH1
  have htotF := c01_tot_sF hS hD4 htot
  have hlfF := c01_lf_sF hS hD4 htot
  have hrfF := c01_rf_sF hS hD4 htot
  have hrc_tot := c01_rClosed_eq_total hrt hh6
  have hp2iff := c01P2_iff hS hD4 htot
  have hca_tot : (capAge (c01SF C r)).total = (v10RawState C r (intLen C r - 3)).total := htotF
  have hca_lb : (capAge (c01SF C r)).leftBusy = (c01SF C r).leftBusy := rfl
  have hRF_iff : c01RF (capAge (c01SF C r)) ↔
      (v10RawState C r (intLen C r - 3)).rightFree (intLen C r - 2) = true := by
    rw [c01RF_capAge, ← hrfF]
    simp only [c01RF, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  have hLB_of_lf : (v10RawState C r (intLen C r - 3)).leftFree (intLen C r - 2) = true →
      (capAge (c01SF C r)).leftBusy = false := by
    intro h; rw [← hlfF] at h; rw [hca_lb]; simpa using h
  have hLB_of_nlf : (v10RawState C r (intLen C r - 3)).leftFree (intLen C r - 2) = false →
      (capAge (c01SF C r)).leftBusy = true := by
    intro h; rw [← hlfF] at h; rw [hca_lb]; simpa using h
  have hRF_of_nrf : (v10RawState C r (intLen C r - 3)).rightFree (intLen C r - 2) = false →
      ¬ c01RF (capAge (c01SF C r)) := by
    intro h hc; rw [hRF_iff.mp hc] at h; cases h
  -- total = 1 simplifications of the decoded control flags
  have hflags : (v10RawState C r (intLen C r - 3)).total = 1 →
      (decide ((c01SF C r).rClosed = 1) && c01P2 C r (intLen C r - 3)) = c01P2 C r (intLen C r - 3) ∧
      (intLen C r - 3 ≤ 13 →
        (decide (intLen C r - 3 ≤ 13) && decide ((c01SF C r).rClosed = 1) && c01P2 C r (intLen C r - 3) &&
          c01Ok C r (intLen C r - 3)) = (c01P2 C r (intLen C r - 3) && c01Ok C r (intLen C r - 3))) := by
    intro h1
    have : (c01SF C r).rClosed = 1 := by rw [hrc_tot, htotF, h1]
    refine ⟨by simp [this], fun h13 => by simp [this, h13]⟩
  have hne0 : (v10RawState C r (intLen C r - 3)).total = 1 → (capAge (c01SF C r)).total ≠ 0 := by
    intro h1; rw [hca_tot, h1]; exact one_ne_zero
  have hp2T : (∃ k₀, V10H1Pipe2 C r k₀) → c01P2 C r (intLen C r - 3) = true := hp2iff.mpr
  have hp2F : (¬ ∃ k₀, V10H1Pipe2 C r k₀) → c01P2 C r (intLen C r - 3) = false := by
    intro h; cases hc : c01P2 C r (intLen C r - 3)
    · rfl
    · exact absurd (hp2iff.mp hc) h
  cases cls
  -- r0
  · have hD4c := hD_non (by decide) (by decide)
    rcases hcls with ⟨h0, _, _⟩ | ⟨h1, hlf, hrf⟩
    · exact Or.inl (hH1 .r0 cid (h1ClsOf_r0 (by rw [hca_tot, h0])) hcanon)
    · have hnone := h1ClsOf_none (k := intLen C r - 3)
        (p2 := decide ((c01SF C r).rClosed = 1) && c01P2 C r (intLen C r - 3))
        (o12 := decide (intLen C r - 3 ≤ 13) && decide ((c01SF C r).rClosed = 1) &&
          c01P2 C r (intLen C r - 3) && c01Ok C r (intLen C r - 3))
        (hne0 h1) (hLB_of_nlf hlf) (hRF_of_nrf hrf)
      obtain ⟨h15, hlr⟩ := hNone hnone
      rcases hD4c with h7 | h8 | h9 | h15'
      · left
        have hcid : cid = 15 := by
          rw [h7] at hcanon
          have : cleanH1Canon .r0 7 = some 15 := by decide
          rw [this] at hcanon; exact (Option.some.inj hcanon).symm
        rw [hcid]
        exact h15 (by omega) (c01SF_prev_ne_st1R C r)
      · exact Or.inr (hlr (by omega))
      · exact Or.inr (hlr (by omega))
      · exact Or.inr (hlr (by omega))
  -- mid_bf
  · obtain ⟨h1, hlf, hrf, hp⟩ := hcls
    left; apply hH1 .mid_bf cid _ hcanon
    rw [h1ClsOf_mid (hne0 h1) (hLB_of_lf hlf) (hRF_iff.mpr hrf), (hflags h1).1, hp2T hp]; rfl
  -- mid_1x
  · obtain ⟨h1, hlf, hrf, hp⟩ := hcls
    left; apply hH1 .mid_1x cid _ hcanon
    rw [h1ClsOf_mid (hne0 h1) (hLB_of_lf hlf) (hRF_iff.mpr hrf), (hflags h1).1, hp2F hp]; rfl
  -- L_02tau_bf
  · obtain ⟨h1, hlf, hrf, hnt, hp⟩ := hcls
    have hD13 : intLen C r - 3 ≤ 13 := by rcases hD_non (by decide) (by decide) with h | h | h | h <;> omega
    left; apply hH1 .L_02tau_bf cid _ hcanon
    rw [h1ClsOf_L (hne0 h1) (hLB_of_nlf hlf) (hRF_iff.mpr hrf), (hflags h1).1, (hflags h1).2 hD13, hp2T hp]
    have hcond : ¬ (4 ≤ intLen C r - 3 ∧ (true && c01Ok C r (intLen C r - 3)) = true ∧ true = true) := by
      rintro ⟨h4, hok, _⟩
      exact hnt ⟨by omega, c01_tau_of_L1 hS (by omega) hno3 htot (by simpa using hok)⟩
    rw [if_neg hcond]; rfl
  -- L_02tau_1x
  · obtain ⟨h1, hlf, hrf, hnt, hp⟩ := hcls
    have hD13 : intLen C r - 3 ≤ 13 := by rcases hD_non (by decide) (by decide) with h | h | h | h <;> omega
    left; apply hH1 .L_02tau_1x cid _ hcanon
    rw [h1ClsOf_L (hne0 h1) (hLB_of_nlf hlf) (hRF_iff.mpr hrf), (hflags h1).1, (hflags h1).2 hD13, hp2F hp]
    simp
  -- L_1tau
  · obtain ⟨h1, hlf, hrf, hD7', hL⟩ := hcls
    have hD13 : intLen C r - 3 ≤ 13 := by rcases hD_non (by decide) (by decide) with h | h | h | h <;> omega
    obtain ⟨hok, hp2⟩ := c01_L1_of_tau hS hD7' hno3 htot hL
    left; apply hH1 .L_1tau cid _ hcanon
    rw [h1ClsOf_L (hne0 h1) (hLB_of_nlf hlf) (hRF_iff.mpr hrf), (hflags h1).1, (hflags h1).2 hD13, hp2, hok]
    rw [if_pos ⟨by omega, rfl, rfl⟩]
  -- R_02tau_bf
  · obtain ⟨h1, hlf, hrf, hnt, hp⟩ := hcls
    left; apply hH1 .R_02tau_bf cid _ hcanon
    rw [h1ClsOf_R (hne0 h1) (hLB_of_lf hlf) (hRF_of_nrf hrf), (hflags h1).1, hp2T hp]
    have hcond : ¬ (4 ≤ intLen C r - 3 ∧ (capAge (c01SF C r)).age = 1 ∧ (capAge (c01SF C r)).prevPrev = .st2 ∧
        (capAge (c01SF C r)).prev = .st2 ∧ (capAge (c01SF C r)).merged = true ∧ true = true) := by
      rintro ⟨h4, hage, _, hprev, _, _⟩
      have hage' : (c01SF C r).age = 1 := by
        have : min (c01SF C r).age 2 = 1 := hage
        rcases min_cases (c01SF C r).age 2 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      exact hnt ⟨by omega, c01_tau_of_R1 hS (by omega) hno3 htot (hp2T hp) hage' hprev⟩
    rw [if_neg hcond]; rfl
  -- R_02tau_1x
  · obtain ⟨h1, hlf, hrf, hnt, hp⟩ := hcls
    left; apply hH1 .R_02tau_1x cid _ hcanon
    rw [h1ClsOf_R (hne0 h1) (hLB_of_lf hlf) (hRF_of_nrf hrf), (hflags h1).1, hp2F hp]
    simp
  -- R_1tau
  · obtain ⟨h1, hlf, hrf, hD7', hR⟩ := hcls
    obtain ⟨hp2, hage, hpp, hprev, hmerged⟩ := c01_R1_of_tau hS hD7' hno3 htot hR
    left; apply hH1 .R_1tau cid _ hcanon
    rw [h1ClsOf_R (hne0 h1) (hLB_of_lf hlf) (hRF_of_nrf hrf), (hflags h1).1, hp2]
    have hage' : (capAge (c01SF C r)).age = 1 := by
      show min (c01SF C r).age 2 = 1
      rw [hage]; rfl
    rw [if_pos ⟨by omega, hage', hpp, hprev, hmerged, rfl⟩]

/-- The H0 semantic class lands in the certificate target of `cleanH0Canon`. -/
theorem c01_h0_tgt (hS : CleanStrip C r) (hD4 : 4 ≤ intLen C r) (hD26 : intLen C r ≤ 26)
    (htot : (v10RawState C r (intLen C r - 3)).total = 0)
    (hlt : clean01_gidOf (intLen C r - 3) (c01SF C r) (c01P2 C r (intLen C r - 3))
      (c01Ok C r (intLen C r - 3)) < clean01_NG)
    (hinvF : (c01SF C r).rClosed ≤ 1 ∧ (c01SF C r).rTele = 0 ∧ (c01SF C r).has60 = false ∧
      -1 ≤ (c01SF C r).age)
    {cid : ℕ} (hcanon : cleanH0Canon (intLen C r) = some cid)
    (hlf : (v10RawState C r (intLen C r - 3)).leftFree (intLen C r - 2) = true)
    (hrf : (v10RawState C r (intLen C r - 3)).rightFree (intLen C r - 2) = true) :
    clean01_gidOf (intLen C r - 3) (c01SF C r) (c01P2 C r (intLen C r - 3))
        (c01Ok C r (intLen C r - 3)) ∈ clean01_tgtNodes.get cid := by
  have htot' : (v10RawState C r (intLen C r - 3)).total ≤ 1 := by omega
  obtain ⟨hrc, hrt, hh6, hag⟩ := hinvF
  obtain ⟨hk_eq, hs_eq, _, _⟩ := clean01_decode_state hlt (by omega) hrc hrt hh6 hag
  have hk_ne : clean01_gK.get (clean01_gidOf (intLen C r - 3) (c01SF C r) (c01P2 C r (intLen C r - 3))
      (c01Ok C r (intLen C r - 3))) ≠ 0 := by rw [← hk_eq]; omega
  obtain ⟨hH0, _, _⟩ := clean01_tgt_parts hlt hk_ne
  rw [← hk_eq, ← hs_eq] at hH0
  rw [show intLen C r - 3 + 3 = intLen C r by omega] at hH0
  have htotF := c01_tot_sF hS hD4 htot'
  have hlfF := c01_lf_sF hS hD4 htot'
  have hrfF := c01_rf_sF hS hD4 htot'
  refine hH0 cid (htotF.trans htot) ?_ ?_ hcanon
  · rw [← hlfF] at hlf; show (c01SF C r).leftBusy = false; simpa using hlf
  · rw [← hrfF] at hrf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hrf
    exact hrf.1

end Clean01Match

/-! ### Geometry of the `em_out = 2` exit, the `LR` refutation, and the `H0`/`H1` step -/

section Clean01Step

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}

lemma c01SF_is3 {r : Fin (numIntervals C)}
    (hno3 : ∀ m < intLen C r - 2, v10ColState C r (m + 1) ≠ .st3)
    (hD4 : 4 ≤ intLen C r) : (c01SF C r).prev.is3 = false := by
  have hne := c01SF_prev_ne_st3 hno3 hD4
  revert hne
  cases (c01SF C r).prev <;> intro hne <;> first | rfl | exact absurd rfl hne

/-- Exit corner hypothesis of the `M1In` executors from the `em = 2` junction fact. -/
lemma corner_qB_of_em2 {r : Fin (numIntervals C)} (hS : CleanStrip C r) (hD : 3 ≤ intLen C r)
    (sOpt : Option Plane)
    (hs2 : (cornerUpperL_gen C r (intLen C r - 3) \
      (match sOpt with | none => ∅ | some s => {s})).card ≤ 1)
    (hs1 : ∀ s, sOpt = some s →
      s ∈ apexUpper C r (intLen C r - 3) ∩ cornerUpperL_gen C r (intLen C r - 3)) :
    v10ColState C r (intLen C r - 2) ≠ .st3 →
      (cornerUpperL_gen C r (intLen C r - 3)).card ≤ 1 ∨
      ((cornerUpperL_gen C r (intLen C r - 3)).card ≤ 2 ∧
        ∀ sm, (if v10ColState C r (intLen C r - 2) = .st1R then none
            else v10RightSlot C r (intLen C r - 2)) = some sm →
          dist (ivQ C r (intLen C r - 2 + 1)) sm = 1) := by
  classical
  intro _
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
      have hj : 1 ≤ intLen C r - 2 := by omega
      have hu1 : s ∈ v10Upper C r (intLen C r - 2) := by
        have : v10Upper C r (intLen C r - 2) = apexUpper C r (intLen C r - 3) := by
          rw [← v10Upper_succ]; congr 1; omega
        rw [this]; exact hsU
      have hu2 : s ∈ v10Upper C r (intLen C r - 2 + 1) := by
        rw [v10Upper_succ]
        have := Finset.mem_of_mem_erase hsC
        rwa [show intLen C r - 3 + 1 = intLen C r - 2 by omega] at this
      have heq := v10Upper_shared_eq hS hj (by omega) hu1 hu2
      have hd : dist (ivQ C r (intLen C r - 2 + 1)) s = 1 := by
        rw [v10Upper_eq (by omega)] at hu2
        exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu2).1).2
      have hne : s ≠ ivP C r (intLen C r - 2 + 1) := by
        rw [v10Upper_eq hj] at hu1
        intro he; exact (Finset.mem_sdiff.mp hu1).2 (by simp [he])
      have hmt : MergedAt C r (intLen C r - 2) := by
        refine ⟨?_, ?_⟩
        · rw [← heq]; exact apexUpper_mem_X hsU
        · rw [← heq]; exact hne
      split_ifs at hsm with h1R
      unfold v10RightSlot at hsm
      split_ifs at hsm with hR
      obtain ⟨A, hA⟩ := v10ChosenSpan_exists hS hj (by omega) ⟨s, hu1⟩
      have hsm' : sm = A.s := by
        simp only [v10RightPoint, hA, Option.map_some, Option.getD_some] at hsm
        exact (Option.some.inj hsm).symm
      rw [hsm', A.right_merge_all hS hj (by omega) hmt, ← heq]; exact hd

lemma h01_cid_facts {cid : ℕ} (h : clean01_isH01Cid cid = true) :
    clean01_isMultiCid cid = true ∧ clean01_isMnteCid cid = false ∧
      clean01_isM5eCid cid = false ∧ cid ≠ 0 := by
  obtain ⟨x, hx, hb⟩ := List.any_eq_true.mp h
  have hxe : x = cid := Nat.eq_of_beq_eq_true hb
  subst hxe
  clear h hb
  revert x; decide

lemma cleanH1Canon_noneL {cls : H1Cls} {D cid : ℕ} (hfl : cls.flL = .none)
    (h : cleanH1Canon cls D = some cid) : h1NoneLCids.contains cid = true := by
  obtain ⟨_, _, hD25, _⟩ := cleanH1Canon_bounds h
  have aux : ∀ D' < 26, (match cleanH1Canon cls D' with
      | none => true | some c => h1NoneLCids.contains c) = true := by
    cases cls <;> first | (exact absurd hfl (by decide)) | decide
  have := aux D (by omega)
  rw [h] at this; exact this

/-- A mergeable incoming junction excludes the flank-less `h1` classes. -/
lemma h1_flL_ne_none {tR : FlankTagV9} {n : ℕ} (hn : n < 510) {cls : H1Cls} {D : ℕ}
    (hc : cleanH1Canon cls D = some (v10DPCanon n))
    (hmg : FlankTagV9.mergeable tR (V10ExpectedMeta n).flL.tag = true) : cls.flL ≠ .none := by
  intro hfl
  have hcon : h1NoneLCids.contains (V10ExpectedMeta n).canonId = true := cleanH1Canon_noneL hfl hc
  have hrow := meta_all_of_rows metaChkH1NoneL_all hn
  unfold metaChkH1NoneL at hrow
  rw [hcon] at hrow
  simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at hrow
  rw [hrow] at hmg
  cases tR <;> simp [V10FlankMeta.tag, FlankTagV9.mergeable] at hmg

/-- The both-flanks-busy `h1` leaf (`lrNodes`) is refuted as a single interval. -/
theorem c01_lr_refute {r : Fin (numIntervals C)} (hS : CleanStrip C r) (hD4 : 4 ≤ intLen C r)
    (hD26 : intLen C r ≤ 26) (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hno3 : ∀ m < intLen C r - 2, v10ColState C r (m + 1) ≠ .st3)
    (htot : (v10RawState C r (intLen C r - 3)).total ≤ 1)
    (hlr : clean01_gidOf (intLen C r - 3) (c01SF C r) (c01P2 C r (intLen C r - 3))
      (c01Ok C r (intLen C r - 3)) ∈ clean01_lrNodes) : False := by
  have hc1 := effectiveFirst_ne_st1L (v10ColState C r 1)
  have hc3 := effectiveFirst_ne_st3 (hno3 0 (by omega))
  have hpin0 : poolGet (clean01_inpPin.get 0) = (.std [DP13.initP0 1], false) := by
    have h0 : clean01_inpPin.get 0 = 0 := by decide
    rw [h0]; rfl
  obtain ⟨hg0, hinit⟩ := clean01_init_std (iid := 0) (by decide) hpin0 _ hc1 hc3
  have hf0 : clean01_inpFirst.get 0 = true := by decide
  have he0 : clean01_inpEm.get 0 = 0 := by decide
  rw [hf0, he0] at hinit
  obtain ⟨hc0, hstep, hfin, hcL, hltL, hinvF⟩ := clean01_run hS hD4 hD26 hno3 htot hg0 0
  have hcl := clean01_close_h1_LR hltL hlr
  obtain ⟨_, hs_eq, _, _⟩ := clean01_decode_state hltL (by omega) hinvF.1 hinvF.2.1 hinvF.2.2.1
    hinvF.2.2.2
  dsimp only at hcl
  rw [← hs_eq] at hcl
  have his3 : (c01SF C r).prev.is3 = false := c01SF_is3 hno3 hD4
  have hg := single_ruleWindowGeom (C := C) (r := r) (by omega)
    (cleanStrip_intTEff_nonneg hS (by omega))
    (by have hd := ddeg_pos; push_cast at hT ⊢; linarith)
    (cleanStrip_intervalFlags hS (by omega))
  exact clean_v10_refute_single_ctrl hg (single_windowChordFree true true) rfl (fun _ => rfl)
    (fun h => by simp [singleRule] at h) (fun h => by simp [singleRule] at h)
    rfl rfl (by simpa [cycShift_zero_eq] using hS) (by simp only [cycShift_zero_eq]; omega)
    (by simpa [cycShift_zero_eq] using hReal_le_three_of_lt_1200 hS (by omega) hT)
    (cap := 1) (clean01_table 0) (clean01_closedOK 0) (c01Ctrl C r)
    (fun k hk => by
      simp only [cycShift_zero_eq] at hk ⊢
      exact hstep k hk)
    (fun _ => by
      simp only [cycShift_zero_eq]
      exact hfin)
    clean01_close0Pool (by decide)
    ⟨fun h3 => by simp only [cycShift_zero_eq] at h3; omega,
     fun _ => by
      simp only [cycShift_zero_eq, singleRule, List.getD_eq_getElem?_getD]
      rw [hc0]; exact hinit⟩
    (fun _ => by
      simp only [cycShift_zero_eq]
      show poolLeBool DP13.leBool clean01_close0Pool (poolExtractRunToFrontier true
        (c01SF C r).prevPrev.hasR (c01SF C r).prev.hasR (c01SF C r).prev.hasL (c01SF C r).merged
        (c01SF C r).prev.is3 false 0
        ((clean01_table 0).poolAt (c01Ctrl C r (intLen C r - 4 + 1)))) = true
      rw [his3, hcL]; exact hcl)

variable {nodeGeom : ℕ → GeomBlockSpec} {I em : Fin (numIntervals C) → ℕ}
  {r0 : Fin (numIntervals C)} {rule : RuleSpec}
  {t eid pid_in pid_out em_in em_out : ℕ} {is_first : Bool}

/-- Generic `Clean01` step for a clean `h ≤ 1` node whose trajectory leaf is a certificate target. -/
theorem step_clean01_h01
    (X : StepCtx C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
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
  have hc1 := effectiveFirst_ne_st1L (v10ColState C (cycShift (numIntervals_pos C) r0 t) 1)
  have hc3 := effectiveFirst_ne_st3 (hno3 0 (by omega))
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
  have hreal := hReal_le_three_of_lt_1200 hS (by omega) hT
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
    simp only [effectiveFirst_st2_iff] at h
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
theorem step_cleanH0
    (X : StepCtx C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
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
  exact step_clean01_h01 X rfl hS hD.1 hD.2.1 hT hno3 (by omega) hD.2.2 (fun _ => hLF)
    (fun hlt hinvF => c01_h0_tgt hS (by omega) (by omega) htot hlt hinvF hc hlf hrf)

/-- Family 2, clean `h = 1` nodes. -/
theorem step_cleanH1
    (X : StepCtx C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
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
  refine step_clean01_h01 X rfl hS hD7 hD25 hT hno3 htot hH01 (fun h1 => ?_)
    (fun hlt hinvF => (c01_h1_tgt hS hno3 htot hlt hinvF hc hcls).resolve_right
      (fun hlr => c01_lr_refute hS (by omega) (by omega) hT hno3 htot hlr))
  have hj := (X.em1_in h1).2
  have hne := h1_flL_ne_none X.node_lt hc hj.2.2.2.2.2.2.2
  cases cls <;> first
    | exact absurd rfl hne
    | exact hfl rfl
    | exact (hL1 rfl).1

end Clean01Step

/-! ### Clean01 end-defect (`m5e` / `mnte`) nodes -/

section Clean01End

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}

/-- Canon ids of end-defect / double-end nodes whose expected left flank is `none`. -/
def endNoneLCids : List ℕ :=
  [97, 100, 103, 106, 109, 112, 115, 118, 121, 130, 145, 147, 149, 151, 153, 155, 157, 159, 161,
   163, 165, 167, 169, 171, 173, 175, 177, 179, 181, 183, 185, 187, 189, 191, 193, 203, 205, 207,
   209, 211, 233, 235, 237, 239, 241, 242, 244, 245, 247, 248]

def metaChkEndNoneL (m : V10NodeMeta) : Bool :=
  !(endNoneLCids.contains m.canonId) || m.flL == .none

theorem metaChkEndNoneL_all : v10ExpectedRows.all metaChkEndNoneL = true := by decide

/-- A node of `endNoneLCids` has no mergeable incoming junction. -/
lemma noneL_not_mergeable {tR : FlankTagV9} {n : ℕ} (hn : n < 510)
    (hc : endNoneLCids.contains (v10DPCanon n) = true)
    (hmg : FlankTagV9.mergeable tR (V10ExpectedMeta n).flL.tag = true) : False := by
  have hcon : endNoneLCids.contains (V10ExpectedMeta n).canonId = true := hc
  have hrow := meta_all_of_rows metaChkEndNoneL_all hn
  unfold metaChkEndNoneL at hrow
  rw [hcon] at hrow
  simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at hrow
  rw [hrow] at hmg
  cases tR <;> simp [V10FlankMeta.tag, FlankTagV9.mergeable] at hmg

/-- `em_in = 1` is impossible at a node of `endNoneLCids`. -/
lemma em1_in_noneL {nodeGeom : ℕ → GeomBlockSpec} {I em : Fin (numIntervals C) → ℕ}
    {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    {t eid pid_in pid_out em_in em_out : ℕ} {is_first : Bool}
    (X : StepCtx C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
    (h1 : em_in = 1)
    (hc : endNoneLCids.contains (v10DPCanon (rule.nodes[t]'X.ht)) = true) : False :=
  noneL_not_mergeable X.node_lt hc (X.em1_in h1).2.2.2.2.2.2.2.2

lemma end_cid_kind {cid : ℕ} {b : Bool}
    (h : (if b then clean01_isM5eCid cid else clean01_isMnteCid cid) = true) :
    clean01_isH01Cid cid = false ∧ clean01_isM5eCid cid = b ∧ clean01_isMnteCid cid = !b ∧
      cid ≠ 0 := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨x, hx, hb⟩ := List.any_eq_true.mp h
    have hxe : x = cid := Nat.eq_of_beq_eq_true hb
    subst hxe
    clear h hb
    revert x; decide
  · simp only [↓reduceIte] at h
    obtain ⟨x, hx, hb⟩ := List.any_eq_true.mp h
    have hxe : x = cid := Nat.eq_of_beq_eq_true hb
    subst hxe
    clear h hb
    revert x; decide

lemma endH2Canon_facts {etL fl : Bool} {n cid : ℕ}
    (h : endH2Canon (if etL then EndKind.m5e else EndKind.mnte) fl n = some cid) :
    (if etL then clean01_isM5eCid cid else clean01_isMnteCid cid) = true ∧
    ((n = 1 ∧ clean01_isD3Cid cid = true ∧ endNoneLCids.contains cid = true) ∨
      (5 ≤ n ∧ n ≤ 25 ∧ clean01_isMultiCid cid = true ∧ fl = true)) := by
  unfold endH2Canon at h
  exact v10Lookup_spec h
    (P := fun c => (if etL then clean01_isM5eCid c else clean01_isMnteCid c) = true)
    (Q := fun c y => (y = 1 ∧ clean01_isD3Cid c = true ∧ endNoneLCids.contains c = true) ∨
      (5 ≤ y ∧ y ≤ 25 ∧ clean01_isMultiCid c = true ∧ fl = true))
    (by cases etL <;> cases fl <;> decide)

lemma endH3SetCanon_facts {etL : Bool} {n cid : ℕ}
    (h : endH3SetCanon (if etL then EndKind.m5e else EndKind.mnte) n = some cid) :
    (if etL then clean01_isM5eCid cid else clean01_isMnteCid cid) = true ∧
    (endNoneLCids.contains cid = true ∧
      ((n = 1 ∧ clean01_isD3Cid cid = true) ∨ (5 ≤ n ∧ n ≤ 25 ∧ clean01_isMultiCid cid = true))) := by
  unfold endH3SetCanon at h
  exact v10Lookup_spec h
    (P := fun c => (if etL then clean01_isM5eCid c else clean01_isMnteCid c) = true)
    (Q := fun c y => endNoneLCids.contains c = true ∧
      ((y = 1 ∧ clean01_isD3Cid c = true) ∨ (5 ≤ y ∧ y ≤ 25 ∧ clean01_isMultiCid c = true)))
    (by cases etL <;> decide)

lemma endH3ClsCanon_facts {etL : Bool} {cls : H3Cls} {n cid : ℕ}
    (h : endH3ClsCanon (if etL then EndKind.m5e else EndKind.mnte) cls n = some cid) :
    (if etL then clean01_isM5eCid cid else clean01_isMnteCid cid) = true ∧
    (5 ≤ n ∧ n ≤ 25 ∧ clean01_isMultiCid cid = true ∧
      (cls = .r0 → endNoneLCids.contains cid = true) ∧ (cls = .tau_bf → n ≤ 15)) := by
  unfold endH3ClsCanon at h
  exact v10Lookup_spec h
    (P := fun c => (if etL then clean01_isM5eCid c else clean01_isMnteCid c) = true)
    (Q := fun c y => 5 ≤ y ∧ y ≤ 25 ∧ clean01_isMultiCid c = true ∧
      (cls = .r0 → endNoneLCids.contains c = true) ∧ (cls = .tau_bf → y ≤ 15))
    (by cases etL <;> cases cls <;> decide)

variable {r : Fin (numIntervals C)}

/-- Final data of the cap-1 sub-strip trajectory on `clean01_table`. -/
def C01SubFinal {sz : ℕ} (ctx : SubStripCtx C r 0 sz) (p2 o12 : Bool) : Prop :=
  clean01_gidOf (sz - 1) (frozenNormalize 1 (ctx.subRawState (sz - 1))) p2 o12 < clean01_NG ∧
  ((frozenNormalize 1 (ctx.subRawState (sz - 1))).rClosed ≤ 1 ∧
    (frozenNormalize 1 (ctx.subRawState (sz - 1))).rTele = 0 ∧
    (frozenNormalize 1 (ctx.subRawState (sz - 1))).has60 = false ∧
    -1 ≤ (frozenNormalize 1 (ctx.subRawState (sz - 1))).age) ∧
  (frozenNormalize 1 (ctx.subRawState (sz - 1))).total = (ctx.subRawState (sz - 1)).total ∧
  (p2 = true ↔ ∃ k₀, k₀ + 1 < sz ∧ (ctx.subRawState k₀).total = 0 ∧
    (ctx.subRawState (k₀ + 1)).total = 1 ∧ ctx.SubIsPipe2Step k₀) ∧
  ((p2 && o12) = true ↔ ∃ k₀, k₀ + 1 < sz ∧ (ctx.subRawState k₀).total = 0 ∧
    (ctx.subRawState (k₀ + 1)).total = 1 ∧ ctx.SubIsPipe2Step k₀ ∧ k₀ = 1 ∧ 3 ≤ sz ∧
    ctx.subColState 0 = .st2)

/-- **Clean01 sub-strip run.** The cap-1 trajectory of a clean end-defect sub-strip is a path in
every `clean01_table iid`. -/
theorem c01sub_run {sz : ℕ} (ctx : SubStripCtx C r 0 sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) (hsz2 : 2 ≤ sz) (hsz24 : sz ≤ 24)
    (hg0 : clean01_gidOf 0 (frozenInit (ctx.subColState 0)) false false < clean01_NG) (iid : ℕ) :
    ∃ (ctrl : ℕ → ℕ) (p2 o12 : Bool),
      ctrl 0 = clean01_gidOf 0 (frozenInit (ctx.subColState 0)) false false ∧
      (∀ k < sz - 1, (ctrl k, ctrl (k + 1),
        (ctx.subRawBranch k).params (ctx.subRawState k) (ctx.subColState (k + 1))) ∈
          (clean01_table iid).edges) ∧
      ctrl (sz - 1) =
        clean01_gidOf (sz - 1) (frozenNormalize 1 (ctx.subRawState (sz - 1))) p2 o12 ∧
      C01SubFinal ctx p2 o12 := by
  classical
  obtain ⟨p2Seq, hp2_0, hp2_S⟩ : ∃ p2Seq : ℕ → Bool, p2Seq 0 = false ∧
      ∀ j, p2Seq (j + 1) =
        clean01_nextP2 (subNormState ctx 1 j) (subNormState ctx 1 (j + 1)) (ctx.subColState (j + 1))
          (ctx.subRawBranch j) (p2Seq j) :=
    ⟨Nat.rec false fun j acc =>
      clean01_nextP2 (subNormState ctx 1 j) (subNormState ctx 1 (j + 1)) (ctx.subColState (j + 1))
        (ctx.subRawBranch j) acc, rfl, fun _ => rfl⟩
  obtain ⟨ok12Seq, hok_0, hok_S⟩ : ∃ ok12Seq : ℕ → Bool, ok12Seq 0 = false ∧
      ∀ j, ok12Seq (j + 1) =
        clean01_nextOk12 j (subNormState ctx 1 j) (subNormState ctx 1 (j + 1)) (ctx.subColState (j + 1))
          (ctx.subRawBranch j) (ok12Seq j) :=
    ⟨Nat.rec false fun j acc =>
      clean01_nextOk12 j (subNormState ctx 1 j) (subNormState ctx 1 (j + 1)) (ctx.subColState (j + 1))
        (ctx.subRawBranch j) acc, rfl, fun _ => rfl⟩
  have hp2_S' : ∀ j, p2Seq (j + 1) =
      clean1_nextP2 (subNormState ctx 1 j) (subNormState ctx 1 (j + 1)) (ctx.subColState (j + 1))
        (ctx.subRawBranch j) (p2Seq j) := fun j => by rw [hp2_S j, clean01_nextP2_eq]
  have hok_S' : ∀ j, ok12Seq (j + 1) =
      clean1_nextOk12 j (subNormState ctx 1 j) (subNormState ctx 1 (j + 1)) (ctx.subColState (j + 1))
        (ctx.subRawBranch j) (ok12Seq j) := fun j => by rw [hok_S j, clean01_nextOk12_eq]
  have hseq_spec : ∀ j < sz,
      (p2Seq j = true ↔
        ∃ k₀, k₀ < j ∧ (ctx.subRawState k₀).total = 0 ∧ (ctx.subRawState (k₀ + 1)).total = 1 ∧
          ctx.SubIsPipe2Step k₀) ∧
      (ok12Seq j = true ↔
        ∃ k₀, k₀ < j ∧ (ctx.subRawState k₀).total = 0 ∧ (ctx.subRawState (k₀ + 1)).total = 1 ∧
          ctx.SubIsPipe2Step k₀ ∧ k₀ = 1 ∧ ctx.subColState 0 = .st2) := by
    intro j hj; induction j with
    | zero => simp [hp2_0, hok_0]
    | succ m ih =>
      obtain ⟨ihp, iho⟩ := ih (by omega)
      have htot_m := sub_norm1_total ctx hsmall (by omega : m < sz)
      have htot_m1 := sub_norm1_total ctx hsmall hj
      have hle_m := ctx.sub_raw_total_le_one hsmall (by omega : m < sz)
      have hle_m1 := ctx.sub_raw_total_le_one hsmall hj
      have hmono := ctx.subRawState_total_mono hsmall (Nat.le_succ m) hj
      rw [hp2_S' m, hok_S' m]; unfold clean1_nextP2 clean1_nextOk12
      rw [htot_m, htot_m1]
      by_cases ht1 : (ctx.subRawState (m + 1)).total = 0
      · simp only [ht1, ↓reduceIte, Bool.false_eq_true, false_iff, not_exists]
        refine ⟨fun k₀ ⟨hk0, _, h1, _⟩ => ?_, fun k₀ ⟨hk0, _, h1, _⟩ => ?_⟩
        · have := ctx.subRawState_total_mono hsmall (show k₀ + 1 ≤ m + 1 by omega) hj; omega
        · have := ctx.subRawState_total_mono hsmall (show k₀ + 1 ≤ m + 1 by omega) hj; omega
      · have h1 : (ctx.subRawState (m + 1)).total = 1 := by omega
        by_cases ht0 : (ctx.subRawState m).total = 0
        · simp only [ht1, ↓reduceIte]
          simp only [ht0, h1, and_self, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
            decide_eq_true_eq]
          constructor
          · rw [and_assoc, and_assoc, ← sub_isPipe2Step_iff ctx hsmall hj]
            exact ⟨fun hp => ⟨m, Nat.lt_succ_self m, ht0, h1, hp⟩,
              fun ⟨k₀, hk0, h0', h1', hp⟩ => by
                have heq := sub_end_p2_unique ctx hsmall (by omega) hj h0' h1' ht0 h1
                rwa [← heq]⟩
          · have hlb_iff : m = 1 → ((subNormState ctx 1 m).leftBusy = false ↔ ctx.subColState 0 = .st2) := by
              intro hm1; subst hm1
              rw [(subNormState_fields ctx 1 1).2.2.2.2.1, sub_leftBusy_step1_of_total0 ctx hsmall hsz2 ht0]
              simp
            constructor
            · rintro ⟨⟨⟨⟨⟨hm1, hlb⟩, hp⟩, hc⟩, hb⟩, hox⟩
              have hpipe := (sub_isPipe2Step_iff ctx hsmall hj).mpr ⟨hp, hc, hb, hox⟩
              exact ⟨m, Nat.lt_succ_self m, ht0, h1, hpipe, hm1, (hlb_iff hm1).mp hlb⟩
            · rintro ⟨k₀, hk0, h0', h1', hp, hk1, h0st2⟩
              have heq := sub_end_p2_unique ctx hsmall (by omega) hj h0' h1' ht0 h1
              subst heq
              obtain ⟨a, b, c, d⟩ := (sub_isPipe2Step_iff ctx hsmall hj).mp hp
              exact ⟨⟨⟨⟨⟨hk1, (hlb_iff hk1).mpr h0st2⟩, a⟩, b⟩, c⟩, d⟩
        · simp only [ht1, ht0, false_and, ↓reduceIte, ihp, iho]
          constructor
          · exact ⟨fun ⟨k₀, hk0, h0', h1', hp⟩ => ⟨k₀, by omega, h0', h1', hp⟩,
              fun ⟨k₀, hk0, h0', h1', hp⟩ => ⟨k₀, by
                have hne : k₀ ≠ m := fun heq => by rw [heq] at h0'; omega
                omega, h0', h1', hp⟩⟩
          · exact ⟨fun ⟨k₀, hk0, h0', h1', hp, hm1, h0st2⟩ => ⟨k₀, by omega, h0', h1', hp, hm1, h0st2⟩,
              fun ⟨k₀, hk0, h0', h1', hp, hm1, h0st2⟩ => ⟨k₀, by
                have hne : k₀ ≠ m := fun heq => by rw [heq] at h0'; omega
                omega, h0', h1', hp, hm1, h0st2⟩⟩
  have hinit0 := subNormState_init ctx hsmall 1
  have hlt_all : ∀ j < sz,
      clean01_gidOf j (subNormState ctx 1 j) (p2Seq j) (ok12Seq j) < clean01_NG := by
    intro j hj; induction j with
    | zero => rw [hinit0, hp2_0, hok_0]; exact hg0
    | succ m ih =>
      have hinv := subNormState_cap1_inv ctx hsmall (by omega : m < sz)
      have htr := subNormState_transition ctx hsmall hj (ctx.sub_raw_total_le_one hsmall hj)
      have hst := clean01_step_mem (iid := iid) (ih (by omega)) (by omega)
        (ctx.sub_colState_ne_st3 hsmall (m + 1)) hinv.1 hinv.2.1 hinv.2.2.1 hinv.2.2.2 htr
      rw [hp2_S m, hok_S m]; exact hst.1
  obtain ⟨hp2_end, hok_end⟩ := hseq_spec (sz - 1) (by omega)
  refine ⟨fun j => clean01_gidOf j (subNormState ctx 1 j) (p2Seq j) (ok12Seq j),
    p2Seq (sz - 1), ok12Seq (sz - 1), ?_, ?_, rfl, hlt_all (sz - 1) (by omega),
    subNormState_cap1_inv ctx hsmall (by omega : sz - 1 < sz),
    sub_norm1_total ctx hsmall (by omega : sz - 1 < sz), ?_, ?_⟩
  · show clean01_gidOf 0 (subNormState ctx 1 0) (p2Seq 0) (ok12Seq 0) = _
    rw [hinit0, hp2_0, hok_0]
  · intro j hj
    have hj_lt : j < sz := by omega
    have hj1_lt : j + 1 < sz := by omega
    have hinv := subNormState_cap1_inv ctx hsmall hj_lt
    have htr := subNormState_transition ctx hsmall (cap := 1) (n := j) hj1_lt
      (ctx.sub_raw_total_le_one hsmall hj1_lt)
    have hst := clean01_step_mem (iid := iid) (hlt_all j hj_lt) (by omega)
      (ctx.sub_colState_ne_st3 hsmall (j + 1)) hinv.1 hinv.2.1 hinv.2.2.1 hinv.2.2.2 htr
    have hp_params : (ctx.subRawBranch j).params (subNormState ctx 1 j) (ctx.subColState (j + 1)) =
        (ctx.subRawBranch j).params (ctx.subRawState j) (ctx.subColState (j + 1)) :=
      frozenNormalize_params 1 _ _ _
    have h3 := hst.2.2
    rw [hp_params] at h3
    show (clean01_gidOf j (subNormState ctx 1 j) (p2Seq j) (ok12Seq j),
      clean01_gidOf (j + 1) (subNormState ctx 1 (j + 1)) (p2Seq (j + 1)) (ok12Seq (j + 1)), _) ∈ _
    rw [hp2_S j, hok_S j]; exact h3
  · exact hp2_end.trans ⟨fun ⟨k₀, hlt, a, b, c⟩ => ⟨k₀, by omega, a, b, c⟩,
      fun ⟨k₀, hlt, a, b, c⟩ => ⟨k₀, by omega, a, b, c⟩⟩
  · rw [Bool.and_eq_true, hp2_end, hok_end]
    constructor
    · rintro ⟨_, k₀, hlt, a, b, c, hm1, hst2⟩
      exact ⟨k₀, by omega, a, b, c, hm1, by omega, hst2⟩
    · rintro ⟨k₀, hlt, a, b, c, hm1, _, hst2⟩
      exact ⟨⟨k₀, by omega, a, b, c⟩, ⟨k₀, by omega, a, b, c, hm1, hst2⟩⟩

/-- End-defect target parts of the Clean01 target-completeness check. -/
lemma clean01_tgt_end_parts {g : ℕ} (hg : g < clean01_NG) (hk : clean01_gK.get g ≠ 0) :
    (∀ (etL : Bool) (cid : ℕ), (clean01_gFS.get g).total = 0 →
        endH2Canon (if etL then EndKind.m5e else EndKind.mnte) (!(clean01_gFS.get g).leftBusy)
          (clean01_gK.get g + 2) = some cid → g ∈ clean01_tgtNodes.get cid) ∧
    (∀ (etL : Bool) (cid : ℕ),
        endH3SetCanon (if etL then EndKind.m5e else EndKind.mnte) (clean01_gK.get g + 2) = some cid →
        g ∈ clean01_tgtNodes.get cid) ∧
    (∀ (etL : Bool) (cid : ℕ),
        endH3ClsCanon (if etL then EndKind.m5e else EndKind.mnte)
          (clean01_endH3ClsOf (clean01_gFS.get g) (clean01_gP2.get g) (clean01_gOk12.get g))
          (clean01_gK.get g + 2) = some cid → g ∈ clean01_tgtNodes.get cid) := by
  have hT := clean01_tgt_complete hg
  unfold clean01_checkTgtOne at hT
  have hk' : (clean01_gK.get g == 0) = false := by simpa using hk
  simp only [hk', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hT
  obtain ⟨⟨⟨_, hE2⟩, hE3s⟩, hE3c⟩ := hT
  have hmem : ∀ (l : List ℕ), (l.any fun x => Nat.beq x g) = true → g ∈ l := by
    intro l h
    obtain ⟨x, hx, hxg⟩ := List.any_eq_true.mp h
    have := Nat.eq_of_beq_eq_true hxg; subst this; exact hx
  refine ⟨?_, ?_, ?_⟩
  · intro etL cid ht hc
    simp only [ht, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at hE2
    cases etL
    · have h := hE2.2
      simp only [Bool.false_eq_true, ↓reduceIte] at hc
      simp only [hc] at h
      exact hmem _ h
    · have h := hE2.1
      simp only [↓reduceIte] at hc
      simp only [hc] at h
      exact hmem _ h
  · intro etL cid hc
    cases etL
    · have h := hE3s.2
      simp only [Bool.false_eq_true, ↓reduceIte] at hc
      simp only [hc] at h
      exact hmem _ h
    · have h := hE3s.1
      simp only [↓reduceIte] at hc
      simp only [hc] at h
      exact hmem _ h
  · intro etL cid hc
    cases etL
    · have h := hE3c.2
      simp only [Bool.false_eq_true, ↓reduceIte] at hc
      simp only [hc] at h
      exact hmem _ h
    · have h := hE3c.1
      simp only [↓reduceIte] at hc
      simp only [hc] at h
      exact hmem _ h

/-- Semantic end-defect class of the sub-strip = class computed from the control flags. -/
lemma c01sub_cls_eq {n : ℕ} (ctx : SubStripCtx C r 0 (n - 1)) (hsz2 : 2 ≤ n - 1) {p2 o12 : Bool}
    (hF : C01SubFinal ctx p2 o12) {cls : H3Cls}
    (hcls : EndH3ClsMatches C r .m5e n ctx cls) :
    cls = clean01_endH3ClsOf (frozenNormalize 1 (ctx.subRawState (n - 1 - 1))) p2 o12 := by
  obtain ⟨_, _, htotF, hp2_iff, hok_iff⟩ := hF
  have hlf_eq : (!(frozenNormalize 1 (ctx.subRawState (n - 1 - 1))).leftBusy) =
      (ctx.subRawState (n - 1 - 1)).leftFree (n - 1) := by
    unfold FrozenState.leftFree
    rw [decide_eq_true hsz2, Bool.true_and, (frozenNormalize_fields 1 _).2.2.2.2.1]
  unfold clean01_endH3ClsOf; rw [htotF, hlf_eq]
  unfold EndH3ClsMatches at hcls; dsimp only [EndKind.subOff, EndKind.subSz] at hcls
  cases cls with
  | r0 =>
    rcases hcls with h0 | ⟨h1, hlf, hntau⟩
    · simp [h0]
    · have hnot : (p2 && o12) = false := by
        cases h : (p2 && o12); rfl; exact absurd (hok_iff.mp h) hntau
      simp [h1, hlf, hnot]
  | free_bf =>
    obtain ⟨h1, hlf, hbf⟩ := hcls; simp [h1, hlf, hp2_iff.mpr hbf]
  | free_1x =>
    obtain ⟨h1, hlf, hnbf⟩ := hcls
    have hp_f : p2 = false := by cases h : p2; rfl; exact absurd (hp2_iff.mp h) hnbf
    simp [h1, hlf, hp_f]
  | tau_bf =>
    obtain ⟨h1, hlf, htau⟩ := hcls; simp [h1, hlf, hok_iff.mpr htau]

private lemma end_cls_bool (d p2 o12 : Bool) (hd : (p2 && o12) = true → d = true) :
    (p2 && (d && p2 && o12)) = (p2 && o12) := by
  cases p2 <;> cases o12 <;> cases d <;> simp at hd ⊢

/-- Target membership of the final sub-strip node for the three end-defect node kinds. -/
theorem c01sub_tgt {n : ℕ} (ctx : SubStripCtx C r 0 (n - 1)) (hn5 : 5 ≤ n) (hn25 : n ≤ 25)
    {p2 o12 : Bool} (hF : C01SubFinal ctx p2 o12) (etL : Bool) (cid : ℕ) :
    (∀ fl, (ctx.subRawState (n - 1 - 1)).total = 0 →
        fl = (ctx.subRawState (n - 1 - 1)).leftFree (n - 1) →
        endH2Canon (if etL then EndKind.m5e else EndKind.mnte) fl n = some cid →
        clean01_gidOf (n - 1 - 1) (frozenNormalize 1 (ctx.subRawState (n - 1 - 1))) p2 o12 ∈
          clean01_tgtNodes.get cid) ∧
    (endH3SetCanon (if etL then EndKind.m5e else EndKind.mnte) n = some cid →
        clean01_gidOf (n - 1 - 1) (frozenNormalize 1 (ctx.subRawState (n - 1 - 1))) p2 o12 ∈
          clean01_tgtNodes.get cid) ∧
    (∀ cls, EndH3ClsMatches C r .m5e n ctx cls →
        endH3ClsCanon (if etL then EndKind.m5e else EndKind.mnte) cls n = some cid →
        clean01_gidOf (n - 1 - 1) (frozenNormalize 1 (ctx.subRawState (n - 1 - 1))) p2 o12 ∈
          clean01_tgtNodes.get cid) := by
  have hF' := hF
  obtain ⟨hlt, ⟨hrc, hrt, hh6, hag⟩, htotF, _, _⟩ := hF
  obtain ⟨hk_eq, hs_eq, hp2_eq, ho12_eq⟩ := clean01_decode_state hlt (by omega) hrc hrt hh6 hag
  have hk_ne : clean01_gK.get (clean01_gidOf (n - 1 - 1)
      (frozenNormalize 1 (ctx.subRawState (n - 1 - 1))) p2 o12) ≠ 0 := by rw [← hk_eq]; omega
  obtain ⟨hE2, hE3s, hE3c⟩ := clean01_tgt_end_parts hlt hk_ne
  rw [← hk_eq, ← hs_eq] at hE2
  rw [← hk_eq] at hE3s
  rw [← hk_eq, ← hs_eq, ← hp2_eq, ← ho12_eq] at hE3c
  rw [show n - 1 - 1 + 2 = n by omega] at hE2 hE3s hE3c
  have hrc_tot := c01_rClosed_eq_total hrt hh6
  have hlf_eq : (!(frozenNormalize 1 (ctx.subRawState (n - 1 - 1))).leftBusy) =
      (ctx.subRawState (n - 1 - 1)).leftFree (n - 1) := by
    unfold FrozenState.leftFree
    rw [decide_eq_true (by omega : 2 ≤ n - 1), Bool.true_and, (frozenNormalize_fields 1 _).2.2.2.2.1]
  refine ⟨fun fl h0 hfl hc => ?_, fun hc => hE3s etL cid hc, fun cls hcls hc => ?_⟩
  · refine hE2 etL cid (htotF.trans h0) ?_
    have : (!(capAge (frozenNormalize 1 (ctx.subRawState (n - 1 - 1)))).leftBusy) = fl := by
      rw [hfl, ← hlf_eq]; rfl
    rw [this]; exact hc
  · have hcls_eq := c01sub_cls_eq ctx (by omega) hF' hcls
    have htau15 := (endH3ClsCanon_facts hc).2.2.2.2.2
    refine hE3c etL cid ?_
    have hcls' : clean01_endH3ClsOf (capAge (frozenNormalize 1 (ctx.subRawState (n - 1 - 1))))
        (decide ((frozenNormalize 1 (ctx.subRawState (n - 1 - 1))).rClosed = 1) && p2)
        (decide (n - 1 - 1 ≤ 13) && decide ((frozenNormalize 1 (ctx.subRawState (n - 1 - 1))).rClosed = 1) &&
          p2 && o12) = cls := by
      rw [hcls_eq] at htau15 ⊢
      unfold clean01_endH3ClsOf at htau15 ⊢
      have hca_tot : (capAge (frozenNormalize 1 (ctx.subRawState (n - 1 - 1)))).total =
          (frozenNormalize 1 (ctx.subRawState (n - 1 - 1))).total := rfl
      have hca_lb : (capAge (frozenNormalize 1 (ctx.subRawState (n - 1 - 1)))).leftBusy =
          (frozenNormalize 1 (ctx.subRawState (n - 1 - 1))).leftBusy := rfl
      rw [hca_tot, hca_lb]
      generalize frozenNormalize 1 (ctx.subRawState (n - 1 - 1)) = sF at hrc hrc_tot htau15 ⊢
      by_cases h0 : sF.total = 0
      · simp [h0]
      · have hrc1 : sF.rClosed = 1 := by omega
        have h0b : (sF.total == 0) = false := by simpa using h0
        simp only [h0b, Bool.false_eq_true, ↓reduceIte, hrc1, decide_true, Bool.true_and,
          Bool.and_true] at htau15 ⊢
        cases hlb : sF.leftBusy
        · simp
        · simp only [hlb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at htau15 ⊢
          have hx : (p2 && (decide (n - 1 - 1 ≤ 13) && p2 && o12)) = (p2 && o12) :=
            end_cls_bool _ _ _ (fun hpo => decide_eq_true (by
              have h15 : n ≤ 15 := htau15 (by simp only [hpo, ↓reduceIte])
              omega))
          rw [hx]
    rw [hcls']; exact hc

end Clean01End

/-! ### Clean01 end-defect step (`m5e` / `mnte`) -/

section Clean01EndStep

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
  {nodeGeom : ℕ → GeomBlockSpec} {I em : Fin (numIntervals C) → ℕ}
  {r0 : Fin (numIntervals C)} {rule : RuleSpec}
  {t eid pid_in pid_out em_in em_out : ℕ} {is_first : Bool}

/-- Family 2, end-defect nodes `m5e` (`etL = true`) / `mnte` (`etL = false`), `D = n + 2`. -/
theorem step_clean01_end
    (X : StepCtx C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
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
  obtain ⟨hD3, hdeg_clean, htri, hdefect, hetL, hge⟩ := endKind_m5e_mnte_geom hek_or hfam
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
      have hcc := subConc_le_cleanConc ctx (by omega)
        (fun j => by rw [Nat.zero_add]; exact hτ j)
        (fun j => by
          rw [Nat.zero_add]
          exact ⟨hdeg_clean (j.val + 1) (by omega) (by omega),
            htri (j.val + 1) (by omega), htri j.val (by omega)⟩)
      push_cast at hT; linarith
    have hne1L := sub_colState_zero_ne_st1L ctx (by omega)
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
      have e := frozenNormalize_fields 1 (ctx.subRawState (n - 1 - 1))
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
theorem step_endH2_m
    (X : StepCtx C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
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
  refine step_clean01_end X hfam hD_n (by push_cast at hT ⊢; linarith) hkind
    (hn.imp (fun h => ⟨h.1, h.2.1⟩) (fun h => ⟨h.1, h.2.1, h.2.2.1⟩)) (fun h1 => ?_) (fun hn5 => ?_)
  · rcases hn with ⟨_, _, hnone⟩ | ⟨hn5, _, _, hflT⟩
    · exact (em1_in_noneL X h1 hnone).elim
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
theorem step_endH3Set_m
    (X : StepCtx C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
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
  refine step_clean01_end X hfam hD_n hT hkind hn
    (fun h1 => (em1_in_noneL X h1 hnone).elim) (fun hn5 => ?_)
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
theorem step_endH3Cls_m
    (X : StepCtx C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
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
  refine step_clean01_end X hfam hD_n hT hkind (Or.inr ⟨hn5, hn25, hmulti⟩)
    (fun h1 => ⟨hn5, ?_⟩) (fun _ => ?_)
  · cases cls with
    | r0 => exact (em1_in_noneL X h1 (hnone rfl)).elim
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

/-! ### EndA (`A5` / `Ant` / double-end): sub-strip run on `endA_table` and target membership -/

section EndASub

open Erdos1066.Lower19_72.CertRuleEndA

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X} {r : Fin (numIntervals C)}

/-- Canon ids of `A5`/`Ant` end-defect nodes whose expected right flank is `none`. -/
def endNoneRCids : List ℕ := [97, 106, 145, 147, 157, 159, 161, 163, 165, 187, 189]

def metaChkEndNoneR (m : V10NodeMeta) : Bool :=
  !(endNoneRCids.contains m.canonId) || m.flR == .none

theorem metaChkEndNoneR_all : v10ExpectedRows.all metaChkEndNoneR = true := by decide

/-- `em_out = 1` is impossible at a node of `endNoneRCids`. -/
lemma em1_out_noneR {nodeGeom : ℕ → GeomBlockSpec} {I em : Fin (numIntervals C) → ℕ}
    {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    {t eid pid_in pid_out em_in em_out : ℕ} {is_first : Bool}
    (X : StepCtx C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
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

/-- Final data of the cap-1 sub-strip trajectory on `endA_table`. -/
def EndASubFinal {off sz : ℕ} (ctx : SubStripCtx C r off sz) (p2 : Bool) : Prop :=
  endA_gidOf (sz - 1) (frozenNormalize 1 (ctx.subRawState (sz - 1))) p2 < endA_NG ∧
  ((frozenNormalize 1 (ctx.subRawState (sz - 1))).rClosed ≤ 1 ∧
    (frozenNormalize 1 (ctx.subRawState (sz - 1))).rTele = 0 ∧
    (frozenNormalize 1 (ctx.subRawState (sz - 1))).has60 = false ∧
    -1 ≤ (frozenNormalize 1 (ctx.subRawState (sz - 1))).age) ∧
  (frozenNormalize 1 (ctx.subRawState (sz - 1))).total = (ctx.subRawState (sz - 1)).total ∧
  (p2 = true ↔ ∃ k₀, k₀ + 1 < sz ∧ (ctx.subRawState k₀).total = 0 ∧
    (ctx.subRawState (k₀ + 1)).total = 1 ∧ ctx.SubIsPipe2Step k₀)

/-- **EndA sub-strip run.** The cap-1 trajectory of a clean sub-strip is a path in every
`endA_table iid`. -/
theorem endA_sub_run {off sz : ℕ} (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) (hsz1 : 1 ≤ sz) (hsz24 : sz ≤ 24)
    (hg0 : endA_gidOf 0 (frozenInit (ctx.subColState 0)) false < endA_NG) (iid : ℕ) :
    ∃ (ctrl : ℕ → ℕ) (p2 : Bool),
      ctrl 0 = endA_gidOf 0 (frozenInit (ctx.subColState 0)) false ∧
      (∀ k < sz - 1, (ctrl k, ctrl (k + 1),
        (ctx.subRawBranch k).params (ctx.subRawState k) (ctx.subColState (k + 1))) ∈
          (endA_table iid).edges) ∧
      ctrl (sz - 1) = endA_gidOf (sz - 1) (frozenNormalize 1 (ctx.subRawState (sz - 1))) p2 ∧
      EndASubFinal ctx p2 := by
  classical
  obtain ⟨p2Seq, hp2_0, hp2_S⟩ : ∃ p2Seq : ℕ → Bool, p2Seq 0 = false ∧
      ∀ j, p2Seq (j + 1) =
        endA_nextP2 (subNormState ctx 1 j) (subNormState ctx 1 (j + 1)) (ctx.subColState (j + 1))
          (ctx.subRawBranch j) (p2Seq j) :=
    ⟨Nat.rec false fun j acc =>
      endA_nextP2 (subNormState ctx 1 j) (subNormState ctx 1 (j + 1)) (ctx.subColState (j + 1))
        (ctx.subRawBranch j) acc, rfl, fun _ => rfl⟩
  have hp2_spec : ∀ k < sz,
      (p2Seq k = true ↔
        ∃ k₀, k₀ < k ∧ (ctx.subRawState k₀).total = 0 ∧ (ctx.subRawState (k₀ + 1)).total = 1 ∧
          ctx.SubIsPipe2Step k₀) := by
    intro k hk; induction k with
    | zero => simp [hp2_0]
    | succ m ih =>
      have hih := ih (by omega)
      have htot_m := sub_norm1_total ctx hsmall (by omega : m < sz)
      have htot_m1 := sub_norm1_total ctx hsmall hk
      have hle_m := ctx.sub_raw_total_le_one hsmall (by omega : m < sz)
      have hle_m1 := ctx.sub_raw_total_le_one hsmall hk
      have hmono := ctx.subRawState_total_mono hsmall (Nat.le_succ m) hk
      rw [hp2_S m]
      have hnext_eq : endA_nextP2 (subNormState ctx 1 m) (subNormState ctx 1 (m + 1))
          (ctx.subColState (m + 1)) (ctx.subRawBranch m) (p2Seq m) =
          if (ctx.subRawState (m + 1)).total = 0 then false
          else if (ctx.subRawState m).total = 0 ∧ (ctx.subRawState (m + 1)).total = 1 then
            decide ((subNormState ctx 1 m).prev = .st2) && decide (ctx.subColState (m + 1) = .st2) &&
            decide ((ctx.subRawBranch m).budget = .absent) && decide ((subNormState ctx 1 m).inOneX.val = 0)
          else p2Seq m := by
        simp [endA_nextP2, htot_m, htot_m1]
      rw [hnext_eq]
      by_cases ht1 : (ctx.subRawState (m + 1)).total = 0
      · simp only [ht1, ↓reduceIte, Bool.false_eq_true, false_iff, not_exists]
        intro k₀ ⟨hk0, _, h1, _⟩
        have := ctx.subRawState_total_mono hsmall (show k₀ + 1 ≤ m + 1 by omega) hk; omega
      · have h1 : (ctx.subRawState (m + 1)).total = 1 := by omega
        by_cases ht0 : (ctx.subRawState m).total = 0
        · simp only [ht1, ↓reduceIte]
          simp only [ht0, h1, and_self, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
          rw [and_assoc, and_assoc, ← sub_isPipe2Step_iff ctx hsmall hk]
          constructor
          · intro hp; exact ⟨m, Nat.lt_succ_self m, ht0, h1, hp⟩
          · rintro ⟨k₀, hk0, h0', h1', hp⟩
            have heq := sub_end_p2_unique ctx hsmall (by omega) hk h0' h1' ht0 h1
            rwa [← heq]
        · simp only [ht1, ht0, false_and, ↓reduceIte, hih]
          constructor
          · rintro ⟨k₀, hk0, h0', h1', hp⟩; exact ⟨k₀, by omega, h0', h1', hp⟩
          · rintro ⟨k₀, hk0, h0', h1', hp⟩
            have hne : k₀ ≠ m := fun heq => by rw [heq] at h0'; omega
            exact ⟨k₀, by omega, h0', h1', hp⟩
  have hinit0 := subNormState_init ctx hsmall 1
  have hlt_all : ∀ j < sz, endA_gidOf j (subNormState ctx 1 j) (p2Seq j) < endA_NG := by
    intro j hj; induction j with
    | zero => rw [hinit0, hp2_0]; exact hg0
    | succ m ih =>
      have hinv := subNormState_cap1_inv ctx hsmall (by omega : m < sz)
      have htr := subNormState_transition ctx hsmall hj (ctx.sub_raw_total_le_one hsmall hj)
      have hst := endA_step_mem (iid := iid) (ih (by omega)) (by omega)
        (ctx.sub_colState_ne_st3 hsmall (m + 1)) hinv.1 hinv.2.1 hinv.2.2.1 hinv.2.2.2 htr
      rw [hp2_S m]; exact hst.1
  have hp2_end := hp2_spec (sz - 1) (by omega)
  refine ⟨fun j => endA_gidOf j (subNormState ctx 1 j) (p2Seq j), p2Seq (sz - 1), ?_, ?_, rfl,
    hlt_all (sz - 1) (by omega), subNormState_cap1_inv ctx hsmall (by omega : sz - 1 < sz),
    sub_norm1_total ctx hsmall (by omega : sz - 1 < sz), ?_⟩
  · show endA_gidOf 0 (subNormState ctx 1 0) (p2Seq 0) = _
    rw [hinit0, hp2_0]
  · intro j hj
    have hj_lt : j < sz := by omega
    have hj1_lt : j + 1 < sz := by omega
    have hinv := subNormState_cap1_inv ctx hsmall hj_lt
    have htr := subNormState_transition ctx hsmall (cap := 1) (n := j) hj1_lt
      (ctx.sub_raw_total_le_one hsmall hj1_lt)
    have hst := endA_step_mem (iid := iid) (hlt_all j hj_lt) (by omega)
      (ctx.sub_colState_ne_st3 hsmall (j + 1)) hinv.1 hinv.2.1 hinv.2.2.1 hinv.2.2.2 htr
    have hp_params : (ctx.subRawBranch j).params (subNormState ctx 1 j) (ctx.subColState (j + 1)) =
        (ctx.subRawBranch j).params (ctx.subRawState j) (ctx.subColState (j + 1)) :=
      frozenNormalize_params 1 _ _ _
    have h3 := hst.2.2
    rw [hp_params] at h3
    show (endA_gidOf j (subNormState ctx 1 j) (p2Seq j),
      endA_gidOf (j + 1) (subNormState ctx 1 (j + 1)) (p2Seq (j + 1)), _) ∈ _
    rw [hp2_S j]; exact h3
  · exact hp2_end.trans ⟨fun ⟨k₀, hlt, a, b, c⟩ => ⟨k₀, by omega, a, b, c⟩,
      fun ⟨k₀, hlt, a, b, c⟩ => ⟨k₀, by omega, a, b, c⟩⟩

/-- The parts of the EndA target-completeness check. -/
lemma endA_tgt_parts {g : ℕ} (hg : g < endA_NG) :
    (∀ (t0 tL : Bool) (cid : ℕ), (endA_gFS.get g).total = 0 →
        doubleEndCanon t0 tL (endA_gK.get g + 2) = some cid → g ∈ endA_tgtNodes.get cid) ∧
    (endA_gK.get g ≠ 0 →
      (∀ (et0 : Bool) (cid : ℕ), (endA_gFS.get g).total = 0 →
          endH2Canon (if et0 then EndKind.a5 else EndKind.ant)
            ((endA_gFS.get g).prev == .st2) (endA_gK.get g + 4) = some cid →
          g ∈ endA_tgtNodes.get cid) ∧
      (∀ (et0 : Bool) (cid : ℕ),
          endH3SetCanon (if et0 then EndKind.a5 else EndKind.ant) (endA_gK.get g + 4) = some cid →
          g ∈ endA_tgtNodes.get cid) ∧
      (∀ (et0 : Bool) (cid : ℕ),
          endH3ClsCanon (if et0 then EndKind.a5 else EndKind.ant)
            (endA_h3ClsOf (endA_gK.get g) (endA_gFS.get g) (endA_gP2.get g))
            (endA_gK.get g + 4) = some cid → g ∈ endA_tgtNodes.get cid)) := by
  have hT := endA_tgt_complete hg
  unfold endA_checkTgtOne at hT
  simp only [Bool.and_eq_true] at hT
  have hmem : ∀ (l : List ℕ), (l.any fun x => Nat.beq x g) = true → g ∈ l := by
    intro l h
    obtain ⟨x, hx, hxg⟩ := List.any_eq_true.mp h
    have := Nat.eq_of_beq_eq_true hxg; subst this; exact hx
  obtain ⟨hDE, hA⟩ := hT
  refine ⟨?_, fun hk => ?_⟩
  · intro t0 tL cid ht hc
    simp only [ht, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at hDE
    obtain ⟨⟨⟨hTT, hTF⟩, hFT⟩, hFF⟩ := hDE
    cases t0 <;> cases tL
    · simp only [hc] at hFF; exact hmem _ hFF
    · simp only [hc] at hFT; exact hmem _ hFT
    · simp only [hc] at hTF; exact hmem _ hTF
    · simp only [hc] at hTT; exact hmem _ hTT
  · have hk' : (endA_gK.get g == 0) = false := by simpa using hk
    simp only [hk', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hA
    obtain ⟨⟨hE2, hE3s⟩, hE3c⟩ := hA
    refine ⟨?_, ?_, ?_⟩
    · intro et0 cid ht hc
      simp only [ht, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at hE2
      cases et0
      · have h := hE2.2
        simp only [Bool.false_eq_true, ↓reduceIte] at hc
        simp only [hc] at h
        exact hmem _ h
      · have h := hE2.1
        simp only [↓reduceIte] at hc
        simp only [hc] at h
        exact hmem _ h
    · intro et0 cid hc
      cases et0
      · have h := hE3s.2
        simp only [Bool.false_eq_true, ↓reduceIte] at hc
        simp only [hc] at h
        exact hmem _ h
      · have h := hE3s.1
        simp only [↓reduceIte] at hc
        simp only [hc] at h
        exact hmem _ h
    · intro et0 cid hc
      cases et0
      · have h := hE3c.2
        simp only [Bool.false_eq_true, ↓reduceIte] at hc
        simp only [hc] at h
        exact hmem _ h
      · have h := hE3c.1
        simp only [↓reduceIte] at hc
        simp only [hc] at h
        exact hmem _ h

/-- Pure Boolean form of the `A5`/`Ant` end-defect class computation (case `total = 1`). -/
private lemma endA_cls_pure (st2 p2 b2 b1 : Bool) (cls : H3Cls)
    (h : match cls with
      | .free_bf => (st2 && b2) = true ∧ p2 = true
      | .free_1x => (st2 && b2) = true ∧ p2 = false
      | .tau_bf => (st2 && b2) = false ∧ (p2 = true ∧ b1 = true ∧ st2 = true)
      | .r0 => (st2 && b2) = false ∧ ¬ (p2 = true ∧ b1 = true ∧ st2 = true)) :
    cls = (if false = true then H3Cls.r0
      else if (true && b2 && st2) = true then (if p2 = true then H3Cls.free_bf else H3Cls.free_1x)
      else if (true && b1 && st2 && p2) = true then H3Cls.tau_bf else H3Cls.r0) := by
  cases cls <;> cases st2 <;> cases p2 <;> cases b2 <;> cases b1 <;> simp_all

/-- Semantic `A5`/`Ant` end-defect class of the sub-strip = class computed from the control
flags of the certificate node. -/
lemma endA_cls_eq {n : ℕ} (ctx : SubStripCtx C r 1 (n - 3))
    (hsmall : ctx.subConc 0 (n - 3 + 1) < 600 * ddeg) (hsz2 : 2 ≤ n - 3) {p2 : Bool}
    (hF : EndASubFinal ctx p2) {cls : H3Cls}
    (hcls : EndH3ClsMatches C r .a5 n ctx cls) :
    cls = endA_h3ClsOf (n - 3 - 1) (stripLB (frozenNormalize 1 (ctx.subRawState (n - 3 - 1))))
      (decide ((frozenNormalize 1 (ctx.subRawState (n - 3 - 1))).rClosed = 1) && p2) := by
  have hk1 : 1 ≤ n - 3 - 1 := by omega
  obtain ⟨_, ⟨hrc, hrt, hh6, hag⟩, htotF, hp2_iff⟩ := hF
  have hnf := frozenNormalize_fields 1 (ctx.subRawState (n - 3 - 1))
  have hrc_tot := c01_rClosed_eq_total hrt hh6
  have hle1 := ctx.sub_raw_total_le_one hsmall (by omega : n - 3 - 1 < n - 3)
  have hprev := ctx.subRawState_prev (n - 3 - 1)
  unfold EndH3ClsMatches at hcls
  dsimp only [EndKind.subOff, EndKind.subSz] at hcls
  unfold FrozenState.rightFree at hcls
  rw [decide_eq_true hsz2, Bool.true_and] at hcls
  by_cases h0 : (ctx.subRawState (n - 3 - 1)).total = 0
  · have hcr : cls = .r0 := by
      cases cls with
      | r0 => rfl
      | tau_bf => exact absurd hcls.1 (by omega)
      | free_bf => exact absurd hcls.1 (by omega)
      | free_1x => exact absurd hcls.1 (by omega)
    subst hcr
    have hT0 : ((stripLB (frozenNormalize 1 (ctx.subRawState (n - 3 - 1)))).total == 0) = true := by
      show ((frozenNormalize 1 (ctx.subRawState (n - 3 - 1))).total == 0) = true
      rw [htotF, h0]; rfl
    unfold endA_h3ClsOf
    rw [hT0]; rfl
  · have h1 : (ctx.subRawState (n - 3 - 1)).total = 1 := by omega
    have hT0 : ((stripLB (frozenNormalize 1 (ctx.subRawState (n - 3 - 1)))).total == 0) = false := by
      show ((frozenNormalize 1 (ctx.subRawState (n - 3 - 1))).total == 0) = false
      rw [htotF, h1]; rfl
    have hK : decide (1 ≤ n - 3 - 1) = true := decide_eq_true hk1
    have hA : decide (2 ≤ (stripLB (frozenNormalize 1 (ctx.subRawState (n - 3 - 1)))).age) =
        decide (2 ≤ (ctx.subRawState (n - 3 - 1)).age) := by
      show decide (2 ≤ min (frozenNormalize 1 (ctx.subRawState (n - 3 - 1))).age 2) = _
      rw [hnf.2.2.2.2.2.2.1]
      exact decide_eq_decide.mpr ⟨fun h => (le_min_iff.mp h).1, fun h => le_min h le_rfl⟩
    have hB : decide (((stripLB (frozenNormalize 1 (ctx.subRawState (n - 3 - 1)))).prev ==
        V10ColState.st2) = true) = decide ((ctx.subRawState (n - 3 - 1)).prev = .st2) := by
      show decide (((frozenNormalize 1 (ctx.subRawState (n - 3 - 1))).prev == V10ColState.st2) = true) = _
      rw [hnf.2.1]
      generalize (ctx.subRawState (n - 3 - 1)).prev = c
      cases c <;> rfl
    have hCa : decide (((stripLB (frozenNormalize 1 (ctx.subRawState (n - 3 - 1)))).age == 1) = true) =
        decide ((ctx.subRawState (n - 3 - 1)).age = 1) := by
      show decide ((min (frozenNormalize 1 (ctx.subRawState (n - 3 - 1))).age 2 == 1) = true) = _
      rw [hnf.2.2.2.2.2.2.1]
      apply decide_eq_decide.mpr
      rw [beq_iff_eq]
      constructor <;> intro h <;> omega
    have hP : (decide ((frozenNormalize 1 (ctx.subRawState (n - 3 - 1))).rClosed = 1) && p2) = p2 := by
      rw [hrc_tot, htotF, h1]; simp
    unfold endA_h3ClsOf
    rw [hT0, hK, hA, hB, hCa, hP]
    apply endA_cls_pure
    cases cls with
    | r0 =>
      rcases hcls with h0' | ⟨_, hrf, hntau⟩
      · exact absurd h0' h0
      · refine ⟨by simpa [h1] using hrf, fun ⟨hp, ha1, hc2⟩ => hntau ?_⟩
        obtain ⟨k₀, hk0, h0', h1', hp'⟩ := hp2_iff.mp hp
        exact ⟨k₀, hk0, h0', h1', hp', of_decide_eq_true ha1, hsz2,
          hprev ▸ of_decide_eq_true hc2⟩
    | tau_bf =>
      obtain ⟨_, hrf, ⟨k₀, hk0, h0', h1', hp', hag1, _, hst2⟩⟩ := hcls
      exact ⟨by simpa [h1] using hrf, hp2_iff.mpr ⟨k₀, hk0, h0', h1', hp'⟩,
        decide_eq_true hag1, decide_eq_true (hprev.trans hst2)⟩
    | free_bf =>
      obtain ⟨_, hrf, hbf⟩ := hcls
      exact ⟨by simpa [h1] using hrf, hp2_iff.mpr hbf⟩
    | free_1x =>
      obtain ⟨_, hrf, hnbf⟩ := hcls
      refine ⟨by simpa [h1] using hrf, ?_⟩
      cases h : p2
      · rfl
      · exact absurd (hp2_iff.mp h) hnbf

/-- Target membership of the final sub-strip node for the three `A5`/`Ant` node kinds. -/
theorem endA_sub_tgt_a {n : ℕ} (ctx : SubStripCtx C r 1 (n - 3))
    (hsmall : ctx.subConc 0 (n - 3 + 1) < 600 * ddeg) (hn7 : 7 ≤ n) (hn27 : n ≤ 27)
    {p2 : Bool} (hF : EndASubFinal ctx p2) (et0 : Bool) (cid : ℕ) :
    (∀ fl, (ctx.subRawState (n - 3 - 1)).total = 0 →
        fl = (ctx.subRawState (n - 3 - 1)).rightFree (n - 3) →
        endH2Canon (if et0 then EndKind.a5 else EndKind.ant) fl n = some cid →
        endA_gidOf (n - 3 - 1) (frozenNormalize 1 (ctx.subRawState (n - 3 - 1))) p2 ∈
          endA_tgtNodes.get cid) ∧
    (endH3SetCanon (if et0 then EndKind.a5 else EndKind.ant) n = some cid →
        endA_gidOf (n - 3 - 1) (frozenNormalize 1 (ctx.subRawState (n - 3 - 1))) p2 ∈
          endA_tgtNodes.get cid) ∧
    (∀ cls, EndH3ClsMatches C r .a5 n ctx cls →
        endH3ClsCanon (if et0 then EndKind.a5 else EndKind.ant) cls n = some cid →
        endA_gidOf (n - 3 - 1) (frozenNormalize 1 (ctx.subRawState (n - 3 - 1))) p2 ∈
          endA_tgtNodes.get cid) := by
  have hF' := hF
  obtain ⟨hlt, ⟨hrc, hrt, hh6, hag⟩, htotF, _⟩ := hF
  obtain ⟨hk_eq, hs_eq, hp2_eq⟩ := endA_decode_state hlt (by omega) hrc hrt hh6 hag
  have hk_ne : endA_gK.get (endA_gidOf (n - 3 - 1)
      (frozenNormalize 1 (ctx.subRawState (n - 3 - 1))) p2) ≠ 0 := by rw [← hk_eq]; omega
  obtain ⟨hE2, hE3s, hE3c⟩ := (endA_tgt_parts hlt).2 hk_ne
  rw [← hk_eq, ← hs_eq] at hE2
  rw [← hk_eq] at hE3s
  rw [← hk_eq, ← hs_eq, ← hp2_eq] at hE3c
  rw [show n - 3 - 1 + 4 = n by omega] at hE2 hE3s hE3c
  have hnf := frozenNormalize_fields 1 (ctx.subRawState (n - 3 - 1))
  refine ⟨fun fl h0 hfl hc => ?_, fun hc => hE3s et0 cid hc, fun cls hcls hc => ?_⟩
  · refine hE2 et0 cid (htotF.trans h0) ?_
    have hfl' : ((stripLB (frozenNormalize 1 (ctx.subRawState (n - 3 - 1)))).prev ==
        V10ColState.st2) = fl := by
      rw [hfl]; unfold FrozenState.rightFree
      rw [decide_eq_true (by omega : 2 ≤ n - 3), Bool.true_and, h0]
      show ((frozenNormalize 1 (ctx.subRawState (n - 3 - 1))).prev == V10ColState.st2) = _
      rw [hnf.2.1]
      generalize (ctx.subRawState (n - 3 - 1)).prev = c
      cases c <;> rfl
    rw [hfl']; exact hc
  · have hcls_eq := endA_cls_eq ctx hsmall (by omega) hF' hcls
    refine hE3c et0 cid ?_
    rw [← hcls_eq]; exact hc

/-- Target membership of the final sub-strip node for double-end nodes. -/
theorem endA_sub_tgt_de {sz : ℕ} (ctx : SubStripCtx C r 1 sz) (hsz1 : 1 ≤ sz) (hsz24 : sz ≤ 24)
    {p2 : Bool} (hF : EndASubFinal ctx p2)
    (htot0 : (ctx.subRawState (sz - 1)).total = 0) (t0 tL : Bool) (cid : ℕ)
    (hc : doubleEndCanon t0 tL (sz + 1) = some cid) :
    endA_gidOf (sz - 1) (frozenNormalize 1 (ctx.subRawState (sz - 1))) p2 ∈
      endA_tgtNodes.get cid := by
  obtain ⟨hlt, ⟨hrc, hrt, hh6, hag⟩, htotF, _⟩ := hF
  obtain ⟨hk_eq, hs_eq, _⟩ := endA_decode_state hlt (by omega) hrc hrt hh6 hag
  refine (endA_tgt_parts hlt).1 t0 tL cid ?_ ?_
  · rw [← hs_eq]; exact htotF.trans htot0
  · rw [← hk_eq, show sz - 1 + 2 = sz + 1 by omega]; exact hc

end EndASub

/-! ### EndA: last-column right slot geometry and cid / canon facts -/

section EndAGeom

open Erdos1066.Lower19_72.CertRuleEndA

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X} {r : Fin (numIntervals C)}

private lemma uVec_inj_Icc_rs {θ a b : ℝ} (ha0 : 0 ≤ a) (hapi : a ≤ Real.pi)
    (hb0 : 0 ≤ b) (hbpi : b ≤ Real.pi) (heq : uVec (θ + a) = uVec (θ + b)) : a = b := by
  have hcos : Real.cos (a - b) = 1 := by
    have hc := congrArg (fun v : Plane => v 0) heq
    have hs := congrArg (fun v : Plane => v 1) heq
    simp only [uVec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at hc hs
    rw [show a - b = (θ + a) - (θ + b) by ring, Real.cos_sub, hc, hs]
    nlinarith [Real.cos_sq_add_sin_sq (θ + b)]
  by_contra hne
  have hpos : 0 < |a - b| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hle : |a - b| ≤ Real.pi := abs_le.mpr ⟨by linarith, by linarith⟩
  have hlt := Real.strictAntiOn_cos ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hpos.le, hle⟩ hpos
  rw [Real.cos_zero, Real.cos_abs] at hlt
  linarith

/-- In the last column of a clean sub-strip, an upper neighbour shared with the next inner apex
is the right slot. -/
lemma sub_last_rightSlot_shared {off sz : ℕ} (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) {i : ℕ} (hlt : i < sz) (hi : i + 1 = sz)
    (hτ : ctx.τ ⟨i + 1, Nat.succ_lt_succ hlt⟩ = intConc C r (off + i + 1))
    (hD : off + i + 2 < intLen C r)
    {s : Plane} (hsU : s ∈ ctx.U ⟨i, hlt⟩)
    (hd : dist (ivQ C r (off + i + 2)) s = 1) (hne : s ≠ ivP C r (off + i + 2))
    {sm : Plane} (hsm : subRightSlot ctx false false i = some sm) : sm = s := by
  classical
  have hq1 := sub_upper_dist_q ctx hsU
  have heq : s = mergedApex C r (off + i + 1) :=
    shared_upper_eq_mergedApex C r ctx.hT (j := off + i + 1) (by omega) hq1 hd hne
  have hsmR : sm = ctx.subRightPoint i := by
    unfold subRightSlot at hsm; simp only [hlt, dite_true] at hsm
    split_ifs at hsm with hR
    exact (Option.some.inj hsm).symm
  have hle2 := ctx.sub_col_card_le_two hsmall ⟨i, hlt⟩
  have hpos : 0 < (ctx.U ⟨i, hlt⟩).card := Finset.card_pos.mpr ⟨s, hsU⟩
  rcases (by omega : (ctx.U ⟨i, hlt⟩).card = 1 ∨ (ctx.U ⟨i, hlt⟩).card = 2) with hc1 | hc2
  · obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc1
    have hpts := sub_card_one_pts ctx hlt hw
    rw [hw, Finset.mem_singleton] at hsU
    rw [hsmR, hpts.2, hsU]
  · obtain ⟨A, hA⟩ := ctx.subChosenSpan_exists ⟨i, hlt⟩ ⟨s, hsU⟩
    have hL : ctx.subLeftPoint i = A.l := by simp [SubStripCtx.subLeftPoint, hlt, hA]
    have hR : ctx.subRightPoint i = A.s := by simp [SubStripCtx.subRightPoint, hlt, hA]
    have heqU := (sub_card_two_eq_pair ctx hlt hc2).2.2.2
    have hmem := hsU
    rw [heqU, hL, hR, Finset.mem_insert, Finset.mem_singleton] at hmem
    rw [hsmR, hR]
    rcases hmem with htL | htR
    · exfalso
      obtain ⟨hql, _, htc⟩ := merged_coordinates (C := C) (r := r) (off + i + 1)
      have hτnn : 0 ≤ intConc C r (off + i + 1) := by rw [← hτ]; exact ctx.hτ_nn _
      have hτlt : intConc C r (off + i + 1) < Real.pi / 3 := by
        rw [← hτ]; exact sub_tau_lt_pi_div_three ctx hsmall _
      have hrep_t : mergedApex C r (off + i + 1) = ivQ C r (off + i + 1) +
          uVec (walkAngle C (deg3Idx C r) (off + i + 1) + (Real.pi / 3 - intConc C r (off + i + 1))) := by
        rw [htc, hql, intConc_eq_walkAngle_sub]; congr 2; ring
      have hu : uVec (walkAngle C (deg3Idx C r) (off + i + 1) + A.aL) =
          uVec (walkAngle C (deg3Idx C r) (off + i + 1) + (Real.pi / 3 - intConc C r (off + i + 1))) := by
        have h1 := A.hl_rep; rw [← htL, heq, hrep_t] at h1; exact add_left_cancel h1.symm
      have hg := A.gap; rw [hc2] at hg; norm_num at hg
      have haL := uVec_inj_Icc_rs (by linarith [A.hR0, Real.pi_pos]) A.hLpi (by linarith)
        (by linarith [Real.pi_pos]) hu
      have hRlo := A.hR_lo; rw [hτ] at hRlo
      linarith [Real.pi_pos]
    · exact htR.symm

/-- Exit corner hypothesis of the sub-strip `M1In` executor from the `em = 2` junction fact. -/
lemma corner_qB_of_em2_sub (hD : 4 ≤ intLen C r)
    (ctx : SubStripCtx C r 1 (intLen C r - 3))
    (hsmall : ctx.subConc 0 (intLen C r - 3 + 1) < 600 * ddeg)
    (hτ : ∀ j : Fin (intLen C r - 3 + 1), ctx.τ j = intConc C r (1 + j.val))
    (hU : ∀ i : Fin (intLen C r - 3), ctx.U i = v10Upper C r (1 + i.val + 1))
    (sOpt : Option Plane)
    (hs2 : (cornerUpperL_gen C r (intLen C r - 3) \
      (match sOpt with | none => ∅ | some s => {s})).card ≤ 1)
    (hs1 : ∀ s, sOpt = some s →
      s ∈ apexUpper C r (intLen C r - 3) ∩ cornerUpperL_gen C r (intLen C r - 3)) :
    (cornerUpperL_gen C r (intLen C r - 3)).card ≤ 1 ∨
      ((cornerUpperL_gen C r (intLen C r - 3)).card ≤ 2 ∧
        ∀ sm, subRightSlot ctx false false (intLen C r - 3 - 1) = some sm →
          dist (ivQ C r (1 + (intLen C r - 3) + 1)) sm = 1) := by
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
      have hu1 : s ∈ v10Upper C r (intLen C r - 2) := by
        have : v10Upper C r (intLen C r - 2) = apexUpper C r (intLen C r - 3) := by
          rw [← v10Upper_succ]; congr 1; omega
        rw [this]; exact hsU
      have hu2 : s ∈ v10Upper C r (intLen C r - 2 + 1) := by
        rw [v10Upper_succ]
        have := Finset.mem_of_mem_erase hsC
        rwa [show intLen C r - 3 + 1 = intLen C r - 2 by omega] at this
      have hd : dist (ivQ C r (intLen C r - 2 + 1)) s = 1 := by
        rw [v10Upper_eq (by omega)] at hu2
        exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu2).1).2
      have hne : s ≠ ivP C r (intLen C r - 2 + 1) := by
        rw [v10Upper_eq (by omega)] at hu1
        intro he; exact (Finset.mem_sdiff.mp hu1).2 (by simp [he])
      have hi : intLen C r - 3 - 1 + 1 = intLen C r - 3 := by omega
      have hidx1 : 1 + (intLen C r - 3 - 1) + 1 = intLen C r - 2 := by omega
      have hidx : 1 + (intLen C r - 3 - 1) + 2 = intLen C r - 2 + 1 := by omega
      have hsU' : s ∈ ctx.U ⟨intLen C r - 3 - 1, by omega⟩ := by
        rw [hU]; dsimp only; rw [hidx1]; exact hu1
      have hlt' : intLen C r - 3 - 1 < intLen C r - 3 := by omega
      have hsm_eq := sub_last_rightSlot_shared ctx hsmall hlt' hi
        ((hτ ⟨intLen C r - 3 - 1 + 1, Nat.succ_lt_succ hlt'⟩).trans (by rw [Nat.add_assoc]))
        (by omega) hsU' (by rw [hidx]; exact hd) (by rw [hidx]; exact hne) hsm
      rw [hsm_eq, show 1 + (intLen C r - 3) + 1 = intLen C r - 2 + 1 by omega]; exact hd

/-- Left-edge triangle flag of an `A5` (`true`) / `Ant` (`false`) interval. -/
lemma endKind_a5_ant_t0 {et0 : Bool}
    (hfam : IntervalNodeFamily C r (if et0 then EndKind.a5 else EndKind.ant).familyTag) :
    et0 = true ↔ isTriEdge M.X C (intVert C r 0) := by
  cases et0
  · have hfam' : IntervalNodeFamily C r .Ant := hfam
    cases hfam' with
    | Ant hlen e he hdeg4 hnt =>
      have h1 := hnt.1; rw [he] at h1
      exact iff_of_false (by decide) h1
  · have hfam' : IntervalNodeFamily C r .A5 := hfam
    cases hfam' with
    | A5 hlen c hc h5 htri => exact iff_of_true rfl (htri ⟨0, by omega⟩)

lemma endA_a_cid_kind {cid : ℕ} {b : Bool}
    (h : (if b then endA_isA5Cid cid else endA_isAntCid cid) = true) :
    endA_isDECid cid = false ∧ endA_cidEt0 cid = b ∧ endA_cidTlOut cid = true ∧ cid ≠ 0 := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨x, hx, hb⟩ := List.any_eq_true.mp h
    have hxe : x = cid := Nat.eq_of_beq_eq_true hb
    subst hxe
    clear h hb
    revert x; decide
  · simp only [↓reduceIte] at h
    obtain ⟨x, hx, hb⟩ := List.any_eq_true.mp h
    have hxe : x = cid := Nat.eq_of_beq_eq_true hb
    subst hxe
    clear h hb
    revert x; decide

lemma endH2Canon_facts_a {et0 fl : Bool} {n cid : ℕ}
    (h : endH2Canon (if et0 then EndKind.a5 else EndKind.ant) fl n = some cid) :
    (if et0 then endA_isA5Cid cid else endA_isAntCid cid) = true ∧
    ((n = 3 ∧ endA_isD3ACid cid = true) ∨
      (7 ≤ n ∧ n ≤ 27 ∧ endA_isMultiCid cid = true ∧ fl = true)) := by
  unfold endH2Canon at h
  exact v10Lookup_spec h
    (P := fun c => (if et0 then endA_isA5Cid c else endA_isAntCid c) = true)
    (Q := fun c y => (y = 3 ∧ endA_isD3ACid c = true) ∨
      (7 ≤ y ∧ y ≤ 27 ∧ endA_isMultiCid c = true ∧ fl = true))
    (by cases et0 <;> cases fl <;> decide)

lemma endH3SetCanon_facts_a {et0 : Bool} {n cid : ℕ}
    (h : endH3SetCanon (if et0 then EndKind.a5 else EndKind.ant) n = some cid) :
    (if et0 then endA_isA5Cid cid else endA_isAntCid cid) = true ∧
    (endNoneRCids.contains cid = true ∧
      ((n = 3 ∧ endA_isD3ACid cid = true) ∨ (7 ≤ n ∧ n ≤ 27 ∧ endA_isMultiCid cid = true))) := by
  unfold endH3SetCanon at h
  exact v10Lookup_spec h
    (P := fun c => (if et0 then endA_isA5Cid c else endA_isAntCid c) = true)
    (Q := fun c y => endNoneRCids.contains c = true ∧
      ((y = 3 ∧ endA_isD3ACid c = true) ∨ (7 ≤ y ∧ y ≤ 27 ∧ endA_isMultiCid c = true)))
    (by cases et0 <;> decide)

lemma endH3ClsCanon_facts_a {et0 : Bool} {cls : H3Cls} {n cid : ℕ}
    (h : endH3ClsCanon (if et0 then EndKind.a5 else EndKind.ant) cls n = some cid) :
    (if et0 then endA_isA5Cid cid else endA_isAntCid cid) = true ∧
    (7 ≤ n ∧ n ≤ 27 ∧ endA_isMultiCid cid = true ∧
      (cls = .r0 → endNoneRCids.contains cid = true)) := by
  unfold endH3ClsCanon at h
  exact v10Lookup_spec h
    (P := fun c => (if et0 then endA_isA5Cid c else endA_isAntCid c) = true)
    (Q := fun c y => 7 ≤ y ∧ y ≤ 27 ∧ endA_isMultiCid c = true ∧
      (cls = .r0 → endNoneRCids.contains c = true))
    (by cases et0 <;> cases cls <;> decide)

lemma doubleEndCanon_facts {t0 tL : Bool} {k cid : ℕ}
    (h : doubleEndCanon t0 tL k = some cid) :
    (endA_isDECid cid = true ∧ endA_cidEt0 cid = t0 ∧ endA_cidTlOut cid = tL ∧ cid ≠ 0) ∧
    ((k = 0 ∧ endA_isK0DECid cid = true) ∨ (2 ≤ k ∧ k ≤ 22 ∧ endA_isMultiCid cid = true)) := by
  unfold doubleEndCanon at h
  exact v10Lookup_spec h
    (P := fun c => endA_isDECid c = true ∧ endA_cidEt0 c = t0 ∧ endA_cidTlOut c = tL ∧ c ≠ 0)
    (Q := fun c y => (y = 0 ∧ endA_isK0DECid c = true) ∨
      (2 ≤ y ∧ y ≤ 22 ∧ endA_isMultiCid c = true))
    (by cases t0 <;> cases tL <;> decide)

end EndAGeom


variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
  {nodeGeom : ℕ → GeomBlockSpec} {I em : Fin (numIntervals C) → ℕ}
  {r0 : Fin (numIntervals C)} {rule : RuleSpec}
  {t eid pid_in pid_out em_in em_out : ℕ} {is_first : Bool}

/-- An interval of length `≥ 2` carries a non-`M1` node. -/
lemma _root_.Erdos1066.Lower19_72.OuterRuleSound.StepCtx.nm1_of_len (X : StepCtx C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
    (h : 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t)) :
    (nodeGeom (rule.nodes[t]'X.ht)).isM1 = false := by
  by_contra hne
  have h1 := (X.hg.hmatch t X.ht).2.2.2.2.1 (by simpa using hne)
  omega

/-- The `t0` flag of a non-`M1` node is the triangle flag of the first edge. -/
lemma _root_.Erdos1066.Lower19_72.OuterRuleSound.StepCtx.t0_eq (X : StepCtx C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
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


/-! ### EndA steps: `A5` / `Ant` end-defect nodes -/

section EndAStep

open Erdos1066.Lower19_72.CertRuleEndA

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
  {nodeGeom : ℕ → GeomBlockSpec} {I em : Fin (numIntervals C) → ℕ}
  {r0 : Fin (numIntervals C)} {rule : RuleSpec}
  {t eid pid_in pid_out em_in em_out : ℕ} {is_first : Bool}

/-- Family 3, end-defect nodes `A5` (`et0 = true`) / `Ant` (`et0 = false`), `D = n`. -/
theorem step_endA_a
    (X : StepCtx C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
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
  obtain ⟨hD3, hdeg1, hdeg_clean, htri, hge⟩ := endKind_a5_ant_geom hek_or hfam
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
      have hcc := subConc_le_cleanConc ctx (by omega) hτ
        (fun j => ⟨hdeg_clean (1 + j.val + 1) (by omega) (by omega),
          htri (1 + j.val + 1) (by omega) (by omega), htri (1 + j.val) (by omega) (by omega)⟩)
      push_cast at hT; linarith
    have hne1L := sub_colState_zero_ne_st1L ctx (by omega)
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
    have e := frozenNormalize_fields 1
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
theorem step_endH2_a
    (X : StepCtx C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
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
  refine step_endA_a X hfam (by push_cast at hT ⊢; linarith) hkind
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
theorem step_endH3Set_a
    (X : StepCtx C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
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
  refine step_endA_a X hfam hT hkind hn
    (fun h1 _ => (em1_out_noneR X h1 hnone).elim) (fun h7 => ?_)
  have hn27 : intLen C (cycShift (numIntervals_pos C) r0 t) ≤ 27 := by rcases hn with ⟨h1, _⟩ | ⟨_, h, _⟩ <;> omega
  obtain ⟨ctx0, hEctx0, _⟩ := hsub (by omega)
  have hcast_ctx : ∃ ctx : SubStripCtx C (cycShift (numIntervals_pos C) r0 t) 1 (intLen C (cycShift (numIntervals_pos C) r0 t) - 3),
      (∀ j : Fin (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 + 1), ctx.τ j = intConc C (cycShift (numIntervals_pos C) r0 t) (1 + j.val)) ∧
      (∀ i : Fin (intLen C (cycShift (numIntervals_pos C) r0 t) - 3), ctx.U i = v10Upper C (cycShift (numIntervals_pos C) r0 t) (1 + i.val + 1)) := by
    cases et0 <;> exact ⟨ctx0, hEctx0.1, hEctx0.2⟩
  obtain ⟨ctx, hτ, hU⟩ := hcast_ctx
  exact ⟨ctx, hτ, hU, fun p2 hsm hF => (endA_sub_tgt_a ctx hsm h7 hn27 hF et0 _).2.1 hc⟩

/-- Family 3, `endH3Cls` nodes of kind `A5` / `Ant`. -/
theorem step_endH3Cls_a
    (X : StepCtx C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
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
  refine step_endA_a X hfam hT hkind (Or.inr ⟨hn7, hn27, hmulti⟩)
    (fun h1 _ => ?_) (fun h7 => ?_)
  · cases cls with
    | r0 => exact (em1_out_noneR X h1 (hnone rfl)).elim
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
theorem step_doubleEnd
    (X : StepCtx C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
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
    have hfam := doubleEnd_family_doubleDefect hDE hThi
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
      subConc_le_cleanConc ctx (by omega) hτ (fun j => hclAt j.val (by omega))
    have hsmall : ctx.subConc 0 (intLen C (cycShift (numIntervals_pos C) r0 t) - 4 + 1) < 600 * ddeg := by linarith
    have htot0 : (ctx.subRawState (intLen C (cycShift (numIntervals_pos C) r0 t) - 4 - 1)).total = 0 := by
      have hle1 := ctx.sub_raw_total_le_one hsmall (by omega : intLen C (cycShift (numIntervals_pos C) r0 t) - 4 - 1 < intLen C (cycShift (numIntervals_pos C) r0 t) - 4)
      by_contra hne
      have h1 : (ctx.subRawState (intLen C (cycShift (numIntervals_pos C) r0 t) - 4 - 1)).total = 1 := by omega
      have h300 := (subStrip_subConc_ge_credit hsmall (by omega) h1).1
      linarith
    have hne1L := sub_colState_zero_ne_st1L ctx (by omega)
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
    have e := frozenNormalize_fields 1 (ctx.subRawState (intLen C (cycShift (numIntervals_pos C) r0 t) - 4 - 1))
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
