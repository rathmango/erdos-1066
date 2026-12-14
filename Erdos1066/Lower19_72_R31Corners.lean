module

public import Erdos1066.Lower19_72_R31Families
public import Erdos1066.Lower19_72_R31Nt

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
open G3b R30 Erdos1066.Lower19_72.OuterClassify
open Erdos1066.Lower19_72.CertRuleS3
open Erdos1066.Lower19_72.CertRuleFast
open Erdos1066.Lower19_72.OuterMntiM1Geom
open Erdos1066.Lower19_72.OuterCornerGeo
open Erdos1066.Lower19_72.OuterMergedTExec
open Erdos1066.Lower19_72.DPPeriodicity
set_option maxHeartbeats 3600000
set_option linter.unusedVariables false
namespace Steps
noncomputable section
variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
  {I em : Fin (numIntervals C) → ℕ}
  {r0 r : Fin (numIntervals C)} {rule : RuleSpec}
  {t eid pid_in pid_out em_in em_out : ℕ} {is_first : Bool}
variable (X : ContextB C CertData.nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
local notation "cid" => v10DPCanon (rule.nodes[t]'X.ht)
local notation "rr" => cycShift (numIntervals_pos C) r0 t

def Check5 (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (n pin pout t ei eo : ℕ) : Prop :=
  ∀ (L4 R4 : ℕ) (u5 : Plane) (ctxL : SubStripCtx C r 0 L4) (ctxR : SubStripCtx C r L4 R4) (lf rf : Bool),
    (1 ≤ L4 ∧ 1 ≤ R4 ∧ intLen C r = L4 + R4 + 2 ∧
      OuterV10CornerCompose.M5CornerData C r L4 u5 ∧ M5iSubCtx C r L4 R4 u5 ctxL ctxR ∧
      (ctxL.subRawState (L4 - 1)).total + (ctxR.subRawState (R4 - 1)).total = 1 ∧
      lf = (decide (2 ≤ L4) && (ctxL.subRawState (L4 - 1)).leftFree L4) ∧
      rf = (decide (3 ≤ R4) && (ctxR.subRawState (R4 - 1)).rightFree R4) ∧
      n ≠ 355 ∧
      ((n = 359 ∨ n = 361) ↔ lf = true) ∧
      ((n = 357 ∨ n = 361) ↔ rf = true) ∧
      ((n = 352 ∨ n = 353 ∨ n = 354) →
        lf = false ∧ rf = false ∧
        (n = 353 ↔ 4 ≤ L4 ∧ L1TauAt C r) ∧
        (n = 354 ↔ ¬ (4 ≤ L4 ∧ L1TauAt C r) ∧ 3 ≤ R4 ∧
          ctxR.SubIsPipe2Step (R4 - 3) ∧ RFreeAt C r (intLen C r - 3))) ∧
      (lf = true → 2 ≤ L4 ∧ LFreeAt C r) ∧
      (rf = true → 2 ≤ R4 ∧ RFreeAt C r (intLen C r - 3))) →
    bound5 ctxL ctxR u5 pin pout t ei eo

def CheckNt (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (n eid pin pout t ei eo : ℕ) : Prop :=
  ∀ (L4 R4 : ℕ) (wA wB : Plane) (totL totR : ℕ) (lf rf : Bool),
    (intLen C r = L4 + R4 + 3 ∧ MntiCornerData C r L4 wA wB ∧
      totL + totR = 1 ∧
      (L4 = 0 → totL = 0 ∧ lf = false) ∧
      (1 ≤ L4 → ∃ ctxL : SubStripCtx C r 0 L4, MntiLeftCtx C r L4 wA ctxL ∧
        (ctxL.subRawState (L4 - 1)).total = totL ∧
        lf = (decide (2 ≤ L4) && (ctxL.subRawState (L4 - 1)).leftFree L4)) ∧
      (R4 = 0 → totR = 0 ∧ rf = false) ∧
      (1 ≤ R4 → ∃ ctxR : SubStripCtx C r (L4 + 1) R4, MntiRightCtx C r L4 R4 wB ctxR ∧
        (ctxR.subRawState (R4 - 1)).total = totR ∧
        rf = (decide (2 ≤ R4) && (ctxR.subRawState (R4 - 1)).rightFree R4)) ∧
      n ≠ 355 ∧
      ((n = 359 ∨ n = 361) ↔ lf = true) ∧
      ((n = 357 ∨ n = 361) ↔ rf = true) ∧
      ((n = 352 ∨ n = 353 ∨ n = 354) →
        lf = false ∧ rf = false ∧
        (n = 353 ↔ 4 ≤ L4 ∧ L1TauAt C r) ∧
        (n = 354 ↔ ¬ (4 ≤ L4 ∧ L1TauAt C r) ∧
          ∃ ctxR : SubStripCtx C r (L4 + 1) R4, MntiRightCtx C r L4 R4 wB ctxR ∧
            3 ≤ R4 ∧ ctxR.SubIsPipe2Step (R4 - 3) ∧ RFreeAt C r (intLen C r - 3))) ∧
      (lf = true → 2 ≤ L4 ∧ LFreeAt C r) ∧
      (rf = true → 2 ≤ R4 ∧ RFreeAt C r (intLen C r - 3))) →
    (2 ≤ L4 → ∀ ctxL : SubStripCtx C r 0 L4, MntiLeftCtx C r L4 wA ctxL →
      (ctxL.subRawState (L4-1)).total = totL →
      lf = (decide (2 ≤ L4) && (ctxL.subRawState (L4-1)).leftFree L4) →
      ctxL.subConc 0 (L4+1) < 600*ddeg →
      ntLeft ctxL (s3_edgeIid.get eid) totL (lclass n totL) pin t ei) ∧
    (2 ≤ R4 → ∀ ctxR : SubStripCtx C r (L4+1) R4, MntiRightCtx C r L4 R4 wB ctxR →
      (ctxR.subRawState (R4-1)).total = totR →
      rf = (decide (2 ≤ R4) && (ctxR.subRawState (R4-1)).rightFree R4) →
      ctxR.subConc 0 (R4+1) < 600*ddeg →
      ntRight ctxR (s3_edgeIid.get eid) totL (lclass n totL) pout eo)

theorem corner5 (hs : cid ∈ S) (h : Arm5 C rr cid)
    (hb : Check5 C rr cid pid_in pid_out t em_in em_out) :
    StepGoal C CertData.nodeGeom r0 rule t pid_in pid_out em_in em_out := by
  obtain ⟨hf,L,R,u,l,a,lf,rf,hfct⟩ := h
  have hp := hb L R u l a lf rf hfct
  obtain ⟨hl,hr,hD,d,hctx,_,_,_,hne,lli,rri,hff,hfl,hfr⟩ := hfct
  refine step5 X rfl hs hf hl hr hD (selected X hs).1.1 d l a hctx ?_ ?_ hp
  · intro h1
    rcases in1 X hs h1 with h | (h | h)
    · exact hfl (lli.mp h)
    · obtain ⟨h4,hτ⟩ := (hff (Or.inr (Or.inl h))).2.2.1.mp h
      exact ⟨by omega,hτ.1⟩
    · exact (hne h).elim
  · intro h1
    rcases out1 X hs h1 with h | (h | h)
    · exact hfr (rri.mp h)
    · obtain ⟨_,h3,_,hfR⟩ := (hff (Or.inr (Or.inr h))).2.2.2.mp h
      exact ⟨by omega,hfR⟩
    · exact (hne h).elim

theorem classBound (n a : ℕ) : ¬ (lclass n a = 2 ∧ a = 0) := by
  rintro ⟨he,rfl⟩
  by_cases h : n = 359 ∨ n = 361
  · rw [lclass,ite_eq_left h] at he; cases he
  · rw [lclass,ite_eq_right h,ite_eq_right (fun h => (by decide : (0:ℕ) ≠ 1) h.2)] at he; cases he

theorem cornerNt (hs : cid ∈ S) (h : ArmNt C rr cid)
    (hb : CheckNt C rr cid eid pid_in pid_out t em_in em_out) :
    StepGoal C CertData.nodeGeom r0 rule t pid_in pid_out em_in em_out := by
  obtain ⟨hf,L,R,wA,wB,a,b,lf,rf,hfct⟩ := h
  obtain ⟨bl,br⟩ := hb L R wA wB a b lf rf hfct
  obtain ⟨hD,d,hsum,hl0,hl,hr0,hr,hne,lli,rri,hff,hfl,hfr⟩ := hfct
  have hL : L ≤ 1 → ¬ (cid = 359 ∨ cid = 361) := fun h e => by have := (hfl (lli.mp e)).1; omega
  have hR : R ≤ 1 → ¬ (cid = 357 ∨ cid = 361) := fun h e => by have := (hfr (rri.mp e)).1; omega
  have hc : R ≤ 1 → a = 1 →
      ((cid = 359 ∧ lclass cid a = 1) ∨ (cid = 353 ∧ lclass cid a = 2) ∨
      (cid = 352 ∧ lclass cid a = 0)) := by
    intro hR1 ha
    have h354 : cid ≠ 354 := by
      intro h
      obtain ⟨_,_,_,h3,_⟩ := (hff (Or.inr (Or.inr h))).2.2.2.mp h
      omega
    have hnot := hR hR1
    simp only [S,List.mem_cons,List.not_mem_nil,or_false] at hs
    unfold lclass
    split_ifs <;> omega
  refine stepNt X rfl hs hf hD (selected X hs).1.1 d ?_ ?_ (totL := a) (cls := lclass cid a)
    (by omega) (by unfold lclass; split_ifs <;> omega)
    (classBound cid a) ?_ ?_ ?_ ?_
  · intro h1
    rcases in1 X hs h1 with h | (h | h)
    · exact hfl (lli.mp h)
    · obtain ⟨h4,hτ⟩ := (hff (Or.inr (Or.inl h))).2.2.1.mp h
      exact ⟨by omega,hτ.1⟩
    · exact (hne h).elim
  · intro h1
    rcases out1 X hs h1 with h | (h | h)
    · exact hfr (rri.mp h)
    · obtain ⟨_,_,_,h3,_,hfR⟩ := (hff (Or.inr (Or.inr h))).2.2.2.mp h
      exact ⟨by omega,hfR⟩
    · exact (hne h).elim
  · intro h
    have hz := (hl0 h).1
    exact ⟨hz, by simp [lclass,hL (by omega),hz]⟩
  · intro h
    obtain ⟨l,hlc,ht,he⟩ := hl h
    refine ⟨l,hlc,fun hsm => ?_⟩
    by_cases h2 : 2 ≤ L
    · exact bl h2 l hlc ht he hsm
    have hone : L = 1 := by omega
    subst L
    have hz : a = 0 := ht.symm.trans (shortTotal l hsm)
    rw [hz,show lclass cid 0 = 0 by simp [lclass,hL (by omega)]]
    exact shortL X hs l hsm
  · intro h
    have := (hr0 h).1
    exact ⟨by omega,hc (by omega) (by omega)⟩
  · intro h
    obtain ⟨l,hlc,ht,he⟩ := hr h
    refine ⟨l,hlc,fun hsm => ?_⟩
    by_cases h2 : 2 ≤ R
    · exact br h2 l hlc ht he hsm
    have hone : R = 1 := by omega
    subst R
    have hz : b = 0 := ht.symm.trans (shortTotal l hsm)
    have ha : a = 1 := by omega
    have hcl := hc (by omega) ha
    subst a
    exact shortR X hs l hsm hcl
