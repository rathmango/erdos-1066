module

public import Erdos1066.Lower19_72_R30A
public import Erdos1066.Lower19_72_R30Replay

@[expose] public section

open Erdos1066.Lower19_72
open G3bConsumer G3b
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
open Erdos1066.Lower19_72.OuterClassify
open G3bRoute
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000
namespace R30

theorem step_off {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {g : ℕ → GeomBlockSpec} {I em : Fin (numIntervals C) → ℕ}
    {r0 : Fin (numIntervals C)} {rule : RuleSpec} {t eid pin pout ei eo : ℕ} {f : Bool}
    (X : ContextB C g I em r0 rule t eid pin pout ei eo f)
    (ho : v10DPCanon (rule.nodes[t]'X.ht) ∉ S) :
    StepGoal C g r0 rule t pin pout ei eo := by
  have h := (old_off X.sem ho).2
  have hs := X.hnosink _ (List.getElem_mem X.ht)
  cases hm : (V10ExpectedMeta (rule.nodes[t]'X.ht)).isM1 with
  | true => exact step_direct_m1B X hm
  | false =>
    simp only [hm, hs, Bool.false_eq_true, ↓reduceIte] at h
    rcases h.2 with h | h | h | h | h | h | h | h | h | h | h | h
    · exact step_direct_triD1B X h.1 h.2
    · obtain ⟨hc,hS,_,hT,hn,ht,hl,hr,hL,_⟩ := h
      exact step_cleanH0B X hc hS hT hn ht hl hr hL
    · obtain ⟨_,hc,hS,_,hT,hn,ht,hcls,hl,_,hL,_⟩ := h
      exact step_cleanH1B X hc hS hT hn ht hcls hl hL
    · obtain ⟨_,hc,hS,_,hT,hn,ht,hcls,hnd,hl,_,hL,_⟩ := h
      exact step_ch2AB X rfl hc hS hT hn ht hcls hnd hl hL
    · obtain ⟨_,_,_,_,hc,hS,hD,hT,h3,hf,hb,hl,_⟩ := h
      exact step_ch2BB X rfl hc hS hD hT h3 hf hb hl
    · obtain ⟨k,_,_,hc,hf,hD,hT,hm,hl,hr⟩ := h
      cases k with
      | a5 => exact step_endH2_aB X (et0 := true) hc hf hD hT hm hr
      | ant => exact step_endH2_aB X (et0 := false) hc hf hD hT hm hr
      | m5e => exact step_endH2_mB X (etL := true) hc hf hD hT hm hl
      | mnte => exact step_endH2_mB X (etL := false) hc hf hD hT hm hl
    · obtain ⟨k,_,hc,hf,hD,_,hT,hm⟩ := h
      cases k with
      | a5 => exact step_endH3Set_aB X (et0 := true) hc hf hD hT hm
      | ant => exact step_endH3Set_aB X (et0 := false) hc hf hD hT hm
      | m5e => exact step_endH3Set_mB X (etL := true) hc hf hD hT hm
      | mnte => exact step_endH3Set_mB X (etL := false) hc hf hD hT hm
    · obtain ⟨k,_,_,hc,hf,hD,_,hT,hm,hl,hr,hL,hR⟩ := h
      cases k with
      | a5 => exact step_endH3Cls_aB X (et0 := true) hc hf hD hT hm hr hR
      | ant => exact step_endH3Cls_aB X (et0 := false) hc hf hD hT hm hr hR
      | m5e => exact step_endH3Cls_mB X (etL := true) hc hf hD hT hm hl hL
      | mnte => exact step_endH3Cls_mB X (etL := false) hc hf hD hT hm hl hL
    · obtain ⟨_,_,_,hc,hd,hD,hT,_,_,hf⟩ := h
      exact step_doubleEndB X hc hd hD hT hf
    · obtain ⟨_,_,_,_,_,hc,hf,hl,hr,hD,hT,d,hm,hL,_⟩ := h
      exact step_m5iB X rfl hc hf hl hr hD hT d hm hL
    · obtain ⟨_,_,_,_,_,_,_,hc,hf,hD,hT,d,h33,hm,hL,hR⟩ := h
      exact step_mntiB X rfl hc hf hD hT d h33 hm hL hR
    · exact (ho h.1).elim

theorem allStepsOff : ∀ {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (I em : Fin (numIntervals C) → ℕ) (r0 : Fin (numIntervals C)) (rule : RuleSpec)
    (t eid pin pout ei eo : ℕ) (f : Bool)
    (X : ContextB C CertData.nodeGeom I em r0 rule t eid pin pout ei eo f),
    v10DPCanon (rule.nodes[t]'X.ht) ∉ S →
    StepGoal C CertData.nodeGeom r0 rule t pin pout ei eo := by
  intro M C I em r0 rule t eid pin pout ei eo f X
  exact step_off X

def OnS : Prop := ∀ {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (I em : Fin (numIntervals C) → ℕ) (r0 : Fin (numIntervals C)) (rule : RuleSpec)
    (t eid pin pout ei eo : ℕ) (f : Bool)
    (X : ContextB C CertData.nodeGeom I em r0 rule t eid pin pout ei eo f),
    v10DPCanon (rule.nodes[t]'X.ht) ∈ S →
    StepGoal C CertData.nodeGeom r0 rule t pin pout ei eo

theorem residual : AllSteps ↔ OnS := by
  constructor
  · intro h M C I em r0 rule t eid pin pout ei eo f X _
    exact h C I em r0 rule t eid pin pout ei eo f X
  · intro h M C I em r0 rule t eid pin pout ei eo f X
    by_cases hs : v10DPCanon (rule.nodes[t]'X.ht) ∈ S
    · exact h C I em r0 rule t eid pin pout ei eo f X hs
    · exact step_off X hs

end R30
