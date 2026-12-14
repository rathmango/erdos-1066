module

public import Erdos1066.Lower19_72_R32Results

@[expose] public section

open G3bRoute Erdos1066.Lower19_72
set_option autoImplicit false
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
open G3b R30 Erdos1066.Lower19_72.OuterClassify
open Erdos1066.Lower19_72.CertRuleS3
open Erdos1066.Lower19_72.CertRuleFast
open Erdos1066.Lower19_72.OuterMntiM1Geom
open Erdos1066.Lower19_72.OuterCornerGeo
open Erdos1066.Lower19_72.OuterMergedTExec
open Erdos1066.Lower19_72.DPPeriodicity
namespace Steps
noncomputable section
variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
  {I em : Fin (numIntervals C) → ℕ}
  {r0 r : Fin (numIntervals C)} {rule : RuleSpec}
  {t eid pid_in pid_out em_in em_out : ℕ} {is_first : Bool}
attribute [local irreducible] s3B_gidOf s3_gFS s3_gMeta



namespace R32

def Needs (P : Family) : Prop := ∀ {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (I em : Fin (numIntervals C) → ℕ) (r0 : Fin (numIntervals C)) (rule : RuleSpec)
    (t eid pin pout ei eo : ℕ) (f : Bool)
    (X : ContextB C CertData.nodeGeom I em r0 rule t eid pin pout ei eo f),
    let r := cycShift (numIntervals_pos C) r0 t
    let n := v10DPCanon (rule.nodes[t]'X.ht)
    n ∈ S → P C r n → cleanBound C r pin pout t ei eo

def CleanChecks : Prop := Needs MissThree ∧ Needs MissBang ∧ Needs BlockedB ∧ Needs MissB

theorem checksIff : Needs Three ∧ Needs Bang ∧ Needs Anchored ↔ CleanChecks := by
  constructor
  · rintro ⟨h3,hb,ha⟩
    exact ⟨fun C I em r rule t id a b c d f X hs h => h3 C I em r rule t id a b c d f X hs h.1,
      fun C I em r rule t id a b c d f X hs h => hb C I em r rule t id a b c d f X hs h.1,
      fun C I em r rule t id a b c d f X hs h => ha C I em r rule t id a b c d f X hs h.1,
      fun C I em r rule t id a b c d f X hs h => ha C I em r rule t id a b c d f X hs h.1⟩
  · rintro ⟨h3,hb,hi,hm⟩
    refine ⟨?_,?_,?_⟩ <;> intro M C I em r rule t id a b c d f X _ _ hs h
    · by_cases hr : routeA C (cycShift (numIntervals_pos C) r t) (v10DPCanon (rule.nodes[t]'X.ht))
      · exact boundA X hs h.1 hr
      exact h3 C I em r rule t id a b c d f X hs ⟨h,rawFive h,hr⟩
    · by_cases hr : routeA C (cycShift (numIntervals_pos C) r t) (v10DPCanon (rule.nodes[t]'X.ht))
      · exact boundA X hs h.1 hr
      exact hb C I em r rule t id a b c d f X hs ⟨h,bangLength h,hr⟩
    · by_cases hr : routeB C (cycShift (numIntervals_pos C) r t) (v10DPCanon (rule.nodes[t]'X.ht))
      · exact boundB X hs h hr
      exact ((remainingB X hs h).mp hr).elim (hi C I em r rule t id a b c d f X hs)
        (hm C I em r rule t id a b c d f X hs)

theorem toSteps (h : CleanChecks) : CleanLeft := by
  obtain ⟨a,b,c⟩ := checksIff.mpr h
  apply cleanIff.mp
  refine ⟨?_,?_,?_⟩ <;> intro M C I em r rule t id pin pout ei eo f X hs hh
  · exact cleanA X hs hh.1 (a C I em r rule t id pin pout ei eo f X hs hh)
  · exact cleanA X hs hh.1 (b C I em r rule t id pin pout ei eo f X hs hh)
  · exact cleanB X hs hh (c C I em r rule t id pin pout ei eo f X hs hh)

theorem combinedChecks (h : CleanChecks) (h5 : Covers Arm5) (hn : Covers ArmNt) :
    R30.OnS ∧ G3bRoute.ExactGeom :=
  ⟨onS (toSteps h) h5 hn,exactGeom (toSteps h) h5 hn⟩

end R32
