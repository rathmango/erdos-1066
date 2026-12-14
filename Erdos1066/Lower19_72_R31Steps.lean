module

public import Erdos1066.Lower19_72_R31Corners
public import Erdos1066.Lower19_72_R31Base
public import Erdos1066.Lower19_72_R31Frozen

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

def Bounds : Prop := ∀ {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (I em : Fin (numIntervals C) → ℕ) (r0 : Fin (numIntervals C)) (rule : RuleSpec)
    (t eid pin pout ei eo : ℕ) (f : Bool)
    (X : ContextB C CertData.nodeGeom I em r0 rule t eid pin pout ei eo f),
    let r := cycShift (numIntervals_pos C) r0 t
    let n := v10DPCanon (rule.nodes[t]'X.ht)
    n ∈ S →
    (Three C r n → cleanBound C r pin pout t ei eo) ∧
    (Bang C r n → cleanBound C r pin pout t ei eo) ∧
    (Anchored C r n → cleanBound C r pin pout t ei eo) ∧
    (Arm5 C r n → Check5 C r n pin pout t ei eo) ∧
    (ArmNt C r n → CheckNt C r n eid pin pout t ei eo)

theorem ofBounds (h : Bounds) : R30.OnS := by
  intro M C I em r0 rule t eid pin pout ei eo f X hs
  obtain ⟨h3,hbang,hb,h5,hn⟩ := h C I em r0 rule t eid pin pout ei eo f X hs
  rcases splitArms X hs with a|a|a|a|a
  · exact cleanA X hs a.1 (h3 a)
  · exact cleanA X hs a.1 (hbang a)
  · exact cleanB X hs a (hb a)
  · exact corner5 X hs a (h5 a)
  · exact cornerNt X hs a (hn a)

theorem allSteps (h : Bounds) : G3bRoute.AllSteps := R30.residual.mpr (ofBounds h)
theorem combined (h : Bounds) : G3bRoute.ExactGeom := R31.exactGeom (ofBounds h)


def Residual : Prop := ∀ {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (I em : Fin (numIntervals C) → ℕ) (r0 : Fin (numIntervals C)) (rule : RuleSpec)
    (t eid pin pout ei eo : ℕ) (f : Bool)
    (X : ContextB C CertData.nodeGeom I em r0 rule t eid pin pout ei eo f),
    let r := cycShift (numIntervals_pos C) r0 t
    let n := v10DPCanon (rule.nodes[t]'X.ht)
    n ∈ S →
    (Three C r n → ¬ traceA C r n → cleanBound C r pin pout t ei eo) ∧
    (Bang C r n → ¬ traceA C r n → cleanBound C r pin pout t ei eo) ∧
    (Anchored C r n → ¬ traceB C r n → cleanBound C r pin pout t ei eo) ∧
    (Arm5 C r n → Check5 C r n pin pout t ei eo) ∧
    (ArmNt C r n → CheckNt C r n eid pin pout t ei eo)


theorem ofResidual (h : Residual) : R30.OnS := by
  intro M C I em r0 rule t eid pin pout ei eo f X hs
  obtain ⟨h3,hbang,hb,h5,hn⟩ := h C I em r0 rule t eid pin pout ei eo f X hs
  rcases splitArms X hs with a|a|a|a|a
  · by_cases htr : traceA C (cycShift (numIntervals_pos C) r0 t) (v10DPCanon (rule.nodes[t]'X.ht))
    · exact frozenA X hs a.1 htr
    · exact cleanA X hs a.1 (h3 a htr)
  · by_cases htr : traceA C (cycShift (numIntervals_pos C) r0 t) (v10DPCanon (rule.nodes[t]'X.ht))
    · exact frozenA X hs a.1 htr
    · exact cleanA X hs a.1 (hbang a htr)
  · by_cases htr : traceB C (cycShift (numIntervals_pos C) r0 t) (v10DPCanon (rule.nodes[t]'X.ht))
    · exact frozenB X hs a htr
    · exact cleanB X hs a (hb a htr)
  · exact corner5 X hs a (h5 a)
  · exact cornerNt X hs a (hn a)

theorem combinedResidual (h : Residual) : G3bRoute.ExactGeom := R31.exactGeom (ofResidual h)
