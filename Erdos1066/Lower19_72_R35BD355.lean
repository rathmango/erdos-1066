module

public import Erdos1066.Lower19_72_R35BG355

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
variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
  {I em : Fin (numIntervals C) → ℕ}
  {r0 r : Fin (numIntervals C)} {rule : RuleSpec}
  {t eid pid_in pid_out em_in em_out : ℕ} {is_first : Bool}
namespace B35
open Clean34 R33
open Erdos1066.Lower19_72.CertRuleNat

noncomputable section
private def vv234 : T16 (Vec) := (.l .e)
private def ps234 : T16 (List ℕ) := (.l [0])
private def sol234 : Lower := ⟨vv234,ps234⟩
private theorem dp234B0 : checkRangeFast (score book355 sol234 2359 1) 0 1 = true := by decide +kernel
private theorem bound234 : Sound book355 sol234 2359 1 := by
  refine ⟨by decide +kernel,?_⟩
  intro i hi
  change i < 1 at hi
  exact checkRangeFast_sound dp234B0 (by omega) (by omega)
theorem cert234 : Certified book355 0 0 1 true 2359 := ⟨sol234,by decide +kernel,bound234⟩
private def vv978 : T16 (Vec) := (.l .e)
private def ps978 : T16 (List ℕ) := (.l [0])
private def sol978 : Lower := ⟨vv978,ps978⟩
private theorem dp978B0 : checkRangeFast (score book355 sol978 583 0) 0 1 = true := by decide +kernel
private theorem bound978 : Sound book355 sol978 583 0 := by
  refine ⟨by decide +kernel,?_⟩
  intro i hi
  change i < 1 at hi
  exact checkRangeFast_sound dp978B0 (by omega) (by omega)
theorem cert978 : Certified book355 14 1 0 false 583 := ⟨sol978,by decide +kernel,bound978⟩
private def vv1573 : T16 (Vec) := (.l .e)
private def ps1573 : T16 (List ℕ) := (.l [0])
private def sol1573 : Lower := ⟨vv1573,ps1573⟩
private theorem dp1573B0 : checkRangeFast (score book355 sol1573 328 0) 0 1 = true := by decide +kernel
private theorem bound1573 : Sound book355 sol1573 328 0 := by
  refine ⟨by decide +kernel,?_⟩
  intro i hi
  change i < 1 at hi
  exact checkRangeFast_sound dp1573B0 (by omega) (by omega)
theorem cert1573 : Certified book355 98 1 0 false 328 := ⟨sol1573,by decide +kernel,bound1573⟩
private def vv2612 : T16 (Vec) := (.l .e)
private def ps2612 : T16 (List ℕ) := (.l [0])
private def sol2612 : Lower := ⟨vv2612,ps2612⟩
private theorem dp2612B0 : checkRangeFast (score book355 sol2612 1086 0) 0 1 = true := by decide +kernel
private theorem bound2612 : Sound book355 sol2612 1086 0 := by
  refine ⟨by decide +kernel,?_⟩
  intro i hi
  change i < 1 at hi
  exact checkRangeFast_sound dp2612B0 (by omega) (by omega)
theorem cert2612 : Certified book355 980 1 0 false 1086 := ⟨sol2612,by decide +kernel,bound2612⟩
theorem cert2787 : Certified book355 1114 1 0 false 1086 := ⟨sol2612,by decide +kernel,bound2612⟩
