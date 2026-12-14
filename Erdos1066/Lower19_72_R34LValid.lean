module

public import Erdos1066.Lower19_72_R34LMachine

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
namespace Clean34
open R33
private theorem chkValid0 : checkRangeFast certified 0 117 = true := by decide +kernel
private theorem chkValid117 : checkRangeFast certified 117 117 = true := by decide +kernel
private theorem chkValid234 : checkRangeFast certified 234 117 = true := by decide +kernel
private theorem chkValid351 : checkRangeFast certified 351 117 = true := by decide +kernel
private theorem chkValid468 : checkRangeFast certified 468 117 = true := by decide +kernel
private theorem chkValid585 : checkRangeFast certified 585 117 = true := by decide +kernel
private theorem chkValid702 : checkRangeFast certified 702 117 = true := by decide +kernel
private theorem chkValid819 : checkRangeFast certified 819 117 = true := by decide +kernel
private theorem chkValid936 : checkRangeFast certified 936 117 = true := by decide +kernel
private theorem chkValid1053 : checkRangeFast certified 1053 117 = true := by decide +kernel
private theorem chkValid1170 : checkRangeFast certified 1170 117 = true := by decide +kernel
private theorem chkValid1287 : checkRangeFast certified 1287 117 = true := by decide +kernel
private theorem chkValid1404 : checkRangeFast certified 1404 117 = true := by decide +kernel
private theorem chkValid1521 : checkRangeFast certified 1521 117 = true := by decide +kernel
private theorem chkValid1638 : checkRangeFast certified 1638 117 = true := by decide +kernel
private theorem chkValid1755 : checkRangeFast certified 1755 117 = true := by decide +kernel
private theorem chkValid1872 : checkRangeFast certified 1872 117 = true := by decide +kernel
private theorem chkValid1989 : checkRangeFast certified 1989 117 = true := by decide +kernel
private theorem chkValid2106 : checkRangeFast certified 2106 117 = true := by decide +kernel
private theorem chkValid2223 : checkRangeFast certified 2223 117 = true := by decide +kernel
private theorem chkValid2340 : checkRangeFast certified 2340 117 = true := by decide +kernel
private theorem chkValid2457 : checkRangeFast certified 2457 117 = true := by decide +kernel
private theorem chkValid2574 : checkRangeFast certified 2574 117 = true := by decide +kernel
private theorem chkValid2691 : checkRangeFast certified 2691 117 = true := by decide +kernel
private theorem chkValid2808 : checkRangeFast certified 2808 117 = true := by decide +kernel
private theorem chkValid2925 : checkRangeFast certified 2925 117 = true := by decide +kernel
private theorem chkValid3042 : checkRangeFast certified 3042 117 = true := by decide +kernel
private theorem chkValid3159 : checkRangeFast certified 3159 117 = true := by decide +kernel
private theorem chkValid3276 : checkRangeFast certified 3276 117 = true := by decide +kernel
private theorem chkValid3393 : checkRangeFast certified 3393 117 = true := by decide +kernel
private theorem chkValid3510 : checkRangeFast certified 3510 117 = true := by decide +kernel
private theorem chkValid3627 : checkRangeFast certified 3627 118 = true := by decide +kernel
theorem allValid {g : ℕ} (hl : 0 ≤ g) (hu : g < 3745) : certified g = true :=
  (if h : g < 1872 then (if h : g < 936 then (if h : g < 468 then (if h : g < 234 then (if h : g < 117 then checkRangeFast_sound chkValid0 (by omega) (by omega) else checkRangeFast_sound chkValid117 (by omega) (by omega)) else (if h : g < 351 then checkRangeFast_sound chkValid234 (by omega) (by omega) else checkRangeFast_sound chkValid351 (by omega) (by omega))) else (if h : g < 702 then (if h : g < 585 then checkRangeFast_sound chkValid468 (by omega) (by omega) else checkRangeFast_sound chkValid585 (by omega) (by omega)) else (if h : g < 819 then checkRangeFast_sound chkValid702 (by omega) (by omega) else checkRangeFast_sound chkValid819 (by omega) (by omega)))) else (if h : g < 1404 then (if h : g < 1170 then (if h : g < 1053 then checkRangeFast_sound chkValid936 (by omega) (by omega) else checkRangeFast_sound chkValid1053 (by omega) (by omega)) else (if h : g < 1287 then checkRangeFast_sound chkValid1170 (by omega) (by omega) else checkRangeFast_sound chkValid1287 (by omega) (by omega))) else (if h : g < 1638 then (if h : g < 1521 then checkRangeFast_sound chkValid1404 (by omega) (by omega) else checkRangeFast_sound chkValid1521 (by omega) (by omega)) else (if h : g < 1755 then checkRangeFast_sound chkValid1638 (by omega) (by omega) else checkRangeFast_sound chkValid1755 (by omega) (by omega))))) else (if h : g < 2808 then (if h : g < 2340 then (if h : g < 2106 then (if h : g < 1989 then checkRangeFast_sound chkValid1872 (by omega) (by omega) else checkRangeFast_sound chkValid1989 (by omega) (by omega)) else (if h : g < 2223 then checkRangeFast_sound chkValid2106 (by omega) (by omega) else checkRangeFast_sound chkValid2223 (by omega) (by omega))) else (if h : g < 2574 then (if h : g < 2457 then checkRangeFast_sound chkValid2340 (by omega) (by omega) else checkRangeFast_sound chkValid2457 (by omega) (by omega)) else (if h : g < 2691 then checkRangeFast_sound chkValid2574 (by omega) (by omega) else checkRangeFast_sound chkValid2691 (by omega) (by omega)))) else (if h : g < 3276 then (if h : g < 3042 then (if h : g < 2925 then checkRangeFast_sound chkValid2808 (by omega) (by omega) else checkRangeFast_sound chkValid2925 (by omega) (by omega)) else (if h : g < 3159 then checkRangeFast_sound chkValid3042 (by omega) (by omega) else checkRangeFast_sound chkValid3159 (by omega) (by omega))) else (if h : g < 3510 then (if h : g < 3393 then checkRangeFast_sound chkValid3276 (by omega) (by omega) else checkRangeFast_sound chkValid3393 (by omega) (by omega)) else (if h : g < 3627 then checkRangeFast_sound chkValid3510 (by omega) (by omega) else checkRangeFast_sound chkValid3627 (by omega) (by omega))))))
