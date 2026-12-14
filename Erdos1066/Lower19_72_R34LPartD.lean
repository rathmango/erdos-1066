module

public import Erdos1066.Lower19_72_R34LMonitor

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
private theorem chkD2988 : checkRangeFast check 2988 47 = true := by decide +kernel
private theorem chkD3035 : checkRangeFast check 3035 47 = true := by decide +kernel
private theorem chkD3082 : checkRangeFast check 3082 47 = true := by decide +kernel
private theorem chkD3129 : checkRangeFast check 3129 48 = true := by decide +kernel
private theorem chkD3177 : checkRangeFast check 3177 47 = true := by decide +kernel
private theorem chkD3224 : checkRangeFast check 3224 47 = true := by decide +kernel
private theorem chkD3271 : checkRangeFast check 3271 47 = true := by decide +kernel
private theorem chkD3318 : checkRangeFast check 3318 48 = true := by decide +kernel
private theorem chkD3366 : checkRangeFast check 3366 47 = true := by decide +kernel
private theorem chkD3413 : checkRangeFast check 3413 47 = true := by decide +kernel
private theorem chkD3460 : checkRangeFast check 3460 47 = true := by decide +kernel
private theorem chkD3507 : checkRangeFast check 3507 48 = true := by decide +kernel
private theorem chkD3555 : checkRangeFast check 3555 47 = true := by decide +kernel
private theorem chkD3602 : checkRangeFast check 3602 48 = true := by decide +kernel
private theorem chkD3650 : checkRangeFast check 3650 47 = true := by decide +kernel
private theorem chkD3697 : checkRangeFast check 3697 48 = true := by decide +kernel
theorem allD {g : ℕ} (hl : 2988 ≤ g) (hu : g < 3745) : check g = true :=
  (if h : g < 3366 then (if h : g < 3177 then (if h : g < 3082 then (if h : g < 3035 then checkRangeFast_sound chkD2988 (by omega) (by omega) else checkRangeFast_sound chkD3035 (by omega) (by omega)) else (if h : g < 3129 then checkRangeFast_sound chkD3082 (by omega) (by omega) else checkRangeFast_sound chkD3129 (by omega) (by omega))) else (if h : g < 3271 then (if h : g < 3224 then checkRangeFast_sound chkD3177 (by omega) (by omega) else checkRangeFast_sound chkD3224 (by omega) (by omega)) else (if h : g < 3318 then checkRangeFast_sound chkD3271 (by omega) (by omega) else checkRangeFast_sound chkD3318 (by omega) (by omega)))) else (if h : g < 3555 then (if h : g < 3460 then (if h : g < 3413 then checkRangeFast_sound chkD3366 (by omega) (by omega) else checkRangeFast_sound chkD3413 (by omega) (by omega)) else (if h : g < 3507 then checkRangeFast_sound chkD3460 (by omega) (by omega) else checkRangeFast_sound chkD3507 (by omega) (by omega))) else (if h : g < 3650 then (if h : g < 3602 then checkRangeFast_sound chkD3555 (by omega) (by omega) else checkRangeFast_sound chkD3602 (by omega) (by omega)) else (if h : g < 3697 then checkRangeFast_sound chkD3650 (by omega) (by omega) else checkRangeFast_sound chkD3697 (by omega) (by omega)))))
