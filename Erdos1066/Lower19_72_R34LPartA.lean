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
private theorem chkA0 : checkRangeFast check 0 28 = true := by decide +kernel
private theorem chkA28 : checkRangeFast check 28 28 = true := by decide +kernel
private theorem chkA56 : checkRangeFast check 56 28 = true := by decide +kernel
private theorem chkA84 : checkRangeFast check 84 28 = true := by decide +kernel
private theorem chkA112 : checkRangeFast check 112 28 = true := by decide +kernel
private theorem chkA140 : checkRangeFast check 140 28 = true := by decide +kernel
private theorem chkA168 : checkRangeFast check 168 28 = true := by decide +kernel
private theorem chkA196 : checkRangeFast check 196 29 = true := by decide +kernel
private theorem chkA225 : checkRangeFast check 225 28 = true := by decide +kernel
private theorem chkA253 : checkRangeFast check 253 28 = true := by decide +kernel
private theorem chkA281 : checkRangeFast check 281 28 = true := by decide +kernel
private theorem chkA309 : checkRangeFast check 309 28 = true := by decide +kernel
private theorem chkA337 : checkRangeFast check 337 28 = true := by decide +kernel
private theorem chkA365 : checkRangeFast check 365 28 = true := by decide +kernel
private theorem chkA393 : checkRangeFast check 393 28 = true := by decide +kernel
private theorem chkA421 : checkRangeFast check 421 29 = true := by decide +kernel
private theorem chkA450 : checkRangeFast check 450 28 = true := by decide +kernel
private theorem chkA478 : checkRangeFast check 478 28 = true := by decide +kernel
private theorem chkA506 : checkRangeFast check 506 28 = true := by decide +kernel
private theorem chkA534 : checkRangeFast check 534 28 = true := by decide +kernel
private theorem chkA562 : checkRangeFast check 562 28 = true := by decide +kernel
private theorem chkA590 : checkRangeFast check 590 28 = true := by decide +kernel
private theorem chkA618 : checkRangeFast check 618 28 = true := by decide +kernel
private theorem chkA646 : checkRangeFast check 646 29 = true := by decide +kernel
private theorem chkA675 : checkRangeFast check 675 28 = true := by decide +kernel
private theorem chkA703 : checkRangeFast check 703 28 = true := by decide +kernel
private theorem chkA731 : checkRangeFast check 731 28 = true := by decide +kernel
private theorem chkA759 : checkRangeFast check 759 28 = true := by decide +kernel
private theorem chkA787 : checkRangeFast check 787 28 = true := by decide +kernel
private theorem chkA815 : checkRangeFast check 815 28 = true := by decide +kernel
private theorem chkA843 : checkRangeFast check 843 28 = true := by decide +kernel
private theorem chkA871 : checkRangeFast check 871 29 = true := by decide +kernel
theorem allA {g : ℕ} (hl : 0 ≤ g) (hu : g < 900) : check g = true :=
  (if h : g < 450 then (if h : g < 225 then (if h : g < 112 then (if h : g < 56 then (if h : g < 28 then checkRangeFast_sound chkA0 (by omega) (by omega) else checkRangeFast_sound chkA28 (by omega) (by omega)) else (if h : g < 84 then checkRangeFast_sound chkA56 (by omega) (by omega) else checkRangeFast_sound chkA84 (by omega) (by omega))) else (if h : g < 168 then (if h : g < 140 then checkRangeFast_sound chkA112 (by omega) (by omega) else checkRangeFast_sound chkA140 (by omega) (by omega)) else (if h : g < 196 then checkRangeFast_sound chkA168 (by omega) (by omega) else checkRangeFast_sound chkA196 (by omega) (by omega)))) else (if h : g < 337 then (if h : g < 281 then (if h : g < 253 then checkRangeFast_sound chkA225 (by omega) (by omega) else checkRangeFast_sound chkA253 (by omega) (by omega)) else (if h : g < 309 then checkRangeFast_sound chkA281 (by omega) (by omega) else checkRangeFast_sound chkA309 (by omega) (by omega))) else (if h : g < 393 then (if h : g < 365 then checkRangeFast_sound chkA337 (by omega) (by omega) else checkRangeFast_sound chkA365 (by omega) (by omega)) else (if h : g < 421 then checkRangeFast_sound chkA393 (by omega) (by omega) else checkRangeFast_sound chkA421 (by omega) (by omega))))) else (if h : g < 675 then (if h : g < 562 then (if h : g < 506 then (if h : g < 478 then checkRangeFast_sound chkA450 (by omega) (by omega) else checkRangeFast_sound chkA478 (by omega) (by omega)) else (if h : g < 534 then checkRangeFast_sound chkA506 (by omega) (by omega) else checkRangeFast_sound chkA534 (by omega) (by omega))) else (if h : g < 618 then (if h : g < 590 then checkRangeFast_sound chkA562 (by omega) (by omega) else checkRangeFast_sound chkA590 (by omega) (by omega)) else (if h : g < 646 then checkRangeFast_sound chkA618 (by omega) (by omega) else checkRangeFast_sound chkA646 (by omega) (by omega)))) else (if h : g < 787 then (if h : g < 731 then (if h : g < 703 then checkRangeFast_sound chkA675 (by omega) (by omega) else checkRangeFast_sound chkA703 (by omega) (by omega)) else (if h : g < 759 then checkRangeFast_sound chkA731 (by omega) (by omega) else checkRangeFast_sound chkA759 (by omega) (by omega))) else (if h : g < 843 then (if h : g < 815 then checkRangeFast_sound chkA787 (by omega) (by omega) else checkRangeFast_sound chkA815 (by omega) (by omega)) else (if h : g < 871 then checkRangeFast_sound chkA843 (by omega) (by omega) else checkRangeFast_sound chkA871 (by omega) (by omega))))))
