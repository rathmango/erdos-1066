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
private theorem chkB900 : checkRangeFast check 900 27 = true := by decide +kernel
private theorem chkB927 : checkRangeFast check 927 28 = true := by decide +kernel
private theorem chkB955 : checkRangeFast check 955 28 = true := by decide +kernel
private theorem chkB983 : checkRangeFast check 983 28 = true := by decide +kernel
private theorem chkB1011 : checkRangeFast check 1011 27 = true := by decide +kernel
private theorem chkB1038 : checkRangeFast check 1038 28 = true := by decide +kernel
private theorem chkB1066 : checkRangeFast check 1066 28 = true := by decide +kernel
private theorem chkB1094 : checkRangeFast check 1094 28 = true := by decide +kernel
private theorem chkB1122 : checkRangeFast check 1122 27 = true := by decide +kernel
private theorem chkB1149 : checkRangeFast check 1149 28 = true := by decide +kernel
private theorem chkB1177 : checkRangeFast check 1177 28 = true := by decide +kernel
private theorem chkB1205 : checkRangeFast check 1205 28 = true := by decide +kernel
private theorem chkB1233 : checkRangeFast check 1233 27 = true := by decide +kernel
private theorem chkB1260 : checkRangeFast check 1260 28 = true := by decide +kernel
private theorem chkB1288 : checkRangeFast check 1288 28 = true := by decide +kernel
private theorem chkB1316 : checkRangeFast check 1316 28 = true := by decide +kernel
private theorem chkB1344 : checkRangeFast check 1344 27 = true := by decide +kernel
private theorem chkB1371 : checkRangeFast check 1371 28 = true := by decide +kernel
private theorem chkB1399 : checkRangeFast check 1399 28 = true := by decide +kernel
private theorem chkB1427 : checkRangeFast check 1427 28 = true := by decide +kernel
private theorem chkB1455 : checkRangeFast check 1455 27 = true := by decide +kernel
private theorem chkB1482 : checkRangeFast check 1482 28 = true := by decide +kernel
private theorem chkB1510 : checkRangeFast check 1510 28 = true := by decide +kernel
private theorem chkB1538 : checkRangeFast check 1538 28 = true := by decide +kernel
private theorem chkB1566 : checkRangeFast check 1566 27 = true := by decide +kernel
private theorem chkB1593 : checkRangeFast check 1593 28 = true := by decide +kernel
private theorem chkB1621 : checkRangeFast check 1621 28 = true := by decide +kernel
private theorem chkB1649 : checkRangeFast check 1649 28 = true := by decide +kernel
private theorem chkB1677 : checkRangeFast check 1677 27 = true := by decide +kernel
private theorem chkB1704 : checkRangeFast check 1704 28 = true := by decide +kernel
private theorem chkB1732 : checkRangeFast check 1732 28 = true := by decide +kernel
private theorem chkB1760 : checkRangeFast check 1760 28 = true := by decide +kernel
theorem allB {g : ℕ} (hl : 900 ≤ g) (hu : g < 1788) : check g = true :=
  (if h : g < 1344 then (if h : g < 1122 then (if h : g < 1011 then (if h : g < 955 then (if h : g < 927 then checkRangeFast_sound chkB900 (by omega) (by omega) else checkRangeFast_sound chkB927 (by omega) (by omega)) else (if h : g < 983 then checkRangeFast_sound chkB955 (by omega) (by omega) else checkRangeFast_sound chkB983 (by omega) (by omega))) else (if h : g < 1066 then (if h : g < 1038 then checkRangeFast_sound chkB1011 (by omega) (by omega) else checkRangeFast_sound chkB1038 (by omega) (by omega)) else (if h : g < 1094 then checkRangeFast_sound chkB1066 (by omega) (by omega) else checkRangeFast_sound chkB1094 (by omega) (by omega)))) else (if h : g < 1233 then (if h : g < 1177 then (if h : g < 1149 then checkRangeFast_sound chkB1122 (by omega) (by omega) else checkRangeFast_sound chkB1149 (by omega) (by omega)) else (if h : g < 1205 then checkRangeFast_sound chkB1177 (by omega) (by omega) else checkRangeFast_sound chkB1205 (by omega) (by omega))) else (if h : g < 1288 then (if h : g < 1260 then checkRangeFast_sound chkB1233 (by omega) (by omega) else checkRangeFast_sound chkB1260 (by omega) (by omega)) else (if h : g < 1316 then checkRangeFast_sound chkB1288 (by omega) (by omega) else checkRangeFast_sound chkB1316 (by omega) (by omega))))) else (if h : g < 1566 then (if h : g < 1455 then (if h : g < 1399 then (if h : g < 1371 then checkRangeFast_sound chkB1344 (by omega) (by omega) else checkRangeFast_sound chkB1371 (by omega) (by omega)) else (if h : g < 1427 then checkRangeFast_sound chkB1399 (by omega) (by omega) else checkRangeFast_sound chkB1427 (by omega) (by omega))) else (if h : g < 1510 then (if h : g < 1482 then checkRangeFast_sound chkB1455 (by omega) (by omega) else checkRangeFast_sound chkB1482 (by omega) (by omega)) else (if h : g < 1538 then checkRangeFast_sound chkB1510 (by omega) (by omega) else checkRangeFast_sound chkB1538 (by omega) (by omega)))) else (if h : g < 1677 then (if h : g < 1621 then (if h : g < 1593 then checkRangeFast_sound chkB1566 (by omega) (by omega) else checkRangeFast_sound chkB1593 (by omega) (by omega)) else (if h : g < 1649 then checkRangeFast_sound chkB1621 (by omega) (by omega) else checkRangeFast_sound chkB1649 (by omega) (by omega))) else (if h : g < 1732 then (if h : g < 1704 then checkRangeFast_sound chkB1677 (by omega) (by omega) else checkRangeFast_sound chkB1704 (by omega) (by omega)) else (if h : g < 1760 then checkRangeFast_sound chkB1732 (by omega) (by omega) else checkRangeFast_sound chkB1760 (by omega) (by omega))))))
