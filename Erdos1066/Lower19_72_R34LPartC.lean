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
private theorem chkC1788 : checkRangeFast check 1788 37 = true := by decide +kernel
private theorem chkC1825 : checkRangeFast check 1825 38 = true := by decide +kernel
private theorem chkC1863 : checkRangeFast check 1863 37 = true := by decide +kernel
private theorem chkC1900 : checkRangeFast check 1900 38 = true := by decide +kernel
private theorem chkC1938 : checkRangeFast check 1938 37 = true := by decide +kernel
private theorem chkC1975 : checkRangeFast check 1975 38 = true := by decide +kernel
private theorem chkC2013 : checkRangeFast check 2013 37 = true := by decide +kernel
private theorem chkC2050 : checkRangeFast check 2050 38 = true := by decide +kernel
private theorem chkC2088 : checkRangeFast check 2088 37 = true := by decide +kernel
private theorem chkC2125 : checkRangeFast check 2125 38 = true := by decide +kernel
private theorem chkC2163 : checkRangeFast check 2163 37 = true := by decide +kernel
private theorem chkC2200 : checkRangeFast check 2200 38 = true := by decide +kernel
private theorem chkC2238 : checkRangeFast check 2238 37 = true := by decide +kernel
private theorem chkC2275 : checkRangeFast check 2275 38 = true := by decide +kernel
private theorem chkC2313 : checkRangeFast check 2313 37 = true := by decide +kernel
private theorem chkC2350 : checkRangeFast check 2350 38 = true := by decide +kernel
private theorem chkC2388 : checkRangeFast check 2388 37 = true := by decide +kernel
private theorem chkC2425 : checkRangeFast check 2425 38 = true := by decide +kernel
private theorem chkC2463 : checkRangeFast check 2463 37 = true := by decide +kernel
private theorem chkC2500 : checkRangeFast check 2500 38 = true := by decide +kernel
private theorem chkC2538 : checkRangeFast check 2538 37 = true := by decide +kernel
private theorem chkC2575 : checkRangeFast check 2575 38 = true := by decide +kernel
private theorem chkC2613 : checkRangeFast check 2613 37 = true := by decide +kernel
private theorem chkC2650 : checkRangeFast check 2650 38 = true := by decide +kernel
private theorem chkC2688 : checkRangeFast check 2688 37 = true := by decide +kernel
private theorem chkC2725 : checkRangeFast check 2725 38 = true := by decide +kernel
private theorem chkC2763 : checkRangeFast check 2763 37 = true := by decide +kernel
private theorem chkC2800 : checkRangeFast check 2800 38 = true := by decide +kernel
private theorem chkC2838 : checkRangeFast check 2838 37 = true := by decide +kernel
private theorem chkC2875 : checkRangeFast check 2875 38 = true := by decide +kernel
private theorem chkC2913 : checkRangeFast check 2913 37 = true := by decide +kernel
private theorem chkC2950 : checkRangeFast check 2950 38 = true := by decide +kernel
theorem allC {g : ℕ} (hl : 1788 ≤ g) (hu : g < 2988) : check g = true :=
  (if h : g < 2388 then (if h : g < 2088 then (if h : g < 1938 then (if h : g < 1863 then (if h : g < 1825 then checkRangeFast_sound chkC1788 (by omega) (by omega) else checkRangeFast_sound chkC1825 (by omega) (by omega)) else (if h : g < 1900 then checkRangeFast_sound chkC1863 (by omega) (by omega) else checkRangeFast_sound chkC1900 (by omega) (by omega))) else (if h : g < 2013 then (if h : g < 1975 then checkRangeFast_sound chkC1938 (by omega) (by omega) else checkRangeFast_sound chkC1975 (by omega) (by omega)) else (if h : g < 2050 then checkRangeFast_sound chkC2013 (by omega) (by omega) else checkRangeFast_sound chkC2050 (by omega) (by omega)))) else (if h : g < 2238 then (if h : g < 2163 then (if h : g < 2125 then checkRangeFast_sound chkC2088 (by omega) (by omega) else checkRangeFast_sound chkC2125 (by omega) (by omega)) else (if h : g < 2200 then checkRangeFast_sound chkC2163 (by omega) (by omega) else checkRangeFast_sound chkC2200 (by omega) (by omega))) else (if h : g < 2313 then (if h : g < 2275 then checkRangeFast_sound chkC2238 (by omega) (by omega) else checkRangeFast_sound chkC2275 (by omega) (by omega)) else (if h : g < 2350 then checkRangeFast_sound chkC2313 (by omega) (by omega) else checkRangeFast_sound chkC2350 (by omega) (by omega))))) else (if h : g < 2688 then (if h : g < 2538 then (if h : g < 2463 then (if h : g < 2425 then checkRangeFast_sound chkC2388 (by omega) (by omega) else checkRangeFast_sound chkC2425 (by omega) (by omega)) else (if h : g < 2500 then checkRangeFast_sound chkC2463 (by omega) (by omega) else checkRangeFast_sound chkC2500 (by omega) (by omega))) else (if h : g < 2613 then (if h : g < 2575 then checkRangeFast_sound chkC2538 (by omega) (by omega) else checkRangeFast_sound chkC2575 (by omega) (by omega)) else (if h : g < 2650 then checkRangeFast_sound chkC2613 (by omega) (by omega) else checkRangeFast_sound chkC2650 (by omega) (by omega)))) else (if h : g < 2838 then (if h : g < 2763 then (if h : g < 2725 then checkRangeFast_sound chkC2688 (by omega) (by omega) else checkRangeFast_sound chkC2725 (by omega) (by omega)) else (if h : g < 2800 then checkRangeFast_sound chkC2763 (by omega) (by omega) else checkRangeFast_sound chkC2800 (by omega) (by omega))) else (if h : g < 2913 then (if h : g < 2875 then checkRangeFast_sound chkC2838 (by omega) (by omega) else checkRangeFast_sound chkC2875 (by omega) (by omega)) else (if h : g < 2950 then checkRangeFast_sound chkC2913 (by omega) (by omega) else checkRangeFast_sound chkC2950 (by omega) (by omega))))))
