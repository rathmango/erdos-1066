module

public import Erdos1066.Lower19_72_R35BData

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

private theorem clsB1728 : checkRangeFast (rowCheck atlas) 1728 36 = true := by decide +kernel
private theorem clsB1764 : checkRangeFast (rowCheck atlas) 1764 36 = true := by decide +kernel
private theorem clsB1800 : checkRangeFast (rowCheck atlas) 1800 36 = true := by decide +kernel
private theorem clsB1836 : checkRangeFast (rowCheck atlas) 1836 36 = true := by decide +kernel
private theorem clsB1872 : checkRangeFast (rowCheck atlas) 1872 36 = true := by decide +kernel
private theorem clsB1908 : checkRangeFast (rowCheck atlas) 1908 36 = true := by decide +kernel
private theorem clsB1944 : checkRangeFast (rowCheck atlas) 1944 36 = true := by decide +kernel
private theorem clsB1980 : checkRangeFast (rowCheck atlas) 1980 36 = true := by decide +kernel
private theorem clsB2016 : checkRangeFast (rowCheck atlas) 2016 36 = true := by decide +kernel
private theorem clsB2052 : checkRangeFast (rowCheck atlas) 2052 36 = true := by decide +kernel
private theorem clsB2088 : checkRangeFast (rowCheck atlas) 2088 36 = true := by decide +kernel
private theorem clsB2124 : checkRangeFast (rowCheck atlas) 2124 36 = true := by decide +kernel
private theorem clsB2160 : checkRangeFast (rowCheck atlas) 2160 36 = true := by decide +kernel
private theorem clsB2196 : checkRangeFast (rowCheck atlas) 2196 36 = true := by decide +kernel
private theorem clsB2232 : checkRangeFast (rowCheck atlas) 2232 36 = true := by decide +kernel
private theorem clsB2268 : checkRangeFast (rowCheck atlas) 2268 36 = true := by decide +kernel
private theorem clsB2304 : checkRangeFast (rowCheck atlas) 2304 36 = true := by decide +kernel
private theorem clsB2340 : checkRangeFast (rowCheck atlas) 2340 36 = true := by decide +kernel
private theorem clsB2376 : checkRangeFast (rowCheck atlas) 2376 36 = true := by decide +kernel
private theorem clsB2412 : checkRangeFast (rowCheck atlas) 2412 36 = true := by decide +kernel
private theorem clsB2448 : checkRangeFast (rowCheck atlas) 2448 36 = true := by decide +kernel
private theorem clsB2484 : checkRangeFast (rowCheck atlas) 2484 36 = true := by decide +kernel
private theorem clsB2520 : checkRangeFast (rowCheck atlas) 2520 36 = true := by decide +kernel
private theorem clsB2556 : checkRangeFast (rowCheck atlas) 2556 36 = true := by decide +kernel
theorem rows1728 (i : ℕ) (ha : 1728 ≤ i) (hi : i < 2592) : rowCheck atlas i = true := by
  exact (if h : i < 2160 then (if h : i < 1944 then (if h : i < 1836 then (if h : i < 1764 then checkRangeFast_sound clsB1728 (by omega) (by omega) else (if h : i < 1800 then checkRangeFast_sound clsB1764 (by omega) (by omega) else checkRangeFast_sound clsB1800 (by omega) (by omega))) else (if h : i < 1872 then checkRangeFast_sound clsB1836 (by omega) (by omega) else (if h : i < 1908 then checkRangeFast_sound clsB1872 (by omega) (by omega) else checkRangeFast_sound clsB1908 (by omega) (by omega)))) else (if h : i < 2052 then (if h : i < 1980 then checkRangeFast_sound clsB1944 (by omega) (by omega) else (if h : i < 2016 then checkRangeFast_sound clsB1980 (by omega) (by omega) else checkRangeFast_sound clsB2016 (by omega) (by omega))) else (if h : i < 2088 then checkRangeFast_sound clsB2052 (by omega) (by omega) else (if h : i < 2124 then checkRangeFast_sound clsB2088 (by omega) (by omega) else checkRangeFast_sound clsB2124 (by omega) (by omega))))) else (if h : i < 2376 then (if h : i < 2268 then (if h : i < 2196 then checkRangeFast_sound clsB2160 (by omega) (by omega) else (if h : i < 2232 then checkRangeFast_sound clsB2196 (by omega) (by omega) else checkRangeFast_sound clsB2232 (by omega) (by omega))) else (if h : i < 2304 then checkRangeFast_sound clsB2268 (by omega) (by omega) else (if h : i < 2340 then checkRangeFast_sound clsB2304 (by omega) (by omega) else checkRangeFast_sound clsB2340 (by omega) (by omega)))) else (if h : i < 2484 then (if h : i < 2412 then checkRangeFast_sound clsB2376 (by omega) (by omega) else (if h : i < 2448 then checkRangeFast_sound clsB2412 (by omega) (by omega) else checkRangeFast_sound clsB2448 (by omega) (by omega))) else (if h : i < 2520 then checkRangeFast_sound clsB2484 (by omega) (by omega) else (if h : i < 2556 then checkRangeFast_sound clsB2520 (by omega) (by omega) else checkRangeFast_sound clsB2556 (by omega) (by omega))))))
