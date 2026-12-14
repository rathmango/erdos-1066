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

private theorem clsB2592 : checkRangeFast (rowCheck atlas) 2592 36 = true := by decide +kernel
private theorem clsB2628 : checkRangeFast (rowCheck atlas) 2628 36 = true := by decide +kernel
private theorem clsB2664 : checkRangeFast (rowCheck atlas) 2664 36 = true := by decide +kernel
private theorem clsB2700 : checkRangeFast (rowCheck atlas) 2700 36 = true := by decide +kernel
private theorem clsB2736 : checkRangeFast (rowCheck atlas) 2736 36 = true := by decide +kernel
private theorem clsB2772 : checkRangeFast (rowCheck atlas) 2772 36 = true := by decide +kernel
private theorem clsB2808 : checkRangeFast (rowCheck atlas) 2808 36 = true := by decide +kernel
private theorem clsB2844 : checkRangeFast (rowCheck atlas) 2844 36 = true := by decide +kernel
private theorem clsB2880 : checkRangeFast (rowCheck atlas) 2880 36 = true := by decide +kernel
private theorem clsB2916 : checkRangeFast (rowCheck atlas) 2916 36 = true := by decide +kernel
private theorem clsB2952 : checkRangeFast (rowCheck atlas) 2952 36 = true := by decide +kernel
private theorem clsB2988 : checkRangeFast (rowCheck atlas) 2988 36 = true := by decide +kernel
private theorem clsB3024 : checkRangeFast (rowCheck atlas) 3024 36 = true := by decide +kernel
private theorem clsB3060 : checkRangeFast (rowCheck atlas) 3060 36 = true := by decide +kernel
private theorem clsB3096 : checkRangeFast (rowCheck atlas) 3096 36 = true := by decide +kernel
private theorem clsB3132 : checkRangeFast (rowCheck atlas) 3132 36 = true := by decide +kernel
private theorem clsB3168 : checkRangeFast (rowCheck atlas) 3168 36 = true := by decide +kernel
private theorem clsB3204 : checkRangeFast (rowCheck atlas) 3204 36 = true := by decide +kernel
private theorem clsB3240 : checkRangeFast (rowCheck atlas) 3240 36 = true := by decide +kernel
private theorem clsB3276 : checkRangeFast (rowCheck atlas) 3276 36 = true := by decide +kernel
private theorem clsB3312 : checkRangeFast (rowCheck atlas) 3312 36 = true := by decide +kernel
private theorem clsB3348 : checkRangeFast (rowCheck atlas) 3348 36 = true := by decide +kernel
private theorem clsB3384 : checkRangeFast (rowCheck atlas) 3384 36 = true := by decide +kernel
private theorem clsB3420 : checkRangeFast (rowCheck atlas) 3420 36 = true := by decide +kernel
theorem rows2592 (i : ℕ) (ha : 2592 ≤ i) (hi : i < 3456) : rowCheck atlas i = true := by
  exact (if h : i < 3024 then (if h : i < 2808 then (if h : i < 2700 then (if h : i < 2628 then checkRangeFast_sound clsB2592 (by omega) (by omega) else (if h : i < 2664 then checkRangeFast_sound clsB2628 (by omega) (by omega) else checkRangeFast_sound clsB2664 (by omega) (by omega))) else (if h : i < 2736 then checkRangeFast_sound clsB2700 (by omega) (by omega) else (if h : i < 2772 then checkRangeFast_sound clsB2736 (by omega) (by omega) else checkRangeFast_sound clsB2772 (by omega) (by omega)))) else (if h : i < 2916 then (if h : i < 2844 then checkRangeFast_sound clsB2808 (by omega) (by omega) else (if h : i < 2880 then checkRangeFast_sound clsB2844 (by omega) (by omega) else checkRangeFast_sound clsB2880 (by omega) (by omega))) else (if h : i < 2952 then checkRangeFast_sound clsB2916 (by omega) (by omega) else (if h : i < 2988 then checkRangeFast_sound clsB2952 (by omega) (by omega) else checkRangeFast_sound clsB2988 (by omega) (by omega))))) else (if h : i < 3240 then (if h : i < 3132 then (if h : i < 3060 then checkRangeFast_sound clsB3024 (by omega) (by omega) else (if h : i < 3096 then checkRangeFast_sound clsB3060 (by omega) (by omega) else checkRangeFast_sound clsB3096 (by omega) (by omega))) else (if h : i < 3168 then checkRangeFast_sound clsB3132 (by omega) (by omega) else (if h : i < 3204 then checkRangeFast_sound clsB3168 (by omega) (by omega) else checkRangeFast_sound clsB3204 (by omega) (by omega)))) else (if h : i < 3348 then (if h : i < 3276 then checkRangeFast_sound clsB3240 (by omega) (by omega) else (if h : i < 3312 then checkRangeFast_sound clsB3276 (by omega) (by omega) else checkRangeFast_sound clsB3312 (by omega) (by omega))) else (if h : i < 3384 then checkRangeFast_sound clsB3348 (by omega) (by omega) else (if h : i < 3420 then checkRangeFast_sound clsB3384 (by omega) (by omega) else checkRangeFast_sound clsB3420 (by omega) (by omega))))))
