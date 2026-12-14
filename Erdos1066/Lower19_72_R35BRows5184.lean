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

private theorem clsB5184 : checkRangeFast (rowCheck atlas) 5184 36 = true := by decide +kernel
private theorem clsB5220 : checkRangeFast (rowCheck atlas) 5220 36 = true := by decide +kernel
private theorem clsB5256 : checkRangeFast (rowCheck atlas) 5256 36 = true := by decide +kernel
private theorem clsB5292 : checkRangeFast (rowCheck atlas) 5292 36 = true := by decide +kernel
private theorem clsB5328 : checkRangeFast (rowCheck atlas) 5328 36 = true := by decide +kernel
private theorem clsB5364 : checkRangeFast (rowCheck atlas) 5364 36 = true := by decide +kernel
private theorem clsB5400 : checkRangeFast (rowCheck atlas) 5400 36 = true := by decide +kernel
private theorem clsB5436 : checkRangeFast (rowCheck atlas) 5436 36 = true := by decide +kernel
private theorem clsB5472 : checkRangeFast (rowCheck atlas) 5472 36 = true := by decide +kernel
private theorem clsB5508 : checkRangeFast (rowCheck atlas) 5508 36 = true := by decide +kernel
private theorem clsB5544 : checkRangeFast (rowCheck atlas) 5544 36 = true := by decide +kernel
private theorem clsB5580 : checkRangeFast (rowCheck atlas) 5580 36 = true := by decide +kernel
private theorem clsB5616 : checkRangeFast (rowCheck atlas) 5616 36 = true := by decide +kernel
private theorem clsB5652 : checkRangeFast (rowCheck atlas) 5652 36 = true := by decide +kernel
private theorem clsB5688 : checkRangeFast (rowCheck atlas) 5688 36 = true := by decide +kernel
private theorem clsB5724 : checkRangeFast (rowCheck atlas) 5724 36 = true := by decide +kernel
private theorem clsB5760 : checkRangeFast (rowCheck atlas) 5760 36 = true := by decide +kernel
private theorem clsB5796 : checkRangeFast (rowCheck atlas) 5796 36 = true := by decide +kernel
private theorem clsB5832 : checkRangeFast (rowCheck atlas) 5832 36 = true := by decide +kernel
private theorem clsB5868 : checkRangeFast (rowCheck atlas) 5868 36 = true := by decide +kernel
private theorem clsB5904 : checkRangeFast (rowCheck atlas) 5904 36 = true := by decide +kernel
private theorem clsB5940 : checkRangeFast (rowCheck atlas) 5940 36 = true := by decide +kernel
private theorem clsB5976 : checkRangeFast (rowCheck atlas) 5976 36 = true := by decide +kernel
private theorem clsB6012 : checkRangeFast (rowCheck atlas) 6012 36 = true := by decide +kernel
theorem rows5184 (i : ℕ) (ha : 5184 ≤ i) (hi : i < 6048) : rowCheck atlas i = true := by
  exact (if h : i < 5616 then (if h : i < 5400 then (if h : i < 5292 then (if h : i < 5220 then checkRangeFast_sound clsB5184 (by omega) (by omega) else (if h : i < 5256 then checkRangeFast_sound clsB5220 (by omega) (by omega) else checkRangeFast_sound clsB5256 (by omega) (by omega))) else (if h : i < 5328 then checkRangeFast_sound clsB5292 (by omega) (by omega) else (if h : i < 5364 then checkRangeFast_sound clsB5328 (by omega) (by omega) else checkRangeFast_sound clsB5364 (by omega) (by omega)))) else (if h : i < 5508 then (if h : i < 5436 then checkRangeFast_sound clsB5400 (by omega) (by omega) else (if h : i < 5472 then checkRangeFast_sound clsB5436 (by omega) (by omega) else checkRangeFast_sound clsB5472 (by omega) (by omega))) else (if h : i < 5544 then checkRangeFast_sound clsB5508 (by omega) (by omega) else (if h : i < 5580 then checkRangeFast_sound clsB5544 (by omega) (by omega) else checkRangeFast_sound clsB5580 (by omega) (by omega))))) else (if h : i < 5832 then (if h : i < 5724 then (if h : i < 5652 then checkRangeFast_sound clsB5616 (by omega) (by omega) else (if h : i < 5688 then checkRangeFast_sound clsB5652 (by omega) (by omega) else checkRangeFast_sound clsB5688 (by omega) (by omega))) else (if h : i < 5760 then checkRangeFast_sound clsB5724 (by omega) (by omega) else (if h : i < 5796 then checkRangeFast_sound clsB5760 (by omega) (by omega) else checkRangeFast_sound clsB5796 (by omega) (by omega)))) else (if h : i < 5940 then (if h : i < 5868 then checkRangeFast_sound clsB5832 (by omega) (by omega) else (if h : i < 5904 then checkRangeFast_sound clsB5868 (by omega) (by omega) else checkRangeFast_sound clsB5904 (by omega) (by omega))) else (if h : i < 5976 then checkRangeFast_sound clsB5940 (by omega) (by omega) else (if h : i < 6012 then checkRangeFast_sound clsB5976 (by omega) (by omega) else checkRangeFast_sound clsB6012 (by omega) (by omega))))))
