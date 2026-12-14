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

private theorem clsB3456 : checkRangeFast (rowCheck atlas) 3456 36 = true := by decide +kernel
private theorem clsB3492 : checkRangeFast (rowCheck atlas) 3492 36 = true := by decide +kernel
private theorem clsB3528 : checkRangeFast (rowCheck atlas) 3528 36 = true := by decide +kernel
private theorem clsB3564 : checkRangeFast (rowCheck atlas) 3564 36 = true := by decide +kernel
private theorem clsB3600 : checkRangeFast (rowCheck atlas) 3600 36 = true := by decide +kernel
private theorem clsB3636 : checkRangeFast (rowCheck atlas) 3636 36 = true := by decide +kernel
private theorem clsB3672 : checkRangeFast (rowCheck atlas) 3672 36 = true := by decide +kernel
private theorem clsB3708 : checkRangeFast (rowCheck atlas) 3708 36 = true := by decide +kernel
private theorem clsB3744 : checkRangeFast (rowCheck atlas) 3744 36 = true := by decide +kernel
private theorem clsB3780 : checkRangeFast (rowCheck atlas) 3780 36 = true := by decide +kernel
private theorem clsB3816 : checkRangeFast (rowCheck atlas) 3816 36 = true := by decide +kernel
private theorem clsB3852 : checkRangeFast (rowCheck atlas) 3852 36 = true := by decide +kernel
private theorem clsB3888 : checkRangeFast (rowCheck atlas) 3888 36 = true := by decide +kernel
private theorem clsB3924 : checkRangeFast (rowCheck atlas) 3924 36 = true := by decide +kernel
private theorem clsB3960 : checkRangeFast (rowCheck atlas) 3960 36 = true := by decide +kernel
private theorem clsB3996 : checkRangeFast (rowCheck atlas) 3996 36 = true := by decide +kernel
private theorem clsB4032 : checkRangeFast (rowCheck atlas) 4032 36 = true := by decide +kernel
private theorem clsB4068 : checkRangeFast (rowCheck atlas) 4068 36 = true := by decide +kernel
private theorem clsB4104 : checkRangeFast (rowCheck atlas) 4104 36 = true := by decide +kernel
private theorem clsB4140 : checkRangeFast (rowCheck atlas) 4140 36 = true := by decide +kernel
private theorem clsB4176 : checkRangeFast (rowCheck atlas) 4176 36 = true := by decide +kernel
private theorem clsB4212 : checkRangeFast (rowCheck atlas) 4212 36 = true := by decide +kernel
private theorem clsB4248 : checkRangeFast (rowCheck atlas) 4248 36 = true := by decide +kernel
private theorem clsB4284 : checkRangeFast (rowCheck atlas) 4284 36 = true := by decide +kernel
theorem rows3456 (i : ℕ) (ha : 3456 ≤ i) (hi : i < 4320) : rowCheck atlas i = true := by
  exact (if h : i < 3888 then (if h : i < 3672 then (if h : i < 3564 then (if h : i < 3492 then checkRangeFast_sound clsB3456 (by omega) (by omega) else (if h : i < 3528 then checkRangeFast_sound clsB3492 (by omega) (by omega) else checkRangeFast_sound clsB3528 (by omega) (by omega))) else (if h : i < 3600 then checkRangeFast_sound clsB3564 (by omega) (by omega) else (if h : i < 3636 then checkRangeFast_sound clsB3600 (by omega) (by omega) else checkRangeFast_sound clsB3636 (by omega) (by omega)))) else (if h : i < 3780 then (if h : i < 3708 then checkRangeFast_sound clsB3672 (by omega) (by omega) else (if h : i < 3744 then checkRangeFast_sound clsB3708 (by omega) (by omega) else checkRangeFast_sound clsB3744 (by omega) (by omega))) else (if h : i < 3816 then checkRangeFast_sound clsB3780 (by omega) (by omega) else (if h : i < 3852 then checkRangeFast_sound clsB3816 (by omega) (by omega) else checkRangeFast_sound clsB3852 (by omega) (by omega))))) else (if h : i < 4104 then (if h : i < 3996 then (if h : i < 3924 then checkRangeFast_sound clsB3888 (by omega) (by omega) else (if h : i < 3960 then checkRangeFast_sound clsB3924 (by omega) (by omega) else checkRangeFast_sound clsB3960 (by omega) (by omega))) else (if h : i < 4032 then checkRangeFast_sound clsB3996 (by omega) (by omega) else (if h : i < 4068 then checkRangeFast_sound clsB4032 (by omega) (by omega) else checkRangeFast_sound clsB4068 (by omega) (by omega)))) else (if h : i < 4212 then (if h : i < 4140 then checkRangeFast_sound clsB4104 (by omega) (by omega) else (if h : i < 4176 then checkRangeFast_sound clsB4140 (by omega) (by omega) else checkRangeFast_sound clsB4176 (by omega) (by omega))) else (if h : i < 4248 then checkRangeFast_sound clsB4212 (by omega) (by omega) else (if h : i < 4284 then checkRangeFast_sound clsB4248 (by omega) (by omega) else checkRangeFast_sound clsB4284 (by omega) (by omega))))))
