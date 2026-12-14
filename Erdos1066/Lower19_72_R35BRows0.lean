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

private theorem clsB0 : checkRangeFast (rowCheck atlas) 0 36 = true := by decide +kernel
private theorem clsB36 : checkRangeFast (rowCheck atlas) 36 36 = true := by decide +kernel
private theorem clsB72 : checkRangeFast (rowCheck atlas) 72 36 = true := by decide +kernel
private theorem clsB108 : checkRangeFast (rowCheck atlas) 108 36 = true := by decide +kernel
private theorem clsB144 : checkRangeFast (rowCheck atlas) 144 36 = true := by decide +kernel
private theorem clsB180 : checkRangeFast (rowCheck atlas) 180 36 = true := by decide +kernel
private theorem clsB216 : checkRangeFast (rowCheck atlas) 216 36 = true := by decide +kernel
private theorem clsB252 : checkRangeFast (rowCheck atlas) 252 36 = true := by decide +kernel
private theorem clsB288 : checkRangeFast (rowCheck atlas) 288 36 = true := by decide +kernel
private theorem clsB324 : checkRangeFast (rowCheck atlas) 324 36 = true := by decide +kernel
private theorem clsB360 : checkRangeFast (rowCheck atlas) 360 36 = true := by decide +kernel
private theorem clsB396 : checkRangeFast (rowCheck atlas) 396 36 = true := by decide +kernel
private theorem clsB432 : checkRangeFast (rowCheck atlas) 432 36 = true := by decide +kernel
private theorem clsB468 : checkRangeFast (rowCheck atlas) 468 36 = true := by decide +kernel
private theorem clsB504 : checkRangeFast (rowCheck atlas) 504 36 = true := by decide +kernel
private theorem clsB540 : checkRangeFast (rowCheck atlas) 540 36 = true := by decide +kernel
private theorem clsB576 : checkRangeFast (rowCheck atlas) 576 36 = true := by decide +kernel
private theorem clsB612 : checkRangeFast (rowCheck atlas) 612 36 = true := by decide +kernel
private theorem clsB648 : checkRangeFast (rowCheck atlas) 648 36 = true := by decide +kernel
private theorem clsB684 : checkRangeFast (rowCheck atlas) 684 36 = true := by decide +kernel
private theorem clsB720 : checkRangeFast (rowCheck atlas) 720 36 = true := by decide +kernel
private theorem clsB756 : checkRangeFast (rowCheck atlas) 756 36 = true := by decide +kernel
private theorem clsB792 : checkRangeFast (rowCheck atlas) 792 36 = true := by decide +kernel
private theorem clsB828 : checkRangeFast (rowCheck atlas) 828 36 = true := by decide +kernel
theorem rows0 (i : ℕ) (ha : 0 ≤ i) (hi : i < 864) : rowCheck atlas i = true := by
  exact (if h : i < 432 then (if h : i < 216 then (if h : i < 108 then (if h : i < 36 then checkRangeFast_sound clsB0 (by omega) (by omega) else (if h : i < 72 then checkRangeFast_sound clsB36 (by omega) (by omega) else checkRangeFast_sound clsB72 (by omega) (by omega))) else (if h : i < 144 then checkRangeFast_sound clsB108 (by omega) (by omega) else (if h : i < 180 then checkRangeFast_sound clsB144 (by omega) (by omega) else checkRangeFast_sound clsB180 (by omega) (by omega)))) else (if h : i < 324 then (if h : i < 252 then checkRangeFast_sound clsB216 (by omega) (by omega) else (if h : i < 288 then checkRangeFast_sound clsB252 (by omega) (by omega) else checkRangeFast_sound clsB288 (by omega) (by omega))) else (if h : i < 360 then checkRangeFast_sound clsB324 (by omega) (by omega) else (if h : i < 396 then checkRangeFast_sound clsB360 (by omega) (by omega) else checkRangeFast_sound clsB396 (by omega) (by omega))))) else (if h : i < 648 then (if h : i < 540 then (if h : i < 468 then checkRangeFast_sound clsB432 (by omega) (by omega) else (if h : i < 504 then checkRangeFast_sound clsB468 (by omega) (by omega) else checkRangeFast_sound clsB504 (by omega) (by omega))) else (if h : i < 576 then checkRangeFast_sound clsB540 (by omega) (by omega) else (if h : i < 612 then checkRangeFast_sound clsB576 (by omega) (by omega) else checkRangeFast_sound clsB612 (by omega) (by omega)))) else (if h : i < 756 then (if h : i < 684 then checkRangeFast_sound clsB648 (by omega) (by omega) else (if h : i < 720 then checkRangeFast_sound clsB684 (by omega) (by omega) else checkRangeFast_sound clsB720 (by omega) (by omega))) else (if h : i < 792 then checkRangeFast_sound clsB756 (by omega) (by omega) else (if h : i < 828 then checkRangeFast_sound clsB792 (by omega) (by omega) else checkRangeFast_sound clsB828 (by omega) (by omega))))))
