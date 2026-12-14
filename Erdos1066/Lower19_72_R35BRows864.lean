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

private theorem clsB864 : checkRangeFast (rowCheck atlas) 864 36 = true := by decide +kernel
private theorem clsB900 : checkRangeFast (rowCheck atlas) 900 36 = true := by decide +kernel
private theorem clsB936 : checkRangeFast (rowCheck atlas) 936 36 = true := by decide +kernel
private theorem clsB972 : checkRangeFast (rowCheck atlas) 972 36 = true := by decide +kernel
private theorem clsB1008 : checkRangeFast (rowCheck atlas) 1008 36 = true := by decide +kernel
private theorem clsB1044 : checkRangeFast (rowCheck atlas) 1044 36 = true := by decide +kernel
private theorem clsB1080 : checkRangeFast (rowCheck atlas) 1080 36 = true := by decide +kernel
private theorem clsB1116 : checkRangeFast (rowCheck atlas) 1116 36 = true := by decide +kernel
private theorem clsB1152 : checkRangeFast (rowCheck atlas) 1152 36 = true := by decide +kernel
private theorem clsB1188 : checkRangeFast (rowCheck atlas) 1188 36 = true := by decide +kernel
private theorem clsB1224 : checkRangeFast (rowCheck atlas) 1224 36 = true := by decide +kernel
private theorem clsB1260 : checkRangeFast (rowCheck atlas) 1260 36 = true := by decide +kernel
private theorem clsB1296 : checkRangeFast (rowCheck atlas) 1296 36 = true := by decide +kernel
private theorem clsB1332 : checkRangeFast (rowCheck atlas) 1332 36 = true := by decide +kernel
private theorem clsB1368 : checkRangeFast (rowCheck atlas) 1368 36 = true := by decide +kernel
private theorem clsB1404 : checkRangeFast (rowCheck atlas) 1404 36 = true := by decide +kernel
private theorem clsB1440 : checkRangeFast (rowCheck atlas) 1440 36 = true := by decide +kernel
private theorem clsB1476 : checkRangeFast (rowCheck atlas) 1476 36 = true := by decide +kernel
private theorem clsB1512 : checkRangeFast (rowCheck atlas) 1512 36 = true := by decide +kernel
private theorem clsB1548 : checkRangeFast (rowCheck atlas) 1548 36 = true := by decide +kernel
private theorem clsB1584 : checkRangeFast (rowCheck atlas) 1584 36 = true := by decide +kernel
private theorem clsB1620 : checkRangeFast (rowCheck atlas) 1620 36 = true := by decide +kernel
private theorem clsB1656 : checkRangeFast (rowCheck atlas) 1656 36 = true := by decide +kernel
private theorem clsB1692 : checkRangeFast (rowCheck atlas) 1692 36 = true := by decide +kernel
theorem rows864 (i : ℕ) (ha : 864 ≤ i) (hi : i < 1728) : rowCheck atlas i = true := by
  exact (if h : i < 1296 then (if h : i < 1080 then (if h : i < 972 then (if h : i < 900 then checkRangeFast_sound clsB864 (by omega) (by omega) else (if h : i < 936 then checkRangeFast_sound clsB900 (by omega) (by omega) else checkRangeFast_sound clsB936 (by omega) (by omega))) else (if h : i < 1008 then checkRangeFast_sound clsB972 (by omega) (by omega) else (if h : i < 1044 then checkRangeFast_sound clsB1008 (by omega) (by omega) else checkRangeFast_sound clsB1044 (by omega) (by omega)))) else (if h : i < 1188 then (if h : i < 1116 then checkRangeFast_sound clsB1080 (by omega) (by omega) else (if h : i < 1152 then checkRangeFast_sound clsB1116 (by omega) (by omega) else checkRangeFast_sound clsB1152 (by omega) (by omega))) else (if h : i < 1224 then checkRangeFast_sound clsB1188 (by omega) (by omega) else (if h : i < 1260 then checkRangeFast_sound clsB1224 (by omega) (by omega) else checkRangeFast_sound clsB1260 (by omega) (by omega))))) else (if h : i < 1512 then (if h : i < 1404 then (if h : i < 1332 then checkRangeFast_sound clsB1296 (by omega) (by omega) else (if h : i < 1368 then checkRangeFast_sound clsB1332 (by omega) (by omega) else checkRangeFast_sound clsB1368 (by omega) (by omega))) else (if h : i < 1440 then checkRangeFast_sound clsB1404 (by omega) (by omega) else (if h : i < 1476 then checkRangeFast_sound clsB1440 (by omega) (by omega) else checkRangeFast_sound clsB1476 (by omega) (by omega)))) else (if h : i < 1620 then (if h : i < 1548 then checkRangeFast_sound clsB1512 (by omega) (by omega) else (if h : i < 1584 then checkRangeFast_sound clsB1548 (by omega) (by omega) else checkRangeFast_sound clsB1584 (by omega) (by omega))) else (if h : i < 1656 then checkRangeFast_sound clsB1620 (by omega) (by omega) else (if h : i < 1692 then checkRangeFast_sound clsB1656 (by omega) (by omega) else checkRangeFast_sound clsB1692 (by omega) (by omega))))))
