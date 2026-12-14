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

private theorem clsB4320 : checkRangeFast (rowCheck atlas) 4320 36 = true := by decide +kernel
private theorem clsB4356 : checkRangeFast (rowCheck atlas) 4356 36 = true := by decide +kernel
private theorem clsB4392 : checkRangeFast (rowCheck atlas) 4392 36 = true := by decide +kernel
private theorem clsB4428 : checkRangeFast (rowCheck atlas) 4428 36 = true := by decide +kernel
private theorem clsB4464 : checkRangeFast (rowCheck atlas) 4464 36 = true := by decide +kernel
private theorem clsB4500 : checkRangeFast (rowCheck atlas) 4500 36 = true := by decide +kernel
private theorem clsB4536 : checkRangeFast (rowCheck atlas) 4536 36 = true := by decide +kernel
private theorem clsB4572 : checkRangeFast (rowCheck atlas) 4572 36 = true := by decide +kernel
private theorem clsB4608 : checkRangeFast (rowCheck atlas) 4608 36 = true := by decide +kernel
private theorem clsB4644 : checkRangeFast (rowCheck atlas) 4644 36 = true := by decide +kernel
private theorem clsB4680 : checkRangeFast (rowCheck atlas) 4680 36 = true := by decide +kernel
private theorem clsB4716 : checkRangeFast (rowCheck atlas) 4716 36 = true := by decide +kernel
private theorem clsB4752 : checkRangeFast (rowCheck atlas) 4752 36 = true := by decide +kernel
private theorem clsB4788 : checkRangeFast (rowCheck atlas) 4788 36 = true := by decide +kernel
private theorem clsB4824 : checkRangeFast (rowCheck atlas) 4824 36 = true := by decide +kernel
private theorem clsB4860 : checkRangeFast (rowCheck atlas) 4860 36 = true := by decide +kernel
private theorem clsB4896 : checkRangeFast (rowCheck atlas) 4896 36 = true := by decide +kernel
private theorem clsB4932 : checkRangeFast (rowCheck atlas) 4932 36 = true := by decide +kernel
private theorem clsB4968 : checkRangeFast (rowCheck atlas) 4968 36 = true := by decide +kernel
private theorem clsB5004 : checkRangeFast (rowCheck atlas) 5004 36 = true := by decide +kernel
private theorem clsB5040 : checkRangeFast (rowCheck atlas) 5040 36 = true := by decide +kernel
private theorem clsB5076 : checkRangeFast (rowCheck atlas) 5076 36 = true := by decide +kernel
private theorem clsB5112 : checkRangeFast (rowCheck atlas) 5112 36 = true := by decide +kernel
private theorem clsB5148 : checkRangeFast (rowCheck atlas) 5148 36 = true := by decide +kernel
theorem rows4320 (i : ℕ) (ha : 4320 ≤ i) (hi : i < 5184) : rowCheck atlas i = true := by
  exact (if h : i < 4752 then (if h : i < 4536 then (if h : i < 4428 then (if h : i < 4356 then checkRangeFast_sound clsB4320 (by omega) (by omega) else (if h : i < 4392 then checkRangeFast_sound clsB4356 (by omega) (by omega) else checkRangeFast_sound clsB4392 (by omega) (by omega))) else (if h : i < 4464 then checkRangeFast_sound clsB4428 (by omega) (by omega) else (if h : i < 4500 then checkRangeFast_sound clsB4464 (by omega) (by omega) else checkRangeFast_sound clsB4500 (by omega) (by omega)))) else (if h : i < 4644 then (if h : i < 4572 then checkRangeFast_sound clsB4536 (by omega) (by omega) else (if h : i < 4608 then checkRangeFast_sound clsB4572 (by omega) (by omega) else checkRangeFast_sound clsB4608 (by omega) (by omega))) else (if h : i < 4680 then checkRangeFast_sound clsB4644 (by omega) (by omega) else (if h : i < 4716 then checkRangeFast_sound clsB4680 (by omega) (by omega) else checkRangeFast_sound clsB4716 (by omega) (by omega))))) else (if h : i < 4968 then (if h : i < 4860 then (if h : i < 4788 then checkRangeFast_sound clsB4752 (by omega) (by omega) else (if h : i < 4824 then checkRangeFast_sound clsB4788 (by omega) (by omega) else checkRangeFast_sound clsB4824 (by omega) (by omega))) else (if h : i < 4896 then checkRangeFast_sound clsB4860 (by omega) (by omega) else (if h : i < 4932 then checkRangeFast_sound clsB4896 (by omega) (by omega) else checkRangeFast_sound clsB4932 (by omega) (by omega)))) else (if h : i < 5076 then (if h : i < 5004 then checkRangeFast_sound clsB4968 (by omega) (by omega) else (if h : i < 5040 then checkRangeFast_sound clsB5004 (by omega) (by omega) else checkRangeFast_sound clsB5040 (by omega) (by omega))) else (if h : i < 5112 then checkRangeFast_sound clsB5076 (by omega) (by omega) else (if h : i < 5148 then checkRangeFast_sound clsB5112 (by omega) (by omega) else checkRangeFast_sound clsB5148 (by omega) (by omega))))))
