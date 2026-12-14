module

public import Erdos1066.Lower19_72_R34CEdge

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
noncomputable section
variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
  {I em : Fin (numIntervals C) → ℕ}
  {r0 r : Fin (numIntervals C)} {rule : RuleSpec}
  {t eid pid_in pid_out em_in em_out : ℕ} {is_first : Bool}
namespace Corner
variable {off N k a : ℕ}

namespace Repair
namespace End34
def remain (i g : ℕ) :=
  let s := (s3_gFS.get g).prev.hasR
  (prepare i g).filter fun q => !(poolLeBool DP6.leBool (s3_open6 i 1 2 s) [q])

def quick (i g : ℕ) :=
  let s := (s3_gFS.get g).prev.hasR
  let P := remain i g
  ntmid i s P && five s P (init i)
theorem t4g4160 : quick 4 4160 = true := by decide +kernel
theorem t4g4143 : quick 4 4143 = true := by decide +kernel
theorem t4g4144 : quick 4 4144 = true := by decide +kernel
theorem t4g4146 : quick 4 4146 = true := by decide +kernel
theorem t4g4147 : quick 4 4147 = true := by decide +kernel
theorem t4g4148 : quick 4 4148 = true := by decide +kernel
theorem t7g4143 : quick 7 4143 = true := by decide +kernel
theorem t7g4144 : quick 7 4144 = true := by decide +kernel
theorem t7g4146 : quick 7 4146 = true := by decide +kernel
theorem t7g4147 : quick 7 4147 = true := by decide +kernel
theorem t7g4148 : quick 7 4148 = true := by decide +kernel
theorem t7g4160 : quick 7 4160 = true := by decide +kernel
theorem t8g4143 : quick 8 4143 = true := by decide +kernel
theorem t8g4144 : quick 8 4144 = true := by decide +kernel
theorem t8g4146 : quick 8 4146 = true := by decide +kernel
theorem t8g4147 : quick 8 4147 = true := by decide +kernel
theorem t8g4148 : quick 8 4148 = true := by decide +kernel
theorem t8g4160 : quick 8 4160 = true := by decide +kernel
theorem t9g4143 : quick 9 4143 = true := by decide +kernel
theorem t9g4144 : quick 9 4144 = true := by decide +kernel
theorem t9g4146 : quick 9 4146 = true := by decide +kernel
theorem t9g4147 : quick 9 4147 = true := by decide +kernel
theorem t9g4148 : quick 9 4148 = true := by decide +kernel
theorem t9g4160 : quick 9 4160 = true := by decide +kernel
theorem t13g4143 : quick 13 4143 = true := by decide +kernel
theorem t13g4144 : quick 13 4144 = true := by decide +kernel
theorem t13g4146 : quick 13 4146 = true := by decide +kernel
theorem t13g4147 : quick 13 4147 = true := by decide +kernel
theorem t13g4148 : quick 13 4148 = true := by decide +kernel
theorem t13g4160 : quick 13 4160 = true := by decide +kernel
theorem t14g4143 : quick 14 4143 = true := by decide +kernel
theorem t14g4144 : quick 14 4144 = true := by decide +kernel
theorem t14g4146 : quick 14 4146 = true := by decide +kernel
theorem t14g4147 : quick 14 4147 = true := by decide +kernel
theorem t14g4148 : quick 14 4148 = true := by decide +kernel
theorem t14g4160 : quick 14 4160 = true := by decide +kernel
theorem t15g4143 : quick 15 4143 = true := by decide +kernel
theorem t15g4144 : quick 15 4144 = true := by decide +kernel
theorem t15g4146 : quick 15 4146 = true := by decide +kernel
theorem t15g4147 : quick 15 4147 = true := by decide +kernel
theorem t15g4148 : quick 15 4148 = true := by decide +kernel
theorem t15g4160 : quick 15 4160 = true := by decide +kernel
theorem t16g4143 : quick 16 4143 = true := by decide +kernel
theorem t16g4144 : quick 16 4144 = true := by decide +kernel
theorem t16g4146 : quick 16 4146 = true := by decide +kernel
theorem t16g4147 : quick 16 4147 = true := by decide +kernel
theorem t16g4148 : quick 16 4148 = true := by decide +kernel
theorem t16g4160 : quick 16 4160 = true := by decide +kernel
theorem t17g4143 : quick 17 4143 = true := by decide +kernel
theorem t17g4144 : quick 17 4144 = true := by decide +kernel
theorem t17g4146 : quick 17 4146 = true := by decide +kernel
theorem t17g4147 : quick 17 4147 = true := by decide +kernel
theorem t17g4148 : quick 17 4148 = true := by decide +kernel
theorem t17g4160 : quick 17 4160 = true := by decide +kernel
