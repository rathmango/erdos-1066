module

public import Erdos1066.Lower19_72_R35BEngine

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

noncomputable section
def rp0 : RunColParams := ⟨false,false,true,false,false,false,false,true,false,false,2,0⟩
def rp1 : RunColParams := ⟨false,false,false,false,false,false,true,true,true,false,0,0⟩
def rp2 : RunColParams := ⟨false,false,true,false,false,false,false,true,false,false,3,0⟩
def rp3 : RunColParams := ⟨false,false,true,false,true,false,false,true,false,false,2,0⟩
def rp4 : RunColParams := ⟨false,false,false,false,false,false,true,true,false,false,0,0⟩
def rp5 : RunColParams := ⟨false,false,false,false,false,false,true,true,false,false,0,1⟩
def rp6 : RunColParams := ⟨false,false,true,false,false,false,false,true,false,true,3,1⟩
def rp7 : RunColParams := ⟨false,false,false,false,false,false,true,true,true,false,0,1⟩
def rp8 : RunColParams := ⟨false,false,false,false,false,false,false,true,true,false,0,0⟩
def rp9 : RunColParams := ⟨false,false,false,false,false,false,false,true,false,false,0,0⟩
def rp10 : RunColParams := ⟨false,false,false,false,false,false,false,true,false,false,0,1⟩
def rp11 : RunColParams := ⟨false,false,false,false,false,false,false,true,true,false,0,1⟩
def rp12 : RunColParams := ⟨false,false,true,false,false,false,false,false,false,false,3,0⟩
def rp13 : RunColParams := ⟨false,false,true,false,false,false,false,false,false,true,3,1⟩
def rp14 : RunColParams := ⟨false,false,false,false,false,false,true,false,true,false,0,1⟩
def rp15 : RunColParams := ⟨false,false,false,false,false,false,false,false,true,false,0,0⟩
def rp16 : RunColParams := ⟨false,false,false,false,false,false,false,false,false,false,0,0⟩
def rp17 : RunColParams := ⟨false,false,false,false,false,false,false,false,false,false,0,1⟩
def rp18 : RunColParams := ⟨false,false,false,false,false,false,false,false,true,false,0,1⟩
def rp19 : RunColParams := ⟨true,false,true,false,false,false,false,true,false,false,3,0⟩
def rp20 : RunColParams := ⟨true,false,false,false,false,false,true,true,true,false,0,0⟩
def rp21 : RunColParams := ⟨true,false,false,false,false,false,true,true,false,false,0,0⟩
def rp22 : RunColParams := ⟨true,false,false,false,false,false,true,true,false,false,0,1⟩
def rp23 : RunColParams := ⟨true,false,true,false,false,false,false,true,false,true,3,1⟩
def rp24 : RunColParams := ⟨true,false,false,false,false,false,true,true,true,false,0,1⟩
def rp25 : RunColParams := ⟨true,false,true,false,false,true,false,true,false,false,3,0⟩
def rp26 : RunColParams := ⟨true,false,false,false,false,true,true,true,false,false,0,0⟩
def rp27 : RunColParams := ⟨true,false,false,false,false,true,true,true,false,false,0,1⟩
def rp28 : RunColParams := ⟨true,true,true,false,false,false,false,false,false,false,3,0⟩
def rp29 : RunColParams := ⟨true,true,false,false,false,false,true,false,true,false,0,0⟩
def rp30 : RunColParams := ⟨true,true,false,false,false,false,true,false,false,false,0,0⟩
def rp31 : RunColParams := ⟨true,true,false,false,false,false,true,false,false,false,0,1⟩
def rp32 : RunColParams := ⟨true,true,true,false,false,false,false,false,false,true,3,1⟩
def rp33 : RunColParams := ⟨false,false,false,false,false,true,false,false,true,false,0,0⟩
def rp34 : RunColParams := ⟨false,false,false,false,false,true,false,false,false,false,0,0⟩
def rp35 : RunColParams := ⟨false,false,false,false,false,true,false,false,false,false,0,1⟩
def rp36 : RunColParams := ⟨false,false,false,false,false,true,false,false,true,false,0,1⟩
def rp37 : RunColParams := ⟨false,false,true,false,false,true,false,false,false,false,3,0⟩
def rp38 : RunColParams := ⟨false,false,true,false,false,true,false,false,false,true,3,1⟩
def rp39 : RunColParams := ⟨false,false,false,false,false,true,true,false,true,false,0,1⟩
def rp40 : RunColParams := ⟨false,false,false,false,false,true,false,true,true,false,0,0⟩
def rp41 : RunColParams := ⟨false,false,false,false,false,true,false,true,false,false,0,0⟩
def rp42 : RunColParams := ⟨false,false,false,false,false,true,false,true,false,false,0,1⟩
def rp43 : RunColParams := ⟨false,false,false,false,false,true,false,true,true,false,0,1⟩
def rp44 : RunColParams := ⟨false,true,false,false,false,false,false,false,true,false,0,0⟩
def rp45 : RunColParams := ⟨false,true,false,false,false,false,false,false,false,false,0,0⟩
def rp46 : RunColParams := ⟨false,true,false,false,false,false,false,false,false,false,0,1⟩
def rp47 : RunColParams := ⟨false,true,false,false,false,false,false,false,true,false,0,1⟩
def rp48 : RunColParams := ⟨false,false,true,false,false,true,false,true,false,false,2,0⟩
def rp49 : RunColParams := ⟨false,false,false,false,false,true,true,true,true,false,0,0⟩
def rp50 : RunColParams := ⟨false,false,true,false,false,true,false,true,false,false,3,0⟩
def rp51 : RunColParams := ⟨false,false,true,false,true,true,false,true,false,false,2,0⟩
def rp52 : RunColParams := ⟨false,false,false,false,false,true,true,true,false,false,0,0⟩
def rp53 : RunColParams := ⟨false,false,false,false,false,true,true,true,false,false,0,1⟩
def rp54 : RunColParams := ⟨false,false,true,false,false,true,false,true,false,true,3,1⟩
def rp55 : RunColParams := ⟨false,true,true,false,false,false,false,false,false,false,2,0⟩
def rp56 : RunColParams := ⟨false,true,false,false,false,false,true,false,true,false,0,0⟩
def rp57 : RunColParams := ⟨false,true,true,false,false,false,false,false,false,false,3,0⟩
def rp58 : RunColParams := ⟨false,true,true,false,true,false,false,false,false,false,2,0⟩
def rp59 : RunColParams := ⟨false,true,false,false,false,false,true,false,false,false,0,0⟩
def rp60 : RunColParams := ⟨false,true,false,false,false,false,true,false,false,false,0,1⟩
def rp61 : RunColParams := ⟨false,true,true,false,false,false,false,false,false,true,3,1⟩
def rp62 : RunColParams := ⟨false,true,false,false,false,false,true,false,true,false,0,1⟩
def rp63 : RunColParams := ⟨true,false,false,false,false,true,true,true,true,false,0,0⟩
def rp64 : RunColParams := ⟨true,false,true,false,false,true,false,true,false,true,3,1⟩
def rp65 : RunColParams := ⟨true,true,false,false,false,false,true,false,true,false,0,1⟩
def rp66 : RunColParams := ⟨false,false,true,true,false,true,false,false,false,false,2,0⟩
def rp67 : RunColParams := ⟨false,false,false,false,false,true,true,true,true,false,0,1⟩
def st0v : State10 := ⟨false,false,false,false,false,false,false,false,false,false⟩
def st1v : State10 := ⟨false,false,false,false,false,false,false,false,false,true⟩
def st5v : State10 := ⟨false,false,false,false,false,false,false,true,false,true⟩
def st9v : State10 := ⟨false,false,false,false,false,false,true,false,false,true⟩
def st13v : State10 := ⟨false,false,false,false,false,false,true,true,false,true⟩
def st17v : State10 := ⟨false,false,false,false,false,true,false,false,false,true⟩
def st33v : State10 := ⟨false,false,false,false,true,false,false,false,false,true⟩
def st65v : State10 := ⟨false,false,false,true,false,false,false,false,false,true⟩
def st69v : State10 := ⟨false,false,false,true,false,false,false,true,false,true⟩
def st73v : State10 := ⟨false,false,false,true,false,false,true,false,false,true⟩
def st77v : State10 := ⟨false,false,false,true,false,false,true,true,false,true⟩
def st81v : State10 := ⟨false,false,false,true,false,true,false,false,false,true⟩
def st97v : State10 := ⟨false,false,false,true,true,false,false,false,false,true⟩
def st105v : State10 := ⟨false,false,false,true,true,false,true,false,false,true⟩
def st113v : State10 := ⟨false,false,false,true,true,true,false,false,false,true⟩
def st161v : State10 := ⟨false,false,true,false,true,false,false,false,false,true⟩
def st163v : State10 := ⟨false,false,true,false,true,false,false,false,true,true⟩
def st225v : State10 := ⟨false,false,true,true,true,false,false,false,false,true⟩
def st227v : State10 := ⟨false,false,true,true,true,false,false,false,true,true⟩
def st321v : State10 := ⟨false,true,false,true,false,false,false,false,false,true⟩
def st325v : State10 := ⟨false,true,false,true,false,false,false,true,false,true⟩
def st329v : State10 := ⟨false,true,false,true,false,false,true,false,false,true⟩
def st333v : State10 := ⟨false,true,false,true,false,false,true,true,false,true⟩
def st337v : State10 := ⟨false,true,false,true,false,true,false,false,false,true⟩
def st545v : State10 := ⟨true,false,false,false,true,false,false,false,false,true⟩
def st549v : State10 := ⟨true,false,false,false,true,false,false,true,false,true⟩
def st553v : State10 := ⟨true,false,false,false,true,false,true,false,false,true⟩
def st557v : State10 := ⟨true,false,false,false,true,false,true,true,false,true⟩
def st561v : State10 := ⟨true,false,false,false,true,true,false,false,false,true⟩
def st673v : State10 := ⟨true,false,true,false,true,false,false,false,false,true⟩
def st675v : State10 := ⟨true,false,true,false,true,false,false,false,true,true⟩
