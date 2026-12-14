module

public import Erdos1066.Lower19_72_R32Terminal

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

namespace Local

def m : FrozenState := ⟨.st2,.st2,true,false,0,0,false,false,0,0,0⟩
def tL : FrozenState := ⟨.st2,.st2,false,false,1,0,false,true,0,0,0⟩
def zL : FrozenState := ⟨.st2,.st0,false,false,1,0,false,true,0,1,0⟩
def zR : FrozenState := ⟨.st2,.st0,false,false,0,0,false,false,0,0,0⟩
def pR : FrozenState := ⟨.st0,.st2,false,false,0,0,false,false,0,0,0⟩
def tR : FrozenState := ⟨.st2,.st2,false,false,1,0,false,false,0,0,0⟩
def gL := s3L_gidOf 3 zL 3 0

theorem leftRun :
    s3L_gidOf 1 m 2 1 ∈ (s3L_step 0 (lstate .st2) 1 1 .st2).map Prod.fst ∧
    s3L_gidOf 2 tL 3 1 ∈ (s3L_step 1 m 2 1 .st2).map Prod.fst ∧
    gL ∈ (s3L_step 2 tL 3 1 .st0).map Prod.fst ∧
    initialL .st2 < s3_OFFR ∧ s3L_gidOf 1 m 2 1 < s3_OFFR ∧
    s3L_gidOf 2 tL 3 1 < s3_OFFR ∧ gL < s3_OFFR := by decide +kernel

theorem rightRun :
    s3R_gidOf 0 1 zR 0 ∈ (s3R_step 0 0 (rstate 0 .st2) 1 .st0).map Prod.fst ∧
    s3R_gidOf 0 2 pR 0 ∈ (s3R_step 0 1 zR 0 .st2).map Prod.fst ∧
    s3R_gidOf 0 3 tR 0 ∈ (s3R_step 0 2 pR 0 .st2).map Prod.fst ∧
    yt 0 ∈ (s3R_step 0 3 tR 0 .st2).map Prod.fst ∧
    initialR 0 0 .st2 < s3_NG ∧ s3R_gidOf 0 1 zR 0 < s3_NG ∧
    s3R_gidOf 0 2 pR 0 < s3_NG ∧ s3R_gidOf 0 3 tR 0 < s3_NG ∧ yt 0 < s3_NG := by decide +kernel

theorem twoRun :
    s3R_gidOf 0 1 (lastY .st2 true 1) 0 ∈ (s3R_step 0 0 (rstate 1 .st2) 0 .st2).map Prod.fst ∧
    initialR 1 0 .st2 < s3_NG ∧ s3R_gidOf 0 1 (lastY .st2 true 1) 0 < s3_NG := by decide +kernel

def directL (i : ℕ) := poolLeBool DP6.leBool (s3_open6 i 1 2 false)
    (poolExtractRunToOpen6 true true false false false ((s3_table i).poolAt gL))
theorem direct : directL 0 = true := by decide +kernel


theorem directAll {i : ℕ} (hi : i < s3_Ninp) : directL i = true := by
  change i < 18 at hi
  interval_cases i <;> decide +kernel
