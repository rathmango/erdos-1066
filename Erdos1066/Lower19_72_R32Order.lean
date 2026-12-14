module

public import Erdos1066.Lower19_72_R32Active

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

def lastY (pp : V10ColState) (m : Bool) (age : ℤ) : FrozenState :=
  ⟨pp,.st2,m,false,1,0,false,false,⟨0,by decide⟩,age,⟨0,by decide⟩⟩
def yt (n : ℕ) := s3R_gidOf 0 4 (lastY .st2 true 1) n
def yOrder (i : ℕ) :=
  poolLeBool DP10.leBool ((s3_table i).poolAt (yt 1)) ((s3_table i).poolAt (yt 0))
def lOrder (i : ℕ) (e : Bool) :=
  poolLeBool DP6.leBool (s3_open6 i 1 2 e) (s3_open6 i 1 0 e)
def twoOrder (i cls : ℕ) (pp : V10ColState) (m : Bool) :=
  poolLeBool DP10.leBool
    ((s3_table i).poolAt (s3R_gidOf cls 2 (lastY pp m 2) 0))
    ((s3_table i).poolAt (s3R_gidOf cls 1 (lastY pp m 1) 0))
theorem yt_valid : yt 1 < s3_NG ∧ yt 0 < s3_NG := by decide +kernel
theorem yt_failed : yOrder 0 = false := by decide +kernel
theorem lt_failed : lOrder 0 false = false := by decide +kernel
theorem lr_failed : lOrder 0 true = false := by decide +kernel
theorem two_failed : twoOrder 0 0 .st2 true = false := by decide +kernel
theorem two_valid :
    s3R_gidOf 0 2 (lastY .st2 true 2) 0 < s3_NG ∧
    s3R_gidOf 0 1 (lastY .st2 true 1) 0 < s3_NG := by decide +kernel

variable {n cls : ℕ}
theorem idx353 {rf rt : Bool} (h : cls ≠ 2) : s3CidIdx 353 ≠ idx cls rf rt := by
  rw [show s3CidIdx 353 = 1 by rfl]
  unfold idx
  simp only [beq_iff_eq,Bool.and_eq_true,h,↓reduceIte]
  split_ifs <;> decide

theorem idx354 {rf : Bool} : s3CidIdx 354 ≠ idx cls rf false := by
  rw [show s3CidIdx 354 = 2 by rfl]
  unfold idx
  simp only [Bool.false_eq_true,↓reduceIte]
  split_ifs <;> decide

theorem blockL (x : SubStripCtx C r off N) (hsm : x.subConc 0 (N+1) < 600*ddeg)
    (hz : ¬NoZero x) (rf rt : Bool) : s3CidIdx 353 ≠ idx (leftClass x) rf rt :=
  idx353 fun h => hz ((leftTauIff x hsm).mp (class2.mp h)).2.2.2.2

theorem blockR (x : SubStripCtx C r off N) (hsm : x.subConc 0 (N+1) < 600*ddeg)
    (ht : a + (x.subRawState (N-1)).total = 1) (hz : ¬NoZero x) (b : ℕ) :
    s3CidIdx 354 ≠ idx b (rightFlag x a) (rightTau x a) := by
  have h : rightTau x a = false := Bool.eq_false_iff.mpr fun e =>
    hz ((rightTauIff x hsm ht).mp e).2.2.2
  rw [h]
  exact idx354

theorem blockTwo (x : SubStripCtx C r off 2) (hn : n = 357 ∨ n = 361) (b : ℕ) :
    s3CidIdx n ≠ idx b (rightFlag x 1) (rightTau x 1) := by
  have hf : rightFlag x 1 = false := by simp [rightFlag]
  have ht : rightTau x 1 = false := by simp [rightTau]
  rw [hf,ht]
  rcases hn with rfl|rfl <;> unfold idx <;> split_ifs <;> first | decide | simp_all
