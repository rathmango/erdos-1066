module

public import Erdos1066.Lower19_72_R33Edge
public import Erdos1066.Lower19_72_R33Decode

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
def fast (i g : ℕ) := CertRuleFastV2.decodePoolI s3_stMap s3_vecs (s3_pools.get (s3_nodePool i g))
def test (g i : ℕ) :=
  let s := s3_gFS.get g
  poolLeBool DP6.leBool (s3_open6 i 1 2 s.prev.hasR)
    (poolExtractRunToOpen6 true s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged (fast i g))
def testR (i o e : ℕ) :=
  poolLeBool DP13.leBool (poolGetStd13 o)
    (poolExtractRunToFrontier true true true true true false (e == 1) 0 (fast i (yt 0)))

def holes (g i : ℕ) :=
  [4143,4146,4147,4148,4160].contains g || (g == 4144 && decide (15 ≤ i))
def gate (g : ℕ) : Bool :=
  if s3_gPh.get g == 2 && s3_gKc.get g == 4 && s3_gMeta.get g == 6 &&
      !(s3_gFS.get g).reqNext then
    (Edge.ids 353).all fun i => test g i == !holes g i
  else true
private theorem part0 : checkRangeFast gate 0 130 = true := by decide +kernel
private theorem part130 : checkRangeFast gate 130 131 = true := by decide +kernel
private theorem part261 : checkRangeFast gate 261 130 = true := by decide +kernel
private theorem part391 : checkRangeFast gate 391 131 = true := by decide +kernel
private theorem part522 : checkRangeFast gate 522 130 = true := by decide +kernel
private theorem part652 : checkRangeFast gate 652 131 = true := by decide +kernel
private theorem part783 : checkRangeFast gate 783 130 = true := by decide +kernel
private theorem part913 : checkRangeFast gate 913 131 = true := by decide +kernel
private theorem part1044 : checkRangeFast gate 1044 130 = true := by decide +kernel
private theorem part1174 : checkRangeFast gate 1174 131 = true := by decide +kernel
private theorem part1305 : checkRangeFast gate 1305 130 = true := by decide +kernel
private theorem part1435 : checkRangeFast gate 1435 131 = true := by decide +kernel
private theorem part1566 : checkRangeFast gate 1566 130 = true := by decide +kernel
private theorem part1696 : checkRangeFast gate 1696 131 = true := by decide +kernel
private theorem part1827 : checkRangeFast gate 1827 131 = true := by decide +kernel
private theorem part1958 : checkRangeFast gate 1958 131 = true := by decide +kernel
private theorem part2089 : checkRangeFast gate 2089 130 = true := by decide +kernel
private theorem part2219 : checkRangeFast gate 2219 131 = true := by decide +kernel
private theorem part2350 : checkRangeFast gate 2350 130 = true := by decide +kernel
private theorem part2480 : checkRangeFast gate 2480 131 = true := by decide +kernel
private theorem part2611 : checkRangeFast gate 2611 130 = true := by decide +kernel
private theorem part2741 : checkRangeFast gate 2741 131 = true := by decide +kernel
private theorem part2872 : checkRangeFast gate 2872 130 = true := by decide +kernel
private theorem part3002 : checkRangeFast gate 3002 131 = true := by decide +kernel
private theorem part3133 : checkRangeFast gate 3133 130 = true := by decide +kernel
private theorem part3263 : checkRangeFast gate 3263 131 = true := by decide +kernel
private theorem part3394 : checkRangeFast gate 3394 130 = true := by decide +kernel
private theorem part3524 : checkRangeFast gate 3524 131 = true := by decide +kernel
private theorem part3655 : checkRangeFast gate 3655 130 = true := by decide +kernel
private theorem part3785 : checkRangeFast gate 3785 131 = true := by decide +kernel
private theorem part3916 : checkRangeFast gate 3916 131 = true := by decide +kernel
private theorem part4047 : checkRangeFast gate 4047 65 = true := by decide +kernel
private theorem part4112 : checkRangeFast gate 4112 16 = true := by decide +kernel
private theorem part4128 : checkRangeFast gate 4128 8 = true := by decide +kernel
private theorem part4136 : checkRangeFast gate 4136 4 = true := by decide +kernel
private theorem part4140 : checkRangeFast gate 4140 2 = true := by decide +kernel
private theorem part4142 : checkRangeFast gate 4142 1 = true := by decide +kernel
private theorem part4143 : checkRangeFast gate 4143 1 = true := by decide +kernel
private theorem part4144 : checkRangeFast gate 4144 1 = true := by decide +kernel
private theorem part4145 : checkRangeFast gate 4145 1 = true := by decide +kernel
private theorem part4146 : checkRangeFast gate 4146 1 = true := by decide +kernel
private theorem part4147 : checkRangeFast gate 4147 1 = true := by decide +kernel
private theorem part4148 : checkRangeFast gate 4148 1 = true := by decide +kernel
private theorem part4149 : checkRangeFast gate 4149 1 = true := by decide +kernel
private theorem part4150 : checkRangeFast gate 4150 1 = true := by decide +kernel
private theorem part4151 : checkRangeFast gate 4151 1 = true := by decide +kernel
private theorem part4152 : checkRangeFast gate 4152 1 = true := by decide +kernel
private theorem part4153 : checkRangeFast gate 4153 1 = true := by decide +kernel
private theorem part4154 : checkRangeFast gate 4154 1 = true := by decide +kernel
private theorem part4155 : checkRangeFast gate 4155 1 = true := by decide +kernel
private theorem part4156 : checkRangeFast gate 4156 1 = true := by decide +kernel
private theorem part4157 : checkRangeFast gate 4157 1 = true := by decide +kernel
private theorem part4158 : checkRangeFast gate 4158 1 = true := by decide +kernel
private theorem part4159 : checkRangeFast gate 4159 1 = true := by decide +kernel
private theorem part4160 : checkRangeFast gate 4160 1 = true := by decide +kernel
private theorem part4161 : checkRangeFast gate 4161 1 = true := by decide +kernel
private theorem part4162 : checkRangeFast gate 4162 1 = true := by decide +kernel
private theorem part4163 : checkRangeFast gate 4163 1 = true := by decide +kernel
private theorem part4164 : checkRangeFast gate 4164 1 = true := by decide +kernel
private theorem part4165 : checkRangeFast gate 4165 4 = true := by decide +kernel
private theorem part4169 : checkRangeFast gate 4169 9 = true := by decide +kernel

theorem gateAll {g : ℕ} (hg : g < s3_OFFR) : gate g = true :=
  (if h : g < 2089 then (if h : g < 1044 then (if h : g < 522 then (if h : g < 261 then (if h : g < 130 then checkRangeFast_sound part0 (by omega) (by omega) else checkRangeFast_sound part130 (by omega) (by omega)) else (if h : g < 391 then checkRangeFast_sound part261 (by omega) (by omega) else checkRangeFast_sound part391 (by omega) (by omega))) else (if h : g < 783 then (if h : g < 652 then checkRangeFast_sound part522 (by omega) (by omega) else checkRangeFast_sound part652 (by omega) (by omega)) else (if h : g < 913 then checkRangeFast_sound part783 (by omega) (by omega) else checkRangeFast_sound part913 (by omega) (by omega)))) else (if h : g < 1566 then (if h : g < 1305 then (if h : g < 1174 then checkRangeFast_sound part1044 (by omega) (by omega) else checkRangeFast_sound part1174 (by omega) (by omega)) else (if h : g < 1435 then checkRangeFast_sound part1305 (by omega) (by omega) else checkRangeFast_sound part1435 (by omega) (by omega))) else (if h : g < 1827 then (if h : g < 1696 then checkRangeFast_sound part1566 (by omega) (by omega) else checkRangeFast_sound part1696 (by omega) (by omega)) else (if h : g < 1958 then checkRangeFast_sound part1827 (by omega) (by omega) else checkRangeFast_sound part1958 (by omega) (by omega))))) else (if h : g < 3133 then (if h : g < 2611 then (if h : g < 2350 then (if h : g < 2219 then checkRangeFast_sound part2089 (by omega) (by omega) else checkRangeFast_sound part2219 (by omega) (by omega)) else (if h : g < 2480 then checkRangeFast_sound part2350 (by omega) (by omega) else checkRangeFast_sound part2480 (by omega) (by omega))) else (if h : g < 2872 then (if h : g < 2741 then checkRangeFast_sound part2611 (by omega) (by omega) else checkRangeFast_sound part2741 (by omega) (by omega)) else (if h : g < 3002 then checkRangeFast_sound part2872 (by omega) (by omega) else checkRangeFast_sound part3002 (by omega) (by omega)))) else (if h : g < 3655 then (if h : g < 3394 then (if h : g < 3263 then checkRangeFast_sound part3133 (by omega) (by omega) else checkRangeFast_sound part3263 (by omega) (by omega)) else (if h : g < 3524 then checkRangeFast_sound part3394 (by omega) (by omega) else checkRangeFast_sound part3524 (by omega) (by omega))) else (if h : g < 3916 then (if h : g < 3785 then checkRangeFast_sound part3655 (by omega) (by omega) else checkRangeFast_sound part3785 (by omega) (by omega)) else (if h : g < 4047 then checkRangeFast_sound part3916 (by omega) (by omega) else (if h : g < 4112 then checkRangeFast_sound part4047 (by omega) (by omega) else (if h : g < 4145 then (if h : g < 4128 then checkRangeFast_sound part4112 (by omega) (by omega) else (if h : g < 4136 then checkRangeFast_sound part4128 (by omega) (by omega) else (if h : g < 4140 then checkRangeFast_sound part4136 (by omega) (by omega) else (if h : g < 4142 then checkRangeFast_sound part4140 (by omega) (by omega) else (if h : g < 4143 then checkRangeFast_sound part4142 (by omega) (by omega) else (if h : g < 4144 then checkRangeFast_sound part4143 (by omega) (by omega) else checkRangeFast_sound part4144 (by omega) (by omega))))))) else (if h : g < 4161 then (if h : g < 4153 then (if h : g < 4149 then (if h : g < 4147 then (if h : g < 4146 then checkRangeFast_sound part4145 (by omega) (by omega) else checkRangeFast_sound part4146 (by omega) (by omega)) else (if h : g < 4148 then checkRangeFast_sound part4147 (by omega) (by omega) else checkRangeFast_sound part4148 (by omega) (by omega))) else (if h : g < 4151 then (if h : g < 4150 then checkRangeFast_sound part4149 (by omega) (by omega) else checkRangeFast_sound part4150 (by omega) (by omega)) else (if h : g < 4152 then checkRangeFast_sound part4151 (by omega) (by omega) else checkRangeFast_sound part4152 (by omega) (by omega)))) else (if h : g < 4157 then (if h : g < 4155 then (if h : g < 4154 then checkRangeFast_sound part4153 (by omega) (by omega) else checkRangeFast_sound part4154 (by omega) (by omega)) else (if h : g < 4156 then checkRangeFast_sound part4155 (by omega) (by omega) else checkRangeFast_sound part4156 (by omega) (by omega))) else (if h : g < 4159 then (if h : g < 4158 then checkRangeFast_sound part4157 (by omega) (by omega) else checkRangeFast_sound part4158 (by omega) (by omega)) else (if h : g < 4160 then checkRangeFast_sound part4159 (by omega) (by omega) else checkRangeFast_sound part4160 (by omega) (by omega))))) else (if h : g < 4169 then (if h : g < 4165 then (if h : g < 4163 then (if h : g < 4162 then checkRangeFast_sound part4161 (by omega) (by omega) else checkRangeFast_sound part4162 (by omega) (by omega)) else (if h : g < 4164 then checkRangeFast_sound part4163 (by omega) (by omega) else checkRangeFast_sound part4164 (by omega) (by omega))) else checkRangeFast_sound part4165 (by omega) (by omega)) else checkRangeFast_sound part4169 (by omega) (by omega))))))))))
theorem rowL {g i : ℕ} (hg : g < s3_OFFR) (hi : i ∈ Edge.ids 353)
    (hp : s3_gPh.get g = 2) (hk : s3_gKc.get g = 4) (hm : s3_gMeta.get g = 6)
    (hr : (s3_gFS.get g).reqNext = false) : checkL g i = !holes g i := by
  have h := gateAll hg
  simp only [gate,hp,hk,hm,hr,beq_self_eq_true,Bool.not_false,Bool.and_self,↓reduceIte] at h
  rw [checkL,s3_table,CertRuleFastV2.mkFixTableV2_poolAt (lt_trans hg (by decide : s3_OFFR < s3_NG))]
  exact beq_iff_eq.mp (List.all_eq_true.mp h _ hi)
theorem failL {i : ℕ} (hi : i ∈ Edge.ids 353) : checkL 4143 i = false := by
  exact rowL (g := 4143) (by decide) hi (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem failR {i o e : ℕ} (hh : Edge.output i e o = true) :
    poolLeBool DP13.leBool (poolGetStd13 o)
      (poolExtractRunToFrontier true true true true true false (e == 1) 0
        ((s3_table i).poolAt (yt 0))) = false := by
  rw [s3_table,CertRuleFastV2.mkFixTableV2_poolAt yt_valid.2]
  change testR i o e = false
  simp only [Edge.output,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hh
  rcases hh with ⟨⟨rfl,rfl⟩,rfl⟩|⟨⟨h,rfl⟩,rfl⟩
  · decide +kernel
  · rcases h with rfl|rfl <;> decide +kernel
