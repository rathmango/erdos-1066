module

public import Erdos1066.Lower19_72_R33Right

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
theorem adjAux {g h m : ℕ} {p : RunColParams} (adj : ℕ → List (ℕ × ℕ)) (rc : ℕ → RunColParams)
    (he : (g,h,p) ∈ (List.range m).flatMap fun c =>
       (adj c).map fun e => (c,e.1,rc e.2)) :
    ∃ j, (h,j) ∈ adj g ∧ p = rc j := by
  obtain ⟨g',_,hm⟩ := List.mem_flatMap.mp he
  obtain ⟨⟨h',j⟩,hj,eq⟩ := List.mem_map.mp hm
  change (g',h',rc j) = (g,h,p) at eq
  cases eq
  exact ⟨j,hj,rfl⟩

open CertRuleFastV2 CertRuleNat
theorem adjFix {N : Nat} {stMap : T16 State10} {vecs : T16 VecI}
    {pools : T16 (List Nat)} {nodePool : Nat → Nat} {rcpTable : T16 RunColParams}
    {adj : T16 (List (Nat × Nat))} {g h : ℕ} {p : RunColParams}
    (he : (g,h,p) ∈ (mkFixTableV2 N stMap vecs pools nodePool rcpTable adj).edges) :
    ∃ j, (h,j) ∈ adj.get g ∧ p = rcpTable.get j :=
  adjAux (m := N) adj.get rcpTable.get he
theorem adjOf {g h i : ℕ} {p : RunColParams} (he : (g,h,p) ∈ (s3_table i).edges) :
    ∃ j, (h,j) ∈ s3_gAdj.get g ∧ p = s3_rcps.get j :=
  adjFix (N := s3_NG) (stMap := s3_stMap) (vecs := s3_vecs) (pools := s3_pools)
    (nodePool := s3_nodePool i) (adj := s3_gAdj) (rcpTable := s3_rcps) he

theorem rightCert {g h i : ℕ} {p q : RunColParams} (hi : i ∈ Edge.ids 354)
    (hg : s3_OFFR ≤ g ∧ g < s3_NG) (hh : s3_OFFR ≤ h ∧ h < s3_NG)
    (he : (g,h,p) ∈ (s3_table i).edges) (hf : (h,4371,q) ∈ (s3_table i).edges) :
    out i ((((s3_table i).poolAt g).map (advance p)).map (advance q)) = true := by
  obtain ⟨a,ha,rfl⟩ := adjOf he
  obtain ⟨b,hb,rfl⟩ := adjOf hf
  have hm := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (rgCheckAll hh.1 hh.2) _ hb)).1
  change (4371 != (4371:ℕ) || nearR h) = true at hm
  have hn := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (rgCheckAll hg.1 hg.2) _ ha)).2
  simp only [bne_self_eq_false,Bool.false_or] at hm
  simp only [hm,↓reduceIte] at hn
  have hr := List.all_eq_true.mp hn _ hb
  simp only [bne_self_eq_false,Bool.false_or] at hr
  rw [s3_table,CertRuleFastV2.mkFixTableV2_poolAt hg.2]
  exact List.all_eq_true.mp hr _ hi
