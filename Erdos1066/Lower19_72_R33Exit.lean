module

public import Erdos1066.Lower19_72_R33Walk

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
attribute [local irreducible] s3L_gidOf s3R_gidOf s3_gFS s3_gMeta s3_table s3_open6
variable (X : ContextB C CertData.nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
local notation "cid" => v10DPCanon (rule.nodes[t]'X.ht)
local notation "iid" => s3_edgeIid.get eid
local notation "rr" => cycShift (numIntervals_pos C) r0 t
variable (x : SubStripCtx C r off N)
theorem rightBad (hs : cid ∈ S) (hc : cid = 354) (hsm : x.subConc 0 (N+1) < 600*ddeg)
    (hex : Bool) (P : List DP10) (hb : BadR x)
    (hstart : poolLeBool DP10.leBool
      ((s3_table iid).poolAt (initialR 0 0 (subEffCol x hex false 0))) P = true) :
    exitBound pid_out em_out N (subEffRawState x hex (N-1)) ((rightPath x hex P).run (N-1)) := by
  let p := rightPath x hex P
  let g := gr x hex 0 0
  have hN := hb.1
  have ht : 0 + (x.subRawState (N-1)).total ≤ 1 := by rw [hb.2.1]
  obtain ⟨hiid,_,_,_,_,_,_,_,_,_,hbr,_,_⟩ := s3_edge_sound X.heid X.hspec (isS hs)
  obtain ⟨hlo,h0,_⟩ := hbr 0 0 false false false _ (by decide) (by decide) (by decide)
      (subEffCol_ne_st3 x hsm hex false 0) (by simp)
  change initialR 0 0 (subEffCol x hex false 0) < s3_NG at h0
  rw [← firstR x hsm hex 0 0] at h0 hstart
  have step (j : ℕ) (hj : j < N-1) (hjg : g j < s3_NG) :
      s3_OFFR ≤ g (j+1) ∧ g (j+1) < s3_NG ∧ (g j,g (j+1),p.param j) ∈ (s3_table iid).edges := by
    have he : (if hex then subEffRawState x true else x.subRawState) j = subEffRawState x hex j := by
      cases hex <;> simp [subEffRawState_false]
    dsimp only [p,rightPath]
    rw [he]
    exact s3R_step_mem iid (bound x true hex hsm (by omega) ht) (by decide : 0 ≤ (2:ℕ))
      (min_le_left _ _) (nc_le x 0 j) hjg (x.sub_colState_ne_st3 hsm (j+1))
      (rmem x hex 0 hsm ht (by omega : j+1 < N))
  obtain ⟨hbound,hed⟩ := boundedPrefixes (N := N-1) (T := s3_table iid) (g := g) (p := p.param)
    h0 (fun j hj hjg => (step j hj hjg).2)
  have hlow := runLower (s3_closedOK hiid) (g := g) (P := p) (N := N-3) hstart
    (fun j hj => hed j (by omega))
  obtain ⟨hz,hpp,hpr,hm⟩ := rightState x hsm hex hb
  have hlo' : s3_OFFR ≤ g (N-3) := by
    rw [show N-3 = N-4+1 by omega]
    exact (step _ (by omega) (hbound _ (by omega))).1
  obtain ⟨hi,ho⟩ := Edge.restrict X.heid X.hspec (Or.inr hc)
  rw [hc] at hi
  have hh := twoSteps (g := g) (k := N-3) (P := p)
    ⟨hlo',hbound _ (by omega)⟩ ⟨(step _ (by omega) (hbound _ (by omega))).1,hbound _ (by omega)⟩
    (hed _ (by omega)) (hed _ (by omega)) hlow (by rw [show N-3+2 = N-1 by omega]; exact hz) hi
  rw [show N-3+2 = N-1 by omega,out] at hh
  unfold exitBound
  rw [hpp,hpr,hm,decide_eq_true (by omega : 2 ≤ N)]
  have ho' := ho hc
  simp only [Edge.output,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ho'
  rcases ho' with ⟨⟨hi',rfl⟩,rfl⟩|⟨⟨hi',rfl⟩,rfl⟩
  · rw [hi'] at hh; exact hh
  · rcases hi' with h|h <;> rw [h] at hh <;> exact hh

theorem right354 (hs : cid ∈ S) (hc : cid = 354) (hsm : x.subConc 0 (N+1) < 600*ddeg)
    (hex : Bool) (P : List DP10) (hn : 3 ≤ N) (hp : x.SubIsPipe2Step (N-3))
    (hl : x.subColState (N-1) = .st2)
    (hstart : poolLeBool DP10.leBool
      ((s3_table iid).poolAt (initialR 0 0 (subEffCol x hex false 0))) P = true) :
    exitBound pid_out em_out N (subEffRawState x hex (N-1)) ((rightPath x hex P).run (N-1)) := by
  have ht := pipeTotal x hsm hp
  by_cases h : NoZero x
  · have hh : 0 + (x.subRawState (N-1)).total = 1 := by omega
    have hτ := (rightTauIff x hsm hh).mpr ⟨hn,hl,hp,h⟩
    have hf : rightFlag x 0 = false := by
      simp only [rightTau,Bool.and_eq_true,Bool.not_eq_true'] at hτ
      tauto
    exact rightPaths X x hs (by omega) hsm hex 0 _ hh (by decide) (by decide) hstart
      (by omega) (by rw [hc,hf,hτ]; rfl)
  unfold NoZero at h
  push Not at h
  obtain ⟨j,hj,hj',hz⟩ := h
  have he : j < N-3 := by
    by_contra! hbad
    have h' : j = N-3 ∨ j = N-3+1 ∨ j = N-1 := by omega
    rcases h' with rfl|rfl|rfl
    · rw [hp.2.1] at hz; contradiction
    · rw [hp.2.2.1] at hz; contradiction
    · rw [hl] at hz; contradiction
  exact rightBad X x hs hc hsm hex P ⟨by omega,ht,hp,hl,j,hj,he,hz⟩ hstart
