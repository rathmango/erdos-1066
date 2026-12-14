module

public import Erdos1066.Lower19_72_R33Pair
public import Erdos1066.Lower19_72_R33Masks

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
theorem mapLower {P Q : List DP10} (h : poolLeBool DP10.leBool P Q = true) (p : RunColParams) :
    poolLeBool DP10.leBool (P.map (advance p)) (Q.map (advance p)) = true := by
  apply List.all_eq_true.mpr
  intro d hd
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hd
  obtain ⟨z,hz,he⟩ := List.any_eq_true.mp (List.all_eq_true.mp h _ hw)
  exact List.any_eq_true.mpr ⟨_,List.mem_map_of_mem hz,cutStep _ he (advance_ok p z)⟩

theorem twoSteps {g : ℕ → ℕ} {P : Path} {i : ℕ}
    (hg : s3_OFFR ≤ g k ∧ g k < s3_NG) (hh : s3_OFFR ≤ g (k+1) ∧ g (k+1) < s3_NG)
    (he : (g k,g (k+1),P.param k) ∈ (s3_table i).edges)
    (hf : (g (k+1),g (k+2),P.param (k+1)) ∈ (s3_table i).edges)
    (hlo : poolLeBool DP10.leBool ((s3_table i).poolAt (g k)) (P.run k) = true)
    (hz : g (k+2) = 4371) (hi : i ∈ Edge.ids 354) :
    out i (P.run (k+2)) = true := by
  rw [hz] at hf
  rw [Path.run,Path.run]
  exact exitLower (mapLower (mapLower hlo _) _) (rightCert hi hg hh he hf)

variable (x : SubStripCtx C r off N)
theorem rightState (hsm : x.subConc 0 (N+1) < 600*ddeg) (hex : Bool)
    (hb : BadR x) :
    gr x hex 0 0 (N-1) = 4371 ∧
    (subEffRawState x hex (N-1)).prevPrev = .st2 ∧ (subEffRawState x hex (N-1)).prev = .st2 ∧
    (subEffRawState x hex (N-1)).merged = true := by
  obtain ⟨hn,ht,hp,hc,j,hj,hj',hz⟩ := hb
  have he : subEffRawState x hex (N-1) = x.subRawState (N-1) := by
    rw [show N-1 = N-3+2 by omega]; rfl
  have hjp := jump x hsm hp
  have ha := x.subRawState_age_from_zero hsm (by omega) (by omega : N-1 < N) hjp.2.1 hjp.2.2
  have ha1 : (x.subRawState (N-1)).age = 1 := by omega
  have hp' : x.subColState (N-2) = .st2 := by rw [show N-2 = N-3+1 by omega]; exact hp.2.2.1
  have hpp : (x.subRawState (N-1)).prevPrev = .st2 := by
    rw [show N-1 = N-2+1 by omega,x.subRawState_prevPrev]; exact hp'
  have hpr := (x.subRawState_prev _).trans hc
  have hx : (x.subRawState (N-1)).inOneX = 0 := by
    by_contra h
    have := x.subRawState_oneXValid (N-1) (Nat.pos_of_ne_zero fun e => h (Fin.ext e))
    rw [hpr] at this; contradiction
  have hnc : nc x 0 (N-1) = 0 := by
    have h := nc_le x 0 (N-1)
    have h' : nc x 0 (N-1) ≠ 1 := fun e => (nc_pipe x hsm hp).mp e j hj (by omega) hz
    omega
  have ⟨hm,hr,hat⟩ : (x.subRawState (N-1)).merged = true ∧
      (x.subRawState (N-1)).reqNext = false ∧ (x.subRawState (N-1)).atR = 0 := by
    rw [show N-1 = N-2+1 by omega] at hc ht ⊢
    obtain ⟨hb,_,h60⟩ := x.subRawBranch_spec hsm (by omega : N-2+1 < N)
    have he := (x.subRawState_prev _).trans hp'
    have h2 : (x.subRawState (N-2)).total = 1 := by rw [show N-2 = N-3+1 by omega]; exact hjp.2.1
    have ht' := totalAdd x hsm (by omega : N-2+1 < N)
    rw [ht,h2] at ht'
    have hz := frozenEntry_two_zero _ (N-2+2) (x.subRawState_oneXValid _) (Or.inl he)
    simp only [frozenBranches,hc,he,and_self,reduceCtorEq,↓reduceIte,hz,List.mem_append,
      List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with h|h|h
    · change (x.subRawBranch (N-2)).budget.exists = true ∧ (x.subRawBranch (N-2)).reqNext = false ∧
        (if x.subColState (N-2+1) = .st0 then (0 : Fin 3) else (x.subRawBranch (N-2)).atR) = 0
      rw [h,hc]; exact ⟨rfl,rfl,rfl⟩
    · rw [h] at ht'; exact absurd ht' (by decide : (1:ℕ) ≠ 1+1)
    · rw [h] at h60; contradiction
  rw [he]
  refine ⟨?_,hpp,hpr,hm⟩
  have hs : ctrl x true hex 0 (N-1) = lastY .st2 true 1 := by
    simp only [ctrl,state,↓reduceIte,he,project,hpp,hpr,hm,hr,ht,hx,ha1,hat]
    rfl
  rw [gr,hs,hnc,show min 4 (N-1) = 4 by omega]
  exact (by decide +kernel : yt 0 = 4371)
