module

public import Erdos1066.Lower19_72_R35BEngine
public import Erdos1066.Lower19_72_R35AGeom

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
open Erdos1066.Lower19_72.OuterV6Classes
open Erdos1066.Lower19_72.GeomPentagon
noncomputable section
local notation "N" => intLen C r - 3
local notation "m" => bAnc C r
variable {n : ℕ}
def Hit (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (j : ℕ) :=
  free (st C r j) (nextCol C r j) (br C r j) = true

theorem anc (h : Anchored C r n) :
    bM1 C r ≤ m ∧ m < intLen C r - 2 ∧ v10ColState C r (m+1) = .st3 ∧
    bDisj C r = if 2 ≤ m then (v10RawState C r (m-2)).total else 0 := by
  classical
  obtain ⟨hm,h3,_⟩ := earliest h
  unfold bAnc bDisj
  by_cases hb : bReanc C r = true
  · rw [ite_eq_left hb,ite_eq_left hb]
    simp only [bReanc,decide_eq_true_eq] at hb
    refine ⟨by omega,hb.1,hb.2.1,?_⟩
    simp only [bPrev,show (2 ≤ bM1 C r+1) ↔ 1 ≤ bM1 C r by omega,
      show bM1 C r+1-2 = bM1 C r-1 by omega]
  · rw [ite_eq_right hb,ite_eq_right hb]
    exact ⟨le_rfl,hm,h3,rfl⟩

theorem anchorCredit (h : Anchored C r n) :
    IntCreditV9 C r m 2 (600*ddeg) := by
  obtain ⟨_,hm,h3,_⟩ := anc h
  exact IntCreditV9.col3 (col3At_of_st3 h.1.1 (by omega) h3) (by omega)

theorem hitIff (u : Setup C r true) {j} (hj : 1 ≤ j) (he : j < N) :
    Hit C r j ↔ v10ColState C r (j+1) = .st2 ∧ v10ColState C r (j+2) = .st2 ∧
      ¬ MergedAt C r (j+1) := by
  have hc : nextCol C r j = .st2 ↔ v10ColState C r (j+2) = .st2 := by
    rw [nextCol]; split
    · rfl
    · cases v10ColState C r (j+2) <;> decide
  simp only [Hit,free,Bool.and_eq_true,beq_iff_eq,A35.previous he hj,hc,and_assoc]
  apply and_congr_right; intro hp
  apply and_congr_right; intro hq
  have hb := congrArg V10Route.budget (v10RawBranch_spec u.hs (n := j) (by omega)).2
  change (v10RawBranch C r j).budget = _ at hb
  have hbr : br C r j = v10RawBranch C r j := by
    have hy := (v10RawBranch_spec u.hs (n := j) (by omega)).1
    have hx := (v10RawState_prev (C := C) (r := r) j).trans hp
    have H : ∀ (b : FrozenBranch) (s : FrozenState), b ∈ frozenBranches s (j+2) .st2 →
        s.prev = .st2 → b.uR = false := by
      intro b s h hp
      simp only [frozenBranches,hp,and_self,reduceCtorEq,↓reduceIte] at h
      split_ifs at h <;> simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h <;>
        (repeat' first | subst b | cases_type Or) <;> rfl
    rw [hq] at hy
    have hu := H _ _ hy hx
    simp [br,frozenFinishBranch,hu]
  rw [hbr,hb,← v10RouteAt_exists_iff]
  cases (v10RouteAt C r (j+1)).budget <;> decide

theorem hitPair (u : Setup C r true) {j} (hj : 1 ≤ j) (he : j < N) (hp : Hit C r j) :
    FreePairAt C r j := by
  obtain ⟨a,b,c⟩ := (hitIff u hj he).mp hp
  simpa only [Nat.add_sub_cancel] using freePairAt_of_st2_not_merged u.hs (by omega : 1 ≤ j+1)
    (by omega) a b c

theorem postFree (u : Setup C r true) (ht : intTEff C r < ((1200 : ℤ) : ℝ)*ddeg)
    (h : Anchored C r n) {k} (hk : k < N) (hm : m+2 ≤ k) (hp : Hit C r k) :
    bDisj C r = 0 := by
  by_contra hh
  rw [(anc h).2.2.2] at hh
  split at hh
  case isFalse => contradiction
  have hpre := IntCreditV9.mono_val (v10_raw_prefix_credit u.hs (n := m-2) (by omega))
    (c' := 300*ddeg) (by
      have h1 : (1:ℝ) ≤ (v10RawState C r (m-2)).total := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hh
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (show (0:ℝ) ≤ 300*ddeg by positivity))
  have hf := IntCreditV9.freePair (hitPair u (by omega) hk hp) (by omega)
  have hu := hpre.append ((anchorCredit h).append hf hm) (by split_ifs <;> omega)
  have hcl := concCredit_le_cleanConc hu.choose_spec.2
  rw [cleanStrip_cleanConc_eq (cleanStrip_family u.hs (by omega))] at hcl
  push_cast at ht
  linarith [ddeg_pos,arccos_five_sixths_gt_335_ddeg]
