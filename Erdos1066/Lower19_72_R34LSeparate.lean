module

public import Erdos1066.Lower19_72_R34LReject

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
namespace Clean34
open R33

open Erdos1066.Lower19_72.OuterV6Classes
noncomputable section

theorem actualBang (hs : CleanStrip C r) {k} (h : IsTwoBangStep C r k) :
    (br C r k).set60 = true := by
  rw [br60]
  obtain ⟨hd,h1,h2,hm,he⟩ := h
  obtain ⟨hb,hr⟩ := v10RawBranch_spec hs (n := k) hd
  have hc := congrArg V10Route.budget hr
  simp only [v10RouteAt,hm,h1,h2,he,and_self,↓reduceIte,show ¬ (3 : ℕ) ≤ 2 by decide] at hc
  change (v10RawBranch C r k).budget = .three at hc
  have hp : (v10RawState C r k).prev = .st2 := (v10RawState_prev k).trans h1
  simp only [frozenBranches,hp,h2,reduceCtorEq,↓reduceIte,and_self] at hb
  generalize v10RawBranch C r k = b at *
  split_ifs at hb <;> simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hb <;>
    (repeat' first | subst b | cases_type Or) <;> first | rfl | contradiction

theorem exclusive (hs : CleanStrip C r) (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    {k} (h : IsTwoBangStep C r k) (hk : 2 ≤ k) (hl : 1 ≤ (v10RawState C r (k-2)).total)
    {sz : ℕ} {ctx : SubStripCtx C r (k+3) sz}
    (hz : 1 ≤ sz) (hτ : ∀ j : Fin (sz+1), ctx.τ j = intConc C r (k+3+j.val))
    (ht : (ctx.subRawState (sz-1)).total = 1) : False := by
  classical
  have hM := ctx.hM
  have hb := isTwoBangStep_intCredit hs (intTEff_le_five_pi_div_six hT) h
  have ha := subStrip_subConc_lt_of_disjoint_credit hs hT hb le_rfl hτ
  have he := (subStrip_subConc_ge_credit ha hz ht).1
  let f : Fin (sz+1) → Fin (intLen C r - 1) := fun j => ⟨k+3+j.val,by omega⟩
  have hinj : Function.Injective f := fun a b e =>
    Fin.ext (by have := congrArg Fin.val e; dsimp only [f] at this; omega)
  have hsub : IntCreditV9 C r (k+3) (sz+1) (ctx.subConc 0 (sz+1)) := by
    refine ⟨Finset.univ.image f, ?_, ?_, ?_⟩
    · rintro _ hj
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hj
      exact mem_win.mpr ⟨by dsimp [f]; omega,by dsimp [f]; omega⟩
    · rintro _ hj
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hj
      exact (deg4TriTri_iff_cleanAt _).mpr (cleanAt_of_cleanStrip hs (by dsimp [f]; omega))
    · rw [Finset.sum_image (fun _ _ _ _ eq => hinj eq)]
      unfold SubStripCtx.subConc
      apply le_of_eq; apply Finset.sum_congr rfl; intro j _
      simp only [Nat.zero_add,Nat.zero_le,true_and,j.isLt,ite_true,hτ,f]; rfl
  have hp := IntCreditV9.mono_val (v10_raw_prefix_credit hs (n := k-2) (by omega))
    (c' := 300*ddeg) (by
      have h1 : (1:ℝ) ≤ (v10RawState C r (k-2)).total := by exact_mod_cast hl
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (show (0:ℝ) ≤ 300*ddeg by positivity))
  have hu := IntCreditV9.union_disjoint hp (IntCreditV9.union_disjoint hb hsub le_rfl)
    (by split_ifs <;> omega)
  have hcl := concCredit_le_cleanConc hu.choose_spec.2
  rw [cleanStrip_cleanConc_eq (cleanStrip_family hs (by omega))] at hcl
  push_cast at hT
  linarith

def Separated (C : OuterBoundary M.X) (r : Fin (numIntervals C)) :=
  ∃ j < intLen C r-3, (br C r j).set60 = true ∧ 0 < (br C r j).addTele ∧
    2 ≤ j ∧ 1 ≤ (v10RawState C r (j-2)).total ∧
    ∀ i < intLen C r-3, i ≠ j → (br C r i).set60 = false

theorem priorTotal {B} (u : Setup C r B) {i} (hi : i < intLen C r-3) :
    (st C r i).total = (v10RawState C r i).total := by
  have hh := (v10_effective_raw_budget u.hs (n := i) (by omega)).trans u.hh
  rw [st,ite_eq_left hi,v10EffectiveState,frozenNormalize_total _ _ hh,v10_effective_raw_total]

theorem priorBusy {i} (hi : i < intLen C r-3) :
    (st C r i).leftBusy = (v10RawState C r i).leftBusy := by
  rw [st,ite_eq_left hi,v10EffectiveState,frozenNormalize_busy]
  cases i with
  | zero => rfl
  | succ i => cases i <;> rfl

theorem prevNo (u : Setup C r false) {i} (hi : i < intLen C r - 3) : (st C r i).prev ≠ .st3 := by
  rw [st,ite_eq_left hi]
  cases i with
  | zero =>
    rw [(v10_effective_trace u.hs (L := 0) (by omega) u.hh).initial]
    exact r30_effectiveFirst_ne_st3 (u.ha rfl 0 (by omega))
  | succ i => rw [(priorFields (C := C) (r := r) i).2.1]; exact u.ha rfl _ (by omega)
