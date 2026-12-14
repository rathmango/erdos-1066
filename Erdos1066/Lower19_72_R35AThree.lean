module

public import Erdos1066.Lower19_72_R35ATicket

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
namespace A35
open Clean34 R33
open Erdos1066.Lower19_72.CertRuleNat
noncomputable section
theorem payPipe (u : Setup C r false) {k} (hk : k < intLen C r-3) (hp : IsPipe2Step C r k)
    (ht : (v10RawState C r k).total = 2) (hy : (v10RawState C r (k+1)).total = 3) :
    (v10RawState C r (k+1)).rClosed + (v10RawState C r (k+1)).rTele = 3 ∧
    (v10RawState C r (k+1)).atR = 0 := by
  obtain ⟨h1,h2,hb,_⟩ := hp
  have hs := (v10RawBranch_spec u.hs (n := k) (by omega)).1
  have he := (v10RawState_prev (C := C) (r := r) k).trans h1
  have hz := frozenEntry_two_zero _ (k+2) (v10RawState_oneXValid k) (Or.inl he)
  simp only [frozenBranches,h2,he,and_self,reduceCtorEq,↓reduceIte,hz,List.mem_append,
    List.mem_cons,List.not_mem_nil,or_false] at hs
  have H : (v10RawBranch C r k).set60 = false ∧ (v10RawBranch C r k).atR = 0 := by
    rcases hs with h|h|h <;> rw [h] at hb ⊢ <;> first | contradiction | exact ⟨rfl,rfl⟩
  have hs' : v10RawState C r (k+1) = frozenAdvance (v10RawState C r k) (k+2)
      (v10ColState C r (k+2)) (v10RawBranch C r k) := rfl
  simp only [hs',h2,FrozenState.total,runDefect,frozenAdvance,H.1,H.2,Bool.or_false,
    reduceCtorEq,↓reduceIte] at ht hy ⊢
  refine ⟨?_,True.intro⟩
  split_ifs at ht hy <;> omega

theorem rightAge (u : Setup C r false) {k} (hk : k+2 = intLen C r-3)
    (hp : IsPipe2Step C r k) (ht : (v10RawState C r k).total = 2)
    (hy : (v10RawState C r (k+1)).total = 3) (h3 : (v10RawState C r (k+2)).total = 3)
    (hl : v10ColState C r (k+3) = .st2) :
    (v10RawState C r (k+2)).age = 1 := by
  have ha := (hp.age_zero u.hs (by omega)).1
  obtain ⟨hs,hat⟩ := payPipe u (by omega) hp ht hy
  have hbb := (v10RawBranch_spec u.hs (n := k+1) (by omega)).1
  have he := (v10RawState_prev (C := C) (r := r) (k+1)).trans hp.2.1
  have hle := frozenAdvance_add_le (v10RawState C r (k+1)) (k+1+2) (v10RawBranch C r (k+1))
    (show v10ColState C r (k+3) ≠ .st0 by rw [hl]; decide)
  have ha0 : (v10RawBranch C r (k+1)).addTele = 0 := by
    change _ ≤ (v10RawState C r (k+2)).total at hle; omega
  have hz := frozenEntry_two_zero _ (k+1+2) (v10RawState_oneXValid (k+1)) (Or.inl he)
  have h6 : (v10RawBranch C r (k+1)).set60 = false := by
    simp only [frozenBranches,hl,he,and_self,reduceCtorEq,↓reduceIte,hz,List.mem_append,
      List.mem_cons,List.not_mem_nil,or_false] at hbb
    rcases hbb with h|h|h <;> rw [h] at ha0 ⊢
    simp [hat] at ha0
  change (v10RawBranch C r (k+1)).age = 1
  rw [Corner.age_rule (by rw [hl]; decide) (by rw [he]; decide) hbb h6 ha0,
      FrozenState.ageStep,ha,hy]
  decide

theorem rightFlag (u : Setup C r false) (ht : (v10RawState C r (intLen C r-3)).total = 3)
    {i j k} (hp : V10S3Pipe2Triple C r i j k) (he : k = intLen C r-5)
    (hl : v10ColState C r (intLen C r-2) = .st2) :
    let y := st C r (intLen C r-3)
    y.prev = .st2 ∧ y.prevPrev = .st2 ∧ y.age = 1 := by
  obtain ⟨hi,hj,hk,_,_,_,_,h2,h3,_,_,hq⟩ := hp
  have hh : k+2 = intLen C r-3 := by omega
  have ha := rightAge u hh hq h2 h3 (by rwa [hh]) (by rwa [show k+3=intLen C r-2 by omega])
  dsimp only
  rw [(endRaw u).2.2.2,hl,(endRaw u).2.2.1,← hh,ha]
  refine ⟨rfl,?_,rfl⟩
  have hx := transition u.hs u.hh (show k+1 < intLen C r-3 by omega)
  have hy := (frozenTransition_iff.mp hx).2.2.2
  rw [hy]
  have hh' (s : FrozenState) : (frozenNormalize 3 s).prevPrev = s.prevPrev := by
    unfold frozenNormalize; split_ifs <;> dsimp only <;> split_ifs <;> rfl
  rw [hh']
  change (st C r (k+1)).prev = .st2
  rw [previous (by omega) (by omega)]
  exact hq.2.1

def End (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (n : ℕ) :=
  endOK n (st C r (intLen C r-3)) (aux C r n (intLen C r-3)) = true

open Classical in
theorem threeEnd (u : Setup C r false) (ht : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    {n} (h : Three C r n) : End C r n := by
  let N := intLen C r-3
  let s := v10RawState C r N
  let y := st C r N
  let x := aux C r n N
  have hd := u.hd
  obtain ⟨hy,hb,ha,hp⟩ := endRaw u
  have h3 : y.total = 3 := hy.trans h.2.1
  have hL : s.leftFree (intLen C r-2) = !y.leftBusy := by
    simp only [FrozenState.leftFree,show 2 ≤ intLen C r-2 by omega,decide_true,Bool.true_and]
    exact congrArg (!·) hb.symm
  have hR : s.rightFree (intLen C r-2) = y.rightFree 2 := by
    have hs : s.total = 3 := h.2.1
    have he : s.prev = v10ColState C r (intLen C r-2) := by
      rw [show s = v10RawState C r N from rfl,v10RawState_prev,show N+1=intLen C r-2 by unfold N; omega]
    change y.prev = _ at hp
    change y.age = s.age at ha
    have hh : decide (y.prev = .st2) = decide (v10ColState C r (intLen C r-2) = .st2) := by
      rw [hp]; cases v10ColState C r (intLen C r-2) <;> rfl
    simp [FrozenState.rightFree,show 2 ≤ intLen C r-2 by omega,hs,h3,he,ha,hh]
  have hc := h.2.2
  simp only [cid1A] at hc
  rw [hL,hR] at hc
  have pick : ∀ l r a b : Bool, let m := s3Cid l r a b
      l = (m == 359 || m == 361) ∧ r = (m == 357 || m == 361) ∧
      (m = 353 ∨ m = 355 → a = true) ∧ (m = 354 ∨ m = 355 → b = true) := by decide
  have hc' := pick (!y.leftBusy) (y.rightFree 2)
    (decide (∃ i j k, V10S3Pipe2Triple C r i j k ∧ i = 1 ∧ v10ColState C r 1 = .st2))
    (decide (∃ i j k, V10S3Pipe2Triple C r i j k ∧ 5 ≤ intLen C r ∧
       k = intLen C r-5 ∧ v10ColState C r (intLen C r-2) = .st2))
  dsimp only at hc'
  rw [← hc] at hc'
  obtain ⟨hl,hr,hpl,hpr⟩ := hc'
  apply Bool.or_eq_true_iff.mpr
  left
  simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',bne_iff_ne,beq_iff_eq,
    Bool.or_eq_false_iff,beq_eq_false_iff_ne]
  have hl' : y.leftBusy ≠ (n == 359 || n == 361) := by
    rw [← hl]; cases y.leftBusy <;> decide
  refine ⟨⟨⟨⟨⟨h3,hl'⟩,hr⟩,?_⟩,?_⟩,?_⟩
  · by_cases h0 : n = 352
    · subst h0; exact Or.inr (notNine u ht h)
    exact Or.inl h0
  · by_cases he : n = 353 ∨ n = 355
    · obtain ⟨i,j,k,htr,rfl,h1⟩ := of_decide_eq_true (hpl he)
      obtain ⟨hj,hk,h',_,_,_,_,_,_,hp,_⟩ := htr
      exact Or.inr (leftFlag u he h1 hp (by omega) le_rfl)
    exact Or.inl (not_or.mp he)
  · by_cases he : n = 354 ∨ n = 355
    · obtain ⟨i,j,k,htr,_,he,h1⟩ := of_decide_eq_true (hpr he)
      exact Or.inr (and_assoc.mpr (rightFlag u h.2.1 htr he h1))
    exact Or.inl (not_or.mp he)
