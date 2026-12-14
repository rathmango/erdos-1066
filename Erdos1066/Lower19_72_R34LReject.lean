module

public import Erdos1066.Lower19_72_R34LDebt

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

noncomputable section
theorem fullHit {s y : FrozenState} {k} {b : FrozenBranch} {c : V10ColState}
    (h : (b,y) ∈ frozenTransitions 3 s k c) (hi : b.set60 = true ∨ 0 < b.addTele) :
    s.rClosed < 3 := by
  obtain ⟨_,hb,ht,_⟩ := frozenTransition_iff.mp h
  by_cases hc : c = .st0
  · subst c
    simp [frozenBranches] at hb
    subst b
    simp [frozenEntry,frozenMulti] at hi
  simp only [frozenAdvance,hc,↓reduceIte,FrozenState.total,runDefect] at ht
  rcases hi with h|h
  · simp only [h,Bool.or_true,↓reduceIte] at ht; omega
  · omega

def DeadA (C : OuterBoundary M.X) (r : Fin (numIntervals C)) :=
  ∃ i < intLen C r-3, ∃ x, scan C r false i = some (.inl x) ∧ x.full = true ∧
    (st C r i).rClosed < 3 ∧ ((br C r i).set60 = true ∨ 0 < (br C r i).addTele) ∧
    scan C r false (i+1) = none

theorem nextLEq (k : ℕ) (x : Left) (s : FrozenState) (c : V10ColState) (b : FrozenBranch)
    (y : FrozenState) (hn : ¬ (x.full && (b.set60 || b.addTele > 0)) = true) :
    ∃ z, nextL k x s c b y = some z ∧ (z.total = 3 ∨ z.total = y.total) := by
  unfold nextL
  simp only [hn]
  refine ⟨_,rfl,?_⟩
  dsimp only
  exact (fun (p : Bool) => show (if p then 3 else y.total) = 3 ∨ (if p then 3 else y.total) = y.total from by cases p <;> simp) _

theorem splitA (u : Setup C r false) {k : ℕ} (hk : k ≤ intLen C r-3) :
    DeadA C r ∨ ∃ x, scan C r false k = some (.inl x) ∧ (x.total = 3 ∨ x.total = (st C r k).total) := by
  induction k with
  | zero =>
    rw [initialState u.hs u.hd u.hh]
    have h0 : beginCol C r ≠ .st3 := r30_effectiveFirst_ne_st3 (u.ha rfl 0 (by have := u.hd; omega))
    right
    refine ⟨startL (beginCol C r),rfl,?_⟩
    cases he : beginCol C r <;> first | exact (h0 he).elim | exact Or.inr rfl
  | succ k ih =>
    rcases ih (by omega) with hd|⟨x,hx,_⟩
    · exact .inl hd
    have ht := transition u.hs u.hh hk
    let b := br C r k
    by_cases h : (x.full && (b.set60 || b.addTele > 0)) = true
    · left
      obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
      have hi : b.set60 = true ∨ 0 < b.addTele := by simpa using h2
      refine ⟨k,hk,x,hx,h1,fullHit ht hi,hi,?_⟩
      rw [scan,hx,Option.bind_some,advanceMark]
      unfold nextL
      simp only [show br C r k = b from rfl,h,↓reduceIte]; rfl
    right
    rw [scan,hx,Option.bind_some,advanceMark]
    obtain ⟨z,hz,he⟩ := nextLEq (min 4 k) x (st C r k) (nextCol C r k) _ (st C r (k+1)) h
    change nextL _ _ _ _ (br C r k) _ = _ at hz
    rw [hz]
    exact ⟨z,rfl,he⟩

theorem stops {B : Bool} {k j : ℕ} (hk : k ≤ j) (h : scan C r B k = none) :
    scan C r B j = none := by
  induction hk with
  | refl => exact h
  | step _ ih => rw [scan,ih]; rfl

def EndA (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (n : ℕ) :=
  let N := intLen C r - 3
  ∃ x, scan C r false N = some (.inl x) ∧ (x.total = 3 ∨ x.total = (st C r N).total) ∧
    (x.total ≠ 3 ∨ s3CidIdx n ≠ x.idx (st C r N))

def EndB (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (n : ℕ) :=
  let N := intLen C r - 3
  ∃ x, scan C r true N = some (.inr x) ∧ RI C r N x ∧ x.ph ≠ 0 ∧
    s3CidIdx n ≠ x.idx (st C r N) ∧ ¬ OuterPair C r

theorem missA (u : Setup C r false) {n} :
    ¬ routeA C r n ↔ DeadA C r ∨ EndA C r n := by
  rw [routeIff u]
  let N := intLen C r - 3
  change (¬ ∃ x : Left, scan C r false N = some (.inl x) ∧ x.total = 3 ∧ s3CidIdx n = x.idx (st C r N)) ↔ _
  constructor
  · intro hn
    rcases splitA u (k := N) le_rfl with h|⟨x,hx,ht⟩
    · exact .inl h
    refine .inr ⟨x,hx,ht,?_⟩
    exact or_iff_not_imp_left.mpr fun h he => hn ⟨x,hx,not_not.mp h,he⟩
  · rintro (⟨k,hk,_,_,_,_,_,hd⟩|⟨x,hx,_,he⟩) ⟨z,hz,h3,hi⟩
    · rw [stops (show k+1 ≤ N from hk) hd] at hz; contradiction
    have h : x = z := Sum.inl.inj (Option.some.inj (hx.symm.trans hz))
    subst z
    exact he.elim (fun e => e h3) (fun e => e hi)

theorem missB (u : Setup C r true) (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    {n} (h : Anchored C r n) :
    ¬ Track C r n ↔ DeadB C r ∨ EndB C r n := by
  rw [trackIff u]
  let N := intLen C r - 3
  change (¬ ∃ x : Right, scan C r true N = some (.inr x) ∧ x.ph ≠ 0 ∧ s3CidIdx n = x.idx (st C r N)) ↔ _
  constructor
  · intro hn
    rcases splitB u hT h (j := N) le_rfl with hd|⟨x,hx,hi⟩
    · exact .inl hd
    have hd := u.hd
    have hm := (earliest h).1
    unfold RI at hi
    have hph : x.ph ≠ 0 := by
      rcases (show N = bM1 C r ∨ bM1 C r < N by unfold N; omega) with h'|h'
      · rw [(hi.first h').1]; decide
      · exact hi.active h'
    have hne := fun he => hn ⟨x,hx,hph,he⟩
    refine .inr ⟨x,hx,hi,hph,hne,?_⟩
    intro ho
    obtain ⟨h1,h2⟩ := hi.ext ho.1
    have hp : (st C r N).prev ≠ .st2 := by
      unfold N; rw [(endRaw u).2.2.2]
      exact mt beq_iff_eq.mpr (by rw [finalTwo,decide_eq_false ho.2]; decide)
    have hr := hi.endR hp
    apply hne
    rw [labelB u hT h ho]
    simp [Right.idx,h1,h2,hp,hr,index,s3CidIdx]
  · rintro (⟨k,hk,_,_,_,_,_,hd⟩|⟨x,hx,_,_,he,_⟩) ⟨z,hz,_,hi⟩
    · rw [stops (show k+1 ≤ N from hk) hd] at hz; contradiction
    have heq : x = z := Sum.inr.inj (Option.some.inj (hx.symm.trans hz))
    subst z
    exact he hi
