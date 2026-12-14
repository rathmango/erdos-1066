module

public import Erdos1066.Lower19_72_R32Prefix
public import Erdos1066.Lower19_72_R32Length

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
attribute [local irreducible] s3B_gidOf s3_gFS s3_gMeta


def raw1 (a b : V10ColState) (q : FrozenBranch) := frozenAdvance (frozenInit a) 2 b q

def firstP (a b : V10ColState) (q : FrozenBranch) :=
  q.params (effectivePrefix 0 (frozenInit a)) b

def lastP (a b c : V10ColState) (q u : FrozenBranch) :=
  let s := frozenNormalize 3 (effectivePrefix 1 (raw1 a b q))
  (frozenFinishBranch s u).params s (effectiveLast c)

def pairP (m : Bool) :=
  s3_rcpOf .st0 .st2 .st2 false m false false (if m then 3 else 0) 0 false

def fromThree (a c : V10ColState) (m : Bool) :=
  s3_rcpOf a .st3 c false m false false (if m then 3 else 0) c.qExt false

def fromTwo (m : Bool) :=
  s3_rcpOf .st3 .st2 .st2 false m false false (if m then 3 else 0) 0 false

def fiveForms (a b c : V10ColState) (q u : FrozenBranch) : Prop :=
  let e := effectiveFirst a
  let f := effectiveLast c
  let p := firstP a b q
  let t := lastP a b c q u
  (b = .st3 ∧ p = tripleParam (initial e) false ∧
    ((c = .st3 ∧ a ≠ .st3) ∨
    (c ≠ .st3 ∧ (t = fromThree e f false ∨ (f.hasL = true ∧ t = fromThree e f true))))) ∨
  (c = .st3 ∧ a = .st2 ∧ b = .st2 ∧ (p = pairP false ∨ p = pairP true)) ∨
  (a = .st3 ∧ b = .st2 ∧ c = .st2 ∧ p = fromThree .st0 .st2 false ∧
    (t = fromTwo false ∨ t = fromTwo true))

instance (a b c : V10ColState) (q u : FrozenBranch) : Decidable (fiveForms a b c q u) := by
  unfold fiveForms
  dsimp only
  infer_instance

private def shapeCheck (a b c : V10ColState) :=
  (frozenBranches (frozenInit a) 2 b).all fun q =>
    (frozenBranches (raw1 a b q) 3 c).all fun u =>
      let s := frozenAdvance (raw1 a b q) 3 c u
      decide ((a = .st3 ∨ b = .st3 ∨ c = .st3) → ¬(a = .st3 ∧ c = .st3) →
        s.total = 3 → s.leftBusy = true ∧ s.rightFree 3 = false ∧
          (¬(b = .st3 ∧ q.budget.exists = true) → fiveForms a b c q u))

private theorem shapeCheck_ok (a b c : V10ColState) : shapeCheck a b c = true := by
  cases a <;> cases b <;> cases c <;> decide

theorem fiveFlanks {n : ℕ} (h : Anchored C r n) (hd : intLen C r = 5) :
    (v10RawState C r 2).total = 3 ∧
    ((v10RawState C r 2).leftBusy = true → (v10RawState C r 2).rightFree 3 = false → n = 352) := by
  obtain ⟨ha,lf,rf,hfl,he⟩ := h
  obtain ⟨m,hm,h3⟩ := has3 ha
  have hb : bM1 C r ≤ 2 := by
    classical
    have hh : ∃ m, m < intLen C r - 2 ∧ v10ColState C r (m+1) = .st3 := ⟨m,hm,h3⟩
    rw [bM1,dite_eq_left hh]
    have := Nat.find_spec hh
    omega
  have hzero : bM1 C r ≥ 1 → (v10RawState C r 0).total = 0 := by
    intro h
    have hn : v10ColState C r 1 ≠ .st3 := fun h3 => by
      have := bFirst (by omega) h3
      omega
    rw [v10RawState]
    cases hx : v10ColState C r 1 <;> first | rfl | exact absurd hx hn
  have hl : bLag C r = 0 := by
    unfold bLag
    split
    · rw [Nat.sub_eq_zero_of_le hb]; exact hzero (by omega)
    · rfl
  have hdis : bDisj C r = 0 := by
    unfold bDisj
    split
    · rename_i h
      unfold bReanc at h
      have ha := (of_decide_eq_true h).1
      unfold bPrev
      split
      · rw [Nat.sub_eq_zero_of_le (by omega)]
        exact hzero (by omega)
      · rfl
    · exact hl
  have hanc : bAnc C r ≤ 3 := by unfold bAnc; split <;> omega
  rcases hfl with ⟨hh,_⟩|⟨_,sz,ctx,⟨hh,hj,_,_,ht⟩,_⟩|⟨_,_,ht,hf,hg⟩
  · omega
  · rw [show sz - 1 = 0 by omega,SubStripCtx.subRawState] at ht
    cases hx : ctx.subColState 0 <;> rw [hx] at ht <;> contradiction
  rw [hd] at ht hf hg
  refine ⟨ht,?_⟩
  intro hb' hr
  rw [he,hf,hg]
  change s3Cid (decide _ && (v10RawState C r 2).leftFree 3)
    (decide _ && (v10RawState C r 2).rightFree 3) _ _ = 352
  simp [FrozenState.leftFree,hb',hr,s3Cid,hd,show ¬ 4 ≤ bAnc C r by omega]

theorem fiveShape {n : ℕ} (h : Anchored C r n) (hd : intLen C r = 5)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg) :
    n = 352 ∧ (¬ Interior C r → fiveForms (v10ColState C r 1) (v10ColState C r 2)
      (v10ColState C r 3) (v10RawBranch C r 0) (v10RawBranch C r 1)) := by
  obtain ⟨ht,hl⟩ := fiveFlanks h hd
  have hs := h.1.1
  have hfirst : v10ColState C r 1 = .st3 ∨ v10ColState C r 2 = .st3 ∨ v10ColState C r 3 = .st3 := by
    obtain ⟨m,hm,h3⟩ := has3 h.1
    have : m ≤ 2 := by omega
    interval_cases m <;> first | exact Or.inl h3 | exact Or.inr (Or.inl h3) | exact Or.inr (Or.inr h3)
  have hn : ¬ (v10ColState C r 1 = .st3 ∧ v10ColState C r 3 = .st3) := by
    rintro ⟨h1,h3⟩
    have ha := tripleAdjacent (m := 2) hs hT (by omega) h3
    have hb := bFirst (by omega) h1
    omega
  have h0 := (v10RawBranch_spec (n := 0) hs (by omega)).1
  have h1 := (v10RawBranch_spec (n := 1) hs (by omega)).1
  have hf := List.all_eq_true.mp (List.all_eq_true.mp
    (shapeCheck_ok (v10ColState C r 1) (v10ColState C r 2) (v10ColState C r 3)) _ h0) _ h1
  obtain ⟨ha,hb,hc⟩ := of_decide_eq_true hf hfirst hn ht
  exact ⟨hl ha hb,fun hi => hc (fun hx => hi ⟨0,by omega,hx⟩)⟩
