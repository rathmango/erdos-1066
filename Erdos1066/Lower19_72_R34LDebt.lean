module

public import Erdos1066.Lower19_72_R34LBang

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
/-- Disjoint part plus the local suffix budget has already been spent. -/
def debit (x : Right) (s : FrozenState) (c : V10ColState) (b : FrozenBranch) :=
  s.prev == .st2 && c == .st2 && !b.budget.exists || x.one && c == .st2 ||
  s.prevPrev == .st2 && s.prev == .st1R && c == .st2 && b.budget.value == 3 && x.ph != 3 ||
  s.prevPrev == .st2 && s.prev == .st1L && c == .st2 && !s.reqNext && x.star != 2 && x.ph != 3

def Spent (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (k : ℕ) (x : Right) :=
  bM1 C r + 2 ≤ k ∧ ¬ (x.ph = 1 ∨ x.ph = 10 ∨ x.ph = 2) ∧
  x.dis + x.post = 1 ∧ debit x (st C r k) (nextCol C r k) (br C r k) = true

theorem farStep {i m lag : ℕ} {x : Right} {s y : FrozenState} {c : V10ColState} {b : FrozenBranch}
    {outer : Prop} (h : Inv x i m lag s outer) (hm : m+2 ≤ i) (hc : c ≠ .st3)
    (hp : y.prev = c) (h6 : b.set60 = false)
    (he : ¬ (x.ph = 1 ∨ x.ph = 10 ∨ x.ph = 2)) :
    (x.dis + x.post = 1 ∧ debit x s c b = true ∧ nextR (min 4 i) x s c b y = none) ∨
    ∃ z, nextR (min 4 i) x s c b y = some z ∧ Inv z (i+1) m (min 2 s.total) y outer := by
  have h1 : (x.ph == 1 || x.ph == 10 || x.ph == 2) = false := by simpa [or_assoc,and_assoc] using he
  have hh := h.limit
  unfold nextR
  simp only [beq_eq_false_iff_ne.mpr hc,h1,beq_eq_false_iff_ne.mpr (h.active (by omega)),
    h6,Bool.false_eq_true,↓reduceIte,← debit.eq_def]
  by_cases hb : x.dis + (x.post + if debit x s c b then 1 else 0) > 1
  · left
    rw [ite_eq_left hb]
    cases hd : debit x s c b <;> simp only [hd,Bool.false_eq_true,↓reduceIte] at hb
    · omega
    exact ⟨by omega,rfl,rfl⟩
  right
  rw [ite_eq_right hb]
  refine ⟨_,rfl,⟨fun e => by omega,fun e => by omega,?_,fun e => by omega,not_lt.mp hb,h.ext,?_,?_⟩⟩
  · intro _; dsimp only; split <;> decide
  · rw [hp]; intro e; simp [e]
  · rw [hp]; intro e; exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp e).1

theorem advanceB (u : Setup C r true) (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    {n} (h : Anchored C r n) {k : ℕ} {x : Right} (hk : k < intLen C r-3)
    (hx : RI C r k x) :
    (Spent C r k x ∧ nextR (min 4 k) x (st C r k) (nextCol C r k) (br C r k) (st C r (k+1)) = none) ∨
    ∃ z, nextR (min 4 k) x (st C r k) (nextCol C r k) (br C r k) (st C r (k+1)) = some z ∧
      RI C r (k+1) z := by
  by_cases hr : RiskAt C r k
  · have hc : nextCol C r k ≠ .st3 := by rw [hr.2.1]; decide
    by_cases hph : x.ph = 1 ∨ x.ph = 10 ∨ x.ph = 2
    · exact .inr (followR hx (by have := hr.1; omega) hc _ _ hph)
    rcases farStep hx hr.1 hc (frozenTransition_prev (transition u.hs u.hh hk))
        (noPost60 u hT h hk hr.1 hc) hph with ⟨ht,he,hd⟩|he
    · exact .inl ⟨⟨hr.1,hph,ht,he⟩,hd⟩
    · exact .inr he
  exact .inr (anchorStep u hT h hk hx hr)

def DeadB (C : OuterBoundary M.X) (r : Fin (numIntervals C)) :=
  ∃ i < intLen C r-3, ∃ x, scan C r true i = some (.inr x) ∧ RI C r i x ∧ RiskAt C r i ∧
    Spent C r i x ∧ scan C r true (i+1) = none

theorem splitB (u : Setup C r true) (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    {n} (h : Anchored C r n) {j : ℕ} (hj : j ≤ intLen C r-3) :
    DeadB C r ∨ ∃ x, scan C r true j = some (.inr x) ∧ RI C r j x := by
  induction j with
  | zero => exact .inr ⟨_,rfl,startInv u h⟩
  | succ j ih =>
    rcases ih (by omega) with h'|⟨x,hx,hi⟩
    · exact .inl h'
    rcases advanceB u hT h hj hi with ⟨hs,hd⟩|⟨z,hz,hin⟩
    · left
      refine ⟨j,hj,x,hx,hi,?_,hs,?_⟩
      · by_contra hn
        obtain ⟨_,he,_⟩ := anchorStep u hT h hj hi hn
        rw [hd] at he; contradiction
      · rw [scan,hx,Option.bind_some,advanceMark,hd]; rfl
    right
    refine ⟨z,?_,hin⟩
    rw [scan,hx,Option.bind_some,advanceMark,hz]; rfl
