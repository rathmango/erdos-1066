module

public import Erdos1066.Lower19_72_R34LThree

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

structure Inv (x : Right) (i m lag : ℕ) (s : FrozenState) (outer : Prop) : Prop where
  before : i < m → x.ph = 0 ∧ x.lag = lag ∧ x.busy = s.leftBusy
  first : i = m → x.ph = 1 ∧ x.prior = lag
  active : m < i → x.ph ≠ 0
  near : i = m+1 → x.ph = 2 ∨ x.ph = 10
  limit : x.dis + x.post ≤ 1
  ext : outer → x.busy = true ∧ x.l = 0
  endR : s.prev ≠ .st2 → x.r ≠ 2
  ox : x.one = true → s.prev = .st1X

def Risk (s : FrozenState) (c : V10ColState) (b : FrozenBranch) :=
  c = .st2 ∧ ((s.prev = .st2 ∧ b.budget.exists = false) ∨ s.prev = .st1X ∨
    (s.prevPrev = .st2 ∧ ((s.prev = .st1R ∧ b.budget.value = 3) ∨
      (s.prev = .st1L ∧ s.reqNext = false))))

variable {i m lag : ℕ} {x : Right} {s y : FrozenState} {c : V10ColState} {b : FrozenBranch}
  {outer : Prop}

theorem beforeR (h : Inv x i m lag s outer) (hm : i+1 < m) (hc : c ≠ .st3)
    (hb : s.leftBusy = true → y.leftBusy = true) (b : FrozenBranch) :
    ∃ z, nextR (min 4 i) x s c b y = some z ∧ Inv z (i+1) m (min 2 s.total) y outer := by
  obtain ⟨hx,_,hl⟩ := h.before (by omega)
  unfold nextR
  simp only [beq_eq_false_iff_ne.mpr hc,Bool.false_eq_true,hx,beq_self_eq_true,↓reduceIte]
  refine ⟨_,rfl,⟨fun _ => ⟨rfl,rfl,rfl⟩,fun e => by omega,fun e => by omega,
    fun e => by omega,by exact Nat.zero_le _,?_,(fun _ => by exact (by decide : (0:ℕ) ≠ 2)),fun e => by contradiction⟩⟩
  intro ho
  obtain ⟨ha,he⟩ := h.ext ho
  exact ⟨hb (hl.symm.trans ha),by simp [he]⟩

theorem firstR (h : Inv x i m lag s outer) (hm : i+1 = m) (hd : lag ≤ 1)
    (y : FrozenState) (b : FrozenBranch) :
    ∃ z, nextR (min 4 i) x s .st3 b y = some z ∧ Inv z (i+1) m (min 2 s.total) y outer := by
  obtain ⟨hx,hg,_⟩ := h.before (by omega)
  unfold nextR
  simp only [beq_self_eq_true,hx,hg,hd,decide_true,Bool.and_true,↓reduceIte]
  refine ⟨_,rfl,⟨fun e => by omega,fun _ => ⟨rfl,rfl⟩,fun e => by omega,
    fun e => by omega,hd,?_,(fun _ => by exact (by decide : (0:ℕ) ≠ 2)),fun e => by contradiction⟩⟩
  intro ho; simp [(h.ext ho).1,(h.ext ho).2]

theorem secondR (h : Inv x i m lag s outer) (hm : i = m) (hd : lag ≤ 1)
    (y : FrozenState) (b : FrozenBranch) :
    ∃ z, nextR (min 4 i) x s .st3 b y = some z ∧ Inv z (i+1) m (min 2 s.total) y outer := by
  obtain ⟨hx,hg⟩ := h.first hm
  unfold nextR
  simp only [beq_self_eq_true,hx,hg,hd,decide_true,Bool.and_true,↓reduceIte,Nat.reduceBEq]
  have := h.limit
  refine ⟨_,rfl,⟨fun e => by omega,fun e => by omega,?_,?_,?_,?_,(fun _ => by exact (by decide : (0:ℕ) ≠ 2)),fun e => by contradiction⟩⟩
  · intro _; dsimp only; split <;> decide
  · intro _; dsimp only; split <;> simp
  · dsimp only; omega
  · intro ho; simp [(h.ext ho).1,(h.ext ho).2]

theorem followR (h : Inv x i m lag s outer) (hm : m ≤ i) (hc : c ≠ .st3)
    (y : FrozenState) (b : FrozenBranch)
    (he : x.ph = 1 ∨ x.ph = 10 ∨ x.ph = 2) :
    ∃ z, nextR (min 4 i) x s c b y = some z ∧ Inv z (i+1) m (min 2 s.total) y outer := by
  have h1 : (x.ph == 1 || x.ph == 10 || x.ph == 2) = true := by simpa [or_assoc,and_assoc] using he
  unfold nextR
  simp only [beq_eq_false_iff_ne.mpr hc,h1,beq_eq_false_iff_ne.mpr (show x.ph ≠ 0 by omega),
    Bool.false_eq_true,↓reduceIte]
  have := h.limit
  refine ⟨_,rfl,⟨fun e => by omega,fun e => by omega,?_,?_,?_,h.ext,
    (fun _ => by exact (by decide : (0:ℕ) ≠ 2)),fun e => by contradiction⟩⟩
  · intro _; dsimp only; split <;> decide
  · intro eq; simp [(h.first (by omega)).1]
  · dsimp only; omega

theorem farR (h : Inv x i m lag s outer) (hm : m+2 ≤ i) (hc : c ≠ .st3)
    (hp : y.prev = c) (h6 : b.set60 = false) (hn : ¬ Risk s c b)
    (he : ¬ (x.ph = 1 ∨ x.ph = 10 ∨ x.ph = 2)) :
    ∃ z, nextR (min 4 i) x s c b y = some z ∧ Inv z (i+1) m (min 2 s.total) y outer := by
  have h1 : (x.ph == 1 || x.ph == 10 || x.ph == 2) = false := by simpa [or_assoc,and_assoc] using he
  have no : (s.prev == .st2 && c == .st2 && !b.budget.exists ||
      x.one && c == .st2 ||
      s.prevPrev == .st2 && s.prev == .st1R && c == .st2 && b.budget.value == 3 && x.ph != 3 ||
      s.prevPrev == .st2 && s.prev == .st1L && c == .st2 && !s.reqNext && x.star != 2 && x.ph != 3) = false := by
    apply Bool.eq_false_iff.mpr
    intro hh
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at hh
    rcases hh with (((⟨⟨ha,hc⟩,hb⟩|⟨ha,hc⟩)|⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,_⟩)|⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,_⟩,_⟩)
    · exact hn ⟨hc,.inl ⟨ha,hb⟩⟩
    · exact hn ⟨hc,.inr (.inl (h.ox ha))⟩
    · exact hn ⟨hc,.inr (.inr ⟨ha,.inl ⟨hb,hd⟩⟩)⟩
    · exact hn ⟨hc,.inr (.inr ⟨ha,.inr ⟨hb,hd⟩⟩)⟩
  unfold nextR
  simp only [beq_eq_false_iff_ne.mpr hc,h1,beq_eq_false_iff_ne.mpr (h.active (by omega)),no,
    h6,Bool.false_eq_true,↓reduceIte,Nat.add_zero,not_lt.mpr h.limit]
  refine ⟨_,rfl,⟨fun e => by omega,fun e => by omega,?_,fun e => by omega,h.limit,h.ext,?_,?_⟩⟩
  · intro _; dsimp only; split <;> decide
  · rw [hp]; intro e; simp [e]
  · rw [hp]; intro e; exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp e).1
