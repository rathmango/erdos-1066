module

public import Erdos1066.Lower19_72_R34LOutside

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

theorem upper {n} (u : Setup C r false) (h : Bang C r n) {k}
    (hk : k ≤ intLen C r-3) : (st C r k).total ≤ 2 := by
  have hd := u.hd
  have ht := (v10_effective_raw_budget u.hs (n := intLen C r-3) (by omega)).trans u.hh
  rw [v10_effective_raw_total] at ht
  have he := h.2.1
  rcases lt_or_eq_of_le hk with hl|rfl
  · have hh := (v10_effective_raw_budget u.hs (n := k) (by omega)).trans u.hh
    rw [st,ite_eq_left hl,v10EffectiveState,frozenNormalize_total _ _ hh,v10_effective_raw_total]
    have := v10RawState_total_mono u.hs hk (by omega)
    omega
  · rw [(endRaw u).1]; omega

def Warm (s : FrozenState) (x : Left) (p : Prop) :=
  Calm s x ∧ x.full = false ∧ (0 < s.total → 1 ≤ x.first) ∧ (p → 2 ≤ x.first)

theorem warmMove {s y : FrozenState} {k} {x : Left} {c : V10ColState} {b : FrozenBranch}
    {P : Prop} (hx : Warm s x P) (hy : y.total ≤ 2)
    (h : (b,y) ∈ frozenTransitions 3 s (k+2) c)
    (hp : s.prev ≠ .st3) (hc : c ≠ .st3) (h6 : b.set60 = false) :
    ∃ z, nextL k x s c b y = some z ∧ Warm y z (0 < s.total) := by
  obtain ⟨ha,hf,he,_⟩ := hx
  obtain ⟨z,hz,hm,_⟩ := calmMove ha h hp hc h6
  have ht : y.total = s.total + b.addTele := by
    obtain ⟨_,hb,hu,hd⟩ := frozenTransition_iff.mp h
    rw [hd,frozenNormalize_total _ _ hu,Corner.after_total hb h6 ha.2.2.1]
  have hl : y.rClosed ≠ 3 := by have : y.rClosed ≤ y.total := Nat.le_add_right _ _; omega
  have hn : y.total ≠ 3 := by omega
  have hh : z.full = false := Bool.eq_false_iff.mpr (fun e => hn (hm.2.2.2.1 e))
  refine ⟨z,hz,hm,hh,?_⟩
  unfold nextL at hz
  simp only [ha.1,hf,h6,Bool.false_and,Bool.false_or,Bool.and_false,Nat.reduceBEq,beq_self_eq_true,
    Bool.false_eq_true,beq_eq_false_iff_ne.mpr hl,beq_eq_false_iff_ne.mpr hn,↓reduceIte,
    Id.run_pure,Option.some.injEq] at hz
  subst z
  dsimp only
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  constructor <;> intro h <;> split_ifs <;> omega

def priorPos (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : ℕ → Prop
 | 0 => False
 | k+1 => 0 < (st C r k).total

theorem warmRun {n} (u : Setup C r false) (h : Bang C r n)
    {k : ℕ} (hk : k ≤ intLen C r-3)
    (hn : ∀ i < k, (br C r i).set60 = false) :
    ∃ x, scan C r false k = some (.inl x) ∧ Warm (st C r k) x (priorPos C r k) := by
  have ha := u.ha rfl
  induction k with
  | zero =>
    rw [scan,initialState u.hs u.hd u.hh]
    have h0 : beginCol C r ≠ .st3 := r30_effectiveFirst_ne_st3 (ha 0 (by have := u.hd; omega))
    refine ⟨startL (beginCol C r),rfl,?_⟩
    cases he : beginCol C r <;> first | exact (h0 he).elim |
      simp [priorPos,Warm,Calm,startL,frozenInit,FrozenState.total,runDefect,V10ColState.is3]
  | succ k ih =>
    obtain ⟨x,hx,hh⟩ := ih (by omega) (fun i hi => hn i (by omega))
    have hp : (st C r k).prev ≠ .st3 := by
      rw [st,ite_eq_left (show k < intLen C r - 3 from hk)]
      cases k with
      | zero =>
        rw [(v10_effective_trace u.hs (L := 0) (by omega) u.hh).initial]
        exact r30_effectiveFirst_ne_st3 (ha 0 (by omega))
      | succ k => rw [(priorFields (C := C) (r := r) k).2.1]; exact ha _ (by omega)
    obtain ⟨z,hz,hh'⟩ := warmMove hh (upper u h hk) (transition u.hs u.hh hk) hp (nextNo ha hk)
      (hn k (by omega))
    refine ⟨z,?_,hh'⟩
    rw [scan,hx,Option.bind_some,advanceMark,hz]; rfl

structure Paid (x : Left) (flag : Bool) (age : ℤ) : Prop where
  full : x.full = true
  tot : x.total = 3
  pipe : x.pipe = false
  busy : x.busy = flag
  clock : x.age = age

theorem charge {s y : FrozenState} {k} {x : Left} {c : V10ColState} {b : FrozenBranch}
    {P : Prop} (hx : Warm s x P) (hp : P) (ht : 0 < s.total)
    (h : (b,y) ∈ frozenTransitions 3 s (k+2) c)
    (h6 : b.set60 = true) :
    ∃ z, nextL k x s c b y = some z ∧ Paid z y.leftBusy b.age := by
  obtain ⟨ha,hf,_,he⟩ := hx
  have hb : (x.busy || y.leftBusy) = y.leftBusy := by
    rw [ha.2.2.2.2.1]
    cases eq : s.leftBusy
    · rfl
    · rw [frozenTransition_busy h eq]; rfl
  have h2 := he hp
  have ht' : x.total ≥ 1 := by rw [ha.2.1]; exact ht
  have hh : (if x.first == 0 then 0 else min 4 (x.first + 1)) ≥ 3 := by
    simp only [beq_iff_eq]; split <;> omega
  unfold nextL
  simp only [ha.1,hf,h6,Bool.false_and,Bool.false_or,Bool.and_false,Nat.reduceBEq,
    beq_self_eq_true,Bool.false_eq_true,hh,ht',decide_true,Bool.true_or,Bool.or_true,
    Bool.not_false,Bool.not_true,Bool.and_true,↓reduceIte,hb]
  exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl⟩⟩

theorem coast {s y : FrozenState} {k} {x : Left} {c : V10ColState} {b : FrozenBranch}
    {flag age} (hx : Paid x flag age) (h0 : b.addTele = 0) (h6 : b.set60 = false) :
    ∃ z, nextL k x s c b y = some z ∧ Paid z flag (min 2 (age+1)) := by
  unfold nextL
  simp only [hx.full,hx.pipe,hx.tot,hx.busy,hx.clock,h0,h6,lt_self_iff_false,decide_false,
    Bool.not_true,Bool.and_false,Bool.false_and,Bool.or_false,Bool.or_true,
    Bool.false_eq_true,↓reduceIte]
  exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl⟩⟩
