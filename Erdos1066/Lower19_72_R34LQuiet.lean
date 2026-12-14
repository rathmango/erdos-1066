module

public import Erdos1066.Lower19_72_R34LRoutes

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

attribute [local irreducible] table links
noncomputable section

def Calm (s : FrozenState) (x : Left) :=
  x.bang = 0 ∧ x.total = s.total ∧ s.has60 = false ∧
  (x.full = true → s.total = 3) ∧ x.busy = s.leftBusy ∧
  (s.total = 3 → x.age = min 2 s.age) ∧
  (x.two = false → x.l = 0)

theorem silent {k : ℕ} {s : FrozenState} {c : V10ColState} {b : FrozenBranch}
    (hc : c ≠ .st3) (hp : s.prev ≠ .st3) (hb : b ∈ frozenBranches s (k+2) c)
    (h60 : b.set60 = false) (hz : b.addTele = 0) : b.busy = s.leftBusy := by
  have he : (frozenEntry s (k+2) c).add = 0 → (frozenEntry s (k+2) c).busy = s.leftBusy := by
    simp only [frozenEntry,hc,↓reduceIte]
    split_ifs <;> simp
  simp only [frozenBranches,hc,hp,↓reduceIte] at hb
  generalize frozenEntry s (k+2) c = e at hb he
  split_ifs at hb <;> simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hb <;>
    (repeat' first | subst b | cases_type Or) <;>
    first | exact he hz | contradiction

theorem calmMove {k : ℕ} {s y : FrozenState} {c : V10ColState} {b : FrozenBranch} {x : Left}
    (hs : Calm s x) (h : (b,y) ∈ frozenTransitions 3 s (k+2) c)
    (hp : s.prev ≠ .st3) (hc : c ≠ .st3) (h6 : b.set60 = false) :
    ∃ z, nextL k x s c b y = some z ∧ Calm y z ∧ z.two = x.two := by
  obtain ⟨ha,ht,hu,hf,hl,hg,h3⟩ := hs
  have hm := frozenTransition_busy h
  obtain ⟨_,hb,hy,he⟩ := frozenTransition_iff.mp h
  have hy' : y.total = s.total + b.addTele := by
    rw [he,frozenNormalize_total _ _ hy,Corner.after_total hb h6 hu]
  have hy3 : y.total ≤ 3 := by rw [he,frozenNormalize_total _ _ hy]; exact hy
  have hn : y.has60 = false := by
    rw [he]; unfold frozenNormalize
    simp only [frozenAdvance,h6,hu,Bool.or_self,ite_self]
    split_ifs <;> rfl
  have hcl : y.rClosed = 3 → y.total = 3 := by
    intro hh
    have : y.rClosed ≤ y.total := Nat.le_add_right _ _
    omega
  have hx : (x.full && decide (b.addTele > 0)) = false := by
    cases eq : x.full
    · rfl
    · simp [show b.addTele = 0 by have := hf eq; omega]
  have hfull : (x.full || y.rClosed == 3) = true → y.total = 3 := by
    simp only [Bool.or_eq_true,beq_iff_eq]
    exact fun e => e.elim (fun h => by have := hf h; omega) hcl
  have heq : (if x.full || y.rClosed == 3 then 3 else y.total) = y.total := by
    split
    · exact (hfull (by assumption)).symm
    · rfl
  have hbusy : (x.busy || y.leftBusy && !x.full) = y.leftBusy := by
    rw [hl]
    cases eqf : x.full
    case true =>
      have h0 : b.addTele = 0 := by have := hf eqf; omega
      rw [he,frozenNormalize_busy]; simp [frozenAdvance,silent hc hp hb h6 h0]
    simp only [Bool.not_false,Bool.and_true]
    cases eq : s.leftBusy
    · rfl
    · rw [hm eq]; rfl
  have hage : y.total = 3 →
      (if b.addTele > 0 then b.age else if x.total > 0 then min 2 (x.age+1) else 0) =
      min 2 y.age := by
    intro hY
    rw [he,frozenNormalize_age]
    change _ = min 2 b.age
    by_cases h0 : b.addTele = 0
    · have hS : s.total = 3 := by omega
      rw [Corner.age_rule hc hp hb h6 h0,FrozenState.ageStep,hg hS,ht, hS]
      split_ifs <;> omega
    have hle : b.age ≤ 2 := by
      have hentry : (frozenEntry s (k+2) c).add > 0 → (frozenEntry s (k+2) c).age ≤ 2 := by
        simp only [frozenEntry,hc,↓reduceIte]
        split_ifs <;> simp
      simp only [frozenBranches,hc,hp,↓reduceIte] at hb
      generalize frozenEntry s (k+2) c = e at hb hentry
      split_ifs at hb <;> simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hb <;>
        (repeat' first | subst b | cases_type Or) <;>
        first | exact hentry (Nat.pos_of_ne_zero h0) | (dsimp only; decide)
    split_ifs <;> omega
  unfold nextL
  simp only [ha,h6,Bool.false_or,Bool.false_and,hx,Bool.false_eq_true,↓reduceIte,
    Nat.reduceBEq,Bool.and_false,beq_self_eq_true]
  refine ⟨_,rfl,⟨?_,?_,hn,?_,?_,?_,?_⟩,rfl⟩
  · simp
  · exact heq
  · exact hfull
  · exact hbusy
  · intro hY
    dsimp only
    rw [heq,hY]
    simp only [beq_self_eq_true,↓reduceIte,decide_eq_true_eq]
    exact hage hY
  · intro hh
    simp [h3 hh]

def NoBang (C : OuterBoundary M.X) (r : Fin (numIntervals C)) :=
  ∀ k < intLen C r - 3, (v10RawBranch C r k).set60 = false

theorem br60 (k : ℕ) : (br C r k).set60 = (v10RawBranch C r k).set60 := by
  unfold br frozenFinishBranch
  split_ifs <;> rfl

theorem calmRun (u : Setup C r false) (hn : NoBang C r) {k : ℕ} (hk : k ≤ intLen C r - 3) :
    ∃ x, scan C r false k = some (.inl x) ∧ Calm (st C r k) x ∧
      x.two = (beginCol C r == .st2) := by
  have ha := u.ha rfl
  induction k with
  | zero =>
    rw [scan,initialState u.hs u.hd u.hh]
    have h := r30_effectiveFirst_ne_st3 (ha 0 (by have := u.hd; omega))
    refine ⟨startL (beginCol C r),rfl,?_,rfl⟩
    change beginCol C r ≠ .st3 at h
    cases he : beginCol C r <;> first | exact (h he).elim | simp [Calm,startL,frozenInit,FrozenState.total,runDefect,V10ColState.is3]
  | succ k ih =>
    obtain ⟨x,hx,hh,ht⟩ := ih (by omega)
    have hp : (st C r k).prev ≠ .st3 := by
      rw [st,ite_eq_left (show k < intLen C r - 3 from hk)]
      cases k with
      | zero =>
        rw [(v10_effective_trace u.hs (L := 0) (by omega) u.hh).initial]
        exact r30_effectiveFirst_ne_st3 (ha 0 (by omega))
      | succ k => rw [(priorFields (C := C) (r := r) k).2.1]; exact ha _ (by omega)
    obtain ⟨z,hz,hh',ht'⟩ := calmMove hh (transition u.hs u.hh hk) hp (nextNo ha hk)
      (by rw [br60]; exact hn k hk)
    refine ⟨z,?_,hh',ht'.trans ht⟩
    rw [scan,hx,Option.bind_some,advanceMark,hz]
    rfl
