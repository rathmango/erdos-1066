module

public import Erdos1066.Lower19_72_R34LQuiet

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
theorem endRaw {B : Bool} (u : Setup C r B) :
    let n := intLen C r - 3
    let y := st C r n
    let s := v10RawState C r n
    y.total = s.total ∧ y.leftBusy = s.leftBusy ∧ y.age = s.age ∧
    y.prev = effectiveLast (v10ColState C r (intLen C r-2)) := by
  have hd := u.hd
  let k := intLen C r-4
  have hk : intLen C r-3 = k+1 := by unfold k; omega
  have ht := (v10_effective_trace u.hs (L := k+1) (by omega) u.hh).step k (by omega)
  have h := effectiveLast_transition_total (frozenFinishBranch_transition ht)
  have ha := effectiveLast_transition_total ht
  have h' := (frozenTransition_iff.mp ht).2.2.1
  have hb := (frozenTransition_iff.mp (frozenFinishBranch_transition ht)).2.2.1
  rw [frozenNormalize_total _ _ (by rw [effectiveLast_advance_total]; exact hb),frozenFinishBranch_total] at h
  rw [frozenNormalize_total _ _ (by rw [effectiveLast_advance_total]; exact h')] at ha
  have hx := h.symm.trans ha
  clear h
  have h := (effectiveLast_transition_total (frozenFinishBranch_transition ht)).trans hx
  have hh := (v10_effective_raw_budget u.hs (n := k+1) (by omega)).trans u.hh
  unfold v10EffectiveState at h
  rw [frozenNormalize_total _ (v10EffectiveRawState C r (k+1)) hh,v10_effective_raw_total] at h
  dsimp only
  rw [st,ite_eq_right (Nat.lt_irrefl _),hk]
  refine ⟨h,?_,?_,?_⟩
  · rw [terminal,frozenNormalize_busy]
    change (frozenFinishBranch (v10EffectiveState C r 3 k) (v10RawBranch C r k)).busy = (v10RawBranch C r k).busy
    unfold frozenFinishBranch; split <;> rfl
  · rw [terminal,frozenNormalize_age]
    change (frozenFinishBranch (v10EffectiveState C r 3 k) (v10RawBranch C r k)).age = (v10RawBranch C r k).age
    unfold frozenFinishBranch; split <;> rfl
  · rw [terminal,frozenNormalize_prev]
    change effectiveLast (v10ColState C r (k+2)) = _
    rw [show k+2 = intLen C r - 2 by unfold k; omega]

theorem finalTwo (c : V10ColState) : (effectiveLast c == .st2) = decide (c = .st2) := by
  cases c <;> rfl

def OuterPair (C : OuterBoundary M.X) (r : Fin (numIntervals C)) :=
  v10ColState C r 1 ≠ .st2 ∧ v10ColState C r (intLen C r-2) ≠ .st2

open Classical in
theorem calmThree (u : Setup C r false) {n : ℕ} (h : Three C r n) (hb : NoBang C r)
    (hf : n = 357 ∨ n = 359 ∨ n = 361 ∨ OuterPair C r) : routeA C r n := by
  have hd := u.hd
  let N := intLen C r - 3
  let y := st C r N
  let s := v10RawState C r N
  obtain ⟨x,hx,⟨_,ht,_,_,hl,ha,hn⟩,he⟩ := calmRun u hb (k := N) le_rfl
  obtain ⟨hy,hyl,hya,hyp⟩ := endRaw u
  have hy3 : y.total = 3 := hy.trans h.2.1
  apply (routeIff u n).mpr
  refine ⟨x,hx,ht.trans hy3,?_⟩
  have hL : s.leftFree (intLen C r - 2) = !x.busy := by
    simp only [FrozenState.leftFree,show 2 ≤ intLen C r - 2 by omega,decide_true,Bool.true_and,hl]
    exact congrArg (!·) hyl.symm
  have hR : s.rightFree (intLen C r - 2) = (y.prev == .st2 && decide (2 ≤ x.age)) := by
    have hs : s.total = 3 := h.2.1
    have hp : s.prev = v10ColState C r (intLen C r-2) := by
      rw [show s = v10RawState C r N from rfl,v10RawState_prev,show N+1 = intLen C r-2 by unfold N; omega]
    change y.prev = _ at hyp
    change y.age = s.age at hya
    have hx' : x.age = min 2 s.age := (ha hy3).trans (by rw [← hya])
    simp [FrozenState.rightFree,hs,hp,hyp,finalTwo,hx',show 2 ≤ intLen C r - 2 by omega]
  have hi : ∃ a b, n = s3Cid (!x.busy) (y.prev == .st2 && decide (2 ≤ x.age)) a b := by
    have heq := h.2.2
    unfold cid1A at heq
    rw [← hL,← hR]
    exact ⟨_,_,heq⟩
  obtain ⟨a,b,hi⟩ := hi
  change s3CidIdx n = x.idx y
  rw [hi,labelIdx,Left.idx]
  rcases hf with hf|hf|hf|⟨hf,hf'⟩
  · rw [hi] at hf
    generalize (!x.busy) = l, (y.prev == .st2 && decide (2 ≤ x.age)) = r' at hf ⊢
    cases l <;> cases r' <;> cases a <;> cases b <;> first | rfl | contradiction
  · rw [hi] at hf
    generalize (!x.busy) = l, (y.prev == .st2 && decide (2 ≤ x.age)) = r' at hf ⊢
    cases l <;> cases r' <;> cases a <;> cases b <;> first | rfl | contradiction
  · rw [hi] at hf
    generalize (!x.busy) = l, (y.prev == .st2 && decide (2 ≤ x.age)) = r' at hf ⊢
    cases l <;> cases r' <;> cases a <;> cases b <;> first | rfl | contradiction
  · have hx2 : x.two = false := by
      rw [he,beginCol]
      cases hc : v10ColState C r 1 <;> first | rfl | exact (hf hc).elim
    have hp : (y.prev == .st2) = false := by rw [show y.prev = _ from hyp,finalTwo,decide_eq_false hf']
    rw [← labelIdx,← hi,h.2.2]
    unfold cid1A
    simp only [decide_eq_false (show ¬ (∃ i j k, V10S3Pipe2Triple C r i j k ∧ i = 1 ∧
      v10ColState C r 1 = .st2) from fun ⟨_,_,_,_,_,e⟩ => hf e),
      decide_eq_false (show ¬ (∃ i j k, V10S3Pipe2Triple C r i j k ∧ 5 ≤ intLen C r ∧
        k = intLen C r - 5 ∧ v10ColState C r (intLen C r - 2) = .st2) from fun ⟨_,_,_,_,_,_,e⟩ => hf' e)]
    change s3CidIdx (s3Cid (s.leftFree _) (s.rightFree _) false false) = _
    rw [labelIdx,hL,hR]
    simp [hn hx2,hp]
