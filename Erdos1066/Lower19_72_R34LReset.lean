module

public import Erdos1066.Lower19_72_R34LSingle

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

def Kept (s : FrozenState) (c : V10ColState) (b : FrozenBranch) :=
  c ≠ .st0 ∧ (0 < b.addTele → s.prev = .st2 ∧ c = .st2 ∧ b.budget.exists = false)

def Reset (C : OuterBoundary M.X) (r : Fin (numIntervals C)) :=
  ∃ i < intLen C r-3, ¬ Kept (st C r i) (nextCol C r i) (br C r i)

theorem pipeBack {k} {x z : Left} {s y : FrozenState} {c : V10ColState} {b : FrozenBranch}
    (h : nextL k x s c b y = some z) (hp : z.pipe = true) : x.pipe = true ∧ Kept s c b := by
  by_cases e : (x.full && (b.set60 || b.addTele > 0)) = true
  · simp only [nextL,e,↓reduceIte,Id.run,pure] at h
    contradiction
  simp only [nextL,e,Bool.false_eq_true,↓reduceIte,Id.run,pure,Option.some.injEq] at h
  subst z
  simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',bne_iff_ne,beq_iff_eq] at hp
  obtain ⟨⟨⟨ha,_⟩,hc⟩,hh⟩ := hp
  refine ⟨ha,hc,?_⟩
  intro hu
  rcases hh with e|⟨⟨⟨he,hc⟩,hf⟩,_⟩
  · simp [hu] at e
  exact ⟨he,hc,hf⟩

theorem lost (u : Setup C r false) (hn : NoBang C r) {k} (hk : k ≤ intLen C r - 3)
    {x : Left} (hx : scan C r false k = some (.inl x)) (hp : x.pipe = true) :
    ∀ i < k, Kept (st C r i) (nextCol C r i) (br C r i) := by
  induction k generalizing x with
  | zero => exact fun _ h => by omega
  | succ k ih =>
    obtain ⟨z,hz,_⟩ := calmRun u hn (k := k) (by omega)
    rw [scan,hz,Option.bind_some,advanceMark] at hx
    cases he : nextL (min 4 k) z (st C r k) (nextCol C r k) (br C r k) (st C r (k+1)) with
    | none => rw [he] at hx; contradiction
    | some w =>
      rw [he] at hx
      have hw : w = x := Sum.inl.inj (Option.some.inj hx)
      subst w
      obtain ⟨hp',hc⟩ := pipeBack he hp
      intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|e
      · exact e.symm ▸ hc
      exact ih (by omega) hz hp' i e

theorem resetIff (u : Setup C r false) {n} (h : Three C r n)
    (hb : NoBang C r) (hr : Reset C r) : routeA C r n ↔ n = RawLabel C r := by
  have hd := u.hd
  let N := intLen C r - 3
  let y := st C r N
  let s := v10RawState C r N
  obtain ⟨x,hx,⟨_,ht,_,_,hl,ha,_⟩,_⟩ := calmRun u hb (k := N) le_rfl
  obtain ⟨hy,hyl,hya,hyp⟩ := endRaw u
  have hy3 : y.total = 3 := hy.trans h.2.1
  have hp : x.pipe = false := by
    obtain ⟨i,hi,hn⟩ := hr
    exact Bool.eq_false_iff.mpr fun he => hn (lost u hb le_rfl hx he i hi)
  have hL : s.leftFree (intLen C r - 2) = !x.busy := by
    simp only [FrozenState.leftFree,show 2 ≤ intLen C r - 2 by omega,decide_true,Bool.true_and,hl]
    exact congrArg (!·) hyl.symm
  have hR : s.rightFree (intLen C r - 2) = (y.prev == .st2 && decide (2 ≤ x.age)) := by
    have hs : s.total = 3 := h.2.1
    have hp' : s.prev = v10ColState C r (intLen C r-2) := by
      rw [show s = v10RawState C r N from rfl,v10RawState_prev,show N+1 = intLen C r-2 by unfold N; omega]
    change y.prev = _ at hyp
    change y.age = s.age at hya
    have hx' : x.age = min 2 s.age := (ha hy3).trans (by rw [← hya])
    simp [FrozenState.rightFree,hs,hp',hyp,finalTwo,hx',show 2 ≤ intLen C r - 2 by omega]
  have hi : x.idx y = s3CidIdx (RawLabel C r) := by
    change _ = s3CidIdx (s3Cid (s.leftFree _) (s.rightFree _) false false)
    rw [labelIdx,hL,hR,Left.idx,hp]
    rfl
  rw [routeIff u]
  change (∃ z : Left, scan C r false N = some (.inl z) ∧ z.total = 3 ∧ s3CidIdx n = z.idx y) ↔ _
  constructor
  · rintro ⟨z,hz,_,he⟩
    rw [hx,Option.some.injEq,Sum.inl.injEq] at hz
    subst z
    exact labelInj (s3Cid_mem _ _ _ _) (he.trans hi)
  · intro e; exact ⟨x,hx,ht.trans hy3,(congrArg s3CidIdx e).trans hi.symm⟩
