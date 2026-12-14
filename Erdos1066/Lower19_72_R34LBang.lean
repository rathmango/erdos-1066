module

public import Erdos1066.Lower19_72_R34LPressure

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
def Fired (s : FrozenState) (x : Left) :=
  s.total = 2 ∧ s.has60 = false ∧ Paid x s.leftBusy (min 2 s.age)

theorem fire {s y : FrozenState} {k} {x : Left} {c : V10ColState} {b : FrozenBranch}
    {P : Prop} (hx : Warm s x P) (hp : P) (ht : 0 < s.total)
    (h : (b,y) ∈ frozenTransitions 3 s (k+2) c)
    (hc : c ≠ .st3) (h6 : b.set60 = true) (ha : 0 < b.addTele) (hy : y.total ≤ 2) :
    ∃ z, nextL k x s c b y = some z ∧ Fired y z := by
  obtain ⟨z,hz,hp'⟩ := charge hx hp ht h h6
  obtain ⟨_,hb,hu,he⟩ := frozenTransition_iff.mp h
  obtain ⟨hs,hc',_⟩ := frozenBranches_set60 hb hc h6
  have hage : b.age = 0 := by
    subst c
    simp only [frozenBranches,hs,reduceCtorEq,↓reduceIte,and_self] at hb
    split_ifs at hb <;> simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hb <;>
      (repeat' first | subst b | cases_type Or) <;> first | rfl | contradiction
  subst c
  have hty : y.total = s.rClosed + max (s.rTele + b.addTele) 2 := by
    rw [he,frozenNormalize_total _ _ hu]
    simp [FrozenState.total,runDefect,frozenAdvance,h6]
  have hu' := hx.1.2.2.1
  simp [FrozenState.total,runDefect,hu'] at ht
  have h2 : 2 ≤ s.rTele + b.addTele := by omega
  refine ⟨z,hz,by omega,?_,?_⟩
  · rw [he]; unfold frozenNormalize
    simp [frozenAdvance,h2]; split <;> rfl
  · have h' : min 2 y.age = b.age := by
      rw [he,frozenNormalize_age]; change min 2 b.age = _; rw [hage]; decide
    rw [h']; exact hp'

theorem firedMove {s y : FrozenState} {k} {x : Left} {c : V10ColState} {b : FrozenBranch}
    (hx : Fired s x) (h : (b,y) ∈ frozenTransitions 3 s (k+2) c)
    (hp : s.prev ≠ .st3) (hc : c ≠ .st3) (h6 : b.set60 = false) (hy : y.total ≤ 2) :
    ∃ z, nextL k x s c b y = some z ∧ Fired y z := by
  obtain ⟨ht,hs,hx⟩ := hx
  obtain ⟨_,hb,hu,he⟩ := frozenTransition_iff.mp h
  have hty : y.total = 2 + b.addTele := by
    rw [he,frozenNormalize_total _ _ hu,Corner.after_total hb h6 hs,ht]
  have ha : b.addTele = 0 := by omega
  obtain ⟨z,hz,hx'⟩ := coast (s := s) (y := y) (k := k) (c := c) hx ha h6
  refine ⟨z,hz,by omega,?_,?_⟩
  · rw [he]; unfold frozenNormalize
    simp only [frozenAdvance,h6,hs,Bool.or_self,ite_self]
    split_ifs <;> rfl
  · have ha' : min 2 y.age = min 2 (min 2 s.age + 1) := by
      rw [he,frozenNormalize_age]; change min 2 b.age = _
      rw [Corner.age_rule hc hp hb h6 ha,FrozenState.ageStep,ht]
      split <;> omega
    rw [ha',he,frozenNormalize_busy]
    change Paid z b.busy _
    rw [silent hc hp hb h6 ha]; exact hx'

def Isolated (C : OuterBoundary M.X) (r : Fin (numIntervals C)) :=
  ∃ j < intLen C r - 3, (br C r j).set60 = true ∧ 0 < (br C r j).addTele ∧
    priorPos C r j ∧ 0 < (st C r j).total ∧
    ∀ i < intLen C r-3, i ≠ j → (br C r i).set60 = false

theorem isolatedRun {n} (u : Setup C r false) (h : Bang C r n) (hp : Isolated C r) :
    let N := intLen C r - 3
    ∃ x, scan C r false N = some (.inl x) ∧ Fired (st C r N) x := by
  obtain ⟨j,hj,h6,ha,hl,ht,hn⟩ := hp
  obtain ⟨x,hx,hw⟩ := warmRun u h (k := j) (by omega) (fun i hi => hn i (by omega) (by omega))
  obtain ⟨z,hz,hf⟩ := fire hw hl ht (transition u.hs u.hh hj) (nextNo (u.ha rfl) hj)
    h6 ha (upper u h hj)
  suffices ∀ k, j+1 ≤ k → k ≤ intLen C r-3 →
      ∃ x, scan C r false k = some (.inl x) ∧ Fired (st C r k) x from this _ hj le_rfl
  intro k hk
  induction hk with
  | refl =>
    intro _
    refine ⟨z,?_,hf⟩
    rw [scan,hx,Option.bind_some,advanceMark,hz]; rfl
  | @step k hle ih =>
    intro hh
    have hjk : j < k := hle
    obtain ⟨v,hv,hv'⟩ := ih (by omega)
    have hp : (st C r k).prev ≠ .st3 := by
      rw [st,ite_eq_left (show k < intLen C r-3 from hh)]
      cases k with
      | zero => omega
      | succ k => rw [(priorFields (C := C) (r := r) k).2.1]; exact u.ha rfl _ (by omega)
    obtain ⟨w,hw,hw'⟩ := firedMove hv' (transition u.hs u.hh hh) hp (nextNo (u.ha rfl) hh)
      (hn k hh (Ne.symm (ne_of_lt hjk))) (upper u h hh)
    refine ⟨w,?_,hw'⟩
    rw [scan,hv,Option.bind_some,advanceMark,hw]; rfl

def RawLabel (C : OuterBoundary M.X) (r : Fin (numIntervals C)) :=
  let s := v10RawState C r (intLen C r-3)
  s3Cid (s.leftFree (intLen C r-2)) (s.rightFree (intLen C r-2)) false false

theorem labelInj {n t : ℕ} (ht : t ∈ ([352,353,354,355,357,359,361] : List ℕ)) (he : s3CidIdx n = s3CidIdx t) : n = t := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  unfold s3CidIdx at he
  split at he <;> rcases ht with e|e|e|e|e|e|e <;> rw [e] at he <;> first | contradiction | omega

theorem paidRoute {n} (u : Setup C r false) (h : Bang C r n) (hp : Isolated C r) :
    routeA C r n ↔ n = RawLabel C r := by
  have hd := u.hd
  obtain ⟨x,hx,ht,_,hv⟩ := isolatedRun u h hp
  let N := intLen C r - 3
  let s := v10RawState C r N
  have hi : x.idx (st C r N) = s3CidIdx (RawLabel C r) := by
    obtain ⟨hy,hb,ha,hp⟩ := endRaw u
    have hs : s.total = 2 := hy.symm.trans ht
    have hp' : s.prev = v10ColState C r (intLen C r-2) := by
      rw [show s = v10RawState C r N from rfl,v10RawState_prev,show N+1 = intLen C r-2 by unfold N; omega]
    unfold RawLabel
    change _ = s3CidIdx (s3Cid (s.leftFree _) (s.rightFree _) false false)
    rw [labelIdx,Left.idx,hv.pipe,hv.busy,hv.clock,hb,ha,hp,finalTwo]
    change index (!s.leftBusy) _ _ _ = _
    change (st C r N).age = s.age at ha
    simp [FrozenState.leftFree,FrozenState.rightFree,hp',hs,show 2 ≤ intLen C r-2 by omega,
      show v10RawState C r (intLen C r - 3) = s from rfl]
  rw [routeIff u]
  change (∃ y : Left, scan C r false N = some (.inl y) ∧ y.total = 3 ∧ s3CidIdx n = y.idx (st C r N)) ↔ _
  constructor
  · rintro ⟨y,hy,_,he⟩
    rw [hx,Option.some.injEq,Sum.inl.injEq] at hy
    subst y
    have eq := he.trans hi
    have hmem : RawLabel C r ∈ ([352,353,354,355,357,359,361] : List ℕ) := s3Cid_mem _ _ _ _
    exact labelInj hmem eq
  · intro e; exact ⟨x,hx,hv.tot,(congrArg s3CidIdx e).trans hi.symm⟩
