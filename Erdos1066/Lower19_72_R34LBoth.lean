module

public import Erdos1066.Lower19_72_R34LSeparate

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
theorem forcedAge {k} {s y : FrozenState} {c : V10ColState} {b : FrozenBranch}
    (h : (b,y) ∈ frozenTransitions 3 s (k+2) c) (hc : c ≠ .st3)
    (h6 : b.set60 = true) (hk : 2 ≤ k) (ha : 0 < b.addTele)
    (hu : s.has60 = false) (ht : 0 < s.total) (hy : y.total ≤ 2) :
    s.total = 1 ∧ y.leftBusy = s.leftBusy ∧ y.age = 0 := by
  obtain ⟨_,hb,hm,he⟩ := frozenTransition_iff.mp h
  obtain ⟨hs,hc',_⟩ := frozenBranches_set60 hb hc h6
  subst c
  have ht' := frozenAdvance_add_le s (k+2) b (by decide : V10ColState.st2 ≠ .st0)
  rw [he,frozenNormalize_total _ _ hm] at hy
  have h1 : s.total = 1 := by
    simp only [FrozenState.total,runDefect,hu,Bool.false_eq_true,↓reduceIte,Nat.max_zero] at ht ⊢
    omega
  refine ⟨h1,?_⟩
  rw [he,frozenNormalize_busy,frozenNormalize_age]
  change b.busy = s.leftBusy ∧ b.age = 0
  simp only [frozenBranches,hs,reduceCtorEq,↓reduceIte,and_self] at hb
  have hbusy : (frozenEntry s (k+2) .st2).add = 0 → (frozenEntry s (k+2) .st2).busy = s.leftBusy := by
    simp only [frozenEntry,reduceCtorEq,↓reduceIte]
    split_ifs <;> simp
  generalize frozenEntry s (k+2) .st2 = e at hb hbusy
  split_ifs at hb <;> simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hb <;>
    (repeat' first | subst b | cases_type Or) <;> first | contradiction |
      (simp [show ¬ k+2 < 4 by omega,hbusy (by assumption)])

theorem prevQuiet (u : Setup C r false) {i} (hi : i < intLen C r-3)
    (h6 : (br C r i).set60 = false) (hu : (st C r i).has60 = false)
    (hp : 1 ≤ (st C r i).total) (ht : (st C r (i+1)).total = 1) :
    (st C r i).total = 1 ∧ (st C r (i+1)).leftBusy = (st C r i).leftBusy := by
  obtain ⟨_,hb,hm,he⟩ := frozenTransition_iff.mp (transition u.hs u.hh hi)
  rw [he,frozenNormalize_total _ _ hm,Corner.after_total hb h6 hu] at ht
  refine ⟨by omega,?_⟩
  rw [he,frozenNormalize_busy]
  exact silent (nextNo (u.ha rfl) hi) (prevNo u hi) hb h6 (by omega)

theorem align {n} (u : Setup C r false) (h : Bang C r n)
    {j} (hj : j < intLen C r-3) (h6 : (br C r j).set60 = true)
    (ha : 0 < (br C r j).addTele) (hk : 2 ≤ j) (hp : 1 ≤ (v10RawState C r (j-2)).total)
    (hn : ∀ i < intLen C r-3, i ≠ j → (br C r i).set60 = false) :
    Isolated C r ∧
    (v10RawState C r (intLen C r-3)).leftBusy = (v10RawState C r (j-2)).leftBusy ∧
    (v10RawState C r (intLen C r-3)).age = min 3 (↑(intLen C r-3-(j+1)) : ℤ) := by
  have pos (i) (hi : j-2 ≤ i) (hle : i ≤ j) : 0 < (st C r i).total := by
    rw [priorTotal u (by omega)]
    exact hp.trans (v10RawState_total_mono u.hs hi (by omega))
  have hpp : priorPos C r j := by
    cases j with
    | zero => omega
    | succ i => exact pos i (by omega) (by omega)
  have hj' := pos j (by omega) le_rfl
  have hW (i) (hi : i ≤ j) := warmRun u h (k := i) (by omega) (fun a ha => hn _ (by omega) (by omega))
  have hu (i) (hi : i ≤ j) := (hW i hi).choose_spec.2.1.2.2.1
  have ht := transition u.hs u.hh hj
  obtain ⟨h1,hb,he⟩ := forcedAge ht (nextNo (u.ha rfl) hj) h6 (by omega) ha (hu j le_rfl) hj' (upper u h hj)
  obtain ⟨h2,hb'⟩ := prevQuiet u (i := j-1) (by omega) (hn _ (by omega) (by omega)) (hu _ (by omega))
    (pos _ (by omega) (by omega)) (by rw [show j-1+1 = j by omega]; exact h1)
  rw [show j-1+1 = j by omega] at hb'
  have hb'' := (prevQuiet u (i := j-2) (by omega) (hn _ (by omega) (by omega)) (hu _ (by omega))
    (pos _ le_rfl (by omega)) (by rw [show j-2+1 = j-1 by omega]; exact h2)).2
  rw [show j-2+1 = j-1 by omega] at hb''
  obtain ⟨_,_,hf⟩ := fire (hW j le_rfl).choose_spec.2 hpp hj' ht (nextNo (u.ha rfl) hj)
    h6 ha (upper u h hj)
  have tailAll : ∀ i, j+1 ≤ i → i ≤ intLen C r-3 →
      (st C r i).total = 2 ∧ (st C r i).has60 = false ∧
      (st C r i).leftBusy = (v10RawState C r (j-2)).leftBusy ∧
      (st C r i).age = min 3 (↑(i-(j+1)) : ℤ) := by
    intro i hi
    induction hi with
    | refl =>
      intro _
      refine ⟨hf.1,hf.2.1,?_,by simp [he]⟩
      rw [hb,hb',hb'',priorBusy (by omega)]
    | @step k hle ih =>
      have hjk : j < k := hle
      intro hle'
      obtain ⟨hT,hS,hB,hA⟩ := ih (by omega)
      have h0 := hn k hle' (Ne.symm (ne_of_lt hjk))
      obtain ⟨_,hbk,hm,hek⟩ := frozenTransition_iff.mp (transition u.hs u.hh hle')
      have hk' := upper u h hle'
      rw [hek,frozenNormalize_total _ _ hm,Corner.after_total hbk h0 hS,hT] at hk'
      have hadd : (br C r k).addTele = 0 := by omega
      rw [hek,frozenNormalize_total _ _ hm,Corner.after_total hbk h0 hS,hT,hadd,
        frozenNormalize_busy,frozenNormalize_age]
      refine ⟨rfl,?_,(silent (nextNo (u.ha rfl) hle') (prevNo u hle') hbk h0 hadd).trans hB,?_⟩
      · unfold frozenNormalize
        simp only [frozenAdvance,h0,hS,Bool.or_self,ite_self]
        split_ifs <;> rfl
      · change (br C r k).age = _
        rw [Corner.age_rule (nextNo (u.ha rfl) hle') (prevNo u hle') hbk h0 hadd,
          FrozenState.ageStep,hT,hA]
        split_ifs <;> omega
  obtain ⟨_,_,hbusy,hage⟩ := tailAll _ hj le_rfl
  rw [(endRaw u).2.1] at hbusy
  rw [(endRaw u).2.2.1] at hage
  exact ⟨⟨j,hj,h6,ha,hpp,hj',hn⟩,hbusy,hage⟩
