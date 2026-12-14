module

public import Erdos1066.Lower19_72_R35AGeom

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
namespace A35
open Clean34 R33
open Erdos1066.Lower19_72.CertRuleNat
open Erdos1066.Lower19_72.OuterV6Classes
noncomputable section

def markAt (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (k : ℕ) := (aux C r 352 k).m
def pulse (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (k m : ℕ) :=
  ticket (min 4 k) (aux C r 352 k).first (markAt C r k) (st C r k).total
    (st C r (k+1)).total (br C r k).set60 (hits C r k) = m ∧ markAt C r k ≠ m

theorem latest {k m} (h : markAt C r k = m) (hm : m ≠ 0) :
    ∃ i < k, pulse C r i m := by
  induction k with
  | zero => exact (hm h.symm).elim
  | succ k ih =>
    by_cases he : markAt C r k = m
    · obtain ⟨i,hi,hp⟩ := ih he; exact ⟨i,by omega,hp⟩
    exact ⟨k,by omega,h,he⟩

theorem rootPulse {k m} (h : pulse C r k m) (hm : m = 1 ∨ m = 4) :
    k = 1 ∧ (aux C r 352 k).first = true ∧ (st C r k).total = 0 ∧
      (if m = 1 then (br C r k).set60 = true else
       hits C r k = true ∧ (st C r (k+1)).total = 1) := by
  obtain ⟨h,hn⟩ := h
  simp only [ticket,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  split at h
  · rename_i hp
    obtain ⟨⟨⟨hk,hf⟩,ht⟩,he⟩ := hp
    refine ⟨by omega,hf,ht,?_⟩
    split at h <;> subst m
    · simpa using (by assumption : (br C r k).set60 = true)
    · exact he.resolve_left (by assumption)
  · split_ifs at h <;> omega

theorem midPulse {k m} (h : pulse C r k m) (hm : m = 2 ∨ m = 5) :
    4 ≤ k ∧ hits C r k = true ∧
      (if m = 2 then markAt C r k = 1 else
        markAt C r k = 4 ∧ (st C r k).total = 1 ∧ (st C r (k+1)).total = 2) := by
  obtain ⟨h,hn⟩ := h
  simp only [ticket,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  split at h
  · split at h <;> omega
  split at h
  · rename_i hp
    obtain ⟨⟨⟨hm',hk⟩,hf⟩,he⟩ := hp
    refine ⟨by omega,hf,?_⟩
    split at h <;> subst m
    · simpa using (by assumption : markAt C r k = 1)
    · exact ⟨by omega,he.resolve_left (by assumption)⟩
  · split_ifs at h <;> omega

theorem tickPulse {k m} (h : pulse C r k m) (hm : m = 3 ∨ m = 6 ∨ m = 7 ∨ m = 8) :
    markAt C r k = (if m = 8 then 3 else m-1) := by
  obtain ⟨h,hn⟩ := h
  simp only [ticket,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  split_ifs at h ⊢ <;> omega

theorem lastPulse {k} (h : pulse C r k 9) :
    hits C r k = true ∧ (markAt C r k = 8 ∨
      markAt C r k = 7 ∧ (st C r k).total = 2 ∧ (st C r (k+1)).total = 3) := by
  obtain ⟨h,hn⟩ := h
  simp only [ticket,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  split at h
  · split at h <;> omega
  split at h
  · split at h <;> omega
  split at h
  · split at h <;> omega
  split at h
  · rename_i he
    refine ⟨he.1.2,?_⟩
    by_cases h8 : markAt C r k = 8
    · exact .inl h8
    exact .inr ⟨he.1.1.resolve_left h8,he.2.resolve_left h8⟩
  contradiction

theorem notNine (u : Setup C r false) (ht : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (h : Three C r 352) : (aux C r 352 (intLen C r-3)).m ≠ 9 := by
  classical
  intro he
  obtain ⟨k,hk,h9⟩ := latest (show markAt C r (intLen C r-3) = 9 from he) (by decide)
  obtain ⟨hp,h8|⟨h7,h2,h3⟩⟩ := lastPulse h9
  · obtain ⟨a,ha,h8⟩ := latest h8 (by decide)
    obtain ⟨b,hb,h3⟩ := latest (show markAt C r a = 3 from tickPulse h8 (by decide)) (by decide)
    obtain ⟨j,hj,h2⟩ := latest (show markAt C r b = 2 from tickPulse h3 (by decide)) (by decide)
    obtain ⟨hj4,hq,h1⟩ := midPulse h2 (by decide)
    obtain ⟨i,hi,h1⟩ := latest (show markAt C r j = 1 from h1) (by decide)
    obtain ⟨rfl',_,_,h6⟩ := rootPulse h1 (by decide)
    subst i
    change (br C r 1).set60 = true at h6
    rw [br60] at h6
    have hb' := set60_isTwoBang u.hs (by omega : 1+4 ≤ intLen C r)
      (u.ha rfl 2 (by omega)) h6
    exact cannotPay u ht hb' hj4 (by omega : j+3 ≤ k) hk
      ((pipe u (by omega) (by omega)).mp hq) ((pipe u hk (by omega)).mp hp)
  · obtain ⟨a,ha,h7⟩ := latest h7 (by decide)
    obtain ⟨b,hb,h6⟩ := latest (show markAt C r a = 6 from tickPulse h7 (by decide)) (by decide)
    obtain ⟨j,hj,h5⟩ := latest (show markAt C r b = 5 from tickPulse h6 (by decide)) (by decide)
    obtain ⟨hj4,hq,h4⟩ := midPulse h5 (by decide)
    change markAt C r j = 4 ∧ _ at h4
    obtain ⟨i,hi,h4'⟩ := latest h4.1 (by decide)
    obtain ⟨hi',hf,h0,h1⟩ := rootPulse h4' (by decide)
    subst i
    change hits C r 1 = true ∧ _ at h1
    rw [first u le_rfl (by decide) (by decide),decide_eq_true_eq] at hf
    have trip : V10S3Pipe2Triple C r 1 j k := by
      refine ⟨by omega,by omega,by omega,?_,?_,?_,?_,?_,?_,
        (pipe u (by omega) le_rfl).mp h1.1,(pipe u (by omega) (by omega)).mp hq,
        (pipe u hk (by omega)).mp hp⟩
      all_goals rw [← allTotal u (by omega)]
      · exact h0
      · exact h1.2
      · exact h4.2.1
      · exact h4.2.2
      · exact h2
      · exact h3
    have hl : (∃ i j k, V10S3Pipe2Triple C r i j k ∧ i = 1 ∧ v10ColState C r 1 = .st2) :=
      ⟨1,j,k,trip,rfl,hf⟩
    have he := h.2.2
    simp only [cid1A,decide_eq_true hl] at he
    exact (show ∀ l r b : Bool, 352 ≠ s3Cid l r true b by decide) _ _ _ he
