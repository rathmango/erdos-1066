module

public import Erdos1066.Lower19_72_R32Numerical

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


namespace R32
open LocalTriple

private theorem firstMerge {a : V10ColState} {q : FrozenBranch}
    (hq : q ∈ frozenBranches (frozenInit a) 2 .st3) (hm : q.budget.exists = true) :
    q = merged ∧ (a = .st2 ∨ a = .st1R ∨ a = .st3) := by
  cases a <;> simp only [frozenBranches,frozenInit,V10ColState.hasR,reduceCtorEq,
    Bool.false_eq_true,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hq
  all_goals first | (subst q; cases hm) | (rcases hq with rfl|rfl; swap; cases hm)
  all_goals exact ⟨rfl,by simp⟩

private theorem lastFree {a c : V10ColState} {u : FrozenBranch}
    (ha : a = .st2 ∨ a = .st1R ∨ a = .st3)
    (hn : ¬ (a = .st3 ∧ c = .st3))
    (hu : u ∈ frozenBranches (raw1 a .st3 merged) 3 c)
    (ht : (frozenAdvance (raw1 a .st3 merged) 3 c u).total = 3) :
    (a = .st3 ∧ (c = .st2 ∨ c = .st1L) ∧ u = free2) ∨
    ((a = .st2 ∨ a = .st1R) ∧ c = .st3 ∧ u = free3) := by
  rcases ha with rfl|rfl|rfl <;> cases c <;> try exact (hn ⟨rfl,rfl⟩).elim
  all_goals
    simp only [frozenBranches,raw1,frozenAdvance,V10ColState.hasR,V10ColState.hasL,reduceCtorEq,
      Bool.false_eq_true,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hu
    first | (subst u; contradiction) | rcases hu with rfl|rfl
  all_goals first | contradiction | exact Or.inl ⟨rfl,by simp,rfl⟩ | exact Or.inr ⟨by simp,rfl,rfl⟩

def FiveBlock (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : Prop :=
  v10ColState C r 2 = .st3 ∧ v10RawBranch C r 0 = merged ∧
  ((v10ColState C r 1 = .st3 ∧ (v10ColState C r 3 = .st2 ∨ v10ColState C r 3 = .st1L) ∧
      v10RawBranch C r 1 = free2) ∨
    ((v10ColState C r 1 = .st2 ∨ v10ColState C r 1 = .st1R) ∧
      v10ColState C r 3 = .st3 ∧ v10RawBranch C r 1 = free3))

theorem fiveBlock {n : ℕ} (h : Anchored C r n) (hd : intLen C r = 5)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg) : Interior C r ↔ FiveBlock C r := by
  constructor
  · rintro ⟨k,hk,hc,hm⟩
    have hk' : k = 0 := by omega
    subst k
    have hs := h.1.1
    have hn : ¬ (v10ColState C r 1 = .st3 ∧ v10ColState C r 3 = .st3) := by
      rintro ⟨h1,h3⟩
      have ha := tripleAdjacent (m := 2) hs hT (by omega) h3
      have hb := bFirst (by omega) h1
      omega
    have h0 := (v10RawBranch_spec (n := 0) hs (by omega)).1
    rw [hc] at h0
    change v10ColState C r 2 = .st3 at hc
    obtain ⟨hq,ha⟩ := firstMerge h0 hm
    refine ⟨hc,hq,lastFree ha hn ?_ ?_⟩
    · have h1 := (v10RawBranch_spec (n := 1) hs (by omega)).1
      change v10RawBranch C r 1 ∈ frozenBranches (raw1 (v10ColState C r 1) (v10ColState C r 2)
        (v10RawBranch C r 0)) 3 (v10ColState C r 3) at h1
      rw [hc,hq] at h1
      exact h1
    · have ht := (fiveFlanks h hd).1
      change (frozenAdvance (raw1 (v10ColState C r 1) (v10ColState C r 2) (v10RawBranch C r 0)) 3
        (v10ColState C r 3) (v10RawBranch C r 1)).total = 3 at ht
      rw [hc,hq] at ht
      exact ht
  · rintro ⟨hc,hq,_⟩
    exact ⟨0,by omega,hc,by rw [hq]; rfl⟩

theorem mergedFive : Covers (fun C r n => Anchored C r n ∧ intLen C r = 5 ∧
    (v10RawBranch C r (intLen C r - 4)).budget.exists = true) := by
  intro M C I em r rule t eid a b c d f X hs h
  obtain ⟨ha,hd,hm⟩ := h
  refine rescueB X hs ha ((fiveIff X hs ha hd).mpr ?_)
  intro hi
  rw [hd,show 5 - 4 = (1 : ℕ) by decide] at hm
  obtain ⟨_,_,⟨_,_,hu⟩|⟨_,_,hu⟩⟩ := (fiveBlock ha hd (selected X hs).1.1).mp hi <;>
    rw [hu] at hm <;> cases hm

end R32
