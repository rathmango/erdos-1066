module

public import Erdos1066.Lower19_72_R32Short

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


theorem noTripleInc {s : FrozenState} {c : V10ColState} {k : ℕ} {b : FrozenBranch}
    (hp : s.prev ≠ .st3) (hc : c ≠ .st3) (h : b ∈ frozenBranches s k c) :
    b.addTele ≤ 1 := by
  have ht : (frozenEntry s k c).add ≤ 1 := by
    rw [frozenEntry_add,ite_eq_right hc]
    unfold frozenEntryBase
    split_ifs <;> omega
  unfold frozenBranches at h
  simp only [ite_eq_right hc,ite_eq_right hp] at h
  split_ifs at h <;> simp only [List.cons_append,List.nil_append,List.mem_cons,
    List.not_mem_nil,or_false] at h <;>
    first | (subst b; dsimp only; omega) | (rcases h with rfl|rfl <;> dsimp only <;> omega) |
      (rcases h with rfl|rfl|rfl <;> dsimp only <;> omega)

theorem rawFive {n : ℕ} (h : Three C r n) : 6 ≤ intLen C r := by
  have hd := threeLength h
  by_contra hn
  obtain ⟨⟨hs,_,hc,_⟩,ht,_⟩ := h
  have hi : (v10RawState C r 0).total = 0 ∧ (v10RawState C r 0).rTele = 0 := by
    rw [v10RawState]
    have he : v10ColState C r 1 ≠ .st3 := hc 0 (by omega)
    cases hx : v10ColState C r 1 <;> first | exact ⟨rfl,rfl⟩ | exact (he hx).elim
  have hb (j : ℕ) (hj : j ≤ 1) : (v10RawBranch C r j).addTele ≤ 1 := by
    exact noTripleInc (by rw [v10RawState_prev]; exact hc j (by omega))
      (hc (j+1) (by omega)) (v10RawBranch_spec hs (by omega)).1
  have h1 : (v10RawState C r 1).rClosed = 0 ∧ (v10RawState C r 1).rTele ≤ 1 := by
    have hx := hb 0 (by omega)
    have hz : (v10RawState C r 0).rClosed = 0 := rfl
    change (frozenAdvance (v10RawState C r 0) 2 (v10ColState C r 2) (v10RawBranch C r 0)).rClosed = 0 ∧
      (frozenAdvance (v10RawState C r 0) 2 (v10ColState C r 2) (v10RawBranch C r 0)).rTele ≤ 1
    simp only [frozenAdvance,hi.1,hi.2,hz,Nat.zero_add]
    split_ifs <;> exact ⟨rfl,by omega⟩
  have hx := hb 1 le_rfl
  rw [show intLen C r - 3 = 2 by omega] at ht
  change (frozenAdvance (v10RawState C r 1) 3 (v10ColState C r 3) (v10RawBranch C r 1)).total = 3 at ht
  simp only [FrozenState.total,runDefect,frozenAdvance] at ht
  split_ifs at ht <;> omega
