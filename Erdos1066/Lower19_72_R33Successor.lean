module

public import Erdos1066.Lower19_72_R33Next
public import Erdos1066.Lower19_72_R33Focus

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
namespace R33
open Corner.Repair
attribute [local irreducible] s3B_gidOf s3_table s3_gFS
theorem branchShape {s : FrozenState} {k : ℕ} {c : V10ColState} {b : FrozenBranch}
    (hp : s.prev = .st3) (h : b ∈ frozenBranches s k c) (fin : Bool) :
    let f := if fin then effectiveLast c else c
    let m := b.budget.exists
    b.uS = false ∧ b.uR = false ∧ b.closeNow = (f.is3 && m) ∧
      b.budget.value = (if m then 3 else 0) ∧ (m = true → f.hasL = true) := by
  cases c <;> simp only [frozenBranches,hp,V10ColState.hasL,V10ColState.hasR,reduceCtorEq,
    Bool.false_eq_true,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at h
  all_goals (first | subst b | rcases h with rfl|rfl)
  all_goals cases fin <;> exact ⟨rfl,rfl,rfl,rfl,by intro e; first | rfl | cases e⟩

theorem actualParameter {k : ℕ} (hs : CleanStrip C r) (hk : k < intLen C r - 4)
    (h3 : v10ColState C r (k+2) = .st3)
    (hm : (v10RawBranch C r k).budget.exists = true) :
    let m := (v10RawBranch C r (k+1)).budget.exists
    let c := nextCol C r (k+1)
    corrected C r (k+1) = parameter c m ∧ (m = true → c.hasL = true) := by
  have hp : (v10RawState C r (k+1)).prev = .st3 := by
    change v10ColState C r (k+2) = .st3
    exact h3
  have hp' := (priorFields (C := C) (r := r) k).2.1.trans h3
  have hp'' := hp'
  rw [v10EffectiveState,frozenNormalize_prev] at hp''
  have hb := (v10RawBranch_spec (n := k+1) hs (by omega)).1
  dsimp only
  rw [corrected,ite_eq_left ⟨h3,hm⟩,cleanParam,nextCol]
  split
  · obtain ⟨hu,hr,hcl,hb',hle⟩ := branchShape hp hb false
    refine ⟨?_,hle⟩
    simp only [parameter,reset,FrozenBranch.params,s3_rcpOf,hu,hr,hcl,hb',hp'',Bool.false_eq_true,
      ↓reduceIte]; rfl
  · obtain ⟨hu,hr,hcl,hb',hle⟩ := branchShape hp hb true
    refine ⟨?_,hle⟩
    simp only [parameter,reset,FrozenBranch.params,frozenFinishBranch,s3_rcpOf,hu,hr,hcl,hb',
      hp',Bool.false_eq_true,↓reduceIte]; rfl

theorem actualSuccessor {k : ℕ} (hs : CleanStrip C r) (hk : k < intLen C r - 4)
    (h3 : v10ColState C r (k+2) = .st3) (hm : (v10RawBranch C r k).budget.exists = true)
    {y : BState} (hy : AtTriple y) (hg : nextCol C r (k+1) = .st3 → BGate y) :
    ∃ z, BLink y z (corrected C r (k+1)) (nextCol C r (k+1)) ∧ z.ok ∧ 1 ≤ z.k ∧
      z.active ∧ z.idx = index (!y.s.leftBusy) false (y.l1 == 4) false := by
  obtain ⟨he,hc⟩ := actualParameter hs hk h3 hm
  rw [he]
  exact ⟨_,successorEdge hy _ _ hc hg,successorOK hy _ _ hg⟩
