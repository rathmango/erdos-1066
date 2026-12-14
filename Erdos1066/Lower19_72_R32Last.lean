module

public import Erdos1066.Lower19_72_R32Gate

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


def BGate (x : BState) : Prop := (x.ph = 0 ∨ x.ph = 1) ∧
  (if x.ph == 0 then decide (x.lag ≤ 1) else decide (x.prev < 2)) = true

def tripleParam (s : FrozenState) (m : Bool) : RunColParams :=
  s3_rcpOf s.prevPrev s.prev .st3 s.merged m false false (if m then 3 else 0) 1 m

theorem tripleEdge (x : BState) (hg : BGate x) (m : Bool) (hr : m = true → x.s.prev.hasR = true) :
    ((after3 x).g,tripleParam x.s m) ∈ s3B_step x.k x.s x.ph x.dis x.lag x.prev x.l1 x.r1 .st3 := by
  have hph : (x.ph == 0 || x.ph == 1) = true := by simpa using hg.1
  have h := hg.2
  have hv : m = true → (x.s.prev == .st2 || x.s.prev == .st1R || x.s.prev == .st3) = true := by
    intro hh
    have ht := hr hh
    cases he : x.s.prev <;> rw [he] at ht <;> first | rfl | contradiction
  unfold s3B_step after3
  rw [hph]
  simp only [beq_self_eq_true,show (V10ColState.st3 == .st1L) = false by rfl,
    Bool.not_true,Bool.or_true,Bool.false_and,Bool.and_false,
    Bool.false_eq_true,↓reduceIte]
  cases ha : (x.ph == 0) <;>
    cases hb : (x.s.prev == .st2 || x.s.prev == .st1R || x.s.prev == .st3) <;>
    simp only [ha,hb,Bool.false_eq_true,↓reduceIte] at h hv <;>
    simp only [h,Bool.not_true,Bool.false_eq_true,↓reduceIte,
      List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] <;>
    cases m <;> first | exact rfl | exact Or.inl rfl | exact Or.inr rfl | exact (hv rfl).elim

theorem effectiveSlots (n : ℕ) :
    (v10EffectiveState C r 3 n).prev.hasR = (v10RawState C r n).prev.hasR := by
  unfold v10EffectiveState v10EffectiveRawState
  rw [frozenNormalize_prev]
  cases n with
  | zero =>
    change (effectiveFirst (v10RawState C r 0).prev).hasR = _
    cases (v10RawState C r 0).prev <;> rfl
  | succ n => cases n <;> rfl

def Fits (s y : FrozenState) : Prop :=
  s.prevPrev = y.prevPrev ∧ s.prev = y.prev ∧ s.merged = y.merged

theorem actualTripleEdge (hS : CleanStrip C r) (hd : 4 ≤ intLen C r)
    (h3 : v10ColState C r (intLen C r - 2) = .st3)
    (x : BState) (hx : Fits x.s (v10EffectiveState C r 3 (intLen C r - 4))) (hg : BGate x) :
    let k := intLen C r - 4
    ((after3 x).g,cleanParam C r k) ∈
      s3B_step x.k x.s x.ph x.dis x.lag x.prev x.l1 x.r1 (nextCol C r k) := by
  intro k
  have h3' : v10ColState C r (k + 2) = .st3 := by
    rwa [show k + 2 = intLen C r-2 by unfold k; omega]
  have hn : nextCol C r k = .st3 := by rw [nextCol,ite_eq_right (Nat.lt_irrefl _),h3']; rfl
  have hraw := (v10RawBranch_spec (n := k) hS (by unfold k; omega)).1
  rw [h3'] at hraw
  have hb : (v10RawBranch C r k).uS = false ∧ (v10RawBranch C r k).uR = false ∧
      (v10RawBranch C r k).closeNow = (v10RawBranch C r k).budget.exists ∧
      (v10RawBranch C r k).budget.value = (if (v10RawBranch C r k).budget.exists then 3 else 0) := by
    generalize v10RawBranch C r k = q at *
    unfold frozenBranches at hraw
    simp only [reduceCtorEq,↓reduceIte] at hraw
    split at hraw <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hraw
    · rcases hraw with rfl|rfl <;> exact ⟨rfl,rfl,rfl,rfl⟩
    · subst q; exact ⟨rfl,rfl,rfl,rfl⟩
  have he : cleanParam C r k = tripleParam x.s (v10RawBranch C r k).budget.exists := by
    obtain ⟨hu,hr,hc,hv⟩ := hb
    unfold cleanParam
    rw [ite_eq_right (Nat.lt_irrefl _),h3']
    simp only [frozenFinishBranch,hr,Bool.false_eq_true,↓reduceIte,FrozenBranch.params,
      hu,hc,hv,tripleParam,s3_rcpOf,hx.1,hx.2.1,hx.2.2]
    rfl
  rw [hn,he]
  apply tripleEdge x hg
  intro hm
  rw [hx.2.1,effectiveSlots]
  exact (rawTriple hS (by unfold k; omega) h3' hm).1
