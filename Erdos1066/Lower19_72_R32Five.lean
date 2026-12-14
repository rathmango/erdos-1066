module

public import Erdos1066.Lower19_72_R32Two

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


def Duo (e b f : V10ColState) (p t : RunColParams) : Prop :=
  ∃ y : BState, y.ok ∧ BLink (initB e) y p b ∧
    (Finish y t f ∨ (f = .st3 ∧ y.s.prevPrev = e ∧ y.s.prev = b ∧ y.s.merged = p.tEx ∧
      BGate y ∧ s3CidIdx 352 = (after3 y).idx))

theorem pairDuo (t : RunColParams) (m : Bool) :
    Duo .st2 .st2 .st3 (pairP m) t := by
  refine ⟨firstTwo m,?_,firstTwoEdge m,Or.inr ⟨rfl,rfl,rfl,rfl,⟨Or.inl rfl,rfl⟩,?_⟩⟩
  · exact ⟨rfl,by exact (by decide : 1 ≤ (4:ℕ)),Or.inl rfl,Nat.zero_le _,Nat.zero_le _,
      Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  · cases m <;> rfl

theorem formsDuo (a b c : V10ColState) (q u : FrozenBranch) (h : fiveForms a b c q u) :
    Duo (effectiveFirst a) b (effectiveLast c) (firstP a b q) (lastP a b c q u) := by
  dsimp only [fiveForms] at h
  rcases h with ⟨rfl,hp,h⟩|⟨rfl,rfl,rfl,hp⟩|⟨rfl,rfl,rfl,hp,hq⟩
  · rw [hp]
    let e := effectiveFirst a
    refine ⟨after3 (initB e),after3_ok _ (initOK e) (initGate e).2,firstTripleEdge e,?_⟩
    rcases h with ⟨rfl,ha⟩|⟨hc,ht⟩
    · refine Or.inr ⟨rfl,rfl,rfl,rfl,?_,?_⟩
      · unfold e; cases a <;> first | contradiction | exact ⟨Or.inr rfl,rfl⟩
      · unfold e; cases a <;> rfl
    left
    rcases ht with ht|⟨hf,ht⟩
    · rw [ht]; exact followTriple _ _ (r30_effectiveLast_ne_st3 hc) false (by simp)
    · rw [ht]; exact followTriple _ _ (r30_effectiveLast_ne_st3 hc) true (fun _ => hf)
  · rcases hp with hp|hp <;> rw [hp] <;> exact pairDuo _ _
  · rw [hp]
    refine ⟨switched,switchedStart.1,switchedStart.2,Or.inl ?_⟩
    rcases hq with hq|hq <;> rw [hq] <;> exact switchedEnd _

theorem duoRoute (hs : CleanStrip C r) (hd : intLen C r = 5) (h :
    Duo (effectiveFirst (v10ColState C r 1)) (v10ColState C r 2)
      (effectiveLast (v10ColState C r 3)) (cleanParam C r 0) (cleanParam C r 1)) :
    routeB C r 352 := by
  let e := effectiveFirst (v10ColState C r 1)
  obtain ⟨y,hy,he,hy'⟩ := h
  have h0 : nextCol C r 0 = v10ColState C r 2 := by rw [nextCol,hd,ite_eq_left (by decide)]
  have h1 : nextCol C r 1 = effectiveLast (v10ColState C r 3) := by rw [nextCol,hd,ite_eq_right (by decide)]
  rcases hy' with ⟨z,hz,ht,hk,ha,hi⟩|⟨hc,hpp,hp,hm,hg,hi⟩
  · let x := fun k : ℕ => if k = 0 then initB e else if k = 1 then y else z
    unfold routeB
    rw [hd]
    refine ⟨x,rfl,?_,?_,hk,ha,hi⟩
    · intro k _
      dsimp only [x]; split_ifs <;> first | exact initOK e | exact hy | exact hz
    · intro k hk
      have h : k = 0 ∨ k = 1 := by omega
      rcases h with rfl|rfl
      · rw [h0]; exact he
      · rw [h1]; exact ht
  · have h3 : v10ColState C r (intLen C r - 2) = .st3 := by
      rw [hd]
      by_contra hn
      exact r30_effectiveLast_ne_st3 hn hc
    apply closeB hs (by omega) h3
    let x := fun k : ℕ => if k = 0 then initB e else y
    unfold lastB
    rw [hd]
    refine ⟨x,?_,?_,hg,hi⟩
    · unfold prefixB
      rw [hd]
      refine ⟨rfl,?_,?_⟩
      · intro k _
        dsimp only [x]; split <;> first | exact initOK e | exact hy
      · intro k hk
        rw [show k = 0 by omega,h0]
        exact he
    · obtain ⟨hs1,hs2,hs3⟩ := priorFields (C := C) (r := r) 0
      change Fits y.s (v10EffectiveState C r 3 1)
      have ht : (cleanParam C r 0).tEx = (v10RawBranch C r 0).budget.exists := by
        rw [cleanParam,hd,ite_eq_left (by decide)]; rfl
      exact ⟨hpp.trans hs1.symm,hp.trans hs2.symm,hm.trans (ht.trans hs3.symm)⟩

theorem fiveRoute {n : ℕ} (h : Anchored C r n) (hd : intLen C r = 5)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg) (hi : ¬ Interior C r) :
    routeB C r n := by
  obtain ⟨hn,hf⟩ := fiveShape h hd hT
  rw [hn]
  apply duoRoute h.1.1 hd
  have hp : cleanParam C r 0 = firstP (v10ColState C r 1) (v10ColState C r 2) (v10RawBranch C r 0) := by
    rw [cleanParam,hd,ite_eq_left (by decide)]; rfl
  have ht : cleanParam C r 1 = lastP (v10ColState C r 1) (v10ColState C r 2)
      (v10ColState C r 3) (v10RawBranch C r 0) (v10RawBranch C r 1) := by
    rw [cleanParam,hd,ite_eq_right (by decide)]; rfl
  rw [hp,ht]
  exact formsDuo _ _ _ _ _ (hf hi)
