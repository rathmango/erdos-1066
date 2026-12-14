module

public import Erdos1066.Lower19_72_R32Triple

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


private theorem oneColumn {off sz : ℕ} {ctx : SubStripCtx C r off sz}
    (h : (ctx.subRawState (sz - 1)).total = 1) : 2 ≤ sz := by
  by_contra hn
  rw [Nat.sub_eq_zero_of_le (by omega),SubStripCtx.subRawState] at h
  cases hx : ctx.subColState 0 <;> rw [hx] at h <;> contradiction

theorem bangLength {n : ℕ} (h : Bang C r n) : 7 ≤ intLen C r := by
  obtain ⟨⟨_,hd,hn,_,_,_,_,_,_,_,_,_,hb⟩,ht,_⟩ := h
  obtain ⟨k,hk,_,_,_,hh⟩ := hb.resolve_left (fun h => ht h.1)
  rcases hh with ⟨ha,hb,_⟩|⟨sz,ctx,_,_,_,hc,_⟩
  · have := hk.1
    by_contra h
    rw [show k - 2 = 0 by omega,v10RawState] at hb
    have h0 : v10ColState C r 1 ≠ .st3 := hn 0 (by omega)
    cases he : v10ColState C r 1 <;> rw [he] at hb <;> first | exact h0 he | contradiction
  · have := ctx.hM
    have := oneColumn hc
    omega

private theorem oneShape (a b : V10ColState) :
    (frozenBranches (frozenInit a) 2 b).all (fun q =>
      !( (frozenAdvance (frozenInit a) 2 b q).total == 3 ) ||
      (a == .st3 && b == .st3 && !q.budget.exists && !q.uS && !q.uR && !q.closeNow)) = true := by
  cases a <;> cases b <;> decide

theorem fourShape (hS : CleanStrip C r) (hd : intLen C r = 4)
    (ht : (v10RawState C r (intLen C r-3)).total = 3) :
    v10ColState C r 1 = .st3 ∧ v10ColState C r 2 = .st3 ∧
    (v10RawBranch C r 0).budget = .absent ∧ (v10RawBranch C r 0).uS = false ∧
    (v10RawBranch C r 0).uR = false ∧ (v10RawBranch C r 0).closeNow = false := by
  rw [hd] at ht
  change (frozenAdvance (frozenInit (v10ColState C r 1)) 2 (v10ColState C r 2) (v10RawBranch C r 0)).total = 3 at ht
  have h := List.all_eq_true.mp (oneShape (v10ColState C r 1) (v10ColState C r 2))
    _ (v10RawBranch_spec (n := 0) hS (by omega)).1
  simp only [ht,beq_self_eq_true,Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨ha,hb⟩,he⟩,hs⟩,hr⟩,hc⟩ := h
  refine ⟨ha,hb,?_,hs,hr,hc⟩
  cases hy : (v10RawBranch C r 0).budget <;> rw [hy] at he <;> contradiction

theorem threeLength {n : ℕ} (h : Three C r n) : 5 ≤ intLen C r := by
  by_contra hn
  obtain ⟨⟨hs,hd,hno,_⟩,ht,_⟩ := h
  by_cases hd' : intLen C r ≤ 3
  · exact smallRaw hd' ht
  exact hno 0 (by omega) (fourShape hs (by omega) ht).1

theorem fourLabel {n : ℕ} (h : Anchored C r n) (hd : intLen C r = 4) :
    n = 352 ∧ (v10RawState C r (intLen C r-3)).total = 3 := by
  obtain ⟨ha,lf,rf,hfl,he⟩ := h
  obtain ⟨m,hm,h3⟩ := has3 ha
  have hb : bM1 C r ≤ 1 := by
    classical
    have hh : ∃ m, m < intLen C r - 2 ∧ v10ColState C r (m+1) = .st3 := ⟨m,hm,h3⟩
    rw [bM1,dite_eq_left hh]
    have := Nat.find_spec hh
    omega
  have hpr : bPrev C r = 0 := by
    unfold bPrev
    split
    · have hn : v10ColState C r 1 ≠ .st3 := fun h => by
        have := bFirst (by omega) h
        omega
      rw [Nat.sub_eq_zero_of_le hb,v10RawState]
      cases hx : v10ColState C r 1 <;> first | rfl | exact absurd hx hn
    · rfl
  have hl : bLag C r = 0 := by simp [bLag,show ¬ 2 ≤ bM1 C r by omega]
  have hdis : bDisj C r = 0 := by simp [bDisj,hpr,hl]
  have hanc : bAnc C r ≤ 1 := by simp [bAnc,bReanc,hpr,hl,hb]
  rcases hfl with ⟨hh,_⟩|⟨_,sz,ctx,⟨hh,hj,_⟩,_⟩|⟨_,_,ht,hf,hg⟩
  · omega
  · omega
  refine ⟨?_,ht⟩
  simp [he,s3Cid,hf,hg,hd,show ¬ 2 ≤ bAnc C r by omega,
    show ¬ 4 ≤ bAnc C r by omega]



theorem fourRoute {n : ℕ} (h : Anchored C r n) (hd : intLen C r = 4) :
    routeB C r n := by
  obtain ⟨rfln,ht⟩ := fourLabel h hd
  obtain ⟨h1,h2,hb,hs,hr,hc⟩ := fourShape h.1.1 hd ht
  let z := initB .st3
  let x := fun k : ℕ => if k = 0 then z else after3 z
  have h0 : z.ok := by
    refine ⟨rfl,Nat.zero_le _,Or.inr (Or.inl rfl),Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  have hstep : ((after3 z).g,cleanParam C r 0) ∈
      s3B_step z.k z.s z.ph z.dis z.lag z.prev z.l1 z.r1 (nextCol C r 0) := by
    have hp : cleanParam C r 0 = s3_rcpOf .st0 .st3 .st3 false false false false 0 1 false := by
      simp only [cleanParam,hd,show 4-4 = (0:ℕ) by decide,ite_eq_right (Nat.lt_irrefl _),
        v10EffectiveState,v10EffectiveRawState,v10RawState,h1,show 0+2 = (2:ℕ) by rfl,h2,
        frozenFinishBranch,hr,Bool.false_eq_true,↓reduceIte,FrozenBranch.params,hb,hs,hc]
      rfl
    have hn : nextCol C r 0 = .st3 := by
      rw [nextCol,hd,ite_eq_right (by decide),h2]
      rfl
    rw [hn,hp]
    exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  unfold routeB
  rw [hd]
  refine ⟨x,?_,?_,?_,?_,?_,?_⟩
  · rw [h1]; rfl
  · intro k hk
    dsimp only [x]
    split
    · exact h0
    · exact after3_ok z h0 rfl
  · intro k hk
    rw [show k = 0 by omega]
    exact hstep
  · exact le_rfl
  · exact Or.inr (Or.inr (Or.inl rfl))
  · rw [rfln]; rfl
