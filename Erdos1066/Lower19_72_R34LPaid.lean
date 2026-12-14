module

public import Erdos1066.Lower19_72_R34LBoth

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

theorem separated (u : Setup C r false) (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    {n} (hs : n ∈ S) (h : Bang C r n) (hp : Separated C r) : routeA C r n := by
  have hd := u.hd
  obtain ⟨j,hj,h6,ha,hk,hl,hn⟩ := hp
  obtain ⟨hi,hbusy,hage⟩ := align u h hj h6 ha hk hl hn
  apply (paidRoute u h hi).mpr
  obtain ⟨⟨_,_,_,l,r',h1,h2,_,_,_,_,_,hh⟩,ht,_⟩ := h
  obtain ⟨k,hb,hn1,hn2,hn3,hbr⟩ := hh.resolve_left (fun e => ht e.1)
  clear hh
  have he : k = j := by
    by_contra e
    have h' := hn k (by have := hb.1; clear * - this; omega) e
    rw [actualBang u.hs hb] at h'
    contradiction
  subst k
  rcases hbr with ⟨_,_,hL,hR⟩|⟨sz,ctx,hz,hτ,_,hpost,_⟩
  · have hlabel : n = s3Cid l r' false false := by
      simp only [S,List.mem_cons,List.not_mem_nil,or_false] at hs
      clear * - hs h1 h2 hn1 hn2 hn3
      cases l <;> cases r' <;> simp [s3Cid] at h1 h2 ⊢ <;> omega
    have hpos : 0 < (v10RawState C r (intLen C r-3)).total :=
      hl.trans (v10RawState_total_mono u.hs (by clear * - hj; omega) (by clear * - hd; omega))
    have hnz : (v10RawState C r (intLen C r-3)).total ≠ 0 := by omega
    have hprev : (v10RawState C r (intLen C r-3)).prev = v10ColState C r (intLen C r-2) := by
      rw [v10RawState_prev,show intLen C r-3+1 = intLen C r-2 by clear * - hd; omega]
    have hr : (2 ≤ min 3 (↑(intLen C r-3-(j+1)) : ℤ)) ↔ j+3 ≤ intLen C r-3 := by clear * - hj; omega
    rw [hlabel,hL,hR]
    simp only [RawLabel,FrozenState.leftFree,FrozenState.rightFree,hbusy,hage,hprev,hnz,hr,
      show 2 ≤ intLen C r-2 by clear * - hd; omega,decide_true,decide_false,Bool.false_or,Bool.true_and]
    rw [Bool.and_comm]
  · exact (exclusive u.hs hT hb hk hl hz hτ hpost).elim

theorem bangOutside (u : Setup C r false) {n} (hs : n ∈ S) (h : Bang C r n)
    (ho : OuterPair C r) : n = RawLabel C r := by
  have hd := u.hd
  obtain ⟨⟨_,_,hno,l,r',hL,hR,_,hl,hr,_⟩,_,_,_,h3,h4,h5⟩ := h
  have limited (i : ℕ) (hi : i < intLen C r-2)
      (h2 : v10ColState C r (i+1) ≠ .st2) : (apexUpper C r i).card < 2 := by
    have h3 := mt (v10ColState_st3_iff u.hs (by omega : 1 ≤ i+1) (by omega)).mpr (hno i hi)
    have h2' := mt (v10ColState_st2_iff _).mpr h2
    have hh := v10Upper_card_le_three u.hs (by omega : 1 ≤ i+1) (by omega)
    rw [v10Upper_succ] at hh h3 h2'
    omega
  have hp : intLen C r-3+1 = intLen C r-2 := by omega
  have hl' := limited 0 (by omega) ho.1
  have hr' := limited (intLen C r-3) (by omega) (by rw [hp]; exact ho.2)
  have ha : ¬ (n = 359 ∨ n = 361) := fun e => (not_le.mpr hl') (hl (hL.mp e)).2.2
  have hb : ¬ (n = 357 ∨ n = 361) := fun e => (not_le.mpr hr') (hr (hR.mp e)).2.2.2
  have hn : n = 352 := by simp only [S,List.mem_cons,List.not_mem_nil,or_false] at hs; omega
  have hbusy : (v10RawState C r (intLen C r-3)).leftBusy = true := by
    by_contra he
    have h0 := v10RawState_leftBusy_mono u.hs (Nat.zero_le (intLen C r-3)) (by omega)
      (Bool.eq_false_iff.mpr he)
    simp [v10RawState,frozenInit,ho.1] at h0
  simp [RawLabel,FrozenState.leftFree,FrozenState.rightFree,hbusy,v10RawState_prev,hp,ho.2,s3Cid,hn]
