module

public import Erdos1066.Lower19_72_R35AThree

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

theorem twoEnd (u : Setup C r false) {n} (h : Bang C r n) :
    (st C r (intLen C r-3)).total = 2 := by
  have hd := u.hd
  obtain ⟨j,hj,_⟩ := h.2.2
  have hj' := hj.1
  have hl := v10RawState_total_mono u.hs (show j+1 ≤ intLen C r-3 by omega) (by omega)
  have h6 := actualBang u.hs hj
  rw [br60] at h6
  have hy : 2 ≤ (v10RawState C r (j+1)).total := by
    change 2 ≤ (frozenAdvance (v10RawState C r j) (j+2) (v10ColState C r (j+2)) (v10RawBranch C r j)).total
    simp only [frozenAdvance,FrozenState.total,runDefect,hj.2.2.1,h6,Bool.or_true,
      reduceCtorEq,↓reduceIte]
    omega
  exact Nat.le_antisymm (upper u h le_rfl) (by rw [(endRaw u).1]; exact hy.trans hl)

theorem multiOn (u : Setup C r false) {i} (hi : i < intLen C r-2)
    (hh : 2 ≤ (apexUpper C r i).card) : v10ColState C r (i+1) = .st2 := by
  have h3 := mt (v10ColState_st3_iff u.hs (by omega : 1 ≤ i+1) (by omega)).mpr (u.ha rfl i hi)
  have hx := v10Upper_card_le_three u.hs (by omega : 1 ≤ i+1) (by omega)
  rw [v10ColState_st2_iff,v10Upper_succ]
  rw [v10Upper_succ] at h3 hx
  omega

theorem marked {j k n} (hj : j < k)
    (hn : n = 352 ∨ n ≥ 357)
    (he : (br C r j).set60 = true)
    (h7 : n = 357 → 2 ≤ j → (st C r j).leftBusy = true) :
    (aux C r n k).bang = true := by
  have hh : (n == 352 || decide (n ≥ 357)) = true := by simpa using hn
  have hh' : (n != 357 || decide (min 4 j < 2) || (st C r j).leftBusy) = true := by
    by_cases h : n = 357
    · by_cases h' : 2 ≤ j
      · simp [h7 h h']
      · simp [show min 4 j < 2 by omega]
    simp [h]
  induction hj with
  | refl =>
    rw [aux]
    simp only [go,hh,he,hh',Bool.true_and,Bool.or_true]
  | step _ ih =>
    rw [aux]
    simp only [go,hh,ih,Bool.true_or,Bool.true_and]

theorem bangEnd (u : Setup C r false) {n} (hs : n ∈ S) (h : Bang C r n) : End C r n := by
  have hd := u.hd
  have ht := twoEnd u h
  obtain ⟨⟨_,_,_,l,r',hl,hr,_,hlf,hrf,_,_,casesA⟩,hn,_⟩ := h
  obtain ⟨j,hj,h3,h4,h5,hbr⟩ := casesA.resolve_left (fun e => hn e.1)
  have hj' : j < intLen C r-3 := by have := hj.1; omega
  have hs' : n = 352 ∨ n ≥ 357 := by
    clear * - hs h3 h4 h5
    simp only [S,List.mem_cons,List.not_mem_nil,or_false] at hs; omega
  have hflag : n = 357 → 2 ≤ j → (st C r j).leftBusy = true := by
    intro h7 h2
    have hl' : l = false := Bool.eq_false_iff.mpr (fun e => by have := hl.mpr e; omega)
    rw [priorBusy hj']
    apply Bool.eq_true_of_not_eq_false
    intro hx
    rcases hbr with ⟨_,_,hL,_⟩|⟨sz,ctx,_,_,_,_,hL,_⟩
    · rw [v10RawState_leftBusy_mono u.hs (by omega : j-2 ≤ j) (by omega) hx] at hL
      rw [hl'] at hL; contradiction
    · have h0 := v10RawState_leftBusy_mono u.hs (Nat.zero_le j) (by omega) hx
      have h1 : v10ColState C r 1 = .st2 := by
        by_contra he; simp [v10RawState,frozenInit,he] at h0
      simp [hl',h1,h2] at hL
  have hm := marked hj' hs' (actualBang u.hs hj) hflag
  have hf : (n == 359 || n == 361) = true → (aux C r n (intLen C r-3)).first = true := by
    intro he
    simp only [Bool.or_eq_true,beq_iff_eq] at he
    have h0 := multiOn u (i := 0) (by omega) (hlf (hl.mp he)).2.2
    rw [first u (by omega) (by omega) (by omega),h0]; rfl
  have hlast : (n == 357 || n == 361) = true → (st C r (intLen C r-3)).prev = .st2 := by
    intro he
    simp only [Bool.or_eq_true,beq_iff_eq] at he
    have h0 := multiOn u (i := intLen C r-3) (by omega) (hrf (hr.mp he)).2.2.2
    rw [show intLen C r-3+1 = intLen C r-2 by omega] at h0
    rw [(endRaw u).2.2.2,h0]; rfl
  have hhi : (n == 352 || decide (n ≥ 357)) = true := by simpa using hs'
  apply Bool.or_eq_true_iff.mpr
  right
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_,?_⟩,?_⟩
  · simp only [ht,hhi,hm,beq_self_eq_true,Bool.and_self]
  · cases he : (n == 359 || n == 361)
    · rfl
    · exact hf he
  · cases he : (n == 357 || n == 361)
    · rfl
    · simp [hlast he]
