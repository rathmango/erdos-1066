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


open Erdos1066.Lower19_72.OuterV6Classes

theorem tripleCreditLimit (hS : CleanStrip C r)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    {m : ℕ} (hd : m+3 ≤ intLen C r) (h3 : v10ColState C r (m+1) = .st3)
    {a b : ℕ} (hab : a + b ≤ m) (h : IntCreditV9 C r a b (600 * ddeg)) : False := by
  have ht : IntCreditV9 C r m 2 (600 * ddeg) :=
    IntCreditV9.col3 (col3At_of_st3 hS hd h3) (by omega)
  have hu := IntCreditV9.union_disjoint h ht hab
  have hc := concCredit_le_cleanConc hu.choose_spec.2
  rw [cleanStrip_cleanConc_eq (cleanStrip_family hS (by omega))] at hc
  push_cast at hT
  linarith

theorem tripleGate (hS : CleanStrip C r)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    {m : ℕ} (hd : m+3 ≤ intLen C r) (h3 : v10ColState C r (m+1) = .st3)
    {k : ℕ} (hk : k + 2 ≤ m) : (v10RawState C r k).total ≤ 1 := by
  by_contra! hn
  have hpre := IntCreditV9.mono_val (v10_raw_prefix_credit hS (n := k) (by omega))
    (c' := 600 * ddeg) (by
      have h2 : (2 : ℝ) ≤ ((v10RawState C r k).total : ℝ) := by exact_mod_cast (by omega : 2 ≤ (v10RawState C r k).total)
      linarith [mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ 300 * ddeg by positivity)])
  exact tripleCreditLimit hS hT hd h3 (by split_ifs <;> omega) hpre

theorem tripleAdjacent (hS : CleanStrip C r)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    {m : ℕ} (hd : m+3 ≤ intLen C r) (h3 : v10ColState C r (m+1) = .st3) :
    m ≤ bM1 C r + 1 := by
  classical
  have h : ∃ i, i < intLen C r - 2 ∧ v10ColState C r (i+1) = .st3 := ⟨m,by omega,h3⟩
  rw [bM1,dite_eq_left h]
  obtain ⟨hi,hi3⟩ := Nat.find_spec h
  by_contra hn
  have hfirst : IntCreditV9 C r (Nat.find h) 2 (600 * ddeg) :=
    IntCreditV9.col3 (col3At_of_st3 hS (by omega) hi3) (by omega)
  exact tripleCreditLimit hS hT hd h3 (by omega) hfirst

open Classical in
theorem finalIndex {n : ℕ} (h : Anchored C r n)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hd : 4 ≤ intLen C r) (h3 : v10ColState C r (intLen C r - 2) = .st3) :
    ∃ lf, BStarFlanks C r lf false ∧
      n = s3Cid lf false (decide (4 ≤ bAnc C r ∧ L1TauAt C r)) false := by
  classical
  have h3' : v10ColState C r (intLen C r - 3 + 1) = .st3 := by
    rwa [show intLen C r - 3 + 1 = intLen C r-2 by omega]
  have ha := tripleAdjacent h.1.1 hT (by omega) h3'
  have hb : intLen C r - 4 ≤ bAnc C r := by unfold bAnc; split <;> omega
  obtain ⟨_,lf,rf,hf,he⟩ := h
  have hr : rf = false := by
    rcases hf with ⟨_,_,hr⟩|⟨_,sz,ctx,⟨hh,hj,_⟩,_⟩|⟨_,_,_,_,hr⟩
    · simp [hr,show ¬ bAnc C r + 2 ≤ intLen C r - 3 by omega]
    · omega
    · simp [hr,show ¬ bAnc C r + 2 ≤ intLen C r - 3 by omega]
  subst rf
  refine ⟨lf,hf,?_⟩
  simpa [show ¬ bAnc C r + 2 ≤ intLen C r - 5 by omega] using he
