module

public import Erdos1066.Lower19_72_R35BTail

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
namespace B35
open Clean34 R33
open Erdos1066.Lower19_72.CertRuleNat
open Erdos1066.Lower19_72.OuterV6Classes
open Erdos1066.Lower19_72.GeomPentagon
noncomputable section
local notation "N" => intLen C r - 3
local notation "m" => bAnc C r
variable {n : ℕ}
local notation "X" => aux C r (bAnc C r)
local notation "y" => st C r (intLen C r - 3)
local notation "x" => aux C r (bAnc C r) (intLen C r - 3)

theorem subEnd (u : Setup C r true) (ht : intTEff C r < ((1200 : ℤ) : ℝ)*ddeg)
    (h : Anchored C r n) {sz} {ctx : SubStripCtx C r (m+2) sz} (hp : BPost C r sz ctx) :
    2 ≤ sz ∧ 4 ≤ (x).ph ∧
    ((ctx.subRawState (sz-1)).rightFree sz =
      ((y).prev == .st2 && decide (2 ≤ (ctx.subRawState (sz-1)).age))) := by
  obtain ⟨hz,he,hτ,hu,h1⟩ := hp
  have hs := subStrip_subConc_lt_of_disjoint_credit u.hs ht (anchorCredit h) le_rfl hτ
  have h2 : 2 ≤ sz := by
    by_contra hn
    rw [show sz-1 = 0 by omega,SubStripCtx.subRawState] at h1
    have hc := ctx.sub_colState_ne_st3 hs 0
    cases e : ctx.subColState 0 <;> first | exact (hc e).elim | rw [e] at h1; contradiction
  have hc : ctx.subColState (sz-1) = .st2 ↔ (y).prev = .st2 := by
    rw [endTwo u,ctx.sub_colState_st2_iff hs (by omega),hu,v10ColState_st2_iff]
    simp only [show m+2+(sz-1)+1 = intLen C r-2 by omega]
  refine ⟨h2,by rw [phase,ite_eq_right (by omega)];omega,?_⟩
  apply Bool.eq_iff_iff.mpr
  simp [FrozenState.rightFree,h2,h1,ctx.subRawState_prev,hc]

theorem rawEnd (u : Setup C r true) :
    (y).rightFree 2 = (v10RawState C r N).rightFree (intLen C r-2) := by
  have hd := u.hd
  obtain ⟨ha,_,hb,_⟩ := endRaw u
  apply Bool.eq_iff_iff.mpr
  simp [FrozenState.rightFree,ha,hb,endTwo u,v10RawState_prev,
    show 2 ≤ intLen C r-2 by omega,show N+1=intLen C r-2 by omega]

private theorem ageTest (a j : ℕ) :
    decide (2 ≤ min 3 ((a-(j+1) : ℕ) : ℤ)) = (min 3 (a-j) == 3) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,beq_iff_eq]
  have he : a-(j+1) = a-j-1 := by omega
  rw [he]
  generalize a-j = d
  omega

private theorem rawTag (u : Setup C r true) (ht : intTEff C r < ((1200 : ℤ) : ℝ)*ddeg)
    (h : Anchored C r n) (hl : bDisj C r = 0) :
    tag y x (decide (2 ≤ m) && (v10RawState C r N).leftFree (intLen C r-2))
      (decide (m+2 ≤ N) && (v10RawState C r N).rightFree (intLen C r-2)) =
    tag y x ((x).lb && !(y).leftBusy) ((x).ph ≥ 3 && (y).rightFree 2) := by
  have hd := u.hd
  have hm := (anc h).2.1
  have hp : (x).ph = min 4 (N+1-m) := by rw [phase,ite_eq_right (by omega)]
  have eq : decide ((x).ph ≥ 3) = decide (m+2 ≤ N) := by
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
  have hb := (anchored u ht h (show m ≤ N by omega)).2.1
  rw [hb,hl,(endRaw u).2.1,rawEnd u,eq,FrozenState.leftFree,decide_eq_true (by omega : 2 ≤ intLen C r-2)]
  simp only [beq_self_eq_true,↓reduceIte,Bool.and_true,Bool.true_and]

theorem finishLabel (u : Setup C r true) (ht : intTEff C r < ((1200 : ℤ) : ℝ)*ddeg)
    (h : Anchored C r n) : n ∈ labels y x := by
  classical
  have hm := (anc h).2.1
  have hph : (x).ph = min 4 (N+1-m) := by rw [phase,ite_eq_right (by omega)]
  have hne : (x).ph ≠ 0 := by omega
  obtain ⟨ha,hb,_⟩ := anchored u ht h (show m ≤ N by omega)
  obtain ⟨l,r',hf,he⟩ := h.2
  have hn := canonical u ht h he
  rw [labels,ite_eq_right (by simpa using hne : ¬ ((x).ph == 0) = true),ha]
  rcases hf with ⟨hl,rfl,rfl⟩|⟨hl,sz,ctx,hp,rfl,rfl⟩|⟨hl,hno,h3,rfl,rfl⟩
  · rw [ite_eq_left (by simp;omega : (bDisj C r != 0) = true)]
    apply List.mem_singleton.mpr
    rw [hn,hb,ite_eq_right (by simpa using (show bDisj C r ≠ 0 by omega) : ¬ (bDisj C r == 0) = true)]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not,
      bne_iff_ne,beq_iff_eq,endTwo u,ne_eq,endPrev u]
    rw [show ((x).ph ≥ 3) ↔ m+2 ≤ N by omega]
    tauto
  · obtain ⟨hz,h4,hf⟩ := subEnd u ht h hp
    have he : ((x).first && (x).lb) = (decide (2 ≤ m) && decide (v10ColState C r 1 = .st2)) := by
      rw [firstCol,hb,hl];simp [Bool.and_comm]
    rw [hl,ite_eq_right (by decide : ¬ ((0:ℕ) != 0) = true),he]
    by_cases h0 : (x).tail = 0
    · rw [ite_eq_right (by simp [h0] : ¬ ((x).tail != 0) = true),ite_eq_left h4]
      apply List.mem_append_right
      rw [hn,hf]
      cases e : ((y).prev == .st2) <;> cases decide (2 ≤ (ctx.subRawState (sz-1)).age) <;> simp
    rw [ite_eq_left (by simpa using h0 : ((x).tail != 0) = true)]
    obtain ⟨k,hk,hk',hp',heq⟩ := someTail h0
    have hg := (postAge u ht h hk' hk hp' ctx hp.2.1 hp.2.2.1 hp.2.2.2.1).2
    apply List.mem_singleton.mpr
    rw [hn,hf,hg,heq,ageTest]
  · have h0 : (x).tail = 0 := by
      by_contra hx
      obtain ⟨k,hk,hk',hp,_⟩ := someTail hx
      exact hno (postExists u ht h hk' hk hp)
    have he : (y).total = 3 := (endRaw u).1.trans h3
    rw [hl,ite_eq_right (by decide : ¬ ((0:ℕ) != 0) = true),
      ite_eq_right (by simp [h0] : ¬ ((x).tail != 0) = true),ite_eq_left (beq_iff_eq.mpr he)]
    apply List.mem_append_left
    apply List.mem_singleton.mpr
    exact hn.trans (rawTag u ht h hl)
