module

public import Erdos1066.Lower19_72_R35BTransfer
public import Erdos1066.Lower19_72_R35BGeom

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
theorem phase (k : ℕ) : (X k).ph = if k < m then 0 else min 4 (k+1-m) := by
  induction k with
  | zero =>
    rw [aux,initAux]
    simp only [decide_eq_true_eq]
    split_ifs <;> omega
  | succ k ih =>
    rw [aux,go]
    simp only [ih,decide_eq_true_eq,beq_iff_eq]
    split_ifs <;> (try dsimp only) <;> omega

theorem firstCol (k : ℕ) : (X k).first = decide (v10ColState C r 1 = .st2) := by
  induction k with
  | zero => rw [aux,initAux,beginCol]; cases v10ColState C r 1 <;> rfl
  | succ k ih => rw [aux,go]; split_ifs <;> exact ih

theorem pre {k} (hk : k < m) :
    (X k).lag = (if k=0 then 0 else min 2 (st C r (k-1)).total) ∧
    (X k).lb = (if k=0 then false else !(st C r (k-1)).leftBusy) ∧
    ((X k).l = true ↔ 2 ≤ k ∧ Hit C r 1) := by
  induction k with
  | zero => simp [aux,initAux]
  | succ k ih =>
    have h := (ih (by omega)).2.2
    rw [aux,go]
    simp only [decide_eq_true_eq,show m ≠ k+1 by omega,phase,ite_eq_left (show k < m by omega),
      beq_self_eq_true,↓reduceIte,Nat.succ_ne_zero,Nat.add_sub_cancel,Bool.or_eq_true,Bool.and_eq_true,
      beq_iff_eq,h,true_and]
    rcases (show k = 0 ∨ k = 1 ∨ k ≥ 2 by omega) with rfl|rfl|h2
    · simp
    · simp [Hit]
    · simp [show min 4 k ≠ 1 by omega,show 2 ≤ k+1 by omega,h2]

theorem into (u : Setup C r true) (ht : intTEff C r < ((1200 : ℤ) : ℝ)*ddeg)
    (h : Anchored C r n) {k} (hk : m = k+1) :
    (X k).lag = bDisj C r ∧ (X k).lag ≤ 1 ∧
    (2 ≤ m → (X k).lb = !(v10RawState C r (m-2)).leftBusy) := by
  obtain ⟨_,hm,h3,hd⟩ := anc h
  obtain ⟨ha,hb,_⟩ := pre (show k < m by omega)
  by_cases hz : k = 0
  · rw [ha,ite_eq_left hz,hd,ite_eq_right (by omega)]
    exact ⟨rfl,by decide,by omega⟩
  have hle : k-1 < N := by omega
  have hu := tripleGate u.hs ht (by omega) h3 (k := k-1) (by omega)
  rw [ha,hb,ite_eq_right hz,ite_eq_right hz,priorTotal u hle,priorBusy hle,hd,
    ite_eq_left (by omega : 2 ≤ m),show m-2=k-1 by omega]
  exact ⟨by omega,by omega,fun _ => rfl⟩

theorem anchored (u : Setup C r true) (ht : intTEff C r < ((1200 : ℤ) : ℝ)*ddeg)
    (h : Anchored C r n) {k} (hk : m ≤ k) :
    (X k).lag = bDisj C r ∧
    (X k).lb = (decide (2 ≤ m) && if bDisj C r == 0 then true else !(v10RawState C r (m-2)).leftBusy) ∧
    ((X k).l = true ↔ 4 ≤ m ∧ Hit C r 1) := by
  induction hk with
  | refl =>
    cases he : bAnc C r with
    | zero =>
      have hd := (anc h).2.2.2
      rw [he] at hd
      simp [aux,initAux,hd]
    | succ j =>
      have hp := pre (show j < m by omega)
      obtain ⟨hl,_,hb⟩ := into u ht h he
      rw [aux,go]
      rw [he] at hl hb hp
      simp only [decide_true,↓reduceIte,hl,Bool.and_eq_true,decide_eq_true_eq,hp.2.2,true_and]
      refine ⟨?_,?_⟩
      swap
      · simp only [ge_iff_le]
        constructor
        · rintro ⟨⟨_,hx⟩,ha⟩; exact ⟨by omega,hx⟩
        · rintro ⟨ha,hx⟩; exact ⟨⟨by omega,hx⟩,by omega⟩
      split
      · simp [show (2 ≤ j+1) ↔ j ≥ 1 by omega]
      · have hd := (anc h).2.2.2
        rw [he] at hd
        have h2 : 2 ≤ j+1 := by split at hd <;> simp_all
        simp [h2,hb h2]
  | @step j hj ih =>
    have hj0 : m ≤ j := hj
    have hp : (X j).ph ≠ 0 := by rw [phase,ite_eq_right (by omega)]; omega
    rw [aux,go]
    simp only [decide_eq_true_eq,show m ≠ j+1 by omega,beq_iff_eq,hp,↓reduceIte]
    simpa only [beq_iff_eq] using ih

theorem legal (u : Setup C r true) (ht : intTEff C r < ((1200 : ℤ) : ℝ)*ddeg)
    (h : Anchored C r n) : Legal C r m := by
  obtain ⟨hm,_,h3,_⟩ := anc h
  constructor
  · intro he; rw [he] at h3; rw [beginCol,h3]; rfl
  intro k hk
  by_cases he : m = k+1
  · have hd := (into u ht h he).2.1
    rw [he] at h3
    have hc := (tripleAt k).mpr h3
    have hf : (X k).ph = 0 := by rw [phase,ite_eq_left (by omega)]
    rw [allow,decide_eq_true he,ite_eq_left rfl]
    simp [hf,hc,hd]
  have hf : 2 ≤ (X k).ph → nextCol C r k ≠ .st3 := by
    intro hph hc
    have ha := tripleAdjacent u.hs ht («m» := k+1) (by omega) ((tripleAt k).mp hc)
    rw [phase] at hph; split at hph <;> omega
  have hfar : 3 ≤ (X k).ph → m+2 ≤ k := by
    rw [phase]; split <;> omega
  have h6 : 3 ≤ (X k).ph → (br C r k).set60 ≠ true := by
    intro hh; rw [noPost60 u ht h hk (by have := hfar hh; omega) (hf (by omega))]; decide
  have h0 : 3 ≤ (X k).ph → Hit C r k → (X k).lag = 0 := by
    intro hh hp
    have ha := hfar hh
    exact (anchored u ht h (by omega : m ≤ k)).1.trans (postFree u ht h hk ha hp)
  simp only [allow,decide_eq_true_eq,he,↓reduceIte,Bool.and_eq_true,Bool.not_eq_true',
    Bool.eq_false_iff]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro a
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at a
    exact hf a.1 a.2
  · intro a
    simp only [Bool.and_eq_true,decide_eq_true_eq] at a
    exact h6 a.1 a.2
  · intro a
    simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at a
    exact a.2 (h0 a.1.1 a.1.2)
