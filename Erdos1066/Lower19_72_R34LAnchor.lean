module

public import Erdos1066.Lower19_72_R34LRight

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
open Erdos1066.Lower19_72.OuterV6Classes
def ageLag (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : ℕ → ℕ
 | 0 => 0
 | k+1 => min 2 (st C r k).total

theorem earliest {n} (h : Anchored C r n) :
    bM1 C r < intLen C r - 2 ∧ v10ColState C r (bM1 C r+1) = .st3 ∧
    ∀ i < bM1 C r, v10ColState C r (i+1) ≠ .st3 := by
  classical
  have he := has3 h.1
  rw [bM1,dite_eq_left he]
  obtain ⟨a,b⟩ := Nat.find_spec he
  exact ⟨a,b,fun i hi hi3 => Nat.find_min he hi ⟨by omega,hi3⟩⟩

theorem lagOk (u : Setup C r true) (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    {k : ℕ} (hk : k < intLen C r-3) (h3 : v10ColState C r (k+2) = .st3) :
    ageLag C r k ≤ 1 := by
  cases k with
  | zero => exact Nat.zero_le _
  | succ k =>
    have hx := tripleGate (m := k+2) u.hs hT (by omega) h3 (k := k) le_rfl
    have ht := (v10_effective_raw_budget u.hs (n := k) (by omega)).trans u.hh
    rw [ageLag,st,ite_eq_left (by omega),v10EffectiveState,frozenNormalize_total _ _ ht,v10_effective_raw_total]
    exact le_trans (min_le_right ..) hx

theorem tripleAt (k : ℕ) : nextCol C r k = .st3 ↔ v10ColState C r (k+2) = .st3 := by
  unfold nextCol; split
  · rfl
  · cases v10ColState C r (k+2) <;> decide

theorem noPost60 (u : Setup C r true) (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg) {n} (h : Anchored C r n)
    {k : ℕ} (hk : k < intLen C r-3) (hm : bM1 C r+2 ≤ k) (hc : nextCol C r k ≠ .st3) :
    (br C r k).set60 = false := by
  rw [br60]
  apply Bool.eq_false_iff.mpr
  intro h6
  have hb := set60_isTwoBang u.hs (by omega : k+4 ≤ intLen C r)
    (mt (tripleAt k).mpr hc) h6
  obtain ⟨h1,h2,_⟩ := earliest h
  have ht : IntCreditV9 C r (bM1 C r) 2 (600 * ddeg) :=
    IntCreditV9.col3 (col3At_of_st3 u.hs (by omega) h2) (by omega)
  have hu := IntCreditV9.union_disjoint ht (isTwoBangStep_intCredit u.hs (intTEff_le_five_pi_div_six hT) hb) hm
  have hcl := concCredit_le_cleanConc hu.choose_spec.2
  rw [cleanStrip_cleanConc_eq (cleanStrip_family u.hs (by omega))] at hcl
  push_cast at hT
  linarith

def RiskAt (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (i : ℕ) :=
  bM1 C r + 2 ≤ i ∧ Risk (st C r i) (nextCol C r i) (br C r i)

def RI (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (i : ℕ) (x : Right) :=
  Inv x i (bM1 C r) (ageLag C r i) (st C r i) (v10ColState C r 1 ≠ .st2)

theorem startInv (u : Setup C r true) {n} (h : Anchored C r n) :
    RI C r 0 (startR (beginCol C r)) := by
  have hd := u.hd
  obtain ⟨_,hm,_⟩ := earliest h
  unfold RI
  rw [initialState u.hs hd u.hh]
  refine ⟨?_,?_,fun e => by omega,fun e => by omega,by exact Nat.zero_le _,?_,
    fun _ => (by decide : (0:ℕ) ≠ 2),fun e => by contradiction⟩
  · intro e
    have hn : v10ColState C r 1 ≠ .st3 := fun he => by have := bFirst (by omega) he; omega
    unfold beginCol
    cases hh : v10ColState C r 1 <;> first | exact (hn hh).elim | exact ⟨rfl,rfl,rfl⟩
  · intro e
    rw [← e] at hm
    unfold beginCol
    rw [hm]
    exact ⟨rfl,rfl⟩
  · intro hn
    unfold beginCol
    cases hh : v10ColState C r 1 <;> first | exact (hn hh).elim | exact ⟨rfl,rfl⟩

theorem anchorStep (u : Setup C r true) (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    {n} (h : Anchored C r n) {k : ℕ} {x : Right} (hk : k < intLen C r-3)
    (hx : RI C r k x) (hn : ¬ RiskAt C r k) :
    ∃ z, nextR (min 4 k) x (st C r k) (nextCol C r k) (br C r k) (st C r (k+1)) = some z ∧
      RI C r (k+1) z := by
  have ht := transition u.hs u.hh hk
  have hf := earliest h
  by_cases hc : nextCol C r k = .st3
  · have h3 := (tripleAt k).mp hc
    have hl := lagOk u hT hk h3
    have ha := tripleAdjacent (m := k+1) u.hs hT (by omega) h3
    have he : ¬ k+1 < bM1 C r := fun hlt => hf.2.2 _ hlt h3
    rw [hc]
    rcases (show k+1 = bM1 C r ∨ k = bM1 C r by omega) with hm | hm
    · exact firstR hx hm hl _ _
    · exact secondR hx hm hl _ _
  by_cases hm : k+1 < bM1 C r
  · exact beforeR hx hm hc (frozenTransition_busy ht) _
  have hm' : bM1 C r ≤ k := by
    by_contra e
    have hh := hf.2.1
    rw [show bM1 C r = k+1 by omega] at hh
    exact hc ((tripleAt k).mpr hh)
  by_cases hph : x.ph = 1 ∨ x.ph = 10 ∨ x.ph = 2
  · exact followR hx hm' hc _ _ hph
  have hf' : bM1 C r + 2 ≤ k := by
    unfold RI at hx
    by_contra e
    rcases (show k = bM1 C r ∨ k = bM1 C r+1 by omega) with hh|hh
    · exact hph (.inl (hx.first hh).1)
    · have := hx.near hh; omega
  exact farR hx hf' hc (frozenTransition_prev ht) (noPost60 u hT h hk hf' hc) (fun e => hn ⟨hf',e⟩) hph

theorem runB (u : Setup C r true) (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    {n} (h : Anchored C r n) {j : ℕ} (hj : j ≤ intLen C r-3)
    (hn : ∀ i < j, ¬ RiskAt C r i) :
    ∃ x, scan C r true j = some (.inr x) ∧ RI C r j x := by
  induction j with
  | zero => exact ⟨_,rfl,startInv u h⟩
  | succ j ih =>
    obtain ⟨x,hx,hi⟩ := ih (by omega) (fun i h => hn i (by omega))
    obtain ⟨z,hz,hin⟩ := anchorStep u hT h hj hi (hn j (by omega))
    refine ⟨z,?_,hin⟩
    rw [scan,hx,Option.bind_some,advanceMark,hz]; rfl
