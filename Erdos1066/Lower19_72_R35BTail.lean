module

public import Erdos1066.Lower19_72_R35BFront
public import Erdos1066.Lower19_72_R35BPost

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
theorem zeroTail {k} (hk : k ≤ m) : (X k).tail = 0 := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [aux,go,phase,ite_eq_left (show k < m by omega)]
    split <;> rfl

theorem tailStep {k} (hk : m ≤ k) :
    (X (k+1)).tail = if decide (m+2 ≤ k) && free (st C r k) (nextCol C r k) (br C r k)
      then 1 else tick (X k).tail := by
  have hph : (X k).ph = min 4 (k+1-m) := by rw [phase,ite_eq_right (by omega)]
  have he : (3 ≤ min 4 (k+1-m)) ↔ m+2 ≤ k := by omega
  rw [aux,go]
  simp only [decide_eq_true_eq,show m ≠ k+1 by omega,hph,beq_iff_eq,show min 4 (k+1-m) ≠ 0 by omega,
    ↓reduceIte,ge_iff_le,he]

theorem someTail {k} (hp : (X k).tail ≠ 0) :
    ∃ j, m+2 ≤ j ∧ j < k ∧ Hit C r j ∧ (X k).tail = min 3 (k-j) := by
  induction k with
  | zero => exact (hp rfl).elim
  | succ k ih =>
    have h : m ≤ k := by
      by_contra he
      exact hp (zeroTail (by omega))
    rw [tailStep h] at hp ⊢
    split at hp
    · rename_i hh
      rw [ite_eq_left hh]
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
      exact ⟨k,hh.1,by omega,hh.2,by omega⟩
    · rename_i hh
      rw [ite_eq_right hh]
      have hz : (X k).tail ≠ 0 := by intro e; rw [e] at hp; exact hp rfl
      obtain ⟨j,hj,hjk,hi,hv⟩ := ih hz
      exact ⟨j,hj,by omega,hi,by rw [tick,ite_eq_right (by simpa using hz)]; omega⟩

theorem tailOf (u : Setup C r true) (ht : intTEff C r < ((1200 : ℤ) : ℝ)*ddeg)
    (h : Anchored C r n) {j} (hj : m+2 ≤ j) (hk : j < N) (hp : Hit C r j) :
    (X N).tail = min 3 (N-j) := by
  suffices he : ∀ k, j+1 ≤ k → k ≤ N → (X k).tail = min 3 (k-j) from he N hk le_rfl
  intro k hl
  induction hl with
  | refl =>
    intro _
    unfold Hit at hp
    rw [tailStep (by omega),decide_eq_true hj,hp,Bool.true_and,ite_eq_left rfl]; omega
  | @step k hl ih =>
    intro he
    have hkl : j+1 ≤ k := hl
    have hn := uniquePost u ht h hj (show j < k by omega) he hp
    have ha := ih (by omega)
    have hb : (X k).tail ≠ 0 := by omega
    unfold Hit at hn
    rw [tailStep (by omega),ite_eq_right (by simp [Bool.eq_false_iff.mpr hn]),tick,ite_eq_right (by simpa using hb)]
    omega

theorem twoAt (u : Setup C r true) (ht : intTEff C r < ((1200 : ℤ) : ℝ)*ddeg)
    (h : Anchored C r n) {i} (hi : i < intLen C r-2) (hd : i+2 ≤ m ∨ m+2 ≤ i)
    (hc : 2 ≤ (apexUpper C r i).card) : v10ColState C r (i+1) = .st2 := by
  have ha := v10Upper_card_le_three u.hs (by omega : 1 ≤ i+1) (by omega)
  have hb : 2 ≤ (v10Upper C r (i+1)).card := by rw [v10Upper_succ]; exact hc
  apply (v10ColState_st2_iff _).mpr
  by_contra he
  have h3 := (v10ColState_st3_iff u.hs (by omega : 1 ≤ i+1) (by omega)).mpr (by omega)
  have hx := tripleAdjacent u.hs ht (by omega) h3
  obtain ⟨hm,hml,hp,_⟩ := anc h
  have hy := tripleAdjacent u.hs ht (by omega) hp
  have hz : bM1 C r ≤ i := by
    by_contra hn; exact (earliest h).2.2 i (by omega) h3
  omega

theorem ofPair (u : Setup C r true) (ht : intTEff C r < ((1200 : ℤ) : ℝ)*ddeg)
    (h : Anchored C r n) {j} (hj : 1 ≤ j) (he : j < N) (hd : j+3 ≤ m ∨ m+2 ≤ j)
    (hp : FreePairAt C r j) : Hit C r j := by
  obtain ⟨_,_,_,ha,hb,hc⟩ := hp
  apply (hitIff u hj he).mpr
  refine ⟨twoAt u ht h (by omega) (by omega) ha,twoAt u ht h (by omega) (by omega) hb,
    (not_merged_iff_upper_disjoint u.hs (by omega) (by omega)).mpr ?_⟩
  rw [v10Upper_succ,v10Upper_succ]; exact hc

theorem endTwo (u : Setup C r true) : (st C r N).prev = .st2 ↔ v10ColState C r (intLen C r-2) = .st2 := by
  rw [(endRaw u).2.2.2]; cases v10ColState C r (intLen C r-2) <;> decide
theorem endPrev (u : Setup C r true) :
    (st C r N).prevPrev = .st3 ↔ v10ColState C r N = .st3 := by
  have hd := u.hd
  rw [st,ite_eq_right (Nat.lt_irrefl _),(terminalFields (C := C) (r := r)).1]
  generalize he : intLen C r - 4 = j
  rw [show N = j+1 by omega]
  cases j with
  | zero =>
    change effectiveFirst (v10ColState C r 1) = .st3 ↔ _
    cases v10ColState C r 1 <;> decide
  | succ j =>
    have heq := (priorFields (C := C) (r := r) j).2.1
    rw [v10EffectiveState,frozenNormalize_prev] at heq
    rw [heq]

open Classical in
theorem canonical (u : Setup C r true) (ht : intTEff C r < ((1200 : ℤ) : ℝ)*ddeg)
    (h : Anchored C r n) {l r' : Bool}
    (he : n = s3Cid l r' (decide (4 ≤ m ∧ L1TauAt C r))
      (decide (m+2 ≤ intLen C r-5 ∧ R1TauAt C r (intLen C r-5)))) :
    n = tag (st C r N) (X N) l r' := by
  have hd := u.hd
  have hm := (anc h).2.1
  have hl : ((X N).first && (X N).l) = decide (4 ≤ m ∧ L1TauAt C r) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,firstCol,decide_eq_true_eq,(anchored u ht h (by omega : m ≤ N)).2.2]
    constructor
    · rintro ⟨h1,h4,hp⟩
      exact ⟨h4,lFreeAt_of_st2 u.hs (by omega) h1,hitPair u le_rfl (by omega) hp⟩
    · rintro ⟨h4,ha,hp⟩
      exact ⟨twoAt u ht h (i:=0) (by omega) (by omega) ha.2.2,h4,
        ofPair u ht h le_rfl (by omega) (by omega) hp⟩
  have hr : ((st C r N).prev == .st2 && (X N).tail == 2) =
      decide (m+2 ≤ intLen C r-5 ∧ R1TauAt C r (intLen C r-5)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,endTwo u]
    constructor
    · rintro ⟨h1,h2⟩
      obtain ⟨j,hj,hk,hp,heq⟩ := someTail (by omega : (X N).tail ≠ 0)
      have hj' : j = intLen C r-5 := by omega
      subst j
      refine ⟨hj,hitPair u (by omega) hk hp,?_⟩
      rw [show intLen C r-5+2 = N by omega]
      exact rFreeAt_of_st2 u.hs (by omega) (by rwa [show N+1 = intLen C r-2 by omega])
    · rintro ⟨h2,hp,ha⟩
      have h1 := twoAt u ht h (i:=intLen C r-5+2) (by omega) (by omega) ha.2.2.2
      have hq := ofPair u ht h (by omega) (by omega) (by omega) hp
      rw [show intLen C r-5+2+1 = intLen C r-2 by omega] at h1
      exact ⟨h1,by rw [tailOf u ht h h2 (by omega) hq];omega⟩
  rw [tag,hl,hr]; exact he
