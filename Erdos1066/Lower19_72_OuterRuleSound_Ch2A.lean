module

public import Erdos1066.Lower19_72_OuterRuleSound_Ch2AGeom
public import Erdos1066.Lower19_72_OuterRuleSound_Ch2ASkip
import all Erdos1066.Lower19_72_OuterClassify

@[expose] public section

set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

/-!
# Step 5 (family 4): `Ch2A` rule soundness

The cap-2 trajectory of a `ch2A` strip is a path in a closed extension of
`CertRuleCh2A.ch2A_table iid` (the skipped saturated `2!!` is routed through the kernel-checked
bridges of `Ch2ASkip`), ending in a certificate target node of the canonical id.

* label sequences `c2Aux`, `c2Ba`, `c2Fa`, `c2Ox` (natural recurrences of the certificate);
* guard soundness (`c2_allowed`) from `Ch2ANoTwoBangDisjoint` via `twoBang_postAllowed`;
* horizon soundness (`c2_keep`) from the table ranges of the class;
* `ch2A_run`, `step_ch2A`.
-/

namespace Erdos1066.Lower19_72.OuterClassify
open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.GeomBook
open Erdos1066.Lower19_72.CertCheck
open Erdos1066.Lower19_72.OuterCertFast
open Erdos1066.Lower19_72.OuterCertRunner
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.OuterWindowBridge
open Erdos1066.Lower19_72.OuterWindowTrans
open Erdos1066.Lower19_72.OuterWindowExec
open Erdos1066.Lower19_72.OuterWindowSound
open Erdos1066.Lower19_72.OuterChordCert
open Erdos1066.Lower19_72.OuterChordWindow
open Erdos1066.Lower19_72.OuterNodeSpec
open Erdos1066.Lower19_72.OuterDecomp
open Erdos1066.Lower19_72.OuterInterval
open Erdos1066.Lower19_72.OuterTurnBridge
open Erdos1066.Lower19_72.OuterPentagonCredits
open Erdos1066.Lower19_72.OuterCrossJunc
open Erdos1066.Lower19_72.OuterClassifyBase
open Erdos1066.Lower19_72.OuterClassifyFine
open Erdos1066.Lower19_72.OuterV6Classes
open Erdos1066.Lower19_72.OuterGeomDischarge
open Erdos1066.Lower19_72.OuterCleanRun
open Erdos1066.Lower19_72.OuterMergedT
open Erdos1066.Lower19_72.OuterV10Geom
open Erdos1066.Lower19_72.OuterV10Exact
open Erdos1066.Lower19_72.OuterV10Traj
open Erdos1066.Lower19_72.OuterV10Exec
open Erdos1066.Lower19_72.OuterV10ExecRun
open Erdos1066.Lower19_72.OuterRunFix
open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPRun (DP10 State10)
open Erdos1066.Lower19_72.DPBridge
open Erdos1066.Lower19_72.DPCorner
open Erdos1066.Lower19_72.DPRuleCheck hiding poolCloseS13
open Erdos1066.Lower19_72.DPEval
open Erdos1066.Lower19_72.OuterM1Credits
open Erdos1066.Lower19_72.OuterLawA
open Erdos1066.Lower19_72.OuterMntiM1Geom
open Erdos1066.Lower19_72.OuterMntiPack
open Erdos1066.Lower19_72.OuterClose
open Erdos1066.Lower19_72.OuterStripGeo
open Erdos1066.Lower19_72.OuterColGeo
open Erdos1066.Lower19_72.OuterChord
open Erdos1066.Lower19_72.OuterCornerGeo
open Erdos1066.Lower19_72.OuterExactOffset
open Erdos1066.Lower19_72.OuterIntraSep
open Erdos1066.Lower19_72.OuterV10CornerCompose
open Erdos1066.Lower19_72.OuterV10Corners
open Erdos1066.Lower19_72.OuterV10ExecWin
open Erdos1066.Lower19_72.OuterV10SubExec
open Erdos1066.Lower19_72.OuterV10SubExec2
open Erdos1066.Lower19_72.OuterClassifyGeom hiding effectiveFirst effectiveLast effectiveLast_compatible effectiveLast_transition effectiveLast_branches
open Erdos1066.Lower19_72.CertRuleNat
open Erdos1066.Lower19_72.CertRuleFast
open Erdos1066.Lower19_72.CertRuleTails
open Erdos1066.Lower19_72.CertRuleClean01
open Erdos1066.Lower19_72.CertRule
open Erdos1066.Lower19_72.OuterRuleSound


section Ch2ALabels

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X} {r : Fin (numIntervals C)}

/-- `aux` label of the certificate along the cap-2 trajectory. -/
noncomputable def c2Aux (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : ℕ → ℕ
  | 0 => 0
  | k + 1 => CertRuleCh2A.ch2A_nextAux k (c2St C r k) (c2St C r (k + 1)) (c2Col C r k)
      (c2Br C r k) (c2Aux C r k)

/-- `2!!` age label. -/
noncomputable def c2Ba (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : ℕ → ℕ
  | 0 => 0
  | k + 1 => CertRuleCh2A.ch2A_nextBAge (c2St C r (k + 1)) (c2Col C r k) (c2Br C r k) (c2Ba C r k)

/-- First-defect age label. -/
noncomputable def c2Fa (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : ℕ → ℕ
  | 0 => 0
  | k + 1 => CertRuleCh2A.ch2A_nextFAge (c2St C r (k + 1)) (c2Col C r k) (c2Br C r k) (c2Fa C r k)

/-- One-external chain label. -/
noncomputable def c2Ox (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : ℕ → Bool
  | 0 => false
  | k + 1 => CertRuleCh2A.ch2A_nextOx3 (c2St C r k) (c2St C r (k + 1)) (c2Col C r k)
      (c2Ba C r k) (c2Ox C r k)

/-- Graph node of the cap-2 trajectory. -/
noncomputable def c2Gid (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (k : ℕ) : ℕ :=
  CertRuleCh2A.ch2A_gidOf k (c2St C r k) (c2Aux C r k) (c2Ba C r k) (c2Fa C r k) (c2Ox C r k)

lemma ch2A_nextAux_lt (k : ℕ) (s s' : FrozenState) (c : V10ColState) (b : FrozenBranch)
    {aux : ℕ} (h : aux < 3) : CertRuleCh2A.ch2A_nextAux k s s' c b aux < 3 := by
  unfold CertRuleCh2A.ch2A_nextAux; dsimp only; split_ifs <;> omega

lemma ch2A_bStep_le (ba : ℕ) : CertRuleCh2A.ch2A_bStep ba ≤ ba + 1 ∧
    CertRuleCh2A.ch2A_bStep ba ≤ 5 ∧ (4 ≤ CertRuleCh2A.ch2A_bStep ba → 3 ≤ ba) ∧
    (5 ≤ CertRuleCh2A.ch2A_bStep ba → 4 ≤ ba) := by
  unfold CertRuleCh2A.ch2A_bStep; split_ifs <;> omega

lemma ch2A_fStep_le (fa : ℕ) : CertRuleCh2A.ch2A_fStep fa ≤ fa + 1 ∧
    CertRuleCh2A.ch2A_fStep fa ≤ 4 ∧ (4 ≤ CertRuleCh2A.ch2A_fStep fa → 3 ≤ fa) ∧
    (1 ≤ CertRuleCh2A.ch2A_fStep fa → 1 ≤ fa) := by
  unfold CertRuleCh2A.ch2A_fStep; split_ifs with h
  · simp at h; omega
  · have h0 : fa ≠ 0 := by simpa using h
    omega

lemma ch2A_nextBAge_lt (s' : FrozenState) (c : V10ColState) (b : FrozenBranch) (ba : ℕ) :
    CertRuleCh2A.ch2A_nextBAge s' c b ba < 6 := by
  have h := ch2A_bStep_le ba
  unfold CertRuleCh2A.ch2A_nextBAge; split_ifs <;> omega

lemma ch2A_nextFAge_lt (s' : FrozenState) (c : V10ColState) (b : FrozenBranch) (fa : ℕ) :
    CertRuleCh2A.ch2A_nextFAge s' c b fa < 5 := by
  have h := ch2A_fStep_le fa
  unfold CertRuleCh2A.ch2A_nextFAge; split_ifs <;> omega

lemma c2Aux_lt (k : ℕ) : c2Aux C r k < 3 := by
  induction k with
  | zero => exact Nat.zero_lt_succ _
  | succ j ih => exact ch2A_nextAux_lt _ _ _ _ _ ih

lemma c2Ba_lt (k : ℕ) : c2Ba C r k < 6 := by
  cases k with
  | zero => exact Nat.zero_lt_succ _
  | succ j => exact ch2A_nextBAge_lt _ _ _ _

lemma c2Fa_lt (k : ℕ) : c2Fa C r k < 5 := by
  cases k with
  | zero => exact Nat.zero_lt_succ _
  | succ j => exact ch2A_nextFAge_lt _ _ _ _

/-- A positive first-defect age: the column is not `.st0`, and either the label was already
positive or the step creates a defect. -/
lemma ch2A_nextFAge_spec (s' : FrozenState) (c : V10ColState) (b : FrozenBranch) (fa : ℕ) :
    (1 ≤ CertRuleCh2A.ch2A_nextFAge s' c b fa →
      c ≠ .st0 ∧ (1 ≤ fa ∨ 0 < b.addTele ∨ b.set60 = true)) ∧
    (2 ≤ CertRuleCh2A.ch2A_nextFAge s' c b fa → 1 ≤ fa) ∧
    (3 ≤ CertRuleCh2A.ch2A_nextFAge s' c b fa → 2 ≤ fa) := by
  have hf := ch2A_fStep_le fa
  have hc : 1 ≤ CertRuleCh2A.ch2A_nextFAge s' c b fa → c ≠ .st0 := by
    intro h hc0; rw [hc0] at h; simp [CertRuleCh2A.ch2A_nextFAge] at h
  refine ⟨fun h => ⟨hc h, ?_⟩, fun h => ?_, fun h => ?_⟩
  · unfold CertRuleCh2A.ch2A_nextFAge at h
    split_ifs at h with h1 h2 h3
    · omega
    · left; omega
    · right; simpa using h3
    · omega
  · unfold CertRuleCh2A.ch2A_nextFAge at h
    split_ifs at h <;> omega
  · unfold CertRuleCh2A.ch2A_nextFAge at h
    split_ifs at h <;> omega

lemma ch2A_nextBAge_spec (s' : FrozenState) (c : V10ColState) (b : FrozenBranch) (ba : ℕ)
    (h : 0 < CertRuleCh2A.ch2A_nextBAge s' c b ba) :
    (0 < ba ∧ CertRuleCh2A.ch2A_nextBAge s' c b ba ≤ ba + 1) ∨
    (ba = 0 ∧ b.set60 = true ∧ CertRuleCh2A.ch2A_nextBAge s' c b ba = 1) := by
  have hb := ch2A_bStep_le ba
  unfold CertRuleCh2A.ch2A_nextBAge at h ⊢
  split_ifs at h ⊢ with h1 h2 h3
  · omega
  · left; omega
  · right; exact ⟨by omega, h3, rfl⟩
  · omega

lemma ch2A_nextOx3_spec (s s' : FrozenState) (c : V10ColState) (ba : ℕ) (ox : Bool)
    (h : CertRuleCh2A.ch2A_nextOx3 s s' c ba ox = true) :
    c = .st1X ∧ ((s.prev = .st2 ∧ 3 ≤ ba) ∨ (s.prev ≠ .st2 ∧ ox = true)) := by
  have hb := ch2A_bStep_le ba
  unfold CertRuleCh2A.ch2A_nextOx3 at h
  split_ifs at h with h1 h2
  · simp only [Bool.and_eq_true, beq_iff_eq] at h1
    refine ⟨h1.1, Or.inl ⟨by simpa using h2, ?_⟩⟩
    have h4 : 4 ≤ CertRuleCh2A.ch2A_bStep ba := by simpa using h
    exact hb.2.2.1 h4
  · simp only [Bool.and_eq_true, beq_iff_eq] at h1
    exact ⟨h1.1, Or.inr ⟨by simpa using h2, h⟩⟩

/-- Propositional content of the frozen post-phase guard. -/
lemma ch2B_postAllowed_props {rm : ℕ} {p1x : Bool} {s : FrozenState} {c : V10ColState}
    {b : FrozenBranch} (hrm : 2 ≤ rm)
    (h : CertRuleTails.ch2B_postAllowed rm p1x s c b = true) :
    (p1x = true → c ≠ .st2) ∧
    (3 ≤ rm → s.reqNext = false → s.prevPrev = .st2 → s.prev = .st1L → c ≠ .st2) ∧
    (s.prev = .st2 → c = .st2 → b.budget = .two) ∧
    (3 ≤ rm → s.prevPrev = .st2 → s.prev = .st1R → c = .st2 → b.budget = .two) := by
  unfold CertRuleTails.ch2B_postAllowed at h
  simp only [show ¬ rm < 2 by omega, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
    Bool.not_true] at h
  obtain ⟨⟨⟨⟨_, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨fun hp hc => ?_, fun h3r hrq hpp hp hc => ?_, fun hp hc => ?_, fun h3r hpp hp hc => ?_⟩
  · simp [hp, hc] at h2
  · simp [h3r, hrq, hpp, hp, hc] at h3
  · by_contra hb; simp [hp, hc, hb] at h4
  · by_contra hb; simp [h3r, hpp, hp, hc, hb] at h5

/-- A positive normalised closed counter is a positive raw one or a saturated raw sum. -/
lemma frozenNormalize2_rClosed_pos {s : FrozenState} (h : 0 < (frozenNormalize 2 s).rClosed) :
    0 < s.rClosed ∨ s.rClosed + s.rTele = 2 := by
  unfold frozenNormalize at h; dsimp only at h
  by_cases h1 : 2 ≤ s.rTele
  · simp only [h1, ↓reduceIte] at h
    split_ifs at h with h2
    · right; exact h2
    · left; exact h
  · simp only [h1, ↓reduceIte] at h
    split_ifs at h with h2
    · right; exact h2
    · left; exact h

/-- A defect-creating branch on a non-`.st0` column gives a positive raw total. -/
lemma frozenAdvance_total_pos (s : FrozenState) (k : ℕ) {c : V10ColState} (b : FrozenBranch)
    (hc : c ≠ .st0) (h : 0 < b.addTele ∨ b.set60 = true) : 1 ≤ (frozenAdvance s k c b).total := by
  unfold frozenAdvance FrozenState.total runDefect
  simp only [hc, ↓reduceIte]
  rcases h with h | h
  · have := le_max_left (s.rTele + b.addTele) (if (s.has60 || b.set60) = true then 2 else 0)
    omega
  · have := le_max_right (s.rTele + b.addTele) (if (s.has60 || b.set60) = true then 2 else 0)
    simp only [h, Bool.or_true, ↓reduceIte] at this ⊢
    omega

/-- A `set60` branch on a saturated raw sum with a bounded successor has no tele increment. -/
lemma frozenAdvance_sat_addTele (s : FrozenState) (k : ℕ) {c : V10ColState} (b : FrozenBranch)
    (hc : c ≠ .st0) (hsum : s.rClosed + s.rTele = 2)
    (htot : (frozenAdvance s k c b).total ≤ 2) : b.addTele = 0 := by
  unfold frozenAdvance FrozenState.total runDefect at htot
  simp only [hc, ↓reduceIte] at htot
  have := le_max_left (s.rTele + b.addTele) (if (s.has60 || b.set60) = true then 2 else 0)
  omega

lemma frozenTransitions_mem {cap : ℕ} {s s' : FrozenState} {k : ℕ} {c : V10ColState}
    {b : FrozenBranch} (htr : (b, s') ∈ frozenTransitions cap s k c) :
    b ∈ frozenBranches s k c ∧ s' = frozenNormalize cap (frozenAdvance s k c b) := by
  unfold frozenTransitions at htr
  split_ifs at htr
  · simp only [List.mem_map, List.mem_filter] at htr
    obtain ⟨b0, ⟨hb0, _⟩, hp⟩ := htr
    obtain ⟨rfl, hs⟩ := Prod.mk.inj hp
    exact ⟨hb0, hs.symm⟩
  · simp at htr

end Ch2ALabels

section Ch2AInv

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X} {r : Fin (numIntervals C)}

/-- Standing hypotheses of a `ch2A` strip (`D ≥ 4`). -/
structure Ch2ACtx (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (cls : Ch2ACls) (cid : ℕ) :
    Prop where
  hS : CleanStrip C r
  hD4 : 4 ≤ intLen C r
  hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg
  hno3 : ∀ m < intLen C r - 2, v10ColState C r (m + 1) ≠ .st3
  htot : (v10RawState C r (intLen C r - 3)).total ≤ 2
  hcls : Ch2AClsMatches C r cls
  hnd : Ch2ANoTwoBangDisjoint C r
  hcid : ch2ACanon cls (intLen C r) = some cid

/-- The saturated `2!!` step (skipped by cap-2 normalisation). -/
def c2Bad (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (j : ℕ) : Prop :=
  (v10RawState C r j).rClosed + (v10RawState C r j).rTele = 2 ∧
    (v10RawBranch C r j).addTele = 0 ∧ (v10RawBranch C r j).set60 = true

namespace Ch2ACtx

variable {cls : Ch2ACls} {cid : ℕ} (X : Ch2ACtx C r cls cid)
include X

lemma htot_all {k : ℕ} (hk : k ≤ intLen C r - 3) : (v10RawState C r k).total ≤ 2 :=
  (v10RawState_total_mono X.hS hk (by have := X.hD4; omega)).trans X.htot

lemma st_total {k : ℕ} (hk : k ≤ intLen C r - 4) :
    (c2St C r k).total = (v10RawState C r k).total := by
  rw [c2St_le hk]
  exact v10_effective_state_total (X.htot_all (by have := X.hD4; omega))

lemma st_cnt {k : ℕ} (hk : k ≤ intLen C r - 4) : Cap2CntInv (c2St C r k) := by
  rw [c2St_le hk]
  show Cap2CntInv (frozenNormalize 2 (v10EffectiveRawState C r k))
  exact cap2CntInv_of_frozenNormalize2
    (by rw [v10_effective_raw_total]; exact X.htot_all (by have := X.hD4; omega))

lemma col_ne3 {k : ℕ} (hk : k ≤ intLen C r - 4) : c2Col C r k ≠ .st3 := by
  have hD4 := X.hD4
  rcases Nat.lt_or_eq_of_le hk with h | h
  · rw [c2Col_lt h]; exact X.hno3 (k + 1) (by omega)
  · subst h; rw [c2Col_last]; exact effectiveLast_ne_st3 (X.hno3 _ (by omega))

lemma br_set60 {k : ℕ} (hk : k ≤ intLen C r - 4) :
    (c2Br C r k).set60 = (v10RawBranch C r k).set60 := by
  rcases Nat.lt_or_eq_of_le hk with h | h
  · rw [c2Br_lt h]
  · subst h; rw [c2Br_last]; exact (frozenFinishBranch_fields _ _).2.1

/-- First-defect age label: a label `≥ m` certifies a raw defect `m - 1` steps earlier. -/
theorem fa_inv : ∀ j, j ≤ intLen C r - 4 →
    (1 ≤ c2Fa C r j → 1 ≤ (v10RawState C r j).total) ∧
    (2 ≤ c2Fa C r j → 1 ≤ j ∧ 1 ≤ (v10RawState C r (j - 1)).total) ∧
    (3 ≤ c2Fa C r j → 2 ≤ j ∧ 1 ≤ (v10RawState C r (j - 2)).total) := by
  have hD4 := X.hD4
  intro j
  induction j with
  | zero =>
    intro _
    have h0 : c2Fa C r 0 = 0 := rfl
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> omega
  | succ i ih =>
    intro hi
    have hi' : i < intLen C r - 4 := by omega
    obtain ⟨ih1, ih2, ih3⟩ := ih (by omega)
    have hsucc : c2Fa C r (i + 1) = CertRuleCh2A.ch2A_nextFAge (c2St C r (i + 1)) (c2Col C r i)
        (c2Br C r i) (c2Fa C r i) := rfl
    have hsp := ch2A_nextFAge_spec (c2St C r (i + 1)) (c2Col C r i) (c2Br C r i) (c2Fa C r i)
    rw [← hsucc] at hsp
    have hmono := v10RawState_total_mono X.hS (show i ≤ i + 1 by omega)
      (show i + 1 + 3 ≤ intLen C r by omega)
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · obtain ⟨hc0, hor⟩ := hsp.1 h
      rcases hor with h1 | h2
      · have := ih1 h1; omega
      · rw [c2Col_lt hi'] at hc0; rw [c2Br_lt hi'] at h2
        exact frozenAdvance_total_pos (v10RawState C r i) (i + 2) (v10RawBranch C r i) hc0 h2
    · exact ⟨by omega, ih1 (hsp.2.1 h)⟩
    · obtain ⟨h1i, hr⟩ := ih2 (hsp.2.2 h)
      refine ⟨by omega, ?_⟩
      rw [show i + 1 - 2 = i - 1 by omega]; exact hr

/-- `2!!` age label: a positive label certifies an earlier `2!!` step at that distance. -/
theorem ba_inv : ∀ j, j ≤ intLen C r - 4 → 0 < c2Ba C r j →
    ∃ kb, kb < j ∧ IsTwoBangStep C r kb ∧ (v10RawBranch C r kb).set60 = true ∧
      c2Ba C r j ≤ j - kb := by
  have hD4 := X.hD4
  intro j
  induction j with
  | zero => intro _ h; have h0 : c2Ba C r 0 = 0 := rfl; omega
  | succ i ih =>
    intro hi h
    have hi' : i < intLen C r - 4 := by omega
    have hsucc : c2Ba C r (i + 1) = CertRuleCh2A.ch2A_nextBAge (c2St C r (i + 1)) (c2Col C r i)
        (c2Br C r i) (c2Ba C r i) := rfl
    rw [hsucc] at h ⊢
    rcases ch2A_nextBAge_spec _ _ _ _ h with ⟨hpos, hle⟩ | ⟨h0, h6, h1⟩
    · obtain ⟨kb, hkb, hTB, hs6, hb⟩ := ih (by omega) hpos
      exact ⟨kb, by omega, hTB, hs6, by omega⟩
    · rw [c2Br_lt hi'] at h6
      exact ⟨i, by omega,
        set60_isTwoBang X.hS (by omega) (X.hno3 (i + 1) (by omega)) h6, h6, by omega⟩

/-- One-external chain label: synchronised with the frozen post-phase `p1x` of an earlier `2!!`. -/
theorem ox_inv : ∀ j, j ≤ intLen C r - 4 → c2Ox C r j = true →
    ∃ kb, IsTwoBangStep C r kb ∧ kb + 3 ≤ j ∧ c2P1x C r (kb + 1) (j - kb - 1) = true := by
  have hD4 := X.hD4
  intro j
  induction j with
  | zero => intro _ h; have h0 : c2Ox C r 0 = false := rfl; rw [h0] at h; cases h
  | succ i ih =>
    intro hi h
    have hsucc : c2Ox C r (i + 1) = CertRuleCh2A.ch2A_nextOx3 (c2St C r i) (c2St C r (i + 1))
        (c2Col C r i) (c2Ba C r i) (c2Ox C r i) := rfl
    rw [hsucc] at h
    obtain ⟨hc, hor⟩ := ch2A_nextOx3_spec _ _ _ _ _ h
    rcases hor with ⟨hp, h3⟩ | ⟨hp, hox⟩
    · obtain ⟨kb, hkb, hTB, _, hb⟩ := X.ba_inv i (by omega) (by omega)
      obtain ⟨rm, rfl⟩ : ∃ rm, i = kb + 1 + rm := ⟨i - kb - 1, by omega⟩
      refine ⟨kb, hTB, by omega, ?_⟩
      rw [show kb + 1 + rm + 1 - kb - 1 = rm + 1 by omega]
      show CertRuleTails.ch2B_nextP1x rm (c2P1x C r (kb + 1) rm) (c2St C r (kb + 1 + rm))
        (c2Col C r (kb + 1 + rm)) = true
      unfold CertRuleTails.ch2B_nextP1x
      simp [show ¬ rm ≤ 1 by omega, hc, hp]
    · obtain ⟨kb, hTB, hk3, hpx⟩ := ih (by omega) hox
      obtain ⟨rm, rfl⟩ : ∃ rm, i = kb + 1 + rm := ⟨i - kb - 1, by omega⟩
      rw [show kb + 1 + rm - kb - 1 = rm by omega] at hpx
      refine ⟨kb, hTB, by omega, ?_⟩
      rw [show kb + 1 + rm + 1 - kb - 1 = rm + 1 by omega]
      show CertRuleTails.ch2B_nextP1x rm (c2P1x C r (kb + 1) rm) (c2St C r (kb + 1 + rm))
        (c2Col C r (kb + 1 + rm)) = true
      unfold CertRuleTails.ch2B_nextP1x
      simp [show ¬ rm ≤ 1 by omega, hc, hpx]

/-- **Guard soundness.** Every non-saturated cap-2 step of a `ch2A` strip passes the
certificate's step filter. -/
theorem allowed {j : ℕ} (hj : j ≤ intLen C r - 4)
    (hbr : c2Br C r j ∈ frozenBranches (c2St C r j) (j + 2) (c2Col C r j))
    (hnb : ¬ c2Bad C r j) :
    CertRuleCh2A.ch2A_stepAllowed (c2St C r j) (c2Col C r j) (c2Br C r j) (c2Ba C r j)
      (c2Fa C r j) (c2Ox C r j) = true := by
  have hD4 := X.hD4
  have hbs := ch2A_bStep_le (c2Ba C r j)
  have hfs := ch2A_fStep_le (c2Fa C r j)
  have hpost : ∀ kb, IsTwoBangStep C r kb → kb + 3 ≤ j →
      CertRuleTails.ch2B_postAllowed (j - kb - 1) (c2P1x C r (kb + 1) (j - kb - 1))
        (c2St C r j) (c2Col C r j) (c2Br C r j) = true := by
    intro kb hTB hk3
    have h := twoBang_postAllowed X.hS X.hT hTB (fun hex => X.hnd.2 ⟨kb, hTB, hex⟩)
      (rm := j - kb - 1) (by omega) (by omega)
    rw [show kb + 1 + (j - kb - 1) = j by omega] at h
    exact h
  have G1 : c2Ox C r j = true → c2Col C r j ≠ .st2 := by
    intro hox
    obtain ⟨kb, hTB, hk3, hpx⟩ := X.ox_inv j hj hox
    exact (ch2B_postAllowed_props (by omega) (hpost kb hTB hk3)).1 hpx
  have G2 : 4 ≤ c2Ba C r j → (c2St C r j).reqNext = false → (c2St C r j).prevPrev = .st2 →
      (c2St C r j).prev = .st1L → c2Col C r j ≠ .st2 := by
    intro h4 hrq hpp hp
    obtain ⟨kb, hkb, hTB, _, hb⟩ := X.ba_inv j hj (by omega)
    exact (ch2B_postAllowed_props (by omega) (hpost kb hTB (by omega))).2.1 (by omega) hrq hpp hp
  have G3 : 3 ≤ c2Ba C r j → (c2St C r j).prev = .st2 → c2Col C r j = .st2 →
      (c2Br C r j).budget ≠ .absent := by
    intro h3 hp hc
    obtain ⟨kb, hkb, hTB, _, hb⟩ := X.ba_inv j hj (by omega)
    have h2 := (ch2B_postAllowed_props (by omega) (hpost kb hTB (by omega))).2.2.1 hp hc
    rw [h2]; decide
  have G5 : 4 ≤ c2Ba C r j → (c2St C r j).prevPrev = .st2 → (c2St C r j).prev = .st1R →
      c2Col C r j = .st2 → (c2Br C r j).atR.val ≠ 1 := by
    intro h4 hpp hp hc
    obtain ⟨kb, hkb, hTB, _, hb⟩ := X.ba_inv j hj (by omega)
    have h2 := (ch2B_postAllowed_props (by omega) (hpost kb hTB (by omega))).2.2.2 (by omega)
      hpp hp hc
    have h0 := frozenBranches_two_atR hbr h2
    omega
  have G4 : (c2Br C r j).set60 = true → (c2St C r j).rClosed = 0 ∧ c2Fa C r j < 3 := by
    intro h6
    rw [X.br_set60 hj] at h6
    have hTB := set60_isTwoBang X.hS (by omega) (X.hno3 (j + 1) (by omega)) h6
    have hp1 : ¬ (2 ≤ j ∧ 1 ≤ (v10RawState C r (j - 2)).total) :=
      fun h => X.hnd.1 ⟨j, hTB, h.1, h.2⟩
    refine ⟨?_, ?_⟩
    · by_contra hpos
      have hpos' : 0 < (c2St C r j).rClosed := by omega
      rw [c2St_le hj] at hpos'
      have hpf := effectivePrefix_fields j (v10RawState C r j)
      rcases frozenNormalize2_rClosed_pos
        (s := v10EffectiveRawState C r j) hpos' with h | h
      · have h' : 0 < (v10RawState C r j).rClosed := by
          have e : (v10EffectiveRawState C r j).rClosed = (v10RawState C r j).rClosed := hpf.1
          omega
        exact hp1 (raw_rClosed_pos_prev X.hS (X.hno3 0 (by omega)) (by rw [hTB.2.1]; decide) h')
      · have h' : (v10RawState C r j).rClosed + (v10RawState C r j).rTele = 2 := by
          have e1 : (v10EffectiveRawState C r j).rClosed = (v10RawState C r j).rClosed := hpf.1
          have e2 : (v10EffectiveRawState C r j).rTele = (v10RawState C r j).rTele := hpf.2.1
          omega
        have ht := X.htot_all (k := j + 1) (by omega)
        rw [v10RawState_succ] at ht
        have hadd := frozenAdvance_sat_addTele (v10RawState C r j) (j + 2) (v10RawBranch C r j)
          (c := v10ColState C r (j + 2)) (by rw [hTB.2.2.1]; decide) h' ht
        exact hnb ⟨h', hadd, h6⟩
    · by_contra h3
      exact hp1 ((X.fa_inv j hj).2.2 (by omega))
  unfold CertRuleCh2A.ch2A_stepAllowed; dsimp only
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · by_contra h
    simp only [Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at h
    exact G1 h.1 h.2
  · by_contra h
    simp only [Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
      decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨hrq, hpp⟩, hp⟩, hc⟩, _⟩, h5⟩ := h
    exact G2 (hbs.2.2.2 h5) hrq hpp hp hc
  · by_contra h
    simp only [Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hp, hc⟩, hb⟩, _⟩, h4⟩ := h
    exact G3 (hbs.2.2.1 h4) hp hc hb
  · by_contra h
    simp only [Bool.not_eq_false, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨h6, hor⟩ := h
    obtain ⟨hr0, hf3⟩ := G4 h6
    rcases hor with h | h
    · omega
    · have := hfs.2.2.1 h; omega
  · by_contra h
    simp only [Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hpp, hp⟩, hc⟩, ha⟩, h5⟩ := h
    exact G5 (hbs.2.2.2 h5) hpp hp hc ha

end Ch2ACtx

end Ch2AInv

section Ch2AClass

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X} {r : Fin (numIntervals C)}

/-- Classes with a plain (free) left flank. -/
def ch2ALfCls : Ch2ACls → Bool
  | .mid_ov1x | .R_ov1x | .mid_d2b | .R_d2b_02tau | .R_d2b_1tau => true
  | _ => false

/-- Classes with a one-`τ` left flank (`aux = 2`). -/
def ch2AL1Cls : Ch2ACls → Bool
  | .L_d2b_1tau | .LR_d2b_TF | .LR_d2b_TT => true
  | _ => false

/-- Table ranges of every realised `ch2A` class. -/
theorem ch2ACanon_bounds {cls : Ch2ACls} {D cid : ℕ} (h : ch2ACanon cls D = some cid) :
    CertRuleCh2A.ch2A_isCid cid = true ∧ 7 ≤ D ∧ D ≤ 42 ∧ (ch2ALfCls cls = false → D ≤ 25) ∧
      (40 ≤ D → cls = .mid_d2b) ∧ (ch2AL1Cls cls = true → D ≤ 25) :=
  v10Lookup_spec (P := fun c => CertRuleCh2A.ch2A_isCid c = true)
    (Q := fun _ D => 7 ≤ D ∧ D ≤ 42 ∧ (ch2ALfCls cls = false → D ≤ 25) ∧
      (40 ≤ D → cls = .mid_d2b) ∧ (ch2AL1Cls cls = true → D ≤ 25)) h
    (by cases cls <;> decide)

lemma ch2AClsMatches_lf {cls : Ch2ACls} (h : Ch2AClsMatches C r cls) (hlf : ch2ALfCls cls = true) :
    (v10RawState C r (intLen C r - 3)).leftFree (intLen C r - 2) = true := by
  unfold Ch2AClsMatches at h; dsimp only at h
  cases cls <;> first | exact h.2.1 | (simp [ch2ALfCls] at hlf)

lemma ch2AClsMatches_total {cls : Ch2ACls} (h : Ch2AClsMatches C r cls) :
    (v10RawState C r (intLen C r - 3)).total = 1 ∨ (v10RawState C r (intLen C r - 3)).total = 2 := by
  unfold Ch2AClsMatches at h; dsimp only at h
  cases cls <;> first | exact Or.inl h.1 | exact Or.inr h.1

/-- Clamped certificate `aux` recurrence against the frozen one. -/
lemma ch2A_nextAux_clamp (k : ℕ) (s s' : FrozenState) (c : V10ColState) (b : FrozenBranch) (a : ℕ)
    (h1 : s.total ≤ s'.total) (h2 : s'.total ≤ 2) :
    CertRuleCh2A.ch2A_nextAux k s s' c b (if 23 ≤ k ∧ a = 2 then 1 else a) =
      (if 23 ≤ k + 1 ∧ CertRuleTails.ch2A_nextAux k s s' c b a = 2 then 1
        else CertRuleTails.ch2A_nextAux k s s' c b a) := by
  unfold CertRuleCh2A.ch2A_nextAux CertRuleTails.ch2A_nextAux; dsimp only
  obtain ht | ht | ht : s.total = 0 ∨ s.total = 1 ∨ s.total = 2 := by omega
  all_goals obtain ht' | ht' | ht' : s'.total = 0 ∨ s'.total = 1 ∨ s'.total = 2 := by omega
  all_goals first | omega | skip
  all_goals by_cases hp : s.prev = .st2 <;> by_cases hc : c = .st2 <;>
    by_cases hb : b.budget = .absent <;> by_cases hx : s.inOneX.val = 0 <;>
    simp [ht, ht', hp, hc, hb, hx] <;> split_ifs <;> omega

/-- The new certificate class of the final node agrees with the frozen class. -/
lemma ch2A_clsOf_new_of_old {L : ℕ} {s : FrozenState} {a : ℕ} {cls : Ch2ACls} {cid : ℕ}
    (hL : 2 ≤ L) (ht : s.total = 1 ∨ s.total = 2)
    (hcid : ch2ACanon cls (L + 3) = some cid)
    (hold : cls = CertRuleTails.ch2A_clsOf L s a) :
    CertRuleCh2A.ch2A_clsOf (capAge s) (if 23 ≤ L ∧ a = 2 then 1 else a) = some cls := by
  have hL1 := (ch2ACanon_bounds hcid).2.2.2.2.2
  have htc : (capAge s).total = s.total := rfl
  have hlbc : (capAge s).leftBusy = s.leftBusy := rfl
  have hpc : (capAge s).prev = s.prev := rfl
  have hac : (capAge s).age = min s.age 2 := rfl
  have e2 : decide (2 ≤ min s.age 2) = decide (2 ≤ s.age) := decide_eq_decide.mpr (by omega)
  have e1 : decide (min s.age 2 = 1) = decide (s.age = 1) := decide_eq_decide.mpr (by omega)
  have hL2 : decide (2 ≤ L) = true := decide_eq_true hL
  unfold CertRuleCh2A.ch2A_clsOf; dsimp only
  rw [htc, hlbc, hpc, hac, e1, e2]
  unfold CertRuleTails.ch2A_clsOf at hold; dsimp only at hold
  rw [hL2] at hold
  by_cases hcl : 23 ≤ L ∧ a = 2
  · obtain ⟨h23, rfl⟩ := hcl
    rcases ht with ht | ht
    · subst hold; simp [ht]
    · cases hlb : s.leftBusy <;> by_cases hp : s.prev = .st2 <;> by_cases ha2 : 2 ≤ s.age <;>
        by_cases ha1 : s.age = 1 <;>
        simp [ht, hlb, hp, ha2, ha1, h23] at hold ⊢ <;>
        first
          | exact hold.symm
          | (exfalso; have := hL1 (by rw [hold]; rfl); omega)
  · rw [if_neg hcl]
    rcases ht with ht | ht
    · subst hold; simp [ht]
    · by_cases ha0 : a = 0
      · subst ha0
        cases hlb : s.leftBusy <;> by_cases hp : s.prev = .st2 <;> by_cases ha2 : 2 ≤ s.age <;>
          simp [ht, hlb, hp, ha2] at hold ⊢ <;> exact hold.symm
      · have ha1' : decide (1 ≤ a) = true := decide_eq_true (by omega)
        cases hlb : s.leftBusy <;> by_cases hp : s.prev = .st2 <;> by_cases ha2 : 2 ≤ s.age <;>
          by_cases ha1 : s.age = 1 <;> by_cases haa : a = 2 <;>
          simp [ht, hlb, hp, ha2, ha1, haa, ha0, ha1'] at hold ⊢ <;>
          first | exact hold.symm | omega

/-- Class of the final node when no `d2b` pair exists (skipped-`2!!` scenario, `aux = 0`). -/
lemma ch2A_cls_skip {cls : Ch2ACls} (hD : 7 ≤ intLen C r)
    (htotF : (c2SF C r).total = (v10RawState C r (intLen C r - 3)).total)
    (hlbF : (c2SF C r).leftBusy = (v10RawState C r (intLen C r - 3)).leftBusy)
    (hageF : (c2SF C r).age = (v10RawState C r (intLen C r - 3)).age)
    (hprevF : (c2SF C r).prev = .st2 ↔ (v10RawState C r (intLen C r - 3)).prev = .st2)
    (hcls : Ch2AClsMatches C r cls) (hnd2b : ¬ ∃ k₁ k₂, V10Ch2AD2b C r k₁ k₂)
    (ht2 : (v10RawState C r (intLen C r - 3)).total = 2) :
    CertRuleCh2A.ch2A_clsOf (capAge (c2SF C r)) 0 = some cls := by
  have htc : (capAge (c2SF C r)).total = (c2SF C r).total := rfl
  have hlbc : (capAge (c2SF C r)).leftBusy = (c2SF C r).leftBusy := rfl
  have hpc : (capAge (c2SF C r)).prev = (c2SF C r).prev := rfl
  have hac : (capAge (c2SF C r)).age = min (c2SF C r).age 2 := rfl
  have e2 : decide (2 ≤ min (c2SF C r).age 2) = decide (2 ≤ (c2SF C r).age) :=
    decide_eq_decide.mpr (by omega)
  have hlf : (v10RawState C r (intLen C r - 3)).leftFree (intLen C r - 2) =
      !(c2SF C r).leftBusy := by
    unfold FrozenState.leftFree; rw [hlbF]; simp [show 2 ≤ intLen C r - 2 by omega]
  have hrf : (v10RawState C r (intLen C r - 3)).rightFree (intLen C r - 2) =
      (decide ((c2SF C r).prev = .st2) && decide (2 ≤ (c2SF C r).age)) := by
    unfold FrozenState.rightFree
    rw [← hageF]
    by_cases hp : (c2SF C r).prev = .st2
    · simp [hp, hprevF.mp hp, show 2 ≤ intLen C r - 2 by omega, ht2]
    · simp [hp, mt hprevF.mpr hp]
  unfold CertRuleCh2A.ch2A_clsOf; dsimp only
  rw [htc, hlbc, hpc, hac, e2, htotF, ht2, ← hlf, ← hrf]
  unfold Ch2AClsMatches at hcls; dsimp only at hcls
  cases cls with
  | r01 => exfalso; have h1 := hcls.1; omega
  | mid_ov1x => obtain ⟨_, hlf', hrf', _⟩ := hcls; simp [hlf', hrf']
  | R_ov1x => obtain ⟨_, hlf', hrf', _⟩ := hcls; simp [hlf', hrf']
  | L_ov1x => obtain ⟨_, hlf', hrf', _⟩ := hcls; simp [hlf', hrf']
  | LR_ov1x => obtain ⟨_, hlf', hrf', _⟩ := hcls; simp [hlf', hrf']
  | mid_d2b => exfalso; exact hnd2b hcls.2.2.2
  | R_d2b_1tau => exfalso; obtain ⟨_, _, _, k₁, k₂, hd, _⟩ := hcls; exact hnd2b ⟨k₁, k₂, hd⟩
  | R_d2b_02tau => exfalso; obtain ⟨_, _, _, k₁, k₂, hd, _⟩ := hcls; exact hnd2b ⟨k₁, k₂, hd⟩
  | L_d2b_1tau => exfalso; obtain ⟨_, _, _, k₁, k₂, hd, _⟩ := hcls; exact hnd2b ⟨k₁, k₂, hd⟩
  | L_d2b_02tau => exfalso; obtain ⟨_, _, _, k₁, k₂, hd, _⟩ := hcls; exact hnd2b ⟨k₁, k₂, hd⟩
  | LR_d2b_TT => exfalso; obtain ⟨_, _, _, k₁, k₂, hd, _⟩ := hcls; exact hnd2b ⟨k₁, k₂, hd⟩
  | LR_d2b_TF => exfalso; obtain ⟨_, _, _, k₁, k₂, hd, _⟩ := hcls; exact hnd2b ⟨k₁, k₂, hd⟩
  | LR_d2b_FT => exfalso; obtain ⟨_, _, _, k₁, k₂, hd, _⟩ := hcls; exact hnd2b ⟨k₁, k₂, hd⟩
  | LR_d2b_FF => exfalso; obtain ⟨_, _, _, k₁, k₂, hd, _⟩ := hcls; exact hnd2b ⟨k₁, k₂, hd⟩

/-- Facts about the final cap-2 state used by the horizon filter and the exit. -/
structure Ch2AFin (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (cls : Ch2ACls) : Prop where
  htotF : (c2SF C r).total = (v10RawState C r (intLen C r - 3)).total
  hlbF : (c2SF C r).leftBusy = (v10RawState C r (intLen C r - 3)).leftBusy
  hcntF : Cap2CntInv (c2SF C r)
  hclsF : CertRuleCh2A.ch2A_clsOf (capAge (c2SF C r)) (c2Aux C r (intLen C r - 3)) = some cls

namespace Ch2ACtx

variable {cls : Ch2ACls} {cid : ℕ} (X : Ch2ACtx C r cls cid)
include X

lemma st_total' (htotF : (c2SF C r).total = (v10RawState C r (intLen C r - 3)).total)
    {k : ℕ} (hk : k ≤ intLen C r - 3) : (c2St C r k).total = (v10RawState C r k).total := by
  have hD4 := X.hD4
  by_cases h : k ≤ intLen C r - 4
  · exact X.st_total h
  · have hk' : k = intLen C r - 3 := by omega
    subst hk'; rw [c2St_gt (by omega)]; exact htotF

lemma st_lb (hlbF : (c2SF C r).leftBusy = (v10RawState C r (intLen C r - 3)).leftBusy)
    {k : ℕ} (hk : k ≤ intLen C r - 3) : (c2St C r k).leftBusy = (v10RawState C r k).leftBusy := by
  have hD4 := X.hD4
  by_cases h : k ≤ intLen C r - 4
  · rw [c2St_le h]; exact (v10_effective_state_fields (C := C) (r := r) 2 k).1
  · have hk' : k = intLen C r - 3 := by omega
    subst hk'; rw [c2St_gt (by omega)]; exact hlbF

lemma st_total_mono (htotF : (c2SF C r).total = (v10RawState C r (intLen C r - 3)).total)
    {k : ℕ} (hk : k ≤ intLen C r - 4) :
    (c2St C r k).total ≤ (c2St C r (k + 1)).total ∧ (c2St C r (k + 1)).total ≤ 2 := by
  have hD4 := X.hD4
  rw [X.st_total' htotF (show k ≤ intLen C r - 3 by omega),
    X.st_total' htotF (show k + 1 ≤ intLen C r - 3 by omega)]
  exact ⟨v10RawState_total_mono X.hS (by omega) (by omega), X.htot_all (by omega)⟩

/-- Once the total is `2`, a zero `aux` label stays zero. -/
lemma aux_zero_of_total2 (htotF : (c2SF C r).total = (v10RawState C r (intLen C r - 3)).total)
    {a : ℕ} (ha : c2Aux C r a = 0) (ht : (v10RawState C r a).total = 2) :
    ∀ i, a ≤ i → i ≤ intLen C r - 3 → c2Aux C r i = 0 := by
  have hD4 := X.hD4
  have htot2 : ∀ i, a ≤ i → i ≤ intLen C r - 3 → (c2St C r i).total = 2 := by
    intro i hi1 hi2
    rw [X.st_total' htotF hi2]
    have h1 := v10RawState_total_mono X.hS hi1 (show i + 3 ≤ intLen C r by omega)
    have h2 := X.htot_all hi2
    omega
  intro i hi1
  induction i, hi1 using Nat.le_induction with
  | base => intro _; exact ha
  | succ m hm ih =>
    intro hm2
    have ih' := ih (by omega)
    have t1 := htot2 m hm (by omega)
    have t2 := htot2 (m + 1) (by omega) hm2
    show CertRuleCh2A.ch2A_nextAux m (c2St C r m) (c2St C r (m + 1)) (c2Col C r m)
      (c2Br C r m) (c2Aux C r m) = 0
    rw [ih']; unfold CertRuleCh2A.ch2A_nextAux; simp [t1, t2]

/-- **Horizon soundness.** The certificate's horizon filter never fires along a `ch2A` strip. -/
theorem keep (F : Ch2AFin C r cls) {j : ℕ} (hj : j ≤ intLen C r - 4) :
    (!((decide (23 ≤ j + 1) && (c2St C r (j + 1)).leftBusy) ||
      (decide (37 ≤ j + 1) && (c2St C r (j + 1)).total == 2 && c2Aux C r (j + 1) == 0))) = true := by
  have hD4 := X.hD4
  obtain ⟨_, hD7, hD42, hlf25, h40, _⟩ := ch2ACanon_bounds X.hcid
  have K1 : 23 ≤ j + 1 → (c2St C r (j + 1)).leftBusy = false := by
    intro h23
    by_contra hlb
    have hlb' : (c2St C r (j + 1)).leftBusy = true := by simpa using hlb
    rw [X.st_lb F.hlbF (by omega)] at hlb'
    have hL := raw_leftBusy_mono X.hS (show j + 1 ≤ intLen C r - 3 by omega) (by omega) hlb'
    have hD25 : intLen C r ≤ 25 := hlf25 (by
      by_contra hc
      have hc' : ch2ALfCls cls = true := by simpa using hc
      have hfree := ch2AClsMatches_lf X.hcls hc'
      unfold FrozenState.leftFree at hfree
      simp [hL] at hfree)
    omega
  have K2 : 37 ≤ j + 1 → (c2St C r (j + 1)).total = 2 → c2Aux C r (j + 1) ≠ 0 := by
    intro h37 ht2 ha0
    have hmid : cls = .mid_d2b := h40 (by omega)
    have hraw2 : (v10RawState C r (j + 1)).total = 2 := by
      rw [← X.st_total' F.htotF (by omega)]; exact ht2
    have hconst := X.aux_zero_of_total2 F.htotF ha0 hraw2
    have hL0 := hconst (intLen C r - 3) (by omega) le_rfl
    have hcl := F.hclsF
    rw [hL0, hmid] at hcl
    have hd : decide (1 ≤ 0) = false := by decide
    unfold CertRuleCh2A.ch2A_clsOf at hcl; dsimp only at hcl
    rw [hd] at hcl
    simp only [Bool.not_false, ↓reduceIte] at hcl
    split_ifs at hcl <;> simp at hcl
  have e1 : (decide (23 ≤ j + 1) && (c2St C r (j + 1)).leftBusy) = false := by
    by_cases h23 : 23 ≤ j + 1
    · rw [K1 h23]; simp
    · simp [h23]
  have e2 : (decide (37 ≤ j + 1) && (c2St C r (j + 1)).total == 2 && c2Aux C r (j + 1) == 0) =
      false := by
    by_contra h
    simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact K2 h.1.1 h.1.2 h.2
  rw [e1, e2]; rfl

end Ch2ACtx

end Ch2AClass

section Ch2ATraj

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X} {r : Fin (numIntervals C)}

lemma frozenNormalize2_of_sum1 {s : FrozenState} (hrc : s.rClosed = 0) (hrt : s.rTele = 1) :
    frozenNormalize 2 s = s := by
  unfold frozenNormalize; simp [hrc, hrt]

lemma frozenAdvance_total_ge2 (s : FrozenState) (k : ℕ) {c : V10ColState} (b : FrozenBranch)
    (hc : c ≠ .st0) (h6 : b.set60 = true) : 2 ≤ (frozenAdvance s k c b).total := by
  unfold frozenAdvance FrozenState.total runDefect
  simp only [hc, ↓reduceIte]
  have := le_max_right (s.rTele + b.addTele) (if (s.has60 || b.set60) = true then 2 else 0)
  simp only [h6, Bool.or_true, ↓reduceIte] at this ⊢
  omega

lemma frozenState_total_ge_sum (s : FrozenState) : s.rClosed + s.rTele ≤ s.total := by
  unfold FrozenState.total runDefect
  have := le_max_left s.rTele (if s.has60 = true then 2 else 0)
  omega

/-- The budget-`three` branch of a `(.st2, .st2)` pair is the `2!!` branch. -/
lemma frozenBranches_three_set60 {s : FrozenState} {k : ℕ} {b : FrozenBranch}
    (hb : b ∈ frozenBranches s k .st2) (hp : s.prev = .st2) (h3 : b.budget = .three) :
    b.set60 = true := by
  unfold frozenBranches at hb; dsimp only at hb
  simp only [hp, reduceCtorEq, and_self, ↓reduceIte] at hb
  by_cases he0 : (frozenEntry s k .st2).add = 0
  · simp only [he0, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · simp at h3
    · simp at h3
    · rfl
  · simp only [he0, ↓reduceIte, List.append_nil, List.mem_singleton] at hb
    rw [hb] at h3; simp at h3

/-- A certificate target node: decoded class and canonical id. -/
lemma ch2A_tgt_mem {k : ℕ} {s : FrozenState} {aux ba fa : ℕ} {ox3 : Bool} {cls : Ch2ACls}
    {cid : ℕ}
    (hlt : CertRuleCh2A.ch2A_gidOf k s aux ba fa ox3 < CertRuleCh2A.ch2A_NG)
    (hcnt : Cap2CntInv s) (hag : -1 ≤ s.age) (haux : aux < 3) (hba : ba < 6) (hfa : fa < 5)
    (hk : 4 ≤ k) (hcls : CertRuleCh2A.ch2A_clsOf (capAge s) aux = some cls)
    (hcid : ch2ACanon cls (k + 3) = some cid) :
    CertRuleCh2A.ch2A_gidOf k s aux ba fa ox3 ∈ CertRuleCh2A.ch2A_tgtNodes.get (cid - 269) ∧
    CertRuleCh2A.ch2A_gFS.get (CertRuleCh2A.ch2A_gidOf k s aux ba fa ox3) = capAge s := by
  obtain ⟨hkE, hsE, hauxE, _, _, _⟩ := CertRuleCh2A.ch2A_decode_state hlt hcnt hag haux hba hfa
  have htc := CertRuleCh2A.ch2A_tgt_complete hlt
  unfold CertRuleCh2A.ch2A_checkTgtOne at htc; dsimp only at htc
  rw [← hkE, ← hsE, ← hauxE] at htc
  simp only [hk, ↓reduceIte, hcls, hcid] at htc
  exact ⟨by simpa using htc, hsE.symm⟩

namespace Ch2ACtx

variable {cls : Ch2ACls} {cid : ℕ} (X : Ch2ACtx C r cls cid)
include X

/-- Non-saturated steps are cap-2 transitions of the unified trajectory. -/
theorem good_tr {j : ℕ} (hj : j ≤ intLen C r - 4) (hnb : ¬ c2Bad C r j) :
    (c2Br C r j, c2St C r (j + 1)) ∈ frozenTransitions 2 (c2St C r j) (j + 2) (c2Col C r j) := by
  have hD4 := X.hD4
  have hraw : (v10RawBranch C r j, v10EffectiveState C r 2 (j + 1)) ∈
      frozenTransitions 2 (v10EffectiveState C r 2 j) (j + 2) (v10ColState C r (j + 2)) :=
    v10_effective_transition_of_total X.hS (by omega) (X.htot_all (by omega))
      (X.htot_all (by omega))
      (fun hsum hadd => by
        by_contra h6
        exact hnb ⟨hsum, hadd, by simpa using h6⟩)
  rcases Nat.lt_or_eq_of_le hj with hlt | heq
  · rw [c2Br_lt hlt, c2St_le (k := j + 1) (by omega), c2St_le hj, c2Col_lt hlt]; exact hraw
  · subst heq
    have hfin_eq := (frozenTransitions_mem hraw).2
    rw [hfin_eq] at hraw
    have h := finish_last_state_props hraw
    rw [c2Br_last, c2St_gt (k := intLen C r - 4 + 1) (by omega), c2St_le le_rfl, c2Col_last]
    exact h.1

/-- Final-state facts when the finish step is not saturated. -/
theorem fin_good (hnb : ¬ c2Bad C r (intLen C r - 4)) :
    (c2SF C r).total = (v10RawState C r (intLen C r - 3)).total ∧
    (c2SF C r).leftBusy = (v10RawState C r (intLen C r - 3)).leftBusy ∧
    (c2SF C r).age = (v10RawState C r (intLen C r - 3)).age ∧
    ((c2SF C r).prev = .st2 ↔ (v10RawState C r (intLen C r - 3)).prev = .st2) ∧
    Cap2CntInv (c2SF C r) := by
  have hD4 := X.hD4
  have hraw : (v10RawBranch C r (intLen C r - 4), v10EffectiveState C r 2 (intLen C r - 4 + 1)) ∈
      frozenTransitions 2 (v10EffectiveState C r 2 (intLen C r - 4)) (intLen C r - 4 + 2)
        (v10ColState C r (intLen C r - 4 + 2)) :=
    v10_effective_transition_of_total X.hS (by omega) (X.htot_all (by omega))
      (X.htot_all (by omega))
      (fun hsum hadd => by
        by_contra h6
        exact hnb ⟨hsum, hadd, by simpa using h6⟩)
  have hfin_eq := (frozenTransitions_mem hraw).2
  rw [hfin_eq] at hraw
  have h := finish_last_state_props hraw
  have hL : intLen C r - 3 = intLen C r - 4 + 1 := by omega
  have hf := v10_effective_state_fields (C := C) (r := r) 2 (intLen C r - 4 + 1)
  have ht := v10_effective_state_total (C := C) (r := r) (cap := 2) (n := intLen C r - 4 + 1)
    (X.htot_all (by omega))
  rw [hL]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← ht, hfin_eq]; exact h.2.1
  · rw [← hf.1, hfin_eq]; exact h.2.2.1
  · rw [← hf.2.2.1, hfin_eq]; exact h.2.2.2.1
  · rw [← hf.2.2.2.2.2, hfin_eq]; exact h.2.2.2.2.1
  · exact (cap2CntInv_of_frozenTransitions2 h.1).1

/-- The saturated `2!!` step as an (unfiltered) normalised advance. -/
theorem bad_step {j : ℕ} (hj : j ≤ intLen C r - 4) (h2 : 2 ≤ j) (hb : c2Bad C r j) :
    c2Col C r j = .st2 ∧ c2Br C r j = v10RawBranch C r j ∧
    c2Br C r j ∈ frozenBranches (c2St C r j) (j + 2) .st2 ∧
    c2St C r (j + 1) = frozenNormalize 2 (frozenAdvance (c2St C r j) (j + 2) .st2 (c2Br C r j)) ∧
    c2St C r (j + 1) = frozenNormalize 2 (v10RawState C r (j + 1)) := by
  have hD4 := X.hD4
  obtain ⟨hsum, hadd, h6⟩ := hb
  have hbr := (v10RawBranch_spec X.hS (n := j) (by omega)).1
  obtain ⟨hp, hc2, _⟩ := frozenBranches_set60 hbr (X.hno3 (j + 1) (by omega)) h6
  have heff : ∀ i, 2 ≤ i → v10EffectiveState C r 2 i = frozenNormalize 2 (v10RawState C r i) := by
    intro i hi
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
    rfl
  have hcol : c2Col C r j = .st2 := by
    rcases Nat.lt_or_eq_of_le hj with hlt | heq
    · rw [c2Col_lt hlt, hc2]
    · subst heq; rw [c2Col_last, hc2]; rfl
  have hbrE : c2Br C r j = v10RawBranch C r j := by
    rcases Nat.lt_or_eq_of_le hj with hlt | heq
    · rw [c2Br_lt hlt]
    · subst heq; rw [c2Br_last]
      exact frozenFinishBranch_of_ne_st1L hbr (by rw [hc2]; decide)
  have hst : c2St C r j = frozenNormalize 2 (v10RawState C r j) := by
    rw [c2St_le hj]; exact heff j h2
  have hsat : frozenNormalize 2 (frozenAdvance (frozenNormalize 2 (v10RawState C r j)) (j + 2)
      .st2 (v10RawBranch C r j)) = frozenNormalize 2 (v10RawState C r (j + 1)) := by
    rw [normalize_advance_sat _ _ _ _ (by decide) hsum hadd, v10RawState_succ, hc2]
  have hnext : c2St C r (j + 1) = frozenNormalize 2 (v10RawState C r (j + 1)) := by
    rcases Nat.lt_or_eq_of_le hj with hlt | heq
    · rw [c2St_le (by omega)]; exact heff (j + 1) (by omega)
    · subst heq
      rw [c2St_gt (by omega)]
      unfold c2SF
      rw [frozenFinishBranch_of_ne_st1L hbr (by rw [hc2]; decide), hc2, heff _ h2]
      exact hsat
  refine ⟨hcol, hbrE, ?_, ?_, hnext⟩
  · rw [hbrE, hst, frozenNormalize_branches 2 _ _ _ (X.htot_all (by omega)), ← hc2]; exact hbr
  · rw [hbrE, hst, hnext]; exact hsat.symm

/-- Final-state facts when the finish step is the saturated `2!!`. -/
theorem fin_bad (h2 : 2 ≤ intLen C r - 4) (hb : c2Bad C r (intLen C r - 4)) :
    (c2SF C r).total = (v10RawState C r (intLen C r - 3)).total ∧
    (c2SF C r).leftBusy = (v10RawState C r (intLen C r - 3)).leftBusy ∧
    (c2SF C r).age = (v10RawState C r (intLen C r - 3)).age ∧
    ((c2SF C r).prev = .st2 ↔ (v10RawState C r (intLen C r - 3)).prev = .st2) ∧
    Cap2CntInv (c2SF C r) := by
  have hD4 := X.hD4
  have hnext := (X.bad_step le_rfl h2 hb).2.2.2.2
  rw [c2St_gt (by omega)] at hnext
  have hL : intLen C r - 3 = intLen C r - 4 + 1 := by omega
  rw [hL, hnext]
  have htL := X.htot_all (k := intLen C r - 4 + 1) (by omega)
  have hnf := frozenNormalize_fields 2 (v10RawState C r (intLen C r - 4 + 1))
  exact ⟨frozenNormalize_total 2 _ htL, hnf.2.2.2.2.1, hnf.2.2.2.2.2.2.1, by rw [hnf.2.1],
    cap2CntInv_of_frozenNormalize2 htL⟩

/-- Either no step is saturated, or there is a unique saturated `2!!` with the frozen facts. -/
private theorem scenario : (∀ j < intLen C r - 3, ¬ c2Bad C r j) ∨
    ∃ kb, Ch2ASkipKbFacts C r kb ∧ c2Bad C r kb ∧ ∀ j < intLen C r - 3, c2Bad C r j → j = kb := by
  have hD4 := X.hD4
  by_cases hbad : ∃ k < intLen C r - 3, c2Bad C r k
  · right
    obtain ⟨kb, hkf⟩ := ch2A_skip_kb_facts X.hS X.hD4 X.hno3 X.htot (fun _ => X.hnd.1) hbad
    have huniq : ∀ j < intLen C r - 3, c2Bad C r j → j = kb := by
      rintro j hj ⟨hsum, hadd, h6⟩
      have hkl := hkf.hkb_lt
      have hk2 := hkf.hkb_ge2
      by_contra hne
      rcases Nat.lt_or_ge j (kb - 1) with h | h
      · have hm := v10RawState_total_mono X.hS (show j ≤ kb - 2 by omega)
          (show kb - 2 + 3 ≤ intLen C r by omega)
        have h0 := hkf.hkb_m2_tot0
        have hge := frozenState_total_ge_sum (v10RawState C r j)
        omega
      · rcases Nat.eq_or_lt_of_le h with h | h
        · rw [← h] at hsum
          have h1 := hkf.hrc_m1
          have h2 := hkf.hrt_m1
          omega
        · have hf := hkf.hpost_guard j (by omega) hj hsum hadd
          rw [hf] at h6; cases h6
    obtain ⟨k, hk, hbk⟩ := hbad
    have hkk := huniq k hk hbk
    subst hkk
    exact ⟨k, hkf, hbk, huniq⟩
  · left; intro j hj hb; exact hbad ⟨j, hj, hb⟩

/-- Shape of the node entering the skipped `2!!` pair (`kb = m + 2`). -/
private theorem skip_shape {m : ℕ} (hkf : Ch2ASkipKbFacts C r (m + 2))
    (hm : m + 2 ≤ intLen C r - 4) :
    (c2St C r (m + 1)).rClosed = 0 ∧ (c2St C r (m + 1)).rTele = 1 ∧
    (c2St C r (m + 1)).has60 = false ∧ (c2St C r (m + 1)).prev = .st2 ∧
    (c2St C r (m + 1)).atR.val = 0 ∧ (c2St C r (m + 1)).merged = false ∧
    c2Ba C r (m + 1) = 0 ∧ c2Fa C r (m + 1) = 1 ∧ c2Col C r (m + 1) = .st2 ∧
    (c2Br C r (m + 1)).set60 = true ∧ (c2Br C r (m + 1)).budget = .three ∧
    (v10RawState C r (m + 1)).total = 1 := by
  have hD4 := X.hD4
  have e1 : m + 2 - 1 = m + 1 := by omega
  have e2 : m + 2 - 2 = m := by omega
  have hrc := hkf.hrc_m1; have hrt := hkf.hrt_m1; have hh6 := hkf.hh6_m1
  have har := hkf.har_m1; have hp2 := hkf.hp2_m1; have hmg := hkf.hmg_m1
  have hbud := hkf.hbud_m1; have ht0 := hkf.hkb_m2_tot0
  rw [e1] at hrc hrt hh6 har hp2 hmg hbud
  rw [e2] at ht0
  have hpf := effectivePrefix_fields (m + 1) (v10RawState C r (m + 1))
  have hsf := v10_effective_state_fields (C := C) (r := r) 2 (m + 1)
  have hstE : c2St C r (m + 1) = v10EffectiveRawState C r (m + 1) := by
    rw [c2St_le (by omega)]
    exact frozenNormalize2_of_sum1 (hpf.1.trans hrc) (hpf.2.1.trans hrt)
  have hraw1 : (v10RawState C r (m + 1)).total = 1 := by
    unfold FrozenState.total runDefect; rw [hrc, hrt, hh6]; rfl
  have hcolm : v10ColState C r (m + 2) = .st2 := (v10RawState_prev (m + 1)).symm.trans hp2
  have hcolm1 : v10ColState C r (m + 3) = .st2 := (v10RawState_prev (m + 2)).symm.trans hkf.hkb_prev
  have hbrm1 : c2Br C r (m + 1) = v10RawBranch C r (m + 1) := c2Br_lt (by omega)
  have hba0 : c2Ba C r (m + 1) = 0 := by
    by_contra hne
    obtain ⟨kb', hkb', hTB, hs6, _⟩ := X.ba_inv (m + 1) (by omega) (by omega)
    have hge := frozenAdvance_total_ge2 (v10RawState C r kb') (kb' + 2) (v10RawBranch C r kb')
      (c := v10ColState C r (kb' + 2)) (by rw [hTB.2.2.1]; decide) hs6
    have hmono := v10RawState_total_mono X.hS (show kb' + 1 ≤ m + 1 by omega)
      (show m + 1 + 3 ≤ intLen C r by omega)
    rw [v10RawState_succ] at hmono
    omega
  have hfa0 : c2Fa C r m = 0 := by
    by_contra hne
    have := (X.fa_inv m (by omega)).1 (by omega)
    omega
  have hadd : (v10RawBranch C r m).addTele = 1 := by
    have hrt' := hrt
    rw [v10RawState_succ] at hrt'
    unfold frozenAdvance at hrt'; dsimp only at hrt'
    rw [hcolm] at hrt'
    simp only [reduceCtorEq, ↓reduceIte] at hrt'
    have hge := frozenState_total_ge_sum (v10RawState C r m)
    omega
  have hrcS : (c2St C r (m + 1)).rClosed = 0 := by rw [hstE]; exact hpf.1.trans hrc
  have hfa1 : c2Fa C r (m + 1) = 1 := by
    show CertRuleCh2A.ch2A_nextFAge (c2St C r (m + 1)) (c2Col C r m) (c2Br C r m) (c2Fa C r m) = 1
    rw [hfa0, c2Col_lt (by omega), c2Br_lt (by omega), hcolm]
    unfold CertRuleCh2A.ch2A_nextFAge
    simp [hrcS, hadd]
  refine ⟨hrcS, by rw [hstE]; exact hpf.2.1.trans hrt, by rw [hstE]; exact hpf.2.2.1.trans hh6,
    ?_, ?_, ?_, hba0, hfa1, ?_, ?_, ?_, hraw1⟩
  · rw [c2St_le (by omega)]; exact hsf.2.2.2.2.2.mpr hp2
  · rw [c2St_le (by omega), hsf.2.2.2.1]; exact har
  · rw [c2St_le (by omega), hsf.2.2.2.2.1]; exact hmg
  · rw [c2Col_lt (by omega)]; exact hcolm1
  · rw [hbrm1]
    have hb := (v10RawBranch_spec X.hS (n := m + 1) (by omega)).1
    rw [hcolm1] at hb
    exact frozenBranches_three_set60 hb hp2 hbud
  · rw [hbrm1]; exact hbud

end Ch2ACtx

end Ch2ATraj

section Ch2ARun

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X} {r : Fin (numIntervals C)}

/-- Output of the `ch2A` table run: a closed table agreeing with `ch2A_table iid` on graph nodes,
a control path of the cap-2 trajectory, and a final certificate target node carrying the exit
flags of the final state. -/
def Ch2ARunOut (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (cid iid : ℕ) : Prop :=
  ∃ (T : FixPoolTable) (ctrl : ℕ → ℕ), T.closedOK = true ∧
    (∀ k < CertRuleCh2A.ch2A_NG, T.poolAt k = (CertRuleCh2A.ch2A_table iid).poolAt k) ∧
    ctrl 0 = c2Gid C r 0 ∧
    (∀ k ≤ intLen C r - 4, (ctrl k, ctrl (k + 1),
      (c2Br C r k).params (c2St C r k) (c2Col C r k)) ∈ T.edges) ∧
    ctrl (intLen C r - 4 + 1) < CertRuleCh2A.ch2A_NG ∧
    ctrl (intLen C r - 4 + 1) ∈ CertRuleCh2A.ch2A_tgtNodes.get (cid - 269) ∧
    (CertRuleCh2A.ch2A_gFS.get (ctrl (intLen C r - 4 + 1))).prevPrev.hasR =
      (c2SF C r).prevPrev.hasR ∧
    (CertRuleCh2A.ch2A_gFS.get (ctrl (intLen C r - 4 + 1))).prev.hasR = (c2SF C r).prev.hasR ∧
    (CertRuleCh2A.ch2A_gFS.get (ctrl (intLen C r - 4 + 1))).prev.hasL = (c2SF C r).prev.hasL ∧
    (CertRuleCh2A.ch2A_gFS.get (ctrl (intLen C r - 4 + 1))).merged = (c2SF C r).merged

namespace Ch2ACtx

variable {cls : Ch2ACls} {cid : ℕ} (X : Ch2ACtx C r cls cid)
include X

lemma st0 : c2St C r 0 = frozenInit (effectiveFirst (v10ColState C r 1)) := by
  rw [c2St_le (Nat.zero_le _)]; exact v10_effective_init_eq (X.htot_all (Nat.zero_le _))

lemma age0 : -1 ≤ (c2St C r 0).age := by
  rw [X.st0]; cases effectiveFirst (v10ColState C r 1) <;> simp [frozenInit]

lemma keep_false (F : Ch2AFin C r cls) {j : ℕ} (hj : j ≤ intLen C r - 4) :
    ((decide (23 ≤ j + 1) && (c2St C r (j + 1)).leftBusy) ||
      (decide (37 ≤ j + 1) && (c2St C r (j + 1)).total == 2 && c2Aux C r (j + 1) == 0)) = false := by
  have h := X.keep F hj
  rw [Bool.not_eq_true'] at h
  exact h

/-- One regular (non-saturated) certificate step. -/
theorem reg_step (F : Ch2AFin C r cls) (iid : ℕ) {j : ℕ} (hj : j ≤ intLen C r - 4)
    (hnb : ¬ c2Bad C r j) (hlt : c2Gid C r j < CertRuleCh2A.ch2A_NG)
    (hag : -1 ≤ (c2St C r j).age) :
    c2Gid C r (j + 1) < CertRuleCh2A.ch2A_NG ∧ -1 ≤ (c2St C r (j + 1)).age ∧
    (c2Gid C r j, c2Gid C r (j + 1), (c2Br C r j).params (c2St C r j) (c2Col C r j)) ∈
      (CertRuleCh2A.ch2A_table iid).edges := by
  have hD4 := X.hD4
  have hD42 := (ch2ACanon_bounds X.hcid).2.2.1
  have htr := X.good_tr hj hnb
  have hst := CertRuleCh2A.ch2A_step_mem (iid := iid) (k := j) (s := c2St C r j)
    (s' := c2St C r (j + 1)) (c := c2Col C r j) (b := c2Br C r j) (aux := c2Aux C r j)
    (ba := c2Ba C r j) (fa := c2Fa C r j) (ox3 := c2Ox C r j) hlt (by omega) (X.col_ne3 hj)
    (X.st_cnt hj) hag (c2Aux_lt j) (c2Ba_lt j) (c2Fa_lt j) htr
    (X.allowed hj (frozenTransitions_mem htr).1 hnb) (X.keep F hj)
  exact ⟨hst.1, hst.2.1.2.1, hst.2.2⟩

/-- A run of regular steps keeps the node inside the graph. -/
theorem segment (F : Ch2AFin C r cls) (iid : ℕ) {a b : ℕ} (hb : b ≤ intLen C r - 3)
    (hgood : ∀ j, a ≤ j → j < b → ¬ c2Bad C r j)
    (hlt : c2Gid C r a < CertRuleCh2A.ch2A_NG) (hag : -1 ≤ (c2St C r a).age) :
    ∀ j, a ≤ j → j ≤ b → c2Gid C r j < CertRuleCh2A.ch2A_NG ∧ -1 ≤ (c2St C r j).age := by
  have hD4 := X.hD4
  intro j haj
  induction j, haj using Nat.le_induction with
  | base => intro _; exact ⟨hlt, hag⟩
  | succ i hi ih =>
    intro hib
    obtain ⟨h1, h2⟩ := ih (by omega)
    have h := X.reg_step F iid (j := i) (by omega) (hgood i hi (by omega)) h1 h2
    exact ⟨h.1, h.2.1⟩

/-- The final graph node is a certificate target with the exit flags of the final state. -/
theorem final_node (F : Ch2AFin C r cls)
    (hlt : c2Gid C r (intLen C r - 4 + 1) < CertRuleCh2A.ch2A_NG)
    (hag : -1 ≤ (c2St C r (intLen C r - 4 + 1)).age) :
    c2Gid C r (intLen C r - 4 + 1) ∈ CertRuleCh2A.ch2A_tgtNodes.get (cid - 269) ∧
    (CertRuleCh2A.ch2A_gFS.get (c2Gid C r (intLen C r - 4 + 1))).prevPrev.hasR =
      (c2SF C r).prevPrev.hasR ∧
    (CertRuleCh2A.ch2A_gFS.get (c2Gid C r (intLen C r - 4 + 1))).prev.hasR =
      (c2SF C r).prev.hasR ∧
    (CertRuleCh2A.ch2A_gFS.get (c2Gid C r (intLen C r - 4 + 1))).prev.hasL =
      (c2SF C r).prev.hasL ∧
    (CertRuleCh2A.ch2A_gFS.get (c2Gid C r (intLen C r - 4 + 1))).merged = (c2SF C r).merged := by
  have hD4 := X.hD4
  obtain ⟨_, hD7, _⟩ := ch2ACanon_bounds X.hcid
  have hSt : c2St C r (intLen C r - 4 + 1) = c2SF C r := c2St_gt (by omega)
  have hL : intLen C r - 4 + 1 = intLen C r - 3 := by omega
  have hcls : CertRuleCh2A.ch2A_clsOf (capAge (c2St C r (intLen C r - 4 + 1)))
      (c2Aux C r (intLen C r - 4 + 1)) = some cls := by
    rw [hSt, hL]; exact F.hclsF
  have hcid : ch2ACanon cls (intLen C r - 4 + 1 + 3) = some cid := by
    rw [show intLen C r - 4 + 1 + 3 = intLen C r by omega]; exact X.hcid
  have h := ch2A_tgt_mem (k := intLen C r - 4 + 1) (s := c2St C r (intLen C r - 4 + 1))
    (aux := c2Aux C r (intLen C r - 4 + 1)) (ba := c2Ba C r (intLen C r - 4 + 1))
    (fa := c2Fa C r (intLen C r - 4 + 1)) (ox3 := c2Ox C r (intLen C r - 4 + 1)) hlt
    (by rw [hSt]; exact F.hcntF) hag (c2Aux_lt _) (c2Ba_lt _) (c2Fa_lt _) (by omega) hcls hcid
  have hfs : CertRuleCh2A.ch2A_gFS.get (c2Gid C r (intLen C r - 4 + 1)) = capAge (c2SF C r) := by
    rw [← hSt]; exact h.2
  refine ⟨h.1, ?_, ?_, ?_, ?_⟩ <;> rw [hfs] <;> rfl

/-- Final-state facts in the saturation-free scenario. -/
theorem fin_N (hN : ∀ j < intLen C r - 3, ¬ c2Bad C r j) : Ch2AFin C r cls := by
  have hD4 := X.hD4
  obtain ⟨_, hD7, _⟩ := ch2ACanon_bounds X.hcid
  obtain ⟨htotF, hlbF, _, _, hcntF⟩ := X.fin_good (hN _ (by omega))
  obtain ⟨auxSeq, h0, hrec, _, hold⟩ := ch2A_cls_normal X.hS X.hD4 X.hT X.hno3 X.htot X.hcls
    (fun k hk hsum hadd => by
      by_contra h6
      exact hN k hk ⟨hsum, hadd, by simpa using h6⟩)
  have hclamp : ∀ j, j ≤ intLen C r - 3 →
      c2Aux C r j = if 23 ≤ j ∧ auxSeq j = 2 then 1 else auxSeq j := by
    intro j
    induction j with
    | zero =>
      intro _
      show (0 : ℕ) = _
      rw [h0]; simp
    | succ i ih =>
      intro hi
      have hi' : i ≤ intLen C r - 4 := by omega
      have hrec' : auxSeq (i + 1) = CertRuleTails.ch2A_nextAux i (c2St C r i) (c2St C r (i + 1))
          (c2Col C r i) (c2Br C r i) (auxSeq i) := by
        rw [hrec i]
        rcases Nat.lt_or_eq_of_le hi' with h | h
        · simp only [h, ↓reduceIte]
          rw [c2St_le hi', c2St_le (k := i + 1) (by omega), c2Col_lt h, c2Br_lt h]
        · subst h
          simp only [lt_irrefl, ↓reduceIte]
          rw [c2St_le le_rfl, c2St_gt (k := intLen C r - 4 + 1) (by omega), c2Col_last, c2Br_last]
      have hm := X.st_total_mono htotF hi'
      show CertRuleCh2A.ch2A_nextAux i (c2St C r i) (c2St C r (i + 1)) (c2Col C r i)
        (c2Br C r i) (c2Aux C r i) = _
      rw [ih (by omega), hrec']
      exact ch2A_nextAux_clamp _ _ _ _ _ _ hm.1 hm.2
  refine ⟨htotF, hlbF, hcntF, ?_⟩
  rw [hclamp _ le_rfl]
  have ht := ch2AClsMatches_total X.hcls
  rw [← htotF] at ht
  exact ch2A_clsOf_new_of_old (L := intLen C r - 3) (by omega) ht
    (by rw [show intLen C r - 3 + 3 = intLen C r by omega]; exact X.hcid) hold

/-- Final-state facts in the skipped-`2!!` scenario. -/
private theorem fin_S {kb : ℕ} (hkf : Ch2ASkipKbFacts C r kb) (hbk : c2Bad C r kb)
    (huniq : ∀ j < intLen C r - 3, c2Bad C r j → j = kb) : Ch2AFin C r cls := by
  have hD4 := X.hD4
  obtain ⟨_, hD7, _⟩ := ch2ACanon_bounds X.hcid
  have hkl := hkf.hkb_lt
  have hk2 := hkf.hkb_ge2
  obtain ⟨m, rfl⟩ : ∃ m, kb = m + 2 := ⟨kb - 2, by omega⟩
  have hfin : (c2SF C r).total = (v10RawState C r (intLen C r - 3)).total ∧
      (c2SF C r).leftBusy = (v10RawState C r (intLen C r - 3)).leftBusy ∧
      (c2SF C r).age = (v10RawState C r (intLen C r - 3)).age ∧
      ((c2SF C r).prev = .st2 ↔ (v10RawState C r (intLen C r - 3)).prev = .st2) ∧
      Cap2CntInv (c2SF C r) := by
    by_cases hn : m + 2 = intLen C r - 4
    · have hb' : c2Bad C r (intLen C r - 4) := by rw [← hn]; exact hbk
      exact X.fin_bad (by omega) hb'
    · exact X.fin_good (fun hb => hn (huniq _ (by omega) hb).symm)
  obtain ⟨htotF, hlbF, hageF, hprevF, hcntF⟩ := hfin
  obtain ⟨_, _, _, _, _, _, _, _, hcol1, _, hbud, hraw1⟩ := X.skip_shape hkf (by omega)
  have ht1 : (c2St C r (m + 1)).total = 1 := by rw [X.st_total (by omega)]; exact hraw1
  have hraw2 : (v10RawState C r (m + 2)).total = 2 := by
    have h1 := frozenState_total_ge_sum (v10RawState C r (m + 2))
    have h2 := X.htot_all (k := m + 2) (by omega)
    have h3 := hbk.1
    omega
  have ht2 : (c2St C r (m + 2)).total = 2 := by rw [X.st_total (by omega)]; exact hraw2
  have ha2 : c2Aux C r (m + 2) = 0 := by
    show CertRuleCh2A.ch2A_nextAux (m + 1) (c2St C r (m + 1)) (c2St C r (m + 2))
      (c2Col C r (m + 1)) (c2Br C r (m + 1)) (c2Aux C r (m + 1)) = 0
    unfold CertRuleCh2A.ch2A_nextAux
    simp [ht1, ht2, hbud]
  have hL0 := X.aux_zero_of_total2 htotF ha2 hraw2 (intLen C r - 3) (by omega) le_rfl
  refine ⟨htotF, hlbF, hcntF, ?_⟩
  rw [hL0]
  exact ch2A_cls_skip hD7 htotF hlbF hageF hprevF X.hcls hkf.hnd2b hkf.hL_tot2

/-- Run in the saturation-free scenario: the certificate table itself. -/
theorem run_N (F : Ch2AFin C r cls) (iid : ℕ) (hg0 : c2Gid C r 0 < CertRuleCh2A.ch2A_NG)
    (hN : ∀ j < intLen C r - 3, ¬ c2Bad C r j) : Ch2ARunOut C r cid iid := by
  have hD4 := X.hD4
  have hseg := X.segment F iid (a := 0) (b := intLen C r - 3) le_rfl (fun j _ hj => hN j hj)
    hg0 X.age0
  obtain ⟨hltL, hagL⟩ := hseg (intLen C r - 4 + 1) (Nat.zero_le _) (by omega)
  obtain ⟨hmem, f1, f2, f3, f4⟩ := X.final_node F hltL hagL
  refine ⟨CertRuleCh2A.ch2A_table iid, c2Gid C r, CertRuleCh2A.ch2A_closedOK iid,
    fun _ _ => rfl, rfl, fun k hk => ?_, hltL, hmem, f1, f2, f3, f4⟩
  obtain ⟨h1, h2⟩ := hseg k (Nat.zero_le _) (by omega)
  exact (X.reg_step F iid hk (hN k (by omega)) h1 h2).2.2

/-- Run in the skipped-`2!!` scenario: the saturated pair is routed through a bridge. -/
private theorem run_S (F : Ch2AFin C r cls) (iid : ℕ) (hg0 : c2Gid C r 0 < CertRuleCh2A.ch2A_NG)
    {kb : ℕ} (hkf : Ch2ASkipKbFacts C r kb) (hbk : c2Bad C r kb)
    (huniq : ∀ j < intLen C r - 3, c2Bad C r j → j = kb) : Ch2ARunOut C r cid iid := by
  have hD4 := X.hD4
  obtain ⟨_, hD7, hD42, _⟩ := ch2ACanon_bounds X.hcid
  have hkl := hkf.hkb_lt
  have hk2 := hkf.hkb_ge2
  obtain ⟨m, rfl⟩ : ∃ m, kb = m + 2 := ⟨kb - 2, by omega⟩
  have hmn : m + 2 ≤ intLen C r - 4 := by omega
  obtain ⟨hrc, hrt, hh6, hp, har, hmg, hba0, hfa1, hcol1, h61, _, _⟩ := X.skip_shape hkf hmn
  have hgoodlt : ∀ j, j ≠ m + 2 → j < intLen C r - 3 → ¬ c2Bad C r j :=
    fun j hne hj hb => hne (huniq j hj hb)
  -- first regular segment
  have hseg1 := X.segment F iid (a := 0) (b := m + 1) (by omega)
    (fun j _ hj => hgoodlt j (by omega) (by omega)) hg0 X.age0
  obtain ⟨hlt1, hag1⟩ := hseg1 (m + 1) (Nat.zero_le _) le_rfl
  -- first `2!!` (regular transition, but its successor is saturated)
  have htr1 := X.good_tr (j := m + 1) (by omega) (hgoodlt (m + 1) (by omega) (by omega))
  obtain ⟨hb1, hS1⟩ := frozenTransitions_mem htr1
  rw [hcol1] at hb1 hS1
  -- second (saturated) `2!!`
  obtain ⟨hcol2, hbrE2, hb2, hS2, _⟩ := X.bad_step hmn (by omega) hbk
  have h62 : (c2Br C r (m + 2)).set60 = true := by rw [hbrE2]; exact hbk.2.2
  have eS1 : CertRuleCh2A.ch2A_skS1 (m + 1) (c2St C r (m + 1)) (c2Br C r (m + 1)) =
      c2St C r (m + 2) := hS1.symm
  have eS2 : CertRuleCh2A.ch2A_skS2 (m + 1) (c2St C r (m + 1)) (c2Br C r (m + 1))
      (c2Br C r (m + 2)) = c2St C r (m + 3) := by
    unfold CertRuleCh2A.ch2A_skS2; rw [eS1]; exact hS2.symm
  have eA : CertRuleCh2A.ch2A_skAux2 (m + 1) (c2St C r (m + 1)) (c2Br C r (m + 1))
      (c2Br C r (m + 2)) (c2Aux C r (m + 1)) = c2Aux C r (m + 3) := by
    unfold CertRuleCh2A.ch2A_skAux2; rw [eS2, eS1]
    show _ = CertRuleCh2A.ch2A_nextAux (m + 2) (c2St C r (m + 2)) (c2St C r (m + 3))
      (c2Col C r (m + 2)) (c2Br C r (m + 2))
      (CertRuleCh2A.ch2A_nextAux (m + 1) (c2St C r (m + 1)) (c2St C r (m + 2))
        (c2Col C r (m + 1)) (c2Br C r (m + 1)) (c2Aux C r (m + 1)))
    rw [hcol1, hcol2]
  have eBa : CertRuleCh2A.ch2A_skBa2 (m + 1) (c2St C r (m + 1)) (c2Br C r (m + 1))
      (c2Br C r (m + 2)) (c2Ba C r (m + 1)) = c2Ba C r (m + 3) := by
    unfold CertRuleCh2A.ch2A_skBa2; rw [eS2, eS1]
    show _ = CertRuleCh2A.ch2A_nextBAge (c2St C r (m + 3)) (c2Col C r (m + 2)) (c2Br C r (m + 2))
      (CertRuleCh2A.ch2A_nextBAge (c2St C r (m + 2)) (c2Col C r (m + 1)) (c2Br C r (m + 1))
        (c2Ba C r (m + 1)))
    rw [hcol1, hcol2]
  have eFa : CertRuleCh2A.ch2A_skFa2 (m + 1) (c2St C r (m + 1)) (c2Br C r (m + 1))
      (c2Br C r (m + 2)) (c2Fa C r (m + 1)) = c2Fa C r (m + 3) := by
    unfold CertRuleCh2A.ch2A_skFa2; rw [eS2, eS1]
    show _ = CertRuleCh2A.ch2A_nextFAge (c2St C r (m + 3)) (c2Col C r (m + 2)) (c2Br C r (m + 2))
      (CertRuleCh2A.ch2A_nextFAge (c2St C r (m + 2)) (c2Col C r (m + 1)) (c2Br C r (m + 1))
        (c2Fa C r (m + 1)))
    rw [hcol1, hcol2]
  have eOx : CertRuleCh2A.ch2A_skOx2 (m + 1) (c2St C r (m + 1)) (c2Br C r (m + 1))
      (c2Br C r (m + 2)) (c2Ba C r (m + 1)) (c2Ox C r (m + 1)) = c2Ox C r (m + 3) := by
    unfold CertRuleCh2A.ch2A_skOx2; rw [eS2, eS1]
    show _ = CertRuleCh2A.ch2A_nextOx3 (c2St C r (m + 2)) (c2St C r (m + 3)) (c2Col C r (m + 2))
      (CertRuleCh2A.ch2A_nextBAge (c2St C r (m + 2)) (c2Col C r (m + 1)) (c2Br C r (m + 1))
        (c2Ba C r (m + 1)))
      (CertRuleCh2A.ch2A_nextOx3 (c2St C r (m + 1)) (c2St C r (m + 2)) (c2Col C r (m + 1))
        (c2Ba C r (m + 1)) (c2Ox C r (m + 1)))
    rw [hcol1, hcol2]
  have hb2' : c2Br C r (m + 2) ∈ frozenBranches
      (CertRuleCh2A.ch2A_skS1 (m + 1) (c2St C r (m + 1)) (c2Br C r (m + 1))) (m + 1 + 3) .st2 := by
    rw [eS1]; exact hb2
  have hreg1 : ∀ k ≤ m, (c2Gid C r k, c2Gid C r (k + 1),
      (c2Br C r k).params (c2St C r k) (c2Col C r k)) ∈ (CertRuleCh2A.ch2A_table iid).edges := by
    intro k hk
    obtain ⟨h1, h2⟩ := hseg1 k (Nat.zero_le _) (by omega)
    exact (X.reg_step F iid (by omega) (hgoodlt k (by omega) (by omega)) h1 h2).2.2
  by_cases hlast : m + 2 = intLen C r - 4
  · -- the saturated `2!!` is the finish step
    have hSF : c2St C r (m + 3) = c2SF C r := c2St_gt (by omega)
    have hclsK : CertRuleCh2A.ch2A_clsOf
        (capAge (CertRuleCh2A.ch2A_skS2 (m + 1) (c2St C r (m + 1)) (c2Br C r (m + 1))
          (c2Br C r (m + 2))))
        (CertRuleCh2A.ch2A_skAux2 (m + 1) (c2St C r (m + 1)) (c2Br C r (m + 1))
          (c2Br C r (m + 2)) (c2Aux C r (m + 1))) = some cls := by
      rw [eS2, eA, hSF, show m + 3 = intLen C r - 3 by omega]; exact F.hclsF
    have hcidK : ch2ACanon cls (m + 1 + 5) = some cid := by
      rw [show m + 1 + 5 = intLen C r by omega]; exact X.hcid
    obtain ⟨gS, hgS, hmem, f1, f2, f3, f4, T', hT'ok, hT'pool, hT'old, he1, he2⟩ :=
      CertRuleCh2A.ch2A_skip_last (iid := iid) (k := m + 1) (s := c2St C r (m + 1))
        (b1 := c2Br C r (m + 1)) (b2 := c2Br C r (m + 2)) (aux := c2Aux C r (m + 1))
        (ba := c2Ba C r (m + 1)) (fa := c2Fa C r (m + 1)) (ox3 := c2Ox C r (m + 1))
        hlt1 (X.st_cnt (by omega)) hag1 (c2Aux_lt _) hba0 hfa1 hrc hrt hh6 hp har hmg hb1 h61
        hb2' h62 hclsK hcidK
    rw [eS2, hSF] at f1 f2 f3 f4
    rw [eS1] at he2
    obtain ⟨ctrl, hctrl⟩ : ∃ ctrl : ℕ → ℕ, ∀ k, ctrl k =
        if k = m + 2 then CertRuleCh2A.ch2A_NG else if k = m + 3 then gS else c2Gid C r k :=
      ⟨_, fun _ => rfl⟩
    have hc_reg : ∀ k, k ≠ m + 2 → k ≠ m + 3 → ctrl k = c2Gid C r k := fun k h1 h2 => by
      rw [hctrl]; simp only [h1, h2, ↓reduceIte]
    have hc2 : ctrl (m + 2) = CertRuleCh2A.ch2A_NG := by rw [hctrl]; simp
    have hc3 : ctrl (m + 3) = gS := by rw [hctrl]; simp
    have hLn : intLen C r - 4 + 1 = m + 3 := by omega
    refine ⟨T', ctrl, hT'ok, hT'pool, hc_reg 0 (by omega) (by omega), fun k hk => ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    · by_cases hk1 : k ≤ m
      · rw [hc_reg k (by omega) (by omega), hc_reg (k + 1) (by omega) (by omega)]
        exact hT'old _ (hreg1 k hk1)
      · by_cases hk2 : k = m + 1
        · subst hk2
          rw [hc_reg (m + 1) (by omega) (by omega), show m + 1 + 1 = m + 2 from rfl, hc2, hcol1]
          exact he1
        · have hk3 : k = m + 2 := by omega
          subst hk3
          rw [hc2, show m + 2 + 1 = m + 3 from rfl, hc3, hcol2]
          exact he2
    · rw [hLn, hc3]; exact hgS
    · rw [hLn, hc3]; exact hmem
    · rw [hLn, hc3]; exact f1
    · rw [hLn, hc3]; exact f2
    · rw [hLn, hc3]; exact f3
    · rw [hLn, hc3]; exact f4
  · -- the trajectory continues after the saturated pair
    have hm3 : m + 3 ≤ intLen C r - 4 := by omega
    have hnb3 := hgoodlt (m + 3) (by omega) (by omega)
    have htr3 := X.good_tr (j := m + 3) hm3 hnb3
    have hal := X.allowed (j := m + 3) hm3 (frozenTransitions_mem htr3).1 hnb3
    have hkp := X.keep_false F (j := m + 3) hm3
    obtain ⟨hg3, hag3, T', hT'ok, hT'pool, hT'old, he1, he2, he3⟩ :=
      CertRuleCh2A.ch2A_skip_cont (iid := iid) (k := m + 1) (s := c2St C r (m + 1))
        (s3 := c2St C r (m + 4)) (c := c2Col C r (m + 3))
        (b1 := c2Br C r (m + 1)) (b2 := c2Br C r (m + 2)) (b3 := c2Br C r (m + 3))
        (aux := c2Aux C r (m + 1)) (ba := c2Ba C r (m + 1)) (fa := c2Fa C r (m + 1))
        (ox3 := c2Ox C r (m + 1))
        hlt1 (X.st_cnt (by omega)) hag1 (c2Aux_lt _) hba0 hfa1 hrc hrt hh6 hp har hmg hb1 h61
        hb2' h62 (X.col_ne3 hm3) (by rw [eS2]; exact htr3)
        (by rw [eS2, eBa, eFa, eOx]; exact hal) (by rw [eS2, eA]; exact hkp)
    rw [eS2, eA, eBa, eFa, eOx] at hg3 he3
    rw [eS1] at he2
    have hg4 : c2Gid C r (m + 4) < CertRuleCh2A.ch2A_NG := hg3
    have hseg2 := X.segment F iid (a := m + 4) (b := intLen C r - 3) le_rfl
      (fun j h1 h2 => hgoodlt j (by omega) h2) hg4 hag3
    obtain ⟨hltL, hagL⟩ := hseg2 (intLen C r - 4 + 1) (by omega) (by omega)
    obtain ⟨hmem, f1, f2, f3, f4⟩ := X.final_node F hltL hagL
    obtain ⟨ctrl, hctrl⟩ : ∃ ctrl : ℕ → ℕ, ∀ k, ctrl k =
        if k = m + 2 then CertRuleCh2A.ch2A_NG
        else if k = m + 3 then CertRuleCh2A.ch2A_NG + 1 else c2Gid C r k :=
      ⟨_, fun _ => rfl⟩
    have hc_reg : ∀ k, k ≠ m + 2 → k ≠ m + 3 → ctrl k = c2Gid C r k := fun k h1 h2 => by
      rw [hctrl]; simp only [h1, h2, ↓reduceIte]
    have hc2 : ctrl (m + 2) = CertRuleCh2A.ch2A_NG := by rw [hctrl]; simp
    have hc3 : ctrl (m + 3) = CertRuleCh2A.ch2A_NG + 1 := by rw [hctrl]; simp
    have hcL : ctrl (intLen C r - 4 + 1) = c2Gid C r (intLen C r - 4 + 1) :=
      hc_reg _ (by omega) (by omega)
    refine ⟨T', ctrl, hT'ok, hT'pool, hc_reg 0 (by omega) (by omega), fun k hk => ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    · by_cases hk1 : k ≤ m
      · rw [hc_reg k (by omega) (by omega), hc_reg (k + 1) (by omega) (by omega)]
        exact hT'old _ (hreg1 k hk1)
      · by_cases hk2 : k = m + 1
        · subst hk2
          rw [hc_reg (m + 1) (by omega) (by omega), show m + 1 + 1 = m + 2 from rfl, hc2, hcol1]
          exact he1
        · by_cases hk3 : k = m + 2
          · subst hk3
            rw [hc2, show m + 2 + 1 = m + 3 from rfl, hc3, hcol2]
            exact he2
          · by_cases hk4 : k = m + 3
            · subst hk4
              rw [hc3, hc_reg (m + 3 + 1) (by omega) (by omega)]
              exact he3
            · rw [hc_reg k (by omega) (by omega), hc_reg (k + 1) (by omega) (by omega)]
              obtain ⟨h1, h2⟩ := hseg2 k (by omega) (by omega)
              exact hT'old _ (X.reg_step F iid hk (hgoodlt k (by omega) (by omega)) h1 h2).2.2
    · rw [hcL]; exact hltL
    · rw [hcL]; exact hmem
    · rw [hcL]; exact f1
    · rw [hcL]; exact f2
    · rw [hcL]; exact f3
    · rw [hcL]; exact f4

/-- **Ch2A table run.** -/
theorem run (iid : ℕ) (hg0 : c2Gid C r 0 < CertRuleCh2A.ch2A_NG) : Ch2ARunOut C r cid iid := by
  rcases X.scenario with hN | ⟨kb, hkf, hbk, huniq⟩
  · exact X.run_N (X.fin_N hN) iid hg0 hN
  · exact X.run_S (X.fin_S hkf hbk huniq) iid hg0 hkf hbk huniq

end Ch2ACtx

end Ch2ARun

section Ch2AStep

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}

/-- Canon ids of the `ch2A` classes with no left flank. -/
def ch2ANoneLCids : List ℕ :=
  [269, 270, 271, 278, 279, 280, 281, 298, 299, 282, 283, 284, 285, 300, 301, 302, 303, 304]

def metaChkCh2ANoneL (m : V10NodeMeta) : Bool :=
  !(ch2ANoneLCids.contains m.canonId) || m.flL == .none

theorem metaChkCh2ANoneL_all : v10ExpectedRows.all metaChkCh2ANoneL = true := by decide

lemma ch2ACanon_noneL {cls : Ch2ACls} {D cid : ℕ} (hfl : cls.flL = .none)
    (h : ch2ACanon cls D = some cid) : ch2ANoneLCids.contains cid = true :=
  (v10Lookup_spec (P := fun c => ch2ANoneLCids.contains c = true) (Q := fun _ _ => True) h
    (by cases cls <;> first | (exact absurd hfl (by decide)) | decide)).1

/-- A mergeable incoming junction excludes the flank-less `ch2A` classes. -/
lemma ch2A_flL_ne_none {tR : FlankTagV9} {n : ℕ} (hn : n < 510) {cls : Ch2ACls} {D : ℕ}
    (hc : ch2ACanon cls D = some (v10DPCanon n))
    (hmg : FlankTagV9.mergeable tR (V10ExpectedMeta n).flL.tag = true) : cls.flL ≠ .none := by
  intro hfl
  have hcon : ch2ANoneLCids.contains (V10ExpectedMeta n).canonId = true := ch2ACanon_noneL hfl hc
  have hrow := meta_all_of_rows metaChkCh2ANoneL_all hn
  unfold metaChkCh2ANoneL at hrow
  rw [hcon] at hrow
  simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at hrow
  rw [hrow] at hmg
  cases tR <;> simp [V10FlankMeta.tag, FlankTagV9.mergeable] at hmg

variable {nodeGeom : ℕ → GeomBlockSpec} {I em : Fin (numIntervals C) → ℕ}
  {r0 : Fin (numIntervals C)} {rule : RuleSpec}
  {t eid pid_in pid_out em_in em_out : ℕ} {is_first : Bool}

/-- **Family 4 (`Ch2A`).** -/
theorem step_ch2A
    (X : StepCtx C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
    {r : Fin (numIntervals C)} (hr : r = cycShift (numIntervals_pos C) r0 t)
    {cls : Ch2ACls}
    (hcid : ch2ACanon cls (intLen C r) = some (v10DPCanon (rule.nodes[t]'X.ht)))
    (hS : CleanStrip C r) (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hno3 : ∀ m < intLen C r - 2, v10ColState C r (m + 1) ≠ .st3)
    (htot : (v10RawState C r (intLen C r - 3)).total ≤ 2)
    (hcls : Ch2AClsMatches C r cls) (hnd : Ch2ANoTwoBangDisjoint C r)
    (hlfP : cls.flL = .plain → LFreeAt C r)
    (hl1 : (cls = .L_d2b_1tau ∨ cls = .LR_d2b_TF ∨ cls = .LR_d2b_TT) → L1TauAt C r) :
    StepGoal C nodeGeom r0 rule t pid_in pid_out em_in em_out := by
  obtain ⟨hisCid, hD7, hD42, _⟩ := ch2ACanon_bounds hcid
  have hD4 : 4 ≤ intLen C r := by omega
  have Xc : Ch2ACtx C r cls (v10DPCanon (rule.nodes[t]'X.ht)) :=
    ⟨hS, hD4, hT, hno3, htot, hcls, hnd, hcid⟩
  have hcid0 : v10DPCanon (rule.nodes[t]'X.ht) ≠ 0 := by
    intro h0; rw [h0] at hisCid; exact absurd hisCid (by decide)
  have hlf : em_in = 1 → LFreeAt C r ∧ v10ColState C r 1 = .st2 := by
    intro h1
    have hj := (X.em1_in h1).2
    have hne := ch2A_flL_ne_none X.node_lt hcid hj.2.2.2.2.2.2.2
    have hLF : LFreeAt C r := by
      cases cls <;> first
        | exact absurd rfl hne
        | exact hlfP rfl
        | exact (hl1 (Or.inl rfl)).1
        | exact (hl1 (Or.inr (Or.inl rfl))).1
        | exact (hl1 (Or.inr (Or.inr rfl))).1
    refine ⟨hLF, c01_col_st2_of_card ?_ (hno3 0 (by omega))⟩
    rw [v10Upper_succ]; exact hLF.2.2
  obtain ⟨hiid, hpin, hem, hfirstE, A, hpo, hall⟩ :=
    CertRuleCh2A.ch2A_edge_sound X.heid X.hspec hisCid
  have hc1 := effectiveFirst_ne_st1L (v10ColState C r 1)
  have hc3 := effectiveFirst_ne_st3 (hno3 0 (by omega))
  have hG0 : c2Gid C r 0 = CertRuleCh2A.ch2A_gidOf 0
      (frozenInit (effectiveFirst (v10ColState C r 1))) 0 0 0 false := by
    show CertRuleCh2A.ch2A_gidOf 0 (c2St C r 0) 0 0 0 false = _
    rw [Xc.st0]
  have hg0 : c2Gid C r 0 < CertRuleCh2A.ch2A_NG := by
    rw [hG0]
    rcases hJ : poolGet pid_in with ⟨Jp, tl⟩
    cases Jp with
    | std P13 => exact (CertRuleCh2A.ch2A_init_std hiid (hpin.symm ▸ hJ) _ hc1 hc3).1
    | m1 P14 => exact (CertRuleCh2A.ch2A_init_m1 hiid (hpin.symm ▸ hJ) _ hc1 hc3).1
  have hinitS : ∀ P13 : List DP13, (poolGet pid_in).1 = .std P13 →
      poolLeBool DP10.leBool ((CertRuleCh2A.ch2A_table (CertRuleCh2A.ch2A_edgeIid.get eid)).poolAt
          (c2Gid C r 0))
        (poolInitRunFromFrontier (poolGet pid_in).2 (poolGet pid_in).2
          (effectiveFirst (v10ColState C r 1)).hasL (effectiveFirst (v10ColState C r 1)).qExt
          (poolPrepNonM1 (poolGet pid_in).2 true (t == 0) em_in P13)) = true := by
    intro P13 hJp
    have hpin' : poolGet (CertRuleCh2A.ch2A_inpPin.get (CertRuleCh2A.ch2A_edgeIid.get eid)) =
        (.std P13, (poolGet pid_in).2) := by rw [hpin, ← hJp]
    have h := (CertRuleCh2A.ch2A_init_std hiid hpin' _ hc1 hc3).2
    rw [hem, hfirstE, X.hfirst] at h
    rw [hG0]; exact h
  have hinitM : ∀ P14, (poolGet pid_in).1 = JuncPool.m1 P14 →
      poolLeBool DP10.leBool ((CertRuleCh2A.ch2A_table (CertRuleCh2A.ch2A_edgeIid.get eid)).poolAt
          (c2Gid C r 0))
        (poolInitRunFromM1 (decide (em_in = 2))
          (effectiveFirst (v10ColState C r 1)).hasL (decide (v10ColState C r 1 = .st2))
          (effectiveFirst (v10ColState C r 1)).qExt
          (if v10ColState C r 1 = .st2 then 1 else 2) P14) = true := by
    intro P14 hJp
    have hpin' : poolGet (CertRuleCh2A.ch2A_inpPin.get (CertRuleCh2A.ch2A_edgeIid.get eid)) =
        (.m1 P14, (poolGet pid_in).2) := by rw [hpin, ← hJp]
    have h := (CertRuleCh2A.ch2A_init_m1 hiid hpin' _ hc1 hc3).2
    rw [hem] at h
    simp only [effectiveFirst_st2_iff] at h
    rw [hG0]; exact h
  obtain ⟨T, ctrl, hTok, hTpool, hc0, hedge, hltL, hmem, f1, f2, f3, f4⟩ :=
    Xc.run (CertRuleCh2A.ch2A_edgeIid.get eid) hg0
  have hex := hall _ hmem hltL
  rw [f1, f2, f3, f4] at hex
  have hprev : (c2SF C r).prev = effectiveLast (v10ColState C r (intLen C r - 4 + 2)) := by
    unfold c2SF; rw [(frozenNormalize_fields 2 _).2.1]; rfl
  have his3 : (c2SF C r).prev.is3 = false := by
    rw [hprev]
    have hne := effectiveLast_ne_st3 (hno3 (intLen C r - 4 + 1) (by omega))
    cases hv : effectiveLast (v10ColState C r (intLen C r - 4 + 2)) <;>
      first | rfl | exact absurd hv hne
  refine step_clean_ctrl X hr hS (by omega) hT hcid0 hlf (cap := 2) T hTok ctrl
    (fun k hk => ?_) (fun _ => ?_) hpo
    (fun P13 hJp => ⟨fun h3 => absurd h3 (by omega), fun _ => by
      rw [hc0, hTpool _ hg0]; exact hinitS P13 hJp⟩)
    (fun P14 hJp => ⟨fun h3 => absurd h3 (by omega), fun _ => by
      rw [hc0, hTpool _ hg0]; exact hinitM P14 hJp⟩)
    (fun _ => ?_)
  · have h := hedge k (by omega)
    rw [c2Br_lt hk, c2St_le (by omega), c2Col_lt hk] at h
    have hp_eq : (v10RawBranch C r k).params (v10EffectiveState C r 2 k) (v10ColState C r (k + 2)) =
        (v10RawBranch C r k).params (v10EffectiveRawState C r k) (v10ColState C r (k + 2)) :=
      frozenNormalize_params 2 _ _ _
    rw [hp_eq] at h; exact h
  · have h := hedge (intLen C r - 4) le_rfl
    rw [c2Br_last, c2St_le le_rfl, c2Col_last] at h; exact h
  · show (em_out = 0 → poolLeBool DP13.leBool A (poolExtractRunToFrontier true
        (c2SF C r).prevPrev.hasR (c2SF C r).prev.hasR (c2SF C r).prev.hasL (c2SF C r).merged
        (c2SF C r).prev.is3 false 0 (T.poolAt (ctrl (intLen C r - 4 + 1)))) = true) ∧
      (em_out = 1 → poolLeBool DP13.leBool A (poolExtractRunToFrontier true
        (c2SF C r).prevPrev.hasR (c2SF C r).prev.hasR (c2SF C r).prev.hasL (c2SF C r).merged
        (c2SF C r).prev.is3 true 0 (T.poolAt (ctrl (intLen C r - 4 + 1)))) = true) ∧
      (em_out = 2 → poolLeBool DP13.leBool A (poolExtractRunToM1In true
        (c2SF C r).prevPrev.hasR (c2SF C r).prev.hasR (c2SF C r).prev.hasL (c2SF C r).merged
        (c2SF C r).prev.is3 (T.poolAt (ctrl (intLen C r - 4 + 1)))) = true)
    rw [his3, hTpool _ hltL]
    exact hex

end Ch2AStep

end Erdos1066.Lower19_72.OuterClassify
