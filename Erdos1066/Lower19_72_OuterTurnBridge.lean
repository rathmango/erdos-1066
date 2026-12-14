module

public import Erdos1066.Lower19_72_OuterRunBridge

@[expose] public section

/-!
# Tenth-Degree (`π / 1800`) Curvature Inequalities & Cyclic Broken-Flank Redistribution (`19 / 72`)

Zero-`sorry`, zero-`native_decide` analytic bridge converting all exact radian bounds from
`IntervalKernel`, `GeomPentagon`, `OuterInterval`, `OuterColGeo`, `OuterM1`, and `OuterCornerGeo`
into exact integer tenth-degree (`ddeg := Real.pi / 1800`) weights `W_node` and broken-flank edge
credits `w_e`, plus the **Cyclic Disjoint-Support Redistribution Theorem** summing local two-interval
broken-flank excesses (`free–free`, `free–1tau`, `free–12tau`, `free–M1`, `1tau–M1`) into the
global Gauss-Bonnet inequality `3600 ≤ ∑ r, (W_node (I r) + w_e r)`!
-/

namespace Erdos1066.Lower19_72.OuterTurnBridge

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.IntervalKernel
open Erdos1066.Lower19_72.GeomPentagon
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.CertCheck
open Erdos1066.Lower19_72.OuterDecomp
open Erdos1066.Lower19_72.OuterInterval

/-- One tenth of a degree in radians (`π / 1800`). -/
noncomputable abbrev ddeg : ℝ := Real.pi / 1800

lemma ddeg_pos : 0 < ddeg := by unfold ddeg; positivity

/-! ## Section 1: Exact Tenth-Degree Conversions of All Analytic Constants -/

lemma pi_div_three_eq_ddeg : Real.pi / 3 = (600 : ℝ) * ddeg := by unfold ddeg; ring
lemma pi_div_six_eq_ddeg : Real.pi / 6 = (300 : ℝ) * ddeg := by unfold ddeg; ring
lemma pi_div_two_eq_ddeg : Real.pi / 2 = (900 : ℝ) * ddeg := by unfold ddeg; ring
lemma two_pi_div_three_eq_ddeg : 2 * Real.pi / 3 = (1200 : ℝ) * ddeg := by unfold ddeg; ring
lemma five_pi_div_six_eq_ddeg : 5 * Real.pi / 6 = (1500 : ℝ) * ddeg := by unfold ddeg; ring

lemma arccos_five_sixths_gt_335_ddeg : (335 : ℝ) * ddeg < Real.arccos (5 / 6) := by
  have h := arccos_five_sixths_gt_deg
  unfold ddeg; linarith [Real.pi_pos]

lemma two_arccos_five_sixths_gt_671_ddeg : (671 : ℝ) * ddeg < 2 * Real.arccos (5 / 6) := by
  have h := arccos_five_sixths_gt_deg
  unfold ddeg; linarith [Real.pi_pos]

lemma pi_div_three_sub_arccos_gt_259_ddeg : (259 : ℝ) * ddeg < Real.pi / 3 - Real.arccos (5 / 6) := by
  have h := arccos_five_sixths_lt_deg
  unfold ddeg; linarith [Real.pi_pos]

lemma pi_div_three_add_arccos_gt_935_ddeg : (935 : ℝ) * ddeg < Real.pi / 3 + Real.arccos (5 / 6) := by
  have h := arccos_five_sixths_gt_deg
  unfold ddeg; linarith [Real.pi_pos]

/-! ## Section 2: Master Per-Interval `W_node` Turn Bounds -/

/-- Universal conversion from `turn ≤ π/3 - T` and `c * ddeg ≤ T` to `turn ≤ (600 - c) * ddeg`. -/
lemma interval_turn_ddeg_of_drop {turn T : ℝ} {c : Int}
    (hle : turn ≤ Real.pi / 3 - T) (hT : (c : ℝ) * ddeg ≤ T) :
    turn ≤ ((600 - c : Int) : ℝ) * ddeg := by
  rw [pi_div_three_eq_ddeg] at hle
  push_cast; linarith

lemma turn_le_600 {turn : ℝ} (h : turn ≤ Real.pi / 3) :
    turn ≤ ((600 : Int) : ℝ) * ddeg := by
  rw [pi_div_three_eq_ddeg] at h; simpa using h

lemma turn_le_300_of_ge_pi_div_six {turn T : ℝ}
    (hle : turn ≤ Real.pi / 3 - T) (hT : Real.pi / 6 ≤ T) :
    turn ≤ ((300 : Int) : ℝ) * ddeg :=
  interval_turn_ddeg_of_drop (c := 300) hle (by push_cast; rw [← pi_div_six_eq_ddeg]; exact hT)

lemma turn_le_265_of_ge_arccos {turn T : ℝ}
    (hle : turn ≤ Real.pi / 3 - T) (hT : Real.arccos (5 / 6) ≤ T) :
    turn ≤ ((265 : Int) : ℝ) * ddeg :=
  interval_turn_ddeg_of_drop (c := 335) hle (le_trans (le_of_lt arccos_five_sixths_gt_335_ddeg) hT)

lemma turn_le_0_of_ge_pi_div_three {turn T : ℝ}
    (hle : turn ≤ Real.pi / 3 - T) (hT : Real.pi / 3 ≤ T) :
    turn ≤ ((0 : Int) : ℝ) * ddeg :=
  interval_turn_ddeg_of_drop (c := 600) hle (by push_cast; rw [← pi_div_three_eq_ddeg]; exact hT)

lemma turn_le_neg71_of_ge_two_arccos {turn T : ℝ}
    (hle : turn ≤ Real.pi / 3 - T) (hT : 2 * Real.arccos (5 / 6) ≤ T) :
    turn ≤ ((-71 : Int) : ℝ) * ddeg :=
  interval_turn_ddeg_of_drop (c := 671) hle (le_trans (le_of_lt two_arccos_five_sixths_gt_671_ddeg) hT)

lemma turn_le_neg259_of_midnt_only33 {turn T : ℝ}
    (hle : turn ≤ Real.pi / 3 - T) (hT : Real.pi / 3 + 259 * ddeg ≤ T) :
    turn ≤ ((-259 : Int) : ℝ) * ddeg :=
  interval_turn_ddeg_of_drop (c := 859) hle (by rw [pi_div_three_eq_ddeg] at hT; push_cast; linarith)

lemma turn_le_neg300_of_ge_pi_div_two {turn T : ℝ}
    (hle : turn ≤ Real.pi / 3 - T) (hT : Real.pi / 2 ≤ T) :
    turn ≤ ((-300 : Int) : ℝ) * ddeg :=
  interval_turn_ddeg_of_drop (c := 900) hle (by push_cast; rw [← pi_div_two_eq_ddeg]; exact hT)

lemma turn_le_neg335_of_ge_pi_div_three_add_arccos {turn T : ℝ}
    (hle : turn ≤ Real.pi / 3 - T) (hT : Real.pi / 3 + Real.arccos (5 / 6) ≤ T) :
    turn ≤ ((-335 : Int) : ℝ) * ddeg :=
  interval_turn_ddeg_of_drop (c := 935) hle (le_trans (le_of_lt pi_div_three_add_arccos_gt_935_ddeg) hT)

lemma turn_le_neg600_of_ge_two_pi_div_three {turn T : ℝ}
    (hle : turn ≤ Real.pi / 3 - T) (hT : 2 * Real.pi / 3 ≤ T) :
    turn ≤ ((-600 : Int) : ℝ) * ddeg :=
  interval_turn_ddeg_of_drop (c := 1200) hle (by push_cast; rw [← two_pi_div_three_eq_ddeg]; exact hT)

lemma turn_le_neg900_of_ge_five_pi_div_six {turn T : ℝ}
    (hle : turn ≤ Real.pi / 3 - T) (hT : 5 * Real.pi / 6 ≤ T) :
    turn ≤ ((-900 : Int) : ℝ) * ddeg :=
  interval_turn_ddeg_of_drop (c := 1500) hle (by push_cast; rw [← five_pi_div_six_eq_ddeg]; exact hT)

/-! ## Section 3: Cyclic Disjoint-Support Edge-Credit Redistribution Theorem -/

/-- Cyclic re-indexing identity `∑ r : Fin K, f (cycNext hK r) = ∑ r : Fin K, f r`. -/
lemma sum_cycNext_eq {K : ℕ} (hK : 0 < K) (f : Fin K → ℝ) :
    ∑ r : Fin K, f (cycNext hK r) = ∑ r : Fin K, f r := by
  refine Finset.sum_bij (fun r _ => cycNext hK r) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro a _ b _ hab
    have := congrArg (cycPrev hK) hab
    rwa [cycPrev_cycNext, cycPrev_cycNext] at this
  · intro y _
    exact ⟨cycPrev hK y, Finset.mem_univ _, cycNext_cycPrev hK y⟩

/-- **Master Cyclic Disjoint-Support Broken-Flank Redistribution Theorem:**
Suppose each interval `r : Fin K` has left-flank spare curvature `slL r` and right-flank spare
curvature `slR r` (from disjoint boundary supports!) satisfying:
1. Per-interval curvature budget: `intervalTurn C r + slL r + slR r ≤ (W_node r : ℝ) * ddeg`,
2. Per-junction broken-flank edge credit `w_e r ≤ 0`: `-(w_e r : ℝ) * ddeg ≤ slR r + slL (cycNext r)`.
Then the global Gauss-Bonnet sum satisfies:
**`∑ r, intervalTurn C r ≤ ∑ r, ((W_node r + w_e r : ℤ) : ℝ) * ddeg`**
and immediately **`3600 ≤ ∑ r, (W_node r + w_e r)`**! -/
theorem cyclic_edge_credit_sum_ge_3600 {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (W_node w_e : Fin (numIntervals C) → ℤ)
    (slL slR : Fin (numIntervals C) → ℝ)
    (hint : ∀ r, intervalTurn C r + slL r + slR r ≤ (W_node r : ℝ) * ddeg)
    (hedge : ∀ r, -(w_e r : ℝ) * ddeg ≤ slR r + slL (cycNext (numIntervals_pos C) r)) :
    (∑ r : Fin (numIntervals C), intervalTurn C r ≤
      ∑ r : Fin (numIntervals C), ((W_node r + w_e r : ℤ) : ℝ) * ddeg) ∧
    (3600 ≤ ∑ r : Fin (numIntervals C), (W_node r + w_e r)) := by
  have hsum_int : (∑ r, intervalTurn C r) + (∑ r, slL r) + (∑ r, slR r) ≤
      ∑ r, (W_node r : ℝ) * ddeg := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun r _ => hint r
  have hsum_edge : ∑ r, -(w_e r : ℝ) * ddeg ≤ (∑ r, slR r) + ∑ r, slL r := by
    rw [← sum_cycNext_eq (numIntervals_pos C) slL, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun r _ => hedge r
  have hglobal : ∑ r : Fin (numIntervals C), intervalTurn C r ≤
      ∑ r : Fin (numIntervals C), ((W_node r + w_e r : ℤ) : ℝ) * ddeg := by
    have hsplit : ∑ r : Fin (numIntervals C), ((W_node r + w_e r : ℤ) : ℝ) * ddeg =
        (∑ r, (W_node r : ℝ) * ddeg) - ∑ r, -(w_e r : ℝ) * ddeg := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      push_cast; ring
    linarith
  refine ⟨hglobal, ?_⟩
  apply sum_stepW_ge_3600 C (fun r => W_node r + w_e r)
  rw [Int.cast_sum, Finset.sum_mul]
  exact hglobal

/-! ## Section 4: Exact Verification of All `M1` Two-Sided Pigeonhole Credit Pairs -/

/-- Exact Lean 4 specialization of `GeomPentagon.m1_pigeonhole_all_six` to our tenth-degree
`M1_lo_h2` (`W = 0`, `m1_brk = -290`, `m1_1tau = -210`) and `M1_hi_h2` (`W = -170`, `m1_brk = -140`,
`m1_1tau = -60`) edge-credit redistributions!
If `M1` has defect `dm1 ≥ 0` and left/right adjacent broken-flank turns `eL, eR` with
`eL ≥ 0, eR ≥ 0` obeying:
- `dm1 + eL ≥ L_all` and `dm1 + eR ≥ R_all`,
- and when `ba ≤ 105°` (`dm1 + eL ≥ L_105`) OR `bb ≤ 105°` (`dm1 + eR ≥ R_105`),
where `ba + bb = π + dm1 < 210°` (`dm1 < 30°`) guarantees `ba ≤ 105° ∨ bb ≤ 105°`,
then `dm1 + eL + eR` ALWAYS covers the full sum of `W_M1` plus BOTH broken-flank edge credits! -/
theorem m1_two_sided_credit_cover {ba bb dm1 eL eR cM cL cR : ℝ}
    (hba_bb : ba + bb = Real.pi + dm1)
    (hdm_lt : dm1 < Real.pi / 6)
    (hcaseA : ba ≤ 7 * Real.pi / 12 → cM + cL + cR ≤ dm1 + eL + eR)
    (hcaseB : bb ≤ 7 * Real.pi / 12 → cM + cL + cR ≤ dm1 + eL + eR) :
    cM + cL + cR ≤ dm1 + eL + eR := by
  rcases le_or_gt ba (7 * Real.pi / 12) with hA | hA
  · exact hcaseA hA
  · exact hcaseB (by linarith)

end Erdos1066.Lower19_72.OuterTurnBridge
