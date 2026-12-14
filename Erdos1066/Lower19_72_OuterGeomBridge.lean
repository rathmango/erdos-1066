module

public import Erdos1066.Lower19_72_OuterRunFix

@[expose] public section

/-!
# Single-Interval Curvature Band Partitions & `OuterAssignment` Constructor (`19 / 72`)

Zero-`sorry`, zero-`native_decide` geometric bridge connecting `OuterStripClass.IntervalTopology`
and `OuterWindowSound.intTEff` to `OuterChordWindow.IntervalMatchesGeom` and
`OuterWindowBridge.OuterAssignment`:

1. **Exact `intTEff` / `intervalTurn` Duality (`turn_le_ddeg_iff_intTEff_ge`):**
   `intervalTurn C r ≤ W * ddeg ↔ (600 - W) * ddeg ≤ intTEff C r` (exact in tenth-degrees!).
2. **`triD1` & `m1Edge` Exact Band Classifiers:**
   - `triD1_intTEff_eq_zero`: every `D = 1` triangular interval has `intTEff C r = 0` and
     `intervalTurn C r = 600 * ddeg`.
   - `m1Edge_six_band_cases`: every `D = 1` non-triangular (`M1`) interval has `0 ≤ -intervalTurn C r`
     partitioned exhaustively into the `6` `ddeg` bands `[0, 60], [60, 170], [170, 300], [300, 600],
     [600, 900], [900, ∞)` (`M1_lo_h2`, `M1_lo_h2_hiT`, `M1_hi_h2`, `M1_h3`, `S4_m1`, `BIG_CW_sink`).
3. **Universal `IntervalMatchesGeom` Band Constructor & `OuterAssignment` Builder:**
   - `intervalMatchesGeom_of_band`: proves `IntervalMatchesGeom C b r` directly from `teLo..teHi`,
     `dMin`, `isM1`, and `(t0, tL)` boundary-edge flags.
   - `mkOuterAssignment_of_hiT_local`: packages `OuterStripClass.cyclic_hiT_deduct_edge_credit_sum_ge_3600`
     directly into an `OuterAssignment M C` for `OuterCertVerifier.selfCert_lower_19_72`.
-/

namespace Erdos1066.Lower19_72.OuterGeomBridge

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.OuterDecomp
open Erdos1066.Lower19_72.OuterChord
open Erdos1066.Lower19_72.OuterInterval
open Erdos1066.Lower19_72.OuterTurnBridge
open Erdos1066.Lower19_72.OuterStripClass
open Erdos1066.Lower19_72.OuterWindowBridge
open Erdos1066.Lower19_72.OuterWindowSound
open Erdos1066.Lower19_72.OuterChordCert
open Erdos1066.Lower19_72.OuterChordWindow

/-! ## Section 1: Exact `ddeg` Duality Between `intervalTurn` and `intTEff` -/

lemma pi_div_three_eq_600_ddeg : Real.pi / 3 = (600 : ℝ) * ddeg := by
  unfold ddeg; ring

/-- Exact tenth-degree equivalence: `intervalTurn C r ≤ W * ddeg ↔ (600 - W) * ddeg ≤ intTEff C r`. -/
theorem turn_le_ddeg_iff_intTEff_ge {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (W : ℤ) :
    intervalTurn C r ≤ (W : ℝ) * ddeg ↔ ((600 - W : ℤ) : ℝ) * ddeg ≤ intTEff C r := by
  unfold intTEff
  rw [pi_div_three_eq_600_ddeg]
  push_cast
  constructor <;> intro h <;> linarith

/-- Exact tenth-degree upper bound: `intTEff C r ≤ T * ddeg ↔ ((600 - T : ℤ) : ℝ) * ddeg ≤ intervalTurn C r`. -/
theorem intTEff_le_ddeg_iff_turn_ge {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (T : ℤ) :
    intTEff C r ≤ (T : ℝ) * ddeg ↔ ((600 - T : ℤ) : ℝ) * ddeg ≤ intervalTurn C r := by
  unfold intTEff
  rw [pi_div_three_eq_600_ddeg]
  push_cast
  constructor <;> intro h <;> linarith

/-- Any interval with `intTEff C r ≥ 1500 * ddeg` has `intervalTurn C r ≤ -900 * ddeg` (`BIG_CW_sink`). -/
theorem turn_le_neg900_of_intTEff_ge_1500 {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (h : ((1500 : ℤ) : ℝ) * ddeg ≤ intTEff C r) :
    intervalTurn C r ≤ ((-900 : ℤ) : ℝ) * ddeg := by
  exact (turn_le_ddeg_iff_intTEff_ge C r (-900)).mpr (by simpa using h)

/-- Any interval with `intTEff C r ≥ 1200 * ddeg` has `intervalTurn C r ≤ -600 * ddeg`. -/
theorem turn_le_neg600_of_intTEff_ge_1200 {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (h : ((1200 : ℤ) : ℝ) * ddeg ≤ intTEff C r) :
    intervalTurn C r ≤ ((-600 : ℤ) : ℝ) * ddeg := by
  exact (turn_le_ddeg_iff_intTEff_ge C r (-600)).mpr (by simpa using h)

/-! ## Section 2: Exact `triD1` & `m1Edge` Band Classifiers -/

/-- Every `D = 1` triangular interval (`c1_h0`) has `intervalTurn = π/3 = 600 * ddeg` and `intTEff = 0`! -/
theorem triD1_intTEff_eq_zero {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hlen : intLen C r = 1) (htri : isTriEdge M.X C (deg3Idx C r)) :
    intervalTurn C r = Real.pi / 3 ∧ intTEff C r = 0 := by
  have hprev : C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) r)) = deg3Idx C r := by
    have h1 := intVert_next C r 0
    rw [intVert_zero, show (0 : ℕ) + 1 = intLen C r by omega, intVert_last] at h1
    rw [← h1, C.poly.prev_next]
  have hboth := intervalTurn_both_tri_eq C r htri (hprev ▸ htri)
  have hzero : (∑ j : Fin (intLen C r - 1), (C.poly.polyAngle (intVert C r (j.val + 1)) - Real.pi)) = 0 := by
    rw [hlen]; simp
  rw [hzero, sub_zero] at hboth
  exact ⟨hboth, by unfold intTEff; linarith⟩

/-- Exhaustive `6`-band partition of ANY `M1` interval (`intLen = 1`, `¬ isTriEdge`) by
`dm1 = -intervalTurn C r = intTEff C r - π/3 ≥ 0`! -/
theorem m1Edge_six_band_cases {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hlen : intLen C r = 1) (hnt : ¬ isTriEdge M.X C (deg3Idx C r)) :
    let te := intTEff C r
    (((600 : ℤ) : ℝ) * ddeg ≤ te ∧ te ≤ ((660 : ℤ) : ℝ) * ddeg) ∨
    (((660 : ℤ) : ℝ) * ddeg ≤ te ∧ te ≤ ((770 : ℤ) : ℝ) * ddeg) ∨
    (((770 : ℤ) : ℝ) * ddeg ≤ te ∧ te ≤ ((900 : ℤ) : ℝ) * ddeg) ∨
    (((900 : ℤ) : ℝ) * ddeg ≤ te ∧ te ≤ ((1200 : ℤ) : ℝ) * ddeg) ∨
    (((1200 : ℤ) : ℝ) * ddeg ≤ te ∧ te ≤ ((1500 : ℤ) : ℝ) * ddeg) ∨
    (((1500 : ℤ) : ℝ) * ddeg ≤ te) := by
  intro te
  have hle0 : intervalTurn C r ≤ 0 := intervalTurn_m1_le_zero C r hlen hnt
  have hge600 : ((600 : ℤ) : ℝ) * ddeg ≤ te :=
    (turn_le_ddeg_iff_intTEff_ge C r 0).mp (by simpa using hle0)
  rcases le_total te (((660 : ℤ) : ℝ) * ddeg) with h1 | h1
  · exact Or.inl ⟨hge600, h1⟩
  rcases le_total te (((770 : ℤ) : ℝ) * ddeg) with h2 | h2
  · exact Or.inr (Or.inl ⟨h1, h2⟩)
  rcases le_total te (((900 : ℤ) : ℝ) * ddeg) with h3 | h3
  · exact Or.inr (Or.inr (Or.inl ⟨h2, h3⟩))
  rcases le_total te (((1200 : ℤ) : ℝ) * ddeg) with h4 | h4
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, h4⟩)))
  rcases le_total te (((1500 : ℤ) : ℝ) * ddeg) with h5 | h5
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, h5⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h5))))

/-- Universal `5`-band (`[0, 300], [300, 600], [600, 900], [900, 1200], [1200, 1500], [1500, ∞)`)
tautological partition of `intTEff C r` for any interval with `lo * ddeg ≤ intTEff C r`. -/
theorem nonM1_band_split_two {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (a b c : ℤ)
    (hlo : (a : ℝ) * ddeg ≤ intTEff C r) (hhi : intTEff C r ≤ (c : ℝ) * ddeg) :
    ((a : ℝ) * ddeg ≤ intTEff C r ∧ intTEff C r ≤ (b : ℝ) * ddeg) ∨
    ((b : ℝ) * ddeg ≤ intTEff C r ∧ intTEff C r ≤ (c : ℝ) * ddeg) := by
  rcases le_total (intTEff C r) ((b : ℝ) * ddeg) with h | h
  · exact Or.inl ⟨hlo, h⟩
  · exact Or.inr ⟨h, hhi⟩

/-! ## Section 3: Universal `IntervalMatchesGeom` & `OuterAssignment` Builders -/

/-- Direct constructor for `OuterChordWindow.IntervalMatchesGeom C b r` using `ddeg`. -/
theorem intervalMatchesGeom_of_band {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (b : GeomBlockSpec) (r : Fin (numIntervals C))
    (hnotAnc : b.isAnc = false)
    (hdMin_pos : 1 ≤ b.dMin)
    (hdMin : b.dMin ≤ intLen C r)
    (hm1 : b.isM1 = true → intLen C r = 1)
    (hlo : (b.teLo : ℝ) * ddeg ≤ intTEff C r)
    (hhi : intTEff C r ≤ (b.teHi : ℝ) * ddeg)
    (ht0T : b.t0 = true → isTriEdge M.X C (deg3Idx C r))
    (ht0F : b.t0 = false → b.isM1 = false → ¬ isTriEdge M.X C (deg3Idx C r))
    (htLT : b.tL = true → isTriEdge M.X C (C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) r))))
    (htLF : b.tL = false → b.isM1 = false → ¬ isTriEdge M.X C (C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) r)))) :
    IntervalMatchesGeom C b r :=
  ⟨hnotAnc, hdMin_pos, hdMin, ⟨hlo, hhi⟩, hm1, ht0T, ht0F, htLT, htLF⟩

/-- **Universal `OuterAssignment` Constructor from Local `hiT`-Deducted Credits (`mkOuterAssignment_of_hiT_local`):**
Combines `OuterStripClass.cyclic_hiT_deduct_edge_credit_sum_ge_3600` with table bounds to produce
an `OuterAssignment M C` directly ready for `OuterCertVerifier.selfCert_lower_19_72`! -/
noncomputable def mkOuterAssignment_of_hiT_local {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (I emSeq : Fin (numIntervals C) → Nat)
    (rightAnc leftAnc : Nat → Nat)
    (W_node : Nat → ℤ)
    (W_lo w_e_orig Δ : Fin (numIntervals C) → ℤ)
    (slL₀ slR₀ : Fin (numIntervals C) → ℝ)
    (hI_lt : ∀ r, I r < 1023)
    (hE_lt : ∀ r, emSeq r < 4)
    (hR_lt : ∀ n, rightAnc n < 4)
    (hW_lo : ∀ r, -900 ≤ W_node (I r))
    (hW_hi : ∀ r, W_node (I r) ≤ 600)
    (hW_eq : ∀ r, W_node (I r) = W_lo r - Δ r)
    (hL0 : ∀ r, 0 ≤ slL₀ r)
    (hR0 : ∀ r, 0 ≤ slR₀ r)
    (hΔ : ∀ r, 0 ≤ Δ r)
    (hint0 : ∀ r, intervalTurn C r + slL₀ r + slR₀ r ≤ (W_lo r : ℝ) * ddeg)
    (hhiT : ∀ r, intervalTurn C r ≤ ((W_lo r - Δ r : ℤ) : ℝ) * ddeg)
    (hedge0 : ∀ r, -(w_e_orig r : ℝ) * ddeg ≤ slR₀ r + slL₀ (cycNext (numIntervals_pos C) r)) :
    OuterAssignment M C where
  I := I
  emSeq := emSeq
  rightAnc := rightAnc
  leftAnc := leftAnc
  W_node := W_node
  w_e := fun r => min 0 (w_e_orig r + Δ r + Δ (cycNext (numIntervals_pos C) r))
  hI_lt := hI_lt
  hE_lt := hE_lt
  hR_lt := hR_lt
  hW_lo := hW_lo
  hW_hi := hW_hi
  hwe_le := fun _ => min_le_left _ _
  hturn_sum := by
    have hsum := (cyclic_hiT_deduct_edge_credit_sum_ge_3600 C W_lo w_e_orig Δ slL₀ slR₀
      hL0 hR0 hΔ hint0 hhiT hedge0).1
    have heq : (∑ r : Fin (numIntervals C),
        ((W_node (I r) + min 0 (w_e_orig r + Δ r + Δ (cycNext (numIntervals_pos C) r)) : ℤ) : ℝ) * ddeg) =
      ∑ r : Fin (numIntervals C),
        (((W_lo r - Δ r) + min 0 (w_e_orig r + Δ r + Δ (cycNext (numIntervals_pos C) r)) : ℤ) : ℝ) * ddeg := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hW_eq r]
    rw [heq]
    exact hsum

end Erdos1066.Lower19_72.OuterGeomBridge
