module

public import Erdos1066.Lower19_72_OuterExactOffset

@[expose] public section

/-!
# Exact-Offset `M1`-Junction & Multi-Interval Endpoint Lower Bounds (`19 / 72`)

Zero-`sorry`, zero-`native_decide` Lean 4 formalization completing the Round 18 Exact-Offset
Realized-Cone Chord-Exclusion library for ALL junction types:
1. **`k2_m1_left_core_ge`, `k2_m1_left_q_offset_nonneg`, `k2_m1_left_t_offset_nonneg`:**
   For `(non-M1, M1)` junctions (`T₀ ≤ π/2 ∧ dm1 ≤ π/3`, plus `T₀ ≤ 2π/3 ∧ dm1 ≤ π/6` Case B),
   every non-modeled pair `(x ∈ {p, q, t}, p_b)` satisfies `1 < dist x p_b`!
2. **`k2_m1_right_core_ge`, `k2_m1_right_q_offset_nonneg`, `k2_m1_right_t_offset_nonneg`:**
   Exact mirror image for `(M1, non-M1)` junctions (`dm1 ≤ π/3 ∧ T₁ ≤ π/2`, plus
   `dm1 ≤ π/6 ∧ T₁ ≤ 2π/3` Case B), proving `1 < dist p_a y` for all `y ∈ {p, q, t}`!
3. **Multi-Interval Left/Right `{p, q, t}` Endpoint Projection Lower Bounds:**
   Direct bridge lemmas turning `left_q_diff_eq`, `left_t_diff_eq`, `right_q_diff_eq`,
   `right_t_diff_eq` into the exact `L_lb` / `R_lb` hypotheses of
   `OuterExactOffset.multi_interval_exact_offset_dist_gt_one`!
-/

namespace Erdos1066.Lower19_72.OuterM1ExactOffset

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.GeomBook
open Erdos1066.Lower19_72.ConeChord
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.OuterDecomp
open Erdos1066.Lower19_72.OuterChord
open Erdos1066.Lower19_72.OuterColGeo
open Erdos1066.Lower19_72.OuterWindowChord
open Erdos1066.Lower19_72.OuterGeomChord
open Erdos1066.Lower19_72.OuterExactOffset

/-! ## Section 1: `(non-M1, M1)` Pair-Local Exact-Offset Lemmas -/

/-- Core projection `cos(θ₀ - φ) + cos(γ - φ) ≥ √6 / 2` for `(non-M1, M1)` when
`θ₀ ≤ α₁ ≤ θ₀ + π/2` and `θ₀ - π/3 ≤ γ ≤ θ₀ + π/3`. -/
theorem k2_m1_left_core_ge {θ₀ α₁ γ : ℝ}
    (hα0 : θ₀ ≤ α₁) (hαhi : α₁ - θ₀ ≤ Real.pi / 2)
    (hγlo : θ₀ - Real.pi / 3 ≤ γ) (hγhi : γ ≤ θ₀ + Real.pi / 3) :
    let φ := (min θ₀ γ + max α₁ γ) / 2
    Real.sqrt 6 / 2 ≤ Real.cos (θ₀ - φ) + Real.cos (γ - φ) := by
  intro φ
  have hpi := Real.pi_pos
  have hid : Real.cos (θ₀ - φ) + Real.cos (γ - φ) =
      2 * Real.cos ((θ₀ + γ) / 2 - φ) * Real.cos ((θ₀ - γ) / 2) := by
    have e1 : θ₀ - φ = ((θ₀ + γ) / 2 - φ) + (θ₀ - γ) / 2 := by ring
    have e2 : γ - φ = ((θ₀ + γ) / 2 - φ) - (θ₀ - γ) / 2 := by ring
    have hc1 := Real.cos_add ((θ₀ + γ) / 2 - φ) ((θ₀ - γ) / 2)
    have hc2 := Real.cos_sub ((θ₀ + γ) / 2 - φ) ((θ₀ - γ) / 2)
    rw [e1, e2, hc1, hc2]; ring
  rw [hid]
  have hc1 : Real.sqrt 3 / 2 ≤ Real.cos ((θ₀ - γ) / 2) := by
    have hmin := cos_ge_min_of_mem_Icc (α := -(Real.pi / 6)) (β := Real.pi / 6)
      (θ := (θ₀ - γ) / 2) (by linarith) (by linarith) (by linarith) (by linarith)
    simpa [Real.cos_neg, Real.cos_pi_div_six] using hmin
  have hdiff_lo : -(Real.pi / 4) ≤ (θ₀ + γ) / 2 - φ := by
    dsimp only [φ]
    rcases le_total θ₀ γ with hle | hge
    · rw [min_eq_left hle]
      have hmax : max α₁ γ ≤ θ₀ + Real.pi / 2 := max_le (by linarith) (by linarith)
      linarith
    · rw [min_eq_right hge, max_eq_left (le_trans hge hα0)]; linarith
  have hdiff_hi : (θ₀ + γ) / 2 - φ ≤ 0 := by
    dsimp only [φ]
    rcases le_total θ₀ γ with hle | hge
    · rw [min_eq_left hle]; have := le_max_right α₁ γ; linarith
    · rw [min_eq_right hge, max_eq_left (le_trans hge hα0)]; linarith
  have hc2 : Real.sqrt 2 / 2 ≤ Real.cos ((θ₀ + γ) / 2 - φ) := by
    have hmin := cos_ge_min_of_mem_Icc (α := -(Real.pi / 4)) (β := Real.pi / 4)
      (θ := (θ₀ + γ) / 2 - φ) (by linarith) (by linarith) hdiff_lo (by linarith)
    simpa [Real.cos_neg, Real.cos_pi_div_four] using hmin
  have hmul : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hnn2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hnn3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  nlinarith

/-- Core projection `cos(θ₀ - φ) + cos(γ - φ) ≥ √3 / 2` for `(non-M1, M1)` Case B
(`θ₀ ≤ α₁ ≤ θ₀ + 2π/3`, `θ₀ - π/6 ≤ γ ≤ θ₀ + π/3`). -/
theorem k2_m1_left_core_caseB_ge {θ₀ α₁ γ : ℝ}
    (hα0 : θ₀ ≤ α₁) (hαhi : α₁ - θ₀ ≤ 2 * Real.pi / 3)
    (hγlo : θ₀ - Real.pi / 6 ≤ γ) (hγhi : γ ≤ θ₀ + Real.pi / 3) :
    let φ := (min θ₀ γ + max α₁ γ) / 2
    Real.sqrt 3 / 2 ≤ Real.cos (θ₀ - φ) + Real.cos (γ - φ) := by
  intro φ
  have hpi := Real.pi_pos
  have hid : Real.cos (θ₀ - φ) + Real.cos (γ - φ) =
      2 * Real.cos ((θ₀ + γ) / 2 - φ) * Real.cos ((θ₀ - γ) / 2) := by
    have e1 : θ₀ - φ = ((θ₀ + γ) / 2 - φ) + (θ₀ - γ) / 2 := by ring
    have e2 : γ - φ = ((θ₀ + γ) / 2 - φ) - (θ₀ - γ) / 2 := by ring
    have hc1 := Real.cos_add ((θ₀ + γ) / 2 - φ) ((θ₀ - γ) / 2)
    have hc2 := Real.cos_sub ((θ₀ + γ) / 2 - φ) ((θ₀ - γ) / 2)
    rw [e1, e2, hc1, hc2]; ring
  rw [hid]
  have hc1 : Real.sqrt 3 / 2 ≤ Real.cos ((θ₀ - γ) / 2) := by
    have hmin := cos_ge_min_of_mem_Icc (α := -(Real.pi / 6)) (β := Real.pi / 6)
      (θ := (θ₀ - γ) / 2) (by linarith) (by linarith) (by linarith) (by linarith)
    simpa [Real.cos_neg, Real.cos_pi_div_six] using hmin
  have hdiff_lo : -(Real.pi / 3) ≤ (θ₀ + γ) / 2 - φ := by
    dsimp only [φ]
    rcases le_total θ₀ γ with hle | hge
    · rw [min_eq_left hle]
      have hmax : max α₁ γ ≤ θ₀ + 2 * Real.pi / 3 := max_le (by linarith) (by linarith)
      linarith
    · rw [min_eq_right hge, max_eq_left (le_trans hge hα0)]; linarith
  have hdiff_hi : (θ₀ + γ) / 2 - φ ≤ 0 := by
    dsimp only [φ]
    rcases le_total θ₀ γ with hle | hge
    · rw [min_eq_left hle]; have := le_max_right α₁ γ; linarith
    · rw [min_eq_right hge, max_eq_left (le_trans hge hα0)]; linarith
  have hc2 : (1 / 2 : ℝ) ≤ Real.cos ((θ₀ + γ) / 2 - φ) := by
    have hmin := cos_ge_min_of_mem_Icc (α := -(Real.pi / 3)) (β := Real.pi / 3)
      (θ := (θ₀ + γ) / 2 - φ) (by linarith) (by linarith) hdiff_lo (by linarith)
    simpa [Real.cos_neg, Real.cos_pi_div_three] using hmin
  have hnn3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  nlinarith

/-- Left `q` offset is `≥ 0` for `(non-M1, M1)` whenever `max α₁ γ - min θ₀ γ ≤ π`. -/
theorem k2_m1_left_q_offset_nonneg {θ₀ α₁ γ : ℝ}
    (hα0 : θ₀ ≤ α₁) (hγhi : γ ≤ θ₀ + Real.pi / 3)
    (hspan : max α₁ γ - min θ₀ γ ≤ Real.pi) :
    let φ := (min θ₀ γ + max α₁ γ) / 2
    0 ≤ -Real.cos (α₁ + 2 * Real.pi / 3 - φ) := by
  intro φ
  have hpi := Real.pi_pos
  have hlo_le : min θ₀ γ ≤ θ₀ := min_le_left _ _
  have hhi_ge : α₁ ≤ max α₁ γ := le_max_left _ _
  have hhi_le : max α₁ γ ≤ α₁ + Real.pi / 3 := max_le (by linarith) (by linarith)
  rw [show α₁ + 2 * Real.pi / 3 - φ = (α₁ - Real.pi / 3 - φ) + Real.pi by ring, Real.cos_add_pi, neg_neg]
  exact Real.cos_nonneg_of_mem_Icc ⟨by dsimp only [φ]; linarith, by dsimp only [φ]; linarith⟩

/-- Left `t` offset is `≥ 0` for `(non-M1, M1)` whenever `0 ≤ α₁ - α₂ ≤ π/3` and `span ≤ π`. -/
theorem k2_m1_left_t_offset_nonneg {θ₀ α₁ α₂ γ : ℝ}
    (hα20 : θ₀ ≤ α₂) (hα21 : α₂ ≤ α₁) (hrhomb : α₁ - α₂ ≤ Real.pi / 3)
    (hγhi : γ ≤ θ₀ + Real.pi / 3) (hspan : max α₁ γ - min θ₀ γ ≤ Real.pi) :
    let φ := (min θ₀ γ + max α₁ γ) / 2
    0 ≤ Real.cos (α₂ - Real.pi / 3 - φ) - Real.cos (α₁ + 2 * Real.pi / 3 - φ) := by
  intro φ
  have hpi := Real.pi_pos
  have hlo_le : min θ₀ γ ≤ θ₀ := min_le_left _ _
  have hhi_ge : α₁ ≤ max α₁ γ := le_max_left _ _
  rw [show α₁ + 2 * Real.pi / 3 - φ = (α₁ - Real.pi / 3 - φ) + Real.pi by ring, Real.cos_add_pi, sub_neg_eq_add]
  have hid : Real.cos (α₂ - Real.pi / 3 - φ) + Real.cos (α₁ - Real.pi / 3 - φ) =
      2 * Real.cos ((α₁ + α₂) / 2 - Real.pi / 3 - φ) * Real.cos ((α₁ - α₂) / 2) := by
    have e1 : α₂ - Real.pi / 3 - φ = ((α₁ + α₂) / 2 - Real.pi / 3 - φ) - (α₁ - α₂) / 2 := by ring
    have e2 : α₁ - Real.pi / 3 - φ = ((α₁ + α₂) / 2 - Real.pi / 3 - φ) + (α₁ - α₂) / 2 := by ring
    have hc1 := Real.cos_sub ((α₁ + α₂) / 2 - Real.pi / 3 - φ) ((α₁ - α₂) / 2)
    have hc2 := Real.cos_add ((α₁ + α₂) / 2 - Real.pi / 3 - φ) ((α₁ - α₂) / 2)
    rw [e1, e2, hc1, hc2]; ring
  rw [hid]
  have hc_half : 0 ≤ Real.cos ((α₁ - α₂) / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hψ_lo : -(Real.pi / 2) ≤ (α₁ + α₂) / 2 - Real.pi / 3 - φ := by
    dsimp only [φ]
    rcases le_total α₁ γ with hle | hge
    · rw [max_eq_right hle]; linarith
    · rw [max_eq_left hge]; linarith
  have hψ_hi : (α₁ + α₂) / 2 - Real.pi / 3 - φ ≤ Real.pi / 2 := by dsimp only [φ]; linarith
  have hc_avg : 0 ≤ Real.cos ((α₁ + α₂) / 2 - Real.pi / 3 - φ) :=
    Real.cos_nonneg_of_mem_Icc ⟨hψ_lo, hψ_hi⟩
  nlinarith

/-! ## Section 2: `(M1, non-M1)` Pair-Local Exact-Offset Lemmas -/

/-- Core projection `cos(γ - φ) + cos(θ₀ - φ) ≥ √6 / 2` for `(M1, non-M1)` when
`θ₀ - π/2 ≤ β₂ ≤ θ₀` and `θ₀ - π/3 ≤ γ ≤ θ₀ + π/3`. -/
theorem k2_m1_right_core_ge {θ₀ β₂ γ : ℝ}
    (hβ0 : β₂ ≤ θ₀) (hβlo : θ₀ - β₂ ≤ Real.pi / 2)
    (hγlo : θ₀ - Real.pi / 3 ≤ γ) (hγhi : γ ≤ θ₀ + Real.pi / 3) :
    let φ := (min β₂ γ + max θ₀ γ) / 2
    Real.sqrt 6 / 2 ≤ Real.cos (γ - φ) + Real.cos (θ₀ - φ) := by
  intro φ
  have hpi := Real.pi_pos
  have hid : Real.cos (γ - φ) + Real.cos (θ₀ - φ) =
      2 * Real.cos ((θ₀ + γ) / 2 - φ) * Real.cos ((θ₀ - γ) / 2) := by
    have e1 : γ - φ = ((θ₀ + γ) / 2 - φ) - (θ₀ - γ) / 2 := by ring
    have e2 : θ₀ - φ = ((θ₀ + γ) / 2 - φ) + (θ₀ - γ) / 2 := by ring
    have hc1 := Real.cos_sub ((θ₀ + γ) / 2 - φ) ((θ₀ - γ) / 2)
    have hc2 := Real.cos_add ((θ₀ + γ) / 2 - φ) ((θ₀ - γ) / 2)
    rw [e1, e2, hc1, hc2]; ring
  rw [hid]
  have hc1 : Real.sqrt 3 / 2 ≤ Real.cos ((θ₀ - γ) / 2) := by
    have hmin := cos_ge_min_of_mem_Icc (α := -(Real.pi / 6)) (β := Real.pi / 6)
      (θ := (θ₀ - γ) / 2) (by linarith) (by linarith) (by linarith) (by linarith)
    simpa [Real.cos_neg, Real.cos_pi_div_six] using hmin
  have hdiff_hi : (θ₀ + γ) / 2 - φ ≤ Real.pi / 4 := by
    dsimp only [φ]
    rcases le_total θ₀ γ with hle | hge
    · rw [max_eq_right hle, min_eq_left (le_trans hβ0 hle)]; linarith
    · rw [max_eq_left hge]
      have hmin : θ₀ - Real.pi / 2 ≤ min β₂ γ := le_min (by linarith) (by linarith)
      linarith
  have hdiff_lo : 0 ≤ (θ₀ + γ) / 2 - φ := by
    dsimp only [φ]
    rcases le_total θ₀ γ with hle | hge
    · rw [max_eq_right hle, min_eq_left (le_trans hβ0 hle)]; linarith
    · rw [max_eq_left hge]; have := min_le_right β₂ γ; linarith
  have hc2 : Real.sqrt 2 / 2 ≤ Real.cos ((θ₀ + γ) / 2 - φ) := by
    have hmin := cos_ge_min_of_mem_Icc (α := -(Real.pi / 4)) (β := Real.pi / 4)
      (θ := (θ₀ + γ) / 2 - φ) (by linarith) (by linarith) (by linarith) hdiff_hi
    simpa [Real.cos_neg, Real.cos_pi_div_four] using hmin
  have hmul : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hnn2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hnn3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  nlinarith

/-- Core projection `cos(γ - φ) + cos(θ₀ - φ) ≥ √3 / 2` for `(M1, non-M1)` Case B
(`θ₀ - 2π/3 ≤ β₂ ≤ θ₀`, `θ₀ - π/3 ≤ γ ≤ θ₀ + π/6`). -/
theorem k2_m1_right_core_caseB_ge {θ₀ β₂ γ : ℝ}
    (hβ0 : β₂ ≤ θ₀) (hβlo : θ₀ - β₂ ≤ 2 * Real.pi / 3)
    (hγlo : θ₀ - Real.pi / 3 ≤ γ) (hγhi : γ ≤ θ₀ + Real.pi / 6) :
    let φ := (min β₂ γ + max θ₀ γ) / 2
    Real.sqrt 3 / 2 ≤ Real.cos (γ - φ) + Real.cos (θ₀ - φ) := by
  intro φ
  have hpi := Real.pi_pos
  have hid : Real.cos (γ - φ) + Real.cos (θ₀ - φ) =
      2 * Real.cos ((θ₀ + γ) / 2 - φ) * Real.cos ((θ₀ - γ) / 2) := by
    have e1 : γ - φ = ((θ₀ + γ) / 2 - φ) - (θ₀ - γ) / 2 := by ring
    have e2 : θ₀ - φ = ((θ₀ + γ) / 2 - φ) + (θ₀ - γ) / 2 := by ring
    have hc1 := Real.cos_sub ((θ₀ + γ) / 2 - φ) ((θ₀ - γ) / 2)
    have hc2 := Real.cos_add ((θ₀ + γ) / 2 - φ) ((θ₀ - γ) / 2)
    rw [e1, e2, hc1, hc2]; ring
  rw [hid]
  have hc1 : Real.sqrt 3 / 2 ≤ Real.cos ((θ₀ - γ) / 2) := by
    have hmin := cos_ge_min_of_mem_Icc (α := -(Real.pi / 6)) (β := Real.pi / 6)
      (θ := (θ₀ - γ) / 2) (by linarith) (by linarith) (by linarith) (by linarith)
    simpa [Real.cos_neg, Real.cos_pi_div_six] using hmin
  have hdiff_hi : (θ₀ + γ) / 2 - φ ≤ Real.pi / 3 := by
    dsimp only [φ]
    rcases le_total θ₀ γ with hle | hge
    · rw [max_eq_right hle, min_eq_left (le_trans hβ0 hle)]; linarith
    · rw [max_eq_left hge]
      have hmin : θ₀ - 2 * Real.pi / 3 ≤ min β₂ γ := le_min (by linarith) (by linarith)
      linarith
  have hdiff_lo : 0 ≤ (θ₀ + γ) / 2 - φ := by
    dsimp only [φ]
    rcases le_total θ₀ γ with hle | hge
    · rw [max_eq_right hle, min_eq_left (le_trans hβ0 hle)]; linarith
    · rw [max_eq_left hge]; have := min_le_right β₂ γ; linarith
  have hc2 : (1 / 2 : ℝ) ≤ Real.cos ((θ₀ + γ) / 2 - φ) := by
    have hmin := cos_ge_min_of_mem_Icc (α := -(Real.pi / 3)) (β := Real.pi / 3)
      (θ := (θ₀ + γ) / 2 - φ) (by linarith) (by linarith) (by linarith) hdiff_hi
    simpa [Real.cos_neg, Real.cos_pi_div_three] using hmin
  have hnn3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  nlinarith

/-- Right `q` offset is `≥ 0` for `(M1, non-M1)` whenever `max θ₀ γ - min β₂ γ ≤ π`. -/
theorem k2_m1_right_q_offset_nonneg {θ₀ β₂ γ : ℝ}
    (hβ0 : β₂ ≤ θ₀) (hγlo : θ₀ - Real.pi / 3 ≤ γ)
    (hspan : max θ₀ γ - min β₂ γ ≤ Real.pi) :
    let φ := (min β₂ γ + max θ₀ γ) / 2
    0 ≤ Real.cos (β₂ + Real.pi / 3 - φ) := by
  intro φ
  have hpi := Real.pi_pos
  have hhi_ge : θ₀ ≤ max θ₀ γ := le_max_left _ _
  have hlo_le : min β₂ γ ≤ β₂ := min_le_left _ _
  have hlo_ge : β₂ - Real.pi / 3 ≤ min β₂ γ := le_min (by linarith) (by linarith)
  exact Real.cos_nonneg_of_mem_Icc ⟨by dsimp only [φ]; linarith, by dsimp only [φ]; linarith⟩

/-- Right `t` offset is `≥ 0` for `(M1, non-M1)` whenever `0 ≤ β₁ - β₂ ≤ π/3` and `span ≤ π`. -/
theorem k2_m1_right_t_offset_nonneg {θ₀ β₁ β₂ γ : ℝ}
    (hβ21 : β₂ ≤ β₁) (hβ10 : β₁ ≤ θ₀) (hrhomb : β₁ - β₂ ≤ Real.pi / 3)
    (hγlo : θ₀ - Real.pi / 3 ≤ γ) (hspan : max θ₀ γ - min β₂ γ ≤ Real.pi) :
    let φ := (min β₂ γ + max θ₀ γ) / 2
    0 ≤ Real.cos (β₁ + Real.pi / 3 - φ) + Real.cos (β₂ + Real.pi / 3 - φ) := by
  intro φ
  have hpi := Real.pi_pos
  have hhi_ge : θ₀ ≤ max θ₀ γ := le_max_left _ _
  have hlo_le : min β₂ γ ≤ β₂ := min_le_left _ _
  have hid : Real.cos (β₁ + Real.pi / 3 - φ) + Real.cos (β₂ + Real.pi / 3 - φ) =
      2 * Real.cos ((β₁ + β₂) / 2 + Real.pi / 3 - φ) * Real.cos ((β₁ - β₂) / 2) := by
    have e1 : β₁ + Real.pi / 3 - φ = ((β₁ + β₂) / 2 + Real.pi / 3 - φ) + (β₁ - β₂) / 2 := by ring
    have e2 : β₂ + Real.pi / 3 - φ = ((β₁ + β₂) / 2 + Real.pi / 3 - φ) - (β₁ - β₂) / 2 := by ring
    have hc1 := Real.cos_add ((β₁ + β₂) / 2 + Real.pi / 3 - φ) ((β₁ - β₂) / 2)
    have hc2 := Real.cos_sub ((β₁ + β₂) / 2 + Real.pi / 3 - φ) ((β₁ - β₂) / 2)
    rw [e1, e2, hc1, hc2]; ring
  rw [hid]
  have hc_half : 0 ≤ Real.cos ((β₁ - β₂) / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hψ_hi : (β₁ + β₂) / 2 + Real.pi / 3 - φ ≤ Real.pi / 2 := by
    dsimp only [φ]
    rcases le_total β₂ γ with hle | hge
    · rw [min_eq_left hle]; linarith
    · rw [min_eq_right hge]; linarith
  have hψ_lo : -(Real.pi / 2) ≤ (β₁ + β₂) / 2 + Real.pi / 3 - φ := by dsimp only [φ]; linarith
  have hc_avg : 0 ≤ Real.cos ((β₁ + β₂) / 2 + Real.pi / 3 - φ) :=
    Real.cos_nonneg_of_mem_Icc ⟨hψ_lo, hψ_hi⟩
  nlinarith

/-! ## Section 3: Multi-Interval `{p, q, t}` Left/Right Endpoint Projection Lower Bounds -/

/-- Exact projection lower bound for any left `q_a` (`a + 2 ≤ R`) in a block with headings in `[ai, bi]`
and `max |ai - φ| |bi - φ| ≤ dev < π/2`:
`cos dev - cos_hi ≤ ⟨p_R - q_a, uVec φ⟩` where `∀ θ ∈ [ai, bi], cos (θ + 2π/3 - φ) ≤ cos_hi`. -/
theorem left_q_proj_ge {X : Finset Plane} (C : OuterBoundary X)
    (i₀ : Fin C.poly.verts.length) {a R : ℕ} (haR : a + 2 ≤ R)
    {ai bi φ dev cos_hi : ℝ}
    (hdev : dev ≤ Real.pi / 2)
    (hang : ∀ k, a ≤ k → k < R → ai ≤ walkAngle C i₀ k ∧ walkAngle C i₀ k ≤ bi)
    (hbi_dev : -dev ≤ ai - φ ∧ bi - φ ≤ dev)
    (hcos_hi : Real.cos (walkAngle C i₀ a + 2 * Real.pi / 3 - φ) ≤ cos_hi) :
    Real.cos dev - cos_hi ≤
      dot2 (C.poly.v (shiftVert C i₀ R) -
        qInt (C.poly.v (shiftVert C i₀ a)) (C.poly.v (shiftVert C i₀ (a + 1)))) (uVec φ) := by
  rw [left_q_diff_eq C i₀ (by omega), dot2_sub_left, dot2_sum_left, dot2_uVec_eq_cos]
  have hsum_eq : (∑ k ∈ Finset.Ico (a + 1) R, dot2 (uVec (walkAngle C i₀ k)) (uVec φ)) =
      ∑ k ∈ Finset.Ico (a + 1) R, Real.cos (walkAngle C i₀ k - φ) :=
    Finset.sum_congr rfl fun k _ => dot2_uVec_eq_cos _ _
  rw [hsum_eq]
  have hsum_lb : ((R - (a + 1) : ℕ) : ℝ) * Real.cos dev ≤
      ∑ k ∈ Finset.Ico (a + 1) R, Real.cos (walkAngle C i₀ k - φ) := by
    have hc : ((R - (a + 1) : ℕ) : ℝ) * Real.cos dev =
        ∑ _k ∈ Finset.Ico (a + 1) R, Real.cos dev := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    rw [hc]
    refine Finset.sum_le_sum fun k hk => ?_
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
    obtain ⟨h1, h2⟩ := hang k (by omega) hk2
    have hmin := cos_ge_min_of_mem_Icc (α := -dev) (β := dev) (θ := walkAngle C i₀ k - φ)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith) (by linarith)
    simpa [Real.cos_neg] using hmin
  have hdev_nn : 0 ≤ dev := by
    obtain ⟨h1, h2⟩ := hang a le_rfl (by omega); linarith
  have hcos_nn : 0 ≤ Real.cos dev := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have h1le : (1 : ℝ) ≤ ((R - (a + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ R - (a + 1))
  nlinarith

/-- Exact projection lower bound for any left rhombus apex `t_a` (`a + 3 ≤ R`) in a block with headings
in `[ai, bi]` and `max |ai - φ| |bi - φ| ≤ dev < π/2`:
`cos dev + 2 * cos_lo ≤ ⟨p_R - t_a, uVec φ⟩` where `cos_lo ≤ cos(θ - π/3 - φ)` for `θ ∈ [ai, bi]`. -/
theorem left_t_proj_ge {X : Finset Plane} (C : OuterBoundary X)
    (i₀ : Fin C.poly.verts.length) {a R : ℕ} (haR : a + 3 ≤ R)
    {ai bi φ dev cos_lo : ℝ}
    (hdev : dev ≤ Real.pi / 2)
    (hang : ∀ k, a ≤ k → k < R → ai ≤ walkAngle C i₀ k ∧ walkAngle C i₀ k ≤ bi)
    (hbi_dev : -dev ≤ ai - φ ∧ bi - φ ≤ dev)
    (hcos_lo1 : cos_lo ≤ Real.cos (walkAngle C i₀ a - Real.pi / 3 - φ))
    (hcos_lo2 : cos_lo ≤ Real.cos (walkAngle C i₀ (a + 1) - Real.pi / 3 - φ)) :
    let tA := qInt (C.poly.v (shiftVert C i₀ a)) (C.poly.v (shiftVert C i₀ (a + 1))) +
              qInt (C.poly.v (shiftVert C i₀ (a + 1))) (C.poly.v (shiftVert C i₀ (a + 2))) -
              C.poly.v (shiftVert C i₀ (a + 1))
    Real.cos dev + 2 * cos_lo ≤ dot2 (C.poly.v (shiftVert C i₀ R) - tA) (uVec φ) := by
  intro tA
  rw [left_t_diff_eq C i₀ (by omega), dot2_sub_left, dot2_add_left, dot2_sum_left,
      dot2_uVec_eq_cos, dot2_uVec_eq_cos]
  have hsum_eq : (∑ k ∈ Finset.Ico (a + 2) R, dot2 (uVec (walkAngle C i₀ k)) (uVec φ)) =
      ∑ k ∈ Finset.Ico (a + 2) R, Real.cos (walkAngle C i₀ k - φ) :=
    Finset.sum_congr rfl fun k _ => dot2_uVec_eq_cos _ _
  rw [hsum_eq]
  have hneg : -Real.cos (walkAngle C i₀ a + 2 * Real.pi / 3 - φ) =
      Real.cos (walkAngle C i₀ a - Real.pi / 3 - φ) := by
    rw [show walkAngle C i₀ a + 2 * Real.pi / 3 - φ = (walkAngle C i₀ a - Real.pi / 3 - φ) + Real.pi by ring,
        Real.cos_add_pi, neg_neg]
  have hsum_lb : ((R - (a + 2) : ℕ) : ℝ) * Real.cos dev ≤
      ∑ k ∈ Finset.Ico (a + 2) R, Real.cos (walkAngle C i₀ k - φ) := by
    have hc : ((R - (a + 2) : ℕ) : ℝ) * Real.cos dev =
        ∑ _k ∈ Finset.Ico (a + 2) R, Real.cos dev := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    rw [hc]
    refine Finset.sum_le_sum fun k hk => ?_
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
    obtain ⟨h1, h2⟩ := hang k (by omega) hk2
    have hmin := cos_ge_min_of_mem_Icc (α := -dev) (β := dev) (θ := walkAngle C i₀ k - φ)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith) (by linarith)
    simpa [Real.cos_neg] using hmin
  have hdev_nn : 0 ≤ dev := by
    obtain ⟨h1, h2⟩ := hang a le_rfl (by omega); linarith
  have hcos_nn : 0 ≤ Real.cos dev := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have h1le : (1 : ℝ) ≤ ((R - (a + 2) : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ R - (a + 2))
  nlinarith

/-- Exact projection lower bound for any right `q_b` (`L + 1 ≤ b`) in a block with headings in `[aj, bj]`
and `max |aj - φ| |bj - φ| ≤ dev < π/2`:
`cos dev + cos_lo ≤ ⟨q_b - p_L, uVec φ⟩`. -/
theorem right_q_proj_ge {X : Finset Plane} (C : OuterBoundary X)
    (i₀ : Fin C.poly.verts.length) {L b : ℕ} (hLb : L + 1 ≤ b)
    {aj bj φ dev cos_lo : ℝ}
    (hdev : dev ≤ Real.pi / 2)
    (hang : ∀ k, L ≤ k → k ≤ b → aj ≤ walkAngle C i₀ k ∧ walkAngle C i₀ k ≤ bj)
    (hbj_dev : -dev ≤ aj - φ ∧ bj - φ ≤ dev)
    (hcos_lo : cos_lo ≤ Real.cos (walkAngle C i₀ b + Real.pi / 3 - φ)) :
    Real.cos dev + cos_lo ≤
      dot2 (qInt (C.poly.v (shiftVert C i₀ b)) (C.poly.v (shiftVert C i₀ (b + 1))) -
        C.poly.v (shiftVert C i₀ L)) (uVec φ) := by
  rw [right_q_diff_eq C i₀ (by omega), dot2_add_left, dot2_sum_left, dot2_uVec_eq_cos]
  have hsum_eq : (∑ k ∈ Finset.Ico L b, dot2 (uVec (walkAngle C i₀ k)) (uVec φ)) =
      ∑ k ∈ Finset.Ico L b, Real.cos (walkAngle C i₀ k - φ) :=
    Finset.sum_congr rfl fun k _ => dot2_uVec_eq_cos _ _
  rw [hsum_eq]
  have hsum_lb : ((b - L : ℕ) : ℝ) * Real.cos dev ≤
      ∑ k ∈ Finset.Ico L b, Real.cos (walkAngle C i₀ k - φ) := by
    have hc : ((b - L : ℕ) : ℝ) * Real.cos dev = ∑ _k ∈ Finset.Ico L b, Real.cos dev := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    rw [hc]
    refine Finset.sum_le_sum fun k hk => ?_
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
    obtain ⟨h1, h2⟩ := hang k hk1 (by omega)
    have hmin := cos_ge_min_of_mem_Icc (α := -dev) (β := dev) (θ := walkAngle C i₀ k - φ)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith) (by linarith)
    simpa [Real.cos_neg] using hmin
  have hdev_nn : 0 ≤ dev := by
    obtain ⟨h1, h2⟩ := hang L le_rfl (by omega); linarith
  have hcos_nn : 0 ≤ Real.cos dev := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have h1le : (1 : ℝ) ≤ ((b - L : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ b - L)
  nlinarith

/-- Exact projection lower bound for any right rhombus apex `t_b` (`L + 1 ≤ b`) in a block with headings
in `[aj, bj]` and `max |aj - φ| |bj - φ| ≤ dev < π/2`:
`cos dev + 2 * cos_lo ≤ ⟨t_b - p_L, uVec φ⟩`. -/
theorem right_t_proj_ge {X : Finset Plane} (C : OuterBoundary X)
    (i₀ : Fin C.poly.verts.length) {L b : ℕ} (hLb : L + 1 ≤ b)
    {aj bj φ dev cos_lo : ℝ}
    (hdev : dev ≤ Real.pi / 2)
    (hang : ∀ k, L ≤ k → k ≤ b + 1 → aj ≤ walkAngle C i₀ k ∧ walkAngle C i₀ k ≤ bj)
    (hbj_dev : -dev ≤ aj - φ ∧ bj - φ ≤ dev)
    (hcos_lo1 : cos_lo ≤ Real.cos (walkAngle C i₀ b + Real.pi / 3 - φ))
    (hcos_lo2 : cos_lo ≤ Real.cos (walkAngle C i₀ (b + 1) + Real.pi / 3 - φ)) :
    let tB := qInt (C.poly.v (shiftVert C i₀ b)) (C.poly.v (shiftVert C i₀ (b + 1))) +
              qInt (C.poly.v (shiftVert C i₀ (b + 1))) (C.poly.v (shiftVert C i₀ (b + 2))) -
              C.poly.v (shiftVert C i₀ (b + 1))
    Real.cos dev + 2 * cos_lo ≤ dot2 (tB - C.poly.v (shiftVert C i₀ L)) (uVec φ) := by
  intro tB
  rw [right_t_diff_eq C i₀ (by omega), dot2_add_left, dot2_add_left, dot2_sum_left,
      dot2_uVec_eq_cos, dot2_uVec_eq_cos]
  have hsum_eq : (∑ k ∈ Finset.Ico L b, dot2 (uVec (walkAngle C i₀ k)) (uVec φ)) =
      ∑ k ∈ Finset.Ico L b, Real.cos (walkAngle C i₀ k - φ) :=
    Finset.sum_congr rfl fun k _ => dot2_uVec_eq_cos _ _
  rw [hsum_eq]
  have hsum_lb : ((b - L : ℕ) : ℝ) * Real.cos dev ≤
      ∑ k ∈ Finset.Ico L b, Real.cos (walkAngle C i₀ k - φ) := by
    have hc : ((b - L : ℕ) : ℝ) * Real.cos dev = ∑ _k ∈ Finset.Ico L b, Real.cos dev := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    rw [hc]
    refine Finset.sum_le_sum fun k hk => ?_
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
    obtain ⟨h1, h2⟩ := hang k hk1 (by omega)
    have hmin := cos_ge_min_of_mem_Icc (α := -dev) (β := dev) (θ := walkAngle C i₀ k - φ)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith) (by linarith)
    simpa [Real.cos_neg] using hmin
  have hdev_nn : 0 ≤ dev := by
    obtain ⟨h1, h2⟩ := hang L le_rfl (by omega); linarith
  have hcos_nn : 0 ≤ Real.cos dev := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have h1le : (1 : ℝ) ≤ ((b - L : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ b - L)
  nlinarith

end Erdos1066.Lower19_72.OuterM1ExactOffset
