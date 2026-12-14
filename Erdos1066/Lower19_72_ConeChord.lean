module

public import Erdos1066.Lower19_72_OuterModel

@[expose] public section

/-!
# Cone-Projection Chord-Freeness Theorem (`19 / 72`)

Elementary, zero-`sorry`, zero-`native_decide` Euclidean proof of the exact cone-projection
chord-exclusion certificate used whenever a forbidden rule window has `cw_tot ≥ 6`:

1. **`dot_uVec_le_dist`:** Cauchy-Schwarz projection `(b - a) · uVec φ ≤ dist a b`.
2. **`cos_ge_min_of_mem_Icc`:** On `[-π, π]`, `cos` attains its minimum on any `[α, β] ⊆ [-π, π]`
   at the endpoints: `min (cos α) (cos β) ≤ cos θ`.
3. **`cone_projection_no_unit_chord`:** If a unit-edge polyline `p 0, ..., p m` has edge angles
   `θ i` satisfying `c i ≤ cos (θ i - φ)` and `1 < ∑ i, c i`, then `1 < dist (p 0) (p m)`
   (so `[p 0, p m]` cannot be a unit-distance chord!).
-/

namespace Erdos1066.Lower19_72.ConeChord

open Erdos1066
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower19_72.GeomBook

/-- 2D Cauchy-Schwarz projection onto unit vector `uVec φ`: `(b - a) · uVec φ ≤ dist a b`. -/
lemma dot_uVec_le_dist (a b : Plane) (φ : ℝ) :
    (b 0 - a 0) * Real.cos φ + (b 1 - a 1) * Real.sin φ ≤ dist a b := by
  have hsq : ((b 0 - a 0) * Real.cos φ + (b 1 - a 1) * Real.sin φ) ^ 2 ≤ dist a b ^ 2 := by
    rw [dist_comm, plane_dist_sq]
    have hsc := Real.sin_sq_add_cos_sq φ
    have hperp : 0 ≤ ((b 0 - a 0) * Real.sin φ - (b 1 - a 1) * Real.cos φ) ^ 2 := sq_nonneg _
    have hid : ((b 0 - a 0) * Real.cos φ + (b 1 - a 1) * Real.sin φ) ^ 2 +
        ((b 0 - a 0) * Real.sin φ - (b 1 - a 1) * Real.cos φ) ^ 2 =
        ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by ring
    rw [hsc, mul_one] at hid
    linarith
  nlinarith [dist_nonneg (x := a) (y := b)]

/-- Unimodality of `cos` on `[-π, π]`: for any `[α, β] ⊆ [-π, π]` and `θ ∈ [α, β]`,
`min (cos α) (cos β) ≤ cos θ`. -/
lemma cos_ge_min_of_mem_Icc {α β θ : ℝ}
    (hα_lo : -Real.pi ≤ α) (hβ_hi : β ≤ Real.pi)
    (h1 : α ≤ θ) (h2 : θ ≤ β) :
    min (Real.cos α) (Real.cos β) ≤ Real.cos θ := by
  rcases le_total θ 0 with hle | hge
  · refine le_trans (min_le_left _ _) ?_
    have hanti := Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (show -θ ≤ -α by linarith)
    simpa [Real.cos_neg] using hanti
  · refine le_trans (min_le_right _ _) ?_
    exact Real.strictAntiOn_cos.antitoneOn ⟨hge, by linarith⟩ ⟨by linarith, hβ_hi⟩ h2

/-- Coordinate telescoping along a finite polyline `p : Nat → Plane`. -/
private lemma polyline_telescope_coord (p : Nat → Plane) (m : Nat) (k : Fin 2) :
    p m k - p 0 k = ∑ i ∈ Finset.range m, (p (i + 1) k - p i k) := by
  induction m with
  | zero => simp
  | succ m' ih =>
    rw [Finset.sum_range_succ, ← ih]
    ring

/-- **Cone-Projection Chord Exclusion (`cone_projection_no_unit_chord`):**
If `p : Nat → Plane` has unit edges `p (i + 1) - p i = uVec (θ i)` for `i < m`, and there exists
a unit projection direction `φ` with per-edge lower bounds `c i ≤ cos (θ i - φ)` summing strictly
above `1` (`1 < ∑ i ∈ range m, c i`), then `1 < dist (p 0) (p m)` (hence `dist (p 0) (p m) ≠ 1`). -/
theorem cone_projection_no_unit_chord {m : Nat} (p : Nat → Plane) (θ c : Nat → ℝ) (φ : ℝ)
    (hedge : ∀ i < m, p (i + 1) 0 - p i 0 = Real.cos (θ i) ∧ p (i + 1) 1 - p i 1 = Real.sin (θ i))
    (hcos : ∀ i < m, c i ≤ Real.cos (θ i - φ))
    (hsum : 1 < ∑ i ∈ Finset.range m, c i) :
    1 < dist (p 0) (p m) := by
  have hproj : (p m 0 - p 0 0) * Real.cos φ + (p m 1 - p 0 1) * Real.sin φ =
      ∑ i ∈ Finset.range m, Real.cos (θ i - φ) := by
    rw [polyline_telescope_coord p m 0, polyline_telescope_coord p m 1,
      Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_lt : i < m := Finset.mem_range.mp hi
    obtain ⟨hx, hy⟩ := hedge i hi_lt
    rw [hx, hy, Real.cos_sub]
  have hle_sum : ∑ i ∈ Finset.range m, c i ≤ ∑ i ∈ Finset.range m, Real.cos (θ i - φ) :=
    Finset.sum_le_sum fun i hi => hcos i (Finset.mem_range.mp hi)
  have hcs := dot_uVec_le_dist (p 0) (p m) φ
  linarith

/-- Immediate corollary: a cone-projected subchain cannot be spanned by a unit-distance chord. -/
theorem cone_projection_dist_ne_one {m : Nat} (p : Nat → Plane) (θ c : Nat → ℝ) (φ : ℝ)
    (hedge : ∀ i < m, p (i + 1) 0 - p i 0 = Real.cos (θ i) ∧ p (i + 1) 1 - p i 1 = Real.sin (θ i))
    (hcos : ∀ i < m, c i ≤ Real.cos (θ i - φ))
    (hsum : 1 < ∑ i ∈ Finset.range m, c i) :
    dist (p 0) (p m) ≠ 1 :=
  ne_of_gt (cone_projection_no_unit_chord p θ c φ hedge hcos hsum)

end Erdos1066.Lower19_72.ConeChord
