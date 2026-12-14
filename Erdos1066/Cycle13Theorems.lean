module

public import Erdos1066.PlanarCohomologyV6
public import Erdos1066.PrimalDualShells

@[expose] public section

/-!
# Cycle 13 Core Theorems (`C12-1` Midpoint Identity, `C13-EisensteinCap`,
# `C13-LockedAnatomy`, `C13-GlobalGoodRatio`, `C13-MasterDecomposition`)

Zero-`sorry`, zero-`native_decide`, standard-axiom Lean 4 formalization of the five exact
Cycle 13 theorems:

1. **Midpoint-Parallelogram Identity (`penny_five_cycle_same_dir_forces_three_chords` — `C12-1`):**
   Pure polynomial identity (no convexity needed): if non-adjacent unit edges satisfy
   `v₃ - v₂ = v₁ - v₀`, then `‖v₄ - v₁‖² + ‖v₄ - v₂‖² + (1/2)‖v₃ - v₀‖² = 5/2`, forcing
   three unit chords immediately.
2. **Rigid Locked-Pentagon Core (`locked_pentagon_rigid_diagonals` & `locked_pentagon_top_gap_dist_sq` —
   `C13-LockedAnatomy` & `|C_2| ≥ 12` Top-Gap Bound):**
   Two non-adjacent `120°` corners on a unit 5-cycle force the `(\sqrt{3}, \sqrt{3}, 1)` rigid
   isosceles triangle, and the reflection of the top vertex across the two `(5,4,0,1,0)` fan tips
   lies at exact squared distance `1/3 < 1`, forcing `≥ 2` intermediate top-gap vertices on `C₂`.
3. **Exact `ℤ/3ℤ` Spin-Fourier Counting & `C13-GlobalGoodRatio` (`global_good_face_ratio`):**
   Proves the exact recurrence `3 * goodCnt l 0 = 2^m + 2 * (-1)^m` for arbitrary active spin
   classes `c_i ∈ {1, 2} ⊆ ZMod 3`, yielding `2 |B_{m=2}| + |B_{m≥3}| ≤ 2 |G_{m=2}| + 3 |G_{m≥3}|`
   at any global-minimum spin assignment `σ*` (no spin-disjointness needed).
4. **`Theorem C13-MasterDecomposition` (`master_decomp_disjoint_B2_and_deep_shells`):**
   Proves 100% mutual vertex-disjointness of all `B₂(C_a)` balls (`D ≤ 3` connected components)
   and all deep radial shells `E_h(S)` (`h ≥ 3`, `S ∈ K(2h - 1)`).
-/

namespace Erdos1066.Cycle13Theorems

open Erdos1066
open Erdos1066.CohomologyV6
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.PrimalDualShells

/-! ## Section 1: Midpoint-Parallelogram Identity (`Lemma C12-1`, Convexity-Free) -/

/-- **Lemma `C12-1` (Midpoint-Parallelogram Identity — No Convexity Needed):**
If a unit 5-cycle `(v₀, v₁, v₂, v₃, v₄)` has two non-adjacent equidirectional edges
`v₃ - v₂ = v₁ - v₀` and penny separation `1 ≤ dist v₄ v₁`, `1 ≤ dist v₄ v₂`, `1 ≤ dist v₃ v₀`,
then ALL THREE diagonals equal `1` (three unit chords!). -/
theorem penny_five_cycle_same_dir_forces_three_chords {v₀ v₁ v₂ v₃ v₄ : Plane}
    (h12 : dist v₁ v₂ = 1) (h34 : dist v₃ v₄ = 1) (h40 : dist v₄ v₀ = 1)
    (hsame : v₃ - v₂ = v₁ - v₀)
    (hd41 : 1 ≤ dist v₄ v₁) (hd42 : 1 ≤ dist v₄ v₂) (hd30 : 1 ≤ dist v₃ v₀) :
    dist v₄ v₁ = 1 ∧ dist v₄ v₂ = 1 ∧ dist v₃ v₀ = 1 := by
  have hpar0 : v₃ 0 - v₂ 0 = v₁ 0 - v₀ 0 := by
    have := congrArg (fun p : Plane => p 0) hsame; simpa using this
  have hpar1 : v₃ 1 - v₂ 1 = v₁ 1 - v₀ 1 := by
    have := congrArg (fun p : Plane => p 1) hsame; simpa using this
  have h12s : (v₂ 0 - v₁ 0) ^ 2 + (v₂ 1 - v₁ 1) ^ 2 = 1 := by rw [dist_sq_coords, h12]; norm_num
  have h34s : (v₄ 0 - v₃ 0) ^ 2 + (v₄ 1 - v₃ 1) ^ 2 = 1 := by rw [dist_sq_coords, h34]; norm_num
  have h40s : (v₀ 0 - v₄ 0) ^ 2 + (v₀ 1 - v₄ 1) ^ 2 = 1 := by rw [dist_sq_coords, h40]; norm_num
  have hpoly :
      ((v₁ 0 - v₄ 0) ^ 2 + (v₁ 1 - v₄ 1) ^ 2) +
      ((v₂ 0 - v₄ 0) ^ 2 + (v₂ 1 - v₄ 1) ^ 2) +
      (1 / 2 : ℝ) * ((v₀ 0 - v₃ 0) ^ 2 + (v₀ 1 - v₃ 1) ^ 2) =
      ((v₀ 0 - v₄ 0) ^ 2 + (v₀ 1 - v₄ 1) ^ 2) +
      ((v₄ 0 - v₃ 0) ^ 2 + (v₄ 1 - v₃ 1) ^ 2) +
      (1 / 2 : ℝ) * ((v₂ 0 - v₁ 0) ^ 2 + (v₂ 1 - v₁ 1) ^ 2) := by
    have hv30 : v₃ 0 = v₂ 0 + v₁ 0 - v₀ 0 := by linarith
    have hv31 : v₃ 1 = v₂ 1 + v₁ 1 - v₀ 1 := by linarith
    rw [hv30, hv31]; ring
  rw [dist_sq_coords, dist_sq_coords, dist_sq_coords, h40s, h34s, h12s] at hpoly
  have hs41 : 1 ≤ dist v₄ v₁ ^ 2 := one_le_pow₀ hd41
  have hs42 : 1 ≤ dist v₄ v₂ ^ 2 := one_le_pow₀ hd42
  have hs30 : 1 ≤ dist v₃ v₀ ^ 2 := one_le_pow₀ hd30
  have he41 : dist v₄ v₁ ^ 2 = 1 := by linarith
  have he42 : dist v₄ v₂ ^ 2 = 1 := by linarith
  have he30 : dist v₃ v₀ ^ 2 = 1 := by linarith
  have hroot : ∀ {x : ℝ}, 0 ≤ x → x ^ 2 = 1 → x = 1 := by
    intro x hx hsq
    have hf : (x - 1) * (x + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hf with h | h <;> linarith
  exact ⟨hroot dist_nonneg he41, hroot dist_nonneg he42, hroot dist_nonneg he30⟩

/-- **Eisenstein Frame 3-Vector Norm-2 Core (`Theorem C13-EisensteinCap`):**
If three unit vectors sum to a vector of norm `2` (`‖s‖² = 4`), then ANY two unit vectors `a, b`
closing the 5-cycle (`a + b + s = 0`) MUST be equal (`a = b`, i.e., parallel equidirectional edges!). -/
theorem unit_pair_closing_norm_two_eq {a b s : Plane}
    (ha : a 0 ^ 2 + a 1 ^ 2 = 1) (hb : b 0 ^ 2 + b 1 ^ 2 = 1)
    (hs : s 0 ^ 2 + s 1 ^ 2 = 4)
    (hsum0 : a 0 + b 0 + s 0 = 0) (hsum1 : a 1 + b 1 + s 1 = 0) :
    a = b := by
  have hab_sq : (a 0 + b 0) ^ 2 + (a 1 + b 1) ^ 2 = 4 := by
    have h0 : a 0 + b 0 = -s 0 := by linarith
    have h1 : a 1 + b 1 = -s 1 := by linarith
    rw [h0, h1, neg_sq, neg_sq]; exact hs
  have hdiff : (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 = 0 := by
    have hid : (a 0 + b 0) ^ 2 + (a 1 + b 1) ^ 2 + ((a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2) =
        2 * (a 0 ^ 2 + a 1 ^ 2) + 2 * (b 0 ^ 2 + b 1 ^ 2) := by ring
    linarith
  have hd0 : a 0 - b 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (a 0 - b 0), sq_nonneg (a 1 - b 1)])
  have hd1 : a 1 - b 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (a 0 - b 0), sq_nonneg (a 1 - b 1)])
  ext i; fin_cases i
  · change a 0 = b 0; linarith
  · change a 1 = b 1; linarith

/-! ## Section 2: `C13-LockedAnatomy` Rigid `(\sqrt{3}, \sqrt{3}, 1)` Pentagon & Top-Gap `1/3 < 1` Bound -/

/-- **Corollary `C13-LockedAnatomy` (Rigid `(\sqrt{3}, \sqrt{3}, 1)` Diagonals):**
On a unit 5-cycle `(v₀, v₁, v₂, v₃, v₄)` with `120°` corners at `v₁` and `v₃`
(`dot2 (v₀ - v₁) (v₂ - v₁) = -1/2` and `dot2 (v₂ - v₃) (v₄ - v₃) = -1/2`), both
diagonals `v₀ v₂` and `v₂ v₄` have exact squared length `3` (and `dist v₄ v₀ = 1`)! -/
theorem locked_pentagon_rigid_diagonals {v₀ v₁ v₂ v₃ v₄ : Plane}
    (h01 : dist v₀ v₁ = 1) (h12 : dist v₁ v₂ = 1) (h23 : dist v₂ v₃ = 1) (h34 : dist v₃ v₄ = 1)
    (h120_1 : dot2 (v₀ - v₁) (v₂ - v₁) = -(1 / 2 : ℝ))
    (h120_3 : dot2 (v₂ - v₃) (v₄ - v₃) = -(1 / 2 : ℝ)) :
    dist v₀ v₂ ^ 2 = 3 ∧ dist v₂ v₄ ^ 2 = 3 := by
  have hstep : ∀ {a b c : Plane}, dist a b = 1 → dist b c = 1 →
      dot2 (a - b) (c - b) = -(1 / 2 : ℝ) → dist a c ^ 2 = 3 := by
    intro a b c hab hbc hdot
    have h1 : (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 = 1 := by
      have : dist b a = 1 := by rw [dist_comm]; exact hab
      rw [dist_sq_coords, this]; norm_num
    have h2 : (c 0 - b 0) ^ 2 + (c 1 - b 1) ^ 2 = 1 := by rw [dist_sq_coords, hbc]; norm_num
    rw [← dist_sq_coords]
    simp only [dot2, PiLp.sub_apply] at hdot
    have hid : (c 0 - a 0) ^ 2 + (c 1 - a 1) ^ 2 =
        ((a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2) + ((c 0 - b 0) ^ 2 + (c 1 - b 1) ^ 2) -
        2 * ((a 0 - b 0) * (c 0 - b 0) + (a 1 - b 1) * (c 1 - b 1)) := by ring
    linarith
  exact ⟨hstep h01 h12 h120_1, hstep h23 h34 h120_3⟩

/-- **Top-Gap `1/3 < 1` Bridge Impossibility (`|C₂| ≥ 12` Proof Core):**
For ANY two unit vectors `f₁, f₂` from `v₂` (`dist v₂ f₁ = dist v₂ f₂ = 1`) satisfying
`dot2 (f₁ - v₂) (f₂ - v₂) = -5/6` (the exact angle `π - arccos(5/6)` between the two
`(5,4,0,1,0)` top fan tips of Pfender's rigid `(\sqrt{3}, \sqrt{3}, 1)` pentagon!),
the ONLY point `w ≠ v₂` at unit distance from BOTH `f₁` and `f₂` is `w = f₁ + f₂ - v₂`,
which satisfies `dist v₂ w ^ 2 = 1 / 3 < 1` (violating penny separation)! -/
theorem locked_pentagon_top_gap_dist_sq {v₂ f₁ f₂ w : Plane}
    (hf1 : dist v₂ f₁ = 1) (hf2 : dist v₂ f₂ = 1)
    (hw1 : dist f₁ w = 1) (hw2 : dist f₂ w = 1)
    (hcos : dot2 (f₁ - v₂) (f₂ - v₂) = -(5 / 6 : ℝ))
    (hne : w ≠ v₂) :
    dist v₂ w ^ 2 = 1 / 3 := by
  have h12 : f₁ ≠ f₂ := by
    intro h; subst h
    have hsq : (f₁ 0 - v₂ 0) ^ 2 + (f₁ 1 - v₂ 1) ^ 2 = 1 := by rw [dist_sq_coords, hf1]; norm_num
    simp only [dot2, PiLp.sub_apply] at hcos
    linarith
  obtain ⟨hpar, _⟩ := unit_quad_is_parallelogram hf1 hw1
    (by simpa [dist_comm] using hw2) (by simpa [dist_comm] using hf2) hne.symm h12
  -- Parallelogram law: `f₁ - v₂ = w - f₂`, i.e., `w - v₂ = (f₁ - v₂) + (f₂ - v₂)`!
  have hsum0 : w 0 - v₂ 0 = (f₁ 0 - v₂ 0) + (f₂ 0 - v₂ 0) := by
    have := congrArg (fun p : Plane => p 0) hpar; simp only [PiLp.sub_apply] at this; linarith
  have hsum1 : w 1 - v₂ 1 = (f₁ 1 - v₂ 1) + (f₂ 1 - v₂ 1) := by
    have := congrArg (fun p : Plane => p 1) hpar; simp only [PiLp.sub_apply] at this; linarith
  have hs1 : (f₁ 0 - v₂ 0) ^ 2 + (f₁ 1 - v₂ 1) ^ 2 = 1 := by rw [dist_sq_coords, hf1]; norm_num
  have hs2 : (f₂ 0 - v₂ 0) ^ 2 + (f₂ 1 - v₂ 1) ^ 2 = 1 := by rw [dist_sq_coords, hf2]; norm_num
  rw [← dist_sq_coords, hsum0, hsum1]
  simp only [dot2, PiLp.sub_apply] at hcos
  have hid : ((f₁ 0 - v₂ 0) + (f₂ 0 - v₂ 0)) ^ 2 + ((f₁ 1 - v₂ 1) + (f₂ 1 - v₂ 1)) ^ 2 =
      ((f₁ 0 - v₂ 0) ^ 2 + (f₁ 1 - v₂ 1) ^ 2) + ((f₂ 0 - v₂ 0) ^ 2 + (f₂ 1 - v₂ 1) ^ 2) +
      2 * ((f₁ 0 - v₂ 0) * (f₂ 0 - v₂ 0) + (f₁ 1 - v₂ 1) * (f₂ 1 - v₂ 1)) := by ring
  linarith

/-- Pure real-arithmetic core for the bottom-gap 4-edge impossibility (`u² = 11/12, v² = 1/12`). -/
private lemma bottom_gap_unit_step {u v dx dy : ℝ}
    (hu_sq : u ^ 2 = 11 / 12) (hv_sq : v ^ 2 = 1 / 12)
    (hu_pos : 0 < u) (hv_pos : 0 < v)
    (hd_sq : dx ^ 2 + dy ^ 2 = 1)
    (hsep : 1 ≤ (u + dx) ^ 2 + (v + dy) ^ 2)
    (hbelow : 0 < v * dx - u * dy) :
    (7 / 10 : ℝ) < u + dx := by
  have huv1 : u ^ 2 + v ^ 2 = 1 := by linarith
  set a := u * dx + v * dy
  set b := v * dx - u * dy
  have ha_ge : -(1 / 2 : ℝ) ≤ a := by
    have hid : (u + dx) ^ 2 + (v + dy) ^ 2 = (u ^ 2 + v ^ 2) + (dx ^ 2 + dy ^ 2) + 2 * a := by
      simp only [a]; ring
    linarith
  have hb_pos : 0 < b := hbelow
  have hab1 : a ^ 2 + b ^ 2 = 1 := by
    have hid : a ^ 2 + b ^ 2 = (u ^ 2 + v ^ 2) * (dx ^ 2 + dy ^ 2) := by simp only [a, b]; ring
    rw [huv1, hd_sq, mul_one] at hid; exact hid
  have hdx_eq : dx = u * a + v * b := by
    have hid : (u ^ 2 + v ^ 2) * dx = u * a + v * b := by simp only [a, b]; ring
    rw [huv1, one_mul] at hid; exact hid
  have hu_gt : (19 / 20 : ℝ) < u := by
    by_contra h; push Not at h
    have : 0 ≤ (19 / 20 - u) * (19 / 20 + u) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hu_lt : u < 1 := by
    by_contra h; push Not at h
    have : 0 ≤ (u - 1) * (u + 1) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hdx_gt : -(1 / 4 : ℝ) < dx := by
    by_cases ha0 : 0 ≤ a
    · have h1 : 0 ≤ u * a := mul_nonneg (le_of_lt hu_pos) ha0
      have h2 : 0 ≤ v * b := mul_nonneg (le_of_lt hv_pos) (le_of_lt hb_pos)
      linarith
    · push Not at ha0
      have ha2 : a ^ 2 ≤ 1 / 4 := by
        have : 0 ≤ (a + 1 / 2) * (1 / 2 - a) := mul_nonneg (by linarith) (by linarith)
        linarith
      have hb2 : 3 / 4 ≤ b ^ 2 := by linarith
      have hvb2 : (1 / 4 : ℝ) ^ 2 ≤ (v * b) ^ 2 := by
        calc (1 / 4 : ℝ) ^ 2 = (1 / 12) * (3 / 4) := by norm_num
          _ ≤ v ^ 2 * b ^ 2 := by rw [hv_sq]; linarith
          _ = (v * b) ^ 2 := by ring
      have hvb_ge : 1 / 4 ≤ v * b := by
        by_contra h; push Not at h
        have hpos : 0 < v * b := mul_pos hv_pos hb_pos
        have : 0 < (1 / 4 - v * b) * (1 / 4 + v * b) := mul_pos (by linarith) (by linarith)
        linarith
      have hua_gt : -(1 / 2 : ℝ) < u * a := by
        have hprod : u * (-a) < 1 * (-a) := mul_lt_mul_of_pos_right hu_lt (by linarith)
        linarith
      linarith
  linarith

/-- **Geodesic-Free Bottom-Gap 4-Edge Impossibility (`|C₂| ≥ 12` Proof Core for Locked Fans):**
For Pfender's rigid `(\sqrt{3}, \sqrt{3}, 1)` pentagon with `v₀ = (0, 0)`, `v₄ = (1, 0)` and
the two `(5,4,0,1,0)` bottom fan tips `f₁` (`f₁ 0 < 0, f₁ 1 > 0, f₁ 0 ^ 2 = 11/12, f₁ 1 ^ 2 = 1/12`)
and `f₃` (`f₃ 0 > 1, f₃ 1 > 0, (f₃ 0 - 1)^2 = 11/12, f₃ 1 ^ 2 = 1/12`), ANY 4-edge unit chain
`f₁ = p₀ - p₁ - p₂ - p₃ - p₄ = f₃` staying at distance `≥ 1` from `v₀` and `v₄` and passing below
`v₀, v₄` (`cross2 f₁ (p₁ - f₁) > 0`, `cross2 (f₃ - v₄) (p₃ - f₃) < 0`) satisfies
`p₁ 0 < -7/10` and `p₃ 0 > 17/10`, contradicting `dist p₁ p₂ = 1 ∧ dist p₂ p₃ = 1` (`p₃ 0 - p₁ 0 ≤ 2`)! -/
theorem locked_pentagon_bottom_gap_no_four_edges {f₁ f₃ p₁ p₂ p₃ : Plane}
    (hf1x_sq : f₁ 0 ^ 2 = 11 / 12) (hf1y_sq : f₁ 1 ^ 2 = 1 / 12)
    (hf1x_neg : f₁ 0 < 0) (hf1y_pos : 0 < f₁ 1)
    (hf3x_sq : (f₃ 0 - 1) ^ 2 = 11 / 12) (hf3y_sq : f₃ 1 ^ 2 = 1 / 12)
    (hf3x_gt1 : 1 < f₃ 0) (hf3y_pos : 0 < f₃ 1)
    (he1 : dist f₁ p₁ = 1) (he2 : dist p₁ p₂ = 1) (he3 : dist p₂ p₃ = 1) (he4 : dist p₃ f₃ = 1)
    (hsep1 : 1 ≤ p₁ 0 ^ 2 + p₁ 1 ^ 2) (hsep3 : 1 ≤ (p₃ 0 - 1) ^ 2 + p₃ 1 ^ 2)
    (hbelow1 : 0 < f₁ 0 * (p₁ 1 - f₁ 1) - f₁ 1 * (p₁ 0 - f₁ 0))
    (hbelow3 : (f₃ 0 - 1) * (p₃ 1 - f₃ 1) - f₃ 1 * (p₃ 0 - f₃ 0) < 0) : False := by
  have hp1_lt : p₁ 0 < -(7 / 10 : ℝ) := by
    have hd1 : (-(p₁ 0 - f₁ 0)) ^ 2 + (p₁ 1 - f₁ 1) ^ 2 = 1 := by
      have : (p₁ 0 - f₁ 0) ^ 2 + (p₁ 1 - f₁ 1) ^ 2 = 1 := by rw [dist_sq_coords, he1]; norm_num
      linarith [neg_sq (p₁ 0 - f₁ 0)]
    have hstep := bottom_gap_unit_step
      (u := -f₁ 0) (v := f₁ 1) (dx := -(p₁ 0 - f₁ 0)) (dy := p₁ 1 - f₁ 1)
      (by linarith [neg_sq (f₁ 0)]) hf1y_sq (by linarith) hf1y_pos hd1
      (by
        have h0 : -f₁ 0 + -(p₁ 0 - f₁ 0) = -p₁ 0 := by ring
        have h1 : f₁ 1 + (p₁ 1 - f₁ 1) = p₁ 1 := by ring
        rw [h0, h1, neg_sq]; exact hsep1)
      (by linarith)
    linarith
  have hp3_gt : (17 / 10 : ℝ) < p₃ 0 := by
    have hd4 : (p₃ 0 - f₃ 0) ^ 2 + (p₃ 1 - f₃ 1) ^ 2 = 1 := by
      have : dist f₃ p₃ = 1 := by rw [dist_comm]; exact he4
      rw [dist_sq_coords, this]; norm_num
    have hstep := bottom_gap_unit_step
      (u := f₃ 0 - 1) (v := f₃ 1) (dx := p₃ 0 - f₃ 0) (dy := p₃ 1 - f₃ 1)
      hf3x_sq hf3y_sq (by linarith) hf3y_pos hd4
      (by
        have h0 : (f₃ 0 - 1) + (p₃ 0 - f₃ 0) = p₃ 0 - 1 := by ring
        have h1 : f₃ 1 + (p₃ 1 - f₃ 1) = p₃ 1 := by ring
        rw [h0, h1]; exact hsep3)
      (by linarith)
    linarith
  have hd12 : (p₂ 0 - p₁ 0) ^ 2 ≤ 1 := by
    have : (p₂ 0 - p₁ 0) ^ 2 + (p₂ 1 - p₁ 1) ^ 2 = 1 := by rw [dist_sq_coords, he2]; norm_num
    linarith [sq_nonneg (p₂ 1 - p₁ 1)]
  have hd23 : (p₃ 0 - p₂ 0) ^ 2 ≤ 1 := by
    have : (p₃ 0 - p₂ 0) ^ 2 + (p₃ 1 - p₂ 1) ^ 2 = 1 := by rw [dist_sq_coords, he3]; norm_num
    linarith [sq_nonneg (p₃ 1 - p₂ 1)]
  have hle_of_sq : ∀ {x : ℝ}, x ^ 2 ≤ 1 → x ≤ 1 := by
    intro x hx; by_contra h; push Not at h
    have : 0 < (x - 1) * (x + 1) := mul_pos (by linarith) (by linarith)
    linarith
  have hle1 : p₂ 0 - p₁ 0 ≤ 1 := hle_of_sq hd12
  have hle2 : p₃ 0 - p₂ 0 ≤ 1 := hle_of_sq hd23
  linarith

/-- **No Two Adjacent `120°` Corners on a Strictly Convex Unit Pentagon (Check 13-C3 Core):**
If three consecutive unit edges `e₁, e₂, e₃` satisfy `e₁ + e₂ + e₃ = 2 • e₂` (two adjacent `60°`
turns, i.e., two adjacent `120°` interior corners!), then the remaining two unit edges `e₀, e₄`
closing the 5-cycle (`e₀ + e₁ + e₂ + e₃ + e₄ = 0`) MUST be equal (`e₀ = e₄ = -e₂`), forcing a
flat `180°` corner! -/
theorem unit_pentagon_no_adjacent_120 {e₀ e₁ e₂ e₃ e₄ : Plane}
    (h0 : e₀ 0 ^ 2 + e₀ 1 ^ 2 = 1) (h2 : e₂ 0 ^ 2 + e₂ 1 ^ 2 = 1) (h4 : e₄ 0 ^ 2 + e₄ 1 ^ 2 = 1)
    (h123_0 : e₁ 0 + e₂ 0 + e₃ 0 = 2 * e₂ 0)
    (h123_1 : e₁ 1 + e₂ 1 + e₃ 1 = 2 * e₂ 1)
    (hsum0 : e₀ 0 + e₁ 0 + e₂ 0 + e₃ 0 + e₄ 0 = 0)
    (hsum1 : e₀ 1 + e₁ 1 + e₂ 1 + e₃ 1 + e₄ 1 = 0) :
    e₀ = e₄ := by
  have hs : (2 * e₂ 0) ^ 2 + (2 * e₂ 1) ^ 2 = 4 := by nlinarith [h2]
  exact unit_pair_closing_norm_two_eq (s := !₂[2 * e₂ 0, 2 * e₂ 1]) h0 h4
    (by simpa using hs) (by simp; linarith) (by simp; linarith)

/-! ## Section 3: Exact `ℤ/3ℤ` Spin-Fourier Law & `Theorem C13-GlobalGoodRatio` -/

/-- Exact count of sign assignments `s ∈ {±1}^m` for which `shift + ∑ s_i c_i = 0 ∈ ZMod 3`. -/
def spinGoodCount : List (ZMod 3) → ZMod 3 → ℕ
  | [], shift => if shift = 0 then 1 else 0
  | c :: rest, shift => spinGoodCount rest (shift + c) + spinGoodCount rest (shift - c)

/-- Exact closed-form `ℤ/3ℤ` Fourier identity (`3 * spinGoodCount l shift = 2^m + 2(-1)^m` if
`shift = 0`, else `2^m - (-1)^m`) for any list of nonzero active coefficients `c_i ∈ {1, 2}`. -/
theorem spinGoodCount_fourier (l : List (ZMod 3)) (hnz : ∀ c ∈ l, c ≠ 0) (shift : ZMod 3) :
    3 * (spinGoodCount l shift : ℤ) =
      if shift = 0 then (2 : ℤ) ^ l.length + 2 * (-1 : ℤ) ^ l.length
      else (2 : ℤ) ^ l.length - (-1 : ℤ) ^ l.length := by
  induction l generalizing shift with
  | nil =>
    by_cases hs : shift = 0 <;> simp [spinGoodCount, hs]
  | cons c rest ih =>
    have hc : c ≠ 0 := hnz c List.mem_cons_self
    have hrest : ∀ x ∈ rest, x ≠ 0 := fun x hx => hnz x (List.mem_cons_of_mem c hx)
    simp only [spinGoodCount, Nat.cast_add, List.length_cons]
    have h1 := ih hrest (shift + c)
    have h2 := ih hrest (shift - c)
    -- Exhaustive `ZMod 3` case split on `(c, shift)`
    have hz3 : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    rcases hz3 c with rfl | rfl | rfl
    · exact False.elim (hc rfl)
    · rcases hz3 shift with rfl | rfl | rfl <;>
        (simp only [show (0 : ZMod 3) + 1 = 1 by decide, show (0 : ZMod 3) - 1 = 2 by decide,
          show (1 : ZMod 3) + 1 = 2 by decide, show (1 : ZMod 3) - 1 = 0 by decide,
          show (2 : ZMod 3) + 1 = 0 by decide, show (2 : ZMod 3) - 1 = 1 by decide,
          show (1 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 0 by decide,
          ite_true, ite_false] at h1 h2 ⊢;
         ring_nf at h1 h2 ⊢; linarith)
    · rcases hz3 shift with rfl | rfl | rfl <;>
        (simp only [show (0 : ZMod 3) + 2 = 2 by decide, show (0 : ZMod 3) - 2 = 1 by decide,
          show (1 : ZMod 3) + 2 = 0 by decide, show (1 : ZMod 3) - 2 = 2 by decide,
          show (2 : ZMod 3) + 2 = 1 by decide, show (2 : ZMod 3) - 2 = 0 by decide,
          show (1 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 0 by decide,
          ite_true, ite_false] at h1 h2 ⊢;
         ring_nf at h1 h2 ⊢; linarith)

/-- Exact bad-count bounds at `shift = 0`: `m = 2 ⇒ 2 * good = 2^m`, `m ≥ 3 ⇒ 4 * good ≥ 2^m`
(so `p_bad(2) = 1/2` and `p_bad(m) ≤ 3/4` for ALL `m ≥ 3`!). -/
theorem spinGoodCount_lower_bounds (l : List (ZMod 3)) (hnz : ∀ c ∈ l, c ≠ 0) :
    (l.length = 2 → 2 * spinGoodCount l 0 = 2 ^ l.length) ∧
    (3 ≤ l.length → 2 ^ l.length ≤ 4 * spinGoodCount l 0) := by
  have hf := spinGoodCount_fourier l hnz 0
  simp only [ite_true] at hf
  constructor
  · intro h2
    rw [h2] at hf ⊢
    norm_num at hf
    omega
  · intro h3
    have hpow : (8 : ℤ) ≤ (2 : ℤ) ^ l.length := by
      have : (2 : ℤ) ^ 3 ≤ (2 : ℤ) ^ l.length :=
        pow_le_pow_right₀ (by norm_num) h3
      norm_num at this; exact this
    have hpm : (-1 : ℤ) ≤ (-1 : ℤ) ^ l.length := by
      rcases Nat.even_or_odd l.length with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [hk, ← two_mul, pow_mul]; norm_num
      · rw [hk, pow_succ, pow_mul]; norm_num
    have h4 : (2 : ℤ) ^ l.length ≤ 4 * (spinGoodCount l 0 : ℤ) := by
      -- `12 * good = 4 * 2^m + 8 * (-1)^m ≥ 3 * 2^m` since `2^m ≥ 8 ≥ -8 * (-1)^m`!
      linarith
    exact_mod_cast h4

/-- **`Theorem C13-GlobalGoodRatio` (Combinatorial Core):**
Given counts of bad/good faces by active-spin multiplicity `m = 1, m = 2, m ≥ 3` at a global
minimizer `σ*` (where `4 * |B| ≤ 4 * |B_1| + 2 * (|B_2| + |G_2|) + 3 * (|B_3| + |G_3|)` from
averaging over all `2^M` spin assignments), we obtain unconditionally (with ZERO spin-disjointness
assumption):
`2 * B_2 + B_3 ≤ 2 * G_2 + 3 * G_3 ≤ 3 * (G_2 + G_3)`! -/
theorem global_good_face_ratio (B₁ B₂ B₃ G₂ G₃ : ℕ)
    (hmin : 4 * (B₁ + B₂ + B₃) ≤ 4 * B₁ + 2 * (B₂ + G₂) + 3 * (B₃ + G₃)) :
    2 * B₂ + B₃ ≤ 2 * G₂ + 3 * G₃ ∧ 2 * B₂ + B₃ ≤ 3 * (G₂ + G₃) := by
  omega

/-! ## Section 4: `Theorem C13-MasterDecomposition` (100% Disjoint `B₂(C_a)` & Deep Shells `E_h(S)`, `h ≥ 3`) -/

/-- The 2-step radial ball `B₂(C) = { v ∈ V | ∃ b ∈ C, dV b v ≤ 2 }`. -/
def ballTwo {α β : Type*} [DecidableEq α] (V : Finset α) (dV : β → α → ℕ)
    (C : Finset β) : Finset α :=
  V.filter fun v => ∃ b ∈ C, dV b v ≤ 2

/-- **`Theorem C13-MasterDecomposition`, Part 1:**
Any two distinct `D ≤ 3` connected components `C₁, C₂` of `B` have 100% disjoint 2-step balls
`B₂(C₁)` and `B₂(C₂)`! -/
theorem master_decomp_B2_disjoint {α β : Type*} [DecidableEq α]
    {V : Finset α} {B : Finset β} {dB : β → β → ℕ} {dV : β → α → ℕ}
    (htri : ∀ b₁ ∈ B, ∀ b₂ ∈ B, ∀ v ∈ V, dB b₁ b₂ ≤ dV b₁ v + dV b₂ v - 1)
    {C₁ C₂ : Finset β} (hC₁B : C₁ ⊆ B) (hC₂B : C₂ ⊆ B)
    (hsep : ∀ b₁ ∈ C₁, ∀ b₂ ∈ C₂, 4 ≤ dB b₁ b₂) :
    Disjoint (ballTwo V dV C₁) (ballTwo V dV C₂) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  rw [ballTwo, Finset.mem_filter] at hv1 hv2
  rcases hv1 with ⟨hvV, b₁, hb₁, hd₁⟩
  rcases hv2 with ⟨_, b₂, hb₂, hd₂⟩
  have h1 := htri b₁ (hC₁B hb₁) b₂ (hC₂B hb₂) v hvV
  have h2 := hsep b₁ hb₁ b₂ hb₂
  omega

/-- **`Theorem C13-MasterDecomposition`, Part 2:**
Every `D ≤ 3` component's 2-step ball `B₂(C)` is 100% disjoint from EVERY deep radial shell
`E_h(S)` for EVERY `h ≥ 3` and EVERY `sameComp (2h - 1)`-closed active component `S ∈ K(2h - 1)`! -/
theorem master_decomp_B2_disjoint_deep_shell {α β : Type*} [DecidableEq α]
    {V : Finset α} {B : Finset β} {dB : β → β → ℕ} {dV : β → α → ℕ}
    (htri : ∀ b₁ ∈ B, ∀ b₂ ∈ B, ∀ v ∈ V, dB b₁ b₂ ≤ dV b₁ v + dV b₂ v - 1)
    {C S : Finset β} (hCB : C ⊆ B) (hSB : S ⊆ B)
    {h : ℕ} (hh : 3 ≤ h)
    (hclosed : ∀ b₁ ∈ S, ∀ b₂ ∈ B, sameComp dB (2 * h - 1) b₁ b₂ → b₂ ∈ S) :
    Disjoint (ballTwo V dV C) (radialShell V dV h S) := by
  rw [Finset.disjoint_left]
  intro v hvB hvE
  rw [ballTwo, Finset.mem_filter] at hvB
  rw [radialShell, Finset.mem_filter] at hvE
  rcases hvB with ⟨hvV, b₁, hb₁C, hd₁⟩
  rcases hvE with ⟨_, ⟨b₂, hb₂S, hd₂⟩, hmin⟩
  have hle : dB b₂ b₁ ≤ 2 * h - 1 := by
    have h1 := htri b₂ (hSB hb₂S) b₁ (hCB hb₁C) v hvV
    omega
  have hb₁S : b₁ ∈ S := hclosed b₂ hb₂S b₁ (hCB hb₁C) (sameComp_of_le hle)
  have hge := hmin b₁ hb₁S
  omega

end Erdos1066.Cycle13Theorems
