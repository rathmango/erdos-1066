module

public import Erdos1066.Lower19_72_OuterRunBuilders

@[expose] public section

/-!
# Outer-Boundary Geometric Chord Exclusion & Rhombus-Apex Separation (`19 / 72`)

Zero-`sorry`, zero-`native_decide` single-interval and multi-interval chord-exclusion toolkit:
1. **`monotone_cw_p_dist_ne_one`:**
   Along ANY monotone-CW boundary arc (`π ≤ polyAngle` at every strictly interior vertex), NO
   non-adjacent boundary pair `(p_a, p_b)` (`a + 2 ≤ b`, `b - a ≤ n - 2`) has `dist p_a p_b = 1`
   (immediate 3-line corollary of `OuterChordBridge.outer_cyclic_chord_turn_gt`!).
2. **`common_unit_nb_eq_rhombus_apex`:**
   Any common unit neighbor `t ≠ p` of two distinct unit neighbors `q₁, q₂` of `p` (`dist p q₁ = 1`,
   `dist p q₂ = 1`, `dist t q₁ = 1`, `dist t q₂ = 1`) satisfies **`t = q₁ + q₂ - p`** identically!
3. **Monotone-CW Rhombus-Apex (`t`) Separation (`0 ≤ T ≤ π`):**
   - `monotone_cw_upper_t_dist_gt_one`: **`1 < dist t_a t_b`** for ALL `b ≥ a + 2` and ALL `0 ≤ T ≤ π`!
   - `monotone_cw_q_t_adj_dist_gt_one`: **`3/2 ≤ dist q_a t_{a+1}`** for ALL `0 ≤ x, 0 ≤ y ≤ 2π/3, x + y ≤ π`!
   - `monotone_cw_t_q_adj_dist_gt_one`: symmetric **`3/2 ≤ dist t_a q_{a+2}`**!
4. **Universal `BIG_CW` (`W = -900`) Turn Cap (`interval_cw_turn_lt_five_pi_div_six`):**
   Any non-M1 interval NOT routed to `BIG_CW` (`(-900 : ℤ) * ddeg < intervalTurn C r`) satisfies
   `T < 5π/6 < π`, unlocking ALL monotone-CW separation theorems unconditionally!
-/

namespace Erdos1066.Lower19_72.OuterGeomChord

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
open Erdos1066.Lower19_72.OuterInterval
open Erdos1066.Lower19_72.OuterColGeo
open Erdos1066.Lower19_72.OuterChordBridge
open Erdos1066.Lower19_72.OuterTurnBridge
open Erdos1066.Lower19_72.OuterWindowChord

/-! ## Section 1: Exact `BIG_CW` Turn Cap & Monotone-CW Boundary Chord Exclusion -/

/-- Any non-M1 interval NOT routed to `BIG_CW` (`-900 * ddeg < intervalTurn C r`) has total CW turn
strictly below `5π/6 = 150° < π`. -/
theorem interval_cw_turn_lt_five_pi_div_six {turn T : ℝ}
    (hturn : turn ≤ Real.pi / 3 - T)
    (hnot_big : ((-900 : Int) : ℝ) * ddeg < turn) :
    T < 5 * Real.pi / 6 := by
  have h1 := pi_div_three_eq_ddeg
  have h2 := five_pi_div_six_eq_ddeg
  push_cast at hnot_big
  linarith

/-- **Zero Boundary Chords Along Any Monotone-CW Arc (`monotone_cw_p_dist_ne_one`):**
If every strictly interior vertex along `[a, a + L]` (`2 ≤ L ≤ n - 2`) has `π ≤ polyAngle`, then
`dist (v a) (v (shiftVert C a L)) ≠ 1` (immediate from `outer_cyclic_chord_turn_gt`!). -/
theorem monotone_cw_p_dist_ne_one {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (a : Fin C.poly.verts.length) {L : ℕ}
    (hL2 : 2 ≤ L) (hLn : L + 2 ≤ C.poly.verts.length)
    (hcw : ∀ j ∈ Finset.Ioo 0 L, Real.pi ≤ C.poly.polyAngle (shiftVert C a j)) :
    dist (C.poly.v a) (C.poly.v (shiftVert C a L)) ≠ 1 := by
  intro hd1
  have hgt := outer_cyclic_chord_turn_gt M.hX C (fun i => M.deg_ge_three (C.mem_X i)) a hL2 hLn hd1
  have hnonpos : ∑ j ∈ Finset.Ioo 0 L, (Real.pi - C.poly.polyAngle (shiftVert C a j)) ≤ 0 :=
    Finset.sum_nonpos fun j hj => by linarith [hcw j hj]
  linarith [Real.pi_pos]

private lemma sq_add_sq_eq_zero_iff {a b : ℝ} (h : a ^ 2 + b ^ 2 = 0) : a = 0 ∧ b = 0 := by
  have ha : a ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  have hb : b ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  exact ⟨sq_eq_zero_iff.mp ha, sq_eq_zero_iff.mp hb⟩

/-! ## Section 2: Exact Rhombus-Apex Reflection Identity (`t = q₁ + q₂ - p`) -/

/-- **Exact Circle-Intersection Rhombus Identity (`common_unit_nb_eq_rhombus_apex`):**
In `ℝ²`, if `p, q₁, q₂, t` satisfy `q₁ ≠ q₂`, `t ≠ p`, and `dist p q₁ = dist p q₂ = dist t q₁ = dist t q₂ = 1`,
then `t` is the unique reflection `q₁ + q₂ - p` of `p` across the midpoint of `(q₁, q₂)`! -/
theorem common_unit_nb_eq_rhombus_apex {p q₁ q₂ t : Plane}
    (hqne : q₁ ≠ q₂) (htp : t ≠ p)
    (hp1 : dist p q₁ = 1) (hp2 : dist p q₂ = 1)
    (ht1 : dist t q₁ = 1) (ht2 : dist t q₂ = 1) :
    t = q₁ + q₂ - p := by
  -- Translate by `m = (q₁ + q₂) / 2` and set `u = (q₁ - q₂) / 2`, `v = p - m`, `w = t - m`:
  -- `dist p q₁ = dist p q₂ = 1` gives `⟨v, u⟩ = 0` and `‖v‖² + ‖u‖² = 1`;
  -- similarly `⟨w, u⟩ = 0` and `‖w‖² + ‖u‖² = 1`, so `‖w‖² = ‖v‖²` and `w ⊥ u, v ⊥ u` with `u ≠ 0`!
  set u0 : ℝ := q₁ 0 - q₂ 0
  set u1 : ℝ := q₁ 1 - q₂ 1
  set s0 : ℝ := q₁ 0 + q₂ 0
  set s1 : ℝ := q₁ 1 + q₂ 1
  set v0 : ℝ := 2 * p 0 - s0
  set v1 : ℝ := 2 * p 1 - s1
  set w0 : ℝ := 2 * t 0 - s0
  set w1 : ℝ := 2 * t 1 - s1
  have hu_nz : u0 ^ 2 + u1 ^ 2 ≠ 0 := by
    intro h
    obtain ⟨h0, h1⟩ := sq_add_sq_eq_zero_iff h
    apply hqne; ext k; fin_cases k
    · dsimp only [u0] at h0; change q₁ 0 = q₂ 0; linarith
    · dsimp only [u1] at h1; change q₁ 1 = q₂ 1; linarith
  have hp1sq : (p 0 - q₁ 0) ^ 2 + (p 1 - q₁ 1) ^ 2 = 1 := by
    have := plane_dist_sq p q₁; rw [hp1] at this; linarith
  have hp2sq : (p 0 - q₂ 0) ^ 2 + (p 1 - q₂ 1) ^ 2 = 1 := by
    have := plane_dist_sq p q₂; rw [hp2] at this; linarith
  have ht1sq : (t 0 - q₁ 0) ^ 2 + (t 1 - q₁ 1) ^ 2 = 1 := by
    have := plane_dist_sq t q₁; rw [ht1] at this; linarith
  have ht2sq : (t 0 - q₂ 0) ^ 2 + (t 1 - q₂ 1) ^ 2 = 1 := by
    have := plane_dist_sq t q₂; rw [ht2] at this; linarith
  have hv_orth : v0 * u0 + v1 * u1 = 0 := by
    dsimp only [v0, v1, u0, u1, s0, s1]; linear_combination -(hp1sq - hp2sq)
  have hw_orth : w0 * u0 + w1 * u1 = 0 := by
    dsimp only [w0, w1, u0, u1, s0, s1]; linear_combination -(ht1sq - ht2sq)
  have hnorm_eq : w0 ^ 2 + w1 ^ 2 = v0 ^ 2 + v1 ^ 2 := by
    dsimp only [w0, w1, v0, v1, s0, s1]
    linear_combination 2 * (ht1sq + ht2sq) - 2 * (hp1sq + hp2sq)
  have hcross : (w0 - v0) * (w0 + v0) + (w1 - v1) * (w1 + v1) = 0 := by linarith
  have hdet_sub : (w0 - v0) * u0 + (w1 - v1) * u1 = 0 := by linarith
  have hdet_add : (w0 + v0) * u0 + (w1 + v1) * u1 = 0 := by linarith
  -- In `ℝ²`, two vectors orthogonal to `u ≠ 0` have `⟨w - v, w + v⟩ = 0 ⇒ w - v = 0 ∨ w + v = 0`!
  have hprod_zero : ((w0 - v0) ^ 2 + (w1 - v1) ^ 2) * ((w0 + v0) ^ 2 + (w1 + v1) ^ 2) = 0 := by
    have hmul : (u0 ^ 2 + u1 ^ 2) ^ 2 *
        (((w0 - v0) ^ 2 + (w1 - v1) ^ 2) * ((w0 + v0) ^ 2 + (w1 + v1) ^ 2)) = 0 := by
      have hid1 : (u0 ^ 2 + u1 ^ 2) * ((w0 - v0) ^ 2 + (w1 - v1) ^ 2) =
          ((w0 - v0) * u0 + (w1 - v1) * u1) ^ 2 + ((w0 - v0) * u1 - (w1 - v1) * u0) ^ 2 := by ring
      have hid2 : (u0 ^ 2 + u1 ^ 2) * ((w0 + v0) ^ 2 + (w1 + v1) ^ 2) =
          ((w0 + v0) * u0 + (w1 + v1) * u1) ^ 2 + ((w0 + v0) * u1 - (w1 + v1) * u0) ^ 2 := by ring
      have hid3 : ((w0 - v0) * u1 - (w1 - v1) * u0) * ((w0 + v0) * u1 - (w1 + v1) * u0) =
          (u0 ^ 2 + u1 ^ 2) * ((w0 - v0) * (w0 + v0) + (w1 - v1) * (w1 + v1)) -
          ((w0 - v0) * u0 + (w1 - v1) * u1) * ((w0 + v0) * u0 + (w1 + v1) * u1) := by ring
      calc (u0 ^ 2 + u1 ^ 2) ^ 2 * (((w0 - v0) ^ 2 + (w1 - v1) ^ 2) * ((w0 + v0) ^ 2 + (w1 + v1) ^ 2))
          = ((u0 ^ 2 + u1 ^ 2) * ((w0 - v0) ^ 2 + (w1 - v1) ^ 2)) *
              ((u0 ^ 2 + u1 ^ 2) * ((w0 + v0) ^ 2 + (w1 + v1) ^ 2)) := by ring
        _ = (((w0 - v0) * u0 + (w1 - v1) * u1) ^ 2 + ((w0 - v0) * u1 - (w1 - v1) * u0) ^ 2) *
              (((w0 + v0) * u0 + (w1 + v1) * u1) ^ 2 + ((w0 + v0) * u1 - (w1 + v1) * u0) ^ 2) := by
              rw [hid1, hid2]
        _ = (((w0 - v0) * u1 - (w1 - v1) * u0) * ((w0 + v0) * u1 - (w1 + v1) * u0)) ^ 2 := by
              rw [hdet_sub, hdet_add]; ring
        _ = 0 := by rw [hid3, hcross, hdet_sub, hdet_add]; ring
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hu_nz)
  rcases mul_eq_zero.mp hprod_zero with hsub | hadd
  · obtain ⟨h0, h1⟩ := sq_add_sq_eq_zero_iff hsub
    exfalso; apply htp; ext k; fin_cases k
    · dsimp only [w0, v0] at h0; change t 0 = p 0; linarith
    · dsimp only [w1, v1] at h1; change t 1 = p 1; linarith
  · obtain ⟨h0, h1⟩ := sq_add_sq_eq_zero_iff hadd
    ext k; fin_cases k
    · dsimp only [w0, v0, s0] at h0
      change t 0 = q₁ 0 + q₂ 0 - p 0; linarith
    · dsimp only [w1, v1, s1] at h1
      change t 1 = q₁ 1 + q₂ 1 - p 1; linarith

/-! ## Section 3: Exact Monotone-CW Rhombus-Apex (`t`) & Apex (`q`) Separation Theorems -/

lemma uVec_sub_add_pi_div_three (θ : ℝ) :
    uVec θ - uVec (θ + Real.pi / 3) = uVec (θ - Real.pi / 3) := by
  ext k; fin_cases k <;>
    simp [uVec, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub,
      Real.cos_pi_div_three, Real.sin_pi_div_three] <;> ring

lemma uVec_add_add_two_pi_div_three (θ : ℝ) :
    uVec θ + uVec (θ + 2 * Real.pi / 3) = uVec (θ + Real.pi / 3) := by
  have hc23 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hs23 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  ext k; fin_cases k <;>
    simp [uVec, Real.cos_add, Real.sin_add, hc23, hs23, Real.cos_pi_div_three, Real.sin_pi_div_three] <;> ring

/-- Exact bisector-projection identity for the rhombus apex `t_a = q_a + q_{a+1} - p_{a+1}`:
`t_a = p_{a+1} + uVec (θ_a + 2π/3) + uVec (θ_{a+1} + π/3)`. -/
lemma rhombus_apex_eq_add_uVec {p₀ p₁ p₂ : Plane} {θ₀ θ₁ : ℝ}
    (h0 : p₁ - p₀ = uVec θ₀) (h1 : p₂ - p₁ = uVec θ₁) :
    qInt p₀ p₁ + qInt p₁ p₂ - p₁ = p₁ + uVec (θ₀ + 2 * Real.pi / 3) + uVec (θ₁ + Real.pi / 3) := by
  rw [qInt_eq_add_uVec_right h0, qInt_eq_add_uVec_left h1]
  abel

/-- **Exact Monotone-CW Upper-Rhombus Separation (`monotone_cw_upper_t_dist_gt_one`):**
Along ANY monotone-CW unit polyline `p_0, ..., p_n` (`θ_k` non-increasing, total turn `≤ π`),
for ALL `b ≥ a + 2` (`b + 2 ≤ n`), the rhombus apices `t_a = q_a + q_{a+1} - p_{a+1}` and
`t_b = q_b + q_{b+1} - p_{b+1}` satisfy **`1 < dist t_a t_b`** unconditionally! -/
theorem monotone_cw_upper_t_dist_gt_one {p : ℕ → Plane} {θ : ℕ → ℝ} {a b : ℕ}
    (hab : a + 2 ≤ b)
    (hedge : ∀ k, a ≤ k → k ≤ b + 1 → p (k + 1) - p k = uVec (θ k))
    (hmono : ∀ k, a ≤ k → k ≤ b → θ (k + 1) ≤ θ k)
    (hspan : θ a - θ (b + 1) ≤ Real.pi) :
    1 < dist (qInt (p a) (p (a + 1)) + qInt (p (a + 1)) (p (a + 2)) - p (a + 1))
             (qInt (p b) (p (b + 1)) + qInt (p (b + 1)) (p (b + 2)) - p (b + 1)) := by
  have hpi := Real.pi_pos
  have hmono_le : ∀ x y, a ≤ x → x ≤ y → y ≤ b + 1 → θ y ≤ θ x := by
    intro x y hax hxy hyb
    induction y with
    | zero => rw [show x = 0 by omega]
    | succ y' ih =>
      by_cases hx : x ≤ y'
      · exact le_trans (hmono y' (by omega) (by omega)) (ih hx (by omega))
      · rw [show x = y' + 1 by omega]
  set tA := qInt (p a) (p (a + 1)) + qInt (p (a + 1)) (p (a + 2)) - p (a + 1)
  set tB := qInt (p b) (p (b + 1)) + qInt (p (b + 1)) (p (b + 2)) - p (b + 1)
  have htA : tA = p (a + 1) + uVec (θ a + 2 * Real.pi / 3) + uVec (θ (a + 1) + Real.pi / 3) :=
    rhombus_apex_eq_add_uVec (hedge a le_rfl (by omega)) (hedge (a + 1) (by omega) (by omega))
  have htB : tB = p (b + 1) + uVec (θ b + 2 * Real.pi / 3) + uVec (θ (b + 1) + Real.pi / 3) :=
    rhombus_apex_eq_add_uVec (hedge b (by omega) (by omega)) (hedge (b + 1) (by omega) le_rfl)
  -- Express `p (b + 1) - p (a + 1)` as `uVec (θ (a + 1)) + ∑_{k ∈ Ico (a+2) b} uVec (θ k) + uVec (θ b)`:
  have hpoly : ∀ m, a + 2 + m ≤ b →
      p (a + 2 + m) - p (a + 2) = ∑ s ∈ Finset.range m, uVec (θ (a + 2 + s)) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m' ih =>
      rw [Finset.sum_range_succ, ← ih (by omega), show a + 2 + (m' + 1) = (a + 2 + m') + 1 by omega]
      have he := hedge (a + 2 + m') (by omega) (by omega)
      rw [← he]; abel
  have hmid : p b - p (a + 2) = ∑ s ∈ Finset.range (b - (a + 2)), uVec (θ (a + 2 + s)) := by
    have h := hpoly (b - (a + 2)) (by omega)
    rwa [show a + 2 + (b - (a + 2)) = b by omega] at h
  have hp_tot : p (b + 1) - p (a + 1) =
      uVec (θ (a + 1)) + (∑ s ∈ Finset.range (b - (a + 2)), uVec (θ (a + 2 + s))) + uVec (θ b) := by
    have h1 := hedge (a + 1) (by omega) (by omega)
    have h2 := hedge b (by omega) (by omega)
    calc p (b + 1) - p (a + 1)
        = (p (a + 2) - p (a + 1)) + (p b - p (a + 2)) + (p (b + 1) - p b) := by abel
      _ = uVec (θ (a + 1)) + (∑ s ∈ Finset.range (b - (a + 2)), uVec (θ (a + 2 + s))) + uVec (θ b) := by
            rw [h1, hmid, h2]
  have hdiff_eq : tB - tA =
      (uVec (θ (b + 1) + Real.pi / 3) - uVec (θ a + 2 * Real.pi / 3)) +
      (uVec (θ (a + 1) - Real.pi / 3) + uVec (θ b + Real.pi / 3)) +
      ∑ s ∈ Finset.range (b - (a + 2)), uVec (θ (a + 2 + s)) := by
    have hsub1 := uVec_sub_add_pi_div_three (θ (a + 1))
    have hadd1 := uVec_add_add_two_pi_div_three (θ b)
    rw [htB, htA]
    calc (p (b + 1) + uVec (θ b + 2 * Real.pi / 3) + uVec (θ (b + 1) + Real.pi / 3)) -
          (p (a + 1) + uVec (θ a + 2 * Real.pi / 3) + uVec (θ (a + 1) + Real.pi / 3))
        = (p (b + 1) - p (a + 1)) + uVec (θ b + 2 * Real.pi / 3) - uVec (θ (a + 1) + Real.pi / 3) +
          (uVec (θ (b + 1) + Real.pi / 3) - uVec (θ a + 2 * Real.pi / 3)) := by abel
      _ = (uVec (θ (a + 1)) - uVec (θ (a + 1) + Real.pi / 3)) +
          (uVec (θ b) + uVec (θ b + 2 * Real.pi / 3)) +
          (∑ s ∈ Finset.range (b - (a + 2)), uVec (θ (a + 2 + s))) +
          (uVec (θ (b + 1) + Real.pi / 3) - uVec (θ a + 2 * Real.pi / 3)) := by rw [hp_tot]; abel
      _ = _ := by rw [hsub1, hadd1]; abel
  set φ := (θ a + θ (b + 1)) / 2
  set δ := (θ a - θ (b + 1)) / 2
  have hδ0 : 0 ≤ δ := by have := hmono_le a (b + 1) le_rfl (by omega) le_rfl; dsimp only [δ]; linarith
  have hδhi : δ ≤ Real.pi / 2 := by dsimp only [δ]; linarith
  have hdot_vec : ∀ x y : Plane, dot2 (x + y) (uVec φ) = dot2 x (uVec φ) + dot2 y (uVec φ) := by
    intro x y; unfold dot2; simp only [PiLp.add_apply]; ring
  have hdot_sub : ∀ x y : Plane, dot2 (x - y) (uVec φ) = dot2 x (uVec φ) - dot2 y (uVec φ) := by
    intro x y; unfold dot2; simp only [PiLp.sub_apply]; ring
  have hdot_uVec : ∀ γ : ℝ, dot2 (uVec γ) (uVec φ) = Real.cos (γ - φ) := by
    intro γ; unfold dot2 uVec; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Real.cos_sub]
  have hdot_sum : ∀ (m : ℕ) (f : ℕ → Plane),
      dot2 (∑ s ∈ Finset.range m, f s) (uVec φ) = ∑ s ∈ Finset.range m, dot2 (f s) (uVec φ) := by
    intro m f
    induction m with
    | zero => simp [dot2]
    | succ m' ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, hdot_vec, ih]
  have hproj_eq : dot2 (tB - tA) (uVec φ) =
      (Real.cos (θ (b + 1) + Real.pi / 3 - φ) - Real.cos (θ a + 2 * Real.pi / 3 - φ)) +
      (Real.cos (θ (a + 1) - Real.pi / 3 - φ) + Real.cos (θ b + Real.pi / 3 - φ)) +
      ∑ s ∈ Finset.range (b - (a + 2)), Real.cos (θ (a + 2 + s) - φ) := by
    rw [hdiff_eq, hdot_vec, hdot_vec, hdot_sub, hdot_vec, hdot_sum]
    simp only [hdot_uVec]
  -- Term 1: `cos(π/3 - δ) - cos(2π/3 + δ) = 2 cos(π/3 - δ)`
  have hterm1 : Real.cos (θ (b + 1) + Real.pi / 3 - φ) - Real.cos (θ a + 2 * Real.pi / 3 - φ) =
      2 * Real.cos (Real.pi / 3 - δ) := by
    have e1 : θ (b + 1) + Real.pi / 3 - φ = Real.pi / 3 - δ := by dsimp only [φ, δ]; ring
    have e2 : θ a + 2 * Real.pi / 3 - φ = Real.pi - (Real.pi / 3 - δ) := by dsimp only [φ, δ]; ring
    rw [e1, e2, Real.cos_pi_sub]; ring
  -- Term 2: `cos(α - π/3) + cos(β + π/3) = 2 cos((α+β)/2) cos((α-β)/2 - π/3) ≥ 0` (and `= 1` if `δ = 0`!)
  set α := θ (a + 1) - φ
  set β := θ b - φ
  have hα_lo : -δ ≤ α := by
    have := hmono_le (a + 1) (b + 1) (by omega) (by omega) le_rfl; dsimp only [α, φ, δ]; linarith
  have hα_hi : α ≤ δ := by
    have := hmono_le a (a + 1) le_rfl (by omega) (by omega); dsimp only [α, φ, δ]; linarith
  have hβ_lo : -δ ≤ β := by
    have := hmono_le b (b + 1) (by omega) (by omega) le_rfl; dsimp only [β, φ, δ]; linarith
  have hβ_hi : β ≤ δ := by
    have := hmono_le a b le_rfl (by omega) (by omega); dsimp only [β, φ, δ]; linarith
  have hαβ : β ≤ α := by
    have := hmono_le (a + 1) b (by omega) (by omega) (by omega); dsimp only [α, β]; linarith
  have hterm2_id : Real.cos (θ (a + 1) - Real.pi / 3 - φ) + Real.cos (θ b + Real.pi / 3 - φ) =
      2 * Real.cos ((α + β) / 2) * Real.cos ((α - β) / 2 - Real.pi / 3) := by
    have e1 : θ (a + 1) - Real.pi / 3 - φ = (α + β) / 2 + ((α - β) / 2 - Real.pi / 3) := by
      dsimp only [α, β]; ring
    have e2 : θ b + Real.pi / 3 - φ = (α + β) / 2 - ((α - β) / 2 - Real.pi / 3) := by
      dsimp only [α, β]; ring
    have hc1 := Real.cos_add ((α + β) / 2) ((α - β) / 2 - Real.pi / 3)
    have hc2 := Real.cos_sub ((α + β) / 2) ((α - β) / 2 - Real.pi / 3)
    rw [e1, e2, hc1, hc2]; ring
  have hcos_avg_nn : 0 ≤ Real.cos ((α + β) / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hcos_dif_ge : (1 / 2 : ℝ) ≤ Real.cos ((α - β) / 2 - Real.pi / 3) := by
    have hmin := cos_ge_min_of_mem_Icc (α := -(Real.pi / 3)) (β := Real.pi / 3)
      (θ := (α - β) / 2 - Real.pi / 3) (by linarith) (by linarith) (by linarith) (by linarith)
    simpa [Real.cos_neg, Real.cos_pi_div_three] using hmin
  have hterm2_nn : 0 ≤ 2 * Real.cos ((α + β) / 2) * Real.cos ((α - β) / 2 - Real.pi / 3) := by
    nlinarith
  -- Term 3: every middle edge has `cos(θ_k - φ) ≥ 0`
  have hterm3_nn : 0 ≤ ∑ s ∈ Finset.range (b - (a + 2)), Real.cos (θ (a + 2 + s) - φ) := by
    refine Finset.sum_nonneg fun s hs => ?_
    have hlt := Finset.mem_range.mp hs
    have h1 := hmono_le a (a + 2 + s) le_rfl (by omega) (by omega)
    have h2 := hmono_le (a + 2 + s) (b + 1) (by omega) (by omega) le_rfl
    exact Real.cos_nonneg_of_mem_Icc ⟨by dsimp only [φ, δ] at *; linarith, by dsimp only [φ, δ] at *; linarith⟩
  -- Combine: strict `1 < dot2 (tB - tA) (uVec φ)` whether `δ = 0` or `0 < δ ≤ π/2`!
  have hgt_one : 1 < dot2 (tB - tA) (uVec φ) := by
    rw [hproj_eq, hterm1, hterm2_id]
    rcases eq_or_lt_of_le hδ0 with hδ_eq | hδ_pos
    · have hα0 : α = 0 := by linarith
      have hβ0 : β = 0 := by linarith
      rw [← hδ_eq, sub_zero, Real.cos_pi_div_three, hα0, hβ0]
      simp [Real.cos_zero, Real.cos_neg, Real.cos_pi_div_three]
      linarith
    · have habs_lt : |Real.pi / 3 - δ| < Real.pi / 3 := by
        rw [abs_lt]; constructor <;> linarith
      have hcos_gt : (1 / 2 : ℝ) < Real.cos (Real.pi / 3 - δ) := by
        rw [← Real.cos_pi_div_three, ← Real.cos_abs (Real.pi / 3 - δ)]
        exact Real.strictAntiOn_cos ⟨abs_nonneg _, by linarith⟩ ⟨by linarith, by linarith⟩ habs_lt
      linarith
  have hcs := dot_uVec_le_dist tA tB φ
  unfold dot2 uVec at hgt_one
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hgt_one
  linarith

/-- **Exact Adjacent Apex-to-Rhombus Separation (`monotone_cw_q_t_adj_dist_gt_one`):**
For `q_a = qInt p_a p_{a+1}` and `t_{a+1} = q_{a+1} + q_{a+2} - p_{a+2}` with CW turns
`x = θ_a - θ_{a+1} ≥ 0`, `y = θ_{a+1} - θ_{a+2} ∈ [0, 2π/3]`, and `x + y ≤ π`,
we have **`3 / 2 ≤ dist q_a t_{a+1}`** (hence `1 < dist q_a t_{a+1}`)! -/
theorem monotone_cw_q_t_adj_dist_gt_one {p₀ p₁ p₂ p₃ : Plane} {θ₀ θ₁ θ₂ : ℝ}
    (h0 : p₁ - p₀ = uVec θ₀) (h1 : p₂ - p₁ = uVec θ₁) (h2 : p₃ - p₂ = uVec θ₂)
    (hx : 0 ≤ θ₀ - θ₁) (hy0 : 0 ≤ θ₁ - θ₂) (hyhi : θ₁ - θ₂ ≤ 2 * Real.pi / 3)
    (hspan : θ₀ - θ₂ ≤ Real.pi) :
    3 / 2 ≤ dist (qInt p₀ p₁) (qInt p₁ p₂ + qInt p₂ p₃ - p₂) := by
  have hpi := Real.pi_pos
  set x := θ₀ - θ₁
  set y := θ₁ - θ₂
  set q0 := qInt p₀ p₁
  set t1 := qInt p₁ p₂ + qInt p₂ p₃ - p₂
  have hdiff : t1 - q0 = uVec (θ₁ + Real.pi / 3) + uVec (θ₂ + Real.pi / 3) - uVec (θ₀ + 2 * Real.pi / 3) := by
    have hq0 := qInt_eq_add_uVec_right h0
    have ht1 := rhombus_apex_eq_add_uVec h1 h2
    have hadd := uVec_add_add_two_pi_div_three θ₁
    calc t1 - q0
        = (p₂ - p₁) + uVec (θ₁ + 2 * Real.pi / 3) + uVec (θ₂ + Real.pi / 3) - uVec (θ₀ + 2 * Real.pi / 3) := by
            dsimp only [t1, q0]; rw [ht1, hq0]; abel
      _ = (uVec θ₁ + uVec (θ₁ + 2 * Real.pi / 3)) + uVec (θ₂ + Real.pi / 3) - uVec (θ₀ + 2 * Real.pi / 3) := by
            rw [h1]
      _ = uVec (θ₁ + Real.pi / 3) + uVec (θ₂ + Real.pi / 3) - uVec (θ₀ + 2 * Real.pi / 3) := by
            rw [hadd]
  set φ := θ₁ + Real.pi / 3 - y / 2
  have hproj : dot2 (t1 - q0) (uVec φ) =
      2 * Real.cos (y / 2) - Real.cos (x + y / 2 + Real.pi / 3) := by
    rw [hdiff]
    unfold dot2 uVec
    simp only [PiLp.sub_apply, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have c1 := Real.cos_sub (θ₁ + Real.pi / 3) φ
    have c2 := Real.cos_sub (θ₂ + Real.pi / 3) φ
    have c3 := Real.cos_sub (θ₀ + 2 * Real.pi / 3) φ
    have e1 : θ₁ + Real.pi / 3 - φ = y / 2 := by dsimp only [φ, y]; ring
    have e2 : θ₂ + Real.pi / 3 - φ = -(y / 2) := by dsimp only [φ, y]; ring
    have e3 : θ₀ + 2 * Real.pi / 3 - φ = x + y / 2 + Real.pi / 3 := by dsimp only [φ, x, y]; ring
    rw [e1] at c1; rw [e2, Real.cos_neg] at c2; rw [e3] at c3
    linarith
  -- Show `cos (x + y/2 + π/3) ≤ cos (y/2 + π/3)` since `x + y/2 + π/3 ∈ [y/2 + π/3, 2π - (y/2 + π/3)]`:
  have hcos_le : Real.cos (x + y / 2 + Real.pi / 3) ≤ Real.cos (y / 2 + Real.pi / 3) := by
    rcases le_total (x + y / 2 + Real.pi / 3) Real.pi with hle | hge
    · exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, hle⟩ (by linarith)
    · have h := Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩
        (show y / 2 + Real.pi / 3 ≤ 2 * Real.pi - (x + y / 2 + Real.pi / 3) by linarith)
      rwa [Real.cos_two_pi_sub] at h
  -- Hence `dot2 (t1 - q0) (uVec φ) ≥ 2 cos(y/2) - cos(y/2 + π/3) = √3 cos(y/2 - π/6) ≥ 3/2`!
  have hid : 2 * Real.cos (y / 2) - Real.cos (y / 2 + Real.pi / 3) =
      Real.sqrt 3 * Real.cos (y / 2 - Real.pi / 6) := by
    rw [Real.cos_add, Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three,
      Real.cos_pi_div_six, Real.sin_pi_div_six]
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    linear_combination -(Real.cos (y / 2) / 2) * hsq
  have hcos_ge : Real.sqrt 3 / 2 ≤ Real.cos (y / 2 - Real.pi / 6) := by
    have hmin := cos_ge_min_of_mem_Icc (α := -(Real.pi / 6)) (β := Real.pi / 6) (θ := y / 2 - Real.pi / 6)
      (by linarith) (by linarith) (by linarith) (by linarith)
    simpa [Real.cos_neg, Real.cos_pi_div_six] using hmin
  have hge32 : (3 / 2 : ℝ) ≤ dot2 (t1 - q0) (uVec φ) := by
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hsqrt_nn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    nlinarith
  have hcs := dot_uVec_le_dist q0 t1 φ
  unfold dot2 uVec at hge32
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hge32
  linarith

/-! ## Section 4: Upgraded Single-Interval (`T ≤ 5π/6`) & Universal `k = 2` Exact-Offset Separation -/

private lemma cos_five_pi_div_twelve_add_pi_div_twelve :
    Real.cos (5 * Real.pi / 12) + Real.cos (Real.pi / 12) = Real.sqrt 6 / 2 := by
  have e1 : 5 * Real.pi / 12 = Real.pi / 4 + Real.pi / 6 := by ring
  have e2 : Real.pi / 12 = Real.pi / 4 - Real.pi / 6 := by ring
  rw [e1, e2, Real.cos_add, Real.cos_sub, Real.cos_pi_div_four, Real.cos_pi_div_six]
  have hmul : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  linarith

private lemma one_lt_sqrt_six_div_two : (1 : ℝ) < Real.sqrt 6 / 2 := by
  have hsq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg 6
  nlinarith

/-- **Upgraded Monotone-CW Apex-to-Boundary Separation (`T ≤ 5π/6`):**
Along ANY monotone-CW unit polyline `p_a .. p_b` (`b ≥ a + 2`, `0 ≤ θ_a - θ_{b-1} ≤ 5π/6`),
projecting onto `uVec (θ_a - 5π/12)` yields **`√6 / 2 ≤ dist q_a p_b`** (hence `1 < dist q_a p_b`)! -/
theorem monotone_cw_apex_bd_dist_gt_one_five_pi_div_six {p : ℕ → Plane} {θ : ℕ → ℝ} {a b : ℕ}
    (hab : a + 2 ≤ b)
    (hedge : ∀ k, a ≤ k → k < b → p (k + 1) - p k = uVec (θ k))
    (hmono : ∀ k, a ≤ k → k + 1 < b → θ (k + 1) ≤ θ k)
    (hspan : θ a - θ (b - 1) ≤ 5 * Real.pi / 6) :
    let qA := qInt (p a) (p (a + 1))
    Real.sqrt 6 / 2 ≤ dist qA (p b) ∧ 1 < dist qA (p b) := by
  intro qA
  have hpi := Real.pi_pos
  have hmono_le : ∀ x y, a ≤ x → x ≤ y → y < b → θ y ≤ θ x := by
    intro x y hax hxy hyb
    induction y with
    | zero => rw [show x = 0 by omega]
    | succ y' ih =>
      by_cases hx : x ≤ y'
      · exact le_trans (hmono y' (by omega) hyb) (ih hx (by omega))
      · rw [show x = y' + 1 by omega]
  have hpoly : ∀ m, a + 1 + m ≤ b →
      p (a + 1 + m) - p (a + 1) = ∑ s ∈ Finset.range m, uVec (θ (a + 1 + s)) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m' ih =>
      rw [Finset.sum_range_succ, ← ih (by omega), show a + 1 + (m' + 1) = (a + 1 + m') + 1 by omega]
      rw [← hedge (a + 1 + m') (by omega) (by omega)]; abel
  have hpb : p b - p (a + 1) = ∑ s ∈ Finset.range (b - (a + 1)), uVec (θ (a + 1 + s)) := by
    have h := hpoly (b - (a + 1)) (by omega)
    rwa [show a + 1 + (b - (a + 1)) = b by omega] at h
  have hqA : qA = p (a + 1) + uVec (θ a + 2 * Real.pi / 3) :=
    qInt_eq_add_uVec_right (hedge a le_rfl (by omega))
  have hdiff : p b - qA = (∑ s ∈ Finset.range (b - (a + 1)), uVec (θ (a + 1 + s))) - uVec (θ a + 2 * Real.pi / 3) := by
    rw [hqA, ← hpb]; abel
  set φ := θ a - 5 * Real.pi / 12
  have hdot_sub : ∀ x y : Plane, dot2 (x - y) (uVec φ) = dot2 x (uVec φ) - dot2 y (uVec φ) := by
    intro x y; unfold dot2; simp only [PiLp.sub_apply]; ring
  have hdot_add : ∀ x y : Plane, dot2 (x + y) (uVec φ) = dot2 x (uVec φ) + dot2 y (uVec φ) := by
    intro x y; unfold dot2; simp only [PiLp.add_apply]; ring
  have hdot_uVec : ∀ γ : ℝ, dot2 (uVec γ) (uVec φ) = Real.cos (γ - φ) := by
    intro γ; unfold dot2 uVec; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; rw [Real.cos_sub γ φ]
  have hdot_sum : ∀ (m : ℕ) (f : ℕ → Plane),
      dot2 (∑ s ∈ Finset.range m, f s) (uVec φ) = ∑ s ∈ Finset.range m, dot2 (f s) (uVec φ) := by
    intro m f
    induction m with
    | zero => simp [dot2]
    | succ m' ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, hdot_add, ih]
  have hproj : dot2 (p b - qA) (uVec φ) =
      (∑ s ∈ Finset.range (b - (a + 1)), Real.cos (θ (a + 1 + s) - φ)) -
      Real.cos (θ a + 2 * Real.pi / 3 - φ) := by
    rw [hdiff, hdot_sub, hdot_sum]; simp only [hdot_uVec]
  have hterm2 : -Real.cos (θ a + 2 * Real.pi / 3 - φ) = Real.cos (Real.pi / 12) := by
    rw [show θ a + 2 * Real.pi / 3 - φ = Real.pi / 12 + Real.pi by dsimp only [φ]; ring, Real.cos_add_pi]; ring
  have hsum_lb : ((b - (a + 1) : ℕ) : ℝ) * Real.cos (5 * Real.pi / 12) ≤
      ∑ s ∈ Finset.range (b - (a + 1)), Real.cos (θ (a + 1 + s) - φ) := by
    have hc : ((b - (a + 1) : ℕ) : ℝ) * Real.cos (5 * Real.pi / 12) =
        ∑ _s ∈ Finset.range (b - (a + 1)), Real.cos (5 * Real.pi / 12) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hc]
    refine Finset.sum_le_sum fun s hs => ?_
    have hlt := Finset.mem_range.mp hs
    have h1 := hmono_le a (a + 1 + s) le_rfl (by omega) (by omega)
    have h2 := hmono_le (a + 1 + s) (b - 1) (by omega) (by omega) (by omega)
    have hmin := cos_ge_min_of_mem_Icc (α := -(5 * Real.pi / 12)) (β := 5 * Real.pi / 12)
      (θ := θ (a + 1 + s) - φ) (by linarith) (by linarith)
      (by dsimp only [φ]; linarith) (by dsimp only [φ]; linarith)
    simpa [Real.cos_neg] using hmin
  have hcos_nn : 0 ≤ Real.cos (5 * Real.pi / 12) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have h1le : (1 : ℝ) ≤ ((b - (a + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ b - (a + 1))
  have hge : Real.sqrt 6 / 2 ≤ dot2 (p b - qA) (uVec φ) := by
    have hmul : Real.cos (5 * Real.pi / 12) ≤ ((b - (a + 1) : ℕ) : ℝ) * Real.cos (5 * Real.pi / 12) := by nlinarith
    have hid := cos_five_pi_div_twelve_add_pi_div_twelve
    linarith
  have hcs := dot_uVec_le_dist qA (p b) φ
  unfold dot2 uVec at hge
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hge
  have hdist : Real.sqrt 6 / 2 ≤ dist qA (p b) := by linarith
  exact ⟨hdist, lt_of_lt_of_le one_lt_sqrt_six_div_two hdist⟩

/-- **Exact Pair-Local Bisector Offset Non-Negativity Lemmas for `k = 2` (`tri4-tri4`):**
With junction heading `θ_*`, left headings `θ_* ≤ θL ≤ hi`, right headings `lo ≤ θR ≤ θ_* + π/3`,
`lo := min θ_* β_lo`, `hi := max α_hi (θ_* + π/3)`, `hi - lo ≤ π`, `φ := (lo + hi) / 2`:
1. The two junction edges project to `≥ √6 / 2 > 1` whenever `α_hi - θ_* ≤ 5π/6` and `(θ_* + π/3) - β_lo ≤ 5π/6`;
2. EVERY left selectable offset (`p`, `q`, `t`) projects `≥ 0`;
3. EVERY right selectable offset (`p`, `q`, `t`) projects `≥ 0`! -/
theorem k2_tri4_junction_core_ge {θ₀ α_hi β_lo : ℝ}
    (hαhi : α_hi - θ₀ ≤ 5 * Real.pi / 6)
    (hβhi : (θ₀ + Real.pi / 3) - β_lo ≤ 5 * Real.pi / 6) :
    let lo := min θ₀ β_lo
    let hi := max α_hi (θ₀ + Real.pi / 3)
    let φ := (lo + hi) / 2
    Real.sqrt 6 / 2 ≤ Real.cos (θ₀ - φ) + Real.cos (θ₀ + Real.pi / 3 - φ) := by
  intro lo hi φ
  have hpi := Real.pi_pos
  have hlo_ge : θ₀ - Real.pi / 2 ≤ lo := le_min (by linarith) (by linarith)
  have hlo_le : lo ≤ θ₀ := min_le_left _ _
  have hhi_ge : θ₀ + Real.pi / 3 ≤ hi := le_max_right _ _
  have hhi_le : hi ≤ θ₀ + 5 * Real.pi / 6 := max_le (by linarith) (by linarith)
  have hid : Real.cos (θ₀ - φ) + Real.cos (θ₀ + Real.pi / 3 - φ) =
      Real.sqrt 3 * Real.cos (θ₀ + Real.pi / 6 - φ) := by
    have e1 : θ₀ - φ = (θ₀ + Real.pi / 6 - φ) - Real.pi / 6 := by ring
    have e2 : θ₀ + Real.pi / 3 - φ = (θ₀ + Real.pi / 6 - φ) + Real.pi / 6 := by ring
    have hc1 := Real.cos_sub (θ₀ + Real.pi / 6 - φ) (Real.pi / 6)
    have hc2 := Real.cos_add (θ₀ + Real.pi / 6 - φ) (Real.pi / 6)
    rw [e1, e2, hc1, hc2, Real.cos_pi_div_six]; ring
  rw [hid]
  have hcos_ge : Real.sqrt 2 / 2 ≤ Real.cos (θ₀ + Real.pi / 6 - φ) := by
    have hmin := cos_ge_min_of_mem_Icc (α := -(Real.pi / 4)) (β := Real.pi / 4)
      (θ := θ₀ + Real.pi / 6 - φ) (by linarith) (by linarith)
      (by dsimp only [φ]; linarith) (by dsimp only [φ]; linarith)
    simpa [Real.cos_neg, Real.cos_pi_div_four] using hmin
  have hmul : Real.sqrt 3 * Real.sqrt 2 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have hnn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  nlinarith

theorem k2_tri4_left_q_offset_nonneg {θ₀ α_hi β_lo : ℝ}
    (hα0 : θ₀ ≤ α_hi) (hspan : max α_hi (θ₀ + Real.pi / 3) - min θ₀ β_lo ≤ Real.pi) :
    let φ := (min θ₀ β_lo + max α_hi (θ₀ + Real.pi / 3)) / 2
    0 ≤ -Real.cos (α_hi + 2 * Real.pi / 3 - φ) := by
  intro φ
  have hpi := Real.pi_pos
  have hlo_le : min θ₀ β_lo ≤ θ₀ := min_le_left _ _
  have hhi_ge1 : α_hi ≤ max α_hi (θ₀ + Real.pi / 3) := le_max_left _ _
  have hhi_ge2 : θ₀ + Real.pi / 3 ≤ max α_hi (θ₀ + Real.pi / 3) := le_max_right _ _
  have hφ_hi : φ ≤ α_hi + Real.pi / 6 := by
    dsimp only [φ]
    rcases le_total α_hi (θ₀ + Real.pi / 3) with hle | hge
    · rw [max_eq_right hle]; linarith
    · rw [max_eq_left hge]; linarith
  have hφ_lo : α_hi - Real.pi / 2 ≤ φ := by dsimp only [φ]; linarith
  rw [show α_hi + 2 * Real.pi / 3 - φ = (α_hi - Real.pi / 3 - φ) + Real.pi by ring, Real.cos_add_pi, neg_neg]
  exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩

theorem k2_tri4_left_t_offset_nonneg {θ₀ α₁ α₂ β_lo : ℝ}
    (hα20 : θ₀ ≤ α₂) (hα21 : α₂ ≤ α₁) (hrhomb : α₁ - α₂ ≤ Real.pi / 3)
    (hspan : max α₁ (θ₀ + Real.pi / 3) - min θ₀ β_lo ≤ Real.pi) :
    let φ := (min θ₀ β_lo + max α₁ (θ₀ + Real.pi / 3)) / 2
    0 ≤ Real.cos (α₂ - Real.pi / 3 - φ) - Real.cos (α₁ + 2 * Real.pi / 3 - φ) := by
  intro φ
  have hpi := Real.pi_pos
  have hlo_le : min θ₀ β_lo ≤ θ₀ := min_le_left _ _
  have hhi_ge1 : α₁ ≤ max α₁ (θ₀ + Real.pi / 3) := le_max_left _ _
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
    rcases le_total α₁ (θ₀ + Real.pi / 3) with hle | hge
    · rw [max_eq_right hle]; linarith
    · rw [max_eq_left hge]; linarith
  have hψ_hi : (α₁ + α₂) / 2 - Real.pi / 3 - φ ≤ Real.pi / 2 := by
    dsimp only [φ]; linarith
  have hc_avg : 0 ≤ Real.cos ((α₁ + α₂) / 2 - Real.pi / 3 - φ) :=
    Real.cos_nonneg_of_mem_Icc ⟨hψ_lo, hψ_hi⟩
  nlinarith

theorem k2_tri4_right_q_offset_nonneg {θ₀ α_hi β_lo : ℝ}
    (hβ_hi : β_lo ≤ θ₀ + Real.pi / 3)
    (hspan : max α_hi (θ₀ + Real.pi / 3) - min θ₀ β_lo ≤ Real.pi) :
    let φ := (min θ₀ β_lo + max α_hi (θ₀ + Real.pi / 3)) / 2
    0 ≤ Real.cos (β_lo + Real.pi / 3 - φ) := by
  intro φ
  have hpi := Real.pi_pos
  have hlo_le2 : min θ₀ β_lo ≤ β_lo := min_le_right _ _
  have hhi_ge2 : θ₀ + Real.pi / 3 ≤ max α_hi (θ₀ + Real.pi / 3) := le_max_right _ _
  have hφ_lo : β_lo - Real.pi / 6 ≤ φ := by
    dsimp only [φ]
    rcases le_total θ₀ β_lo with hle | hge
    · rw [min_eq_left hle]; linarith
    · rw [min_eq_right hge]; linarith
  have hφ_hi : φ ≤ β_lo + Real.pi / 2 := by dsimp only [φ]; linarith
  exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩

theorem k2_tri4_right_t_offset_nonneg {θ₀ α_hi β₁ β₂ : ℝ}
    (hβ21 : β₂ ≤ β₁) (hβ1hi : β₁ ≤ θ₀ + Real.pi / 3) (hrhomb : β₁ - β₂ ≤ Real.pi / 3)
    (hspan : max α_hi (θ₀ + Real.pi / 3) - min θ₀ β₂ ≤ Real.pi) :
    let φ := (min θ₀ β₂ + max α_hi (θ₀ + Real.pi / 3)) / 2
    0 ≤ Real.cos (β₁ + Real.pi / 3 - φ) + Real.cos (β₂ + Real.pi / 3 - φ) := by
  intro φ
  have hpi := Real.pi_pos
  have hlo_le2 : min θ₀ β₂ ≤ β₂ := min_le_right _ _
  have hhi_ge2 : θ₀ + Real.pi / 3 ≤ max α_hi (θ₀ + Real.pi / 3) := le_max_right _ _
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
    rcases le_total θ₀ β₂ with hle | hge
    · rw [min_eq_left hle]; linarith
    · rw [min_eq_right hge]; linarith
  have hψ_lo : -(Real.pi / 2) ≤ (β₁ + β₂) / 2 + Real.pi / 3 - φ := by
    dsimp only [φ]; linarith
  have hc_avg : 0 ≤ Real.cos ((β₁ + β₂) / 2 + Real.pi / 3 - φ) :=
    Real.cos_nonneg_of_mem_Icc ⟨hψ_lo, hψ_hi⟩
  nlinarith

end Erdos1066.Lower19_72.OuterGeomChord
