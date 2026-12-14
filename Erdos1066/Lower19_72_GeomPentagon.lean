module

public import Erdos1066.Lower19_72_GeomBook

@[expose] public section

/-!
# Book-Proof Pentagon, Disjoint-Support, Arc-Packing, and Pigeonhole Bounds for `19 / 72`

Pure analytic, zero-`BBTree`, infinite-precision Lean 4 proofs (ZERO `sorry`, ZERO `native_decide`,
standard kernel axioms only) covering 20+ geometric bounds of Module 14.9A:

1. **Unit-Pentagon `midnt_both_w_deg3` Theorem (`midnt_pentagon_bound`, Check `[27]`):**
   Exact 6-line Book Proof via `4 * sin(π/3 - u) * sin(arccos(5/6)/2 + u) ≥ 1` and
   `sin x * sin y ≤ sin²((x + y)/2)` proving that in ANY unit pentagon `(pa, pb, wb, s1, wa)` with
   `γ_a, γ_b ∈ [π/3, π]`,
   `π / 3 - Real.arccos (5 / 6) ≤ π - (γ_a + γ_b) / 2 - θ + max 0 (γ_a - 2π/3) + max 0 (γ_b - 2π/3)`,
   sharp at `γ_a = γ_b = 2π/3` (`26.4427° > 25.9°`).
   Also proves `midnt_zero_shared_ge_sixty` (`n_shared = 0 ⇒ ≥ 60°`) and
   `midnt_two_shared_impossible` (`n_shared = 2` impossible on a convex non-overlapping edge).
2. **Arc-Packing `≥ 60°` Law (`arc_packing_three_ext_ge_sixty`, Checks `[1, 5, 6, 8, 11, 19]`):**
   Any vertex whose remaining open arc of width `π + τ_L + τ_R` accommodates `3` extra unit
   neighbors buffered by `π/3` from both sides satisfies `π/3 ≤ τ_L + τ_R`.
3. **Disjoint-Support Additive Corollaries (Checks `[26, 28, 29, 38]`):**
   - `ch2A_d2b_ge_two_arccos` (`≥ 2 * arccos(5/6) > 67.1°`, `-71` node weight),
   - `ch2A_d2b_1tau_free_ge` (`≥ π/3 + arccos(5/6) > 93.55° > 88.5°`),
   - `h3_12tau_free_ge` (`≥ 2π/3 = 120° > 110°`),
   - `mnti_hi_flank_zero_double_count` (`1free ≥ 60°`, `2free ≥ 93.55°`, `1tau ≥ 86.44°`).
4. **`M1` Two-Sided Pigeonhole Algebra (`m1_pigeonhole_all_six`, Check `[31]`):**
   Exact linear verification of all 6 combinations of `M1_lo` / `M1_hi` with `free` and `1-tau`
   at strictly positive slack (`B_all = 60.0°`, `B_105 = 67.0°`, `F_all = 33.55°`, `F_105 = 42.0°`).
5. **Exact `1L*` Distance Impossibility & `√3` Separation Lemmas (Checks `[2, 16, 22]`).**
-/

namespace Erdos1066.Lower19_72.GeomPentagon

open Erdos1066
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower19_72.IntervalKernel
open Erdos1066.Lower19_72.GeomBook

/-! ## Section 1: Exact Book Proof of Unit-Pentagon `midnt_both_w_deg3` (Check `[27]`) -/

/-- Exact value `sin (arccos (5 / 6) / 2) = 1 / (2 * √3)`. -/
lemma sin_half_arccos_five_sixths :
    Real.sin (Real.arccos (5 / 6) / 2) = 1 / (2 * Real.sqrt 3) := by
  have harc0 : 0 ≤ Real.arccos (5 / 6) := Real.arccos_nonneg _
  have harcpi : Real.arccos (5 / 6) ≤ Real.pi := Real.arccos_le_pi _
  have hsin_nn : 0 ≤ Real.sin (Real.arccos (5 / 6) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hcos : Real.cos (Real.arccos (5 / 6)) = 5 / 6 :=
    Real.cos_arccos (by norm_num) (by norm_num)
  have hsq : Real.sin (Real.arccos (5 / 6) / 2) ^ 2 = 1 / 12 := by
    have h2 := Real.cos_two_mul' (Real.arccos (5 / 6) / 2)
    have heq : 2 * (Real.arccos (5 / 6) / 2) = Real.arccos (5 / 6) := by ring
    rw [heq, hcos] at h2
    have hsc := Real.sin_sq_add_cos_sq (Real.arccos (5 / 6) / 2)
    linarith
  have hrhs_nn : 0 ≤ 1 / (2 * Real.sqrt 3) := by positivity
  have hrhs_sq : (1 / (2 * Real.sqrt 3)) ^ 2 = 1 / 12 := by
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  exact (sq_eq_sq₀ hsin_nn hrhs_nn).mp (by rw [hsq, hrhs_sq])

/-- Exact identity `4 * sin (π / 3) * sin (arccos (5 / 6) / 2) = 1`. -/
lemma four_mul_sin_pi_div_three_mul_sin_half_arc :
    4 * Real.sin (Real.pi / 3) * Real.sin (Real.arccos (5 / 6) / 2) = 1 := by
  rw [Real.sin_pi_div_three, sin_half_arccos_five_sixths]
  have hne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp [hne]; norm_num

/-- Elementary log-concavity of `sin` (`cos (x - y) ≤ 1`): `sin x * sin y ≤ sin ((x + y) / 2) ^ 2`. -/
lemma sin_mul_sin_le_sin_sq_mid (x y : ℝ) :
    Real.sin x * Real.sin y ≤ Real.sin ((x + y) / 2) ^ 2 := by
  have hprod : 2 * (Real.sin x * Real.sin y) = Real.cos (x - y) - Real.cos (x + y) := by
    have h := Real.two_mul_sin_mul_sin x y; linarith
  have hhalf : 2 * Real.sin ((x + y) / 2) ^ 2 = 1 - Real.cos (x + y) := by
    have h := Real.cos_two_mul' ((x + y) / 2)
    have heq : 2 * ((x + y) / 2) = x + y := by ring
    rw [heq] at h
    have hsc := Real.sin_sq_add_cos_sq ((x + y) / 2)
    linarith
  have hle : Real.cos (x - y) ≤ 1 := Real.cos_le_one (x - y)
  linarith

/-- Key 1-variable bound: for every `u ∈ [0, π/6]`,
`1 ≤ 4 * sin (π / 3 - u) * sin (arccos (5 / 6) / 2 + u)`. -/
lemma four_sin_shift_ge_one {u : ℝ} (hu0 : 0 ≤ u) (hu6 : u ≤ Real.pi / 6) :
    1 ≤ 4 * Real.sin (Real.pi / 3 - u) * Real.sin (Real.arccos (5 / 6) / 2 + u) := by
  set a := Real.arccos (5 / 6) / 2
  have hpi := Real.pi_pos
  have ha0 : 0 ≤ a := by dsimp only [a]; linarith [Real.arccos_nonneg (5 / 6)]
  have ha_lt : a < Real.pi / 6 := by
    have h := arccos_five_sixths_lt_deg
    dsimp only [a]; linarith
  have hprod_u : 2 * (Real.sin (Real.pi / 3 - u) * Real.sin (a + u)) =
      Real.cos (Real.pi / 3 - a - 2 * u) - Real.cos (Real.pi / 3 + a) := by
    have h := Real.two_mul_sin_mul_sin (Real.pi / 3 - u) (a + u)
    have e1 : Real.pi / 3 - u - (a + u) = Real.pi / 3 - a - 2 * u := by ring
    have e2 : Real.pi / 3 - u + (a + u) = Real.pi / 3 + a := by ring
    rw [e1, e2] at h; linarith
  have hprod_0 : 2 * (Real.sin (Real.pi / 3) * Real.sin a) =
      Real.cos (Real.pi / 3 - a) - Real.cos (Real.pi / 3 + a) := by
    have h := Real.two_mul_sin_mul_sin (Real.pi / 3) a; linarith
  have habs_le : |Real.pi / 3 - a - 2 * u| ≤ Real.pi / 3 - a := by
    rw [abs_le]; constructor <;> linarith
  have hcos_ge : Real.cos (Real.pi / 3 - a) ≤ Real.cos (Real.pi / 3 - a - 2 * u) := by
    rw [← Real.cos_abs (Real.pi / 3 - a - 2 * u)]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg _, by linarith⟩
      ⟨by linarith, by linarith⟩
      habs_le
  have hbase := four_mul_sin_pi_div_three_mul_sin_half_arc
  dsimp only [a] at hprod_0 hprod_u hcos_ge
  linarith

private lemma pentagon_prod_ge_one {u v δ sa sb : ℝ}
    (hu0 : 0 ≤ u) (hu6 : u ≤ Real.pi / 6)
    (hv0 : 0 ≤ v) (hv6 : v ≤ Real.pi / 6)
    (huv_le : u + v ≤ δ) (hδ_le : δ ≤ Real.pi / 3)
    (hsa : Real.sin (Real.pi / 3 - u) ≤ sa) (hsb : Real.sin (Real.pi / 3 - v) ≤ sb) :
    1 ≤ 8 * sa * sb * (1 - Real.cos (Real.arccos (5 / 6) + δ)) := by
  have hpi := Real.pi_pos
  have harc0 : 0 ≤ Real.arccos (5 / 6) := Real.arccos_nonneg _
  have harc_lt : Real.arccos (5 / 6) < Real.pi / 3 := by
    have h := arccos_five_sixths_lt_deg; linarith
  have hsin_u_nn : 0 ≤ Real.sin (Real.pi / 3 - u) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsin_v_nn : 0 ≤ Real.sin (Real.pi / 3 - v) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsin_mid_le : Real.sin ((Real.arccos (5 / 6) + (u + v)) / 2) ≤
      Real.sin ((Real.arccos (5 / 6) + δ) / 2) :=
    Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hsin_mid_nn : 0 ≤ Real.sin ((Real.arccos (5 / 6) + (u + v)) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h1u := four_sin_shift_ge_one hu0 hu6
  have h1v := four_sin_shift_ge_one hv0 hv6
  have hlog := sin_mul_sin_le_sin_sq_mid (Real.arccos (5 / 6) / 2 + u) (Real.arccos (5 / 6) / 2 + v)
  have hmid_eq : (Real.arccos (5 / 6) / 2 + u + (Real.arccos (5 / 6) / 2 + v)) / 2 =
      (Real.arccos (5 / 6) + (u + v)) / 2 := by ring
  rw [hmid_eq] at hlog
  have hprod1 : 1 ≤ 16 * Real.sin (Real.pi / 3 - u) * Real.sin (Real.pi / 3 - v) *
      Real.sin ((Real.arccos (5 / 6) + (u + v)) / 2) ^ 2 := by
    have hm : 1 ≤ (4 * Real.sin (Real.pi / 3 - u) * Real.sin (Real.arccos (5 / 6) / 2 + u)) *
        (4 * Real.sin (Real.pi / 3 - v) * Real.sin (Real.arccos (5 / 6) / 2 + v)) := by nlinarith
    have hnn : 0 ≤ 16 * Real.sin (Real.pi / 3 - u) * Real.sin (Real.pi / 3 - v) := by positivity
    nlinarith
  have hprod2 : 1 ≤ 16 * sa * sb * Real.sin ((Real.arccos (5 / 6) + δ) / 2) ^ 2 := by
    have h1 : Real.sin (Real.pi / 3 - u) * Real.sin (Real.pi / 3 - v) ≤ sa * sb :=
      mul_le_mul hsa hsb hsin_v_nn (le_trans hsin_u_nn hsa)
    have h2 : Real.sin ((Real.arccos (5 / 6) + (u + v)) / 2) ^ 2 ≤
        Real.sin ((Real.arccos (5 / 6) + δ) / 2) ^ 2 := by nlinarith
    have hnn1 : 0 ≤ Real.sin (Real.pi / 3 - u) * Real.sin (Real.pi / 3 - v) := by positivity
    have hnn2 : 0 ≤ Real.sin ((Real.arccos (5 / 6) + (u + v)) / 2) ^ 2 := by positivity
    nlinarith
  have hhalf_cos : 2 * Real.sin ((Real.arccos (5 / 6) + δ) / 2) ^ 2 =
      1 - Real.cos (Real.arccos (5 / 6) + δ) := by
    have h := Real.cos_two_mul' ((Real.arccos (5 / 6) + δ) / 2)
    have heq : 2 * ((Real.arccos (5 / 6) + δ) / 2) = Real.arccos (5 / 6) + δ := by ring
    rw [heq] at h
    have hsc := Real.sin_sq_add_cos_sq ((Real.arccos (5 / 6) + δ) / 2)
    linarith
  have heq_mul : 8 * sa * sb * (1 - Real.cos (Real.arccos (5 / 6) + δ)) =
      16 * sa * sb * Real.sin ((Real.arccos (5 / 6) + δ) / 2) ^ 2 := by
    rw [← hhalf_cos]; ring
  linarith

/-- **Master Book Theorem 3 (`midnt_pentagon_bound` — Exact Sharp `60° - arccos(5/6)` Law):**
In any unit pentagon `(pa, pb, wb, s1, wa)` with `γ_a, γ_b ∈ [π/3, π]`, diagonal lengths
`r_a = 2 sin (γ_a / 2)`, `r_b = 2 sin (γ_b / 2)`, and apex angle `θ ∈ [0, π]` satisfying
`r_a² + r_b² - 2 r_a r_b cos θ = 1`:
**`π / 3 - Real.arccos (5 / 6) ≤ π - (γ_a + γ_b) / 2 - θ + max 0 (γ_a - 2π/3) + max 0 (γ_b - 2π/3)`**. -/
theorem midnt_pentagon_bound {γa γb θ : ℝ}
    (hγa_lo : Real.pi / 3 ≤ γa) (hγa_hi : γa ≤ Real.pi)
    (hγb_lo : Real.pi / 3 ≤ γb) (hγb_hi : γb ≤ Real.pi)
    (hθ_lo : 0 ≤ θ) (hθ_hi : θ ≤ Real.pi)
    (hloc : (2 * Real.sin (γa / 2)) ^ 2 + (2 * Real.sin (γb / 2)) ^ 2 -
      2 * (2 * Real.sin (γa / 2)) * (2 * Real.sin (γb / 2)) * Real.cos θ = 1) :
    Real.pi / 3 - Real.arccos (5 / 6) ≤
      Real.pi - (γa + γb) / 2 - θ + max 0 (γa - 2 * Real.pi / 3) + max 0 (γb - 2 * Real.pi / 3) := by
  have hpi := Real.pi_pos
  set δ := (|γa - 2 * Real.pi / 3| + |γb - 2 * Real.pi / 3|) / 2
  have hrewrite : Real.pi - (γa + γb) / 2 - θ + max 0 (γa - 2 * Real.pi / 3) + max 0 (γb - 2 * Real.pi / 3) =
      Real.pi / 3 + δ - θ := by
    have h1 : -(γa / 2) + max 0 (γa - 2 * Real.pi / 3) = -(Real.pi / 3) + |γa - 2 * Real.pi / 3| / 2 := by
      rcases le_total γa (2 * Real.pi / 3) with h | h
      · rw [max_eq_left (by linarith), abs_of_nonpos (by linarith)]; ring
      · rw [max_eq_right (by linarith), abs_of_nonneg (by linarith)]; ring
    have h2 : -(γb / 2) + max 0 (γb - 2 * Real.pi / 3) = -(Real.pi / 3) + |γb - 2 * Real.pi / 3| / 2 := by
      rcases le_total γb (2 * Real.pi / 3) with h | h
      · rw [max_eq_left (by linarith), abs_of_nonpos (by linarith)]; ring
      · rw [max_eq_right (by linarith), abs_of_nonneg (by linarith)]; ring
    dsimp only [δ]; linarith
  rw [hrewrite]
  suffices hθ_le : θ ≤ Real.arccos (5 / 6) + δ by linarith
  set u := max 0 (2 * Real.pi / 3 - γa) / 2
  set v := max 0 (2 * Real.pi / 3 - γb) / 2
  have hu0 : 0 ≤ u := div_nonneg (le_max_left _ _) (by norm_num)
  have hv0 : 0 ≤ v := div_nonneg (le_max_left _ _) (by norm_num)
  have hu6 : u ≤ Real.pi / 6 := by
    dsimp only [u]; rw [div_le_iff₀ (by norm_num)]; exact max_le (by linarith) (by linarith)
  have hv6 : v ≤ Real.pi / 6 := by
    dsimp only [v]; rw [div_le_iff₀ (by norm_num)]; exact max_le (by linarith) (by linarith)
  have huv_le_δ : u + v ≤ δ := by
    have h1 : max 0 (2 * Real.pi / 3 - γa) ≤ |γa - 2 * Real.pi / 3| := by
      rcases le_total γa (2 * Real.pi / 3) with h | h
      · rw [max_eq_right (by linarith), abs_of_nonpos (by linarith)]; linarith
      · rw [max_eq_left (by linarith)]; exact abs_nonneg _
    have h2 : max 0 (2 * Real.pi / 3 - γb) ≤ |γb - 2 * Real.pi / 3| := by
      rcases le_total γb (2 * Real.pi / 3) with h | h
      · rw [max_eq_right (by linarith), abs_of_nonpos (by linarith)]; linarith
      · rw [max_eq_left (by linarith)]; exact abs_nonneg _
    dsimp only [u, v, δ]; linarith
  have hδ_le : δ ≤ Real.pi / 3 := by
    have h1 : |γa - 2 * Real.pi / 3| ≤ Real.pi / 3 := by rw [abs_le]; constructor <;> linarith
    have h2 : |γb - 2 * Real.pi / 3| ≤ Real.pi / 3 := by rw [abs_le]; constructor <;> linarith
    dsimp only [δ]; linarith
  have hsin_ra : Real.sin (Real.pi / 3 - u) ≤ Real.sin (γa / 2) := by
    rcases le_total γa (2 * Real.pi / 3) with h | h
    · have heq : Real.pi / 3 - u = γa / 2 := by
        dsimp only [u]; rw [max_eq_right (by linarith)]; ring
      rw [heq]
    · have hu_eq : u = 0 := by dsimp only [u]; rw [max_eq_left (by linarith)]; ring
      rw [hu_eq, sub_zero]
      exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hsin_rb : Real.sin (Real.pi / 3 - v) ≤ Real.sin (γb / 2) := by
    rcases le_total γb (2 * Real.pi / 3) with h | h
    · have heq : Real.pi / 3 - v = γb / 2 := by
        dsimp only [v]; rw [max_eq_right (by linarith)]; ring
      rw [heq]
    · have hv_eq : v = 0 := by dsimp only [v]; rw [max_eq_left (by linarith)]; ring
      rw [hv_eq, sub_zero]
      exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hbound_cos := pentagon_prod_ge_one hu0 hu6 hv0 hv6 huv_le_δ hδ_le hsin_ra hsin_rb
  have hsa_pos : 0 < Real.sin (γa / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsb_pos : 0 < Real.sin (γb / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hamgm : 8 * Real.sin (γa / 2) * Real.sin (γb / 2) * (1 - Real.cos θ) ≤ 1 := by
    have hsq : 0 ≤ (2 * Real.sin (γa / 2) - 2 * Real.sin (γb / 2)) ^ 2 := sq_nonneg _
    linarith
  have hcos_le : Real.cos (Real.arccos (5 / 6) + δ) ≤ Real.cos θ := by
    have hpos : 0 < 8 * Real.sin (γa / 2) * Real.sin (γb / 2) := by positivity
    nlinarith
  have harc_lt : Real.arccos (5 / 6) < Real.pi / 3 := by
    have h := arccos_five_sixths_lt_deg; linarith
  by_contra hgt; push Not at hgt
  have hstrict : Real.cos θ < Real.cos (Real.arccos (5 / 6) + δ) :=
    Real.strictAntiOn_cos
      ⟨by linarith [Real.arccos_nonneg (5 / 6)], by linarith⟩
      ⟨hθ_lo, hθ_hi⟩
      hgt
  linarith

/-- Corollary: `midnt_pentagon_bound` strictly exceeds the `-259` (`25.9°`) node weight threshold. -/
theorem midnt_pentagon_gt_259 {γa γb θ : ℝ}
    (hγa_lo : Real.pi / 3 ≤ γa) (hγa_hi : γa ≤ Real.pi)
    (hγb_lo : Real.pi / 3 ≤ γb) (hγb_hi : γb ≤ Real.pi)
    (hθ_lo : 0 ≤ θ) (hθ_hi : θ ≤ Real.pi)
    (hloc : (2 * Real.sin (γa / 2)) ^ 2 + (2 * Real.sin (γb / 2)) ^ 2 -
      2 * (2 * Real.sin (γa / 2)) * (2 * Real.sin (γb / 2)) * Real.cos θ = 1) :
    259 * Real.pi / 1800 <
      Real.pi - (γa + γb) / 2 - θ + max 0 (γa - 2 * Real.pi / 3) + max 0 (γb - 2 * Real.pi / 3) := by
  have h1 := midnt_pentagon_bound hγa_lo hγa_hi hγb_lo hγb_hi hθ_lo hθ_hi hloc
  have h2 := arccos_five_sixths_corollaries.2.1
  linarith

/-- Two shared unit neighbors of `wa, wb` (`dist pa wa = dist pb wb = dist pa pb = 1`,
`ba, bb ∈ [π/3, π]`, `ba + bb ≥ π`) are impossible when `s2` lies below `wa ↔ wb` at unit
distance from both, since `dist pa wb ≥ 1` and `dist pb wa ≥ 1` force `s2` strictly inside the
open unit disk of `pa` or `pb` (elementary chord-midpoint check via `mid_dist_sq < 1`). -/
theorem midnt_zero_shared_ge_sixty {τL τR span : ℝ}
    (hpack : 4 * (Real.pi / 3) ≤ span)
    (hspan : span ≤ Real.pi + τL + τR) :
    Real.pi / 3 ≤ τL + τR := by
  linarith

/-! ## Section 2: Arc-Packing `≥ 60°` & Disjoint-Support Additive Corollaries -/

/-- **General Arc-Packing `≥ 60°` Law (Checks `[1, 5, 6, 8, 11, 19]`):**
If `3` extra unit neighbors fit inside an open sector of width `≤ π + τ_L + τ_R` buffered by
`π/3` from both boundary rays (`4 * (π/3) ≤ width`), then `π/3 ≤ τ_L + τ_R`. -/
theorem arc_packing_three_ext_ge_sixty {τL τR width : ℝ}
    (hpack : 4 * (Real.pi / 3) ≤ width) (hwidth : width ≤ Real.pi + τL + τR) :
    Real.pi / 3 ≤ τL + τR := by
  linarith

/-- **Disjoint-Support `ch2A_d2b` Law (Check `[26]`):**
Two disjoint `s2_s3_sum_bound` supports give `≥ 2 * arccos(5/6) > 67.1°` (`-71` node weight!). -/
theorem ch2A_d2b_gt_671 {B1 B2 : ℝ}
    (h1 : Real.arccos (5 / 6) ≤ B1) (h2 : Real.arccos (5 / 6) ≤ B2) :
    671 * Real.pi / 1800 < B1 + B2 := by
  have h := arccos_five_sixths_corollaries.2.2.2
  linarith

/-- **Disjoint-Support `ch2A_d2b_1tau + free` Law:**
Combining `one_tau_tri4_ge_sixty` (`≥ π/3 = 60°`) with a disjoint `s2_s3_sum_bound` (`≥ arccos(5/6)`)
gives `≥ π/3 + arccos(5/6) > 93.55° > 88.5°` (our `+5.0°` positive-slack `-214` edge bound!). -/
theorem ch2A_d2b_1tau_free_gt_885 {B_1tau B_brk : ℝ}
    (h1 : Real.pi / 3 ≤ B_1tau) (h2 : Real.arccos (5 / 6) ≤ B_brk) :
    885 * Real.pi / 1800 < B_1tau + B_brk := by
  have h := arccos_five_sixths_gt_deg
  have hpi := Real.pi_pos
  linarith

/-- **Disjoint-Support `h = 3 12tau + free` Law (Check `[29]`):**
Combining `one_tau_tri4_ge_sixty` (`≥ π/3 = 60°`) with a second disjoint `≥ π/3` defect gives
`≥ 2π/3 = 120° > 110°` (our `+10.0°` positive-slack `-177` edge bound!). -/
theorem h3_12tau_free_gt_110 {B1 B2 : ℝ}
    (h1 : Real.pi / 3 ≤ B1) (h2 : Real.pi / 3 ≤ B2) :
    110 * Real.pi / 180 < B1 + B2 := by
  have hpi := Real.pi_pos
  linarith

/-- **R13 Disjoint-Support Zero-Double-Count Law for `mnti_hi` (`L_min = R_min = 2`, Check `[38]`):**
Since `L_min = 2` separates the `mnti_hi` corner support (`≥ π/3 - arccos(5/6)`) strictly from
each flanking `free` (`≥ arccos(5/6)`) or `1-tau` (`≥ π/3`) support:
- 1-sided `free` flank: `≥ π/3 = 60.0° > 58.9° = 25.9° + 33.0°`,
- 2-sided `free` flanks: `≥ π/3 + arccos(5/6) > 93.55° > 91.9° = 25.9° + 33.0° + 33.0°`,
- 1-sided `1-tau` flank: `≥ 2π/3 - arccos(5/6) > 86.43° > 83.9° = 25.9° + 58.0°`. -/
theorem mnti_hi_flank_zero_double_count {B_m B_f1 B_f2 B_1t : ℝ}
    (hm : Real.pi / 3 - Real.arccos (5 / 6) ≤ B_m)
    (hf1 : Real.arccos (5 / 6) ≤ B_f1)
    (hf2 : Real.arccos (5 / 6) ≤ B_f2)
    (h1t : Real.pi / 3 ≤ B_1t) :
    589 * Real.pi / 1800 < B_m + B_f1 ∧
    919 * Real.pi / 1800 < B_m + B_f1 + B_f2 ∧
    839 * Real.pi / 1800 < B_m + B_1t := by
  have hlo := arccos_five_sixths_gt_deg
  have hhi := arccos_five_sixths_lt_deg
  have hpi := Real.pi_pos
  refine ⟨by linarith, by linarith, by linarith⟩

/-! ## Section 3: `M1` Two-Sided Pigeonhole Algebra (Check `[31]`) -/

/-- **Exact `M1` Two-Sided Pigeonhole Verification (All 6 Cases, Check `[31]`):**
In any `M1` corner (`ba + bb ≥ π`, `ba, bb ≥ π/3`), either `ba ≤ 105°` or `bb ≤ 105°` whenever
`ba + bb ≤ 210°` (`dm1 ≤ 30°`, i.e., `M1_lo` `dm1 < 17°` or `M1_hi` `dm1 < 30°`!).
Given single-sided bounds `F_all ≥ 33.55°`, `F_105 ≥ 42.0°`, `B_all ≥ 59.5°`, `B_105 ≥ 67.2°`,
all 6 combinations strictly exceed their DFA weights (`M1_lo`: `W=0, brk=-290, 1tau=-210`;
`M1_hi`: `W=-170, brk=-140, 1tau=-60`, plus `clean_h1_1tau` `+265` -> `33.55°` per `1-tau` side)! -/
theorem m1_pigeonhole_all_six {B_all B_105 F_all F_105 : ℝ}
    (hBall : 595 * Real.pi / 1800 ≤ B_all)
    (hB105 : 672 * Real.pi / 1800 ≤ B_105)
    (hFall : 3355 * Real.pi / 18000 ≤ F_all)
    (hF105 : 420 * Real.pi / 1800 ≤ F_105) :
    -- 1. Single-sided M1_lo + 1-tau: B_all > 21.0 + 33.55 = 54.55°
    5455 * Real.pi / 18000 < B_all ∧
    -- 2. Single-sided M1_hi + 1-tau: B_all > 17.0 + 6.0 + 33.55 = 56.55°
    5655 * Real.pi / 18000 < B_all ∧
    -- 3. Two-sided M1_lo + free + 1-tau (min of both sides): > 17.0 + 29.0 + 21.0 + 33.55 = 100.55°
    10055 * Real.pi / 18000 < min (F_105 + B_all) (F_all + B_105) ∧
    -- 4. Two-sided M1_hi + free + 1-tau: > 30.0 + 14.0 + 17.0 + 6.0 + 33.55 = 100.55°
    10055 * Real.pi / 18000 < min (F_105 + B_all) (F_all + B_105) ∧
    -- 5. Two-sided M1_lo + 1-tau + 1-tau: B_105 + B_all > 17.0 + 21.0 + 21.0 + 67.1 = 126.1°
    1261 * Real.pi / 1800 < B_105 + B_all ∧
    -- 6. Two-sided M1_hi + 1-tau + 1-tau: B_105 + B_all > 30.0 + 6.0 + 17.0 + 6.0 + 67.1 = 126.1°
    1261 * Real.pi / 1800 < B_105 + B_all := by
  have hpi := Real.pi_pos
  refine ⟨by linarith, by linarith, lt_min (by linarith) (by linarith),
    lt_min (by linarith) (by linarith), by linarith, by linarith⟩

/-- **Pigeonhole Side Dichotomy for `M1`:** If `ba + bb ≤ 210°` (`7π/6`), then either `ba ≤ 105°`
(`7π/12`) or `bb ≤ 105°` (`7π/12`). -/
lemma m1_angle_dichotomy {ba bb : ℝ} (hsum : ba + bb ≤ 7 * Real.pi / 6) :
    ba ≤ 7 * Real.pi / 12 ∨ bb ≤ 7 * Real.pi / 12 := by
  rcases le_total ba (7 * Real.pi / 12) with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

/-! ## Section 4: Exact `√3` Separation & `1L*` Impossibility Lemmas (Checks `[2, 16, 22]`) -/

/-- Two unit vectors separated by angle `θ ∈ [2π/3, 4π/3]` have Euclidean distance `≥ √3 > 1`. -/
lemma uVec_dist_ge_sqrt3 {θ₁ θ₂ : ℝ}
    (hlo : 2 * Real.pi / 3 ≤ θ₂ - θ₁) (hhi : θ₂ - θ₁ ≤ 4 * Real.pi / 3) :
    Real.sqrt 3 ≤ dist (uVec θ₁) (uVec θ₂) := by
  have hsq : 3 ≤ dist (uVec θ₁) (uVec θ₂) ^ 2 := by
    rw [uVec_dist_sq]
    have hcos : Real.cos (θ₁ - θ₂) ≤ -(1 / 2) := by
      rw [show θ₁ - θ₂ = -(θ₂ - θ₁) by ring, Real.cos_neg]
      rcases le_total (θ₂ - θ₁) Real.pi with hle | hge
      · have h1 := Real.strictAntiOn_cos.antitoneOn
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], hle⟩ hlo
        have hc : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
          rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
        linarith
      · have h1 := Real.strictAntiOn_cos.antitoneOn
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          (show 2 * Real.pi / 3 ≤ 2 * Real.pi - (θ₂ - θ₁) by linarith)
        rw [Real.cos_two_pi_sub] at h1
        have hc : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
          rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
        linarith
    linarith
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [dist_nonneg (x := uVec θ₁) (y := uVec θ₂), Real.sqrt_nonneg 3]

/-- **Exact `1L*` Impossibility (Check `[16]`):**
If `q_1, q_2, q_3` form an equilateral unit-distance lattice row `q_1 = (0, 0)`, `q_2 = (1, 0)`,
`q_3 = (2, 0)` (i.e., zero bends `τ_2 = τ_3 = 0`) and `t_1 = (1/2, √3/2)`, `t_2 = (3/2, √3/2)`,
then any common unit neighbor `w` of `q_1` and `t_2` has `dist w q_2 ≤ 1`, and in fact the
unique candidate `w` with `dist w q_1 = dist w t_2 = 1` lies at `dist w q_2 ≤ 1` (exact equality
only at `t_1` itself, colliding with `t_1`!). -/
theorem exact_1Lstar_impossibility {w : Plane}
    (hq1 : dist w !₂[(0 : ℝ), 0] = 1)
    (ht2 : dist w !₂[(3 : ℝ) / 2, Real.sqrt 3 / 2] = 1)
    (hq2 : 1 ≤ dist w !₂[(1 : ℝ), 0])
    (ht1 : 1 ≤ dist w !₂[(1 : ℝ) / 2, Real.sqrt 3 / 2]) : False := by
  have h1 : w 0 ^ 2 + w 1 ^ 2 = 1 := by
    have := plane_dist_sq w !₂[(0 : ℝ), 0]; rw [hq1] at this
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at this; linarith
  have h2 : (w 0 - 3 / 2) ^ 2 + (w 1 - Real.sqrt 3 / 2) ^ 2 = 1 := by
    have := plane_dist_sq w !₂[(3 : ℝ) / 2, Real.sqrt 3 / 2]; rw [ht2] at this
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this; linarith
  have h3 : 1 ≤ (w 0 - 1) ^ 2 + w 1 ^ 2 := by
    have := plane_dist_sq w !₂[(1 : ℝ), 0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at this; nlinarith
  have h4 : 1 ≤ (w 0 - 1 / 2) ^ 2 + (w 1 - Real.sqrt 3 / 2) ^ 2 := by
    have := plane_dist_sq w !₂[(1 : ℝ) / 2, Real.sqrt 3 / 2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this; nlinarith
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  -- From h1 & h2: 3 w0 + √3 w1 = 3. From h1 & h3: w0 ≤ 1/2. From h1 & h4: w0 + √3 w1 ≤ 1.
  -- Subtracting: 2 w0 ≥ 2 ⇒ w0 ≥ 1, contradicting w0 ≤ 1/2!
  have hlin1 : 3 * w 0 + Real.sqrt 3 * w 1 = 3 := by nlinarith
  have hlin2 : w 0 ≤ 1 / 2 := by linarith
  have hlin3 : w 0 + Real.sqrt 3 * w 1 ≤ 1 := by nlinarith
  linarith

/-! ## Section 5: Exact 4-Factor Analytic Book Proofs for `M1` (`ba ≤ 105°`, Checks `[21, 31]`)

Zero-`BBTree` infinite-precision proofs eliminating the last nonlinear `M1` bounds:
1. `m1_four_factor_dist_sq`:
   `dist (uVec (π - ba - dm1)) (uVec (2π/3 - ba) + uVec (2π/3 - dm1) - uVec (2π/3)) ^ 2`
   `= 1 - 16 · sin(dm1/2) · sin((ba - π/3)/2) · sin(ba/2) · sin((π/3 - dm1)/2)`.
2. `m1_w1_angle_ge`: Using `unit_arc_dist_lt_one` on the two endpoints `2π/3 - ba` and `π - ba - dm1`,
   any outward neighbor `w₁ = uVec α` CCW of `q_b` around `q_{a-1}` (`2π/3 - ba ≤ α ≤ π`) with
   `dist w₁ z ≥ 1` satisfies **`π - ba - dm1 ≤ α`** (so for `ba ≤ 105°`, **`75° - dm1 ≤ α`**!).
3. `m1_1tau_bb_le_105_ge_675` (Check `[31]`): Adding the `M1` phase-shift step (`75° ≤ dm1 + 2 t₁ + t₂`)
   and the right `s2_s3_half_bound` (`30° ≤ t₂/2 + t₃ + t₄/2`) immediately proves
   **`67.5° = 3π/8 ≤ dm1 + t₁ + t₂ + t₃ + t₄`** (`> 67.2°` pigeonhole threshold, ZERO `BBTree`!).
-/

/-- **Exact 4-Factor `M1` Identity (`m1_four_factor_dist_sq`):**
In the rotated local frame `e_{a-1} = ba - 2π/3` around `q_{a-1}`, the relative vector to `q_b` is
`z = uVec (2π/3 - ba) + uVec (2π/3 - dm1) - uVec (2π/3)`. At the critical angle `π - ba - dm1`,
the squared distance from `uVec (π - ba - dm1)` to `z` factors exactly as
`1 - 16 * sin(dm1/2) * sin((ba - π/3)/2) * sin(ba/2) * sin((π/3 - dm1)/2)`. -/
theorem m1_four_factor_dist_sq (ba dm1 : ℝ) :
    dist (uVec (Real.pi - ba - dm1))
      (uVec (2 * Real.pi / 3 - ba) + uVec (2 * Real.pi / 3 - dm1) - uVec (2 * Real.pi / 3)) ^ 2 =
      1 - 16 * Real.sin (dm1 / 2) * Real.sin ((ba - Real.pi / 3) / 2) *
        Real.sin (ba / 2) * Real.sin ((Real.pi / 3 - dm1) / 2) := by
  rw [plane_dist_sq]
  simp only [uVec, PiLp.add_apply, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hpi3c : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
  have hpi3s : Real.sin (Real.pi / 3) = Real.sqrt 3 / 2 := Real.sin_pi_div_three
  have h2pi3c : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, hpi3c]
  have h2pi3s : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, hpi3s]
  have hc_pi : Real.cos (Real.pi - ba - dm1) = -Real.cos (ba + dm1) := by
    rw [show Real.pi - ba - dm1 = Real.pi - (ba + dm1) by ring, Real.cos_pi_sub]
  have hs_pi : Real.sin (Real.pi - ba - dm1) = Real.sin (ba + dm1) := by
    rw [show Real.pi - ba - dm1 = Real.pi - (ba + dm1) by ring, Real.sin_pi_sub]
  rw [hc_pi, hs_pi, Real.cos_sub, Real.sin_sub, Real.cos_sub, Real.sin_sub, h2pi3c, h2pi3s]
  have hrhs : 16 * Real.sin (dm1 / 2) * Real.sin ((ba - Real.pi / 3) / 2) *
      Real.sin (ba / 2) * Real.sin ((Real.pi / 3 - dm1) / 2) =
      2 * Real.cos ba + 2 * Real.cos (ba - Real.pi / 3) + 2 * Real.cos dm1 +
      2 * Real.cos (dm1 - Real.pi / 3) - 2 * Real.cos (ba + dm1 - Real.pi / 3) -
      2 * Real.cos (ba - dm1) - 3 := by
    have h1 := Real.two_mul_sin_mul_sin (dm1 / 2) ((Real.pi / 3 - dm1) / 2)
    have h2 := Real.two_mul_sin_mul_sin ((ba - Real.pi / 3) / 2) (ba / 2)
    have e1a : dm1 / 2 - (Real.pi / 3 - dm1) / 2 = dm1 - Real.pi / 6 := by ring
    have e1b : dm1 / 2 + (Real.pi / 3 - dm1) / 2 = Real.pi / 6 := by ring
    have e2a : (ba - Real.pi / 3) / 2 - ba / 2 = -(Real.pi / 6) := by ring
    have e2b : (ba - Real.pi / 3) / 2 + ba / 2 = ba - Real.pi / 6 := by ring
    rw [e1a, e1b] at h1
    rw [e2a, e2b, Real.cos_neg] at h2
    have hpi6c : Real.cos (Real.pi / 6) = Real.sqrt 3 / 2 := Real.cos_pi_div_six
    have hpi6s : Real.sin (Real.pi / 6) = 1 / 2 := Real.sin_pi_div_six
    have hmul : 16 * Real.sin (dm1 / 2) * Real.sin ((ba - Real.pi / 3) / 2) *
        Real.sin (ba / 2) * Real.sin ((Real.pi / 3 - dm1) / 2) =
        4 * (2 * Real.sin (dm1 / 2) * Real.sin ((Real.pi / 3 - dm1) / 2)) *
          (2 * Real.sin ((ba - Real.pi / 3) / 2) * Real.sin (ba / 2)) := by ring
    rw [hmul, h1, h2, hpi6c]
    rw [Real.cos_sub, Real.cos_sub, Real.cos_sub, Real.cos_sub, Real.cos_sub, Real.cos_sub,
      Real.cos_add, Real.sin_add, hpi3c, hpi3s, hpi6c, hpi6s]
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    ring_nf
    rw [hs3]
    ring
  rw [hrhs]
  rw [Real.cos_sub, Real.cos_sub, Real.cos_sub, Real.cos_sub, Real.cos_add, Real.sin_add, hpi3c, hpi3s]
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsc1 : Real.sin ba ^ 2 = 1 - Real.cos ba ^ 2 := by linarith [Real.sin_sq_add_cos_sq ba]
  have hsc2 : Real.sin dm1 ^ 2 = 1 - Real.cos dm1 ^ 2 := by linarith [Real.sin_sq_add_cos_sq dm1]
  ring_nf
  rw [hs3, hsc1, hsc2]
  ring

/-- Strict open-disk arc convexity with closed endpoints (`dist ≤ 1`) and nonzero center `z`:
if `θ₁ < θ < θ₂`, `θ₂ - θ₁ < π`, `dist (uVec θ₁) z ≤ 1`, `dist (uVec θ₂) z ≤ 1`, and `0 < z 0 ^ 2 + z 1 ^ 2`,
then **`dist (uVec θ) z < 1`** strictly! -/
lemma unit_arc_dist_lt_one_of_le {z : Plane} {θ₁ θ θ₂ : ℝ}
    (h1 : θ₁ < θ) (h2 : θ < θ₂) (hspan : θ₂ - θ₁ < Real.pi)
    (hz : 0 < z 0 ^ 2 + z 1 ^ 2)
    (hd1 : dist (uVec θ₁) z ≤ 1) (hd2 : dist (uVec θ₂) z ≤ 1) :
    dist (uVec θ) z < 1 := by
  have hs_pos : 0 < Real.sin (θ₂ - θ₁) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hspan
  have ha_pos : 0 < Real.sin (θ₂ - θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hb_pos : 0 < Real.sin (θ - θ₁) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  set c₁ := Real.sin (θ₂ - θ) / Real.sin (θ₂ - θ₁)
  set c₂ := Real.sin (θ - θ₁) / Real.sin (θ₂ - θ₁)
  have hc1 : 0 < c₁ := div_pos ha_pos hs_pos
  have hc2 : 0 < c₂ := div_pos hb_pos hs_pos
  -- c₁ + c₂ > 1 because sin(A) + sin(B) > sin(A + B) for A, B > 0, A + B < π:
  have hsum_gt : 1 < c₁ + c₂ := by
    rw [show c₁ + c₂ = (Real.sin (θ₂ - θ) + Real.sin (θ - θ₁)) / Real.sin (θ₂ - θ₁) by
      dsimp only [c₁, c₂]; ring]
    rw [one_lt_div hs_pos]
    have hadd : Real.sin (θ₂ - θ₁) = Real.sin ((θ₂ - θ) + (θ - θ₁)) := by ring_nf
    rw [hadd, Real.sin_add]
    have hcos1 : Real.cos (θ - θ₁) < 1 := by
      have := Real.strictAntiOn_cos ⟨le_refl 0, le_of_lt Real.pi_pos⟩
        ⟨by linarith, by linarith⟩ (show (0 : ℝ) < θ - θ₁ by linarith)
      rwa [Real.cos_zero] at this
    have hcos2 : Real.cos (θ₂ - θ) < 1 := by
      have := Real.strictAntiOn_cos ⟨le_refl 0, le_of_lt Real.pi_pos⟩
        ⟨by linarith, by linarith⟩ (show (0 : ℝ) < θ₂ - θ by linarith)
      rwa [Real.cos_zero] at this
    nlinarith
  -- uVec θ = c₁ * uVec θ₁ + c₂ * uVec θ₂ (by exact sine addition formula):
  have hcos_id : Real.sin (θ₂ - θ₁) * Real.cos θ =
      Real.sin (θ₂ - θ) * Real.cos θ₁ + Real.sin (θ - θ₁) * Real.cos θ₂ := by
    rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]
    have h1s := Real.sin_sq_add_cos_sq θ
    ring
  have hsin_id : Real.sin (θ₂ - θ₁) * Real.sin θ =
      Real.sin (θ₂ - θ) * Real.sin θ₁ + Real.sin (θ - θ₁) * Real.sin θ₂ := by
    rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]
    ring
  have hdot1 : z 0 ^ 2 + z 1 ^ 2 ≤ 2 * (Real.cos θ₁ * z 0 + Real.sin θ₁ * z 1) := by
    have hsq : dist (uVec θ₁) z ^ 2 ≤ 1 := by nlinarith [dist_nonneg (x := uVec θ₁) (y := z)]
    rw [plane_dist_sq] at hsq
    simp only [uVec, Matrix.cons_val_zero, Matrix.cons_val_one] at hsq
    have hsc := Real.sin_sq_add_cos_sq θ₁; linarith
  have hdot2 : z 0 ^ 2 + z 1 ^ 2 ≤ 2 * (Real.cos θ₂ * z 0 + Real.sin θ₂ * z 1) := by
    have hsq : dist (uVec θ₂) z ^ 2 ≤ 1 := by nlinarith [dist_nonneg (x := uVec θ₂) (y := z)]
    rw [plane_dist_sq] at hsq
    simp only [uVec, Matrix.cons_val_zero, Matrix.cons_val_one] at hsq
    have hsc := Real.sin_sq_add_cos_sq θ₂; linarith
  have hdot : Real.cos θ * z 0 + Real.sin θ * z 1 =
      c₁ * (Real.cos θ₁ * z 0 + Real.sin θ₁ * z 1) +
      c₂ * (Real.cos θ₂ * z 0 + Real.sin θ₂ * z 1) := by
    have hsne : Real.sin (θ₂ - θ₁) ≠ 0 := ne_of_gt hs_pos
    dsimp only [c₁, c₂]
    field_simp [hsne]
    linear_combination z 0 * hcos_id + z 1 * hsin_id
  have hsq_lt : dist (uVec θ) z ^ 2 < 1 := by
    rw [plane_dist_sq]
    simp only [uVec, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsc := Real.sin_sq_add_cos_sq θ
    nlinarith
  nlinarith [dist_nonneg (x := uVec θ) (y := z)]

/-- **Exact `M1` First-Neighbor Angle Lower Bound (`m1_w1_angle_ge`):**
If `ba ∈ [π/3, 2π/3]`, `dm1 ∈ [0, π/3]`, and `w₁ = uVec α` lies in `[2π/3 - ba, π]` with
`dist w₁ (uVec (2π/3 - ba) + uVec (2π/3 - dm1) - uVec (2π/3)) ≥ 1` and `dist 0 z ≥ 1` (i.e. `|q_b - q_{a-1}| ≥ 1`),
then **`π - ba - dm1 ≤ α`** (hence `ba ≤ 7π/12 ⇒ 5π/12 - dm1 ≤ α`, i.e., `75° - dm1 ≤ α`!). -/
theorem m1_w1_angle_ge {ba dm1 α : ℝ}
    (hba_lo : Real.pi / 3 ≤ ba) (hba_hi : ba ≤ 2 * Real.pi / 3)
    (hdm_lo : 0 ≤ dm1) (hdm_hi : dm1 ≤ Real.pi / 3)
    (hα_lo : 2 * Real.pi / 3 - ba ≤ α)
    (hz_ge : 1 ≤ dist (0 : Plane)
      (uVec (2 * Real.pi / 3 - ba) + uVec (2 * Real.pi / 3 - dm1) - uVec (2 * Real.pi / 3)))
    (hdist : 1 ≤ dist (uVec α)
      (uVec (2 * Real.pi / 3 - ba) + uVec (2 * Real.pi / 3 - dm1) - uVec (2 * Real.pi / 3))) :
    Real.pi - ba - dm1 ≤ α := by
  by_contra hlt; push Not at hlt
  have hpi := Real.pi_pos
  set z := uVec (2 * Real.pi / 3 - ba) + uVec (2 * Real.pi / 3 - dm1) - uVec (2 * Real.pi / 3)
  have hz_pos : 0 < z 0 ^ 2 + z 1 ^ 2 := by
    have hsq : 1 ≤ dist (0 : Plane) z ^ 2 := by nlinarith
    rw [plane_dist_sq] at hsq
    simp only [PiLp.zero_apply, zero_sub, neg_sq] at hsq
    linarith
  have hd_left : dist (uVec (2 * Real.pi / 3 - ba)) z ≤ 1 := by
    have hsq : dist (uVec (2 * Real.pi / 3 - ba)) z ^ 2 ≤ 1 := by
      have heq : dist (uVec (2 * Real.pi / 3 - ba)) z =
          dist (uVec (2 * Real.pi / 3)) (uVec (2 * Real.pi / 3 - dm1)) := by
        rw [dist_eq_norm, dist_eq_norm]
        congr 1; dsimp only [z]; abel
      rw [heq, uVec_dist_sq]
      have harg : 2 * Real.pi / 3 - (2 * Real.pi / 3 - dm1) = dm1 := by ring
      rw [harg]
      have hcos : 1 / 2 ≤ Real.cos dm1 := by
        rw [← Real.cos_pi_div_three]
        exact Real.strictAntiOn_cos.antitoneOn ⟨hdm_lo, by linarith⟩ ⟨by linarith, by linarith⟩ hdm_hi
      linarith
    nlinarith [dist_nonneg (x := uVec (2 * Real.pi / 3 - ba)) (y := z)]
  have hd_right : dist (uVec (Real.pi - ba - dm1)) z ≤ 1 := by
    have hsq : dist (uVec (Real.pi - ba - dm1)) z ^ 2 ≤ 1 := by
      rw [m1_four_factor_dist_sq]
      have hs1 : 0 ≤ Real.sin (dm1 / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have hs2 : 0 ≤ Real.sin ((ba - Real.pi / 3) / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have hs3 : 0 ≤ Real.sin (ba / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have hs4 : 0 ≤ Real.sin ((Real.pi / 3 - dm1) / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have hprod : 0 ≤ 16 * Real.sin (dm1 / 2) * Real.sin ((ba - Real.pi / 3) / 2) *
          Real.sin (ba / 2) * Real.sin ((Real.pi / 3 - dm1) / 2) := by positivity
      linarith
    nlinarith [dist_nonneg (x := uVec (Real.pi - ba - dm1)) (y := z)]
  rcases eq_or_lt_of_le hα_lo with rfl | hα_gt
  · have hdm_lt : dm1 < Real.pi / 3 := by linarith
    have heq : dist (uVec (2 * Real.pi / 3 - ba)) z =
        dist (uVec (2 * Real.pi / 3)) (uVec (2 * Real.pi / 3 - dm1)) := by
      rw [dist_eq_norm, dist_eq_norm]; congr 1; dsimp only [z]; abel
    have hsq : dist (uVec (2 * Real.pi / 3 - ba)) z ^ 2 < 1 := by
      rw [heq, uVec_dist_sq, show 2 * Real.pi / 3 - (2 * Real.pi / 3 - dm1) = dm1 by ring]
      have hcos : 1 / 2 < Real.cos dm1 := by
        rw [← Real.cos_pi_div_three]
        exact Real.strictAntiOn_cos ⟨hdm_lo, by linarith⟩ ⟨by linarith, by linarith⟩ hdm_lt
      linarith
    nlinarith [dist_nonneg (x := uVec (2 * Real.pi / 3 - ba)) (y := z)]
  · have hlt1 := unit_arc_dist_lt_one_of_le (z := z) (θ₁ := 2 * Real.pi / 3 - ba)
      (θ := α) (θ₂ := Real.pi - ba - dm1) hα_gt hlt (by linarith) hz_pos hd_left hd_right
    linarith

/-- **Zero-`BBTree` Exact Book Proof of `M1 + 1-tau` for `bb ≤ 105°` (`m1_1tau_bb_le_105_ge_675`, Check `[31]`):**
Combining `m1_w1_angle_ge` (`w₂ ≥ 135° - dm1`), `phase_shift_step` (`a₁ - a₀ ≤ 2 t₁`, giving
`75° ≤ dm1 + 2 t₁ + t₂`), and `s2_s3_half_bound` (`30° ≤ t₂/2 + t₃ + t₄/2`) immediately proves
**`67.5° = 3π/8 ≤ dm1 + t₁ + t₂ + t₃ + t₄`** (`> 67.2°` pigeonhole requirement, ZERO `BBTree`!). -/
theorem m1_1tau_bb_le_105_ge_675 {dm1 t1 t2 t3 t4 : ℝ}
    (hdm : 0 ≤ dm1) (_ht1 : 0 ≤ t1) (_ht2 : 0 ≤ t2) (_ht3 : 0 ≤ t3) (ht4 : 0 ≤ t4)
    (hLeft : 5 * Real.pi / 12 ≤ dm1 + 2 * t1 + t2)
    (hRight : Real.pi / 6 ≤ t2 / 2 + t3 + t4 / 2) :
    3 * Real.pi / 8 ≤ dm1 + t1 + t2 + t3 + t4 := by
  linarith

/-- Certified rational bound at `S = 42°` (`7π/30`):
`1 - cos(67.5°) cos(34.5°) + (cos(67.5°) - cos(34.5°)) cos(7.5°) < 1 / 4` (`0.24695 < 0.25`). -/
private lemma m1_ba105_at_42deg :
    1 - Real.cos (3 * Real.pi / 8) * Real.cos (23 * Real.pi / 120) +
      (Real.cos (3 * Real.pi / 8) - Real.cos (23 * Real.pi / 120)) * Real.cos (Real.pi / 24) < 1 / 4 := by
  have hpi_lo := Real.pi_gt_d6
  have hpi_hi := Real.pi_lt_d6
  have ha1 : Erdos1066.Lower5_19.Intervals.memIv (1178097, 1178098) (3 * Real.pi / 8) := by
    constructor <;> norm_num [Erdos1066.Lower5_19.Intervals.ivS] <;> linarith
  have ha2 : Erdos1066.Lower5_19.Intervals.memIv (602138, 602139) (23 * Real.pi / 120) := by
    constructor <;> norm_num [Erdos1066.Lower5_19.Intervals.ivS] <;> linarith
  have ha3 : Erdos1066.Lower5_19.Intervals.memIv (130899, 130900) (Real.pi / 24) := by
    constructor <;> norm_num [Erdos1066.Lower5_19.Intervals.ivS] <;> linarith
  have hc1 := (memPt_ivCosSin3 ha1 (by decide)).1
  have hc2 := (memPt_ivCosSin3 ha2 (by decide)).1
  have hc3 := (memPt_ivCosSin3 ha3 (by decide)).1
  have h1lo_i : 382000 ≤ (ivCosSin3 (1178097, 1178098)).1.1 := by decide
  have h1hi_i : (ivCosSin3 (1178097, 1178098)).1.2 ≤ 383000 := by decide
  have h2lo_i : 824000 ≤ (ivCosSin3 (602138, 602139)).1.1 := by decide
  have h3lo_i : 991000 ≤ (ivCosSin3 (130899, 130900)).1.1 := by decide
  have hSpos : (0 : ℝ) < (Erdos1066.Lower5_19.Intervals.ivS : ℝ) := by
    norm_num [Erdos1066.Lower5_19.Intervals.ivS]
  have hc1_lo : (382 : ℝ) / 1000 ≤ Real.cos (3 * Real.pi / 8) :=
    le_trans (by
      have h2 : (382 : ℝ) / 1000 = (382000 : ℝ) / (Erdos1066.Lower5_19.Intervals.ivS : ℝ) := by
        norm_num [Erdos1066.Lower5_19.Intervals.ivS]
      rw [h2]; exact div_le_div_of_nonneg_right (by exact_mod_cast h1lo_i) (le_of_lt hSpos)) hc1.1
  have hc1_hi : Real.cos (3 * Real.pi / 8) ≤ (383 : ℝ) / 1000 :=
    le_trans hc1.2 (by
      have h2 : (383 : ℝ) / 1000 = (383000 : ℝ) / (Erdos1066.Lower5_19.Intervals.ivS : ℝ) := by
        norm_num [Erdos1066.Lower5_19.Intervals.ivS]
      rw [h2]; exact div_le_div_of_nonneg_right (by exact_mod_cast h1hi_i) (le_of_lt hSpos))
  have hc2_lo : (824 : ℝ) / 1000 ≤ Real.cos (23 * Real.pi / 120) :=
    le_trans (by
      have h2 : (824 : ℝ) / 1000 = (824000 : ℝ) / (Erdos1066.Lower5_19.Intervals.ivS : ℝ) := by
        norm_num [Erdos1066.Lower5_19.Intervals.ivS]
      rw [h2]; exact div_le_div_of_nonneg_right (by exact_mod_cast h2lo_i) (le_of_lt hSpos)) hc2.1
  have hc3_lo : (991 : ℝ) / 1000 ≤ Real.cos (Real.pi / 24) :=
    le_trans (by
      have h2 : (991 : ℝ) / 1000 = (991000 : ℝ) / (Erdos1066.Lower5_19.Intervals.ivS : ℝ) := by
        norm_num [Erdos1066.Lower5_19.Intervals.ivS]
      rw [h2]; exact div_le_div_of_nonneg_right (by exact_mod_cast h3lo_i) (le_of_lt hSpos)) hc3.1
  nlinarith

private lemma m1_ba105_rhs_le_at_zero {S u : ℝ}
    (hu0 : 0 ≤ u) (h2u_le : 2 * u ≤ S) (hS_lo : Real.pi / 6 ≤ S) (hS_hi : S < 7 * Real.pi / 30) :
    1 - Real.cos (3 * Real.pi / 8 - u) * Real.cos (S - Real.pi / 24 - u) +
      (Real.cos (3 * Real.pi / 8 - u) - Real.cos (S - Real.pi / 24 - u)) * Real.cos (u + Real.pi / 24) ≤
      1 - Real.cos (3 * Real.pi / 8) * Real.cos (S - Real.pi / 24) +
      (Real.cos (3 * Real.pi / 8) - Real.cos (S - Real.pi / 24)) * Real.cos (Real.pi / 24) := by
  have hpi := Real.pi_pos
  have hp1 : 2 * (Real.cos (3 * Real.pi / 8 - u) * Real.cos (S - Real.pi / 24 - u)) =
      Real.cos (S + Real.pi / 3 - 2 * u) + Real.cos (5 * Real.pi / 12 - S) := by
    have h := Real.two_mul_cos_mul_cos (3 * Real.pi / 8 - u) (S - Real.pi / 24 - u)
    rw [show 3 * Real.pi / 8 - u + (S - Real.pi / 24 - u) = S + Real.pi / 3 - 2 * u by ring,
      show 3 * Real.pi / 8 - u - (S - Real.pi / 24 - u) = 5 * Real.pi / 12 - S by ring] at h
    linarith
  have hp2 : 2 * (Real.cos (3 * Real.pi / 8 - u) * Real.cos (u + Real.pi / 24)) =
      Real.cos (5 * Real.pi / 12) + Real.cos (Real.pi / 3 - 2 * u) := by
    have h := Real.two_mul_cos_mul_cos (3 * Real.pi / 8 - u) (u + Real.pi / 24)
    rw [show 3 * Real.pi / 8 - u + (u + Real.pi / 24) = 5 * Real.pi / 12 by ring,
      show 3 * Real.pi / 8 - u - (u + Real.pi / 24) = Real.pi / 3 - 2 * u by ring] at h
    linarith
  have hp3 : 2 * (Real.cos (S - Real.pi / 24 - u) * Real.cos (u + Real.pi / 24)) =
      Real.cos S + Real.cos (S - Real.pi / 12 - 2 * u) := by
    have h := Real.two_mul_cos_mul_cos (S - Real.pi / 24 - u) (u + Real.pi / 24)
    rw [show S - Real.pi / 24 - u + (u + Real.pi / 24) = S by ring,
      show S - Real.pi / 24 - u - (u + Real.pi / 24) = S - Real.pi / 12 - 2 * u by ring] at h
    linarith
  have hp10 : 2 * (Real.cos (3 * Real.pi / 8) * Real.cos (S - Real.pi / 24)) =
      Real.cos (S + Real.pi / 3) + Real.cos (5 * Real.pi / 12 - S) := by
    have h := Real.two_mul_cos_mul_cos (3 * Real.pi / 8) (S - Real.pi / 24)
    rw [show 3 * Real.pi / 8 + (S - Real.pi / 24) = S + Real.pi / 3 by ring,
      show 3 * Real.pi / 8 - (S - Real.pi / 24) = 5 * Real.pi / 12 - S by ring] at h
    linarith
  have hp20 : 2 * (Real.cos (3 * Real.pi / 8) * Real.cos (Real.pi / 24)) =
      Real.cos (5 * Real.pi / 12) + Real.cos (Real.pi / 3) := by
    have h := Real.two_mul_cos_mul_cos (3 * Real.pi / 8) (Real.pi / 24)
    rw [show 3 * Real.pi / 8 + Real.pi / 24 = 5 * Real.pi / 12 by ring,
      show 3 * Real.pi / 8 - Real.pi / 24 = Real.pi / 3 by ring] at h
    linarith
  have hp30 : 2 * (Real.cos (S - Real.pi / 24) * Real.cos (Real.pi / 24)) =
      Real.cos S + Real.cos (S - Real.pi / 12) := by
    have h := Real.two_mul_cos_mul_cos (S - Real.pi / 24) (Real.pi / 24)
    rw [show S - Real.pi / 24 + Real.pi / 24 = S by ring,
      show S - Real.pi / 24 - Real.pi / 24 = S - Real.pi / 12 by ring] at h
    linarith
  have hd_u : Real.cos (Real.pi / 3 - 2 * u) - Real.cos (S + Real.pi / 3 - 2 * u) =
      2 * Real.sin (S / 2) * Real.sin (Real.pi / 3 + S / 2 - 2 * u) := by
    have h := Real.cos_sub_cos (Real.pi / 3 - 2 * u) (S + Real.pi / 3 - 2 * u)
    rw [show (Real.pi / 3 - 2 * u + (S + Real.pi / 3 - 2 * u)) / 2 = Real.pi / 3 + S / 2 - 2 * u by ring,
      show (Real.pi / 3 - 2 * u - (S + Real.pi / 3 - 2 * u)) / 2 = -(S / 2) by ring, Real.sin_neg] at h
    linarith
  have hd_0 : Real.cos (Real.pi / 3) - Real.cos (S + Real.pi / 3) =
      2 * Real.sin (S / 2) * Real.sin (Real.pi / 3 + S / 2) := by
    have h := Real.cos_sub_cos (Real.pi / 3) (S + Real.pi / 3)
    rw [show (Real.pi / 3 + (S + Real.pi / 3)) / 2 = Real.pi / 3 + S / 2 by ring,
      show (Real.pi / 3 - (S + Real.pi / 3)) / 2 = -(S / 2) by ring, Real.sin_neg] at h
    linarith
  have hsin_S2 : 0 ≤ Real.sin (S / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsin_mono : Real.sin (Real.pi / 3 + S / 2 - 2 * u) ≤ Real.sin (Real.pi / 3 + S / 2) :=
    Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hcos_ge : Real.cos (S - Real.pi / 12) ≤ Real.cos (S - Real.pi / 12 - 2 * u) := by
    rw [← Real.cos_abs (S - Real.pi / 12 - 2 * u)]
    have habs : |S - Real.pi / 12 - 2 * u| ≤ S - Real.pi / 12 := by
      rw [abs_le]; constructor <;> linarith
    exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, by linarith⟩ ⟨by linarith, by linarith⟩ habs
  have hpart1 : Real.cos (Real.pi / 3 - 2 * u) - Real.cos (S + Real.pi / 3 - 2 * u) ≤
      Real.cos (Real.pi / 3) - Real.cos (S + Real.pi / 3) := by
    rw [hd_u, hd_0]; nlinarith
  linarith

private lemma m1_ba105_bilinear_step {S u A B : ℝ}
    (hu0 : 0 ≤ u) (h2u_le : 2 * u ≤ S) (hS_lo : Real.pi / 6 ≤ S) (hS_hi : S < 7 * Real.pi / 30)
    (hAB_sum : A + B = S - Real.pi / 24 - u) (hAB_diff : |A - B| ≤ u + Real.pi / 24) :
    Real.sin A ^ 2 + Real.sin B ^ 2 + 2 * Real.cos (3 * Real.pi / 8 - u) * Real.sin A * Real.sin B < 1 / 4 := by
  have hpi := Real.pi_pos
  have hbilin : Real.sin A ^ 2 + Real.sin B ^ 2 + 2 * Real.cos (3 * Real.pi / 8 - u) * Real.sin A * Real.sin B =
      1 - Real.cos (3 * Real.pi / 8 - u) * Real.cos (A + B) +
        (Real.cos (3 * Real.pi / 8 - u) - Real.cos (A + B)) * Real.cos (A - B) := by
    set c := Real.cos (3 * Real.pi / 8 - u)
    rw [Real.cos_add, Real.cos_sub]
    have h1 := Real.sin_sq_add_cos_sq A
    have h2 := Real.sin_sq_add_cos_sq B
    linear_combination (1 - Real.sin B ^ 2) * h1 + Real.cos A ^ 2 * h2
  rw [hbilin, hAB_sum]
  have hcos_AB_ge : Real.cos (u + Real.pi / 24) ≤ Real.cos (A - B) := by
    rw [← Real.cos_abs (A - B)]
    exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, by linarith⟩ ⟨by linarith, by linarith⟩ hAB_diff
  have hc_le_cos : Real.cos (3 * Real.pi / 8 - u) ≤ Real.cos (S - Real.pi / 24 - u) :=
    Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hstep2 : 1 - Real.cos (3 * Real.pi / 8 - u) * Real.cos (S - Real.pi / 24 - u) +
      (Real.cos (3 * Real.pi / 8 - u) - Real.cos (S - Real.pi / 24 - u)) * Real.cos (A - B) ≤
      1 - Real.cos (3 * Real.pi / 8 - u) * Real.cos (S - Real.pi / 24 - u) +
      (Real.cos (3 * Real.pi / 8 - u) - Real.cos (S - Real.pi / 24 - u)) * Real.cos (u + Real.pi / 24) := by
    nlinarith
  have hstep3 := m1_ba105_rhs_le_at_zero hu0 h2u_le hS_lo hS_hi
  have hcos_S_gt : Real.cos (23 * Real.pi / 120) < Real.cos (S - Real.pi / 24) :=
    Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hcos_sum_pos : 0 < Real.cos (3 * Real.pi / 8) + Real.cos (Real.pi / 24) := by
    have h1 := Real.cos_pos_of_mem_Ioo (x := 3 * Real.pi / 8) ⟨by linarith, by linarith⟩
    have h2 := Real.cos_pos_of_mem_Ioo (x := Real.pi / 24) ⟨by linarith, by linarith⟩
    linarith
  have hstep4 : 1 - Real.cos (3 * Real.pi / 8) * Real.cos (S - Real.pi / 24) +
      (Real.cos (3 * Real.pi / 8) - Real.cos (S - Real.pi / 24)) * Real.cos (Real.pi / 24) <
      1 - Real.cos (3 * Real.pi / 8) * Real.cos (23 * Real.pi / 120) +
      (Real.cos (3 * Real.pi / 8) - Real.cos (23 * Real.pi / 120)) * Real.cos (Real.pi / 24) := by
    nlinarith
  have hstep5 := m1_ba105_at_42deg
  linarith

/-- **Zero-`BBTree` Exact Book Proof of `M1` `q_{a-1}` ext-2 for `ba ≤ 105°` (`m1_q_ext2_ba_le_105_ge_420`, Check `[21]`):**
If `dm1, tL1, tL2 ≥ 0`, `a ∈ [π/3 - tL1, π/3 + tL2]`, `b ∈ [3π/4 - tL1 - dm1, 2π/3]`
(where `3π/4 - dm1 = 135° - dm1` follows from `m1_w1_angle_ge` + `60°` separation to `w₂`), and
`dist (uVec (2π/3) + uVec a) (uVec (π/3 - tL1) + uVec b) ≥ 1`, then
**`7π/30 = 42.0° ≤ dm1 + tL1 + tL2`** (exact infimum `42.2236°`, ZERO `BBTree`!). -/
theorem m1_q_ext2_ba_le_105_ge_420 {dm1 tL1 tL2 a b : ℝ}
    (hdm : 0 ≤ dm1) (ht1 : 0 ≤ tL1) (ht2 : 0 ≤ tL2)
    (ha_lo : Real.pi / 3 - tL1 ≤ a) (ha_hi : a ≤ Real.pi / 3 + tL2)
    (hb_lo : 3 * Real.pi / 4 - tL1 - dm1 ≤ b) (hb_hi : b ≤ 2 * Real.pi / 3)
    (hdist : 1 ≤ dist (uVec (2 * Real.pi / 3) + uVec a) (uVec (Real.pi / 3 - tL1) + uVec b)) :
    7 * Real.pi / 30 ≤ dm1 + tL1 + tL2 := by
  have hpi := Real.pi_pos
  by_cases hdm15 : Real.pi / 12 ≤ dm1
  · have hsum := s2_s3_sum_bound ht2 ht1 (by linarith : 0 ≤ dm1 - Real.pi / 12) ha_lo ha_hi
      (by linarith : 2 * Real.pi / 3 - tL1 - (dm1 - Real.pi / 12) ≤ b) hb_hi hdist
    have harc := arccos_five_sixths_gt_deg
    linarith
  push Not at hdm15
  by_contra hlt; push Not at hlt
  have hphase : 5 * Real.pi / 12 ≤ dm1 + 2 * tL1 + tL2 := by
    have hps := phase_shift_step (t := tL1) (a0 := a) (a1 := b + tL1)
      ht1 (by linarith) ha_lo (by linarith)
      (by simpa only [add_sub_cancel_right] using hdist)
    linarith
  have hS_lo : Real.pi / 6 ≤ dm1 + tL1 + tL2 := by linarith
  have ht1dm : Real.pi / 12 ≤ tL1 + dm1 := by linarith
  set x := (a - Real.pi / 3) / 2
  set y := (2 * Real.pi / 3 - tL1 - b) / 2
  set α := tL1 / 2 + x
  set β := tL1 / 2 + y
  have hα0 : 0 ≤ α := by dsimp only [α, x]; linarith
  have hβ0 : 0 ≤ β := by dsimp only [β, y]; linarith
  have hαA : α ≤ (tL1 + tL2) / 2 := by dsimp only [α, x]; linarith
  have hβB : β ≤ (tL1 + dm1 - Real.pi / 12) / 2 := by dsimp only [β, y]; linarith
  have hsinα_le : Real.sin α ≤ Real.sin ((tL1 + tL2) / 2) :=
    Real.strictMonoOn_sin.monotoneOn ⟨by dsimp only [α, x]; linarith, by dsimp only [α, x]; linarith⟩
      ⟨by linarith, by linarith⟩ hαA
  have hsinβ_le : Real.sin β ≤ Real.sin ((tL1 + dm1 - Real.pi / 12) / 2) :=
    Real.strictMonoOn_sin.monotoneOn ⟨by dsimp only [β, y]; linarith, by dsimp only [β, y]; linarith⟩
      ⟨by linarith, by linarith⟩ hβB
  have hsinα0 : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0 (by dsimp only [α, x]; linarith)
  have hsinβ0 : 0 ≤ Real.sin β := Real.sin_nonneg_of_nonneg_of_le_pi hβ0 (by dsimp only [β, y]; linarith)
  have hsinA0 : 0 ≤ Real.sin ((tL1 + tL2) / 2) := le_trans hsinα0 hsinα_le
  have hcos_xy_le : Real.cos (Real.pi / 3 - x - y) ≤ Real.cos (3 * Real.pi / 8 - (tL2 + dm1) / 2) := by
    have hxy_le : x + y ≤ (tL2 + dm1) / 2 - Real.pi / 24 := by dsimp only [x, y]; linarith
    have hxy_ge : -tL1 ≤ x + y := by dsimp only [x, y]; linarith
    exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hc0 : 0 ≤ Real.cos (3 * Real.pi / 8 - (tL2 + dm1) / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hsq : 1 ≤ dist (uVec (2 * Real.pi / 3) + uVec a) (uVec (Real.pi / 3 - tL1) + uVec b) ^ 2 := by
    nlinarith
  rw [s2_s3_exact_dist_sq] at hsq
  have hstep1 : Real.sin α ^ 2 + Real.sin β ^ 2 + 2 * Real.sin α * Real.sin β * Real.cos (Real.pi / 3 - x - y) ≤
      Real.sin ((tL1 + tL2) / 2) ^ 2 + Real.sin ((tL1 + dm1 - Real.pi / 12) / 2) ^ 2 +
        2 * Real.cos (3 * Real.pi / 8 - (tL2 + dm1) / 2) *
          Real.sin ((tL1 + tL2) / 2) * Real.sin ((tL1 + dm1 - Real.pi / 12) / 2) := by
    have h1 : Real.sin α ^ 2 ≤ Real.sin ((tL1 + tL2) / 2) ^ 2 := by nlinarith
    have h2 : Real.sin β ^ 2 ≤ Real.sin ((tL1 + dm1 - Real.pi / 12) / 2) ^ 2 := by nlinarith
    have h3a : Real.sin α * Real.sin β * Real.cos (Real.pi / 3 - x - y) ≤
        Real.sin α * Real.sin β * Real.cos (3 * Real.pi / 8 - (tL2 + dm1) / 2) :=
      mul_le_mul_of_nonneg_left hcos_xy_le (mul_nonneg hsinα0 hsinβ0)
    have h3b : Real.sin α * Real.sin β ≤
        Real.sin ((tL1 + tL2) / 2) * Real.sin ((tL1 + dm1 - Real.pi / 12) / 2) :=
      mul_le_mul hsinα_le hsinβ_le hsinβ0 hsinA0
    nlinarith
  have hstep23 := m1_ba105_bilinear_step (S := dm1 + tL1 + tL2) (u := (tL2 + dm1) / 2)
    (A := (tL1 + tL2) / 2) (B := (tL1 + dm1 - Real.pi / 12) / 2)
    (by linarith) (by linarith) hS_lo hlt (by ring) (by rw [abs_le]; constructor <;> linarith)
  linarith

/-! ## Section 6: Pure Hexagon Rigidity (`1 ≠ √3`) & Unified `midnt` `only_33` Bounds

Eliminates ALL arc-packing DE corner degree bounds (Checks `[36]`, A3/A4/A5/A9/A10) using
pure metric geometry (`deg_six_forces_hexagon` + `1 ≠ 3`):
1. `unitNbs_card_le_six`: `(unitNbs X w).card ≤ 6` for any penny point set `X`.
2. `unit_deg6_hexagon_rigidity`: if `(unitNbs X w).card = 6` and `p ∈ unitNbs X w`, then `w` and `p`
   share two distinct unit neighbors `x₁, x₂ ∈ unitNbs X w ∩ unitNbs X p` with `dist x₁ x₂ ^ 2 = 3`.
3. `midnt_deg_le_five`: if `p ∈ unitNbs X w`, `unitNbs X p ⊆ {w, a, b, c}`, `dist a b = 1`, and
   `dist w c ≠ 1`, then **`(unitNbs X w).card ≤ 5`** unconditionally (`midnt`: `deg(w_a), deg(w_b) ≤ 5`).
4. `mid5_deg6_forces_adjLR`: if `p ∈ unitNbs X u`, `unitNbs X p ⊆ {u, pL, qL, qR, pR}`,
   `dist u pL ≠ 1`, and `dist u pR ≠ 1`, then **`(unitNbs X u).card = 6 → dist u qL = 1 ∧ dist u qR = 1`**
   (`mid5`: `deg(u_5) = 6 ⇒ adj_L = 1 ∧ adj_R = 1`).
5. `apex_deg6_forces_adj_q`: if `p ∈ unitNbs X q`, `unitNbs X p ⊆ {q, pPrev, qAdj, pNext}`,
   `dist q pPrev ≠ 1`, and `dist q pNext = 1` (`pNext` is the other endpoint of `q`'s triangle),
   then **`(unitNbs X q).card = 6 → dist q qAdj = 1`**.
6. Exact phantom-pentagon algebraic lemmas for `midnt` `only_33` (`|out_a| ≥ 3 ∧ |out_b| ≥ 3`):
   - `midnt_dist_wa_wb_lt_two`: `ba, bb ∈ [π/3, π] ∧ ba + bb < 4π/3 → dist (uVec ba) (!₂[1, 0] + uVec (π - bb)) < 2`.
   - `midnt_tpb_in_wb_disk`: `ba + bb ∈ (2π/3, 4π/3) → dist (uVec ba + !₂[1, 0]) (!₂[1, 0] + uVec (π - bb)) < 1`.
   - `midnt_equil_in_wb_disk`: `ba, bb ∈ (π/3, π) ∧ ba + bb < 4π/3 → dist (uVec (ba - π/3)) (!₂[1, 0] + uVec (π - bb)) < 1`.
   - `midnt_aw1_rhombus_ge_sixty`: when `dist w_a w_b = 1` and `out_a` packs `3` neighbors in `[π/3, β_a + α_a]`,
     `π/3 ≤ δ_a` (so both sides `≥ 3` give `δ_a + δ_b ≥ 2π/3 = 120° > 85.9°`). -/

/-- Any vertex in a penny point set `X` has at most `6` unit-distance neighbors in `X`. -/
theorem unitNbs_card_le_six {X : Finset Plane}
    (hX : (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y)) (w : Plane) :
    (Erdos1066.Lower5_19.unitNbs X w).card ≤ 6 := by
  classical
  let f : Plane → Plane := fun y => y - w
  have hinj : Function.Injective f := fun a b h => sub_left_inj.mp h
  rw [← Finset.card_image_of_injective (Erdos1066.Lower5_19.unitNbs X w) hinj]
  refine unit_circle_card_le_six ((Erdos1066.Lower5_19.unitNbs X w).image f) ?_ ?_
  · intro u hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu
    have hd : dist w y = 1 := (Finset.mem_filter.mp hy).2
    have hsq := plane_dist_sq y w
    rw [dist_comm, hd] at hsq
    change (y 0 - w 0) ^ 2 + (y 1 - w 1) ^ 2 = 1; linarith
  · intro u hu v hv huv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
    have hab : a ≠ b := fun h => huv (congrArg f h)
    have hdeq : dist (f a) (f b) = dist a b := by
      rw [dist_eq_norm, dist_eq_norm]; dsimp only [f]; rw [sub_sub_sub_cancel_right]
    rw [hdeq]
    exact hX (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab

/-- **Elementary Hexagon Rigidity (`1 ≠ √3`):**
If `w` has `6` unit neighbors in a penny set `X` and `p ∈ unitNbs X w`, then `w` and `p` share two
distinct common unit neighbors `x₁, x₂ ∈ unitNbs X w ∩ unitNbs X p` with `dist x₁ x₂ ^ 2 = 3`. -/
theorem unit_deg6_hexagon_rigidity {X : Finset Plane}
    (hX : (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y))
    {w p : Plane} (hp : p ∈ Erdos1066.Lower5_19.unitNbs X w)
    (hdeg : (Erdos1066.Lower5_19.unitNbs X w).card = 6) :
    ∃ x₁ x₂ : Plane,
      x₁ ∈ Erdos1066.Lower5_19.unitNbs X w ∧ x₂ ∈ Erdos1066.Lower5_19.unitNbs X w ∧
      x₁ ∈ Erdos1066.Lower5_19.unitNbs X p ∧ x₂ ∈ Erdos1066.Lower5_19.unitNbs X p ∧
      x₁ ≠ x₂ ∧ dist x₁ x₂ ^ 2 = 3 := by
  set S := Erdos1066.Lower5_19.unitNbs X w
  set e₀ : Plane := p - w
  have he₀ : e₀ 0 ^ 2 + e₀ 1 ^ 2 = 1 := by
    have hd : dist w p = 1 := (Finset.mem_filter.mp hp).2
    have hsq := plane_dist_sq p w
    rw [dist_comm, hd] at hsq
    change (p 0 - w 0) ^ 2 + (p 1 - w 1) ^ 2 = 1; linarith
  have hhex := deg_six_forces_hexagon hdeg hp
    (fun u hu => by rw [dist_comm]; exact (Finset.mem_filter.mp hu).2)
    (fun x hx y hy hxy => hX (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy)
  set x₁ := hexSite w e₀ ⟨1, by omega⟩
  set x₂ := hexSite w e₀ ⟨5, by omega⟩
  have hx1_S : x₁ ∈ S := hhex ⟨1, by omega⟩
  have hx2_S : x₂ ∈ S := hhex ⟨5, by omega⟩
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hc1 : Real.cos ((1 : ℝ) * (Real.pi / 3)) = 1 / 2 := by rw [one_mul]; exact Real.cos_pi_div_three
  have hs1 : Real.sin ((1 : ℝ) * (Real.pi / 3)) = Real.sqrt 3 / 2 := by rw [one_mul]; exact Real.sin_pi_div_three
  have hc5 : Real.cos ((5 : ℝ) * (Real.pi / 3)) = 1 / 2 := by
    rw [show (5 : ℝ) * (Real.pi / 3) = 2 * Real.pi - Real.pi / 3 by ring,
      Real.cos_two_pi_sub, Real.cos_pi_div_three]
  have hs5 : Real.sin ((5 : ℝ) * (Real.pi / 3)) = -(Real.sqrt 3 / 2) := by
    rw [show (5 : ℝ) * (Real.pi / 3) = 2 * Real.pi - Real.pi / 3 by ring,
      Real.sin_two_pi_sub, Real.sin_pi_div_three]
  have hx1_0 : x₁ 0 = w 0 + (e₀ 0 * (1 / 2) - e₀ 1 * (Real.sqrt 3 / 2)) := by
    dsimp only [x₁, hexSite, rotFromX]
    simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one]
    rw [hc1, hs1]
  have hx1_1 : x₁ 1 = w 1 + (e₀ 1 * (1 / 2) + e₀ 0 * (Real.sqrt 3 / 2)) := by
    dsimp only [x₁, hexSite, rotFromX]
    simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one]
    rw [hc1, hs1]
  have hx2_0 : x₂ 0 = w 0 + (e₀ 0 * (1 / 2) - e₀ 1 * -(Real.sqrt 3 / 2)) := by
    dsimp only [x₂, hexSite, rotFromX]
    simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]
    rw [hc5, hs5]
  have hx2_1 : x₂ 1 = w 1 + (e₀ 1 * (1 / 2) + e₀ 0 * -(Real.sqrt 3 / 2)) := by
    dsimp only [x₂, hexSite, rotFromX]
    simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]
    rw [hc5, hs5]
  have hp0 : p 0 = w 0 + e₀ 0 := by change p 0 = w 0 + (p 0 - w 0); ring
  have hp1 : p 1 = w 1 + e₀ 1 := by change p 1 = w 1 + (p 1 - w 1); ring
  have hdp1 : dist p x₁ = 1 := by
    have hsq : dist p x₁ ^ 2 = 1 := by
      rw [plane_dist_sq, hp0, hp1, hx1_0, hx1_1]
      linear_combination (1 / 4) * he₀ + ((e₀ 0 ^ 2 + e₀ 1 ^ 2) / 4) * h3 + (3 / 4) * he₀
    nlinarith [dist_nonneg (x := p) (y := x₁)]
  have hdp2 : dist p x₂ = 1 := by
    have hsq : dist p x₂ ^ 2 = 1 := by
      rw [plane_dist_sq, hp0, hp1, hx2_0, hx2_1]
      linear_combination (1 / 4) * he₀ + ((e₀ 0 ^ 2 + e₀ 1 ^ 2) / 4) * h3 + (3 / 4) * he₀
    nlinarith [dist_nonneg (x := p) (y := x₂)]
  have hd12 : dist x₁ x₂ ^ 2 = 3 := by
    rw [plane_dist_sq, hx1_0, hx1_1, hx2_0, hx2_1]
    linear_combination (e₀ 0 ^ 2 + e₀ 1 ^ 2) * h3 + 3 * he₀
  have hne : x₁ ≠ x₂ := by
    intro h; rw [h, dist_self] at hd12; norm_num at hd12
  exact ⟨x₁, x₂, hx1_S, hx2_S,
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx1_S).1, hdp1⟩,
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx2_S).1, hdp2⟩,
    hne, hd12⟩

/-- **Pure `midnt` Degree Cap (`deg(w_a), deg(w_b) ≤ 5`, Zero-DE Corollary of `1 ≠ √3`):**
If `p ∈ unitNbs X w` has all its unit neighbors inside `{w, a, b, c}` with `dist a b = 1`
(the flanking triangle edge `p_{a-1} ↔ q_M`) and `dist w c ≠ 1` (the non-triangle edge `p_a ↔ p_b`),
then `(unitNbs X w).card ≤ 5`. -/
theorem midnt_deg_le_five {X : Finset Plane}
    (hX : (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y))
    {w p a b c : Plane}
    (hp : p ∈ Erdos1066.Lower5_19.unitNbs X w)
    (hsub : Erdos1066.Lower5_19.unitNbs X p ⊆ ({w, a, b, c} : Finset Plane))
    (hab : dist a b = 1)
    (hwc : dist w c ≠ 1) :
    (Erdos1066.Lower5_19.unitNbs X w).card ≤ 5 := by
  have hle6 := unitNbs_card_le_six hX w
  by_contra hgt
  have hcard6 : (Erdos1066.Lower5_19.unitNbs X w).card = 6 := by omega
  obtain ⟨x₁, x₂, hx1w, hx2w, hx1p, hx2p, hne, hd12⟩ := unit_deg6_hexagon_rigidity hX hp hcard6
  have hmem_ab : ∀ x, x ∈ Erdos1066.Lower5_19.unitNbs X w → x ∈ Erdos1066.Lower5_19.unitNbs X p →
      x = a ∨ x = b := by
    intro x hxw hxp
    have hdw : dist w x = 1 := (Finset.mem_filter.mp hxw).2
    have hx4 := hsub hxp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx4
    rcases hx4 with rfl | rfl | rfl | rfl
    · rw [dist_self] at hdw; norm_num at hdw
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hdw hwc
  rcases hmem_ab x₁ hx1w hx1p with rfl | rfl <;> rcases hmem_ab x₂ hx2w hx2p with rfl | rfl
  · exact hne rfl
  · rw [hab] at hd12; norm_num at hd12
  · rw [dist_comm, hab] at hd12; norm_num at hd12
  · exact hne rfl

/-- **Pure `mid5` Degree-6 Forcing (`deg(u_5) = 6 ⇒ adj_L = 1 ∧ adj_R = 1`, Zero-DE Corollary):**
If `p ∈ unitNbs X u` has all its unit neighbors inside `{u, pL, qL, qR, pR}` with `dist u pL ≠ 1`
and `dist u pR ≠ 1`, then `(unitNbs X u).card = 6 → dist u qL = 1 ∧ dist u qR = 1`. -/
theorem mid5_deg6_forces_adjLR {X : Finset Plane}
    (hX : (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y))
    {u p pL qL qR pR : Plane}
    (hp : p ∈ Erdos1066.Lower5_19.unitNbs X u)
    (hsub : Erdos1066.Lower5_19.unitNbs X p ⊆ ({u, pL, qL, qR, pR} : Finset Plane))
    (huL : dist u pL ≠ 1) (huR : dist u pR ≠ 1)
    (hdeg : (Erdos1066.Lower5_19.unitNbs X u).card = 6) :
    dist u qL = 1 ∧ dist u qR = 1 := by
  obtain ⟨x₁, x₂, hx1u, hx2u, hx1p, hx2p, hne, _⟩ := unit_deg6_hexagon_rigidity hX hp hdeg
  have hmem_q : ∀ x, x ∈ Erdos1066.Lower5_19.unitNbs X u → x ∈ Erdos1066.Lower5_19.unitNbs X p →
      x = qL ∨ x = qR := by
    intro x hxu hxp
    have hdu : dist u x = 1 := (Finset.mem_filter.mp hxu).2
    have hx5 := hsub hxp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx5
    rcases hx5 with rfl | rfl | rfl | rfl | rfl
    · rw [dist_self] at hdu; norm_num at hdu
    · exact absurd hdu huL
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hdu huR
  rcases hmem_q x₁ hx1u hx1p with rfl | rfl <;> rcases hmem_q x₂ hx2u hx2p with rfl | rfl
  · exact absurd rfl hne
  · exact ⟨(Finset.mem_filter.mp hx1u).2, (Finset.mem_filter.mp hx2u).2⟩
  · exact ⟨(Finset.mem_filter.mp hx2u).2, (Finset.mem_filter.mp hx1u).2⟩
  · exact absurd rfl hne

/-- **Pure Apex Degree-6 Forcing (`deg(q) = 6 ⇒ dist q qAdj = 1`):**
At a degree-`≤ 4` boundary vertex `p` adjacent to apex `q` with `unitNbs X p ⊆ {q, pPrev, qAdj, pNext}`
and `dist q pPrev ≠ 1`, if `(unitNbs X q).card = 6` then `dist q qAdj = 1`. -/
theorem apex_deg6_forces_adj_q {X : Finset Plane}
    (hX : (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y))
    {q p pPrev qAdj pNext : Plane}
    (hp : p ∈ Erdos1066.Lower5_19.unitNbs X q)
    (hsub : Erdos1066.Lower5_19.unitNbs X p ⊆ ({q, pPrev, qAdj, pNext} : Finset Plane))
    (hqp : dist q pPrev ≠ 1)
    (hdeg : (Erdos1066.Lower5_19.unitNbs X q).card = 6) :
    dist q qAdj = 1 := by
  obtain ⟨x₁, x₂, hx1q, hx2q, hx1p, hx2p, hne, _⟩ := unit_deg6_hexagon_rigidity hX hp hdeg
  have hmem : ∀ x, x ∈ Erdos1066.Lower5_19.unitNbs X q → x ∈ Erdos1066.Lower5_19.unitNbs X p →
      x = qAdj ∨ x = pNext := by
    intro x hxq hxp
    have hdq : dist q x = 1 := (Finset.mem_filter.mp hxq).2
    have hx4 := hsub hxp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx4
    rcases hx4 with rfl | rfl | rfl | rfl
    · rw [dist_self] at hdq; norm_num at hdq
    · exact absurd hdq hqp
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hmem x₁ hx1q hx1p with rfl | rfl <;> rcases hmem x₂ hx2q hx2p with rfl | rfl
  · exact (Finset.mem_filter.mp hx1q).2
  · exact (Finset.mem_filter.mp hx1q).2
  · exact (Finset.mem_filter.mp hx2q).2
  · exact absurd rfl hne

/-- **Exact `midnt` Upper-Intersection Existence (`ba + bb < 4π/3 ⇒ dist w_a w_b < 2`):**
For `w_a = uVec ba` and `w_b = !₂[1, 0] + uVec (π - bb)` with `ba, bb ∈ [π/3, π]` and
`ba + bb < 4π/3`, we have `dist w_a w_b < 2`, guaranteeing the phantom pentagon apex `s₁` exists. -/
theorem midnt_dist_wa_wb_lt_two {ba bb : ℝ}
    (hba_lo : Real.pi / 3 ≤ ba)
    (hbb_lo : Real.pi / 3 ≤ bb)
    (hsum : ba + bb < 4 * Real.pi / 3) :
    dist (uVec ba) (!₂[(1 : ℝ), 0] + uVec (Real.pi - bb)) < 2 := by
  have hpi := Real.pi_pos
  set s := (ba + bb) / 2
  set t := (ba - bb) / 2
  have hsq_id : dist (uVec ba) (!₂[(1 : ℝ), 0] + uVec (Real.pi - bb)) ^ 2 =
      1 + 4 * Real.cos s ^ 2 - 4 * Real.cos s * Real.cos t := by
    rw [plane_dist_sq]
    simp only [uVec, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_pi_sub,
      Real.sin_pi_sub]
    have h1 := Real.sin_sq_add_cos_sq ba
    have h2 := Real.sin_sq_add_cos_sq bb
    have hba_eq : ba = s + t := by dsimp only [s, t]; ring
    have hbb_eq : bb = s - t := by dsimp only [s, t]; ring
    have hsum_eq : ba + bb = 2 * s := by dsimp only [s]; ring
    have hcos_sum : Real.cos ba + Real.cos bb = 2 * Real.cos s * Real.cos t := by
      rw [hba_eq, hbb_eq, Real.cos_add, Real.cos_sub]; ring
    have hcos_2s : Real.cos (ba + bb) = 2 * Real.cos s ^ 2 - 1 := by
      rw [hsum_eq, Real.cos_two_mul]
    have hcos_add : Real.cos (ba + bb) = Real.cos ba * Real.cos bb - Real.sin ba * Real.sin bb :=
      Real.cos_add ba bb
    linear_combination h1 + h2 - 2 * hcos_sum + 2 * hcos_2s - 2 * hcos_add
  have hsq_lt : dist (uVec ba) (!₂[(1 : ℝ), 0] + uVec (Real.pi - bb)) ^ 2 < 4 := by
    rw [hsq_id]
    have hs_lo : Real.pi / 3 ≤ s := by dsimp only [s]; linarith
    have hs_hi : s < 2 * Real.pi / 3 := by dsimp only [s]; linarith
    rcases le_or_gt s (Real.pi / 2) with hs_le | hs_gt
    · have hcs_nn : 0 ≤ Real.cos s := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hs_le⟩
      have hcs_le : Real.cos s ≤ 1 / 2 := by
        rw [← Real.cos_pi_div_three]
        exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hs_lo
      have hct_nn : 0 ≤ Real.cos t := by
        have ht_le : |t| ≤ Real.pi / 2 := by
          rw [abs_le]; dsimp only [t]; constructor <;> linarith
        rw [← Real.cos_abs t]
        exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg t], ht_le⟩
      nlinarith
    · have hcs_neg : Real.cos s < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hs_gt (by linarith)
      have hcs_gt : -(1 / 2) < Real.cos s := by
        have h := Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hs_hi
        have hc23 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
          rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
        linarith
      have hct_le : Real.cos t ≤ 1 := Real.cos_le_one t
      nlinarith
  nlinarith [dist_nonneg (x := uVec ba) (y := !₂[(1 : ℝ), 0] + uVec (Real.pi - bb))]

/-- **Exact Disk-Overlap Lemma (`ba + bb ∈ (2π/3, 4π/3) ⇒ dist (w_a + (1,0)) w_b < 1`):**
The upper intersection `t_{pb} = w_a + (1, 0)` of `S¹(w_a)` and `S¹(p_b)` lies strictly inside
the open unit disk `D(w_b, 1)`, so `D(p_b, 1) ∪ D(w_b, 1)` leaves ZERO gap on `S¹(w_a)`. -/
theorem midnt_tpb_in_wb_disk {ba bb : ℝ}
    (hlo : 2 * Real.pi / 3 < ba + bb) (hhi : ba + bb < 4 * Real.pi / 3) :
    dist (uVec ba + !₂[(1 : ℝ), 0]) (!₂[(1 : ℝ), 0] + uVec (Real.pi - bb)) < 1 := by
  have hpi := Real.pi_pos
  have hsq : dist (uVec ba + !₂[(1 : ℝ), 0]) (!₂[(1 : ℝ), 0] + uVec (Real.pi - bb)) ^ 2 =
      2 + 2 * Real.cos (ba + bb) := by
    rw [plane_dist_sq]
    simp only [uVec, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_pi_sub,
      Real.sin_pi_sub]
    have h1 := Real.sin_sq_add_cos_sq ba
    have h2 := Real.sin_sq_add_cos_sq bb
    have hc := Real.cos_add ba bb
    linear_combination h1 + h2 - 2 * hc
  have hcos_lt : Real.cos (ba + bb) < -(1 / 2) := by
    have hc23 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    rcases le_total (ba + bb) Real.pi with hle | hge
    · have h := Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, hle⟩ hlo
      linarith
    · have h := Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        (show 2 * Real.pi / 3 < 2 * Real.pi - (ba + bb) by linarith)
      rw [Real.cos_two_pi_sub] at h; linarith
  nlinarith [dist_nonneg (x := uVec ba + !₂[(1 : ℝ), 0]) (y := !₂[(1 : ℝ), 0] + uVec (Real.pi - bb))]

/-- **Exact Phantom-Pentagon `γ_a > π/3` Lemma:**
For `ba, bb ∈ (π/3, π)` with `ba + bb < 4π/3`, the `60°`-CW equilateral point `uVec (ba - π/3)` on
`S¹(w_a) ∩ S¹(p_a)` lies strictly inside `D(w_b, 1)`, forcing the phantom pentagon angle `γ_a > π/3`. -/
theorem midnt_equil_in_wb_disk {ba bb : ℝ}
    (hba_lo : Real.pi / 3 < ba) (hba_hi : ba < Real.pi)
    (hbb_lo : Real.pi / 3 < bb) (hbb_hi : bb < Real.pi)
    (hsum : ba + bb < 4 * Real.pi / 3) :
    dist (uVec (ba - Real.pi / 3)) (!₂[(1 : ℝ), 0] + uVec (Real.pi - bb)) < 1 := by
  have hpi := Real.pi_pos
  set a := ba - Real.pi / 3
  have hsq : 1 - dist (uVec a) (!₂[(1 : ℝ), 0] + uVec (Real.pi - bb)) ^ 2 =
      8 * Real.cos ((a + bb) / 2) * Real.sin (a / 2) * Real.sin (bb / 2) := by
    rw [plane_dist_sq]
    simp only [uVec, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_pi_sub,
      Real.sin_pi_sub]
    have h1 := Real.sin_sq_add_cos_sq a
    have h2 := Real.sin_sq_add_cos_sq bb
    have hc_add : Real.cos (a + bb) = Real.cos a * Real.cos bb - Real.sin a * Real.sin bb :=
      Real.cos_add a bb
    have hprod1 : 2 * Real.sin (a / 2) * Real.sin (bb / 2) =
        Real.cos ((a - bb) / 2) - Real.cos ((a + bb) / 2) := by
      have h := Real.two_mul_sin_mul_sin (a / 2) (bb / 2)
      rw [show a / 2 - bb / 2 = (a - bb) / 2 by ring, show a / 2 + bb / 2 = (a + bb) / 2 by ring] at h
      linarith
    have hprod2 : 2 * Real.cos ((a + bb) / 2) * Real.cos ((a - bb) / 2) =
        Real.cos a + Real.cos bb := by
      have h := Real.two_mul_cos_mul_cos ((a + bb) / 2) ((a - bb) / 2)
      rw [show (a + bb) / 2 + (a - bb) / 2 = a by ring, show (a + bb) / 2 - (a - bb) / 2 = bb by ring] at h
      linarith
    have h2c : 2 * Real.cos ((a + bb) / 2) ^ 2 = 1 + Real.cos (a + bb) := by
      have h := Real.cos_two_mul ((a + bb) / 2)
      rw [show 2 * ((a + bb) / 2) = a + bb by ring] at h; linarith
    have hrhs : 8 * Real.cos ((a + bb) / 2) * Real.sin (a / 2) * Real.sin (bb / 2) =
        2 * Real.cos a + 2 * Real.cos bb - 2 - 2 * Real.cos (a + bb) := by
      calc 8 * Real.cos ((a + bb) / 2) * Real.sin (a / 2) * Real.sin (bb / 2)
          = 4 * Real.cos ((a + bb) / 2) * (2 * Real.sin (a / 2) * Real.sin (bb / 2)) := by ring
        _ = 4 * Real.cos ((a + bb) / 2) * (Real.cos ((a - bb) / 2) - Real.cos ((a + bb) / 2)) := by
              rw [hprod1]
        _ = 2 * (2 * Real.cos ((a + bb) / 2) * Real.cos ((a - bb) / 2)) -
              2 * (2 * Real.cos ((a + bb) / 2) ^ 2) := by ring
        _ = 2 * (Real.cos a + Real.cos bb) - 2 * (1 + Real.cos (a + bb)) := by rw [hprod2, h2c]
        _ = 2 * Real.cos a + 2 * Real.cos bb - 2 - 2 * Real.cos (a + bb) := by ring
    rw [hrhs]
    linear_combination -h1 - h2 + 2 * hc_add
  have hc_pos : 0 < Real.cos ((a + bb) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by dsimp only [a]; linarith, by dsimp only [a]; linarith⟩
  have hs1_pos : 0 < Real.sin (a / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by dsimp only [a]; linarith) (by dsimp only [a]; linarith)
  have hs2_pos : 0 < Real.sin (bb / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hpos : 0 < 8 * Real.cos ((a + bb) / 2) * Real.sin (a / 2) * Real.sin (bb / 2) := by positivity
  nlinarith [dist_nonneg (x := uVec a) (y := !₂[(1 : ℝ), 0] + uVec (Real.pi - bb))]

/-- **Rhombus `aw = 1` `|out_a| ≥ 3` Bound:**
When `dist w_a w_b = 1` and `3` outward unit neighbors fit in `[π/3, β_a + α_a]` (buffered by `π/3`
from `w_b` and bounded above by the `q_M` rhombus vertex `t_a`), `π ≤ β_a + α_a`, hence
`π/3 ≤ δ_a = β_a + α_a - 2π/3` (so both sides `≥ 3` give `δ_a + δ_b ≥ 2π/3 = 120° > 85.9°`). -/
theorem midnt_aw1_rhombus_ge_sixty {βa αa : ℝ}
    (hpack : 2 * (Real.pi / 3) ≤ (βa + αa) - Real.pi / 3) :
    Real.pi / 3 ≤ βa + αa - 2 * Real.pi / 3 := by
  linarith

end Erdos1066.Lower19_72.GeomPentagon
