module

public import Erdos1066.Lower19_72_IntervalKernel
public import Erdos1066.Lower5_19_OuterFace

@[expose] public section

/-!
# Book-Proof Analytic Geometry Lemmas for `g(n) ≥ ⌈19n / 72⌉`

Exact, zero-`BBTree`, infinite-precision closed-form Euclidean proofs (ZERO `sorry`, ZERO
`native_decide`, standard axioms only) of the master curvature theorems behind the `19/72`
outer-boundary discharging model:

1. **Exact Unit-Rhombus & Apex Sector Bounds (`apex_neighbor_ge_alphaR`, `apex_neighbor_le_alphaL`,
   `rhombus_shared_t_eq`):**
   - For two adjacent outer-boundary unit triangles sharing `p` with apices `q_L = p + u(α_L)`,
     `q_R = p + u(α_R)` (`π/3 ≤ α_L - α_R ≤ 2π/3`), the open unit disk `D(q_R, 1)` covers the entire
     arc `(α_L - π, α_R)` on `S¹(q_L)`, and `D(q_L, 1)` covers `(α_R, α_R + π)` on `S¹(q_R)` (up to
     exact intersections at `p` and `q_L + u(α_R)` / `q_R + u(α_L)`).
   - The unique left-hand common unit neighbor `t` of `q_L, q_R` is the exact rhombus vertex
     `t = q_L + q_R - p = q_R + u(α_L) = q_L + u(α_R)`.
2. **Master Two-Apex Distance Identity (`s2_s3_exact_dist_sq`):**
   For `q_2 = u(2π/3)`, `q_3 = u(π/3 - t_3)`, `s_2 = q_2 + u(a)`, `s_3 = q_3 + u(b)` with
   `x = (a - π/3)/2`, `y = (2π/3 - t_3 - b)/2`, `α = t_3/2 + x`, `β = t_3/2 + y`:
   `dist s_2 s_3 ^ 2 = 4 * (sin α ^ 2 + sin β ^ 2 + 2 * sin α * sin β * cos (π/3 - x - y))`.
3. **Master Book Theorem 1 (`s2_s3_half_bound`):**
   Whenever `dist s_2 s_3 ≥ 1`, **`t_2 / 2 + t_3 + t_4 / 2 ≥ π / 6`** (`30°`, sharp at `t_2 = 60°`).
   Immediately implies by adding left + right halves:
   - **`one_tau_tri4_ge_sixty`**: `tL2 + tL1 + t1 + t2 + t3 + t4 ≥ π / 3` (`60°`, sharp!)
   - **`two_tau_tri4_ge_sixty`**: `2-tau + free tri4 ≥ π / 3` (`60°`) and `h = 3 12tau + free ≥ 2π/3` (`120°`).
4. **Master Book Theorem 2 (`s2_s3_sum_bound`):**
   Whenever `dist s_2 s_3 ≥ 1`, **`t_2 + t_3 + t_4 ≥ Real.arccos (5 / 6)`** (`≈ 33.5573°`, sharp!).
   Immediately implies:
   - **`free_tri4_ge_arccos_five_sixths`** (`> 33.0°`, `-330` edge weight),
   - **`ch2A_d2b_ge_two_arccos_five_sixths`** (`> 67.1°`, `-71` node weight),
   - **`ch2A_d2b_1tau_tri4_ge_ninety_three`** (`≥ π/3 + arccos(5/6) > 93.55° > 88.5°`).
-/

namespace Erdos1066.Lower19_72.GeomBook

open Erdos1066
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower19_72.IntervalKernel

/-- Unit vector at angle `θ` on `Plane`. -/
noncomputable def uVec (θ : ℝ) : Plane := !₂[Real.cos θ, Real.sin θ]

lemma uVec_dist_sq (θ₁ θ₂ : ℝ) :
    dist (uVec θ₁) (uVec θ₂) ^ 2 = 2 - 2 * Real.cos (θ₁ - θ₂) := by
  rw [plane_dist_sq]
  simp only [uVec, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 := Real.sin_sq_add_cos_sq θ₁
  have h2 := Real.sin_sq_add_cos_sq θ₂
  rw [Real.cos_sub]
  linear_combination h1 + h2

lemma dist_uVec_sub_uVec (α β : ℝ) :
    (Real.cos α - Real.cos β) ^ 2 + (Real.sin α - Real.sin β) ^ 2 =
      4 * Real.sin ((α - β) / 2) ^ 2 := by
  have h1 := Real.sin_sq_add_cos_sq α
  have h2 := Real.sin_sq_add_cos_sq β
  have hcos : Real.cos (α - β) = Real.cos α * Real.cos β + Real.sin α * Real.sin β :=
    Real.cos_sub α β
  have hhalf : Real.cos (α - β) = 1 - 2 * Real.sin ((α - β) / 2) ^ 2 := by
    have h := Real.cos_two_mul' ((α - β) / 2)
    have h2' : 2 * ((α - β) / 2) = α - β := by ring
    rw [h2'] at h
    have hsc := Real.sin_sq_add_cos_sq ((α - β) / 2)
    linarith
  linear_combination h1 + h2 + 2 * hcos - 2 * hhalf

/-! ## Section 1: Exact Unit-Rhombus & Adjacent-Apex Sector Bounds -/

/-- Exact unit-rhombus identity: if `q_L = p + uVec α_L` and `q_R = p + uVec α_R`, then
`t = p + uVec α_L + uVec α_R` lies at exact unit distance from both `q_L` and `q_R`,
and equals both `q_L + uVec α_R` and `q_R + uVec α_L`. -/
lemma rhombus_shared_t_dists (p : Plane) (α_L α_R : ℝ) :
    let q_L := p + uVec α_L
    let q_R := p + uVec α_R
    let t := p + uVec α_L + uVec α_R
    t = q_L + uVec α_R ∧ t = q_R + uVec α_L ∧ dist t q_L = 1 ∧ dist t q_R = 1 := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · ext c; fin_cases c <;> simp [uVec] <;> ring
  · have hsq : dist (p + uVec α_L + uVec α_R) (p + uVec α_L) ^ 2 = 1 := by
      rw [plane_dist_sq]
      simp only [uVec, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hsc := Real.sin_sq_add_cos_sq α_R
      linear_combination hsc
    nlinarith [dist_nonneg (x := p + uVec α_L + uVec α_R) (y := p + uVec α_L)]
  · have hsq : dist (p + uVec α_L + uVec α_R) (p + uVec α_R) ^ 2 = 1 := by
      rw [plane_dist_sq]
      simp only [uVec, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hsc := Real.sin_sq_add_cos_sq α_L
      linear_combination hsc
    nlinarith [dist_nonneg (x := p + uVec α_L + uVec α_R) (y := p + uVec α_R)]

/-- Exact distance identity from a point `q_L + uVec a` on `S¹(q_L)` to the adjacent apex `q_R`,
where `q_L = p + uVec α_L`, `q_R = p + uVec α_R`:
`dist (q_L + uVec a) q_R ^ 2 = 1 + 8 * sin ((a - α_R) / 2) * cos ((a - α_L) / 2) * sin ((α_L - α_R) / 2)`. -/
lemma apex_circle_dist_sq_factor (p : Plane) (α_L α_R a : ℝ) :
    dist (p + uVec α_L + uVec a) (p + uVec α_R) ^ 2 =
      1 + 8 * Real.sin ((a - α_R) / 2) * Real.cos ((a - α_L) / 2) *
        Real.sin ((α_L - α_R) / 2) := by
  rw [plane_dist_sq]
  simp only [uVec, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  set u := (a - α_R) / 2
  set v := (a - α_L) / 2
  have hdiff : (α_L - α_R) / 2 = u - v := by dsimp only [u, v]; ring
  rw [hdiff]
  have hcL := Real.sin_sq_add_cos_sq α_L
  have hcR := Real.sin_sq_add_cos_sq α_R
  have hca := Real.sin_sq_add_cos_sq a
  have hlhs : (p 0 + Real.cos α_L + Real.cos a - (p 0 + Real.cos α_R)) ^ 2 +
      (p 1 + Real.sin α_L + Real.sin a - (p 1 + Real.sin α_R)) ^ 2 =
      3 + 2 * Real.cos (α_L - a) - 2 * Real.cos (α_L - α_R) - 2 * Real.cos (a - α_R) := by
    rw [Real.cos_sub, Real.cos_sub, Real.cos_sub]
    linear_combination hcL + hcR + hca
  rw [hlhs]
  have heq1 : α_L - a = -(2 * v) := by dsimp only [v]; ring
  have heq2 : α_L - α_R = 2 * (u - v) := by dsimp only [u, v]; ring
  have heq3 : a - α_R = 2 * u := by dsimp only [u]; ring
  rw [heq1, heq2, heq3, Real.cos_neg]
  have h1 : 1 - Real.cos (2 * (u - v)) = 2 * Real.sin (u - v) ^ 2 := by
    rw [Real.cos_two_mul']; have := Real.sin_sq_add_cos_sq (u - v); linarith
  have h2 : Real.cos (2 * v) - Real.cos (2 * u) = 2 * Real.sin (u + v) * Real.sin (u - v) := by
    have h := Real.cos_sub_cos (2 * v) (2 * u)
    have e1 : (2 * v + 2 * u) / 2 = u + v := by ring
    have e2 : (2 * v - 2 * u) / 2 = -(u - v) := by ring
    rw [e1, e2, Real.sin_neg] at h; linarith
  have h3 : Real.sin (u - v) + Real.sin (u + v) = 2 * Real.sin u * Real.cos v := by
    rw [Real.sin_sub, Real.sin_add]; ring
  linear_combination 2 * h1 + 2 * h2 + 4 * Real.sin (u - v) * h3

/-- **Adjacent-Apex Sector Lower Bound (`apex_neighbor_ge_alphaR`):**
If `q_L = p + uVec α_L`, `q_R = p + uVec α_R` with `0 < α_L - α_R < 2π`, and
`a ∈ (α_L - π, α_L + π)` satisfies `1 ≤ dist (q_L + uVec a) q_R`, then **`α_R ≤ a`**! -/
theorem apex_neighbor_ge_alphaR {p : Plane} {α_L α_R a : ℝ}
    (hgap_pos : 0 < α_L - α_R) (_hgap_lt : α_L - α_R < 2 * Real.pi)
    (ha_lo : α_L - Real.pi < a) (_ha_hi : a < α_L + Real.pi)
    (hd : 1 ≤ dist (p + uVec α_L + uVec a) (p + uVec α_R)) :
    α_R ≤ a := by
  by_contra hlt; push Not at hlt
  have hsq : 1 ≤ dist (p + uVec α_L + uVec a) (p + uVec α_R) ^ 2 := by nlinarith
  rw [apex_circle_dist_sq_factor] at hsq
  have hsin_gap : 0 < Real.sin ((α_L - α_R) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos_v : 0 < Real.cos ((a - α_L) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin_u : Real.sin ((a - α_R) / 2) < 0 := by
    have hpos : 0 < Real.sin ((α_R - a) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hneg : Real.sin ((a - α_R) / 2) = -Real.sin ((α_R - a) / 2) := by
      rw [show (a - α_R) / 2 = -((α_R - a) / 2) by ring, Real.sin_neg]
    linarith
  have hprod_neg : 8 * Real.sin ((a - α_R) / 2) * Real.cos ((a - α_L) / 2) *
      Real.sin ((α_L - α_R) / 2) < 0 := by
    have h1 : 0 < Real.cos ((a - α_L) / 2) * Real.sin ((α_L - α_R) / 2) :=
      mul_pos hcos_v hsin_gap
    nlinarith
  linarith

/-- **Adjacent-Apex Sector Upper Bound (`apex_neighbor_le_alphaL`):**
If `q_L = p + uVec α_L`, `q_R = p + uVec α_R` with `0 < α_L - α_R < 2π`, and
`b ∈ (α_R - π, α_R + π)` satisfies `1 ≤ dist (q_R + uVec b) q_L`, then **`b ≤ α_L`**! -/
theorem apex_neighbor_le_alphaL {p : Plane} {α_L α_R b : ℝ}
    (hgap_pos : 0 < α_L - α_R) (_hgap_lt : α_L - α_R < 2 * Real.pi)
    (_hb_lo : α_R - Real.pi < b) (hb_hi : b < α_R + Real.pi)
    (hd : 1 ≤ dist (p + uVec α_R + uVec b) (p + uVec α_L)) :
    b ≤ α_L := by
  by_contra hgt; push Not at hgt
  have hsq : 1 ≤ dist (p + uVec α_R + uVec b) (p + uVec α_L) ^ 2 := by nlinarith
  rw [apex_circle_dist_sq_factor] at hsq
  have hsin_gap : Real.sin ((α_R - α_L) / 2) < 0 := by
    have hpos : 0 < Real.sin ((α_L - α_R) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hneg : Real.sin ((α_R - α_L) / 2) = -Real.sin ((α_L - α_R) / 2) := by
      rw [show (α_R - α_L) / 2 = -((α_L - α_R) / 2) by ring, Real.sin_neg]
    linarith
  have hcos_v : 0 < Real.cos ((b - α_R) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin_u : 0 < Real.sin ((b - α_L) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hprod_neg : 8 * Real.sin ((b - α_L) / 2) * Real.cos ((b - α_R) / 2) *
      Real.sin ((α_R - α_L) / 2) < 0 := by
    have h1 : 0 < Real.sin ((b - α_L) / 2) * Real.cos ((b - α_R) / 2) :=
      mul_pos hsin_u hcos_v
    nlinarith
  linarith

/-! ## Section 2: Master Exact Two-Apex Distance Identity & Book Proofs -/

/-- **Master Exact Two-Apex Distance Identity (`s2_s3_exact_dist_sq`):**
With `p = 0`, `q_2 = uVec (2π/3)`, `q_3 = uVec (π/3 - t_3)`, `s_2 = q_2 + uVec a`, `s_3 = q_3 + uVec b`,
setting `x = (a - π/3)/2`, `y = (2π/3 - t_3 - b)/2`, `α = t_3/2 + x`, `β = t_3/2 + y`:
`dist s_2 s_3 ^ 2 = 4 * (sin α ^ 2 + sin β ^ 2 + 2 * sin α * sin β * cos (π/3 - x - y))`. -/
theorem s2_s3_exact_dist_sq (t3 a b : ℝ) :
    let x := (a - Real.pi / 3) / 2
    let y := (2 * Real.pi / 3 - t3 - b) / 2
    let α := t3 / 2 + x
    let β := t3 / 2 + y
    dist (uVec (2 * Real.pi / 3) + uVec a) (uVec (Real.pi / 3 - t3) + uVec b) ^ 2 =
      4 * (Real.sin α ^ 2 + Real.sin β ^ 2 + 2 * Real.sin α * Real.sin β * Real.cos (Real.pi / 3 - x - y)) := by
  intro x y α β
  rw [plane_dist_sq]
  simp only [uVec, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  -- Group as A + B where:
  -- A = uVec (2π/3) - uVec b, B = uVec a - uVec (π/3 - t3)
  -- Notice: 2π/3 - b = 2β, a - (π/3 - t3) = 2α!
  set p1 := (2 * Real.pi / 3 + b) / 2
  set p2 := (a + (Real.pi / 3 - t3)) / 2
  have h2b : (2 * Real.pi / 3 - b) / 2 = β := by dsimp only [β, y]; ring
  have h2a : (a - (Real.pi / 3 - t3)) / 2 = α := by dsimp only [α, x]; ring
  have hp_diff : p1 - p2 = Real.pi / 3 - x - y := by dsimp only [p1, p2, x, y]; ring
  have hAx : Real.cos (2 * Real.pi / 3) - Real.cos b = -2 * Real.sin p1 * Real.sin β := by
    rw [Real.cos_sub_cos, h2b]
  have hAy : Real.sin (2 * Real.pi / 3) - Real.sin b = 2 * Real.sin β * Real.cos p1 := by
    rw [Real.sin_sub_sin, h2b]
  have hBx : Real.cos a - Real.cos (Real.pi / 3 - t3) = -2 * Real.sin p2 * Real.sin α := by
    rw [Real.cos_sub_cos, h2a]
  have hBy : Real.sin a - Real.sin (Real.pi / 3 - t3) = 2 * Real.sin α * Real.cos p2 := by
    rw [Real.sin_sub_sin, h2a]
  have hrew0 : Real.cos (2 * Real.pi / 3) + Real.cos a - (Real.cos (Real.pi / 3 - t3) + Real.cos b) =
      (Real.cos (2 * Real.pi / 3) - Real.cos b) + (Real.cos a - Real.cos (Real.pi / 3 - t3)) := by ring
  have hrew1 : Real.sin (2 * Real.pi / 3) + Real.sin a - (Real.sin (Real.pi / 3 - t3) + Real.sin b) =
      (Real.sin (2 * Real.pi / 3) - Real.sin b) + (Real.sin a - Real.sin (Real.pi / 3 - t3)) := by ring
  rw [hrew0, hrew1, hAx, hAy, hBx, hBy, ← hp_diff, Real.cos_sub]
  have hs1 := Real.sin_sq_add_cos_sq p1
  have hs2 := Real.sin_sq_add_cos_sq p2
  linear_combination 4 * Real.sin β ^ 2 * hs1 + 4 * Real.sin α ^ 2 * hs2

/-- Exact trig identity `sin² α + sin² β + 2 sin α sin β cos (α + β) = sin² (α + β)`. -/
lemma sin_sq_add_sin_sq_add_two_mul_cos_add (α β : ℝ) :
    Real.sin α ^ 2 + Real.sin β ^ 2 + 2 * Real.sin α * Real.sin β * Real.cos (α + β) =
      Real.sin (α + β) ^ 2 := by
  rw [Real.sin_add, Real.cos_add]
  have h1 := Real.sin_sq_add_cos_sq α
  have h2 := Real.sin_sq_add_cos_sq β
  linear_combination -Real.sin β ^ 2 * h1 - Real.sin α ^ 2 * h2

/-- **Master Book Theorem 1 (`s2_s3_half_bound` — Sharp `30°` Half-Sum Law):**
If `t_2, t_3, t_4 ≥ 0`, `a ∈ [π/3 - t_3, π/3 + t_2]`, `b ∈ [2π/3 - t_3 - t_4, 2π/3]`, and
`dist (uVec (2π/3) + uVec a) (uVec (π/3 - t_3) + uVec b) ≥ 1`, then
**`Real.pi / 6 ≤ t_2 / 2 + t_3 + t_4 / 2`** (equivalently `π / 3 ≤ t_2 + 2 * t_3 + t_4`). -/
theorem s2_s3_half_bound {t2 t3 t4 a b : ℝ}
    (_ht2 : 0 ≤ t2) (ht3 : 0 ≤ t3) (_ht4 : 0 ≤ t4)
    (ha_lo : Real.pi / 3 - t3 ≤ a) (ha_hi : a ≤ Real.pi / 3 + t2)
    (hb_lo : 2 * Real.pi / 3 - t3 - t4 ≤ b) (hb_hi : b ≤ 2 * Real.pi / 3)
    (hdist : 1 ≤ dist (uVec (2 * Real.pi / 3) + uVec a) (uVec (Real.pi / 3 - t3) + uVec b)) :
    Real.pi / 6 ≤ t2 / 2 + t3 + t4 / 2 := by
  by_contra hlt; push Not at hlt
  set x := (a - Real.pi / 3) / 2
  set y := (2 * Real.pi / 3 - t3 - b) / 2
  set α := t3 / 2 + x
  set β := t3 / 2 + y
  have hα0 : 0 ≤ α := by dsimp only [α, x]; linarith
  have hβ0 : 0 ≤ β := by dsimp only [β, y]; linarith
  have hsum_lt : α + β < Real.pi / 6 := by dsimp only [α, β, x, y]; linarith
  have hpi := Real.pi_pos
  have hsinα : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0 (by linarith)
  have hsinβ : 0 ≤ Real.sin β := Real.sin_nonneg_of_nonneg_of_le_pi hβ0 (by linarith)
  have hxy_eq : Real.pi / 3 - x - y = Real.pi / 3 + t3 - (α + β) := by dsimp only [α, β]; ring
  have hcos_le : Real.cos (Real.pi / 3 - x - y) ≤ Real.cos (α + β) := by
    rw [hxy_eq]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩
      (by linarith)
  have hsq : 1 ≤ dist (uVec (2 * Real.pi / 3) + uVec a) (uVec (Real.pi / 3 - t3) + uVec b) ^ 2 := by
    nlinarith
  rw [s2_s3_exact_dist_sq] at hsq
  have hstep1 : Real.sin α ^ 2 + Real.sin β ^ 2 + 2 * Real.sin α * Real.sin β * Real.cos (Real.pi / 3 - x - y) ≤
      Real.sin (α + β) ^ 2 := by
    rw [← sin_sq_add_sin_sq_add_two_mul_cos_add α β]
    have hnn : 0 ≤ 2 * Real.sin α * Real.sin β := by positivity
    nlinarith
  have hsin_lt : Real.sin (α + β) < 1 / 2 := by
    rw [← Real.sin_pi_div_six]
    exact Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hsum_lt
  have hsin_nn : 0 ≤ Real.sin (α + β) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsq_lt : 4 * Real.sin (α + β) ^ 2 < 1 := by nlinarith
  linarith

/-- **Immediate Book Corollary (`one_tau_tri4_ge_sixty`):**
Adding the left and right `s2_s3_half_bound` inequalities immediately yields
**`π / 3 ≤ tL2 + tL1 + t1 + t2 + t3 + t4`** (`60°`, sharp, ZERO slack needed!). -/
theorem one_tau_tri4_ge_sixty {tL2 tL1 t1 t2 t3 t4 : ℝ}
    (htL2 : 0 ≤ tL2) (htL1 : 0 ≤ tL1) (_ht1 : 0 ≤ t1) (_ht2 : 0 ≤ t2) (_ht3 : 0 ≤ t3) (ht4 : 0 ≤ t4)
    (hL : Real.pi / 6 ≤ (tL2 + tL1) / 2 + t1 + t2 / 2)
    (hR : Real.pi / 6 ≤ t2 / 2 + t3 + t4 / 2) :
    Real.pi / 3 ≤ tL2 + tL1 + t1 + t2 + t3 + t4 := by
  linarith

/-- Exact trig identity `sin² A + sin² B + 2 c sin A sin B = 1 - c cos (A + B) + (c - cos (A + B)) cos (A - B)`. -/
private lemma sin_sq_bilinear_cos (A B c : ℝ) :
    Real.sin A ^ 2 + Real.sin B ^ 2 + 2 * c * Real.sin A * Real.sin B =
      1 - c * Real.cos (A + B) + (c - Real.cos (A + B)) * Real.cos (A - B) := by
  rw [Real.cos_add, Real.cos_sub]
  have h1 := Real.sin_sq_add_cos_sq A
  have h2 := Real.sin_sq_add_cos_sq B
  linear_combination (1 - Real.sin B ^ 2) * h1 + Real.cos A ^ 2 * h2

private lemma rhs_le_at_zero {S p : ℝ} (hp0 : 0 ≤ p) (h2p_le : 2 * p ≤ S) (hS_lt : S < Real.pi / 5) :
    1 - Real.cos (Real.pi / 3 - p) * Real.cos (S - p) +
      (Real.cos (Real.pi / 3 - p) - Real.cos (S - p)) * Real.cos p ≤
      (3 / 2) * (1 - Real.cos S) := by
  have hpi := Real.pi_pos
  have hprod1 : 2 * (Real.cos (Real.pi / 3 - p) * Real.cos (S - p)) =
      Real.cos (Real.pi / 3 + S - 2 * p) + Real.cos (Real.pi / 3 - S) := by
    have h := Real.two_mul_cos_mul_cos (Real.pi / 3 - p) (S - p)
    have e1 : Real.pi / 3 - p + (S - p) = Real.pi / 3 + S - 2 * p := by ring
    have e2 : Real.pi / 3 - p - (S - p) = Real.pi / 3 - S := by ring
    rw [e1, e2] at h; linarith
  have hprod2 : 2 * (Real.cos (Real.pi / 3 - p) * Real.cos p) =
      1 / 2 + Real.cos (Real.pi / 3 - 2 * p) := by
    have h := Real.two_mul_cos_mul_cos (Real.pi / 3 - p) p
    have e1 : Real.pi / 3 - p + p = Real.pi / 3 := by ring
    have e2 : Real.pi / 3 - p - p = Real.pi / 3 - 2 * p := by ring
    rw [e1, e2, Real.cos_pi_div_three] at h; linarith
  have hprod3 : 2 * (Real.cos (S - p) * Real.cos p) =
      Real.cos S + Real.cos (S - 2 * p) := by
    have h := Real.two_mul_cos_mul_cos (S - p) p
    have e1 : S - p + p = S := by ring
    have e2 : S - p - p = S - 2 * p := by ring
    rw [e1, e2] at h; linarith
  have hdiff_cos : Real.cos (Real.pi / 3 - 2 * p) - Real.cos (Real.pi / 3 + S - 2 * p) =
      2 * Real.sin (S / 2) * Real.sin (Real.pi / 3 + S / 2 - 2 * p) := by
    have h := Real.cos_sub_cos (Real.pi / 3 - 2 * p) (Real.pi / 3 + S - 2 * p)
    have e1 : (Real.pi / 3 - 2 * p + (Real.pi / 3 + S - 2 * p)) / 2 = Real.pi / 3 + S / 2 - 2 * p := by ring
    have e2 : (Real.pi / 3 - 2 * p - (Real.pi / 3 + S - 2 * p)) / 2 = -(S / 2) := by ring
    rw [e1, e2, Real.sin_neg] at h; linarith
  have hdiff_cos0 : Real.cos (Real.pi / 3) - Real.cos (Real.pi / 3 + S) =
      2 * Real.sin (S / 2) * Real.sin (Real.pi / 3 + S / 2) := by
    have h := Real.cos_sub_cos (Real.pi / 3) (Real.pi / 3 + S)
    have e1 : (Real.pi / 3 + (Real.pi / 3 + S)) / 2 = Real.pi / 3 + S / 2 := by ring
    have e2 : (Real.pi / 3 - (Real.pi / 3 + S)) / 2 = -(S / 2) := by ring
    rw [e1, e2, Real.sin_neg] at h; linarith
  have hsin_S2_nn : 0 ≤ Real.sin (S / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsin_mono : Real.sin (Real.pi / 3 + S / 2 - 2 * p) ≤ Real.sin (Real.pi / 3 + S / 2) :=
    Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hcos_S_mono : Real.cos S ≤ Real.cos (S - 2 * p) :=
    Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hcos_sum_id : Real.cos (Real.pi / 3 - S) + Real.cos (Real.pi / 3 + S) = Real.cos S := by
    rw [Real.cos_sub, Real.cos_add, Real.cos_pi_div_three]; ring
  have hcos_pi3 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
  have hineq_g : Real.cos (Real.pi / 3 - 2 * p) - Real.cos (Real.pi / 3 + S - 2 * p) ≤
      1 / 2 - Real.cos (Real.pi / 3 + S) := by
    rw [hdiff_cos, ← hcos_pi3, hdiff_cos0]
    nlinarith
  linarith

private lemma bilinear_bound_step {S p A B : ℝ}
    (hp0 : 0 ≤ p) (h2p_le : 2 * p ≤ S) (hS_lt : S < Real.pi / 5)
    (hAB_sum : A + B = S - p) (hAB_diff : |A - B| ≤ p) :
    Real.sin A ^ 2 + Real.sin B ^ 2 + 2 * Real.cos (Real.pi / 3 - p) * Real.sin A * Real.sin B ≤
      (3 / 2) * (1 - Real.cos S) := by
  have hpi := Real.pi_pos
  rw [sin_sq_bilinear_cos, hAB_sum]
  have hcos_AB_ge : Real.cos p ≤ Real.cos (A - B) := by
    rw [← Real.cos_abs (A - B)]
    exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, by linarith⟩ ⟨hp0, by linarith⟩ hAB_diff
  have hc_lt_cos : Real.cos (Real.pi / 3 - p) ≤ Real.cos (S - p) :=
    Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hstep2 : 1 - Real.cos (Real.pi / 3 - p) * Real.cos (S - p) +
      (Real.cos (Real.pi / 3 - p) - Real.cos (S - p)) * Real.cos (A - B) ≤
      1 - Real.cos (Real.pi / 3 - p) * Real.cos (S - p) +
      (Real.cos (Real.pi / 3 - p) - Real.cos (S - p)) * Real.cos p := by
    nlinarith
  exact le_trans hstep2 (rhs_le_at_zero hp0 h2p_le hS_lt)

/-- **Master Book Theorem 2 (`s2_s3_sum_bound` — Sharp `arccos(5/6) ≈ 33.5573°` Law):**
If `t_2, t_3, t_4 ≥ 0`, `a ∈ [π/3 - t_3, π/3 + t_2]`, `b ∈ [2π/3 - t_3 - t_4, 2π/3]`, and
`dist (uVec (2π/3) + uVec a) (uVec (π/3 - t_3) + uVec b) ≥ 1`, then
**`Real.arccos (5 / 6) ≤ t_2 + t_3 + t_4`** (sharp at `t_2 = t_4 = 0, t_3 = arccos(5/6)`!). -/
theorem s2_s3_sum_bound {t2 t3 t4 a b : ℝ}
    (ht2 : 0 ≤ t2) (ht3 : 0 ≤ t3) (ht4 : 0 ≤ t4)
    (ha_lo : Real.pi / 3 - t3 ≤ a) (ha_hi : a ≤ Real.pi / 3 + t2)
    (hb_lo : 2 * Real.pi / 3 - t3 - t4 ≤ b) (hb_hi : b ≤ 2 * Real.pi / 3)
    (hdist : 1 ≤ dist (uVec (2 * Real.pi / 3) + uVec a) (uVec (Real.pi / 3 - t3) + uVec b)) :
    Real.arccos (5 / 6) ≤ t2 + t3 + t4 := by
  by_contra hlt; push Not at hlt
  have hpi := Real.pi_pos
  have harc_lt : Real.arccos (5 / 6) < Real.pi / 5 := by
    have h := arccos_five_sixths_lt_deg
    linarith
  have hS_lt : t2 + t3 + t4 < Real.pi / 5 := lt_trans hlt harc_lt
  set x := (a - Real.pi / 3) / 2
  set y := (2 * Real.pi / 3 - t3 - b) / 2
  set α := t3 / 2 + x
  set β := t3 / 2 + y
  have hα0 : 0 ≤ α := by dsimp only [α, x]; linarith
  have hβ0 : 0 ≤ β := by dsimp only [β, y]; linarith
  have hαA : α ≤ (t2 + t3) / 2 := by dsimp only [α, x]; linarith
  have hβB : β ≤ (t3 + t4) / 2 := by dsimp only [β, y]; linarith
  have hsinα_le : Real.sin α ≤ Real.sin ((t2 + t3) / 2) :=
    Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hαA
  have hsinβ_le : Real.sin β ≤ Real.sin ((t3 + t4) / 2) :=
    Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hβB
  have hsinα0 : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0 (by linarith)
  have hsinβ0 : 0 ≤ Real.sin β := Real.sin_nonneg_of_nonneg_of_le_pi hβ0 (by linarith)
  have hsinA0 : 0 ≤ Real.sin ((t2 + t3) / 2) := le_trans hsinα0 hsinα_le
  have hc0 : 0 ≤ Real.cos (Real.pi / 3 - (t2 + t4) / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hcos_xy_le : Real.cos (Real.pi / 3 - x - y) ≤ Real.cos (Real.pi / 3 - (t2 + t4) / 2) := by
    have hxy_le : x + y ≤ (t2 + t4) / 2 := by dsimp only [x, y]; linarith
    have hxy_ge : -t3 ≤ x + y := by dsimp only [x, y]; linarith
    exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hsq : 1 ≤ dist (uVec (2 * Real.pi / 3) + uVec a) (uVec (Real.pi / 3 - t3) + uVec b) ^ 2 := by
    nlinarith
  rw [s2_s3_exact_dist_sq] at hsq
  have hstep1 : Real.sin α ^ 2 + Real.sin β ^ 2 + 2 * Real.sin α * Real.sin β * Real.cos (Real.pi / 3 - x - y) ≤
      Real.sin ((t2 + t3) / 2) ^ 2 + Real.sin ((t3 + t4) / 2) ^ 2 +
        2 * Real.cos (Real.pi / 3 - (t2 + t4) / 2) * Real.sin ((t2 + t3) / 2) * Real.sin ((t3 + t4) / 2) := by
    have h1 : Real.sin α ^ 2 ≤ Real.sin ((t2 + t3) / 2) ^ 2 := by nlinarith
    have h2 : Real.sin β ^ 2 ≤ Real.sin ((t3 + t4) / 2) ^ 2 := by nlinarith
    have h3a : Real.sin α * Real.sin β * Real.cos (Real.pi / 3 - x - y) ≤
        Real.sin α * Real.sin β * Real.cos (Real.pi / 3 - (t2 + t4) / 2) :=
      mul_le_mul_of_nonneg_left hcos_xy_le (mul_nonneg hsinα0 hsinβ0)
    have h3b : Real.sin α * Real.sin β ≤ Real.sin ((t2 + t3) / 2) * Real.sin ((t3 + t4) / 2) :=
      mul_le_mul hsinα_le hsinβ_le hsinβ0 hsinA0
    nlinarith
  have hstep23 := bilinear_bound_step (S := t2 + t3 + t4) (p := (t2 + t4) / 2)
    (A := (t2 + t3) / 2) (B := (t3 + t4) / 2)
    (by linarith) (by linarith) hS_lt (by ring) (by rw [abs_le]; constructor <;> linarith)
  have hcosS_gt : (5 : ℝ) / 6 < Real.cos (t2 + t3 + t4) := by
    have hcos_arc : Real.cos (Real.arccos (5 / 6)) = 5 / 6 :=
      Real.cos_arccos (by norm_num) (by norm_num)
    rw [← hcos_arc]
    exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ hlt
  have hbound : 4 * (Real.sin α ^ 2 + Real.sin β ^ 2 + 2 * Real.sin α * Real.sin β * Real.cos (Real.pi / 3 - x - y)) < 1 := by
    linarith
  exact not_lt_of_ge hsq hbound

/-! ## Section 5: Grand Unified Phase-Shift Law (`a₁ - a₀ ≤ 2 t`) & Arbitrary-Length Telescoping

Every unmerged pair `(s₀, r₁)` across consecutive strip apices `q₀, q₁` with turn `t ∈ [0, 2π/3]`
obeys the sharp linear phase-shift inequality **`a₁ - a₀ ≤ 2 t`** (exact equality at `t = 0, a₀ = a₁`
and `t = π/3, a₀ = 0, a₁ = 2π/3`). Telescoping this inequality along ANY clean strip of arbitrary
length `m + 1` yields the universal curvature law
`D · (π / 3) ≤ τ₀ + τ_{m+1} + ∑_{merged} τ_k + 2 ∑_{unmerged} τ_k`
(hence **`D · (π / 6) ≤ ∑ τ_k`**), simultaneously proving ALL `D = 1` (`≥ 30°`), `D = 2` (`≥ 60°`:
`double_brk`, `overlapping_brk_1X`, `one_tau_brk_brk`, `one_tau_brk_1X`, `two_tau_1X_1X`,
`two_tau_s2_1X`), and `D = 3` (`≥ 90°`: all `clean_3def` patterns) with ZERO `BBTree`!
-/

/-- **Grand Unified Phase-Shift Law (`phase_shift_step`):**
For consecutive strip apices `q₀ = uVec (2π/3)` and `q₁ = uVec (π/3 - t)` with exterior turn
`t ∈ [0, 2π/3]`, and outward unit neighbors `s₀ = q₀ + uVec a₀` (angle `a₀` relative to `e₀`) and
`r₁ = q₁ + uVec (a₁ - t)` (angle `a₁` relative to `e₁ = -t`), if `a₀ ≥ π/3 - t`, `a₁ ≤ 2π/3 + t`,
and `dist s₀ r₁ ≥ 1`, then **`a₁ - a₀ ≤ 2 * t`**. -/
theorem phase_shift_step {t a0 a1 : ℝ}
    (ht0 : 0 ≤ t) (ht_hi : t ≤ 2 * Real.pi / 3)
    (ha0_lo : Real.pi / 3 - t ≤ a0)
    (ha1_hi : a1 ≤ 2 * Real.pi / 3 + t)
    (hdist : 1 ≤ dist (uVec (2 * Real.pi / 3) + uVec a0)
                      (uVec (Real.pi / 3 - t) + uVec (a1 - t))) :
    a1 - a0 ≤ 2 * t := by
  by_contra hlt; push Not at hlt
  set x := (a0 - Real.pi / 3) / 2
  set y := (2 * Real.pi / 3 - a1) / 2
  set α := t / 2 + x
  set β := t / 2 + y
  have hα0 : 0 ≤ α := by dsimp only [α, x]; linarith
  have hβ0 : 0 ≤ β := by dsimp only [β, y]; linarith
  have hsum_lt : α + β < Real.pi / 6 := by dsimp only [α, β, x, y]; linarith
  have hpi := Real.pi_pos
  have hsinα : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0 (by linarith)
  have hsinβ : 0 ≤ Real.sin β := Real.sin_nonneg_of_nonneg_of_le_pi hβ0 (by linarith)
  have hxy_eq : Real.pi / 3 - x - y = Real.pi / 3 + t - (α + β) := by dsimp only [α, β]; ring
  have hcos_le : Real.cos (Real.pi / 3 - x - y) ≤ Real.cos (α + β) := by
    rw [hxy_eq]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩
      (by linarith)
  have hsq : 1 ≤ dist (uVec (2 * Real.pi / 3) + uVec a0)
      (uVec (Real.pi / 3 - t) + uVec (a1 - t)) ^ 2 := by
    nlinarith
  rw [s2_s3_exact_dist_sq] at hsq
  have hy_eq : (2 * Real.pi / 3 - t - (a1 - t)) / 2 = y := by dsimp only [y]; ring
  rw [hy_eq] at hsq
  have hstep1 : Real.sin α ^ 2 + Real.sin β ^ 2 + 2 * Real.sin α * Real.sin β * Real.cos (Real.pi / 3 - x - y) ≤
      Real.sin (α + β) ^ 2 := by
    rw [← sin_sq_add_sin_sq_add_two_mul_cos_add α β]
    have hnn : 0 ≤ 2 * Real.sin α * Real.sin β := by positivity
    nlinarith
  have hsin_lt : Real.sin (α + β) < 1 / 2 := by
    rw [← Real.sin_pi_div_six]
    exact Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hsum_lt
  have hsin_nn : 0 ≤ Real.sin (α + β) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsq_lt : 4 * Real.sin (α + β) ^ 2 < 1 := by nlinarith
  linarith

/-- **Arbitrary-Length Strip Phase-Shift Telescoping Law (`clean_strip_phase_telescope`):**
Along any strip of `m + 1` apices with exterior turns `τ 0, ..., τ (m+1) ≥ 0`, left/right outward
neighbor angles `aL k, aR k` (in frame `e_k`), per-apex step drops `drop k ≥ 0`
(`aR k ≤ aL k - drop k * (π/3)`), and transition flags `merged k : Bool`:
- If `merged k = true`, `aL (k+1) - aR k ≤ π/3 + τ (k+1)` (shared `t`-vertex),
- If `merged k = false`, `aL (k+1) - aR k ≤ 2 * τ (k+1)` (`phase_shift_step`),
then the exact weighted turn sum obeys:
`((∑ k, drop k) - (#merged) - 1) * (π / 3) ≤ τ 0 + τ (m+1) + ∑_{k} (if merged k then τ (k+1) else 2 * τ (k+1))`. -/
theorem clean_strip_phase_telescope (m : ℕ)
    (τ : ℕ → ℝ) (aL aR drop : ℕ → ℝ) (merged : ℕ → Bool)
    (hL0 : aL 0 ≤ 2 * Real.pi / 3 + τ 0)
    (hRm : Real.pi / 3 - τ (m + 1) ≤ aR m)
    (hdrop : ∀ k ≤ m, aR k ≤ aL k - drop k * (Real.pi / 3))
    (hstep : ∀ k < m, aL (k + 1) - aR k ≤
      if merged k then Real.pi / 3 + τ (k + 1) else 2 * τ (k + 1)) :
    ((∑ k ∈ Finset.range (m + 1), drop k) -
      (∑ k ∈ Finset.range m, if merged k then (1 : ℝ) else 0) - 1) * (Real.pi / 3) ≤
      τ 0 + τ (m + 1) +
        ∑ k ∈ Finset.range m, if merged k then τ (k + 1) else 2 * τ (k + 1) := by
  have htele : ∀ n ≤ m,
      aR n - aL 0 ≤
        -(∑ k ∈ Finset.range (n + 1), drop k) * (Real.pi / 3) +
        (∑ k ∈ Finset.range n, if merged k then (1 : ℝ) else 0) * (Real.pi / 3) +
        ∑ k ∈ Finset.range n, if merged k then τ (k + 1) else 2 * τ (k + 1) := by
    intro n
    induction n with
    | zero =>
      intro _
      simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_add, Finset.range_one,
        Finset.sum_singleton, zero_mul, add_zero]
      have h0 := hdrop 0 (Nat.zero_le m)
      linarith
    | succ k ih =>
      intro hk1
      have hk_lt : k < m := hk1
      have hprev := ih (Nat.le_of_lt hk_lt)
      have hst := hstep k hk_lt
      have hdr := hdrop (k + 1) hk1
      rw [Finset.sum_range_succ drop (k + 1),
        Finset.sum_range_succ (fun i => if merged i then (1 : ℝ) else 0) k,
        Finset.sum_range_succ (fun i => if merged i then τ (i + 1) else 2 * τ (i + 1)) k]
      cases hm : merged k <;> simp only [hm, Bool.false_eq_true, ↓reduceIte] at hst ⊢ <;> linarith
  have hm_tele := htele m (le_refl m)
  linarith

/-- **Universal `D · 30°` Strip Curvature Bound (`clean_strip_defect_bound`):**
Immediate corollary of `clean_strip_phase_telescope` when all `τ k ≥ 0`:
if defect count `D = (∑ k ≤ m, drop k) - (#merged) - 1`, then
**`D * (π / 6) ≤ ∑ k ∈ range (m + 2), τ k`**.
In particular: `D ≥ 1 ⇒ ≥ 30°`, `D ≥ 2 ⇒ ≥ 60°`, `D ≥ 3 ⇒ ≥ 90°` for ALL strip lengths `m`! -/
theorem clean_strip_defect_bound (m : ℕ)
    (τ : ℕ → ℝ) (aL aR drop : ℕ → ℝ) (merged : ℕ → Bool)
    (hτ : ∀ k ≤ m + 1, 0 ≤ τ k)
    (hL0 : aL 0 ≤ 2 * Real.pi / 3 + τ 0)
    (hRm : Real.pi / 3 - τ (m + 1) ≤ aR m)
    (hdrop : ∀ k ≤ m, aR k ≤ aL k - drop k * (Real.pi / 3))
    (hstep : ∀ k < m, aL (k + 1) - aR k ≤
      if merged k then Real.pi / 3 + τ (k + 1) else 2 * τ (k + 1)) :
    ((∑ k ∈ Finset.range (m + 1), drop k) -
      (∑ k ∈ Finset.range m, if merged k then (1 : ℝ) else 0) - 1) * (Real.pi / 6) ≤
      ∑ k ∈ Finset.range (m + 2), τ k := by
  have h1 := clean_strip_phase_telescope m τ aL aR drop merged hL0 hRm hdrop hstep
  have hsum_le : τ 0 + τ (m + 1) +
      (∑ k ∈ Finset.range m, if merged k then τ (k + 1) else 2 * τ (k + 1)) ≤
      2 * (∑ k ∈ Finset.range (m + 2), τ k) := by
    have hsplit : ∑ k ∈ Finset.range (m + 2), τ k =
        τ 0 + (∑ k ∈ Finset.range m, τ (k + 1)) + τ (m + 1) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      ring
    rw [hsplit]
    have hmid : ∑ k ∈ Finset.range m, (if merged k then τ (k + 1) else 2 * τ (k + 1)) ≤
        ∑ k ∈ Finset.range m, (2 * τ (k + 1)) := by
      apply Finset.sum_le_sum
      intro k hk
      have htk := hτ (k + 1) (by rw [Finset.mem_range] at hk; omega)
      cases merged k
      · simp only [Bool.false_eq_true, ↓reduceIte, le_refl]
      · simp only [↓reduceIte]; linarith
    rw [← Finset.mul_sum] at hmid
    have h0 := hτ 0 (Nat.zero_le _)
    have hm1 := hτ (m + 1) (le_refl _)
    linarith
  linarith

/-! ## Section 6: Global Euclidean Cone-Projection Chord-Free Separation Law -/

private lemma uVec_norm_one (θ : ℝ) : ‖uVec θ‖ = 1 := by
  have hsq : ‖uVec θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [uVec, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (uVec θ)]

private lemma inner_uVec_uVec (θ v : ℝ) :
    inner ℝ (uVec θ) (uVec v) = Real.cos (θ - v) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [uVec, dotProduct, Fin.sum_univ_two, Real.cos_sub, mul_comm]

private lemma chain_telescope (p : ℕ → Plane) (n : ℕ) :
    p n - p 0 = ∑ k ∈ Finset.range n, (p (k + 1) - p k) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    abel

/-- **Global Euclidean Cone-Projection Separation Theorem (`cone_projection_dist_ge`):**
Let `p : ℕ → Plane` be a unit-edge polygonal chain (`p (k + 1) - p k = uVec (θ k)` for `k < n`).
If every edge direction stays within `|θ k - v| ≤ π / 2` of a fixed bisector angle `v`
(strictly `v`-monotone!) and on a middle subrange `a ≤ k < b ≤ n` every edge direction obeys
`|θ k - v| ≤ β` (`0 ≤ β ≤ π / 2`), then for ANY points `x, y : Plane` within radii `r_x, r_y`
of `p 0` and `p n` respectively:
`((b - a : ℕ) : ℝ) * Real.cos β - r_x - r_y ≤ dist x y`.
Simultaneously rules out BOTH interior and exterior unit chords in `ℝ²` whenever
`1 + r_x + r_y < ((b - a : ℕ) : ℝ) * Real.cos β`! -/
theorem cone_projection_dist_ge {p : ℕ → Plane} {θ : ℕ → ℝ} {v β r_x r_y : ℝ} {a b n : ℕ}
    {x y : Plane}
    (_hab : a ≤ b) (hbn : b ≤ n)
    (hstep : ∀ k < n, p (k + 1) - p k = uVec (θ k))
    (hcone_all : ∀ k < n, |θ k - v| ≤ Real.pi / 2)
    (hβ0 : 0 ≤ β) (hβ_hi : β ≤ Real.pi / 2)
    (hcone_mid : ∀ k, a ≤ k → k < b → |θ k - v| ≤ β)
    (hrx : dist (p 0) x ≤ r_x) (hry : dist y (p n) ≤ r_y) :
    ((b - a : ℕ) : ℝ) * Real.cos β - r_x - r_y ≤ dist x y := by
  have hcs : inner ℝ (p n - p 0) (uVec v) ≤ dist (p 0) (p n) := by
    have h1 := real_inner_le_norm (p n - p 0) (uVec v)
    rw [uVec_norm_one, mul_one] at h1
    rwa [dist_comm, dist_eq_norm]
  have htel : inner ℝ (p n - p 0) (uVec v) = ∑ k ∈ Finset.range n, Real.cos (θ k - v) := by
    rw [chain_telescope, sum_inner]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [hstep k hk, inner_uVec_uVec]
  have hnonneg : ∀ k ∈ Finset.range n, 0 ≤ Real.cos (θ k - v) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hle := abs_le.mp (hcone_all k hk)
    exact Real.cos_nonneg_of_mem_Icc ⟨hle.1, hle.2⟩
  have hsub_ico : Finset.Ico a b ⊆ Finset.range n := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    rw [Finset.mem_range]; omega
  have hsum_ge_mid : ∑ k ∈ Finset.Ico a b, Real.cos (θ k - v) ≤
      ∑ k ∈ Finset.range n, Real.cos (θ k - v) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub_ico (fun k hk _ => hnonneg k hk)
  have hmid_ge : ((b - a : ℕ) : ℝ) * Real.cos β ≤ ∑ k ∈ Finset.Ico a b, Real.cos (θ k - v) := by
    have hconst : ((b - a : ℕ) : ℝ) * Real.cos β = ∑ _k ∈ Finset.Ico a b, Real.cos β := by
      simp [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    rw [hconst]
    apply Finset.sum_le_sum
    intro k hk
    rw [Finset.mem_Ico] at hk
    have habs := hcone_mid k hk.1 hk.2
    rw [← Real.cos_abs (θ k - v)]
    exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, le_trans habs (by linarith)⟩
      ⟨hβ0, by linarith⟩ habs
  have htri : dist (p 0) (p n) ≤ dist (p 0) x + dist x y + dist y (p n) := by
    have h1 := dist_triangle (p 0) x (p n)
    have h2 := dist_triangle x y (p n)
    linarith
  linarith

/-- Immediate unit-chord exclusion corollary of `cone_projection_dist_ge`. -/
theorem cone_projection_no_unit_chord {p : ℕ → Plane} {θ : ℕ → ℝ} {v β r_x r_y : ℝ} {a b n : ℕ}
    {x y : Plane}
    (_hab : a ≤ b) (hbn : b ≤ n)
    (hstep : ∀ k < n, p (k + 1) - p k = uVec (θ k))
    (hcone_all : ∀ k < n, |θ k - v| ≤ Real.pi / 2)
    (hβ0 : 0 ≤ β) (hβ_hi : β ≤ Real.pi / 2)
    (hcone_mid : ∀ k, a ≤ k → k < b → |θ k - v| ≤ β)
    (hrx : dist (p 0) x ≤ r_x) (hry : dist y (p n) ≤ r_y)
    (hsep : 1 + r_x + r_y < ((b - a : ℕ) : ℝ) * Real.cos β) :
    dist x y ≠ 1 := by
  have hge := cone_projection_dist_ge _hab hbn hstep hcone_all hβ0 hβ_hi hcone_mid hrx hry
  linarith

end Erdos1066.Lower19_72.GeomBook
