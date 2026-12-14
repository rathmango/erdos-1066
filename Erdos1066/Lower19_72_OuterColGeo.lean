module

public import Erdos1066.Lower19_72_OuterClose
public import Erdos1066.Lower19_72_GeomBook

@[expose] public section

/-!
# Local Frame Coordinates, Upper-Sector Bounds, & Phase Telescoping on `OuterBoundary M.X`

Zero-`sorry`, zero-`native_decide` Euclidean bridge connecting `OuterBoundary M.X`
(`OuterChord.walkAngle_edge_eq`, `OuterStripGeo.tri_deg4_apex_geometry`, `OuterStripStep`)
directly into the closed-form curvature laws of `GeomBook`:

1. **`qInt_eq_add_uVec_left` & `qInt_eq_add_uVec_right`:**
   Whenever `p₁ - p₀ = uVec θ`, `qInt p₀ p₁ = p₀ + uVec (θ + π/3) = p₁ + uVec (θ + 2π/3)`.
2. **`dist_rot_inv_strip`:**
   Exact translation + rotation invariance:
   `dist (p + uVec (θ + 2π/3) + uVec (θ + a)) (p + uVec (θ + π/3 - t) + uVec (θ + b)) = dist (uVec (2π/3) + uVec a) (uVec (π/3 - t) + uVec b)`.
3. **`apex_upper_sector_bounds` & `upper_angle_sep_pi_div_three`:**
   Every upper unit neighbor `u = q_k + uVec (θ_k + a)` (`a ∈ (-π/3, 4π/3)`) of apex `q_k`
   between degree-4 triangular corners with exterior turns `τ_{k-1}, τ_k ∈ [0, 2π/3]` obeys
   `π/3 - τ_k ≤ a ≤ 2π/3 + τ_{k-1}`, and distinct upper neighbors are separated by `≥ π/3`
   (immediately proving `π/3 ≤ τ_{k-1} + τ_k` for column state `"3"`!).
4. **`outer_phase_shift_unmerged`, `outer_phase_shift_merged`, & `clean_strip_defect_bound_exact`:**
   Lifts `GeomBook.phase_shift_step` and `GeomBook.s2_s3_sum_bound` directly into the boundary
   frame `θ_k = walkAngle` (where `θ_{k+1} = θ_k - τ_k`), proving the exact arbitrary-length
   defect-to-curvature bound `D * (π/6) ≤ τ 0 / 2 + (∑ k ∈ Icc 1 m, τ k) + τ (m+1) / 2 ≤ ∑ τ`
   and the sharp `arccos(5/6) ≤ τ_L + τ_mid + τ_R` (`> 33.55°`) junction law!
-/

namespace Erdos1066.Lower19_72.OuterColGeo

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.GeomBook
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.OuterDecomp
open Erdos1066.Lower19_72.OuterChord

/-! ## Section 1: Exact `uVec` Identities for `qInt` & Strip Rotation Invariance -/

lemma rot60_uVec (θ : ℝ) : rot60 (uVec θ) = uVec (θ + Real.pi / 3) := by
  ext c; fin_cases c
  · simp [rot60, uVec, Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
  · simp [rot60, uVec, Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring

lemma uVec_add_two_pi_div_three (θ : ℝ) :
    uVec (θ + Real.pi / 3) - uVec θ = uVec (θ + 2 * Real.pi / 3) := by
  have h1 : θ + 2 * Real.pi / 3 = (θ + Real.pi / 3) + Real.pi / 3 := by ring
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext c; fin_cases c
  · simp [uVec, h1, Real.cos_add, Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
    linear_combination (Real.cos θ / 4) * h3
  · simp [uVec, h1, Real.cos_add, Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
    linear_combination (Real.sin θ / 4) * h3

/-- If `p₁ - p₀ = uVec θ`, then `qInt p₀ p₁ = p₀ + uVec (θ + π/3)`. -/
theorem qInt_eq_add_uVec_left {p₀ p₁ : Plane} {θ : ℝ} (h : p₁ - p₀ = uVec θ) :
    qInt p₀ p₁ = p₀ + uVec (θ + Real.pi / 3) := by
  unfold qInt; rw [h, rot60_uVec]

/-- If `p₁ - p₀ = uVec θ`, then `qInt p₀ p₁ = p₁ + uVec (θ + 2π/3)`. -/
theorem qInt_eq_add_uVec_right {p₀ p₁ : Plane} {θ : ℝ} (h : p₁ - p₀ = uVec θ) :
    qInt p₀ p₁ = p₁ + uVec (θ + 2 * Real.pi / 3) := by
  rw [qInt_eq_add_uVec_left h, ← uVec_add_two_pi_div_three θ]
  have hp : p₁ = p₀ + uVec θ := by
    have := congrArg (fun z => z + p₀) h
    simpa [sub_add_cancel, add_comm] using this
  rw [hp]; abel

/-- Translation + rotation invariance of distances between two unit-circle points around `p`. -/
theorem dist_rot_inv_two_uVec (p : Plane) (θ α₁ a₁ α₂ a₂ : ℝ) :
    dist (p + uVec (θ + α₁) + uVec (θ + a₁)) (p + uVec (θ + α₂) + uVec (θ + a₂)) =
      dist (uVec α₁ + uVec a₁) (uVec α₂ + uVec a₂) := by
  have hsq : dist (p + uVec (θ + α₁) + uVec (θ + a₁)) (p + uVec (θ + α₂) + uVec (θ + a₂)) ^ 2 =
      dist (uVec α₁ + uVec a₁) (uVec α₂ + uVec a₂) ^ 2 := by
    rw [plane_dist_sq, plane_dist_sq]
    simp only [uVec, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.cos_add, Real.sin_add]
    set dx := (Real.cos α₁ + Real.cos a₁) - (Real.cos α₂ + Real.cos a₂)
    set dy := (Real.sin α₁ + Real.sin a₁) - (Real.sin α₂ + Real.sin a₂)
    have h0 : p 0 + (Real.cos θ * Real.cos α₁ - Real.sin θ * Real.sin α₁) +
        (Real.cos θ * Real.cos a₁ - Real.sin θ * Real.sin a₁) -
        (p 0 + (Real.cos θ * Real.cos α₂ - Real.sin θ * Real.sin α₂) +
          (Real.cos θ * Real.cos a₂ - Real.sin θ * Real.sin a₂)) =
        Real.cos θ * dx - Real.sin θ * dy := by dsimp only [dx, dy]; ring
    have h1 : p 1 + (Real.sin θ * Real.cos α₁ + Real.cos θ * Real.sin α₁) +
        (Real.sin θ * Real.cos a₁ + Real.cos θ * Real.sin a₁) -
        (p 1 + (Real.sin θ * Real.cos α₂ + Real.cos θ * Real.sin α₂) +
          (Real.sin θ * Real.cos a₂ + Real.cos θ * Real.sin a₂)) =
        Real.sin θ * dx + Real.cos θ * dy := by dsimp only [dx, dy]; ring
    rw [h0, h1]
    have hsc := Real.sin_sq_add_cos_sq θ
    have hd : (Real.cos α₁ + Real.cos a₁ - (Real.cos α₂ + Real.cos a₂)) ^ 2 +
        (Real.sin α₁ + Real.sin a₁ - (Real.sin α₂ + Real.sin a₂)) ^ 2 = dx ^ 2 + dy ^ 2 := by
      dsimp only [dx, dy]
    rw [hd]
    linear_combination (dx ^ 2 + dy ^ 2) * hsc
  nlinarith [dist_nonneg (x := p + uVec (θ + α₁) + uVec (θ + a₁)) (y := p + uVec (θ + α₂) + uVec (θ + a₂)),
             dist_nonneg (x := uVec α₁ + uVec a₁) (y := uVec α₂ + uVec a₂)]

/-- Representation of ANY unit vector `u - q` (`dist q u = 1`) as `u = q + uVec (θ + a)` with
local angle `a ∈ [-π/2, 3π/2)`. -/
theorem exists_local_uVec_angle {q u : Plane} (θ : ℝ) (hd : dist q u = 1) :
    ∃ a : ℝ, -Real.pi / 2 ≤ a ∧ a < 3 * Real.pi / 2 ∧ u = q + uVec (θ + a) := by
  set dx := u 0 - q 0
  set dy := u 1 - q 1
  have hsq : dx ^ 2 + dy ^ 2 = 1 := by
    have := plane_dist_sq u q; rw [dist_comm, hd] at this; dsimp only [dx, dy]; linarith
  -- Rotate `(dx, dy)` by `-θ` to get `(rx, ry)` on `S¹`:
  set rx := Real.cos θ * dx + Real.sin θ * dy
  set ry := -Real.sin θ * dx + Real.cos θ * dy
  have hrsq : rx ^ 2 + ry ^ 2 = 1 := by
    have hsc := Real.sin_sq_add_cos_sq θ
    dsimp only [rx, ry]; linear_combination (dx ^ 2 + dy ^ 2) * hsc + hsq
  have hnz : (⟨rx, ry⟩ : ℂ) ≠ 0 := by
    intro h
    have h0 : rx = 0 := congrArg Complex.re h
    have h1 : ry = 0 := congrArg Complex.im h
    rw [h0, h1] at hrsq; norm_num at hrsq
  set φ := Complex.arg ⟨rx, ry⟩
  have hφ_lo : -Real.pi < φ := Complex.neg_pi_lt_arg _
  have hφ_hi : φ ≤ Real.pi := Complex.arg_le_pi _
  have hnorm : ‖(⟨rx, ry⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp; linear_combination hrsq
  have hcosφ : Real.cos φ = rx := by
    have h := Complex.cos_arg hnz; rw [hnorm, div_one] at h; exact h
  have hsinφ : Real.sin φ = ry := by
    have h := Complex.sin_arg (⟨rx, ry⟩ : ℂ); rw [hnorm, div_one] at h; exact h
  let a : ℝ := if φ < -Real.pi / 2 then φ + 2 * Real.pi else φ
  have ha_lo : -Real.pi / 2 ≤ a := by
    dsimp only [a]; split_ifs with h <;> linarith [Real.pi_pos]
  have ha_hi : a < 3 * Real.pi / 2 := by
    dsimp only [a]; split_ifs with h <;> linarith [Real.pi_pos]
  have hcosa : Real.cos a = rx := by
    dsimp only [a]; split_ifs with h
    · rw [Real.cos_add_two_pi]; exact hcosφ
    · exact hcosφ
  have hsina : Real.sin a = ry := by
    dsimp only [a]; split_ifs with h
    · rw [Real.sin_add_two_pi]; exact hsinφ
    · exact hsinφ
  refine ⟨a, ha_lo, ha_hi, ?_⟩
  ext c; fin_cases c
  · simp [uVec, Real.cos_add, hcosa, hsina]
    have hsc := Real.sin_sq_add_cos_sq θ
    dsimp only [rx, ry, dx, dy]
    linear_combination -dx * hsc
  · simp [uVec, Real.sin_add, hcosa, hsina]
    have hsc := Real.sin_sq_add_cos_sq θ
    dsimp only [rx, ry, dx, dy]
    linear_combination -dy * hsc

/-! ## Section 2: Upper-Sector Bounds, `60°` Separation, & Column-`"3"` Curvature Law -/

/-- Any upper unit neighbor `u = q_k + uVec (θ_k + a)` (`a ∈ (-π/3, 4π/3)`) of an equilateral
apex `q_k` above `(p_L, p_R)` (with `p_R - p_L = uVec θ_k`, flanking apices
`q_L = p_L + uVec (θ_k + 2π/3 + τ_L)` and `q_R = p_R + uVec (θ_k + π/3 - τ_R)`) obeys
`π/3 - τ_R ≤ a ≤ 2π/3 + τ_L`! -/
theorem apex_upper_sector_bounds {p_L p_R : Plane} {θ τ_L τ_R a : ℝ}
    (hedge : p_R - p_L = uVec θ)
    (hτL_lo : 0 ≤ τ_L) (hτL_hi : τ_L < 2 * Real.pi / 3)
    (hτR_lo : 0 ≤ τ_R) (hτR_hi : τ_R < 2 * Real.pi / 3)
    (ha_lo : -Real.pi / 3 < a) (ha_hi : a < 4 * Real.pi / 3)
    (hdR : 1 ≤ dist (qInt p_L p_R + uVec (θ + a)) (p_R + uVec (θ + Real.pi / 3 - τ_R)))
    (hdL : 1 ≤ dist (qInt p_L p_R + uVec (θ + a)) (p_L + uVec (θ + 2 * Real.pi / 3 + τ_L))) :
    Real.pi / 3 - τ_R ≤ a ∧ a ≤ 2 * Real.pi / 3 + τ_L := by
  have hqR := qInt_eq_add_uVec_right hedge
  have hqL := qInt_eq_add_uVec_left hedge
  constructor
  · rw [hqR] at hdR
    have h1 := apex_neighbor_ge_alphaR (p := p_R)
      (α_L := θ + 2 * Real.pi / 3) (α_R := θ + Real.pi / 3 - τ_R) (a := θ + a)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hdR
    linarith
  · rw [hqL] at hdL
    have h2 := apex_neighbor_le_alphaL (p := p_L)
      (α_L := θ + 2 * Real.pi / 3 + τ_L) (α_R := θ + Real.pi / 3) (b := θ + a)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hdL
    linarith

/-- Any two points `q + uVec (θ + a₁)` and `q + uVec (θ + a₂)` with `a₁ < a₂ < a₁ + 2π` and
mutual distance `≥ 1` satisfy `π/3 ≤ a₂ - a₁` (and `a₂ - a₁ ≤ 5π/3`). -/
theorem upper_angle_sep_pi_div_three {q : Plane} {θ a₁ a₂ : ℝ}
    (hlt : a₁ < a₂) (_hspan : a₂ - a₁ < 2 * Real.pi)
    (hd : 1 ≤ dist (q + uVec (θ + a₁)) (q + uVec (θ + a₂))) :
    Real.pi / 3 ≤ a₂ - a₁ := by
  have hsq : 1 ≤ dist (q + uVec (θ + a₁)) (q + uVec (θ + a₂)) ^ 2 := by nlinarith
  have hd_eq : dist (q + uVec (θ + a₁)) (q + uVec (θ + a₂)) ^ 2 = 2 - 2 * Real.cos (a₂ - a₁) := by
    rw [plane_dist_sq]
    simp only [PiLp.add_apply, uVec, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 := Real.sin_sq_add_cos_sq (θ + a₁)
    have h2 := Real.sin_sq_add_cos_sq (θ + a₂)
    have hsub : (θ + a₂) - (θ + a₁) = a₂ - a₁ := by ring
    have hc := Real.cos_sub (θ + a₂) (θ + a₁)
    rw [hsub] at hc
    linear_combination h1 + h2 + 2 * hc
  rw [hd_eq] at hsq
  by_contra hlt3; push Not at hlt3
  have hcos_gt : 1 / 2 < Real.cos (a₂ - a₁) := by
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos ⟨by linarith, by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hlt3
  linarith

/-- **Column-`"3"` Curvature Law (`col3_turn_sum_ge_pi_div_three`):**
If an apex has `3` upper unit neighbors at angles `a₁ < a₂ < a₃` inside `[π/3 - τ_R, 2π/3 + τ_L]`
with mutual distances `≥ 1`, then **`π/3 ≤ τ_L + τ_R`** (`≥ 60°`, i.e., `h ≥ 2`!). -/
theorem col3_turn_sum_ge_pi_div_three {q : Plane} {θ τ_L τ_R a₁ a₂ a₃ : ℝ}
    (h12 : a₁ < a₂) (h23 : a₂ < a₃)
    (hlo : Real.pi / 3 - τ_R ≤ a₁) (hhi : a₃ ≤ 2 * Real.pi / 3 + τ_L)
    (hsp1 : a₂ - a₁ < 2 * Real.pi) (hsp2 : a₃ - a₂ < 2 * Real.pi)
    (hd12 : 1 ≤ dist (q + uVec (θ + a₁)) (q + uVec (θ + a₂)))
    (hd23 : 1 ≤ dist (q + uVec (θ + a₂)) (q + uVec (θ + a₃))) :
    Real.pi / 3 ≤ τ_L + τ_R := by
  have s1 := upper_angle_sep_pi_div_three h12 hsp1 hd12
  have s2 := upper_angle_sep_pi_div_three h23 hsp2 hd23
  linarith

/-! ## Section 3: Lifted Unmerged/Merged Phase-Shift Laws & Exact Arbitrary-Length Telescoping -/

/-- **Outer-Frame Unmerged Phase-Shift Law (`outer_phase_shift_unmerged`):**
Across consecutive triangular edges `p_k - p_{k-1} = uVec θ` and `p_{k+1} - p_k = uVec (θ - τ)`
(`τ ∈ [0, 2π/3]`), if `s_k = q_k + uVec (θ + a₀)` (`a₀ ≥ π/3 - τ`) and
`r_{k+1} = q_{k+1} + uVec ((θ - τ) + a₁)` (`a₁ ≤ 2π/3 + τ`) have `1 ≤ dist s_k r_{k+1}`, then
**`a₁ - a₀ ≤ 2 * τ`**! -/
theorem outer_phase_shift_unmerged {pPrev pK pNext : Plane} {θ τ a₀ a₁ : ℝ}
    (heL : pK - pPrev = uVec θ) (heR : pNext - pK = uVec (θ - τ))
    (hτ0 : 0 ≤ τ) (hτ_hi : τ ≤ 2 * Real.pi / 3)
    (ha₀ : Real.pi / 3 - τ ≤ a₀) (ha₁ : a₁ ≤ 2 * Real.pi / 3 + τ)
    (hd : 1 ≤ dist (qInt pPrev pK + uVec (θ + a₀)) (qInt pK pNext + uVec ((θ - τ) + a₁))) :
    a₁ - a₀ ≤ 2 * τ := by
  rw [qInt_eq_add_uVec_right heL, qInt_eq_add_uVec_left heR] at hd
  have heq1 : (θ - τ) + Real.pi / 3 = θ + (Real.pi / 3 - τ) := by ring
  have heq2 : (θ - τ) + a₁ = θ + (a₁ - τ) := by ring
  rw [heq1, heq2, dist_rot_inv_two_uVec] at hd
  exact phase_shift_step hτ0 hτ_hi ha₀ ha₁ hd

/-- **Outer-Frame Merged Phase-Shift Identity (`outer_phase_shift_merged`):**
When `s_k = r_{k+1} = t_k` is the shared rhombus vertex `p_k + uVec (θ + 2π/3) + uVec (θ + π/3 - τ)`,
its local angle from `q_k` (in frame `θ`) is `a₀ = π/3 - τ` and its local angle from `q_{k+1}`
(in frame `θ - τ`) is `a₁ = 2π/3 + τ`, giving **`a₁ - a₀ = π/3 + 2 * τ`**! -/
theorem outer_phase_shift_merged (pPrev pK pNext : Plane) (θ τ : ℝ)
    (heL : pK - pPrev = uVec θ) (heR : pNext - pK = uVec (θ - τ)) :
    let t := pK + uVec (θ + 2 * Real.pi / 3) + uVec (θ + Real.pi / 3 - τ)
    t = qInt pPrev pK + uVec (θ + (Real.pi / 3 - τ)) ∧
    t = qInt pK pNext + uVec ((θ - τ) + (2 * Real.pi / 3 + τ)) ∧
    (2 * Real.pi / 3 + τ) - (Real.pi / 3 - τ) = Real.pi / 3 + 2 * τ := by
  have h1 : θ + Real.pi / 3 - τ = θ + (Real.pi / 3 - τ) := by ring
  have h2 : (θ - τ) + Real.pi / 3 = θ + Real.pi / 3 - τ := by ring
  have h3 : (θ - τ) + (2 * Real.pi / 3 + τ) = θ + 2 * Real.pi / 3 := by ring
  refine ⟨?_, ?_, by ring⟩
  · rw [qInt_eq_add_uVec_right heL, h1]
  · rw [qInt_eq_add_uVec_left heR, h2, h3]; abel

/-- **Outer-Frame Sharp `arccos(5/6)` Free-`tri4` Junction Law (`outer_free_tri4_arccos`):**
Directly lifts `GeomBook.s2_s3_sum_bound` into outer-boundary frame coordinates:
whenever two free unmerged neighbors `s_k, r_{k+1}` satisfy `1 ≤ dist s_k r_{k+1}`,
**`Real.arccos (5 / 6) ≤ τ_L + τ_mid + τ_R`** (`> 33.557° > 33.5°`)! -/
theorem outer_free_tri4_arccos {pPrev pK pNext : Plane} {θ τ_L τ_mid τ_R a₀ a₁ : ℝ}
    (heL : pK - pPrev = uVec θ) (heR : pNext - pK = uVec (θ - τ_mid))
    (hτL : 0 ≤ τ_L) (hτM : 0 ≤ τ_mid) (hτR : 0 ≤ τ_R)
    (ha₀_lo : Real.pi / 3 - τ_mid ≤ a₀) (ha₀_hi : a₀ ≤ Real.pi / 3 + τ_L)
    (ha₁_lo : 2 * Real.pi / 3 - τ_R ≤ a₁) (ha₁_hi : a₁ ≤ 2 * Real.pi / 3 + τ_mid)
    (hd : 1 ≤ dist (qInt pPrev pK + uVec (θ + a₀)) (qInt pK pNext + uVec ((θ - τ_mid) + a₁))) :
    Real.arccos (5 / 6) ≤ τ_L + τ_mid + τ_R := by
  rw [qInt_eq_add_uVec_right heL, qInt_eq_add_uVec_left heR] at hd
  have heq1 : (θ - τ_mid) + Real.pi / 3 = θ + (Real.pi / 3 - τ_mid) := by ring
  have heq2 : (θ - τ_mid) + a₁ = θ + (a₁ - τ_mid) := by ring
  rw [heq1, heq2, dist_rot_inv_two_uVec] at hd
  exact s2_s3_sum_bound hτL hτM hτR ha₀_lo ha₀_hi (by linarith) (by linarith) hd

/-- **Exact Arbitrary-Length Strip Defect-to-Curvature Theorem (`clean_strip_defect_bound_exact`):**
Works with the exact merged step `aL (k+1) - aR k ≤ (if merged k then π/3 else 0) + 2 * τ (k+1)`
and unmerged step `aL (k+1) - aR k ≤ 2 * τ (k+1)`:
if `D = (∑ k ≤ m, drop k) - (#merged) - 1`, then
**`D * (π/6) ≤ τ 0 / 2 + (∑ k ∈ range m, τ (k + 1)) + τ (m + 1) / 2 ≤ ∑ k ∈ range (m + 2), τ k`**! -/
theorem clean_strip_defect_bound_exact (m : ℕ)
    (τ aL aR drop : ℕ → ℝ) (merged : ℕ → Bool)
    (hτ : ∀ k ≤ m + 1, 0 ≤ τ k)
    (hL0 : aL 0 ≤ 2 * Real.pi / 3 + τ 0)
    (hRm : Real.pi / 3 - τ (m + 1) ≤ aR m)
    (hdrop : ∀ k ≤ m, aR k ≤ aL k - drop k * (Real.pi / 3))
    (hstep : ∀ k < m, aL (k + 1) - aR k ≤
      (if merged k then Real.pi / 3 else 0) + 2 * τ (k + 1)) :
    let D := (∑ k ∈ Finset.range (m + 1), drop k) -
      (∑ k ∈ Finset.range m, if merged k then (1 : ℝ) else 0) - 1
    D * (Real.pi / 6) ≤ τ 0 / 2 + (∑ k ∈ Finset.range m, τ (k + 1)) + τ (m + 1) / 2 ∧
    D * (Real.pi / 6) ≤ ∑ k ∈ Finset.range (m + 2), τ k := by
  have htele : ∀ n ≤ m,
      aR n - aL 0 ≤
        -(∑ k ∈ Finset.range (n + 1), drop k) * (Real.pi / 3) +
        (∑ k ∈ Finset.range n, if merged k then (1 : ℝ) else 0) * (Real.pi / 3) +
        2 * (∑ k ∈ Finset.range n, τ (k + 1)) := by
    intro n
    induction n with
    | zero =>
      intro _
      simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_add, Finset.range_one,
        Finset.sum_singleton, zero_mul, add_zero, mul_zero]
      linarith [hdrop 0 (Nat.zero_le m)]
    | succ k ih =>
      intro hk1
      have hk_lt : k < m := hk1
      have hprev := ih (Nat.le_of_lt hk_lt)
      have hst := hstep k hk_lt
      have hdr := hdrop (k + 1) hk1
      rw [Finset.sum_range_succ drop (k + 1),
          Finset.sum_range_succ (fun i => if merged i then (1 : ℝ) else 0) k,
          Finset.sum_range_succ (fun i => τ (i + 1)) k]
      cases hm : merged k <;> simp only [hm, Bool.false_eq_true, ↓reduceIte] at hst ⊢ <;> linarith
  have hm_tele := htele m (le_refl m)
  have h1 : ((∑ k ∈ Finset.range (m + 1), drop k) -
      (∑ k ∈ Finset.range m, if merged k then (1 : ℝ) else 0) - 1) * (Real.pi / 6) ≤
      τ 0 / 2 + (∑ k ∈ Finset.range m, τ (k + 1)) + τ (m + 1) / 2 := by linarith
  have hsplit : ∑ k ∈ Finset.range (m + 2), τ k =
      τ 0 + (∑ k ∈ Finset.range m, τ (k + 1)) + τ (m + 1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ']; ring
  have h0 := hτ 0 (Nat.zero_le _)
  have hm1 := hτ (m + 1) (le_refl _)
  exact ⟨h1, by linarith⟩

end Erdos1066.Lower19_72.OuterColGeo
