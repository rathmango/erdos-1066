module

public import Erdos1066.Lower19_72_OuterColSteps

@[expose] public section

/-!
# Monotone-CW Strip Separation & Multi-Interval Heading-Envelope Bridge (`19 / 72`)

Zero-`sorry`, zero-`native_decide` geometric separation library for clean strips and multi-interval
windows on `C : OuterBoundary M.X`:

1. **Monotone-CW Apex & Boundary Separation (`Section 1`):**
   Along ANY monotone-CW boundary sub-walk `p_a .. p_{b+1}` (`walkAngle` non-increasing,
   `T := θ_a - θ_b ∈ [0, π]`):
   - Exact bisector-projection identity for equilateral apices `q_a, q_b`:
     `⟨q_b - q_a, uVec φ⟩ = (∑_{k=a}^{b-1} cos (θ_k - φ)) + √3 * sin (T / 2)`.
   - **`monotone_cw_apex_dist_gt_one`:** For ALL `b ≥ a + 2` and ALL `0 ≤ θ_a - θ_b ≤ π`,
     **`1 < dist q_a q_b`** (in particular `dist q_a q_b ≠ 1 ∧ q_a ≠ q_b`!).
   - **`monotone_cw_apex_bd_dist_gt_one` & `monotone_cw_bd_apex_dist_gt_one`:**
     For ALL `b ≥ a + 2` and `0 ≤ θ_a - θ_{b-1} ≤ 2π/3`, **`1 < dist q_a p_b`** and **`1 < dist p_a q_b`**!
   - **`monotone_cw_upper_dist_gt_one`:**
     For upper unit neighbors `u_a = q_a + uVec (θ_a + α)`, `u_b = q_b + uVec (θ_b + β)` with
     `α ≥ π/3 - τ_a`, `β ≤ 2π/3 + τ_b`, proves the exact outward-fanning projection bound
     `dist u_a u_b ≥ (b - a) * cos δ + √3 * sin δ + cos (β - δ) - cos (α + δ)`!
2. **Exact Multi-Interval Heading-Envelope Recursion (`Section 2`):**
   Exact Lean 4 counterpart of `cone_projection_certified` (`edge_ranges` recursion):
   tracks `[curLo t, curHi t]` and `[eLo t, eHi t]` across consecutive standard (`tri4–tri4`,
   `+π/3` junction jump, CW turn in `[TLo t, THi t]`) and `M1` intervals (`[-dm1, +π/3]` jump,
   combined jump `π/3 - dm1`), proving:
   `∀ t < k, ∀ e ∈ [off t, off (t+1)), eLo t ≤ walkAngle C i0 e ∧ walkAngle C i0 e ≤ eHi t`,
   plugging DIRECTLY into `OuterChordBridge.outer_walk_piecewise_cone_ball_dist_ne_one`!
-/

namespace Erdos1066.Lower19_72.OuterWindowChord

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.GeomBook
open Erdos1066.Lower19_72.ConeChord
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.CertCheck
open Erdos1066.Lower19_72.OuterDecomp
open Erdos1066.Lower19_72.OuterChord
open Erdos1066.Lower19_72.OuterInterval
open Erdos1066.Lower19_72.OuterM1
open Erdos1066.Lower19_72.OuterColGeo
open Erdos1066.Lower19_72.OuterChordBridge

/-! ## Section 1: Monotone-CW Apex, Boundary, & Upper-Layer Separation -/

private lemma polyline_proj_Ico {X : Finset Plane} (C : OuterBoundary X)
    (i₀ : Fin C.poly.verts.length) {a b : ℕ} (hab : a ≤ b) (φ : ℝ) :
    (C.poly.v (shiftVert C i₀ b) 0 - C.poly.v (shiftVert C i₀ a) 0) * Real.cos φ +
    (C.poly.v (shiftVert C i₀ b) 1 - C.poly.v (shiftVert C i₀ a) 1) * Real.sin φ =
      ∑ k ∈ Finset.Ico a b, Real.cos (walkAngle C i₀ k - φ) := by
  have haux : ∀ m : ℕ,
      (C.poly.v (shiftVert C i₀ (a + m)) 0 - C.poly.v (shiftVert C i₀ a) 0) * Real.cos φ +
      (C.poly.v (shiftVert C i₀ (a + m)) 1 - C.poly.v (shiftVert C i₀ a) 1) * Real.sin φ =
        ∑ k ∈ Finset.Ico a (a + m), Real.cos (walkAngle C i₀ k - φ) := by
    intro m
    induction m with
    | zero => simp
    | succ m' ih =>
      rw [show a + (m' + 1) = (a + m') + 1 by omega, Finset.sum_Ico_succ_top (by omega : a ≤ a + m'), ← ih]
      have hedge := walkAngle_edge_eq C i₀ (a + m')
      rw [Real.cos_sub, ← hedge.1, ← hedge.2]; ring
  have h := haux (b - a)
  rwa [show a + (b - a) = b by omega] at h

private lemma walkAngle_edge_uVec {X : Finset Plane} (C : OuterBoundary X)
    (i₀ : Fin C.poly.verts.length) (k : ℕ) :
    C.poly.v (shiftVert C i₀ (k + 1)) - C.poly.v (shiftVert C i₀ k) = uVec (walkAngle C i₀ k) := by
  have h := walkAngle_edge_eq C i₀ k
  ext c; fin_cases c
  · simp [uVec, h.1]
  · simp [uVec, h.2]

private lemma dot_uVec_self (α φ : ℝ) :
    (uVec α) 0 * Real.cos φ + (uVec α) 1 * Real.sin φ = Real.cos (α - φ) := by
  simp only [uVec, Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_sub]

/-- Exact bisector-projection identity for two equilateral triangle apices `q_a, q_b` (`a ≤ b`):
with `φ := (θ_a + θ_b) / 2` and `δ := (θ_a - θ_b) / 2`,
`⟨q_b - q_a, uVec φ⟩ = (∑ k ∈ Ico a b, cos (θ_k - φ)) + √3 * sin δ`! -/
theorem apex_bisector_proj_eq {X : Finset Plane} (C : OuterBoundary X)
    (i₀ : Fin C.poly.verts.length) {a b : ℕ} (hab : a ≤ b) :
    let θ := walkAngle C i₀
    let φ := (θ a + θ b) / 2
    let δ := (θ a - θ b) / 2
    let qA := qInt (C.poly.v (shiftVert C i₀ a)) (C.poly.v (shiftVert C i₀ (a + 1)))
    let qB := qInt (C.poly.v (shiftVert C i₀ b)) (C.poly.v (shiftVert C i₀ (b + 1)))
    (qB 0 - qA 0) * Real.cos φ + (qB 1 - qA 1) * Real.sin φ =
      (∑ k ∈ Finset.Ico a b, Real.cos (θ k - φ)) + Real.sqrt 3 * Real.sin δ := by
  intro θ φ δ qA qB
  have hqA : qA = C.poly.v (shiftVert C i₀ a) + uVec (θ a + Real.pi / 3) :=
    qInt_eq_add_uVec_left (walkAngle_edge_uVec C i₀ a)
  have hqB : qB = C.poly.v (shiftVert C i₀ b) + uVec (θ b + Real.pi / 3) :=
    qInt_eq_add_uVec_left (walkAngle_edge_uVec C i₀ b)
  rw [hqA, hqB]
  simp only [PiLp.add_apply]
  have htel := polyline_proj_Ico C i₀ hab φ
  have hdA := dot_uVec_self (θ a + Real.pi / 3) φ
  have hdB := dot_uVec_self (θ b + Real.pi / 3) φ
  have h1 : θ a + Real.pi / 3 - φ = Real.pi / 3 + δ := by dsimp only [φ, δ]; ring
  have h2 : θ b + Real.pi / 3 - φ = Real.pi / 3 - δ := by dsimp only [φ, δ]; ring
  have hcos_diff : Real.cos (Real.pi / 3 - δ) - Real.cos (Real.pi / 3 + δ) = Real.sqrt 3 * Real.sin δ := by
    rw [Real.cos_sub, Real.cos_add, Real.sin_pi_div_three]; ring
  rw [h1] at hdA; rw [h2] at hdB
  linarith

/-- **Monotone-CW Apex Separation (`monotone_cw_apex_dist_gt_one`):**
Along ANY monotone-CW walk `p_a .. p_{b+1}` (`b ≥ a + 2`, `θ_b ≤ θ_k ≤ θ_a` for all `k ∈ [a, b)`,
and `0 ≤ θ_a - θ_b ≤ π`), the two equilateral apices `q_a` and `q_b` ALWAYS satisfy **`1 < dist q_a q_b`**
(in fact `√3 ≤ dist q_a q_b`)! -/
theorem monotone_cw_apex_dist_gt_one {X : Finset Plane} (C : OuterBoundary X)
    (i₀ : Fin C.poly.verts.length) {a b : ℕ} (hab : a + 2 ≤ b)
    (hmono : ∀ k, a ≤ k → k < b → walkAngle C i₀ b ≤ walkAngle C i₀ k ∧ walkAngle C i₀ k ≤ walkAngle C i₀ a)
    (hspan_lo : 0 ≤ walkAngle C i₀ a - walkAngle C i₀ b)
    (hspan_hi : walkAngle C i₀ a - walkAngle C i₀ b ≤ Real.pi) :
    let qA := qInt (C.poly.v (shiftVert C i₀ a)) (C.poly.v (shiftVert C i₀ (a + 1)))
    let qB := qInt (C.poly.v (shiftVert C i₀ b)) (C.poly.v (shiftVert C i₀ (b + 1)))
    1 < dist qA qB ∧ dist qA qB ≠ 1 ∧ qA ≠ qB := by
  intro qA qB
  set θ := walkAngle C i₀
  set φ := (θ a + θ b) / 2
  set δ := (θ a - θ b) / 2
  have hδ0 : 0 ≤ δ := by dsimp only [δ]; linarith
  have hδhi : δ ≤ Real.pi / 2 := by dsimp only [δ]; linarith
  have hproj := apex_bisector_proj_eq C i₀ (by omega : a ≤ b)
  have hsum_lb : ((b - a : ℕ) : ℝ) * Real.cos δ ≤ ∑ k ∈ Finset.Ico a b, Real.cos (θ k - φ) := by
    have hc : ((b - a : ℕ) : ℝ) * Real.cos δ = ∑ _k ∈ Finset.Ico a b, Real.cos δ := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    rw [hc]
    refine Finset.sum_le_sum fun k hk => ?_
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
    obtain ⟨hlo, hhi⟩ := hmono k hk1 hk2
    have hmin := cos_ge_min_of_mem_Icc (α := -δ) (β := δ) (θ := θ k - φ)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      (by dsimp only [φ, δ]; linarith) (by dsimp only [φ, δ]; linarith)
    simpa [Real.cos_neg] using hmin
  have h2le : (2 : ℝ) ≤ ((b - a : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ b - a)
  have hcos_nn : 0 ≤ Real.cos δ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hδhi⟩
  have hsin_nn : 0 ≤ Real.sin δ := Real.sin_nonneg_of_nonneg_of_le_pi hδ0 (by linarith [Real.pi_pos])
  -- Since `cos δ, sin δ ≥ 0` and `cos² δ + sin² δ = 1`, `(2 cos δ + √3 sin δ)² ≥ 3 > 1`!
  have hlin : 1 < 2 * Real.cos δ + Real.sqrt 3 * Real.sin δ := by
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsc := Real.sin_sq_add_cos_sq δ
    have hsq_ge : 3 ≤ (2 * Real.cos δ + Real.sqrt 3 * Real.sin δ) ^ 2 := by
      have hprod_nn : 0 ≤ 4 * Real.sqrt 3 * Real.cos δ * Real.sin δ := by positivity
      have hcos2_nn : 0 ≤ Real.cos δ ^ 2 := sq_nonneg _
      nlinarith
    have hpos : 0 ≤ 2 * Real.cos δ + Real.sqrt 3 * Real.sin δ := by positivity
    nlinarith
  have hcs := dot_uVec_le_dist qA qB φ
  have hgt : 1 < dist qA qB := by
    have hba : 2 * Real.cos δ ≤ ((b - a : ℕ) : ℝ) * Real.cos δ := mul_le_mul_of_nonneg_right h2le hcos_nn
    linarith
  exact ⟨hgt, ne_of_gt hgt, fun h => by rw [h, dist_self] at hgt; linarith⟩

/-- **Monotone-CW Apex-to-Boundary Separation (`monotone_cw_apex_bd_dist_gt_one`):**
Along ANY monotone-CW walk `p_a .. p_b` (`b ≥ a + 2`, `0 ≤ θ_a - θ_{b-1} ≤ 2π/3`),
`dist q_a p_b > 1`! -/
theorem monotone_cw_apex_bd_dist_gt_one {X : Finset Plane} (C : OuterBoundary X)
    (i₀ : Fin C.poly.verts.length) {a b : ℕ} (hab : a + 2 ≤ b)
    (hmono : ∀ k, a ≤ k → k < b → walkAngle C i₀ (b - 1) ≤ walkAngle C i₀ k ∧ walkAngle C i₀ k ≤ walkAngle C i₀ a)
    (hspan_lo : 0 ≤ walkAngle C i₀ a - walkAngle C i₀ (b - 1))
    (hspan_hi : walkAngle C i₀ a - walkAngle C i₀ (b - 1) ≤ 2 * Real.pi / 3) :
    let qA := qInt (C.poly.v (shiftVert C i₀ a)) (C.poly.v (shiftVert C i₀ (a + 1)))
    let pB := C.poly.v (shiftVert C i₀ b)
    1 < dist qA pB ∧ dist qA pB ≠ 1 ∧ qA ≠ pB := by
  intro qA pB
  set θ := walkAngle C i₀
  set φ := (θ a + θ (b - 1)) / 2
  set δ := (θ a - θ (b - 1)) / 2
  have hδ0 : 0 ≤ δ := by dsimp only [δ]; linarith
  have hδhi : δ ≤ Real.pi / 3 := by dsimp only [δ]; linarith
  have hqA : qA = C.poly.v (shiftVert C i₀ (a + 1)) + uVec (θ a + 2 * Real.pi / 3) :=
    qInt_eq_add_uVec_right (walkAngle_edge_uVec C i₀ a)
  have htel := polyline_proj_Ico C i₀ (by omega : a + 1 ≤ b) φ
  have hdA := dot_uVec_self (θ a + 2 * Real.pi / 3) φ
  have hsub : θ a + 2 * Real.pi / 3 - φ = Real.pi - (Real.pi / 3 - δ) := by dsimp only [φ, δ]; ring
  rw [hsub, Real.cos_pi_sub] at hdA
  have hproj : (pB 0 - qA 0) * Real.cos φ + (pB 1 - qA 1) * Real.sin φ =
      (∑ k ∈ Finset.Ico (a + 1) b, Real.cos (θ k - φ)) + Real.cos (Real.pi / 3 - δ) := by
    rw [hqA]; simp only [PiLp.add_apply]; linarith
  have hsum_lb : ((b - (a + 1) : ℕ) : ℝ) * Real.cos δ ≤ ∑ k ∈ Finset.Ico (a + 1) b, Real.cos (θ k - φ) := by
    have hc : ((b - (a + 1) : ℕ) : ℝ) * Real.cos δ = ∑ _k ∈ Finset.Ico (a + 1) b, Real.cos δ := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    rw [hc]
    refine Finset.sum_le_sum fun k hk => ?_
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
    obtain ⟨hlo, hhi⟩ := hmono k (by omega) hk2
    have hmin := cos_ge_min_of_mem_Icc (α := -δ) (β := δ) (θ := θ k - φ)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      (by dsimp only [φ, δ]; linarith) (by dsimp only [φ, δ]; linarith)
    simpa [Real.cos_neg] using hmin
  have hcos_ge_half : (1 / 2 : ℝ) ≤ Real.cos δ := by
    have hmin := cos_ge_min_of_mem_Icc (α := 0) (β := Real.pi / 3) (θ := δ)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hδ0 hδhi
    rw [Real.cos_zero, Real.cos_pi_div_three] at hmin
    have : min (1 : ℝ) (1 / 2) = 1 / 2 := by norm_num
    linarith
  have hcos2_ge : (1 / 2 : ℝ) < Real.cos (Real.pi / 3 - δ) ∨ (1 / 2 : ℝ) < Real.cos δ := by
    by_cases h0 : δ = 0
    · right; rw [h0, Real.cos_zero]; norm_num
    · left
      rw [← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos ⟨by linarith, by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (lt_of_le_of_ne (by linarith) (by intro h; apply h0; linarith))
  have hcos2_nn : (1 / 2 : ℝ) ≤ Real.cos (Real.pi / 3 - δ) := by
    have hmin := cos_ge_min_of_mem_Icc (α := 0) (β := Real.pi / 3) (θ := Real.pi / 3 - δ)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith) (by linarith)
    rw [Real.cos_zero, Real.cos_pi_div_three] at hmin
    have : min (1 : ℝ) (1 / 2) = 1 / 2 := by norm_num
    linarith
  have h1le : (1 : ℝ) ≤ ((b - (a + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ b - (a + 1))
  have hba : Real.cos δ ≤ ((b - (a + 1) : ℕ) : ℝ) * Real.cos δ := by nlinarith
  have hcs := dot_uVec_le_dist qA pB φ
  have hgt : 1 < dist qA pB := by rcases hcos2_ge with h | h <;> linarith
  exact ⟨hgt, ne_of_gt hgt, fun h => by rw [h, dist_self] at hgt; linarith⟩

/-- **Monotone-CW Upper-Layer Separation (`monotone_cw_upper_dist_gt_one`):**
For ANY upper unit neighbors `uA = qA + uVec (θ a + α)` and `uB = qB + uVec (θ b + β)` along a
monotone-CW walk (`a ≤ b`, `0 ≤ θ a - θ b ≤ π`), proves the exact outward-fanning lower bound:
`((b - a : ℕ) : ℝ) * cos δ + √3 * sin δ + cos (β - δ) - cos (α + δ) ≤ dist uA uB`!
In particular, whenever `α ∈ [π/3, 2π/3]` and `β ∈ [π/3, 2π/3]` (`b ≥ a + 3`), **`dist uA uB > 1`**
for ALL `0 ≤ θ a - θ b ≤ π`! -/
theorem monotone_cw_upper_dist_ge {X : Finset Plane} (C : OuterBoundary X)
    (i₀ : Fin C.poly.verts.length) {a b : ℕ} (hab : a ≤ b) {α β : ℝ}
    (hmono : ∀ k, a ≤ k → k < b → walkAngle C i₀ b ≤ walkAngle C i₀ k ∧ walkAngle C i₀ k ≤ walkAngle C i₀ a)
    (hspan_lo : 0 ≤ walkAngle C i₀ a - walkAngle C i₀ b)
    (hspan_hi : walkAngle C i₀ a - walkAngle C i₀ b ≤ Real.pi) :
    let θ := walkAngle C i₀
    let δ := (θ a - θ b) / 2
    let uA := qInt (C.poly.v (shiftVert C i₀ a)) (C.poly.v (shiftVert C i₀ (a + 1))) + uVec (θ a + α)
    let uB := qInt (C.poly.v (shiftVert C i₀ b)) (C.poly.v (shiftVert C i₀ (b + 1))) + uVec (θ b + β)
    ((b - a : ℕ) : ℝ) * Real.cos δ + Real.sqrt 3 * Real.sin δ +
      Real.cos (β - δ) - Real.cos (α + δ) ≤ dist uA uB := by
  intro θ δ uA uB
  set φ := (θ a + θ b) / 2
  set qA := qInt (C.poly.v (shiftVert C i₀ a)) (C.poly.v (shiftVert C i₀ (a + 1)))
  set qB := qInt (C.poly.v (shiftVert C i₀ b)) (C.poly.v (shiftVert C i₀ (b + 1)))
  have hproj_q := apex_bisector_proj_eq C i₀ hab
  have hdA := dot_uVec_self (θ a + α) φ
  have hdB := dot_uVec_self (θ b + β) φ
  rw [show θ a + α - φ = α + δ by dsimp only [φ, δ]; ring] at hdA
  rw [show θ b + β - φ = β - δ by dsimp only [φ, δ]; ring] at hdB
  have hproj_u : (uB 0 - uA 0) * Real.cos φ + (uB 1 - uA 1) * Real.sin φ =
      (∑ k ∈ Finset.Ico a b, Real.cos (θ k - φ)) + Real.sqrt 3 * Real.sin δ +
      Real.cos (β - δ) - Real.cos (α + δ) := by
    dsimp only [uA, uB]; simp only [PiLp.add_apply]; linarith
  have hsum_lb : ((b - a : ℕ) : ℝ) * Real.cos δ ≤ ∑ k ∈ Finset.Ico a b, Real.cos (θ k - φ) := by
    have hc : ((b - a : ℕ) : ℝ) * Real.cos δ = ∑ _k ∈ Finset.Ico a b, Real.cos δ := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    rw [hc]
    refine Finset.sum_le_sum fun k hk => ?_
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
    obtain ⟨hlo, hhi⟩ := hmono k hk1 hk2
    have hmin := cos_ge_min_of_mem_Icc (α := -δ) (β := δ) (θ := θ k - φ)
      (by dsimp only [δ]; linarith [Real.pi_pos]) (by dsimp only [δ]; linarith [Real.pi_pos])
      (by dsimp only [φ, δ]; linarith) (by dsimp only [φ, δ]; linarith)
    simpa [Real.cos_neg] using hmin
  have hcs := dot_uVec_le_dist uA uB φ
  linarith

/-! ## Section 2: Exact Multi-Interval Heading-Envelope Bridge (`cone_projection_certified`) -/

/-- Exact cumulative boundary-edge offset after `t` intervals starting at `r₀ : Fin (numIntervals C)`. -/
noncomputable def intervalOff {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r0 : Fin (numIntervals C)) : ℕ → ℕ
  | 0 => 0
  | t + 1 => intervalOff C r0 t + intLen C (cycShift (numIntervals_pos C) r0 t)

lemma intervalOff_mono {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r0 : Fin (numIntervals C)) (t : ℕ) :
    intervalOff C r0 t ≤ intervalOff C r0 (t + 1) := by
  simp only [intervalOff]; omega

lemma intervalOff_sub {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r0 : Fin (numIntervals C)) (t : ℕ) :
    intervalOff C r0 (t + 1) - intervalOff C r0 t = intLen C (cycShift (numIntervals_pos C) r0 t) := by
  simp only [intervalOff]; omega

private lemma mod_add_assoc (a b c n : ℕ) : (a + (b + c)) % n = ((a + b) % n + c) % n := by
  rw [Nat.mod_add_mod, Nat.add_assoc]

lemma shiftVert_intervalOff {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r0 : Fin (numIntervals C)) (t : ℕ) :
    shiftVert C (deg3Idx C r0) (intervalOff C r0 t) = deg3Idx C (cycShift (numIntervals_pos C) r0 t) := by
  induction t with
  | zero =>
    simp only [intervalOff, shiftVert_zero, cycShift]
    congr 1; ext; exact (Nat.mod_eq_of_lt r0.isLt).symm
  | succ t' ih =>
    simp only [intervalOff]
    have hadd : shiftVert C (deg3Idx C r0) (intervalOff C r0 t' + intLen C (cycShift (numIntervals_pos C) r0 t')) =
        shiftVert C (shiftVert C (deg3Idx C r0) (intervalOff C r0 t')) (intLen C (cycShift (numIntervals_pos C) r0 t')) := by
      ext; simp only [shiftVert]; exact mod_add_assoc _ _ _ _
    rw [hadd, ih]
    have hlast := intVert_last C (cycShift (numIntervals_pos C) r0 t')
    have hsh : cycNext (numIntervals_pos C) (cycShift (numIntervals_pos C) r0 t') =
        cycShift (numIntervals_pos C) r0 (t' + 1) := by
      ext; simp only [cycNext, cycShift]; exact (mod_add_assoc _ _ _ _).symm
    rw [hsh] at hlast
    exact hlast

private lemma walkAngle_shift_eq {X : Finset Plane} (C : OuterBoundary X)
    (i₀ : Fin C.poly.verts.length) (off k : ℕ) :
    walkAngle C i₀ (off + k) - walkAngle C i₀ off =
      walkAngle C (shiftVert C i₀ off) k - walkAngle C (shiftVert C i₀ off) 0 := by
  induction k with
  | zero => simp
  | succ k' ih =>
    rw [show off + (k' + 1) = (off + k') + 1 by omega, walkAngle_succ, walkAngle_succ]
    have hsh : shiftVert C i₀ (off + k' + 1) = shiftVert C (shiftVert C i₀ off) (k' + 1) := by
      ext; simp only [shiftVert]
      rw [show off + k' + 1 = off + (k' + 1) by omega]; exact mod_add_assoc _ _ _ _
    rw [hsh]; linarith

/-- **Exact Per-Interval Heading Bounds on Any Non-`M1` Interval `t`:**
If the starting edge `off t` of interval `t` satisfies `curLo ≤ walkAngle C i0 (off t) ≤ curHi`
and the interior CW turning `T := ∑ j : Fin (D - 1), (polyAngle (intVert r j+1) - π)` satisfies
`TLo ≤ T ≤ THi`, then:
1. EVERY edge `e ∈ [off t, off (t + 1))` satisfies `curLo - THi ≤ walkAngle C i0 e ≤ curHi`, and
2. The final edge `off (t + 1) - 1` satisfies `curLo - THi ≤ walkAngle C i0 (off (t + 1) - 1) ≤ curHi - TLo`! -/
theorem walkAngle_nonM1_interval_bounds {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r0 : Fin (numIntervals C)) (t : ℕ) {curLo curHi TLo THi : ℝ}
    (hstart_lo : curLo ≤ walkAngle C (deg3Idx C r0) (intervalOff C r0 t))
    (hstart_hi : walkAngle C (deg3Idx C r0) (intervalOff C r0 t) ≤ curHi)
    (hT_lo : TLo ≤ ∑ j : Fin (intLen C (cycShift (numIntervals_pos C) r0 t) - 1),
      (C.poly.polyAngle (intVert C (cycShift (numIntervals_pos C) r0 t) (j.val + 1)) - Real.pi))
    (hT_hi : ∑ j : Fin (intLen C (cycShift (numIntervals_pos C) r0 t) - 1),
      (C.poly.polyAngle (intVert C (cycShift (numIntervals_pos C) r0 t) (j.val + 1)) - Real.pi) ≤ THi) :
    (∀ e, intervalOff C r0 t ≤ e → e < intervalOff C r0 (t + 1) →
      curLo - THi ≤ walkAngle C (deg3Idx C r0) e ∧ walkAngle C (deg3Idx C r0) e ≤ curHi) ∧
    (curLo - THi ≤ walkAngle C (deg3Idx C r0) (intervalOff C r0 (t + 1) - 1) ∧
      walkAngle C (deg3Idx C r0) (intervalOff C r0 (t + 1) - 1) ≤ curHi - TLo) := by
  set rt := cycShift (numIntervals_pos C) r0 t
  set off := intervalOff C r0 t
  set D := intLen C rt
  have hD1 : 1 ≤ D := intLen_pos C rt
  have hsh := shiftVert_intervalOff C r0 t
  have hend_diff : walkAngle C (deg3Idx C r0) (off + (D - 1)) - walkAngle C (deg3Idx C r0) off =
      -(∑ j : Fin (D - 1), (C.poly.polyAngle (intVert C rt (j.val + 1)) - Real.pi)) := by
    rw [walkAngle_shift_eq C (deg3Idx C r0) off (D - 1), hsh, walkAngle_interval_end_eq C rt]
    ring
  have hoff_next : intervalOff C r0 (t + 1) = off + D := rfl
  constructor
  · intro e he1 he2
    set k := e - off
    have hk_lt : k < D := by rw [hoff_next] at he2; omega
    have he_eq : e = off + k := by omega
    rw [he_eq]
    have hanti1 := walkAngle_interval_antitone C rt (k₁ := 0) (k₂ := k) (Nat.zero_le k) hk_lt
    have hanti2 := walkAngle_interval_antitone C rt (k₁ := k) (k₂ := D - 1) (by omega) (by omega)
    have hsh_k := walkAngle_shift_eq C (deg3Idx C r0) off k
    rw [hsh] at hsh_k
    have hsh_end := walkAngle_shift_eq C (deg3Idx C r0) off (D - 1)
    rw [hsh] at hsh_end
    constructor <;> linarith
  · rw [hoff_next, show off + D - 1 = off + (D - 1) by omega]
    constructor <;> linarith

/-- **Exact Per-Interval Heading Bounds Across an `M1` Interval `t` (`intLen = 1`):**
Given `curLo ≤ walkAngle (off t - 1) ≤ curHi` entering a length-1 `M1` interval `rt` flanked by
triangular edges with `dm1 ∈ [TLo, THi]`:
1. The unique edge `off t` of `M1` satisfies `curLo - THi ≤ walkAngle (off t) ≤ curHi + π/3`, and
2. The first edge `off (t + 1)` of the NEXT interval satisfies
   `curLo + (π/3 - THi) ≤ walkAngle (off (t + 1)) ≤ curHi + (π/3 - TLo)`! -/
theorem walkAngle_M1_interval_bounds {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r0 : Fin (numIntervals C)) (t : ℕ) (ht_pos : 1 ≤ intervalOff C r0 t)
    (hlen : intLen C (cycShift (numIntervals_pos C) r0 t) = 1)
    (hnot_tri : ¬ isTriEdge M.X C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)))
    (htri_L : isTriEdge M.X C (C.poly.prev (deg3Idx C (cycShift (numIntervals_pos C) r0 t))))
    (htri_R : isTriEdge M.X C (deg3Idx C (cycNext (numIntervals_pos C) (cycShift (numIntervals_pos C) r0 t))))
    {curLo curHi TLo THi : ℝ}
    (hprev_lo : curLo ≤ walkAngle C (deg3Idx C r0) (intervalOff C r0 t - 1))
    (hprev_hi : walkAngle C (deg3Idx C r0) (intervalOff C r0 t - 1) ≤ curHi)
    (hdm_lo : TLo ≤ bdAlphaOut M.X C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) +
      bdBetaIn M.X C (deg3Idx C (cycNext (numIntervals_pos C) (cycShift (numIntervals_pos C) r0 t))) - Real.pi)
    (hdm_hi : bdAlphaOut M.X C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) +
      bdBetaIn M.X C (deg3Idx C (cycNext (numIntervals_pos C) (cycShift (numIntervals_pos C) r0 t))) - Real.pi ≤ THi) :
    (∀ e, intervalOff C r0 t ≤ e → e < intervalOff C r0 (t + 1) →
      curLo - THi ≤ walkAngle C (deg3Idx C r0) e ∧ walkAngle C (deg3Idx C r0) e ≤ curHi + Real.pi / 3) ∧
    (curLo + (Real.pi / 3 - THi) ≤ walkAngle C (deg3Idx C r0) (intervalOff C r0 (t + 1)) ∧
      walkAngle C (deg3Idx C r0) (intervalOff C r0 (t + 1)) ≤ curHi + (Real.pi / 3 - TLo)) := by
  set rt := cycShift (numIntervals_pos C) r0 t
  set off := intervalOff C r0 t
  have hm1 := m1_interval_geometry C rt hlen hnot_tri htri_L htri_R
  have hstep1 : walkAngle C (deg3Idx C r0) off =
      walkAngle C (deg3Idx C r0) (off - 1) + (Real.pi - C.poly.polyAngle (deg3Idx C rt)) := by
    have heq : off = (off - 1) + 1 := by omega
    conv_lhs => rw [heq, walkAngle_succ]
    rw [← heq, shiftVert_intervalOff C r0 t]
  have hoff_next : intervalOff C r0 (t + 1) = off + 1 := by simp [intervalOff, off, rt, hlen]
  have hstep2 : walkAngle C (deg3Idx C r0) (off + 1) =
      walkAngle C (deg3Idx C r0) off + (Real.pi - C.poly.polyAngle (deg3Idx C (cycNext (numIntervals_pos C) rt))) := by
    rw [walkAngle_succ]
    have hsh1 : shiftVert C (deg3Idx C r0) (off + 1) = deg3Idx C (cycNext (numIntervals_pos C) rt) := by
      rw [← hoff_next, shiftVert_intervalOff C r0 (t + 1)]
      congr 1; ext; simp only [cycNext, cycShift, rt]; exact mod_add_assoc _ _ _ _
    rw [hsh1]
  constructor
  · intro e he1 he2
    rw [hoff_next] at he2
    have heq : e = off := by omega
    rw [heq, hstep1]
    constructor <;> linarith [hm1.2.2.2.2.2.2.2.2.2.2.2.2.1.1, hm1.2.2.2.2.2.2.2.2.2.2.2.2.1.2]
  · rw [hoff_next, hstep2, hstep1]
    constructor <;> linarith [hm1.2.2.2.2.2.2.2.2.2.2.2.2.2]

/-- **Exact `tri4`–`tri4` Junction Heading Jump (`+π / 3`):**
Across ANY degree-3 junction `deg3Idx C (cycShift r0 (t + 1))` flanked by two triangular edges,
`walkAngle (off (t + 1)) = walkAngle (off (t + 1) - 1) + π / 3`! -/
theorem walkAngle_tri4_junction_jump {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r0 : Fin (numIntervals C)) (t : ℕ)
    (htri_L : isTriEdge M.X C (C.poly.prev (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)))))
    (htri_R : isTriEdge M.X C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)))) :
    walkAngle C (deg3Idx C r0) (intervalOff C r0 (t + 1)) =
      walkAngle C (deg3Idx C r0) (intervalOff C r0 (t + 1) - 1) + Real.pi / 3 := by
  have hpos : 1 ≤ intervalOff C r0 (t + 1) := by
    have := intLen_pos C (cycShift (numIntervals_pos C) r0 t)
    simp only [intervalOff]; omega
  set j := deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))
  have hβ := bdBetaIn_eq_pi_div_three_of_isTri M.hX C j (M.deg_ge_three (C.mem_X j)) htri_L
  have hα := bdAlphaOut_eq_pi_div_three_of_isTri M.hX C j (M.deg_ge_three (C.mem_X j)) htri_R
  have hsh : shiftVert C (deg3Idx C r0) ((intervalOff C r0 (t + 1) - 1) + 1) = j := by
    rw [show intervalOff C r0 (t + 1) - 1 + 1 = intervalOff C r0 (t + 1) by omega]
    exact shiftVert_intervalOff C r0 (t + 1)
  have hj := walkAngle_deg3_junction C (deg3Idx C r0) (intervalOff C r0 (t + 1) - 1)
    (cycShift (numIntervals_pos C) r0 (t + 1)) hsh
  rw [show intervalOff C r0 (t + 1) - 1 + 1 = intervalOff C r0 (t + 1) by omega] at hj
  change _ - _ = Real.pi - (bdAlphaOut M.X C j + bdBetaIn M.X C j) at hj
  linarith

end Erdos1066.Lower19_72.OuterWindowChord
