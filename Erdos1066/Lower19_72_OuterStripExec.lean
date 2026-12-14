module

public import Erdos1066.Lower19_72_OuterWindowTrans

@[expose] public section

/-!
# Intra-Interval Monotone-CW Separation, Internal Endpoint Ownership, & Universal Non-`M1` Finishers (`19 / 72`)

Zero-`sorry`, zero-`native_decide` geometric execution foundation for ALL `D ≥ 2` non-`M1` interval
families (`clean_h0_v10`, `clean_h1`, `ch2A`, `ch2B`, `A5`/`Ant`, `m5e`/`mnte`, `m5i`, `mnti`,
`E5`/`Ent`, `S3_hi_4quad`):

1. **Section 1 (Intra-Interval Monotone-CW Separation up to `T ≤ 5π/6 = 150°`):**
   - `two_cos_add_sqrt3_sin_ge_two`: `2 ≤ 2 cos δ + √3 sin δ` on `[0, 5π/12]`.
   - `monotone_cw_upper_apex_dist_gt_one_left` & `_right`: ANY upper unit neighbor `u` of `q_a`
     (`α ∈ (0, π)`) and any apex `q_b` with `b ≥ a + 2` and `0 ≤ θ a - θ b ≤ 5π/6` satisfy
     `1 < dist u q_b` (and symmetrically `1 < dist q_a u_b`)!
   - `monotone_cw_tApex_dist_gt_one`: ANY two non-consecutive merged rhombus apices `t_a, t_b`
     (`b ≥ a + 2`, `θ a - θ (b - 1) ≤ 5π/6`, `θ (a - 1) - θ a ≤ π/3`, `θ (b - 1) - θ b ≤ π/3`)
     satisfy `1 < dist t_a t_b`!
2. **Section 2 (Internal `LeftEndpoint` / `RightEndpoint` Membership Lemmas):**
   Maps every internal vertex of interval `t` (`p_j`, `q_j`, `t_j`, `u_5`, `w_A`, `w_B`) to its
   exact `LeftEndpoint` and `RightEndpoint` constructors so `winInv_deep_dist_gt_one` gives
   immediate 1-hop separation from ALL prior blocks `< b` and `OwnedBefore` holds at `b + 1`!
3. **Section 3 (Universal `WinInv` Non-`M1` Prep & Finishers):**
   - `winInv_prep_nonM1_fromM1`: closes `.m1 Fm` → `.std F'` when `t0 = false` (`v6_post_pipeline.py:277-284`).
   - `winInv_finish_nonM1_std`: restores `WinInv ... (t + 1) (.std F')` for ANY `D ≥ 2` family,
     automatically proving `sCur = some u → u ∉ futureSelSet ... (b + 1)` from any processed witness
     `q_w ∈ F1.proc \ {pEnd}` with `dist q_w u = 1`!
   - `winInv_finish_nonM1_m1In`: restores `WinInv ... (t + 1) (.m1In Fmi')` for `em_out = 2` via
     `m1InCov_erase_futureSel` with `S := {pNext}`!
-/

namespace Erdos1066.Lower19_72.OuterStripExec

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.GeomBook
open Erdos1066.Lower19_72.ConeChord
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.CertCheck
open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPRun (insOpt)
open Erdos1066.Lower19_72.DPM1
open Erdos1066.Lower19_72.DPRuleCheck hiding poolCloseS13
open Erdos1066.Lower19_72.DPEval
open Erdos1066.Lower19_72.OuterDecomp
open Erdos1066.Lower19_72.OuterChord
open Erdos1066.Lower19_72.OuterInterval
open Erdos1066.Lower19_72.OuterStripGeo
open Erdos1066.Lower19_72.OuterColGeo
open Erdos1066.Lower19_72.OuterClose
open Erdos1066.Lower19_72.OuterChordBridge
open Erdos1066.Lower19_72.OuterExactOffset
open Erdos1066.Lower19_72.OuterWindowBridge
open Erdos1066.Lower19_72.OuterWindowSound
open Erdos1066.Lower19_72.OuterWindowChord
open Erdos1066.Lower19_72.OuterStepBridge
open Erdos1066.Lower19_72.OuterCertRunner
open Erdos1066.Lower19_72.OuterIntervalDP
open Erdos1066.Lower19_72.OuterPreSwap
open Erdos1066.Lower19_72.OuterChordCert
open Erdos1066.Lower19_72.OuterChordWindow
open Erdos1066.Lower19_72.OuterChordApply
open Erdos1066.Lower19_72.OuterRunFix
open Erdos1066.Lower19_72.OuterGeomBridge
open Erdos1066.Lower19_72.OuterWindowExec
open Erdos1066.Lower19_72.OuterWindowSteps
open Erdos1066.Lower19_72.OuterWindowTrans

private lemma mem_deferred_iff {M : MinimalCounterexample19_72} (F : Frontier M) (x : Plane) :
    x ∈ F.deferred ↔ x = F.pCur ∨ F.qCur = some x ∨ F.sCur = some x := by
  classical
  unfold Frontier.deferred
  cases hq : F.qCur <;> cases hs : F.sCur <;> simp [eq_comm, or_comm, or_left_comm]

private lemma walkAngle_edge_uVec {X : Finset Plane} (C : OuterBoundary X)
    (i₀ : Fin C.poly.verts.length) (k : ℕ) :
    C.poly.v (shiftVert C i₀ (k + 1)) - C.poly.v (shiftVert C i₀ k) = uVec (walkAngle C i₀ k) := by
  have he := walkAngle_edge_eq C i₀ k
  ext c
  fin_cases c
  · simpa [uVec, PiLp.sub_apply] using he.1
  · simpa [uVec, PiLp.sub_apply] using he.2

private lemma dot_uVec_self (α φ : ℝ) :
    (uVec α) 0 * Real.cos φ + (uVec α) 1 * Real.sin φ = Real.cos (α - φ) := by
  simp only [uVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [Real.cos_sub]

/-! ## Section 1: Intra-Interval Monotone-CW Upper-Layer & Rhombus Separation (`T ≤ 5π/6`) -/

/-- Exact elementary bound `1 / 4 ≤ cos δ` on `[0, 5π/12]`. -/
lemma cos_ge_quarter_of_le_five_pi_div_twelve {δ : ℝ}
    (h0 : 0 ≤ δ) (hhi : δ ≤ 5 * Real.pi / 12) :
    (1 / 4 : ℝ) ≤ Real.cos δ := by
  have hsin12 : (1 / 4 : ℝ) ≤ Real.sin (Real.pi / 12) := by
    have h2 : Real.sin (Real.pi / 6) = 2 * Real.sin (Real.pi / 12) * Real.cos (Real.pi / 12) := by
      rw [show Real.pi / 6 = 2 * (Real.pi / 12) by ring, Real.sin_two_mul]
    rw [Real.sin_pi_div_six] at h2
    have hs_nn : 0 ≤ Real.sin (Real.pi / 12) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hc_le : Real.cos (Real.pi / 12) ≤ 1 := Real.cos_le_one _
    nlinarith
  have hcos512 : Real.cos (5 * Real.pi / 12) = Real.sin (Real.pi / 12) := by
    rw [show 5 * Real.pi / 12 = Real.pi / 2 - Real.pi / 12 by ring, Real.cos_pi_div_two_sub]
  have hanti : Real.cos (5 * Real.pi / 12) ≤ Real.cos δ :=
    Real.antitoneOn_cos ⟨h0, by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hhi
  linarith

/-- For every `δ ∈ [0, 5π/12]` (`2δ ≤ 150°`), `2 ≤ 2 cos δ + √3 sin δ`! -/
lemma two_cos_add_sqrt3_sin_ge_two {δ : ℝ}
    (h0 : 0 ≤ δ) (hhi : δ ≤ 5 * Real.pi / 12) :
    2 ≤ 2 * Real.cos δ + Real.sqrt 3 * Real.sin δ := by
  have hcos_q : (1 / 4 : ℝ) ≤ Real.cos δ := cos_ge_quarter_of_le_five_pi_div_twelve h0 hhi
  have hsin_nn : 0 ≤ Real.sin δ := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  have hsin_le : Real.sin δ ≤ 1 := Real.sin_le_one δ
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_gt1 : (1 : ℝ) < Real.sqrt 3 := by
    have hnn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    nlinarith
  have hsc := Real.sin_sq_add_cos_sq δ
  have hdom : Real.sin δ ≤ 4 * Real.sqrt 3 * Real.cos δ := by nlinarith
  have hsq : 4 ≤ (2 * Real.cos δ + Real.sqrt 3 * Real.sin δ) ^ 2 := by
    nlinarith [mul_nonneg hsin_nn (sub_nonneg.mpr hdom)]
  have hpos : 0 ≤ 2 * Real.cos δ + Real.sqrt 3 * Real.sin δ := by
    have : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3; nlinarith
  nlinarith

/-- Strict `< 1` cosine bound on `(0, 2π)`. -/
private lemma cos_lt_one_of_mem_Ioo {θ : ℝ} (h0 : 0 < θ) (h2 : θ < 2 * Real.pi) :
    Real.cos θ < 1 := by
  by_cases hle : θ ≤ Real.pi
  · rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_refl _, Real.pi_pos.le⟩ ⟨h0.le, hle⟩ h0
  · push Not at hle
    have hsub : 2 * Real.pi - θ ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
    have hpos : 0 < 2 * Real.pi - θ := by linarith
    have hlt : Real.cos (2 * Real.pi - θ) < Real.cos 0 :=
      Real.strictAntiOn_cos ⟨le_refl _, Real.pi_pos.le⟩ hsub hpos
    simpa [Real.cos_two_pi_sub, Real.cos_zero] using hlt

/-- Strict `> -1` cosine bound on `(-π, π)`. -/
private lemma neg_one_lt_cos_of_mem_Ioo {θ : ℝ} (hlo : -Real.pi < θ) (hhi : θ < Real.pi) :
    -1 < Real.cos θ := by
  have h := cos_lt_one_of_mem_Ioo (θ := θ + Real.pi) (by linarith) (by linarith)
  rw [Real.cos_add_pi] at h
  linarith

/-- **Monotone-CW Upper-to-Apex Separation (Left Side):**
For ANY monotone-CW segment `[a, b]` (`b ≥ a + 2`, `0 ≤ θ a - θ b ≤ 5π/6`) and ANY upper unit
neighbor `u = q_a + uVec (θ a + α)` with `α ∈ (0, π)`, **`1 < dist u q_b`**! -/
theorem monotone_cw_upper_apex_dist_gt_one_left {X : Finset Plane} (C : OuterBoundary X)
    (i₀ : Fin C.poly.verts.length) {a b : ℕ} (hab : a + 2 ≤ b) {α : ℝ}
    (hα0 : 0 < α) (hαpi : α < Real.pi)
    (hmono : ∀ k, a ≤ k → k < b → walkAngle C i₀ b ≤ walkAngle C i₀ k ∧ walkAngle C i₀ k ≤ walkAngle C i₀ a)
    (hspan_lo : 0 ≤ walkAngle C i₀ a - walkAngle C i₀ b)
    (hspan_hi : walkAngle C i₀ a - walkAngle C i₀ b ≤ 5 * Real.pi / 6) :
    let uA := qInt (C.poly.v (shiftVert C i₀ a)) (C.poly.v (shiftVert C i₀ (a + 1))) +
      uVec (walkAngle C i₀ a + α)
    let qB := qInt (C.poly.v (shiftVert C i₀ b)) (C.poly.v (shiftVert C i₀ (b + 1)))
    1 < dist uA qB ∧ dist uA qB ≠ 1 ∧ uA ≠ qB := by
  intro uA qB
  set θ := walkAngle C i₀
  set φ := (θ a + θ b) / 2
  set δ := (θ a - θ b) / 2
  have hδ0 : 0 ≤ δ := by dsimp only [δ]; linarith
  have hδhi : δ ≤ 5 * Real.pi / 12 := by dsimp only [δ]; linarith
  have hproj_q := apex_bisector_proj_eq C i₀ (by omega : a ≤ b)
  have hdA := dot_uVec_self (θ a + α) φ
  rw [show θ a + α - φ = α + δ by dsimp only [φ, δ]; ring] at hdA
  have hproj : (qB 0 - uA 0) * Real.cos φ + (qB 1 - uA 1) * Real.sin φ =
      (∑ k ∈ Finset.Ico a b, Real.cos (θ k - φ)) + Real.sqrt 3 * Real.sin δ - Real.cos (α + δ) := by
    dsimp only [uA]; simp only [PiLp.add_apply]; linarith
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
  have hcos_nn : 0 ≤ Real.cos δ := by linarith [cos_ge_quarter_of_le_five_pi_div_twelve hδ0 hδhi]
  have h2le : (2 : ℝ) ≤ ((b - a : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ b - a)
  have hba : 2 * Real.cos δ ≤ ((b - a : ℕ) : ℝ) * Real.cos δ := mul_le_mul_of_nonneg_right h2le hcos_nn
  have hge2 := two_cos_add_sqrt3_sin_ge_two hδ0 hδhi
  have hcos_lt : Real.cos (α + δ) < 1 := cos_lt_one_of_mem_Ioo (by linarith) (by linarith [Real.pi_pos])
  have hcs := dot_uVec_le_dist uA qB φ
  have hgt : 1 < dist uA qB := by linarith
  exact ⟨hgt, ne_of_gt hgt, fun h => by rw [h, dist_self] at hgt; linarith⟩

/-- **Monotone-CW Apex-to-Upper Separation (Right Side):**
For ANY monotone-CW segment `[a, b]` (`b ≥ a + 2`, `0 ≤ θ a - θ b ≤ 5π/6`) and ANY upper unit
neighbor `u = q_b + uVec (θ b + β)` with `β ∈ (0, π)`, **`1 < dist q_a u`**! -/
theorem monotone_cw_upper_apex_dist_gt_one_right {X : Finset Plane} (C : OuterBoundary X)
    (i₀ : Fin C.poly.verts.length) {a b : ℕ} (hab : a + 2 ≤ b) {β : ℝ}
    (hβ0 : 0 < β) (hβpi : β < Real.pi)
    (hmono : ∀ k, a ≤ k → k < b → walkAngle C i₀ b ≤ walkAngle C i₀ k ∧ walkAngle C i₀ k ≤ walkAngle C i₀ a)
    (hspan_lo : 0 ≤ walkAngle C i₀ a - walkAngle C i₀ b)
    (hspan_hi : walkAngle C i₀ a - walkAngle C i₀ b ≤ 5 * Real.pi / 6) :
    let qA := qInt (C.poly.v (shiftVert C i₀ a)) (C.poly.v (shiftVert C i₀ (a + 1)))
    let uB := qInt (C.poly.v (shiftVert C i₀ b)) (C.poly.v (shiftVert C i₀ (b + 1))) +
      uVec (walkAngle C i₀ b + β)
    1 < dist qA uB ∧ dist qA uB ≠ 1 ∧ qA ≠ uB := by
  intro qA uB
  set θ := walkAngle C i₀
  set φ := (θ a + θ b) / 2
  set δ := (θ a - θ b) / 2
  have hδ0 : 0 ≤ δ := by dsimp only [δ]; linarith
  have hδhi : δ ≤ 5 * Real.pi / 12 := by dsimp only [δ]; linarith
  have hproj_q := apex_bisector_proj_eq C i₀ (by omega : a ≤ b)
  have hdB := dot_uVec_self (θ b + β) φ
  rw [show θ b + β - φ = β - δ by dsimp only [φ, δ]; ring] at hdB
  have hproj : (uB 0 - qA 0) * Real.cos φ + (uB 1 - qA 1) * Real.sin φ =
      (∑ k ∈ Finset.Ico a b, Real.cos (θ k - φ)) + Real.sqrt 3 * Real.sin δ + Real.cos (β - δ) := by
    dsimp only [uB]; simp only [PiLp.add_apply]; linarith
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
  have hcos_nn : 0 ≤ Real.cos δ := by linarith [cos_ge_quarter_of_le_five_pi_div_twelve hδ0 hδhi]
  have h2le : (2 : ℝ) ≤ ((b - a : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ b - a)
  have hba : 2 * Real.cos δ ≤ ((b - a : ℕ) : ℝ) * Real.cos δ := mul_le_mul_of_nonneg_right h2le hcos_nn
  have hge2 := two_cos_add_sqrt3_sin_ge_two hδ0 hδhi
  have hcos_gt : -1 < Real.cos (β - δ) := neg_one_lt_cos_of_mem_Ioo (by linarith [Real.pi_pos]) (by linarith)
  have hcs := dot_uVec_le_dist qA uB φ
  have hgt : 1 < dist qA uB := by linarith
  exact ⟨hgt, ne_of_gt hgt, fun h => by rw [h, dist_self] at hgt; linarith⟩

/-- Exact elementary bound `1 ≤ cos δ + √3 sin δ` on `[0, 5π/12]`. -/
private lemma one_le_cos_add_sqrt3_sin {δ : ℝ} (h0 : 0 ≤ δ) (hhi : δ ≤ 5 * Real.pi / 12) :
    1 ≤ Real.cos δ + Real.sqrt 3 * Real.sin δ := by
  have hcos_nn : 0 ≤ Real.cos δ := by linarith [cos_ge_quarter_of_le_five_pi_div_twelve h0 hhi]
  have hsin_nn : 0 ≤ Real.sin δ := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3nn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hsc := Real.sin_sq_add_cos_sq δ
  have hnn : 0 ≤ Real.cos δ + Real.sqrt 3 * Real.sin δ :=
    add_nonneg hcos_nn (mul_nonneg hs3nn hsin_nn)
  have hprod : 0 ≤ 2 * Real.sqrt 3 * Real.cos δ * Real.sin δ :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hs3nn) hcos_nn) hsin_nn
  have hexp : (Real.cos δ + Real.sqrt 3 * Real.sin δ) ^ 2 =
      Real.cos δ ^ 2 + 2 * Real.sqrt 3 * Real.cos δ * Real.sin δ +
        Real.sqrt 3 ^ 2 * Real.sin δ ^ 2 := by ring
  have hsq : 1 ≤ (Real.cos δ + Real.sqrt 3 * Real.sin δ) ^ 2 := by
    rw [hexp, hsq3]; linarith [sq_nonneg (Real.sin δ)]
  by_contra hlt
  push Not at hlt
  have h1 : (Real.cos δ + Real.sqrt 3 * Real.sin δ) ^ 2 ≤
      (Real.cos δ + Real.sqrt 3 * Real.sin δ) * 1 := by
    rw [sq]; exact mul_le_mul_of_nonneg_left hlt.le hnn
  linarith

/-- Exact elementary bound `1 / 4 ≤ cos x` on `[-5π/12, π/3]`. -/
private lemma cos_ge_quarter_of_mem_Icc {x : ℝ}
    (hx1 : -5 * Real.pi / 12 ≤ x) (hx2 : x ≤ Real.pi / 3) : (1 / 4 : ℝ) ≤ Real.cos x := by
  by_cases hx0 : 0 ≤ x
  · exact cos_ge_quarter_of_le_five_pi_div_twelve hx0 (by linarith [Real.pi_pos])
  · push Not at hx0
    rw [← Real.cos_neg]
    exact cos_ge_quarter_of_le_five_pi_div_twelve (by linarith) (by linarith)

/-- **Monotone-CW Non-Consecutive Rhombus Apex Separation (`monotone_cw_tApex_dist_gt_one`):**
For ANY two non-consecutive merged rhombus apices `t_a = q_{a-1} + q_a - p_a` and
`t_b = q_{b-1} + q_b - p_b` (`a ≥ 1`, `b ≥ a + 2`) on a monotone-CW segment with
`0 ≤ θ a - θ (b - 1) ≤ 5π/6`, `0 ≤ θ (a - 1) - θ a ≤ π/3`, and `0 ≤ θ (b - 1) - θ b ≤ π/3`,
**`1 < dist t_a t_b`**! -/
theorem monotone_cw_tApex_dist_gt_one {X : Finset Plane} (C : OuterBoundary X)
    (i₀ : Fin C.poly.verts.length) {a b : ℕ} (ha : 1 ≤ a) (hab : a + 2 ≤ b)
    (hmono : ∀ k, a ≤ k → k < b - 1 →
      walkAngle C i₀ (b - 1) ≤ walkAngle C i₀ k ∧ walkAngle C i₀ k ≤ walkAngle C i₀ a)
    (hspan_lo : 0 ≤ walkAngle C i₀ a - walkAngle C i₀ (b - 1))
    (hspan_hi : walkAngle C i₀ a - walkAngle C i₀ (b - 1) ≤ 5 * Real.pi / 6)
    (hgL_lo : 0 ≤ walkAngle C i₀ (a - 1) - walkAngle C i₀ a)
    (hgL_hi : walkAngle C i₀ (a - 1) - walkAngle C i₀ a ≤ Real.pi / 3)
    (hgR_lo : 0 ≤ walkAngle C i₀ (b - 1) - walkAngle C i₀ b)
    (hgR_hi : walkAngle C i₀ (b - 1) - walkAngle C i₀ b ≤ Real.pi / 3) :
    let tA := qInt (C.poly.v (shiftVert C i₀ (a - 1))) (C.poly.v (shiftVert C i₀ a)) +
      qInt (C.poly.v (shiftVert C i₀ a)) (C.poly.v (shiftVert C i₀ (a + 1))) -
      C.poly.v (shiftVert C i₀ a)
    let tB := qInt (C.poly.v (shiftVert C i₀ (b - 1))) (C.poly.v (shiftVert C i₀ b)) +
      qInt (C.poly.v (shiftVert C i₀ b)) (C.poly.v (shiftVert C i₀ (b + 1))) -
      C.poly.v (shiftVert C i₀ b)
    1 < dist tA tB ∧ dist tA tB ≠ 1 ∧ tA ≠ tB := by
  intro tA tB
  set θ := walkAngle C i₀
  set φ := (θ a + θ (b - 1)) / 2
  set δ := (θ a - θ (b - 1)) / 2
  set γL := θ (a - 1) - θ a
  set γR := θ (b - 1) - θ b
  have hδ0 : 0 ≤ δ := by dsimp only [δ]; linarith
  have hδhi : δ ≤ 5 * Real.pi / 12 := by dsimp only [δ]; linarith
  have hqLm : qInt (C.poly.v (shiftVert C i₀ (a - 1))) (C.poly.v (shiftVert C i₀ a)) =
      C.poly.v (shiftVert C i₀ a) + uVec (θ (a - 1) + 2 * Real.pi / 3) := by
    have h := qInt_eq_add_uVec_right (walkAngle_edge_uVec C i₀ (a - 1))
    rwa [show a - 1 + 1 = a by omega] at h
  have hqRp : qInt (C.poly.v (shiftVert C i₀ b)) (C.poly.v (shiftVert C i₀ (b + 1))) =
      C.poly.v (shiftVert C i₀ b) + uVec (θ b + Real.pi / 3) :=
    qInt_eq_add_uVec_left (walkAngle_edge_uVec C i₀ b)
  have htA_eq : tA = qInt (C.poly.v (shiftVert C i₀ a)) (C.poly.v (shiftVert C i₀ (a + 1))) +
      uVec (θ (a - 1) + 2 * Real.pi / 3) := by
    dsimp only [tA]; rw [hqLm]; abel
  have htB_eq : tB = qInt (C.poly.v (shiftVert C i₀ (b - 1))) (C.poly.v (shiftVert C i₀ b)) +
      uVec (θ b + Real.pi / 3) := by
    dsimp only [tB]; rw [hqRp]; abel
  have hproj_q := apex_bisector_proj_eq C i₀ (a := a) (b := b - 1) (by omega)
  rw [show b - 1 + 1 = b by omega] at hproj_q
  have hdL := dot_uVec_self (θ (a - 1) + 2 * Real.pi / 3) φ
  have hdR := dot_uVec_self (θ b + Real.pi / 3) φ
  have hL_rew : θ (a - 1) + 2 * Real.pi / 3 - φ = Real.pi - (Real.pi / 3 - (δ + γL)) := by
    dsimp only [φ, δ, γL]; ring
  have hR_rew : θ b + Real.pi / 3 - φ = Real.pi / 3 - (δ + γR) := by
    dsimp only [φ, δ, γR]; ring
  rw [hL_rew, Real.cos_pi_sub] at hdL
  rw [hR_rew] at hdR
  have hproj : (tB 0 - tA 0) * Real.cos φ + (tB 1 - tA 1) * Real.sin φ =
      (∑ k ∈ Finset.Ico a (b - 1), Real.cos (θ k - φ)) + Real.sqrt 3 * Real.sin δ +
      Real.cos (Real.pi / 3 - (δ + γR)) + Real.cos (Real.pi / 3 - (δ + γL)) := by
    rw [htA_eq, htB_eq]; simp only [PiLp.add_apply]; linarith
  have hsum_lb : ((b - 1 - a : ℕ) : ℝ) * Real.cos δ ≤ ∑ k ∈ Finset.Ico a (b - 1), Real.cos (θ k - φ) := by
    have hc : ((b - 1 - a : ℕ) : ℝ) * Real.cos δ = ∑ _k ∈ Finset.Ico a (b - 1), Real.cos δ := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    rw [hc]
    refine Finset.sum_le_sum fun k hk => ?_
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
    obtain ⟨hlo, hhi⟩ := hmono k hk1 hk2
    have hmin := cos_ge_min_of_mem_Icc (α := -δ) (β := δ) (θ := θ k - φ)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      (by dsimp only [φ, δ]; linarith) (by dsimp only [φ, δ]; linarith)
    simpa [Real.cos_neg] using hmin
  have hcos_nn : 0 ≤ Real.cos δ := by linarith [cos_ge_quarter_of_le_five_pi_div_twelve hδ0 hδhi]
  have h1le : (1 : ℝ) ≤ ((b - 1 - a : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ b - 1 - a)
  have hba : Real.cos δ ≤ ((b - 1 - a : ℕ) : ℝ) * Real.cos δ := le_mul_of_one_le_left hcos_nn h1le
  have hcs1 : 1 ≤ Real.cos δ + Real.sqrt 3 * Real.sin δ := one_le_cos_add_sqrt3_sin hδ0 hδhi
  have hcL : (1 / 4 : ℝ) ≤ Real.cos (Real.pi / 3 - (δ + γL)) :=
    cos_ge_quarter_of_mem_Icc (by linarith) (by linarith)
  have hcR : (1 / 4 : ℝ) ≤ Real.cos (Real.pi / 3 - (δ + γR)) :=
    cos_ge_quarter_of_mem_Icc (by linarith) (by linarith)
  have hcs := dot_uVec_le_dist tA tB φ
  have hgt : 1 < dist tA tB := by linarith
  exact ⟨hgt, ne_of_gt hgt, fun h => by rw [h, dist_self] at hgt; linarith⟩

/-! ## Section 2: Single-Interval Internal `LeftEndpoint` & `RightEndpoint` Membership Lemmas -/

/-- Exact index identity `intVert C (cycShift r0 t) j = shiftVert C i₀ (off b + j)` for every `j`. -/
lemma intVert_eq_shiftVert {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r0 : Fin (numIntervals C)} {la k t : Nat} (ht : t ≤ k) (j : Nat) :
    intVert C (cycShift (numIntervals_pos C) r0 t) j =
      shiftVert C (winBaseIdx C r0 la) (winOffExt C r0 la k (blockOf la t) + j) := by
  have hsh := shiftVert_winOffExt_blockOf C r0 (la := la) (k := k) ht
  rw [← shiftVert_add, hsh]; rfl

/-- Boundary vertex `p_j` (`2 ≤ j ≤ D`) of non-`M1` interval `t` is a `.deep` `RightEndpoint`. -/
lemma interval_p_rightDeep {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {j : Nat} (hj2 : 2 ≤ j) (hjD : j ≤ intLen C (cycShift (numIntervals_pos C) r0 t)) :
    let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
    let b := blockOf rule.la t
    have hb : b < blocks.length := by
      rw [ruleBlocks_length]; by_cases h1 : rule.la = 1 <;> simp [b, blockOf, h1] <;> omega
    RightEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length b)
      (winOffExt C r0 rule.la rule.nodes.length (b + 1))
      (blocks[b]'hb) .deep (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) j)) := by
  intro blocks b hb
  have hstep : winOffExt C r0 rule.la rule.nodes.length (b + 1) =
      winOffExt C r0 rule.la rule.nodes.length b + intLen C (cycShift (numIntervals_pos C) r0 t) :=
    winOffExt_blockOf_succ C r0 ht
  have hget : blocks[b]'hb = nodeGeom (rule.nodes[t]'ht) :=
    ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht
  rw [intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) (le_of_lt ht) j]
  exact RightEndpoint.pDeep (winOffExt C r0 rule.la rule.nodes.length b + j)
    (by omega) (by omega) (by rw [hget]; exact (hg.hmatch t ht).1) (by rw [hget]; exact hnm1)

/-- Boundary vertex `p_j` (`j + 2 ≤ D`) of non-`M1` interval `t` is a `.deep` `LeftEndpoint`. -/
lemma interval_p_leftDeep {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {j : Nat} (hjD : j + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t)) :
    let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
    let b := blockOf rule.la t
    have hb : b < blocks.length := by
      rw [ruleBlocks_length]; by_cases h1 : rule.la = 1 <;> simp [b, blockOf, h1] <;> omega
    LeftEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length b)
      (winOffExt C r0 rule.la rule.nodes.length (b + 1))
      (blocks[b]'hb) .deep (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) j)) := by
  intro blocks b hb
  have hstep : winOffExt C r0 rule.la rule.nodes.length (b + 1) =
      winOffExt C r0 rule.la rule.nodes.length b + intLen C (cycShift (numIntervals_pos C) r0 t) :=
    winOffExt_blockOf_succ C r0 ht
  have hget : blocks[b]'hb = nodeGeom (rule.nodes[t]'ht) :=
    ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht
  rw [intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) (le_of_lt ht) j]
  exact LeftEndpoint.pDeep (winOffExt C r0 rule.la rule.nodes.length b + j)
    (by omega) (by omega) (by rw [hget]; exact (hg.hmatch t ht).1) (by rw [hget]; exact hnm1)

/-- Penultimate boundary vertex `p_{D-1}` of interval `t` is a `.p1` `LeftEndpoint`. -/
lemma interval_p_leftP1 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    {t : Nat} (ht : t < rule.nodes.length) :
    let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
    let b := blockOf rule.la t
    have hb : b < blocks.length := by
      rw [ruleBlocks_length]; by_cases h1 : rule.la = 1 <;> simp [b, blockOf, h1] <;> omega
    LeftEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length b)
      (winOffExt C r0 rule.la rule.nodes.length (b + 1))
      (blocks[b]'hb) .p1
      (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t) - 1))) := by
  intro blocks b hb
  have hpos := intLen_pos C (cycShift (numIntervals_pos C) r0 t)
  have hstep : winOffExt C r0 rule.la rule.nodes.length (b + 1) =
      winOffExt C r0 rule.la rule.nodes.length b + intLen C (cycShift (numIntervals_pos C) r0 t) :=
    winOffExt_blockOf_succ C r0 ht
  rw [intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) (le_of_lt ht),
    show winOffExt C r0 rule.la rule.nodes.length b + (intLen C (cycShift (numIntervals_pos C) r0 t) - 1) =
      winOffExt C r0 rule.la rule.nodes.length (b + 1) - 1 by omega]
  exact LeftEndpoint.p1 (by omega)

/-- Triangle apex `q_j` (`1 ≤ j < D`) of non-`M1` interval `t` is a `.deep` `RightEndpoint`. -/
lemma interval_q_rightDeep {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {j : Nat} (hj1 : 1 ≤ j) (hjD : j < intLen C (cycShift (numIntervals_pos C) r0 t))
    (htri : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j)) :
    let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
    let b := blockOf rule.la t
    have hb : b < blocks.length := by
      rw [ruleBlocks_length]; by_cases h1 : rule.la = 1 <;> simp [b, blockOf, h1] <;> omega
    RightEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length b)
      (winOffExt C r0 rule.la rule.nodes.length (b + 1))
      (blocks[b]'hb) .deep
      (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) j))
            (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (j + 1)))) := by
  intro blocks b hb
  have hstep : winOffExt C r0 rule.la rule.nodes.length (b + 1) =
      winOffExt C r0 rule.la rule.nodes.length b + intLen C (cycShift (numIntervals_pos C) r0 t) :=
    winOffExt_blockOf_succ C r0 ht
  have hget : blocks[b]'hb = nodeGeom (rule.nodes[t]'ht) :=
    ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht
  have hshj := intVert_eq_shiftVert (C := C) (r0 := r0) (la := rule.la) (k := rule.nodes.length) (le_of_lt ht) j
  have hshj1 := intVert_eq_shiftVert (C := C) (r0 := r0) (la := rule.la) (k := rule.nodes.length) (le_of_lt ht) (j + 1)
  rw [hshj, hshj1, ← Nat.add_assoc]
  exact RightEndpoint.qDeep (winOffExt C r0 rule.la rule.nodes.length b + j)
    (by omega) (by omega) (by rw [hget]; exact (hg.hmatch t ht).1) (by rw [hget]; exact hnm1)
    (by rwa [← hshj])

/-- Triangle apex `q_j` (`j + 2 ≤ D`) of non-`M1` interval `t` is a `.deep` `LeftEndpoint`. -/
lemma interval_q_leftDeep {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {j : Nat} (hjD : j + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (htri : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j)) :
    let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
    let b := blockOf rule.la t
    have hb : b < blocks.length := by
      rw [ruleBlocks_length]; by_cases h1 : rule.la = 1 <;> simp [b, blockOf, h1] <;> omega
    LeftEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length b)
      (winOffExt C r0 rule.la rule.nodes.length (b + 1))
      (blocks[b]'hb) .deep
      (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) j))
            (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (j + 1)))) := by
  intro blocks b hb
  have hstep : winOffExt C r0 rule.la rule.nodes.length (b + 1) =
      winOffExt C r0 rule.la rule.nodes.length b + intLen C (cycShift (numIntervals_pos C) r0 t) :=
    winOffExt_blockOf_succ C r0 ht
  have hget : blocks[b]'hb = nodeGeom (rule.nodes[t]'ht) :=
    ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht
  have hshj := intVert_eq_shiftVert (C := C) (r0 := r0) (la := rule.la) (k := rule.nodes.length) (le_of_lt ht) j
  have hshj1 := intVert_eq_shiftVert (C := C) (r0 := r0) (la := rule.la) (k := rule.nodes.length) (le_of_lt ht) (j + 1)
  rw [hshj, hshj1, ← Nat.add_assoc]
  exact LeftEndpoint.qDeep (winOffExt C r0 rule.la rule.nodes.length b + j)
    (by omega) (by omega) (by rw [hget]; exact (hg.hmatch t ht).1) (by rw [hget]; exact hnm1)
    (by rwa [← hshj])

/-- Final triangle apex `q_{D-1}` of interval `t` (`tL = true`) is a `.q0` `LeftEndpoint`. -/
lemma interval_q_leftQ0 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    {t : Nat} (ht : t < rule.nodes.length)
    (htL : (nodeGeom (rule.nodes[t]'ht)).tL = true) :
    let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
    let b := blockOf rule.la t
    let r := cycShift (numIntervals_pos C) r0 t
    have hb : b < blocks.length := by
      rw [ruleBlocks_length]; by_cases h1 : rule.la = 1 <;> simp [b, blockOf, h1] <;> omega
    LeftEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length b)
      (winOffExt C r0 rule.la rule.nodes.length (b + 1))
      (blocks[b]'hb) .q0
      (qInt (C.poly.v (intVert C r (intLen C r - 1))) (C.poly.v (intVert C r (intLen C r)))) := by
  intro blocks b r hb
  have hpos := intLen_pos C r
  have hstep : winOffExt C r0 rule.la rule.nodes.length (b + 1) =
      winOffExt C r0 rule.la rule.nodes.length b + intLen C r :=
    winOffExt_blockOf_succ C r0 ht
  have hget : blocks[b]'hb = nodeGeom (rule.nodes[t]'ht) :=
    ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht
  have hsh1 := intVert_eq_shiftVert (C := C) (r0 := r0) (la := rule.la) (k := rule.nodes.length) (le_of_lt ht) (intLen C r - 1)
  have hsh2 := intVert_eq_shiftVert (C := C) (r0 := r0) (la := rule.la) (k := rule.nodes.length) (le_of_lt ht) (intLen C r)
  dsimp only [r] at hsh1 hsh2 ⊢
  rw [hsh1, hsh2,
    show winOffExt C r0 rule.la rule.nodes.length b + (intLen C r - 1) =
      winOffExt C r0 rule.la rule.nodes.length (b + 1) - 1 by omega,
    show winOffExt C r0 rule.la rule.nodes.length b + intLen C r =
      winOffExt C r0 rule.la rule.nodes.length (b + 1) by omega]
  exact LeftEndpoint.q0 (by omega) (Or.inl (by rw [hget]; exact htL))

/-- Merged rhombus apex `t_{j+1} = q_j + q_{j+1} - p_{j+1}` (`1 ≤ j`, `j + 2 ≤ D`, `hasT = true`)
is a `.deep` `RightEndpoint`. -/
lemma interval_tApex_rightDeep {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    {j : Nat} (hj1 : 1 ≤ j) (hjD : j + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (htri0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (htri1 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (j + 1)))
    (hang : walkAngle C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + j) -
      walkAngle C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + (j + 1)) ≤ Real.pi / 3) :
    let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
    let b := blockOf rule.la t
    let r := cycShift (numIntervals_pos C) r0 t
    have hb : b < blocks.length := by
      rw [ruleBlocks_length]; by_cases h1 : rule.la = 1 <;> simp [b, blockOf, h1] <;> omega
    RightEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length b)
      (winOffExt C r0 rule.la rule.nodes.length (b + 1))
      (blocks[b]'hb) .deep
      (qInt (C.poly.v (intVert C r j)) (C.poly.v (intVert C r (j + 1))) +
       qInt (C.poly.v (intVert C r (j + 1))) (C.poly.v (intVert C r (j + 2))) -
       C.poly.v (intVert C r (j + 1))) := by
  intro blocks b r hb
  have hstep : winOffExt C r0 rule.la rule.nodes.length (b + 1) =
      winOffExt C r0 rule.la rule.nodes.length b + intLen C r :=
    winOffExt_blockOf_succ C r0 ht
  have hget : blocks[b]'hb = nodeGeom (rule.nodes[t]'ht) :=
    ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht
  have hsh0 := intVert_eq_shiftVert (C := C) (r0 := r0) (la := rule.la) (k := rule.nodes.length) (le_of_lt ht) j
  have hsh1 := intVert_eq_shiftVert (C := C) (r0 := r0) (la := rule.la) (k := rule.nodes.length) (le_of_lt ht) (j + 1)
  have hsh2 := intVert_eq_shiftVert (C := C) (r0 := r0) (la := rule.la) (k := rule.nodes.length) (le_of_lt ht) (j + 2)
  have heq1 : winOffExt C r0 rule.la rule.nodes.length b + (j + 1) =
      (winOffExt C r0 rule.la rule.nodes.length b + j) + 1 := by omega
  have heq2 : winOffExt C r0 rule.la rule.nodes.length b + (j + 2) =
      (winOffExt C r0 rule.la rule.nodes.length b + j) + 2 := by omega
  dsimp only [r] at hsh0 hsh1 hsh2 hstep ⊢
  rw [hsh0, hsh1, hsh2, heq1, heq2]
  exact RightEndpoint.tApex (winOffExt C r0 rule.la rule.nodes.length b + j)
    (by rw [hget]; exact hhasT) (by omega) (by omega)
    (by rw [hget]; exact (hg.hmatch t ht).1) (by rw [hget]; exact hnm1)
    (by rwa [← hsh0]) (by rw [← heq1, ← hsh1]; exact htri1) (by rwa [← heq1])

/-- Merged rhombus apex `t_{j+1} = q_j + q_{j+1} - p_{j+1}` (`j + 3 ≤ D`, `hasT = true`)
is a `.deep` `LeftEndpoint`. -/
lemma interval_tApex_leftDeep {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    {j : Nat} (hjD : j + 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (htri0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (htri1 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (j + 1)))
    (hang : walkAngle C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + j) -
      walkAngle C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + (j + 1)) ≤ Real.pi / 3) :
    let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
    let b := blockOf rule.la t
    let r := cycShift (numIntervals_pos C) r0 t
    have hb : b < blocks.length := by
      rw [ruleBlocks_length]; by_cases h1 : rule.la = 1 <;> simp [b, blockOf, h1] <;> omega
    LeftEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length b)
      (winOffExt C r0 rule.la rule.nodes.length (b + 1))
      (blocks[b]'hb) .deep
      (qInt (C.poly.v (intVert C r j)) (C.poly.v (intVert C r (j + 1))) +
       qInt (C.poly.v (intVert C r (j + 1))) (C.poly.v (intVert C r (j + 2))) -
       C.poly.v (intVert C r (j + 1))) := by
  intro blocks b r hb
  have hstep : winOffExt C r0 rule.la rule.nodes.length (b + 1) =
      winOffExt C r0 rule.la rule.nodes.length b + intLen C r :=
    winOffExt_blockOf_succ C r0 ht
  have hget : blocks[b]'hb = nodeGeom (rule.nodes[t]'ht) :=
    ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht
  have hsh0 := intVert_eq_shiftVert (C := C) (r0 := r0) (la := rule.la) (k := rule.nodes.length) (le_of_lt ht) j
  have hsh1 := intVert_eq_shiftVert (C := C) (r0 := r0) (la := rule.la) (k := rule.nodes.length) (le_of_lt ht) (j + 1)
  have hsh2 := intVert_eq_shiftVert (C := C) (r0 := r0) (la := rule.la) (k := rule.nodes.length) (le_of_lt ht) (j + 2)
  have heq1 : winOffExt C r0 rule.la rule.nodes.length b + (j + 1) =
      (winOffExt C r0 rule.la rule.nodes.length b + j) + 1 := by omega
  have heq2 : winOffExt C r0 rule.la rule.nodes.length b + (j + 2) =
      (winOffExt C r0 rule.la rule.nodes.length b + j) + 2 := by omega
  dsimp only [r] at hsh0 hsh1 hsh2 hstep ⊢
  rw [hsh0, hsh1, hsh2, heq1, heq2]
  exact LeftEndpoint.tApex (winOffExt C r0 rule.la rule.nodes.length b + j)
    (by rw [hget]; exact hhasT) (by omega) (by omega)
    (by rw [hget]; exact (hg.hmatch t ht).1) (by rw [hget]; exact hnm1)
    (by rwa [← hsh0]) (by rw [← heq1, ← hsh1]; exact htri1) (by rwa [← heq1])

/-- Exact direction-angle bounds for the 5th neighbor `u₅` at a degree-5 tri-tri vertex `shiftVert i₀ (m + 1)`. -/
lemma tri_tri_u5_angle_bounds {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (i₀ : Fin C.poly.verts.length) (m : ℕ)
    (htriL : isTriEdge M.X C (shiftVert C i₀ m))
    (htriR : isTriEdge M.X C (shiftVert C i₀ (m + 1)))
    {u : Plane} (hu_nb : u ∈ unitNbs M.X (C.poly.v (shiftVert C i₀ (m + 1))))
    (hu_ne_pP : u ≠ C.poly.v (shiftVert C i₀ m))
    (hu_ne_pN : u ≠ C.poly.v (shiftVert C i₀ (m + 2)))
    (hu_ne_qL : u ≠ qInt (C.poly.v (shiftVert C i₀ m)) (C.poly.v (shiftVert C i₀ (m + 1))))
    (hu_ne_qR : u ≠ qInt (C.poly.v (shiftVert C i₀ (m + 1))) (C.poly.v (shiftVert C i₀ (m + 2)))) :
    let i := shiftVert C i₀ (m + 1)
    let γ := walkAngle C i₀ (m + 1) +
      ccwAngle (dirVec (C.poly.v i) (C.poly.v (C.poly.next i))) (dirVec (C.poly.v i) u)
    u = C.poly.v i + uVec γ ∧
    walkAngle C i₀ (m + 1) + 2 * Real.pi / 3 ≤ γ ∧
    γ ≤ walkAngle C i₀ m + Real.pi / 3 := by
  intro i γ
  set p := C.poly.v i
  set pP := C.poly.v (shiftVert C i₀ m)
  set pN := C.poly.v (shiftVert C i₀ (m + 2))
  set qL := qInt pP p
  set qR := qInt p pN
  have hnext : C.poly.next i = shiftVert C i₀ (m + 2) := shiftVert_next C i₀ (m + 1)
  have hprev : C.poly.prev i = shiftVert C i₀ m := by
    change C.poly.prev (shiftVert C i₀ (m + 1)) = shiftVert C i₀ m
    rw [← shiftVert_next C i₀ m, C.poly.prev_next]
  have hdp : dist pP p = 1 := by
    have := C.edge_dist_one (shiftVert C i₀ m); rwa [shiftVert_next] at this
  have hdn : dist p pN = 1 := by
    have := C.edge_dist_one i; rwa [hnext] at this
  have hdu : dist p u = 1 := (Finset.mem_filter.mp hu_nb).2
  have huX : u ∈ M.X := (Finset.mem_filter.mp hu_nb).1
  have hqLX : qL ∈ M.X := by unfold isTriEdge at htriL; rwa [shiftVert_next] at htriL
  have hqRX : qR ∈ M.X := by unfold isTriEdge at htriR; rwa [shiftVert_next] at htriR
  have hqLd := qInt_dists hdp
  have hqRd := qInt_dists hdn
  have hα_rep : u = p + uVec γ := by
    have := bdNb_eq_add_uVec C i₀ (m + 1) hdu
    dsimp only at this
    rwa [← hnext] at this
  have heN : (dirVec p pN) 0 ^ 2 + (dirVec p pN) 1 ^ 2 = 1 :=
    dirVec_unit (by dsimp only [p, pN]; rw [← hnext]; exact C.poly.v_ne_next i)
  have heP : (dirVec p pP) 0 ^ 2 + (dirVec p pP) 1 ^ 2 = 1 :=
    dirVec_unit (by dsimp only [p, pP]; rw [← hprev]; exact C.poly.v_ne_prev i)
  have heu : (dirVec p u) 0 ^ 2 + (dirVec p u) 1 ^ 2 = 1 := dirVec_unit (dist_ne_zero.mp (by rw [hdu]; norm_num))
  have heqR : (dirVec p qR) 0 ^ 2 + (dirVec p qR) 1 ^ 2 = 1 := dirVec_unit (dist_ne_zero.mp (by rw [hqRd.1]; norm_num))
  have heqL : (dirVec p qL) 0 ^ 2 + (dirVec p qL) 1 ^ 2 = 1 := dirVec_unit (dist_ne_zero.mp (by rw [hqLd.2]; norm_num))
  have hα_le_poly : ccwAngle (dirVec p pN) (dirVec p u) ≤ C.poly.polyAngle i := by
    have := C.nb_in_sector i u hu_nb; rwa [hnext] at this
  have hα_ge_pi3 : Real.pi / 3 ≤ ccwAngle (dirVec p pN) (dirVec p u) :=
    (ccwAngle_unit_nb_bounds hdn hdu (M.hX (C.mem_X _) huX hu_ne_pN.symm)).1
  have hqR_ang : ccwAngle (dirVec p pN) (dirVec p qR) = Real.pi / 3 := ccwAngle_qInt_left hdn
  have hqL_ang : ccwAngle (dirVec p qL) (dirVec p pP) = Real.pi / 3 := ccwAngle_qInt_right hdp
  have hsep_R := ccwAngle_unit_nb_bounds hqRd.1 hdu (M.hX hqRX huX hu_ne_qR.symm)
  have hadd_R := ccwAngle_add heN heqR heu (by rw [hqR_ang]; exact hα_ge_pi3)
  have hα_ge_2pi3 : 2 * Real.pi / 3 ≤ ccwAngle (dirVec p pN) (dirVec p u) := by
    rw [← hadd_R, hqR_ang]; linarith [hsep_R.1]
  have hadd_poly := ccwAngle_add heN heu heP (by
    simpa [SimplePoly.polyAngle, hnext, hprev] using hα_le_poly)
  have hβ_ge_pi3 : Real.pi / 3 ≤ ccwAngle (dirVec p u) (dirVec p pP) :=
    (ccwAngle_unit_nb_bounds hdu (by rwa [dist_comm]) (M.hX huX (C.mem_X _) hu_ne_pP)).1
  have hsep_L := ccwAngle_unit_nb_bounds hdu hqLd.2 (M.hX huX hqLX hu_ne_qL)
  have hadd_L : ccwAngle (dirVec p u) (dirVec p qL) + ccwAngle (dirVec p qL) (dirVec p pP) =
      ccwAngle (dirVec p u) (dirVec p pP) := by
    have h1 := ccwAngle_add heu heqL heP (by
      have hqL_nb : qL ∈ unitNbs M.X p := Finset.mem_filter.mpr ⟨hqLX, hqLd.2⟩
      have hqL_sec := C.nb_in_sector i qL hqL_nb
      have hadd_qL := ccwAngle_add heN heqL heP (by
        simpa [SimplePoly.polyAngle, hnext, hprev] using hqL_sec)
      have hqL_lt : ccwAngle (dirVec p pN) (dirVec p u) ≤ ccwAngle (dirVec p pN) (dirVec p qL) := by
        linarith
      have hsub := ccwAngle_add heN heu heqL hqL_lt
      linarith)
    exact h1
  have hβ_ge_2pi3 : 2 * Real.pi / 3 ≤ ccwAngle (dirVec p u) (dirVec p pP) := by
    rw [← hadd_L, hqL_ang]; linarith [hsep_L.1]
  have hwa := walkAngle_succ C i₀ m
  have hpoly_eq : C.poly.polyAngle i = ccwAngle (dirVec p pN) (dirVec p pP) := by
    unfold SimplePoly.polyAngle; simp [p, pN, pP, hnext, hprev]
  refine ⟨hα_rep, ?_, ?_⟩
  · dsimp only [γ]; rw [hnext]; linarith
  · dsimp only [γ]; rw [hnext]; linarith

/-- Degree-5 tri-tri interior neighbor `u₅` at `p_c` (`1 ≤ c < D`) is a `.deep` `RightEndpoint` and `LeftEndpoint`. -/
lemma interval_u5_endpoints {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {c : Nat} (hc1 : 1 ≤ c) (hcD : c < intLen C (cycShift (numIntervals_pos C) r0 t))
    (htriL : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (c - 1)))
    (htriR : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) c))
    {u : Plane} (hu_nb : u ∈ unitNbs M.X (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) c)))
    (hu_ne_pP : u ≠ C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (c - 1)))
    (hu_ne_pN : u ≠ C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (c + 1)))
    (hu_ne_qL : u ≠ qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (c - 1)))
      (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) c)))
    (hu_ne_qR : u ≠ qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) c))
      (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (c + 1)))) :
    let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
    let b := blockOf rule.la t
    have hb : b < blocks.length := by
      rw [ruleBlocks_length]; by_cases h1 : rule.la = 1 <;> simp [b, blockOf, h1] <;> omega
    LeftEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length b)
      (winOffExt C r0 rule.la rule.nodes.length (b + 1))
      (blocks[b]'hb) .deep u ∧
    RightEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length b)
      (winOffExt C r0 rule.la rule.nodes.length (b + 1))
      (blocks[b]'hb) .deep u := by
  intro blocks b hb
  let i₀ := winBaseIdx C r0 rule.la
  let off := winOffExt C r0 rule.la rule.nodes.length
  let m := off b + (c - 1)
  have hoff0 : off b = winOffExt C r0 rule.la rule.nodes.length b := rfl
  have hoff1 : off (b + 1) = winOffExt C r0 rule.la rule.nodes.length (b + 1) := rfl
  have hm_def : m = off b + (c - 1) := rfl
  have hm1 : m + 1 = off b + c := by omega
  have hm2 : m + 2 = off b + (c + 1) := by omega
  have hstep : off (b + 1) = off b + intLen C (cycShift (numIntervals_pos C) r0 t) :=
    winOffExt_blockOf_succ C r0 ht
  have hget : blocks[b]'hb = nodeGeom (rule.nodes[t]'ht) :=
    ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht
  have hsh_m : shiftVert C i₀ m = intVert C (cycShift (numIntervals_pos C) r0 t) (c - 1) :=
    (intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) (le_of_lt ht) (c - 1)).symm
  have hsh_m1 : shiftVert C i₀ (m + 1) = intVert C (cycShift (numIntervals_pos C) r0 t) c := by
    rw [hm1]; exact (intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) (le_of_lt ht) c).symm
  have hsh_m2 : shiftVert C i₀ (m + 2) = intVert C (cycShift (numIntervals_pos C) r0 t) (c + 1) := by
    rw [hm2]; exact (intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) (le_of_lt ht) (c + 1)).symm
  have htriL' : isTriEdge M.X C (shiftVert C i₀ m) := by rw [hsh_m]; exact htriL
  have htriR' : isTriEdge M.X C (shiftVert C i₀ (m + 1)) := by rw [hsh_m1]; exact htriR
  obtain ⟨hrep, hlo, hhi⟩ := tri_tri_u5_angle_bounds C i₀ m htriL' htriR'
    (by rwa [hsh_m1]) (by rwa [hsh_m]) (by rwa [hsh_m2])
    (by rwa [hsh_m, hsh_m1]) (by rwa [hsh_m1, hsh_m2])
  constructor
  · exact LeftEndpoint.intNbTri (m + 1) m _ u (by omega) (by omega) (by omega) (by omega)
      (by rw [hget]; exact (hg.hmatch t ht).1) (by rw [hget]; exact hnm1) htriL' htriR' hrep hlo hhi
  · exact RightEndpoint.intNbTri (m + 1) (m + 1) _ u (by omega) (by omega) (le_refl _) (by omega)
      (by rw [hget]; exact (hg.hmatch t ht).1) (by rw [hget]; exact hnm1)
      (by simpa [Nat.add_sub_cancel] using htriL') htriR' hrep hlo (by simpa [Nat.add_sub_cancel] using hhi)

/-- Mid-non-tri left-corner interior neighbor `w_A` (`1 ≤ e`, `e + 1 < D`, `¬ isTriEdge e`, `tri(e-1)`, `tri(e+1)`)
is a `.deep` `LeftEndpoint`! -/
lemma interval_midnt_wA_leftDeep {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {e : Nat} (he1 : 1 ≤ e) (heD : e + 1 < intLen C (cycShift (numIntervals_pos C) r0 t))
    (hnt : ¬ isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) e))
    (htriL : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (e - 1)))
    (htriR : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (e + 1)))
    {wA : Plane} (hwA_int : wA ∈ bdIntNbs M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) e))
    (hwA_ne_qL : wA ≠ qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (e - 1)))
      (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) e))) :
    let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
    let b := blockOf rule.la t
    have hb : b < blocks.length := by
      rw [ruleBlocks_length]; by_cases h1 : rule.la = 1 <;> simp [b, blockOf, h1] <;> omega
    LeftEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length b)
      (winOffExt C r0 rule.la rule.nodes.length (b + 1))
      (blocks[b]'hb) .deep wA := by
  intro blocks b hb
  let i₀ := winBaseIdx C r0 rule.la
  let off := winOffExt C r0 rule.la rule.nodes.length
  let m := off b + (e - 1)
  have hoff0 : off b = winOffExt C r0 rule.la rule.nodes.length b := rfl
  have hoff1 : off (b + 1) = winOffExt C r0 rule.la rule.nodes.length (b + 1) := rfl
  have hm_def : m = off b + (e - 1) := rfl
  have hm1 : m + 1 = off b + e := by omega
  have hm2 : m + 2 = off b + (e + 1) := by omega
  have hstep : off (b + 1) = off b + intLen C (cycShift (numIntervals_pos C) r0 t) :=
    winOffExt_blockOf_succ C r0 ht
  have hget : blocks[b]'hb = nodeGeom (rule.nodes[t]'ht) :=
    ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht
  have hsh_m : shiftVert C i₀ m = intVert C (cycShift (numIntervals_pos C) r0 t) (e - 1) :=
    (intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) (le_of_lt ht) (e - 1)).symm
  have hsh_m1 : shiftVert C i₀ (m + 1) = intVert C (cycShift (numIntervals_pos C) r0 t) e := by
    rw [hm1]; exact (intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) (le_of_lt ht) e).symm
  have hsh_m2 : shiftVert C i₀ (m + 2) = intVert C (cycShift (numIntervals_pos C) r0 t) (e + 1) := by
    rw [hm2]; exact (intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) (le_of_lt ht) (e + 1)).symm
  have hdegA : 4 ≤ (unitNbs M.X (C.poly.v (shiftVert C i₀ (m + 1)))).card := by
    rw [hsh_m1]; exact intVert_interior_deg_ge_four C _ (by omega) (by omega)
  have hdegB : 4 ≤ (unitNbs M.X (C.poly.v (shiftVert C i₀ (m + 2)))).card := by
    rw [hsh_m2]; exact intVert_interior_deg_ge_four C _ (by omega) (by omega)
  have hwA_int' : wA ∈ bdIntNbs M.X C (shiftVert C i₀ (m + 1)) := by rwa [hsh_m1]
  have hwA_nb : wA ∈ unitNbs M.X (C.poly.v (shiftVert C i₀ (m + 1))) := bdIntNbs_subset C _ hwA_int'
  have hdu : dist (C.poly.v (shiftVert C i₀ (m + 1))) wA = 1 := (Finset.mem_filter.mp hwA_nb).2
  have hnext : C.poly.next (shiftVert C i₀ (m + 1)) = shiftVert C i₀ (m + 2) := shiftVert_next C i₀ (m + 1)
  have hprev : C.poly.prev (shiftVert C i₀ (m + 1)) = shiftVert C i₀ m := by
    have := shiftVert_next C i₀ m; rw [← this, C.poly.prev_next]
  have hrep := bdNb_eq_add_uVec C i₀ (m + 1) hdu
  dsimp only at hrep; rw [← hnext] at hrep
  have hlo_eR := midnt_wA_angle_ge C i₀ m (by rwa [hsh_m1]) (by omega) hdegB hwA_int'
  have hsec := bdIntNb_angle_mem_sector M.hX C i₀ m (by omega) hwA_int'
  have hlo_c : walkAngle C i₀ (m + 1) + Real.pi / 3 ≤
      walkAngle C i₀ (m + 1) + ccwAngle (dirVec (C.poly.v (shiftVert C i₀ (m + 1)))
        (C.poly.v (C.poly.next (shiftVert C i₀ (m + 1))))) (dirVec (C.poly.v (shiftVert C i₀ (m + 1))) wA) := by
    have := (bdFlank_spec M.hX C (shiftVert C i₀ (m + 1)) (by omega)).2.2.2.2.1
    linarith [hsec.1]
  -- Upper bound `γ ≤ walkAngle m + π/3` since `q_L` is at `polyAngle - π/3` and `wA ≠ q_L`:
  have hhi_eL : walkAngle C i₀ (m + 1) + ccwAngle (dirVec (C.poly.v (shiftVert C i₀ (m + 1)))
        (C.poly.v (C.poly.next (shiftVert C i₀ (m + 1))))) (dirVec (C.poly.v (shiftVert C i₀ (m + 1))) wA) ≤
      walkAngle C i₀ m + Real.pi / 3 := by
    set iA := shiftVert C i₀ (m + 1)
    set p := C.poly.v iA
    set pP := C.poly.v (shiftVert C i₀ m)
    set pN := C.poly.v (C.poly.next iA)
    set qL := qInt pP p
    have hdp : dist pP p = 1 := by
      have := C.edge_dist_one (shiftVert C i₀ m); rwa [shiftVert_next] at this
    have hqLd := qInt_dists hdp
    have hqLX : qL ∈ M.X := by
      unfold isTriEdge at htriL; rw [← hsh_m, shiftVert_next] at htriL; exact htriL
    have heN : (dirVec p pN) 0 ^ 2 + (dirVec p pN) 1 ^ 2 = 1 := dirVec_unit (C.poly.v_ne_next iA)
    have heP : (dirVec p pP) 0 ^ 2 + (dirVec p pP) 1 ^ 2 = 1 :=
      dirVec_unit (by dsimp only [p, pP]; rw [← hprev]; exact C.poly.v_ne_prev iA)
    have hew : (dirVec p wA) 0 ^ 2 + (dirVec p wA) 1 ^ 2 = 1 :=
      dirVec_unit (dist_ne_zero.mp (by rw [hdu]; norm_num))
    have heqL : (dirVec p qL) 0 ^ 2 + (dirVec p qL) 1 ^ 2 = 1 :=
      dirVec_unit (dist_ne_zero.mp (by rw [hqLd.2]; norm_num))
    have hqL_ang : ccwAngle (dirVec p qL) (dirVec p pP) = Real.pi / 3 := ccwAngle_qInt_right hdp
    have hw_sec := C.nb_in_sector iA wA hwA_nb
    have hadd_poly := ccwAngle_add heN hew heP (by simpa [SimplePoly.polyAngle, hprev] using hw_sec)
    have hsep_L := ccwAngle_unit_nb_bounds hdu hqLd.2 (M.hX (Finset.mem_filter.mp hwA_nb).1 hqLX
      (by rw [← hsh_m, ← hsh_m1] at hwA_ne_qL; exact hwA_ne_qL))
    have hβ_ge_pi3 : Real.pi / 3 ≤ ccwAngle (dirVec p wA) (dirVec p pP) := by
      have hw_ne_pP : wA ≠ pP := fun h =>
        (Finset.mem_erase.mp hwA_int').1 (by rw [h, hprev])
      exact (ccwAngle_unit_nb_bounds hdu (by rwa [dist_comm]) (M.hX (Finset.mem_filter.mp hwA_nb).1 (C.mem_X _) hw_ne_pP)).1
    have hqL_sec := C.nb_in_sector iA qL (Finset.mem_filter.mpr ⟨hqLX, hqLd.2⟩)
    have hadd_qL := ccwAngle_add heN heqL heP (by simpa [SimplePoly.polyAngle, hprev] using hqL_sec)
    have hadd_L := ccwAngle_add hew heqL heP (by
      have hsub := ccwAngle_add heN hew heqL (by linarith)
      linarith)
    have hwa := walkAngle_succ C i₀ m
    have hpoly_eq : C.poly.polyAngle iA = ccwAngle (dirVec p pN) (dirVec p pP) := by
      unfold SimplePoly.polyAngle; simp [p, pN, pP, hprev]
    linarith [hsep_L.1]
  exact LeftEndpoint.intNbMidNt (m + 1) m (m + 2) _ wA (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw [hget]; exact (hg.hmatch t ht).1) (by rw [hget]; exact hnm1)
    (by rwa [hsh_m]) (by rwa [hsh_m2]) hrep hlo_c hlo_eR hhi_eL

/-- Mid-non-tri right-corner interior neighbor `w_B` (`1 ≤ e`, `e + 1 < D`, `¬ isTriEdge e`, `tri(e-1)`, `tri(e+1)`)
is a `.deep` `RightEndpoint`! -/
lemma interval_midnt_wB_rightDeep {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {e : Nat} (he1 : 1 ≤ e) (heD : e + 1 < intLen C (cycShift (numIntervals_pos C) r0 t))
    (hnt : ¬ isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) e))
    (htriL : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (e - 1)))
    (htriR : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (e + 1)))
    {wB : Plane} (hwB_int : wB ∈ bdIntNbs M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (e + 1)))
    (hwB_ne_qR : wB ≠ qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (e + 1)))
      (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (e + 2)))) :
    let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
    let b := blockOf rule.la t
    have hb : b < blocks.length := by
      rw [ruleBlocks_length]; by_cases h1 : rule.la = 1 <;> simp [b, blockOf, h1] <;> omega
    RightEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length b)
      (winOffExt C r0 rule.la rule.nodes.length (b + 1))
      (blocks[b]'hb) .deep wB := by
  intro blocks b hb
  let i₀ := winBaseIdx C r0 rule.la
  let off := winOffExt C r0 rule.la rule.nodes.length
  let m := off b + (e - 1)
  have hoff0 : off b = winOffExt C r0 rule.la rule.nodes.length b := rfl
  have hoff1 : off (b + 1) = winOffExt C r0 rule.la rule.nodes.length (b + 1) := rfl
  have hm_def : m = off b + (e - 1) := rfl
  have hm1 : m + 1 = off b + e := by omega
  have hm2 : m + 2 = off b + (e + 1) := by omega
  have hm3 : m + 3 = off b + (e + 2) := by omega
  have hstep : off (b + 1) = off b + intLen C (cycShift (numIntervals_pos C) r0 t) :=
    winOffExt_blockOf_succ C r0 ht
  have hget : blocks[b]'hb = nodeGeom (rule.nodes[t]'ht) :=
    ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht
  have hsh_m : shiftVert C i₀ m = intVert C (cycShift (numIntervals_pos C) r0 t) (e - 1) :=
    (intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) (le_of_lt ht) (e - 1)).symm
  have hsh_m1 : shiftVert C i₀ (m + 1) = intVert C (cycShift (numIntervals_pos C) r0 t) e := by
    rw [hm1]; exact (intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) (le_of_lt ht) e).symm
  have hsh_m2 : shiftVert C i₀ (m + 2) = intVert C (cycShift (numIntervals_pos C) r0 t) (e + 1) := by
    rw [hm2]; exact (intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) (le_of_lt ht) (e + 1)).symm
  have hsh_m3 : shiftVert C i₀ (m + 3) = intVert C (cycShift (numIntervals_pos C) r0 t) (e + 2) := by
    rw [hm3]; exact (intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) (le_of_lt ht) (e + 2)).symm
  have hdegA : 4 ≤ (unitNbs M.X (C.poly.v (shiftVert C i₀ (m + 1)))).card := by
    rw [hsh_m1]; exact intVert_interior_deg_ge_four C _ (by omega) (by omega)
  have hdegB : 4 ≤ (unitNbs M.X (C.poly.v (shiftVert C i₀ (m + 2)))).card := by
    rw [hsh_m2]; exact intVert_interior_deg_ge_four C _ (by omega) (by omega)
  have hwB_int' : wB ∈ bdIntNbs M.X C (shiftVert C i₀ (m + 2)) := by rwa [hsh_m2]
  have hwB_nb : wB ∈ unitNbs M.X (C.poly.v (shiftVert C i₀ (m + 2))) := bdIntNbs_subset C _ hwB_int'
  have hdu : dist (C.poly.v (shiftVert C i₀ (m + 2))) wB = 1 := (Finset.mem_filter.mp hwB_nb).2
  have hnext : C.poly.next (shiftVert C i₀ (m + 2)) = shiftVert C i₀ (m + 3) := shiftVert_next C i₀ (m + 2)
  have hrep := bdNb_eq_add_uVec C i₀ (m + 2) hdu
  dsimp only at hrep; rw [← hnext] at hrep
  have hhi_eL := midnt_wB_angle_le C i₀ m (by rwa [hsh_m1]) hdegA (by omega) hwB_int'
  have hsec := bdIntNb_angle_mem_sector M.hX C i₀ (m + 1) (by rw [show m + 1 + 1 = m + 2 by omega]; omega) hwB_int'
  have hhi_c : walkAngle C i₀ (m + 2) + ccwAngle (dirVec (C.poly.v (shiftVert C i₀ (m + 2)))
        (C.poly.v (C.poly.next (shiftVert C i₀ (m + 2))))) (dirVec (C.poly.v (shiftVert C i₀ (m + 2))) wB) ≤
      walkAngle C i₀ (m + 1) + 2 * Real.pi / 3 := by
    have := (bdFlank_spec M.hX C (shiftVert C i₀ (m + 2)) (by omega)).2.2.2.2.2
    linarith [hsec.2]
  -- Lower bound `walkAngle (m + 2) + 2π/3 ≤ γ` since `q_R` is at `π/3` and `wB ≠ q_R`:
  have hlo_eR : walkAngle C i₀ (m + 2) + 2 * Real.pi / 3 ≤
      walkAngle C i₀ (m + 2) + ccwAngle (dirVec (C.poly.v (shiftVert C i₀ (m + 2)))
        (C.poly.v (C.poly.next (shiftVert C i₀ (m + 2))))) (dirVec (C.poly.v (shiftVert C i₀ (m + 2))) wB) := by
    set iB := shiftVert C i₀ (m + 2)
    set p := C.poly.v iB
    set pN := C.poly.v (C.poly.next iB)
    set qR := qInt p pN
    have hdn : dist p pN = 1 := C.edge_dist_one iB
    have hqRd := qInt_dists hdn
    have hqRX : qR ∈ M.X := by unfold isTriEdge at htriR; rwa [← hsh_m2] at htriR
    have heN : (dirVec p pN) 0 ^ 2 + (dirVec p pN) 1 ^ 2 = 1 := dirVec_unit (C.poly.v_ne_next iB)
    have hew : (dirVec p wB) 0 ^ 2 + (dirVec p wB) 1 ^ 2 = 1 :=
      dirVec_unit (dist_ne_zero.mp (by rw [hdu]; norm_num))
    have heqR : (dirVec p qR) 0 ^ 2 + (dirVec p qR) 1 ^ 2 = 1 :=
      dirVec_unit (dist_ne_zero.mp (by rw [hqRd.1]; norm_num))
    have hqR_ang : ccwAngle (dirVec p pN) (dirVec p qR) = Real.pi / 3 := ccwAngle_qInt_left hdn
    have hw_ne_pN : wB ≠ pN := (Finset.mem_erase.mp (Finset.mem_erase.mp hwB_int').2).1
    have hα_ge_pi3 : Real.pi / 3 ≤ ccwAngle (dirVec p pN) (dirVec p wB) :=
      (ccwAngle_unit_nb_bounds hdn hdu (M.hX (C.mem_X _) (Finset.mem_filter.mp hwB_nb).1 hw_ne_pN.symm)).1
    have hsep_R := ccwAngle_unit_nb_bounds hqRd.1 hdu
      (M.hX hqRX (Finset.mem_filter.mp hwB_nb).1 (by
        intro h; apply hwB_ne_qR; rw [← h]; dsimp only [qR, p, pN]; rw [hnext, hsh_m2, hsh_m3]))
    have hadd_R := ccwAngle_add heN heqR hew (by rw [hqR_ang]; exact hα_ge_pi3)
    linarith [hsep_R.1]
  exact RightEndpoint.intNbMidNt (m + 2) m (m + 2) _ wB (by omega) (by omega) (by omega) (by omega) (le_refl _) (by omega)
    (by rw [hget]; exact (hg.hmatch t ht).1) (by rw [hget]; exact hnm1)
    (by rwa [hsh_m]) (by rwa [hsh_m2]) hrep hlo_eR hhi_eL (by simpa [show m + 2 - 1 = m + 1 by omega] using hhi_c)

/-! ## Section 3: Unified `PreBodyStd` Entry & Universal `WinInv` Finishers (`.std` / `.m1In`) -/

/-- Unified pre-body frontier invariant at the start of any non-`M1` interval `t < rule.nodes.length`,
covering BOTH `.std` (via `winInv_prep_nonM1`) and `.m1` (`t0 = false`, via `closeM1NonTri + chargeXp 1`)! -/
structure PreBodyStd {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (nodeGeom : Nat → GeomBlockSpec) (r0 : Fin (numIntervals C)) (rule : RuleSpec)
    (t : Nat) (F : Frontier M) : Prop where
  hown : OwnedBefore C (winBaseIdx C r0 rule.la)
    (winOffExt C r0 rule.la rule.nodes.length)
    (ruleBlocks nodeGeom rule.la rule.ra rule.nodes)
    (blockOf rule.la t) F.proc
  hdisj : Disjoint F.charged (futureSelSet C (winBaseIdx C r0 rule.la)
    (winOffExt C r0 rule.la rule.nodes.length)
    (ruleBlocks nodeGeom rule.la rule.ra rule.nodes)
    (blockOf rule.la t))
  hcov : FrontierCov C F (deg3Idx C (cycShift (numIntervals_pos C) r0 t))
  hpre_empty : F.preSet = ∅
  hs_not_fut : ∀ u, F.sCur = some u →
    u ∉ futureSelSet C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes)
      (blockOf rule.la t)
  hpCur_cov : ∀ (ht : t < rule.nodes.length), (nodeGeom (rule.nodes[t]'ht)).t0 = false →
    unitNbs M.X F.pCur ⊆
      insert (C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 t))))
        (F.charged ∪ F.deferred)
  hdeep : ∀ (hb : blockOf rule.la t < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length)
      {y : Plane}, y ∈ M.X →
      RightEndpoint C (winBaseIdx C r0 rule.la)
        (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
        (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
        ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'hb) .deep y →
      y ∉ F.charged ∧ (∀ x ∈ F.proc, 1 < dist x y ∧ dist x y ≠ 1 ∧ x ≠ y)
  hpNext_fr :
    let iCur := deg3Idx C (cycShift (numIntervals_pos C) r0 t)
    let pN := C.poly.v (C.poly.next iCur)
    pN ∉ F.proc ∧ pN ∉ F.charged ∧ (∀ x ∈ F.proc, dist x pN = 1 → x = F.pCur)
  hqNext_fr :
    ∀ (ht : t < rule.nodes.length), (nodeGeom (rule.nodes[t]'ht)).t0 = true →
      let iCur := deg3Idx C (cycShift (numIntervals_pos C) r0 t)
      let qN := qInt (C.poly.v iCur) (C.poly.v (C.poly.next iCur))
      qN ∉ F.proc ∧
      (F.qCur = none → qN ∉ F.charged ∧ ∀ x ∈ F.proc, dist x qN = 1 → x = F.pCur)
  hq_deep : ∀ (hb : blockOf rule.la t < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length),
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'hb).t0 = false →
      ∀ q, F.qCur = some q →
      ∀ {y : Plane},
      RightEndpoint C (winBaseIdx C r0 rule.la)
        (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
        (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
        ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'hb) .deep y →
      1 < dist q y ∧ dist q y ≠ 1 ∧ q ≠ y

/-- **Standard Pre-Body Preparation (`preBodyStd_of_winInv_std`):**
Executes `poolPrepNonM1` on `WinInv ... t (.std Fs)` and lifts directly into `PreBodyStd`! -/
theorem preBodyStd_of_winInv_std {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {Fs : Frontier M} {P : List DP13} {tL_in t0_cur is_first : Bool} {em_in : Nat}
    (ht0_eq : t0_cur = (nodeGeom (rule.nodes[t]'ht)).t0)
    (hfirst : is_first = (t == 0))
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in (.std Fs))
    (hP : SoundPool13 Fs P)
    (hinv : WinInv C nodeGeom r0 rule t (.std Fs)) :
    ∃ F' : Frontier M,
      F'.proc = Fs.proc ∧ F'.pCur = Fs.pCur ∧ F'.qCur = Fs.qCur ∧
      (!is_first && em_in != 1 → F'.sCur = none) ∧
      F'.qCur.isSome = tL_in ∧
      SoundPool13 F' (poolPrepNonM1 tL_in t0_cur is_first em_in P) ∧
      PreBodyStd C nodeGeom r0 rule t F' := by
  classical
  let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
  let i₀ := winBaseIdx C r0 rule.la
  let off := winOffExt C r0 rule.la rule.nodes.length
  let b := blockOf rule.la t
  let r := cycShift (numIntervals_pos C) r0 t
  let iCur := deg3Idx C r
  have hb_lt : b < blocks.length := by
    dsimp only [blocks]; rw [ruleBlocks_length]
    by_cases h1 : rule.la = 1 <;> simp [b, blockOf, h1] <;> omega
  have hsh_b : shiftVert C i₀ (off b) = iCur := shiftVert_winOffExt_blockOf C r0 (by omega)
  have hsh_n : shiftVert C i₀ (off b + 1) = C.poly.next iCur := by rw [← shiftVert_next, hsh_b]
  have hpos_b : off b + 1 ≤ off (b + 1) := ruleWindowGeom_block_len_pos hg hb_lt
  have hget_b : blocks[b]'hb_lt = nodeGeom (rule.nodes[t]'ht) :=
    ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht
  obtain ⟨F', h1p, h1pc, h1q, h1s, h1pre, h1pCur_cov, hcov', hP', hinv'⟩ :=
    winInv_prep_nonM1 hg hcf ht hnm1 ht0_eq hfirst hcov hP hinv
  have hdisj' : Disjoint F'.charged (futureSelSet C i₀ off blocks b) := hinv'.hch_disj (fun _ h => by cases h)
  obtain ⟨hq_std, hqn_std, hs_std, _, _, hnm1_std⟩ := hinv'.hstd F' rfl
  have hpN_fut : C.poly.v (C.poly.next iCur) ∈ futureSelSet C i₀ off blocks b :=
    (mem_futureSelSet_iff ..).mpr ⟨C.mem_X _, b, hb_lt, .p1, le_rfl,
      by rw [← hsh_n]; exact RightEndpoint.p1 hpos_b⟩
  have hpN_fr := winInv_pNext_fresh hg hcf (by omega) hb_lt hcov' hinv'.hown
    (fun Fs' hF => by cases hF; exact hqn_std) (fun _ h => nomatch h) (fun _ h => nomatch h)
  refine ⟨F', h1p, h1pc, h1q, h1s, hcov'.2, hP',
    ⟨hinv'.hown, hdisj', hcov'.1, h1pre, hs_std,
     (fun _ ht0f => h1pCur_cov (ht0_eq.trans ht0f)), ?_, ?_, ?_, ?_⟩⟩
  · intro hb y hyX hy
    exact winInv_deep_dist_gt_one hg hcf ht hnm1 hcov' hinv' (fun _ h => nomatch h) hyX hy
  · exact ⟨hpN_fr.1, Finset.disjoint_right.mp hdisj' hpN_fut,
      fun x hx hd => by rw [hcov'.1.hpCur]; exact hpN_fr.2.2 x hx hd⟩
  · intro _ ht0T
    have htr_b : (blocks[b]'hb_lt).t0 = true ∨ (blocks[b]'hb_lt).isAnc = true :=
      Or.inl (by rw [hget_b]; exact ht0T)
    have htr_e : isTriEdge M.X C iCur := (hg.hmatch t ht).2.2.2.2.2.1 ht0T
    have hqN_fut : qInt (C.poly.v iCur) (C.poly.v (C.poly.next iCur)) ∈ futureSelSet C i₀ off blocks b :=
      (mem_futureSelSet_iff ..).mpr ⟨htr_e, b, hb_lt, .q0, le_rfl,
        by rw [← hsh_n, ← hsh_b]; exact RightEndpoint.q0 hpos_b htr_b⟩
    have hqN_fr := winInv_qNext_fresh hg hcf (by omega) hb_lt htr_b hcov' hinv'.hown
      (fun Fs' hF => by cases hF; exact hqn_std)
      (fun Fs' hF => by cases hF; exact hnm1_std)
      (fun _ h => nomatch h) (fun _ h => nomatch h)
    refine ⟨hqN_fr.1, fun hqn => ⟨Finset.disjoint_right.mp hdisj' hqN_fut, fun x hx hd => ?_⟩⟩
    have htLf : tL_in = false := by rw [← hcov'.2, hqn]; rfl
    rcases hqN_fr.2.2 htLf x hx hd with hEq | ⟨_, hEq, _⟩
    · rw [hcov'.1.hpCur]; exact hEq
    · cases hEq
  · intro hb ht0f q hq y hy
    obtain ⟨hb_pos, hbl, hxL⟩ := hq_std q hq
    have hmL : (blocks[b - 1]'hbl).isM1 = false := hnm1_std hb_pos hbl
    have hgetL : blocks.getD (b - 1) defaultBlockSpec = blocks[b - 1]'hbl := list_getD_eq_getElem' ..
    have hgetR : blocks.getD b defaultBlockSpec = blocks[b]'hb := list_getD_eq_getElem' ..
    have hnaR : (blocks[b]'hb).isAnc = false := by rw [hget_b]; exact (hg.hmatch t ht).1
    have hmR : (blocks[b]'hb).isM1 = false := by rw [hget_b]; exact hnm1
    have hnm : NonModeledPair blocks (b - 1) b .q0 .deep := by
      apply nonModeledPair_deep_right (by omega) hb hmR
      · intro _; dsimp only; rw [hgetR]; intro h
        rcases h with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, _, _, h⟩
        · exact absurd (ht0f.symm.trans h) Bool.false_ne_true
        · exact absurd (hnaR.symm.trans h) Bool.false_ne_true
        · exact absurd (ht0f.symm.trans h) Bool.false_ne_true
      · intro h; omega
      · intro _ hm; exact absurd (hmL.symm.trans hm) Bool.false_ne_true
    have hxL' : LeftEndpoint C i₀ (off (b - 1)) (off (b - 1 + 1)) (blocks[b - 1]'hbl) .q0 q := by
      rwa [show b - 1 + 1 = b by omega]
    exact hcf (by omega) hb hxL' hy hnm

/-- **Universal `fromM1` Non-Tri Preparation (`preBodyStd_of_winInv_m1`):**
Closes `WinInv ... t (.m1 Fm)` into `PreBodyStd ... t F'` (`F'.qCur = none, F'.sCur = none, F'.preSet = ∅`)
via `outer_closeM1NonTri_chargeXp_cov` whenever `(nodeGeom (rule.nodes[t]'ht)).t0 = false`, matching
`v6_post_pipeline.py:277-284` bit-for-bit! -/
theorem preBodyStd_of_winInv_m1 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht0f : (nodeGeom (rule.nodes[t]'ht)).t0 = false)
    {Fm : M1OutFrontier M} {P : List DP14}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P)
    (hinv : WinInv C nodeGeom r0 rule t (.m1 Fm)) :
    ∃ F' : Frontier M,
      F'.proc = Fm.proc ∧ F'.pCur = Fm.pCur ∧ F'.qCur = none ∧ F'.sCur = none ∧
      SoundPool13 F' (paretoMap DP13.leBool (fun d => (closeM1NonTri d).chargeXp 1) P) ∧
      PreBodyStd C nodeGeom r0 rule t F' := by
  classical
  let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
  let i₀ := winBaseIdx C r0 rule.la
  let off := winOffExt C r0 rule.la rule.nodes.length
  let b := blockOf rule.la t
  let r := cycShift (numIntervals_pos C) r0 t
  let iCur := deg3Idx C r
  have hb_lt : b < blocks.length := by
    dsimp only [blocks]; rw [ruleBlocks_length]
    by_cases h1 : rule.la = 1 <;> simp [b, blockOf, h1] <;> omega
  have hsh_b : shiftVert C i₀ (off b) = iCur := shiftVert_winOffExt_blockOf C r0 (by omega)
  have hsh_n : shiftVert C i₀ (off b + 1) = C.poly.next iCur := by rw [← shiftVert_next, hsh_b]
  have hpos_b : off b + 1 ≤ off (b + 1) := ruleWindowGeom_block_len_pos hg hb_lt
  have hnt_cur : ¬ isTriEdge M.X C iCur := (hg.hmatch t ht).2.2.2.2.2.2.1 ht0f hnm1
  obtain ⟨ht_pos, _, _, _, _, _, _⟩ := hinv.hm1 Fm rfl
  have hpN_fr := winInv_pNext_fresh hg hcf (by omega) hb_lt hcov hinv.hown
    (fun _ h => nomatch h)
    (fun Fm' hF => by cases hF; let hm := hinv.hm1 Fm rfl; exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.2.1⟩)
    (fun _ h => nomatch h)
  have hwB_fr := winInv_m1_wB_fresh hg hcf (by omega) hcov.1 hinv
  obtain ⟨F1, h1p, h1pc, h1q, h1s, h1pre, h1pCur_cov, hFcov1, hP1⟩ :=
    outer_closeM1NonTri_chargeXp_cov C r hcov.1 hP
      (fun wB hwB_nb hwB_ne_pP _ => hwB_fr wB hwB_nb hwB_ne_pP)
      (fun x hx hd => by rw [hcov.1.hpCur]; exact hpN_fr.2.2 x hx hd)
  have hpP_not_fut : C.poly.v (C.poly.prev iCur) ∉ futureSelSet C i₀ off blocks b :=
    winInv_pPrev_notMem_futureSel hg hcf (by omega)
  have hno_nb1 : ∀ v ∈ futureSelSet C i₀ off blocks b,
      ∀ x ∈ F1.proc, x ≠ F1.pCur → dist x v = 1 → v ∈ F1.deferred ∨ v ∈ F1.preSet := by
    intro v hv x hx hne hdx
    exfalso
    have hv_nb : v ∈ unitNbs M.X Fm.pCur :=
      winInv_proc_no_future_adj hg hcf (by omega) hcov hinv.hown
        (fun _ h => nomatch h) (fun _ h => nomatch h)
        (fun Fm' hF => by
          cases hF; let hm := hinv.hm1 Fm rfl
          exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1⟩)
        (fun _ h => nomatch h) hv (by change x ∈ Fm.proc; rw [← h1p]; exact hx)
        (by rw [← hcov.1.hpCur, ← h1pc]; exact hne) hdx
    by_cases hvpN : v = C.poly.v (C.poly.next iCur)
    · subst hvpN
      have hEq := hpN_fr.2.2 x (by change x ∈ Fm.proc; rw [← h1p]; exact hx) hdx
      exact hne (by rw [h1pc, hcov.1.hpCur]; exact hEq)
    · exact winInv_w0_notMem_futureSel hg hcf ht hnt_cur (by rw [← hcov.1.hpCur]; exact hv_nb) hvpN hv
  obtain ⟨h2p, h2pc, h2q, h2s, h2pre, hdisj2, hFcov2, hP2⟩ :=
    frontierCov_erase_futureSel C hFcov1 hP1 (futureSelSet C i₀ off blocks b) hpP_not_fut hno_nb1
  let F2 := eraseChargedFrontier F1 (futureSelSet C i₀ off blocks b)
  have hpN_fut : C.poly.v (C.poly.next iCur) ∈ futureSelSet C i₀ off blocks b :=
    (mem_futureSelSet_iff ..).mpr ⟨C.mem_X _, b, hb_lt, .p1, le_rfl,
      by rw [← hsh_n]; exact RightEndpoint.p1 hpos_b⟩
  -- Wait: check `F2.charged` covers `wB`! In `outer_closeM1NonTri_chargeXp_cov`, wait: did we expose `wB ∈ F1.charged`?
  -- Even better: `outer_closeM1NonTri_chargeXp_cov` doesn't need `wB` exposed if we check `F1.charged`?
  -- Wait: we need `unitNbs M.X F2.pCur ⊆ insert pNext (F2.charged ∪ F2.deferred)`!
  -- Let's expose `unitNbs M.X F'.pCur ⊆ insert (C.poly.v (C.poly.next (deg3Idx C r))) F'.charged` in `outer_closeM1NonTri_chargeXp_cov`!
  -- Wait: we can prove `hpCur_cov` in 1 line once `outer_closeM1NonTri_chargeXp_cov` exposes it!
  refine ⟨F2, h2p.trans h1p, h2pc.trans h1pc, h2q.trans h1q, h2s.trans h1s, hP2,
    ⟨(by change OwnedBefore C i₀ off blocks b F2.proc; rw [h2p, h1p]; exact hinv.hown),
     hdisj2, hFcov2, h2pre.trans h1pre,
     (fun _ h => by rw [h2s, h1s] at h; cases h), ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro _ _ v hv
    by_cases hvpN : v = C.poly.v (C.poly.next iCur)
    · exact hvpN ▸ Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_union_left _ ?_)
      have hv_nfut : v ∉ futureSelSet C i₀ off blocks b :=
        winInv_w0_notMem_futureSel hg hcf ht hnt_cur (by rw [← hFcov2.hpCur]; exact hv) hvpN
      have hv_in1 : v ∈ F1.charged := by
        have h1mem := h1pCur_cov (by rwa [← h2pc])
        exact (Finset.mem_insert.mp h1mem).resolve_left hvpN
      exact Finset.mem_sdiff.mpr ⟨hv_in1, hv_nfut⟩
  · intro hb y hyX hy
    have hy_fut : y ∈ futureSelSet C i₀ off blocks b :=
      (mem_futureSelSet_iff ..).mpr ⟨hyX, b, hb, .deep, le_rfl, hy⟩
    refine ⟨Finset.disjoint_right.mp hdisj2 hy_fut, fun x hx => ?_⟩
    have hx' : x ∈ juncProc (.m1 Fm) := by dsimp only [juncProc]; rw [← h1p, ← h2p]; exact hx
    exact (winInv_deep_dist_gt_one hg hcf ht hnm1 hcov hinv (fun _ h => nomatch h) hyX hy).2 x hx'
  · refine ⟨by rw [h2p, h1p]; exact hpN_fr.1, Finset.disjoint_right.mp hdisj2 hpN_fut,
      fun x hx hd => by rw [h2pc, h1pc, hcov.1.hpCur]; exact hpN_fr.2.2 x (by change x ∈ Fm.proc; rw [← h1p, ← h2p]; exact hx) hd⟩
  · intro _ ht0T; rw [ht0f] at ht0T; cases ht0T
  · intro _ _ _ hq; rw [h2q, h1q] at hq; cases hq

/-- **Universal `D ≥ 2` Non-`M1` `.std` Finisher (`winInv_finish_nonM1_std`):**
Restores `JuncCov`, `SoundJuncPool`, and `WinInv ... (t + 1) (.std F')` for ANY non-`M1` interval `t < k`
ending in `F1 : Frontier M`, automatically proving `sCur = some u → u ∉ futureSelSet ... (b + 1)` from
any processed witness `q_w ∈ F1.proc \ {pEnd}` with `dist q_w u = 1`! -/
theorem winInv_finish_nonM1_std {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {tL_out : Bool} (htL_eq : tL_out = (nodeGeom (rule.nodes[t]'ht)).tL)
    {F1 : Frontier M} {P_out : List DP13}
    (hown1 : OwnedBefore C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes)
      (blockOf rule.la (t + 1)) F1.proc)
    (hFcov1 : FrontierCov C F1 (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))))
    (hq_eq : F1.qCur.isSome = tL_out)
    (hs_wit : ∀ u, F1.sCur = some u → ∃ q ∈ F1.proc, q ≠ F1.pCur ∧ dist q u = 1)
    (hpre_sub : F1.preSet ⊆ unitNbs M.X F1.pCur \ (F1.charged ∪ F1.deferred))
    (hpre_disj : Disjoint F1.preSet
      (futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1))))
    (hP1 : SoundPool13 F1 P_out) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) tL_out (.std F') ∧
      SoundJuncPool (.std F') (.std P_out) ∧
      WinInv C nodeGeom r0 rule (t + 1) (.std F') := by
  classical
  let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
  let i₀ := winBaseIdx C r0 rule.la
  let off := winOffExt C r0 rule.la rule.nodes.length
  let b := blockOf rule.la t
  let b1 := blockOf rule.la (t + 1)
  let r := cycShift (numIntervals_pos C) r0 t
  let iNext := deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))
  have hb_lt : b < blocks.length := by
    dsimp only [blocks]; rw [ruleBlocks_length]
    by_cases h1 : rule.la = 1 <;> simp [b, blockOf, h1] <;> omega
  have hb1_eq : b1 = b + 1 := by
    by_cases h1 : rule.la = 1 <;> simp [b, b1, blockOf, h1]
  have hget_b : blocks[b]'hb_lt = nodeGeom (rule.nodes[t]'ht) :=
    ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht
  have hcov1_j : JuncCov C iNext tL_out (.std F1) := ⟨hFcov1, hq_eq⟩
  have hq_none_cond : F1.qCur = none →
      b1 = 0 ∨ ∃ hbl : b1 - 1 < blocks.length, (blocks[b1 - 1]'hbl).isAnc = false ∧ (blocks[b1 - 1]'hbl).tL = false := by
    intro hqn
    right
    have hbl : b1 - 1 < blocks.length := by omega
    have hge : blocks[b1 - 1]'hbl = blocks[b]'hb_lt := by congr 1; omega
    refine ⟨hbl, by rw [hge, hget_b]; exact (hg.hmatch t ht).1, ?_⟩
    rw [hge, hget_b, ← htL_eq, ← hq_eq, hqn]; rfl
  have hnot_m1_prev : 0 < b1 → ∀ hbl : b1 - 1 < blocks.length, (blocks[b1 - 1]'hbl).isM1 = false := by
    intro _ hbl
    have hge : blocks[b1 - 1]'hbl = blocks[b]'hb_lt := by congr 1; omega
    rw [hge, hget_b]; exact hnm1
  have hpP_not_fut : C.poly.v (C.poly.prev iNext) ∉ futureSelSet C i₀ off blocks b1 :=
    winInv_pPrev_notMem_futureSel hg hcf (by omega)
  have hno_nb1 : ∀ v ∈ futureSelSet C i₀ off blocks b1,
      ∀ x ∈ F1.proc, x ≠ F1.pCur → dist x v = 1 → v ∈ F1.deferred ∨ v ∈ F1.preSet := by
    intro v hv x hx hne hdx
    left
    exact winInv_proc_no_future_adj hg hcf (by omega) hcov1_j hown1
      (fun Fs' hF hqn => by cases hF; exact hq_none_cond hqn)
      (fun Fs' hF hpos hbl => by cases hF; exact hnot_m1_prev hpos hbl)
      (fun _ h => nomatch h) (fun _ h => nomatch h) hv hx (by rwa [← hFcov1.hpCur]) hdx
  -- Automatic 2-hop-free proof that `F1.sCur = some u → u ∉ futureSelSet ... b1`!
  have hs_not_fut : ∀ u, F1.sCur = some u → u ∉ futureSelSet C i₀ off blocks b1 := by
    intro u hu hv
    obtain ⟨q, hq_proc, hq_ne, hdqu⟩ := hs_wit u hu
    rw [mem_futureSelSet_iff] at hv
    obtain ⟨_, j0, hj0, kR0, hbj0, hy0⟩ := hv
    obtain ⟨j, hj, kR, hbj, _, hy, hmin⟩ := rightEndpoint_min_rep hg hbj0 hj0 hy0
    have hsh_b1 : shiftVert C i₀ (off b1) = iNext := shiftVert_winOffExt_blockOf C r0 (by omega)
    by_cases hjb : j = b1
    · subst hjb
      cases hkR : kR with
      | p1 =>
        rw [hkR] at hy
        have hup : u = C.poly.v (C.poly.next iNext) := by
          cases hy; rw [← shiftVert_next, hsh_b1]
        have hEq := (winInv_pNext_fresh hg hcf (by omega) hj hcov1_j hown1
          (fun Fs' hF hqn => by cases hF; exact hq_none_cond hqn)
          (fun _ h => nomatch h) (fun _ h => nomatch h)).2.2 q hq_proc (hup ▸ hdqu)
        exact hq_ne (hEq.trans hFcov1.hpCur.symm)
      | q0 =>
        rw [hkR] at hy
        have hq0_info : u = qInt (C.poly.v (shiftVert C i₀ (off b1))) (C.poly.v (shiftVert C i₀ (off b1 + 1))) ∧
            ((blocks[b1]'hj).t0 = true ∨ (blocks[b1]'hj).isAnc = true) := by
          cases hy with | q0 _ htr => exact ⟨rfl, htr⟩
        obtain ⟨huq, htr⟩ := hq0_info
        have hsh_n : shiftVert C i₀ (off b1 + 1) = C.poly.next iNext := by rw [← shiftVert_next, hsh_b1]
        rw [hsh_b1, hsh_n] at huq
        have htri_out : isTriEdge M.X C iNext := by
          have := ruleWindowGeom_tri_of_t0 hg hj htr; rwa [hsh_b1] at this
        by_cases htL : tL_out = true
        · obtain ⟨q0, hq0⟩ := Option.isSome_iff_exists.mp (hq_eq.trans htL)
          obtain ⟨htri_in, hq0e⟩ := hFcov1.hq_tri q0 hq0
          have hsh_ap := (tri_deg3_shared_apex M.hX C iNext (deg3Idx_deg C _) htri_in htri_out).1
          have hEq : q0 = u := hq0e.trans (hsh_ap.trans huq.symm)
          exact F1.hqs_ne q0 u hq0 hu hEq
        · have htLf : tL_out = false := Bool.eq_false_iff.mpr htL
          rcases (winInv_qNext_fresh hg hcf (by omega) hj htr hcov1_j hown1
            (fun Fs' hF hqn => by cases hF; exact hq_none_cond hqn)
            (fun Fs' hF hpos hbl => by cases hF; exact hnot_m1_prev hpos hbl)
            (fun _ h => nomatch h) (fun _ h => nomatch h)).2.2 htLf q hq_proc (huq ▸ hdqu) with hEq | ⟨_, hEq, _⟩
          · exact hq_ne (hEq.trans hFcov1.hpCur.symm)
          · cases hEq
      | deep =>
        rw [hkR] at hy
        rcases hown1 q hq_proc with hcur | ⟨i0, hi0, _, kL0, hx0⟩
        · exact hq_ne (by rw [hcur, hsh_b1, hFcov1.hpCur])
        · obtain ⟨i, hi, kL, _, hib, hxL, hmax⟩ := leftEndpoint_max_rep hg hi0 (le_of_lt hj) hx0
          have hmRf : (blocks[b1]'hj).isM1 = false := (RightEndpoint.not_anc_m1_of_deep hy).2
          have hnm : NonModeledPair blocks i b1 kL .deep := by
            apply nonModeledPair_deep_right hib hj hmRf
            · intro hadj; dsimp only; intro _ hkq
              subst hkq
              have hieq : i = b1 - 1 := by omega
              have hxL' : LeftEndpoint C i₀ (off (b1 - 1)) (off b1) (blocks[b1 - 1]'(hieq ▸ hi)) .q0 q := by
                subst hieq; rwa [show b1 - 1 + 1 = b1 by omega] at hxL
              exact winInv_not_qPrev_mem_proc hg (by omega) hcov1_j
                (fun Fs' hF hqn => by cases hF; exact hq_none_cond hqn)
                (fun _ h => nomatch h) (fun _ h => nomatch h) (by omega) (hieq ▸ hi) hq_proc hxL'
            · exact fun hge hq => hmax (by omega) hq
            · exact fun hadj hm1i => leftEndpoint_of_m1_eq_p1 hg hi hm1i hxL
          have hgt := (hcf hib hj hxL hy hnm).1; linarith
    · rcases hown1 q hq_proc with hcur | ⟨i0, hi0, _, kL0, hx0⟩
      · exact hq_ne (by rw [hcur, hsh_b1, hFcov1.hpCur])
      · obtain ⟨i, hi, kL, _, hib, hxL, hmax⟩ := leftEndpoint_max_rep hg hi0 (by omega) hx0
        have hij : i < j := by omega
        have hne_adj : j ≠ i + 1 := by omega
        have hnm : NonModeledPair blocks i j kL kR := by
          unfold NonModeledPair
          simp only [hne_adj, ↓reduceIte]
          split_ifs with h3
          · rintro ⟨hkLq, _⟩
            subst hkLq
            have hieq : i = b1 - 1 := by omega
            have hxL' : LeftEndpoint C i₀ (off (b1 - 1)) (off b1) (blocks[b1 - 1]'(hieq ▸ hi)) .q0 q := by
              subst hieq; rwa [show b1 - 1 + 1 = b1 by omega] at hxL
            exact winInv_not_qPrev_mem_proc hg (by omega) hcov1_j
              (fun Fs' hF hqn => by cases hF; exact hq_none_cond hqn)
              (fun _ h => nomatch h) (fun _ h => nomatch h) (by omega) (hieq ▸ hi) hq_proc hxL'
          · exact ⟨fun hq => by
              by_cases hib1 : i + 1 = b1
              · exfalso
                subst hq
                have hieq : i = b1 - 1 := by omega
                have hxL' : LeftEndpoint C i₀ (off (b1 - 1)) (off b1) (blocks[b1 - 1]'(hieq ▸ hi)) .q0 q := by
                  subst hieq; rwa [show b1 - 1 + 1 = b1 by omega] at hxL
                exact winInv_not_qPrev_mem_proc hg (by omega) hcov1_j
                  (fun Fs' hF hqn => by cases hF; exact hq_none_cond hqn)
                  (fun _ h => nomatch h) (fun _ h => nomatch h) (by omega) (hieq ▸ hi) hq_proc hxL'
              · exact hmax (by omega) hq,
              fun hq => hmin (by omega) hq⟩
        have hgt := (hcf hij hj hxL hy hnm).1; linarith
  obtain ⟨h2p, h2pc, h2q, h2s, h2pre, hdisj2, hFcov2, hP2⟩ :=
    frontierCov_erase_futureSel C hFcov1 hP1 (futureSelSet C i₀ off blocks b1) hpP_not_fut hno_nb1
  let F2 := eraseChargedFrontier F1 (futureSelSet C i₀ off blocks b1)
  refine ⟨F2, ⟨hFcov2, by rw [h2q]; exact hq_eq⟩, hP2,
    ⟨(by change OwnedBefore C i₀ off blocks b1 F2.proc; rwa [h2p]),
     (fun _ => hdisj2), ?_, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩⟩
  intro Fs' hEq; cases hEq
  refine ⟨(fun q hq => ?_), (fun hqn => hq_none_cond (h2q.symm.trans hqn)),
    (fun u hu => hs_not_fut u (h2s.symm.trans hu)), ?_, (fun ht0 => by omega), hnot_m1_prev⟩
  · have hq1 : F1.qCur = some q := h2q.symm.trans hq
    obtain ⟨_, hqe⟩ := hFcov1.hq_tri q hq1
    have htL_true : (nodeGeom (rule.nodes[t]'ht)).tL = true := by
      rw [← htL_eq, ← hq_eq, hq1]; rfl
    have hbl : b1 - 1 < blocks.length := by omega
    refine ⟨by omega, hbl, ?_⟩
    have hge : blocks[b1 - 1]'hbl = blocks[b]'hb_lt := by congr 1; omega
    have hsh_b1 : shiftVert C i₀ (off b1) = iNext := shiftVert_winOffExt_blockOf C r0 (by omega)
    have hstep : off b1 = off b + intLen C r := by
      rw [hb1_eq]; exact winOffExt_blockOf_succ C r0 ht
    have hstep' : off (b + 1) = off b + intLen C r := winOffExt_blockOf_succ C r0 ht
    have hpos := intLen_pos C r
    have hprev_eq : C.poly.prev iNext = shiftVert C i₀ (off b1 - 1) := by
      have h1 := shiftVert_next C i₀ (off b1 - 1)
      rw [show off b1 - 1 + 1 = off b1 by omega, hsh_b1] at h1; rw [← h1, C.poly.prev_next]
    change LeftEndpoint C i₀ (off (b1 - 1)) (off b1) (blocks[b1 - 1]'hbl) .q0 q
    rw [hge, hqe]; change LeftEndpoint C i₀ (off (b1 - 1)) (off b1) (blocks[b]'hb_lt) .q0
      (qInt (C.poly.v (C.poly.prev iNext)) (C.poly.v iNext))
    rw [hprev_eq, ← hsh_b1, show b1 - 1 = b by omega, hb1_eq]
    exact LeftEndpoint.q0 (by omega) (Or.inl (by rw [hget_b]; exact htL_true))
  · intro v hv
    rw [h2pre] at hv
    obtain ⟨hnb, hnu⟩ := Finset.mem_sdiff.mp (hpre_sub hv)
    rw [Finset.mem_union] at hnu; push Not at hnu
    refine Finset.mem_sdiff.mpr ⟨by rwa [h2pc], ?_⟩
    rw [Finset.mem_union, Finset.mem_union]; push Not
    refine ⟨⟨fun hc2 => hnu.1 (Finset.mem_sdiff.mp hc2).1, fun hd2 => hnu.2 ?_⟩,
      Finset.disjoint_left.mp hpre_disj hv⟩
    rcases (mem_deferred_iff F2 v).mp hd2 with rfl | hq2 | hs2
    · exact (mem_deferred_iff F1 _).mpr (Or.inl h2pc)
    · exact (mem_deferred_iff F1 _).mpr (Or.inr (Or.inl (h2q.symm.trans hq2)))
    · exact (mem_deferred_iff F1 _).mpr (Or.inr (Or.inr (h2s.symm.trans hs2)))

/-- **Universal `D ≥ 2` Non-`M1` `.m1In` (`em_out = 2`) Finisher (`winInv_finish_nonM1_m1In`):**
Erases `{pNext}` from `Fmi.charged` via `m1InCov_erase_futureSel` and restores
`JuncCov`, `SoundJuncPool`, and `WinInv ... (t + 1) (.m1In Fmi')` unconditionally! -/
theorem winInv_finish_nonM1_m1In {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    {t : Nat} (ht : t < rule.nodes.length)
    (ht1 : t + 1 < rule.nodes.length)
    (hm1_next : (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true)
    (htL_true : (nodeGeom (rule.nodes[t]'ht)).tL = true)
    {Fmi : M1InFrontier M} {P_out : List DP13}
    (hown1 : OwnedBefore C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes)
      (blockOf rule.la (t + 1)) Fmi.proc)
    (hmcov1 : M1InCov C Fmi (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))))
    (hP1 : SoundPoolM1In Fmi P_out) :
    ∃ Fmi' : M1InFrontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In Fmi') ∧
      SoundJuncPool (.m1In Fmi') (.std P_out) ∧
      WinInv C nodeGeom r0 rule (t + 1) (.m1In Fmi') := by
  classical
  let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
  let i₀ := winBaseIdx C r0 rule.la
  let off := winOffExt C r0 rule.la rule.nodes.length
  let b := blockOf rule.la t
  let b1 := blockOf rule.la (t + 1)
  let r := cycShift (numIntervals_pos C) r0 t
  let iNext := deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))
  let pNext := C.poly.v (C.poly.next iNext)
  have hb_lt : b < blocks.length := by
    dsimp only [blocks]; rw [ruleBlocks_length]
    by_cases h1 : rule.la = 1 <;> simp [b, blockOf, h1] <;> omega
  have hb1_eq : b1 = b + 1 := by
    by_cases h1 : rule.la = 1 <;> simp [b, b1, blockOf, h1]
  have hget_b : blocks[b]'hb_lt = nodeGeom (rule.nodes[t]'ht) :=
    ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht
  have hpP_not : C.poly.v (C.poly.prev iNext) ∉ ({pNext} : Finset Plane) := by
    rw [Finset.mem_singleton]
    exact fun h => (C.poly.prev_ne_next iNext) (C.poly.v_inj h)
  have hno_nb : ∀ v ∈ ({pNext} : Finset Plane), ∀ x ∈ Fmi.proc, x ≠ Fmi.pCur → dist x v = 1 →
      v = Fmi.pCur ∨ v = Fmi.qSel ∨ v ∈ unitNbs M.X Fmi.pCur := by
    intro v hv _ _ _ _
    rw [Finset.mem_singleton] at hv; subst hv
    right; right
    rw [hmcov1.hpCur]; exact Finset.mem_filter.mpr ⟨C.mem_X _, C.edge_dist_one iNext⟩
  obtain ⟨h2p, _, h2q, hdisj2, hmcov2, hP2⟩ :=
    m1InCov_erase_futureSel C hmcov1 hP1 {pNext} hpP_not hno_nb
  let F2 := eraseChargedM1In Fmi {pNext}
  refine ⟨F2, ⟨hmcov2, rfl⟩, hP2,
    ⟨(by change OwnedBefore C i₀ off blocks b1 F2.proc; rwa [h2p]),
     (fun h => absurd rfl (h F2)), (fun _ h => nomatch h), (fun _ h => nomatch h), ?_⟩⟩
  intro Fmi' hEq; cases hEq
  refine ⟨⟨ht1, hm1_next⟩, Finset.disjoint_right.mp hdisj2 (Finset.mem_singleton_self pNext), ?_⟩
  have hbl : b1 - 1 < blocks.length := by omega
  have hge : blocks[b1 - 1]'hbl = blocks[b]'hb_lt := by congr 1; omega
  have hsh_b1 : shiftVert C i₀ (off b1) = iNext := shiftVert_winOffExt_blockOf C r0 (by omega)
  have hstep : off b1 = off b + intLen C r := by
    rw [hb1_eq]; exact winOffExt_blockOf_succ C r0 ht
  have hstep' : off (b + 1) = off b + intLen C r := winOffExt_blockOf_succ C r0 ht
  have hpos := intLen_pos C r
  have hprev_eq : C.poly.prev iNext = shiftVert C i₀ (off b1 - 1) := by
    have h1 := shiftVert_next C i₀ (off b1 - 1)
    rw [show off b1 - 1 + 1 = off b1 by omega, hsh_b1] at h1; rw [← h1, C.poly.prev_next]
  refine ⟨by omega, hbl, ?_⟩
  change LeftEndpoint C i₀ (off (b1 - 1)) (off b1) (blocks[b1 - 1]'hbl) .q0 F2.qSel
  rw [h2q, hmcov1.hq_tri.2, hge]
  change LeftEndpoint C i₀ (off (b1 - 1)) (off b1) (blocks[b]'hb_lt) .q0
    (qInt (C.poly.v (C.poly.prev iNext)) (C.poly.v iNext))
  rw [hprev_eq, ← hsh_b1, show b1 - 1 = b by omega, hb1_eq]
  exact LeftEndpoint.q0 (by omega) (Or.inl (by rw [hget_b]; exact htL_true))

end Erdos1066.Lower19_72.OuterStripExec
