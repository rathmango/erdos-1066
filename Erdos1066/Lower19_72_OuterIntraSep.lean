module

public import Erdos1066.Lower19_72_OuterStripExec

@[expose] public section

/-!
# Intra-Interval Monotone-CW Separation & Clean-Run Flank Geometry (`19 / 72`)

Zero-`sorry`, zero-`native_decide` geometric library closing EVERY intra-interval pair needed by
the clean-run executors (`CleanRunInv`, `outer_stepRunCol_deg4_cov`).

Notation: `θ k := walkAngle C i₀ k`, `p_k := C.poly.v (shiftVert C i₀ k)`,
`q_k := qInt p_k p_{k+1}` (apex above edge `k`), `t_k := q_{k-1} + q_k - p_k` (merged rhombus apex
above vertex `k`), and `u = q_k + uVec (θ k + α)` (an upper unit neighbor of `q_k`).

1. **Section 1 (pure monotone-CW separation, `T ≤ 5π/6`, ANY `OuterBoundary X`):**
   every theorem returns `1 < dist x y ∧ dist x y ≠ 1 ∧ x ≠ y`.
   - `monotone_cw_p_p_dist_gt_one` (`p_a`/`p_b`, `a + 2 ≤ b`; the span-2 case needs the single turn
     `< 2π/3`, which is sharp: `dist p_a p_{a+2} = 2 cos (τ / 2)`),
   - `monotone_cw_p_q_dist_gt_one_right` (`p_a`/`q_b`, `a + 1 ≤ b`),
   - `monotone_cw_p_q_dist_gt_one_left` (`q_a`/`p_b`, `a + 2 ≤ b`),
   - `monotone_cw_q_q_dist_gt_one` (`q_a`/`q_b`, `a + 2 ≤ b`),
   - `monotone_cw_p_tApex_dist_gt_one_right` (`p_a`/`t_b`, `a + 1 ≤ b`),
   - `monotone_cw_p_tApex_dist_gt_one_left` (`t_a`/`p_b`, `a + 1 ≤ b`),
   - `monotone_cw_q_tApex_dist_gt_one_right` (`q_a`/`t_b`, `a + 2 ≤ b`),
   - `monotone_cw_q_tApex_dist_gt_one_left` (`t_a`/`q_b`, `a + 1 ≤ b`),
   - `monotone_cw_upper_p_dist_gt_one_left` (`u_a`/`p_b`, `a + 2 ≤ b`, `α ∈ (0, π]`),
   - `monotone_cw_upper_p_dist_gt_one_right` (`p_a`/`u_b`, `a + 1 ≤ b`, `β ∈ [0, π)`),
   - the same-triangle cases `upper_base_dist_gt_one` (`u_a` vs `p_a`, `p_{a+1}`) and
     `tApex_base_dist_gt_one'` (`p_b` vs `t_b`, exactly when the turn at `p_b` is `< π/3`).
   Primed versions (`...'`) state the rhombus apex without natural subtraction
   (`t = q_m + q_{m+1} - p_{m+1}`), matching `OuterExactOffset.right_t_diff_eq`.
2. **Section 1b (interval wrappers):** `interval_*` lift every lemma onto any interval `r` with
   `intTEff C r ≤ 5π/6`, indexed by `intVert C r j` (`interval_walkAngle_span` /
   `interval_walkAngle_mono` discharge all angle hypotheses; `interval_p_p_dist_gt_one` needs no
   angle hypothesis at all, via chord exclusion + penny separation).
3. **Section 2 (clean-run apex):** for an apex `q` above an edge whose two endpoints are degree-4
   tri-tri vertices, with `upper := unitNbs M.X q \ {pL, pR, qL, qR}`:
   - `clean_apex_frame`: neighbor exhaustion of `pL`, `pR`, turn bounds, and distinctness,
   - `clean_apex_upper_classify`: `classify_clean_apex_upper` with all hypotheses discharged,
   - `clean_apex_upper_angle_mem_Ioo`: every `u ∈ upper` is `q + uVec (θ + α)` with `0 < α < π`,
   - `clean_apex_upper_card3_flanks`: if `upper.card = 3` then `upper = {r, mid, s}` in CCW order
     (`s` rightmost, `r` leftmost) with `≥ π/3` gaps, `1 < dist r s`, `1 < dist r tR`,
     `1 < dist s tL`, and `tR ∈ upper → tR = s`, `tL ∈ upper → tL = r`,
   - `clean_apex_upper_card_le3_ext`: external-neighbor count against any `charged \ flanks`.
-/

namespace Erdos1066.Lower19_72.OuterIntraSep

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
open Erdos1066.Lower19_72.OuterStripGeo
open Erdos1066.Lower19_72.OuterColGeo
open Erdos1066.Lower19_72.OuterChordBridge
open Erdos1066.Lower19_72.OuterGeomChord
open Erdos1066.Lower19_72.OuterExactOffset
open Erdos1066.Lower19_72.OuterWindowSound
open Erdos1066.Lower19_72.OuterWindowChord
open Erdos1066.Lower19_72.OuterWindowExec
open Erdos1066.Lower19_72.OuterColSteps
open Erdos1066.Lower19_72.OuterStripExec

/-! ## Section 0: Elementary Trigonometric & Projection Helpers -/

private lemma gt_one_triple {x y : Plane} (hgt : 1 < dist x y) :
    1 < dist x y ∧ dist x y ≠ 1 ∧ x ≠ y :=
  ⟨hgt, ne_of_gt hgt, fun h => by rw [h, dist_self] at hgt; linarith⟩

/-- Cauchy–Schwarz finisher: a projection strictly above `1` forces `1 < dist`. -/
private lemma gt_one_of_proj {x y : Plane} (φ : ℝ) (h : 1 < dot2 (y - x) (uVec φ)) :
    1 < dist x y ∧ dist x y ≠ 1 ∧ x ≠ y :=
  gt_one_triple (lt_of_lt_of_le h (dot2_uVec_le_dist x y φ))

private lemma dot2_edge_sum (θ : ℕ → ℝ) (s : Finset ℕ) (φ : ℝ) :
    dot2 (∑ k ∈ s, uVec (θ k)) (uVec φ) = ∑ k ∈ s, Real.cos (θ k - φ) := by
  rw [dot2_sum_left]
  exact Finset.sum_congr rfl fun _ _ => dot2_uVec_eq_cos _ _

private lemma uVec_add_pi (x : ℝ) : uVec (x + Real.pi) = -uVec x := by
  ext c; fin_cases c <;> simp [uVec, Real.cos_add_pi, Real.sin_add_pi]

private lemma sqrt3_gt_one : (1 : ℝ) < Real.sqrt 3 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  nlinarith

private lemma cos_ge_half {x : ℝ} (h1 : -(Real.pi / 3) ≤ x) (h2 : x ≤ Real.pi / 3) :
    (1 / 2 : ℝ) ≤ Real.cos x := by
  have hm := cos_ge_min_of_mem_Icc (α := -(Real.pi / 3)) (β := Real.pi / 3) (θ := x)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) h1 h2
  rw [Real.cos_neg, Real.cos_pi_div_three, min_self] at hm
  exact hm

private lemma cos_ge_quarter {x : ℝ} (h1 : -(5 * Real.pi / 12) ≤ x) (h2 : x ≤ 5 * Real.pi / 12) :
    (1 / 4 : ℝ) ≤ Real.cos x := by
  by_cases hx0 : 0 ≤ x
  · exact cos_ge_quarter_of_le_five_pi_div_twelve hx0 h2
  · push Not at hx0
    rw [← Real.cos_neg]
    exact cos_ge_quarter_of_le_five_pi_div_twelve (by linarith) (by linarith)

private lemma cos_nonneg_of_abs {x : ℝ} (h1 : -(Real.pi / 2) ≤ x) (h2 : x ≤ Real.pi / 2) :
    0 ≤ Real.cos x :=
  Real.cos_nonneg_of_mem_Icc ⟨h1, h2⟩

private lemma cos_pos_of_abs {x : ℝ} (h1 : -(Real.pi / 2) < x) (h2 : x < Real.pi / 2) :
    0 < Real.cos x :=
  Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩

/-- `1 / 4 < sin (π / 12)` (strict). -/
private lemma quarter_lt_sin_pi_div_twelve : (1 / 4 : ℝ) < Real.sin (Real.pi / 12) := by
  have hpi := Real.pi_pos
  have h2 : Real.sin (Real.pi / 6) = 2 * Real.sin (Real.pi / 12) * Real.cos (Real.pi / 12) := by
    rw [show Real.pi / 6 = 2 * (Real.pi / 12) by ring, Real.sin_two_mul]
  rw [Real.sin_pi_div_six] at h2
  have hs_pos : 0 < Real.sin (Real.pi / 12) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc_pos : 0 < Real.cos (Real.pi / 12) := cos_pos_of_abs (by linarith) (by linarith)
  have hsc := Real.sin_sq_add_cos_sq (Real.pi / 12)
  have hc_lt : Real.cos (Real.pi / 12) < 1 := by nlinarith
  nlinarith

/-- Strict `1 / 4 < cos x` on `[-5π/12, 5π/12]`. -/
private lemma cos_gt_quarter {x : ℝ} (h1 : -(5 * Real.pi / 12) ≤ x) (h2 : x ≤ 5 * Real.pi / 12) :
    (1 / 4 : ℝ) < Real.cos x := by
  have hpi := Real.pi_pos
  have hc512 : Real.cos (5 * Real.pi / 12) = Real.sin (Real.pi / 12) := by
    rw [show 5 * Real.pi / 12 = Real.pi / 2 - Real.pi / 12 by ring, Real.cos_pi_div_two_sub]
  have hm := cos_ge_min_of_mem_Icc (α := -(5 * Real.pi / 12)) (β := 5 * Real.pi / 12) (θ := x)
    (by linarith) (by linarith) h1 h2
  rw [Real.cos_neg, min_self, hc512] at hm
  linarith [quarter_lt_sin_pi_div_twelve]

/-- `cos` at any point of `[lo, hi]`, measured from the midpoint, is at least `cos` of the
half-width. -/
private lemma cos_sub_mid_ge {t lo hi : ℝ} (hlo : lo ≤ t) (hhi : t ≤ hi)
    (hspan : hi - lo ≤ 2 * Real.pi) :
    Real.cos ((hi - lo) / 2) ≤ Real.cos (t - (hi + lo) / 2) := by
  have hm := cos_ge_min_of_mem_Icc (α := -((hi - lo) / 2)) (β := (hi - lo) / 2)
    (θ := t - (hi + lo) / 2) (by linarith) (by linarith) (by linarith) (by linarith)
  rw [Real.cos_neg, min_self] at hm
  exact hm

/-- The key `T ≤ 5π/6` bound: `1 < cos δ + cos (π/3 - δ)` on `[0, 5π/12]`
(in fact `√6 / 2 ≤ √3 cos (δ - π/6)`). -/
private lemma one_lt_cos_add_cos {δ : ℝ} (h0 : 0 ≤ δ) (hhi : δ ≤ 5 * Real.pi / 12) :
    1 < Real.cos δ + Real.cos (Real.pi / 3 - δ) := by
  have hpi := Real.pi_pos
  have hsum := Real.cos_add_cos δ (Real.pi / 3 - δ)
  rw [show (δ + (Real.pi / 3 - δ)) / 2 = Real.pi / 6 by ring,
    show (δ - (Real.pi / 3 - δ)) / 2 = δ - Real.pi / 6 by ring, Real.cos_pi_div_six] at hsum
  have hm := cos_ge_min_of_mem_Icc (α := -(Real.pi / 4)) (β := Real.pi / 4) (θ := δ - Real.pi / 6)
    (by linarith) (by linarith) (by linarith) (by linarith)
  rw [Real.cos_neg, min_self, Real.cos_pi_div_four] at hm
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3nn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have h2nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have h3 : (17 / 10 : ℝ) < Real.sqrt 3 := by nlinarith
  have h2 : (14 / 10 : ℝ) < Real.sqrt 2 := by nlinarith
  have hprod : Real.sqrt 3 * (Real.sqrt 2 / 2) ≤ Real.sqrt 3 * Real.cos (δ - Real.pi / 6) :=
    mul_le_mul_of_nonneg_left hm h3nn
  nlinarith

/-- `cos y < cos x` from the product formula. -/
private lemma cos_lt_cos_of_half {x y : ℝ}
    (h1 : 0 < (x + y) / 2) (h2 : (x + y) / 2 < Real.pi)
    (h3 : -Real.pi < (x - y) / 2) (h4 : (x - y) / 2 < 0) :
    Real.cos y < Real.cos x := by
  have hd := Real.cos_sub_cos x y
  have hs1 : 0 < Real.sin ((x + y) / 2) := Real.sin_pos_of_pos_of_lt_pi h1 h2
  have hs2 : Real.sin ((x - y) / 2) < 0 := Real.sin_neg_of_neg_of_neg_pi_lt h4 h3
  nlinarith

/-- `0 < cos x + cos y` from the product formula. -/
private lemma cos_add_cos_pos {x y : ℝ}
    (h1 : -(Real.pi / 2) < (x + y) / 2) (h2 : (x + y) / 2 < Real.pi / 2)
    (h3 : -(Real.pi / 2) < (x - y) / 2) (h4 : (x - y) / 2 < Real.pi / 2) :
    0 < Real.cos x + Real.cos y := by
  rw [Real.cos_add_cos]
  have hc1 := cos_pos_of_abs h1 h2
  have hc2 := cos_pos_of_abs h3 h4
  positivity

/-- `1 / 2 ≤ sin τ` on `[π/6, 5π/6]`. -/
private lemma sin_ge_half {τ : ℝ} (h1 : Real.pi / 6 ≤ τ) (h2 : τ ≤ 5 * Real.pi / 6) :
    (1 / 2 : ℝ) ≤ Real.sin τ := by
  rw [← Real.cos_sub_pi_div_two]
  exact cos_ge_half (by linarith) (by linarith)

/-- A nonempty `Ico` sum of cosines all `≥ c ≥ 0` is `≥ c`. -/
private lemma le_sum_Ico_cos {θ : ℕ → ℝ} {a b : ℕ} {φ c : ℝ} (hab : a < b) (hc : 0 ≤ c)
    (h : ∀ k, a ≤ k → k < b → c ≤ Real.cos (θ k - φ)) :
    c ≤ ∑ k ∈ Finset.Ico a b, Real.cos (θ k - φ) := by
  rw [Finset.sum_eq_sum_Ico_succ_bot hab]
  have hrest : 0 ≤ ∑ k ∈ Finset.Ico (a + 1) b, Real.cos (θ k - φ) :=
    Finset.sum_nonneg fun k hk => by
      obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
      exact le_trans hc (h k (by omega) hk2)
  linarith [h a le_rfl hab]

private lemma sum_Ico_cos_nonneg {θ : ℕ → ℝ} {a b : ℕ} {φ : ℝ}
    (h : ∀ k, a ≤ k → k < b → 0 ≤ Real.cos (θ k - φ)) :
    0 ≤ ∑ k ∈ Finset.Ico a b, Real.cos (θ k - φ) :=
  Finset.sum_nonneg fun k hk => by
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
    exact h k hk1 hk2

/-- Exact chord formula on the unit circle around `q`. -/
lemma dist_add_uVec_sq (q : Plane) (x y : ℝ) :
    dist (q + uVec x) (q + uVec y) ^ 2 = 2 - 2 * Real.cos (y - x) := by
  rw [plane_dist_sq]
  simp only [PiLp.add_apply, uVec, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 := Real.sin_sq_add_cos_sq x
  have h2 := Real.sin_sq_add_cos_sq y
  have hc := Real.cos_sub y x
  linear_combination h1 + h2 + 2 * hc

/-- Two points of the unit circle around `q` whose angular gap lies in `(π/3, 5π/3)` are at
distance `> 1`. -/
theorem one_lt_dist_add_uVec (q : Plane) {x y : ℝ}
    (h1 : Real.pi / 3 < y - x) (h2 : y - x < 5 * Real.pi / 3) :
    1 < dist (q + uVec x) (q + uVec y) ∧ dist (q + uVec x) (q + uVec y) ≠ 1 ∧
      q + uVec x ≠ q + uVec y := by
  have hpi := Real.pi_pos
  have hcos : Real.cos (y - x) < 1 / 2 := by
    by_cases hle : y - x ≤ Real.pi
    · rw [← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, hle⟩ h1
    · push Not at hle
      have hlt : Real.cos (2 * Real.pi - (y - x)) < Real.cos (Real.pi / 3) :=
        Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
      rw [Real.cos_two_pi_sub, Real.cos_pi_div_three] at hlt
      exact hlt
  have hsq := dist_add_uVec_sq q x y
  have hnn := dist_nonneg (x := q + uVec x) (y := q + uVec y)
  exact gt_one_triple (by nlinarith)

/-- Two points of the unit circle around `q` whose angular gap is exactly `π/3` are at distance `1`. -/
lemma dist_add_uVec_eq_one (q : Plane) {x y : ℝ} (h : y - x = Real.pi / 3) :
    dist (q + uVec x) (q + uVec y) = 1 := by
  have hsq := dist_add_uVec_sq q x y
  rw [h, Real.cos_pi_div_three] at hsq
  have hnn := dist_nonneg (x := q + uVec x) (y := q + uVec y)
  nlinarith

/-! ## Section 1: Complete Intra-Interval Monotone-CW Separation (`T ≤ 5π/6`) -/

/-- **`p_a` vs `p_b` (`a + 2 ≤ b`).**
For `a + 3 ≤ b` this is unconditional on a monotone-CW arc of span `≤ 5π/6`. For `b = a + 2` the
exact distance is `2 cos (τ / 2)` with `τ = θ a - θ (a + 1)`, so the (sharp) extra hypothesis is
`τ < 2π/3`. (Inside a minimal counterexample use `OuterGeomChord.monotone_cw_p_dist_ne_one`, or
`interval_p_p_dist_gt_one` below, which need no angle hypothesis at all.) -/
theorem monotone_cw_p_p_dist_gt_one {X : Finset Plane} (C : OuterBoundary X)
    (i₀ : Fin C.poly.verts.length) {a b : ℕ} (hab : a + 2 ≤ b)
    (hmono : ∀ k, a ≤ k → k < b →
      walkAngle C i₀ (b - 1) ≤ walkAngle C i₀ k ∧ walkAngle C i₀ k ≤ walkAngle C i₀ a)
    (hspan_hi : walkAngle C i₀ a - walkAngle C i₀ (b - 1) ≤ 5 * Real.pi / 6)
    (hstep : b = a + 2 → walkAngle C i₀ a - walkAngle C i₀ (a + 1) < 2 * Real.pi / 3) :
    let pA := C.poly.v (shiftVert C i₀ a)
    let pB := C.poly.v (shiftVert C i₀ b)
    1 < dist pA pB ∧ dist pA pB ≠ 1 ∧ pA ≠ pB := by
  intro pA pB
  have hpi := Real.pi_pos
  set θ := walkAngle C i₀
  have hd : pB - pA = ∑ k ∈ Finset.Ico a b, uVec (θ k) :=
    polyline_diff_eq_sum_Ico C i₀ (by omega : a ≤ b)
  rcases Nat.lt_or_ge b (a + 4) with hlt | hge4
  · rcases Nat.lt_or_ge b (a + 3) with hlt3 | hge3
    · -- `b = a + 2`: bisector of the two edges.
      have hb : b = a + 2 := by omega
      have hst := hstep hb
      subst hb
      have hm := hmono (a + 1) (by omega) (by omega)
      simp only [show a + 2 - 1 = a + 1 by omega] at hm
      have hIco : Finset.Ico a (a + 2) = {a, a + 1} := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
      apply gt_one_of_proj ((θ a + θ (a + 1)) / 2)
      rw [hd, dot2_edge_sum, hIco, Finset.sum_pair (by omega)]
      rw [show θ a - (θ a + θ (a + 1)) / 2 = (θ a - θ (a + 1)) / 2 by ring,
        show θ (a + 1) - (θ a + θ (a + 1)) / 2 = -((θ a - θ (a + 1)) / 2) by ring, Real.cos_neg]
      have hc : (1 / 2 : ℝ) < Real.cos ((θ a - θ (a + 1)) / 2) := by
        rw [← Real.cos_pi_div_three]
        exact Real.strictAntiOn_cos ⟨by linarith [hm.2], by linarith⟩
          ⟨by linarith, by linarith⟩ (by linarith)
      linarith
    · -- `b = a + 3`: project onto the middle edge.
      have hb : b = a + 3 := by omega
      subst hb
      have hm1 := hmono (a + 1) (by omega) (by omega)
      simp only [show a + 3 - 1 = a + 2 by omega] at hm1 hspan_hi
      have hIco : Finset.Ico a (a + 3) = {a, a + 1, a + 2} := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
      apply gt_one_of_proj (θ (a + 1))
      rw [hd, dot2_edge_sum, hIco, Finset.sum_insert (by simp), Finset.sum_pair (by omega),
        sub_self, Real.cos_zero]
      have hpos := cos_add_cos_pos (x := θ a - θ (a + 1)) (y := θ (a + 2) - θ (a + 1))
        (by linarith [hm1.1, hm1.2]) (by linarith [hm1.1, hm1.2])
        (by linarith [hm1.1, hm1.2]) (by linarith [hm1.1, hm1.2])
      linarith
  · -- `b ≥ a + 4`: bisector projection, every edge contributes `> 1/4`.
    apply gt_one_of_proj ((θ a + θ (b - 1)) / 2)
    rw [hd, dot2_edge_sum]
    have hlo0 := (hmono a le_rfl (by omega)).1
    have hterm : ∀ k ∈ Finset.Ico a b,
        (1 / 4 : ℝ) < Real.cos (θ k - (θ a + θ (b - 1)) / 2) := by
      intro k hk
      obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
      obtain ⟨hlo, hhi⟩ := hmono k hk1 hk2
      exact cos_gt_quarter (by linarith) (by linarith)
    have hne : (Finset.Ico a b).Nonempty := ⟨a, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
    have hlt := Finset.sum_lt_sum_of_nonempty hne hterm
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hlt
    have h4 : (4 : ℝ) ≤ ((b - a : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ b - a)
    linarith

/-- **`p_a` vs `q_b` (`a + 1 ≤ b`)**: `p_a` lies strictly to the left of edge `b`. -/
theorem monotone_cw_p_q_dist_gt_one_right {X : Finset Plane} (C : OuterBoundary X)
    (i₀ : Fin C.poly.verts.length) {a b : ℕ} (hab : a + 1 ≤ b)
    (hmono : ∀ k, a ≤ k → k < b →
      walkAngle C i₀ b ≤ walkAngle C i₀ k ∧ walkAngle C i₀ k ≤ walkAngle C i₀ a)
    (hspan_hi : walkAngle C i₀ a - walkAngle C i₀ b ≤ 5 * Real.pi / 6) :
    let pA := C.poly.v (shiftVert C i₀ a)
    let qB := qInt (C.poly.v (shiftVert C i₀ b)) (C.poly.v (shiftVert C i₀ (b + 1)))
    1 < dist pA qB ∧ dist pA qB ≠ 1 ∧ pA ≠ qB := by
  intro pA qB
  have hpi := Real.pi_pos
  set θ := walkAngle C i₀
  set δ := (θ a - θ b) / 2
  have hlo0 := (hmono a le_rfl (by omega)).1
  have hδ0 : 0 ≤ δ := by dsimp only [δ]; linarith
  have hδhi : δ ≤ 5 * Real.pi / 12 := by dsimp only [δ]; linarith
  have hd : qB - pA = (∑ k ∈ Finset.Ico a b, uVec (θ k)) + uVec (θ b + Real.pi / 3) :=
    right_q_diff_eq C i₀ (by omega : a ≤ b)
  apply gt_one_of_proj ((θ a + θ b) / 2)
  rw [hd, dot2_add_left, dot2_edge_sum, dot2_uVec_eq_cos,
    show θ b + Real.pi / 3 - (θ a + θ b) / 2 = Real.pi / 3 - δ by dsimp only [δ]; ring]
  have hcδ : 0 ≤ Real.cos δ := by linarith [cos_ge_quarter (x := δ) (by linarith) hδhi]
  have hsum : Real.cos δ ≤ ∑ k ∈ Finset.Ico a b, Real.cos (θ k - (θ a + θ b) / 2) :=
    le_sum_Ico_cos (by omega) hcδ fun k hk1 hk2 => by
      obtain ⟨hlo, hhi⟩ := hmono k hk1 hk2
      have := cos_sub_mid_ge (t := θ k) (lo := θ b) (hi := θ a) hlo hhi (by linarith)
      exact this
  linarith [one_lt_cos_add_cos hδ0 hδhi]

/-- **`q_a` vs `p_b` (`a + 2 ≤ b`)**: `p_b` lies strictly to the right of edge `a`. -/
theorem monotone_cw_p_q_dist_gt_one_left {X : Finset Plane} (C : OuterBoundary X)
    (i₀ : Fin C.poly.verts.length) {a b : ℕ} (hab : a + 2 ≤ b)
    (hmono : ∀ k, a ≤ k → k < b →
      walkAngle C i₀ (b - 1) ≤ walkAngle C i₀ k ∧ walkAngle C i₀ k ≤ walkAngle C i₀ a)
    (hspan_hi : walkAngle C i₀ a - walkAngle C i₀ (b - 1) ≤ 5 * Real.pi / 6) :
    let qA := qInt (C.poly.v (shiftVert C i₀ a)) (C.poly.v (shiftVert C i₀ (a + 1)))
    let pB := C.poly.v (shiftVert C i₀ b)
    1 < dist qA pB ∧ dist qA pB ≠ 1 ∧ qA ≠ pB := by
  intro qA pB
  have hpi := Real.pi_pos
  set θ := walkAngle C i₀
  set δ := (θ a - θ (b - 1)) / 2
  have hlo0 := (hmono a le_rfl (by omega)).1
  have hδ0 : 0 ≤ δ := by dsimp only [δ]; linarith
  have hδhi : δ ≤ 5 * Real.pi / 12 := by dsimp only [δ]; linarith
  have hd : pB - qA = (∑ k ∈ Finset.Ico (a + 1) b, uVec (θ k)) - uVec (θ a + 2 * Real.pi / 3) :=
    left_q_diff_eq C i₀ (by omega : a + 1 ≤ b)
  apply gt_one_of_proj ((θ a + θ (b - 1)) / 2)
  rw [hd, dot2_sub_left, dot2_edge_sum, dot2_uVec_eq_cos,
    show θ a + 2 * Real.pi / 3 - (θ a + θ (b - 1)) / 2 = Real.pi - (Real.pi / 3 - δ) by
      dsimp only [δ]; ring, Real.cos_pi_sub]
  have hcδ : 0 ≤ Real.cos δ := by linarith [cos_ge_quarter (x := δ) (by linarith) hδhi]
  have hsum : Real.cos δ ≤ ∑ k ∈ Finset.Ico (a + 1) b, Real.cos (θ k - (θ a + θ (b - 1)) / 2) :=
    le_sum_Ico_cos (by omega) hcδ fun k hk1 hk2 => by
      obtain ⟨hlo, hhi⟩ := hmono k (by omega) hk2
      have := cos_sub_mid_ge (t := θ k) (lo := θ (b - 1)) (hi := θ a) hlo hhi (by linarith)
      exact this
  linarith [one_lt_cos_add_cos hδ0 hδhi]

/-- **`q_a` vs `q_b` (`a + 2 ≤ b`)** (specialisation of
`OuterWindowChord.monotone_cw_apex_dist_gt_one`). -/
theorem monotone_cw_q_q_dist_gt_one {X : Finset Plane} (C : OuterBoundary X)
    (i₀ : Fin C.poly.verts.length) {a b : ℕ} (hab : a + 2 ≤ b)
    (hmono : ∀ k, a ≤ k → k < b →
      walkAngle C i₀ b ≤ walkAngle C i₀ k ∧ walkAngle C i₀ k ≤ walkAngle C i₀ a)
    (hspan_hi : walkAngle C i₀ a - walkAngle C i₀ b ≤ 5 * Real.pi / 6) :
    let qA := qInt (C.poly.v (shiftVert C i₀ a)) (C.poly.v (shiftVert C i₀ (a + 1)))
    let qB := qInt (C.poly.v (shiftVert C i₀ b)) (C.poly.v (shiftVert C i₀ (b + 1)))
    1 < dist qA qB ∧ dist qA qB ≠ 1 ∧ qA ≠ qB :=
  monotone_cw_apex_dist_gt_one C i₀ hab hmono
    (by linarith [(hmono a le_rfl (by omega)).1]) (by linarith [Real.pi_pos])

/-- **`p_a` vs `t_{b+1}` (`a ≤ b`, subtraction-free form)**, `t_{b+1} = q_b + q_{b+1} - p_{b+1}`.
In fact `3 / 2 ≤ dist`. -/
theorem monotone_cw_p_tApex_dist_gt_one_right' {X : Finset Plane} (C : OuterBoundary X)
    (i₀ : Fin C.poly.verts.length) {a b : ℕ} (hab : a ≤ b)
    (hmono : ∀ k, a ≤ k → k < b →
      walkAngle C i₀ b ≤ walkAngle C i₀ k ∧ walkAngle C i₀ k ≤ walkAngle C i₀ a)
    (hspan_hi : walkAngle C i₀ a - walkAngle C i₀ b ≤ 5 * Real.pi / 6)
    (hgR_lo : 0 ≤ walkAngle C i₀ b - walkAngle C i₀ (b + 1))
    (hgR_hi : walkAngle C i₀ b - walkAngle C i₀ (b + 1) ≤ Real.pi / 3) :
    let pA := C.poly.v (shiftVert C i₀ a)
    let tB := qInt (C.poly.v (shiftVert C i₀ b)) (C.poly.v (shiftVert C i₀ (b + 1))) +
      qInt (C.poly.v (shiftVert C i₀ (b + 1))) (C.poly.v (shiftVert C i₀ (b + 2))) -
      C.poly.v (shiftVert C i₀ (b + 1))
    1 < dist pA tB ∧ dist pA tB ≠ 1 ∧ pA ≠ tB := by
  intro pA tB
  have hpi := Real.pi_pos
  set θ := walkAngle C i₀
  have hd : tB - pA = (∑ k ∈ Finset.Ico a b, uVec (θ k)) + uVec (θ b + Real.pi / 3) +
      uVec (θ (b + 1) + Real.pi / 3) := right_t_diff_eq C i₀ hab
  apply gt_one_of_proj (θ b + Real.pi / 3)
  rw [hd, dot2_add_left, dot2_add_left, dot2_edge_sum, dot2_uVec_eq_cos, dot2_uVec_eq_cos,
    sub_self, Real.cos_zero,
    show θ (b + 1) + Real.pi / 3 - (θ b + Real.pi / 3) = -(θ b - θ (b + 1)) by ring, Real.cos_neg]
  have hsum : 0 ≤ ∑ k ∈ Finset.Ico a b, Real.cos (θ k - (θ b + Real.pi / 3)) :=
    sum_Ico_cos_nonneg fun k hk1 hk2 => by
      obtain ⟨hlo, hhi⟩ := hmono k hk1 hk2
      exact cos_nonneg_of_abs (by linarith) (by linarith)
  linarith [cos_ge_half (x := θ b - θ (b + 1)) (by linarith) hgR_hi]

/-- **`p_a` vs `t_b` (`a + 1 ≤ b`)**, `t_b = q_{b-1} + q_b - p_b`, right turn
`γ_R = θ (b - 1) - θ b ∈ [0, π/3]`. Includes `a = b - 1` (the left base vertex of the rhombus). -/
theorem monotone_cw_p_tApex_dist_gt_one_right {X : Finset Plane} (C : OuterBoundary X)
    (i₀ : Fin C.poly.verts.length) {a b : ℕ} (hab : a + 1 ≤ b)
    (hmono : ∀ k, a ≤ k → k < b - 1 →
      walkAngle C i₀ (b - 1) ≤ walkAngle C i₀ k ∧ walkAngle C i₀ k ≤ walkAngle C i₀ a)
    (hspan_hi : walkAngle C i₀ a - walkAngle C i₀ (b - 1) ≤ 5 * Real.pi / 6)
    (hgR_lo : 0 ≤ walkAngle C i₀ (b - 1) - walkAngle C i₀ b)
    (hgR_hi : walkAngle C i₀ (b - 1) - walkAngle C i₀ b ≤ Real.pi / 3) :
    let pA := C.poly.v (shiftVert C i₀ a)
    let tB := qInt (C.poly.v (shiftVert C i₀ (b - 1))) (C.poly.v (shiftVert C i₀ b)) +
      qInt (C.poly.v (shiftVert C i₀ b)) (C.poly.v (shiftVert C i₀ (b + 1))) -
      C.poly.v (shiftVert C i₀ b)
    1 < dist pA tB ∧ dist pA tB ≠ 1 ∧ pA ≠ tB := by
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hmono hspan_hi hgR_lo hgR_hi ⊢
  exact monotone_cw_p_tApex_dist_gt_one_right' C i₀ (by omega) hmono hspan_hi hgR_lo hgR_hi

/-- **`t_{a+1}` vs `p_b` (`a + 2 ≤ b`, subtraction-free form)**, `t_{a+1} = q_a + q_{a+1} - p_{a+1}`.
In fact `3 / 2 ≤ dist`. -/
theorem monotone_cw_p_tApex_dist_gt_one_left' {X : Finset Plane} (C : OuterBoundary X)
    (i₀ : Fin C.poly.verts.length) {a b : ℕ} (hab : a + 2 ≤ b)
    (hmono : ∀ k, a + 1 ≤ k → k < b →
      walkAngle C i₀ (b - 1) ≤ walkAngle C i₀ k ∧ walkAngle C i₀ k ≤ walkAngle C i₀ (a + 1))
    (hspan_hi : walkAngle C i₀ (a + 1) - walkAngle C i₀ (b - 1) ≤ 5 * Real.pi / 6)
    (hgL_lo : 0 ≤ walkAngle C i₀ a - walkAngle C i₀ (a + 1))
    (hgL_hi : walkAngle C i₀ a - walkAngle C i₀ (a + 1) ≤ Real.pi / 3) :
    let tA := qInt (C.poly.v (shiftVert C i₀ a)) (C.poly.v (shiftVert C i₀ (a + 1))) +
      qInt (C.poly.v (shiftVert C i₀ (a + 1))) (C.poly.v (shiftVert C i₀ (a + 2))) -
      C.poly.v (shiftVert C i₀ (a + 1))
    let pB := C.poly.v (shiftVert C i₀ b)
    1 < dist tA pB ∧ dist tA pB ≠ 1 ∧ tA ≠ pB := by
  intro tA pB
  have hpi := Real.pi_pos
  set θ := walkAngle C i₀
  have hd : pB - tA = (∑ k ∈ Finset.Ico (a + 2) b, uVec (θ k)) +
      uVec (θ (a + 1) - Real.pi / 3) - uVec (θ a + 2 * Real.pi / 3) := left_t_diff_eq C i₀ hab
  apply gt_one_of_proj (θ (a + 1) - Real.pi / 3)
  rw [hd, dot2_sub_left, dot2_add_left, dot2_edge_sum, dot2_uVec_eq_cos, dot2_uVec_eq_cos,
    sub_self, Real.cos_zero,
    show θ a + 2 * Real.pi / 3 - (θ (a + 1) - Real.pi / 3) = (θ a - θ (a + 1)) + Real.pi by ring,
    Real.cos_add_pi]
  have hsum : 0 ≤ ∑ k ∈ Finset.Ico (a + 2) b, Real.cos (θ k - (θ (a + 1) - Real.pi / 3)) :=
    sum_Ico_cos_nonneg fun k hk1 hk2 => by
      obtain ⟨hlo, hhi⟩ := hmono k (by omega) hk2
      exact cos_nonneg_of_abs (by linarith) (by linarith)
  linarith [cos_ge_half (x := θ a - θ (a + 1)) (by linarith) hgL_hi]

/-- **`t_a` vs `p_b` (`1 ≤ a`, `a + 1 ≤ b`)**, `t_a = q_{a-1} + q_a - p_a`, left turn
`γ_L = θ (a - 1) - θ a ∈ [0, π/3]`. Includes `b = a + 1` (the right base vertex of the rhombus). -/
theorem monotone_cw_p_tApex_dist_gt_one_left {X : Finset Plane} (C : OuterBoundary X)
    (i₀ : Fin C.poly.verts.length) {a b : ℕ} (ha : 1 ≤ a) (hab : a + 1 ≤ b)
    (hmono : ∀ k, a ≤ k → k < b →
      walkAngle C i₀ (b - 1) ≤ walkAngle C i₀ k ∧ walkAngle C i₀ k ≤ walkAngle C i₀ a)
    (hspan_hi : walkAngle C i₀ a - walkAngle C i₀ (b - 1) ≤ 5 * Real.pi / 6)
    (hgL_lo : 0 ≤ walkAngle C i₀ (a - 1) - walkAngle C i₀ a)
    (hgL_hi : walkAngle C i₀ (a - 1) - walkAngle C i₀ a ≤ Real.pi / 3) :
    let tA := qInt (C.poly.v (shiftVert C i₀ (a - 1))) (C.poly.v (shiftVert C i₀ a)) +
      qInt (C.poly.v (shiftVert C i₀ a)) (C.poly.v (shiftVert C i₀ (a + 1))) -
      C.poly.v (shiftVert C i₀ a)
    let pB := C.poly.v (shiftVert C i₀ b)
    1 < dist tA pB ∧ dist tA pB ≠ 1 ∧ tA ≠ pB := by
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hgL_lo hgL_hi ⊢
  exact monotone_cw_p_tApex_dist_gt_one_left' C i₀ (by omega) hmono hspan_hi hgL_lo hgL_hi

/-- **`q_a` vs `t_{b+1}` (`a + 1 ≤ b`, subtraction-free form)**. In fact `5 / 4 ≤ dist`. -/
theorem monotone_cw_q_tApex_dist_gt_one_right' {X : Finset Plane} (C : OuterBoundary X)
    (i₀ : Fin C.poly.verts.length) {a b : ℕ} (hab : a + 1 ≤ b)
    (hmono : ∀ k, a ≤ k → k < b →
      walkAngle C i₀ b ≤ walkAngle C i₀ k ∧ walkAngle C i₀ k ≤ walkAngle C i₀ a)
    (hspan_hi : walkAngle C i₀ a - walkAngle C i₀ b ≤ 5 * Real.pi / 6)
    (hgR_lo : 0 ≤ walkAngle C i₀ b - walkAngle C i₀ (b + 1))
    (hgR_hi : walkAngle C i₀ b - walkAngle C i₀ (b + 1) ≤ Real.pi / 3) :
    let qA := qInt (C.poly.v (shiftVert C i₀ a)) (C.poly.v (shiftVert C i₀ (a + 1)))
    let tB := qInt (C.poly.v (shiftVert C i₀ b)) (C.poly.v (shiftVert C i₀ (b + 1))) +
      qInt (C.poly.v (shiftVert C i₀ (b + 1))) (C.poly.v (shiftVert C i₀ (b + 2))) -
      C.poly.v (shiftVert C i₀ (b + 1))
    1 < dist qA tB ∧ dist qA tB ≠ 1 ∧ qA ≠ tB := by
  intro qA tB
  have hpi := Real.pi_pos
  set θ := walkAngle C i₀
  set δ := (θ a - θ b) / 2
  set γ := θ b - θ (b + 1)
  have hlo0 := (hmono a le_rfl (by omega)).1
  have hδ0 : 0 ≤ δ := by dsimp only [δ]; linarith
  have hδhi : δ ≤ 5 * Real.pi / 12 := by dsimp only [δ]; linarith
  have ht : tB - C.poly.v (shiftVert C i₀ (a + 1)) =
      (∑ k ∈ Finset.Ico (a + 1) b, uVec (θ k)) + uVec (θ b + Real.pi / 3) +
      uVec (θ (b + 1) + Real.pi / 3) := right_t_diff_eq C i₀ hab
  have hq : qA = C.poly.v (shiftVert C i₀ (a + 1)) + uVec (θ a + 2 * Real.pi / 3) :=
    qInt_eq_add_uVec_right (edge_uVec_eq C i₀ a)
  have hd : tB - qA = (∑ k ∈ Finset.Ico (a + 1) b, uVec (θ k)) + uVec (θ b + Real.pi / 3) +
      uVec (θ (b + 1) + Real.pi / 3) - uVec (θ a + 2 * Real.pi / 3) := by
    rw [← ht, hq]; abel
  apply gt_one_of_proj ((θ a + θ b) / 2)
  rw [hd, dot2_sub_left, dot2_add_left, dot2_add_left, dot2_edge_sum, dot2_uVec_eq_cos,
    dot2_uVec_eq_cos, dot2_uVec_eq_cos,
    show θ b + Real.pi / 3 - (θ a + θ b) / 2 = Real.pi / 3 - δ by dsimp only [δ]; ring,
    show θ (b + 1) + Real.pi / 3 - (θ a + θ b) / 2 = Real.pi / 3 - δ - γ by
      dsimp only [δ, γ]; ring,
    show θ a + 2 * Real.pi / 3 - (θ a + θ b) / 2 = Real.pi - (Real.pi / 3 - δ) by
      dsimp only [δ]; ring, Real.cos_pi_sub]
  have hsum : 0 ≤ ∑ k ∈ Finset.Ico (a + 1) b, Real.cos (θ k - (θ a + θ b) / 2) :=
    sum_Ico_cos_nonneg fun k hk1 hk2 => by
      obtain ⟨hlo, hhi⟩ := hmono k (by omega) hk2
      exact cos_nonneg_of_abs (by linarith) (by linarith)
  have h1 := cos_ge_half (x := Real.pi / 3 - δ) (by linarith) (by linarith)
  have h2 := cos_ge_quarter (x := Real.pi / 3 - δ - γ) (by linarith) (by linarith)
  linarith

/-- **`q_a` vs `t_b` (`a + 2 ≤ b`)**, `t_b = q_{b-1} + q_b - p_b`, `γ_R ∈ [0, π/3]`.
(`q_{b-1}` and `q_b` themselves are adjacent to `t_b`, so `a + 2 ≤ b` is exact.) -/
theorem monotone_cw_q_tApex_dist_gt_one_right {X : Finset Plane} (C : OuterBoundary X)
    (i₀ : Fin C.poly.verts.length) {a b : ℕ} (hab : a + 2 ≤ b)
    (hmono : ∀ k, a ≤ k → k < b - 1 →
      walkAngle C i₀ (b - 1) ≤ walkAngle C i₀ k ∧ walkAngle C i₀ k ≤ walkAngle C i₀ a)
    (hspan_hi : walkAngle C i₀ a - walkAngle C i₀ (b - 1) ≤ 5 * Real.pi / 6)
    (hgR_lo : 0 ≤ walkAngle C i₀ (b - 1) - walkAngle C i₀ b)
    (hgR_hi : walkAngle C i₀ (b - 1) - walkAngle C i₀ b ≤ Real.pi / 3) :
    let qA := qInt (C.poly.v (shiftVert C i₀ a)) (C.poly.v (shiftVert C i₀ (a + 1)))
    let tB := qInt (C.poly.v (shiftVert C i₀ (b - 1))) (C.poly.v (shiftVert C i₀ b)) +
      qInt (C.poly.v (shiftVert C i₀ b)) (C.poly.v (shiftVert C i₀ (b + 1))) -
      C.poly.v (shiftVert C i₀ b)
    1 < dist qA tB ∧ dist qA tB ≠ 1 ∧ qA ≠ tB := by
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hmono hspan_hi hgR_lo hgR_hi ⊢
  exact monotone_cw_q_tApex_dist_gt_one_right' C i₀ (by omega) hmono hspan_hi hgR_lo hgR_hi

/-- **`t_{a+1}` vs `q_b` (`a + 2 ≤ b`, subtraction-free form)**. In fact `5 / 4 ≤ dist`. -/
theorem monotone_cw_q_tApex_dist_gt_one_left' {X : Finset Plane} (C : OuterBoundary X)
    (i₀ : Fin C.poly.verts.length) {a b : ℕ} (hab : a + 2 ≤ b)
    (hmono : ∀ k, a + 1 ≤ k → k < b →
      walkAngle C i₀ b ≤ walkAngle C i₀ k ∧ walkAngle C i₀ k ≤ walkAngle C i₀ (a + 1))
    (hspan_hi : walkAngle C i₀ (a + 1) - walkAngle C i₀ b ≤ 5 * Real.pi / 6)
    (hgL_lo : 0 ≤ walkAngle C i₀ a - walkAngle C i₀ (a + 1))
    (hgL_hi : walkAngle C i₀ a - walkAngle C i₀ (a + 1) ≤ Real.pi / 3) :
    let tA := qInt (C.poly.v (shiftVert C i₀ a)) (C.poly.v (shiftVert C i₀ (a + 1))) +
      qInt (C.poly.v (shiftVert C i₀ (a + 1))) (C.poly.v (shiftVert C i₀ (a + 2))) -
      C.poly.v (shiftVert C i₀ (a + 1))
    let qB := qInt (C.poly.v (shiftVert C i₀ b)) (C.poly.v (shiftVert C i₀ (b + 1)))
    1 < dist tA qB ∧ dist tA qB ≠ 1 ∧ tA ≠ qB := by
  intro tA qB
  have hpi := Real.pi_pos
  set θ := walkAngle C i₀
  set δ := (θ (a + 1) - θ b) / 2
  set γ := θ a - θ (a + 1)
  have hlo0 := (hmono (a + 1) le_rfl (by omega)).1
  have hδ0 : 0 ≤ δ := by dsimp only [δ]; linarith
  have hδhi : δ ≤ 5 * Real.pi / 12 := by dsimp only [δ]; linarith
  have ht : C.poly.v (shiftVert C i₀ b) - tA = (∑ k ∈ Finset.Ico (a + 2) b, uVec (θ k)) +
      uVec (θ (a + 1) - Real.pi / 3) - uVec (θ a + 2 * Real.pi / 3) := left_t_diff_eq C i₀ hab
  have hq : qB = C.poly.v (shiftVert C i₀ b) + uVec (θ b + Real.pi / 3) :=
    qInt_eq_add_uVec_left (edge_uVec_eq C i₀ b)
  have hd : qB - tA = (∑ k ∈ Finset.Ico (a + 2) b, uVec (θ k)) +
      uVec (θ (a + 1) - Real.pi / 3) - uVec (θ a + 2 * Real.pi / 3) +
      uVec (θ b + Real.pi / 3) := by
    rw [← ht, hq]; abel
  apply gt_one_of_proj ((θ (a + 1) + θ b) / 2)
  rw [hd, dot2_add_left, dot2_sub_left, dot2_add_left, dot2_edge_sum, dot2_uVec_eq_cos,
    dot2_uVec_eq_cos, dot2_uVec_eq_cos,
    show θ (a + 1) - Real.pi / 3 - (θ (a + 1) + θ b) / 2 = δ - Real.pi / 3 by
      dsimp only [δ]; ring,
    show θ a + 2 * Real.pi / 3 - (θ (a + 1) + θ b) / 2 = (γ + δ - Real.pi / 3) + Real.pi by
      dsimp only [δ, γ]; ring,
    show θ b + Real.pi / 3 - (θ (a + 1) + θ b) / 2 = Real.pi / 3 - δ by dsimp only [δ]; ring,
    Real.cos_add_pi]
  have hsum : 0 ≤ ∑ k ∈ Finset.Ico (a + 2) b, Real.cos (θ k - (θ (a + 1) + θ b) / 2) :=
    sum_Ico_cos_nonneg fun k hk1 hk2 => by
      obtain ⟨hlo, hhi⟩ := hmono k (by omega) hk2
      exact cos_nonneg_of_abs (by linarith) (by linarith)
  have h1 := cos_ge_half (x := δ - Real.pi / 3) (by linarith) (by linarith)
  have h2 := cos_ge_quarter (x := γ + δ - Real.pi / 3) (by linarith) (by linarith)
  have h3 := cos_ge_half (x := Real.pi / 3 - δ) (by linarith) (by linarith)
  linarith

/-- **`t_a` vs `q_b` (`1 ≤ a`, `a + 1 ≤ b`)**, `t_a = q_{a-1} + q_a - p_a`, `γ_L ∈ [0, π/3]`.
(`q_{a-1}` and `q_a` themselves are adjacent to `t_a`, so `a + 1 ≤ b` is exact. Note that at
`γ_L = π/3` the local angle of `t_a` around `q_a` is exactly `π`, which is outside the range of
`monotone_cw_upper_apex_dist_gt_one_left`.) -/
theorem monotone_cw_q_tApex_dist_gt_one_left {X : Finset Plane} (C : OuterBoundary X)
    (i₀ : Fin C.poly.verts.length) {a b : ℕ} (ha : 1 ≤ a) (hab : a + 1 ≤ b)
    (hmono : ∀ k, a ≤ k → k < b →
      walkAngle C i₀ b ≤ walkAngle C i₀ k ∧ walkAngle C i₀ k ≤ walkAngle C i₀ a)
    (hspan_hi : walkAngle C i₀ a - walkAngle C i₀ b ≤ 5 * Real.pi / 6)
    (hgL_lo : 0 ≤ walkAngle C i₀ (a - 1) - walkAngle C i₀ a)
    (hgL_hi : walkAngle C i₀ (a - 1) - walkAngle C i₀ a ≤ Real.pi / 3) :
    let tA := qInt (C.poly.v (shiftVert C i₀ (a - 1))) (C.poly.v (shiftVert C i₀ a)) +
      qInt (C.poly.v (shiftVert C i₀ a)) (C.poly.v (shiftVert C i₀ (a + 1))) -
      C.poly.v (shiftVert C i₀ a)
    let qB := qInt (C.poly.v (shiftVert C i₀ b)) (C.poly.v (shiftVert C i₀ (b + 1)))
    1 < dist tA qB ∧ dist tA qB ≠ 1 ∧ tA ≠ qB := by
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hgL_lo hgL_hi ⊢
  exact monotone_cw_q_tApex_dist_gt_one_left' C i₀ (by omega) hmono hspan_hi hgL_lo hgL_hi

/-- **Upper neighbor `u_a = q_a + uVec (θ a + α)` vs `p_b` (`a + 2 ≤ b`, `α ∈ (0, π]`).**
Sharp: at `α = 0` with a straight boundary, `u_a` is the position of `q_{a+1}` and
`dist u_a p_{a+2} = 1`. -/
theorem monotone_cw_upper_p_dist_gt_one_left {X : Finset Plane} (C : OuterBoundary X)
    (i₀ : Fin C.poly.verts.length) {a b : ℕ} (hab : a + 2 ≤ b) {α : ℝ}
    (hα0 : 0 < α) (hαpi : α ≤ Real.pi)
    (hmono : ∀ k, a ≤ k → k < b →
      walkAngle C i₀ (b - 1) ≤ walkAngle C i₀ k ∧ walkAngle C i₀ k ≤ walkAngle C i₀ a)
    (hspan_hi : walkAngle C i₀ a - walkAngle C i₀ (b - 1) ≤ 5 * Real.pi / 6) :
    let uA := qInt (C.poly.v (shiftVert C i₀ a)) (C.poly.v (shiftVert C i₀ (a + 1))) +
      uVec (walkAngle C i₀ a + α)
    let pB := C.poly.v (shiftVert C i₀ b)
    1 < dist uA pB ∧ dist uA pB ≠ 1 ∧ uA ≠ pB := by
  intro uA pB
  have hpi := Real.pi_pos
  set θ := walkAngle C i₀
  set τ := θ a - θ (a + 1)
  obtain ⟨hlo1, hhi1⟩ := hmono (a + 1) (by omega) (by omega)
  have hτ0 : 0 ≤ τ := by dsimp only [τ]; linarith
  have hτhi : τ ≤ 5 * Real.pi / 6 := by dsimp only [τ]; linarith
  have hq : pB - qInt (C.poly.v (shiftVert C i₀ a)) (C.poly.v (shiftVert C i₀ (a + 1))) =
      (∑ k ∈ Finset.Ico (a + 1) b, uVec (θ k)) - uVec (θ a + 2 * Real.pi / 3) :=
    left_q_diff_eq C i₀ (by omega : a + 1 ≤ b)
  have hd : pB - uA = uVec (θ (a + 1)) + (∑ k ∈ Finset.Ico (a + 2) b, uVec (θ k)) -
      uVec (θ a + 2 * Real.pi / 3) - uVec (θ a + α) := by
    rw [← Finset.sum_eq_sum_Ico_succ_bot (by omega : a + 1 < b) (fun k => uVec (θ k)), ← hq]
    dsimp only [uA]; abel
  by_cases hcase : τ < α + 2 * Real.pi / 3
  · -- Case 1: project onto `θ a - π/3`.
    apply gt_one_of_proj (θ a - Real.pi / 3)
    rw [hd, dot2_sub_left, dot2_sub_left, dot2_add_left, dot2_edge_sum, dot2_uVec_eq_cos,
      dot2_uVec_eq_cos, dot2_uVec_eq_cos,
      show θ (a + 1) - (θ a - Real.pi / 3) = Real.pi / 3 - τ by dsimp only [τ]; ring,
      show θ a + 2 * Real.pi / 3 - (θ a - Real.pi / 3) = Real.pi by ring,
      show θ a + α - (θ a - Real.pi / 3) = α + Real.pi / 3 by ring, Real.cos_pi]
    have hsum : 0 ≤ ∑ k ∈ Finset.Ico (a + 2) b, Real.cos (θ k - (θ a - Real.pi / 3)) :=
      sum_Ico_cos_nonneg fun k hk1 hk2 => by
        obtain ⟨hlo, hhi⟩ := hmono k (by omega) hk2
        exact cos_nonneg_of_abs (by linarith) (by linarith)
    have hlt := cos_lt_cos_of_half (x := Real.pi / 3 - τ) (y := α + Real.pi / 3)
      (by linarith) (by linarith) (by linarith) (by linarith)
    linarith
  · -- Case 2: `τ ≥ α + 2π/3`; project onto `θ a - π/2`.
    push Not at hcase
    apply gt_one_of_proj (θ a - Real.pi / 2)
    rw [hd, dot2_sub_left, dot2_sub_left, dot2_add_left, dot2_edge_sum, dot2_uVec_eq_cos,
      dot2_uVec_eq_cos, dot2_uVec_eq_cos,
      show θ (a + 1) - (θ a - Real.pi / 2) = Real.pi / 2 - τ by dsimp only [τ]; ring,
      show θ a + 2 * Real.pi / 3 - (θ a - Real.pi / 2) = 2 * Real.pi / 3 + Real.pi / 2 by ring,
      show θ a + α - (θ a - Real.pi / 2) = α + Real.pi / 2 by ring,
      Real.cos_pi_div_two_sub, Real.cos_add_pi_div_two, Real.cos_add_pi_div_two,
      show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
    have hsum : 0 ≤ ∑ k ∈ Finset.Ico (a + 2) b, Real.cos (θ k - (θ a - Real.pi / 2)) :=
      sum_Ico_cos_nonneg fun k hk1 hk2 => by
        obtain ⟨hlo, hhi⟩ := hmono k (by omega) hk2
        exact cos_nonneg_of_abs (by linarith) (by linarith)
    have hsτ := sin_ge_half (τ := τ) (by linarith) hτhi
    have hsα : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0.le hαpi
    linarith [sqrt3_gt_one]

/-- **`p_a` vs upper neighbor `u_b = q_b + uVec (θ b + β)` (`a + 1 ≤ b`, `β ∈ [0, π)`).**
Sharp: at `β = π` with a straight boundary, `u_b` is the position of `q_{b-1}` and
`dist p_{b-1} u_b = 1`. -/
theorem monotone_cw_upper_p_dist_gt_one_right {X : Finset Plane} (C : OuterBoundary X)
    (i₀ : Fin C.poly.verts.length) {a b : ℕ} (hab : a + 1 ≤ b) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβpi : β < Real.pi)
    (hmono : ∀ k, a ≤ k → k < b →
      walkAngle C i₀ b ≤ walkAngle C i₀ k ∧ walkAngle C i₀ k ≤ walkAngle C i₀ a)
    (hspan_hi : walkAngle C i₀ a - walkAngle C i₀ b ≤ 5 * Real.pi / 6) :
    let pA := C.poly.v (shiftVert C i₀ a)
    let uB := qInt (C.poly.v (shiftVert C i₀ b)) (C.poly.v (shiftVert C i₀ (b + 1))) +
      uVec (walkAngle C i₀ b + β)
    1 < dist pA uB ∧ dist pA uB ≠ 1 ∧ pA ≠ uB := by
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  intro pA uB
  have hpi := Real.pi_pos
  set θ := walkAngle C i₀
  set τ := θ b - θ (b + 1)
  obtain ⟨hlo1, hhi1⟩ := hmono b (by omega) (by omega)
  have hτ0 : 0 ≤ τ := by dsimp only [τ]; linarith
  have hτhi : τ ≤ 5 * Real.pi / 6 := by dsimp only [τ]; linarith
  have hq : qInt (C.poly.v (shiftVert C i₀ (b + 1))) (C.poly.v (shiftVert C i₀ (b + 1 + 1))) - pA =
      (∑ k ∈ Finset.Ico a (b + 1), uVec (θ k)) + uVec (θ (b + 1) + Real.pi / 3) :=
    right_q_diff_eq C i₀ (by omega : a ≤ b + 1)
  have hd : uB - pA = (∑ k ∈ Finset.Ico a b, uVec (θ k)) + uVec (θ b) +
      uVec (θ (b + 1) + Real.pi / 3) + uVec (θ (b + 1) + β) := by
    rw [← Finset.sum_Ico_succ_top (by omega : a ≤ b) (fun k => uVec (θ k)), ← hq]
    dsimp only [uB]; abel
  by_cases hcase : τ + β < 5 * Real.pi / 3
  · -- Case 1: project onto `θ (b + 1) + π/3`.
    apply gt_one_of_proj (θ (b + 1) + Real.pi / 3)
    rw [hd, dot2_add_left, dot2_add_left, dot2_add_left, dot2_edge_sum, dot2_uVec_eq_cos,
      dot2_uVec_eq_cos, dot2_uVec_eq_cos, sub_self, Real.cos_zero,
      show θ b - (θ (b + 1) + Real.pi / 3) = τ - Real.pi / 3 by dsimp only [τ]; ring,
      show θ (b + 1) + β - (θ (b + 1) + Real.pi / 3) = β - Real.pi / 3 by ring]
    have hsum : 0 ≤ ∑ k ∈ Finset.Ico a b, Real.cos (θ k - (θ (b + 1) + Real.pi / 3)) :=
      sum_Ico_cos_nonneg fun k hk1 hk2 => by
        obtain ⟨hlo, hhi⟩ := hmono k hk1 (by omega)
        exact cos_nonneg_of_abs (by linarith) (by linarith)
    have hpos := cos_add_cos_pos (x := τ - Real.pi / 3) (y := β - Real.pi / 3)
      (by linarith) (by linarith) (by linarith) (by linarith)
    linarith
  · -- Case 2: `τ + β ≥ 5π/3`; project onto `θ (b + 1) + π/2`.
    push Not at hcase
    apply gt_one_of_proj (θ (b + 1) + Real.pi / 2)
    rw [hd, dot2_add_left, dot2_add_left, dot2_add_left, dot2_edge_sum, dot2_uVec_eq_cos,
      dot2_uVec_eq_cos, dot2_uVec_eq_cos,
      show θ b - (θ (b + 1) + Real.pi / 2) = τ - Real.pi / 2 by dsimp only [τ]; ring,
      show θ (b + 1) + Real.pi / 3 - (θ (b + 1) + Real.pi / 2) = -(Real.pi / 6) by ring,
      show θ (b + 1) + β - (θ (b + 1) + Real.pi / 2) = β - Real.pi / 2 by ring,
      Real.cos_sub_pi_div_two, Real.cos_sub_pi_div_two, Real.cos_neg, Real.cos_pi_div_six]
    have hsum : 0 ≤ ∑ k ∈ Finset.Ico a b, Real.cos (θ k - (θ (b + 1) + Real.pi / 2)) :=
      sum_Ico_cos_nonneg fun k hk1 hk2 => by
        obtain ⟨hlo, hhi⟩ := hmono k hk1 (by omega)
        exact cos_nonneg_of_abs (by linarith) (by linarith)
    have hsτ := sin_ge_half (τ := τ) (by linarith) hτhi
    have hsβ : 0 ≤ Real.sin β := Real.sin_nonneg_of_nonneg_of_le_pi hβ0 hβpi.le
    linarith [sqrt3_gt_one]

/-- **Same-triangle case:** an upper neighbor `u = q_a + uVec (θ a + α)` with `α ∈ (0, π)` is at
distance `> 1` from BOTH base vertices `p_a`, `p_{a+1}` of its own triangle (no monotonicity
needed). Sharp: `α = 0` gives `dist u p_{a+1} = 1` and `α = π` gives `dist u p_a = 1`. -/
theorem upper_base_dist_gt_one {X : Finset Plane} (C : OuterBoundary X)
    (i₀ : Fin C.poly.verts.length) (a : ℕ) {α : ℝ} (hα0 : 0 < α) (hαpi : α < Real.pi) :
    let uA := qInt (C.poly.v (shiftVert C i₀ a)) (C.poly.v (shiftVert C i₀ (a + 1))) +
      uVec (walkAngle C i₀ a + α)
    let pA := C.poly.v (shiftVert C i₀ a)
    let pA1 := C.poly.v (shiftVert C i₀ (a + 1))
    (1 < dist uA pA ∧ dist uA pA ≠ 1 ∧ uA ≠ pA) ∧
    (1 < dist pA1 uA ∧ dist pA1 uA ≠ 1 ∧ pA1 ≠ uA) := by
  intro uA pA pA1
  have hpi := Real.pi_pos
  set θ := walkAngle C i₀ a
  set q := qInt pA pA1
  have hqL : q = pA + uVec (θ + Real.pi / 3) := qInt_eq_add_uVec_left (edge_uVec_eq C i₀ a)
  have hqR : q = pA1 + uVec (θ + 2 * Real.pi / 3) := qInt_eq_add_uVec_right (edge_uVec_eq C i₀ a)
  have hpA : pA = q + uVec (θ + 4 * Real.pi / 3) := by
    rw [show θ + 4 * Real.pi / 3 = (θ + Real.pi / 3) + Real.pi by ring, uVec_add_pi, hqL]; abel
  have hpA1 : pA1 = q + uVec (θ - Real.pi / 3) := by
    have h := uVec_add_pi (θ - Real.pi / 3)
    rw [show θ - Real.pi / 3 + Real.pi = θ + 2 * Real.pi / 3 by ring] at h
    rw [hqR, h]; abel
  constructor
  · rw [hpA]
    exact one_lt_dist_add_uVec q (by linarith) (by linarith)
  · rw [hpA1]
    exact one_lt_dist_add_uVec q (by linarith) (by linarith)

/-- **Same-rhombus case:** the merged apex `t_{b+1} = q_b + q_{b+1} - p_{b+1}` and its own base
vertex `p_{b+1}` satisfy `dist p_{b+1} t_{b+1} ^ 2 = 2 + 2 cos (π/3 + γ)` with
`γ = θ b - θ (b + 1)`; hence `1 < dist` exactly when `γ < π/3` (at `γ = π/3` the distance is `1`). -/
theorem tApex_base_dist_gt_one' {X : Finset Plane} (C : OuterBoundary X)
    (i₀ : Fin C.poly.verts.length) (b : ℕ)
    (hg_lo : 0 ≤ walkAngle C i₀ b - walkAngle C i₀ (b + 1))
    (hg_hi : walkAngle C i₀ b - walkAngle C i₀ (b + 1) < Real.pi / 3) :
    let pB := C.poly.v (shiftVert C i₀ (b + 1))
    let tB := qInt (C.poly.v (shiftVert C i₀ b)) (C.poly.v (shiftVert C i₀ (b + 1))) +
      qInt (C.poly.v (shiftVert C i₀ (b + 1))) (C.poly.v (shiftVert C i₀ (b + 2))) -
      C.poly.v (shiftVert C i₀ (b + 1))
    1 < dist pB tB ∧ dist pB tB ≠ 1 ∧ pB ≠ tB := by
  intro pB tB
  have hpi := Real.pi_pos
  set θ := walkAngle C i₀
  set q := qInt (C.poly.v (shiftVert C i₀ b)) pB
  have ht : tB = pB + uVec (θ b + 2 * Real.pi / 3) + uVec (θ (b + 1) + Real.pi / 3) :=
    rhombus_apex_eq_add_uVec (edge_uVec_eq C i₀ b) (edge_uVec_eq C i₀ (b + 1))
  have hqR : q = pB + uVec (θ b + 2 * Real.pi / 3) := qInt_eq_add_uVec_right (edge_uVec_eq C i₀ b)
  have hpB : pB = q + uVec (θ b - Real.pi / 3) := by
    have h := uVec_add_pi (θ b - Real.pi / 3)
    rw [show θ b - Real.pi / 3 + Real.pi = θ b + 2 * Real.pi / 3 by ring] at h
    rw [hqR, h]; abel
  have htq : tB = q + uVec (θ (b + 1) + Real.pi / 3) := by rw [ht, hqR]
  have key := one_lt_dist_add_uVec q (x := θ b - Real.pi / 3) (y := θ (b + 1) + Real.pi / 3)
    (by linarith) (by linarith)
  rw [← hpB, ← htq] at key
  exact key

/-! ## Section 1b: Interval-Indexed Wrappers (`intVert C r j`, `intTEff C r ≤ 5π/6`) -/

/-- Inside ANY interval `r` with `intTEff C r ≤ 5π/6`, `walkAngle` (based at `deg3Idx C r`) is
antitone and has total span `≤ 5π/6` between any two edges `k₁ ≤ k₂ < intLen C r`. -/
lemma interval_walkAngle_span {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (hk2 : k₂ < intLen C r) :
    walkAngle C (deg3Idx C r) k₂ ≤ walkAngle C (deg3Idx C r) k₁ ∧
    walkAngle C (deg3Idx C r) k₁ - walkAngle C (deg3Idx C r) k₂ ≤ 5 * Real.pi / 6 := by
  refine ⟨walkAngle_interval_antitone C r hle hk2, ?_⟩
  have hm1 := walkAngle_interval_mem_psi C r 0 (k := k₁)
    (by simpa [cycShift_zero] using (by omega : k₁ < intLen C r))
  have hm2 := walkAngle_interval_mem_psi C r 0 (k := k₂) (by simpa [cycShift_zero] using hk2)
  simp only [winOff, zero_add, cycShift_zero] at hm1 hm2
  linarith

/-- Monotone envelope `θ b ≤ θ k ≤ θ a` for all `a ≤ k ≤ b < intLen C r`. -/
lemma interval_walkAngle_mono {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) {a b : ℕ} (hb : b < intLen C r) :
    ∀ k, a ≤ k → k ≤ b →
      walkAngle C (deg3Idx C r) b ≤ walkAngle C (deg3Idx C r) k ∧
      walkAngle C (deg3Idx C r) k ≤ walkAngle C (deg3Idx C r) a :=
  fun _ hk1 hk2 => ⟨walkAngle_interval_antitone C r hk2 hb,
    walkAngle_interval_antitone C r hk1 (by omega)⟩

/-- **`p_{j₁}` vs `p_{j₂}` inside one interval (`j₁ + 2 ≤ j₂ ≤ intLen C r`)**: no angle
hypothesis at all (monotone-CW chord exclusion + penny separation). -/
theorem interval_p_p_dist_gt_one {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) {j₁ j₂ : ℕ} (h12 : j₁ + 2 ≤ j₂) (hj2 : j₂ ≤ intLen C r) :
    let pA := C.poly.v (intVert C r j₁)
    let pB := C.poly.v (intVert C r j₂)
    1 < dist pA pB ∧ dist pA pB ≠ 1 ∧ pA ≠ pB := by
  intro pA pB
  have hD5 := intLen_add_five_le_verts_length C r
  set a := shiftVert C (deg3Idx C r) j₁
  have hB : pB = C.poly.v (shiftVert C a (j₂ - j₁)) := by
    dsimp only [pB, a]
    rw [shiftVert_add, show j₁ + (j₂ - j₁) = j₂ by omega]; rfl
  have hA : pA = C.poly.v a := rfl
  have hne_idx : shiftVert C a (j₂ - j₁) ≠ a :=
    shiftVert_ne_self_of_pos_lt C a (by omega) (by omega)
  have hne : pA ≠ pB := by
    rw [hA, hB]; exact fun h => hne_idx (C.poly.v_inj h).symm
  have hsep : 1 ≤ dist pA pB := M.hX (C.mem_X _) (C.mem_X _) hne
  have hne1 : dist pA pB ≠ 1 := by
    rw [hA, hB]
    refine monotone_cw_p_dist_ne_one C a (by omega) (by omega) fun j hj => ?_
    obtain ⟨hj1, hj2'⟩ := Finset.mem_Ioo.mp hj
    have hsh : shiftVert C a j = intVert C r (j₁ + j) := by
      dsimp only [a]; rw [shiftVert_add]; rfl
    rw [hsh]
    exact intVert_interior_polyAngle_ge_pi C r (by omega) (by omega)
  exact gt_one_triple (lt_of_le_of_ne hsep hne1.symm)

/-- **`p_{j₁}` vs `q_{j₂}` (`j₁ + 1 ≤ j₂ < intLen C r`).** -/
theorem interval_p_q_dist_gt_one_right {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {j₁ j₂ : ℕ} (h12 : j₁ + 1 ≤ j₂) (hj2 : j₂ < intLen C r) :
    let pA := C.poly.v (intVert C r j₁)
    let qB := qInt (C.poly.v (intVert C r j₂)) (C.poly.v (intVert C r (j₂ + 1)))
    1 < dist pA qB ∧ dist pA qB ≠ 1 ∧ pA ≠ qB :=
  monotone_cw_p_q_dist_gt_one_right C (deg3Idx C r) h12
    (fun k hk1 hk2 => interval_walkAngle_mono C r hj2 k hk1 (by omega))
    (interval_walkAngle_span C r hT (by omega) hj2).2

/-- **`q_{j₁}` vs `p_{j₂}` (`j₁ + 2 ≤ j₂ ≤ intLen C r`).** -/
theorem interval_p_q_dist_gt_one_left {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {j₁ j₂ : ℕ} (h12 : j₁ + 2 ≤ j₂) (hj2 : j₂ ≤ intLen C r) :
    let qA := qInt (C.poly.v (intVert C r j₁)) (C.poly.v (intVert C r (j₁ + 1)))
    let pB := C.poly.v (intVert C r j₂)
    1 < dist qA pB ∧ dist qA pB ≠ 1 ∧ qA ≠ pB :=
  monotone_cw_p_q_dist_gt_one_left C (deg3Idx C r) h12
    (fun k hk1 hk2 => interval_walkAngle_mono C r (by omega) k hk1 (by omega))
    (interval_walkAngle_span C r hT (by omega) (by omega)).2

/-- **`q_{j₁}` vs `q_{j₂}` (`j₁ + 2 ≤ j₂ < intLen C r`).** -/
theorem interval_q_q_dist_gt_one {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {j₁ j₂ : ℕ} (h12 : j₁ + 2 ≤ j₂) (hj2 : j₂ < intLen C r) :
    let qA := qInt (C.poly.v (intVert C r j₁)) (C.poly.v (intVert C r (j₁ + 1)))
    let qB := qInt (C.poly.v (intVert C r j₂)) (C.poly.v (intVert C r (j₂ + 1)))
    1 < dist qA qB ∧ dist qA qB ≠ 1 ∧ qA ≠ qB :=
  monotone_cw_q_q_dist_gt_one C (deg3Idx C r) h12
    (fun k hk1 hk2 => interval_walkAngle_mono C r hj2 k hk1 (by omega))
    (interval_walkAngle_span C r hT (by omega) hj2).2

/-- **`p_{j₁}` vs `t_{j₂} = q_{j₂-1} + q_{j₂} - p_{j₂}` (`j₁ + 1 ≤ j₂ < intLen C r`,
turn at `p_{j₂}` at most `π/3`).** -/
theorem interval_p_tApex_dist_gt_one_right {M : MinimalCounterexample19_72}
    (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {j₁ j₂ : ℕ} (h12 : j₁ + 1 ≤ j₂) (hj2 : j₂ < intLen C r)
    (hg : walkAngle C (deg3Idx C r) (j₂ - 1) - walkAngle C (deg3Idx C r) j₂ ≤ Real.pi / 3) :
    let pA := C.poly.v (intVert C r j₁)
    let tB := qInt (C.poly.v (intVert C r (j₂ - 1))) (C.poly.v (intVert C r j₂)) +
      qInt (C.poly.v (intVert C r j₂)) (C.poly.v (intVert C r (j₂ + 1))) -
      C.poly.v (intVert C r j₂)
    1 < dist pA tB ∧ dist pA tB ≠ 1 ∧ pA ≠ tB :=
  monotone_cw_p_tApex_dist_gt_one_right C (deg3Idx C r) h12
    (fun k hk1 hk2 => interval_walkAngle_mono C r (by omega) k hk1 (by omega))
    (interval_walkAngle_span C r hT (by omega) (by omega)).2
    (by linarith [walkAngle_interval_antitone C r (Nat.sub_le j₂ 1) hj2]) hg

/-- **`t_{j₁} = q_{j₁-1} + q_{j₁} - p_{j₁}` vs `p_{j₂}` (`1 ≤ j₁`, `j₁ + 1 ≤ j₂ ≤ intLen C r`,
turn at `p_{j₁}` at most `π/3`).** -/
theorem interval_p_tApex_dist_gt_one_left {M : MinimalCounterexample19_72}
    (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {j₁ j₂ : ℕ} (h1 : 1 ≤ j₁) (h12 : j₁ + 1 ≤ j₂) (hj2 : j₂ ≤ intLen C r)
    (hg : walkAngle C (deg3Idx C r) (j₁ - 1) - walkAngle C (deg3Idx C r) j₁ ≤ Real.pi / 3) :
    let tA := qInt (C.poly.v (intVert C r (j₁ - 1))) (C.poly.v (intVert C r j₁)) +
      qInt (C.poly.v (intVert C r j₁)) (C.poly.v (intVert C r (j₁ + 1))) -
      C.poly.v (intVert C r j₁)
    let pB := C.poly.v (intVert C r j₂)
    1 < dist tA pB ∧ dist tA pB ≠ 1 ∧ tA ≠ pB :=
  monotone_cw_p_tApex_dist_gt_one_left C (deg3Idx C r) h1 h12
    (fun k hk1 hk2 => interval_walkAngle_mono C r (by omega) k hk1 (by omega))
    (interval_walkAngle_span C r hT (by omega) (by omega)).2
    (by linarith [walkAngle_interval_antitone C r (Nat.sub_le j₁ 1) (by omega : j₁ < intLen C r)])
    hg

/-- **`q_{j₁}` vs `t_{j₂}` (`j₁ + 2 ≤ j₂ < intLen C r`, turn at `p_{j₂}` at most `π/3`).** -/
theorem interval_q_tApex_dist_gt_one_right {M : MinimalCounterexample19_72}
    (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {j₁ j₂ : ℕ} (h12 : j₁ + 2 ≤ j₂) (hj2 : j₂ < intLen C r)
    (hg : walkAngle C (deg3Idx C r) (j₂ - 1) - walkAngle C (deg3Idx C r) j₂ ≤ Real.pi / 3) :
    let qA := qInt (C.poly.v (intVert C r j₁)) (C.poly.v (intVert C r (j₁ + 1)))
    let tB := qInt (C.poly.v (intVert C r (j₂ - 1))) (C.poly.v (intVert C r j₂)) +
      qInt (C.poly.v (intVert C r j₂)) (C.poly.v (intVert C r (j₂ + 1))) -
      C.poly.v (intVert C r j₂)
    1 < dist qA tB ∧ dist qA tB ≠ 1 ∧ qA ≠ tB :=
  monotone_cw_q_tApex_dist_gt_one_right C (deg3Idx C r) h12
    (fun k hk1 hk2 => interval_walkAngle_mono C r (by omega) k hk1 (by omega))
    (interval_walkAngle_span C r hT (by omega) (by omega)).2
    (by linarith [walkAngle_interval_antitone C r (Nat.sub_le j₂ 1) hj2]) hg

/-- **`t_{j₁}` vs `q_{j₂}` (`1 ≤ j₁`, `j₁ + 1 ≤ j₂ < intLen C r`, turn at `p_{j₁}` at most
`π/3`).** -/
theorem interval_q_tApex_dist_gt_one_left {M : MinimalCounterexample19_72}
    (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {j₁ j₂ : ℕ} (h1 : 1 ≤ j₁) (h12 : j₁ + 1 ≤ j₂) (hj2 : j₂ < intLen C r)
    (hg : walkAngle C (deg3Idx C r) (j₁ - 1) - walkAngle C (deg3Idx C r) j₁ ≤ Real.pi / 3) :
    let tA := qInt (C.poly.v (intVert C r (j₁ - 1))) (C.poly.v (intVert C r j₁)) +
      qInt (C.poly.v (intVert C r j₁)) (C.poly.v (intVert C r (j₁ + 1))) -
      C.poly.v (intVert C r j₁)
    let qB := qInt (C.poly.v (intVert C r j₂)) (C.poly.v (intVert C r (j₂ + 1)))
    1 < dist tA qB ∧ dist tA qB ≠ 1 ∧ tA ≠ qB :=
  monotone_cw_q_tApex_dist_gt_one_left C (deg3Idx C r) h1 h12
    (fun k hk1 hk2 => interval_walkAngle_mono C r hj2 k hk1 (by omega))
    (interval_walkAngle_span C r hT (by omega) hj2).2
    (by linarith [walkAngle_interval_antitone C r (Nat.sub_le j₁ 1) (by omega : j₁ < intLen C r)])
    hg

/-- **`t_{j₁}` vs `t_{j₂}` (`1 ≤ j₁`, `j₁ + 2 ≤ j₂ < intLen C r`, both turns at most `π/3`)**
(interval form of `OuterStripExec.monotone_cw_tApex_dist_gt_one`). -/
theorem interval_tApex_tApex_dist_gt_one {M : MinimalCounterexample19_72}
    (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {j₁ j₂ : ℕ} (h1 : 1 ≤ j₁) (h12 : j₁ + 2 ≤ j₂) (hj2 : j₂ < intLen C r)
    (hgL : walkAngle C (deg3Idx C r) (j₁ - 1) - walkAngle C (deg3Idx C r) j₁ ≤ Real.pi / 3)
    (hgR : walkAngle C (deg3Idx C r) (j₂ - 1) - walkAngle C (deg3Idx C r) j₂ ≤ Real.pi / 3) :
    let tA := qInt (C.poly.v (intVert C r (j₁ - 1))) (C.poly.v (intVert C r j₁)) +
      qInt (C.poly.v (intVert C r j₁)) (C.poly.v (intVert C r (j₁ + 1))) -
      C.poly.v (intVert C r j₁)
    let tB := qInt (C.poly.v (intVert C r (j₂ - 1))) (C.poly.v (intVert C r j₂)) +
      qInt (C.poly.v (intVert C r j₂)) (C.poly.v (intVert C r (j₂ + 1))) -
      C.poly.v (intVert C r j₂)
    1 < dist tA tB ∧ dist tA tB ≠ 1 ∧ tA ≠ tB :=
  monotone_cw_tApex_dist_gt_one C (deg3Idx C r) h1 h12
    (fun k hk1 hk2 => interval_walkAngle_mono C r (by omega) k hk1 (by omega))
    (sub_nonneg.mpr
      (walkAngle_interval_antitone C r (by omega : j₁ ≤ j₂ - 1) (by omega : j₂ - 1 < intLen C r)))
    (interval_walkAngle_span C r hT (by omega) (by omega)).2
    (by linarith [walkAngle_interval_antitone C r (Nat.sub_le j₁ 1) (by omega : j₁ < intLen C r)])
    hgL
    (by linarith [walkAngle_interval_antitone C r (Nat.sub_le j₂ 1) hj2]) hgR

/-- **Upper neighbor `u = q_{j₁} + uVec (θ j₁ + α)` vs `q_{j₂}` (`j₁ + 2 ≤ j₂ < intLen C r`).** -/
theorem interval_upper_q_dist_gt_one_left {M : MinimalCounterexample19_72}
    (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {j₁ j₂ : ℕ} (h12 : j₁ + 2 ≤ j₂) (hj2 : j₂ < intLen C r)
    {α : ℝ} (hα0 : 0 < α) (hαpi : α < Real.pi) :
    let uA := qInt (C.poly.v (intVert C r j₁)) (C.poly.v (intVert C r (j₁ + 1))) +
      uVec (walkAngle C (deg3Idx C r) j₁ + α)
    let qB := qInt (C.poly.v (intVert C r j₂)) (C.poly.v (intVert C r (j₂ + 1)))
    1 < dist uA qB ∧ dist uA qB ≠ 1 ∧ uA ≠ qB :=
  monotone_cw_upper_apex_dist_gt_one_left C (deg3Idx C r) h12 hα0 hαpi
    (fun k hk1 hk2 => interval_walkAngle_mono C r hj2 k hk1 (by omega))
    (by linarith [walkAngle_interval_antitone C r (by omega : j₁ ≤ j₂) hj2])
    (interval_walkAngle_span C r hT (by omega) hj2).2

/-- **`q_{j₁}` vs upper neighbor `u = q_{j₂} + uVec (θ j₂ + β)` (`j₁ + 2 ≤ j₂ < intLen C r`).** -/
theorem interval_upper_q_dist_gt_one_right {M : MinimalCounterexample19_72}
    (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {j₁ j₂ : ℕ} (h12 : j₁ + 2 ≤ j₂) (hj2 : j₂ < intLen C r)
    {β : ℝ} (hβ0 : 0 < β) (hβpi : β < Real.pi) :
    let qA := qInt (C.poly.v (intVert C r j₁)) (C.poly.v (intVert C r (j₁ + 1)))
    let uB := qInt (C.poly.v (intVert C r j₂)) (C.poly.v (intVert C r (j₂ + 1))) +
      uVec (walkAngle C (deg3Idx C r) j₂ + β)
    1 < dist qA uB ∧ dist qA uB ≠ 1 ∧ qA ≠ uB :=
  monotone_cw_upper_apex_dist_gt_one_right C (deg3Idx C r) h12 hβ0 hβpi
    (fun k hk1 hk2 => interval_walkAngle_mono C r hj2 k hk1 (by omega))
    (by linarith [walkAngle_interval_antitone C r (by omega : j₁ ≤ j₂) hj2])
    (interval_walkAngle_span C r hT (by omega) hj2).2

/-- **Upper neighbor `u = q_{j₁} + uVec (θ j₁ + α)` vs `p_{j₂}`
(`j₁ + 2 ≤ j₂ ≤ intLen C r`, `α ∈ (0, π]`).** -/
theorem interval_upper_p_dist_gt_one_left {M : MinimalCounterexample19_72}
    (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {j₁ j₂ : ℕ} (h12 : j₁ + 2 ≤ j₂) (hj2 : j₂ ≤ intLen C r)
    {α : ℝ} (hα0 : 0 < α) (hαpi : α ≤ Real.pi) :
    let uA := qInt (C.poly.v (intVert C r j₁)) (C.poly.v (intVert C r (j₁ + 1))) +
      uVec (walkAngle C (deg3Idx C r) j₁ + α)
    let pB := C.poly.v (intVert C r j₂)
    1 < dist uA pB ∧ dist uA pB ≠ 1 ∧ uA ≠ pB :=
  monotone_cw_upper_p_dist_gt_one_left C (deg3Idx C r) h12 hα0 hαpi
    (fun k hk1 hk2 => interval_walkAngle_mono C r (by omega) k hk1 (by omega))
    (interval_walkAngle_span C r hT (by omega) (by omega)).2

/-- **`p_{j₁}` vs upper neighbor `u = q_{j₂} + uVec (θ j₂ + β)`
(`j₁ + 1 ≤ j₂ < intLen C r`, `β ∈ [0, π)`).** -/
theorem interval_upper_p_dist_gt_one_right {M : MinimalCounterexample19_72}
    (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {j₁ j₂ : ℕ} (h12 : j₁ + 1 ≤ j₂) (hj2 : j₂ < intLen C r)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβpi : β < Real.pi) :
    let pA := C.poly.v (intVert C r j₁)
    let uB := qInt (C.poly.v (intVert C r j₂)) (C.poly.v (intVert C r (j₂ + 1))) +
      uVec (walkAngle C (deg3Idx C r) j₂ + β)
    1 < dist pA uB ∧ dist pA uB ≠ 1 ∧ pA ≠ uB :=
  monotone_cw_upper_p_dist_gt_one_right C (deg3Idx C r) h12 hβ0 hβpi
    (fun k hk1 hk2 => interval_walkAngle_mono C r hj2 k hk1 (by omega))
    (interval_walkAngle_span C r hT (by omega) hj2).2

/-! ## Section 2: Clean-Run Column Upper-Neighbor Angle Bounds & Flank Separation

Throughout, the apex is `q = qInt pL pR` above edge `m + 1` (`pL = p_{m+1}`, `pR = p_{m+2}`),
with `pLL = p_m`, `pRR = p_{m+3}`, `qL = qInt pLL pL`, `qR = qInt pR pRR`,
`θ = walkAngle C i₀ (m + 1)`, and both `pL`, `pR` degree-4 tri-tri vertices. -/

/-- `cos t < 1` on `(0, 2π)`. -/
private lemma cos_lt_one_of_Ioo {t : ℝ} (h0 : 0 < t) (h2 : t < 2 * Real.pi) : Real.cos t < 1 := by
  by_cases hle : t ≤ Real.pi
  · rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_refl _, Real.pi_pos.le⟩ ⟨h0.le, hle⟩ h0
  · push Not at hle
    have hlt : Real.cos (2 * Real.pi - t) < Real.cos 0 :=
      Real.strictAntiOn_cos ⟨le_refl _, Real.pi_pos.le⟩ ⟨by linarith, by linarith⟩ (by linarith)
    simpa [Real.cos_two_pi_sub, Real.cos_zero] using hlt

/-- Distinct angles (gap in `(0, 2π)`) give distinct points of the unit circle around `q`. -/
private lemma add_uVec_ne (q : Plane) {x y : ℝ} (h0 : 0 < y - x) (h2 : y - x < 2 * Real.pi) :
    q + uVec x ≠ q + uVec y := by
  intro h
  have hsq := dist_add_uVec_sq q x y
  rw [h, dist_self] at hsq
  linarith [cos_lt_one_of_Ioo h0 h2]

/-- The two base vertices of an equilateral apex in the local frame of the apex:
`p₀ = q + uVec (θ + 4π/3)` and `p₁ = q + uVec (θ - π/3)`. -/
lemma base_eq_apex_add_uVec {p₀ p₁ : Plane} {θ : ℝ} (h : p₁ - p₀ = uVec θ) :
    p₀ = qInt p₀ p₁ + uVec (θ + 4 * Real.pi / 3) ∧ p₁ = qInt p₀ p₁ + uVec (θ - Real.pi / 3) := by
  have hqL := qInt_eq_add_uVec_left h
  have hqR := qInt_eq_add_uVec_right h
  constructor
  · rw [show θ + 4 * Real.pi / 3 = (θ + Real.pi / 3) + Real.pi by ring, uVec_add_pi]
    rw [hqL]; abel
  · have h' := uVec_add_pi (θ - Real.pi / 3)
    rw [show θ - Real.pi / 3 + Real.pi = θ + 2 * Real.pi / 3 by ring] at h'
    rw [hqR, h']; abel

/-- Sort three labelled points by their (pairwise distinct) angles. -/
private lemma sort_three {P : Plane → ℝ → Prop} {x y z : Plane} {a b c : ℝ}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hx : P x a) (hy : P y b) (hz : P z c) :
    ∃ (r m s : Plane) (αr αm αs : ℝ), ({x, y, z} : Finset Plane) = {r, m, s} ∧
      (r ≠ m ∧ m ≠ s ∧ r ≠ s) ∧ αs < αm ∧ αm < αr ∧ P r αr ∧ P m αm ∧ P s αs := by
  classical
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hac with h2 | h2 <;>
    rcases lt_or_gt_of_ne hbc with h3 | h3
  · exact ⟨z, y, x, c, b, a, by ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto,
      ⟨hyz.symm, hxy.symm, hxz.symm⟩, h1, h3, hz, hy, hx⟩
  · exact ⟨y, z, x, b, c, a, by ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto,
      ⟨hyz, hxz.symm, hxy.symm⟩, h2, h3, hy, hz, hx⟩
  · exact absurd (lt_trans (lt_trans h1 h3) h2) (lt_irrefl _)
  · exact ⟨y, x, z, b, a, c, by ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto,
      ⟨hxy.symm, hxz, hyz⟩, h2, h1, hy, hx, hz⟩
  · exact ⟨z, x, y, c, a, b, by ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto,
      ⟨hxz.symm, hxy, hyz.symm⟩, h1, h2, hz, hx, hy⟩
  · exact absurd (lt_trans (lt_trans h2 h3) h1) (lt_irrefl _)
  · exact ⟨x, z, y, a, c, b, by ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto,
      ⟨hxz, hyz.symm, hxy⟩, h3, h2, hx, hz, hy⟩
  · exact ⟨x, y, z, a, b, c, rfl, ⟨hxy, hyz, hxz⟩, h3, h1, hx, hy, hz⟩

/-- **Clean-Apex Frame (`clean_apex_frame`):** all local facts around a clean-run apex `q` above
edge `m + 1` whose two base vertices `pL`, `pR` are degree-4 tri-tri vertices:
turn bounds `0 ≤ τ_L, τ_R ≤ 2π/3`, exact neighbor sets of `pL` and `pR`, membership, the local
frame coordinates of `pL`, `pR` around `q`, strict separation of `q` from `pLL`, `pRR`, and all
distinctness facts. -/
theorem clean_apex_frame {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (i₀ : Fin C.poly.verts.length) (m : ℕ)
    (hdegL : (unitNbs M.X (C.poly.v (shiftVert C i₀ (m + 1)))).card = 4)
    (hdegR : (unitNbs M.X (C.poly.v (shiftVert C i₀ (m + 2)))).card = 4)
    (htriL : isTriEdge M.X C (shiftVert C i₀ m))
    (htriM : isTriEdge M.X C (shiftVert C i₀ (m + 1)))
    (htriR : isTriEdge M.X C (shiftVert C i₀ (m + 2))) :
    let pLL := C.poly.v (shiftVert C i₀ m)
    let pL := C.poly.v (shiftVert C i₀ (m + 1))
    let pR := C.poly.v (shiftVert C i₀ (m + 2))
    let pRR := C.poly.v (shiftVert C i₀ (m + 3))
    let qL := qInt pLL pL
    let q := qInt pL pR
    let qR := qInt pR pRR
    let θ := walkAngle C i₀ (m + 1)
    (0 ≤ walkAngle C i₀ m - θ ∧ walkAngle C i₀ m - θ ≤ 2 * Real.pi / 3) ∧
    (0 ≤ θ - walkAngle C i₀ (m + 2) ∧ θ - walkAngle C i₀ (m + 2) ≤ 2 * Real.pi / 3) ∧
    unitNbs M.X pL = {pLL, pR, qL, q} ∧
    unitNbs M.X pR = {pL, pRR, q, qR} ∧
    (q ∈ M.X ∧ qL ∈ M.X ∧ qR ∈ M.X) ∧
    (pL ∈ unitNbs M.X q ∧ pR ∈ unitNbs M.X q) ∧
    (pL = q + uVec (θ + 4 * Real.pi / 3) ∧ pR = q + uVec (θ - Real.pi / 3)) ∧
    (1 < dist q pLL ∧ 1 < dist q pRR) ∧
    (pL ≠ pR ∧ qL ≠ pL ∧ qL ≠ pR ∧ qR ≠ pL ∧ qR ≠ pR ∧ qL ≠ qR ∧ qL ≠ q ∧ qR ≠ q) := by
  classical
  intro pLL pL pR pRR qL q qR θ
  have hpi := Real.pi_pos
  have hprevL : C.poly.prev (shiftVert C i₀ (m + 1)) = shiftVert C i₀ m :=
    shiftVert_prev_succ C i₀ m
  have hnextL : C.poly.next (shiftVert C i₀ (m + 1)) = shiftVert C i₀ (m + 2) :=
    shiftVert_next C i₀ (m + 1)
  have hprevR : C.poly.prev (shiftVert C i₀ (m + 2)) = shiftVert C i₀ (m + 1) :=
    shiftVert_prev_succ C i₀ (m + 1)
  have hnextR : C.poly.next (shiftVert C i₀ (m + 2)) = shiftVert C i₀ (m + 3) :=
    shiftVert_next C i₀ (m + 2)
  have hnextLL : C.poly.next (shiftVert C i₀ m) = shiftVert C i₀ (m + 1) :=
    shiftVert_next C i₀ m
  -- Degree-4 neighbor exhaustion at `pL` and `pR`.
  have hd4L := deg4_tri_tri_unitNbs C (shiftVert C i₀ (m + 1)) hdegL
    (by rw [hprevL]; exact htriL) htriM
  simp only [hprevL, hnextL] at hd4L
  obtain ⟨hL1, hL2, hL3, hL4, hL5, hL6, hL7, hnbL⟩ := hd4L
  have hd4R := deg4_tri_tri_unitNbs C (shiftVert C i₀ (m + 2)) hdegR
    (by rw [hprevR]; exact htriM) htriR
  simp only [hprevR, hnextR] at hd4R
  obtain ⟨hR1, hR2, hR3, hR4, hR5, hR6, hR7, hnbR⟩ := hd4R
  -- Turn bounds.
  have hangL : Real.pi ≤ C.poly.polyAngle (shiftVert C i₀ (m + 1)) := by
    have h := outer_vertex_angle_ge_deg M.hX C (shiftVert C i₀ (m + 1))
    rw [hdegL] at h; norm_num at h; linarith
  have hangR : Real.pi ≤ C.poly.polyAngle (shiftVert C i₀ (m + 2)) := by
    have h := outer_vertex_angle_ge_deg M.hX C (shiftVert C i₀ (m + 2))
    rw [hdegR] at h; norm_num at h; linarith
  have hsuccL := walkAngle_succ C i₀ m
  have hsuccR := walkAngle_succ C i₀ (m + 1)
  have hleL := polyAngle_le_five_pi_div_three C (shiftVert C i₀ (m + 1))
  have hleR := polyAngle_le_five_pi_div_three C (shiftVert C i₀ (m + 2))
  have hτL : 0 ≤ walkAngle C i₀ m - θ ∧ walkAngle C i₀ m - θ ≤ 2 * Real.pi / 3 := by
    dsimp only [θ]; constructor <;> linarith
  have hτR : 0 ≤ θ - walkAngle C i₀ (m + 2) ∧ θ - walkAngle C i₀ (m + 2) ≤ 2 * Real.pi / 3 := by
    dsimp only [θ]
    have h2 : walkAngle C i₀ (m + 2) = walkAngle C i₀ (m + 1) +
        (Real.pi - C.poly.polyAngle (shiftVert C i₀ (m + 2))) := hsuccR
    constructor <;> linarith
  -- Membership.
  have hqX : q ∈ M.X := by
    have h := htriM; unfold isTriEdge at h; rwa [hnextL] at h
  have hqLX : qL ∈ M.X := by
    have h := htriL; unfold isTriEdge at h; rwa [hnextLL] at h
  have hqRX : qR ∈ M.X := by
    have h := htriR; unfold isTriEdge at h; rwa [hnextR] at h
  have hdM : dist pL pR = 1 := by
    have h := C.edge_dist_one (shiftVert C i₀ (m + 1)); rwa [hnextL] at h
  have hdLL : dist pLL pL = 1 := by
    have h := C.edge_dist_one (shiftVert C i₀ m); rwa [hnextLL] at h
  have hqd := qInt_dists hdM
  have hqLd := qInt_dists hdLL
  have hpLq : pL ∈ unitNbs M.X q :=
    Finset.mem_filter.mpr ⟨C.mem_X _, by rw [dist_comm]; exact hqd.1⟩
  have hpRq : pR ∈ unitNbs M.X q :=
    Finset.mem_filter.mpr ⟨C.mem_X _, by rw [dist_comm]; exact hqd.2⟩
  -- Local frame coordinates.
  have hrep := base_eq_apex_add_uVec (edge_uVec_eq C i₀ (m + 1))
  -- Strict separation of `q` from `pLL` and `pRR`, and of `pL` from `qR`.
  have hq_pLL : 1 < dist q pLL := by
    have h := (monotone_cw_p_q_dist_gt_one_right C i₀ (a := m) (b := m + 1) (by omega)
      (fun k hk1 hk2 => by
        have hk : k = m := by omega
        subst hk; exact ⟨by linarith [hτL.1], le_rfl⟩)
      (by linarith [hτL.2])).1
    rw [dist_comm]; exact h
  have hq_pRR : 1 < dist q pRR :=
    (monotone_cw_p_q_dist_gt_one_left C i₀ (a := m + 1) (b := m + 3) (by omega)
      (fun k hk1 hk2 => by
        rw [show m + 3 - 1 = m + 2 by omega]
        rcases (by omega : k = m + 1 ∨ k = m + 2) with rfl | rfl
        · exact ⟨by linarith [hτR.1], le_rfl⟩
        · exact ⟨le_rfl, by linarith [hτR.1]⟩)
      (by rw [show m + 3 - 1 = m + 2 by omega]; linarith [hτR.2])).1
  have hpL_qR : 1 < dist pL qR :=
    (monotone_cw_p_q_dist_gt_one_right C i₀ (a := m + 1) (b := m + 2) (by omega)
      (fun k hk1 hk2 => by
        have hk : k = m + 1 := by omega
        subst hk; exact ⟨by linarith [hτR.1], le_rfl⟩)
      (by linarith [hτR.2])).1
  have hpLR : pL ≠ pR := fun h => by rw [h, dist_self] at hdM; norm_num at hdM
  have hqLR : qL ≠ qR := fun h => by rw [← h, hqLd.2] at hpL_qR; exact lt_irrefl _ hpL_qR
  exact ⟨hτL, hτR, hnbL, hnbR, ⟨hqX, hqLX, hqRX⟩, ⟨hpLq, hpRq⟩, hrep, ⟨hq_pLL, hq_pRR⟩,
    hpLR, hL3, hL4, hR5, hR6, hqLR, hL1, hR1.symm⟩

/-- **Clean-Apex Upper Classification on the Outer Boundary (`clean_apex_upper_classify`):**
`classify_clean_apex_upper` with ALL its hypotheses discharged from the degree-4 tri-tri data:
`upper.card ≤ 3`, column `"0"` forces an adjacent flanking apex, column `"3"` forbids both. -/
theorem clean_apex_upper_classify {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (i₀ : Fin C.poly.verts.length) (m : ℕ)
    (hdegL : (unitNbs M.X (C.poly.v (shiftVert C i₀ (m + 1)))).card = 4)
    (hdegR : (unitNbs M.X (C.poly.v (shiftVert C i₀ (m + 2)))).card = 4)
    (htriL : isTriEdge M.X C (shiftVert C i₀ m))
    (htriM : isTriEdge M.X C (shiftVert C i₀ (m + 1)))
    (htriR : isTriEdge M.X C (shiftVert C i₀ (m + 2))) :
    let pLL := C.poly.v (shiftVert C i₀ m)
    let pL := C.poly.v (shiftVert C i₀ (m + 1))
    let pR := C.poly.v (shiftVert C i₀ (m + 2))
    let pRR := C.poly.v (shiftVert C i₀ (m + 3))
    let qL := qInt pLL pL
    let q := qInt pL pR
    let qR := qInt pR pRR
    let upper := unitNbs M.X q \ ({pL, pR, qL, qR} : Finset Plane)
    upper.card ≤ 3 ∧
    (upper.card = 0 → dist q qL = 1 ∨ dist q qR = 1) ∧
    (upper.card = 3 → dist q qL ≠ 1 ∧ dist q qR ≠ 1) := by
  classical
  intro pLL pL pR pRR qL q qR upper
  obtain ⟨-, -, hnbL, hnbR, ⟨hqX, hqLX, hqRX⟩, ⟨hpLq, hpRq⟩, -, ⟨hq_pLL, hq_pRR⟩,
    hpLR, hqL_pL, hqL_pR, hqR_pL, hqR_pR, hqLR, -, -⟩ :=
    clean_apex_frame C i₀ m hdegL hdegR htriL htriM htriR
  have hsubL : unitNbs M.X pL ⊆ ({q, pLL, qL, pR} : Finset Plane) := by
    rw [hnbL]; intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto
  have hsubR : unitNbs M.X pR ⊆ ({q, pRR, qR, pL} : Finset Plane) := by
    rw [hnbR]; intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto
  exact classify_clean_apex_upper hqX hpLq hpRq hpLR hqLX hqRX ⟨hqL_pL, hqL_pR⟩
    ⟨hqR_pL, hqR_pR⟩ hqLR hsubL hsubR (ne_of_gt hq_pLL) (ne_of_gt hq_pRR)

/-- **Strict Upper Half-Plane Sector (`clean_apex_upper_angle_mem_Ioo`):**
EVERY upper unit neighbor `u ∈ unitNbs M.X q \ {pL, pR, qL, qR}` of a clean-run apex `q` is
`u = q + uVec (θ + α)` with **`0 < α < π`** STRICTLY (`α = 0` would make `u` a fifth neighbor of
`pR`, `α = π` a fifth neighbor of `pL`). -/
theorem clean_apex_upper_angle_mem_Ioo {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (i₀ : Fin C.poly.verts.length) (m : ℕ)
    (hdegL : (unitNbs M.X (C.poly.v (shiftVert C i₀ (m + 1)))).card = 4)
    (hdegR : (unitNbs M.X (C.poly.v (shiftVert C i₀ (m + 2)))).card = 4)
    (htriL : isTriEdge M.X C (shiftVert C i₀ m))
    (htriM : isTriEdge M.X C (shiftVert C i₀ (m + 1)))
    (htriR : isTriEdge M.X C (shiftVert C i₀ (m + 2))) :
    let pLL := C.poly.v (shiftVert C i₀ m)
    let pL := C.poly.v (shiftVert C i₀ (m + 1))
    let pR := C.poly.v (shiftVert C i₀ (m + 2))
    let pRR := C.poly.v (shiftVert C i₀ (m + 3))
    let qL := qInt pLL pL
    let q := qInt pL pR
    let qR := qInt pR pRR
    let upper := unitNbs M.X q \ ({pL, pR, qL, qR} : Finset Plane)
    ∀ u ∈ upper, ∃ α : ℝ, 0 < α ∧ α < Real.pi ∧ u = q + uVec (walkAngle C i₀ (m + 1) + α) := by
  classical
  intro pLL pL pR pRR qL q qR upper u hu
  obtain ⟨-, -, hnbL, hnbR, -, -, ⟨hpLrep, hpRrep⟩, ⟨hq_pLL, hq_pRR⟩, -⟩ :=
    clean_apex_frame C i₀ m hdegL hdegR htriL htriM htriR
  have hpi := Real.pi_pos
  set θ := walkAngle C i₀ (m + 1)
  obtain ⟨hunb, hunot⟩ := Finset.mem_sdiff.mp hu
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hunot
  obtain ⟨hu_pL, hu_pR, hu_qL, hu_qR⟩ := hunot
  obtain ⟨huX, hdu⟩ := Finset.mem_filter.mp hunb
  have hu_q : u ≠ q := fun h => by rw [h, dist_self] at hdu; norm_num at hdu
  obtain ⟨a, ha_lo, ha_hi, hrep⟩ := exists_local_uVec_angle θ hdu
  have hpR' : pR = q + uVec (θ + -(Real.pi / 3)) := by rw [← sub_eq_add_neg]; exact hpRrep
  have hpL' : pL = q + uVec (θ + 4 * Real.pi / 3) := hpLrep
  have hsepR : 1 ≤ dist (q + uVec (θ + a)) (q + uVec (θ + -(Real.pi / 3))) := by
    rw [← hrep, ← hpR']; exact M.hX huX (C.mem_X _) hu_pR
  have hsepL : 1 ≤ dist (q + uVec (θ + a)) (q + uVec (θ + 4 * Real.pi / 3)) := by
    rw [← hrep, ← hpL']; exact M.hX huX (C.mem_X _) hu_pL
  -- `0 ≤ a`.
  have ha0 : 0 ≤ a := by
    rcases lt_trichotomy a (-(Real.pi / 3)) with hlt | heq | hgt
    · have hsep := upper_angle_sep_pi_div_three (q := q) (θ := θ) hlt (by linarith) hsepR
      linarith
    · exact absurd (by rw [hrep, hpR', heq]) hu_pR
    · have hsep := upper_angle_sep_pi_div_three (q := q) (θ := θ) hgt (by linarith)
        (by rw [dist_comm]; exact hsepR)
      linarith
  -- `a ≤ π`.
  have hapi : a ≤ Real.pi := by
    rcases lt_trichotomy a (4 * Real.pi / 3) with hlt | heq | hgt
    · have hsep := upper_angle_sep_pi_div_three (q := q) (θ := θ) hlt (by linarith) hsepL
      linarith
    · exact absurd (by rw [hrep, hpL', heq]) hu_pL
    · have hsep := upper_angle_sep_pi_div_three (q := q) (θ := θ) hgt (by linarith)
        (by rw [dist_comm]; exact hsepL)
      linarith
  -- `a ≠ 0`: otherwise `u` is a unit neighbor of `pR`.
  have ha_ne0 : a ≠ 0 := by
    intro h0
    have hd1 : dist pR u = 1 := by
      rw [hrep, hpR', h0]
      exact dist_add_uVec_eq_one q (by ring)
    have hmem : u ∈ unitNbs M.X pR := Finset.mem_filter.mpr ⟨huX, hd1⟩
    rw [hnbR] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h
    · exact hu_pL h
    · rw [h] at hdu; linarith
    · exact hu_q h
    · exact hu_qR h
  -- `a ≠ π`: otherwise `u` is a unit neighbor of `pL`.
  have ha_nepi : a ≠ Real.pi := by
    intro hπ
    have hd1 : dist u pL = 1 := by
      rw [hrep, hpL', hπ]
      exact dist_add_uVec_eq_one q (by ring)
    have hmem : u ∈ unitNbs M.X pL :=
      Finset.mem_filter.mpr ⟨huX, by rw [dist_comm]; exact hd1⟩
    rw [hnbL] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h
    · rw [h] at hdu; linarith
    · exact hu_pR h
    · exact hu_qL h
    · exact hu_q h
  exact ⟨a, lt_of_le_of_ne ha0 (Ne.symm ha_ne0), lt_of_le_of_ne hapi ha_nepi, hrep⟩

/-- **Column-`"3"` Flank Geometry (`clean_apex_upper_card3_flanks`):**
When `upper.card = 3`, `upper = {r, mid, s}` listed from LEFT (`r`, largest angle, near `qL`) to
RIGHT (`s`, smallest angle, near `qR`), with local angles `0 < αs`, `αs + π/3 ≤ αm`,
`αm + π/3 ≤ αr`, `αr < π`. Consequently:
- `r, mid, s` are pairwise distinct and `1 < dist r s`;
- the left flank `r` is at distance `> 1` from the RIGHT merged apex `tR = q + qR - pR`
  (exactly `hrCur_not_pKqK : st_km1_is3 = true → dist t u ≠ 1` of `outer_stepRunCol_deg4_cov`);
- the right flank `s` is at distance `> 1` from the LEFT merged apex `tL = qL + q - pL`;
- if `tR ∈ upper` then `tR = s` (rightmost), and if `tL ∈ upper` then `tL = r` (leftmost);
- neither flanking apex is adjacent to `q`. -/
theorem clean_apex_upper_card3_flanks {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (i₀ : Fin C.poly.verts.length) (m : ℕ)
    (hdegL : (unitNbs M.X (C.poly.v (shiftVert C i₀ (m + 1)))).card = 4)
    (hdegR : (unitNbs M.X (C.poly.v (shiftVert C i₀ (m + 2)))).card = 4)
    (htriL : isTriEdge M.X C (shiftVert C i₀ m))
    (htriM : isTriEdge M.X C (shiftVert C i₀ (m + 1)))
    (htriR : isTriEdge M.X C (shiftVert C i₀ (m + 2))) :
    let pLL := C.poly.v (shiftVert C i₀ m)
    let pL := C.poly.v (shiftVert C i₀ (m + 1))
    let pR := C.poly.v (shiftVert C i₀ (m + 2))
    let pRR := C.poly.v (shiftVert C i₀ (m + 3))
    let qL := qInt pLL pL
    let q := qInt pL pR
    let qR := qInt pR pRR
    let θ := walkAngle C i₀ (m + 1)
    let tL := qL + q - pL
    let tR := q + qR - pR
    let upper := unitNbs M.X q \ ({pL, pR, qL, qR} : Finset Plane)
    upper.card = 3 →
    ∃ (r mid s : Plane) (αr αm αs : ℝ),
      upper = {r, mid, s} ∧
      (r ≠ mid ∧ mid ≠ s ∧ r ≠ s) ∧
      (r = q + uVec (θ + αr) ∧ mid = q + uVec (θ + αm) ∧ s = q + uVec (θ + αs)) ∧
      (0 < αs ∧ αs + Real.pi / 3 ≤ αm ∧ αm + Real.pi / 3 ≤ αr ∧ αr < Real.pi) ∧
      (1 < dist r s ∧ dist r s ≠ 1) ∧
      (1 < dist r tR ∧ dist r tR ≠ 1 ∧ r ≠ tR) ∧
      (1 < dist s tL ∧ dist s tL ≠ 1 ∧ s ≠ tL) ∧
      (tR ∈ upper → tR = s) ∧ (tL ∈ upper → tL = r) ∧
      (dist q qL ≠ 1 ∧ dist q qR ≠ 1) := by
  classical
  intro pLL pL pR pRR qL q qR θ tL tR upper hcard
  have hpi := Real.pi_pos
  obtain ⟨hτL, hτR, -⟩ := clean_apex_frame C i₀ m hdegL hdegR htriL htriM htriR
  have hang := clean_apex_upper_angle_mem_Ioo C i₀ m hdegL hdegR htriL htriM htriR
  have hcls := (clean_apex_upper_classify C i₀ m hdegL hdegR htriL htriM htriR).2.2 hcard
  obtain ⟨x, y, z, hxy, hxz, hyz, hupper⟩ := Finset.card_eq_three.mp hcard
  have hmemX : ∀ w ∈ upper, w ∈ M.X := fun w hw =>
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).1
  have hx_up : x ∈ upper := by rw [hupper]; simp
  have hy_up : y ∈ upper := by rw [hupper]; simp
  have hz_up : z ∈ upper := by rw [hupper]; simp
  obtain ⟨a, ha0, haπ, hxrep⟩ := hang x hx_up
  obtain ⟨b, hb0, hbπ, hyrep⟩ := hang y hy_up
  obtain ⟨c, hc0, hcπ, hzrep⟩ := hang z hz_up
  have hab : a ≠ b := fun h => hxy (by rw [hxrep, hyrep, h])
  have hac : a ≠ c := fun h => hxz (by rw [hxrep, hzrep, h])
  have hbc : b ≠ c := fun h => hyz (by rw [hyrep, hzrep, h])
  obtain ⟨r, mid, s, αr, αm, αs, hperm, hdist, hsm, hmr, hPr, hPm, hPs⟩ :=
    sort_three (P := fun w α => w = q + uVec (θ + α) ∧ 0 < α ∧ α < Real.pi ∧ w ∈ M.X)
      hxy hxz hyz hab hac hbc
      ⟨hxrep, ha0, haπ, hmemX x hx_up⟩ ⟨hyrep, hb0, hbπ, hmemX y hy_up⟩
      ⟨hzrep, hc0, hcπ, hmemX z hz_up⟩
  obtain ⟨hrrep, hr0, hrπ, hrX⟩ := hPr
  obtain ⟨hmrep, hm0, hmπ, hmX⟩ := hPm
  obtain ⟨hsrep, hs0, hsπ, hsX⟩ := hPs
  -- `π/3` gaps from penny separation.
  have hgap1 : αs + Real.pi / 3 ≤ αm := by
    have hsep := upper_angle_sep_pi_div_three (q := q) (θ := θ) hsm (by linarith)
      (by rw [← hsrep, ← hmrep]; exact M.hX hsX hmX hdist.2.1.symm)
    linarith
  have hgap2 : αm + Real.pi / 3 ≤ αr := by
    have hsep := upper_angle_sep_pi_div_three (q := q) (θ := θ) hmr (by linarith)
      (by rw [← hmrep, ← hrrep]; exact M.hX hmX hrX hdist.1.symm)
    linarith
  -- Merged rhombus apices in the local frame of `q`.
  have hqR' : q = pR + uVec (θ + 2 * Real.pi / 3) :=
    qInt_eq_add_uVec_right (edge_uVec_eq C i₀ (m + 1))
  have hqL' : q = pL + uVec (θ + Real.pi / 3) :=
    qInt_eq_add_uVec_left (edge_uVec_eq C i₀ (m + 1))
  have htR : tR = q + uVec (θ + (walkAngle C i₀ (m + 2) + Real.pi / 3 - θ)) := by
    have h : tR = pR + uVec (θ + 2 * Real.pi / 3) + uVec (walkAngle C i₀ (m + 2) + Real.pi / 3) :=
      rhombus_apex_eq_add_uVec (edge_uVec_eq C i₀ (m + 1)) (edge_uVec_eq C i₀ (m + 2))
    rw [h, ← hqR']; congr 2; ring
  have htL : tL = q + uVec (θ + (walkAngle C i₀ m + 2 * Real.pi / 3 - θ)) := by
    have h : tL = pL + uVec (walkAngle C i₀ m + 2 * Real.pi / 3) + uVec (θ + Real.pi / 3) :=
      rhombus_apex_eq_add_uVec (edge_uVec_eq C i₀ m) (edge_uVec_eq C i₀ (m + 1))
    rw [h, hqL']; rw [show θ + (walkAngle C i₀ m + 2 * Real.pi / 3 - θ) =
      walkAngle C i₀ m + 2 * Real.pi / 3 by ring]; abel
  set βR := walkAngle C i₀ (m + 2) + Real.pi / 3 - θ
  set βL := walkAngle C i₀ m + 2 * Real.pi / 3 - θ
  have hβR_lo : -(Real.pi / 3) ≤ βR := by dsimp only [βR]; linarith [hτR.2]
  have hβR_hi : βR ≤ Real.pi / 3 := by dsimp only [βR]; linarith [hτR.1]
  have hβL_lo : 2 * Real.pi / 3 ≤ βL := by dsimp only [βL]; linarith [hτL.1]
  have hβL_hi : βL ≤ 4 * Real.pi / 3 := by dsimp only [βL]; linarith [hτL.2]
  -- Separations.
  have hrs : 1 < dist r s := by
    rw [hrrep, hsrep, dist_comm]
    exact (one_lt_dist_add_uVec q (by linarith) (by linarith)).1
  have hrtR : 1 < dist r tR := by
    rw [hrrep, htR, dist_comm]
    exact (one_lt_dist_add_uVec q (by linarith) (by linarith)).1
  have hstL : 1 < dist s tL := by
    rw [hsrep, htL]
    exact (one_lt_dist_add_uVec q (by linarith) (by linarith)).1
  have hupper' : upper = {r, mid, s} := by rw [hupper, hperm]
  refine ⟨r, mid, s, αr, αm, αs, hupper', hdist, ⟨hrrep, hmrep, hsrep⟩,
    ⟨hs0, hgap1, hgap2, hrπ⟩, ⟨hrs, ne_of_gt hrs⟩, gt_one_triple hrtR, gt_one_triple hstL,
    ?_, ?_, hcls⟩
  · intro htR_up
    rw [hupper'] at htR_up
    simp only [Finset.mem_insert, Finset.mem_singleton] at htR_up
    rcases htR_up with h | h | h
    · exact absurd h.symm (gt_one_triple hrtR).2.2
    · have h' : q + uVec (θ + βR) = q + uVec (θ + αm) := by rw [← htR, ← hmrep]; exact h
      exact absurd h' (add_uVec_ne q (by linarith) (by linarith))
    · exact h
  · intro htL_up
    rw [hupper'] at htL_up
    simp only [Finset.mem_insert, Finset.mem_singleton] at htL_up
    rcases htL_up with h | h | h
    · exact h
    · have h' : q + uVec (θ + αm) = q + uVec (θ + βL) := by rw [← htL, ← hmrep]; exact h.symm
      exact absurd h' (add_uVec_ne q (by linarith) (by linarith))
    · exact absurd h.symm (gt_one_triple hstL).2.2

/-- **External-Neighbor Count Against `charged \ flanks` (`clean_apex_upper_card_le3_ext`):**
whenever the four structural neighbors `{pL, pR, qL, qR}` of a clean-run apex `q` are excluded
from `charged \ flanks`, every charged non-flank neighbor of `q` is a non-flank upper neighbor:
`(unitNbs M.X q ∩ (charged \ flanks)).card ≤ (upper \ flanks).card = upper.card - (upper ∩ flanks).card
≤ 3 - (upper ∩ flanks).card` (directly the shape of `hqK_ext` in `outer_stepRunCol_deg4_cov`). -/
theorem clean_apex_upper_card_le3_ext {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (i₀ : Fin C.poly.verts.length) (m : ℕ)
    (hdegL : (unitNbs M.X (C.poly.v (shiftVert C i₀ (m + 1)))).card = 4)
    (hdegR : (unitNbs M.X (C.poly.v (shiftVert C i₀ (m + 2)))).card = 4)
    (htriL : isTriEdge M.X C (shiftVert C i₀ m))
    (htriM : isTriEdge M.X C (shiftVert C i₀ (m + 1)))
    (htriR : isTriEdge M.X C (shiftVert C i₀ (m + 2)))
    {charged flanks : Finset Plane} :
    let pLL := C.poly.v (shiftVert C i₀ m)
    let pL := C.poly.v (shiftVert C i₀ (m + 1))
    let pR := C.poly.v (shiftVert C i₀ (m + 2))
    let pRR := C.poly.v (shiftVert C i₀ (m + 3))
    let qL := qInt pLL pL
    let q := qInt pL pR
    let qR := qInt pR pRR
    let upper := unitNbs M.X q \ ({pL, pR, qL, qR} : Finset Plane)
    pL ∉ charged \ flanks → pR ∉ charged \ flanks →
    qL ∉ charged \ flanks → qR ∉ charged \ flanks →
    (unitNbs M.X q ∩ (charged \ flanks)).card ≤ (upper \ flanks).card ∧
    (upper \ flanks).card + (upper ∩ flanks).card = upper.card ∧
    upper.card ≤ 3 ∧
    (unitNbs M.X q ∩ (charged \ flanks)).card + (upper ∩ flanks).card ≤ 3 := by
  classical
  intro pLL pL pR pRR qL q qR upper hpL hpR hqL hqR
  have hc3 : upper.card ≤ 3 :=
    (clean_apex_upper_classify C i₀ m hdegL hdegR htriL htriM htriR).1
  have hsub : unitNbs M.X q ∩ (charged \ flanks) ⊆ upper \ flanks := by
    intro v hv
    obtain ⟨hnb, hch⟩ := Finset.mem_inter.mp hv
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hnb, fun hK => ?_⟩,
      (Finset.mem_sdiff.mp hch).2⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hK
    rcases hK with rfl | rfl | rfl | rfl
    · exact hpL hch
    · exact hpR hch
    · exact hqL hch
    · exact hqR hch
  have hle := Finset.card_le_card hsub
  have hsplit := Finset.card_sdiff_add_card_inter upper flanks
  exact ⟨hle, hsplit, hc3, by omega⟩

end Erdos1066.Lower19_72.OuterIntraSep
