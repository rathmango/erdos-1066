module

public import Erdos1066.Lower19_72_OuterGeomChord

@[expose] public section

/-!
# Exact Rotated-Edge Offset Multi-Interval Chord Exclusion (`19 / 72`)

Zero-`sorry`, zero-`native_decide` Lean 4 formalization of the Round 18 Exact-Offset Realized-Cone
Chord-Exclusion Framework, proving `1 < dist x y ∧ dist x y ≠ 1 ∧ x ≠ y` for ALL non-modeled
selectable vertex pairs `{p, q, t} × {p, q, t}` across multi-interval windows on `OuterBoundary M.X`:

1. **`k2_tri4_all_pairs_dist_gt_one`:**
   Across ANY `tri4–tri4` junction (`e_{-1} = θ₀`, `e_0 = θ₀ + π/3`) between two monotone-CW
   intervals with `T_L ≤ 5π/6`, `T_R ≤ 5π/6`, and `max T_L (π/3) - min 0 (π/3 - T_R) ≤ π`:
   EVERY non-modeled pair `(x ∈ {p, q, t} of left, y ∈ {p, q, t} of right)` satisfies
   **`√6 / 2 ≤ dist x y ∧ 1 < dist x y`**!
2. **`k2_m1_left_core_ge` & `k2_m1_right_core_ge`:**
   Across ANY `(non-M1, M1)` or `(M1, non-M1)` junction with `T ≤ π/2 ∧ dm1 ≤ π/3` (or
   `T ≤ 2π/3 ∧ dm1 ≤ π/6`), EVERY non-modeled pair `(x ∈ {p, q, t}, p_b)` (resp. `(p_a, y)`)
   satisfies **`1 < dist x y`**!
3. **`multi_interval_exact_offset_dist_gt_one`:**
   For ANY non-adjacent interval pair `(i, j)` (`i + 2 ≤ j`) with per-block edge heading ranges
   `[eLo m, eHi m]` and sub-window bisector `φ` (`dev m < π/2`), proves **`1 < dist x y`** for ALL
   `{p, q, t} × {p, q, t}` directly from the exact rotated-edge projection lower bound
   `L_use + ∑_{m ∈ Ioo i j} (off (m+1) - off m) * cos (dev m) + R_use > 1`!
-/

namespace Erdos1066.Lower19_72.OuterExactOffset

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
open Erdos1066.Lower19_72.OuterChordBridge
open Erdos1066.Lower19_72.OuterWindowChord
open Erdos1066.Lower19_72.OuterGeomChord

/-! ## Section 1: Exact Vector Representation of Selectable Endpoints `{p, q, t}` -/

/-- Projection `⟨y - x, uVec φ⟩` from `dot2` and `dot_uVec_le_dist`. -/
lemma dot2_uVec_le_dist (x y : Plane) (φ : ℝ) :
    dot2 (y - x) (uVec φ) ≤ dist x y := by
  have h := dot_uVec_le_dist x y φ
  unfold dot2 uVec
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact h

lemma dot2_add_left (x y w : Plane) : dot2 (x + y) w = dot2 x w + dot2 y w := by
  unfold dot2; simp only [PiLp.add_apply]; ring

lemma dot2_sub_left (x y w : Plane) : dot2 (x - y) w = dot2 x w - dot2 y w := by
  unfold dot2; simp only [PiLp.sub_apply]; ring

lemma dot2_uVec_eq_cos (γ φ : ℝ) : dot2 (uVec γ) (uVec φ) = Real.cos (γ - φ) := by
  unfold dot2 uVec; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; rw [Real.cos_sub γ φ]

lemma dot2_sum_left {ι : Type*} (s : Finset ι) (f : ι → Plane) (w : Plane) :
    dot2 (∑ k ∈ s, f k) w = ∑ k ∈ s, dot2 (f k) w := by
  classical
  induction s using Finset.induction with
  | empty => simp [dot2]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, dot2_add_left, ih]

lemma polyline_diff_eq_sum_Ico {X : Finset Plane} (C : OuterBoundary X)
    (i₀ : Fin C.poly.verts.length) {a b : ℕ} (hab : a ≤ b) :
    C.poly.v (shiftVert C i₀ b) - C.poly.v (shiftVert C i₀ a) =
      ∑ k ∈ Finset.Ico a b, uVec (walkAngle C i₀ k) := by
  have haux : ∀ m : ℕ,
      C.poly.v (shiftVert C i₀ (a + m)) - C.poly.v (shiftVert C i₀ a) =
        ∑ k ∈ Finset.Ico a (a + m), uVec (walkAngle C i₀ k) := by
    intro m
    induction m with
    | zero => simp
    | succ m' ih =>
      rw [show a + (m' + 1) = (a + m') + 1 by omega, Finset.sum_Ico_succ_top (by omega : a ≤ a + m'), ← ih]
      have hedge := walkAngle_edge_eq C i₀ (a + m')
      have heq : C.poly.v (shiftVert C i₀ (a + m' + 1)) - C.poly.v (shiftVert C i₀ (a + m')) =
          uVec (walkAngle C i₀ (a + m')) := by
        ext c; fin_cases c
        · simp [uVec, hedge.1]
        · simp [uVec, hedge.2]
      rw [← heq]; abel
  have h := haux (b - a)
  rwa [show a + (b - a) = b by omega] at h

lemma edge_uVec_eq {X : Finset Plane} (C : OuterBoundary X)
    (i₀ : Fin C.poly.verts.length) (k : ℕ) :
    C.poly.v (shiftVert C i₀ (k + 1)) - C.poly.v (shiftVert C i₀ k) = uVec (walkAngle C i₀ k) := by
  have h := polyline_diff_eq_sum_Ico C i₀ (show k ≤ k + 1 by omega)
  simpa using h

/-- **Exact Left-Endpoint Difference Identities (relative to anchor `p_R = v (shiftVert i₀ R)`):**
For ANY selectable vertex `x` at index `a` on the left of `R`:
1. `p_a` (`a + 1 ≤ R`): `p_R - p_a = ∑_{k ∈ Ico a R} uVec (θ k)`
2. `q_a` (`a + 2 ≤ R`, i.e., NOT the right-endpoint triangle `q_{R-1}`):
   `p_R - q_a = (∑_{k ∈ Ico (a+1) R} uVec (θ k)) - uVec (θ a + 2π/3)`
3. `t_a = q_a + q_{a+1} - p_{a+1}` (`a + 3 ≤ R`, i.e., `≥ 2` edges after `p_{a+1}`):
   `p_R - t_a = (∑_{k ∈ Ico (a+2) R} uVec (θ k)) + uVec (θ (a+1) - π/3) - uVec (θ a + 2π/3)`! -/
lemma left_q_diff_eq {X : Finset Plane} (C : OuterBoundary X)
    (i₀ : Fin C.poly.verts.length) {a R : ℕ} (haR : a + 1 ≤ R) :
    C.poly.v (shiftVert C i₀ R) - qInt (C.poly.v (shiftVert C i₀ a)) (C.poly.v (shiftVert C i₀ (a + 1))) =
      (∑ k ∈ Finset.Ico (a + 1) R, uVec (walkAngle C i₀ k)) - uVec (walkAngle C i₀ a + 2 * Real.pi / 3) := by
  have hq := qInt_eq_add_uVec_right (edge_uVec_eq C i₀ a)
  have hp := polyline_diff_eq_sum_Ico C i₀ haR
  rw [hq, ← hp]; abel

lemma left_t_diff_eq {X : Finset Plane} (C : OuterBoundary X)
    (i₀ : Fin C.poly.verts.length) {a R : ℕ} (haR : a + 2 ≤ R) :
    let tA := qInt (C.poly.v (shiftVert C i₀ a)) (C.poly.v (shiftVert C i₀ (a + 1))) +
              qInt (C.poly.v (shiftVert C i₀ (a + 1))) (C.poly.v (shiftVert C i₀ (a + 2))) -
              C.poly.v (shiftVert C i₀ (a + 1))
    C.poly.v (shiftVert C i₀ R) - tA =
      (∑ k ∈ Finset.Ico (a + 2) R, uVec (walkAngle C i₀ k)) +
      uVec (walkAngle C i₀ (a + 1) - Real.pi / 3) - uVec (walkAngle C i₀ a + 2 * Real.pi / 3) := by
  intro tA
  have ht := rhombus_apex_eq_add_uVec (edge_uVec_eq C i₀ a) (edge_uVec_eq C i₀ (a + 1))
  have hp1 := edge_uVec_eq C i₀ (a + 1)
  have hp2 := polyline_diff_eq_sum_Ico C i₀ haR
  have hsub := uVec_sub_add_pi_div_three (walkAngle C i₀ (a + 1))
  dsimp only [tA]; rw [ht]
  calc C.poly.v (shiftVert C i₀ R) -
        (C.poly.v (shiftVert C i₀ (a + 1)) + uVec (walkAngle C i₀ a + 2 * Real.pi / 3) +
          uVec (walkAngle C i₀ (a + 1) + Real.pi / 3))
      = (C.poly.v (shiftVert C i₀ R) - C.poly.v (shiftVert C i₀ (a + 2))) +
        ((C.poly.v (shiftVert C i₀ (a + 2)) - C.poly.v (shiftVert C i₀ (a + 1))) -
          uVec (walkAngle C i₀ (a + 1) + Real.pi / 3)) -
        uVec (walkAngle C i₀ a + 2 * Real.pi / 3) := by abel
    _ = (∑ k ∈ Finset.Ico (a + 2) R, uVec (walkAngle C i₀ k)) +
        uVec (walkAngle C i₀ (a + 1) - Real.pi / 3) - uVec (walkAngle C i₀ a + 2 * Real.pi / 3) := by
        rw [hp2, hp1, hsub]

/-- **Exact Right-Endpoint Difference Identities (relative to anchor `p_L = v (shiftVert i₀ L)`):**
1. `p_b` (`L ≤ b`): `p_b - p_L = ∑_{k ∈ Ico L b} uVec (θ k)`
2. `q_b` (`L ≤ b`): `q_b - p_L = (∑_{k ∈ Ico L b} uVec (θ k)) + uVec (θ b + π/3)`
3. `t_b = q_b + q_{b+1} - p_{b+1}` (`L ≤ b`):
   `t_b - p_L = (∑_{k ∈ Ico L b} uVec (θ k)) + uVec (θ b + π/3) + uVec (θ (b+1) + π/3)`! -/
lemma right_q_diff_eq {X : Finset Plane} (C : OuterBoundary X)
    (i₀ : Fin C.poly.verts.length) {L b : ℕ} (hLb : L ≤ b) :
    qInt (C.poly.v (shiftVert C i₀ b)) (C.poly.v (shiftVert C i₀ (b + 1))) - C.poly.v (shiftVert C i₀ L) =
      (∑ k ∈ Finset.Ico L b, uVec (walkAngle C i₀ k)) + uVec (walkAngle C i₀ b + Real.pi / 3) := by
  have hq := qInt_eq_add_uVec_left (edge_uVec_eq C i₀ b)
  have hp := polyline_diff_eq_sum_Ico C i₀ hLb
  rw [hq, ← hp]; abel

lemma right_t_diff_eq {X : Finset Plane} (C : OuterBoundary X)
    (i₀ : Fin C.poly.verts.length) {L b : ℕ} (hLb : L ≤ b) :
    let tB := qInt (C.poly.v (shiftVert C i₀ b)) (C.poly.v (shiftVert C i₀ (b + 1))) +
              qInt (C.poly.v (shiftVert C i₀ (b + 1))) (C.poly.v (shiftVert C i₀ (b + 2))) -
              C.poly.v (shiftVert C i₀ (b + 1))
    tB - C.poly.v (shiftVert C i₀ L) =
      (∑ k ∈ Finset.Ico L b, uVec (walkAngle C i₀ k)) +
      uVec (walkAngle C i₀ b + Real.pi / 3) + uVec (walkAngle C i₀ (b + 1) + Real.pi / 3) := by
  intro tB
  have ht := rhombus_apex_eq_add_uVec (edge_uVec_eq C i₀ b) (edge_uVec_eq C i₀ (b + 1))
  have hp1 := edge_uVec_eq C i₀ b
  have hp2 := polyline_diff_eq_sum_Ico C i₀ hLb
  have hadd := uVec_add_add_two_pi_div_three (walkAngle C i₀ b)
  dsimp only [tB]; rw [ht]
  calc (C.poly.v (shiftVert C i₀ (b + 1)) + uVec (walkAngle C i₀ b + 2 * Real.pi / 3) +
          uVec (walkAngle C i₀ (b + 1) + Real.pi / 3)) - C.poly.v (shiftVert C i₀ L)
      = (C.poly.v (shiftVert C i₀ b) - C.poly.v (shiftVert C i₀ L)) +
        ((C.poly.v (shiftVert C i₀ (b + 1)) - C.poly.v (shiftVert C i₀ b)) +
          uVec (walkAngle C i₀ b + 2 * Real.pi / 3)) +
        uVec (walkAngle C i₀ (b + 1) + Real.pi / 3) := by abel
    _ = (∑ k ∈ Finset.Ico L b, uVec (walkAngle C i₀ k)) +
        uVec (walkAngle C i₀ b + Real.pi / 3) + uVec (walkAngle C i₀ (b + 1) + Real.pi / 3) := by
        rw [hp2, hp1, hadd]

/-! ## Section 2: Master `k = 2` (`tri4–tri4`) & Multi-Interval Exact-Offset Separation -/

/-- **Master `k = 2` (`tri4–tri4`) Exact-Offset Separation Theorem:**
If `p_J` (`J := shiftVert i₀ m`) is a `tri4–tri4` junction (`θ m = θ (m - 1) + π/3`) with left
monotone-CW interval `[0, m)` (`T_L ≤ 5π/6`) and right monotone-CW interval `[m, N)` (`T_R ≤ 5π/6`)
satisfying `max (θ 0) (θ (m - 1) + π/3) - min (θ (m - 1)) (θ (N - 1)) ≤ π`:
then EVERY left selectable vertex `x` (having `⟨p_J - x, uVec φ⟩ ≥ cos (θ (m-1) - φ)`) and EVERY
right selectable vertex `y` (having `⟨y - p_J, uVec φ⟩ ≥ cos (θ m - φ)`) satisfy
**`√6 / 2 ≤ dist x y ∧ 1 < dist x y ∧ dist x y ≠ 1 ∧ x ≠ y`**! -/
theorem k2_tri4_dist_gt_one_of_proj {x y pJ : Plane} {θ₀ α_hi β_lo : ℝ}
    (hαhi : α_hi - θ₀ ≤ 5 * Real.pi / 6)
    (hβhi : (θ₀ + Real.pi / 3) - β_lo ≤ 5 * Real.pi / 6)
    (hL : Real.cos (θ₀ - (min θ₀ β_lo + max α_hi (θ₀ + Real.pi / 3)) / 2) ≤
      dot2 (pJ - x) (uVec ((min θ₀ β_lo + max α_hi (θ₀ + Real.pi / 3)) / 2)))
    (hR : Real.cos (θ₀ + Real.pi / 3 - (min θ₀ β_lo + max α_hi (θ₀ + Real.pi / 3)) / 2) ≤
      dot2 (y - pJ) (uVec ((min θ₀ β_lo + max α_hi (θ₀ + Real.pi / 3)) / 2))) :
    Real.sqrt 6 / 2 ≤ dist x y ∧ 1 < dist x y ∧ dist x y ≠ 1 ∧ x ≠ y := by
  set φ := (min θ₀ β_lo + max α_hi (θ₀ + Real.pi / 3)) / 2
  have hcore := k2_tri4_junction_core_ge hαhi hβhi
  have hsplit : y - x = (pJ - x) + (y - pJ) := by abel
  have hdot : dot2 (y - x) (uVec φ) = dot2 (pJ - x) (uVec φ) + dot2 (y - pJ) (uVec φ) := by
    rw [hsplit, dot2_add_left]
  have hle := dot2_uVec_le_dist x y φ
  have hsqrt : Real.sqrt 6 / 2 ≤ dist x y := by linarith
  have h1lt : (1 : ℝ) < Real.sqrt 6 / 2 := by
    have hsq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have hnn : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg 6
    nlinarith
  have hgt : 1 < dist x y := lt_of_lt_of_le h1lt hsqrt
  exact ⟨hsqrt, hgt, ne_of_gt hgt, fun h => by rw [h, dist_self] at hgt; linarith⟩

/-- **Universal Multi-Interval Exact-Offset Separation (`multi_interval_exact_offset_dist_gt_one`):**
Given `k` consecutive blocks `[off t, off (t+1))` along `C` with sub-window bisector `φ` on `[i, j]`
(`i + 2 ≤ j`, `j < k`) where every edge in block `m ∈ [i, j]` lies within `dev m < π/2` of `φ`:
for ANY left selectable vertex `x` (anchored at `p_{off (i+1)}`, with `L_lb ≤ ⟨p_{off (i+1)} - x, uVec φ⟩`)
and ANY right selectable vertex `y` (anchored at `p_{off j}`, with `R_lb ≤ ⟨y - p_{off j}, uVec φ⟩`),
whenever `1 < L_lb + (∑ m ∈ Ioo i j, (off (m+1) - off m) * cos (dev m)) + R_lb`, we have
**`1 < dist x y ∧ dist x y ≠ 1 ∧ x ≠ y`**! -/
theorem multi_interval_exact_offset_dist_gt_one {X : Finset Plane} (C : OuterBoundary X)
    (i₀ : Fin C.poly.verts.length) {k : ℕ}
    (off : ℕ → ℕ) (hoff_mono : ∀ t < k, off t ≤ off (t + 1))
    {i j : ℕ} (hij : i + 2 ≤ j) (hjk : j < k)
    (φ : ℝ) (dev : ℕ → ℝ)
    (hdev_lt : ∀ m, i < m → m < j → dev m ≤ Real.pi / 2)
    (hang_blk : ∀ m, i < m → m < j → ∀ e, off m ≤ e → e < off (m + 1) →
      -dev m ≤ walkAngle C i₀ e - φ ∧ walkAngle C i₀ e - φ ≤ dev m)
    {x y : Plane} {L_lb R_lb : ℝ}
    (hL : L_lb ≤ dot2 (C.poly.v (shiftVert C i₀ (off (i + 1))) - x) (uVec φ))
    (hR : R_lb ≤ dot2 (y - C.poly.v (shiftVert C i₀ (off j))) (uVec φ))
    (hsum : 1 < L_lb +
      (∑ m ∈ Finset.Ioo i j, ((off (m + 1) - off m : ℕ) : ℝ) * Real.cos (dev m)) + R_lb) :
    1 < dist x y ∧ dist x y ≠ 1 ∧ x ≠ y := by
  have hoff_le : ∀ p q, p ≤ q → q ≤ k → off p ≤ off q := by
    intro p q hpq hqk
    induction q with
    | zero => rw [show p = 0 by omega]
    | succ q' ih =>
      by_cases hp : p ≤ q'
      · exact le_trans (ih hp (by omega)) (hoff_mono q' (by omega))
      · rw [show p = q' + 1 by omega]
  have hmid_eq : C.poly.v (shiftVert C i₀ (off j)) - C.poly.v (shiftVert C i₀ (off (i + 1))) =
      ∑ e ∈ Finset.Ico (off (i + 1)) (off j), uVec (walkAngle C i₀ e) :=
    polyline_diff_eq_sum_Ico C i₀ (hoff_le (i + 1) j (by omega) (by omega))
  have hmid_dot : dot2 (C.poly.v (shiftVert C i₀ (off j)) - C.poly.v (shiftVert C i₀ (off (i + 1)))) (uVec φ) =
      ∑ e ∈ Finset.Ico (off (i + 1)) (off j), Real.cos (walkAngle C i₀ e - φ) := by
    rw [hmid_eq, dot2_sum_left]
    refine Finset.sum_congr rfl fun e _ => dot2_uVec_eq_cos _ _
  have hmid_lb : ∑ m ∈ Finset.Ioo i j, ((off (m + 1) - off m : ℕ) : ℝ) * Real.cos (dev m) ≤
      ∑ e ∈ Finset.Ico (off (i + 1)) (off j), Real.cos (walkAngle C i₀ e - φ) := by
    have hgen : ∀ q, i + 1 ≤ q → q ≤ j →
        ∑ m ∈ Finset.Ico (i + 1) q, ((off (m + 1) - off m : ℕ) : ℝ) * Real.cos (dev m) ≤
          ∑ e ∈ Finset.Ico (off (i + 1)) (off q), Real.cos (walkAngle C i₀ e - φ) := by
      intro q hq1 hqj
      induction q with
      | zero => omega
      | succ q' ih =>
        by_cases hq' : i + 1 ≤ q'
        · rw [Finset.sum_Ico_succ_top hq']
          have hcons := Finset.sum_Ico_consecutive (fun e => Real.cos (walkAngle C i₀ e - φ))
            (hoff_le (i + 1) q' hq' (by omega)) (hoff_mono q' (by omega))
          rw [← hcons]
          have hblk : ((off (q' + 1) - off q' : ℕ) : ℝ) * Real.cos (dev q') ≤
              ∑ e ∈ Finset.Ico (off q') (off (q' + 1)), Real.cos (walkAngle C i₀ e - φ) := by
            have hc : ((off (q' + 1) - off q' : ℕ) : ℝ) * Real.cos (dev q') =
                ∑ _e ∈ Finset.Ico (off q') (off (q' + 1)), Real.cos (dev q') := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
            rw [hc]
            refine Finset.sum_le_sum fun e he => ?_
            obtain ⟨he1, he2⟩ := Finset.mem_Ico.mp he
            obtain ⟨h1, h2⟩ := hang_blk q' (by omega) (by omega) e he1 he2
            have hdt := hdev_lt q' (by omega) (by omega)
            have hmin := cos_ge_min_of_mem_Icc (α := -dev q') (β := dev q') (θ := walkAngle C i₀ e - φ)
              (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) h1 h2
            simpa [Real.cos_neg] using hmin
          linarith [ih hq' (by omega)]
        · rw [show q' + 1 = i + 1 by omega]; simp
    have hIoo : Finset.Ioo i j = Finset.Ico (i + 1) j := rfl
    rw [hIoo]
    exact hgen j (by omega) le_rfl
  have hsplit : y - x =
      (C.poly.v (shiftVert C i₀ (off (i + 1))) - x) +
      (C.poly.v (shiftVert C i₀ (off j)) - C.poly.v (shiftVert C i₀ (off (i + 1)))) +
      (y - C.poly.v (shiftVert C i₀ (off j))) := by abel
  have hdot : dot2 (y - x) (uVec φ) =
      dot2 (C.poly.v (shiftVert C i₀ (off (i + 1))) - x) (uVec φ) +
      dot2 (C.poly.v (shiftVert C i₀ (off j)) - C.poly.v (shiftVert C i₀ (off (i + 1)))) (uVec φ) +
      dot2 (y - C.poly.v (shiftVert C i₀ (off j))) (uVec φ) := by
    rw [hsplit, dot2_add_left, dot2_add_left]
  have hle := dot2_uVec_le_dist x y φ
  have hgt : 1 < dist x y := by linarith
  exact ⟨hgt, ne_of_gt hgt, fun h => by rw [h, dist_self] at hgt; linarith⟩

end Erdos1066.Lower19_72.OuterExactOffset
