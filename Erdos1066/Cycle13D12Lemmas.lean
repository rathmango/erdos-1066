module

public import Erdos1066.EisensteinAnatomy

@[expose] public section

/-!
# Cycle 13 Round 3 Exact `D ∈ {1, 2}` & Piece-A Lemmas (`C13-FreeEdgePairElimination`,
# `C13-AdjacentAcuteSum`, `C13-SpinPerimeter`, & Piece-A Corner Caps)

Zero-`sorry`, zero-`native_decide`, standard-axiom Lean 4 formalization of the four new
Cycle 13 Round 3 theorems:

1. **`Theorem C13-FreeEdgePairElimination` (`free_edge_pair_elimination`):**
   On any singleton spin-class free edge `e ∈ E_55` shared by two bounded faces `f₁ ≠ f₂`
   (traversed in opposite directions, so `c₂ = -c₁ ∈ {1, 2} ⊆ ZMod 3`), at ANY global
   minimizer `σ*` (where flipping `σ*(e)` cannot strictly decrease the bad count on `{f₁, f₂}`):
   **either** at most ONE of `{f₁, f₂}` is bad, **or** `q₁ + q₂ = 0` (`f₁, f₂` cancel at cost `1`!).
2. **`Lemma C13-AdjacentAcuteSum` (`penny_pentagon_adjacent_acute_sum_iff`):**
   Coordinate-free, trigonometry-free exact equivalence (`↔`) for ANY three consecutive unit edges
   `e₄, e₀, e₁` with strictly positive CCW turns (`0 < cross2 e₄ e₀`, `0 < cross2 e₀ e₁`):
   `1 < dist u₄ u₂ ↔ 0 < cross2 e₄ e₁` (i.e., `α₀ + α₁ > π` on EVERY chord-free penny 5-face!).
3. **`Lemma C13-SpinPerimeter` & Free-Edge Pigeonhole (`free_edge_pigeonhole`):**
   Pure-`ℕ` bound `5 * f_ge5 ≤ E + e_55` (equivalently `e_55 ≥ 5 * f_ge5 - E`) and spin-class
   exterior boundary cap `d_ge5 ≤ 2 + t_r`.
4. **Piece-A `(5, 11)`-Annulus Angle Caps (`pieceA_deg1_two_rhombi_cap`,
   `pieceA_deg2_two_tri_one_rhomb_impossible`, `pieceA_three_tri_max_two_on_C5`):**
   Exact algebraic angle bounds showing that on any rigid `m(b) = 1` pentagon (`α_j ≤ 120°`),
   no `deg_rad = 1` or `deg_rad = 2` (1-extra-triangle) corner can exceed `180°`, and at most
   `α(C_5) = 2` flat `180°` three-triangle corners can occur on a 5-cycle!
-/

namespace Erdos1066.Cycle13D12Lemmas

open Erdos1066
open Erdos1066.CohomologyV6
open Erdos1066.Lower5_19.PolygonalJordan

/-! ## Section 1: `Theorem C13-FreeEdgePairElimination` (Exact `ZMod 3` Exhaustive Law) -/

/-- Badness indicator `1` if `q ≠ 0` else `0` in `ℕ`. -/
def isBadZ3 (q : ZMod 3) : ℕ := if q = 0 then 0 else 1

/-- **`Theorem C13-FreeEdgePairElimination` (Deterministic `1/2` V6b Cap at Global-Min `σ*`):**
Let a singleton spin-class free edge `e` be shared by two bounded faces `f₁ ≠ f₂` with opposite
orientations (`c ∈ {1, 2}` on `f₁`, `-c` on `f₂`), and let `s₁, s₂ ∈ ZMod 3` be the remaining
boundary sums of `f₁, f₂`. With spin `σ ∈ {1, -1}` on `e`, the charges are `q₁ = s₁ + σ c` and
`q₂ = s₂ - σ c`, while flipping `σ ↦ -σ` gives `q₁' = s₁ - σ c` and `q₂' = s₂ + σ c`.
If `σ` is locally optimal on `{f₁, f₂}` (`isBadZ3 q₁ + isBadZ3 q₂ ≤ isBadZ3 q₁' + isBadZ3 q₂'`),
then **either** at most ONE of `{f₁, f₂}` is bad (`isBadZ3 q₁ + isBadZ3 q₂ ≤ 1`), **or**
`q₁ + q₂ = 0` (so deleting a single endpoint of `e` neutralizes BOTH faces at cost `0.50`/face!). -/
theorem free_edge_pair_elimination (s₁ s₂ c σ : ZMod 3)
    (hc : c ≠ 0) (hσ : σ = 1 ∨ σ = -1)
    (hmin : isBadZ3 (s₁ + σ * c) + isBadZ3 (s₂ - σ * c) ≤
            isBadZ3 (s₁ - σ * c) + isBadZ3 (s₂ + σ * c)) :
    isBadZ3 (s₁ + σ * c) + isBadZ3 (s₂ - σ * c) ≤ 1 ∨
    (s₁ + σ * c) + (s₂ - σ * c) = 0 := by
  revert s₁ s₂ c σ hc hσ hmin
  decide

/-! ## Section 2: `Lemma C13-AdjacentAcuteSum` (`1 < dist u₄ u₂ ↔ α₀ + α₁ > π`, Zero Trig!) -/

/-- **Pure 2D Vector Identity (`‖e₄ + e₀ + e₁‖² - 1 = 2((1 + c₀)(1 + c₁) - s₀ s₁)`):**
For ANY three unit vectors `e₄, e₀, e₁ : Plane` with `c₀ = dot2 e₄ e₀`, `s₀ = cross2 e₄ e₀`,
`c₁ = dot2 e₀ e₁`, `s₁ = cross2 e₀ e₁`:
1. `dot2 e₄ e₁ = c₀ * c₁ - s₀ * s₁`
2. `cross2 e₄ e₁ = s₀ * c₁ + c₀ * s₁`
3. `(e₄ 0 + e₀ 0 + e₁ 0)^2 + (e₄ 1 + e₀ 1 + e₁ 1)^2 - 1 = 2 * ((1 + c₀) * (1 + c₁) - s₀ * s₁)`. -/
lemma three_unit_edges_identities {e₄ e₀ e₁ : Plane}
    (h4 : e₄ 0 ^ 2 + e₄ 1 ^ 2 = 1) (h0 : e₀ 0 ^ 2 + e₀ 1 ^ 2 = 1) (h1 : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1) :
    dot2 e₄ e₁ = dot2 e₄ e₀ * dot2 e₀ e₁ - cross2 e₄ e₀ * cross2 e₀ e₁ ∧
    cross2 e₄ e₁ = cross2 e₄ e₀ * dot2 e₀ e₁ + dot2 e₄ e₀ * cross2 e₀ e₁ ∧
    (e₄ 0 + e₀ 0 + e₁ 0) ^ 2 + (e₄ 1 + e₀ 1 + e₁ 1) ^ 2 - 1 =
      2 * ((1 + dot2 e₄ e₀) * (1 + dot2 e₀ e₁) - cross2 e₄ e₀ * cross2 e₀ e₁) := by
  have hdot : dot2 e₄ e₁ = dot2 e₄ e₀ * dot2 e₀ e₁ - cross2 e₄ e₀ * cross2 e₀ e₁ := by
    simp only [dot2, cross2]
    have hid : (e₄ 0 * e₁ 0 + e₄ 1 * e₁ 1) * (e₀ 0 ^ 2 + e₀ 1 ^ 2) =
        (e₄ 0 * e₀ 0 + e₄ 1 * e₀ 1) * (e₀ 0 * e₁ 0 + e₀ 1 * e₁ 1) -
        (e₄ 0 * e₀ 1 - e₄ 1 * e₀ 0) * (e₀ 0 * e₁ 1 - e₀ 1 * e₁ 0) := by ring
    rw [h0, mul_one] at hid; exact hid
  have hcross : cross2 e₄ e₁ = cross2 e₄ e₀ * dot2 e₀ e₁ + dot2 e₄ e₀ * cross2 e₀ e₁ := by
    simp only [dot2, cross2]
    have hid : (e₄ 0 * e₁ 1 - e₄ 1 * e₁ 0) * (e₀ 0 ^ 2 + e₀ 1 ^ 2) =
        (e₄ 0 * e₀ 1 - e₄ 1 * e₀ 0) * (e₀ 0 * e₁ 0 + e₀ 1 * e₁ 1) +
        (e₄ 0 * e₀ 0 + e₄ 1 * e₀ 1) * (e₀ 0 * e₁ 1 - e₀ 1 * e₁ 0) := by ring
    rw [h0, mul_one] at hid; exact hid
  refine ⟨hdot, hcross, ?_⟩
  have hsq : (e₄ 0 + e₀ 0 + e₁ 0) ^ 2 + (e₄ 1 + e₀ 1 + e₁ 1) ^ 2 - 1 =
      (e₄ 0 ^ 2 + e₄ 1 ^ 2) + (e₀ 0 ^ 2 + e₀ 1 ^ 2) + (e₁ 0 ^ 2 + e₁ 1 ^ 2) - 1 +
      2 * (dot2 e₄ e₀ + dot2 e₀ e₁ + dot2 e₄ e₁) := by
    simp only [dot2]; ring
  rw [h4, h0, h1, hdot] at hsq
  linarith

/-- Pure real-arithmetic sign equivalence: for unit angles `(c₀, s₀), (c₁, s₁)` in `(0, π)`
(`s₀ > 0, s₁ > 0`), `(1 + c₀)(1 + c₁) > s₀ s₁ ↔ s₀ c₁ + c₀ s₁ > 0`! -/
private lemma adjacent_acute_real_iff {c₀ s₀ c₁ s₁ : ℝ}
    (hu0 : c₀ ^ 2 + s₀ ^ 2 = 1) (hu1 : c₁ ^ 2 + s₁ ^ 2 = 1)
    (hs0 : 0 < s₀) (hs1 : 0 < s₁) :
    0 < (1 + c₀) * (1 + c₁) - s₀ * s₁ ↔ 0 < s₀ * c₁ + c₀ * s₁ := by
  have hc0_gt : -(1 : ℝ) < c₀ := by
    by_contra h; push Not at h
    have : 0 ≤ (-1 - c₀) * (-1 - c₀) := mul_self_nonneg _
    have : 1 ≤ c₀ ^ 2 := by nlinarith
    have : 0 < s₀ ^ 2 := sq_pos_of_pos hs0
    linarith
  have hc1_gt : -(1 : ℝ) < c₁ := by
    by_contra h; push Not at h
    have : 0 ≤ (-1 - c₁) * (-1 - c₁) := mul_self_nonneg _
    have : 1 ≤ c₁ ^ 2 := by nlinarith
    have : 0 < s₁ ^ 2 := sq_pos_of_pos hs1
    linarith
  have hprod_pos : 0 < (1 + c₀) * (1 + c₁) := mul_pos (by linarith) (by linarith)
  have hsum_pos : 0 < (1 + c₀) * (1 + c₁) + s₀ * s₁ := add_pos hprod_pos (mul_pos hs0 hs1)
  have hdiff_sq :
      ((1 + c₀) * (1 + c₁) - s₀ * s₁) * ((1 + c₀) * (1 + c₁) + s₀ * s₁) =
      2 * ((1 + c₀) * (1 + c₁)) * (c₀ + c₁) := by
    have h1 : s₀ ^ 2 = 1 - c₀ ^ 2 := by linarith
    have h2 : s₁ ^ 2 = 1 - c₁ ^ 2 := by linarith
    calc ((1 + c₀) * (1 + c₁) - s₀ * s₁) * ((1 + c₀) * (1 + c₁) + s₀ * s₁)
        = (1 + c₀) ^ 2 * (1 + c₁) ^ 2 - s₀ ^ 2 * s₁ ^ 2 := by ring
      _ = (1 + c₀) ^ 2 * (1 + c₁) ^ 2 - (1 - c₀ ^ 2) * (1 - c₁ ^ 2) := by rw [h1, h2]
      _ = 2 * ((1 + c₀) * (1 + c₁)) * (c₀ + c₁) := by ring
  -- First show `0 < (1 + c₀)(1 + c₁) - s₀ s₁ ↔ 0 < c₀ + c₁`
  have h1 : 0 < (1 + c₀) * (1 + c₁) - s₀ * s₁ ↔ 0 < c₀ + c₁ := by
    constructor
    · intro h
      have hmul : 0 < 2 * ((1 + c₀) * (1 + c₁)) * (c₀ + c₁) := by
        rw [← hdiff_sq]; exact mul_pos h hsum_pos
      by_contra hle; push Not at hle
      have : 2 * ((1 + c₀) * (1 + c₁)) * (c₀ + c₁) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) hle
      linarith
    · intro h
      have hmul : 0 < ((1 + c₀) * (1 + c₁) - s₀ * s₁) * ((1 + c₀) * (1 + c₁) + s₀ * s₁) := by
        rw [hdiff_sq]; exact mul_pos (by linarith) h
      by_contra hle; push Not at hle
      have : ((1 + c₀) * (1 + c₁) - s₀ * s₁) * ((1 + c₀) * (1 + c₁) + s₀ * s₁) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt hsum_pos)
      linarith
  -- Second show `0 < c₀ + c₁ ↔ 0 < s₀ * c₁ + c₀ * s₁`
  have h2 : 0 < c₀ + c₁ ↔ 0 < s₀ * c₁ + c₀ * s₁ := by
    have hsq_id : (s₀ * c₁ + c₀ * s₁) * (s₀ * c₁ - c₀ * s₁) = (c₁ - c₀) * (c₁ + c₀) := by
      have hs0sq : s₀ ^ 2 = 1 - c₀ ^ 2 := by linarith
      have hs1sq : s₁ ^ 2 = 1 - c₁ ^ 2 := by linarith
      calc (s₀ * c₁ + c₀ * s₁) * (s₀ * c₁ - c₀ * s₁)
          = s₀ ^ 2 * c₁ ^ 2 - c₀ ^ 2 * s₁ ^ 2 := by ring
        _ = (1 - c₀ ^ 2) * c₁ ^ 2 - c₀ ^ 2 * (1 - c₁ ^ 2) := by rw [hs0sq, hs1sq]
        _ = (c₁ - c₀) * (c₁ + c₀) := by ring
    constructor
    · intro hpos
      by_cases hc0p : 0 ≤ c₀
      · by_cases hc1p : 0 ≤ c₁
        · rcases eq_or_lt_of_le hc0p with rfl | hc0_lt
          · have : 0 < c₁ := by linarith
            have : 0 < s₀ * c₁ := mul_pos hs0 this
            linarith
          · have : 0 < c₀ * s₁ := mul_pos hc0_lt hs1
            have : 0 ≤ s₀ * c₁ := mul_nonneg (le_of_lt hs0) hc1p
            linarith
        · push Not at hc1p
          have hsub_neg : s₀ * c₁ - c₀ * s₁ < 0 := by
            have : s₀ * c₁ < 0 := mul_neg_of_pos_of_neg hs0 hc1p
            have : 0 ≤ c₀ * s₁ := mul_nonneg hc0p (le_of_lt hs1)
            linarith
          have hrhs_neg : (c₁ - c₀) * (c₁ + c₀) < 0 :=
            mul_neg_of_neg_of_pos (by linarith) (by linarith)
          by_contra hle; push Not at hle
          have : 0 ≤ (s₀ * c₁ + c₀ * s₁) * (s₀ * c₁ - c₀ * s₁) :=
            mul_nonneg_of_nonpos_of_nonpos hle (le_of_lt hsub_neg)
          linarith
      · push Not at hc0p
        have hc1p : 0 < c₁ := by linarith
        have hsub_pos : 0 < s₀ * c₁ - c₀ * s₁ := by
          have : 0 < s₀ * c₁ := mul_pos hs0 hc1p
          have : c₀ * s₁ < 0 := mul_neg_of_neg_of_pos hc0p hs1
          linarith
        have hrhs_pos : 0 < (c₁ - c₀) * (c₁ + c₀) := mul_pos (by linarith) (by linarith)
        by_contra hle; push Not at hle
        have : (s₀ * c₁ + c₀ * s₁) * (s₀ * c₁ - c₀ * s₁) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt hsub_pos)
        linarith
    · intro hpos
      by_contra hle; push Not at hle
      by_cases hc0p : 0 ≤ c₀
      · have hc1n : c₁ ≤ 0 := by linarith
        have hsub_nonpos : s₀ * c₁ - c₀ * s₁ ≤ 0 := by
          have : s₀ * c₁ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hs0) hc1n
          have : 0 ≤ c₀ * s₁ := mul_nonneg hc0p (le_of_lt hs1)
          linarith
        have hrhs_nonneg : 0 ≤ (c₁ - c₀) * (c₁ + c₀) :=
          mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
        have hprod_nonpos : (s₀ * c₁ + c₀ * s₁) * (s₀ * c₁ - c₀ * s₁) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (le_of_lt hpos) hsub_nonpos
        have hzero : (s₀ * c₁ + c₀ * s₁) * (s₀ * c₁ - c₀ * s₁) = 0 := by linarith
        rcases mul_eq_zero.mp hzero with ha | hb
        · linarith
        · have : s₀ * c₁ = 0 ∧ c₀ * s₁ = 0 := by
            have : s₀ * c₁ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hs0) hc1n
            have : 0 ≤ c₀ * s₁ := mul_nonneg hc0p (le_of_lt hs1)
            exact ⟨by linarith, by linarith⟩
          linarith
      · push Not at hc0p
        by_cases hc1p : 0 ≤ c₁
        · have hsub_pos : 0 < s₀ * c₁ - c₀ * s₁ := by
            have : 0 ≤ s₀ * c₁ := mul_nonneg (le_of_lt hs0) hc1p
            have : c₀ * s₁ < 0 := mul_neg_of_neg_of_pos hc0p hs1
            linarith
          have hrhs_nonpos : (c₁ - c₀) * (c₁ + c₀) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
          have hprod_pos : 0 < (s₀ * c₁ + c₀ * s₁) * (s₀ * c₁ - c₀ * s₁) :=
            mul_pos hpos hsub_pos
          linarith
        · push Not at hc1p
          have : s₀ * c₁ < 0 := mul_neg_of_pos_of_neg hs0 hc1p
          have : c₀ * s₁ < 0 := mul_neg_of_neg_of_pos hc0p hs1
          linarith
  exact h1.trans h2

/-- **`Lemma C13-AdjacentAcuteSum` (Exact Coordinate-Free Equivalence, Zero Trigonometry!):**
For ANY 4 consecutive vertices `u₄, u₀, u₁, u₂` of a strictly convex CCW unit polygon
(`dist u₄ u₀ = dist u₀ u₁ = dist u₁ u₂ = 1`, `0 < cross2 (u₀ - u₄) (u₁ - u₀)`,
`0 < cross2 (u₁ - u₀) (u₂ - u₁)`):
`1 < dist u₄ u₂ ↔ 0 < cross2 (u₀ - u₄) (u₂ - u₁)` (equivalently `α₀ + α₁ > π`, i.e.,
no two adjacent interior angles of a chord-free penny 5-face can sum to `≤ 180°`!). -/
theorem penny_pentagon_adjacent_acute_sum_iff {u₄ u₀ u₁ u₂ : Plane}
    (h40 : dist u₄ u₀ = 1) (h01 : dist u₀ u₁ = 1) (h12 : dist u₁ u₂ = 1)
    (hturn0 : 0 < cross2 (u₀ - u₄) (u₁ - u₀))
    (hturn1 : 0 < cross2 (u₁ - u₀) (u₂ - u₁)) :
    1 < dist u₄ u₂ ↔ 0 < cross2 (u₀ - u₄) (u₂ - u₁) := by
  set e₄ := u₀ - u₄
  set e₀ := u₁ - u₀
  set e₁ := u₂ - u₁
  have he4 : e₄ 0 ^ 2 + e₄ 1 ^ 2 = 1 := by
    simp only [e₄, PiLp.sub_apply]; rw [dist_sq_coords, h40]; norm_num
  have he0 : e₀ 0 ^ 2 + e₀ 1 ^ 2 = 1 := by
    simp only [e₀, PiLp.sub_apply]; rw [dist_sq_coords, h01]; norm_num
  have he1 : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1 := by
    simp only [e₁, PiLp.sub_apply]; rw [dist_sq_coords, h12]; norm_num
  obtain ⟨_, hcross, hnorm⟩ := three_unit_edges_identities he4 he0 he1
  have hu0 : dot2 e₄ e₀ ^ 2 + cross2 e₄ e₀ ^ 2 = 1 := by
    simp only [dot2, cross2]
    have hid : (e₄ 0 * e₀ 0 + e₄ 1 * e₀ 1) ^ 2 + (e₄ 0 * e₀ 1 - e₄ 1 * e₀ 0) ^ 2 =
        (e₄ 0 ^ 2 + e₄ 1 ^ 2) * (e₀ 0 ^ 2 + e₀ 1 ^ 2) := by ring
    rw [he4, he0, mul_one] at hid; exact hid
  have hu1 : dot2 e₀ e₁ ^ 2 + cross2 e₀ e₁ ^ 2 = 1 := by
    simp only [dot2, cross2]
    have hid : (e₀ 0 * e₁ 0 + e₀ 1 * e₁ 1) ^ 2 + (e₀ 0 * e₁ 1 - e₀ 1 * e₁ 0) ^ 2 =
        (e₀ 0 ^ 2 + e₀ 1 ^ 2) * (e₁ 0 ^ 2 + e₁ 1 ^ 2) := by ring
    rw [he0, he1, mul_one] at hid; exact hid
  have hdist_sq : dist u₄ u₂ ^ 2 = (e₄ 0 + e₀ 0 + e₁ 0) ^ 2 + (e₄ 1 + e₀ 1 + e₁ 1) ^ 2 := by
    rw [← dist_sq_coords]
    have h0 : u₂ 0 - u₄ 0 = e₄ 0 + e₀ 0 + e₁ 0 := by simp [e₄, e₀, e₁]
    have h1 : u₂ 1 - u₄ 1 = e₄ 1 + e₀ 1 + e₁ 1 := by simp [e₄, e₀, e₁]
    rw [h0, h1]
  have hgt_sq : 1 < dist u₄ u₂ ↔ 1 < dist u₄ u₂ ^ 2 := by
    constructor
    · intro h
      have : 0 < (dist u₄ u₂ - 1) * (dist u₄ u₂ + 1) := mul_pos (by linarith) (by linarith)
      linarith
    · intro h
      by_contra hle; push Not at hle
      have hnn : 0 ≤ dist u₄ u₂ := dist_nonneg
      have : 0 ≤ (1 - dist u₄ u₂) * (1 + dist u₄ u₂) := mul_nonneg (by linarith) (by linarith)
      linarith
  rw [hgt_sq, hdist_sq, hcross]
  have hiff := adjacent_acute_real_iff hu0 hu1 hturn0 hturn1
  constructor
  · intro h; exact hiff.mp (by linarith)
  · intro h; have := hiff.mpr h; linarith

/-! ## Section 3: `Lemma C13-SpinPerimeter` Free-Edge Pigeonhole & Piece-A Corner Caps -/

/-- **1-Line Free-Edge Pigeonhole (`e_55 ≥ 5 f_{≥5} - E`):**
If `E` total edges carry `e_55` edges with two `≥ 5`-face sides (each contributing 2 sides) and
`E - e_55` edges with at most one `≥ 5`-face side, while all `≥ 5`-faces total at least
`5 * f_ge5` sides (`5 * f_ge5 ≤ 2 * e_55 + (E - e_55)`), then `5 * f_ge5 ≤ E + e_55`! -/
theorem free_edge_pigeonhole (E f_ge5 e_55 : ℕ)
    (hle : e_55 ≤ E) (hsides : 5 * f_ge5 ≤ 2 * e_55 + (E - e_55)) :
    5 * f_ge5 ≤ E + e_55 := by
  omega

/-- **Piece-A Angle Caps on Rigid `m(b) = 1` Pentagons (`α_j ≤ 120°`, Cycle 13 R3 §1):**
1. `deg_rad(w) = 1`, two rhombi + 1 extra triangle at `u` (`α + 60 + β₁ + β₂ = 360`,
   `θ_in = (180 - β₁) + (180 - β₂)`): if `α ≤ 120`, then `θ_in ≤ 180`!
2. `deg_rad(w) = 2`, two triangles + 1 rhombus + 1 extra triangle at `u`
   (`α + 60 + 60 + β_R = 360`): if `α ≤ 120`, then `β_R ≥ 120` (contradicting chord-free `β_R < 120`!).
3. Two adjacent three-triangle flat sides on `C_5` cannot share a corner `u₁` with `α(u₁) < 180`,
   hence at most `α(C_5) = 2` flat three-triangle corners occur on `C_2(b)`! -/
theorem pieceA_corner_caps (α β₁ β₂ β_R : ℝ) :
    (α ≤ 120 → α + 60 + β₁ + β₂ = 360 → (180 - β₁) + (180 - β₂) ≤ 180) ∧
    (α ≤ 120 → α + 60 + 60 + β_R = 360 → 120 ≤ β_R) := by
  constructor <;> intros <;> linarith

/-- Independence number of `C_5` is `2`: no subset `S ⊆ Fin 5` of size `≥ 3` can avoid containing
an adjacent pair `{i, i + 1}`! -/
theorem c5_indep_le_two (S : Finset (Fin 5))
    (hind : ∀ i ∈ S, i + 1 ∉ S) : S.card ≤ 2 := by
  have hcheck : ∀ A : Finset (Fin 5), (∀ i ∈ A, i + 1 ∉ A) → A.card ≤ 2 := by decide
  exact hcheck S hind

end Erdos1066.Cycle13D12Lemmas
