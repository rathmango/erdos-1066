module

public import Erdos1066.Lower19_72_OuterPentagonCredits
public import Erdos1066.Lower19_72_OuterM1

@[expose] public section

/-!
# `M1` Corner Credits, `midnt` / `mid5` Lifts, and the v6 Taxonomy Bridge on `OuterBoundary C`

Zero-`sorry`, zero-`native_decide` layer lifting the abstract `GeomPentagon` constants onto the
ACTUAL boundary `C : OuterBoundary M.X`.

## Contents

* **Section 0 — plane trigonometry.** Closed forms for the `M1` corner distances, the
  all-corner-shape first-neighbour bound `m1_w1_angle_ge_all` (including the new wide case
  `m1_w1_angle_ge_wide`), its mirror image, and the mirrored `42°` law.
* **Section 1 — `M1` corners.** `m1AlphaOut`, `m1BetaIn`, `m1Delta`, the identities with
  `intervalTurn` / `intTEff`, the structure `M1Corner` (lift of `m1_angle_dichotomy`), the left
  and right corner frames with their upper-neighbour sector bounds, the side table `M1Side`,
  the two-sided edge-credit inequalities `m1_lo_edge_credits` (`W = 0`) and
  `m1_hi_edge_credits` (`W = -170`), the pigeonhole lift `m1_two_sided_pigeonhole`, and the
  lifts `outer_exact_1Lstar_impossibility` / `no_1Lstar_common_nb`.
* **Section 2 — `midnt` / `mid5`.** `midnt_only33_conc_gt_259`, the `-600` turn bounds
  `midnt_zero_shared_turn_le_neg600` / `midnt_aw1_turn_le_neg600`, the degree bounds
  `midnt_wA_wB_deg_le_five`, and `mid5_u5_deg6_adjLR`.
* **Section 3 — v6 taxonomy bridge.** Disjoint-support constants as `ConcCredit`s
  (`671`, `885`, `1100`), the arc-packing lift, the `mnti_hi` zero-double-count law, and the
  class zone inequalities `v6_clean_zone_le` / `v6_corner_zone_le`, stated in the shape of the
  `hint` hypothesis of `OuterPentagonCredits.mkOuterAssignment_of_edge_credits`.

## Scope: what is derived and what stays a hypothesis

Everything stated here is proved; the points below are what the statements ASSUME.

* The `M1` theorems assume `M1Corner C r` (interval of length `1`, non-triangular edge, both
  neighbouring edges triangular) and the geometric side predicates `M1LeftSide` /
  `M1RightSide` (built from `M1FreeL` / `M1FreeR` and `FreePairAt`). The classification of an
  interval into these predicates from the Python DP state is NOT bridged in this file.
* The `1τ` side is modelled as a free corner pair plus a `FreePairAt` two vertices further
  along, with the flank reserving `335`.
* `intTEff C r = π/3 + m1Delta C r` (`intTEff_eq_m1Delta`), not `m1Delta = intTEff`.
* The `M1_lo` / `M1_hi` split is at `m1Delta = 170 * ddeg`, with `M1_hi` bounded by
  `300 * ddeg`.
* `midnt_only33_conc_gt_259` keeps the walk-frame pentagon representation and the two local
  "only-33" angle inequalities as explicit hypotheses; the `-600` lifts keep their arc-packing
  hypotheses.
* In Section 3 the map from v6 class names to a canonical interior `FlankKind`
  (`V6Clean.mid`, `V6Corner.mid`) is an interpretation of the v6 tables, not a transcription
  of the Python class definitions: `v6_clean_zone_le` therefore takes ANY realized interior
  kind with enough credit, and the `V6Corner` weights are the ones derived here
  (`V6Corner.W_le_v6` records that they imply the v6 values `-323` and `-300`).
-/

namespace Erdos1066.Lower19_72.OuterM1Credits

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.IntervalKernel
open Erdos1066.Lower19_72.GeomBook
open Erdos1066.Lower19_72.GeomPentagon
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.CertCheck
open Erdos1066.Lower19_72.OuterDecomp
open Erdos1066.Lower19_72.OuterChord
open Erdos1066.Lower19_72.OuterInterval
open Erdos1066.Lower19_72.OuterStripGeo
open Erdos1066.Lower19_72.OuterColGeo
open Erdos1066.Lower19_72.OuterExactOffset
open Erdos1066.Lower19_72.OuterTurnBridge
open Erdos1066.Lower19_72.OuterStripClass
open Erdos1066.Lower19_72.OuterWindowBridge
open Erdos1066.Lower19_72.OuterWindowSound
open Erdos1066.Lower19_72.OuterWindowExec
open Erdos1066.Lower19_72.OuterChordCert
open Erdos1066.Lower19_72.OuterChordWindow
open Erdos1066.Lower19_72.OuterGeomBridge
open Erdos1066.Lower19_72.OuterIntraSep
open Erdos1066.Lower19_72.OuterNodeSpec
open Erdos1066.Lower19_72.OuterM1
open Erdos1066.Lower19_72.OuterCornerGeo
open Erdos1066.Lower19_72.OuterPentagonCredits

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}

/-! ## Section 0: Plane Trigonometry for the `M1` Corner (all `ba`, both sides) -/

/-- Non-negative reals with equal squares are equal (distance form). -/
lemma dist_eq_of_sq_eq {a b c d : Plane} (h : dist a b ^ 2 = dist c d ^ 2) :
    dist a b = dist c d := by
  have h1 := dist_nonneg (x := a) (y := b)
  have h2 := dist_nonneg (x := c) (y := d)
  nlinarith [sq_nonneg (dist a b - dist c d), sq_nonneg (dist a b + dist c d)]

/-- `uVec (x + π) = -uVec x`. -/
lemma uVec_shift_pi (x : ℝ) : uVec (x + Real.pi) = -uVec x := by
  ext c; fin_cases c <;> simp [uVec, Real.cos_add_pi, Real.sin_add_pi]

/-- Squared distance from a unit vector to a signed sum of three unit vectors. -/
lemma dist_uVec_three_sq (a b c d : ℝ) :
    dist (uVec a) (uVec b + uVec c - uVec d) ^ 2 =
      4 - 2 * Real.cos (a - b) - 2 * Real.cos (a - c) + 2 * Real.cos (a - d)
        + 2 * Real.cos (b - c) - 2 * Real.cos (b - d) - 2 * Real.cos (c - d) := by
  rw [plane_dist_sq]
  simp only [uVec, PiLp.add_apply, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.cos_sub]
  have ha := Real.sin_sq_add_cos_sq a
  have hb := Real.sin_sq_add_cos_sq b
  have hc := Real.sin_sq_add_cos_sq c
  have hd := Real.sin_sq_add_cos_sq d
  linear_combination ha + hb + hc + hd

/-- Squared distance between two sums of two unit vectors. -/
lemma dist_two_uVec_sq (p q r s : ℝ) :
    dist (uVec p + uVec q) (uVec r + uVec s) ^ 2 =
      4 + 2 * Real.cos (p - q) + 2 * Real.cos (r - s) - 2 * Real.cos (p - r)
        - 2 * Real.cos (p - s) - 2 * Real.cos (q - r) - 2 * Real.cos (q - s) := by
  rw [plane_dist_sq]
  simp only [uVec, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_sub]
  have hp := Real.sin_sq_add_cos_sq p
  have hq := Real.sin_sq_add_cos_sq q
  have hr := Real.sin_sq_add_cos_sq r
  have hs := Real.sin_sq_add_cos_sq s
  linear_combination hp + hq + hr + hs

/-- Reflection `x ↦ π - x` preserves the distance from a unit vector to a signed three-term sum. -/
lemma dist_uVec_three_reflect (a b c d : ℝ) :
    dist (uVec (Real.pi - a)) (uVec (Real.pi - b) + uVec (Real.pi - c) - uVec (Real.pi - d)) =
      dist (uVec a) (uVec b + uVec c - uVec d) := by
  apply dist_eq_of_sq_eq
  rw [dist_uVec_three_sq, dist_uVec_three_sq,
    show Real.pi - a - (Real.pi - b) = -(a - b) by ring,
    show Real.pi - a - (Real.pi - c) = -(a - c) by ring,
    show Real.pi - a - (Real.pi - d) = -(a - d) by ring,
    show Real.pi - b - (Real.pi - c) = -(b - c) by ring,
    show Real.pi - b - (Real.pi - d) = -(b - d) by ring,
    show Real.pi - c - (Real.pi - d) = -(c - d) by ring]
  simp only [Real.cos_neg]

/-- Reflection `x ↦ π - x` preserves the norm of a signed three-term sum of unit vectors. -/
lemma dist_zero_three_reflect (b c d : ℝ) :
    dist (0 : Plane) (uVec (Real.pi - b) + uVec (Real.pi - c) - uVec (Real.pi - d)) =
      dist (0 : Plane) (uVec b + uVec c - uVec d) := by
  apply dist_eq_of_sq_eq
  rw [plane_dist_sq, plane_dist_sq]
  simp only [uVec, PiLp.zero_apply, PiLp.add_apply, PiLp.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Real.cos_pi_sub, Real.sin_pi_sub]
  ring

/-- **Wide-corner closed form (`ba ≥ 2π/3`):** with `ba = 2π/3 + s - h` and `dm1 = s + h`, the
squared distance from `uVec (π/3 - dm1)` to the relative corner apex
`z = uVec (2π/3 - ba) + uVec (2π/3 - dm1) - uVec (2π/3)` is
`1 - 4 sin h (sin (π/3 - s) - sin h)`. -/
lemma m1_wide_dist_sq {ba dm1 s h : ℝ} (hba : ba = 2 * Real.pi / 3 + s - h) (hdm : dm1 = s + h) :
    dist (uVec (Real.pi / 3 - dm1))
      (uVec (2 * Real.pi / 3 - ba) + uVec (2 * Real.pi / 3 - dm1) - uVec (2 * Real.pi / 3)) ^ 2 =
      1 - 4 * Real.sin h * (Real.sin (Real.pi / 3 - s) - Real.sin h) := by
  subst hba hdm
  have hc3 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
  have hs3 : Real.sin (Real.pi / 3) = Real.sqrt 3 / 2 := Real.sin_pi_div_three
  have hsc := Real.sin_sq_add_cos_sq h
  have key : ∀ x1 x2 x3 x4 x5 x6 : ℝ,
      x1 = Real.pi / 3 - 2 * h → x2 = -(Real.pi / 3) → x3 = -(Real.pi / 3 + (s + h)) →
      x4 = -(Real.pi / 3 + (Real.pi / 3 - 2 * h)) → x5 = -(Real.pi - (Real.pi / 3 - (s - h))) →
      x6 = -(s + h) →
      4 - 2 * Real.cos x1 - 2 * Real.cos x2 + 2 * Real.cos x3 + 2 * Real.cos x4
        - 2 * Real.cos x5 - 2 * Real.cos x6 =
      1 - 4 * Real.sin h * (Real.sin (Real.pi / 3 - s) - Real.sin h) := by
    intro x1 x2 x3 x4 x5 x6 h1 h2 h3 h4 h5 h6
    subst h1 h2 h3 h4 h5 h6
    simp only [Real.cos_neg, Real.cos_add, Real.cos_sub, Real.sin_add,
      Real.sin_sub, Real.cos_two_mul, Real.sin_two_mul, Real.cos_pi, Real.sin_pi, hc3, hs3]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linear_combination (-4) * hsc + (1 / 2 - Real.cos h ^ 2) * h3
  rw [dist_uVec_three_sq]
  exact key _ _ _ _ _ _ (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)

/-- **Wide `M1` first-neighbor bound (`2π/3 < ba ≤ 2π/3 + dm1`, i.e. `bb ≥ π/3`):** any unit
vector `uVec α` (`α ≥ 0`) at distance `≥ 1` from the relative corner apex `z` has
**`π/3 - dm1 ≤ α`**. (New: complements `GeomPentagon.m1_w1_angle_ge`, which needs `ba ≤ 2π/3`.) -/
theorem m1_w1_angle_ge_wide {ba dm1 α : ℝ}
    (hba_lo : 2 * Real.pi / 3 < ba) (hba_hi : ba ≤ 2 * Real.pi / 3 + dm1)
    (hdm_lo : 0 ≤ dm1) (hdm_hi : dm1 ≤ Real.pi / 3) (hα0 : 0 ≤ α)
    (hz_ge : 1 ≤ dist (0 : Plane)
      (uVec (2 * Real.pi / 3 - ba) + uVec (2 * Real.pi / 3 - dm1) - uVec (2 * Real.pi / 3)))
    (hdist : 1 ≤ dist (uVec α)
      (uVec (2 * Real.pi / 3 - ba) + uVec (2 * Real.pi / 3 - dm1) - uVec (2 * Real.pi / 3))) :
    Real.pi / 3 - dm1 ≤ α := by
  by_contra hlt; push Not at hlt
  have hpi := Real.pi_pos
  have hd_right : dist (uVec (Real.pi / 3 - dm1))
      (uVec (2 * Real.pi / 3 - ba) + uVec (2 * Real.pi / 3 - dm1) - uVec (2 * Real.pi / 3)) ≤ 1 := by
    have hsq : dist (uVec (Real.pi / 3 - dm1))
        (uVec (2 * Real.pi / 3 - ba) + uVec (2 * Real.pi / 3 - dm1) - uVec (2 * Real.pi / 3)) ^ 2
        ≤ 1 := by
      rw [m1_wide_dist_sq (s := (ba - 2 * Real.pi / 3 + dm1) / 2)
        (h := (dm1 - ba + 2 * Real.pi / 3) / 2) (by ring) (by ring)]
      have hh0 : 0 ≤ Real.sin ((dm1 - ba + 2 * Real.pi / 3) / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have hmono : Real.sin ((dm1 - ba + 2 * Real.pi / 3) / 2) ≤
          Real.sin (Real.pi / 3 - (ba - 2 * Real.pi / 3 + dm1) / 2) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      nlinarith [mul_nonneg hh0 (sub_nonneg.mpr hmono)]
    nlinarith [dist_nonneg (x := uVec (Real.pi / 3 - dm1))
      (y := uVec (2 * Real.pi / 3 - ba) + uVec (2 * Real.pi / 3 - dm1) - uVec (2 * Real.pi / 3))]
  set z := uVec (2 * Real.pi / 3 - ba) + uVec (2 * Real.pi / 3 - dm1) - uVec (2 * Real.pi / 3)
    with hz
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
        congr 1; rw [hz]; abel
      rw [heq, uVec_dist_sq]
      have harg : 2 * Real.pi / 3 - (2 * Real.pi / 3 - dm1) = dm1 := by ring
      rw [harg]
      have hcos : 1 / 2 ≤ Real.cos dm1 := by
        rw [← Real.cos_pi_div_three]
        exact Real.strictAntiOn_cos.antitoneOn ⟨hdm_lo, by linarith⟩ ⟨by linarith, by linarith⟩
          hdm_hi
      linarith
    nlinarith [dist_nonneg (x := uVec (2 * Real.pi / 3 - ba)) (y := z)]
  have hlt1 := unit_arc_dist_lt_one_of_le (z := z) (θ₁ := 2 * Real.pi / 3 - ba)
    (θ := α) (θ₂ := Real.pi / 3 - dm1) (by linarith) hlt (by linarith) hz_pos hd_left hd_right
  linarith

/-- **`M1` first-neighbor bound for EVERY corner shape (`π/3 ≤ ba`, `π/3 ≤ bb`):** a unit vector
`uVec α` (`α ≥ 0`, `α ≥ 2π/3 - ba`) at distance `≥ 1` from the relative corner apex has
`π/3 - dm1 ≤ α`, sharpened to `π - ba - dm1 ≤ α` when `ba ≤ 2π/3`. -/
theorem m1_w1_angle_ge_all {ba dm1 α : ℝ}
    (hba_lo : Real.pi / 3 ≤ ba) (hba_hi : ba ≤ 2 * Real.pi / 3 + dm1)
    (hdm_lo : 0 ≤ dm1) (hdm_hi : dm1 ≤ Real.pi / 3)
    (hα0 : 0 ≤ α) (hα_lo : 2 * Real.pi / 3 - ba ≤ α)
    (hz_ge : 1 ≤ dist (0 : Plane)
      (uVec (2 * Real.pi / 3 - ba) + uVec (2 * Real.pi / 3 - dm1) - uVec (2 * Real.pi / 3)))
    (hdist : 1 ≤ dist (uVec α)
      (uVec (2 * Real.pi / 3 - ba) + uVec (2 * Real.pi / 3 - dm1) - uVec (2 * Real.pi / 3))) :
    Real.pi / 3 - dm1 ≤ α ∧ (ba ≤ 2 * Real.pi / 3 → Real.pi - ba - dm1 ≤ α) := by
  refine ⟨?_, fun h => m1_w1_angle_ge hba_lo h hdm_lo hdm_hi hα_lo hz_ge hdist⟩
  rcases le_or_gt ba (2 * Real.pi / 3) with h | h
  · have := m1_w1_angle_ge hba_lo h hdm_lo hdm_hi hα_lo hz_ge hdist
    linarith
  · exact m1_w1_angle_ge_wide h hba_hi hdm_lo hdm_hi hα0 hz_ge hdist

/-- **Mirrored `M1` first-neighbor bound (right corner apex `q_b`):** in the frame of the edge
`p_b → p_{b+1}`, the relative left apex is `z' = uVec (bb + π/3) + uVec (dm1 + π/3) - uVec (π/3)`,
and a unit vector `uVec γ` (`γ ≤ π`, `γ ≤ π/3 + bb`) at distance `≥ 1` from `z'` has
`γ ≤ 2π/3 + dm1`, sharpened to `γ ≤ bb + dm1` when `bb ≤ 2π/3`. -/
theorem m1_w1_angle_le_mirror {bb dm1 γ : ℝ}
    (hbb_lo : Real.pi / 3 ≤ bb) (hbb_hi : bb ≤ 2 * Real.pi / 3 + dm1)
    (hdm_lo : 0 ≤ dm1) (hdm_hi : dm1 ≤ Real.pi / 3)
    (hγπ : γ ≤ Real.pi) (hγ_hi : γ ≤ Real.pi / 3 + bb)
    (hz_ge : 1 ≤ dist (0 : Plane)
      (uVec (bb + Real.pi / 3) + uVec (dm1 + Real.pi / 3) - uVec (Real.pi / 3)))
    (hdist : 1 ≤ dist (uVec γ)
      (uVec (bb + Real.pi / 3) + uVec (dm1 + Real.pi / 3) - uVec (Real.pi / 3))) :
    γ ≤ 2 * Real.pi / 3 + dm1 ∧ (bb ≤ 2 * Real.pi / 3 → γ ≤ bb + dm1) := by
  have hrefl := dist_uVec_three_reflect (Real.pi - γ) (2 * Real.pi / 3 - bb)
    (2 * Real.pi / 3 - dm1) (2 * Real.pi / 3)
  have hrefl0 := dist_zero_three_reflect (2 * Real.pi / 3 - bb)
    (2 * Real.pi / 3 - dm1) (2 * Real.pi / 3)
  rw [show Real.pi - (Real.pi - γ) = γ by ring,
    show Real.pi - (2 * Real.pi / 3 - bb) = bb + Real.pi / 3 by ring,
    show Real.pi - (2 * Real.pi / 3 - dm1) = dm1 + Real.pi / 3 by ring,
    show Real.pi - 2 * Real.pi / 3 = Real.pi / 3 by ring] at hrefl
  rw [show Real.pi - (2 * Real.pi / 3 - bb) = bb + Real.pi / 3 by ring,
    show Real.pi - (2 * Real.pi / 3 - dm1) = dm1 + Real.pi / 3 by ring,
    show Real.pi - 2 * Real.pi / 3 = Real.pi / 3 by ring] at hrefl0
  rw [hrefl] at hdist
  rw [hrefl0] at hz_ge
  have h := m1_w1_angle_ge_all (α := Real.pi - γ) hbb_lo hbb_hi hdm_lo hdm_hi (by linarith)
    (by linarith) hz_ge hdist
  exact ⟨by linarith [h.1], fun hb => by linarith [h.2 hb]⟩

/-- **Mirrored `M1` `q_{b+1}` ext-2 bound for `bb ≤ 105°`:** the reflection of
`GeomPentagon.m1_q_ext2_ba_le_105_ge_420`. With `γ ∈ [π/3 - t, π/4 + dm1]` (right-leaning upper
neighbor of `q_b`) and `a₁ ∈ [2π/3 - t2, 2π/3 + t]` (left-leaning upper neighbor of `q_{b+1}`),
unit separation forces `7π/30 = 42° ≤ dm1 + t + t2`. -/
theorem m1_q_ext2_bb_le_105_ge_420 {dm1 t t2 γ a₁ : ℝ}
    (hdm : 0 ≤ dm1) (ht : 0 ≤ t) (ht2 : 0 ≤ t2)
    (hγ_lo : Real.pi / 3 - t ≤ γ) (hγ_hi : γ ≤ Real.pi / 4 + dm1)
    (ha_lo : 2 * Real.pi / 3 - t2 ≤ a₁) (ha_hi : a₁ ≤ 2 * Real.pi / 3 + t)
    (hdist : 1 ≤ dist (uVec (2 * Real.pi / 3) + uVec γ)
      (uVec (Real.pi / 3 - t) + uVec (a₁ - t))) :
    7 * Real.pi / 30 ≤ dm1 + t + t2 := by
  have heq : dist (uVec (2 * Real.pi / 3) + uVec γ) (uVec (Real.pi / 3 - t) + uVec (a₁ - t)) =
      dist (uVec (2 * Real.pi / 3) + uVec (Real.pi - a₁))
        (uVec (Real.pi / 3 - t) + uVec (Real.pi - γ - t)) := by
    apply dist_eq_of_sq_eq
    have key : ∀ x0 x1 x2 x3 x4 x5 y1 y2 y3 y4 y5 : ℝ,
        x1 = -y2 → x2 = -y1 → x3 = y4 → x4 = y3 → x5 = y5 →
        4 + 2 * Real.cos x1 + 2 * Real.cos x2 - 2 * Real.cos x0 - 2 * Real.cos x3
          - 2 * Real.cos x4 - 2 * Real.cos x5 =
        4 + 2 * Real.cos y1 + 2 * Real.cos y2 - 2 * Real.cos x0 - 2 * Real.cos y3
          - 2 * Real.cos y4 - 2 * Real.cos y5 := by
      intro x0 x1 x2 x3 x4 x5 y1 y2 y3 y4 y5 h1 h2 h3 h4 h5
      subst h1 h2 h3 h4 h5
      simp only [Real.cos_neg]
      ring
    rw [dist_two_uVec_sq, dist_two_uVec_sq]
    exact key _ _ _ _ _ _ _ _ _ _ _ (by ring) (by ring) (by ring) (by ring) (by ring)
  rw [heq] at hdist
  exact m1_q_ext2_ba_le_105_ge_420 hdm ht ht2 (a := Real.pi - a₁) (b := Real.pi - γ - t)
    (by linarith) (by linarith) (by linarith) (by linarith) hdist

/-- Frame lift of `m1_w1_angle_ge_all`: for ANY unit neighbor `w = qA + uVec (θ + α)` of the left
corner apex `qA = qInt pPrev pA` with `1 ≤ dist qA qB` and `1 ≤ dist w qB`. -/
theorem outer_m1_w1_angle_ge_all {pPrev pA pB pNext : Plane} {θ ba dm1 α : ℝ}
    (h1 : pA - pPrev = uVec θ)
    (h2 : pB - pA = uVec (θ + 2 * Real.pi / 3 - ba))
    (h3 : pNext - pB = uVec (θ + Real.pi / 3 - dm1))
    (hba_lo : Real.pi / 3 ≤ ba) (hba_hi : ba ≤ 2 * Real.pi / 3 + dm1)
    (hdm_lo : 0 ≤ dm1) (hdm_hi : dm1 ≤ Real.pi / 3)
    (hα0 : 0 ≤ α) (hα_lo : 2 * Real.pi / 3 - ba ≤ α)
    (hq_ge : 1 ≤ dist (qInt pPrev pA) (qInt pB pNext))
    (hw_ge : 1 ≤ dist (qInt pPrev pA + uVec (θ + α)) (qInt pB pNext)) :
    Real.pi / 3 - dm1 ≤ α ∧ (ba ≤ 2 * Real.pi / 3 → Real.pi - ba - dm1 ≤ α) := by
  set z := uVec (2 * Real.pi / 3 - ba) + uVec (2 * Real.pi / 3 - dm1) - uVec (2 * Real.pi / 3)
  have hqb : qInt pB pNext = qInt pPrev pA + rotVec θ z := by
    have hsub := outer_m1_qb_sub_qa h1 h2 h3
    have := congrArg (fun x => x + qInt pPrev pA) hsub
    simpa [sub_add_cancel, add_comm, z] using this
  have hz_ge : 1 ≤ dist (0 : Plane) z := by
    rw [hqb] at hq_ge
    have h0 : dist (qInt pPrev pA) (qInt pPrev pA + rotVec θ z) = dist (0 : Plane) z := by
      simpa [rotVec_zero] using dist_translate_rotVec (qInt pPrev pA) θ 0 z
    rwa [h0] at hq_ge
  have hd_ge : 1 ≤ dist (uVec α) z := by
    rw [hqb, ← rotVec_uVec θ α, dist_translate_rotVec] at hw_ge
    exact hw_ge
  exact m1_w1_angle_ge_all hba_lo hba_hi hdm_lo hdm_hi hα0 hα_lo hz_ge hd_ge

/-- Relative position of the left corner apex seen from the right one, in the frame `φ` of the
edge `p_b → p_{b+1}`. -/
theorem outer_m1_qa_sub_qb {pPrev pA pB pNext : Plane} {φ bb dm1 : ℝ}
    (h1 : pA - pPrev = uVec (φ - Real.pi / 3 + dm1))
    (h2 : pB - pA = uVec (φ - 2 * Real.pi / 3 + bb))
    (h3 : pNext - pB = uVec φ) :
    qInt pPrev pA - qInt pB pNext =
      rotVec φ (uVec (bb + Real.pi / 3) + uVec (dm1 + Real.pi / 3) - uVec (Real.pi / 3)) := by
  rw [qInt_eq_add_uVec_left h3, qInt_eq_add_uVec_right h1,
    rotVec_sub, rotVec_add, rotVec_uVec, rotVec_uVec, rotVec_uVec]
  have ha1 : φ + (bb + Real.pi / 3) = (φ - 2 * Real.pi / 3 + bb) + Real.pi := by ring
  have ha2 : φ - Real.pi / 3 + dm1 + 2 * Real.pi / 3 = φ + (dm1 + Real.pi / 3) := by ring
  rw [ha1, uVec_shift_pi, ← h2, ha2]
  abel

/-- Frame lift of `m1_w1_angle_le_mirror`: for ANY unit neighbor `w = qB + uVec (φ + γ)` of the
right corner apex `qB = qInt pB pNext` with `1 ≤ dist qB qA` and `1 ≤ dist w qA`. -/
theorem outer_m1_w1_angle_le_all {pPrev pA pB pNext : Plane} {φ bb dm1 γ : ℝ}
    (h1 : pA - pPrev = uVec (φ - Real.pi / 3 + dm1))
    (h2 : pB - pA = uVec (φ - 2 * Real.pi / 3 + bb))
    (h3 : pNext - pB = uVec φ)
    (hbb_lo : Real.pi / 3 ≤ bb) (hbb_hi : bb ≤ 2 * Real.pi / 3 + dm1)
    (hdm_lo : 0 ≤ dm1) (hdm_hi : dm1 ≤ Real.pi / 3)
    (hγπ : γ ≤ Real.pi) (hγ_hi : γ ≤ Real.pi / 3 + bb)
    (hq_ge : 1 ≤ dist (qInt pB pNext) (qInt pPrev pA))
    (hw_ge : 1 ≤ dist (qInt pB pNext + uVec (φ + γ)) (qInt pPrev pA)) :
    γ ≤ 2 * Real.pi / 3 + dm1 ∧ (bb ≤ 2 * Real.pi / 3 → γ ≤ bb + dm1) := by
  set z := uVec (bb + Real.pi / 3) + uVec (dm1 + Real.pi / 3) - uVec (Real.pi / 3)
  have hqa : qInt pPrev pA = qInt pB pNext + rotVec φ z := by
    have hsub := outer_m1_qa_sub_qb h1 h2 h3
    have := congrArg (fun x => x + qInt pB pNext) hsub
    simpa [sub_add_cancel, add_comm, z] using this
  have hz_ge : 1 ≤ dist (0 : Plane) z := by
    rw [hqa] at hq_ge
    have h0 : dist (qInt pB pNext) (qInt pB pNext + rotVec φ z) = dist (0 : Plane) z := by
      simpa [rotVec_zero] using dist_translate_rotVec (qInt pB pNext) φ 0 z
    rwa [h0] at hq_ge
  have hd_ge : 1 ≤ dist (uVec γ) z := by
    rw [hqa, ← rotVec_uVec φ γ, dist_translate_rotVec] at hw_ge
    exact hw_ge
  exact m1_w1_angle_le_mirror hbb_lo hbb_hi hdm_lo hdm_hi hγπ hγ_hi hz_ge hd_ge

/-- Frame lift of `m1_q_ext2_bb_le_105_ge_420` (mirror of `OuterCornerGeo.outer_m1_q_ext2_ge_420`). -/
theorem outer_m1_q_ext2_ge_420_mirror {pB pNext pNN : Plane} {φ dm1 t t2 γ a₁ : ℝ}
    (heL : pNext - pB = uVec φ) (heR : pNN - pNext = uVec (φ - t))
    (hdm : 0 ≤ dm1) (ht : 0 ≤ t) (ht2 : 0 ≤ t2)
    (hγ_lo : Real.pi / 3 - t ≤ γ) (hγ_hi : γ ≤ Real.pi / 4 + dm1)
    (ha_lo : 2 * Real.pi / 3 - t2 ≤ a₁) (ha_hi : a₁ ≤ 2 * Real.pi / 3 + t)
    (hd : 1 ≤ dist (qInt pB pNext + uVec (φ + γ)) (qInt pNext pNN + uVec ((φ - t) + a₁))) :
    7 * Real.pi / 30 ≤ dm1 + t + t2 := by
  rw [qInt_eq_add_uVec_right heL, qInt_eq_add_uVec_left heR] at hd
  have heq1 : (φ - t) + Real.pi / 3 = φ + (Real.pi / 3 - t) := by ring
  have heq2 : (φ - t) + a₁ = φ + (a₁ - t) := by ring
  rw [heq1, heq2, dist_rot_inv_two_uVec] at hd
  exact m1_q_ext2_bb_le_105_ge_420 hdm ht ht2 hγ_lo hγ_hi ha_lo ha_hi hd

/-! ## Section 1: `M1` Corners on `C` -/

/-! ### 1.1 Exact `M1` angles and the interval-turn identity -/

/-- Outgoing boundary angle `ba` at the left degree-3 endpoint `p_a` of interval `r`. -/
noncomputable def m1AlphaOut (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : ℝ :=
  bdAlphaOut M.X C (deg3Idx C r)

/-- Incoming boundary angle `bb` at the right degree-3 endpoint `p_b` of interval `r`. -/
noncomputable def m1BetaIn (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : ℝ :=
  bdBetaIn M.X C (deg3Idx C (cycNext (numIntervals_pos C) r))

/-- The `M1` defect `dm1 = ba + bb - π` of interval `r`. -/
noncomputable def m1Delta (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : ℝ :=
  m1AlphaOut C r + m1BetaIn C r - Real.pi

/-- Left corner apex `q_{a-1} = qInt p_{a-1} p_a` of interval `r`. -/
noncomputable def m1ApexL (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : Plane :=
  qInt (C.poly.v (C.poly.prev (deg3Idx C r))) (C.poly.v (deg3Idx C r))

/-- Right corner apex `q_b = qInt p_b p_{b+1}` of interval `r`. -/
noncomputable def m1ApexR (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : Plane :=
  qInt (C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r)))
    (C.poly.v (C.poly.next (deg3Idx C (cycNext (numIntervals_pos C) r))))

lemma m1AlphaOut_add_m1BetaIn (C : OuterBoundary M.X) (r : Fin (numIntervals C)) :
    m1AlphaOut C r + m1BetaIn C r = Real.pi + m1Delta C r := by
  unfold m1Delta; ring

/-- **Exact `M1` turn identity:** a one-edge interval has `intervalTurn C r = -m1Delta C r`
(only `intLen C r = 1` is needed). -/
theorem intervalTurn_eq_neg_m1Delta {r : Fin (numIntervals C)} (hlen : intLen C r = 1) :
    intervalTurn C r = -m1Delta C r := by
  have h0 : ∑ j : Fin (intLen C r - 1), (Real.pi - C.poly.polyAngle (intVert C r (j.val + 1))) = 0 :=
    Finset.sum_eq_zero (fun j _ => absurd j.isLt (by omega))
  unfold intervalTurn m1Delta m1AlphaOut m1BetaIn
  rw [h0]; ring

/-- **Exact `M1` effective defect:** `intTEff C r = π/3 + m1Delta C r`. -/
theorem intTEff_eq_m1Delta {r : Fin (numIntervals C)} (hlen : intLen C r = 1) :
    intTEff C r = Real.pi / 3 + m1Delta C r := by
  unfold intTEff; rw [intervalTurn_eq_neg_m1Delta hlen]; ring

/-- `m1Delta` in tenth-degrees: `intTEff C r = (600 : ℝ) * ddeg + m1Delta C r`. -/
theorem intTEff_eq_m1Delta_ddeg {r : Fin (numIntervals C)} (hlen : intLen C r = 1) :
    intTEff C r = (600 : ℝ) * ddeg + m1Delta C r := by
  rw [intTEff_eq_m1Delta hlen, pi_div_three_eq_ddeg]

/-- An `M1` corner: a one-edge non-triangular interval whose two neighboring boundary edges are
triangular (the hypotheses of `OuterM1.m1_interval_geometry`). -/
structure M1Corner (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : Prop where
  hlen : intLen C r = 1
  hnt : ¬ isTriEdge M.X C (deg3Idx C r)
  htriL : isTriEdge M.X C (C.poly.prev (deg3Idx C r))
  htriR : isTriEdge M.X C (deg3Idx C (cycNext (numIntervals_pos C) r))

namespace M1Corner

variable {r : Fin (numIntervals C)}

/-- The `m1Edge` structural family of an `M1` corner. -/
theorem family (h : M1Corner C r) : IntervalNodeFamily C r .m1Edge :=
  IntervalNodeFamily.m1Edge h.hlen h.hnt

/-- Repackaged `OuterM1.m1_interval_geometry` in terms of `m1AlphaOut / m1BetaIn / m1Delta`. -/
theorem geom (h : M1Corner C r) :
    C.poly.next (deg3Idx C r) = deg3Idx C (cycNext (numIntervals_pos C) r) ∧
    Real.pi / 3 ≤ m1AlphaOut C r ∧ Real.pi / 3 ≤ m1BetaIn C r ∧ 0 ≤ m1Delta C r ∧
    C.poly.polyAngle (deg3Idx C r) = Real.pi / 3 + m1AlphaOut C r ∧
    C.poly.polyAngle (deg3Idx C (cycNext (numIntervals_pos C) r)) = Real.pi / 3 + m1BetaIn C r ∧
    m1ApexL C r ≠ m1ApexR C r ∧
    dist (C.poly.v (deg3Idx C r)) (m1ApexR C r) ≠ 1 ∧
    dist (C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r))) (m1ApexL C r) ≠ 1 := by
  obtain ⟨h1, -, -, h4, h5, h6, h7, h8, h9, -, h11, h12, -, -⟩ :=
    m1_interval_geometry C r h.hlen h.hnt h.htriL h.htriR
  exact ⟨h1, h7, h8, h9, h11, h12, h4, h5, h6⟩

theorem delta_nonneg (h : M1Corner C r) : 0 ≤ m1Delta C r := h.geom.2.2.2.1

theorem apexL_mem (h : M1Corner C r) : m1ApexL C r ∈ M.X := by
  have := h.htriL
  unfold isTriEdge at this
  rwa [C.poly.next_prev] at this

theorem apexR_mem (h : M1Corner C r) : m1ApexR C r ∈ M.X := h.htriR

/-- The two corner apices are at distance `≥ 1`. -/
theorem apex_sep (h : M1Corner C r) : 1 ≤ dist (m1ApexL C r) (m1ApexR C r) :=
  M.hX h.apexL_mem h.apexR_mem h.geom.2.2.2.2.2.2.1

/-- `ba ≤ 2π/3 + dm1` and `bb ≤ 2π/3 + dm1` (each angle is `≥ π/3`). -/
theorem alpha_le (h : M1Corner C r) : m1AlphaOut C r ≤ 2 * Real.pi / 3 + m1Delta C r := by
  have := h.geom.2.2.1
  unfold m1Delta; linarith

theorem beta_le (h : M1Corner C r) : m1BetaIn C r ≤ 2 * Real.pi / 3 + m1Delta C r := by
  have := h.geom.2.1
  unfold m1Delta; linarith

/-- **Lift of `m1_angle_dichotomy` onto `C`:** if `dm1 ≤ π/6` (`30°`), then `ba ≤ 105°` or
`bb ≤ 105°`. -/
theorem angle_dichotomy (_h : M1Corner C r) (hdm : m1Delta C r ≤ Real.pi / 6) :
    m1AlphaOut C r ≤ 7 * Real.pi / 12 ∨ m1BetaIn C r ≤ 7 * Real.pi / 12 :=
  m1_angle_dichotomy (by have := m1AlphaOut_add_m1BetaIn C r; linarith)

/-- `M1` node weight `W = 0`: `intervalTurn C r ≤ 0`. -/
theorem turn_le_zero (h : M1Corner C r) : intervalTurn C r ≤ 0 := by
  rw [intervalTurn_eq_neg_m1Delta h.hlen]; linarith [h.delta_nonneg]

end M1Corner

/-! ### 1.2 The left corner apex column (left flank frame) -/

/-- Walk-frame bookkeeping of an `M1` corner `r` seen from its left flank interval `rL`
(`cycNext rL = r`, `intLen C rL = n + 3`): the corner vertices are `intVert C rL (n + 3)` (`p_a`)
and `intVert C rL (n + 4)` (`p_b`), and the walk headings turn by `2π/3 - ba` then by
`2π/3 - bb`. -/
theorem m1_left_frame {rL r : Fin (numIntervals C)} {n : ℕ}
    (hr : cycNext (numIntervals_pos C) rL = r) (h : M1Corner C r) (hlenL : intLen C rL = n + 3) :
    intVert C rL (n + 3) = deg3Idx C r ∧
    intVert C rL (n + 4) = deg3Idx C (cycNext (numIntervals_pos C) r) ∧
    C.poly.prev (deg3Idx C r) = intVert C rL (n + 2) ∧
    C.poly.next (deg3Idx C (cycNext (numIntervals_pos C) r)) = intVert C rL (n + 5) ∧
    walkAngle C (deg3Idx C rL) (n + 3) =
      walkAngle C (deg3Idx C rL) (n + 2) + 2 * Real.pi / 3 - m1AlphaOut C r ∧
    walkAngle C (deg3Idx C rL) (n + 4) =
      walkAngle C (deg3Idx C rL) (n + 2) + Real.pi / 3 - m1Delta C r := by
  subst hr
  obtain ⟨hnext, -, -, -, hpa, hpb, -, -, -⟩ := h.geom
  have e3 : intVert C rL (n + 3) = deg3Idx C (cycNext (numIntervals_pos C) rL) := by
    rw [← hlenL]; exact intVert_last C rL
  have e4 : intVert C rL (n + 4) =
      deg3Idx C (cycNext (numIntervals_pos C) (cycNext (numIntervals_pos C) rL)) := by
    rw [← intVert_next C rL (n + 3), e3, hnext]
  have e2 : C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) rL)) = intVert C rL (n + 2) := by
    rw [← e3]; exact intVert_prev_succ C rL (n + 2)
  have e5 : C.poly.next (deg3Idx C (cycNext (numIntervals_pos C) (cycNext (numIntervals_pos C) rL)))
      = intVert C rL (n + 5) := by
    rw [← e4]; exact intVert_next C rL (n + 4)
  have w3 : walkAngle C (deg3Idx C rL) (n + 3) =
      walkAngle C (deg3Idx C rL) (n + 2) + 2 * Real.pi / 3 -
        m1AlphaOut C (cycNext (numIntervals_pos C) rL) := by
    have hw := walkAngle_succ C (deg3Idx C rL) (n + 2)
    rw [show shiftVert C (deg3Idx C rL) (n + 2 + 1) =
      deg3Idx C (cycNext (numIntervals_pos C) rL) from e3, hpa] at hw
    have hw' : walkAngle C (deg3Idx C rL) (n + 3) = walkAngle C (deg3Idx C rL) (n + 2) +
        (Real.pi - (Real.pi / 3 + m1AlphaOut C (cycNext (numIntervals_pos C) rL))) := hw
    rw [hw']; ring
  have w4 : walkAngle C (deg3Idx C rL) (n + 4) =
      walkAngle C (deg3Idx C rL) (n + 2) + Real.pi / 3 -
        m1Delta C (cycNext (numIntervals_pos C) rL) := by
    have hw := walkAngle_succ C (deg3Idx C rL) (n + 3)
    rw [show shiftVert C (deg3Idx C rL) (n + 3 + 1) =
      deg3Idx C (cycNext (numIntervals_pos C) (cycNext (numIntervals_pos C) rL)) from e4, hpb,
      w3] at hw
    have hw' : walkAngle C (deg3Idx C rL) (n + 4) =
        walkAngle C (deg3Idx C rL) (n + 2) + 2 * Real.pi / 3 -
          m1AlphaOut C (cycNext (numIntervals_pos C) rL) +
        (Real.pi - (Real.pi / 3 + m1BetaIn C (cycNext (numIntervals_pos C) rL))) := hw
    rw [hw']; unfold m1Delta; ring
  exact ⟨e3, e4, e2, e5, w3, w4⟩

/-- Upper unit neighbors of the left corner apex `q_{a-1} = intApex C rL (n + 2)` of the `M1`
corner following the flank `rL` (`intLen C rL = n + 3`): all unit neighbors other than its base
vertices, the flanking apex `q_{a-2}`, and the opposite corner apex `q_b = intApex C rL (n + 4)`. -/
noncomputable def cornerUpperL (C : OuterBoundary M.X) (rL : Fin (numIntervals C)) (n : ℕ) :
    Finset Plane :=
  (apexUpper C rL (n + 1)).erase (intApex C rL (n + 4))

lemma cornerUpperL_mem_X {rL : Fin (numIntervals C)} {n : ℕ} {u : Plane}
    (hu : u ∈ cornerUpperL C rL n) : u ∈ M.X :=
  apexUpper_mem_X (Finset.mem_erase.mp hu).2

/-- **Left corner sector law on `C`:** EVERY upper unit neighbor `u` of the left corner apex of an
`M1` corner with `dm1 ≤ π/3` is `u = q_{a-1} + uVec (walkAngle (n + 2) + α)` with
**`π/3 - dm1 ≤ α ≤ 2π/3 + intConc C rL (n + 1)`** — exactly the sector of a clean inner apex whose
right base vertex has concavity `dm1` — sharpened to `π - ba - dm1 ≤ α` when `ba ≤ 2π/3`. -/
theorem cornerUpperL_sector {rL r : Fin (numIntervals C)} {n : ℕ}
    (hr : cycNext (numIntervals_pos C) rL = r) (h : M1Corner C r) (hlenL : intLen C rL = n + 3)
    (hB : CleanAt C rL (n + 1)) (hdm : m1Delta C r ≤ Real.pi / 3) :
    ∀ u ∈ cornerUpperL C rL n, ∃ α : ℝ,
      u = intApex C rL (n + 2) + uVec (walkAngle C (deg3Idx C rL) (n + 2) + α) ∧
      0 ≤ α ∧ α ≤ Real.pi ∧
      Real.pi / 3 - m1Delta C r ≤ α ∧ α ≤ 2 * Real.pi / 3 + intConc C rL (n + 1) ∧
      (m1AlphaOut C r ≤ 2 * Real.pi / 3 → Real.pi - m1AlphaOut C r - m1Delta C r ≤ α) := by
  intro u hu
  have hpi := Real.pi_pos
  obtain ⟨e3, e4, e2, e5, w3, w4⟩ := m1_left_frame hr h hlenL
  obtain ⟨-, hba, -, hdm0, -, -, -, -, hpBqA⟩ := h.geom
  have hba_hi := h.alpha_le
  have hqsep := h.apex_sep
  have hqA_eq : m1ApexL C r = intApex C rL (n + 2) := by
    unfold m1ApexL intApex; rw [e2, ← e3]
  have hqB_eq : m1ApexR C r = intApex C rL (n + 4) := by
    unfold m1ApexR intApex; rw [e5, ← e4]
  rw [hqA_eq, hqB_eq] at hqsep
  rw [hqA_eq, ← e4] at hpBqA
  obtain ⟨hu_qB, hu_up⟩ := Finset.mem_erase.mp hu
  obtain ⟨hunb, hunot⟩ := Finset.mem_sdiff.mp hu_up
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hunot
  obtain ⟨hu_pL, hu_pA, hu_qL, -⟩ := hunot
  obtain ⟨huX, hdu⟩ := Finset.mem_filter.mp hunb
  have hτ0 := cleanAt_conc_nonneg hB
  have hτ1 := intConc_le_two_pi_div_three C rL (n + 1)
  have hc : intConc C rL (n + 1) =
      walkAngle C (deg3Idx C rL) (n + 1) - walkAngle C (deg3Idx C rL) (n + 2) :=
    intConc_eq_walkAngle_sub C rL (n + 1)
  have he1 : C.poly.v (intVert C rL (n + 2)) - C.poly.v (intVert C rL (n + 1)) =
      uVec (walkAngle C (deg3Idx C rL) (n + 1)) := edge_uVec_eq C (deg3Idx C rL) (n + 1)
  have he2 : C.poly.v (intVert C rL (n + 3)) - C.poly.v (intVert C rL (n + 2)) =
      uVec (walkAngle C (deg3Idx C rL) (n + 2)) := edge_uVec_eq C (deg3Idx C rL) (n + 2)
  have he3 : C.poly.v (intVert C rL (n + 4)) - C.poly.v (intVert C rL (n + 3)) =
      uVec (walkAngle C (deg3Idx C rL) (n + 2) + 2 * Real.pi / 3 - m1AlphaOut C r) := by
    rw [← w3]; exact edge_uVec_eq C (deg3Idx C rL) (n + 3)
  have he4 : C.poly.v (intVert C rL (n + 5)) - C.poly.v (intVert C rL (n + 4)) =
      uVec (walkAngle C (deg3Idx C rL) (n + 2) + Real.pi / 3 - m1Delta C r) := by
    rw [← w4]; exact edge_uVec_eq C (deg3Idx C rL) (n + 4)
  set θ := walkAngle C (deg3Idx C rL) (n + 2) with hθ
  set θL := walkAngle C (deg3Idx C rL) (n + 1) with hθL
  set pLL := C.poly.v (intVert C rL (n + 1)) with hpLL
  set pL := C.poly.v (intVert C rL (n + 2)) with hpL
  set pA := C.poly.v (intVert C rL (n + 3)) with hpA
  set pB := C.poly.v (intVert C rL (n + 4)) with hpB
  set pN := C.poly.v (intVert C rL (n + 5)) with hpN
  set ba := m1AlphaOut C r with hba_def
  set dm1 := m1Delta C r with hdm_def
  have hq_def : intApex C rL (n + 2) = qInt pL pA := rfl
  have hqB_def : intApex C rL (n + 4) = qInt pB pN := rfl
  have hqL_def : intApex C rL (n + 1) = qInt pLL pL := rfl
  set q := intApex C rL (n + 2) with hq
  have hq_R : q = pA + uVec (θ + 2 * Real.pi / 3) := by
    rw [hq_def]; exact qInt_eq_add_uVec_right he2
  have hq_L : q = pL + uVec (θ + Real.pi / 3) := by
    rw [hq_def]; exact qInt_eq_add_uVec_left he2
  have hqLL : intApex C rL (n + 1) = pL + uVec (θL + 2 * Real.pi / 3) := by
    rw [hqL_def]; exact qInt_eq_add_uVec_right he1
  obtain ⟨hpLrep, hpArep⟩ := base_eq_apex_add_uVec he2
  rw [← hq_def] at hpLrep hpArep
  have hpB' : pB = pA + uVec (θ + 2 * Real.pi / 3 - ba) := by rw [← he3]; abel
  obtain ⟨a, ha_lo, ha_hi, hrep⟩ := exists_local_uVec_angle θ hdu
  have hpA' : pA = q + uVec (θ + -(Real.pi / 3)) := by rw [← sub_eq_add_neg]; exact hpArep
  have hsepA : 1 ≤ dist (q + uVec (θ + a)) (q + uVec (θ + -(Real.pi / 3))) := by
    rw [← hrep, ← hpA']; exact M.hX huX (C.mem_X _) hu_pA
  have hsepL : 1 ≤ dist (q + uVec (θ + a)) (q + uVec (θ + 4 * Real.pi / 3)) := by
    rw [← hrep, ← hpLrep]; exact M.hX huX (C.mem_X _) hu_pL
  have ha0 : 0 ≤ a := by
    rcases lt_trichotomy a (-(Real.pi / 3)) with hlt | heq | hgt
    · have hsep := upper_angle_sep_pi_div_three (q := q) (θ := θ) hlt (by linarith) hsepA
      linarith
    · exact absurd (by rw [hrep, hpA', heq]) hu_pA
    · have hsep := upper_angle_sep_pi_div_three (q := q) (θ := θ) hgt (by linarith)
        (by rw [dist_comm]; exact hsepA)
      linarith
  have hapi : a ≤ Real.pi := by
    rcases lt_trichotomy a (4 * Real.pi / 3) with hlt | heq | hgt
    · have hsep := upper_angle_sep_pi_div_three (q := q) (θ := θ) hlt (by linarith) hsepL
      linarith
    · exact absurd (by rw [hrep, hpLrep, heq]) hu_pL
    · have hsep := upper_angle_sep_pi_div_three (q := q) (θ := θ) hgt (by linarith)
        (by rw [dist_comm]; exact hsepL)
      linarith
  -- upper bound from the flanking apex `q_{a-2}`
  have hup : a ≤ 2 * Real.pi / 3 + intConc C rL (n + 1) := by
    have hsepQ : 1 ≤ dist u (intApex C rL (n + 1)) := M.hX huX (intApex_mem hB.2.2) hu_qL
    rw [hrep, hq_L, hqLL] at hsepQ
    have hle := apex_neighbor_le_alphaL (p := pL) (α_L := θL + 2 * Real.pi / 3)
      (α_R := θ + Real.pi / 3) (b := θ + a) (by linarith) (by linarith) (by linarith)
      (by linarith) hsepQ
    linarith
  -- lower bound `2π/3 - ba` from the corner vertex `p_b`
  have hu_pB : u ≠ pB := fun hEq => hpBqA (by rw [← hEq]; rw [dist_comm]; exact hdu)
  have hlo : 2 * Real.pi / 3 - ba ≤ a := by
    have hsepB : 1 ≤ dist u pB := M.hX huX (C.mem_X _) hu_pB
    rw [hrep, hq_R, hpB'] at hsepB
    have hge := apex_neighbor_ge_alphaR (p := pA) (α_L := θ + 2 * Real.pi / 3)
      (α_R := θ + 2 * Real.pi / 3 - ba) (a := θ + a) (by linarith) (by linarith) (by linarith)
      (by linarith) hsepB
    linarith
  -- the `M1` bound from the opposite corner apex `q_b`
  have hw_ge : 1 ≤ dist (qInt pL pA + uVec (θ + a)) (qInt pB pN) := by
    rw [← hq_def, ← hqB_def, ← hrep]
    exact M.hX huX (by rw [← hqB_eq]; exact h.apexR_mem) hu_qB
  have hm1 := outer_m1_w1_angle_ge_all he2 he3 he4 hba hba_hi hdm0 hdm ha0 hlo
    (by rw [← hq_def, ← hqB_def]; exact hqsep) hw_ge
  exact ⟨a, hrep, ha0, hapi, hm1.1, hup, hm1.2⟩

/-- The left corner apex has a left-leaning upper neighbor once it has two upper neighbors:
local angle `a₁ ≥ 2π/3 - dm1` (and `a₁ ≥ 4π/3 - ba - dm1` when `ba ≤ 2π/3`). -/
theorem cornerUpperL_left_extreme {rL r : Fin (numIntervals C)} {n : ℕ}
    (hr : cycNext (numIntervals_pos C) rL = r) (h : M1Corner C r) (hlenL : intLen C rL = n + 3)
    (hB : CleanAt C rL (n + 1)) (hdm : m1Delta C r ≤ Real.pi / 3)
    (h2 : 2 ≤ (cornerUpperL C rL n).card) :
    ∃ t ∈ cornerUpperL C rL n, ∃ a₁ : ℝ,
      t = intApex C rL (n + 2) + uVec (walkAngle C (deg3Idx C rL) (n + 2) + a₁) ∧
      2 * Real.pi / 3 - m1Delta C r ≤ a₁ ∧ a₁ ≤ 2 * Real.pi / 3 + intConc C rL (n + 1) ∧
      (m1AlphaOut C r ≤ 2 * Real.pi / 3 →
        4 * Real.pi / 3 - m1AlphaOut C r - m1Delta C r ≤ a₁) := by
  have hpi := Real.pi_pos
  obtain ⟨x, y, hx, hy, hxy⟩ := Finset.one_lt_card_iff.mp h2
  obtain ⟨a, hxr, ha0, haπ, ha_lo, ha_hi, ha_n⟩ := cornerUpperL_sector hr h hlenL hB hdm x hx
  obtain ⟨b, hyr, hb0, hbπ, hb_lo, hb_hi, hb_n⟩ := cornerUpperL_sector hr h hlenL hB hdm y hy
  have hd : 1 ≤ dist x y := M.hX (cornerUpperL_mem_X hx) (cornerUpperL_mem_X hy) hxy
  rcases lt_trichotomy a b with hlt | heq | hgt
  · have hs := upper_angle_sep_pi_div_three (q := intApex C rL (n + 2))
      (θ := walkAngle C (deg3Idx C rL) (n + 2)) hlt (by linarith)
      (by rw [← hxr, ← hyr]; exact hd)
    exact ⟨y, hy, b, hyr, by linarith, hb_hi, fun hh => by linarith [ha_n hh]⟩
  · exact absurd (by rw [hxr, hyr, heq]) hxy
  · have hs := upper_angle_sep_pi_div_three (q := intApex C rL (n + 2))
      (θ := walkAngle C (deg3Idx C rL) (n + 2)) hgt (by linarith)
      (by rw [← hxr, ← hyr, dist_comm]; exact hd)
    exact ⟨x, hx, a, hxr, by linarith, ha_hi, fun hh => by linarith [hb_n hh]⟩

/-- **Free left corner pair:** the two last interior vertices `n + 1`, `n + 2` of the left flank
`rL` (`intLen C rL = n + 3`) are degree-4 tri-tri, the inner apex `q_{a-2}` and the corner apex
`q_{a-1}` each have `≥ 2` upper unit neighbors, and they share none (unmerged columns). -/
def M1FreeL (C : OuterBoundary M.X) (rL : Fin (numIntervals C)) (n : ℕ) : Prop :=
  CleanAt C rL n ∧ CleanAt C rL (n + 1) ∧
  2 ≤ (apexUpper C rL n).card ∧ 2 ≤ (cornerUpperL C rL n).card ∧
  Disjoint (apexUpper C rL n) (cornerUpperL C rL n)

/-- **Left `M1` free-corner laws on `C` (lifts of `F_all`, `F_105` and the phase-shift law):**
with `tL2 = intConc C rL n`, `tL1 = intConc C rL (n + 1)`,
* `arccos (5/6) ≤ dm1 + tL2 + tL1` for EVERY corner shape (`F_all > 33.5°`),
* `π/3 ≤ dm1 + 2 tL1 + tL2`,
* if `ba ≤ 7π/12` (`105°`): `7π/30 = 42° ≤ dm1 + tL2 + tL1` (`F_105`) and
  `5π/12 = 75° ≤ dm1 + 2 tL1 + tL2`. -/
theorem m1_left_free_bounds {rL r : Fin (numIntervals C)} {n : ℕ}
    (hr : cycNext (numIntervals_pos C) rL = r) (h : M1Corner C r) (hlenL : intLen C rL = n + 3)
    (hdm : m1Delta C r ≤ Real.pi / 3) (hF : M1FreeL C rL n) :
    Real.arccos (5 / 6) ≤ m1Delta C r + (intConc C rL n + intConc C rL (n + 1)) ∧
    Real.pi / 3 ≤ m1Delta C r + 2 * intConc C rL (n + 1) + intConc C rL n ∧
    (m1AlphaOut C r ≤ 7 * Real.pi / 12 →
      7 * Real.pi / 30 ≤ m1Delta C r + (intConc C rL n + intConc C rL (n + 1)) ∧
      5 * Real.pi / 12 ≤ m1Delta C r + 2 * intConc C rL (n + 1) + intConc C rL n) := by
  obtain ⟨hA, hB, h2L, h2R, hdisj⟩ := hF
  have hpi := Real.pi_pos
  have hdm0 := h.delta_nonneg
  obtain ⟨s, hs, -, -, a₀, -, hsr, -, ⟨ha₀_lo, ha₀_hi⟩, -⟩ := apexUpper_two_extremes hA hB h2L
  obtain ⟨t, ht, a₁, htr, ha₁_lo, ha₁_hi, ha₁_n⟩ :=
    cornerUpperL_left_extreme hr h hlenL hB hdm h2R
  have hst : s ≠ t := fun hEq => Finset.disjoint_left.mp hdisj hs (hEq ▸ ht)
  have hτ0 := cleanAt_conc_nonneg hA
  have hτ1 := cleanAt_conc_nonneg hB
  have hτ1' := intConc_le_two_pi_div_three C rL (n + 1)
  have hcM := intConc_eq_walkAngle_sub C rL (n + 1)
  have heL := edge_uVec_eq C (deg3Idx C rL) (n + 1)
  have heR := edge_uVec_eq C (deg3Idx C rL) (n + 2)
  have hθ : walkAngle C (deg3Idx C rL) (n + 2) =
      walkAngle C (deg3Idx C rL) (n + 1) - intConc C rL (n + 1) := by rw [hcM]; ring
  have hd : 1 ≤ dist s t := M.hX (apexUpper_mem_X hs) (cornerUpperL_mem_X ht) hst
  rw [hsr, htr, hθ] at hd
  rw [hθ] at heR
  have hall := outer_free_tri4_arccos heL heR hτ0 hτ1 hdm0 ha₀_lo ha₀_hi ha₁_lo ha₁_hi hd
  have hps := outer_phase_shift_unmerged heL heR hτ1 hτ1' ha₀_lo ha₁_hi hd
  refine ⟨by linarith, by linarith, fun h105 => ?_⟩
  have ha₁_n' := ha₁_n (by linarith)
  have hd' := hd
  rw [show walkAngle C (deg3Idx C rL) (n + 1) - intConc C rL (n + 1) + a₁ =
    walkAngle C (deg3Idx C rL) (n + 1) + (a₁ - intConc C rL (n + 1)) by ring] at hd'
  have h420 := outer_m1_q_ext2_ge_420 (b := a₁ - intConc C rL (n + 1)) heL heR hdm0 hτ1 hτ0
    ha₀_lo ha₀_hi (by linarith) (by linarith) hd'
  exact ⟨by linarith, by linarith⟩

/-- **Left `M1` `1τ` laws on `C` (lifts of `B_all`, `B_105`):** a free corner pair preceded by a
free pair two vertices to the left (`FreePairAt C rL k`, `intLen C rL = k + 5`) gives, on the four
last interior concavities `t4 = intConc k, …, t1 = intConc (k + 3)`,
* `π/3 = 60° ≤ dm1 + t1 + t2 + t3 + t4` for EVERY corner shape (`B_all ≥ 59.5°`),
* `3π/8 = 67.5° ≤ dm1 + t1 + t2 + t3 + t4` if `ba ≤ 7π/12` (`B_105 ≥ 67.2°`,
  `GeomPentagon.m1_1tau_bb_le_105_ge_675`),
* `arccos (5/6) ≤ t2 + t3 + t4` (the flank's own reserved free-pair credit). -/
theorem m1_left_oneTau_bounds {rL r : Fin (numIntervals C)} {k : ℕ}
    (hr : cycNext (numIntervals_pos C) rL = r) (h : M1Corner C r) (hlenL : intLen C rL = k + 5)
    (hdm : m1Delta C r ≤ Real.pi / 3) (hF : M1FreeL C rL (k + 2)) (hP : FreePairAt C rL k) :
    Real.pi / 3 ≤ m1Delta C r +
      (intConc C rL k + intConc C rL (k + 1) + intConc C rL (k + 2) + intConc C rL (k + 3)) ∧
    (m1AlphaOut C r ≤ 7 * Real.pi / 12 → 3 * Real.pi / 8 ≤ m1Delta C r +
      (intConc C rL k + intConc C rL (k + 1) + intConc C rL (k + 2) + intConc C rL (k + 3))) ∧
    Real.arccos (5 / 6) ≤ intConc C rL k + intConc C rL (k + 1) + intConc C rL (k + 2) := by
  obtain ⟨hA0, hA1, hA2, h2a, h2b, hdj⟩ := hP
  obtain ⟨harc, hhalf⟩ := freePair_conc_ge hA0 hA1 hA2 h2a h2b hdj
  have hdm0 := h.delta_nonneg
  have h0 := cleanAt_conc_nonneg hA0
  have h3 : 0 ≤ intConc C rL (k + 3) := cleanAt_conc_nonneg hF.2.1
  obtain ⟨-, hps, h105⟩ := m1_left_free_bounds hr h (n := k + 2) (by omega) hdm hF
  have hps' : Real.pi / 3 ≤ m1Delta C r + 2 * intConc C rL (k + 3) + intConc C rL (k + 2) := hps
  refine ⟨by linarith, fun hba => ?_, harc⟩
  have h75 : 5 * Real.pi / 12 ≤ m1Delta C r + 2 * intConc C rL (k + 3) + intConc C rL (k + 2) :=
    (h105 hba).2
  exact m1_1tau_bb_le_105_ge_675 hdm0 h3 (cleanAt_conc_nonneg hA2) (cleanAt_conc_nonneg hA1) h0
    (by linarith) (by linarith) |> fun hh => by linarith

/-! ### 1.3 The right corner apex column (frame of the `M1` interval itself) -/

/-- Heading of the boundary edge ENTERING vertex `i`: there is `θ₀` with
`v i - v (prev i) = uVec θ₀` and `v (next i) - v i = uVec (θ₀ + (π - polyAngle i))`. -/
lemma prev_edge_uVec (C : OuterBoundary M.X) (i : Fin C.poly.verts.length) :
    ∃ θ₀ : ℝ, C.poly.v i - C.poly.v (C.poly.prev i) = uVec θ₀ ∧
      C.poly.v (C.poly.next i) - C.poly.v i = uVec (θ₀ + (Real.pi - C.poly.polyAngle i)) := by
  have s0 := shiftVert_zero C (C.poly.prev i)
  have s1 : shiftVert C (C.poly.prev i) 1 = i := by
    have h := shiftVert_next C (C.poly.prev i) 0
    rw [s0, C.poly.next_prev] at h; exact h.symm
  have s2 : shiftVert C (C.poly.prev i) 2 = C.poly.next i := by
    have h := shiftVert_next C (C.poly.prev i) 1
    rw [s1] at h; exact h.symm
  refine ⟨walkAngle C (C.poly.prev i) 0, ?_, ?_⟩
  · have h := edge_uVec_eq C (C.poly.prev i) 0
    rw [show shiftVert C (C.poly.prev i) (0 + 1) = i from s1, s0] at h
    exact h
  · have h := edge_uVec_eq C (C.poly.prev i) 1
    rw [show shiftVert C (C.poly.prev i) (1 + 1) = C.poly.next i from s2, s1] at h
    have hw := walkAngle_succ C (C.poly.prev i) 0
    rw [show shiftVert C (C.poly.prev i) (0 + 1) = i from s1] at hw
    have hw' : walkAngle C (C.poly.prev i) 1 =
        walkAngle C (C.poly.prev i) 0 + (Real.pi - C.poly.polyAngle i) := hw
    rw [h, hw']

/-- Walk-frame bookkeeping of an `M1` corner `r` in its OWN frame (`φ = walkAngle 1` is the heading
of the edge `p_b → p_{b+1}`): `p_b = intVert C r 1`, `p_{b+1} = intVert C r 2`, the corner edge
heads at `φ - 2π/3 + bb`, and the edge entering `p_a` heads at `φ - π/3 + dm1`. -/
theorem m1_right_frame {r : Fin (numIntervals C)} (h : M1Corner C r) :
    intVert C r 1 = deg3Idx C (cycNext (numIntervals_pos C) r) ∧
    C.poly.next (deg3Idx C (cycNext (numIntervals_pos C) r)) = intVert C r 2 ∧
    C.poly.v (intVert C r 1) - C.poly.v (deg3Idx C r) =
      uVec (walkAngle C (deg3Idx C r) 1 - 2 * Real.pi / 3 + m1BetaIn C r) ∧
    C.poly.v (deg3Idx C r) - C.poly.v (C.poly.prev (deg3Idx C r)) =
      uVec (walkAngle C (deg3Idx C r) 1 - Real.pi / 3 + m1Delta C r) := by
  obtain ⟨hnext, -, -, -, hpa, hpb, -, -, -⟩ := h.geom
  have e1 : intVert C r 1 = deg3Idx C (cycNext (numIntervals_pos C) r) := by
    have h1 := intVert_last C r
    rw [h.hlen] at h1; exact h1
  have e2 : C.poly.next (deg3Idx C (cycNext (numIntervals_pos C) r)) = intVert C r 2 := by
    rw [← e1]; exact intVert_next C r 1
  have hw := walkAngle_succ C (deg3Idx C r) 0
  rw [show shiftVert C (deg3Idx C r) (0 + 1) = deg3Idx C (cycNext (numIntervals_pos C) r) from e1,
    hpb] at hw
  have w0 : walkAngle C (deg3Idx C r) 0 =
      walkAngle C (deg3Idx C r) 1 - 2 * Real.pi / 3 + m1BetaIn C r := by
    have hw' : walkAngle C (deg3Idx C r) 1 = walkAngle C (deg3Idx C r) 0 +
        (Real.pi - (Real.pi / 3 + m1BetaIn C r)) := hw
    rw [hw']; ring
  have he0 : C.poly.v (intVert C r 1) - C.poly.v (deg3Idx C r) =
      uVec (walkAngle C (deg3Idx C r) 0) := by
    have h0 := edge_uVec_eq C (deg3Idx C r) 0
    rw [shiftVert_zero] at h0
    exact h0
  obtain ⟨θ₀, hp0, hp1⟩ := prev_edge_uVec C (deg3Idx C r)
  rw [hnext, hpa, ← e1, he0] at hp1
  have hu : uVec θ₀ = uVec (walkAngle C (deg3Idx C r) 0 + m1AlphaOut C r - 2 * Real.pi / 3) := by
    have h1 : uVec θ₀ = rotVec (m1AlphaOut C r - 2 * Real.pi / 3)
        (uVec (θ₀ + (Real.pi - (Real.pi / 3 + m1AlphaOut C r)))) := by
      rw [rotVec_uVec]; congr 1; ring
    rw [h1, ← hp1, rotVec_uVec]; congr 1; ring
  refine ⟨e1, e2, by rw [he0, w0], ?_⟩
  rw [hp0, hu, w0]; congr 1; unfold m1Delta; ring

/-- Upper unit neighbors of the right corner apex `q_b = intApex C r 1` of the `M1` interval `r`:
all unit neighbors other than its base vertices, the flanking apex `q_{b+1}`, and the opposite
corner apex `q_{a-1} = m1ApexL C r`. -/
noncomputable def cornerUpperR (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : Finset Plane :=
  (apexUpper C r 0).erase (m1ApexL C r)

lemma cornerUpperR_mem_X {r : Fin (numIntervals C)} {u : Plane}
    (hu : u ∈ cornerUpperR C r) : u ∈ M.X :=
  apexUpper_mem_X (Finset.mem_erase.mp hu).2

/-- **Right corner sector law on `C`:** EVERY upper unit neighbor `u` of the right corner apex of
an `M1` corner with `dm1 ≤ π/3` is `u = q_b + uVec (walkAngle 1 + γ)` with
**`π/3 - intConc C r 1 ≤ γ ≤ 2π/3 + dm1`**, sharpened to `γ ≤ bb + dm1` when `bb ≤ 2π/3`. -/
theorem cornerUpperR_sector {r : Fin (numIntervals C)} (h : M1Corner C r)
    (hB : CleanAt C r 1) (hdm : m1Delta C r ≤ Real.pi / 3) :
    ∀ u ∈ cornerUpperR C r, ∃ γ : ℝ,
      u = intApex C r 1 + uVec (walkAngle C (deg3Idx C r) 1 + γ) ∧
      0 ≤ γ ∧ γ ≤ Real.pi ∧
      Real.pi / 3 - intConc C r 1 ≤ γ ∧ γ ≤ 2 * Real.pi / 3 + m1Delta C r ∧
      (m1BetaIn C r ≤ 2 * Real.pi / 3 → γ ≤ m1BetaIn C r + m1Delta C r) := by
  intro u hu
  have hpi := Real.pi_pos
  obtain ⟨e1, e2, he0, hem⟩ := m1_right_frame h
  obtain ⟨-, -, hbb, hdm0, -, -, -, hpAqB, -⟩ := h.geom
  have hbb_hi := h.beta_le
  have hqsep := h.apex_sep
  have hqB_eq : m1ApexR C r = intApex C r 1 := by
    unfold m1ApexR intApex; rw [e2, ← e1]
  rw [hqB_eq] at hqsep hpAqB
  obtain ⟨hu_qA, hu_up⟩ := Finset.mem_erase.mp hu
  obtain ⟨hunb, hunot⟩ := Finset.mem_sdiff.mp hu_up
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hunot
  obtain ⟨hu_pB, hu_pN, -, hu_qR⟩ := hunot
  obtain ⟨huX, hdu⟩ := Finset.mem_filter.mp hunb
  have hτ0 := cleanAt_conc_nonneg hB
  have hτ1 := intConc_le_two_pi_div_three C r 1
  have hc : intConc C r 1 = walkAngle C (deg3Idx C r) 1 - walkAngle C (deg3Idx C r) 2 :=
    intConc_eq_walkAngle_sub C r 1
  have he1 : C.poly.v (intVert C r 2) - C.poly.v (intVert C r 1) =
      uVec (walkAngle C (deg3Idx C r) 1) := edge_uVec_eq C (deg3Idx C r) 1
  have he2 : C.poly.v (intVert C r 3) - C.poly.v (intVert C r 2) =
      uVec (walkAngle C (deg3Idx C r) 2) := edge_uVec_eq C (deg3Idx C r) 2
  set φ := walkAngle C (deg3Idx C r) 1 with hφ
  set φR := walkAngle C (deg3Idx C r) 2 with hφR
  set pPrev := C.poly.v (C.poly.prev (deg3Idx C r)) with hpPrev
  set pA := C.poly.v (deg3Idx C r) with hpA
  set pB := C.poly.v (intVert C r 1) with hpB
  set pN := C.poly.v (intVert C r 2) with hpN
  set pNN := C.poly.v (intVert C r 3) with hpNN
  set bb := m1BetaIn C r with hbb_def
  set dm1 := m1Delta C r with hdm_def
  have hq_def : intApex C r 1 = qInt pB pN := rfl
  have hqR_def : intApex C r 2 = qInt pN pNN := rfl
  have hqA_def : m1ApexL C r = qInt pPrev pA := rfl
  set q := intApex C r 1 with hq
  have hq_R : q = pN + uVec (φ + 2 * Real.pi / 3) := by
    rw [hq_def]; exact qInt_eq_add_uVec_right he1
  have hq_L : q = pB + uVec (φ + Real.pi / 3) := by
    rw [hq_def]; exact qInt_eq_add_uVec_left he1
  have hqRR : intApex C r 2 = pN + uVec (φR + Real.pi / 3) := by
    rw [hqR_def]; exact qInt_eq_add_uVec_left he2
  obtain ⟨hpBrep, hpNrep⟩ := base_eq_apex_add_uVec he1
  rw [← hq_def] at hpBrep hpNrep
  have hpA' : pA = pB + uVec (φ + Real.pi / 3 + bb) := by
    have hx : φ + Real.pi / 3 + bb = (φ - 2 * Real.pi / 3 + bb) + Real.pi := by ring
    rw [hx, uVec_shift_pi, ← he0]; abel
  obtain ⟨a, ha_lo, ha_hi, hrep⟩ := exists_local_uVec_angle φ hdu
  have hpN' : pN = q + uVec (φ + -(Real.pi / 3)) := by rw [← sub_eq_add_neg]; exact hpNrep
  have hsepN : 1 ≤ dist (q + uVec (φ + a)) (q + uVec (φ + -(Real.pi / 3))) := by
    rw [← hrep, ← hpN']; exact M.hX huX (C.mem_X _) hu_pN
  have hsepB : 1 ≤ dist (q + uVec (φ + a)) (q + uVec (φ + 4 * Real.pi / 3)) := by
    rw [← hrep, ← hpBrep]; exact M.hX huX (C.mem_X _) hu_pB
  have ha0 : 0 ≤ a := by
    rcases lt_trichotomy a (-(Real.pi / 3)) with hlt | heq | hgt
    · have hsep := upper_angle_sep_pi_div_three (q := q) (θ := φ) hlt (by linarith) hsepN
      linarith
    · exact absurd (by rw [hrep, hpN', heq]) hu_pN
    · have hsep := upper_angle_sep_pi_div_three (q := q) (θ := φ) hgt (by linarith)
        (by rw [dist_comm]; exact hsepN)
      linarith
  have hapi : a ≤ Real.pi := by
    rcases lt_trichotomy a (4 * Real.pi / 3) with hlt | heq | hgt
    · have hsep := upper_angle_sep_pi_div_three (q := q) (θ := φ) hlt (by linarith) hsepB
      linarith
    · exact absurd (by rw [hrep, hpBrep, heq]) hu_pB
    · have hsep := upper_angle_sep_pi_div_three (q := q) (θ := φ) hgt (by linarith)
        (by rw [dist_comm]; exact hsepB)
      linarith
  -- lower bound from the flanking apex `q_{b+1}`
  have hlo : Real.pi / 3 - intConc C r 1 ≤ a := by
    have hsepQ : 1 ≤ dist u (intApex C r 2) := M.hX huX (intApex_mem hB.2.1) hu_qR
    rw [hrep, hq_R, hqRR] at hsepQ
    have hge := apex_neighbor_ge_alphaR (p := pN) (α_L := φ + 2 * Real.pi / 3)
      (α_R := φR + Real.pi / 3) (a := φ + a) (by linarith) (by linarith) (by linarith)
      (by linarith) hsepQ
    linarith
  -- upper bound `π/3 + bb` from the corner vertex `p_a`
  have hu_pA : u ≠ pA := fun hEq => hpAqB (by rw [← hEq]; rw [dist_comm]; exact hdu)
  have hup : a ≤ Real.pi / 3 + bb := by
    have hsepA : 1 ≤ dist u pA := M.hX huX (C.mem_X _) hu_pA
    rw [hrep, hq_L, hpA'] at hsepA
    have hle := apex_neighbor_le_alphaL (p := pB) (α_L := φ + Real.pi / 3 + bb)
      (α_R := φ + Real.pi / 3) (b := φ + a) (by linarith) (by linarith) (by linarith)
      (by linarith) hsepA
    linarith
  -- the mirrored `M1` bound from the opposite corner apex `q_{a-1}`
  have hw_ge : 1 ≤ dist (qInt pB pN + uVec (φ + a)) (qInt pPrev pA) := by
    rw [← hq_def, ← hqA_def, ← hrep]
    exact M.hX huX h.apexL_mem hu_qA
  have hm1 := outer_m1_w1_angle_le_all hem he0 he1 hbb hbb_hi hdm0 hdm hapi hup
    (by rw [← hq_def, ← hqA_def, dist_comm]; exact hqsep) hw_ge
  exact ⟨a, hrep, ha0, hapi, hlo, hm1.1, hm1.2⟩

/-- The right corner apex has a right-leaning upper neighbor once it has two upper neighbors:
local angle `γ₀ ≤ π/3 + dm1` (and `γ₀ ≤ bb + dm1 - π/3` when `bb ≤ 2π/3`). -/
theorem cornerUpperR_right_extreme {r : Fin (numIntervals C)} (h : M1Corner C r)
    (hB : CleanAt C r 1) (hdm : m1Delta C r ≤ Real.pi / 3)
    (h2 : 2 ≤ (cornerUpperR C r).card) :
    ∃ s ∈ cornerUpperR C r, ∃ γ₀ : ℝ,
      s = intApex C r 1 + uVec (walkAngle C (deg3Idx C r) 1 + γ₀) ∧
      Real.pi / 3 - intConc C r 1 ≤ γ₀ ∧ γ₀ ≤ Real.pi / 3 + m1Delta C r ∧
      (m1BetaIn C r ≤ 2 * Real.pi / 3 → γ₀ ≤ m1BetaIn C r + m1Delta C r - Real.pi / 3) := by
  have hpi := Real.pi_pos
  obtain ⟨x, y, hx, hy, hxy⟩ := Finset.one_lt_card_iff.mp h2
  obtain ⟨a, hxr, ha0, haπ, ha_lo, ha_hi, ha_n⟩ := cornerUpperR_sector h hB hdm x hx
  obtain ⟨b, hyr, hb0, hbπ, hb_lo, hb_hi, hb_n⟩ := cornerUpperR_sector h hB hdm y hy
  have hd : 1 ≤ dist x y := M.hX (cornerUpperR_mem_X hx) (cornerUpperR_mem_X hy) hxy
  rcases lt_trichotomy a b with hlt | heq | hgt
  · have hs := upper_angle_sep_pi_div_three (q := intApex C r 1)
      (θ := walkAngle C (deg3Idx C r) 1) hlt (by linarith)
      (by rw [← hxr, ← hyr]; exact hd)
    exact ⟨x, hx, a, hxr, ha_lo, by linarith, fun hh => by linarith [hb_n hh]⟩
  · exact absurd (by rw [hxr, hyr, heq]) hxy
  · have hs := upper_angle_sep_pi_div_three (q := intApex C r 1)
      (θ := walkAngle C (deg3Idx C r) 1) hgt (by linarith)
      (by rw [← hxr, ← hyr, dist_comm]; exact hd)
    exact ⟨y, hy, b, hyr, hb_lo, by linarith, fun hh => by linarith [ha_n hh]⟩

/-- **Free right corner pair** (frame of the `M1` interval `r`): the two first interior vertices of
the right flank (`intVert C r 2`, `intVert C r 3`) are degree-4 tri-tri, the corner apex `q_b` and
the inner apex `q_{b+1}` each have `≥ 2` upper unit neighbors, and they share none. -/
def M1FreeR (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : Prop :=
  CleanAt C r 1 ∧ CleanAt C r 2 ∧
  2 ≤ (cornerUpperR C r).card ∧ 2 ≤ (apexUpper C r 1).card ∧
  Disjoint (cornerUpperR C r) (apexUpper C r 1)

/-- **Right `M1` free-corner laws on `C`** (mirror of `m1_left_free_bounds`): with
`tR1 = intConc C r 1`, `tR2 = intConc C r 2`,
* `arccos (5/6) ≤ dm1 + tR1 + tR2`, `π/3 ≤ dm1 + 2 tR1 + tR2` for EVERY corner shape,
* if `bb ≤ 7π/12`: `7π/30 ≤ dm1 + tR1 + tR2` and `5π/12 ≤ dm1 + 2 tR1 + tR2`. -/
theorem m1_right_free_bounds {r : Fin (numIntervals C)} (h : M1Corner C r)
    (hdm : m1Delta C r ≤ Real.pi / 3) (hF : M1FreeR C r) :
    Real.arccos (5 / 6) ≤ m1Delta C r + (intConc C r 1 + intConc C r 2) ∧
    Real.pi / 3 ≤ m1Delta C r + 2 * intConc C r 1 + intConc C r 2 ∧
    (m1BetaIn C r ≤ 7 * Real.pi / 12 →
      7 * Real.pi / 30 ≤ m1Delta C r + (intConc C r 1 + intConc C r 2) ∧
      5 * Real.pi / 12 ≤ m1Delta C r + 2 * intConc C r 1 + intConc C r 2) := by
  obtain ⟨hA, hB, h2L, h2R, hdisj⟩ := hF
  have hpi := Real.pi_pos
  have hdm0 := h.delta_nonneg
  obtain ⟨s, hs, γ₀, hsr, hγ_lo, hγ_hi, hγ_n⟩ := cornerUpperR_right_extreme h hA hdm h2L
  obtain ⟨-, -, t, ht, -, a₁, -, htr, -, ⟨ha₁_lo, ha₁_hi⟩⟩ := apexUpper_two_extremes hA hB h2R
  have hst : s ≠ t := fun hEq => Finset.disjoint_left.mp hdisj hs (hEq ▸ ht)
  have hτ1 := cleanAt_conc_nonneg hA
  have hτ2 := cleanAt_conc_nonneg hB
  have hτ1' := intConc_le_two_pi_div_three C r 1
  have hcM := intConc_eq_walkAngle_sub C r 1
  have heL := edge_uVec_eq C (deg3Idx C r) 1
  have heR := edge_uVec_eq C (deg3Idx C r) 2
  have hθ : walkAngle C (deg3Idx C r) 2 = walkAngle C (deg3Idx C r) 1 - intConc C r 1 := by
    rw [hcM]; ring
  have hd : 1 ≤ dist s t := M.hX (cornerUpperR_mem_X hs) (apexUpper_mem_X ht) hst
  rw [hsr, htr, hθ] at hd
  rw [hθ] at heR
  have hall := outer_free_tri4_arccos heL heR hdm0 hτ1 hτ2 hγ_lo hγ_hi ha₁_lo ha₁_hi hd
  have hps := outer_phase_shift_unmerged heL heR hτ1 hτ1' hγ_lo ha₁_hi hd
  refine ⟨by linarith, by linarith, fun h105 => ?_⟩
  have hγ_n' := hγ_n (by linarith)
  have h420 := outer_m1_q_ext2_ge_420_mirror heL heR hdm0 hτ1 hτ2 hγ_lo (by linarith)
    ha₁_lo ha₁_hi hd
  exact ⟨by linarith, by linarith⟩

/-- **Right `M1` `1τ` laws on `C`** (mirror of `m1_left_oneTau_bounds`): a free corner pair
followed by a free pair two vertices to the right (`FreePairAt C r 2`) gives, on the four first
concavities `t1 = intConc C r 1, …, t4 = intConc C r 4` of the right flank,
`π/3 ≤ dm1 + t1 + t2 + t3 + t4`, `3π/8 ≤ dm1 + t1 + t2 + t3 + t4` if `bb ≤ 7π/12`, and
`arccos (5/6) ≤ t2 + t3 + t4`. -/
theorem m1_right_oneTau_bounds {r : Fin (numIntervals C)} (h : M1Corner C r)
    (hdm : m1Delta C r ≤ Real.pi / 3) (hF : M1FreeR C r) (hP : FreePairAt C r 2) :
    Real.pi / 3 ≤ m1Delta C r +
      (intConc C r 1 + intConc C r 2 + intConc C r 3 + intConc C r 4) ∧
    (m1BetaIn C r ≤ 7 * Real.pi / 12 → 3 * Real.pi / 8 ≤ m1Delta C r +
      (intConc C r 1 + intConc C r 2 + intConc C r 3 + intConc C r 4)) ∧
    Real.arccos (5 / 6) ≤ intConc C r 2 + intConc C r 3 + intConc C r 4 := by
  obtain ⟨hA2, hA3, hA4, h2a, h2b, hdj⟩ := hP
  obtain ⟨harc, hhalf⟩ := freePair_conc_ge hA2 hA3 hA4 h2a h2b hdj
  have hdm0 := h.delta_nonneg
  have h1 : 0 ≤ intConc C r 1 := cleanAt_conc_nonneg hF.1
  have h2 : 0 ≤ intConc C r 2 := cleanAt_conc_nonneg hA2
  have h3 : 0 ≤ intConc C r 3 := cleanAt_conc_nonneg hA3
  have h4 : 0 ≤ intConc C r 4 := cleanAt_conc_nonneg hA4
  obtain ⟨-, hps, h105⟩ := m1_right_free_bounds h hdm hF
  refine ⟨by linarith, fun hbb => ?_, harc⟩
  have h75 := (h105 hbb).2
  linarith

/-! ### 1.4 Transport to the right flank's own frame -/

/-- Past a one-edge interval, the walk continues as the next interval. -/
lemma intVert_succ_of_len_one {r : Fin (numIntervals C)} (hlen : intLen C r = 1) (j : ℕ) :
    intVert C r (j + 1) = intVert C (cycNext (numIntervals_pos C) r) j := by
  have e1 : intVert C r 1 = deg3Idx C (cycNext (numIntervals_pos C) r) := by
    have h1 := intVert_last C r
    rw [hlen] at h1; exact h1
  have h2 : shiftVert C (shiftVert C (deg3Idx C r) 1) j = shiftVert C (deg3Idx C r) (1 + j) :=
    shiftVert_add C (deg3Idx C r) 1 j
  rw [show shiftVert C (deg3Idx C r) 1 = deg3Idx C (cycNext (numIntervals_pos C) r) from e1] at h2
  rw [Nat.add_comm j 1]
  exact h2.symm

lemma cleanAt_succ_of_len_one {r : Fin (numIntervals C)} (hlen : intLen C r = 1) (m : ℕ) :
    CleanAt C r (m + 1) ↔ CleanAt C (cycNext (numIntervals_pos C) r) m := by
  unfold CleanAt
  rw [intVert_succ_of_len_one hlen (m + 1), intVert_succ_of_len_one hlen m]

lemma intConc_succ_of_len_one {r : Fin (numIntervals C)} (hlen : intLen C r = 1) (m : ℕ) :
    intConc C r (m + 1) = intConc C (cycNext (numIntervals_pos C) r) m := by
  unfold intConc
  rw [intVert_succ_of_len_one hlen (m + 1)]

/-! ### 1.5 Side kinds, exact v6 edge credits, and the two-sided slack split -/

/-- Flank kinds adjacent to an `M1` corner in the v6 taxonomy (`m1_0`, `m1_brk`, `m1_1tau`). -/
inductive M1Side
  | none
  | free
  | oneTau
  deriving DecidableEq, Repr

namespace M1Side

/-- v6 edge credit against `M1_lo` (`m1_0 = 0`, `m1_brk = -290`, `m1_1tau = -210`). -/
def creditLo : M1Side → ℤ
  | none => 0
  | free => 290
  | oneTau => 210

/-- v6 edge credit against `M1_hi` (`m1_0 = 0`, `m1_brk = -140`, `m1_1tau = -60`). -/
def creditHi : M1Side → ℤ
  | none => 0
  | free => 140
  | oneTau => 60

/-- Concavity reserved by the flank node itself (`clean_h1_{L,R}_1tau`: `600 - 335 = 265`). -/
def reserve : M1Side → ℤ
  | none => 0
  | free => 0
  | oneTau => 335

/-- Number of flank vertices whose concavity is consumed. -/
def len : M1Side → ℕ
  | none => 0
  | free => 2
  | oneTau => 4

/-- One-sided bound (tenth-degrees) on `dm1 + e` for EVERY corner shape (`F_all`, `B_all`). -/
def allD : M1Side → ℤ
  | none => 0
  | free => 335
  | oneTau => 600

/-- One-sided bound (tenth-degrees) on `dm1 + e` when the adjacent corner angle is `≤ 105°`
(`F_105 = 42.0°`, `B_105 = 67.5°`). -/
def d105 : M1Side → ℤ
  | none => 0
  | free => 420
  | oneTau => 675

end M1Side

/-- Left side of an `M1` corner realized by the graph: kind `k` on the left flank `rL` with total
consumed concavity `e`. -/
def M1LeftSide (C : OuterBoundary M.X) (rL : Fin (numIntervals C)) : M1Side → ℝ → Prop
  | .none, e => e = 0
  | .free, e => ∃ n, intLen C rL = n + 3 ∧ M1FreeL C rL n ∧
      e = intConc C rL n + intConc C rL (n + 1)
  | .oneTau, e => ∃ k, intLen C rL = k + 5 ∧ M1FreeL C rL (k + 2) ∧ FreePairAt C rL k ∧
      e = intConc C rL k + intConc C rL (k + 1) + intConc C rL (k + 2) + intConc C rL (k + 3)

/-- Right side of an `M1` corner `r` realized by the graph (frame of `r`; the right flank's own
interior index `j` is `j + 1` here, see `intConc_succ_of_len_one`). -/
def M1RightSide (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : M1Side → ℝ → Prop
  | .none, e => e = 0
  | .free, e => M1FreeR C r ∧ e = intConc C r 1 + intConc C r 2
  | .oneTau, e => M1FreeR C r ∧ FreePairAt C r 2 ∧
      e = intConc C r 1 + intConc C r 2 + intConc C r 3 + intConc C r 4

/-- One-sided tenth-degree bounds of a realized left side. -/
theorem M1LeftSide.bounds {rL r : Fin (numIntervals C)} {k : M1Side} {e : ℝ}
    (hr : cycNext (numIntervals_pos C) rL = r) (h : M1Corner C r)
    (hdm : m1Delta C r ≤ Real.pi / 3) (hs : M1LeftSide C rL k e) :
    0 ≤ e ∧ (k.reserve : ℝ) * ddeg ≤ e ∧ (k.allD : ℝ) * ddeg ≤ m1Delta C r + e ∧
    (m1AlphaOut C r ≤ 7 * Real.pi / 12 → (k.d105 : ℝ) * ddeg ≤ m1Delta C r + e) := by
  have hdm0 := h.delta_nonneg
  have h335 := arccos_five_sixths_gt_335_ddeg
  have h600 := pi_div_three_eq_ddeg
  have h420 : 7 * Real.pi / 30 = (420 : ℝ) * ddeg := by unfold ddeg; ring
  have h675 : 3 * Real.pi / 8 = (675 : ℝ) * ddeg := by unfold ddeg; ring
  cases k with
  | none =>
    have he : e = 0 := hs
    subst he
    simp only [M1Side.reserve, M1Side.allD, M1Side.d105]
    push_cast
    exact ⟨le_refl _, by linarith, by linarith, fun _ => by linarith⟩
  | free =>
    obtain ⟨n, hlen, hF, rfl⟩ := hs
    obtain ⟨h1, -, h3⟩ := m1_left_free_bounds hr h hlen hdm hF
    have e0 := cleanAt_conc_nonneg hF.1
    have e1 := cleanAt_conc_nonneg hF.2.1
    simp only [M1Side.reserve, M1Side.allD, M1Side.d105]
    push_cast
    exact ⟨by linarith, by linarith, by linarith, fun hb => by linarith [(h3 hb).1]⟩
  | oneTau =>
    obtain ⟨k, hlen, hF, hP, rfl⟩ := hs
    obtain ⟨h1, h2, h3⟩ := m1_left_oneTau_bounds hr h hlen hdm hF hP
    have e3 : 0 ≤ intConc C rL (k + 3) := cleanAt_conc_nonneg hF.2.1
    simp only [M1Side.reserve, M1Side.allD, M1Side.d105]
    push_cast
    exact ⟨by linarith, by linarith, by linarith, fun hb => by linarith [h2 hb]⟩

/-- One-sided tenth-degree bounds of a realized right side. -/
theorem M1RightSide.bounds {r : Fin (numIntervals C)} {k : M1Side} {e : ℝ}
    (h : M1Corner C r) (hdm : m1Delta C r ≤ Real.pi / 3) (hs : M1RightSide C r k e) :
    0 ≤ e ∧ (k.reserve : ℝ) * ddeg ≤ e ∧ (k.allD : ℝ) * ddeg ≤ m1Delta C r + e ∧
    (m1BetaIn C r ≤ 7 * Real.pi / 12 → (k.d105 : ℝ) * ddeg ≤ m1Delta C r + e) := by
  have hdm0 := h.delta_nonneg
  have h335 := arccos_five_sixths_gt_335_ddeg
  have h600 := pi_div_three_eq_ddeg
  have h420 : 7 * Real.pi / 30 = (420 : ℝ) * ddeg := by unfold ddeg; ring
  have h675 : 3 * Real.pi / 8 = (675 : ℝ) * ddeg := by unfold ddeg; ring
  cases k with
  | none =>
    have he : e = 0 := hs
    subst he
    simp only [M1Side.reserve, M1Side.allD, M1Side.d105]
    push_cast
    exact ⟨le_refl _, by linarith, by linarith, fun _ => by linarith⟩
  | free =>
    obtain ⟨hF, rfl⟩ := hs
    obtain ⟨h1, -, h3⟩ := m1_right_free_bounds h hdm hF
    have e0 := cleanAt_conc_nonneg hF.1
    have e1 := cleanAt_conc_nonneg hF.2.1
    simp only [M1Side.reserve, M1Side.allD, M1Side.d105]
    push_cast
    exact ⟨by linarith, by linarith, by linarith, fun hb => by linarith [(h3 hb).1]⟩
  | oneTau =>
    obtain ⟨hF, hP, rfl⟩ := hs
    obtain ⟨h1, h2, h3⟩ := m1_right_oneTau_bounds h hdm hF hP
    have e1 := cleanAt_conc_nonneg hF.1
    simp only [M1Side.reserve, M1Side.allD, M1Side.d105]
    push_cast
    exact ⟨by linarith, by linarith, by linarith, fun hb => by linarith [h2 hb]⟩

/-- **Abstract two-sided `M1` slack split (integer tenth-degree tables):** one-sided bounds
`aL, aR`, a pigeonhole alternative `fL` / `fR`, and the three numeric table conditions give
non-negative slacks `slL, slR` realizing the node weight `-cM` and both edge credits `cL`, `cR`
with ZERO double counting (`slL + slR ≤ dm1 - cM`). -/
theorem m1_split_core {dm1 eL eR : ℝ} {cM dmax cL aL fL cR aR fR : ℤ}
    (hcM : (cM : ℝ) * ddeg ≤ dm1) (hdmax : dm1 ≤ (dmax : ℝ) * ddeg)
    (hL0 : 0 ≤ eL) (hR0 : 0 ≤ eR)
    (hLa : (aL : ℝ) * ddeg ≤ dm1 + eL) (hRa : (aR : ℝ) * ddeg ≤ dm1 + eR)
    (hdich : (fL : ℝ) * ddeg ≤ dm1 + eL ∨ (fR : ℝ) * ddeg ≤ dm1 + eR)
    (n1 : cL = 0 ∨ cM + cL ≤ aL) (n2 : cR = 0 ∨ cM + cR ≤ aR)
    (n3 : cL = 0 ∨ cR = 0 ∨
      (cM + cL + cR + dmax ≤ fL + aR ∧ cM + cL + cR + dmax ≤ aL + fR)) :
    ∃ slL slR : ℝ, 0 ≤ slL ∧ 0 ≤ slR ∧ -dm1 + slL + slR ≤ -((cM : ℝ) * ddeg) ∧
      (cL : ℝ) * ddeg ≤ eL + slL ∧ (cR : ℝ) * ddeg ≤ slR + eR := by
  have hd := ddeg_pos
  have cast_le : ∀ {a b : ℤ}, a ≤ b → (a : ℝ) * ddeg ≤ (b : ℝ) * ddeg := fun hab =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hab) hd.le
  have hL : (cM : ℝ) * ddeg + (cL : ℝ) * ddeg ≤ dm1 + eL := by
    rcases n1 with h0 | h1
    · subst h0; push_cast; linarith
    · have := cast_le h1; push_cast at this; linarith
  have hR : (cM : ℝ) * ddeg + (cR : ℝ) * ddeg ≤ dm1 + eR := by
    rcases n2 with h0 | h1
    · subst h0; push_cast; linarith
    · have := cast_le h1; push_cast at this; linarith
  have hLR : (cM : ℝ) * ddeg + (cL : ℝ) * ddeg + (cR : ℝ) * ddeg ≤ dm1 + eL + eR := by
    rcases n3 with h0 | h0 | ⟨h3, h4⟩
    · subst h0; push_cast; linarith
    · subst h0; push_cast; linarith
    · rcases hdich with hA | hB
      · have := cast_le h3; push_cast at this; linarith
      · have := cast_le h4; push_cast at this; linarith
  exact m1_slack_split_exists hcM hL hR hLR

/-- **Exact `M1_lo` node (`dm1 ≤ 17.0°`, `W = 0`) with its two v6 edge credits:** for ANY realized
side kinds (`m1_0 = 0`, `m1_brk = 290`, `m1_1tau = 210`, the latter on top of the `335` reserved by
the `1τ` flank node) there are slacks `slL, slR ≥ 0` with
`intervalTurn C r + slL + slR ≤ 0 * ddeg` and both edge inequalities, all nine side pairs. -/
theorem m1_lo_edge_credits {rL r : Fin (numIntervals C)}
    (hr : cycNext (numIntervals_pos C) rL = r) (h : M1Corner C r)
    (hdm : m1Delta C r ≤ (170 : ℝ) * ddeg)
    {kL kR : M1Side} {eL eR : ℝ} (hsL : M1LeftSide C rL kL eL) (hsR : M1RightSide C r kR eR) :
    ∃ slL slR : ℝ, 0 ≤ slL ∧ 0 ≤ slR ∧
      intervalTurn C r + slL + slR ≤ ((0 : ℤ) : ℝ) * ddeg ∧
      ((kL.creditLo + kL.reserve : ℤ) : ℝ) * ddeg ≤ eL + slL ∧
      ((kR.creditLo + kR.reserve : ℤ) : ℝ) * ddeg ≤ slR + eR := by
  have hdd := ddeg_pos
  have hdm3 : m1Delta C r ≤ Real.pi / 3 := by rw [pi_div_three_eq_ddeg]; linarith
  have hdm6 : m1Delta C r ≤ Real.pi / 6 := by rw [pi_div_six_eq_ddeg]; linarith
  obtain ⟨hL0, -, hLa, hL5⟩ := hsL.bounds hr h hdm3
  obtain ⟨hR0, -, hRa, hR5⟩ := hsR.bounds h hdm3
  obtain ⟨slL, slR, h1, h2, h3, h4, h5⟩ := m1_split_core (cM := 0) (dmax := 170)
    (cL := kL.creditLo + kL.reserve) (cR := kR.creditLo + kR.reserve)
    (by push_cast; linarith [h.delta_nonneg]) (by push_cast; linarith) hL0 hR0 hLa hRa
    ((h.angle_dichotomy hdm6).imp hL5 hR5)
    (by cases kL <;> decide) (by cases kR <;> decide) (by cases kL <;> cases kR <;> decide)
  refine ⟨slL, slR, h1, h2, ?_, h4, h5⟩
  rw [intervalTurn_eq_neg_m1Delta h.hlen]
  push_cast at h3 ⊢
  linarith

/-- **Exact `M1_hi` node (`17.0° ≤ dm1 ≤ 30.0°`, `W = -170`) with its two v6 edge credits**
(`m1_0 = 0`, `m1_brk = 140`, `m1_1tau = 60`), all nine side pairs. -/
theorem m1_hi_edge_credits {rL r : Fin (numIntervals C)}
    (hr : cycNext (numIntervals_pos C) rL = r) (h : M1Corner C r)
    (hdm_lo : (170 : ℝ) * ddeg ≤ m1Delta C r) (hdm_hi : m1Delta C r ≤ (300 : ℝ) * ddeg)
    {kL kR : M1Side} {eL eR : ℝ} (hsL : M1LeftSide C rL kL eL) (hsR : M1RightSide C r kR eR) :
    ∃ slL slR : ℝ, 0 ≤ slL ∧ 0 ≤ slR ∧
      intervalTurn C r + slL + slR ≤ ((-170 : ℤ) : ℝ) * ddeg ∧
      ((kL.creditHi + kL.reserve : ℤ) : ℝ) * ddeg ≤ eL + slL ∧
      ((kR.creditHi + kR.reserve : ℤ) : ℝ) * ddeg ≤ slR + eR := by
  have hdd := ddeg_pos
  have hdm3 : m1Delta C r ≤ Real.pi / 3 := by rw [pi_div_three_eq_ddeg]; linarith
  have hdm6 : m1Delta C r ≤ Real.pi / 6 := by rw [pi_div_six_eq_ddeg]; linarith
  obtain ⟨hL0, -, hLa, hL5⟩ := hsL.bounds hr h hdm3
  obtain ⟨hR0, -, hRa, hR5⟩ := hsR.bounds h hdm3
  obtain ⟨slL, slR, h1, h2, h3, h4, h5⟩ := m1_split_core (cM := 170) (dmax := 300)
    (cL := kL.creditHi + kL.reserve) (cR := kR.creditHi + kR.reserve)
    (by push_cast; linarith) (by push_cast; linarith) hL0 hR0 hLa hRa
    ((h.angle_dichotomy hdm6).imp hL5 hR5)
    (by cases kL <;> decide) (by cases kR <;> decide) (by cases kL <;> cases kR <;> decide)
  refine ⟨slL, slR, h1, h2, ?_, h4, h5⟩
  rw [intervalTurn_eq_neg_m1Delta h.hlen]
  push_cast at h3 ⊢
  linarith

/-- **Lift of `m1_pigeonhole_all_six` onto `C` (two-sided sums):** for an `M1` corner with
`dm1 ≤ 30°` and ANY realized side kinds,
`min (d105 L + allD R) (allD L + d105 R) * ddeg ≤ (dm1 + eL) + (dm1 + eR)`; i.e. `755` for
`free / free`, `1010` for `free / 1τ`, `1275` for `1τ / 1τ` (vs. the required `750`, `1005`,
`1260`). -/
theorem m1_two_sided_pigeonhole {rL r : Fin (numIntervals C)}
    (hr : cycNext (numIntervals_pos C) rL = r) (h : M1Corner C r)
    (hdm : m1Delta C r ≤ Real.pi / 6)
    {kL kR : M1Side} {eL eR : ℝ} (hsL : M1LeftSide C rL kL eL) (hsR : M1RightSide C r kR eR) :
    ((min (kL.d105 + kR.allD) (kL.allD + kR.d105) : ℤ) : ℝ) * ddeg ≤
      (m1Delta C r + eL) + (m1Delta C r + eR) := by
  have hdd := ddeg_pos
  have hdm3 : m1Delta C r ≤ Real.pi / 3 := by linarith [Real.pi_pos]
  obtain ⟨-, -, hLa, hL5⟩ := hsL.bounds hr h hdm3
  obtain ⟨-, -, hRa, hR5⟩ := hsR.bounds h hdm3
  rcases h.angle_dichotomy hdm with hA | hB
  · have h1 : ((min (kL.d105 + kR.allD) (kL.allD + kR.d105) : ℤ) : ℝ) ≤
        ((kL.d105 + kR.allD : ℤ) : ℝ) := by exact_mod_cast min_le_left _ _
    have h2 := mul_le_mul_of_nonneg_right h1 hdd.le
    have h3 := hL5 hA
    push_cast at h2 ⊢
    linarith
  · have h1 : ((min (kL.d105 + kR.allD) (kL.allD + kR.d105) : ℤ) : ℝ) ≤
        ((kL.allD + kR.d105 : ℤ) : ℝ) := by exact_mod_cast min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 hdd.le
    have h3 := hR5 hB
    push_cast at h2 ⊢
    linarith

/-- Concavity credit carried by a realized left side on the LAST `k.len` interior vertices of the
left flank (feeds `family_turn_add_credits_le` for the flank's own zone inequality). -/
theorem M1LeftSide.exists_concCredit {rL : Fin (numIntervals C)} {k : M1Side} {e : ℝ}
    (hs : M1LeftSide C rL k e) :
    ∃ S : Finset (Fin (intLen C rL - 1)),
      S ⊆ win C rL (intLen C rL - 1 - k.len) k.len ∧ ConcCredit C rL S e := by
  cases k with
  | none =>
    have he : e = 0 := hs
    subst he
    exact ⟨∅, Finset.empty_subset _, ConcCredit.empty⟩
  | free =>
    obtain ⟨n, hlen, hF, rfl⟩ := hs
    refine ⟨win C rL n 2, win_subset (by show intLen C rL - 1 - 2 ≤ n; omega)
      (by show n + 2 ≤ intLen C rL - 1 - 2 + 2; omega),
      concCredit_window (by omega) (fun j h1 h2 => ?_) ?_⟩
    · rcases (by omega : j = n ∨ j = n + 1) with rfl | rfl
      · exact hF.1
      · exact hF.2.1
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
      exact le_refl _
  | oneTau =>
    obtain ⟨k, hlen, hF, hP, rfl⟩ := hs
    refine ⟨win C rL k 4, win_subset (by show intLen C rL - 1 - 4 ≤ k; omega)
      (by show k + 4 ≤ intLen C rL - 1 - 4 + 4; omega),
      concCredit_window (by omega) (fun j h1 h2 => ?_) ?_⟩
    · rcases (by omega : j = k ∨ j = k + 1 ∨ j = k + 2 ∨ j = k + 3) with rfl | rfl | rfl | rfl
      · exact hP.1
      · exact hP.2.1
      · exact hP.2.2.1
      · exact hF.2.1
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
      exact le_refl _

/-- Concavity credit carried by a realized right side on the FIRST `k.len` interior vertices of
the right flank `cycNext r`, in the right flank's OWN frame. -/
theorem M1RightSide.exists_concCredit {r : Fin (numIntervals C)} {k : M1Side} {e : ℝ}
    (hlen1 : intLen C r = 1)
    (hlenR : k.len + 1 ≤ intLen C (cycNext (numIntervals_pos C) r))
    (hs : M1RightSide C r k e) :
    ∃ S : Finset (Fin (intLen C (cycNext (numIntervals_pos C) r) - 1)),
      S ⊆ win C (cycNext (numIntervals_pos C) r) 0 k.len ∧
      ConcCredit C (cycNext (numIntervals_pos C) r) S e := by
  have c1 : intConc C r 1 = intConc C (cycNext (numIntervals_pos C) r) 0 :=
    intConc_succ_of_len_one hlen1 0
  have c2 : intConc C r 2 = intConc C (cycNext (numIntervals_pos C) r) 1 :=
    intConc_succ_of_len_one hlen1 1
  have c3 : intConc C r 3 = intConc C (cycNext (numIntervals_pos C) r) 2 :=
    intConc_succ_of_len_one hlen1 2
  have c4 : intConc C r 4 = intConc C (cycNext (numIntervals_pos C) r) 3 :=
    intConc_succ_of_len_one hlen1 3
  cases k with
  | none =>
    have he : e = 0 := hs
    subst he
    exact ⟨∅, Finset.empty_subset _, ConcCredit.empty⟩
  | free =>
    obtain ⟨hF, rfl⟩ := hs
    have hlenR' : 2 + 1 ≤ intLen C (cycNext (numIntervals_pos C) r) := hlenR
    refine ⟨win C (cycNext (numIntervals_pos C) r) 0 2, Finset.Subset.refl _,
      concCredit_window (by omega) (fun j h1 h2 => ?_) ?_⟩
    · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · exact (cleanAt_succ_of_len_one hlen1 0).mp hF.1
      · exact (cleanAt_succ_of_len_one hlen1 1).mp hF.2.1
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      linarith
  | oneTau =>
    obtain ⟨hF, hP, rfl⟩ := hs
    have hlenR' : 4 + 1 ≤ intLen C (cycNext (numIntervals_pos C) r) := hlenR
    refine ⟨win C (cycNext (numIntervals_pos C) r) 0 4, Finset.Subset.refl _,
      concCredit_window (by omega) (fun j h1 h2 => ?_) ?_⟩
    · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
      · exact (cleanAt_succ_of_len_one hlen1 0).mp hF.1
      · exact (cleanAt_succ_of_len_one hlen1 1).mp hP.1
      · exact (cleanAt_succ_of_len_one hlen1 2).mp hP.2.1
      · exact (cleanAt_succ_of_len_one hlen1 3).mp hP.2.2.1
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      linarith

/-- **Flank node between `M1` corners (zero double counting):** a flank interval `rF` of ANY
structural family carrying disjoint concavity credits `eL` (first vertices, facing the `M1` corner
on its left) and `eR` (last vertices, facing the `M1` corner on its right), of which it reserves
`resL`, `resR` for its own node weight, satisfies
`intervalTurn C rF + (eL - resL) + (eR - resR) ≤ tag.baseW * ddeg - resL - resR`. -/
theorem flank_zone_of_m1_sides {rF : Fin (numIntervals C)} {tag : FamilyTag}
    (hfam : IntervalNodeFamily C rF tag) {SL SR : Finset (Fin (intLen C rF - 1))} {eL eR : ℝ}
    (hL : ConcCredit C rF SL eL) (hR : ConcCredit C rF SR eR) (hd : Disjoint SL SR)
    (resL resR : ℝ) :
    intervalTurn C rF + (eL - resL) + (eR - resR) ≤ (tag.baseW : ℝ) * ddeg - resL - resR := by
  have h := family_turn_add_credits_le hfam hL ConcCredit.empty hR
    (Finset.disjoint_empty_right _) hd (Finset.disjoint_empty_left _)
  linarith

/-- **Frame lift of `exact_1Lstar_impossibility`:** in ANY frame `θ`, a flat lattice row
`q, q + uVec θ` with upper row `q + uVec (θ + π/3)`, `q + uVec θ + uVec (θ + π/3)` admits no point
`w` at unit distance from `q` and from the far upper vertex while staying `≥ 1` from the two
middle vertices. -/
theorem outer_exact_1Lstar_impossibility {q w : Plane} {θ : ℝ}
    (hq1 : dist w q = 1)
    (ht2 : dist w (q + uVec θ + uVec (θ + Real.pi / 3)) = 1)
    (hq2 : 1 ≤ dist w (q + uVec θ))
    (ht1 : 1 ≤ dist w (q + uVec (θ + Real.pi / 3))) : False := by
  obtain ⟨a, -, -, hrep⟩ := exists_local_uVec_angle θ (by rw [dist_comm]; exact hq1 : dist q w = 1)
  have hw : w = q + rotVec θ (uVec a) := by rw [rotVec_uVec]; exact hrep
  have e1 : q + uVec θ = q + rotVec θ (uVec 0) := by rw [rotVec_uVec, add_zero]
  have e2 : q + uVec (θ + Real.pi / 3) = q + rotVec θ (uVec (Real.pi / 3)) := by rw [rotVec_uVec]
  have e3 : q + uVec θ + uVec (θ + Real.pi / 3) =
      q + rotVec θ (uVec 0 + uVec (Real.pi / 3)) := by
    rw [rotVec_add, rotVec_uVec, rotVec_uVec, add_zero, add_assoc]
  rw [hw, e3, dist_translate_rotVec] at ht2
  rw [hw, e1, dist_translate_rotVec] at hq2
  rw [hw, e2, dist_translate_rotVec] at ht1
  have z0 : (0 : Plane) = !₂[(0 : ℝ), 0] := by ext c; fin_cases c <;> simp
  have t1 : uVec (Real.pi / 3) = !₂[(1 : ℝ) / 2, Real.sqrt 3 / 2] := by
    unfold uVec; rw [Real.cos_pi_div_three, Real.sin_pi_div_three]
  have t2 : uVec 0 + uVec (Real.pi / 3) = !₂[(3 : ℝ) / 2, Real.sqrt 3 / 2] := by
    rw [uVec_zero, t1]; ext c; fin_cases c
    · simp; norm_num
    · simp
  have hq1' : dist (uVec a) (0 : Plane) = 1 := by
    have hsq : dist (uVec a) (0 : Plane) ^ 2 = 1 := by
      rw [plane_dist_sq]
      simp only [uVec, PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
      exact Real.cos_sq_add_sin_sq a
    nlinarith [dist_nonneg (x := uVec a) (y := (0 : Plane))]
  rw [z0] at hq1'
  rw [t2] at ht2
  rw [uVec_zero] at hq2
  rw [t1] at ht1
  exact exact_1Lstar_impossibility hq1' ht2 hq2 ht1

/-- **`1L*` impossibility in `M.X`:** no point of `M.X` other than the two middle vertices of a
flat lattice parallelogram is a common unit neighbor of its two far corners. -/
theorem no_1Lstar_common_nb {q w : Plane} {θ : ℝ} (hw : w ∈ M.X)
    (hq2 : q + uVec θ ∈ M.X) (ht1 : q + uVec (θ + Real.pi / 3) ∈ M.X)
    (hwq2 : w ≠ q + uVec θ) (hwt1 : w ≠ q + uVec (θ + Real.pi / 3))
    (h1 : dist w q = 1) (h2 : dist w (q + uVec θ + uVec (θ + Real.pi / 3)) = 1) : False :=
  outer_exact_1Lstar_impossibility h1 h2 (M.hX hw hq2 hwq2) (M.hX hw ht1 hwt1)

/-! ## Section 2: `midnt` / `mid5` Lifts onto `C` -/

/-! ### 2.1 Exact two-vertex extraction around an interior non-triangular edge -/

/-- **Exact two-vertex extraction:** on an interval whose first and last edges are triangular,
the concavities of two consecutive interior vertices `m + 1`, `m + 2` (e.g. the endpoints `p_a`,
`p_b` of an interior non-triangular edge, which are NOT degree-4 tri-tri and hence invisible to
`ConcCredit`) can be extracted on top of two disjoint flank credits avoiding them:
`intervalTurn C r + cL + cR ≤ π/3 - (intConc C r m + intConc C r (m + 1))`. -/
theorem turn_add_credits_le_two_vertices {r : Fin (numIntervals C)} {m : ℕ}
    (htri_L : isTriEdge M.X C (deg3Idx C r))
    (htri_R : isTriEdge M.X C (C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) r))))
    (hm : m + 2 ≤ intLen C r - 1)
    {SL SR : Finset (Fin (intLen C r - 1))} {cL cR : ℝ}
    (hL : ConcCredit C r SL cL) (hR : ConcCredit C r SR cR) (hd : Disjoint SL SR)
    (hLm : ∀ j ∈ SL, j.val ≠ m ∧ j.val ≠ m + 1) (hRm : ∀ j ∈ SR, j.val ≠ m ∧ j.val ≠ m + 1) :
    intervalTurn C r + cL + cR ≤ Real.pi / 3 - (intConc C r m + intConc C r (m + 1)) := by
  classical
  rw [intervalTurn_both_tri_eq C r htri_L htri_R]
  have hf0 : ∀ j : Fin (intLen C r - 1),
      0 ≤ C.poly.polyAngle (intVert C r (j.val + 1)) - Real.pi := fun j => by
    have hj := j.isLt
    have := intVert_interior_polyAngle_ge_pi C r (j := j.val + 1) (by omega) (by omega)
    linarith
  have hW : ∑ j ∈ win C r m 2, (C.poly.polyAngle (intVert C r (j.val + 1)) - Real.pi) =
      intConc C r m + intConc C r (m + 1) := by
    have hs := sum_win (C := C) (r := r) m 2 hm (intConc C r)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero] at hs
    exact hs
  have hdL : Disjoint SL (win C r m 2) := Finset.disjoint_left.mpr fun j hj hw => by
    have h1 := mem_win.mp hw
    have h2 := hLm j hj
    omega
  have hdR : Disjoint SR (win C r m 2) := Finset.disjoint_left.mpr fun j hj hw => by
    have h1 := mem_win.mp hw
    have h2 := hRm j hj
    omega
  have hsub : ∑ j ∈ SL ∪ SR ∪ win C r m 2,
      (C.poly.polyAngle (intVert C r (j.val + 1)) - Real.pi) ≤
      ∑ j : Fin (intLen C r - 1), (C.poly.polyAngle (intVert C r (j.val + 1)) - Real.pi) :=
    Finset.sum_le_univ_sum_of_nonneg hf0
  rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdL, hdR⟩), Finset.sum_union hd, hW]
    at hsub
  have h1 := hL.2
  have h2 := hR.2
  linarith

/-! ### 2.2 The `midnt` pentagon law in the walk frame of `C` -/

/-- `uVec (x + 2π) = uVec x`. -/
lemma uVec_add_two_pi (x : ℝ) : uVec (x + 2 * Real.pi) = uVec x := by
  unfold uVec; rw [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Isosceles leg: `p = p + uVec (A - g) + uVec (A + g + π) + (2 sin g) • uVec (A + π/2)`. -/
lemma iso_leg (p : Plane) (A g : ℝ) :
    p = p + uVec (A - g) + uVec (A + g + Real.pi) +
      (2 * Real.sin g) • uVec (A + Real.pi / 2) := by
  ext c; fin_cases c <;>
    simp [uVec, Real.cos_sub, Real.cos_add, Real.sin_sub, Real.sin_add] <;> ring

/-- Isosceles leg, swapped order. -/
lemma iso_leg' (p : Plane) (A g : ℝ) :
    p = p + uVec (A + g + Real.pi) + uVec (A - g) +
      (2 * Real.sin g) • uVec (A + Real.pi / 2) := by
  ext c; fin_cases c <;>
    simp [uVec, Real.cos_sub, Real.cos_add, Real.sin_sub, Real.sin_add] <;> ring

/-- **`midnt` pentagon law in an arbitrary edge frame:** for the unit pentagon
`p_a, p_b, w_b, s₁, w_a` over the edge `p_a → p_b` (heading `φ`) with interior angles `ba` at
`p_a`, `bb` at `p_b`, `γa` at `w_a`, `γb` at `w_b`,
`25.9° < (ba + bb - π) + max 0 (γa - 2π/3) + max 0 (γb - 2π/3)`. -/
theorem outer_midnt_pentagon_frame {pA pB wa wb s₁ : Plane} {φ ba bb γa γb : ℝ}
    (hAB : pB - pA = uVec φ)
    (hwa : wa = pA + uVec (φ + ba)) (hwb : wb = pB + uVec (φ + Real.pi - bb))
    (hsa : s₁ = wa + uVec (φ + ba + Real.pi + γa)) (hsb : s₁ = wb + uVec (φ - bb - γb))
    (hγa_lo : Real.pi / 3 ≤ γa) (hγa_hi : γa ≤ Real.pi)
    (hγb_lo : Real.pi / 3 ≤ γb) (hγb_hi : γb ≤ Real.pi)
    (hθ_lo : 0 ≤ 2 * Real.pi - ba - bb - (γa + γb) / 2)
    (hθ_hi : 2 * Real.pi - ba - bb - (γa + γb) / 2 ≤ Real.pi) :
    259 * Real.pi / 1800 <
      (ba + bb - Real.pi) + max 0 (γa - 2 * Real.pi / 3) + max 0 (γb - 2 * Real.pi / 3) := by
  have hdAB : dist pA pB = 1 := by
    have h0 : pB 0 - pA 0 = Real.cos φ := by
      have := congrArg (fun v : Plane => v 0) hAB
      simpa [uVec] using this
    have h1 : pB 1 - pA 1 = Real.sin φ := by
      have := congrArg (fun v : Plane => v 1) hAB
      simpa [uVec] using this
    have hsq : dist pA pB ^ 2 = 1 := by
      rw [plane_dist_sq]
      have hsc := Real.sin_sq_add_cos_sq φ
      have e : (pA 0 - pB 0) ^ 2 + (pA 1 - pB 1) ^ 2 =
          (pB 0 - pA 0) ^ 2 + (pB 1 - pA 1) ^ 2 := by ring
      rw [e, h0, h1]
      linarith
    nlinarith [dist_nonneg (x := pA) (y := pB)]
  have hpA : pA = s₁ + (2 * Real.sin (γa / 2)) •
      uVec (φ + ba + Real.pi / 2 + γa / 2) := by
    rw [hsa, hwa]
    have h := iso_leg pA (φ + ba + γa / 2) (γa / 2)
    rw [show φ + ba + γa / 2 - γa / 2 = φ + ba by ring,
      show φ + ba + γa / 2 + γa / 2 + Real.pi = φ + ba + Real.pi + γa by ring,
      show φ + ba + γa / 2 + Real.pi / 2 = φ + ba + Real.pi / 2 + γa / 2 by ring] at h
    exact h
  have hpB : pB = s₁ + (2 * Real.sin (γb / 2)) •
      uVec (φ + ba + Real.pi / 2 + γa / 2 + (2 * Real.pi - ba - bb - (γa + γb) / 2)) := by
    rw [hsb, hwb]
    have h := iso_leg' pB (φ - bb - γb / 2) (γb / 2)
    rw [show φ - bb - γb / 2 - γb / 2 = φ - bb - γb by ring,
      show φ - bb - γb / 2 + γb / 2 + Real.pi = φ + Real.pi - bb by ring] at h
    rw [show φ + ba + Real.pi / 2 + γa / 2 + (2 * Real.pi - ba - bb - (γa + γb) / 2) =
      φ - bb - γb / 2 + Real.pi / 2 + 2 * Real.pi by ring, uVec_add_two_pi]
    exact h
  have h := outer_midnt_pentagon_gt_259 hγa_lo hγa_hi hγb_lo hγb_hi hθ_lo hθ_hi hdAB hpA hpB
  linarith

/-- **Lift of `midnt_pentagon_gt_259` onto `C` (concavity form):** let `p_a = intVert C r (m + 1)`,
`p_b = intVert C r (m + 2)` be consecutive boundary vertices and `φ = walkAngle (m + 1)` the
heading of `p_a → p_b`. If the pentagon `p_a, p_b, w_b, s₁, w_a` is realized in the walk frame and
the two local "only-33" angle facts `ba - π/3 + max 0 (γa - 2π/3) ≤ intConc C r m`,
`bb - π/3 + max 0 (γb - 2π/3) ≤ intConc C r (m + 1)` hold, then
`π/3 + 259 * ddeg < intConc C r m + intConc C r (m + 1)`. -/
theorem midnt_only33_conc_gt_259 {r : Fin (numIntervals C)} {m : ℕ} {wa wb s₁ : Plane}
    {ba bb γa γb : ℝ}
    (hwa : wa = C.poly.v (intVert C r (m + 1)) + uVec (walkAngle C (deg3Idx C r) (m + 1) + ba))
    (hwb : wb = C.poly.v (intVert C r (m + 2)) +
      uVec (walkAngle C (deg3Idx C r) (m + 1) + Real.pi - bb))
    (hsa : s₁ = wa + uVec (walkAngle C (deg3Idx C r) (m + 1) + ba + Real.pi + γa))
    (hsb : s₁ = wb + uVec (walkAngle C (deg3Idx C r) (m + 1) - bb - γb))
    (hγa_lo : Real.pi / 3 ≤ γa) (hγa_hi : γa ≤ Real.pi)
    (hγb_lo : Real.pi / 3 ≤ γb) (hγb_hi : γb ≤ Real.pi)
    (hθ_lo : 0 ≤ 2 * Real.pi - ba - bb - (γa + γb) / 2)
    (hθ_hi : 2 * Real.pi - ba - bb - (γa + γb) / 2 ≤ Real.pi)
    (hga : ba - Real.pi / 3 + max 0 (γa - 2 * Real.pi / 3) ≤ intConc C r m)
    (hgb : bb - Real.pi / 3 + max 0 (γb - 2 * Real.pi / 3) ≤ intConc C r (m + 1)) :
    Real.pi / 3 + (259 : ℝ) * ddeg < intConc C r m + intConc C r (m + 1) := by
  have hAB : C.poly.v (intVert C r (m + 2)) - C.poly.v (intVert C r (m + 1)) =
      uVec (walkAngle C (deg3Idx C r) (m + 1)) := edge_uVec_eq C (deg3Idx C r) (m + 1)
  have h := outer_midnt_pentagon_frame hAB hwa hwb hsa hsb hγa_lo hγa_hi hγb_lo hγb_hi
    hθ_lo hθ_hi
  have h259 : (259 : ℝ) * ddeg = 259 * Real.pi / 1800 := by unfold ddeg; ring
  linarith

/-- **`mnti` pentagon node (`W = -259`):** the pentagon concavity bound extracted on top of two
disjoint flank credits, `intervalTurn C r + cL + cR ≤ -259 * ddeg`. -/
theorem midnt_only33_turn_le_neg259 {r : Fin (numIntervals C)} {m : ℕ}
    (htri_L : isTriEdge M.X C (deg3Idx C r))
    (htri_R : isTriEdge M.X C (C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) r))))
    (hm : m + 2 ≤ intLen C r - 1)
    {SL SR : Finset (Fin (intLen C r - 1))} {cL cR : ℝ}
    (hL : ConcCredit C r SL cL) (hR : ConcCredit C r SR cR) (hd : Disjoint SL SR)
    (hLm : ∀ j ∈ SL, j.val ≠ m ∧ j.val ≠ m + 1) (hRm : ∀ j ∈ SR, j.val ≠ m ∧ j.val ≠ m + 1)
    (hconc : Real.pi / 3 + (259 : ℝ) * ddeg ≤ intConc C r m + intConc C r (m + 1)) :
    intervalTurn C r + cL + cR ≤ ((-259 : ℤ) : ℝ) * ddeg := by
  have h := turn_add_credits_le_two_vertices htri_L htri_R hm hL hR hd hLm hRm
  push_cast
  linarith

/-- **Lift of `midnt_zero_shared_ge_sixty` onto `C` (`W = -600`):** if the arc-packing of the
outer neighbors of `w_a`, `w_b` with no shared neighbor (`4 * (π/3) ≤ span ≤ π + τL + τR`) is
realized by the excess concavities `π/3 + (τL + τR) ≤ intConc C r m + intConc C r (m + 1)`, then
`intervalTurn C r + cL + cR ≤ -600 * ddeg`. -/
theorem midnt_zero_shared_turn_le_neg600 {r : Fin (numIntervals C)} {m : ℕ}
    (htri_L : isTriEdge M.X C (deg3Idx C r))
    (htri_R : isTriEdge M.X C (C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) r))))
    (hm : m + 2 ≤ intLen C r - 1)
    {SL SR : Finset (Fin (intLen C r - 1))} {cL cR : ℝ}
    (hL : ConcCredit C r SL cL) (hR : ConcCredit C r SR cR) (hd : Disjoint SL SR)
    (hLm : ∀ j ∈ SL, j.val ≠ m ∧ j.val ≠ m + 1) (hRm : ∀ j ∈ SR, j.val ≠ m ∧ j.val ≠ m + 1)
    {τL τR span : ℝ} (hpack : 4 * (Real.pi / 3) ≤ span) (hspan : span ≤ Real.pi + τL + τR)
    (hτ : Real.pi / 3 + (τL + τR) ≤ intConc C r m + intConc C r (m + 1)) :
    intervalTurn C r + cL + cR ≤ ((-600 : ℤ) : ℝ) * ddeg := by
  have h := turn_add_credits_le_two_vertices htri_L htri_R hm hL hR hd hLm hRm
  have h60 := midnt_zero_shared_ge_sixty hpack hspan
  have h600 := pi_div_three_eq_ddeg
  push_cast
  linarith

/-- **Lift of `midnt_aw1_rhombus_ge_sixty` onto `C` (`W = -600`):** when `dist w_a w_b = 1` and
three outward neighbors pack on both sides (`2 * (π/3) ≤ (β + α) - π/3` at `p_a` and at `p_b`,
with `β + α - 2π/3` bounded by the respective concavity), then
`intervalTurn C r + cL + cR ≤ -600 * ddeg`. -/
theorem midnt_aw1_turn_le_neg600 {r : Fin (numIntervals C)} {m : ℕ}
    (htri_L : isTriEdge M.X C (deg3Idx C r))
    (htri_R : isTriEdge M.X C (C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) r))))
    (hm : m + 2 ≤ intLen C r - 1)
    {SL SR : Finset (Fin (intLen C r - 1))} {cL cR : ℝ}
    (hL : ConcCredit C r SL cL) (hR : ConcCredit C r SR cR) (hd : Disjoint SL SR)
    (hLm : ∀ j ∈ SL, j.val ≠ m ∧ j.val ≠ m + 1) (hRm : ∀ j ∈ SR, j.val ≠ m ∧ j.val ≠ m + 1)
    {βa αa βb αb : ℝ}
    (hpa : 2 * (Real.pi / 3) ≤ (βa + αa) - Real.pi / 3)
    (hpb : 2 * (Real.pi / 3) ≤ (βb + αb) - Real.pi / 3)
    (hca : βa + αa - 2 * Real.pi / 3 ≤ intConc C r m)
    (hcb : βb + αb - 2 * Real.pi / 3 ≤ intConc C r (m + 1)) :
    intervalTurn C r + cL + cR ≤ ((-600 : ℤ) : ℝ) * ddeg := by
  have h := turn_add_credits_le_two_vertices htri_L htri_R hm hL hR hd hLm hRm
  have ha := midnt_aw1_rhombus_ge_sixty hpa
  have hb := midnt_aw1_rhombus_ge_sixty hpb
  have h600 := pi_div_three_eq_ddeg
  push_cast
  linarith

/-! ### 2.3 Degree caps and forcing (`midnt_deg_le_five`, `mid5_deg6_forces_adjLR`) on `C` -/

/-- **Lift of `midnt_deg_le_five` (left endpoint `p_a = v i` of a non-triangular edge `i`):** if
`p_a`'s unit neighbors are `{w, p_{a-1}, q_{a-1}, p_b}`, then `deg w ≤ 5`. -/
theorem midnt_wA_deg_le_five (i : Fin C.poly.verts.length) {w : Plane}
    (hw : w ∈ unitNbs M.X (C.poly.v i))
    (hsub : unitNbs M.X (C.poly.v i) ⊆
      ({w, C.poly.v (C.poly.prev i), qInt (C.poly.v (C.poly.prev i)) (C.poly.v i),
        C.poly.v (C.poly.next i)} : Finset Plane))
    (hnt : ¬ isTriEdge M.X C i) : (unitNbs M.X w).card ≤ 5 := by
  obtain ⟨hwX, hdw⟩ := Finset.mem_filter.mp hw
  have hp : C.poly.v i ∈ unitNbs M.X w :=
    Finset.mem_filter.mpr ⟨C.mem_X i, by rw [dist_comm]; exact hdw⟩
  have hab : dist (C.poly.v (C.poly.prev i))
      (qInt (C.poly.v (C.poly.prev i)) (C.poly.v i)) = 1 := by
    have he := C.edge_dist_one (C.poly.prev i)
    rw [C.poly.next_prev] at he
    exact (qInt_dists he).1
  have hwc : dist w (C.poly.v (C.poly.next i)) ≠ 1 := fun hd =>
    hnt ((isTriEdge_iff_exists_common_nb C i).mpr ⟨w, hwX, hdw, by rw [dist_comm]; exact hd⟩)
  exact midnt_deg_le_five M.hX hp hsub hab hwc

/-- **Lift of `midnt_deg_le_five` (right endpoint `p_b = v (next i)` of a non-triangular edge
`i`):** if `p_b`'s unit neighbors are `{w, p_{b+1}, q_b, p_a}`, then `deg w ≤ 5`. -/
theorem midnt_wB_deg_le_five (i : Fin C.poly.verts.length) {w : Plane}
    (hw : w ∈ unitNbs M.X (C.poly.v (C.poly.next i)))
    (hsub : unitNbs M.X (C.poly.v (C.poly.next i)) ⊆
      ({w, C.poly.v (C.poly.next (C.poly.next i)),
        qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i))),
        C.poly.v i} : Finset Plane))
    (hnt : ¬ isTriEdge M.X C i) : (unitNbs M.X w).card ≤ 5 := by
  obtain ⟨hwX, hdw⟩ := Finset.mem_filter.mp hw
  have hp : C.poly.v (C.poly.next i) ∈ unitNbs M.X w :=
    Finset.mem_filter.mpr ⟨C.mem_X _, by rw [dist_comm]; exact hdw⟩
  have hab : dist (C.poly.v (C.poly.next (C.poly.next i)))
      (qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i)))) = 1 :=
    (qInt_dists (C.edge_dist_one (C.poly.next i))).2
  have hwc : dist w (C.poly.v i) ≠ 1 := fun hd =>
    hnt ((isTriEdge_iff_exists_common_nb C i).mpr ⟨w, hwX, by rw [dist_comm]; exact hd, hdw⟩)
  exact midnt_deg_le_five M.hX hp hsub hab hwc

/-- Both `w_a` and `w_b` of an interior non-triangular edge have degree `≤ 5`. -/
theorem midnt_wA_wB_deg_le_five (i : Fin C.poly.verts.length) {wa wb : Plane}
    (hwa : wa ∈ unitNbs M.X (C.poly.v i))
    (hsubA : unitNbs M.X (C.poly.v i) ⊆
      ({wa, C.poly.v (C.poly.prev i), qInt (C.poly.v (C.poly.prev i)) (C.poly.v i),
        C.poly.v (C.poly.next i)} : Finset Plane))
    (hwb : wb ∈ unitNbs M.X (C.poly.v (C.poly.next i)))
    (hsubB : unitNbs M.X (C.poly.v (C.poly.next i)) ⊆
      ({wb, C.poly.v (C.poly.next (C.poly.next i)),
        qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i))),
        C.poly.v i} : Finset Plane))
    (hnt : ¬ isTriEdge M.X C i) :
    (unitNbs M.X wa).card ≤ 5 ∧ (unitNbs M.X wb).card ≤ 5 :=
  ⟨midnt_wA_deg_le_five i hwa hsubA hnt, midnt_wB_deg_le_five i hwb hsubB hnt⟩

/-- **Lift of `mid5_deg6_forces_adjLR` onto `C`:** at a degree-5 boundary vertex `p = v i` with
unit neighbors `{u, p_L, q_L, q_R, p_R}` (`u` distinct from both apices), `deg u = 6` forces `u` to
be adjacent to BOTH apices. The non-adjacency of `u` to `p_L`, `p_R` is DERIVED from the outer-face
property `qExt ∉ M.X`. -/
theorem mid5_u5_deg6_adjLR (i : Fin C.poly.verts.length) {u : Plane}
    (hu : u ∈ unitNbs M.X (C.poly.v i))
    (hsub : unitNbs M.X (C.poly.v i) ⊆
      ({u, C.poly.v (C.poly.prev i), qInt (C.poly.v (C.poly.prev i)) (C.poly.v i),
        qInt (C.poly.v i) (C.poly.v (C.poly.next i)), C.poly.v (C.poly.next i)} : Finset Plane))
    (huL : u ≠ qInt (C.poly.v (C.poly.prev i)) (C.poly.v i))
    (huR : u ≠ qInt (C.poly.v i) (C.poly.v (C.poly.next i)))
    (hdeg : (unitNbs M.X u).card = 6) :
    dist u (qInt (C.poly.v (C.poly.prev i)) (C.poly.v i)) = 1 ∧
    dist u (qInt (C.poly.v i) (C.poly.v (C.poly.next i))) = 1 := by
  obtain ⟨huX, hdu⟩ := Finset.mem_filter.mp hu
  have hp : C.poly.v i ∈ unitNbs M.X u :=
    Finset.mem_filter.mpr ⟨C.mem_X i, by rw [dist_comm]; exact hdu⟩
  have heL := C.edge_dist_one (C.poly.prev i)
  have hqL := C.qExt_not_mem (C.poly.prev i)
  rw [C.poly.next_prev] at heL hqL
  have hupL : dist u (C.poly.v (C.poly.prev i)) ≠ 1 := fun hd => by
    rcases common_unit_nb_eq_qInt_or_qExt heL (by rw [dist_comm]; exact hd) hdu with h | h
    · exact huL h
    · exact hqL (h ▸ huX)
  have hupR : dist u (C.poly.v (C.poly.next i)) ≠ 1 := fun hd => by
    rcases common_unit_nb_eq_qInt_or_qExt (C.edge_dist_one i) hdu
      (by rw [dist_comm]; exact hd) with h | h
    · exact huR h
    · exact C.qExt_not_mem i (h ▸ huX)
  exact mid5_deg6_forces_adjLR M.hX hp hsub hupL hupR hdeg

/-! ## Section 3: v6 Taxonomy Bridge (disjoint-support constants and class zone inequalities) -/

/-! ### 3.1 Disjoint-support constants as `ConcCredit`s on `C` -/

/-- **Lift of `ch2A_d2b_gt_671`:** two disjoint `arccos (5/6)` supports carry `671 * ddeg`. -/
theorem concCredit_ch2A_d2b_gt_671 {r : Fin (numIntervals C)}
    {S₁ S₂ : Finset (Fin (intLen C r - 1))}
    (h₁ : ConcCredit C r S₁ (Real.arccos (5 / 6))) (h₂ : ConcCredit C r S₂ (Real.arccos (5 / 6)))
    (hd : Disjoint S₁ S₂) : ConcCredit C r (S₁ ∪ S₂) ((671 : ℝ) * ddeg) := by
  have h := ch2A_d2b_gt_671 (le_refl (Real.arccos (5 / 6))) (le_refl (Real.arccos (5 / 6)))
  exact (h₁.union h₂ hd).mono (by unfold ddeg; linarith)

/-- **Lift of `ch2A_d2b_1tau_free_gt_885`:** a `π/3` (`1τ`) support and a disjoint
`arccos (5/6)` (free) support carry `885 * ddeg`. -/
theorem concCredit_ch2A_d2b_1tau_free_gt_885 {r : Fin (numIntervals C)}
    {S₁ S₂ : Finset (Fin (intLen C r - 1))}
    (h₁ : ConcCredit C r S₁ (Real.pi / 3)) (h₂ : ConcCredit C r S₂ (Real.arccos (5 / 6)))
    (hd : Disjoint S₁ S₂) : ConcCredit C r (S₁ ∪ S₂) ((885 : ℝ) * ddeg) := by
  have h := ch2A_d2b_1tau_free_gt_885 (le_refl (Real.pi / 3)) (le_refl (Real.arccos (5 / 6)))
  exact (h₁.union h₂ hd).mono (by unfold ddeg; linarith)

/-- **Lift of `h3_12tau_free_gt_110`:** two disjoint `π/3` supports carry `1100 * ddeg` (`110°`). -/
theorem concCredit_h3_12tau_free_gt_110 {r : Fin (numIntervals C)}
    {S₁ S₂ : Finset (Fin (intLen C r - 1))}
    (h₁ : ConcCredit C r S₁ (Real.pi / 3)) (h₂ : ConcCredit C r S₂ (Real.pi / 3))
    (hd : Disjoint S₁ S₂) : ConcCredit C r (S₁ ∪ S₂) ((1100 : ℝ) * ddeg) := by
  have h := h3_12tau_free_gt_110 (le_refl (Real.pi / 3)) (le_refl (Real.pi / 3))
  exact (h₁.union h₂ hd).mono (by unfold ddeg; linarith)

/-- **Lift of `arc_packing_three_ext_ge_sixty`:** an inner apex of `C` with three upper unit
neighbors between two degree-4 tri-tri base vertices forces `60°` of concavity on them. -/
theorem arc_packing_three_ext_conc_ge_sixty {r : Fin (numIntervals C)} {m : ℕ}
    (hA : CleanAt C r m) (hB : CleanAt C r (m + 1)) (h3 : 3 ≤ (apexUpper C r m).card) :
    (600 : ℝ) * ddeg ≤ intConc C r m + intConc C r (m + 1) := by
  rw [← pi_div_three_eq_ddeg]; exact apexUpper_col3_conc_ge hA hB h3

/-- **Generic interior-credit zone bound:** three pairwise-disjoint credits on any structural
family with `tag.baseW * ddeg - cM ≤ W * ddeg` give `intervalTurn C r + cL + cR ≤ W * ddeg`. -/
theorem zone_le_of_credits {r : Fin (numIntervals C)} {tag : FamilyTag}
    (hfam : IntervalNodeFamily C r tag) {SL SM SR : Finset (Fin (intLen C r - 1))}
    {cL cM cR : ℝ} (hL : ConcCredit C r SL cL) (hM : ConcCredit C r SM cM)
    (hR : ConcCredit C r SR cR) (hLM : Disjoint SL SM) (hLR : Disjoint SL SR)
    (hMR : Disjoint SM SR) {W : ℤ} (hW : (tag.baseW : ℝ) * ddeg - cM ≤ (W : ℝ) * ddeg) :
    intervalTurn C r + cL + cR ≤ (W : ℝ) * ddeg :=
  le_trans (family_turn_add_credits_le hfam hL hM hR hLM hLR hMR) hW

/-- **`mnti_hi` zero-double-count law on `C` (lift of `mnti_hi_flank_zero_double_count`):** on an
interval with triangular end edges, a pentagon corner excess `B_m ≥ π/3 - arccos (5/6)` at the
vertices `m + 1`, `m + 2` and disjoint flank credits give
* one free flank: `intervalTurn + cR < -589 * ddeg`,
* two free flanks: `intervalTurn < -919 * ddeg`,
* one `1τ` flank: `intervalTurn + cR < -839 * ddeg`. -/
theorem mnti_hi_flank_zero_double_count_on {r : Fin (numIntervals C)} {m : ℕ}
    (htri_L : isTriEdge M.X C (deg3Idx C r))
    (htri_R : isTriEdge M.X C (C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) r))))
    (hm : m + 2 ≤ intLen C r - 1)
    {SL SR : Finset (Fin (intLen C r - 1))} {cL cR : ℝ}
    (hL : ConcCredit C r SL cL) (hR : ConcCredit C r SR cR) (hd : Disjoint SL SR)
    (hLm : ∀ j ∈ SL, j.val ≠ m ∧ j.val ≠ m + 1) (hRm : ∀ j ∈ SR, j.val ≠ m ∧ j.val ≠ m + 1)
    {B_m : ℝ} (hBm : Real.pi / 3 - Real.arccos (5 / 6) ≤ B_m)
    (hconc : Real.pi / 3 + B_m ≤ intConc C r m + intConc C r (m + 1)) :
    (Real.arccos (5 / 6) ≤ cL → intervalTurn C r + cR < ((-589 : ℤ) : ℝ) * ddeg) ∧
    (Real.arccos (5 / 6) ≤ cL → Real.arccos (5 / 6) ≤ cR →
      intervalTurn C r < ((-919 : ℤ) : ℝ) * ddeg) ∧
    (Real.pi / 3 ≤ cL → intervalTurn C r + cR < ((-839 : ℤ) : ℝ) * ddeg) := by
  have h := turn_add_credits_le_two_vertices htri_L htri_R hm hL hR hd hLm hRm
  have hd0 : ddeg = Real.pi / 1800 := rfl
  refine ⟨fun h1 => ?_, fun h1 h2 => ?_, fun h1 => ?_⟩
  · have hz := (mnti_hi_flank_zero_double_count hBm h1 (le_refl _) (le_refl _)).1
    push_cast; rw [hd0]; linarith
  · have hz := (mnti_hi_flank_zero_double_count hBm h1 h2 (le_refl _)).2.1
    push_cast; rw [hd0]; linarith
  · have hz := (mnti_hi_flank_zero_double_count hBm (le_refl _) (le_refl _) h1).2.2
    push_cast; rw [hd0]; linarith

/-- **`mnti` pentagon node with realized flank kinds (`W = -259`, zero double counting):** flank
kinds on windows strictly left and right of the non-triangular edge keep their full credits on
top of the pentagon bound. -/
theorem mnti_only33_zone {r : Fin (numIntervals C)} {m : ℕ}
    (htri_L : isTriEdge M.X C (deg3Idx C r))
    (htri_R : isTriEdge M.X C (C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) r))))
    {kL kR : FlankKind} {mL mR : ℕ} (hL : FlankAt C r kL mL) (hR : FlankAt C r kR mR)
    (hLm : mL + kL.len ≤ m) (hmR : m + 2 ≤ mR) (hRle : mR + kR.len ≤ intLen C r - 1)
    (hconc : Real.pi / 3 + (259 : ℝ) * ddeg ≤ intConc C r m + intConc C r (m + 1)) :
    intervalTurn C r + (kL.credit : ℝ) * ddeg + (kR.credit : ℝ) * ddeg ≤
      ((-259 : ℤ) : ℝ) * ddeg := by
  obtain ⟨SL, hSL, hcL⟩ := hL.exists_concCredit (by omega)
  obtain ⟨SR, hSR, hcR⟩ := hR.exists_concCredit hRle
  have hd : Disjoint SL SR := Finset.disjoint_of_subset_left hSL
    (Finset.disjoint_of_subset_right hSR (win_disjoint (by omega)))
  exact midnt_only33_turn_le_neg259 htri_L htri_R (by omega) hcL hcR hd
    (fun j hj => by have := mem_win.mp (hSL hj); omega)
    (fun j hj => by have := mem_win.mp (hSR hj); omega) hconc

/-! ### 3.2 v6 clean-strip and single-defect classes -/

/-- v6 clean-strip node classes. -/
inductive V6Clean
  | h0
  | h1_r0
  | h1_mid_bf
  | h1_L_1tau
  | h1_R_1tau
  | h1_L_02tau_bf
  | h1_R_02tau_bf
  | ch2A_r01
  | ch2A_ov1x
  | ch2A_d2b
  | ch2B
  deriving DecidableEq, Repr

namespace V6Clean

/-- v6 node weight (tenth-degrees). -/
def W : V6Clean → ℤ
  | h0 => 600
  | h1_r0 => 300
  | h1_mid_bf => 277
  | h1_L_1tau => 265
  | h1_R_1tau => 265
  | h1_L_02tau_bf => 277
  | h1_R_02tau_bf => 277
  | ch2A_r01 => 0
  | ch2A_ov1x => 0
  | ch2A_d2b => -71
  | ch2B => 0

/-- Canonical graph-geometric interior configuration realizing the class weight. -/
def mid : V6Clean → FlankKind
  | h0 => .none
  | h1_r0 => .chord300
  | h1_mid_bf => .freePair
  | h1_L_1tau => .freePair
  | h1_R_1tau => .freePair
  | h1_L_02tau_bf => .freePair
  | h1_R_02tau_bf => .freePair
  | ch2A_r01 => .chord600
  | ch2A_ov1x => .oneTau
  | ch2A_d2b => .twoFree 0
  | ch2B => .col3

lemma mid_ok (c : V6Clean) : (600 : ℤ) - c.mid.credit ≤ c.W := by
  cases c <;> decide

end V6Clean

/-- **v6 clean-strip class zone inequality:** for EVERY clean-strip class `c`, ANY realized
interior kind `kM` with enough credit (`600 - kM.credit ≤ c.W`), and ANY disjoint realized flank
kinds, `intervalTurn C r + kL.credit * ddeg + kR.credit * ddeg ≤ c.W * ddeg` — exactly the `hint`
hypothesis of `OuterPentagonCredits.mkOuterAssignment_of_edge_credits`. -/
theorem v6_clean_zone_le {r : Fin (numIntervals C)} (c : V6Clean)
    (h : IntervalNodeFamily C r .cleanStrip) {kL kM kR : FlankKind} {mL mM mR : ℕ}
    (hL : FlankAt C r kL mL) (hM : FlankAt C r kM mM) (hR : FlankAt C r kR mR)
    (hLM : mL + kL.len ≤ mM) (hMR : mM + kM.len ≤ mR) (hRle : mR + kR.len ≤ intLen C r - 1)
    (hmid : (600 : ℤ) - kM.credit ≤ c.W) :
    intervalTurn C r + (kL.credit : ℝ) * ddeg + (kR.credit : ℝ) * ddeg ≤ (c.W : ℝ) * ddeg :=
  family_zone_le h hL hM hR hLM hMR hRle hmid

/-- Canonical-realization form of `v6_clean_zone_le`. -/
theorem v6_clean_zone_le_canon {r : Fin (numIntervals C)} (c : V6Clean)
    (h : IntervalNodeFamily C r .cleanStrip) {kL kR : FlankKind} {mL mM mR : ℕ}
    (hL : FlankAt C r kL mL) (hM : FlankAt C r c.mid mM) (hR : FlankAt C r kR mR)
    (hLM : mL + kL.len ≤ mM) (hMR : mM + c.mid.len ≤ mR) (hRle : mR + kR.len ≤ intLen C r - 1) :
    intervalTurn C r + (kL.credit : ℝ) * ddeg + (kR.credit : ℝ) * ddeg ≤ (c.W : ℝ) * ddeg :=
  v6_clean_zone_le c h hL hM hR hLM hMR hRle c.mid_ok

/-- v6 single-defect corner sub-classes (`A5` / `Ant` / `m5e` / `mnte` / `m5i` / `mnti`). -/
inductive V6Corner
  | free
  | oneTau
  | twoTau12
  | r0
  | busy
  | bf
  deriving DecidableEq, Repr

namespace V6Corner

/-- Canonical graph-geometric interior configuration of the sub-class. -/
def mid : V6Corner → FlankKind
  | free => .freePair
  | oneTau => .oneTau
  | twoTau12 => .freePair
  | r0 => .chord300
  | busy => .none
  | bf => .freePair

/-- Node weight DERIVED here for the sub-class (`-mid.credit`). -/
def W : V6Corner → ℤ
  | free => -335
  | oneTau => -600
  | twoTau12 => -335
  | r0 => -300
  | busy => 0
  | bf => -335

lemma W_eq (s : V6Corner) : s.W = -s.mid.credit := by cases s <;> decide

/-- The derived weights imply the v6 table values `free = 12tau = -323` and `r0 = -300`. -/
lemma W_le_v6 : free.W ≤ -323 ∧ twoTau12.W ≤ -323 ∧ r0.W ≤ -300 := by decide

end V6Corner

/-- **v6 single-defect class zone inequality:** on EVERY single-defect family (`baseW = 0`:
`A5`, `Ant`, `m5e`, `mnte`, `m5i`, `mnti`, …) with the canonical interior configuration of the
sub-class `s` and disjoint realized flank kinds,
`intervalTurn C r + kL.credit * ddeg + kR.credit * ddeg ≤ W * ddeg` for every `W ≥ s.W`. -/
theorem v6_corner_zone_le {r : Fin (numIntervals C)} (s : V6Corner) {tag : FamilyTag}
    (h : IntervalNodeFamily C r tag) (h0 : tag.baseW = 0) {kL kR : FlankKind} {mL mM mR : ℕ}
    (hL : FlankAt C r kL mL) (hM : FlankAt C r s.mid mM) (hR : FlankAt C r kR mR)
    (hLM : mL + kL.len ≤ mM) (hMR : mM + s.mid.len ≤ mR) (hRle : mR + kR.len ≤ intLen C r - 1)
    {W : ℤ} (hW : s.W ≤ W) :
    intervalTurn C r + (kL.credit : ℝ) * ddeg + (kR.credit : ℝ) * ddeg ≤ (W : ℝ) * ddeg :=
  family_zone_le h hL hM hR hLM hMR hRle (by have hs := s.W_eq; rw [h0]; omega)

end Erdos1066.Lower19_72.OuterM1Credits
