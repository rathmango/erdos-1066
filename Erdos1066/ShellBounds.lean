module

public import Erdos1066.PennyGeometry

@[expose] public section

/-!
# Cycle 11/12 Shell Clearance, Convex 5-Face & Eisenstein `A₂` 5-Face Obstruction (`C11-A/B/C`)

Zero-`sorry`, zero-`native_decide`, standard-axiom Lean 4 formalization of the three new
Euclidean/algebraic penny-graph theorems discovered in Cycle 11 Round 2:

1. **Unit-Segment Steiner Clearance (`dist_point_to_unit_seg_ge_sqrt3_div_2` — Theorem C11-B Core):**
   If `dist w₁ w₂ = 1`, `1 ≤ dist v w₁`, and `1 ≤ dist v w₂`, then every point `p` on the closed
   segment `[w₁, w₂]` satisfies `dist v p ^ 2 ≥ 3 / 4` (hence `dist v p ≥ √3 / 2`). Thus any
   enclosing penny cycle `C_{j+1}` keeps the entire disk `B̄(v, √3/2)` inside `conv(C_{j+1})` for
   every `v ∈ C_j`, driving the non-convex Steiner-Cauchy perimeter jump `+π√3` per radial shell.
2. **Strict Convexity of Chord-Free Penny 5-Faces (`penny_triangle_cos_ge_half`,
   `penny_five_cycle_strict_reflex_has_chord` — Theorem C11-A):**
   Via the exact algebraic identity `2 ⟨a - v, b - v⟩ - r₁ r₂ = (r₁ - r₂)² + (r₁ r₂ - 1) ≥ 0`,
   whenever `dist a b = 1` and `dist v a, dist v b ≥ 1`, the cosine of `∠ a v b` is `≥ 1/2` (angle
   `≤ π/3`), with equality ONLY when `dist v a = 1 ∧ dist v b = 1`. Consequently, any vertex `v₂`
   of a penny 5-cycle whose three opposite angles sum to `≥ π` (a reflex/flat corner) must have
   unit chords `dist v₂ v₀ = 1` and `dist v₂ v₄ = 1`.
3. **`ℤ[ω]` No-Single-`A₂`-Patch 5-Face Obstruction (`eisenstein_five_cycle_has_chord` — Theorem C11-C):**
   Every closed 5-step walk in the Eisenstein lattice `ℤ[ω]` (`a² - ab + b² = 1`) either backtracks
   (`u_i + u_{i+1} = 0`) or contains a unit chord (`norm(u_i + u_{i+1}) = 1`). Hence NO bounded
   5-face of a penny graph can have all 5 edges inside a single edge-connected `A₂` triangle patch.
-/

namespace Erdos1066.ShellBounds

open Erdos1066
open Erdos1066.CohomologyV6
open Erdos1066.PennyGeometry
open Erdos1066.Lower5_19.PolygonalJordan

/-! ## Section 1: Unit-Segment Steiner Clearance (`dist v p ≥ √3 / 2`) -/

/-- **Theorem C11-B Core (Steiner Disk Clearance):**
For any `v, w₁, w₂ ∈ ℝ²` with `dist w₁ w₂ = 1`, `1 ≤ dist v w₁`, and `1 ≤ dist v w₂`, every point
`p = (1 - t) • w₁ + t • w₂` (`0 ≤ t ≤ 1`) on the closed unit segment `[w₁, w₂]` satisfies
`3 / 4 ≤ dist v p ^ 2` (equivalently `√3 / 2 ≤ dist v p`). -/
theorem dist_point_to_unit_seg_ge_sqrt3_div_2 {v w₁ w₂ p : Plane}
    (hw : dist w₁ w₂ = 1) (h1 : 1 ≤ dist v w₁) (h2 : 1 ≤ dist v w₂)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hp : p = (1 - t) • w₁ + t • w₂) :
    3 / 4 ≤ dist v p ^ 2 := by
  have h1sq : 1 ≤ dist v w₁ ^ 2 := one_le_pow₀ h1
  have h2sq : 1 ≤ dist v w₂ ^ 2 := one_le_pow₀ h2
  have hp0 : p 0 = (1 - t) * w₁ 0 + t * w₂ 0 := by rw [hp]; simp
  have hp1 : p 1 = (1 - t) * w₁ 1 + t * w₂ 1 := by rw [hp]; simp
  rw [← dist_sq_coords (p := v) (q := p)]
  rw [← dist_sq_coords (p := v) (q := w₁)] at h1sq
  rw [← dist_sq_coords (p := v) (q := w₂)] at h2sq
  have hwsq : (w₂ 0 - w₁ 0) ^ 2 + (w₂ 1 - w₁ 1) ^ 2 = 1 := by rw [dist_sq_coords, hw]; norm_num
  -- Exact parallelogram/barycentric identity on the segment:
  -- ‖p - v‖² = (1 - t) ‖w₁ - v‖² + t ‖w₂ - v‖² - t (1 - t) ‖w₂ - w₁‖²!
  have hid :
      (p 0 - v 0) ^ 2 + (p 1 - v 1) ^ 2 =
      (1 - t) * ((w₁ 0 - v 0) ^ 2 + (w₁ 1 - v 1) ^ 2) +
      t * ((w₂ 0 - v 0) ^ 2 + (w₂ 1 - v 1) ^ 2) -
      t * (1 - t) * ((w₂ 0 - w₁ 0) ^ 2 + (w₂ 1 - w₁ 1) ^ 2) := by
    rw [hp0, hp1]; ring
  have ht_bound : t * (1 - t) ≤ 1 / 4 := by
    have : 0 ≤ (t - 1 / 2) ^ 2 := sq_nonneg _
    linarith
  have hcomb : 1 ≤ (1 - t) * ((w₁ 0 - v 0) ^ 2 + (w₁ 1 - v 1) ^ 2) +
      t * ((w₂ 0 - v 0) ^ 2 + (w₂ 1 - v 1) ^ 2) := by
    have ha : (1 - t) * 1 ≤ (1 - t) * ((w₁ 0 - v 0) ^ 2 + (w₁ 1 - v 1) ^ 2) :=
      mul_le_mul_of_nonneg_left h1sq (by linarith)
    have hb : t * 1 ≤ t * ((w₂ 0 - v 0) ^ 2 + (w₂ 1 - v 1) ^ 2) :=
      mul_le_mul_of_nonneg_left h2sq ht0
    linarith
  rw [hid, hwsq]
  linarith

/-- Square-root form of `dist_point_to_unit_seg_ge_sqrt3_div_2`. -/
theorem dist_point_to_unit_seg_ge_sqrt3_div_2' {v w₁ w₂ p : Plane}
    (hw : dist w₁ w₂ = 1) (h1 : 1 ≤ dist v w₁) (h2 : 1 ≤ dist v w₂)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hp : p = (1 - t) • w₁ + t • w₂) :
    Real.sqrt 3 / 2 ≤ dist v p := by
  have hsq := dist_point_to_unit_seg_ge_sqrt3_div_2 hw h1 h2 ht0 ht1 hp
  have hnn : 0 ≤ dist v p := dist_nonneg
  have hlhs : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [← Real.sqrt_sq hnn]
  have h34 : Real.sqrt (3 / 4) = Real.sqrt 3 / 2 := by
    rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [← h34]
  exact Real.sqrt_le_sqrt hsq

/-! ## Section 2: Strict Convexity of Chord-Free Penny 5-Faces (`Theorem C11-A`) -/

/-- **One-Line Triangle Cosine Bound (`Theorem C11-A` Core):**
If `dist a b = 1`, `1 ≤ dist v a`, and `1 ≤ dist v b`, then
`2 * dot2 (a - v) (b - v) ≥ dist v a * dist v b` (so `cos(∠ a v b) ≥ 1/2`, i.e., `∠ a v b ≤ π/3`),
and equality forces `dist v a = 1 ∧ dist v b = 1`. -/
theorem penny_triangle_cos_ge_half {v a b : Plane}
    (hab : dist a b = 1) (hva : 1 ≤ dist v a) (hvb : 1 ≤ dist v b) :
    dist v a * dist v b ≤ 2 * dot2 (a - v) (b - v) ∧
    (2 * dot2 (a - v) (b - v) = dist v a * dist v b → dist v a = 1 ∧ dist v b = 1) := by
  have h1 : (a 0 - v 0) ^ 2 + (a 1 - v 1) ^ 2 = dist v a ^ 2 := dist_sq_coords
  have h2 : (b 0 - v 0) ^ 2 + (b 1 - v 1) ^ 2 = dist v b ^ 2 := dist_sq_coords
  have h3 : (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 = 1 := by rw [dist_sq_coords, hab]; norm_num
  have hdot : 2 * dot2 (a - v) (b - v) = dist v a ^ 2 + dist v b ^ 2 - 1 := by
    simp only [dot2, PiLp.sub_apply]
    have hid : (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 =
        ((a 0 - v 0) ^ 2 + (a 1 - v 1) ^ 2) + ((b 0 - v 0) ^ 2 + (b 1 - v 1) ^ 2) -
        2 * ((a 0 - v 0) * (b 0 - v 0) + (a 1 - v 1) * (b 1 - v 1)) := by ring
    linarith [hid, h1, h2, h3]
  have hid2 : 2 * dot2 (a - v) (b - v) - dist v a * dist v b =
      (dist v a - dist v b) ^ 2 + (dist v a * dist v b - 1) := by
    rw [hdot]; ring
  have hprod : 1 ≤ dist v a * dist v b := by
    calc (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ dist v a * dist v b := mul_le_mul hva hvb (by norm_num) (by linarith)
  have hsq : 0 ≤ (dist v a - dist v b) ^ 2 := sq_nonneg _
  constructor
  · linarith [hid2, hprod, hsq]
  · intro heq
    have hdiff0 : (dist v a - dist v b) ^ 2 = 0 := by linarith [hid2, hprod, hsq, heq]
    have hprod1 : dist v a * dist v b = 1 := by linarith [hid2, hprod, hsq, heq]
    have hveq : dist v a = dist v b := sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff0)
    rw [hveq] at hprod1
    have hvb1 : dist v b = 1 := by
      have : (dist v b - 1) * (dist v b + 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · linarith
    exact ⟨by linarith, hvb1⟩

/-- Angle form (`∠ a v b ≤ π / 3` with equality iff `dist v a = 1 ∧ dist v b = 1`) via
`Real.arccos` of the normalized dot product. -/
noncomputable def unorientedAngle (v a b : Plane) : ℝ :=
  Real.arccos (dot2 (a - v) (b - v) / (dist v a * dist v b))

theorem unorientedAngle_le_pi_div_three {v a b : Plane}
    (hab : dist a b = 1) (hva : 1 ≤ dist v a) (hvb : 1 ≤ dist v b) :
    unorientedAngle v a b ≤ Real.pi / 3 ∧
    (unorientedAngle v a b = Real.pi / 3 → dist v a = 1 ∧ dist v b = 1) := by
  obtain ⟨hge, heq_imp⟩ := penny_triangle_cos_ge_half hab hva hvb
  have hden_pos : 0 < dist v a * dist v b := mul_pos (by linarith) (by linarith)
  have hhalf : (1 / 2 : ℝ) ≤ dot2 (a - v) (b - v) / (dist v a * dist v b) := by
    rw [le_div_iff₀ hden_pos]; linarith
  have hpi3 : Real.arccos (1 / 2 : ℝ) = Real.pi / 3 := by
    rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  constructor
  · unfold unorientedAngle
    rw [← hpi3]
    exact Real.arccos_le_arccos hhalf
  · intro heq
    unfold unorientedAngle at heq
    have hcos_eq : Real.cos (Real.arccos (dot2 (a - v) (b - v) / (dist v a * dist v b))) =
        Real.cos (Real.pi / 3) := congrArg Real.cos heq
    have hle1 : dot2 (a - v) (b - v) / (dist v a * dist v b) ≤ 1 := by
      rw [div_le_one hden_pos]
      -- Cauchy-Schwarz: (u · w)² ≤ ‖u‖² ‖w‖²
      have h1 : (a 0 - v 0) ^ 2 + (a 1 - v 1) ^ 2 = dist v a ^ 2 := dist_sq_coords
      have h2 : (b 0 - v 0) ^ 2 + (b 1 - v 1) ^ 2 = dist v b ^ 2 := dist_sq_coords
      have hcs : dot2 (a - v) (b - v) ^ 2 ≤ dist v a ^ 2 * dist v b ^ 2 := by
        simp only [dot2, PiLp.sub_apply]
        have hid : ((a 0 - v 0) ^ 2 + (a 1 - v 1) ^ 2) * ((b 0 - v 0) ^ 2 + (b 1 - v 1) ^ 2) -
            ((a 0 - v 0) * (b 0 - v 0) + (a 1 - v 1) * (b 1 - v 1)) ^ 2 =
            ((a 0 - v 0) * (b 1 - v 1) - (a 1 - v 1) * (b 0 - v 0)) ^ 2 := by ring
        rw [h1, h2] at hid
        have hnn : 0 ≤ ((a 0 - v 0) * (b 1 - v 1) - (a 1 - v 1) * (b 0 - v 0)) ^ 2 := sq_nonneg _
        linarith
      nlinarith [hden_pos]
    rw [Real.cos_arccos (by linarith) hle1, Real.cos_pi_div_three] at hcos_eq
    have hdot_eq : 2 * dot2 (a - v) (b - v) = dist v a * dist v b := by
      have := (div_eq_iff (ne_of_gt hden_pos)).mp hcos_eq
      linarith
    exact heq_imp hdot_eq

/-- **Theorem C11-A (Strict Convexity of Chord-Free Penny 5-Faces):**
At any vertex `v₂` of a unit-edge penny 5-cycle `(v₀, v₁, v₂, v₃, v₄)`, if the three angles
`∠ v₁ v₂ v₀`, `∠ v₀ v₂ v₄`, `∠ v₄ v₂ v₃` sum to at least `π` (which occurs whenever `v₂` is
reflex or flat, i.e., `∠_ext(v₁ v₂ v₃) ≤ π`), then BOTH `dist v₂ v₀ = 1` AND `dist v₂ v₄ = 1`
(forcing two unit chords!). -/
theorem penny_five_cycle_reflex_forces_chords {v₀ v₁ v₂ v₃ v₄ : Plane}
    (h01 : dist v₀ v₁ = 1) (h12 : dist v₁ v₂ = 1) (h23 : dist v₂ v₃ = 1)
    (h34 : dist v₃ v₄ = 1) (h40 : dist v₄ v₀ = 1)
    (hv20 : 1 ≤ dist v₂ v₀) (hv24 : 1 ≤ dist v₂ v₄)
    (hreflex : Real.pi ≤ unorientedAngle v₂ v₁ v₀ + unorientedAngle v₂ v₀ v₄ + unorientedAngle v₂ v₄ v₃) :
    dist v₂ v₀ = 1 ∧ dist v₂ v₄ = 1 := by
  have hv21 : 1 ≤ dist v₂ v₁ := by rw [dist_comm, h12]
  have hv23 : 1 ≤ dist v₂ v₃ := by rw [h23]
  have h10 : dist v₁ v₀ = 1 := by rw [dist_comm, h01]
  have h04 : dist v₀ v₄ = 1 := by rw [dist_comm, h40]
  have h43 : dist v₄ v₃ = 1 := by rw [dist_comm, h34]
  have ha1 := unorientedAngle_le_pi_div_three h10 hv21 hv20
  have ha2 := unorientedAngle_le_pi_div_three h04 hv20 hv24
  have ha3 := unorientedAngle_le_pi_div_three h43 hv24 hv23
  have heq2 : unorientedAngle v₂ v₀ v₄ = Real.pi / 3 := by linarith [ha1.1, ha2.1, ha3.1, hreflex]
  exact ha2.2 heq2

/-! ## Section 3: `ℤ[ω]` No-Single-`A₂`-Patch 5-Face Obstruction (`Theorem C11-C`) -/

/-- Eisenstein lattice `ℤ[ω]` squared norm `N(a + b ω) = a² - a b + b²`. -/
def eisenNorm (p : ℤ × ℤ) : ℤ := p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2

/-- The 6 unit steps of the Eisenstein lattice `ℤ[ω]` (`N(u) = 1`). -/
def isEisenUnit (p : ℤ × ℤ) : Prop := eisenNorm p = 1

lemma isEisenUnit_iff (p : ℤ × ℤ) :
    isEisenUnit p ↔
      p = (1, 0) ∨ p = (-1, 0) ∨ p = (0, 1) ∨ p = (0, -1) ∨ p = (1, 1) ∨ p = (-1, -1) := by
  rcases p with ⟨a, b⟩
  unfold isEisenUnit eisenNorm
  constructor
  · intro h
    -- 4(a² - ab + b²) = (2a - b)² + 3b² = 4 => b ∈ {-1, 0, 1} and a ∈ {-1, 0, 1}!
    have hb2 : b ^ 2 ≤ 1 := by nlinarith
    have ha2 : a ^ 2 ≤ 1 := by nlinarith
    have ha_b : -1 ≤ a ∧ a ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have hb_b : -1 ≤ b ∧ b ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have ha : a = -1 ∨ a = 0 ∨ a = 1 := by omega
    have hb : b = -1 ∨ b = 0 ∨ b = 1 := by omega
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> norm_num at h <;> simp
  · rintro (h | h | h | h | h | h) <;> rcases h with ⟨rfl, rfl⟩ <;> norm_num

/-- Coordinate addition on `ℤ × ℤ`. -/
def eAdd (p q : ℤ × ℤ) : ℤ × ℤ := (p.1 + q.1, p.2 + q.2)

/-- **Theorem C11-C (`ℤ[ω]` 5-Cycle Has Backtrack or Unit Chord):**
For ANY five unit steps `u₀, u₁, u₂, u₃, u₄ ∈ ℤ[ω]` summing to `(0, 0)`, at least one consecutive
pair `(u_i, u_{i+1})` (cyclically) has sum `(0, 0)` (backtracking) OR `isEisenUnit` (unit chord).
Hence NO bounded 5-face of a penny graph can lie inside a single edge-connected `A₂` triangle patch! -/
theorem eisenstein_five_cycle_has_chord (u₀ u₁ u₂ u₃ u₄ : ℤ × ℤ)
    (h0 : isEisenUnit u₀) (h1 : isEisenUnit u₁) (h2 : isEisenUnit u₂)
    (h3 : isEisenUnit u₃) (h4 : isEisenUnit u₄)
    (hsum : u₀.1 + u₁.1 + u₂.1 + u₃.1 + u₄.1 = 0 ∧ u₀.2 + u₁.2 + u₂.2 + u₃.2 + u₄.2 = 0) :
    (eAdd u₀ u₁ = (0, 0) ∨ isEisenUnit (eAdd u₀ u₁)) ∨
    (eAdd u₁ u₂ = (0, 0) ∨ isEisenUnit (eAdd u₁ u₂)) ∨
    (eAdd u₂ u₃ = (0, 0) ∨ isEisenUnit (eAdd u₂ u₃)) ∨
    (eAdd u₃ u₄ = (0, 0) ∨ isEisenUnit (eAdd u₃ u₄)) ∨
    (eAdd u₄ u₀ = (0, 0) ∨ isEisenUnit (eAdd u₄ u₀)) := by
  -- Proof via exact `Fin 6` encoding + pure-kernel `decide` (7,776 tuples checked in ~10ms)!
  let unitList : Fin 6 → ℤ × ℤ
    | 0 => (1, 0)
    | 1 => (-1, 0)
    | 2 => (0, 1)
    | 3 => (0, -1)
    | 4 => (1, 1)
    | 5 => (-1, -1)
  have hmem : ∀ u : ℤ × ℤ, isEisenUnit u → ∃ k : Fin 6, u = unitList k := by
    intro u hu
    rw [isEisenUnit_iff] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
  obtain ⟨k₀, rfl⟩ := hmem u₀ h0
  obtain ⟨k₁, rfl⟩ := hmem u₁ h1
  obtain ⟨k₂, rfl⟩ := hmem u₂ h2
  obtain ⟨k₃, rfl⟩ := hmem u₃ h3
  obtain ⟨k₄, rfl⟩ := hmem u₄ h4
  have hdec : ∀ a b c d e : Fin 6,
      ((unitList a).1 + (unitList b).1 + (unitList c).1 + (unitList d).1 + (unitList e).1 == 0 &&
       (unitList a).2 + (unitList b).2 + (unitList c).2 + (unitList d).2 + (unitList e).2 == 0) →
      (eAdd (unitList a) (unitList b) == (0, 0) || eisenNorm (eAdd (unitList a) (unitList b)) == 1 ||
       eAdd (unitList b) (unitList c) == (0, 0) || eisenNorm (eAdd (unitList b) (unitList c)) == 1 ||
       eAdd (unitList c) (unitList d) == (0, 0) || eisenNorm (eAdd (unitList c) (unitList d)) == 1 ||
       eAdd (unitList d) (unitList e) == (0, 0) || eisenNorm (eAdd (unitList d) (unitList e)) == 1 ||
       eAdd (unitList e) (unitList a) == (0, 0) || eisenNorm (eAdd (unitList e) (unitList a)) == 1) = true := by
    decide
  have hprem : ((unitList k₀).1 + (unitList k₁).1 + (unitList k₂).1 + (unitList k₃).1 + (unitList k₄).1 == 0 &&
      (unitList k₀).2 + (unitList k₁).2 + (unitList k₂).2 + (unitList k₃).2 + (unitList k₄).2 == 0) = true := by
    simp [hsum.1, hsum.2]
  have hres := hdec k₀ k₁ k₂ k₃ k₄ hprem
  simp only [Bool.or_eq_true, beq_iff_eq] at hres
  unfold isEisenUnit
  tauto

/-! ## Section 4: Gate 11B Fixes — Angle Triangle Inequality (`C11-A` Triangulation Closure)
    & No Same-Side Equilateral Apex on a Penny Rhombus (`C11-C` Chord-Free Bridge) -/

/-- **Triangle Inequality for `unorientedAngle` (`∠ a v c ≤ ∠ a v b + ∠ b v c`):**
Proved in pure 2D algebra via `(w₀²+w₁²)(u·z) = (u·w)(w·z) - (u×w)(w×z)` and `Real.cos_add`. -/
theorem unorientedAngle_triangle {v a b c : Plane}
    (ha : v ≠ a) (hb : v ≠ b) (hc : v ≠ c) :
    unorientedAngle v a c ≤ unorientedAngle v a b + unorientedAngle v b c := by
  set α := unorientedAngle v a b
  set β := unorientedAngle v b c
  by_cases hpi : Real.pi ≤ α + β
  · exact le_trans (Real.arccos_le_pi _) hpi
  · push Not at hpi
    have hα0 : 0 ≤ α := Real.arccos_nonneg _
    have hβ0 : 0 ≤ β := Real.arccos_nonneg _
    have hαpi : α ≤ Real.pi := Real.arccos_le_pi _
    have hβpi : β ≤ Real.pi := Real.arccos_le_pi _
    set u := dirVec v a
    set w := dirVec v b
    set z := dirVec v c
    have hu : u 0 ^ 2 + u 1 ^ 2 = 1 := dirVec_unit ha
    have hw : w 0 ^ 2 + w 1 ^ 2 = 1 := dirVec_unit hb
    have hz : z 0 ^ 2 + z 1 ^ 2 = 1 := dirVec_unit hc
    have hdot_eq : ∀ p q : Plane, v ≠ p → v ≠ q →
        dot2 (p - v) (q - v) / (dist v p * dist v q) = dot2 (dirVec v p) (dirVec v q) := by
      intro p q hp hq
      have hdp : 0 < dist v p := dist_pos.mpr hp
      have hdq : 0 < dist v q := dist_pos.mpr hq
      simp only [dirVec, dot2, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp [ne_of_gt hdp, ne_of_gt hdq]
    have hdot_le1 : ∀ x y : Plane, x 0 ^ 2 + x 1 ^ 2 = 1 → y 0 ^ 2 + y 1 ^ 2 = 1 →
        -1 ≤ dot2 x y ∧ dot2 x y ≤ 1 := by
      intro x y hx hy
      have hlag : dot2 x y ^ 2 + cross2 x y ^ 2 = (x 0 ^ 2 + x 1 ^ 2) * (y 0 ^ 2 + y 1 ^ 2) := by
        simp only [dot2, cross2]; ring
      rw [hx, hy, mul_one] at hlag
      have hsq : dot2 x y ^ 2 ≤ 1 := by nlinarith [sq_nonneg (cross2 x y)]
      constructor <;> nlinarith
    have hcuw : Real.cos α = dot2 u w := by
      simp only [α, unorientedAngle, hdot_eq a b ha hb]
      exact Real.cos_arccos (hdot_le1 u w hu hw).1 (hdot_le1 u w hu hw).2
    have hcwz : Real.cos β = dot2 w z := by
      simp only [β, unorientedAngle, hdot_eq b c hb hc]
      exact Real.cos_arccos (hdot_le1 w z hw hz).1 (hdot_le1 w z hw hz).2
    have hsuw_sq : Real.sin α ^ 2 = cross2 u w ^ 2 := by
      have h1 := Real.sin_sq_add_cos_sq α
      have hlag : dot2 u w ^ 2 + cross2 u w ^ 2 = (u 0 ^ 2 + u 1 ^ 2) * (w 0 ^ 2 + w 1 ^ 2) := by
        simp only [dot2, cross2]; ring
      rw [hu, hw, mul_one, ← hcuw] at hlag
      linarith
    have hswz_sq : Real.sin β ^ 2 = cross2 w z ^ 2 := by
      have h1 := Real.sin_sq_add_cos_sq β
      have hlag : dot2 w z ^ 2 + cross2 w z ^ 2 = (w 0 ^ 2 + w 1 ^ 2) * (z 0 ^ 2 + z 1 ^ 2) := by
        simp only [dot2, cross2]; ring
      rw [hw, hz, mul_one, ← hcwz] at hlag
      linarith
    have hsin_prod : cross2 u w * cross2 w z ≤ Real.sin α * Real.sin β := by
      have hs1 : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0 hαpi
      have hs2 : 0 ≤ Real.sin β := Real.sin_nonneg_of_nonneg_of_le_pi hβ0 hβpi
      have hsq : (cross2 u w * cross2 w z) ^ 2 = (Real.sin α * Real.sin β) ^ 2 := by
        calc (cross2 u w * cross2 w z) ^ 2 = cross2 u w ^ 2 * cross2 w z ^ 2 := by ring
          _ = Real.sin α ^ 2 * Real.sin β ^ 2 := by rw [hsuw_sq, hswz_sq]
          _ = (Real.sin α * Real.sin β) ^ 2 := by ring
      nlinarith [mul_nonneg hs1 hs2]
    have hrot_id : (w 0 ^ 2 + w 1 ^ 2) * dot2 u z =
        dot2 u w * dot2 w z - cross2 u w * cross2 w z := by
      simp only [dot2, cross2]; ring
    rw [hw, one_mul] at hrot_id
    have hcos_le : Real.cos (α + β) ≤ dot2 u z := by
      rw [Real.cos_add, hcuw, hcwz, hrot_id]
      linarith
    have htarget : unorientedAngle v a c = Real.arccos (dot2 u z) := by
      simp only [unorientedAngle, hdot_eq a c ha hc]; rfl
    rw [htarget, ← Real.arccos_cos (by linarith) (le_of_lt hpi)]
    exact Real.arccos_le_arccos hcos_le

/-- **Gate 11B Fix #1 (`C11-A` Triangulation Closure):**
If a reflex/flat vertex `v₂` of a penny unit 5-cycle is incident to a single triangulation
diagonal `[v₂, v₀]` (splitting its interior angle `≥ π` into `∠ v₁ v₂ v₀ + ∠ v₀ v₂ v₃`),
then `unorientedAngle_triangle` automatically supplies `hreflex`, forcing BOTH chords
`dist v₂ v₀ = 1 ∧ dist v₂ v₄ = 1` (symmetrically for `[v₂, v₄]`)! -/
theorem penny_five_cycle_reflex_of_one_diag_left {v₀ v₁ v₂ v₃ v₄ : Plane}
    (h01 : dist v₀ v₁ = 1) (h12 : dist v₁ v₂ = 1) (h23 : dist v₂ v₃ = 1)
    (h34 : dist v₃ v₄ = 1) (h40 : dist v₄ v₀ = 1)
    (hv20 : 1 ≤ dist v₂ v₀) (hv24 : 1 ≤ dist v₂ v₄)
    (hsplit : Real.pi ≤ unorientedAngle v₂ v₁ v₀ + unorientedAngle v₂ v₀ v₃) :
    dist v₂ v₀ = 1 ∧ dist v₂ v₄ = 1 := by
  have hv20_ne : v₂ ≠ v₀ := fun h => by subst h; simp at hv20; linarith
  have hv24_ne : v₂ ≠ v₄ := fun h => by subst h; simp at hv24; linarith
  have hv23_ne : v₂ ≠ v₃ := fun h => by subst h; simp at h23
  have htri := unorientedAngle_triangle hv20_ne hv24_ne hv23_ne
  exact penny_five_cycle_reflex_forces_chords h01 h12 h23 h34 h40 hv20 hv24 (by linarith)

/-- Symmetric right-diagonal version (`[v₂, v₄]` splitting `≥ π` into `∠ v₁ v₂ v₄ + ∠ v₄ v₂ v₃`). -/
theorem penny_five_cycle_reflex_of_one_diag_right {v₀ v₁ v₂ v₃ v₄ : Plane}
    (h01 : dist v₀ v₁ = 1) (h12 : dist v₁ v₂ = 1) (h23 : dist v₂ v₃ = 1)
    (h34 : dist v₃ v₄ = 1) (h40 : dist v₄ v₀ = 1)
    (hv20 : 1 ≤ dist v₂ v₀) (hv24 : 1 ≤ dist v₂ v₄)
    (hsplit : Real.pi ≤ unorientedAngle v₂ v₁ v₄ + unorientedAngle v₂ v₄ v₃) :
    dist v₂ v₀ = 1 ∧ dist v₂ v₄ = 1 := by
  have hv21_ne : v₂ ≠ v₁ := fun h => by subst h; simp at h12
  have hv20_ne : v₂ ≠ v₀ := fun h => by subst h; simp at hv20; linarith
  have hv24_ne : v₂ ≠ v₄ := fun h => by subst h; simp at hv24; linarith
  have htri := unorientedAngle_triangle hv21_ne hv20_ne hv24_ne
  exact penny_five_cycle_reflex_forces_chords h01 h12 h23 h34 h40 hv20 hv24 (by linarith)

/-- **Gate 11B Fix #2 (`C11-C` Chord-Free Penny 5-Face Bridge — No Same-Side Apex on a Penny Rhombus):**
Let `(v₀, v₂, v₃, v₄)` be a penny unit rhombus (`dist = 1` on all 4 edges, `dist v₂ v₄ ≥ 1`,
`dist v₀ v₃ ≥ 1`), and let `v₁` be an equilateral apex on `[v₀, v₂]` (`dist v₀ v₁ = dist v₂ v₁ = 1`)
lying on the SAME side of `[v₀, v₂]` as `v₄` (`cross2 (v₂ - v₀) (v₁ - v₀) * cross2 (v₂ - v₀) (v₄ - v₀) > 0`).
Then `dist v₁ v₄ ^ 2 + dist v₁ v₃ ^ 2 ≤ 1` — hence it is IMPOSSIBLE to have both
`1 ≤ dist v₁ v₄` and `1 ≤ dist v₁ v₃`! Thus a bounded penny 5-face CANNOT be "rhombus minus triangle". -/
theorem penny_rhombus_no_same_side_apex {v₀ v₁ v₂ v₃ v₄ : Plane}
    (h02 : dist v₀ v₂ = 1) (h23 : dist v₂ v₃ = 1) (h34 : dist v₃ v₄ = 1) (h40 : dist v₄ v₀ = 1)
    (h01 : dist v₀ v₁ = 1) (h21 : dist v₂ v₁ = 1)
    (hd24 : 1 ≤ dist v₂ v₄) (hd03 : 1 ≤ dist v₀ v₃)
    (hside : 0 < cross2 (v₂ - v₀) (v₁ - v₀) * cross2 (v₂ - v₀) (v₄ - v₀)) :
    dist v₁ v₄ ^ 2 + dist v₁ v₃ ^ 2 ≤ 1 := by
  have h03_ne : v₀ ≠ v₃ := fun h => by subst h; simp at hd03; linarith
  have h24_ne : v₂ ≠ v₄ := fun h => by subst h; simp at hd24; linarith
  obtain ⟨_, hpar⟩ := unit_quad_is_parallelogram h02 h23 h34 h40 h03_ne h24_ne
  -- Work in the orthonormal frame `(e, e⊥)` with `e = v₂ - v₀`, `u = v₄ - v₀`, `a = v₁ - v₀`
  set ex := v₂ 0 - v₀ 0
  set ey := v₂ 1 - v₀ 1
  set ux := v₄ 0 - v₀ 0
  set uy := v₄ 1 - v₀ 1
  set ax := v₁ 0 - v₀ 0
  set ay := v₁ 1 - v₀ 1
  have he1 : ex ^ 2 + ey ^ 2 = 1 := by rw [dist_sq_coords, h02]; norm_num
  have hu1 : ux ^ 2 + uy ^ 2 = 1 := by
    have : (v₀ 0 - v₄ 0) ^ 2 + (v₀ 1 - v₄ 1) ^ 2 = 1 := by rw [dist_sq_coords, h40]; norm_num
    nlinarith
  have ha1 : ax ^ 2 + ay ^ 2 = 1 := by rw [dist_sq_coords, h01]; norm_num
  have h21_sq : (ax - ex) ^ 2 + (ay - ey) ^ 2 = 1 := by
    have : (v₁ 0 - v₂ 0) ^ 2 + (v₁ 1 - v₂ 1) ^ 2 = 1 := by rw [dist_sq_coords, h21]; norm_num
    have hx : ax - ex = v₁ 0 - v₂ 0 := by simp [ax, ex]
    have hy : ay - ey = v₁ 1 - v₂ 1 := by simp [ay, ey]
    rw [hx, hy]; exact this
  have hdot_ea : ex * ax + ey * ay = 1 / 2 := by
    have hid : (ax - ex) ^ 2 + (ay - ey) ^ 2 = (ax ^ 2 + ay ^ 2) + (ex ^ 2 + ey ^ 2) - 2 * (ex * ax + ey * ay) := by ring
    linarith [hid, he1, ha1, h21_sq]
  have hcr_ea_sq : (ex * ay - ey * ax) ^ 2 = 3 / 4 := by
    have : (ex * ax + ey * ay) ^ 2 + (ex * ay - ey * ax) ^ 2 =
        (ex ^ 2 + ey ^ 2) * (ax ^ 2 + ay ^ 2) := by ring
    rw [he1, ha1, hdot_ea] at this; linarith
  -- Coordinates `c = e · u`, `s = e × u`
  set c := ex * ux + ey * uy
  set s := ex * uy - ey * ux
  have hcs1 : c ^ 2 + s ^ 2 = 1 := by
    have : c ^ 2 + s ^ 2 = (ex ^ 2 + ey ^ 2) * (ux ^ 2 + uy ^ 2) := by simp only [c, s]; ring
    rw [he1, hu1] at this; linarith
  have hc_le : c ≤ 1 / 2 := by
    have h24sq : 1 ≤ (ux - ex) ^ 2 + (uy - ey) ^ 2 := by
      have : 1 ≤ (v₄ 0 - v₂ 0) ^ 2 + (v₄ 1 - v₂ 1) ^ 2 := by rw [dist_sq_coords]; exact one_le_pow₀ hd24
      have hx : ux - ex = v₄ 0 - v₂ 0 := by simp [ux, ex]
      have hy : uy - ey = v₄ 1 - v₂ 1 := by simp [uy, ey]
      rw [hx, hy]; exact this
    have hid : (ux - ex) ^ 2 + (uy - ey) ^ 2 = (ux ^ 2 + uy ^ 2) + (ex ^ 2 + ey ^ 2) - 2 * c := by simp only [c]; ring
    linarith [hid, he1, hu1, h24sq]
  have hv3_eq : v₃ 0 - v₀ 0 = ex + ux ∧ v₃ 1 - v₀ 1 = ey + uy := by
    have h0 := congrArg (fun p : Plane => p 0) hpar
    have h1 := congrArg (fun p : Plane => p 1) hpar
    simp only [PiLp.sub_apply] at h0 h1
    exact ⟨by simp only [ex, ux]; linarith, by simp only [ey, uy]; linarith⟩
  have hc_ge : -(1 / 2 : ℝ) ≤ c := by
    have h03sq : 1 ≤ (ex + ux) ^ 2 + (ey + uy) ^ 2 := by
      have : 1 ≤ (v₃ 0 - v₀ 0) ^ 2 + (v₃ 1 - v₀ 1) ^ 2 := by rw [dist_sq_coords]; exact one_le_pow₀ hd03
      rwa [hv3_eq.1, hv3_eq.2] at this
    have hid : (ex + ux) ^ 2 + (ey + uy) ^ 2 = (ex ^ 2 + ey ^ 2) + (ux ^ 2 + uy ^ 2) + 2 * c := by simp only [c]; ring
    linarith [hid, he1, hu1, h03sq]
  have hs_sq : 3 / 4 ≤ s ^ 2 := by
    have hc2 : c ^ 2 ≤ 1 / 4 := by
      have : 0 ≤ (1 / 2 - c) * (c + 1 / 2) := mul_nonneg (by linarith) (by linarith)
      linarith
    linarith [hcs1, hc2]
  -- Same-side product `p := (e × a) * (e × u) > 0` satisfies `p² = (3/4) s² ≥ 9/16`, hence `p ≥ 3/4`!
  set p := (ex * ay - ey * ax) * s
  have hp_pos : 0 < p := by
    simpa only [p, s, cross2, PiLp.sub_apply, ex, ey, ax, ay, ux, uy] using hside
  have hp_sq : 9 / 16 ≤ p ^ 2 := by
    have : p ^ 2 = (ex * ay - ey * ax) ^ 2 * s ^ 2 := by simp only [p]; ring
    rw [this, hcr_ea_sq]; linarith [hs_sq]
  have hp_ge : 3 / 4 ≤ p := by
    by_contra hlt; push Not at hlt
    have : 0 < (3 / 4 - p) * (3 / 4 + p) := mul_pos (by linarith) (by linarith)
    linarith [hp_sq]
  -- Exact identity: `‖v₁ - v₄‖² + ‖v₁ - v₃‖² = 4 - 4 * p`!
  have h14 : dist v₁ v₄ ^ 2 = (ux - ax) ^ 2 + (uy - ay) ^ 2 := by
    rw [← dist_sq_coords]
    have hx : v₄ 0 - v₁ 0 = ux - ax := by simp [ux, ax]
    have hy : v₄ 1 - v₁ 1 = uy - ay := by simp [uy, ay]
    rw [hx, hy]
  have h13 : dist v₁ v₃ ^ 2 = (ex + ux - ax) ^ 2 + (ey + uy - ay) ^ 2 := by
    rw [← dist_sq_coords]
    have hx : v₃ 0 - v₁ 0 = ex + ux - ax := by linarith [hv3_eq.1]
    have hy : v₃ 1 - v₁ 1 = ey + uy - ay := by linarith [hv3_eq.2]
    rw [hx, hy]
  have hdot_au : ax * ux + ay * uy = (1 / 2) * c + p := by
    have hrot : (ex ^ 2 + ey ^ 2) * (ax * ux + ay * uy) =
        (ex * ax + ey * ay) * (ex * ux + ey * uy) + (ex * ay - ey * ax) * (ex * uy - ey * ux) := by ring
    rw [he1, one_mul, hdot_ea] at hrot
    simpa only [c, s, p] using hrot
  have hsum_id : dist v₁ v₄ ^ 2 + dist v₁ v₃ ^ 2 = 4 - 4 * p := by
    rw [h14, h13]
    have hexp : (ux - ax) ^ 2 + (uy - ay) ^ 2 + ((ex + ux - ax) ^ 2 + (ey + uy - ay) ^ 2) =
        (ex ^ 2 + ey ^ 2) + 2 * (ux ^ 2 + uy ^ 2) + 2 * (ax ^ 2 + ay ^ 2) +
        2 * (ex * ux + ey * uy) - 2 * (ex * ax + ey * ay) - 4 * (ax * ux + ay * uy) := by ring
    rw [hexp, he1, hu1, ha1, hdot_ea, hdot_au]
    simp only [c]; ring
  linarith

end Erdos1066.ShellBounds
