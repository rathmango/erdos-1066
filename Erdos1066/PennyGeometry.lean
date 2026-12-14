module

public import Erdos1066.CohomologyV6

@[expose] public section

/-!
# Cycle 10/11 Penny-Graph Geometry & Reducibility Foundations

Zero-`sorry`, zero-`native_decide`, standard-axiom Lean 4 formalization of:
1. **Empty Interior of Unit Triangles & Unit Rhombi (`triangle_covering_radius`,
   `rhombus_covering_radius`):**
   Every point in the convex hull of a unit equilateral triangle lies within distance `1 / √3 < 1`
   of a vertex; every point in a unit rhombus (`a + c = b + d`) lies within distance `1 / √2 < 1`
   of a vertex (via the one-line algebraic identity `(t₁ + t₂ + t₃)² - 2(t₁t₂ + t₂t₃ + 2t₁t₃) =
   (t₁ - t₃)² + t₂² ≥ 0`). Hence bounded 3-faces and 4-faces of any penny graph contain NO other
   vertices of `X` in their interiors (`Theorem V6` & `Out5` geometric core).
2. **2-Corner `120°` Unit Pentagon Law (`unit_pentagon_not_three_120_consec`,
   `unit_pentagon_not_three_120_split`):**
   In any unit-edge 5-cycle `(v₀, v₁, v₂, v₃, v₄)` in `ℝ²`, no three vertices can all have
   `120°` convex left turns (equivalently `dot2 (prev - v) (next - v) = -1/2` with consistent
   orientation): three consecutive `120°` turns force `dist² v₀ v₄ = 3 ≠ 1`, while two
   consecutive plus the opposite `120°` turn force `4 = dist² v₁ v₃ = 3`.
3. **Reverse-BFS 1-Deletion 3-Coloring Extension (`r1_bfs_extend`):**
   If a finite vertex list `L` can be peeled from `G \ {v}` so each vertex has `≤ 2` neighbors
   remaining outside `{v}` and the prefix already peeled, then every proper 3-coloring of
   `G \ ({v} ∪ L)` extends greedily to a proper 3-coloring of `G \ {v}`.
-/

namespace Erdos1066.PennyGeometry

open SimpleGraph
open Erdos1066
open Erdos1066.CohomologyV6
open Erdos1066.Lower5_19.PolygonalJordan

/-! ## Section 1: Exact Covering Radii of Unit Triangles (`1/√3`) and Unit Rhombi (`1/√2`) -/

/-- Barycentric weighted squared-distance identity in `ℝ²`:
for `p = t₁ a + t₂ b + t₃ c` with `t₁ + t₂ + t₃ = 1`,
`t₁ ‖p - a‖² + t₂ ‖p - b‖² + t₃ ‖p - c‖² = t₁t₂ ‖a - b‖² + t₂t₃ ‖b - c‖² + t₃t₁ ‖c - a‖²`. -/
private lemma barycentric_dist_sq_identity (a b c p : Plane) (t₁ t₂ t₃ : ℝ)
    (ht : t₁ + t₂ + t₃ = 1)
    (hp0 : p 0 = t₁ * a 0 + t₂ * b 0 + t₃ * c 0)
    (hp1 : p 1 = t₁ * a 1 + t₂ * b 1 + t₃ * c 1) :
    t₁ * dist p a ^ 2 + t₂ * dist p b ^ 2 + t₃ * dist p c ^ 2 =
      t₁ * t₂ * dist a b ^ 2 + t₂ * t₃ * dist b c ^ 2 + t₃ * t₁ * dist c a ^ 2 := by
  rw [← dist_sq_coords (p := p) (q := a), ← dist_sq_coords (p := p) (q := b),
      ← dist_sq_coords (p := p) (q := c), ← dist_sq_coords (p := a) (q := b),
      ← dist_sq_coords (p := b) (q := c), ← dist_sq_coords (p := c) (q := a)]
  rw [hp0, hp1]
  have h0 :
      t₁ * (a 0 - (t₁ * a 0 + t₂ * b 0 + t₃ * c 0)) ^ 2 +
      t₂ * (b 0 - (t₁ * a 0 + t₂ * b 0 + t₃ * c 0)) ^ 2 +
      t₃ * (c 0 - (t₁ * a 0 + t₂ * b 0 + t₃ * c 0)) ^ 2 -
      (t₁ * t₂ * (b 0 - a 0) ^ 2 + t₂ * t₃ * (c 0 - b 0) ^ 2 + t₃ * t₁ * (a 0 - c 0) ^ 2) =
      (t₁ + t₂ + t₃ - 1) * (t₁ * a 0 + t₂ * b 0 + t₃ * c 0) ^ 2 -
      2 * (t₁ + t₂ + t₃ - 1) * (t₁ * a 0 + t₂ * b 0 + t₃ * c 0) * (t₁ * a 0 + t₂ * b 0 + t₃ * c 0) +
      (t₁ + t₂ + t₃ - 1) * (t₁ * a 0 ^ 2 + t₂ * b 0 ^ 2 + t₃ * c 0 ^ 2) := by
    have h1 : t₁ + t₂ + t₃ = 1 := ht
    -- Direct polynomial identity under t₁ + t₂ + t₃ = 1:
    have ht1 : t₁ = 1 - t₂ - t₃ := by linarith
    rw [ht1]; ring
  have h1 :
      t₁ * (a 1 - (t₁ * a 1 + t₂ * b 1 + t₃ * c 1)) ^ 2 +
      t₂ * (b 1 - (t₁ * a 1 + t₂ * b 1 + t₃ * c 1)) ^ 2 +
      t₃ * (c 1 - (t₁ * a 1 + t₂ * b 1 + t₃ * c 1)) ^ 2 -
      (t₁ * t₂ * (b 1 - a 1) ^ 2 + t₂ * t₃ * (c 1 - b 1) ^ 2 + t₃ * t₁ * (a 1 - c 1) ^ 2) =
      0 := by
    have ht1 : t₁ = 1 - t₂ - t₃ := by linarith
    rw [ht1]; ring
  have h0' :
      t₁ * (a 0 - (t₁ * a 0 + t₂ * b 0 + t₃ * c 0)) ^ 2 +
      t₂ * (b 0 - (t₁ * a 0 + t₂ * b 0 + t₃ * c 0)) ^ 2 +
      t₃ * (c 0 - (t₁ * a 0 + t₂ * b 0 + t₃ * c 0)) ^ 2 -
      (t₁ * t₂ * (b 0 - a 0) ^ 2 + t₂ * t₃ * (c 0 - b 0) ^ 2 + t₃ * t₁ * (a 0 - c 0) ^ 2) = 0 := by
    have ht1 : t₁ = 1 - t₂ - t₃ := by linarith
    rw [ht1]; ring
  linarith

/-- **Triangle Covering Radius (`1 / √3 < 1`):**
Every convex combination `p` of a unit equilateral triangle `(a, b, c)` has squared distance `≤ 1/3`
to at least one vertex, hence strictly `< 1`. -/
theorem triangle_covering_radius {a b c p : Plane}
    (hab : dist a b = 1) (hbc : dist b c = 1) (hca : dist c a = 1)
    {t₁ t₂ t₃ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht₃ : 0 ≤ t₃)
    (ht : t₁ + t₂ + t₃ = 1)
    (hp : p = t₁ • a + t₂ • b + t₃ • c) :
    dist p a ^ 2 ≤ 1 / 3 ∨ dist p b ^ 2 ≤ 1 / 3 ∨ dist p c ^ 2 ≤ 1 / 3 := by
  have hp0 : p 0 = t₁ * a 0 + t₂ * b 0 + t₃ * c 0 := by rw [hp]; simp
  have hp1 : p 1 = t₁ * a 1 + t₂ * b 1 + t₃ * c 1 := by rw [hp]; simp
  have hid := barycentric_dist_sq_identity a b c p t₁ t₂ t₃ ht hp0 hp1
  rw [hab, hbc, hca] at hid
  have hle : t₁ * t₂ + t₂ * t₃ + t₃ * t₁ ≤ 1 / 3 := by
    have hsq : 0 ≤ (t₁ - t₂) ^ 2 + (t₂ - t₃) ^ 2 + (t₃ - t₁) ^ 2 := by positivity
    nlinarith [ht, hsq]
  have hsum : t₁ * dist p a ^ 2 + t₂ * dist p b ^ 2 + t₃ * dist p c ^ 2 ≤ 1 / 3 := by
    nlinarith [hid, hle]
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨ha, hb, hc⟩
  have h1 : t₁ * (1 / 3) ≤ t₁ * dist p a ^ 2 := by nlinarith
  have h2 : t₂ * (1 / 3) ≤ t₂ * dist p b ^ 2 := by nlinarith
  have h3 : t₃ * (1 / 3) ≤ t₃ * dist p c ^ 2 := by nlinarith
  -- Strict inequality because at least one tᵢ > 0:
  have hstrict : (t₁ + t₂ + t₃) * (1 / 3) < t₁ * dist p a ^ 2 + t₂ * dist p b ^ 2 + t₃ * dist p c ^ 2 := by
    by_cases h1p : 0 < t₁
    · nlinarith
    · by_cases h2p : 0 < t₂
      · nlinarith
      · have h3p : 0 < t₃ := by linarith
        nlinarith
  linarith

/-- Helper: in any triangle `(a, b, c)` with `dist a b = 1`, `dist b c = 1`, and `dist c a ^ 2 ≤ 2`,
every convex combination `p` has squared distance `≤ 1/2` to at least one vertex. -/
theorem short_diag_triangle_covering {a b c p : Plane}
    (hab : dist a b = 1) (hbc : dist b c = 1) (hca : dist c a ^ 2 ≤ 2)
    {t₁ t₂ t₃ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht₃ : 0 ≤ t₃)
    (ht : t₁ + t₂ + t₃ = 1)
    (hp : p = t₁ • a + t₂ • b + t₃ • c) :
    dist p a ^ 2 ≤ 1 / 2 ∨ dist p b ^ 2 ≤ 1 / 2 ∨ dist p c ^ 2 ≤ 1 / 2 := by
  have hp0 : p 0 = t₁ * a 0 + t₂ * b 0 + t₃ * c 0 := by rw [hp]; simp
  have hp1 : p 1 = t₁ * a 1 + t₂ * b 1 + t₃ * c 1 := by rw [hp]; simp
  have hid := barycentric_dist_sq_identity a b c p t₁ t₂ t₃ ht hp0 hp1
  rw [hab, hbc] at hid
  have hbound : t₁ * t₂ * 1 ^ 2 + t₂ * t₃ * 1 ^ 2 + t₃ * t₁ * dist c a ^ 2 ≤
      t₁ * t₂ + t₂ * t₃ + 2 * t₃ * t₁ := by
    have hnn : 0 ≤ t₃ * t₁ := mul_nonneg ht₃ ht₁
    nlinarith [hca, hnn]
  -- One-line identity: (t₁ + t₂ + t₃)² - 2(t₁t₂ + t₂t₃ + 2t₃t₁) = (t₁ - t₃)² + t₂² ≥ 0!
  have hhalf : t₁ * t₂ + t₂ * t₃ + 2 * t₃ * t₁ ≤ 1 / 2 := by
    have hsq : 0 ≤ (t₁ - t₃) ^ 2 + t₂ ^ 2 := by positivity
    have hid2 : (t₁ + t₂ + t₃) ^ 2 - 2 * (t₁ * t₂ + t₂ * t₃ + 2 * t₃ * t₁) =
        (t₁ - t₃) ^ 2 + t₂ ^ 2 := by ring
    rw [ht] at hid2
    linarith
  have hsum : t₁ * dist p a ^ 2 + t₂ * dist p b ^ 2 + t₃ * dist p c ^ 2 ≤ 1 / 2 := by
    linarith
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨ha, hb, hc⟩
  have hstrict : (t₁ + t₂ + t₃) * (1 / 2) < t₁ * dist p a ^ 2 + t₂ * dist p b ^ 2 + t₃ * dist p c ^ 2 := by
    by_cases h1p : 0 < t₁
    · nlinarith
    · by_cases h2p : 0 < t₂
      · nlinarith
      · have h3p : 0 < t₃ := by linarith
        nlinarith
  linarith

/-- **Rhombus Covering Radius (`1 / √2 < 1`):**
For any non-degenerate unit rhombus `(a, b, c, d)` (`a ≠ c`, `b ≠ d`), EVERY point `p` in the
parallelogram `{a + s(b - a) + t(d - a) : s, t ∈ [0, 1]}` has squared distance `≤ 1/2` (hence
distance `< 1`) to at least one of `{a, b, c, d}`. -/
theorem rhombus_covering_radius {a b c d p : Plane}
    (hab : dist a b = 1) (hbc : dist b c = 1) (hcd : dist c d = 1) (hda : dist d a = 1)
    (hac : a ≠ c) (hbd : b ≠ d)
    {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hp : p = a + s • (b - a) + t • (d - a)) :
    dist p a ^ 2 ≤ 1 / 2 ∨ dist p b ^ 2 ≤ 1 / 2 ∨ dist p c ^ 2 ≤ 1 / 2 ∨ dist p d ^ 2 ≤ 1 / 2 := by
  obtain ⟨hpar1, _⟩ := unit_quad_is_parallelogram hab hbc hcd hda hac hbd
  -- Parallelogram law: dist(a, c)² + dist(b, d)² = 4, so at least one diagonal has sq ≤ 2!
  have hc_eq : c = b + d - a := by
    ext i; have hi := congrArg (fun q : Plane => q i) hpar1
    simp only [PiLp.add_apply, PiLp.sub_apply] at hi ⊢; linarith
  have hdiag_sum : dist c a ^ 2 + dist b d ^ 2 = 4 := by
    rw [← dist_sq_coords (p := c) (q := a), ← dist_sq_coords (p := b) (q := d)]
    have h1 : (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 = 1 := by rw [dist_sq_coords, hab]; norm_num
    have h4 : (d 0 - a 0) ^ 2 + (d 1 - a 1) ^ 2 = 1 := by
      have : (a 0 - d 0) ^ 2 + (a 1 - d 1) ^ 2 = 1 := by rw [dist_sq_coords, hda]; norm_num
      nlinarith
    have hc0 : c 0 = b 0 + d 0 - a 0 := by rw [hc_eq]; simp
    have hc1 : c 1 = b 1 + d 1 - a 1 := by rw [hc_eq]; simp
    rw [hc0, hc1]
    nlinarith [h1, h4]
  by_cases hbd2 : dist b d ^ 2 ≤ 2
  · -- Split along diagonal `b - d`: either `s + t ≤ 1` (in △(b, a, d)) or `s + t ≥ 1` (in △(b, c, d))!
    by_cases hst : s + t ≤ 1
    · have hp_tri : p = s • b + (1 - s - t) • a + t • d := by
        rw [hp]; ext i; simp; ring
      have hcov := short_diag_triangle_covering (by simpa [dist_comm] using hab)
        (by simpa [dist_comm] using hda) (by simpa [dist_comm] using hbd2)
        hs0 (by linarith) ht0 (by ring) hp_tri
      rcases hcov with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h))
    · have hp_tri : p = (1 - t) • b + (s + t - 1) • c + (1 - s) • d := by
        rw [hp, hc_eq]; ext i; simp; ring
      have hcov := short_diag_triangle_covering hbc hcd (by simpa [dist_comm] using hbd2)
        (by linarith) (by linarith) (by linarith) (by ring) hp_tri
      rcases hcov with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
  · -- Otherwise `dist c a ^ 2 ≤ 2`! Split along diagonal `a - c`: either `t ≤ s` (in △(a, b, c)) or `s ≤ t` (in △(a, d, c))!
    have hca2 : dist c a ^ 2 ≤ 2 := by linarith
    by_cases hts : t ≤ s
    · have hp_tri : p = (1 - s) • a + (s - t) • b + t • c := by
        rw [hp, hc_eq]; ext i; simp; ring
      have hcov := short_diag_triangle_covering hab hbc hca2
        (by linarith) (by linarith) ht0 (by ring) hp_tri
      rcases hcov with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · have hp_tri : p = (1 - t) • a + (t - s) • d + s • c := by
        rw [hp, hc_eq]; ext i; simp; ring
      have hcov := short_diag_triangle_covering (by simpa [dist_comm] using hda)
        (by simpa [dist_comm] using hcd) hca2
        (by linarith) (by linarith) hs0 (by ring) hp_tri
      rcases hcov with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inl h))

/-! ## Section 2: 2-Corner `120°` Unit Pentagon Law (`EFA-4` Geometric Core) -/

/-- Exact vector rotation by `+60°` (`(1/2) u + (√3/2) rot90 u`) on `Plane`. -/
noncomputable def rot60 (u : Plane) : Plane :=
  !₂[(1 / 2 : ℝ) * u 0 - (Real.sqrt 3 / 2) * u 1,
     (Real.sqrt 3 / 2) * u 0 + (1 / 2 : ℝ) * u 1]

/-- Exact vector rotation by `-60°` (`(1/2) u - (√3/2) rot90 u`) on `Plane` (CW mirror of `rot60`). -/
noncomputable def rotNeg60 (u : Plane) : Plane :=
  !₂[(1 / 2 : ℝ) * u 0 + (Real.sqrt 3 / 2) * u 1,
     -(Real.sqrt 3 / 2) * u 0 + (1 / 2 : ℝ) * u 1]

/-- Unsigned `120°` corner predicate between unit incoming edge `e₁ = v - u` and unit outgoing edge
`e₂ = w - v`: `e₂` is either `rot60 e₁` (`+60°` CCW turn) or `rotNeg60 e₁` (`-60°` CW turn),
equivalently `dot2 (u - v) (w - v) = -1/2` for unit edges. -/
lemma unit_120_iff_rot_pm60 {e₁ e₂ : Plane}
    (h1 : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1) (h2 : e₂ 0 ^ 2 + e₂ 1 ^ 2 = 1)
    (hdot : dot2 (-e₁) e₂ = -(1 / 2 : ℝ)) :
    e₂ = rot60 e₁ ∨ e₂ = rotNeg60 e₁ := by
  simp only [dot2, PiLp.neg_apply] at hdot
  have hd : e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1 = 1 / 2 := by linarith
  have hcr2 : (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0) ^ 2 = 3 / 4 := by nlinarith [h1, h2, hd]
  have hsq3 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hfac : (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0 - Real.sqrt 3 / 2) *
      (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0 + Real.sqrt 3 / 2) = 0 := by nlinarith [hcr2, hsq3]
  rcases mul_eq_zero.mp hfac with hpos | hneg
  · left
    have hcr : e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0 = Real.sqrt 3 / 2 := by linarith
    ext i; fin_cases i
    · change e₂ 0 = (1 / 2) * e₁ 0 - (Real.sqrt 3 / 2) * e₁ 1
      have : (e₁ 0 ^ 2 + e₁ 1 ^ 2) * e₂ 0 = e₁ 0 * (e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1) - e₁ 1 * (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0) := by ring
      rw [h1, hd, hcr] at this; linarith
    · change e₂ 1 = (Real.sqrt 3 / 2) * e₁ 0 + (1 / 2) * e₁ 1
      have : (e₁ 0 ^ 2 + e₁ 1 ^ 2) * e₂ 1 = e₁ 1 * (e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1) + e₁ 0 * (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0) := by ring
      rw [h1, hd, hcr] at this; linarith
  · right
    have hcr : e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0 = -(Real.sqrt 3 / 2) := by linarith
    ext i; fin_cases i
    · change e₂ 0 = (1 / 2) * e₁ 0 + (Real.sqrt 3 / 2) * e₁ 1
      have : (e₁ 0 ^ 2 + e₁ 1 ^ 2) * e₂ 0 = e₁ 0 * (e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1) - e₁ 1 * (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0) := by ring
      rw [h1, hd, hcr] at this; linarith
    · change e₂ 1 = -(Real.sqrt 3 / 2) * e₁ 0 + (1 / 2) * e₁ 1
      have : (e₁ 0 ^ 2 + e₁ 1 ^ 2) * e₂ 1 = e₁ 1 * (e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1) + e₁ 0 * (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0) := by ring
      rw [h1, hd, hcr] at this; linarith

/-- Pure-`ℝ` 2D rotation-chain helper: for any `rt` with `rt ^ 2 = 3 / 4`, four consecutive unit
steps turning by `s₁, s₂, s₃ ∈ {+1, -1}` multiples of `60°` satisfy `‖sum‖² ∈ {3, 9, 12} ≠ 1`. -/
private lemma four_step_pm60_norm_sq {ux uy rt s₁ s₂ s₃ : ℝ}
    (hu : ux ^ 2 + uy ^ 2 = 1) (hrt : rt ^ 2 = 3 / 4)
    (hs1 : s₁ = 1 ∨ s₁ = -1) (hs2 : s₂ = 1 ∨ s₂ = -1) (hs3 : s₃ = 1 ∨ s₃ = -1) :
    let x1 := (1 / 2) * ux - s₁ * rt * uy
    let y1 := s₁ * rt * ux + (1 / 2) * uy
    let x2 := (1 / 2) * x1 - s₂ * rt * y1
    let y2 := s₂ * rt * x1 + (1 / 2) * y1
    let x3 := (1 / 2) * x2 - s₃ * rt * y2
    let y3 := s₃ * rt * x2 + (1 / 2) * y2
    (ux + x1 + x2 + x3) ^ 2 + (uy + y1 + y2 + y3) ^ 2 ≠ 1 := by
  intro x1 y1 x2 y2 x3 y3
  have hnorm : ∀ A B : ℝ, (A * ux - B * uy) ^ 2 + (B * ux + A * uy) ^ 2 = A ^ 2 + B ^ 2 := by
    intro A B
    have hid : (A * ux - B * uy) ^ 2 + (B * ux + A * uy) ^ 2 = (A ^ 2 + B ^ 2) * (ux ^ 2 + uy ^ 2) := by ring
    rw [hid, hu, mul_one]
  have hrt3 : rt ^ 3 = (3 / 4) * rt := by calc rt ^ 3 = rt * rt ^ 2 := by ring
    _ = (3 / 4) * rt := by rw [hrt]; ring
  rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> rcases hs3 with rfl | rfl
  · -- (+, +, +): A = 0, B = 2*rt => 3
    have hx : ux + x1 + x2 + x3 = 0 * ux - (2 * rt) * uy := by
      dsimp only [x3, y3, x2, y2, x1, y1]; ring_nf; rw [hrt, hrt3]; ring
    have hy : uy + y1 + y2 + y3 = (2 * rt) * ux + 0 * uy := by
      dsimp only [x3, y3, x2, y2, x1, y1]; ring_nf; rw [hrt, hrt3]; ring
    rw [hx, hy, hnorm]; linarith
  · -- (+, +, -): A = 3/2, B = 3*rt => 9
    have hx : ux + x1 + x2 + x3 = (3 / 2) * ux - (3 * rt) * uy := by
      dsimp only [x3, y3, x2, y2, x1, y1]; ring_nf; rw [hrt, hrt3]; ring
    have hy : uy + y1 + y2 + y3 = (3 * rt) * ux + (3 / 2) * uy := by
      dsimp only [x3, y3, x2, y2, x1, y1]; ring_nf; rw [hrt, hrt3]; ring
    rw [hx, hy, hnorm]; linarith
  · -- (+, -, +): A = 3, B = 2*rt => 12
    have hx : ux + x1 + x2 + x3 = 3 * ux - (2 * rt) * uy := by
      dsimp only [x3, y3, x2, y2, x1, y1]; ring_nf; rw [hrt, hrt3]; ring
    have hy : uy + y1 + y2 + y3 = (2 * rt) * ux + 3 * uy := by
      dsimp only [x3, y3, x2, y2, x1, y1]; ring_nf; rw [hrt, hrt3]; ring
    rw [hx, hy, hnorm]; linarith
  · -- (+, -, -): A = 3, B = 0 => 9
    have hx : ux + x1 + x2 + x3 = 3 * ux - 0 * uy := by
      dsimp only [x3, y3, x2, y2, x1, y1]; ring_nf; rw [hrt, hrt3]; ring
    have hy : uy + y1 + y2 + y3 = 0 * ux + 3 * uy := by
      dsimp only [x3, y3, x2, y2, x1, y1]; ring_nf; rw [hrt, hrt3]; ring
    rw [hx, hy, hnorm]; linarith
  · -- (-, +, +): A = 3, B = 0 => 9
    have hx : ux + x1 + x2 + x3 = 3 * ux - 0 * uy := by
      dsimp only [x3, y3, x2, y2, x1, y1]; ring_nf; rw [hrt, hrt3]; ring
    have hy : uy + y1 + y2 + y3 = 0 * ux + 3 * uy := by
      dsimp only [x3, y3, x2, y2, x1, y1]; ring_nf; rw [hrt, hrt3]; ring
    rw [hx, hy, hnorm]; linarith
  · -- (-, +, -): A = 3, B = -2*rt => 12
    have hx : ux + x1 + x2 + x3 = 3 * ux - (-2 * rt) * uy := by
      dsimp only [x3, y3, x2, y2, x1, y1]; ring_nf; rw [hrt, hrt3]; ring
    have hy : uy + y1 + y2 + y3 = (-2 * rt) * ux + 3 * uy := by
      dsimp only [x3, y3, x2, y2, x1, y1]; ring_nf; rw [hrt, hrt3]; ring
    rw [hx, hy, hnorm]; linarith
  · -- (-, -, +): A = 3/2, B = -3*rt => 9
    have hx : ux + x1 + x2 + x3 = (3 / 2) * ux - (-3 * rt) * uy := by
      dsimp only [x3, y3, x2, y2, x1, y1]; ring_nf; rw [hrt, hrt3]; ring
    have hy : uy + y1 + y2 + y3 = (-3 * rt) * ux + (3 / 2) * uy := by
      dsimp only [x3, y3, x2, y2, x1, y1]; ring_nf; rw [hrt, hrt3]; ring
    rw [hx, hy, hnorm]; linarith
  · -- (-, -, -): A = 0, B = -2*rt => 3
    have hx : ux + x1 + x2 + x3 = 0 * ux - (-2 * rt) * uy := by
      dsimp only [x3, y3, x2, y2, x1, y1]; ring_nf; rw [hrt, hrt3]; ring
    have hy : uy + y1 + y2 + y3 = (-2 * rt) * ux + 0 * uy := by
      dsimp only [x3, y3, x2, y2, x1, y1]; ring_nf; rw [hrt, hrt3]; ring
    rw [hx, hy, hnorm]; linarith

/-- Pure-`ℝ` 3-step `±60°` helper: `‖u + R_{s₁} u + R_{s₂} R_{s₁} u‖² ∈ {4, 7} ≠ 3`. -/
private lemma three_step_pm60_norm_sq {ux uy rt s₁ s₂ : ℝ}
    (hu : ux ^ 2 + uy ^ 2 = 1) (hrt : rt ^ 2 = 3 / 4)
    (hs1 : s₁ = 1 ∨ s₁ = -1) (hs2 : s₂ = 1 ∨ s₂ = -1) :
    let x1 := (1 / 2) * ux - s₁ * rt * uy
    let y1 := s₁ * rt * ux + (1 / 2) * uy
    let x2 := (1 / 2) * x1 - s₂ * rt * y1
    let y2 := s₂ * rt * x1 + (1 / 2) * y1
    (ux + x1 + x2) ^ 2 + (uy + y1 + y2) ^ 2 ≠ 3 := by
  intro x1 y1 x2 y2
  have hnorm : ∀ A B : ℝ, (A * ux - B * uy) ^ 2 + (B * ux + A * uy) ^ 2 = A ^ 2 + B ^ 2 := by
    intro A B
    have hid : (A * ux - B * uy) ^ 2 + (B * ux + A * uy) ^ 2 = (A ^ 2 + B ^ 2) * (ux ^ 2 + uy ^ 2) := by ring
    rw [hid, hu, mul_one]
  rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl
  · have hx : ux + x1 + x2 = 1 * ux - (2 * rt) * uy := by dsimp only [x2, x1, y1]; linear_combination (-ux) * hrt
    have hy : uy + y1 + y2 = (2 * rt) * ux + 1 * uy := by dsimp only [y2, x1, y1]; linear_combination (-uy) * hrt
    rw [hx, hy, hnorm]; linarith
  · have hx : ux + x1 + x2 = (5 / 2) * ux - rt * uy := by dsimp only [x2, x1, y1]; linear_combination ux * hrt
    have hy : uy + y1 + y2 = rt * ux + (5 / 2) * uy := by dsimp only [y2, x1, y1]; linear_combination uy * hrt
    rw [hx, hy, hnorm]; linarith
  · have hx : ux + x1 + x2 = (5 / 2) * ux - (-rt) * uy := by dsimp only [x2, x1, y1]; linear_combination ux * hrt
    have hy : uy + y1 + y2 = (-rt) * ux + (5 / 2) * uy := by dsimp only [y2, x1, y1]; linear_combination uy * hrt
    rw [hx, hy, hnorm]; linarith
  · have hx : ux + x1 + x2 = 1 * ux - (-2 * rt) * uy := by dsimp only [x2, x1, y1]; linear_combination (-ux) * hrt
    have hy : uy + y1 + y2 = (-2 * rt) * ux + 1 * uy := by dsimp only [y2, x1, y1]; linear_combination (-uy) * hrt
    rw [hx, hy, hnorm]; linarith

/-- **Unsigned Three Consecutive `120°` Corners (`A-A-A-B-B`, CCW, CW & Mixed):**
NO unit pentagon `(v₀, v₁, v₂, v₃, v₄)` in `ℝ²` (regardless of orientation or convexity!) can
have three consecutive `120°` corners (`dot2 (prev - v) (next - v) = -1/2`). -/
theorem unit_pentagon_not_three_120_consec_unsigned {v₀ v₁ v₂ v₃ v₄ : Plane}
    (h01 : dist v₀ v₁ = 1) (h12 : dist v₁ v₂ = 1) (h23 : dist v₂ v₃ = 1)
    (h34 : dist v₃ v₄ = 1) (h40 : dist v₄ v₀ = 1)
    (hd1 : dot2 (v₀ - v₁) (v₂ - v₁) = -(1 / 2 : ℝ))
    (hd2 : dot2 (v₁ - v₂) (v₃ - v₂) = -(1 / 2 : ℝ))
    (hd3 : dot2 (v₂ - v₃) (v₄ - v₃) = -(1 / 2 : ℝ)) :
    False := by
  have he0 : (v₁ - v₀) 0 ^ 2 + (v₁ - v₀) 1 ^ 2 = 1 := by simp only [PiLp.sub_apply]; rw [dist_sq_coords, h01]; norm_num
  have he1 : (v₂ - v₁) 0 ^ 2 + (v₂ - v₁) 1 ^ 2 = 1 := by simp only [PiLp.sub_apply]; rw [dist_sq_coords, h12]; norm_num
  have he2 : (v₃ - v₂) 0 ^ 2 + (v₃ - v₂) 1 ^ 2 = 1 := by simp only [PiLp.sub_apply]; rw [dist_sq_coords, h23]; norm_num
  have he3 : (v₄ - v₃) 0 ^ 2 + (v₄ - v₃) 1 ^ 2 = 1 := by simp only [PiLp.sub_apply]; rw [dist_sq_coords, h34]; norm_num
  have hrot1 : v₂ - v₁ = rot60 (v₁ - v₀) ∨ v₂ - v₁ = rotNeg60 (v₁ - v₀) :=
    unit_120_iff_rot_pm60 he0 he1 (by simpa [neg_sub] using hd1)
  have hrot2 : v₃ - v₂ = rot60 (v₂ - v₁) ∨ v₃ - v₂ = rotNeg60 (v₂ - v₁) :=
    unit_120_iff_rot_pm60 he1 he2 (by simpa [neg_sub] using hd2)
  have hrot3 : v₄ - v₃ = rot60 (v₃ - v₂) ∨ v₄ - v₃ = rotNeg60 (v₃ - v₂) :=
    unit_120_iff_rot_pm60 he2 he3 (by simpa [neg_sub] using hd3)
  have hclose : ((v₁ - v₀) 0 + (v₂ - v₁) 0 + (v₃ - v₂) 0 + (v₄ - v₃) 0) ^ 2 +
      ((v₁ - v₀) 1 + (v₂ - v₁) 1 + (v₃ - v₂) 1 + (v₄ - v₃) 1) ^ 2 = 1 := by
    have h40' : (v₄ 0 - v₀ 0) ^ 2 + (v₄ 1 - v₀ 1) ^ 2 = 1 := by
      have : dist v₀ v₄ = 1 := by rw [dist_comm, h40]
      rw [dist_sq_coords, this]; norm_num
    simp only [PiLp.sub_apply]
    have hx : (v₁ 0 - v₀ 0) + (v₂ 0 - v₁ 0) + (v₃ 0 - v₂ 0) + (v₄ 0 - v₃ 0) = v₄ 0 - v₀ 0 := by ring
    have hy : (v₁ 1 - v₀ 1) + (v₂ 1 - v₁ 1) + (v₃ 1 - v₂ 1) + (v₄ 1 - v₃ 1) = v₄ 1 - v₀ 1 := by ring
    rw [hx, hy]; exact h40'
  have hstep : ∀ {a b : Plane}, (b = rot60 a ∨ b = rotNeg60 a) →
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
        b 0 = (1 / 2) * a 0 - s * (Real.sqrt 3 / 2) * a 1 ∧
        b 1 = s * (Real.sqrt 3 / 2) * a 0 + (1 / 2) * a 1 := by
    intro a b h
    rcases h with rfl | rfl
    · refine ⟨1, Or.inl rfl, ?_, ?_⟩ <;> simp [rot60]
    · refine ⟨-1, Or.inr rfl, ?_, ?_⟩ <;> simp [rotNeg60]
  obtain ⟨s₁, hs1, h10, h11⟩ := hstep hrot1
  obtain ⟨s₂, hs2, h20, h21⟩ := hstep hrot2
  obtain ⟨s₃, hs3, h30, h31⟩ := hstep hrot3
  have hrt : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hne := four_step_pm60_norm_sq he0 hrt hs1 hs2 hs3
  rw [h30, h31, h20, h21, h10, h11] at hclose
  exact hne hclose

/-- **Unsigned Split Three `120°` Corners (`A-A-B-A-B`, CCW, CW & Mixed):**
NO unit pentagon `(v₀, v₁, v₂, v₃, v₄)` in `ℝ²` can have `120°` corners at `{v₄, v₀, v₂}`
(since `dist v₃ v₁ ^ 2 ∈ {4, 7}` from `{v₄, v₀}` while `dist v₃ v₁ ^ 2 = 3` from `v₂`). -/
theorem unit_pentagon_not_three_120_split_unsigned {v₀ v₁ v₂ v₃ v₄ : Plane}
    (h34 : dist v₃ v₄ = 1) (h40 : dist v₄ v₀ = 1) (h01 : dist v₀ v₁ = 1)
    (h12 : dist v₁ v₂ = 1) (h23 : dist v₂ v₃ = 1)
    (hd4 : dot2 (v₃ - v₄) (v₀ - v₄) = -(1 / 2 : ℝ))
    (hd0 : dot2 (v₄ - v₀) (v₁ - v₀) = -(1 / 2 : ℝ))
    (hd2 : dot2 (v₁ - v₂) (v₃ - v₂) = -(1 / 2 : ℝ)) :
    False := by
  have he4 : (v₄ - v₃) 0 ^ 2 + (v₄ - v₃) 1 ^ 2 = 1 := by simp only [PiLp.sub_apply]; rw [dist_sq_coords, h34]; norm_num
  have he0 : (v₀ - v₄) 0 ^ 2 + (v₀ - v₄) 1 ^ 2 = 1 := by simp only [PiLp.sub_apply]; rw [dist_sq_coords, h40]; norm_num
  have he1 : (v₁ - v₀) 0 ^ 2 + (v₁ - v₀) 1 ^ 2 = 1 := by simp only [PiLp.sub_apply]; rw [dist_sq_coords, h01]; norm_num
  have hrot4 := unit_120_iff_rot_pm60 he4 he0 (by simpa [neg_sub] using hd4)
  have hrot0 := unit_120_iff_rot_pm60 he0 he1 (by simpa [neg_sub] using hd0)
  have hdist3 : dist v₃ v₁ ^ 2 = 3 := by
    rw [← dist_sq_coords (p := v₃) (q := v₁)]
    have h1 : (v₁ 0 - v₂ 0) ^ 2 + (v₁ 1 - v₂ 1) ^ 2 = 1 := by
      have : dist v₂ v₁ = 1 := by rw [dist_comm, h12]
      rw [dist_sq_coords, this]; norm_num
    have h2 : (v₃ 0 - v₂ 0) ^ 2 + (v₃ 1 - v₂ 1) ^ 2 = 1 := by rw [dist_sq_coords, h23]; norm_num
    simp only [dot2, PiLp.sub_apply] at hd2
    have hid : (v₁ 0 - v₃ 0) ^ 2 + (v₁ 1 - v₃ 1) ^ 2 =
        ((v₁ 0 - v₂ 0) ^ 2 + (v₁ 1 - v₂ 1) ^ 2) + ((v₃ 0 - v₂ 0) ^ 2 + (v₃ 1 - v₂ 1) ^ 2) -
        2 * ((v₁ 0 - v₂ 0) * (v₃ 0 - v₂ 0) + (v₁ 1 - v₂ 1) * (v₃ 1 - v₂ 1)) := by ring
    linarith
  have hrt : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hstep : ∀ {a b : Plane}, (b = rot60 a ∨ b = rotNeg60 a) →
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
        b 0 = (1 / 2) * a 0 - s * (Real.sqrt 3 / 2) * a 1 ∧
        b 1 = s * (Real.sqrt 3 / 2) * a 0 + (1 / 2) * a 1 := by
    intro a b h
    rcases h with rfl | rfl
    · refine ⟨1, Or.inl rfl, ?_, ?_⟩ <;> simp [rot60]
    · refine ⟨-1, Or.inr rfl, ?_, ?_⟩ <;> simp [rotNeg60]
  obtain ⟨s₄, hs4, h40x, h40y⟩ := hstep hrot4
  obtain ⟨s₀, hs0, h01x, h01y⟩ := hstep hrot0
  have hdx : v₁ 0 - v₃ 0 = (v₄ - v₃) 0 + (v₀ - v₄) 0 + (v₁ - v₀) 0 := by simp [PiLp.sub_apply]
  have hdy : v₁ 1 - v₃ 1 = (v₄ - v₃) 1 + (v₀ - v₄) 1 + (v₁ - v₀) 1 := by simp [PiLp.sub_apply]
  rw [← dist_sq_coords (p := v₃) (q := v₁), hdx, hdy, h01x, h01y, h40x, h40y] at hdist3
  exact three_step_pm60_norm_sq he4 hrt hs4 hs0 hdist3

/-- **Three Consecutive `120°` Left Turns (`A-A-A-B-B`):**
A 4-edge unit chain `v₀ - v₁ - v₂ - v₃ - v₄` with `+60°` turns at `v₁, v₂, v₃` satisfies
`dist v₀ v₄ ^ 2 = 3` (hence `dist v₀ v₄ ≠ 1`, impossible as a unit pentagon!). -/
theorem unit_pentagon_not_three_120_consec {v₀ v₁ v₂ v₃ v₄ : Plane}
    (h01 : dist v₀ v₁ = 1)
    (ht1 : v₂ - v₁ = rot60 (v₁ - v₀))
    (ht2 : v₃ - v₂ = rot60 (v₂ - v₁))
    (ht3 : v₄ - v₃ = rot60 (v₃ - v₂)) :
    dist v₀ v₄ ^ 2 = 3 := by
  have hu : (v₁ 0 - v₀ 0) ^ 2 + (v₁ 1 - v₀ 1) ^ 2 = 1 := by rw [dist_sq_coords, h01]; norm_num
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set ux := v₁ 0 - v₀ 0
  set uy := v₁ 1 - v₀ 1
  have h10 : v₂ 0 - v₁ 0 = (1 / 2) * ux - (Real.sqrt 3 / 2) * uy := by
    have := congrArg (fun p : Plane => p 0) ht1; simpa [rot60, ux, uy] using this
  have h11 : v₂ 1 - v₁ 1 = (Real.sqrt 3 / 2) * ux + (1 / 2) * uy := by
    have := congrArg (fun p : Plane => p 1) ht1; simpa [rot60, ux, uy] using this
  have h20 : v₃ 0 - v₂ 0 = -(1 / 2) * ux - (Real.sqrt 3 / 2) * uy := by
    have h := congrArg (fun p : Plane => p 0) ht2
    simp only [rot60, PiLp.sub_apply, Matrix.cons_val_zero] at h
    rw [h10, h11] at h; ring_nf at h ⊢; rw [hsq3] at h; linarith
  have h21 : v₃ 1 - v₂ 1 = (Real.sqrt 3 / 2) * ux - (1 / 2) * uy := by
    have h := congrArg (fun p : Plane => p 1) ht2
    simp only [rot60, PiLp.sub_apply, Matrix.cons_val_one, Matrix.cons_val_zero] at h
    rw [h10, h11] at h; ring_nf at h ⊢; rw [hsq3] at h; linarith
  have h30 : v₄ 0 - v₃ 0 = -ux := by
    have h := congrArg (fun p : Plane => p 0) ht3
    simp only [rot60, PiLp.sub_apply, Matrix.cons_val_zero] at h
    rw [h20, h21] at h; ring_nf at h ⊢; rw [hsq3] at h; linarith
  have h31 : v₄ 1 - v₃ 1 = -uy := by
    have h := congrArg (fun p : Plane => p 1) ht3
    simp only [rot60, PiLp.sub_apply, Matrix.cons_val_one, Matrix.cons_val_zero] at h
    rw [h20, h21] at h; ring_nf at h ⊢; rw [hsq3] at h; linarith
  rw [← dist_sq_coords (p := v₀) (q := v₄)]
  have hdx : v₄ 0 - v₀ 0 = -Real.sqrt 3 * uy := by
    have : v₄ 0 - v₀ 0 = ux + (v₂ 0 - v₁ 0) + (v₃ 0 - v₂ 0) + (v₄ 0 - v₃ 0) := by simp [ux]
    linarith [this, h10, h20, h30]
  have hdy : v₄ 1 - v₀ 1 = Real.sqrt 3 * ux := by
    have : v₄ 1 - v₀ 1 = uy + (v₂ 1 - v₁ 1) + (v₃ 1 - v₂ 1) + (v₄ 1 - v₃ 1) := by simp [uy]
    linarith [this, h11, h21, h31]
  rw [hdx, hdy]
  have hcalc : (-Real.sqrt 3 * uy) ^ 2 + (Real.sqrt 3 * ux) ^ 2 = Real.sqrt 3 ^ 2 * (ux ^ 2 + uy ^ 2) := by ring
  rw [hcalc, hsq3, hu]
  norm_num

/-- **Two Consecutive + Opposite `120°` Turns (`A-A-B-A-B`):**
A 3-edge unit chain `v₃ - v₄ - v₀ - v₁` with `+60°` turns at `v₄, v₀` has `dist v₃ v₁ ^ 2 = 4`,
while ANY 2-edge unit chain `v₁ - v₂ - v₃` with interior angle `120°` (`dot2 (v₁ - v₂) (v₃ - v₂) = -1/2`)
has `dist v₃ v₁ ^ 2 = 3` — contradiction (`4 ≠ 3`)! -/
theorem unit_pentagon_not_three_120_split {v₀ v₁ v₂ v₃ v₄ : Plane}
    (h34 : dist v₃ v₄ = 1)
    (h12 : dist v₁ v₂ = 1) (h23 : dist v₂ v₃ = 1)
    (ht4 : v₀ - v₄ = rot60 (v₄ - v₃))
    (ht0 : v₁ - v₀ = rot60 (v₀ - v₄))
    (hdot2 : dot2 (v₁ - v₂) (v₃ - v₂) = -(1 / 2 : ℝ)) :
    False := by
  have hu : (v₄ 0 - v₃ 0) ^ 2 + (v₄ 1 - v₃ 1) ^ 2 = 1 := by rw [dist_sq_coords, h34]; norm_num
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h40 : v₀ 0 - v₄ 0 = (1 / 2) * (v₄ 0 - v₃ 0) - (Real.sqrt 3 / 2) * (v₄ 1 - v₃ 1) := by
    have := congrArg (fun p : Plane => p 0) ht4; simpa [rot60] using this
  have h41 : v₀ 1 - v₄ 1 = (Real.sqrt 3 / 2) * (v₄ 0 - v₃ 0) + (1 / 2) * (v₄ 1 - v₃ 1) := by
    have := congrArg (fun p : Plane => p 1) ht4; simpa [rot60] using this
  have h00 : v₁ 0 - v₀ 0 = (1 / 2) * (v₀ 0 - v₄ 0) - (Real.sqrt 3 / 2) * (v₀ 1 - v₄ 1) := by
    have := congrArg (fun p : Plane => p 0) ht0; simpa [rot60] using this
  have h01 : v₁ 1 - v₀ 1 = (Real.sqrt 3 / 2) * (v₀ 0 - v₄ 0) + (1 / 2) * (v₀ 1 - v₄ 1) := by
    have := congrArg (fun p : Plane => p 1) ht0; simpa [rot60] using this
  have hdist4 : dist v₃ v₁ ^ 2 = 4 := by
    rw [← dist_sq_coords (p := v₃) (q := v₁)]
    have hdx : v₁ 0 - v₃ 0 = (v₄ 0 - v₃ 0) + (v₀ 0 - v₄ 0) + (v₁ 0 - v₀ 0) := by ring
    have hdy : v₁ 1 - v₃ 1 = (v₄ 1 - v₃ 1) + (v₀ 1 - v₄ 1) + (v₁ 1 - v₀ 1) := by ring
    rw [hdx, hdy, h00, h01, h40, h41]
    ring_nf
    have hsq4 : Real.sqrt 3 ^ 4 = 9 := by nlinarith [hsq3]
    nlinarith [hu, hsq3, hsq4]
  have hdist3 : dist v₃ v₁ ^ 2 = 3 := by
    rw [← dist_sq_coords (p := v₃) (q := v₁)]
    have h1 : (v₁ 0 - v₂ 0) ^ 2 + (v₁ 1 - v₂ 1) ^ 2 = 1 := by
      have : (v₂ 0 - v₁ 0) ^ 2 + (v₂ 1 - v₁ 1) ^ 2 = 1 := by rw [dist_sq_coords, h12]; norm_num
      nlinarith
    have h2 : (v₃ 0 - v₂ 0) ^ 2 + (v₃ 1 - v₂ 1) ^ 2 = 1 := by rw [dist_sq_coords, h23]; norm_num
    simp only [dot2, PiLp.sub_apply] at hdot2
    have hid : (v₁ 0 - v₃ 0) ^ 2 + (v₁ 1 - v₃ 1) ^ 2 =
        ((v₁ 0 - v₂ 0) ^ 2 + (v₁ 1 - v₂ 1) ^ 2) + ((v₃ 0 - v₂ 0) ^ 2 + (v₃ 1 - v₂ 1) ^ 2) -
        2 * ((v₁ 0 - v₂ 0) * (v₃ 0 - v₂ 0) + (v₁ 1 - v₂ 1) * (v₃ 1 - v₂ 1)) := by ring
    linarith
  linarith

/-! ## Section 3: Reverse-BFS 1-Deletion 3-Coloring Extension (`Lemma R1-BFS`) -/

/-- Elementary pigeonhole in `ZMod 3`: any subset of at most `2` colors leaves a free color. -/
lemma exists_color_avoiding_le_two (S : Finset (ZMod 3)) (hS : S.card ≤ 2) :
    ∃ k : ZMod 3, k ∉ S := by
  by_contra hall
  push Not at hall
  have huniv : Finset.univ ⊆ S := fun k _ => hall k
  have hcard : (Finset.univ : Finset (ZMod 3)).card ≤ S.card := Finset.card_le_card huniv
  have h3 : (Finset.univ : Finset (ZMod 3)).card = 3 := by decide
  omega

/-- **Lemma `R1-BFS` (Pre-Coloring Extension Form — Preserves `c₀` on `R`):**
If `L` is disjoint from `R` and each `x` in `L` has at most `2` neighbors in `R ∪ {suffix after x}`,
then every proper 3-coloring `c₀` on `R` extends to a proper 3-coloring `c` on `R ∪ L` that agrees
identically with `c₀` on `R`. -/
theorem r1_bfs_extend_agree {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset V) (L : List V)
    (hdisj : ∀ x ∈ L, x ∉ R)
    (hpeel : ∀ (p : List V) (x : V) (s : List V), L = p ++ x :: s →
      ((R ∪ s.toFinset).filter (G.Adj x)).card ≤ 2)
    (c₀ : V → ZMod 3)
    (hc₀ : ∀ a ∈ R, ∀ b ∈ R, G.Adj a b → c₀ a ≠ c₀ b) :
    ∃ c : V → ZMod 3,
      (∀ a ∈ R, c a = c₀ a) ∧
      (∀ a ∈ R ∪ L.toFinset, ∀ b ∈ R ∪ L.toFinset, G.Adj a b → c a ≠ c b) := by
  induction L with
  | nil =>
    exact ⟨c₀, fun _ _ => rfl, by simpa using hc₀⟩
  | cons x s ih =>
    have hdisj_s : ∀ y ∈ s, y ∉ R := fun y hy => hdisj y (List.mem_cons_of_mem x hy)
    have hpeel_s : ∀ (p : List V) (y : V) (t : List V), s = p ++ y :: t →
        ((R ∪ t.toFinset).filter (G.Adj y)).card ≤ 2 :=
      fun p y t hs => hpeel (x :: p) y t (by simp [hs])
    obtain ⟨c, hagree, hc⟩ := ih hdisj_s hpeel_s
    have hx_deg : ((R ∪ s.toFinset).filter (G.Adj x)).card ≤ 2 := hpeel [] x s rfl
    let usedColors : Finset (ZMod 3) := ((R ∪ s.toFinset).filter (G.Adj x)).image c
    have hused : usedColors.card ≤ 2 := le_trans Finset.card_image_le hx_deg
    obtain ⟨kx, hkx⟩ := exists_color_avoiding_le_two usedColors hused
    refine ⟨Function.update c x kx, ?_, ?_⟩
    · intro a ha
      have hax : a ≠ x := fun h => hdisj x List.mem_cons_self (h ▸ ha)
      rw [Function.update_of_ne hax, hagree a ha]
    · intro a ha b hb hab
      simp only [List.toFinset_cons, Finset.union_insert, Finset.mem_insert] at ha hb
      by_cases hax : a = x
      · subst hax
        have hbx : b ≠ a := (G.ne_of_adj hab).symm
        have hb_in : b ∈ R ∪ s.toFinset := by
          rcases hb with rfl | hb'
          · exact absurd rfl hbx
          · exact hb'
        simp only [Function.update_self, Function.update_of_ne hbx]
        intro heq
        apply hkx
        exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb_in, hab⟩, heq.symm⟩
      · by_cases hbx : b = x
        · subst hbx
          have ha_in : a ∈ R ∪ s.toFinset := by
            rcases ha with rfl | ha'
            · exact absurd rfl hax
            · exact ha'
          simp only [Function.update_self, Function.update_of_ne hax]
          intro heq
          apply hkx
          exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha_in, hab.symm⟩, heq⟩
        · have ha_in : a ∈ R ∪ s.toFinset := by
            rcases ha with rfl | ha'
            · exact absurd rfl hax
            · exact ha'
          have hb_in : b ∈ R ∪ s.toFinset := by
            rcases hb with rfl | hb'
            · exact absurd rfl hbx
            · exact hb'
          simp only [Function.update_of_ne hax, Function.update_of_ne hbx]
          exact hc a ha_in b hb_in hab

/-- **Lemma `R1-BFS` (Reverse-BFS 1-Deletion Extension):**
Let `G` be a simple graph on a `DecidableEq` vertex type `V`, `R : Finset V` a finite vertex set
(the remaining vertices), `L` a peeling list such that each vertex `x` has at most `2` neighbors
in `R ∪ {later vertices in L}`. Then `G` on `R ∪ L` is 3-colorable whenever `G` on `R` is. -/
theorem r1_bfs_extend {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset V) (L : List V)
    (hpeel : ∀ (p : List V) (x : V) (s : List V), L = p ++ x :: s →
      ((R ∪ s.toFinset).filter (G.Adj x)).card ≤ 2)
    (c₀ : V → ZMod 3)
    (hc₀ : ∀ a ∈ R, ∀ b ∈ R, G.Adj a b → c₀ a ≠ c₀ b) :
    ∃ c : V → ZMod 3, ∀ a ∈ R ∪ L.toFinset, ∀ b ∈ R ∪ L.toFinset, G.Adj a b → c a ≠ c b := by
  induction L with
  | nil =>
    exact ⟨c₀, by simpa using hc₀⟩
  | cons x s ih =>
    -- First peel `s` cleanly!
    have hpeel_s : ∀ (p : List V) (y : V) (t : List V), s = p ++ y :: t →
        ((R ∪ t.toFinset).filter (G.Adj y)).card ≤ 2 := by
      intro p y t hs
      exact hpeel (x :: p) y t (by simp [hs])
    obtain ⟨c, hc⟩ := ih hpeel_s
    -- Now color `x` avoiding its `≤ 2` neighbors in `R ∪ s.toFinset`!
    have hx_deg : ((R ∪ s.toFinset).filter (G.Adj x)).card ≤ 2 :=
      hpeel [] x s rfl
    let usedColors : Finset (ZMod 3) := ((R ∪ s.toFinset).filter (G.Adj x)).image c
    have hused : usedColors.card ≤ 2 := le_trans Finset.card_image_le hx_deg
    obtain ⟨kx, hkx⟩ := exists_color_avoiding_le_two usedColors hused
    refine ⟨Function.update c x kx, ?_⟩
    intro a ha b hb hab
    simp only [List.toFinset_cons, Finset.union_insert, Finset.mem_insert] at ha hb
    by_cases hax : a = x
    · subst hax
      have hbx : b ≠ a := (G.ne_of_adj hab).symm
      have hb_in : b ∈ R ∪ s.toFinset := by
        rcases hb with rfl | hb'
        · exact absurd rfl hbx
        · exact hb'
      simp only [Function.update_self, Function.update_of_ne hbx]
      intro heq
      apply hkx
      exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb_in, hab⟩, heq.symm⟩
    · by_cases hbx : b = x
      · subst hbx
        have ha_in : a ∈ R ∪ s.toFinset := by
          rcases ha with rfl | ha'
          · exact absurd rfl hax
          · exact ha'
        simp only [Function.update_self, Function.update_of_ne hax]
        intro heq
        apply hkx
        exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha_in, hab.symm⟩, heq⟩
      · have ha_in : a ∈ R ∪ s.toFinset := by
          rcases ha with rfl | ha'
          · exact absurd rfl hax
          · exact ha'
        have hb_in : b ∈ R ∪ s.toFinset := by
          rcases hb with rfl | hb'
          · exact absurd rfl hbx
          · exact hb'
        simp only [Function.update_of_ne hax, Function.update_of_ne hbx]
        exact hc a ha_in b hb_in hab

end Erdos1066.PennyGeometry
