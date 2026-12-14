module

public import Erdos1066.Lower19_72_OuterDecomp

@[expose] public section

/-!
# Outer-Boundary Cumulative Turning Angles, Cone-Ball Chord Exclusion, & Cyclic Chord Curvature (`19 / 72`)

Zero-`sorry`, zero-`native_decide` geometric chord-exclusion bridge connecting `OuterBoundary M.X`
directly to both `Lower19_72_ConeChord` (`cw_tot ≥ 6`) and frozen `Lower5_19.OuterFace.chord_curvature_bound`
(`cw_tot < 6`):

1. **`cone_projection_ball_dist_gt_one`:**
   Extends `cone_projection_no_unit_chord` to vertices `x, y` within radii `r_x, r_y` of endpoints
   `p 0, p m` whenever `1 + r_x + r_y < ∑ i ∈ range m, c i`, proving `1 < dist x y` (hence
   `dist x y ≠ 1` and `x ≠ y`, covering boundary, apex `q`, and layer-1 `r, s, t` vertices in one shot!).
2. **`outer_edge_angles_exist`:**
   Constructs cumulative turning angles `θ : ℕ → ℝ` along any cyclic walk on `C : OuterBoundary M.X`
   satisfying `v(k+1) - v(k) = (cos (θ k), sin (θ k))` and `θ (k + 1) = θ k + (π - polyAngle (k + 1))`.
3. **`outer_cyclic_chord_curvature_bound` & `outer_no_chord_of_ccw_sum_le_one`:**
   Lifts frozen `chord_curvature_bound` via `rotateOuterBoundary` to arbitrary cyclic starting
   positions `a : Fin n` and spans `2 ≤ L ≤ n - 2`.
-/

namespace Erdos1066.Lower19_72.OuterChord

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.ConeChord
open Erdos1066.Lower19_72.OuterDecomp

/-! ## Section 1: Radius-Buffered Cone-Projection Chord Exclusion (`x, y` in Balls `B(p_0, r_x), B(p_m, r_y)`) -/

private lemma polyline_tel (p : Nat → Plane) (m : Nat) (k : Fin 2) :
    p m k - p 0 k = ∑ i ∈ Finset.range m, (p (i + 1) k - p i k) := by
  induction m with
  | zero => simp
  | succ m' ih => rw [Finset.sum_range_succ, ← ih]; ring

/-- If `p 0, ..., p m` has unit edges at angles `θ i` with `c i ≤ cos (θ i - φ)`, and `x, y` satisfy
`dist x (p 0) ≤ r_x`, `dist y (p m) ≤ r_y`, and `1 + r_x + r_y < ∑ i ∈ range m, c i`, then
`1 < dist x y` (hence `dist x y ≠ 1` and `x ≠ y`). -/
theorem cone_projection_ball_dist_gt_one {m : Nat} (p : Nat → Plane) (θ c : Nat → ℝ) (φ : ℝ)
    (x y : Plane) (r_x r_y : ℝ)
    (hedge : ∀ i < m, p (i + 1) 0 - p i 0 = Real.cos (θ i) ∧ p (i + 1) 1 - p i 1 = Real.sin (θ i))
    (hcos : ∀ i < m, c i ≤ Real.cos (θ i - φ))
    (hrx : dist x (p 0) ≤ r_x)
    (hry : dist y (p m) ≤ r_y)
    (hsum : 1 + r_x + r_y < ∑ i ∈ Finset.range m, c i) :
    1 < dist x y := by
  have hproj : (p m 0 - p 0 0) * Real.cos φ + (p m 1 - p 0 1) * Real.sin φ =
      ∑ i ∈ Finset.range m, Real.cos (θ i - φ) := by
    rw [polyline_tel p m 0, polyline_tel p m 1,
      Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hx, hy⟩ := hedge i (Finset.mem_range.mp hi)
    rw [hx, hy, Real.cos_sub]
  have hle_sum : ∑ i ∈ Finset.range m, c i ≤ ∑ i ∈ Finset.range m, Real.cos (θ i - φ) :=
    Finset.sum_le_sum fun i hi => hcos i (Finset.mem_range.mp hi)
  have hcs := dot_uVec_le_dist (p 0) (p m) φ
  have htri1 : dist (p 0) (p m) ≤ dist (p 0) x + dist x (p m) := dist_triangle (p 0) x (p m)
  have htri2 : dist x (p m) ≤ dist x y + dist y (p m) := dist_triangle x y (p m)
  rw [dist_comm (p 0) x] at htri1
  linarith

theorem cone_projection_ball_dist_ne_one {m : Nat} (p : Nat → Plane) (θ c : Nat → ℝ) (φ : ℝ)
    (x y : Plane) (r_x r_y : ℝ)
    (hedge : ∀ i < m, p (i + 1) 0 - p i 0 = Real.cos (θ i) ∧ p (i + 1) 1 - p i 1 = Real.sin (θ i))
    (hcos : ∀ i < m, c i ≤ Real.cos (θ i - φ))
    (hrx : dist x (p 0) ≤ r_x)
    (hry : dist y (p m) ≤ r_y)
    (hsum : 1 + r_x + r_y < ∑ i ∈ Finset.range m, c i) :
    dist x y ≠ 1 ∧ x ≠ y := by
  have hgt := cone_projection_ball_dist_gt_one p θ c φ x y r_x r_y hedge hcos hrx hry hsum
  refine ⟨ne_of_gt hgt, fun h => ?_⟩
  rw [h, dist_self] at hgt
  linarith

/-! ## Section 2: Cumulative Turning Angles Along an `OuterBoundary` Walk -/

/-- Shift boundary index `i₀` forward by `k` steps along `C.poly`. -/
def shiftVert {X : Finset Plane} (C : OuterBoundary X)
    (i₀ : Fin C.poly.verts.length) (k : ℕ) : Fin C.poly.verts.length :=
  ⟨(i₀.val + k) % C.poly.verts.length, Nat.mod_lt _ (lt_of_lt_of_le (by omega) C.poly.len_ge)⟩

lemma shiftVert_zero {X : Finset Plane} (C : OuterBoundary X) (i₀ : Fin C.poly.verts.length) :
    shiftVert C i₀ 0 = i₀ := by
  ext; simp [shiftVert, Nat.mod_eq_of_lt i₀.isLt]

lemma shiftVert_next {X : Finset Plane} (C : OuterBoundary X) (i₀ : Fin C.poly.verts.length) (k : ℕ) :
    C.poly.next (shiftVert C i₀ k) = shiftVert C i₀ (k + 1) := by
  ext; simp only [SimplePoly.next, shiftVert]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

lemma shiftVert_prev_succ {X : Finset Plane} (C : OuterBoundary X) (i₀ : Fin C.poly.verts.length) (k : ℕ) :
    C.poly.prev (shiftVert C i₀ (k + 1)) = shiftVert C i₀ k := by
  rw [← shiftVert_next C i₀ k, C.poly.prev_next]

/-- Rotating a unit vector `(cos α, sin α)` CCW by `π - ccwAngle v (-u)` yields `v`! -/
private lemma unit_turn_eq {u v : Plane} {α : ℝ}
    (hu0 : u 0 = Real.cos α) (hu1 : u 1 = Real.sin α)
    (hv : v 0 ^ 2 + v 1 ^ 2 = 1) :
    let φ := ccwAngle v (-u)
    v 0 = Real.cos (α + (Real.pi - φ)) ∧ v 1 = Real.sin (α + (Real.pi - φ)) := by
  intro φ
  have hu : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    rw [hu0, hu1]; linarith [Real.sin_sq_add_cos_sq α]
  have hnu : (-u) 0 ^ 2 + (-u) 1 ^ 2 = 1 := by
    simp only [PiLp.neg_apply]; linarith
  have hcos : Real.cos φ = dot2 v (-u) := cos_ccwAngle hv hnu
  have hsin : Real.sin φ = cross2 v (-u) := sin_ccwAngle hv hnu
  have hd : dot2 v (-u) = -(v 0 * Real.cos α + v 1 * Real.sin α) := by
    unfold dot2; simp only [PiLp.neg_apply, hu0, hu1]; ring
  have hc : cross2 v (-u) = -(v 0 * Real.sin α - v 1 * Real.cos α) := by
    unfold cross2; simp only [PiLp.neg_apply, hu0, hu1]; ring
  rw [hd] at hcos
  rw [hc] at hsin
  have hsc := Real.sin_sq_add_cos_sq α
  have hcos_rhs : Real.cos (α + (Real.pi - φ)) = -(Real.cos α * Real.cos φ + Real.sin α * Real.sin φ) := by
    rw [show α + (Real.pi - φ) = (α - φ) + Real.pi by ring, Real.cos_add_pi, Real.cos_sub]
  have hsin_rhs : Real.sin (α + (Real.pi - φ)) = -(Real.sin α * Real.cos φ - Real.cos α * Real.sin φ) := by
    rw [show α + (Real.pi - φ) = (α - φ) + Real.pi by ring, Real.sin_add_pi, Real.sin_sub]
  constructor
  · rw [hcos_rhs, hcos, hsin]
    linear_combination -(v 0) * hsc
  · rw [hsin_rhs, hcos, hsin]
    linear_combination -(v 1) * hsc

/-- Cumulative edge-direction angle sequence along `C` starting at `i₀`. -/
noncomputable def walkAngle {X : Finset Plane} (C : OuterBoundary X)
    (i₀ : Fin C.poly.verts.length) : ℕ → ℝ
  | 0 => unitAngle (dirVec (C.poly.v i₀) (C.poly.v (C.poly.next i₀)))
  | k + 1 => walkAngle C i₀ k + (Real.pi - C.poly.polyAngle (shiftVert C i₀ (k + 1)))

/-- **Exact Cumulative Edge-Direction Theorem along `OuterBoundary`:**
For every `k : ℕ`, the `k`-th unit boundary edge `v(k+1) - v(k)` equals
`(cos (walkAngle C i₀ k), sin (walkAngle C i₀ k))`! -/
theorem walkAngle_edge_eq {X : Finset Plane} (C : OuterBoundary X)
    (i₀ : Fin C.poly.verts.length) :
    ∀ k : ℕ,
      C.poly.v (shiftVert C i₀ (k + 1)) 0 - C.poly.v (shiftVert C i₀ k) 0 =
        Real.cos (walkAngle C i₀ k) ∧
      C.poly.v (shiftVert C i₀ (k + 1)) 1 - C.poly.v (shiftVert C i₀ k) 1 =
        Real.sin (walkAngle C i₀ k) := by
  intro k
  induction k with
  | zero =>
    rw [shiftVert_zero, show shiftVert C i₀ 1 = C.poly.next i₀ by
      have := shiftVert_next C i₀ 0; rwa [shiftVert_zero] at this]
    have hd : dist (C.poly.v i₀) (C.poly.v (C.poly.next i₀)) = 1 := C.edge_dist_one i₀
    have hu : (dirVec (C.poly.v i₀) (C.poly.v (C.poly.next i₀))) 0 ^ 2 +
        (dirVec (C.poly.v i₀) (C.poly.v (C.poly.next i₀))) 1 ^ 2 = 1 :=
      dirVec_unit (C.poly.v_ne_next i₀)
    have hdir := dirVec_of_dist_one hd
    have hcos := cos_unitAngle hu
    have hsin := sin_unitAngle hu
    have h0 : C.poly.v (C.poly.next i₀) 0 - C.poly.v i₀ 0 =
        (dirVec (C.poly.v i₀) (C.poly.v (C.poly.next i₀))) 0 := by rw [hdir]; rfl
    have h1 : C.poly.v (C.poly.next i₀) 1 - C.poly.v i₀ 1 =
        (dirVec (C.poly.v i₀) (C.poly.v (C.poly.next i₀))) 1 := by rw [hdir]; rfl
    exact ⟨by simp only [walkAngle, h0, hcos], by simp only [walkAngle, h1, hsin]⟩
  | succ k' ih =>
    set p0 := C.poly.v (shiftVert C i₀ k')
    set p1 := C.poly.v (shiftVert C i₀ (k' + 1))
    set p2 := C.poly.v (shiftVert C i₀ (k' + 2))
    set u := dirVec p0 p1
    set v := dirVec p1 p2
    have hd1 : dist p0 p1 = 1 := by
      have := C.edge_dist_one (shiftVert C i₀ k')
      rwa [shiftVert_next] at this
    have hd2 : dist p1 p2 = 1 := by
      have := C.edge_dist_one (shiftVert C i₀ (k' + 1))
      rwa [shiftVert_next] at this
    have hu_eq : u = p1 - p0 := dirVec_of_dist_one hd1
    have hv_eq : v = p2 - p1 := dirVec_of_dist_one hd2
    have hu0 : u 0 = Real.cos (walkAngle C i₀ k') := by rw [hu_eq]; exact ih.1
    have hu1 : u 1 = Real.sin (walkAngle C i₀ k') := by rw [hu_eq]; exact ih.2
    have hv_unit : v 0 ^ 2 + v 1 ^ 2 = 1 := by
      have hne : p1 ≠ p2 := by
        have := C.poly.v_ne_next (shiftVert C i₀ (k' + 1))
        rwa [shiftVert_next] at this
      exact dirVec_unit hne
    have hneg_u : -u = dirVec p1 p0 := by
      rw [hu_eq, dirVec_of_dist_one (by rwa [dist_comm])]
      ext c; simp [PiLp.sub_apply]
    have hφ : ccwAngle v (-u) = C.poly.polyAngle (shiftVert C i₀ (k' + 1)) := by
      rw [hneg_u]
      unfold SimplePoly.polyAngle
      rw [shiftVert_next C i₀ (k' + 1), shiftVert_prev_succ C i₀ k']
    have hturn := unit_turn_eq hu0 hu1 hv_unit
    dsimp only at hturn
    rw [hφ] at hturn
    rw [hv_eq] at hturn
    exact hturn

lemma walkAngle_succ {X : Finset Plane} (C : OuterBoundary X) (i₀ : Fin C.poly.verts.length) (k : ℕ) :
    walkAngle C i₀ (k + 1) = walkAngle C i₀ k + (Real.pi - C.poly.polyAngle (shiftVert C i₀ (k + 1))) :=
  rfl

/-! ## Section 3: Cyclic Rotation-Lifted Chord Curvature Bound -/

/-- **Cyclic Chord Curvature Bound:**
Lifts frozen `Lower5_19.OuterFace.chord_curvature_bound` via `rotateOuterBoundary` to ANY starting
vertex `a : Fin n` and ANY span `2 ≤ L ≤ n - 2`: if `dist (v a) (v (shiftVert a L)) = 1`, then
`(∑ j ∈ Ioo 0 L, deg(v (shiftVert a j))) + 2 ≤ 4 * (L - 1)`. -/
theorem outer_cyclic_chord_curvature_bound {X : Finset Plane}
    (hX : (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y))
    (C : OuterBoundary X) (a : Fin C.poly.verts.length) {L : ℕ}
    (hL2 : 2 ≤ L) (hLm : L + 2 ≤ C.poly.verts.length)
    (hchord : dist (C.poly.v a) (C.poly.v (shiftVert C a L)) = 1) :
    (∑ j ∈ Finset.Ioo 0 L, (unitNbs X (C.poly.v (shiftVert C a j))).card) + 2 ≤ 4 * (L - 1) := by
  set R := rotateOuterBoundary C a.val
  have hR_len : R.poly.verts.length = C.poly.verts.length := rotateOuterBoundary_len C a.val
  have hR_v : ∀ j : ℕ, (hj : j < R.poly.verts.length) →
      R.poly.v ⟨j, hj⟩ = C.poly.v (shiftVert C a j) := by
    intro j hj
    have hv := rotateOuterBoundary_v C a.val ⟨j, hj⟩
    rw [hv]
    congr 1; ext; dsimp only [shiftVert]; rw [add_comm]
  have h0 : 0 < R.poly.verts.length := by omega
  have hL : L < R.poly.verts.length := by omega
  have hchordR : dist (R.poly.v ⟨0, h0⟩) (R.poly.v ⟨L, hL⟩) = 1 := by
    rw [hR_v 0 h0, hR_v L hL, shiftVert_zero]; exact hchord
  have hcb := chord_curvature_bound hX R h0 hL (by omega) (by omega) hchordR
  have hsum_eq : (∑ j ∈ Finset.Ioo 0 L,
      if h : j < R.poly.verts.length then (unitNbs X (R.poly.v ⟨j, h⟩)).card else 0) =
      ∑ j ∈ Finset.Ioo 0 L, (unitNbs X (C.poly.v (shiftVert C a j))).card := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjL : j < L := (Finset.mem_Ioo.mp hj).2
    have hjR : j < R.poly.verts.length := by omega
    rw [dite_eq_left hjR, hR_v j hjR]
  rw [hsum_eq] at hcb
  simpa using hcb

/-- Immediate integer-signed corollary: if `∑_{0 < j < L} (4 - deg(v_{a+j})) ≤ 1`,
then `dist (v a) (v (shiftVert a L)) ≠ 1`. -/
theorem outer_no_chord_of_ccw_sum_le_one {X : Finset Plane}
    (hX : (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y))
    (C : OuterBoundary X) (a : Fin C.poly.verts.length) {L : ℕ}
    (hL2 : 2 ≤ L) (hLm : L + 2 ≤ C.poly.verts.length)
    (hsum : ∑ j ∈ Finset.Ioo 0 L, ((4 : Int) - ((unitNbs X (C.poly.v (shiftVert C a j))).card : Int)) ≤ 1) :
    dist (C.poly.v a) (C.poly.v (shiftVert C a L)) ≠ 1 := by
  intro hchord
  have hcb := outer_cyclic_chord_curvature_bound hX C a hL2 hLm hchord
  have hcard : (Finset.Ioo 0 L).card = L - 1 := Nat.card_Ioo 0 L
  have hsub : ∑ j ∈ Finset.Ioo 0 L, ((4 : Int) - ((unitNbs X (C.poly.v (shiftVert C a j))).card : Int)) =
      (4 : Int) * ((L - 1 : ℕ) : Int) -
        ((∑ j ∈ Finset.Ioo 0 L, (unitNbs X (C.poly.v (shiftVert C a j))).card : ℕ) : Int) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_sum]
    ring
  have hcb_int : ((∑ j ∈ Finset.Ioo 0 L, (unitNbs X (C.poly.v (shiftVert C a j))).card : ℕ) : Int) + 2 ≤
      (4 : Int) * ((L - 1 : ℕ) : Int) := by exact_mod_cast hcb
  linarith

end Erdos1066.Lower19_72.OuterChord
