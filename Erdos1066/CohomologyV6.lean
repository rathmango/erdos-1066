module

public import Erdos1066.Defs
public import Erdos1066.Lower5_19_PolygonalJordan
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# Cycle 10/11 Foundational Penny-Graph Theorems (`Theorem V6`, `ZMod 3` Coboundary, `EFA-3`)

Zero-`sorry`, zero-`native_decide`, standard-axiom Lean 4 formalization of the Cycle 10
theorems independently audited at Gate 10C (`docs/verifications/CYCLE10_GATE10C_V6_EFA3_OPUS_AUDIT.md`):

1. **Combinatorial `ZMod 3` Coboundary & `vd3 → α(G)` Bridge:**
   - `coboundary_three_colorable`: any simple graph equipped with an antisymmetric nonzero
     `ZMod 3` 1-cochain having zero holonomy on all closed walks admits a proper 3-coloring.
   - `indepNum_ge_of_vd3` & `four_fifteenths_of_vd3_le_fifth`: deleting a vertex set `T` leaving
     a 3-colorable induced subgraph gives `|X| - |T| ≤ 3 * α(G)` (`5|T| ≤ |X| → 4|X| ≤ 15 α(G)`).
2. **Exact Real Sector Cochain `psiEdge` (`Theorem V6` Geometric Core):**
   - Defined via exact `Int.floor` on `ℝ` (`Complex.arg`, zero floats).
   - `psiEdge_ne_zero` & `psiEdge_antisymm`: nonzero and strictly antisymmetric at ALL angles
     (including exact sector boundaries).
   - `psiEdge_triangle_zero`: exact zero circulation on every unit equilateral triangle.
   - `unit_quad_is_parallelogram` & `psiEdge_rhombus_zero`: every non-degenerate unit 4-cycle
     is a parallelogram (unit rhombus) and has exact zero circulation under `psiEdge`.
3. **Pure Inner-Product Proof of `EFA-3` (`efa3_dist_ge_sqrt3`):**
   - At an interior degree-3 vertex `v` incident to two unit triangles `(v, u₁, w)` and
     `(v, w, u₂)`, any two unit neighbors `x₁` of `u₁` and `x₂` of `u₂` at distance `≥ 1`
     from `v` and `w` satisfy `dist x₁ x₂ ≥ √3 > 1` (forcing the third face to length `≥ 6`).
-/

namespace Erdos1066.CohomologyV6

open SimpleGraph
open Erdos1066
open Erdos1066.Lower5_19.PolygonalJordan

/-! ## Section 1: Combinatorial `ZMod 3` Coboundary Theorem & `vd3 → α(G)` Bridge -/

/-- Sum of a `ZMod 3` 1-cochain `ψ` along a graph walk. -/
def walkSum {V : Type*} {G : SimpleGraph V} (ψ : V → V → ZMod 3) :
    ∀ {u v : V}, G.Walk u v → ZMod 3
  | _, _, .nil => 0
  | u, _, .cons (v := w) _ p => ψ u w + walkSum ψ p

lemma walkSum_append {V : Type*} {G : SimpleGraph V} (ψ : V → V → ZMod 3)
    {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    walkSum ψ (p.append q) = walkSum ψ p + walkSum ψ q := by
  induction p with
  | nil => simp [walkSum]
  | cons h p ih => simp [walkSum, ih, add_assoc]

lemma walkSum_reverse {V : Type*} {G : SimpleGraph V} (ψ : V → V → ZMod 3)
    (hanti : ∀ x y, G.Adj x y → ψ y x = -ψ x y)
    {u v : V} (p : G.Walk u v) :
    walkSum ψ p.reverse = -walkSum ψ p := by
  induction p with
  | nil => simp [walkSum]
  | @cons a b c h p ih =>
    rw [SimpleGraph.Walk.reverse_cons, walkSum_append, ih]
    simp [walkSum, hanti a b h, add_comm]

lemma walkSum_cast {V : Type*} {G : SimpleGraph V} (ψ : V → V → ZMod 3)
    {a b c : V} (h : a = b) (p : G.Walk a c) :
    walkSum ψ (h ▸ p) = walkSum ψ p := by
  subst h; rfl

/-- **Zero-Holonomy Coboundary 3-Colorability:**
If `ψ : V → V → ZMod 3` is antisymmetric and nonzero on every edge of `G`, and sums to `0` on
every closed walk of `G`, then `G` admits a proper 3-coloring `c : V → ZMod 3`. -/
theorem coboundary_three_colorable {V : Type*} (G : SimpleGraph V)
    (ψ : V → V → ZMod 3)
    (hanti : ∀ u v, G.Adj u v → ψ v u = -ψ u v)
    (hnz : ∀ u v, G.Adj u v → ψ u v ≠ 0)
    (hclosed : ∀ u (p : G.Walk u u), walkSum ψ p = 0) :
    ∃ c : V → ZMod 3, ∀ u v, G.Adj u v → c u ≠ c v := by
  classical
  let cc : V → G.ConnectedComponent := G.connectedComponentMk
  let root : G.ConnectedComponent → V := fun K => Quot.out K
  have hreach : ∀ v : V, G.Reachable (root (cc v)) v := by
    intro v
    have hq : G.connectedComponentMk (root (cc v)) = cc v := Quot.out_eq (cc v)
    exact SimpleGraph.ConnectedComponent.exact hq
  let c : V → ZMod 3 := fun v => walkSum ψ (hreach v).some
  refine ⟨c, ?_⟩
  intro u v huv
  have hcc : cc u = cc v := SimpleGraph.ConnectedComponent.sound huv.reachable
  have hroot : root (cc v) = root (cc u) := congrArg root hcc.symm
  let pu : G.Walk (root (cc u)) u := (hreach u).some
  let pv : G.Walk (root (cc u)) v := hroot ▸ (hreach v).some
  have hpv_sum : walkSum ψ pv = c v := walkSum_cast ψ hroot (hreach v).some
  let w : G.Walk (root (cc u)) (root (cc u)) :=
    (pu.append (SimpleGraph.Walk.cons huv SimpleGraph.Walk.nil)).append pv.reverse
  have hw0 : walkSum ψ w = 0 := hclosed _ w
  rw [walkSum_append, walkSum_append, walkSum_reverse ψ hanti, hpv_sum] at hw0
  simp only [walkSum, add_zero] at hw0
  have hcu : walkSum ψ pu = c u := rfl
  rw [hcu] at hw0
  intro heq
  have hzero : ψ u v = 0 := by
    have h1 : c u + ψ u v + -c u = 0 := by simpa [heq] using hw0
    have h2 : c u + -c u + ψ u v = 0 := by rw [add_right_comm]; exact h1
    simpa using h2
  exact hnz u v huv hzero

/-- Pigeonhole on `ZMod 3`: if `X \ T` admits a proper 3-coloring of its unit-distance graph,
then `|X| - |T| ≤ 3 * α(UnitDistancePlaneGraph X)`. -/
theorem indepNum_ge_of_vd3 (X T : Finset Plane) (hTX : T ⊆ X)
    (c : {x : Plane // x ∈ X \ T} → ZMod 3)
    (hc : ∀ u v : {x : Plane // x ∈ X \ T}, dist u.1 v.1 = 1 → c u ≠ c v) :
    X.card - T.card ≤ 3 * (UnitDistancePlaneGraph (X : Set Plane)).indepNum := by
  classical
  let S : Finset Plane := X \ T
  let cl (k : ZMod 3) : Finset {x : Plane // x ∈ S} := S.attach.filter (fun x => c x = k)
  have hz3 : ∀ k : ZMod 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  have hsum : (cl 0).card + (cl 1).card + (cl 2).card = S.card := by
    have hdisj01 : Disjoint (cl 0) (cl 1) := by
      rw [Finset.disjoint_filter]; intro x _ h0 h1; rw [h0] at h1; exact absurd h1 (by decide)
    have hdisj012 : Disjoint (cl 0 ∪ cl 1) (cl 2) := by
      rw [Finset.disjoint_left]
      intro x hx h2
      simp only [cl, Finset.mem_union, Finset.mem_filter] at hx h2
      rcases hx with ⟨_, h0⟩ | ⟨_, h1⟩
      · rw [h0] at h2; exact absurd h2.2 (by decide)
      · rw [h1] at h2; exact absurd h2.2 (by decide)
    have hunion : (cl 0 ∪ cl 1) ∪ cl 2 = S.attach := by
      ext x
      simp only [cl, Finset.mem_union, Finset.mem_filter, Finset.mem_attach, true_and, iff_true]
      rcases hz3 (c x) with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    rw [← Finset.card_union_of_disjoint hdisj01,
        ← Finset.card_union_of_disjoint hdisj012, hunion, Finset.card_attach]
  have hle : ∀ k : ZMod 3, (cl k).card ≤ (UnitDistancePlaneGraph (X : Set Plane)).indepNum := by
    intro k
    let emb : {x : Plane // x ∈ S} ↪ {x : Plane // x ∈ (X : Set Plane)} :=
      ⟨fun x => ⟨x.1, Finset.mem_coe.mpr (Finset.mem_sdiff.mp x.2).1⟩,
       fun x y h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
    let I : Finset {x : Plane // x ∈ (X : Set Plane)} := (cl k).map emb
    have hIcard : I.card = (cl k).card := Finset.card_map emb
    have hIindep : (UnitDistancePlaneGraph (X : Set Plane)).IsIndepSet (I : Set _) := by
      intro u hu v hv _ hadj
      simp only [I, cl, emb, Finset.mem_coe, Finset.mem_map, Finset.mem_filter, Finset.mem_attach,
        true_and] at hu hv
      rcases hu with ⟨xu, hcu, rfl⟩
      rcases hv with ⟨xv, hcv, rfl⟩
      exact hc xu xv hadj (hcu.trans hcv.symm)
    rw [← hIcard]
    exact hIindep.card_le_indepNum
  have hS : S.card = X.card - T.card := Finset.card_sdiff_of_subset hTX
  linarith [hle 0, hle 1, hle 2]

/-- Immediate `4/15` corollary: `5 * |T| ≤ |X|` with `X \ T` 3-colorable implies `4 |X| ≤ 15 α(G)`. -/
theorem four_fifteenths_of_vd3_le_fifth (X T : Finset Plane) (hTX : T ⊆ X)
    (hT : 5 * T.card ≤ X.card)
    (c : {x : Plane // x ∈ X \ T} → ZMod 3)
    (hc : ∀ u v : {x : Plane // x ∈ X \ T}, dist u.1 v.1 = 1 → c u ≠ c v) :
    4 * X.card ≤ 15 * (UnitDistancePlaneGraph (X : Set Plane)).indepNum := by
  have h := indepNum_ge_of_vd3 X T hTX c hc
  have hTXc : T.card ≤ X.card := Finset.card_le_card hTX
  omega

/-! ## Section 2: Exact Real Sector Cochain `psiEdge` (Theorem V6 Geometric Core) -/

/-- Coordinate squared distance helper. -/
lemma dist_sq_coords {p q : Plane} :
    (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 = dist p q ^ 2 := by
  have h := dot2_self_eq_dist_sq p q
  simp only [dot2, PiLp.sub_apply] at h
  nlinarith

/-- Exact `Int.floor`-based 6-sector alternating sign `(-1)^⌊3(α - θ₀)/π⌋ ∈ {1, -1} ⊆ ZMod 3`. -/
noncomputable def psiAngle (θ₀ α : ℝ) : ZMod 3 :=
  if Int.floor (3 * (α - θ₀) / Real.pi) % 2 = 0 then (1 : ZMod 3) else (-1 : ZMod 3)

lemma psiAngle_ne_zero (θ₀ α : ℝ) : psiAngle θ₀ α ≠ 0 := by
  unfold psiAngle
  split_ifs <;> decide

lemma psiAngle_add_int_mul_pi_div_three (θ₀ α : ℝ) (k : ℤ) :
    psiAngle θ₀ (α + (k : ℝ) * (Real.pi / 3)) =
      if k % 2 = 0 then psiAngle θ₀ α else -psiAngle θ₀ α := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have harg : 3 * (α + (k : ℝ) * (Real.pi / 3) - θ₀) / Real.pi =
      3 * (α - θ₀) / Real.pi + (k : ℝ) := by
    field_simp [hpi]
    ring
  unfold psiAngle
  rw [harg, Int.floor_add_intCast]
  set m := Int.floor (3 * (α - θ₀) / Real.pi)
  rcases Int.emod_two_eq_zero_or_one m with hm | hm <;>
    rcases Int.emod_two_eq_zero_or_one k with hk | hk <;>
    simp [Int.add_emod, hm, hk]

lemma psiAngle_add_int_mul_two_pi (θ₀ α : ℝ) (k : ℤ) :
    psiAngle θ₀ (α + 2 * Real.pi * (k : ℝ)) = psiAngle θ₀ α := by
  have h : α + 2 * Real.pi * (k : ℝ) = α + ((6 * k : ℤ) : ℝ) * (Real.pi / 3) := by
    push_cast; ring
  rw [h, psiAngle_add_int_mul_pi_div_three]
  have hev : (6 * k) % 2 = 0 := by omega
  simp [hev]

lemma psiAngle_congr_angle (θ₀ : ℝ) {α β : ℝ} (h : (α : Real.Angle) = (β : Real.Angle)) :
    psiAngle θ₀ α = psiAngle θ₀ β := by
  rcases Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp h with ⟨k, hk⟩
  have hα : α = β + 2 * Real.pi * (k : ℝ) := by linarith
  rw [hα, psiAngle_add_int_mul_two_pi]

lemma psiAngle_add_pi (θ₀ α : ℝ) : psiAngle θ₀ (α + Real.pi) = -psiAngle θ₀ α := by
  have h : α + Real.pi = α + ((3 : ℤ) : ℝ) * (Real.pi / 3) := by push_cast; ring
  rw [h, psiAngle_add_int_mul_pi_div_three]
  simp

lemma psiAngle_add_two_pi_div_three (θ₀ α : ℝ) :
    psiAngle θ₀ (α + 2 * Real.pi / 3) = psiAngle θ₀ α := by
  have h : α + 2 * Real.pi / 3 = α + ((2 : ℤ) : ℝ) * (Real.pi / 3) := by push_cast; ring
  rw [h, psiAngle_add_int_mul_pi_div_three]
  simp

lemma psiAngle_sub_two_pi_div_three (θ₀ α : ℝ) :
    psiAngle θ₀ (α - 2 * Real.pi / 3) = psiAngle θ₀ α := by
  have h := psiAngle_add_two_pi_div_three θ₀ (α - 2 * Real.pi / 3)
  simpa [sub_add_cancel] using h.symm

/-- Embed `Plane` (`EuclideanSpace ℝ (Fin 2)`) into `ℂ`. -/
def toComplex (v : Plane) : ℂ := ⟨v 0, v 1⟩

lemma toComplex_neg (v : Plane) : toComplex (-v) = -toComplex v := by
  apply Complex.ext <;> simp [toComplex]

lemma toComplex_ne_zero_of_ne {p q : Plane} (h : p ≠ q) : toComplex (q - p) ≠ 0 := by
  intro h0
  apply h
  ext i
  fin_cases i
  · change p 0 = q 0
    have := congrArg Complex.re h0; simp [toComplex] at this; linarith
  · change p 1 = q 1
    have := congrArg Complex.im h0; simp [toComplex] at this; linarith

/-- Exact `Theorem V6` 6-sector edge cochain `ψ_{θ₀}(p → q) ∈ {1, -1} ⊆ ZMod 3`. -/
noncomputable def psiEdge (θ₀ : ℝ) (p q : Plane) : ZMod 3 :=
  psiAngle θ₀ (Complex.arg (toComplex (q - p)))

theorem psiEdge_ne_zero (θ₀ : ℝ) (p q : Plane) : psiEdge θ₀ p q ≠ 0 :=
  psiAngle_ne_zero θ₀ _

/-- **Exact Antisymmetry (`Theorem V6`, Part 1):** `ψ_{θ₀}(q → p) = -ψ_{θ₀}(p → q)` for all
distinct `p, q ∈ ℝ²`, including exact sector-boundary angles. -/
theorem psiEdge_antisymm (θ₀ : ℝ) {p q : Plane} (hpq : p ≠ q) :
    psiEdge θ₀ q p = -psiEdge θ₀ p q := by
  unfold psiEdge
  have hcmplx : toComplex (p - q) = -toComplex (q - p) := by
    rw [← toComplex_neg]; congr 1; simp
  rw [hcmplx]
  have hne : toComplex (q - p) ≠ 0 := toComplex_ne_zero_of_ne hpq
  have hang : (Complex.arg (-toComplex (q - p)) : Real.Angle) =
      ((Complex.arg (toComplex (q - p)) + Real.pi : ℝ) : Real.Angle) := by
    rw [Complex.arg_neg_coe_angle hne, Real.Angle.coe_add]
  rw [psiAngle_congr_angle θ₀ hang, psiAngle_add_pi]

lemma psiAngle_arg_mul_exp (θ₀ : ℝ) {z : ℂ} (hz : z ≠ 0) (φ : ℝ)
    (hφ : φ = 2 * Real.pi / 3 ∨ φ = -(2 * Real.pi / 3)) :
    psiAngle θ₀ (Complex.arg (z * Complex.exp (φ * Complex.I))) = psiAngle θ₀ (Complex.arg z) := by
  have hang : (Complex.arg (z * Complex.exp (φ * Complex.I)) : Real.Angle) =
      ((Complex.arg z + φ : ℝ) : Real.Angle) := by
    rw [Complex.arg_mul_coe_angle hz (Complex.exp_ne_zero _),
        Complex.arg_exp_mul_I, Real.Angle.coe_toIocMod, Real.Angle.coe_add]
  rw [psiAngle_congr_angle θ₀ hang]
  rcases hφ with rfl | rfl
  · exact psiAngle_add_two_pi_div_three θ₀ _
  · simpa [sub_eq_add_neg] using psiAngle_sub_two_pi_div_three θ₀ (Complex.arg z)

/-- Pure `ℝ` algebraic core for equilateral triangle edge rotation by `±120°`. -/
private lemma eq_triangle_rot_real {x₁ y₁ x₂ y₂ : ℝ}
    (h1 : x₁ ^ 2 + y₁ ^ 2 = 1) (h2 : x₂ ^ 2 + y₂ ^ 2 = 1)
    (h3 : (x₁ + x₂) ^ 2 + (y₁ + y₂) ^ 2 = 1) :
    (x₂ = -(1 / 2) * x₁ - (Real.sqrt 3 / 2) * y₁ ∧
     y₂ = (Real.sqrt 3 / 2) * x₁ - (1 / 2) * y₁) ∨
    (x₂ = -(1 / 2) * x₁ + (Real.sqrt 3 / 2) * y₁ ∧
     y₂ = -(Real.sqrt 3 / 2) * x₁ - (1 / 2) * y₁) := by
  have hdot : x₁ * x₂ + y₁ * y₂ = -(1 / 2 : ℝ) := by nlinarith
  have hcr2 : (x₁ * y₂ - y₁ * x₂) ^ 2 = 3 / 4 := by nlinarith [h1, h2, hdot]
  have hsq3 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hcases : x₁ * y₂ - y₁ * x₂ = Real.sqrt 3 / 2 ∨
      x₁ * y₂ - y₁ * x₂ = -(Real.sqrt 3 / 2) := by
    have hfac : (x₁ * y₂ - y₁ * x₂ - Real.sqrt 3 / 2) *
        (x₁ * y₂ - y₁ * x₂ + Real.sqrt 3 / 2) = 0 := by nlinarith [hcr2, hsq3]
    rcases mul_eq_zero.mp hfac with h | h
    · left; linarith
    · right; linarith
  rcases hcases with hcr | hcr
  · left
    constructor
    · have : (x₁ ^ 2 + y₁ ^ 2) * x₂ = x₁ * (x₁ * x₂ + y₁ * y₂) - y₁ * (x₁ * y₂ - y₁ * x₂) := by ring
      rw [h1, hdot, hcr] at this; linarith
    · have : (x₁ ^ 2 + y₁ ^ 2) * y₂ = y₁ * (x₁ * x₂ + y₁ * y₂) + x₁ * (x₁ * y₂ - y₁ * x₂) := by ring
      rw [h1, hdot, hcr] at this; linarith
  · right
    constructor
    · have : (x₁ ^ 2 + y₁ ^ 2) * x₂ = x₁ * (x₁ * x₂ + y₁ * y₂) - y₁ * (x₁ * y₂ - y₁ * x₂) := by ring
      rw [h1, hdot, hcr] at this; linarith
    · have : (x₁ ^ 2 + y₁ ^ 2) * y₂ = y₁ * (x₁ * x₂ + y₁ * y₂) + x₁ * (x₁ * y₂ - y₁ * x₂) := by ring
      rw [h1, hdot, hcr] at this; linarith

/-- **Zero Circulation on Every Unit Equilateral Triangle (`Theorem V6`, Part 2):**
All three directed sides of any unit equilateral triangle receive the same `psiEdge` value, so
their sum is `0 ∈ ZMod 3`. -/
theorem psiEdge_triangle_zero (θ₀ : ℝ) {a b c : Plane}
    (hab : dist a b = 1) (hbc : dist b c = 1) (hca : dist c a = 1) :
    psiEdge θ₀ a b + psiEdge θ₀ b c + psiEdge θ₀ c a = 0 := by
  have h1 : (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 = 1 := by rw [dist_sq_coords, hab]; norm_num
  have h2 : (c 0 - b 0) ^ 2 + (c 1 - b 1) ^ 2 = 1 := by rw [dist_sq_coords, hbc]; norm_num
  have h3 : ((b 0 - a 0) + (c 0 - b 0)) ^ 2 + ((b 1 - a 1) + (c 1 - b 1)) ^ 2 = 1 := by
    have hca' : (a 0 - c 0) ^ 2 + (a 1 - c 1) ^ 2 = 1 := by rw [dist_sq_coords, hca]; norm_num
    nlinarith
  have hne1 : toComplex (b - a) ≠ 0 := toComplex_ne_zero_of_ne (by intro h; simp [h] at hab)
  have hne2 : toComplex (c - b) ≠ 0 := toComplex_ne_zero_of_ne (by intro h; simp [h] at hbc)
  have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hrot := eq_triangle_rot_real h1 h2 h3
  have hzmod3 : ∀ s : ZMod 3, s + s + s = 0 := by
    intro s
    have h3z : (3 : ZMod 3) = 0 := by decide
    calc s + s + s = (3 : ZMod 3) * s := by ring
      _ = 0 := by rw [h3z, zero_mul]
  have hexp : ∀ φ : ℝ, Complex.exp ((φ : ℂ) * Complex.I) = ⟨Real.cos φ, Real.sin φ⟩ := by
    intro φ
    apply Complex.ext
    · exact Complex.exp_ofReal_mul_I_re φ
    · exact Complex.exp_ofReal_mul_I_im φ
  rcases hrot with ⟨hx2, hy2⟩ | ⟨hx2, hy2⟩
  · have h12 : toComplex (c - b) = toComplex (b - a) * Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
      rw [hexp, hcos, hsin]
      apply Complex.ext <;> simp [toComplex, Complex.mul_re, Complex.mul_im] <;> linarith
    have h23 : toComplex (a - c) = toComplex (c - b) * Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
      rw [hexp, hcos, hsin]
      apply Complex.ext
      · simp only [toComplex, Complex.mul_re, PiLp.sub_apply]
        have hsub : a 0 - c 0 = -(b 0 - a 0) - (c 0 - b 0) := by ring
        rw [hsub, hx2, hy2]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
      · simp only [toComplex, Complex.mul_im, PiLp.sub_apply]
        have hsub : a 1 - c 1 = -(b 1 - a 1) - (c 1 - b 1) := by ring
        rw [hsub, hx2, hy2]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
    have e1 : psiEdge θ₀ b c = psiEdge θ₀ a b := by
      unfold psiEdge; rw [h12]; exact psiAngle_arg_mul_exp θ₀ hne1 _ (Or.inl rfl)
    have e2 : psiEdge θ₀ c a = psiEdge θ₀ b c := by
      unfold psiEdge; rw [h23]; exact psiAngle_arg_mul_exp θ₀ hne2 _ (Or.inl rfl)
    rw [e2, e1]; exact hzmod3 _
  · have hcosn : Real.cos (-(2 * Real.pi / 3)) = -(1 / 2 : ℝ) := by rw [Real.cos_neg, hcos]
    have hsinn : Real.sin (-(2 * Real.pi / 3)) = -(Real.sqrt 3 / 2) := by rw [Real.sin_neg, hsin]
    have h12 : toComplex (c - b) = toComplex (b - a) * Complex.exp (((-(2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I) := by
      rw [hexp, hcosn, hsinn]
      apply Complex.ext <;> simp [toComplex, Complex.mul_re, Complex.mul_im] <;> linarith
    have h23 : toComplex (a - c) = toComplex (c - b) * Complex.exp (((-(2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I) := by
      rw [hexp, hcosn, hsinn]
      apply Complex.ext
      · simp only [toComplex, Complex.mul_re, PiLp.sub_apply]
        have hsub : a 0 - c 0 = -(b 0 - a 0) - (c 0 - b 0) := by ring
        rw [hsub, hx2, hy2]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
      · simp only [toComplex, Complex.mul_im, PiLp.sub_apply]
        have hsub : a 1 - c 1 = -(b 1 - a 1) - (c 1 - b 1) := by ring
        rw [hsub, hx2, hy2]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
    have e1 : psiEdge θ₀ b c = psiEdge θ₀ a b := by
      unfold psiEdge; rw [h12]; exact psiAngle_arg_mul_exp θ₀ hne1 _ (Or.inr rfl)
    have e2 : psiEdge θ₀ c a = psiEdge θ₀ b c := by
      unfold psiEdge; rw [h23]; exact psiAngle_arg_mul_exp θ₀ hne2 _ (Or.inr rfl)
    rw [e2, e1]; exact hzmod3 _

/-- Pure `ℝ` algebraic core for unit 4-cycle parallelogram law. -/
private lemma unit_quad_parallelogram_real {ax ay bx by_ cx cy dx dy : ℝ}
    (h1 : (bx - ax) ^ 2 + (by_ - ay) ^ 2 = 1)
    (h2 : (cx - bx) ^ 2 + (cy - by_) ^ 2 = 1)
    (h3 : (dx - cx) ^ 2 + (dy - cy) ^ 2 = 1)
    (h4 : (ax - dx) ^ 2 + (ay - dy) ^ 2 = 1)
    (hu : (cx - ax) ^ 2 + (cy - ay) ^ 2 > 0)
    (hq : (bx - dx) ^ 2 + (by_ - dy) ^ 2 > 0) :
    bx + dx = ax + cx ∧ by_ + dy = ay + cy := by
  set ux := cx - ax
  set uy := cy - ay
  set px := bx + dx - ax - cx
  set py := by_ + dy - ay - cy
  set qx := bx - dx
  set qy := by_ - dy
  have hpu : px * ux + py * uy = 0 := by
    have id1 : 2 * (px * ux + py * uy) =
        ((bx - ax) ^ 2 + (by_ - ay) ^ 2 - ((cx - bx) ^ 2 + (cy - by_) ^ 2)) +
        ((ax - dx) ^ 2 + (ay - dy) ^ 2 - ((dx - cx) ^ 2 + (dy - cy) ^ 2)) := by
      simp only [ux, uy, px, py]; ring
    linarith [id1, h1, h2, h3, h4]
  have hqu : qx * ux + qy * uy = 0 := by
    have id2 : 2 * (qx * ux + qy * uy) =
        ((bx - ax) ^ 2 + (by_ - ay) ^ 2 - ((cx - bx) ^ 2 + (cy - by_) ^ 2)) -
        ((ax - dx) ^ 2 + (ay - dy) ^ 2 - ((dx - cx) ^ 2 + (dy - cy) ^ 2)) := by
      simp only [ux, uy, qx, qy]; ring
    linarith [id2, h1, h2, h3, h4]
  have hpq : px * qx + py * qy = 0 := by
    have id3 : 2 * (px * qx + py * qy) =
        (((bx - ax) ^ 2 + (by_ - ay) ^ 2) + ((cx - bx) ^ 2 + (cy - by_) ^ 2)) -
        (((dx - cx) ^ 2 + (dy - cy) ^ 2) + ((ax - dx) ^ 2 + (ay - dy) ^ 2)) := by
      simp only [px, py, qx, qy]; ring
    linarith [id3, h1, h2, h3, h4]
  have hpar : px * qy - py * qx = 0 := by
    have hm1 : (px * qy - py * qx) * ux = qy * (px * ux + py * uy) - py * (qx * ux + qy * uy) := by ring
    have hm2 : (px * qy - py * qx) * uy = px * (qx * ux + qy * uy) - qx * (px * ux + py * uy) := by ring
    rw [hpu, hqu] at hm1 hm2
    have hsq : (px * qy - py * qx) ^ 2 * (ux ^ 2 + uy ^ 2) =
        ((px * qy - py * qx) * ux) ^ 2 + ((px * qy - py * qx) * uy) ^ 2 := by ring
    rw [hm1, hm2] at hsq
    simp only [mul_zero, sub_self, zero_pow (by norm_num : 2 ≠ 0), add_zero] at hsq
    rcases mul_eq_zero.mp hsq with h0 | hu0
    · exact sq_eq_zero_iff.mp h0
    · linarith
  have hlag : (px ^ 2 + py ^ 2) * (qx ^ 2 + qy ^ 2) =
      (px * qx + py * qy) ^ 2 + (px * qy - py * qx) ^ 2 := by ring
  rw [hpq, hpar] at hlag
  have hp0 : px ^ 2 + py ^ 2 = 0 := by
    have : (px ^ 2 + py ^ 2) * (qx ^ 2 + qy ^ 2) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · linarith
  have hpx : px = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg px, sq_nonneg py, hp0])
  have hpy : py = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg px, sq_nonneg py, hp0])
  exact ⟨by linarith, by linarith⟩

/-- **Unit 4-Cycle Parallelogram Law:** Every non-degenerate unit 4-cycle `(a, b, c, d)` in `ℝ²`
(`a ≠ c` and `b ≠ d`) is a unit rhombus: `b - a = c - d` and `c - b = d - a`. -/
theorem unit_quad_is_parallelogram {a b c d : Plane}
    (hab : dist a b = 1) (hbc : dist b c = 1) (hcd : dist c d = 1) (hda : dist d a = 1)
    (hac : a ≠ c) (hbd : b ≠ d) :
    b - a = c - d ∧ c - b = d - a := by
  have h1 : (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 = 1 := by rw [dist_sq_coords, hab]; norm_num
  have h2 : (c 0 - b 0) ^ 2 + (c 1 - b 1) ^ 2 = 1 := by rw [dist_sq_coords, hbc]; norm_num
  have h3 : (d 0 - c 0) ^ 2 + (d 1 - c 1) ^ 2 = 1 := by rw [dist_sq_coords, hcd]; norm_num
  have h4 : (a 0 - d 0) ^ 2 + (a 1 - d 1) ^ 2 = 1 := by rw [dist_sq_coords, hda]; norm_num
  have hu : (c 0 - a 0) ^ 2 + (c 1 - a 1) ^ 2 > 0 := by
    rw [dist_sq_coords]; exact sq_pos_of_pos (dist_pos.mpr hac)
  have hq : (b 0 - d 0) ^ 2 + (b 1 - d 1) ^ 2 > 0 := by
    have : (b 0 - d 0) ^ 2 + (b 1 - d 1) ^ 2 = dist d b ^ 2 := dist_sq_coords
    rw [this]; exact sq_pos_of_pos (dist_pos.mpr hbd.symm)
  obtain ⟨hx, hy⟩ := unit_quad_parallelogram_real h1 h2 h3 h4 hu hq
  constructor
  · ext i; fin_cases i
    · change b 0 - a 0 = c 0 - d 0; linarith
    · change b 1 - a 1 = c 1 - d 1; linarith
  · ext i; fin_cases i
    · change c 0 - b 0 = d 0 - a 0; linarith
    · change c 1 - b 1 = d 1 - a 1; linarith

/-- **Zero Circulation on Every Unit Rhombus (`Theorem V6`, Part 3):**
Every non-degenerate unit 4-cycle `(a, b, c, d)` has exact zero circulation under `psiEdge`. -/
theorem psiEdge_rhombus_zero (θ₀ : ℝ) {a b c d : Plane}
    (hab : dist a b = 1) (hbc : dist b c = 1) (hcd : dist c d = 1) (hda : dist d a = 1)
    (hac : a ≠ c) (hbd : b ≠ d) :
    psiEdge θ₀ a b + psiEdge θ₀ b c + psiEdge θ₀ c d + psiEdge θ₀ d a = 0 := by
  obtain ⟨hpar1, hpar2⟩ := unit_quad_is_parallelogram hab hbc hcd hda hac hbd
  have hcd_eq : d - c = -(b - a) := by rw [hpar1]; simp
  have hda_eq : a - d = -(c - b) := by rw [hpar2]; simp
  have hab_ne : a ≠ b := by intro h; simp [h] at hab
  have hbc_ne : b ≠ c := by intro h; simp [h] at hbc
  have e1 : psiEdge θ₀ c d = -psiEdge θ₀ a b := by
    have : psiEdge θ₀ c d = psiEdge θ₀ b a := by unfold psiEdge; rw [hcd_eq]; simp
    rw [this, psiEdge_antisymm θ₀ hab_ne]
  have e2 : psiEdge θ₀ d a = -psiEdge θ₀ b c := by
    have : psiEdge θ₀ d a = psiEdge θ₀ c b := by unfold psiEdge; rw [hda_eq]; simp
    rw [this, psiEdge_antisymm θ₀ hbc_ne]
  rw [e1, e2]
  ring

/-! ## Section 3: Pure Inner-Product Proof of `EFA-3` (Gate 10C `PASS [P]+[V]`) -/

/-- Pure `ℝ` algebraic core for `EFA-3` (`d · f ≤ 0`). -/
private lemma efa3_step_real {ex ey fx fy dx dy : ℝ}
    (he1 : ex ^ 2 + ey ^ 2 = 1) (hf3 : fx ^ 2 + fy ^ 2 = 3) (hfe : fx * ex + fy * ey = 0)
    (hd : dx ^ 2 + dy ^ 2 = 1)
    (hminus : dx * (fx - ex) + dy * (fy - ey) ≤ 1)
    (hplus : dx * (fx + ex) + dy * (fy + ey) ≤ 1) :
    dx * fx + dy * fy ≤ 0 := by
  set a := dx * fx + dy * fy
  set b := dx * ex + dy * ey
  have hsum : a + b ≤ 1 := by linarith
  have hdif : a - b ≤ 1 := by linarith
  have hdet : (fx * ey - fy * ex) ^ 2 = 3 := by
    have hid : (fx * ey - fy * ex) ^ 2 = (fx ^ 2 + fy ^ 2) * (ex ^ 2 + ey ^ 2) - (fx * ex + fy * ey) ^ 2 := by ring
    rw [hid, hf3, he1, hfe]; norm_num
  have hlag : a ^ 2 * (ex ^ 2 + ey ^ 2) + b ^ 2 * (fx ^ 2 + fy ^ 2) -
      2 * a * b * (fx * ex + fy * ey) = (dx ^ 2 + dy ^ 2) * (fx * ey - fy * ex) ^ 2 := by
    simp only [a, b]; ring
  rw [he1, hf3, hfe, hd, hdet] at hlag
  have hparseval : a ^ 2 + 3 * b ^ 2 = 3 := by linarith
  by_contra hpos
  have ha_pos : 0 < a := lt_of_not_ge hpos
  have ha1 : a ≤ 1 := by linarith
  have hb2 : b ^ 2 ≤ (1 - a) ^ 2 := by
    have : 0 ≤ (1 - a - b) * (1 - a + b) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  nlinarith [hparseval, hb2, ha_pos, ha1]

/-- Pure `ℝ` algebraic expansion for `1 ≤ ‖d - c‖²` with `‖d‖² = ‖c‖² = 1` giving `2 d·c ≤ 1`. -/
private lemma dot_le_half_of_dist_ge_one {dx dy cx cy : ℝ}
    (hd : dx ^ 2 + dy ^ 2 = 1) (hc : cx ^ 2 + cy ^ 2 = 1)
    (hdist : 1 ≤ (dx - cx) ^ 2 + (dy - cy) ^ 2) :
    2 * (dx * cx + dy * cy) ≤ 1 := by
  have hid : (dx - cx) ^ 2 + (dy - cy) ^ 2 = (dx ^ 2 + dy ^ 2) + (cx ^ 2 + cy ^ 2) - 2 * (dx * cx + dy * cy) := by ring
  linarith

/-- **Law `EFA-3` (Pure Coordinate-Free / Inner-Product Proof):**
Let `v` be incident to two unit equilateral triangles `(v, u₁, w)` and `(v, w, u₂)` sharing
edge `v w` (`u₁ ≠ u₂`). For ANY unit neighbor `x₁` of `u₁` and ANY unit neighbor `x₂` of `u₂`
satisfying `dist v xᵢ ≥ 1` and `dist w xᵢ ≥ 1` (`i = 1, 2`), we have `dist x₁ x₂ ≥ √3 > 1`
(forcing the third face at `v` to have length `≥ 6`). -/
theorem efa3_dist_ge_sqrt3 {v w u₁ u₂ x₁ x₂ : Plane}
    (hvw : dist v w = 1)
    (hvu1 : dist v u₁ = 1) (hwu1 : dist w u₁ = 1)
    (hvu2 : dist v u₂ = 1) (hwu2 : dist w u₂ = 1)
    (hu12 : u₁ ≠ u₂)
    (hx1u1 : dist u₁ x₁ = 1) (hx1v : 1 ≤ dist v x₁) (hx1w : 1 ≤ dist w x₁)
    (hx2u2 : dist u₂ x₂ = 1) (hx2v : 1 ≤ dist v x₂) (hx2w : 1 ≤ dist w x₂) :
    Real.sqrt 3 ≤ dist x₁ x₂ := by
  have hvw_ne : v ≠ w := by intro h; simp [h] at hvw
  obtain ⟨hpar1, _⟩ := unit_quad_is_parallelogram hvu1 (by simpa [dist_comm] using hwu1)
    hwu2 (by simpa [dist_comm] using hvu2) hvw_ne hu12
  set ex := w 0 - v 0
  set ey := w 1 - v 1
  set fx := u₂ 0 - u₁ 0
  set fy := u₂ 1 - u₁ 1
  have he1 : ex ^ 2 + ey ^ 2 = 1 := by rw [dist_sq_coords, hvw]; norm_num
  have hu1_sq : (u₁ 0 - v 0) ^ 2 + (u₁ 1 - v 1) ^ 2 = 1 := by rw [dist_sq_coords, hvu1]; norm_num
  have hu1w_sq : (u₁ 0 - w 0) ^ 2 + (u₁ 1 - w 1) ^ 2 = 1 := by rw [dist_sq_coords, hwu1]; norm_num
  have hmid0 : u₁ 0 + u₂ 0 = v 0 + w 0 := by
    have := congrArg (fun p : Plane => p 0) hpar1; simp at this; linarith
  have hmid1 : u₁ 1 + u₂ 1 = v 1 + w 1 := by
    have := congrArg (fun p : Plane => p 1) hpar1; simp at this; linarith
  have hv_u1_0 : v 0 - u₁ 0 = (fx - ex) / 2 := by simp [fx, ex]; linarith
  have hv_u1_1 : v 1 - u₁ 1 = (fy - ey) / 2 := by simp [fy, ey]; linarith
  have hw_u1_0 : w 0 - u₁ 0 = (fx + ex) / 2 := by simp [fx, ex]; linarith
  have hw_u1_1 : w 1 - u₁ 1 = (fy + ey) / 2 := by simp [fy, ey]; linarith
  have h1' : ((fx - ex) / 2) ^ 2 + ((fy - ey) / 2) ^ 2 = 1 := by
    have : (v 0 - u₁ 0) ^ 2 + (v 1 - u₁ 1) ^ 2 = 1 := by
      have hid : (v 0 - u₁ 0) ^ 2 + (v 1 - u₁ 1) ^ 2 = (u₁ 0 - v 0) ^ 2 + (u₁ 1 - v 1) ^ 2 := by ring
      linarith
    rw [hv_u1_0, hv_u1_1] at this; exact this
  have h2' : ((fx + ex) / 2) ^ 2 + ((fy + ey) / 2) ^ 2 = 1 := by
    have : (w 0 - u₁ 0) ^ 2 + (w 1 - u₁ 1) ^ 2 = 1 := by
      have hid : (w 0 - u₁ 0) ^ 2 + (w 1 - u₁ 1) ^ 2 = (u₁ 0 - w 0) ^ 2 + (u₁ 1 - w 1) ^ 2 := by ring
      linarith
    rw [hw_u1_0, hw_u1_1] at this; exact this
  have hfe : fx * ex + fy * ey = 0 := by
    have hid : fx * ex + fy * ey =
        ((fx + ex) / 2) ^ 2 + ((fy + ey) / 2) ^ 2 - (((fx - ex) / 2) ^ 2 + ((fy - ey) / 2) ^ 2) := by ring
    linarith [hid, h1', h2']
  have hf3 : fx ^ 2 + fy ^ 2 = 3 := by
    have hid : fx ^ 2 + fy ^ 2 =
        2 * (((fx - ex) / 2) ^ 2 + ((fy - ey) / 2) ^ 2 + (((fx + ex) / 2) ^ 2 + ((fy + ey) / 2) ^ 2)) -
        (ex ^ 2 + ey ^ 2) := by ring
    linarith [hid, h1', h2', he1]
  have hd1 : (x₁ 0 - u₁ 0) * fx + (x₁ 1 - u₁ 1) * fy ≤ 0 := by
    have h1 : (x₁ 0 - u₁ 0) ^ 2 + (x₁ 1 - u₁ 1) ^ 2 = 1 := by rw [dist_sq_coords, hx1u1]; norm_num
    have hv1 : 1 ≤ ((x₁ 0 - u₁ 0) - (fx - ex) / 2) ^ 2 + ((x₁ 1 - u₁ 1) - (fy - ey) / 2) ^ 2 := by
      have hdv : 1 ≤ (x₁ 0 - v 0) ^ 2 + (x₁ 1 - v 1) ^ 2 := by rw [dist_sq_coords]; exact one_le_pow₀ hx1v
      have hre : (x₁ 0 - u₁ 0) - (fx - ex) / 2 = x₁ 0 - v 0 := by rw [← hv_u1_0]; ring
      have him : (x₁ 1 - u₁ 1) - (fy - ey) / 2 = x₁ 1 - v 1 := by rw [← hv_u1_1]; ring
      rw [hre, him]; exact hdv
    have hw1 : 1 ≤ ((x₁ 0 - u₁ 0) - (fx + ex) / 2) ^ 2 + ((x₁ 1 - u₁ 1) - (fy + ey) / 2) ^ 2 := by
      have hdw : 1 ≤ (x₁ 0 - w 0) ^ 2 + (x₁ 1 - w 1) ^ 2 := by rw [dist_sq_coords]; exact one_le_pow₀ hx1w
      have hre : (x₁ 0 - u₁ 0) - (fx + ex) / 2 = x₁ 0 - w 0 := by rw [← hw_u1_0]; ring
      have him : (x₁ 1 - u₁ 1) - (fy + ey) / 2 = x₁ 1 - w 1 := by rw [← hw_u1_1]; ring
      rw [hre, him]; exact hdw
    have hm := dot_le_half_of_dist_ge_one h1 h1' hv1
    have hp := dot_le_half_of_dist_ge_one h1 h2' hw1
    exact efa3_step_real he1 hf3 hfe h1 (by linarith) (by linarith)
  have hd2 : 0 ≤ (x₂ 0 - u₂ 0) * fx + (x₂ 1 - u₂ 1) * fy := by
    have hu2_v0 : u₂ 0 - v 0 = (fx + ex) / 2 := by simp [fx, ex]; linarith
    have hu2_v1 : u₂ 1 - v 1 = (fy + ey) / 2 := by simp [fy, ey]; linarith
    have hu2_w0 : u₂ 0 - w 0 = (fx - ex) / 2 := by simp [fx, ex]; linarith
    have hu2_w1 : u₂ 1 - w 1 = (fy - ey) / 2 := by simp [fy, ey]; linarith
    have h2 : (-(x₂ 0 - u₂ 0)) ^ 2 + (-(x₂ 1 - u₂ 1)) ^ 2 = 1 := by
      have : (x₂ 0 - u₂ 0) ^ 2 + (x₂ 1 - u₂ 1) ^ 2 = 1 := by rw [dist_sq_coords, hx2u2]; norm_num
      linarith [neg_sq (x₂ 0 - u₂ 0), neg_sq (x₂ 1 - u₂ 1)]
    have hw2 : 1 ≤ (-(x₂ 0 - u₂ 0) - (fx - ex) / 2) ^ 2 + (-(x₂ 1 - u₂ 1) - (fy - ey) / 2) ^ 2 := by
      have hdw : 1 ≤ (x₂ 0 - w 0) ^ 2 + (x₂ 1 - w 1) ^ 2 := by rw [dist_sq_coords]; exact one_le_pow₀ hx2w
      have hre : -(x₂ 0 - u₂ 0) - (fx - ex) / 2 = -(x₂ 0 - w 0) := by rw [← hu2_w0]; ring
      have him : -(x₂ 1 - u₂ 1) - (fy - ey) / 2 = -(x₂ 1 - w 1) := by rw [← hu2_w1]; ring
      rw [hre, him, neg_sq, neg_sq]; exact hdw
    have hv2 : 1 ≤ (-(x₂ 0 - u₂ 0) - (fx + ex) / 2) ^ 2 + (-(x₂ 1 - u₂ 1) - (fy + ey) / 2) ^ 2 := by
      have hdv : 1 ≤ (x₂ 0 - v 0) ^ 2 + (x₂ 1 - v 1) ^ 2 := by rw [dist_sq_coords]; exact one_le_pow₀ hx2v
      have hre : -(x₂ 0 - u₂ 0) - (fx + ex) / 2 = -(x₂ 0 - v 0) := by rw [← hu2_v0]; ring
      have him : -(x₂ 1 - u₂ 1) - (fy + ey) / 2 = -(x₂ 1 - v 1) := by rw [← hu2_v1]; ring
      rw [hre, him, neg_sq, neg_sq]; exact hdv
    have hm := dot_le_half_of_dist_ge_one h2 h1' hw2
    have hp := dot_le_half_of_dist_ge_one h2 h2' hv2
    have hneg := efa3_step_real he1 hf3 hfe h2 (by linarith) (by linarith)
    linarith
  have hproj : (x₂ 0 - x₁ 0) * fx + (x₂ 1 - x₁ 1) * fy ≥ 3 := by
    have : (x₂ 0 - x₁ 0) * fx + (x₂ 1 - x₁ 1) * fy =
        ((x₂ 0 - u₂ 0) * fx + (x₂ 1 - u₂ 1) * fy) + (fx ^ 2 + fy ^ 2) -
        ((x₁ 0 - u₁ 0) * fx + (x₁ 1 - u₁ 1) * fy) := by
      simp only [fx, fy]; ring
    linarith
  have hdist_sq : dist x₁ x₂ ^ 2 ≥ 3 := by
    have hid : ((x₂ 0 - x₁ 0) ^ 2 + (x₂ 1 - x₁ 1) ^ 2) * (fx ^ 2 + fy ^ 2) =
        ((x₂ 0 - x₁ 0) * fx + (x₂ 1 - x₁ 1) * fy) ^ 2 +
        ((x₂ 0 - x₁ 0) * fy - (x₂ 1 - x₁ 1) * fx) ^ 2 := by ring
    rw [dist_sq_coords, hf3] at hid
    have hsq1 : 0 ≤ ((x₂ 0 - x₁ 0) * fy - (x₂ 1 - x₁ 1) * fx) ^ 2 := sq_nonneg _
    have hsq2 : 9 ≤ ((x₂ 0 - x₁ 0) * fx + (x₂ 1 - x₁ 1) * fy) ^ 2 := by
      have : 0 ≤ ((x₂ 0 - x₁ 0) * fx + (x₂ 1 - x₁ 1) * fy - 3) *
          ((x₂ 0 - x₁ 0) * fx + (x₂ 1 - x₁ 1) * fy + 3) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    linarith
  have hnn : 0 ≤ dist x₁ x₂ := dist_nonneg
  rw [← Real.sqrt_sq hnn]
  exact Real.sqrt_le_sqrt hdist_sq

end Erdos1066.CohomologyV6
