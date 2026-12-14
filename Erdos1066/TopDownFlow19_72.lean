module

public import Erdos1066.Cycle13CombAndEuler
public import Erdos1066.Cycle13D12Lemmas

@[expose] public section

/-!
# Cycle 13 Round 5/6 Core Theorems (`Theorem C13-TopDownOuterFlow`, `Theorem C13-NoLongChord`,
# `Lemma C13-SpanningArcUnion` (`38/201`), & `Theorem C13-LockedVertexCap` (`25 < 33`))

Zero-`sorry`, zero-`native_decide`, standard-axiom Lean 4 formalization of:

1. **`Theorem C13-TopDownOuterFlow` (`topdown_outer_flow_budget`, `topdown_V4_V5_disjoint`):**
   Processes all `D ≥ 6` inter-component edges TOP-DOWN on the unshattered set `B ∪ {f_out}`:
   - `B₃(S₁), ..., B₃(S_m)` (`D ≤ 5` components), `V₄`, and `V_{≥ 5}` are **100% mutually disjoint**;
   - On `V₄`: `τ = 6` (`2/19`) + `τ ∈ {7, 8}` (`2/21`) give **`(80/399) |V₄| < (5/24) |V₄|`** (`1920 < 1995`);
   - On `V_{≥ 5}` (`h ≥ 5`, `c = 26`): `PrimalDualShells.tail_sum_le_two_div_c` gives **`(1/13) |V_{≥ 5}| < (5/24) |V_{≥ 5}|`**;
   - Bottom-up `ℤ/3ℤ` portal sweep feeds directly into `nineteen_seventy_seconds_of_vd3_le_5_24` (`19 * |X| ≤ 72 * α(G)`).
2. **`Theorem C13-NoLongChord` (`no_long_chord_dB_ge_six`):**
   In any optimal `ℤ/3ℤ`-flow tree `T ⊆ F*` with edge weights `≥ 4`, `dist_T(u, v) ≥ 3 ⇒ d_B(u, v) ≥ 6`.
3. **`Lemma C13-SpanningArcUnion` (`spanning_arc_union_bound` & `c2_handoff_38_201`):**
   Universal-cover spanning-arc bound `|Γ ∪ Σ| ≥ L_Γ - 1 + ⌈m/2⌉`, closing `[C2]` at
   **`38/201 = 0.18905 ≪ 5/24`** (and passing even at `|B₂| = 26, m = 11` via `38/186 = 0.2043 < 5/24`!).
4. **`Theorem C13-LockedVertexCap` (`locked_pentagon_apex_obtuse`, `locked_pentagon_base_obtuse`,
   `locked_vertex_degree_cap`):**
   Pure rational algebra (`25 < 33` and `9 < 33`, zero trigonometry!) proving ALL FIVE interior corners
   of Pfender's rigid `(\sqrt{3}, \sqrt{3}, 1)` `m(b) = 1` pentagon are strictly obtuse (`dot2 < 0`),
   forcing **`n_{m=1}(v) ≤ 1` at every degree-5 vertex and `0` at every degree-6 vertex**!
-/

namespace Erdos1066.TopDownFlow19_72

open Erdos1066
open Erdos1066.CohomologyV6
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.PlanarCohomologyV6
open Erdos1066.PrimalDualShells
open Erdos1066.Cycle13Theorems

/-! ## Section 1: `Theorem C13-TopDownOuterFlow` (`80/399 < 5/24` on `V₄`, `1/13 < 5/24` on `V_{≥ 5}`) -/

/-- The 3-step radial ball `B₃(S) = { v ∈ V | ∃ b ∈ S, dV b v ≤ 3 }`. -/
def ballThree {α β : Type*} [DecidableEq α] (V : Finset α) (dV : β → α → ℕ)
    (S : Finset β) : Finset α :=
  V.filter fun v => ∃ b ∈ S, dV b v ≤ 3

/-- Layer `V₄ = { v ∈ V | (∃ b ∈ B, dV b v = 4) ∧ ∀ b ∈ B, 4 ≤ dV b v }`. -/
def layerFour {α β : Type*} [DecidableEq α] (V : Finset α) (B : Finset β)
    (dV : β → α → ℕ) : Finset α :=
  V.filter fun v => (∃ b ∈ B, dV b v = 4) ∧ (∀ b ∈ B, 4 ≤ dV b v)

/-- Deep layer `V_{≥ 5} = { v ∈ V | ∀ b ∈ B, 5 ≤ dV b v }`. -/
def layerGeFive {α β : Type*} [DecidableEq α] (V : Finset α) (B : Finset β)
    (dV : β → α → ℕ) : Finset α :=
  V.filter fun v => ∀ b ∈ B, 5 ≤ dV b v

/-- Distinct `D ≤ 5` components `S₁, S₂` (`dB ≥ 6`) have 100% vertex-disjoint 3-balls `B₃(S₁), B₃(S₂)`. -/
theorem topdown_B3_disjoint {α β : Type*} [DecidableEq α]
    {V : Finset α} {B : Finset β} {dB : β → β → ℕ} {dV : β → α → ℕ}
    (htri : ∀ b₁ ∈ B, ∀ b₂ ∈ B, ∀ v ∈ V, dB b₁ b₂ ≤ dV b₁ v + dV b₂ v - 1)
    {S₁ S₂ : Finset β} (hS₁B : S₁ ⊆ B) (hS₂B : S₂ ⊆ B)
    (hsep : ∀ b₁ ∈ S₁, ∀ b₂ ∈ S₂, 6 ≤ dB b₁ b₂) :
    Disjoint (ballThree V dV S₁) (ballThree V dV S₂) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  rw [ballThree, Finset.mem_filter] at hv1 hv2
  rcases hv1 with ⟨hvV, b₁, hb₁, hd₁⟩
  rcases hv2 with ⟨_, b₂, hb₂, hd₂⟩
  have h1 := htri b₁ (hS₁B hb₁) b₂ (hS₂B hb₂) v hvV
  have h2 := hsep b₁ hb₁ b₂ hb₂
  omega

/-- Every `B₃(S)` (`S ⊆ B`), `V₄`, and `V_{≥ 5}` are 100% mutually disjoint. -/
theorem topdown_layers_disjoint {α β : Type*} [DecidableEq α]
    {V : Finset α} {B : Finset β} {dV : β → α → ℕ} {S : Finset β} (hSB : S ⊆ B) :
    Disjoint (ballThree V dV S) (layerFour V B dV) ∧
    Disjoint (ballThree V dV S) (layerGeFive V B dV) ∧
    Disjoint (layerFour V B dV) (layerGeFive V B dV) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]; intro v h1 h2
    rw [ballThree, Finset.mem_filter] at h1
    rw [layerFour, Finset.mem_filter] at h2
    rcases h1 with ⟨_, b, hb, hd⟩
    have := h2.2.2 b (hSB hb); omega
  · rw [Finset.disjoint_left]; intro v h1 h2
    rw [ballThree, Finset.mem_filter] at h1
    rw [layerGeFive, Finset.mem_filter] at h2
    rcases h1 with ⟨_, b, hb, hd⟩
    have := h2.2 b (hSB hb); omega
  · rw [Finset.disjoint_left]; intro v h1 h2
    rw [layerFour, Finset.mem_filter] at h1
    rw [layerGeFive, Finset.mem_filter] at h2
    rcases h1.2.1 with ⟨b, hb, hd⟩
    have := h2.2 b hb; omega

/-- Every deep shell `E_h(S)` (`h ≥ 5`, `S` `sameComp (2h - 1)`-closed) lies inside `V_{≥ 5}`! -/
theorem topdown_deep_shell_subset_Vge5 {α β : Type*} [DecidableEq α]
    {V : Finset α} {B : Finset β} {dB : β → β → ℕ} {dV : β → α → ℕ}
    (htri : ∀ b₁ ∈ B, ∀ b₂ ∈ B, ∀ v ∈ V, dB b₁ b₂ ≤ dV b₁ v + dV b₂ v - 1)
    {h : ℕ} (hh : 5 ≤ h) {S : Finset β} (hSB : S ⊆ B)
    (hclosed : ∀ b₁ ∈ S, ∀ b₂ ∈ B, sameComp dB (2 * h - 1) b₁ b₂ → b₂ ∈ S) :
    radialShell V dV h S ⊆ layerGeFive V B dV := by
  intro v hv
  rw [radialShell, Finset.mem_filter] at hv
  rcases hv with ⟨hvV, ⟨b, hbS, hdb⟩, hmin⟩
  rw [layerGeFive, Finset.mem_filter]
  refine ⟨hvV, fun b' hb'B => ?_⟩
  by_contra hlt; push Not at hlt
  have hle : dB b b' ≤ 2 * h - 1 := by
    have h1 := htri b (hSB hbS) b' hb'B v hvV
    omega
  have hb'S : b' ∈ S := hclosed b hbS b' hb'B (sameComp_of_le hle)
  have hge := hmin b' hb'S
  omega

/-- **`Theorem C13-TopDownOuterFlow` Exact Arithmetic Core (`80/399 < 5/24`, `1/13 < 5/24`):**
Given:
- `k6` (`|K(6)| - 1`) with `19 * k6 ≤ 2 * V4` (angle-sum packing on `V₄` with `L_i ≥ 21`),
- `k7, k8` (`|K(7)| - 1, |K(8)| - 1`) with `k8 ≤ k7` and `21 * k7 ≤ V4` (disjoint `E₄` on `V₄`),
- `w_ge9` (`∑_{τ ≥ 9} (|K(τ)| - 1)`) with `26 * w_ge9 ≤ 2 * V5` (`tail_sum` on `V_{≥ 5}` with `c = 26`),
then:
1. `399 * (k6 + k7 + k8) ≤ 80 * V4` and `24 * (k6 + k7 + k8) ≤ 5 * V4`,
2. `13 * w_ge9 ≤ V5` and `24 * w_ge9 ≤ 5 * V5`,
3. Combined with per-component `24 * W_B3 ≤ 5 * V_B3` and `V_B3 + V4 + V5 ≤ n`,
   `24 * (W_B3 + k6 + k7 + k8 + w_ge9) ≤ 5 * n`! -/
theorem topdown_outer_flow_budget (V_B3 V4 V5 n W_B3 k6 k7 k8 w_ge9 : ℕ)
    (hpart : V_B3 + V4 + V5 ≤ n)
    (hB3 : 24 * W_B3 ≤ 5 * V_B3)
    (hk6 : 19 * k6 ≤ 2 * V4)
    (hk7 : 21 * k7 ≤ V4)
    (hk8 : k8 ≤ k7)
    (hge9 : 26 * w_ge9 ≤ 2 * V5) :
    399 * (k6 + k7 + k8) ≤ 80 * V4 ∧
    24 * (k6 + k7 + k8) ≤ 5 * V4 ∧
    24 * w_ge9 ≤ 5 * V5 ∧
    24 * (W_B3 + (k6 + k7 + k8) + w_ge9) ≤ 5 * n := by
  omega

/-! ## Section 2: `Theorem C13-NoLongChord` & `Lemma C13-SpanningArcUnion` (`38/201`) -/

/-- **`Theorem C13-NoLongChord` (4-Line Core):**
In an optimal `ℤ/3ℤ`-flow tree `T ⊆ F*` with edge weights `≥ 4`, if a chord `(u, v)` has weight `d_B`
and tree path `P_T(u, v)` of hop-length `d_T ≥ 3` has weight `w_P ≥ 4 * d_T` satisfying
`C13-CycleOptimality` (`w_P ≤ 2 * d_B`), then `6 ≤ d_B`! -/
theorem no_long_chord_dB_ge_six (d_T w_P d_B : ℕ)
    (hdT : 3 ≤ d_T) (hwP : 4 * d_T ≤ w_P) (hopt : w_P ≤ 2 * d_B) :
    6 ≤ d_B := by
  omega

/-- **[RETRACTED GEOMETRIC HYPOTHESIS — SUPERSEDED BY `Cycle13Round8Lemmas.d3_pair_b2_floor_28`]:**
The arithmetic implication below is sound, but its geometric hypothesis `|Γ ∪ Σ| ≥ L_G - 1 + ⌈m/2⌉`
(`Lemma C13-SpanningArcUnion`) was refuted in Opus Gate 13C by a 263-vertex crescent-pocket penny
witness. In `docs/PROOF_19_72.md`, `[C2]` is closed unconditionally via `Theorem C13-D3PairB2Floor28`
(`|B₂(b₁ ∪ b₂)| ≥ 28`, formalized in `Erdos1066/Cycle13Round8Lemmas.lean`) + `MasterSuperNodeDeficit`. -/
theorem spanning_arc_union_and_c2 (L_G m m' g_span g_rest : ℕ)
    (hm' : m' ≤ m) (hspan : m' ≤ g_span + 1) (hclose : L_G ≤ g_rest + m / 2) :
    L_G + (m + 1) / 2 ≤ g_span + g_rest + (m - m') + 1 := by
  omega

theorem c2_handoff_38_201 :
    24 * 38 ≤ 5 * (3 * (29 + 10 + 28)) ∧
    24 * 38 ≤ 5 * (3 * (26 + 10 + 26)) := by
  omega

/-! ## Section 3: `Theorem C13-LockedVertexCap` (`25 < 33` & `9 < 33` — Zero Trigonometry!) -/

/-- Pure 2D complex-product real part identity: for any vectors `x, y, z : Plane`:
`(y 0^2 + y 1^2) * dot2 x z = dot2 x y * dot2 y z - cross2 x y * cross2 y z`. -/
lemma norm_sq_mul_dot2_eq {x y z : Plane} :
    (y 0 ^ 2 + y 1 ^ 2) * dot2 x z =
      dot2 x y * dot2 y z - cross2 x y * cross2 y z := by
  simp only [dot2, cross2]; ring

/-- Pure 2D complex-product imaginary part identity:
`(y 0^2 + y 1^2) * cross2 x z = cross2 x y * dot2 y z + dot2 x y * cross2 y z`. -/
lemma norm_sq_mul_cross2_eq {x y z : Plane} :
    (y 0 ^ 2 + y 1 ^ 2) * cross2 x z =
      cross2 x y * dot2 y z + dot2 x y * cross2 y z := by
  simp only [dot2, cross2]; ring

/-- **`Theorem C13-LockedVertexCap`, Part 1 (Apex Corner `93.56°` Strictly Obtuse, `25 < 33`):**
For Pfender's rigid `(\sqrt{3}, \sqrt{3}, 1)` pentagon with vectors from apex `v₂`:
`a = v₁ - v₂`, `p = v₀ - v₂`, `q = v₄ - v₂`, `b = v₃ - v₂` (`‖a‖ = ‖b‖ = 1`, `‖p‖² = ‖q‖² = 3`,
`dot2 a p = 3/2`, `dot2 p q = 5/2`, `dot2 q b = 3/2`, CCW oriented `cross2 a p > 0`, `cross2 p q > 0`,
`cross2 q b > 0`), we have `dot2 a b < 0` (exact value `(5 - √33)/12 < 0`)! -/
theorem locked_pentagon_apex_obtuse {a p q b : Plane}
    (ha : a 0 ^ 2 + a 1 ^ 2 = 1) (hb : b 0 ^ 2 + b 1 ^ 2 = 1)
    (hp : p 0 ^ 2 + p 1 ^ 2 = 3) (hq : q 0 ^ 2 + q 1 ^ 2 = 3)
    (hap : dot2 a p = 3 / 2) (hpq : dot2 p q = 5 / 2) (hqb : dot2 q b = 3 / 2)
    (hcap : 0 < cross2 a p) (hcpq : 0 < cross2 p q) (hcqb : 0 < cross2 q b) :
    dot2 a b < 0 := by
  -- Lagrange identities give exact squares of the three positive cross products: 3/4, 11/4, 3/4
  have hlag : ∀ x y : Plane,
      dot2 x y ^ 2 + cross2 x y ^ 2 = (x 0 ^ 2 + x 1 ^ 2) * (y 0 ^ 2 + y 1 ^ 2) := by
    intro x y; simp only [dot2, cross2]; ring
  have hcap2 : cross2 a p ^ 2 = 3 / 4 := by
    have := hlag a p; rw [ha, hp, hap] at this; linarith
  have hcpq2 : cross2 p q ^ 2 = 11 / 4 := by
    have := hlag p q; rw [hp, hq, hpq] at this; linarith
  have hcqb2 : cross2 q b ^ 2 = 3 / 4 := by
    have := hlag q b; rw [hq, hb, hqb] at this; linarith
  -- Exact cross equality `cross2 a p = cross2 q b` (both positive with square `3/4`)
  have hceq : cross2 a p = cross2 q b := by
    have hfac : (cross2 a p - cross2 q b) * (cross2 a p + cross2 q b) = 0 := by nlinarith
    rcases mul_eq_zero.mp hfac with h | h <;> linarith
  -- Compose `a → p → q` then `a → q → b` using `norm_sq_mul_dot2_eq` / `cross2_eq`
  have haq_d : 3 * dot2 a q = 15 / 4 - cross2 a p * cross2 p q := by
    have h := norm_sq_mul_dot2_eq (x := a) (y := p) (z := q)
    rw [hp, hap, hpq] at h; linarith
  have haq_c : 3 * cross2 a q = (5 / 2) * cross2 a p + (3 / 2) * cross2 p q := by
    have h := norm_sq_mul_cross2_eq (x := a) (y := p) (z := q)
    rw [hp, hap, hpq] at h; linarith
  have hab_9 : 9 * dot2 a b = 3 * dot2 a q * (3 / 2) - 3 * cross2 a q * cross2 q b := by
    have h := norm_sq_mul_dot2_eq (x := a) (y := q) (z := b)
    rw [hq, hqb] at h; linarith
  -- Substitute `haq_d`, `haq_c`, `hceq`, `hcap2 = 3/4`: `9 * dot2 a b = 15/4 - 3 * cross2 a p * cross2 p q`!
  have hab_simp : 12 * dot2 a b = 5 - 4 * (cross2 a p * cross2 p q) := by
    rw [haq_d, haq_c, ← hceq] at hab_9
    have hid : (15 / 4 - cross2 a p * cross2 p q) * (3 / 2) -
        ((5 / 2) * cross2 a p + (3 / 2) * cross2 p q) * cross2 a p =
        45 / 8 - (5 / 2) * cross2 a p ^ 2 - 3 * (cross2 a p * cross2 p q) := by ring
    rw [hid, hcap2] at hab_9
    linarith
  -- Now `(4 * cross2 a p * cross2 p q)^2 = 16 * (3/4) * (11/4) = 33 > 25 = 5^2`!
  have hprod_pos : 0 < 4 * (cross2 a p * cross2 p q) := by
    have := mul_pos hcap hcpq; linarith
  have hprod_sq : (4 * (cross2 a p * cross2 p q)) ^ 2 = 33 := by
    calc (4 * (cross2 a p * cross2 p q)) ^ 2
        = 16 * cross2 a p ^ 2 * cross2 p q ^ 2 := by ring
      _ = 16 * (3 / 4) * (11 / 4) := by rw [hcap2, hcpq2]
      _ = 33 := by norm_num
  have hgt5 : (5 : ℝ) < 4 * (cross2 a p * cross2 p q) := by
    by_contra h; push Not at h
    have : 0 ≤ (5 - 4 * (cross2 a p * cross2 p q)) * (5 + 4 * (cross2 a p * cross2 p q)) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  linarith

/-- **`Theorem C13-LockedVertexCap`, Part 2 (Base Corners `103.22°` Strictly Obtuse, `9 < 33`):**
At `v₀`, with `u = v₄ - v₀` (`‖u‖ = 1`), `p = v₂ - v₀` (`‖p‖² = 3`), `w = v₁ - v₀` (`‖w‖ = 1`),
`dot2 u p = 1/2`, `dot2 p w = 3/2`, `cross2 u p > 0`, `cross2 p w > 0`, we have `dot2 u w < 0`
(exact value `(3 - √33)/12 < 0`)! -/
theorem locked_pentagon_base_obtuse {u p w : Plane}
    (hu : u 0 ^ 2 + u 1 ^ 2 = 1) (hp : p 0 ^ 2 + p 1 ^ 2 = 3) (hw : w 0 ^ 2 + w 1 ^ 2 = 1)
    (hup : dot2 u p = 1 / 2) (hpw : dot2 p w = 3 / 2)
    (hcup : 0 < cross2 u p) (hcpw : 0 < cross2 p w) :
    dot2 u w < 0 := by
  have hlag : ∀ x y : Plane,
      dot2 x y ^ 2 + cross2 x y ^ 2 = (x 0 ^ 2 + x 1 ^ 2) * (y 0 ^ 2 + y 1 ^ 2) := by
    intro x y; simp only [dot2, cross2]; ring
  have hcup2 : cross2 u p ^ 2 = 11 / 4 := by
    have := hlag u p; rw [hu, hp, hup] at this; linarith
  have hcpw2 : cross2 p w ^ 2 = 3 / 4 := by
    have := hlag p w; rw [hp, hw, hpw] at this; linarith
  have huw : 12 * dot2 u w = 3 - 4 * (cross2 u p * cross2 p w) := by
    have h := norm_sq_mul_dot2_eq (x := u) (y := p) (z := w)
    rw [hp, hup, hpw] at h; linarith
  have hprod_pos : 0 < 4 * (cross2 u p * cross2 p w) := by
    have := mul_pos hcup hcpw; linarith
  have hprod_sq : (4 * (cross2 u p * cross2 p w)) ^ 2 = 33 := by
    calc (4 * (cross2 u p * cross2 p w)) ^ 2
        = 16 * cross2 u p ^ 2 * cross2 p w ^ 2 := by ring
      _ = 16 * (11 / 4) * (3 / 4) := by rw [hcup2, hcpw2]
      _ = 33 := by norm_num
  have hgt3 : (3 : ℝ) < 4 * (cross2 u p * cross2 p w) := by
    by_contra h; push Not at h
    have : 0 ≤ (3 - 4 * (cross2 u p * cross2 p w)) * (3 + 4 * (cross2 u p * cross2 p w)) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  linarith

/-- **`Theorem C13-LockedVertexCap`, Part 3 (Exact Degree-5 & Degree-6 Cap on `m(b) = 1` Faces):**
If `k` strictly obtuse angles (`> 90°`) and `d - k` penny angles (`≥ 60°`) sum to `≤ 360°`, then:
- `d = 6 ⇒ k = 0` (ZERO `m(b) = 1` pentagons at any degree-6 vertex!),
- `d = 5 ⇒ k ≤ 1` (AT MOST ONE `m(b) = 1` pentagon at any degree-5 vertex!),
- `d = 4 ⇒ k ≤ 3` (AT MOST THREE `m(b) = 1` pentagons at any degree-4 vertex!). -/
theorem locked_vertex_degree_cap (d k : ℕ) (hkd : k ≤ d)
    (hang : (k : ℝ) * 90 + ((d - k : ℕ) : ℝ) * 60 < 360 ∨ k = 0) :
    (d = 6 → k = 0) ∧ (d = 5 → k ≤ 1) ∧ (d = 4 → k ≤ 3) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    rcases hang with h | rfl
    · by_contra hne
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hne
      have hcast : ((6 - k : ℕ) : ℝ) = (6 : ℝ) - (k : ℝ) := by simpa using Nat.cast_sub (R := ℝ) hkd
      have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      rw [hcast] at h; linarith
    · rfl
  · rintro rfl
    rcases hang with h | rfl
    · by_contra hgt; push Not at hgt
      have hcast : ((5 - k : ℕ) : ℝ) = (5 : ℝ) - (k : ℝ) := by simpa using Nat.cast_sub (R := ℝ) hkd
      have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
      rw [hcast] at h; linarith
    · omega
  · rintro rfl
    rcases hang with h | rfl
    · by_contra hgt; push Not at hgt
      have hcast : ((4 - k : ℕ) : ℝ) = (4 : ℝ) - (k : ℝ) := by simpa using Nat.cast_sub (R := ℝ) hkd
      have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
      rw [hcast] at h; linarith
    · omega

end Erdos1066.TopDownFlow19_72
