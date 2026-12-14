module

public import Erdos1066.Cycle13Round6Lemmas

@[expose] public section

/-!
# Cycle 13 Round 7 Exact Lemmas (`OptimalForestObstructions`, `CycleCoset`,
# `BipartitePlanarCollarEuler`, `NoAdjacent120Plus`, `D2PivotThreshold`, & `MasterSuperNodeDeficit`)

Zero-`sorry`, zero-`native_decide`, standard-axiom Lean 4 formalization of the exact
`ZMod 3`, `ℕ`, and Euclidean inner-product theorems closing `Node L-D4-Collar` and
`Node L-D12` in Cycle 13 Round 7 (`docs/debates/CYCLE13_R7_SYNTHESIS.md`):

1. **`star_neighborhood_no_opposite_edge` & `star_neighborhood_no_two_path`**
   (`Lemma C13-StarNeighborhoodMatchings`):
   In an optimal `ℤ/3ℤ`-flow forest `F*` with edge weights `≥ 4`, any chord of weight `≤ 5`
   between opposite-flow children strictly reduces weight (`5 < 8`), and any 2-path of chords
   of weight `≤ 5` among 3 equal-flow children strictly reduces weight (`10 < 12`, using
   `c + c + c = 0` in `ZMod 3`).
2. **`no_triangle_in_max_deg_one`** (`Corollary C13-No4CliqueInTree`):
   Any 3-element set with max degree `≤ 1` cannot be a clique, capping `|V(T_j) ∩ K| ≤ 3`.
3. **`two_chord_cycle_bound`** (`Theorem C13-TwoChordCycleBound`):
   Summing optimality across nonzero `ZMod 3` cycle shifts gives `w(P₁) + w(P₂) ≤ 2 (w(e') + w(e''))`
   (forcing `d₁ + d₂ ≤ 5` on `D ≤ 5` chords and `d₁ + d₂ ≤ 4` on `D = 4` chords).
4. **`cycle_coset_two_thirds`** (`Theorem C13-CycleCoset`):
   Exact `Finset` double-counting over `ZMod 3`: for EVERY `f : ι → ZMod 3` on a finite set `C`,
   there exists `c : ZMod 3` with `3 * #{e ∈ C | f e + c ≠ 0} ≤ 2 * |C|`.
5. **`bipartite_planar_minor_collar_euler`** (`Theorem C13-BipartitePlanarCollarEuler`):
   Exact planar-minor bound `2 * E3 ≥ E_SE + 4 + E3_1 + 2 * E3_0 - 2 * S` from contracting
   pairwise-disjoint connected `B₂(b)` balls in `G`.
6. **`no_adjacent_120_plus`** (`Theorem C13-NoAdjacent120Plus`):
   Zero-trig coordinate-free Cauchy-Schwarz proof: two adjacent interior angles `≥ 120°`
   (`⟨e₀, e₁⟩ ≥ 1/2`, `⟨e₁, e₂⟩ ≥ 1/2`) along unit steps `v₀–v₁–v₂–v₃` force `dist v₀ v₃ ≥ 2`
   (contradicting `dist v₀ v₃ < 2` on any strictly convex unit 5-cycle without a flat corner).
7. **`d2_pivot_leftover_threshold` & `master_supernode_deficit_iff`**:
   Exact `D = 2` pivot-packing threshold (`8 * r ≤ k + 5 * V_ext ⇒ 24 * W ≤ 5 * (5 * k + V_ext)`)
   and exact Master Super-Node Deficit Equivalence seamlessly linking `Node L-D12` and `Node L-D4-Collar`.
-/

namespace Erdos1066.Cycle13Round7Lemmas

open Erdos1066
open Erdos1066.CohomologyV6
open Erdos1066.PennyGeometry
open Erdos1066.Lower5_19.PolygonalJordan

/-! ## Section 1: `Theorem C13-OptimalForestObstructions` (`ZMod 3` + `ℕ`) -/

/-- Opposite nonzero flows `f₁, f₂ : ZMod 3` (`f₁ + f₂ = 0`) on two tree edges of weight `≥ 4`
cannot have a `G_{≤5}` shortcut of weight `≤ 5` in an optimal `ℤ/3ℤ`-flow forest. -/
theorem star_neighborhood_no_opposite_edge (w₁ w₂ w₁₂ : ℕ)
    (hw₁ : 4 ≤ w₁) (hw₂ : 4 ≤ w₂) (hw₁₂ : w₁₂ ≤ 5)
    (hopt : w₁ + w₂ ≤ w₁₂) : False := by
  omega

/-- Equal nonzero flows `c : ZMod 3` satisfy `c + c + c = 0`, so replacing 3 tree edges of
weight `≥ 4` by a 2-path of chords of weight `≤ 5` preserves Kirchhoff conservation at all 4
vertices while strictly reducing total weight (`10 < 12`). -/
theorem zmod3_triple_sum_zero (c : ZMod 3) : c + c + c = 0 := by
  decide +revert

theorem star_neighborhood_no_two_path (w₁ w₂ w₃ w₁₂ w₂₃ : ℕ)
    (hw₁ : 4 ≤ w₁) (hw₂ : 4 ≤ w₂) (hw₃ : 4 ≤ w₃)
    (hw₁₂ : w₁₂ ≤ 5) (hw₂₃ : w₂₃ ≤ 5)
    (hopt : w₁ + w₂ + w₃ ≤ w₁₂ + w₂₃) : False := by
  omega

/-- Any three distinct vertices `{a, b, c}` in a neighborhood where every vertex has
at most 1 neighbor cannot be mutually adjacent (rules out `K_4` in `V(T_j)`). -/
theorem no_triangle_in_max_deg_one {α : Type*} [DecidableEq α]
    (adj : α → α → Prop) (a b c : α) (hbc : b ≠ c)
    (hmax1 : ∀ x y z, adj x y → adj x z → y = z)
    (h1 : adj a b) (h2 : adj a c) : False :=
  hbc (hmax1 a b c h1 h2)

/-- **`Theorem C13-TwoChordCycleBound`**:
If optimality along a 2-chord cycle `P₁ ∪ {e', e''} ∪ P₂` forbids reducing weight under
both nonzero `ZMod 3` cycle shifts `±1` (so the two shifted supports have total weight
`w_F + 2 * w_X` summed over `c ∈ {1, 2}` against `2 * w_F`? Specifically, each edge in
`P₁ ∪ P₂` carries nonzero flow and vanishes for exactly one of `c ∈ {1, 2}`, staying nonzero
for the other; hence `w(f + 1) + w(f + 2) = (w_P1 + w_P2) + 2 * (w_e1 + w_e2)`!
Optimality `w_P1 + w_P2 ≤ w(f + 1)` and `w_P1 + w_P2 ≤ w(f + 2)` yields
`w_P1 + w_P2 ≤ 2 * (w_e1 + w_e2)`!). -/
theorem two_chord_cycle_bound (wP₁ wP₂ we₁ we₂ wShift₁ wShift₂ : ℕ)
    (hsum : wShift₁ + wShift₂ = (wP₁ + wP₂) + 2 * (we₁ + we₂))
    (hopt₁ : wP₁ + wP₂ ≤ wShift₁)
    (hopt₂ : wP₁ + wP₂ ≤ wShift₂) :
    wP₁ + wP₂ ≤ 2 * (we₁ + we₂) := by
  omega

/-- Edge-count distance corollary of `two_chord_cycle_bound`:
- on `D ≤ 5` cross-edges (`we₁, we₂ ≤ 5`), `d₁ + d₂ ≤ 5`;
- on `D = 4` cross-edges (`we₁, we₂ ≤ 4`), `d₁ + d₂ ≤ 4`. -/
theorem two_chord_distance_caps (d₁ d₂ we₁ we₂ : ℕ)
    (hbound : 4 * (d₁ + d₂) ≤ 2 * (we₁ + we₂)) :
    (we₁ ≤ 5 ∧ we₂ ≤ 5 → d₁ + d₂ ≤ 5) ∧
    (we₁ ≤ 4 ∧ we₂ ≤ 4 → d₁ + d₂ ≤ 4) := by
  omega

/-! ## Section 2: `Theorem C13-CycleCoset` (`min_c |supp(f + c)| ≤ 2n / 3`) -/

/-- Exact pointwise `ZMod 3` coset indicator sum: for EVERY `x : ZMod 3`,
exactly 2 of the 3 shifts `x + 0, x + 1, x + 2` are nonzero! -/
lemma zmod3_nonzero_shift_count (x : ZMod 3) :
    (if x + (0 : ZMod 3) ≠ 0 then (1 : ℕ) else 0) +
    (if x + (1 : ZMod 3) ≠ 0 then (1 : ℕ) else 0) +
    (if x + (2 : ZMod 3) ≠ 0 then (1 : ℕ) else 0) = 2 := by
  decide +revert

/-- **`Theorem C13-CycleCoset`**:
For ANY assignment `f : ι → ZMod 3` on ANY finite edge set `C : Finset ι`, there exists
a shift `c : ZMod 3` such that `3 * #{e ∈ C | f e + c ≠ 0} ≤ 2 * |C|`. -/
theorem cycle_coset_two_thirds {ι : Type*} [DecidableEq ι]
    (C : Finset ι) (f : ι → ZMod 3) :
    ∃ c : ZMod 3, 3 * (C.filter (fun e => f e + c ≠ 0)).card ≤ 2 * C.card := by
  set n0 := (C.filter (fun e => f e + (0 : ZMod 3) ≠ 0)).card
  set n1 := (C.filter (fun e => f e + (1 : ZMod 3) ≠ 0)).card
  set n2 := (C.filter (fun e => f e + (2 : ZMod 3) ≠ 0)).card
  have hsum : n0 + n1 + n2 = 2 * C.card := by
    have hcard : ∀ c : ZMod 3,
        (C.filter (fun e => f e + c ≠ 0)).card =
          ∑ e ∈ C, if f e + c ≠ 0 then (1 : ℕ) else 0 := fun c => by
      simp [Finset.card_filter]
    dsimp only [n0, n1, n2]
    rw [hcard 0, hcard 1, hcard 2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hpt : ∀ e ∈ C,
        (if f e + (0 : ZMod 3) ≠ 0 then (1 : ℕ) else 0) +
        (if f e + (1 : ZMod 3) ≠ 0 then (1 : ℕ) else 0) +
        (if f e + (2 : ZMod 3) ≠ 0 then (1 : ℕ) else 0) = 2 :=
      fun e _ => zmod3_nonzero_shift_count (f e)
    rw [Finset.sum_congr rfl hpt]
    simp [mul_comm]
  by_cases h0 : 3 * n0 ≤ 2 * C.card
  · exact ⟨0, h0⟩
  · by_cases h1 : 3 * n1 ≤ 2 * C.card
    · exact ⟨1, h1⟩
    · refine ⟨2, ?_⟩
      omega

/-! ## Section 3: `Theorem C13-BipartitePlanarCollarEuler` (Planar-Minor Exact Form) -/

/-- **Exact Planar-Minor Bipartite Collar Euler Inequality**:
Contracting pairwise-disjoint connected `B₂(b)` balls (`b ∈ S`) in the planar graph `G`
and keeping only graph edges `E_SE` between `Ŝ` and `E₃(S)` yields a simple bipartite
planar graph. Splitting `E₃ = E₃_0 + E₃_1 + E₃_ge2` by degree into `Ŝ`, Euler gives
`E_SE - E₃_1 ≤ 2 * (S + E₃_ge2) - 4` (encoded in `ℕ` as `E_SE + 4 ≤ E₃_1 + 2 * (S + E₃_ge2)`),
forcing `E_SE + 4 + E₃_1 + 2 * E₃_0 ≤ 2 * E₃ + 2 * S`. -/
theorem bipartite_planar_minor_collar_euler (S E3 E3_0 E3_1 E3_ge2 E_SE : ℕ)
    (hpart : E3 = E3_0 + E3_1 + E3_ge2)
    (heuler : E_SE + 4 ≤ E3_1 + 2 * (S + E3_ge2)) :
    E_SE + 4 + E3_1 + 2 * E3_0 ≤ 2 * E3 + 2 * S := by
  omega

/-! ## Section 4: `Theorem C13-NoAdjacent120Plus` (Zero-Trig Cauchy-Schwarz) -/

/-- **`Theorem C13-NoAdjacent120Plus` (Coordinate-Free Pure-`ℝ` Proof)**:
Let `v₀, v₁, v₂, v₃ ∈ ℝ²` be consecutive vertices of a unit chain (`dist v₀ v₁ = dist v₁ v₂ = dist v₂ v₃ = 1`)
with interior angles at `v₁` and `v₂` both `≥ 120°`, expressed directly via inner products of the
directed unit steps `e₀ = v₁ - v₀`, `e₁ = v₂ - v₁`, `e₂ = v₃ - v₂`:
`1/2 ≤ ⟨e₀, e₁⟩` (`cos(π - α₁) ≥ 1/2 ↔ α₁ ≥ 120°`) and `1/2 ≤ ⟨e₁, e₂⟩` (`α₂ ≥ 120°`).
Then **`2 ≤ dist v₀ v₃`**!
Consequently, on any unit 5-cycle `(v₀, v₁, v₂, v₃, v₄)` without a flat `180°` corner at `v₄`
(`dist v₀ v₃ < 2`), two adjacent interior corners cannot both be `≥ 120°`. -/
theorem no_adjacent_120_plus {v₀ v₁ v₂ v₃ : Plane}
    (h12 : dist v₁ v₂ = 1)
    (hα₁ : (1 : ℝ) / 2 ≤ (v₁ 0 - v₀ 0) * (v₂ 0 - v₁ 0) + (v₁ 1 - v₀ 1) * (v₂ 1 - v₁ 1))
    (hα₂ : (1 : ℝ) / 2 ≤ (v₂ 0 - v₁ 0) * (v₃ 0 - v₂ 0) + (v₂ 1 - v₁ 1) * (v₃ 1 - v₂ 1)) :
    2 ≤ dist v₀ v₃ := by
  -- Use exact Cauchy-Schwarz: ((v₃ - v₀) · (v₂ - v₁))² ≤ ‖v₃ - v₀‖² * ‖v₂ - v₁‖²!
  set e0x := v₁ 0 - v₀ 0; set e0y := v₁ 1 - v₀ 1
  set e1x := v₂ 0 - v₁ 0; set e1y := v₂ 1 - v₁ 1
  set e2x := v₃ 0 - v₂ 0; set e2y := v₃ 1 - v₂ 1
  have h1sq : e1x ^ 2 + e1y ^ 2 = 1 := by
    have h := dist_sq_coords (p := v₁) (q := v₂)
    rw [h12] at h; linarith
  have hproj : 2 ≤ (v₃ 0 - v₀ 0) * e1x + (v₃ 1 - v₀ 1) * e1y := by
    have hx : v₃ 0 - v₀ 0 = e0x + e1x + e2x := by dsimp [e0x, e1x, e2x]; ring
    have hy : v₃ 1 - v₀ 1 = e0y + e1y + e2y := by dsimp [e0y, e1y, e2y]; ring
    rw [hx, hy]
    nlinarith
  have hcs : ((v₃ 0 - v₀ 0) * e1x + (v₃ 1 - v₀ 1) * e1y) ^ 2 ≤
      ((v₃ 0 - v₀ 0) ^ 2 + (v₃ 1 - v₀ 1) ^ 2) * (e1x ^ 2 + e1y ^ 2) := by
    nlinarith [sq_nonneg ((v₃ 0 - v₀ 0) * e1y - (v₃ 1 - v₀ 1) * e1x)]
  have hdsq : 4 ≤ dist v₀ v₃ ^ 2 := by
    rw [← dist_sq_coords (p := v₀) (q := v₃)]
    rw [h1sq, mul_one] at hcs
    nlinarith
  have hnonneg : 0 ≤ dist v₀ v₃ := dist_nonneg
  nlinarith [sq_nonneg (dist v₀ v₃ - 2)]

/-! ## Section 5: `D = 2` Pivot-Packing Threshold & Master Super-Node Deficit Equivalence -/

/-- **`D = 2` Pivot-Packing Leftover Threshold**:
In a 2D-cycled `D = 2` cluster of `k` vertex-disjoint bad faces with `|B₂(C)| = 5 * k + V_ext`,
if `k - r` faces are packed into Pivot Pairs/Triples at cost `1` per face and the `r` leftover
faces merge at Cycle-Coset cost `≤ 4/3` per face (so `3 * W ≤ 3 * (k - r) + 4 * r = 3 * k + r`),
then **`8 * r ≤ k + 5 * V_ext`** implies **`24 * W ≤ 5 * (5 * k + V_ext)`**! -/
theorem d2_pivot_leftover_threshold (k r V_ext W : ℕ)
    (hW : 3 * W ≤ 3 * k + r)
    (hthr : 8 * r ≤ k + 5 * V_ext) :
    24 * W ≤ 5 * (5 * k + V_ext) := by
  omega

/-- **Master Super-Node Deficit Equivalence (Seamless `Node L-D12` + `Node L-D4-Collar` Integration)**:
Decompose any bounded super-component `S ∈ K(5)` into `G_{≤3}`-clusters `C₁ ⊔ ... ⊔ C_m`
whose 2-balls `B₂(C_a)` are pairwise disjoint, so `B₃(S) = (∑ B₂_neutral + ∑ B₂_active) + E₃`.
With `r_act` active (nonzero residual charge) clusters merged by an optimal `ℤ/3ℤ`-flow forest
having `q` trees and `E₅` weight-5 edges (`W_outer + 4 * q = 4 * r_act + E₅`) and total cost
`W_tot = W_int_neutral + W_int_active + W_outer`:
`24 * (W_tot + 6 * eta) ≤ 5 * B₃` holds iff
`5 * E₃ + 96 * q + 5 * B₂_neutral + 5 * B₂_active ≥ 24 * W_int_neutral + 24 * W_int_active + 96 * r_act + 24 * E₅ + 144 * eta`.
(In particular, whenever neutral clusters satisfy `24 * W_int_neutral ≤ 5 * B₂_neutral`, their
surplus `5 * B₂_neutral - 24 * W_int_neutral ≥ 0` directly helps pay the active clusters!) -/
theorem master_supernode_deficit_iff
    (B3 B2_neu B2_act E3 W_tot W_neu W_act W_out r_act q E5 eta : ℕ)
    (hB3 : B3 = B2_neu + B2_act + E3)
    (hWtot : W_tot = W_neu + W_act + W_out)
    (hWout : W_out + 4 * q = 4 * r_act + E5) :
    24 * (W_tot + 6 * eta) ≤ 5 * B3 ↔
      24 * W_neu + 24 * W_act + 96 * r_act + 24 * E5 + 144 * eta ≤
        5 * B2_neu + 5 * B2_act + 5 * E3 + 96 * q := by
  omega

/-- Active `D = 3` size-2 pair handoff example (`W_act = 3`, `|B₂| ≥ 25`, `E₃ ≥ 20`, `q = 1`, `eta = 1`):
Even at `|B₂| = 25` (well below Opus's certified `29`!), `5 * 25 + 5 * 20 + 96 = 321 ≥ 72 + 96 + 144 = 312`! -/
theorem active_d3_pair_single_closed (B2_act E3 : ℕ)
    (hB2 : 25 ≤ B2_act) (hE3 : 20 ≤ E3) :
    24 * (3 + 6) ≤ 5 * (B2_act + E3) := by
  omega

end Erdos1066.Cycle13Round7Lemmas
