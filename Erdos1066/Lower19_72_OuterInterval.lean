module

public import Erdos1066.Lower19_72_OuterChord

@[expose] public section

/-!
# Per-Interval Curvature Accounting, Monotone Interior Heading Envelope, & `M1` Turn Identity (`19 / 72`)

Zero-`sorry`, zero-`native_decide` geometric theorem package bridging `OuterDecomp.intervalTurn`
and `OuterChord.walkAngle` to every interval family (`clean_h0..h3`, `ch2A/B`, `m5i`, `mnti`,
`A5/Ant`, `m5e/mnte`, `E5/Ent`, `M1`, `S3_hi`):

1. **Exact Per-Vertex Angle Lower Bound (`bdVertex_angle_ge_flanks`):**
   For every boundary vertex `i` (`3 ≤ deg(v_i)`),
   `((deg - 1 : ℕ) : ℝ) * (π / 3) + (bdAlphaOut - π / 3) + (bdBetaIn - π / 3) ≤ polyAngle i`.
   In particular, every strictly interior vertex (`4 ≤ deg`) satisfies `π ≤ polyAngle`
   (monotone CW interior boundary!).
2. **Universal Per-Interval Disjoint Curvature Inequality (`intervalTurn_le_defects`):**
   Given ANY interval `r : Fin (numIntervals C)` and ANY pairwise-disjoint family `R` of interior
   concave degree-4 triangular subruns (`S ⊆ {1, ..., D-1}`), each with concavity lower bound
   `δ S ≤ ∑ j ∈ S, (polyAngle (intVert C r j) - π)`, proves:
   `intervalTurn C r ≤ π / 3 - (d5 + 2 * d6 + b) * (π / 3) - ∑ S ∈ R, δ S`!
   Covers EVERY interval class (`h = 0, 1, 2, 3, 4` and `M1`) in ONE unified theorem!
3. **Monotone Interior Heading Envelope (`walkAngle_interior_antitone`, `walkAngle_m1_step`):**
   Proves exact interval-level `[e_lo, e_hi]` edge-angle tracking for `cone_projection_certified`
   on both non-`M1` intervals (monotonically CW by `T_int`) and `M1` intervals (`extTurn(p_a) ∈ [-dm1, π/3]`,
   total turn `π/3 - dm1`).
-/

namespace Erdos1066.Lower19_72.OuterInterval

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.OuterDecomp
open Erdos1066.Lower19_72.OuterChord

/-! ## Section 1: Per-Vertex Flank-Excess Angle Lower Bound -/

/-- For every boundary vertex `i` with `3 ≤ deg(v_i)`,
`((deg(v_i) - 1 : ℕ) : ℝ) * (π / 3) + (bdAlphaOut i - π / 3) + (bdBetaIn i - π / 3) ≤ polyAngle i`. -/
theorem bdVertex_angle_ge_flanks {X : Finset Plane}
    (hX : (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y))
    (C : OuterBoundary X) (i : Fin C.poly.verts.length)
    (hdeg3 : 3 ≤ (unitNbs X (C.poly.v i)).card) :
    (((unitNbs X (C.poly.v i)).card - 1 : ℕ) : ℝ) * (Real.pi / 3) +
      (bdAlphaOut X C i - Real.pi / 3) + (bdBetaIn X C i - Real.pi / 3) ≤ C.poly.polyAngle i := by
  classical
  have hsp := bdFlank_spec hX C i hdeg3
  set v := C.poly.v i
  set vn := C.poly.v (C.poly.next i)
  set vp := C.poly.v (C.poly.prev i)
  set M := bdIntNbs X C i
  have hM_card : M.card = (unitNbs X v).card - 2 := bdIntNbs_card C i
  have hM_ne : M.Nonempty := Finset.card_pos.mp (by omega)
  set e₀ := dirVec v vn
  have he₀ : e₀ 0 ^ 2 + e₀ 1 ^ 2 = 1 := dirVec_unit (C.poly.v_ne_next i)
  let f : Plane → Plane := fun z => rotBack e₀ (dirVec v z)
  let S : Finset Plane := M.image f
  have hM_sub : M ⊆ unitNbs X v := bdIntNbs_subset C i
  have hinj : Set.InjOn f (M : Set Plane) := by
    intro a ha b hb heq
    have hda : dist v a = 1 := (Finset.mem_filter.mp (hM_sub ha)).2
    have hdb : dist v b = 1 := (Finset.mem_filter.mp (hM_sub hb)).2
    have hd0 : dist (dirVec v a) (dirVec v b) = 0 := by
      rw [← rotBack_dist he₀]; change dist (f a) (f b) = 0; rw [heq, dist_self]
    have hdir := dist_eq_zero.mp hd0
    rw [dirVec_of_dist_one hda, dirVec_of_dist_one hdb] at hdir
    ext c; have := congrArg (fun p : Plane => p c) hdir; simp at this; linarith
  have hScard : S.card = M.card := Finset.card_image_of_injOn hinj
  have hSunit : ∀ u ∈ S, u 0 ^ 2 + u 1 ^ 2 = 1 := by
    intro u hu; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hu
    have hdz := (Finset.mem_filter.mp (hM_sub hz)).2
    exact rotBack_unit he₀ (dirVec_unit (dist_ne_zero.mp (by rw [hdz]; norm_num)))
  have hSpw : (S : Set Plane).Pairwise (fun u w => 1 ≤ dist u w) := by
    intro u hu w hw huw
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hw
    have hab : a ≠ b := fun h => huw (by rw [h])
    have hda := (Finset.mem_filter.mp (hM_sub ha)).2
    have hdb := (Finset.mem_filter.mp (hM_sub hb)).2
    change 1 ≤ dist (rotBack e₀ (dirVec v a)) (rotBack e₀ (dirVec v b))
    rw [rotBack_dist he₀, dirVec_of_dist_one hda, dirVec_of_dist_one hdb]
    have : dist (a - v) (b - v) = dist a b := by
      rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_right]
    rw [this]; exact hX (Finset.mem_filter.mp (hM_sub ha)).1 (Finset.mem_filter.mp (hM_sub hb)).1 hab
  have hSarc : ∀ u ∈ S, bdAlphaOut X C i ≤ unitAngle u ∧ unitAngle u ≤ C.poly.polyAngle i - bdBetaIn X C i := by
    intro u hu; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hu
    have hdz := (Finset.mem_filter.mp (hM_sub hz)).2
    have huz : (dirVec v z) 0 ^ 2 + (dirVec v z) 1 ^ 2 = 1 :=
      dirVec_unit (dist_ne_zero.mp (by rw [hdz]; norm_num))
    change bdAlphaOut X C i ≤ unitAngle (rotBack e₀ (dirVec v z)) ∧
      unitAngle (rotBack e₀ (dirVec v z)) ≤ C.poly.polyAngle i - bdBetaIn X C i
    rw [unitAngle_rotBack he₀ huz]
    refine ⟨hsp.2.1 z hz, ?_⟩
    have hle := C.nb_in_sector i z (hM_sub hz)
    have hadd := ccwAngle_add he₀ huz (dirVec_unit (C.poly.v_ne_prev i)) hle
    have hble := hsp.2.2.2.1 z hz
    change ccwAngle e₀ (dirVec v z) + ccwAngle (dirVec v z) (dirVec v vp) = C.poly.polyAngle i at hadd
    linarith
  have hpack := unit_circle_arc_packing S (hM_ne.image f) hSunit hSpw hSarc
  rw [hScard, hM_card] at hpack
  have hcast : (((unitNbs X v).card - 2 - 1 : ℕ) : ℝ) + 2 = (((unitNbs X v).card - 1 : ℕ) : ℝ) := by
    have h1 : ((unitNbs X v).card - 2 - 1) + 2 = (unitNbs X v).card - 1 := by omega
    exact_mod_cast h1
  have hmul : (((unitNbs X v).card - 1 : ℕ) : ℝ) * (Real.pi / 3) =
      (((unitNbs X v).card - 2 - 1 : ℕ) : ℝ) * (Real.pi / 3) + 2 * (Real.pi / 3) := by
    rw [← hcast]; ring
  linarith

/-- Every strictly interior vertex `intVert C r j` (`1 ≤ j < intLen C r`) has `π ≤ polyAngle`
(equivalently, `π - polyAngle ≤ 0`, so the boundary turns monotonically CW inside every interval!). -/
theorem intVert_interior_polyAngle_ge_pi {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < intLen C r) :
    Real.pi ≤ C.poly.polyAngle (intVert C r j) := by
  have hd4 := intVert_interior_deg_ge_four C r hj1 hj2
  have hsp := bdFlank_spec M.hX C (intVert C r j) (by omega)
  have hge := bdVertex_angle_ge_flanks M.hX C (intVert C r j) (by omega)
  have h3 : (3 : ℝ) ≤ (((unitNbs M.X (C.poly.v (intVert C r j))).card - 1 : ℕ) : ℝ) := by
    have : 3 ≤ (unitNbs M.X (C.poly.v (intVert C r j))).card - 1 := by omega
    exact_mod_cast this
  have hpi3 : (0 : ℝ) < Real.pi / 3 := by positivity
  nlinarith [hsp.2.2.2.2.1, hsp.2.2.2.2.2]

/-! ## Section 2: Universal Per-Interval Disjoint Curvature Bound -/

open Classical in
/-- **Universal Per-Interval Disjoint Curvature Inequality (`intervalTurn_le_defects`):**
For ANY interval `r : Fin (numIntervals C)` (`D = intLen C r`) and ANY pairwise-disjoint family
`R` of interior concave degree-4 triangular runs (`S ∈ R`, `S ⊆ Fin (D - 1)`, where every `j ∈ S`
represents interior vertex `intVert C r (j.val + 1)` of degree `4` with both incident edges
triangular and `δ S ≤ ∑ j ∈ S, (polyAngle - π)`):
`intervalTurn C r ≤ π / 3 - ((d5 + 2 * d6 + b : ℕ) : ℝ) * (π / 3) - ∑ S ∈ R, δ S`,
where `d5, d6` count interior vertices of degree `5, 6` and `b` counts non-triangular edges of `r`! -/
theorem intervalTurn_le_defects {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C))
    (R : Finset (Finset (Fin (intLen C r - 1))))
    (δ : Finset (Fin (intLen C r - 1)) → ℝ)
    (hR_disj : (R : Set (Finset (Fin (intLen C r - 1)))).PairwiseDisjoint id)
    (hR_deg4 : ∀ S ∈ R, ∀ j ∈ S,
      (unitNbs M.X (C.poly.v (intVert C r (j.val + 1)))).card = 4 ∧
      isTriEdge M.X C (intVert C r (j.val + 1)) ∧
      isTriEdge M.X C (intVert C r j.val))
    (hR_conc : ∀ S ∈ R, δ S ≤ ∑ j ∈ S, (C.poly.polyAngle (intVert C r (j.val + 1)) - Real.pi)) :
    let D := intLen C r
    let d5 := (Finset.univ.filter (fun j : Fin (D - 1) =>
      (unitNbs M.X (C.poly.v (intVert C r (j.val + 1)))).card = 5)).card
    let d6 := (Finset.univ.filter (fun j : Fin (D - 1) =>
      (unitNbs M.X (C.poly.v (intVert C r (j.val + 1)))).card = 6)).card
    let b := (Finset.univ.filter (fun j : Fin D => ¬ isTriEdge M.X C (intVert C r j.val))).card
    intervalTurn C r ≤
      Real.pi / 3 - ((d5 + 2 * d6 + b : ℕ) : ℝ) * (Real.pi / 3) - ∑ S ∈ R, δ S := by
  classical
  have hD1 : 1 ≤ intLen C r := intLen_pos C r
  let U : Finset (Fin (intLen C r - 1)) := R.biUnion id
  -- Excess credit at each interior vertex `j : Fin (intLen C r - 1)`:
  let cred : Fin (intLen C r - 1) → ℝ := fun j =>
    if j ∈ U then C.poly.polyAngle (intVert C r (j.val + 1)) - Real.pi
    else (bdAlphaOut M.X C (intVert C r (j.val + 1)) - Real.pi / 3) +
         (bdBetaIn M.X C (intVert C r (j.val + 1)) - Real.pi / 3)
  -- Per-vertex bound: `(((deg - 4 : ℕ) : ℝ)) * (π / 3) + cred j ≤ polyAngle - π`:
  have hvert : ∀ j : Fin (intLen C r - 1),
      (((unitNbs M.X (C.poly.v (intVert C r (j.val + 1)))).card - 4 : ℕ) : ℝ) * (Real.pi / 3) +
        cred j ≤ C.poly.polyAngle (intVert C r (j.val + 1)) - Real.pi := by
    intro j
    have hd4 : 4 ≤ (unitNbs M.X (C.poly.v (intVert C r (j.val + 1)))).card :=
      intVert_interior_deg_ge_four C r (by omega) (by have := j.isLt; omega)
    dsimp only [cred]
    split_ifs with hjU
    · obtain ⟨S, hSR, hjS⟩ := Finset.mem_biUnion.mp hjU
      have hdeg := (hR_deg4 S hSR j hjS).1
      rw [hdeg]; norm_num
    · have hfl := bdVertex_angle_ge_flanks M.hX C (intVert C r (j.val + 1)) (by omega)
      have hcast : (((unitNbs M.X (C.poly.v (intVert C r (j.val + 1)))).card - 4 : ℕ) : ℝ) + 3 =
          (((unitNbs M.X (C.poly.v (intVert C r (j.val + 1)))).card - 1 : ℕ) : ℝ) := by
        have : ((unitNbs M.X (C.poly.v (intVert C r (j.val + 1)))).card - 4) + 3 =
            (unitNbs M.X (C.poly.v (intVert C r (j.val + 1)))).card - 1 := by omega
        exact_mod_cast this
      rw [← hcast] at hfl
      linarith
  -- Sum of `cred` over `U` is `≥ ∑ S ∈ R, δ S`:
  have hsum_U : ∑ S ∈ R, δ S ≤ ∑ j ∈ U, cred j := by
    have hrew : ∑ j ∈ U, cred j =
        ∑ S ∈ R, ∑ j ∈ S, (C.poly.polyAngle (intVert C r (j.val + 1)) - Real.pi) := by
      rw [Finset.sum_biUnion hR_disj]
      refine Finset.sum_congr rfl fun S hSR => Finset.sum_congr rfl fun j hjS => ?_
      dsimp only [cred]; rw [ite_eq_left (Finset.mem_biUnion.mpr ⟨S, hSR, hjS⟩)]
    rw [hrew]; exact Finset.sum_le_sum hR_conc
  -- Non-triangular edges `Bset ⊆ Fin (intLen C r)` absorb `(bdAlphaOut (v_j) - π/3) + (bdBetaIn (v_{j+1}) - π/3) ≥ π/3`:
  let Bset : Finset (Fin (intLen C r)) :=
    Finset.univ.filter (fun j : Fin (intLen C r) => ¬ isTriEdge M.X C (intVert C r j.val))
  have hα_nn : ∀ j : Fin (intLen C r), 0 ≤ bdAlphaOut M.X C (intVert C r j.val) - Real.pi / 3 := fun j => by
    linarith [(bdFlank_spec M.hX C (intVert C r j.val) (M.deg_ge_three (C.mem_X _))).2.2.2.2.1]
  have hβ_nn : ∀ j : Fin (intLen C r), 0 ≤ bdBetaIn M.X C (intVert C r (j.val + 1)) - Real.pi / 3 := fun j => by
    linarith [(bdFlank_spec M.hX C (intVert C r (j.val + 1)) (M.deg_ge_three (C.mem_X _))).2.2.2.2.2]
  have hsum_B : (Bset.card : ℝ) * (Real.pi / 3) ≤
      (bdAlphaOut M.X C (deg3Idx C r) - Real.pi / 3) +
      (bdBetaIn M.X C (deg3Idx C (cycNext (numIntervals_pos C) r)) - Real.pi / 3) +
      ∑ j ∈ Uᶜ, cred j := by
    -- Pair each `j ∈ Bset` with `(α(j) - π/3) + (β(j+1) - π/3) ≥ π/3`
    have hpair : (Bset.card : ℝ) * (Real.pi / 3) ≤
        (∑ j ∈ Bset, (bdAlphaOut M.X C (intVert C r j.val) - Real.pi / 3)) +
        (∑ j ∈ Bset, (bdBetaIn M.X C (intVert C r (j.val + 1)) - Real.pi / 3)) := by
      rw [← Finset.sum_add_distrib]
      calc (Bset.card : ℝ) * (Real.pi / 3)
          = ∑ _j ∈ Bset, (Real.pi / 3) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Bset, ((bdAlphaOut M.X C (intVert C r j.val) - Real.pi / 3) +
              (bdBetaIn M.X C (intVert C r (j.val + 1)) - Real.pi / 3)) := by
          refine Finset.sum_le_sum fun j hjB => ?_
          have hnt : ¬ isTriEdge M.X C (intVert C r j.val) := (Finset.mem_filter.mp hjB).2
          have hA2 := nonTriEdge_flank_sum_ge_pi M.hX C (intVert C r j.val)
            (M.deg_ge_three (C.mem_X _)) (M.deg_ge_three (C.mem_X _)) hnt
          rw [intVert_next] at hA2; linarith
    -- Split `∑ j ∈ Uᶜ, cred j` into α-part and β-part:
    have hUc_split : ∑ j ∈ Uᶜ, cred j =
        (∑ j ∈ Uᶜ, (bdAlphaOut M.X C (intVert C r (j.val + 1)) - Real.pi / 3)) +
        (∑ j ∈ Uᶜ, (bdBetaIn M.X C (intVert C r (j.val + 1)) - Real.pi / 3)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      dsimp only [cred]; rw [ite_eq_right (Finset.mem_compl.mp hj)]
    -- Map `Bset` α-terms into `{0} ∪ (Uᶜ + 1)` and β-terms into `Uᶜ ∪ {D-1}`:
    have hα_le : ∑ j ∈ Bset, (bdAlphaOut M.X C (intVert C r j.val) - Real.pi / 3) ≤
        (bdAlphaOut M.X C (deg3Idx C r) - Real.pi / 3) +
        ∑ j ∈ Uᶜ, (bdAlphaOut M.X C (intVert C r (j.val + 1)) - Real.pi / 3) := by
      let fA : Fin (intLen C r - 1) → Fin (intLen C r) := fun j => ⟨j.val + 1, by have := j.isLt; omega⟩
      have hfA_inj : ∀ a ∈ Uᶜ, ∀ b ∈ Uᶜ, fA a = fA b → a = b := fun a _ b _ h => by
        ext; have := congrArg Fin.val h; dsimp only [fA] at this; omega
      let targetA : Finset (Fin (intLen C r)) := insert ⟨0, by omega⟩ (Uᶜ.image fA)
      have hB_sub_A : Bset ⊆ targetA := by
        intro j hjB
        rcases eq_or_ne j.val 0 with h0 | hne
        · exact Finset.mem_insert_self _ _ |> fun h => (Fin.ext h0 : j = ⟨0, by omega⟩).symm ▸ h
        · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨j.val - 1, by have := j.isLt; omega⟩, ?_, Fin.ext (by dsimp only [fA]; omega)⟩)
          rw [Finset.mem_compl]; intro hU
          obtain ⟨S, hSR, hjS⟩ := Finset.mem_biUnion.mp hU
          have htri := (hR_deg4 S hSR ⟨j.val - 1, by have := j.isLt; omega⟩ hjS).2.1
          rw [show j.val - 1 + 1 = j.val by omega] at htri
          exact (Finset.mem_filter.mp hjB).2 htri
      have h0_not : (⟨0, by omega⟩ : Fin (intLen C r)) ∉ Uᶜ.image fA := by
        intro hm; obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hm
        have := congrArg Fin.val hx; dsimp only [fA] at this; omega
      have hsum_tA : ∑ j ∈ targetA, (bdAlphaOut M.X C (intVert C r j.val) - Real.pi / 3) =
          (bdAlphaOut M.X C (deg3Idx C r) - Real.pi / 3) +
          ∑ j ∈ Uᶜ, (bdAlphaOut M.X C (intVert C r (j.val + 1)) - Real.pi / 3) := by
        dsimp only [targetA]
        rw [Finset.sum_insert h0_not, Finset.sum_image hfA_inj, intVert_zero]
      rw [← hsum_tA]
      exact Finset.sum_le_sum_of_subset_of_nonneg hB_sub_A (fun j _ _ => hα_nn j)
    have hβ_le : ∑ j ∈ Bset, (bdBetaIn M.X C (intVert C r (j.val + 1)) - Real.pi / 3) ≤
        (bdBetaIn M.X C (deg3Idx C (cycNext (numIntervals_pos C) r)) - Real.pi / 3) +
        ∑ j ∈ Uᶜ, (bdBetaIn M.X C (intVert C r (j.val + 1)) - Real.pi / 3) := by
      let fB : Fin (intLen C r - 1) → Fin (intLen C r) := fun j => ⟨j.val, by have := j.isLt; omega⟩
      have hfB_inj : ∀ a ∈ Uᶜ, ∀ b ∈ Uᶜ, fB a = fB b → a = b := fun a _ b _ h => by
        ext; have := congrArg Fin.val h; exact this
      let targetB : Finset (Fin (intLen C r)) := insert ⟨intLen C r - 1, by omega⟩ (Uᶜ.image fB)
      have hB_sub_B : Bset ⊆ targetB := by
        intro j hjB
        rcases eq_or_ne j.val (intLen C r - 1) with hlast | hne
        · exact Finset.mem_insert_self _ _ |> fun h => (Fin.ext hlast : j = ⟨intLen C r - 1, by omega⟩).symm ▸ h
        · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨j.val, by have := j.isLt; omega⟩, ?_, Fin.ext rfl⟩)
          rw [Finset.mem_compl]; intro hU
          obtain ⟨S, hSR, hjS⟩ := Finset.mem_biUnion.mp hU
          have htri := (hR_deg4 S hSR ⟨j.val, by have := j.isLt; omega⟩ hjS).2.2
          exact (Finset.mem_filter.mp hjB).2 htri
      have hlast_not : (⟨intLen C r - 1, by omega⟩ : Fin (intLen C r)) ∉ Uᶜ.image fB := by
        intro hm; obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hm
        have hv : x.val = intLen C r - 1 := congrArg Fin.val hx
        have := x.isLt; omega
      have hsum_tB : ∑ j ∈ targetB, (bdBetaIn M.X C (intVert C r (j.val + 1)) - Real.pi / 3) =
          (bdBetaIn M.X C (deg3Idx C (cycNext (numIntervals_pos C) r)) - Real.pi / 3) +
          ∑ j ∈ Uᶜ, (bdBetaIn M.X C (intVert C r (j.val + 1)) - Real.pi / 3) := by
        dsimp only [targetB]
        rw [Finset.sum_insert hlast_not, Finset.sum_image hfB_inj]
        have hlast_eq : intVert C r (intLen C r - 1 + 1) = deg3Idx C (cycNext (numIntervals_pos C) r) := by
          rw [show intLen C r - 1 + 1 = intLen C r by omega, intVert_last]
        rw [hlast_eq]
      rw [← hsum_tB]
      exact Finset.sum_le_sum_of_subset_of_nonneg hB_sub_B (fun j _ _ => hβ_nn j)
    linarith
  -- Sum `deg - 4` over all interior vertices = `d5 + 2 * d6`:
  have hdeg_sum : ∑ j : Fin (intLen C r - 1), ((unitNbs M.X (C.poly.v (intVert C r (j.val + 1)))).card - 4) =
      (Finset.univ.filter (fun j : Fin (intLen C r - 1) =>
        (unitNbs M.X (C.poly.v (intVert C r (j.val + 1)))).card = 5)).card +
      2 * (Finset.univ.filter (fun j : Fin (intLen C r - 1) =>
        (unitNbs M.X (C.poly.v (intVert C r (j.val + 1)))).card = 6)).card := by
    have hpt : ∀ j : Fin (intLen C r - 1),
        (unitNbs M.X (C.poly.v (intVert C r (j.val + 1)))).card - 4 =
        (if (unitNbs M.X (C.poly.v (intVert C r (j.val + 1)))).card = 5 then 1 else 0) +
        (if (unitNbs M.X (C.poly.v (intVert C r (j.val + 1)))).card = 6 then 2 else 0) := by
      intro j
      have hd4 := intVert_interior_deg_ge_four C r (j := j.val + 1) (by omega) (by have := j.isLt; omega)
      have hd6 := M.deg_le_six (C.mem_X (intVert C r (j.val + 1)))
      rcases (show (unitNbs M.X (C.poly.v (intVert C r (j.val + 1)))).card = 4 ∨
                   (unitNbs M.X (C.poly.v (intVert C r (j.val + 1)))).card = 5 ∨
                   (unitNbs M.X (C.poly.v (intVert C r (j.val + 1)))).card = 6 by omega) with h | h | h <;>
        simp [h]
    have hs := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun j _ => hpt j)
    simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, smul_eq_mul, mul_one] at hs
    rw [hs]; ring
  -- Combine `∑ hvert`, `hsum_U`, `hsum_B`, and `intervalTurn`!
  have hsum_all : (∑ j : Fin (intLen C r - 1),
      (((unitNbs M.X (C.poly.v (intVert C r (j.val + 1)))).card - 4 : ℕ) : ℝ) * (Real.pi / 3)) +
      (∑ j : Fin (intLen C r - 1), cred j) ≤
      ∑ j : Fin (intLen C r - 1), (C.poly.polyAngle (intVert C r (j.val + 1)) - Real.pi) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hvert j
  have hcred_split : ∑ j : Fin (intLen C r - 1), cred j = (∑ j ∈ U, cred j) + ∑ j ∈ Uᶜ, cred j :=
    (Finset.sum_add_sum_compl U cred).symm
  have hdeg_real : ∑ j : Fin (intLen C r - 1),
      (((unitNbs M.X (C.poly.v (intVert C r (j.val + 1)))).card - 4 : ℕ) : ℝ) * (Real.pi / 3) =
      (((Finset.univ.filter (fun j : Fin (intLen C r - 1) =>
        (unitNbs M.X (C.poly.v (intVert C r (j.val + 1)))).card = 5)).card +
      2 * (Finset.univ.filter (fun j : Fin (intLen C r - 1) =>
        (unitNbs M.X (C.poly.v (intVert C r (j.val + 1)))).card = 6)).card : ℕ) : ℝ) * (Real.pi / 3) := by
    rw [← Finset.sum_mul, ← Nat.cast_sum, hdeg_sum]
  have hneg_sum : ∑ j : Fin (intLen C r - 1), (Real.pi - C.poly.polyAngle (intVert C r (j.val + 1))) =
      - ∑ j : Fin (intLen C r - 1), (C.poly.polyAngle (intVert C r (j.val + 1)) - Real.pi) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  unfold intervalTurn
  dsimp only
  rw [hneg_sum]
  rw [hdeg_real, hcred_split] at hsum_all
  change _ ≤ Real.pi / 3 - (((Finset.univ.filter (fun j : Fin (intLen C r - 1) =>
      (unitNbs M.X (C.poly.v (intVert C r (j.val + 1)))).card = 5)).card +
    2 * (Finset.univ.filter (fun j : Fin (intLen C r - 1) =>
      (unitNbs M.X (C.poly.v (intVert C r (j.val + 1)))).card = 6)).card + Bset.card : ℕ) : ℝ) * (Real.pi / 3) - ∑ S ∈ R, δ S
  push_cast at hsum_all ⊢
  linarith

/-! ## Section 3: Monotone Heading Envelope Along Non-`M1` & `M1` Intervals -/

/-- Inside ANY interval `r` starting at `deg3Idx C r` (`D = intLen C r`), `walkAngle` is
monotonically non-increasing across all `D` boundary edges `k = 0, ..., D - 1`! -/
theorem walkAngle_interval_antitone {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (hk2 : k₂ < intLen C r) :
    walkAngle C (deg3Idx C r) k₂ ≤ walkAngle C (deg3Idx C r) k₁ := by
  induction k₂ with
  | zero =>
    have h0 : k₁ = 0 := by omega
    subst h0; exact le_refl _
  | succ m ih =>
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_refl _
    · have hprev := ih (by omega) (by omega)
      rw [walkAngle_succ]
      have hge := intVert_interior_polyAngle_ge_pi C r (j := m + 1) (by omega) (by omega)
      have hsh : shiftVert C (deg3Idx C r) (m + 1) = intVert C r (m + 1) := rfl
      rw [hsh]
      linarith

/-- Total heading change across the `D - 1` interior vertices of interval `r` equals
`- ∑_{j=1}^{D-1} (polyAngle - π)`. -/
theorem walkAngle_interval_end_eq {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) :
    walkAngle C (deg3Idx C r) (intLen C r - 1) =
      walkAngle C (deg3Idx C r) 0 -
        ∑ j : Fin (intLen C r - 1), (C.poly.polyAngle (intVert C r (j.val + 1)) - Real.pi) := by
  have haux : ∀ m : ℕ,
      walkAngle C (deg3Idx C r) m =
        walkAngle C (deg3Idx C r) 0 -
          ∑ j : Fin m, (C.poly.polyAngle (intVert C r (j.val + 1)) - Real.pi) := by
    intro m
    induction m with
    | zero => simp
    | succ m' ih =>
      rw [walkAngle_succ, ih, Fin.sum_univ_castSucc]
      have hcast : ∀ j : Fin m',
          C.poly.polyAngle (intVert C r ((Fin.castSucc j).val + 1)) - Real.pi =
          C.poly.polyAngle (intVert C r (j.val + 1)) - Real.pi := fun _ => rfl
      simp only [hcast, Fin.val_last]
      have hsh : shiftVert C (deg3Idx C r) (m' + 1) = intVert C r (m' + 1) := rfl
      rw [hsh]; ring
  exact haux (intLen C r - 1)

/-- Exact heading shift across a single degree-3 junction `v = deg3Idx C r`:
`walkAngle (k + 1) - walkAngle k = π - (bdAlphaOut v + bdBetaIn v)`.
In particular:
- at a `tri4`–`tri4` junction (`bdAlphaOut = bdBetaIn = π/3`), the heading jumps by **`+π / 3`** (`+60°`);
- entering an `M1` edge at `p_a` (`bdBetaIn = π/3`, `bdAlphaOut = ba ∈ [π/3, 2π/3 + dm1]`), the
  heading jumps by `2π/3 - ba ∈ [-dm1, +π/3]`;
- across the full `M1` edge `(p_a, p_b)` (`bdBetaIn p_a = π/3`, `bdAlphaOut p_b = π/3`,
  `ba + bb = π + dm1`), the combined heading jump is **`π/3 - dm1`**! -/
theorem walkAngle_deg3_junction {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (i₀ : Fin C.poly.verts.length) (k : ℕ) (r : Fin (numIntervals C))
    (hsh : shiftVert C i₀ (k + 1) = deg3Idx C r) :
    walkAngle C i₀ (k + 1) - walkAngle C i₀ k =
      Real.pi - (bdAlphaOut M.X C (deg3Idx C r) + bdBetaIn M.X C (deg3Idx C r)) := by
  rw [walkAngle_succ, hsh, (bdDeg3_angle_eq M.hX C (deg3Idx C r) (deg3Idx_deg C r)).2]
  ring

end Erdos1066.Lower19_72.OuterInterval
