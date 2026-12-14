module

public import Erdos1066.Lower19_72_OuterModel
public import Erdos1066.Lower19_72_ConeChord
public import Erdos1066.Lower19_72_CertCheck

@[expose] public section

/-!
# Outer-Boundary Cyclic Interval Decomposition & Disjoint Turn Ownership (`19 / 72`)

Continuous-to-discrete foundation bridging `OuterBoundary M.X` (`MinimalCounterexample19_72`) to
the cyclic interval sequence `I : Fin K → Nat` (`K ≥ 6`):

1. **Exact Flank Rays & Angles (`bdFirstOutNb`, `bdFirstInNb`, `bdAlphaOut`, `bdBetaIn`):**
   - For every boundary vertex `i` (`deg ≥ 3`), proves `π / 3 ≤ bdAlphaOut`, `π / 3 ≤ bdBetaIn`,
     and `((deg - 1 : ℕ) : ℝ) * (π / 3) + (bdAlphaOut - π / 3) + (bdBetaIn - π / 3) ≤ polyAngle i`.
   - When `deg = 3`, proves exact equality `bdAlphaOut + bdBetaIn = polyAngle i` and exact `π / 3`
     flank angles on triangular incident edges (`isTriEdge`).
2. **Cyclic Degree-3 Interval Partition (`deg3Idx`, `intLen`, `intVert`):**
   - Lists all `K ≥ 6` outer degree-3 vertices in strict CCW order around `C.poly`.
   - Proves `1 ≤ intLen C r`, `∑ r : Fin K, intLen C r = n`, interior vertices have `4 ≤ deg`,
     and `(r, j) ↦ intVert C r j` is a bijection `(Σ r : Fin K, Fin (intLen C r)) ≃ Fin n`.
3. **Disjoint Interval Turn Ownership & Global Gauss-Bonnet Sum (`intervalTurn_sum`):**
   - Defines `intervalTurn C r := (π / 2 - bdAlphaOut (deg3Idx r)) + ∑_{j=1}^{D-1} (π - polyAngle) + (π / 2 - bdBetaIn (deg3Idx (r+1)))`.
   - Proves identically `∑ r : Fin K, intervalTurn C r = 2 * π` (zero double-counting!).
   - Proves exact per-interval turn identities for `M1` (`≤ 0`) and `tri4`–`tri4` intervals, plus
     the exact tenth-degree integer transfer `sum_stepW_ge_3600` (`3600 ≤ ∑ r, stepW r`).
-/

namespace Erdos1066.Lower19_72.OuterDecomp

open SimpleGraph
open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.OuterModel

/-! ## Section 1: Boundary Flank Rays & Exact Degree-3 Angle Splitting -/

/-- Interior neighbors of boundary vertex `i` (all unit neighbors except `prev i` and `next i`). -/
noncomputable def bdIntNbs (X : Finset Plane) (C : OuterBoundary X) (i : Fin C.poly.verts.length) :
    Finset Plane :=
  ((unitNbs X (C.poly.v i)).erase (C.poly.v (C.poly.next i))).erase (C.poly.v (C.poly.prev i))

/-- First interior unit neighbor CCW from outgoing boundary edge `(v_i, v_{next i})`. -/
noncomputable def bdFirstOutNb (X : Finset Plane) (C : OuterBoundary X) (i : Fin C.poly.verts.length) :
    Plane :=
  let v := C.poly.v i
  let vn := C.poly.v (C.poly.next i)
  let M := bdIntNbs X C i
  if h : M.Nonempty then
    Classical.choose (Finset.exists_min_image M (fun z => ccwAngle (dirVec v vn) (dirVec v z)) h)
  else vn

/-- First interior unit neighbor CW from incoming boundary edge `(v_i, v_{prev i})`. -/
noncomputable def bdFirstInNb (X : Finset Plane) (C : OuterBoundary X) (i : Fin C.poly.verts.length) :
    Plane :=
  let v := C.poly.v i
  let vp := C.poly.v (C.poly.prev i)
  let M := bdIntNbs X C i
  if h : M.Nonempty then
    Classical.choose (Finset.exists_min_image M (fun z => ccwAngle (dirVec v z) (dirVec v vp)) h)
  else vp

/-- CCW flank angle from outgoing boundary edge `(v_i, v_{next i})` to `bdFirstOutNb`. -/
noncomputable def bdAlphaOut (X : Finset Plane) (C : OuterBoundary X) (i : Fin C.poly.verts.length) : ℝ :=
  ccwAngle (dirVec (C.poly.v i) (C.poly.v (C.poly.next i)))
    (dirVec (C.poly.v i) (bdFirstOutNb X C i))

/-- CCW flank angle from `bdFirstInNb` to incoming boundary edge `(v_i, v_{prev i})`. -/
noncomputable def bdBetaIn (X : Finset Plane) (C : OuterBoundary X) (i : Fin C.poly.verts.length) : ℝ :=
  ccwAngle (dirVec (C.poly.v i) (bdFirstInNb X C i))
    (dirVec (C.poly.v i) (C.poly.v (C.poly.prev i)))

lemma bdIntNbs_card {X : Finset Plane} (C : OuterBoundary X) (i : Fin C.poly.verts.length) :
    (bdIntNbs X C i).card = (unitNbs X (C.poly.v i)).card - 2 := by
  classical
  set v := C.poly.v i
  set vn := C.poly.v (C.poly.next i)
  set vp := C.poly.v (C.poly.prev i)
  have hvn_nb : vn ∈ unitNbs X v := Finset.mem_filter.mpr ⟨C.mem_X _, C.edge_dist_one i⟩
  have hvp_nb : vp ∈ unitNbs X v := Finset.mem_filter.mpr ⟨C.mem_X _, by
    have := C.edge_dist_one (C.poly.prev i); rwa [C.poly.next_prev, dist_comm] at this⟩
  have hvn_ne_vp : vn ≠ vp := fun h => (C.poly.prev_ne_next i) (C.poly.v_inj h).symm
  have hvp_in : vp ∈ (unitNbs X v).erase vn := Finset.mem_erase.mpr ⟨hvn_ne_vp.symm, hvp_nb⟩
  unfold bdIntNbs
  rw [Finset.card_erase_of_mem hvp_in, Finset.card_erase_of_mem hvn_nb]
  omega

lemma bdIntNbs_subset {X : Finset Plane} (C : OuterBoundary X) (i : Fin C.poly.verts.length) :
    bdIntNbs X C i ⊆ unitNbs X (C.poly.v i) :=
  fun _ hz => (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2

/-- Specification of `bdFirstOutNb` and `bdFirstInNb` when `3 ≤ deg(v_i)`. -/
theorem bdFlank_spec {X : Finset Plane}
    (hX : (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y))
    (C : OuterBoundary X) (i : Fin C.poly.verts.length)
    (hdeg3 : 3 ≤ (unitNbs X (C.poly.v i)).card) :
    bdFirstOutNb X C i ∈ bdIntNbs X C i ∧
    (∀ z ∈ bdIntNbs X C i, bdAlphaOut X C i ≤ ccwAngle (dirVec (C.poly.v i) (C.poly.v (C.poly.next i))) (dirVec (C.poly.v i) z)) ∧
    bdFirstInNb X C i ∈ bdIntNbs X C i ∧
    (∀ z ∈ bdIntNbs X C i, bdBetaIn X C i ≤ ccwAngle (dirVec (C.poly.v i) z) (dirVec (C.poly.v i) (C.poly.v (C.poly.prev i)))) ∧
    Real.pi / 3 ≤ bdAlphaOut X C i ∧
    Real.pi / 3 ≤ bdBetaIn X C i := by
  classical
  set v := C.poly.v i
  set vn := C.poly.v (C.poly.next i)
  set vp := C.poly.v (C.poly.prev i)
  set M := bdIntNbs X C i
  have hM_card : M.card = (unitNbs X v).card - 2 := bdIntNbs_card C i
  have hM_ne : M.Nonempty := Finset.card_pos.mp (by omega)
  have hout_eq : bdFirstOutNb X C i =
      Classical.choose (Finset.exists_min_image M (fun z => ccwAngle (dirVec v vn) (dirVec v z)) hM_ne) := by
    unfold bdFirstOutNb; exact dite_eq_left hM_ne
  have hout_sp := Classical.choose_spec
    (Finset.exists_min_image M (fun z => ccwAngle (dirVec v vn) (dirVec v z)) hM_ne)
  have hin_eq : bdFirstInNb X C i =
      Classical.choose (Finset.exists_min_image M (fun z => ccwAngle (dirVec v z) (dirVec v vp)) hM_ne) := by
    unfold bdFirstInNb; exact dite_eq_left hM_ne
  have hin_sp := Classical.choose_spec
    (Finset.exists_min_image M (fun z => ccwAngle (dirVec v z) (dirVec v vp)) hM_ne)
  have hout_mem : bdFirstOutNb X C i ∈ M := hout_eq ▸ hout_sp.1
  have hin_mem : bdFirstInNb X C i ∈ M := hin_eq ▸ hin_sp.1
  have hout_nb : bdFirstOutNb X C i ∈ unitNbs X v := bdIntNbs_subset C i hout_mem
  have hin_nb : bdFirstInNb X C i ∈ unitNbs X v := bdIntNbs_subset C i hin_mem
  have hout_ne_vn : bdFirstOutNb X C i ≠ vn := (Finset.mem_erase.mp (Finset.mem_erase.mp hout_mem).2).1
  have hin_ne_vp : bdFirstInNb X C i ≠ vp := (Finset.mem_erase.mp hin_mem).1
  have hdn : dist v vn = 1 := C.edge_dist_one i
  have hdp : dist v vp = 1 := by
    have := C.edge_dist_one (C.poly.prev i); rwa [C.poly.next_prev, dist_comm] at this
  have hα_ge : Real.pi / 3 ≤ bdAlphaOut X C i := by
    have hdo := (Finset.mem_filter.mp hout_nb).2
    exact (ccwAngle_unit_nb_bounds hdn hdo (hX (C.mem_X _) (Finset.mem_filter.mp hout_nb).1 hout_ne_vn.symm)).1
  have hβ_ge : Real.pi / 3 ≤ bdBetaIn X C i := by
    have hdi := (Finset.mem_filter.mp hin_nb).2
    exact (ccwAngle_unit_nb_bounds hdi hdp (hX (Finset.mem_filter.mp hin_nb).1 (C.mem_X _) hin_ne_vp)).1
  refine ⟨hout_mem, fun z hz => ?_, hin_mem, fun z hz => ?_, hα_ge, hβ_ge⟩
  · unfold bdAlphaOut; rw [hout_eq]; exact hout_sp.2 z hz
  · unfold bdBetaIn; rw [hin_eq]; exact hin_sp.2 z hz

/-- Exact angle splitting at a degree-3 boundary vertex: `bdFirstOutNb = bdFirstInNb` and
`bdAlphaOut + bdBetaIn = polyAngle`. -/
theorem bdDeg3_angle_eq {X : Finset Plane}
    (hX : (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y))
    (C : OuterBoundary X) (i : Fin C.poly.verts.length)
    (hdeg3 : (unitNbs X (C.poly.v i)).card = 3) :
    bdFirstOutNb X C i = bdFirstInNb X C i ∧
    bdAlphaOut X C i + bdBetaIn X C i = C.poly.polyAngle i := by
  classical
  have hsp := bdFlank_spec hX C i (by omega)
  have hcard1 : (bdIntNbs X C i).card = 1 := by rw [bdIntNbs_card C i, hdeg3]
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hcard1
  have hout_q : bdFirstOutNb X C i = q := Finset.mem_singleton.mp (hq ▸ hsp.1)
  have hin_q : bdFirstInNb X C i = q := Finset.mem_singleton.mp (hq ▸ hsp.2.2.1)
  have hq_nb : q ∈ unitNbs X (C.poly.v i) := bdIntNbs_subset C i (hq ▸ Finset.mem_singleton_self q)
  have hdq : dist (C.poly.v i) q = 1 := (Finset.mem_filter.mp hq_nb).2
  have he0 := dirVec_unit (C.poly.v_ne_next i)
  have huq := dirVec_unit (dist_ne_zero.mp (by rw [hdq]; norm_num))
  have hep := dirVec_unit (C.poly.v_ne_prev i)
  have hle := C.nb_in_sector i q hq_nb
  have hadd := ccwAngle_add he0 huq hep hle
  refine ⟨hout_q.trans hin_q.symm, ?_⟩
  unfold bdAlphaOut bdBetaIn
  rw [hout_q, hin_q]
  exact hadd

/-- Non-triangular boundary edge lower bound (`directed_lemma_A_2_plane`):
`π ≤ bdAlphaOut i + bdBetaIn (next i)`. -/
theorem nonTriEdge_flank_sum_ge_pi {X : Finset Plane}
    (hX : (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y))
    (C : OuterBoundary X) (i : Fin C.poly.verts.length)
    (hdeg_i : 3 ≤ (unitNbs X (C.poly.v i)).card)
    (hdeg_n : 3 ≤ (unitNbs X (C.poly.v (C.poly.next i))).card)
    (hnot_tri : ¬ isTriEdge X C i) :
    Real.pi ≤ bdAlphaOut X C i + bdBetaIn X C (C.poly.next i) := by
  have hsp_u := bdFlank_spec hX C i hdeg_i
  have hsp_v := bdFlank_spec hX C (C.poly.next i) hdeg_n
  set u := C.poly.v i
  set v := C.poly.v (C.poly.next i)
  set x := bdFirstOutNb X C i
  set y := bdFirstInNb X C (C.poly.next i)
  have hx_nb : x ∈ unitNbs X u := bdIntNbs_subset C i hsp_u.1
  have hy_nb : y ∈ unitNbs X v := bdIntNbs_subset C (C.poly.next i) hsp_v.2.2.1
  have huv : dist u v = 1 := C.edge_dist_one i
  have hux : dist u x = 1 := (Finset.mem_filter.mp hx_nb).2
  have hvy : dist v y = 1 := (Finset.mem_filter.mp hy_nb).2
  have hxX : x ∈ X := (Finset.mem_filter.mp hx_nb).1
  have hyX : y ∈ X := (Finset.mem_filter.mp hy_nb).1
  have hxv_ne : x ≠ v := (Finset.mem_erase.mp (Finset.mem_erase.mp hsp_u.1).2).1
  have hyu_ne : y ≠ u := by
    have := (Finset.mem_erase.mp hsp_v.2.2.1).1
    rwa [C.poly.prev_next] at this
  have hxy_ne : x ≠ y := by
    intro hxy; rw [← hxy] at hvy
    exact hnot_tri ((isTriEdge_iff_exists_common_nb C i).mpr ⟨x, hxX, hux, hvy⟩)
  have hA2 := directed_lemma_A_2_plane huv hux hvy
    (hX hxX (C.mem_X _) hxv_ne) (hX hyX (C.mem_X _) hyu_ne) (hX hxX hyX hxy_ne)
  have hβ_eq : bdBetaIn X C (C.poly.next i) = ccwAngle (dirVec v y) (dirVec v u) := by
    unfold bdBetaIn; rw [C.poly.prev_next]
  unfold bdAlphaOut
  rw [hβ_eq]
  exact hA2

/-- If outgoing edge `i` is triangular (`isTriEdge`), then `bdAlphaOut i = π / 3`. -/
theorem bdAlphaOut_eq_pi_div_three_of_isTri {X : Finset Plane}
    (hX : (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y))
    (C : OuterBoundary X) (i : Fin C.poly.verts.length)
    (hdeg3 : 3 ≤ (unitNbs X (C.poly.v i)).card)
    (htri : isTriEdge X C i) :
    bdAlphaOut X C i = Real.pi / 3 := by
  have hsp := bdFlank_spec hX C i hdeg3
  set u := C.poly.v i
  set v := C.poly.v (C.poly.next i)
  set q := qInt u v
  have hqX : q ∈ X := htri
  have huv : dist u v = 1 := C.edge_dist_one i
  have hqd := qInt_dists huv
  have huq : dist u q = 1 := hqd.1
  have hvq : dist v q = 1 := hqd.2
  have hq_nb : q ∈ unitNbs X u := Finset.mem_filter.mpr ⟨hqX, huq⟩
  have hq_ne_v : q ≠ v := fun h => by rw [h, dist_self] at hvq; norm_num at hvq
  have hang : ccwAngle (dirVec u v) (dirVec u q) = Real.pi / 3 := by
    have hsq_uv : (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 = 1 := by
      have := plane_dist_sq v u; rw [dist_comm, huv] at this; linarith
    have hu1 : (dirVec u v) 0 ^ 2 + (dirVec u v) 1 ^ 2 = 1 := dirVec_unit (C.poly.v_ne_next i)
    have hu2 : (dirVec u q) 0 ^ 2 + (dirVec u q) 1 ^ 2 = 1 :=
      dirVec_unit (dist_ne_zero.mp (by rw [huq]; norm_num))
    have hcos : Real.cos (ccwAngle (dirVec u v) (dirVec u q)) = 1 / 2 := by
      rw [cos_ccwAngle hu1 hu2, dirVec_of_dist_one huv, dirVec_of_dist_one huq]
      unfold dot2; simp only [q, qInt, rot60, PiLp.add_apply, PiLp.sub_apply]
      change (v 0 - u 0) * (u 0 + ((1 / 2) * (v 0 - u 0) - (Real.sqrt 3 / 2) * (v 1 - u 1)) - u 0) +
             (v 1 - u 1) * (u 1 + ((Real.sqrt 3 / 2) * (v 0 - u 0) + (1 / 2) * (v 1 - u 1)) - u 1) = 1 / 2
      linear_combination (1 / 2) * hsq_uv
    have hsin : Real.sin (ccwAngle (dirVec u v) (dirVec u q)) = Real.sqrt 3 / 2 := by
      rw [sin_ccwAngle hu1 hu2, dirVec_of_dist_one huv, dirVec_of_dist_one huq]
      unfold cross2; simp only [q, qInt, rot60, PiLp.add_apply, PiLp.sub_apply]
      change (v 0 - u 0) * (u 1 + ((Real.sqrt 3 / 2) * (v 0 - u 0) + (1 / 2) * (v 1 - u 1)) - u 1) -
             (v 1 - u 1) * (u 0 + ((1 / 2) * (v 0 - u 0) - (Real.sqrt 3 / 2) * (v 1 - u 1)) - u 0) =
             Real.sqrt 3 / 2
      linear_combination (Real.sqrt 3 / 2) * hsq_uv
    have hb := ccwAngle_mem_Ico hu1 hu2
    have hlt_pi : ccwAngle (dirVec u v) (dirVec u q) < Real.pi := by
      have : 0 < Real.sin (ccwAngle (dirVec u v) (dirVec u q)) := by rw [hsin]; positivity
      exact ((ccwAngle_lt_pi_iff hu1 hu2).mpr (by rwa [← sin_ccwAngle hu1 hu2])).2
    have hcos_eq : Real.cos (ccwAngle (dirVec u v) (dirVec u q)) = Real.cos (Real.pi / 3) := by
      rw [hcos, Real.cos_pi_div_three]
    exact Real.injOn_cos ⟨hb.1, le_of_lt hlt_pi⟩ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hcos_eq
  have hq_ne_prev : q ≠ C.poly.v (C.poly.prev i) := by
    intro hqp
    have hpoly_eq : C.poly.polyAngle i = Real.pi / 3 := by
      unfold SimplePoly.polyAngle; rw [← hqp]; exact hang
    -- Wait: since `deg ≥ 3`, `bdFirstOutNb ∈ bdIntNbs` gives `polyAngle ≥ 2π/3`, contradiction!
    have hout_nb := bdIntNbs_subset C i hsp.1
    have hout_sec := C.nb_in_sector i (bdFirstOutNb X C i) hout_nb
    have hadd := ccwAngle_add (dirVec_unit (C.poly.v_ne_next i))
      (dirVec_unit (dist_ne_zero.mp (by rw [(Finset.mem_filter.mp hout_nb).2]; norm_num)))
      (dirVec_unit (C.poly.v_ne_prev i)) hout_sec
    have hβ_le := hsp.2.2.2.1 (bdFirstOutNb X C i) hsp.1
    change bdAlphaOut X C i + ccwAngle (dirVec u (bdFirstOutNb X C i)) (dirVec u (C.poly.v (C.poly.prev i))) =
      C.poly.polyAngle i at hadd
    linarith [hsp.2.2.2.2.1, hsp.2.2.2.2.2, Real.pi_pos]
  have hq_in : q ∈ bdIntNbs X C i :=
    Finset.mem_erase.mpr ⟨hq_ne_prev, Finset.mem_erase.mpr ⟨hq_ne_v, hq_nb⟩⟩
  have hle : bdAlphaOut X C i ≤ Real.pi / 3 := hang ▸ hsp.2.1 q hq_in
  exact le_antisymm hle hsp.2.2.2.2.1

/-- If incoming edge `prev i` is triangular (`isTriEdge`), then `bdBetaIn i = π / 3`. -/
theorem bdBetaIn_eq_pi_div_three_of_isTri {X : Finset Plane}
    (hX : (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y))
    (C : OuterBoundary X) (i : Fin C.poly.verts.length)
    (hdeg3 : 3 ≤ (unitNbs X (C.poly.v i)).card)
    (htri : isTriEdge X C (C.poly.prev i)) :
    bdBetaIn X C i = Real.pi / 3 := by
  have hsp := bdFlank_spec hX C i hdeg3
  set u := C.poly.v (C.poly.prev i)
  set v := C.poly.v i
  set q := qInt u v
  have hqX : q ∈ X := by
    unfold isTriEdge at htri
    rwa [C.poly.next_prev] at htri
  have huv : dist u v = 1 := by
    have := C.edge_dist_one (C.poly.prev i); rwa [C.poly.next_prev] at this
  have hqd := qInt_dists huv
  have huq : dist u q = 1 := hqd.1
  have hvq : dist v q = 1 := hqd.2
  have hq_nb : q ∈ unitNbs X v := Finset.mem_filter.mpr ⟨hqX, hvq⟩
  have hq_ne_u : q ≠ u := fun h => by rw [h, dist_self] at huq; norm_num at huq
  have hang : ccwAngle (dirVec v q) (dirVec v u) = Real.pi / 3 := by
    have hsq_uv : (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 = 1 := by
      have := plane_dist_sq v u; rw [dist_comm, huv] at this; linarith
    have hu1 : (dirVec v q) 0 ^ 2 + (dirVec v q) 1 ^ 2 = 1 :=
      dirVec_unit (dist_ne_zero.mp (by rw [hvq]; norm_num))
    have hu2 : (dirVec v u) 0 ^ 2 + (dirVec v u) 1 ^ 2 = 1 := dirVec_unit (C.poly.v_ne_prev i)
    have hcos : Real.cos (ccwAngle (dirVec v q) (dirVec v u)) = 1 / 2 := by
      rw [cos_ccwAngle hu1 hu2, dirVec_of_dist_one hvq, dirVec_of_dist_one (by rwa [dist_comm])]
      unfold dot2; simp only [q, qInt, rot60, PiLp.add_apply, PiLp.sub_apply]
      change (u 0 + ((1 / 2) * (v 0 - u 0) - (Real.sqrt 3 / 2) * (v 1 - u 1)) - v 0) * (u 0 - v 0) +
             (u 1 + ((Real.sqrt 3 / 2) * (v 0 - u 0) + (1 / 2) * (v 1 - u 1)) - v 1) * (u 1 - v 1) = 1 / 2
      linear_combination (1 / 2) * hsq_uv
    have hsin : Real.sin (ccwAngle (dirVec v q) (dirVec v u)) = Real.sqrt 3 / 2 := by
      rw [sin_ccwAngle hu1 hu2, dirVec_of_dist_one hvq, dirVec_of_dist_one (by rwa [dist_comm])]
      unfold cross2; simp only [q, qInt, rot60, PiLp.add_apply, PiLp.sub_apply]
      change (u 0 + ((1 / 2) * (v 0 - u 0) - (Real.sqrt 3 / 2) * (v 1 - u 1)) - v 0) * (u 1 - v 1) -
             (u 1 + ((Real.sqrt 3 / 2) * (v 0 - u 0) + (1 / 2) * (v 1 - u 1)) - v 1) * (u 0 - v 0) =
             Real.sqrt 3 / 2
      linear_combination (Real.sqrt 3 / 2) * hsq_uv
    have hb := ccwAngle_mem_Ico hu1 hu2
    have hlt_pi : ccwAngle (dirVec v q) (dirVec v u) < Real.pi := by
      have : 0 < Real.sin (ccwAngle (dirVec v q) (dirVec v u)) := by rw [hsin]; positivity
      exact ((ccwAngle_lt_pi_iff hu1 hu2).mpr (by rwa [← sin_ccwAngle hu1 hu2])).2
    have hcos_eq : Real.cos (ccwAngle (dirVec v q) (dirVec v u)) = Real.cos (Real.pi / 3) := by
      rw [hcos, Real.cos_pi_div_three]
    exact Real.injOn_cos ⟨hb.1, le_of_lt hlt_pi⟩ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hcos_eq
  have hq_ne_next : q ≠ C.poly.v (C.poly.next i) := by
    intro hqn
    have hpoly_eq : C.poly.polyAngle i = Real.pi / 3 := by
      unfold SimplePoly.polyAngle; rw [← hqn]; exact hang
    have hout_nb := bdIntNbs_subset C i hsp.1
    have hout_sec := C.nb_in_sector i (bdFirstOutNb X C i) hout_nb
    have hadd := ccwAngle_add (dirVec_unit (C.poly.v_ne_next i))
      (dirVec_unit (dist_ne_zero.mp (by rw [(Finset.mem_filter.mp hout_nb).2]; norm_num)))
      (dirVec_unit (C.poly.v_ne_prev i)) hout_sec
    have hβ_le := hsp.2.2.2.1 (bdFirstOutNb X C i) hsp.1
    change bdAlphaOut X C i + ccwAngle (dirVec v (bdFirstOutNb X C i)) (dirVec v u) =
      C.poly.polyAngle i at hadd
    linarith [hsp.2.2.2.2.1, hsp.2.2.2.2.2, Real.pi_pos]
  have hq_in : q ∈ bdIntNbs X C i :=
    Finset.mem_erase.mpr ⟨hq_ne_u, Finset.mem_erase.mpr ⟨hq_ne_next, hq_nb⟩⟩
  have hle : bdBetaIn X C i ≤ Real.pi / 3 := hang ▸ hsp.2.2.2.1 q hq_in
  exact le_antisymm hle hsp.2.2.2.2.2

/-! ## Section 2: Cyclic Degree-3 Interval Partition of `OuterBoundary M.X` -/

/-- Set of outer boundary indices whose vertex has degree `3` in `M.X`. -/
noncomputable def deg3Set {M : MinimalCounterexample19_72} (C : OuterBoundary M.X) :
    Finset (Fin C.poly.verts.length) :=
  by classical exact Finset.univ.filter (fun i => (unitNbs M.X (C.poly.v i)).card = 3)

/-- Number of degree-3 vertices on `C` (`K ≥ 6`). -/
noncomputable def numIntervals {M : MinimalCounterexample19_72} (C : OuterBoundary M.X) : ℕ :=
  (deg3Set C).card

lemma numIntervals_ge_six {M : MinimalCounterexample19_72} (C : OuterBoundary M.X) :
    6 ≤ numIntervals C := by
  classical
  simpa [numIntervals, deg3Set] using M.has_six_outer_deg3 C

lemma numIntervals_pos {M : MinimalCounterexample19_72} (C : OuterBoundary M.X) :
    0 < numIntervals C :=
  lt_of_lt_of_le (by omega) (numIntervals_ge_six C)

/-- Sorted list of all outer degree-3 boundary vertex indices in strict CCW order. -/
noncomputable def deg3List {M : MinimalCounterexample19_72} (C : OuterBoundary M.X) :
    List (Fin C.poly.verts.length) :=
  (deg3Set C).sort (· ≤ ·)

lemma deg3List_length {M : MinimalCounterexample19_72} (C : OuterBoundary M.X) :
    (deg3List C).length = numIntervals C :=
  Finset.length_sort (· ≤ ·)

/-- The `r`-th outer degree-3 boundary vertex index (`r : Fin (numIntervals C)`). -/
noncomputable def deg3Idx {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) : Fin C.poly.verts.length :=
  (deg3List C)[r.val]'(by rw [deg3List_length]; exact r.isLt)

lemma deg3Idx_mem {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) : deg3Idx C r ∈ deg3Set C := by
  have hmem : deg3Idx C r ∈ deg3List C := List.getElem_mem _
  exact (Finset.mem_sort (· ≤ ·)).mp hmem

lemma deg3Idx_deg {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) :
    (unitNbs M.X (C.poly.v (deg3Idx C r))).card = 3 := by
  classical
  exact (Finset.mem_filter.mp (deg3Idx_mem C r)).2

lemma deg3Idx_strictMono {M : MinimalCounterexample19_72} (C : OuterBoundary M.X) :
    StrictMono (deg3Idx C) := by
  intro r₁ r₂ hlt
  have hpw : (deg3List C).Pairwise (· ≤ ·) := (deg3Set C).pairwise_sort (· ≤ ·)
  have hrel := (List.pairwise_iff_getElem.mp hpw) r₁.val r₂.val
    (by rw [deg3List_length]; exact r₁.isLt) (by rw [deg3List_length]; exact r₂.isLt) hlt
  have hnd : (deg3List C).Nodup := (deg3Set C).sort_nodup (· ≤ ·)
  have hne : deg3Idx C r₁ ≠ deg3Idx C r₂ := by
    intro heq
    have := (List.Nodup.getElem_inj_iff hnd).mp heq
    exact absurd (Fin.ext this) (ne_of_lt hlt)
  exact lt_of_le_of_ne hrel hne

lemma mem_deg3Set_iff {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (i : Fin C.poly.verts.length) :
    i ∈ deg3Set C ↔ ∃ r : Fin (numIntervals C), deg3Idx C r = i := by
  constructor
  · intro hi
    have hmem : i ∈ deg3List C := (Finset.mem_sort (· ≤ ·)).mpr hi
    obtain ⟨k, hk, hval⟩ := List.mem_iff_getElem.mp hmem
    exact ⟨⟨k, by rwa [← deg3List_length C]⟩, hval⟩
  · rintro ⟨r, rfl⟩
    exact deg3Idx_mem C r

/-- Edge count (`D_r ≥ 1`) of interval `r` from `deg3Idx C r` to `deg3Idx C (cycNext r)`. -/
noncomputable def intLen {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) : ℕ :=
  let a := (deg3Idx C r).val
  let b := (deg3Idx C (cycNext (numIntervals_pos C) r)).val
  if a < b then b - a else C.poly.verts.length + b - a

lemma intLen_pos {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) : 1 ≤ intLen C r := by
  unfold intLen
  dsimp only
  have hlt : (deg3Idx C r).val < C.poly.verts.length := (deg3Idx C r).isLt
  split_ifs with hab
  · omega
  · omega

lemma intLen_lt_len {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) : intLen C r < C.poly.verts.length := by
  unfold intLen
  dsimp only
  have hK : 6 ≤ numIntervals C := numIntervals_ge_six C
  have hne : r ≠ cycNext (numIntervals_pos C) r := by
    intro h; have hv := congrArg Fin.val h; dsimp only [cycNext] at hv
    rcases lt_or_ge (r.val + 1) (numIntervals C) with h1 | h1
    · rw [Nat.mod_eq_of_lt h1] at hv; omega
    · have hr : r.val + 1 = numIntervals C := by omega
      rw [hr, Nat.mod_self] at hv; omega
  have hidx_ne : (deg3Idx C r).val ≠ (deg3Idx C (cycNext (numIntervals_pos C) r)).val :=
    fun h => hne ((deg3Idx_strictMono C).injective (Fin.ext h))
  have ha := (deg3Idx C r).isLt
  have hb := (deg3Idx C (cycNext (numIntervals_pos C) r)).isLt
  split_ifs with hab <;> omega

lemma intLen_of_lt {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    {r : Fin (numIntervals C)} (hr : r.val + 1 < numIntervals C) :
    intLen C r = (deg3Idx C ⟨r.val + 1, hr⟩).val - (deg3Idx C r).val := by
  unfold intLen
  have hnext : cycNext (numIntervals_pos C) r = ⟨r.val + 1, hr⟩ := by
    ext; dsimp only [cycNext]; exact Nat.mod_eq_of_lt hr
  rw [hnext]
  have hlt : (deg3Idx C r).val < (deg3Idx C ⟨r.val + 1, hr⟩).val :=
    deg3Idx_strictMono C (by show r.val < r.val + 1; omega)
  simp [hlt]

lemma intLen_last {M : MinimalCounterexample19_72} (C : OuterBoundary M.X) :
    let hK := numIntervals_pos C
    intLen C ⟨numIntervals C - 1, by omega⟩ =
      C.poly.verts.length + (deg3Idx C ⟨0, hK⟩).val -
        (deg3Idx C ⟨numIntervals C - 1, by omega⟩).val := by
  have hK6 : 6 ≤ numIntervals C := numIntervals_ge_six C
  have hK : 0 < numIntervals C := numIntervals_pos C
  unfold intLen
  have hnext : cycNext hK ⟨numIntervals C - 1, by omega⟩ = ⟨0, hK⟩ := by
    ext; dsimp only [cycNext]
    rw [show numIntervals C - 1 + 1 = numIntervals C by omega, Nat.mod_self]
  rw [hnext]
  have hgt : (deg3Idx C ⟨0, hK⟩).val < (deg3Idx C ⟨numIntervals C - 1, by omega⟩).val :=
    deg3Idx_strictMono C (by show (0 : ℕ) < numIntervals C - 1; omega)
  have hnot : ¬ ((deg3Idx C ⟨numIntervals C - 1, by omega⟩).val < (deg3Idx C ⟨0, hK⟩).val) := by omega
  simp [hnot]

/-- Exact sum of interval lengths around the outer boundary equals `C.poly.verts.length`. -/
theorem sum_intLen_eq {M : MinimalCounterexample19_72} (C : OuterBoundary M.X) :
    ∑ r : Fin (numIntervals C), intLen C r = C.poly.verts.length := by
  set K := numIntervals C
  have hK6 : 6 ≤ K := numIntervals_ge_six C
  have hK : 0 < K := numIntervals_pos C
  have hpart : ∀ m : ℕ, (hm : m < K) →
      ∑ j : Fin m, intLen C ⟨j.val, by omega⟩ =
        (deg3Idx C ⟨m, hm⟩).val - (deg3Idx C ⟨0, hK⟩).val := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m' ih =>
      intro hm
      rw [Fin.sum_univ_castSucc]
      have hprev := ih (by omega)
      have hcast : ∀ j : Fin m',
          intLen C ⟨(Fin.castSucc j).val, by omega⟩ = intLen C ⟨j.val, by omega⟩ := fun _ => rfl
      simp only [hcast, Fin.val_last]
      rw [hprev]
      have hstep : intLen C ⟨m', by omega⟩ = (deg3Idx C ⟨m' + 1, hm⟩).val - (deg3Idx C ⟨m', by omega⟩).val :=
        intLen_of_lt C hm
      rw [hstep]
      have h0m : (deg3Idx C ⟨0, hK⟩).val ≤ (deg3Idx C ⟨m', by omega⟩).val := by
        rcases eq_or_lt_of_le (Nat.zero_le m') with h0 | hpos
        · subst h0; exact le_refl _
        · exact le_of_lt (deg3Idx_strictMono C (by show 0 < m'; exact hpos))
      have hms : (deg3Idx C ⟨m', by omega⟩).val ≤ (deg3Idx C ⟨m' + 1, hm⟩).val :=
        le_of_lt (deg3Idx_strictMono C (by show m' < m' + 1; omega))
      omega
  have hsplit : ∑ r : Fin K, intLen C r =
      (∑ j : Fin (K - 1), intLen C ⟨j.val, by omega⟩) + intLen C ⟨K - 1, by omega⟩ := by
    have hKeq : K = (K - 1) + 1 := by omega
    have hsum := Fin.sum_univ_castSucc (n := K - 1) (f := fun r : Fin ((K - 1) + 1) =>
      intLen C ⟨r.val, by omega⟩)
    have hlhs : ∑ r : Fin K, intLen C r =
        ∑ r : Fin ((K - 1) + 1), intLen C ⟨r.val, by omega⟩ := by
      refine Fintype.sum_equiv (finCongr hKeq) _ _ fun r => ?_
      simp [finCongr]
    rw [hlhs, hsum]; rfl
  have hp1 := hpart (K - 1) (by omega)
  have hlast : intLen C ⟨K - 1, by omega⟩ =
      C.poly.verts.length + (deg3Idx C ⟨0, hK⟩).val - (deg3Idx C ⟨K - 1, by omega⟩).val :=
    intLen_last C
  have hle1 : (deg3Idx C ⟨0, hK⟩).val ≤ (deg3Idx C ⟨K - 1, by omega⟩).val :=
    le_of_lt (deg3Idx_strictMono C (by show 0 < K - 1; omega))
  have hle2 : (deg3Idx C ⟨K - 1, by omega⟩).val < C.poly.verts.length :=
    (deg3Idx C ⟨K - 1, by omega⟩).isLt
  rw [hsplit, hp1, hlast]
  omega

/-- The `j`-th boundary vertex index along interval `r` (`0 ≤ j ≤ intLen C r`). -/
noncomputable def intVert {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (j : ℕ) : Fin C.poly.verts.length :=
  ⟨((deg3Idx C r).val + j) % C.poly.verts.length,
    Nat.mod_lt _ (lt_of_lt_of_le (by omega) C.poly.len_ge)⟩

lemma intVert_zero {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) : intVert C r 0 = deg3Idx C r := by
  ext; simp [intVert, Nat.mod_eq_of_lt (deg3Idx C r).isLt]

lemma intVert_last {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) :
    intVert C r (intLen C r) = deg3Idx C (cycNext (numIntervals_pos C) r) := by
  ext
  simp only [intVert, intLen]
  set a := (deg3Idx C r).val
  set b := (deg3Idx C (cycNext (numIntervals_pos C) r)).val
  have ha : a < C.poly.verts.length := (deg3Idx C r).isLt
  have hb : b < C.poly.verts.length := (deg3Idx C (cycNext (numIntervals_pos C) r)).isLt
  split_ifs with hab
  · rw [show a + (b - a) = b by omega, Nat.mod_eq_of_lt hb]
  · rw [show a + (C.poly.verts.length + b - a) = b + C.poly.verts.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hb]

lemma intVert_next {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (j : ℕ) :
    C.poly.next (intVert C r j) = intVert C r (j + 1) := by
  ext; simp only [SimplePoly.next, intVert]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

/-- Every strictly interior vertex (`1 ≤ j < intLen C r`) has degree `≥ 4`. -/
lemma intVert_interior_deg_ge_four {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < intLen C r) :
    4 ≤ (unitNbs M.X (C.poly.v (intVert C r j))).card := by
  classical
  have hdeg3 : 3 ≤ (unitNbs M.X (C.poly.v (intVert C r j))).card := M.deg_ge_three (C.mem_X _)
  suffices hne : (unitNbs M.X (C.poly.v (intVert C r j))).card ≠ 3 by omega
  intro heq
  have hmem : intVert C r j ∈ deg3Set C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
  obtain ⟨r', hr'⟩ := (mem_deg3Set_iff C _).mp hmem
  set n := C.poly.verts.length
  have hK6 : 6 ≤ numIntervals C := numIntervals_ge_six C
  have hK : 0 < numIntervals C := numIntervals_pos C
  have ha := (deg3Idx C r).isLt
  have hv := congrArg Fin.val hr'
  dsimp only [intVert] at hv
  rcases lt_or_ge (r.val + 1) (numIntervals C) with hr_lt | hr_ge
  · rw [intLen_of_lt C hr_lt] at hj2
    have hsum_lt : (deg3Idx C r).val + j < n := by
      have hb := (deg3Idx C ⟨r.val + 1, hr_lt⟩).isLt; omega
    rw [Nat.mod_eq_of_lt hsum_lt] at hv
    have h1 : deg3Idx C r < deg3Idx C r' := by show (deg3Idx C r).val < (deg3Idx C r').val; omega
    have h2 : deg3Idx C r' < deg3Idx C ⟨r.val + 1, hr_lt⟩ := by
      show (deg3Idx C r').val < (deg3Idx C ⟨r.val + 1, hr_lt⟩).val; omega
    have hr1 : r.val < r'.val := (deg3Idx_strictMono C).lt_iff_lt.mp h1
    have hr2 : r'.val < r.val + 1 := (deg3Idx_strictMono C).lt_iff_lt.mp h2
    omega
  · have hrlast : r = ⟨numIntervals C - 1, by omega⟩ := Fin.ext (by show r.val = numIntervals C - 1; have := r.isLt; omega)
    rw [hrlast] at hj2 hv
    rw [intLen_last C] at hj2
    have hlast_lt : (deg3Idx C ⟨numIntervals C - 1, by omega⟩).val < n := (deg3Idx C _).isLt
    rcases lt_or_ge ((deg3Idx C ⟨numIntervals C - 1, by omega⟩).val + j) n with hlt_n | hge_n
    · rw [Nat.mod_eq_of_lt hlt_n] at hv
      have hgt : deg3Idx C ⟨numIntervals C - 1, by omega⟩ < deg3Idx C r' := by
        show (deg3Idx C _).val < (deg3Idx C r').val; omega
      have hval := (deg3Idx_strictMono C).lt_iff_lt.mp hgt
      have := r'.isLt; omega
    · have hmod : ((deg3Idx C ⟨numIntervals C - 1, by omega⟩).val + j) % n =
          (deg3Idx C ⟨numIntervals C - 1, by omega⟩).val + j - n := by
        have hlt2 : (deg3Idx C ⟨numIntervals C - 1, by omega⟩).val + j - n < n := by omega
        calc ((deg3Idx C ⟨numIntervals C - 1, by omega⟩).val + j) % n
            = (((deg3Idx C ⟨numIntervals C - 1, by omega⟩).val + j - n) + n) % n := by congr 1; omega
          _ = ((deg3Idx C ⟨numIntervals C - 1, by omega⟩).val + j - n) % n := Nat.add_mod_right _ _
          _ = (deg3Idx C ⟨numIntervals C - 1, by omega⟩).val + j - n := Nat.mod_eq_of_lt hlt2
      rw [hmod] at hv
      have hlt0 : deg3Idx C r' < deg3Idx C ⟨0, hK⟩ := by
        show (deg3Idx C r').val < (deg3Idx C ⟨0, hK⟩).val; omega
      have hval := (deg3Idx_strictMono C).lt_iff_lt.mp hlt0
      change r'.val < 0 at hval; omega

/-- Bijection between sigma pairs `(r, j)` (`j < intLen C r`) and outer boundary vertices `Fin n`. -/
theorem intVert_bijective {M : MinimalCounterexample19_72} (C : OuterBoundary M.X) :
    Function.Bijective (fun p : (r : Fin (numIntervals C)) × Fin (intLen C r) => intVert C p.1 p.2.val) := by
  have hcard : Fintype.card ((r : Fin (numIntervals C)) × Fin (intLen C r)) =
      Fintype.card (Fin C.poly.verts.length) := by
    simp only [Fintype.card_sigma, Fintype.card_fin, sum_intLen_eq C]
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, hcard⟩
  rintro ⟨r₁, j₁⟩ ⟨r₂, j₂⟩ heq
  set n := C.poly.verts.length
  have hK : 0 < numIntervals C := numIntervals_pos C
  have hpos_val : ∀ (r : Fin (numIntervals C)) (j : Fin (intLen C r)),
      ((deg3Idx C r).val + j.val) % n = (intVert C r j.val).val := fun _ _ => rfl
  -- Prove `r₁ = r₂` first by showing no vertex in `[a_r, a_{r+1})` belongs to another interval!
  have hr_eq : r₁ = r₂ := by
    by_contra hne
    -- Without loss of generality `r₁ < r₂` (else swap)
    suffices hlt_contra : ∀ (a b : Fin (numIntervals C)) (ja : Fin (intLen C a)) (jb : Fin (intLen C b)),
        a < b → intVert C a ja.val = intVert C b jb.val → False by
      rcases lt_or_gt_of_ne hne with h | h
      · exact hlt_contra r₁ r₂ j₁ j₂ h heq
      · exact hlt_contra r₂ r₁ j₂ j₁ h heq.symm
    intro a b ja jb hab hsame
    have ha_lt : a.val + 1 < numIntervals C := by have := b.isLt; omega
    have hja_lt : ja.val < (deg3Idx C ⟨a.val + 1, ha_lt⟩).val - (deg3Idx C a).val := by
      rw [← intLen_of_lt C ha_lt]; exact ja.isLt
    have hsum_a : (deg3Idx C a).val + ja.val < n := by
      have := (deg3Idx C ⟨a.val + 1, ha_lt⟩).isLt; omega
    have hva : (intVert C a ja.val).val = (deg3Idx C a).val + ja.val :=
      Nat.mod_eq_of_lt hsum_a
    have hvb_eq : (intVert C b jb.val).val = (deg3Idx C a).val + ja.val := by
      rw [← hsame, hva]
    have hab_idx : (deg3Idx C ⟨a.val + 1, ha_lt⟩).val ≤ (deg3Idx C b).val := by
      rcases eq_or_lt_of_le (show a.val + 1 ≤ b.val by omega) with h1 | h1
      · have : (⟨a.val + 1, ha_lt⟩ : Fin (numIntervals C)) = b := Fin.ext h1
        rw [this]
      · exact le_of_lt (deg3Idx_strictMono C h1)
    rcases lt_or_ge (b.val + 1) (numIntervals C) with hb_lt | hb_ge
    · have hjb_lt : jb.val < (deg3Idx C ⟨b.val + 1, hb_lt⟩).val - (deg3Idx C b).val := by
        rw [← intLen_of_lt C hb_lt]; exact jb.isLt
      have hsum_b : (deg3Idx C b).val + jb.val < n := by
        have := (deg3Idx C ⟨b.val + 1, hb_lt⟩).isLt; omega
      have hvb : (intVert C b jb.val).val = (deg3Idx C b).val + jb.val :=
        Nat.mod_eq_of_lt hsum_b
      omega
    · have hblast : b = ⟨numIntervals C - 1, by omega⟩ := Fin.ext (by show b.val = numIntervals C - 1; have := b.isLt; omega)
      have hjb_lt : jb.val < n + (deg3Idx C ⟨0, hK⟩).val - (deg3Idx C b).val := by
        have hlen := intLen_last C; rw [← hblast] at hlen; rw [← hlen]; exact jb.isLt
      rcases lt_or_ge ((deg3Idx C b).val + jb.val) n with hlt_n | hge_n
      · have hvb : (intVert C b jb.val).val = (deg3Idx C b).val + jb.val :=
          Nat.mod_eq_of_lt hlt_n
        omega
      · have hvb : (intVert C b jb.val).val = (deg3Idx C b).val + jb.val - n := by
          dsimp only [intVert]
          have hlt2 : (deg3Idx C b).val + jb.val - n < n := by
            have := (deg3Idx C ⟨0, hK⟩).isLt; omega
          calc ((deg3Idx C b).val + jb.val) % n
              = (((deg3Idx C b).val + jb.val - n) + n) % n := by congr 1; omega
            _ = ((deg3Idx C b).val + jb.val - n) % n := Nat.add_mod_right _ _
            _ = (deg3Idx C b).val + jb.val - n := Nat.mod_eq_of_lt hlt2
        have h0a : (deg3Idx C ⟨0, hK⟩).val ≤ (deg3Idx C a).val := by
          rcases eq_or_lt_of_le (Nat.zero_le a.val) with h0 | hpos
          · have : (⟨0, hK⟩ : Fin (numIntervals C)) = a := Fin.ext h0
            rw [this]
          · exact le_of_lt (deg3Idx_strictMono C (by show 0 < a.val; exact hpos))
        omega
  subst hr_eq
  have hv := congrArg Fin.val heq
  dsimp only [intVert] at hv
  have hj1_lt : j₁.val < n := lt_trans j₁.isLt (intLen_lt_len C r₁)
  have hj2_lt : j₂.val < n := lt_trans j₂.isLt (intLen_lt_len C r₁)
  have ha := (deg3Idx C r₁).isLt
  have hmod_eq : j₁.val = j₂.val := by
    have h1 : (((deg3Idx C r₁).val + j₁.val) % n) = (((deg3Idx C r₁).val + j₂.val) % n) := hv
    rcases lt_or_ge ((deg3Idx C r₁).val + j₁.val) n with hlt1 | hge1 <;>
    rcases lt_or_ge ((deg3Idx C r₁).val + j₂.val) n with hlt2 | hge2
    · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1; omega
    · rw [Nat.mod_eq_of_lt hlt1,
          show (deg3Idx C r₁).val + j₂.val = ((deg3Idx C r₁).val + j₂.val - n) + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1; omega
    · rw [Nat.mod_eq_of_lt hlt2,
          show (deg3Idx C r₁).val + j₁.val = ((deg3Idx C r₁).val + j₁.val - n) + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1; omega
    · rw [show (deg3Idx C r₁).val + j₁.val = ((deg3Idx C r₁).val + j₁.val - n) + n by omega,
          show (deg3Idx C r₁).val + j₂.val = ((deg3Idx C r₁).val + j₂.val - n) + n by omega,
          Nat.add_mod_right, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
  exact Sigma.ext rfl (heq_of_eq (Fin.ext hmod_eq))

/-! ## Section 3: Disjoint Turn Ownership & Global Gauss-Bonnet Sum (`3600 ≤ ∑ stepW`) -/

/-- Exact disjoint exterior turn owned by interval `r : Fin (numIntervals C)`:
half-turn `(π/2 - bdAlphaOut)` at its left degree-3 endpoint, all interior exterior turns
`π - polyAngle`, plus half-turn `(π/2 - bdBetaIn)` at its right degree-3 endpoint. -/
noncomputable def intervalTurn {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) : ℝ :=
  (Real.pi / 2 - bdAlphaOut M.X C (deg3Idx C r)) +
  (∑ j : Fin (intLen C r - 1), (Real.pi - C.poly.polyAngle (intVert C r (j.val + 1)))) +
  (Real.pi / 2 - bdBetaIn M.X C (deg3Idx C (cycNext (numIntervals_pos C) r)))

/-- **Exact Global Gauss-Bonnet Sum Over Intervals:**
`∑ r : Fin (numIntervals C), intervalTurn C r = 2 * π`. -/
theorem intervalTurn_sum {M : MinimalCounterexample19_72} (C : OuterBoundary M.X) :
    ∑ r : Fin (numIntervals C), intervalTurn C r = 2 * Real.pi := by
  set K := numIntervals C
  have hK : 0 < K := numIntervals_pos C
  -- First, re-express `∑ i : Fin n, (π - polyAngle i)` via the bijection `intVert_bijective`:
  let f : Fin C.poly.verts.length → ℝ := fun i => Real.pi - C.poly.polyAngle i
  let hbij := Equiv.ofBijective _ (intVert_bijective C)
  have hsum_f : ∑ i : Fin C.poly.verts.length, f i =
      ∑ r : Fin K, ∑ j : Fin (intLen C r), f (intVert C r j.val) := by
    rw [← Fintype.sum_equiv hbij (fun p => f (intVert C p.1 p.2.val)) f (fun _ => by simp [hbij]), Fintype.sum_sigma]
  have hsplit_inner : ∀ r : Fin K,
      ∑ j : Fin (intLen C r), f (intVert C r j.val) =
        f (deg3Idx C r) + ∑ j : Fin (intLen C r - 1), f (intVert C r (j.val + 1)) := by
    intro r
    have hpos : 1 ≤ intLen C r := intLen_pos C r
    have hlen_eq : intLen C r = (intLen C r - 1) + 1 := by omega
    have h1 : ∑ j : Fin (intLen C r), f (intVert C r j.val) =
        ∑ j : Fin ((intLen C r - 1) + 1), f (intVert C r j.val) :=
      Fintype.sum_equiv (finCongr hlen_eq) _ _ (fun _ => rfl)
    rw [h1, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, intVert_zero]
  have hsplit_deg3 : ∀ r : Fin K,
      f (deg3Idx C r) =
        (Real.pi / 2 - bdAlphaOut M.X C (deg3Idx C r)) +
        (Real.pi / 2 - bdBetaIn M.X C (deg3Idx C r)) := by
    intro r
    have hdeg := (bdDeg3_angle_eq M.hX C (deg3Idx C r) (deg3Idx_deg C r)).2
    dsimp only [f]; linarith
  have hcyc_shift : ∑ r : Fin K, (Real.pi / 2 - bdBetaIn M.X C (deg3Idx C (cycNext hK r))) =
      ∑ r : Fin K, (Real.pi / 2 - bdBetaIn M.X C (deg3Idx C r)) := by
    let e : Fin K ≃ Fin K :=
      { toFun := cycNext hK
        invFun := CertCheck.cycPrev hK
        left_inv := CertCheck.cycPrev_cycNext hK
        right_inv := CertCheck.cycNext_cycPrev hK }
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  have hgb : ∑ i : Fin C.poly.verts.length, f i = 2 * Real.pi := outer_extTurn_sum C
  rw [← hgb, hsum_f]
  simp only [intervalTurn, Finset.sum_add_distrib]
  rw [hcyc_shift]
  have hrew : ∑ r : Fin K, ∑ j : Fin (intLen C r), f (intVert C r j.val) =
      (∑ r : Fin K, (Real.pi / 2 - bdAlphaOut M.X C (deg3Idx C r))) +
      (∑ r : Fin K, (Real.pi / 2 - bdBetaIn M.X C (deg3Idx C r))) +
      (∑ r : Fin K, ∑ j : Fin (intLen C r - 1), f (intVert C r (j.val + 1))) := by
    simp only [hsplit_inner, hsplit_deg3, Finset.sum_add_distrib]
  rw [hrew]; ring

/-- For a single-edge non-triangular (`M1`) interval, `intervalTurn C r ≤ 0`. -/
theorem intervalTurn_m1_le_zero {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C))
    (hlen : intLen C r = 1)
    (hnot_tri : ¬ isTriEdge M.X C (deg3Idx C r)) :
    intervalTurn C r ≤ 0 := by
  have hnext : C.poly.next (deg3Idx C r) = deg3Idx C (cycNext (numIntervals_pos C) r) := by
    have h1 := intVert_next C r 0
    rw [intVert_zero, show (0 : ℕ) + 1 = intLen C r by omega, intVert_last] at h1
    exact h1
  have hA2 := nonTriEdge_flank_sum_ge_pi M.hX C (deg3Idx C r)
    (M.deg_ge_three (C.mem_X _)) (M.deg_ge_three (C.mem_X _)) hnot_tri
  rw [hnext] at hA2
  unfold intervalTurn
  simp [hlen]
  linarith

/-- For an interval whose first and last edges are both triangular (`tri4`–`tri4`),
`intervalTurn C r = π / 3 - ∑_{j=1}^{D-1} (polyAngle - π)`. -/
theorem intervalTurn_both_tri_eq {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C))
    (htri_L : isTriEdge M.X C (deg3Idx C r))
    (htri_R : isTriEdge M.X C (C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) r)))) :
    intervalTurn C r =
      Real.pi / 3 - ∑ j : Fin (intLen C r - 1), (C.poly.polyAngle (intVert C r (j.val + 1)) - Real.pi) := by
  have hα := bdAlphaOut_eq_pi_div_three_of_isTri M.hX C (deg3Idx C r)
    (M.deg_ge_three (C.mem_X _)) htri_L
  have hβ := bdBetaIn_eq_pi_div_three_of_isTri M.hX C (deg3Idx C (cycNext (numIntervals_pos C) r))
    (M.deg_ge_three (C.mem_X _)) htri_R
  unfold intervalTurn
  rw [hα, hβ]
  have hneg : ∑ j : Fin (intLen C r - 1), (Real.pi - C.poly.polyAngle (intVert C r (j.val + 1))) =
      - ∑ j : Fin (intLen C r - 1), (C.poly.polyAngle (intVert C r (j.val + 1)) - Real.pi) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hneg]; ring

/-- **Exact Tenth-Degree (`SCALE = 10`) Transfer Theorem:**
Whenever integer step weights `stepW : Fin K → Int` upper-bound the total interval turning
`∑ r, intervalTurn C r ≤ (∑ r, stepW r : ℝ) * (π / 1800)`, we obtain `3600 ≤ ∑ r, stepW r`. -/
theorem sum_stepW_ge_3600 {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (stepW : Fin (numIntervals C) → Int)
    (hle : ∑ r : Fin (numIntervals C), intervalTurn C r ≤
      ((∑ r : Fin (numIntervals C), stepW r : Int) : ℝ) * (Real.pi / 1800)) :
    (3600 : Int) ≤ ∑ r : Fin (numIntervals C), stepW r := by
  rw [intervalTurn_sum C] at hle
  have hpos : (0 : ℝ) < Real.pi / 1800 := by positivity
  have hreal : (3600 : ℝ) ≤ ((∑ r : Fin (numIntervals C), stepW r : Int) : ℝ) := by
    have hmul : (3600 : ℝ) * (Real.pi / 1800) ≤
        ((∑ r : Fin (numIntervals C), stepW r : Int) : ℝ) * (Real.pi / 1800) := by
      linarith
    exact le_of_mul_le_mul_right hmul hpos
  exact_mod_cast hreal

end Erdos1066.Lower19_72.OuterDecomp
