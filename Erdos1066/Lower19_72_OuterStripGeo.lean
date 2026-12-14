module

public import Erdos1066.Lower19_72_OuterInterval

@[expose] public section

/-!
# Triangular Strip Interior-Vertex Geometry (`deg = 4` Apex Decomposition & Flatness Dichotomy)

Zero-`sorry`, zero-`native_decide` geometric bridge connecting an interior degree-4 vertex `p_k`
between two triangular boundary edges `(p_{k-1}, p_k, q_{k-1})` and `(p_k, p_{k+1}, q_k)` on
`C : OuterBoundary M.X` directly to `Lower19_72_GeomBook` & `Lower19_72_DPRun`:

1. **`tri_deg4_unitNbs_eq`:**
   For every interior degree-4 vertex `p_k = C.poly.v (intVert C r j)` (`1 ≤ j < intLen C r`)
   with both incident edges triangular (`isTriEdge`), the four vertices
   `p_{k-1}, p_{k+1}, q_{k-1}, q_k` are pairwise distinct and exhaust `unitNbs M.X p_k`!
2. **`tri_deg4_apex_ccwAngle`:**
   `ccwAngle (dirVec p_k q_k) (dirVec p_k q_{k-1}) = C.poly.polyAngle p_k - 2 * π / 3`.
3. **`tri_deg4_apex_dist_sq` & `tri_deg4_apex_adj_iff_flat`:**
   `dist q_{k-1} q_k ^ 2 = 2 - 2 * cos (C.poly.polyAngle p_k - 2 * π / 3)`, whence
   `dist q_{k-1} q_k = 1 ↔ C.poly.polyAngle p_k = π` (and `1 < dist q_{k-1} q_k ↔ π < polyAngle p_k`)!
4. **`tri_deg3_shared_apex`:**
   At a degree-3 boundary vertex `v = C.poly.v (deg3Idx C r)` whose incoming and outgoing edges are
   both triangular (`tri4`–`tri4` junction), `qInt p_prev v = qInt v p_next` (the unique interior
   neighbor of `v` is the shared equilateral apex of both incident boundary triangles!), and
   `C.poly.polyAngle (deg3Idx C r) = 2 * π / 3` (`+60°` exact CCW turn)!
-/

namespace Erdos1066.Lower19_72.OuterStripGeo

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.OuterDecomp
open Erdos1066.Lower19_72.OuterChord
open Erdos1066.Lower19_72.OuterInterval

/-! ## Section 1: Exact `ccwAngle` Identities for `qInt` on Incident Boundary Edges -/

/-- Exact CCW angle from `(u → v)` to `(u → qInt u v)` is `π / 3` whenever `dist u v = 1`. -/
lemma ccwAngle_qInt_left {u v : Plane} (huv : dist u v = 1) :
    ccwAngle (dirVec u v) (dirVec u (qInt u v)) = Real.pi / 3 := by
  have hsq_uv : (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 = 1 := by
    have := plane_dist_sq v u; rw [dist_comm, huv] at this; linarith
  have hqd := qInt_dists huv
  have hu1 : (dirVec u v) 0 ^ 2 + (dirVec u v) 1 ^ 2 = 1 :=
    dirVec_unit (dist_ne_zero.mp (by rw [huv]; norm_num))
  have hu2 : (dirVec u (qInt u v)) 0 ^ 2 + (dirVec u (qInt u v)) 1 ^ 2 = 1 :=
    dirVec_unit (dist_ne_zero.mp (by rw [hqd.1]; norm_num))
  have hcos : Real.cos (ccwAngle (dirVec u v) (dirVec u (qInt u v))) = 1 / 2 := by
    rw [cos_ccwAngle hu1 hu2, dirVec_of_dist_one huv, dirVec_of_dist_one hqd.1]
    unfold dot2; simp only [qInt, rot60, PiLp.add_apply, PiLp.sub_apply]
    change (v 0 - u 0) * (u 0 + ((1 / 2) * (v 0 - u 0) - (Real.sqrt 3 / 2) * (v 1 - u 1)) - u 0) +
           (v 1 - u 1) * (u 1 + ((Real.sqrt 3 / 2) * (v 0 - u 0) + (1 / 2) * (v 1 - u 1)) - u 1) = 1 / 2
    linear_combination (1 / 2) * hsq_uv
  have hsin : Real.sin (ccwAngle (dirVec u v) (dirVec u (qInt u v))) = Real.sqrt 3 / 2 := by
    rw [sin_ccwAngle hu1 hu2, dirVec_of_dist_one huv, dirVec_of_dist_one hqd.1]
    unfold cross2; simp only [qInt, rot60, PiLp.add_apply, PiLp.sub_apply]
    change (v 0 - u 0) * (u 1 + ((Real.sqrt 3 / 2) * (v 0 - u 0) + (1 / 2) * (v 1 - u 1)) - u 1) -
           (v 1 - u 1) * (u 0 + ((1 / 2) * (v 0 - u 0) - (Real.sqrt 3 / 2) * (v 1 - u 1)) - u 0) =
           Real.sqrt 3 / 2
    linear_combination (Real.sqrt 3 / 2) * hsq_uv
  have hb := ccwAngle_mem_Ico hu1 hu2
  have hlt_pi : ccwAngle (dirVec u v) (dirVec u (qInt u v)) < Real.pi := by
    have : 0 < Real.sin (ccwAngle (dirVec u v) (dirVec u (qInt u v))) := by rw [hsin]; positivity
    exact ((ccwAngle_lt_pi_iff hu1 hu2).mpr (by rwa [← sin_ccwAngle hu1 hu2])).2
  have hcos_eq : Real.cos (ccwAngle (dirVec u v) (dirVec u (qInt u v))) = Real.cos (Real.pi / 3) := by
    rw [hcos, Real.cos_pi_div_three]
  exact Real.injOn_cos ⟨hb.1, le_of_lt hlt_pi⟩ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hcos_eq

/-- Exact CCW angle from `(v → qInt u v)` to `(v → u)` is `π / 3` whenever `dist u v = 1`. -/
lemma ccwAngle_qInt_right {u v : Plane} (huv : dist u v = 1) :
    ccwAngle (dirVec v (qInt u v)) (dirVec v u) = Real.pi / 3 := by
  have hsq_uv : (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 = 1 := by
    have := plane_dist_sq v u; rw [dist_comm, huv] at this; linarith
  have hqd := qInt_dists huv
  have hu1 : (dirVec v (qInt u v)) 0 ^ 2 + (dirVec v (qInt u v)) 1 ^ 2 = 1 :=
    dirVec_unit (dist_ne_zero.mp (by rw [hqd.2]; norm_num))
  have hu2 : (dirVec v u) 0 ^ 2 + (dirVec v u) 1 ^ 2 = 1 :=
    dirVec_unit (dist_ne_zero.mp (by rw [dist_comm, huv]; norm_num))
  have hcos : Real.cos (ccwAngle (dirVec v (qInt u v)) (dirVec v u)) = 1 / 2 := by
    rw [cos_ccwAngle hu1 hu2, dirVec_of_dist_one hqd.2, dirVec_of_dist_one (by rwa [dist_comm])]
    unfold dot2; simp only [qInt, rot60, PiLp.add_apply, PiLp.sub_apply]
    change (u 0 + ((1 / 2) * (v 0 - u 0) - (Real.sqrt 3 / 2) * (v 1 - u 1)) - v 0) * (u 0 - v 0) +
           (u 1 + ((Real.sqrt 3 / 2) * (v 0 - u 0) + (1 / 2) * (v 1 - u 1)) - v 1) * (u 1 - v 1) = 1 / 2
    linear_combination (1 / 2) * hsq_uv
  have hsin : Real.sin (ccwAngle (dirVec v (qInt u v)) (dirVec v u)) = Real.sqrt 3 / 2 := by
    rw [sin_ccwAngle hu1 hu2, dirVec_of_dist_one hqd.2, dirVec_of_dist_one (by rwa [dist_comm])]
    unfold cross2; simp only [qInt, rot60, PiLp.add_apply, PiLp.sub_apply]
    change (u 0 + ((1 / 2) * (v 0 - u 0) - (Real.sqrt 3 / 2) * (v 1 - u 1)) - v 0) * (u 1 - v 1) -
           (u 1 + ((Real.sqrt 3 / 2) * (v 0 - u 0) + (1 / 2) * (v 1 - u 1)) - v 1) * (u 0 - v 0) =
           Real.sqrt 3 / 2
    linear_combination (Real.sqrt 3 / 2) * hsq_uv
  have hb := ccwAngle_mem_Ico hu1 hu2
  have hlt_pi : ccwAngle (dirVec v (qInt u v)) (dirVec v u) < Real.pi := by
    have : 0 < Real.sin (ccwAngle (dirVec v (qInt u v)) (dirVec v u)) := by rw [hsin]; positivity
    exact ((ccwAngle_lt_pi_iff hu1 hu2).mpr (by rwa [← sin_ccwAngle hu1 hu2])).2
  have hcos_eq : Real.cos (ccwAngle (dirVec v (qInt u v)) (dirVec v u)) = Real.cos (Real.pi / 3) := by
    rw [hcos, Real.cos_pi_div_three]
  exact Real.injOn_cos ⟨hb.1, le_of_lt hlt_pi⟩ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hcos_eq

/-! ## Section 2: `tri4`–`tri4` Degree-3 Junction Shared Apex & Exact `2π/3` Angle -/

/-- At a degree-3 boundary vertex `i` whose incoming and outgoing edges are both triangular,
the two equilateral apices coincide (`qInt (v (prev i)) (v i) = qInt (v i) (v (next i))`) and
`C.poly.polyAngle i = 2 * π / 3` (`+60°` exact exterior turn!). -/
theorem tri_deg3_shared_apex {X : Finset Plane}
    (hX : (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y))
    (C : OuterBoundary X) (i : Fin C.poly.verts.length)
    (hdeg3 : (unitNbs X (C.poly.v i)).card = 3)
    (htri_in : isTriEdge X C (C.poly.prev i))
    (htri_out : isTriEdge X C i) :
    qInt (C.poly.v (C.poly.prev i)) (C.poly.v i) = qInt (C.poly.v i) (C.poly.v (C.poly.next i)) ∧
    C.poly.polyAngle i = 2 * Real.pi / 3 := by
  classical
  have hα := bdAlphaOut_eq_pi_div_three_of_isTri hX C i (by omega) htri_out
  have hβ := bdBetaIn_eq_pi_div_three_of_isTri hX C i (by omega) htri_in
  have hpoly : C.poly.polyAngle i = 2 * Real.pi / 3 := by
    have := (bdDeg3_angle_eq hX C i hdeg3).2
    linarith
  set vp := C.poly.v (C.poly.prev i)
  set v := C.poly.v i
  set vn := C.poly.v (C.poly.next i)
  set qL := qInt vp v
  set qR := qInt v vn
  have hdp : dist vp v = 1 := by have := C.edge_dist_one (C.poly.prev i); rwa [C.poly.next_prev] at this
  have hdn : dist v vn = 1 := C.edge_dist_one i
  have hqL_X : qL ∈ X := by unfold isTriEdge at htri_in; rwa [C.poly.next_prev] at htri_in
  have hqR_X : qR ∈ X := htri_out
  have hqL_d : dist vp qL = 1 ∧ dist v qL = 1 := qInt_dists hdp
  have hqR_d : dist v qR = 1 ∧ dist vn qR = 1 := qInt_dists hdn
  have hqL_nb : qL ∈ unitNbs X v := Finset.mem_filter.mpr ⟨hqL_X, hqL_d.2⟩
  have hqR_nb : qR ∈ unitNbs X v := Finset.mem_filter.mpr ⟨hqR_X, hqR_d.1⟩
  -- Both `qL` and `qR` belong to the 1-element set `bdIntNbs X C i`, so `qL = qR`!
  have hcard1 : (bdIntNbs X C i).card = 1 := by rw [bdIntNbs_card C i, hdeg3]
  have hqL_ne_vp : qL ≠ vp := fun h => by rw [h, dist_self] at hqL_d; norm_num at hqL_d
  have hqR_ne_vn : qR ≠ vn := fun h => by rw [h, dist_self] at hqR_d; norm_num at hqR_d
  have hqL_ne_vn : qL ≠ vn := by
    intro h
    have hang := ccwAngle_qInt_right hdp
    have hpe : C.poly.polyAngle i = Real.pi / 3 := by
      unfold SimplePoly.polyAngle; change ccwAngle (dirVec v vn) (dirVec v vp) = _; rw [← h]; exact hang
    linarith [Real.pi_pos]
  have hqR_ne_vp : qR ≠ vp := by
    intro h
    have hang := ccwAngle_qInt_left hdn
    have hpe : C.poly.polyAngle i = Real.pi / 3 := by
      unfold SimplePoly.polyAngle; change ccwAngle (dirVec v vn) (dirVec v vp) = _; rw [← h]; exact hang
    linarith [Real.pi_pos]
  have hqL_in : qL ∈ bdIntNbs X C i :=
    Finset.mem_erase.mpr ⟨hqL_ne_vp, Finset.mem_erase.mpr ⟨hqL_ne_vn, hqL_nb⟩⟩
  have hqR_in : qR ∈ bdIntNbs X C i :=
    Finset.mem_erase.mpr ⟨hqR_ne_vp, Finset.mem_erase.mpr ⟨hqR_ne_vn, hqR_nb⟩⟩
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hcard1
  have h1 : qL = q := Finset.mem_singleton.mp (hq ▸ hqL_in)
  have h2 : qR = q := Finset.mem_singleton.mp (hq ▸ hqR_in)
  exact ⟨h1.trans h2.symm, hpoly⟩

/-! ## Section 3: Interior Degree-4 Vertex Neighbor Decomposition & Flatness Dichotomy -/

/-- At any boundary vertex `i` with `deg(v_i) = 4`, `π ≤ polyAngle i`, and both incident edges
triangular, the four vertices `v(prev i), v(next i), qInt(v(prev i), v i), qInt(v i, v(next i))`
are pairwise distinct, exhaust `unitNbs X (v i)`, and satisfy:
1. `ccwAngle (dirVec v qR) (dirVec v qL) = polyAngle i - 2 * π / 3`,
2. `dist qL qR ^ 2 = 2 - 2 * cos (polyAngle i - 2 * π / 3)`,
3. `dist qL qR = 1 ↔ polyAngle i = π`! -/
theorem tri_deg4_apex_geometry {X : Finset Plane}
    (C : OuterBoundary X) (i : Fin C.poly.verts.length)
    (hdeg4 : (unitNbs X (C.poly.v i)).card = 4)
    (hpi : Real.pi ≤ C.poly.polyAngle i)
    (htri_in : isTriEdge X C (C.poly.prev i))
    (htri_out : isTriEdge X C i) :
    let vp := C.poly.v (C.poly.prev i)
    let v := C.poly.v i
    let vn := C.poly.v (C.poly.next i)
    let qL := qInt vp v
    let qR := qInt v vn
    qL ≠ qR ∧
    unitNbs X v = {vp, vn, qL, qR} ∧
    ccwAngle (dirVec v qR) (dirVec v qL) = C.poly.polyAngle i - 2 * Real.pi / 3 ∧
    dist qL qR ^ 2 = 2 - 2 * Real.cos (C.poly.polyAngle i - 2 * Real.pi / 3) ∧
    (dist qL qR = 1 ↔ C.poly.polyAngle i = Real.pi) := by
  classical
  set vp := C.poly.v (C.poly.prev i)
  set v := C.poly.v i
  set vn := C.poly.v (C.poly.next i)
  set qL := qInt vp v
  set qR := qInt v vn
  have hdp : dist vp v = 1 := by have := C.edge_dist_one (C.poly.prev i); rwa [C.poly.next_prev] at this
  have hdn : dist v vn = 1 := C.edge_dist_one i
  have hqL_X : qL ∈ X := by unfold isTriEdge at htri_in; rwa [C.poly.next_prev] at htri_in
  have hqR_X : qR ∈ X := htri_out
  have hqL_d : dist vp qL = 1 ∧ dist v qL = 1 := qInt_dists hdp
  have hqR_d : dist v qR = 1 ∧ dist vn qR = 1 := qInt_dists hdn
  have hqL_nb : qL ∈ unitNbs X v := Finset.mem_filter.mpr ⟨hqL_X, hqL_d.2⟩
  have hqR_nb : qR ∈ unitNbs X v := Finset.mem_filter.mpr ⟨hqR_X, hqR_d.1⟩
  have hvp_nb : vp ∈ unitNbs X v := Finset.mem_filter.mpr ⟨C.mem_X _, by rwa [dist_comm]⟩
  have hvn_nb : vn ∈ unitNbs X v := Finset.mem_filter.mpr ⟨C.mem_X _, hdn⟩
  have hu_vn : (dirVec v vn) 0 ^ 2 + (dirVec v vn) 1 ^ 2 = 1 := dirVec_unit (C.poly.v_ne_next i)
  have hu_vp : (dirVec v vp) 0 ^ 2 + (dirVec v vp) 1 ^ 2 = 1 := dirVec_unit (C.poly.v_ne_prev i)
  have hu_qR : (dirVec v qR) 0 ^ 2 + (dirVec v qR) 1 ^ 2 = 1 :=
    dirVec_unit (dist_ne_zero.mp (by rw [hqR_d.1]; norm_num))
  have hu_qL : (dirVec v qL) 0 ^ 2 + (dirVec v qL) 1 ^ 2 = 1 :=
    dirVec_unit (dist_ne_zero.mp (by rw [hqL_d.2]; norm_num))
  have hang_R : ccwAngle (dirVec v vn) (dirVec v qR) = Real.pi / 3 := ccwAngle_qInt_left hdn
  have hang_L : ccwAngle (dirVec v qL) (dirVec v vp) = Real.pi / 3 := ccwAngle_qInt_right hdp
  have hsec_L : ccwAngle (dirVec v vn) (dirVec v qL) ≤ C.poly.polyAngle i := C.nb_in_sector i qL hqL_nb
  have hadd_L : ccwAngle (dirVec v vn) (dirVec v qL) + ccwAngle (dirVec v qL) (dirVec v vp) =
      C.poly.polyAngle i := ccwAngle_add hu_vn hu_qL hu_vp hsec_L
  have hqL_ang : ccwAngle (dirVec v vn) (dirVec v qL) = C.poly.polyAngle i - Real.pi / 3 := by linarith
  have hle_RL : ccwAngle (dirVec v vn) (dirVec v qR) ≤ ccwAngle (dirVec v vn) (dirVec v qL) := by
    linarith [Real.pi_pos]
  have hadd_RL : ccwAngle (dirVec v vn) (dirVec v qR) + ccwAngle (dirVec v qR) (dirVec v qL) =
      ccwAngle (dirVec v vn) (dirVec v qL) := ccwAngle_add hu_vn hu_qR hu_qL hle_RL
  have hccw_RL : ccwAngle (dirVec v qR) (dirVec v qL) = C.poly.polyAngle i - 2 * Real.pi / 3 := by
    linarith
  have hqL_ne_qR : qL ≠ qR := by
    intro h; rw [h, ccwAngle_self (dirVec v qR)] at hccw_RL
    linarith [Real.pi_pos]
  have hvp_ne_vn : vp ≠ vn := fun h => (C.poly.prev_ne_next i) (C.poly.v_inj h)
  have hqL_ne_vp : qL ≠ vp := fun h => by rw [h, dist_self] at hqL_d; norm_num at hqL_d
  have hqR_ne_vn : qR ≠ vn := fun h => by rw [h, dist_self] at hqR_d; norm_num at hqR_d
  have hqL_ne_vn : qL ≠ vn := by
    intro h; rw [h, ccwAngle_self (dirVec v vn)] at hqL_ang; linarith [Real.pi_pos]
  have hqR_ne_vp : qR ≠ vp := by
    intro h
    have h1 : C.poly.polyAngle i = Real.pi / 3 := by
      unfold SimplePoly.polyAngle; change ccwAngle (dirVec v vn) (dirVec v vp) = _; rw [← h]; exact hang_R
    linarith [Real.pi_pos]
  -- Exact 4-element exhaustion of `unitNbs X v`:
  have hsub : ({vp, vn, qL, qR} : Finset Plane) ⊆ unitNbs X v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hcard_4 : ({vp, vn, qL, qR} : Finset Plane).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hqL_ne_qR]
    · simp [hqL_ne_vn.symm, hqR_ne_vn.symm]
    · simp [hvp_ne_vn, hqL_ne_vp.symm, hqR_ne_vp.symm]
  have hEq_nbs : unitNbs X v = {vp, vn, qL, qR} :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [hcard_4, hdeg4])).symm
  -- Law of cosines: `dist qL qR ^ 2 = 2 - 2 * cos (ccwAngle (dirVec v qR) (dirVec v qL))`:
  have hdist_sq : dist qL qR ^ 2 = 2 - 2 * Real.cos (C.poly.polyAngle i - 2 * Real.pi / 3) := by
    rw [← hccw_RL, cos_ccwAngle hu_qR hu_qL, dirVec_of_dist_one hqR_d.1, dirVec_of_dist_one hqL_d.2]
    have hsqR : (qR 0 - v 0) ^ 2 + (qR 1 - v 1) ^ 2 = 1 := by
      have := plane_dist_sq qR v; rw [dist_comm, hqR_d.1] at this; linarith
    have hsqL : (qL 0 - v 0) ^ 2 + (qL 1 - v 1) ^ 2 = 1 := by
      have := plane_dist_sq qL v; rw [dist_comm, hqL_d.2] at this; linarith
    rw [plane_dist_sq]; unfold dot2; simp only [PiLp.sub_apply]; linear_combination hsqL + hsqR
  -- Equivalence `dist qL qR = 1 ↔ polyAngle i = π`:
  have hflat_iff : dist qL qR = 1 ↔ C.poly.polyAngle i = Real.pi := by
    have hpoly_lt : C.poly.polyAngle i < 2 * Real.pi := by
      unfold SimplePoly.polyAngle
      exact (ccwAngle_mem_Ico hu_vn hu_vp).2
    constructor
    · intro hd1
      have hcos_eq : Real.cos (C.poly.polyAngle i - 2 * Real.pi / 3) = Real.cos (Real.pi / 3) := by
        rw [Real.cos_pi_div_three]; rw [hd1] at hdist_sq; linarith
      set θ := C.poly.polyAngle i - 2 * Real.pi / 3
      have hθ_lo : Real.pi / 3 ≤ θ := by dsimp only [θ]; linarith
      have hθ_hi : θ < 4 * Real.pi / 3 := by dsimp only [θ]; linarith
      rcases le_or_gt θ Real.pi with hle | hgt
      · have heq := Real.injOn_cos ⟨by linarith [Real.pi_pos], hle⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hcos_eq
        dsimp only [θ] at heq; linarith
      · -- `θ ∈ (π, 4π/3) ⇒ cos θ < cos(4π/3) = -1/2 < 1/2`, impossible!
        have hcos_lt : Real.cos θ < Real.cos (4 * Real.pi / 3) := by
          have h1 : Real.cos θ = Real.cos (2 * Real.pi - θ) := by
            rw [Real.cos_two_pi_sub]
          have h2 : Real.cos (4 * Real.pi / 3) = Real.cos (2 * Real.pi / 3) := by
            rw [show (4 * Real.pi / 3 : ℝ) = 2 * Real.pi - 2 * Real.pi / 3 by ring, Real.cos_two_pi_sub]
          rw [h1, h2]
          exact Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            ⟨by linarith, by linarith⟩ (by linarith)
        have hcos43 : Real.cos (4 * Real.pi / 3) = -(1 / 2) := by
          rw [show (4 * Real.pi / 3 : ℝ) = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_three]
        rw [Real.cos_pi_div_three] at hcos_eq
        linarith
    · intro hpeq
      have hsq : dist qL qR ^ 2 = 1 := by
        rw [hdist_sq, hpeq, show Real.pi - 2 * Real.pi / 3 = Real.pi / 3 by ring, Real.cos_pi_div_three]
        norm_num
      nlinarith [dist_nonneg (x := qL) (y := qR)]
  exact ⟨hqL_ne_qR, hEq_nbs, hccw_RL, hdist_sq, hflat_iff⟩

end Erdos1066.Lower19_72.OuterStripGeo
