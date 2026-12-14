module

public import Erdos1066.Lower19_72_OuterStripStep

@[expose] public section

/-!
# `M1` Merged-Apex Boundary Geometry, Tautological Turn Splits, & Exact Heading Jumps (`19 / 72`)

Zero-`sorry`, zero-`native_decide` geometric characterization of single-edge non-triangular
(`M1`) intervals on `C : OuterBoundary M.X` plus the universal tautological `lt_or_ge` turn-split
lemmas used by the `100%` Zero-`BBTree` tight-split certificate:

1. **`m1_interval_geometry`:**
   For any `M1` interval `r` (`intLen C r = 1`, `¬ isTriEdge` on `(p_a, p_b)`, both flanking edges
   triangular):
   - `unitNbs M.X p_a = {p_{a-1}, p_b, q_a}` and `unitNbs M.X p_b = {p_a, p_{b+1}, q_b}`,
   - `q_a ≠ q_b`, `dist p_a q_b ≠ 1`, `dist p_b q_a ≠ 1`,
   - `ba := bdAlphaOut p_a ≥ π/3`, `bb := bdBetaIn p_b ≥ π/3`, `dm1 := ba + bb - π ≥ 0`,
   - **`intervalTurn C r = -dm1`** (exact!),
   - **`walkAngle` jump across `p_a` lies in `[-dm1, π/3]`, and total jump across `(p_a, p_b)` is `π/3 - dm1`!**
2. **`taut_turn_split` & `taut_m1_split`:**
   Tautological `lt_or_ge` turn splits separating `_lo` (`T < T_hi`, certified cone-angle cap)
   from `_hiT` (`T ≥ T_hi`, stronger integer tenth-degree turn credit `W_hi`).
-/

namespace Erdos1066.Lower19_72.OuterM1

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.OuterDecomp
open Erdos1066.Lower19_72.OuterChord
open Erdos1066.Lower19_72.OuterInterval
open Erdos1066.Lower19_72.OuterStripGeo

/-! ## Section 1: Exact `M1` Interval Neighbor Decomposition & Turn Identity -/

/-- Exact neighbor decomposition, non-adjacency (`q_a ≠ q_b`, `dist p_a q_b ≠ 1`, `dist p_b q_a ≠ 1`),
exact turning `intervalTurn C r = -(ba + bb - π) ≤ 0`, and exact `walkAngle` jumps for an `M1`
interval `r` (`intLen C r = 1`, `¬ isTriEdge`, flanking edges triangular). -/
theorem m1_interval_geometry {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C))
    (hlen : intLen C r = 1)
    (hnot_tri : ¬ isTriEdge M.X C (deg3Idx C r))
    (htri_L : isTriEdge M.X C (C.poly.prev (deg3Idx C r)))
    (htri_R : isTriEdge M.X C (deg3Idx C (cycNext (numIntervals_pos C) r))) :
    let ia := deg3Idx C r
    let ib := deg3Idx C (cycNext (numIntervals_pos C) r)
    let pPrev := C.poly.v (C.poly.prev ia)
    let pA := C.poly.v ia
    let pB := C.poly.v ib
    let pNext := C.poly.v (C.poly.next ib)
    let qA := qInt pPrev pA
    let qB := qInt pB pNext
    let ba := bdAlphaOut M.X C ia
    let bb := bdBetaIn M.X C ib
    let dm1 := ba + bb - Real.pi
    C.poly.next ia = ib ∧
    unitNbs M.X pA = {pPrev, pB, qA} ∧
    unitNbs M.X pB = {pA, pNext, qB} ∧
    qA ≠ qB ∧ dist pA qB ≠ 1 ∧ dist pB qA ≠ 1 ∧
    Real.pi / 3 ≤ ba ∧ Real.pi / 3 ≤ bb ∧ 0 ≤ dm1 ∧
    intervalTurn C r = -dm1 ∧
    C.poly.polyAngle ia = Real.pi / 3 + ba ∧
    C.poly.polyAngle ib = Real.pi / 3 + bb ∧
    (-dm1 ≤ Real.pi - C.poly.polyAngle ia ∧ Real.pi - C.poly.polyAngle ia ≤ Real.pi / 3) ∧
    (Real.pi - C.poly.polyAngle ia) + (Real.pi - C.poly.polyAngle ib) = Real.pi / 3 - dm1 := by
  classical
  set ia := deg3Idx C r
  set ib := deg3Idx C (cycNext (numIntervals_pos C) r)
  set pPrev := C.poly.v (C.poly.prev ia)
  set pA := C.poly.v ia
  set pB := C.poly.v ib
  set pNext := C.poly.v (C.poly.next ib)
  set qA := qInt pPrev pA
  set qB := qInt pB pNext
  set ba := bdAlphaOut M.X C ia
  set bb := bdBetaIn M.X C ib
  set dm1 := ba + bb - Real.pi
  have hnext : C.poly.next ia = ib := by
    have h1 := intVert_next C r 0
    rw [intVert_zero, show (0 : ℕ) + 1 = intLen C r by omega, intVert_last] at h1
    exact h1
  have hprev_b : C.poly.prev ib = ia := by rw [← hnext, C.poly.prev_next]
  have hdegA : (unitNbs M.X pA).card = 3 := deg3Idx_deg C r
  have hdegB : (unitNbs M.X pB).card = 3 := deg3Idx_deg C (cycNext (numIntervals_pos C) r)
  have hspA := bdFlank_spec M.hX C ia (M.deg_ge_three (C.mem_X _))
  have hspB := bdFlank_spec M.hX C ib (M.deg_ge_three (C.mem_X _))
  have hβA : bdBetaIn M.X C ia = Real.pi / 3 :=
    bdBetaIn_eq_pi_div_three_of_isTri M.hX C ia (M.deg_ge_three (C.mem_X _)) htri_L
  have hαB : bdAlphaOut M.X C ib = Real.pi / 3 :=
    bdAlphaOut_eq_pi_div_three_of_isTri M.hX C ib (M.deg_ge_three (C.mem_X _)) htri_R
  have hpolyA : C.poly.polyAngle ia = Real.pi / 3 + ba := by
    have := (bdDeg3_angle_eq M.hX C ia hdegA).2; linarith
  have hpolyB : C.poly.polyAngle ib = Real.pi / 3 + bb := by
    have := (bdDeg3_angle_eq M.hX C ib hdegB).2; linarith
  have hA2 : Real.pi ≤ ba + bb := by
    have := nonTriEdge_flank_sum_ge_pi M.hX C ia
      (M.deg_ge_three (C.mem_X _)) (M.deg_ge_three (C.mem_X _)) hnot_tri
    rwa [hnext] at this
  have hdm1_nn : 0 ≤ dm1 := by dsimp only [dm1]; linarith
  have hturn : intervalTurn C r = -dm1 := by
    unfold intervalTurn
    simp [hlen]
    dsimp only [dm1, ba, bb]; ring
  -- `qA ∈ unitNbs M.X pA`, `qB ∈ unitNbs M.X pB`:
  have hdpL : dist pPrev pA = 1 := by
    have := C.edge_dist_one (C.poly.prev ia); rwa [C.poly.next_prev] at this
  have hdAB : dist pA pB = 1 := by
    have := C.edge_dist_one ia; rwa [hnext] at this
  have hdpR : dist pB pNext = 1 := C.edge_dist_one ib
  have hqA_X : qA ∈ M.X := by unfold isTriEdge at htri_L; rwa [C.poly.next_prev] at htri_L
  have hqB_X : qB ∈ M.X := htri_R
  have hqA_d : dist pPrev qA = 1 ∧ dist pA qA = 1 := qInt_dists hdpL
  have hqB_d : dist pB qB = 1 ∧ dist pNext qB = 1 := qInt_dists hdpR
  have hqA_nb : qA ∈ unitNbs M.X pA := Finset.mem_filter.mpr ⟨hqA_X, hqA_d.2⟩
  have hqB_nb : qB ∈ unitNbs M.X pB := Finset.mem_filter.mpr ⟨hqB_X, hqB_d.1⟩
  have hpPrev_nb : pPrev ∈ unitNbs M.X pA := Finset.mem_filter.mpr ⟨C.mem_X _, by rwa [dist_comm]⟩
  have hpB_nb : pB ∈ unitNbs M.X pA := Finset.mem_filter.mpr ⟨C.mem_X _, hdAB⟩
  have hpA_nb : pA ∈ unitNbs M.X pB := Finset.mem_filter.mpr ⟨C.mem_X _, by rwa [dist_comm]⟩
  have hpNext_nb : pNext ∈ unitNbs M.X pB := Finset.mem_filter.mpr ⟨C.mem_X _, hdpR⟩
  -- Non-adjacency across non-triangular edge `(pA, pB)`:
  have hd_pA_qB : dist pA qB ≠ 1 := by
    intro hd1
    exact hnot_tri ((isTriEdge_iff_exists_common_nb C ia).mpr
      ⟨qB, hqB_X, hd1, by rw [hnext]; exact hqB_d.1⟩)
  have hd_pB_qA : dist pB qA ≠ 1 := by
    intro hd1
    exact hnot_tri ((isTriEdge_iff_exists_common_nb C ia).mpr
      ⟨qA, hqA_X, hqA_d.2, by rw [hnext]; exact hd1⟩)
  have hqA_ne_qB : qA ≠ qB := fun h => hd_pA_qB (h ▸ hqA_d.2)
  -- Distinctness of `{pPrev, pB, qA}` and `{pA, pNext, qB}`:
  have hpPrev_ne_pB : pPrev ≠ pB := fun h => by
    have := C.poly.v_inj h; rw [← hnext] at this; exact C.poly.prev_ne_next ia this
  have hqA_ne_pPrev : qA ≠ pPrev := fun h => by rw [h, dist_self] at hqA_d; norm_num at hqA_d
  have hqA_ne_pB : qA ≠ pB := fun h => by
    have hpe : C.poly.polyAngle ia = Real.pi / 3 := by
      unfold SimplePoly.polyAngle
      rw [hnext]; change ccwAngle (dirVec pA pB) (dirVec pA pPrev) = _
      rw [← h]; exact ccwAngle_qInt_right hdpL
    linarith [hspA.2.2.2.2.1, Real.pi_pos]
  have hpA_ne_pNext : pA ≠ pNext := fun h => by
    have := C.poly.v_inj h; rw [← hprev_b] at this; exact C.poly.prev_ne_next ib this
  have hqB_ne_pNext : qB ≠ pNext := fun h => by rw [h, dist_self] at hqB_d; norm_num at hqB_d
  have hqB_ne_pA : qB ≠ pA := fun h => by
    have hpe : C.poly.polyAngle ib = Real.pi / 3 := by
      unfold SimplePoly.polyAngle
      rw [hprev_b]; change ccwAngle (dirVec pB pNext) (dirVec pB pA) = _
      rw [← h]; exact ccwAngle_qInt_left hdpR
    linarith [hspB.2.2.2.2.2, Real.pi_pos]
  have hsubA : ({pPrev, pB, qA} : Finset Plane) ⊆ unitNbs M.X pA := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcardA : ({pPrev, pB, qA} : Finset Plane).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hqA_ne_pB.symm]
    · simp [hpPrev_ne_pB, hqA_ne_pPrev.symm]
  have hEqA : unitNbs M.X pA = {pPrev, pB, qA} :=
    (Finset.eq_of_subset_of_card_le hsubA (by rw [hcardA, hdegA])).symm
  have hsubB : ({pA, pNext, qB} : Finset Plane) ⊆ unitNbs M.X pB := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcardB : ({pA, pNext, qB} : Finset Plane).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hqB_ne_pNext.symm]
    · simp [hpA_ne_pNext, hqB_ne_pA.symm]
  have hEqB : unitNbs M.X pB = {pA, pNext, qB} :=
    (Finset.eq_of_subset_of_card_le hsubB (by rw [hcardB, hdegB])).symm
  refine ⟨hnext, hEqA, hEqB, hqA_ne_qB, hd_pA_qB, hd_pB_qA, hspA.2.2.2.2.1, hspB.2.2.2.2.2,
    hdm1_nn, hturn, hpolyA, hpolyB, ⟨?_, ?_⟩, ?_⟩
  · have := hspB.2.2.2.2.2; linarith
  · have := hspA.2.2.2.2.1; linarith
  · linarith

/-! ## Section 2: Tautological `lt_or_ge` Turn-Split Lemmas (`ZERO BBTree`) -/

/-- Universal tautological turn-bucket split (`lt_or_ge`): for ANY interval exterior turn `T`
(with `intervalTurn C r = base - T`) and ANY threshold `T_hi`:
- either `T < T_hi` (enters the tight-split `_lo` node with certified upper turn cap `T_hi`),
- or `T_hi ≤ T` (enters `_hiT` with guaranteed `intervalTurn C r ≤ base - T_hi`). -/
theorem taut_turn_split {turn base T T_hi : ℝ} (heq : turn ≤ base - T) :
    (T < T_hi) ∨ (T_hi ≤ T ∧ turn ≤ base - T_hi) := by
  rcases lt_or_ge T T_hi with hlt | hge
  · exact Or.inl hlt
  · exact Or.inr ⟨hge, by linarith⟩

/-- Concrete tenth-degree (`SCALE = 10`) tautological split: if `intervalTurn C r ≤ (600 - W_drop) * (π / 1800)`
with `T_ddeg := 1800 / π * T`, splitting at `T_hi_ddeg : Int` puts the interval either in
`T < T_hi_ddeg * (π / 1800)` or gives `intervalTurn C r ≤ (base_ddeg - T_hi_ddeg) * (π / 1800)`. -/
theorem taut_ddeg_split {turn T : ℝ} {base_ddeg T_hi_ddeg : Int}
    (hle : turn ≤ (base_ddeg : ℝ) * (Real.pi / 1800) - T) :
    (T < (T_hi_ddeg : ℝ) * (Real.pi / 1800)) ∨
    ((T_hi_ddeg : ℝ) * (Real.pi / 1800) ≤ T ∧
      turn ≤ ((base_ddeg - T_hi_ddeg : Int) : ℝ) * (Real.pi / 1800)) := by
  rcases lt_or_ge T ((T_hi_ddeg : ℝ) * (Real.pi / 1800)) with hlt | hge
  · exact Or.inl hlt
  · refine Or.inr ⟨hge, ?_⟩
    push_cast
    linarith

end Erdos1066.Lower19_72.OuterM1
