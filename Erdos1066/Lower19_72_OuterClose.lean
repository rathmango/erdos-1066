module

public import Erdos1066.Lower19_72_OuterWindow

@[expose] public section

/-!
# Geometric Right-Anchor Closures & `M1` Stepping on `OuterBoundary M.X`

Zero-`sorry`, zero-`native_decide` geometric bridge from the outer boundary `C : OuterBoundary M.X`
directly into ALL SIX right-anchor contradiction theorems of `DPRuleCheck` (`ra ∈ {0, 1, 2}` for
both `DP13` and `DP14` (`from_m1`))!
-/

namespace Erdos1066.Lower19_72.OuterClose

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPRun (insOpt)
open Erdos1066.Lower19_72.DPM1
open Erdos1066.Lower19_72.DPRuleCheck
open Erdos1066.Lower19_72.OuterDecomp
open Erdos1066.Lower19_72.OuterStripGeo
open Erdos1066.Lower19_72.OuterM1

/-! ## Helpers: Degree-3 Neighbor Decomposition & Length-1 Intervals -/

private lemma mem_insOpt_of_mem {o : Option Plane} {s : Finset Plane} {x : Plane} (h : x ∈ s) :
    x ∈ insOpt o s := by cases o <;> simp [insOpt, h]

lemma intLen_eq_one_next_eq {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hlen : intLen C r = 1) :
    C.poly.next (deg3Idx C r) = deg3Idx C (cycShift (numIntervals_pos C) r 1) := by
  have h1 := intVert_next C r 0
  rw [intVert_zero, show (0 : ℕ) + 1 = intLen C r by omega, intVert_last] at h1
  simpa [cycNext, cycShift] using h1

/-- At ANY degree-3 outer boundary vertex `i`, there is a unique third unit neighbor `w ∈ M.X`
distinct from `v (prev i)`, `v i`, and `v (next i)` with `unitNbs M.X (v i) = {v (prev i), v (next i), w}`. -/
theorem deg3_exists_unique_intNb {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (i : Fin C.poly.verts.length)
    (hdeg : (unitNbs M.X (C.poly.v i)).card = 3) :
    let pPrev := C.poly.v (C.poly.prev i)
    let p := C.poly.v i
    let pNext := C.poly.v (C.poly.next i)
    ∃ w ∈ M.X, w ≠ pPrev ∧ w ≠ p ∧ w ≠ pNext ∧ unitNbs M.X p = {pPrev, pNext, w} := by
  classical
  set pPrev := C.poly.v (C.poly.prev i)
  set p := C.poly.v i
  set pNext := C.poly.v (C.poly.next i)
  have hdp : dist pPrev p = 1 := by
    have := C.edge_dist_one (C.poly.prev i); rwa [C.poly.next_prev] at this
  have hdn : dist p pNext = 1 := C.edge_dist_one i
  have hpP_nb : pPrev ∈ unitNbs M.X p := Finset.mem_filter.mpr ⟨C.mem_X _, by rwa [dist_comm]⟩
  have hpN_nb : pNext ∈ unitNbs M.X p := Finset.mem_filter.mpr ⟨C.mem_X _, hdn⟩
  have hpP_ne_pN : pPrev ≠ pNext := fun h => (C.poly.prev_ne_next i) (C.poly.v_inj h)
  have hpN_in : pNext ∈ (unitNbs M.X p).erase pPrev := Finset.mem_erase.mpr ⟨hpP_ne_pN.symm, hpN_nb⟩
  have hc1 : (((unitNbs M.X p).erase pPrev).erase pNext).card = 1 := by
    rw [Finset.card_erase_of_mem hpN_in, Finset.card_erase_of_mem hpP_nb, hdeg]
  obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hc1
  have hw_mem : w ∈ ((unitNbs M.X p).erase pPrev).erase pNext := by rw [hw_eq]; simp
  obtain ⟨hw_ne_pN, hw_mem1⟩ := Finset.mem_erase.mp hw_mem
  obtain ⟨hw_ne_pP, hw_nb⟩ := Finset.mem_erase.mp hw_mem1
  obtain ⟨hwX, hdpw⟩ := Finset.mem_filter.mp hw_nb
  have hw_ne_p : w ≠ p := fun h => by rw [h, dist_self] at hdpw; norm_num at hdpw
  refine ⟨w, hwX, hw_ne_pP, hw_ne_p, hw_ne_pN, ?_⟩
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx
    by_cases h1 : x = pPrev
    · exact Or.inl h1
    · by_cases h2 : x = pNext
      · exact Or.inr (Or.inl h2)
      · right; right
        have : x ∈ ((unitNbs M.X p).erase pPrev).erase pNext :=
          Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hx⟩⟩
        rw [hw_eq, Finset.mem_singleton] at this; exact this
  · intro hx; rcases hx with rfl | rfl | rfl <;> assumption

/-- At a degree-3 outer boundary vertex `i`, if `(v i, v (next i))` is triangular with apex
`q = qInt (v i) (v (next i))`, then `unitNbs M.X (v i) = {v (prev i), v (next i), q}`. -/
theorem deg3_unitNbs_of_tri_out {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (i : Fin C.poly.verts.length)
    (hdeg : (unitNbs M.X (C.poly.v i)).card = 3)
    (htri : isTriEdge M.X C i) :
    let pPrev := C.poly.v (C.poly.prev i)
    let p := C.poly.v i
    let pNext := C.poly.v (C.poly.next i)
    let q := qInt p pNext
    q ≠ pPrev ∧ q ≠ p ∧ q ≠ pNext ∧ pPrev ≠ pNext ∧
    unitNbs M.X p = {pPrev, pNext, q} := by
  classical
  set pPrev := C.poly.v (C.poly.prev i)
  set p := C.poly.v i
  set pNext := C.poly.v (C.poly.next i)
  set q := qInt p pNext
  have hdp : dist pPrev p = 1 := by
    have := C.edge_dist_one (C.poly.prev i); rwa [C.poly.next_prev] at this
  have hdn : dist p pNext = 1 := C.edge_dist_one i
  have hqd : dist p q = 1 ∧ dist pNext q = 1 := qInt_dists hdn
  have hqX : q ∈ M.X := htri
  have hne_p : q ≠ p := fun h => by rw [h, dist_self] at hqd; norm_num at hqd
  have hne_pN : q ≠ pNext := fun h => by rw [h, dist_self] at hqd; norm_num at hqd
  have hpP_ne_pN : pPrev ≠ pNext := fun h => (C.poly.prev_ne_next i) (C.poly.v_inj h)
  have hne_pP : q ≠ pPrev := by
    intro h
    have hang := ccwAngle_qInt_left hdn
    have hpe : C.poly.polyAngle i = Real.pi / 3 := by
      unfold SimplePoly.polyAngle; change ccwAngle (dirVec p pNext) (dirVec p pPrev) = _
      rw [← h]; exact hang
    have hsp := bdFlank_spec M.hX C i (M.deg_ge_three (C.mem_X i))
    have heq := (bdDeg3_angle_eq M.hX C i hdeg).2
    linarith [hsp.2.2.2.2.1, hsp.2.2.2.2.2, Real.pi_pos]
  have hpP_nb : pPrev ∈ unitNbs M.X p := Finset.mem_filter.mpr ⟨C.mem_X _, by rwa [dist_comm]⟩
  have hpN_nb : pNext ∈ unitNbs M.X p := Finset.mem_filter.mpr ⟨C.mem_X _, hdn⟩
  have hq_nb : q ∈ unitNbs M.X p := Finset.mem_filter.mpr ⟨hqX, hqd.1⟩
  have hsub : ({pPrev, pNext, q} : Finset Plane) ⊆ unitNbs M.X p := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({pPrev, pNext, q} : Finset Plane).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne_pN.symm]
    · simp [hpP_ne_pN, hne_pP.symm]
  exact ⟨hne_pP, hne_p, hne_pN, hpP_ne_pN,
    (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hdeg])).symm⟩

/-- Symmetric version for an incoming triangular edge `(v (prev i), v i)` at a degree-3 vertex `i`. -/
theorem deg3_unitNbs_of_tri_in {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (i : Fin C.poly.verts.length)
    (hdeg : (unitNbs M.X (C.poly.v i)).card = 3)
    (htri : isTriEdge M.X C (C.poly.prev i)) :
    let pPrev := C.poly.v (C.poly.prev i)
    let p := C.poly.v i
    let pNext := C.poly.v (C.poly.next i)
    let q := qInt pPrev p
    q ≠ pPrev ∧ q ≠ p ∧ q ≠ pNext ∧ pPrev ≠ pNext ∧
    unitNbs M.X p = {pPrev, pNext, q} := by
  classical
  set pPrev := C.poly.v (C.poly.prev i)
  set p := C.poly.v i
  set pNext := C.poly.v (C.poly.next i)
  set q := qInt pPrev p
  have hdp : dist pPrev p = 1 := by
    have := C.edge_dist_one (C.poly.prev i); rwa [C.poly.next_prev] at this
  have hdn : dist p pNext = 1 := C.edge_dist_one i
  have hqd : dist pPrev q = 1 ∧ dist p q = 1 := qInt_dists hdp
  have hqX : q ∈ M.X := by unfold isTriEdge at htri; rwa [C.poly.next_prev] at htri
  have hne_pP : q ≠ pPrev := fun h => by rw [h, dist_self] at hqd; norm_num at hqd
  have hne_p : q ≠ p := fun h => by rw [h, dist_self] at hqd; norm_num at hqd
  have hpP_ne_pN : pPrev ≠ pNext := fun h => (C.poly.prev_ne_next i) (C.poly.v_inj h)
  have hne_pN : q ≠ pNext := by
    intro h
    have hang := ccwAngle_qInt_right hdp
    have hpe : C.poly.polyAngle i = Real.pi / 3 := by
      unfold SimplePoly.polyAngle; change ccwAngle (dirVec p pNext) (dirVec p pPrev) = _
      rw [← h]; exact hang
    have hsp := bdFlank_spec M.hX C i (M.deg_ge_three (C.mem_X i))
    have heq := (bdDeg3_angle_eq M.hX C i hdeg).2
    linarith [hsp.2.2.2.2.1, hsp.2.2.2.2.2, Real.pi_pos]
  have hpP_nb : pPrev ∈ unitNbs M.X p := Finset.mem_filter.mpr ⟨C.mem_X _, by rwa [dist_comm]⟩
  have hpN_nb : pNext ∈ unitNbs M.X p := Finset.mem_filter.mpr ⟨C.mem_X _, hdn⟩
  have hq_nb : q ∈ unitNbs M.X p := Finset.mem_filter.mpr ⟨hqX, hqd.2⟩
  have hsub : ({pPrev, pNext, q} : Finset Plane) ⊆ unitNbs M.X p := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({pPrev, pNext, q} : Finset Plane).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne_pN.symm]
    · simp [hpP_ne_pN, hne_pP.symm]
  exact ⟨hne_pP, hne_p, hne_pN, hpP_ne_pN,
    (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hdeg])).symm⟩

/-! ## Section 1: Geometric Right-Anchor Closures on `DP13` (`ra = 0, 1, 2`) -/

/-- Geometric right-anchor `ra = 0` (`none`) contradiction on `C : OuterBoundary M.X`. -/
theorem outer_closeRight13_none {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (rEnd : Fin (numIntervals C)) {F : Frontier M} {P : List DP13} {tL_last : Bool}
    (hpCur : F.pCur = C.poly.v (deg3Idx C rEnd))
    (htL : F.qCur.isSome = tL_last)
    (hpPrev_ch : C.poly.v (C.poly.prev (deg3Idx C rEnd)) ∈ F.charged)
    (hq_nb : ∀ q, F.qCur = some q → q ∈ unitNbs M.X F.pCur)
    (hcov_inner : ∀ x ∈ F.proc, x ≠ F.pCur → unitNbs M.X x ⊆ F.charged ∪ F.deferred)
    (hP : SoundPool13 F P)
    (hall : poolCloseRightAnchor13NonNeg P tL_last 0 = true) : False := by
  classical
  set iEnd := deg3Idx C rEnd
  set pPrev := C.poly.v (C.poly.prev iEnd)
  have hdeg3 : (unitNbs M.X F.pCur).card = 3 := by rw [hpCur]; exact deg3Idx_deg C rEnd
  have hpPrev_nb : pPrev ∈ unitNbs M.X F.pCur := by
    refine Finset.mem_filter.mpr ⟨C.mem_X _, ?_⟩
    rw [hpCur, dist_comm]
    have := C.edge_dist_one (C.poly.prev iEnd); rwa [C.poly.next_prev] at this
  let E_right : Finset Plane := unitNbs M.X F.pCur \ (F.charged ∪ F.deferred)
  have hE_only_p : ∀ v ∈ E_right, ∀ x ∈ F.proc, dist x v = 1 → x = F.pCur := by
    intro v hv x hx hdx
    by_contra hne
    have hv_nb : v ∈ unitNbs M.X x := Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).1, hdx⟩
    exact (Finset.mem_sdiff.mp hv).2 (hcov_inner x hx hne hv_nb)
  have hcov_end : ∀ x ∈ F.proc, unitNbs M.X x ⊆ F.charged ∪ F.deferred ∪ E_right := by
    intro x hx v hv
    by_cases hxp : x = F.pCur
    · subst hxp
      by_cases hcd : v ∈ F.charged ∪ F.deferred
      · exact Finset.mem_union_left _ hcd
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hv, hcd⟩)
    · exact Finset.mem_union_left _ (hcov_inner x hx hxp hv)
  have hE_card : E_right.card ≤ if tL_last then 1 else 2 := by
    cases hq : F.qCur with
    | none =>
      have htF : tL_last = false := by rw [← htL, hq]; rfl
      rw [htF]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hsub : E_right ⊆ (unitNbs M.X F.pCur).erase pPrev := by
        intro v hv
        obtain ⟨hnb, hnot⟩ := Finset.mem_sdiff.mp hv
        exact Finset.mem_erase.mpr ⟨fun h => hnot (Finset.mem_union_left _ (h ▸ hpPrev_ch)), hnb⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hpPrev_nb, hdeg3] at hc; exact hc
    | some qL =>
      have htT : tL_last = true := by rw [← htL, hq]; rfl
      rw [htT]; simp only [↓reduceIte]
      have hq_def : qL ∈ F.deferred := by
        unfold Frontier.deferred; rw [hq]; cases F.sCur <;> simp
      have hq_ne_pP : qL ≠ pPrev := fun h => (F.hq_sub qL hq).2.2 (h ▸ hpPrev_ch)
      have hsub : E_right ⊆ ((unitNbs M.X F.pCur).erase pPrev).erase qL := by
        intro v hv
        obtain ⟨hnb, hnot⟩ := Finset.mem_sdiff.mp hv
        exact Finset.mem_erase.mpr ⟨fun h => hnot (Finset.mem_union_right _ (h ▸ hq_def)),
          Finset.mem_erase.mpr ⟨fun h => hnot (Finset.mem_union_left _ (h ▸ hpPrev_ch)), hnb⟩⟩
      have hc := Finset.card_le_card hsub
      have hq_in : qL ∈ (unitNbs M.X F.pCur).erase pPrev := Finset.mem_erase.mpr ⟨hq_ne_pP, hq_nb qL hq⟩
      rw [Finset.card_erase_of_mem hq_in, Finset.card_erase_of_mem hpPrev_nb, hdeg3] at hc; exact hc
  exact hP.closeRightAnchorNone_contradiction E_right hE_only_p hE_card hcov_end htL hall

/-- Geometric right-anchor `ra = 0` (`none`) contradiction on `C : OuterBoundary M.X` with `F.preSet`. -/
theorem outer_closeRight13_none_preSet {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (rEnd : Fin (numIntervals C)) {F : Frontier M} {P : List DP13} {tL_last : Bool}
    (hpCur : F.pCur = C.poly.v (deg3Idx C rEnd))
    (htL : F.qCur.isSome = tL_last)
    (hpPrev_ch : C.poly.v (C.poly.prev (deg3Idx C rEnd)) ∈ F.charged)
    (hq_nb : ∀ q, F.qCur = some q → q ∈ unitNbs M.X F.pCur)
    (hpre_nb : F.preSet ⊆ unitNbs M.X F.pCur)
    (hcov_inner : ∀ x ∈ F.proc, x ≠ F.pCur → unitNbs M.X x ⊆ F.charged ∪ F.deferred ∪ F.preSet)
    (hP : SoundPool13 F P)
    (hall : poolCloseRightAnchor13NonNeg P tL_last 0 = true) : False := by
  classical
  set iEnd := deg3Idx C rEnd
  set pPrev := C.poly.v (C.poly.prev iEnd)
  have hdeg3 : (unitNbs M.X F.pCur).card = 3 := by rw [hpCur]; exact deg3Idx_deg C rEnd
  have hpPrev_nb : pPrev ∈ unitNbs M.X F.pCur := by
    refine Finset.mem_filter.mpr ⟨C.mem_X _, ?_⟩
    rw [hpCur, dist_comm]
    have := C.edge_dist_one (C.poly.prev iEnd); rwa [C.poly.next_prev] at this
  let E_right : Finset Plane := unitNbs M.X F.pCur \ (F.charged ∪ F.deferred)
  have hE_only_p : ∀ v ∈ E_right, ∀ x ∈ F.proc, dist x v = 1 → x = F.pCur ∨ v ∈ F.preSet := by
    intro v hv x hx hdx
    by_cases hne : x = F.pCur
    · exact Or.inl hne
    · right
      have hv_nb : v ∈ unitNbs M.X x := Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).1, hdx⟩
      rcases Finset.mem_union.mp (hcov_inner x hx hne hv_nb) with hcd | hpre
      · exact absurd hcd (Finset.mem_sdiff.mp hv).2
      · exact hpre
  have hcov_end : ∀ x ∈ F.proc, unitNbs M.X x ⊆ F.charged ∪ F.deferred ∪ E_right := by
    intro x hx v hv
    by_cases hxp : x = F.pCur
    · subst hxp
      by_cases hcd : v ∈ F.charged ∪ F.deferred
      · exact Finset.mem_union_left _ hcd
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hv, hcd⟩)
    · rcases Finset.mem_union.mp (hcov_inner x hx hxp hv) with hcd | hpre
      · exact Finset.mem_union_left _ hcd
      · by_cases hcd : v ∈ F.charged ∪ F.deferred
        · exact Finset.mem_union_left _ hcd
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hpre_nb hpre, hcd⟩)
  have hE_card : E_right.card ≤ if tL_last then 1 else 2 := by
    cases hq : F.qCur with
    | none =>
      have htF : tL_last = false := by rw [← htL, hq]; rfl
      rw [htF]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hsub : E_right ⊆ (unitNbs M.X F.pCur).erase pPrev := by
        intro v hv
        obtain ⟨hnb, hnot⟩ := Finset.mem_sdiff.mp hv
        exact Finset.mem_erase.mpr ⟨fun h => hnot (Finset.mem_union_left _ (h ▸ hpPrev_ch)), hnb⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hpPrev_nb, hdeg3] at hc; exact hc
    | some qL =>
      have htT : tL_last = true := by rw [← htL, hq]; rfl
      rw [htT]; simp only [↓reduceIte]
      have hq_def : qL ∈ F.deferred := by
        unfold Frontier.deferred; rw [hq]; cases F.sCur <;> simp
      have hq_ne_pP : qL ≠ pPrev := fun h => (F.hq_sub qL hq).2.2 (h ▸ hpPrev_ch)
      have hsub : E_right ⊆ ((unitNbs M.X F.pCur).erase pPrev).erase qL := by
        intro v hv
        obtain ⟨hnb, hnot⟩ := Finset.mem_sdiff.mp hv
        exact Finset.mem_erase.mpr ⟨fun h => hnot (Finset.mem_union_right _ (h ▸ hq_def)),
          Finset.mem_erase.mpr ⟨fun h => hnot (Finset.mem_union_left _ (h ▸ hpPrev_ch)), hnb⟩⟩
      have hc := Finset.card_le_card hsub
      have hq_in : qL ∈ (unitNbs M.X F.pCur).erase pPrev := Finset.mem_erase.mpr ⟨hq_ne_pP, hq_nb qL hq⟩
      rw [Finset.card_erase_of_mem hq_in, Finset.card_erase_of_mem hpPrev_nb, hdeg3] at hc; exact hc
  exact hP.closeRightAnchorNone_preSet_contradiction E_right hE_only_p hE_card hcov_end htL hall

/-- Geometric right-anchor `ra = 1` (`tri4`) contradiction on `C : OuterBoundary M.X`. -/
theorem outer_closeRight13_tri4 {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (rEnd : Fin (numIntervals C)) {F : Frontier M} {P : List DP13} {tL_last : Bool}
    (hpCur : F.pCur = C.poly.v (deg3Idx C rEnd))
    (htL : F.qCur.isSome = tL_last)
    (hpPrev_ch : C.poly.v (C.poly.prev (deg3Idx C rEnd)) ∈ F.charged)
    (htri_next : isTriEdge M.X C (deg3Idx C rEnd))
    (hdeg_next : (unitNbs M.X (C.poly.v (C.poly.next (deg3Idx C rEnd)))).card ≤ 4)
    (hprev_tri_of_tL : tL_last = true →
      isTriEdge M.X C (C.poly.prev (deg3Idx C rEnd)) ∧
      F.qCur = some (qInt (C.poly.v (C.poly.prev (deg3Idx C rEnd))) (C.poly.v (deg3Idx C rEnd))))
    (hpN_not_proc : C.poly.v (C.poly.next (deg3Idx C rEnd)) ∉ F.proc)
    (hpN_not_ch : C.poly.v (C.poly.next (deg3Idx C rEnd)) ∉ F.charged)
    (hpN_not_s : ∀ u, F.sCur = some u → C.poly.v (C.poly.next (deg3Idx C rEnd)) ≠ u)
    (hpN_only_p : ∀ x ∈ F.proc, dist x (C.poly.v (C.poly.next (deg3Idx C rEnd))) = 1 → x = F.pCur)
    (hqN_not_proc : qInt (C.poly.v (deg3Idx C rEnd)) (C.poly.v (C.poly.next (deg3Idx C rEnd))) ∉ F.proc)
    (hqN_free_of_false : tL_last = false →
      let qN := qInt (C.poly.v (deg3Idx C rEnd)) (C.poly.v (C.poly.next (deg3Idx C rEnd)))
      qN ∉ F.charged ∧ (∀ u, F.sCur = some u → qN ≠ u) ∧
      (∀ x ∈ F.proc, dist x qN = 1 → x = F.pCur))
    (hE_only_pN : ∀ v ∈ unitNbs M.X (C.poly.v (C.poly.next (deg3Idx C rEnd))) \
        {C.poly.v (deg3Idx C rEnd), qInt (C.poly.v (deg3Idx C rEnd)) (C.poly.v (C.poly.next (deg3Idx C rEnd)))},
        ∀ x ∈ insert (C.poly.v (C.poly.next (deg3Idx C rEnd))) F.proc,
          dist x v = 1 → x = C.poly.v (C.poly.next (deg3Idx C rEnd)))
    (hcov_inner : ∀ x ∈ F.proc, x ≠ F.pCur → unitNbs M.X x ⊆ F.charged ∪ F.deferred)
    (hP : SoundPool13 F P)
    (hall : poolCloseRightAnchor13NonNeg P tL_last 1 = true) : False := by
  classical
  set iEnd := deg3Idx C rEnd
  set pPrev := C.poly.v (C.poly.prev iEnd)
  set pLast := C.poly.v iEnd
  set pNext := C.poly.v (C.poly.next iEnd)
  set qNext := qInt pLast pNext
  have hdeg3 : (unitNbs M.X pLast).card = 3 := deg3Idx_deg C rEnd
  have htri_out := deg3_unitNbs_of_tri_out C iEnd hdeg3 htri_next
  have hqN_ne_pL : qNext ≠ pLast := htri_out.2.1
  have hqN_ne_pN : qNext ≠ pNext := htri_out.2.2.1
  have hnbs_pL : unitNbs M.X pLast = {pPrev, pNext, qNext} := htri_out.2.2.2.2
  have hmerge_eq : tL_last = true → F.qCur = some qNext := by
    intro ht
    obtain ⟨htri_prev, hqF⟩ := hprev_tri_of_tL ht
    have hsh := (tri_deg3_shared_apex M.hX C iEnd hdeg3 htri_prev htri_next).1
    rw [hqF, hsh]
  have hqOld_not_pN : ∀ q, F.qCur = some q → q ≠ pNext := by
    intro q hq
    have ht : tL_last = true := by rw [← htL, hq]; rfl
    have heq := Option.some.inj (hq.symm.trans (hmerge_eq ht))
    exact heq ▸ hqN_ne_pN
  let E_pN : Finset Plane := unitNbs M.X pNext \ {pLast, qNext}
  have hdn : dist pLast pNext = 1 := C.edge_dist_one iEnd
  have hqd : dist pLast qNext = 1 ∧ dist pNext qNext = 1 := qInt_dists hdn
  have hpL_nbN : pLast ∈ unitNbs M.X pNext := Finset.mem_filter.mpr ⟨C.mem_X iEnd, by rwa [dist_comm]⟩
  have hqN_nbN : qNext ∈ unitNbs M.X pNext := Finset.mem_filter.mpr ⟨htri_next, hqd.2⟩
  have hE_card : E_pN.card ≤ 2 := by
    have hsub : E_pN ⊆ ((unitNbs M.X pNext).erase pLast).erase qNext := by
      intro v hv; obtain ⟨hnb, hnot⟩ := Finset.mem_sdiff.mp hv
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact Finset.mem_erase.mpr ⟨hnot.2, Finset.mem_erase.mpr ⟨hnot.1, hnb⟩⟩
    have hc := Finset.card_le_card hsub
    have hq_in : qNext ∈ (unitNbs M.X pNext).erase pLast := Finset.mem_erase.mpr ⟨hqN_ne_pL, hqN_nbN⟩
    rw [Finset.card_erase_of_mem hq_in, Finset.card_erase_of_mem hpL_nbN] at hc
    omega
  have hcov_pN : unitNbs M.X pNext ⊆ insert F.pCur (insert qNext E_pN) := by
    intro v hv
    by_cases hvp : v = pLast
    · rw [hpCur, hvp]; exact Finset.mem_insert_self _ _
    · by_cases hvq : v = qNext
      · exact Finset.mem_insert_of_mem (by simp [hvq])
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hv, by simp [hvp, hvq]⟩))
  have hcov_proc : ∀ x ∈ F.proc, unitNbs M.X x ⊆ F.charged ∪ F.deferred ∪ {pNext, qNext} := by
    intro x hx v hv
    by_cases hxp : x = F.pCur
    · rw [hxp, hpCur, hnbs_pL] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hpPrev_ch)
      · exact Finset.mem_union_right _ (by simp)
      · exact Finset.mem_union_right _ (by simp)
    · exact Finset.mem_union_left _ (hcov_inner x hx hxp hv)
  exact hP.closeRightAnchorTri4_contradiction pNext qNext E_pN
    (C.mem_X _) hpN_not_proc hpN_not_ch hpN_not_s hpN_only_p
    hE_card hE_only_pN htL hmerge_eq hqOld_not_pN
    ⟨htri_next, by rw [Finset.mem_insert]; push Not; exact ⟨hqN_ne_pN, hqN_not_proc⟩,
      hpCur ▸ hqN_ne_pL, hqN_free_of_false⟩
    hcov_pN hcov_proc hall

/-- Geometric right-anchor `ra = 2` (`m1`) contradiction on `C : OuterBoundary M.X`. -/
theorem outer_closeRight13_m1 {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (rEnd : Fin (numIntervals C)) {F : Frontier M} {P : List DP13} {tL_last : Bool}
    (hpCur : F.pCur = C.poly.v (deg3Idx C rEnd))
    (htL : F.qCur.isSome = tL_last)
    (hpPrev_ch : C.poly.v (C.poly.prev (deg3Idx C rEnd)) ∈ F.charged)
    (hnext_m1 : intLen C rEnd = 1)
    (hnot_tri_next : ¬ isTriEdge M.X C (deg3Idx C rEnd))
    (hprev_tri_of_tL : tL_last = true →
      isTriEdge M.X C (C.poly.prev (deg3Idx C rEnd)) ∧
      F.qCur = some (qInt (C.poly.v (C.poly.prev (deg3Idx C rEnd))) (C.poly.v (deg3Idx C rEnd))))
    (hpN_not_proc : C.poly.v (C.poly.next (deg3Idx C rEnd)) ∉ F.proc)
    (hpN_not_ch : C.poly.v (C.poly.next (deg3Idx C rEnd)) ∉ F.charged)
    (hpN_not_s : ∀ u, F.sCur = some u → C.poly.v (C.poly.next (deg3Idx C rEnd)) ≠ u)
    (hpN_only_p : ∀ x ∈ F.proc, dist x (C.poly.v (C.poly.next (deg3Idx C rEnd))) = 1 → x = F.pCur)
    (hE_only_pN : ∀ v ∈ unitNbs M.X (C.poly.v (C.poly.next (deg3Idx C rEnd))) \ {C.poly.v (deg3Idx C rEnd)},
        ∀ x ∈ insert (C.poly.v (C.poly.next (deg3Idx C rEnd))) F.proc,
          dist x v = 1 → x = C.poly.v (C.poly.next (deg3Idx C rEnd)))
    (hcov_inner : ∀ x ∈ F.proc, x ≠ F.pCur → unitNbs M.X x ⊆ F.charged ∪ F.deferred)
    (hP : SoundPool13 F P)
    (hall : poolCloseRightAnchor13NonNeg P tL_last 2 = true) : False := by
  classical
  set iEnd := deg3Idx C rEnd
  set pPrev := C.poly.v (C.poly.prev iEnd)
  set pLast := C.poly.v iEnd
  set pNext := C.poly.v (C.poly.next iEnd)
  have hdegA : (unitNbs M.X pLast).card = 3 := deg3Idx_deg C rEnd
  have hnext_eq : C.poly.next iEnd = deg3Idx C (cycShift (numIntervals_pos C) rEnd 1) :=
    intLen_eq_one_next_eq C rEnd hnext_m1
  have hdegN : (unitNbs M.X pNext).card = 3 := by
    change (unitNbs M.X (C.poly.v (C.poly.next iEnd))).card = 3
    rw [hnext_eq]; exact deg3Idx_deg C _
  have hdn : dist pLast pNext = 1 := C.edge_dist_one iEnd
  have hpP_nb : pPrev ∈ unitNbs M.X pLast := Finset.mem_filter.mpr ⟨C.mem_X _, by
    rw [dist_comm]; have := C.edge_dist_one (C.poly.prev iEnd); rwa [C.poly.next_prev] at this⟩
  have hpN_nb : pNext ∈ unitNbs M.X pLast := Finset.mem_filter.mpr ⟨C.mem_X _, hdn⟩
  have hpP_ne_pN : pPrev ≠ pNext := fun h => (C.poly.prev_ne_next iEnd) (C.poly.v_inj h)
  let E_cur : Finset Plane := unitNbs M.X pLast \ (F.charged ∪ F.deferred ∪ {pNext})
  have hEcur_sub : E_cur ⊆ M.X := fun v hv => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).1
  have hEcur_not_p : F.pCur ∉ E_cur := fun h =>
    (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ (Finset.mem_union_right _
      (by unfold Frontier.deferred; cases F.sCur <;> cases F.qCur <;> simp)))
  have hEcur_not_q : ∀ q, F.qCur = some q → q ∉ E_cur := fun q hq h =>
    (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ (Finset.mem_union_right _
      (by unfold Frontier.deferred; rw [hq]; cases F.sCur <;> simp)))
  have hEcur_only_p : ∀ v ∈ E_cur, ∀ x ∈ F.proc, dist x v = 1 → x = F.pCur := by
    intro v hv x hx hdx
    by_contra hne
    have hv_nb : v ∈ unitNbs M.X x := Finset.mem_filter.mpr ⟨hEcur_sub hv, hdx⟩
    exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_left _ (hcov_inner x hx hne hv_nb))
  have hEcur_card : E_cur.card ≤ if tL_last then 0 else 1 := by
    cases hq : F.qCur with
    | none =>
      have htF : tL_last = false := by rw [← htL, hq]; rfl
      rw [htF]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hsub : E_cur ⊆ ((unitNbs M.X pLast).erase pPrev).erase pNext := by
        intro v hv; obtain ⟨hnb, hnot⟩ := Finset.mem_sdiff.mp hv
        exact Finset.mem_erase.mpr ⟨fun h => hnot (Finset.mem_union_right _ (by simp [h])),
          Finset.mem_erase.mpr ⟨fun h => hnot (Finset.mem_union_left _ (Finset.mem_union_left _ (h ▸ hpPrev_ch))), hnb⟩⟩
      have hc := Finset.card_le_card hsub
      have hpN_in : pNext ∈ (unitNbs M.X pLast).erase pPrev := Finset.mem_erase.mpr ⟨hpP_ne_pN.symm, hpN_nb⟩
      rw [Finset.card_erase_of_mem hpN_in, Finset.card_erase_of_mem hpP_nb, hdegA] at hc; exact hc
    | some qL =>
      have htT : tL_last = true := by rw [← htL, hq]; rfl
      rw [htT]; simp only [↓reduceIte]
      obtain ⟨htri_prev, hqF⟩ := hprev_tri_of_tL htT
      have hqEq : qL = qInt pPrev pLast := Option.some.inj (hq.symm.trans hqF)
      have hnbs_pL : unitNbs M.X pLast = {pPrev, pNext, qInt pPrev pLast} :=
        (deg3_unitNbs_of_tri_in C iEnd hdegA htri_prev).2.2.2.2
      have hq_def : qL ∈ F.deferred := by unfold Frontier.deferred; rw [hq]; cases F.sCur <;> simp
      have hemp : E_cur = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv; obtain ⟨hnb, hnot⟩ := Finset.mem_sdiff.mp hv
        rw [hnbs_pL] at hnb; simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
        rcases hnb with rfl | rfl | rfl
        · exact hnot (Finset.mem_union_left _ (Finset.mem_union_left _ hpPrev_ch))
        · exact hnot (Finset.mem_union_right _ (by simp))
        · exact hnot (Finset.mem_union_left _ (Finset.mem_union_right _ (hqEq ▸ hq_def)))
      rw [hemp]; simp
  have hpN_not_Ecur : pNext ∉ E_cur := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ (by simp))
  have hqOld_info : ∀ q, F.qCur = some q → q ≠ pNext ∧ dist pNext q ≠ 1 := by
    intro q hq
    have htT : tL_last = true := by rw [← htL, hq]; rfl
    obtain ⟨htri_prev, hqF⟩ := hprev_tri_of_tL htT
    have hqEq : q = qInt pPrev pLast := Option.some.inj (hq.symm.trans hqF)
    have hq_ne_pN : qInt pPrev pLast ≠ pNext := (deg3_unitNbs_of_tri_in C iEnd hdegA htri_prev).2.2.1
    refine ⟨hqEq ▸ hq_ne_pN, fun hd1 => ?_⟩
    have hdp : dist pPrev pLast = 1 := by
      have := C.edge_dist_one (C.poly.prev iEnd); rwa [C.poly.next_prev] at this
    have hqX : q ∈ M.X := by rw [hqEq]; unfold isTriEdge at htri_prev; rwa [C.poly.next_prev] at htri_prev
    have hq_dL : dist pLast q = 1 := by rw [hqEq]; exact (qInt_dists hdp).2
    exact hnot_tri_next ((isTriEdge_iff_exists_common_nb C iEnd).mpr ⟨q, hqX, hq_dL, hd1⟩)
  let E_pN : Finset Plane := unitNbs M.X pNext \ {pLast}
  have hpL_nbN : pLast ∈ unitNbs M.X pNext := Finset.mem_filter.mpr ⟨C.mem_X iEnd, by rwa [dist_comm]⟩
  have hE_card : E_pN.card ≤ 2 := by
    have hsub : E_pN ⊆ (unitNbs M.X pNext).erase pLast := by
      intro v hv; obtain ⟨hnb, hnot⟩ := Finset.mem_sdiff.mp hv
      exact Finset.mem_erase.mpr ⟨by simpa using hnot, hnb⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hpL_nbN, hdegN] at hc; exact hc
  have hcov_pN : unitNbs M.X pNext ⊆ insert F.pCur E_pN := by
    intro v hv; rw [hpCur]
    by_cases hvp : v = pLast
    · simp [hvp]
    · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hv, by simpa using hvp⟩)
  have hcov_proc : ∀ x ∈ F.proc, unitNbs M.X x ⊆ F.charged ∪ F.deferred ∪ E_cur ∪ {pNext} := by
    intro x hx v hv
    by_cases hxp : x = F.pCur
    · rw [hxp, hpCur] at hv
      by_cases hmem : v ∈ F.charged ∪ F.deferred ∪ {pNext}
      · simp only [Finset.mem_union] at hmem ⊢
        rcases hmem with (hc | hd) | hp
        · left; left; left; exact hc
        · left; left; right; exact hd
        · right; exact hp
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hv, hmem⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hcov_inner x hx hxp hv))
  exact hP.closeRightAnchorM1_contradiction E_cur pNext E_pN
    hEcur_sub hEcur_not_p hEcur_not_q hEcur_only_p hEcur_card
    (C.mem_X _) hpN_not_proc hpN_not_ch hpN_not_s hpN_not_Ecur hpN_only_p
    htL (fun q hq => (hqOld_info q hq).1) (fun q hq => (hqOld_info q hq).2)
    hE_card hE_only_pN hcov_pN hcov_proc hall

/-! ## Section 2: Geometric Right-Anchor Closures on `DP14` (`from_m1`, `ra = 0, 1, 2`) -/

/-- Geometric right-anchor `ra = 0` (`none`) contradiction after `M1` on `C : OuterBoundary M.X`. -/
theorem outer_closeRight14_none {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (rM1 : Fin (numIntervals C)) (hm1 : intLen C rM1 = 1)
    {F : M1OutFrontier M} {P : List DP14}
    (hpCur : F.pCur = C.poly.v (deg3Idx C (cycShift (numIntervals_pos C) rM1 1)))
    (hpA_ch : C.poly.v (deg3Idx C rM1) ∈ F.charged)
    (hwB_not_proc : ∀ wB ∈ unitNbs M.X F.pCur, wB ≠ C.poly.v (deg3Idx C rM1) →
      wB ≠ C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) rM1 1))) →
      wB ∉ F.proc ∧ (∀ x ∈ F.proc, dist x wB = 1 → x = F.pCur ∨ F.qLeft = some x ∨ wB ∈ F.preSet))
    (hpN_only : ∀ x ∈ F.proc,
      dist x (C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) rM1 1)))) = 1 →
      x = F.pCur ∨ C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) rM1 1))) ∈ F.preSet)
    (hcov_inner : ∀ x ∈ F.proc, x ≠ F.pCur →
      unitNbs M.X x ⊆ insert F.pCur (insOpt F.qLeft F.charged) ∪ unitNbs M.X F.pCur)
    (hP : SoundPoolM1Out F P)
    (hall : poolCloseRightAnchor14NonNeg P 0 = true) : False := by
  classical
  set rB := cycShift (numIntervals_pos C) rM1 1
  set iA := deg3Idx C rM1
  set iB := deg3Idx C rB
  set pA := C.poly.v iA
  set pB := C.poly.v iB
  set pNext := C.poly.v (C.poly.next iB)
  have hprev_eq : C.poly.prev iB = iA := by
    dsimp only [iB, rB, iA]; rw [← intLen_eq_one_next_eq C rM1 hm1, C.poly.prev_next]
  obtain ⟨wB, hwBX, hwB_ne_pA, _, hwB_ne_pN, hwB_nbs⟩ := deg3_exists_unique_intNb C iB (deg3Idx_deg C rB)
  rw [hprev_eq] at hwB_ne_pA hwB_nbs
  have hwB_in : wB ∈ unitNbs M.X F.pCur := by rw [hpCur, hwB_nbs]; simp
  obtain ⟨hwB_not_proc', hwB_only'⟩ := hwB_not_proc wB hwB_in hwB_ne_pA hwB_ne_pN
  have hcov_proc : ∀ x ∈ F.proc, unitNbs M.X x ⊆ insert F.pCur (insert wB (insert pNext (insOpt F.qLeft F.charged))) := by
    intro x hx v hv
    by_cases hxp : x = F.pCur
    · rw [hxp, hpCur, hwB_nbs] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mem_insOpt_of_mem hpA_ch)))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · have h1 := hcov_inner x hx hxp hv
      rcases Finset.mem_union.mp h1 with hL | hR
      · rcases Finset.mem_insert.mp hL with rfl | hch
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hch))
      · rw [hpCur, hwB_nbs] at hR; simp only [Finset.mem_insert, Finset.mem_singleton] at hR
        rcases hR with rfl | rfl | rfl
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mem_insOpt_of_mem hpA_ch)))
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  exact SoundPoolM1Out.closeRightAnchor14_none_contradiction wB pNext hwBX hwB_not_proc' hwB_only' hpN_only hcov_proc hP hall

/-- Geometric right-anchor `ra = 1` (`tri4`) contradiction after `M1` on `C : OuterBoundary M.X`. -/
theorem outer_closeRight14_tri4 {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (rM1 : Fin (numIntervals C)) (hm1 : intLen C rM1 = 1)
    {F : M1OutFrontier M} {P : List DP14}
    (hpCur : F.pCur = C.poly.v (deg3Idx C (cycShift (numIntervals_pos C) rM1 1)))
    (hpA_ch : C.poly.v (deg3Idx C rM1) ∈ F.charged)
    (htri_next : isTriEdge M.X C (deg3Idx C (cycShift (numIntervals_pos C) rM1 1)))
    (hdeg_next : (unitNbs M.X (C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) rM1 1))))).card ≤ 4)
    (hpN_not_proc : C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) rM1 1))) ∉ F.proc)
    (hpN_only_p : ∀ x ∈ F.proc,
      dist x (C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) rM1 1)))) = 1 → x = F.pCur)
    (hqN_not_proc : qInt (C.poly.v (deg3Idx C (cycShift (numIntervals_pos C) rM1 1)))
      (C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) rM1 1)))) ∉ F.proc)
    (hqN_only : ∀ x ∈ F.proc,
      dist x (qInt (C.poly.v (deg3Idx C (cycShift (numIntervals_pos C) rM1 1)))
        (C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) rM1 1))))) = 1 →
      x = F.pCur ∨ F.qLeft = some x)
    (hcov_inner : ∀ x ∈ F.proc, x ≠ F.pCur →
      unitNbs M.X x ⊆ insert F.pCur (insOpt F.qLeft F.charged) ∪ unitNbs M.X F.pCur)
    (hP : SoundPoolM1Out F P)
    (hall : poolCloseRightAnchor14NonNeg P 1 = true) : False := by
  classical
  set rB := cycShift (numIntervals_pos C) rM1 1
  set iA := deg3Idx C rM1
  set iB := deg3Idx C rB
  set pA := C.poly.v iA
  set pB := C.poly.v iB
  set pNext := C.poly.v (C.poly.next iB)
  set qNext := qInt pB pNext
  have hdegB : (unitNbs M.X pB).card = 3 := deg3Idx_deg C rB
  have hprev_eq : C.poly.prev iB = iA := by
    dsimp only [iB, rB, iA]; rw [← intLen_eq_one_next_eq C rM1 hm1, C.poly.prev_next]
  have htri_out := deg3_unitNbs_of_tri_out C iB hdegB htri_next
  have hqN_ne_pB : qNext ≠ pB := htri_out.2.1
  have hqN_ne_pN : qNext ≠ pNext := htri_out.2.2.1
  have hnbs_pB : unitNbs M.X pB = {pA, pNext, qNext} := by
    have h := htri_out.2.2.2.2; rwa [hprev_eq] at h
  let E_ext : Finset Plane := unitNbs M.X pNext \ {pB, qNext}
  have hdn : dist pB pNext = 1 := C.edge_dist_one iB
  have hqd : dist pB qNext = 1 ∧ dist pNext qNext = 1 := qInt_dists hdn
  have hpB_nbN : pB ∈ unitNbs M.X pNext := Finset.mem_filter.mpr ⟨C.mem_X iB, by rwa [dist_comm]⟩
  have hqN_nbN : qNext ∈ unitNbs M.X pNext := Finset.mem_filter.mpr ⟨htri_next, hqd.2⟩
  have hE_card : E_ext.card ≤ 2 := by
    have hsub : E_ext ⊆ ((unitNbs M.X pNext).erase pB).erase qNext := by
      intro v hv; obtain ⟨hnb, hnot⟩ := Finset.mem_sdiff.mp hv
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact Finset.mem_erase.mpr ⟨hnot.2, Finset.mem_erase.mpr ⟨hnot.1, hnb⟩⟩
    have hc := Finset.card_le_card hsub
    have hq_in : qNext ∈ (unitNbs M.X pNext).erase pB := Finset.mem_erase.mpr ⟨hqN_ne_pB, hqN_nbN⟩
    rw [Finset.card_erase_of_mem hq_in, Finset.card_erase_of_mem hpB_nbN] at hc
    omega
  have hcov_pN : unitNbs M.X pNext ⊆ insert F.pCur (insert qNext E_ext) := by
    intro v hv; rw [hpCur]
    by_cases hvp : v = pB
    · simp [hvp]
    · by_cases hvq : v = qNext
      · exact Finset.mem_insert_of_mem (by simp [hvq])
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hv, by simp [hvp, hvq]⟩))
  have hcov_proc : ∀ x ∈ F.proc, unitNbs M.X x ⊆ insert F.pCur (insert pNext (insert qNext (insOpt F.qLeft F.charged))) := by
    intro x hx v hv
    by_cases hxp : x = F.pCur
    · rw [hxp, hpCur, hnbs_pB] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mem_insOpt_of_mem hpA_ch)))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    · have h1 := hcov_inner x hx hxp hv
      rcases Finset.mem_union.mp h1 with hL | hR
      · rcases Finset.mem_insert.mp hL with rfl | hch
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hch))
      · rw [hpCur, hnbs_pB] at hR; simp only [Finset.mem_insert, Finset.mem_singleton] at hR
        rcases hR with rfl | rfl | rfl
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mem_insOpt_of_mem hpA_ch)))
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hallM1 : poolCloseRightM1NonNeg P = true := by
    simpa [poolCloseRightAnchor14NonNeg, poolCloseRightM1NonNeg, closeRightAnchor14] using hall
  exact SoundPoolM1Out.closeRightM1_contradiction pNext qNext E_ext (C.mem_X _) hpN_not_proc hpN_only_p
    hqN_not_proc hqN_ne_pN hqN_only hE_card hcov_pN hcov_proc hP hallM1

/-- Geometric right-anchor `ra = 2` (`m1`) contradiction after `M1` on `C : OuterBoundary M.X`. -/
theorem outer_closeRight14_m1 {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (rM1 : Fin (numIntervals C)) (hm1 : intLen C rM1 = 1)
    (hnext_m1 : intLen C (cycShift (numIntervals_pos C) rM1 1) = 1)
    {F : M1OutFrontier M} {P : List DP14}
    (hpCur : F.pCur = C.poly.v (deg3Idx C (cycShift (numIntervals_pos C) rM1 1)))
    (hpA_ch : C.poly.v (deg3Idx C rM1) ∈ F.charged)
    (hwB_not_proc : ∀ wB ∈ unitNbs M.X F.pCur, wB ≠ C.poly.v (deg3Idx C rM1) →
      wB ≠ C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) rM1 1))) →
      wB ∉ F.proc ∧ (∀ x ∈ F.proc, dist x wB = 1 → x = F.pCur ∨ F.qLeft = some x ∨ wB ∈ F.preSet))
    (hpN_not_proc : C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) rM1 1))) ∉ F.proc)
    (hpN_not_ch : C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) rM1 1))) ∉ insOpt F.qLeft F.charged)
    (hpN_only_p : ∀ x ∈ F.proc,
      dist x (C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) rM1 1)))) = 1 → x = F.pCur)
    (hE_only_pN : ∀ v ∈ unitNbs M.X (C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) rM1 1)))) \ {F.pCur},
      ∀ x ∈ insert (C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) rM1 1)))) F.proc,
        dist x v = 1 → x = C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) rM1 1))))
    (hcov_inner : ∀ x ∈ F.proc, x ≠ F.pCur →
      unitNbs M.X x ⊆ insert F.pCur (insOpt F.qLeft F.charged) ∪ unitNbs M.X F.pCur)
    (hP : SoundPoolM1Out F P)
    (hall : poolCloseRightAnchor14NonNeg P 2 = true) : False := by
  classical
  set rB := cycShift (numIntervals_pos C) rM1 1
  set iA := deg3Idx C rM1
  set iB := deg3Idx C rB
  set pA := C.poly.v iA
  set pB := C.poly.v iB
  set pNext := C.poly.v (C.poly.next iB)
  have hprev_eq : C.poly.prev iB = iA := by
    dsimp only [iB, rB, iA]; rw [← intLen_eq_one_next_eq C rM1 hm1, C.poly.prev_next]
  have hdegN : (unitNbs M.X pNext).card = 3 := by
    change (unitNbs M.X (C.poly.v (C.poly.next iB))).card = 3
    rw [intLen_eq_one_next_eq C rB hnext_m1]; exact deg3Idx_deg C _
  obtain ⟨wB, hwBX, hwB_ne_pA, _, hwB_ne_pN, hwB_nbs⟩ := deg3_exists_unique_intNb C iB (deg3Idx_deg C rB)
  rw [hprev_eq] at hwB_ne_pA hwB_nbs
  have hwB_in : wB ∈ unitNbs M.X F.pCur := by rw [hpCur, hwB_nbs]; simp
  obtain ⟨hwB_not_proc', hwB_only'⟩ := hwB_not_proc wB hwB_in hwB_ne_pA hwB_ne_pN
  let E_pN : Finset Plane := unitNbs M.X pNext \ {F.pCur}
  have hpB_nbN : F.pCur ∈ unitNbs M.X pNext := by
    rw [hpCur]; exact Finset.mem_filter.mpr ⟨C.mem_X iB, by rw [dist_comm]; exact C.edge_dist_one iB⟩
  have hE_card : E_pN.card ≤ 2 := by
    have hsub : E_pN ⊆ (unitNbs M.X pNext).erase F.pCur := by
      intro v hv; obtain ⟨hnb, hnot⟩ := Finset.mem_sdiff.mp hv
      exact Finset.mem_erase.mpr ⟨by simpa using hnot, hnb⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hpB_nbN, hdegN] at hc; exact hc
  have hcov_pN : unitNbs M.X pNext ⊆ insert F.pCur E_pN := by
    intro v hv
    by_cases hvp : v = F.pCur
    · simp [hvp]
    · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hv, by simpa using hvp⟩)
  have hcov_proc : ∀ x ∈ F.proc, unitNbs M.X x ⊆ insert F.pCur (insert wB (insert pNext (insOpt F.qLeft F.charged))) := by
    intro x hx v hv
    by_cases hxp : x = F.pCur
    · rw [hxp, hpCur, hwB_nbs] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mem_insOpt_of_mem hpA_ch)))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · have h1 := hcov_inner x hx hxp hv
      rcases Finset.mem_union.mp h1 with hL | hR
      · rcases Finset.mem_insert.mp hL with rfl | hch
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hch))
      · rw [hpCur, hwB_nbs] at hR; simp only [Finset.mem_insert, Finset.mem_singleton] at hR
        rcases hR with rfl | rfl | rfl
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mem_insOpt_of_mem hpA_ch)))
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  exact SoundPoolM1Out.closeRightAnchor14_m1_contradiction wB pNext E_pN hwBX hwB_not_proc' hwB_only'
    (C.mem_X _) hpN_not_proc hpN_not_ch hwB_ne_pN.symm hpN_only_p
    hE_card hE_only_pN hcov_pN hcov_proc hP hall

end Erdos1066.Lower19_72.OuterClose
