module

public import Erdos1066.Lower19_72_OuterV10Geom
public import Erdos1066.Lower19_72_OuterClassifyBase

@[expose] public section

/-!
# Exact column classification and weighted free-pair credits

Column `j` is centered at `ivQ C r j`; its upper set is `apexUpper C r (j - 1)`.
All geometric statements below restrict to positive, interior column indices.

Free pairs two columns apart have overlapping three-vertex windows. Their half-weighted
credits can be added, but their full arccosine credits cannot be added by disjointness.
The distinction between the spacing-two and spacing-three bounds is explicit here.

## Scope audit

This module proves the geometric classification, the two singleton transition restrictions,
shared-neighbor equivalence, free-pair and flank witnesses from explicit geometric states,
prefix separation before the first column, and the corrected weighted credit calculus.
The all-two-column telescoping theorem counts every absent merge, with no spacing restriction.

The full Python-exact executor is still open. In particular this file does not construct:
* exact first-column DP initialization with reserved open upper flanks;
* the `te = 2` versus `te = 3`, starred `1L`, `2!`, and `2!!` geometric transition alternatives;
* an exact `MergedTColData` trajectory or a Python state-key recurrence for all five states;
* the identification of the full Python `rdef` counter with the proved geometric credits,
  including `1X` chains and non-starred `2-1L-2` transitions;
* the `age`, `nc`, `l1s`, and busy-flank flag invariants or cross-junction/M1 edge accounting
  from the half-weighted flank amounts;
* the requested exact `WinInv2` executors or single-interval refutation.

`v10Params` is the open-flank parameter constructor, not a proof of its geometric validity.
`merged_far_firstProc` takes the processed-set equality explicitly; it is not the missing
exact first-column initializer. Flank witnesses below use actual column states and merge
facts; no unproved Python flag-to-geometry implication is assumed.
-/

namespace Erdos1066.Lower19_72.OuterV10Exact

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.OuterWindowChord
open Erdos1066.Lower19_72.OuterExactOffset
open Erdos1066.Lower19_72.GeomBook
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.OuterChord
open Erdos1066.Lower19_72.OuterDecomp
open Erdos1066.Lower19_72.OuterInterval
open Erdos1066.Lower19_72.OuterCleanRun
open Erdos1066.Lower19_72.OuterColGeo
open Erdos1066.Lower19_72.OuterStripGeo
open Erdos1066.Lower19_72.OuterTurnBridge
open Erdos1066.Lower19_72.OuterPentagonCredits
open Erdos1066.Lower19_72.OuterCrossJunc
open Erdos1066.Lower19_72.OuterClassifyBase
open Erdos1066.Lower19_72.OuterMergedT
open Erdos1066.Lower19_72.OuterV10Geom
open Erdos1066.Lower19_72.CertCheck
open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.OuterChordWindow
open Erdos1066.Lower19_72.DPBridge
open Erdos1066.Lower19_72.DPRun
open Erdos1066.Lower19_72.OuterChordCert
open Erdos1066.Lower19_72.OuterWindowBridge
open Erdos1066.Lower19_72.OuterWindowExec
open Erdos1066.Lower19_72.OuterStripExec
open Erdos1066.Lower19_72.OuterRunFix
open Erdos1066.Lower19_72.OuterV10Traj
open Erdos1066.Lower19_72.OuterGeomDischarge

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
  {r : Fin (numIntervals C)}

theorem cleanAt_of_cleanStrip (hS : CleanStrip C r) {m : ℕ}
    (hm : m + 2 ≤ intLen C r) : CleanAt C r m :=
  ⟨hS.hdeg (m + 1) (by omega) (by omega),
    hS.htri (m + 1) (by omega), hS.htri m (by omega)⟩

/-- The upper set of the positively indexed column `q_j`. -/
noncomputable def v10Upper (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (j : ℕ) : Finset Plane := apexUpper C r (j - 1)

theorem v10Upper_succ (j : ℕ) : v10Upper C r (j + 1) = apexUpper C r j := by
  simp [v10Upper]

theorem v10Upper_eq {j : ℕ} (hj : 1 ≤ j) :
    v10Upper C r j = unitNbs M.X (ivQ C r j) \
      {ivP C r j, ivP C r (j + 1), ivQ C r (j - 1), ivQ C r (j + 1)} := by
  have h1 : j - 1 + 1 = j := by omega
  have h2 : j - 1 + 2 = j + 1 := by omega
  simp only [v10Upper, apexUpper, h1, h2]
  rfl

theorem v10Upper_card_le_three (hS : CleanStrip C r) {j : ℕ}
    (hj : 1 ≤ j) (hend : j + 2 ≤ intLen C r) : (v10Upper C r j).card ≤ 3 := by
  exact apexUpper_card_le_three
    (cleanAt_of_cleanStrip hS (by omega)) (cleanAt_of_cleanStrip hS (by omega))

open Classical in
/-- Geometric classification. Outside the proved cardinal bound the last branch is a total
fallback; `v10ColState_st3_iff` identifies it exactly on clean interior columns. -/
noncomputable def v10ColState (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (j : ℕ) : V10ColState :=
  if (v10Upper C r j).card = 0 then .st0
  else if (v10Upper C r j).card = 1 then
    if mergedApex C r (j - 1) ∈ v10Upper C r j then .st1L
    else if mergedApex C r j ∈ v10Upper C r j then .st1R
    else .st1X
  else if (v10Upper C r j).card = 2 then .st2
  else .st3

theorem v10ColState_st0_iff (j : ℕ) :
    v10ColState C r j = .st0 ↔ (v10Upper C r j).card = 0 := by
  classical
  unfold v10ColState
  split_ifs <;> simp_all

theorem v10ColState_st2_iff (j : ℕ) :
    v10ColState C r j = .st2 ↔ (v10Upper C r j).card = 2 := by
  classical
  unfold v10ColState
  split_ifs <;> simp_all

theorem v10ColState_st1L_iff (j : ℕ) :
    v10ColState C r j = .st1L ↔ (v10Upper C r j).card = 1 ∧
      mergedApex C r (j - 1) ∈ v10Upper C r j := by
  classical
  unfold v10ColState
  split_ifs <;> simp_all

theorem v10ColState_st1R_iff (j : ℕ) :
    v10ColState C r j = .st1R ↔ (v10Upper C r j).card = 1 ∧
      mergedApex C r (j - 1) ∉ v10Upper C r j ∧
      mergedApex C r j ∈ v10Upper C r j := by
  classical
  unfold v10ColState
  split_ifs <;> simp_all

theorem v10ColState_st1X_iff (j : ℕ) :
    v10ColState C r j = .st1X ↔ (v10Upper C r j).card = 1 ∧
      mergedApex C r (j - 1) ∉ v10Upper C r j ∧
      mergedApex C r j ∉ v10Upper C r j := by
  classical
  unfold v10ColState
  split_ifs <;> simp_all

theorem v10ColState_st3_iff (hS : CleanStrip C r) {j : ℕ}
    (hj : 1 ≤ j) (hend : j + 2 ≤ intLen C r) :
    v10ColState C r j = .st3 ↔ (v10Upper C r j).card = 3 := by
  classical
  have hc := v10Upper_card_le_three hS hj hend
  by_cases h0 : (v10Upper C r j).card = 0
  · simp [v10ColState, h0]
  by_cases h1 : (v10Upper C r j).card = 1
  · simp only [v10ColState, h1, ↓reduceIte, Nat.one_ne_zero]
    split_ifs <;> simp
  by_cases h2 : (v10Upper C r j).card = 2
  · simp [v10ColState, h2]
  have h3 : (v10Upper C r j).card = 3 := by omega
  simp [v10ColState, h3]

theorem v10ColState_qExt_le_one (j : ℕ) : (v10ColState C r j).qExt ≤ 1 := by
  cases v10ColState C r j <;> decide

theorem v10ColState_qExt_eq (j : ℕ) (h : v10ColState C r j ≠ .st3) :
    (v10ColState C r j).qExt = if v10ColState C r j = .st1X then 1 else 0 := by
  cases hs : v10ColState C r j <;> simp_all [V10ColState.qExt]

/-- The local half-weighted amount used by a free pair. -/
noncomputable def freePairHalf (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (m : ℕ) : ℝ :=
  intConc C r m / 2 + intConc C r (m + 1) + intConc C r (m + 2) / 2

theorem freePairHalf_ge {m : ℕ} (h : FreePairAt C r m) :
    300 * ddeg ≤ freePairHalf C r m :=
  (freePair_conc_gt_335 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2).2

/-- A two-edge weight; distinct free pairs spaced by two use disjoint *edge* supports. -/
noncomputable def halfEdge (f : ℕ → ℝ) (j : ℕ) : ℝ := (f j + f (j + 1)) / 2

theorem freePairHalf_eq_edges (m : ℕ) :
    freePairHalf C r m = halfEdge (intConc C r) m + halfEdge (intConc C r) (m + 1) := by
  unfold freePairHalf halfEdge
  simp only [Nat.add_assoc]
  ring

/-- Endpoint-weighted trapezoidal summation, including the empty interval. -/
theorem sum_halfEdge (f : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, halfEdge f j) =
      (∑ j ∈ Finset.range n, f j) - f 0 / 2 + f n / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    unfold halfEdge
    ring

/-- Every selected edge is charged by at most the total vertex mass. The right endpoint
must exist; no fictitious nonnegative value outside the interval is used. -/
theorem sum_halfEdge_le {f : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hf : ∀ j < n, 0 ≤ f j) {E : Finset ℕ}
    (hE : ∀ j ∈ E, j + 1 < n) :
    ∑ j ∈ E, halfEdge f j ≤ ∑ j ∈ Finset.range n, f j := by
  have hsub : E ⊆ Finset.range (n - 1) := by
    intro j hj
    exact Finset.mem_range.mpr (by have := hE j hj; omega)
  have hle : ∑ j ∈ E, halfEdge f j ≤ ∑ j ∈ Finset.range (n - 1), halfEdge f j := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro j hj _
    have hjn := Finset.mem_range.mp hj
    exact div_nonneg (add_nonneg (hf j (by omega)) (hf (j + 1) (by omega))) (by norm_num)
  rw [sum_halfEdge] at hle
  have hn' : n = (n - 1) + 1 := by omega
  conv_rhs => rw [hn', Finset.sum_range_succ]
  linarith [hf 0 (by omega), hf (n - 1) (by omega)]

/-- A family of free-pair starts with minimum spacing two. -/
def TwoSpaced (S : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a < b → a + 2 ≤ b

theorem twoSpaced_edges_disjoint {S : Finset ℕ} (hS : TwoSpaced S) :
    Disjoint S (S.image (fun j => j + 1)) := by
  classical
  refine Finset.disjoint_left.mpr ?_
  intro a ha hb
  obtain ⟨b, hbS, rfl⟩ := Finset.mem_image.mp hb
  have := hS b hbS (b + 1) ha (by omega)
  omega

theorem sum_freePairHalf_eq_edges {S : Finset ℕ} (hS : TwoSpaced S) :
    ∑ m ∈ S, freePairHalf C r m =
      ∑ e ∈ S ∪ S.image (fun j => j + 1), halfEdge (intConc C r) e := by
  classical
  rw [Finset.sum_union (twoSpaced_edges_disjoint hS)]
  rw [Finset.sum_image (fun a _ b _ hab => by omega)]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun m _ => freePairHalf_eq_edges m)

/-- Weighted addition of any number of free-pair half bounds. This statement does not assert
disjointness of their three-vertex windows. -/
theorem freePairs_weighted_credit (hS : CleanStrip C r) {S : Finset ℕ}
    (hspace : TwoSpaced S) (hend : ∀ m ∈ S, m + 3 ≤ intLen C r - 1)
    (hpairs : ∀ m ∈ S, FreePairAt C r m) :
    ConcCredit C r (win C r 0 (intLen C r - 1)) ((S.card : ℝ) * (300 * ddeg)) := by
  classical
  by_cases hne : S.Nonempty
  · obtain ⟨m, hm⟩ := hne
    have hN : 1 ≤ intLen C r - 1 := by have := hend m hm; omega
    apply concCredit_window (by omega)
      (fun j _ hj => cleanAt_of_cleanStrip hS (by omega))
    simp only [zero_add]
    have hlo : (S.card : ℝ) * (300 * ddeg) ≤ ∑ m ∈ S, freePairHalf C r m := by
      calc
        _ = ∑ _m ∈ S, (300 * ddeg : ℝ) := by simp
        _ ≤ _ := Finset.sum_le_sum (fun m hm => freePairHalf_ge (hpairs m hm))
    rw [sum_freePairHalf_eq_edges hspace] at hlo
    exact hlo.trans (sum_halfEdge_le hN
      (fun j hj => cleanAt_conc_nonneg (cleanAt_of_cleanStrip hS (by omega))) (by
        intro j hj
        rcases Finset.mem_union.mp hj with hj | hj
        · have := hend j hj; omega
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
          have := hend i hi; omega))
  · have hzero : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst S
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
    apply concCredit_window (by omega)
      (fun j _ hj => cleanAt_of_cleanStrip hS (by omega))
    exact Finset.sum_nonneg (fun j hj =>
      cleanAt_conc_nonneg (cleanAt_of_cleanStrip hS (by
        have := Finset.mem_range.mp hj; omega)))

theorem freePairs_weighted_le_cleanConc (hS : CleanStrip C r) {S : Finset ℕ}
    (hspace : TwoSpaced S) (hend : ∀ m ∈ S, m + 3 ≤ intLen C r - 1)
    (hpairs : ∀ m ∈ S, FreePairAt C r m) :
    (S.card : ℝ) * (300 * ddeg) ≤ cleanConc C r :=
  concCredit_le_cleanConc (freePairs_weighted_credit hS hspace hend hpairs)

/-- A merged apex belongs to its left column's upper set. -/
theorem merged_mem_v10Upper_left (hS : CleanStrip C r) {j : ℕ}
    (hj : 1 ≤ j) (hend : j + 2 ≤ intLen C r) (hm : MergedAt C r j) :
    mergedApex C r j ∈ v10Upper C r j := by
  classical
  rw [v10Upper_eq hj]
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_filter.mpr ⟨hm.1, mergedApex_dist_left C r j⟩, ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨merged_ne_p hS hend hm j (by omega),
    merged_ne_p hS hend hm (j + 1) (by omega),
    merged_ne_q hS hend hm (j - 1) (by omega),
    merged_ne_q hS hend hm (j + 1) (by omega)⟩

/-- A merged apex belongs to its right column's upper set. -/
theorem merged_mem_v10Upper_right (hS : CleanStrip C r) {j : ℕ}
    (hend : j + 3 ≤ intLen C r) (hm : MergedAt C r j) :
    mergedApex C r j ∈ v10Upper C r (j + 1) := by
  classical
  rw [v10Upper_eq (by omega)]
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_filter.mpr ⟨hm.1, mergedApex_dist_right C r j⟩, ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Nat.add_sub_cancel]
  exact ⟨merged_ne_p hS (by omega) hm (j + 1) (by omega),
    merged_ne_p hS (by omega) hm (j + 1 + 1) (by omega),
    merged_ne_q hS (by omega) hm j (by omega),
    merged_ne_q hS (by omega) hm (j + 1 + 1) (by omega)⟩

/-- Adjacent upper sets share only the rhombus apex. -/
theorem v10Upper_shared_eq (hS : CleanStrip C r) {j : ℕ}
    (hj : 1 ≤ j) (hend : j + 2 ≤ intLen C r) {u : Plane}
    (hu : u ∈ v10Upper C r j) (hv : u ∈ v10Upper C r (j + 1)) :
    u = mergedApex C r j := by
  classical
  rw [v10Upper_eq hj] at hu
  rw [v10Upper_eq (by omega)] at hv
  have hne : u ≠ ivP C r (j + 1) := by
    intro he
    exact (Finset.mem_sdiff.mp hu).2 (by simp [he])
  exact shared_upper_eq_mergedApex C r hS.hT (by omega)
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).2
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2 hne

/-- Existence of a shared upper neighbor is precisely the geometric merge predicate. -/
theorem merged_iff_upper_inter_nonempty (hS : CleanStrip C r) {j : ℕ}
    (hj : 1 ≤ j) (hend : j + 3 ≤ intLen C r) :
    MergedAt C r j ↔ (v10Upper C r j ∩ v10Upper C r (j + 1)).Nonempty := by
  classical
  constructor
  · intro hm
    exact ⟨_, Finset.mem_inter.mpr ⟨merged_mem_v10Upper_left hS hj (by omega) hm,
      merged_mem_v10Upper_right hS hend hm⟩⟩
  · rintro ⟨u, hu⟩
    obtain ⟨hL, hR⟩ := Finset.mem_inter.mp hu
    have he := v10Upper_shared_eq hS hj (by omega) hL hR
    refine ⟨he ▸ apexUpper_mem_X hL, ?_⟩
    rw [v10Upper_eq hj] at hL
    intro hbad
    exact (Finset.mem_sdiff.mp hL).2 (by simp [he, hbad])

theorem not_merged_iff_upper_disjoint (hS : CleanStrip C r) {j : ℕ}
    (hj : 1 ≤ j) (hend : j + 3 ≤ intLen C r) :
    ¬ MergedAt C r j ↔ Disjoint (v10Upper C r j) (v10Upper C r (j + 1)) := by
  classical
  rw [merged_iff_upper_inter_nonempty hS hj hend,
    Finset.not_nonempty_iff_eq_empty, Finset.disjoint_iff_inter_eq_empty]

/-- Consecutive potential merges are distinct, including the final two interior columns. -/
theorem consecutive_merged_ne (hS : CleanStrip C r) {j : ℕ}
    (hend : j + 3 ≤ intLen C r) (hm : MergedAt C r j) :
    mergedApex C r j ≠ mergedApex C r (j + 1) := by
  intro he
  have hn := (merged_far_q hS (i := j + 2) (by omega) (by omega) hm).1
  apply hn
  rw [he, dist_comm]
  exact mergedApex_dist_right C r (j + 1)

/-- A singleton left-shared upper set really supplies the previous geometric merge. -/
theorem merged_of_st1L {j : ℕ} (hj : 1 ≤ j)
    (h : v10ColState C r j = .st1L) : MergedAt C r (j - 1) := by
  classical
  have hu := ((v10ColState_st1L_iff j).mp h).2
  refine ⟨apexUpper_mem_X hu, ?_⟩
  rw [v10Upper_eq hj] at hu
  have he : j - 1 + 1 = j := by omega
  rw [he]
  intro hbad
  exact (Finset.mem_sdiff.mp hu).2 (by simp [hbad])

theorem merged_of_st1R {j : ℕ} (hj : 1 ≤ j)
    (h : v10ColState C r j = .st1R) : MergedAt C r j := by
  classical
  have hu := ((v10ColState_st1R_iff j).mp h).2.2
  refine ⟨apexUpper_mem_X hu, ?_⟩
  rw [v10Upper_eq hj] at hu
  intro hbad
  exact (Finset.mem_sdiff.mp hu).2 (by simp [hbad])

/-- Exact successor restriction for a right-shared singleton in the five-state regime. -/
theorem st1R_next (hS : CleanStrip C r) {j : ℕ}
    (hj : 1 ≤ j) (hend : j + 3 ≤ intLen C r)
    (hcard : (v10Upper C r (j + 1)).card ≤ 2)
    (hR : v10ColState C r j = .st1R) :
    v10ColState C r (j + 1) = .st2 ∨ v10ColState C r (j + 1) = .st1L := by
  have hu := merged_mem_v10Upper_right hS hend (merged_of_st1R hj hR)
  have hpos : 0 < (v10Upper C r (j + 1)).card := Finset.card_pos.mpr ⟨_, hu⟩
  by_cases h2 : (v10Upper C r (j + 1)).card = 2
  · exact Or.inl ((v10ColState_st2_iff _).mpr h2)
  · exact Or.inr ((v10ColState_st1L_iff _).mpr ⟨by omega, by simpa using hu⟩)

/-- Exact predecessor restriction for a left-shared singleton in the five-state regime. -/
theorem st1L_prev (hS : CleanStrip C r) {j : ℕ}
    (hj : 2 ≤ j) (hend : j + 2 ≤ intLen C r)
    (hcard : (v10Upper C r (j - 1)).card ≤ 2)
    (hL : v10ColState C r j = .st1L) :
    v10ColState C r (j - 1) = .st2 ∨ v10ColState C r (j - 1) = .st1R := by
  have hm := merged_of_st1L (by omega) hL
  have hu := merged_mem_v10Upper_left hS (by omega : 1 ≤ j - 1) (by omega) hm
  have hpos : 0 < (v10Upper C r (j - 1)).card := Finset.card_pos.mpr ⟨_, hu⟩
  by_cases h2 : (v10Upper C r (j - 1)).card = 2
  · exact Or.inl ((v10ColState_st2_iff _).mpr h2)
  · have h1 : (v10Upper C r (j - 1)).card = 1 := by omega
    apply Or.inr
    apply (v10ColState_st1R_iff _).mpr
    refine ⟨h1, ?_, hu⟩
    intro hv
    have hprev : MergedAt C r (j - 1 - 1) :=
      merged_of_st1L (by omega) ((v10ColState_st1L_iff _).mpr ⟨h1, hv⟩)
    have he := Finset.card_le_one.mp h1.le _ hv _ hu
    have hn := consecutive_merged_ne hS (by omega) hprev
    have hi : j - 1 - 1 + 1 = j - 1 := by omega
    exact hn (by simpa only [hi] using he)

/-- An unmerged pair of `st2` columns gives the actual three-vertex free-pair witness. -/
theorem freePairAt_of_st2_not_merged (hS : CleanStrip C r) {j : ℕ}
    (hj : 1 ≤ j) (hend : j + 3 ≤ intLen C r)
    (hL : v10ColState C r j = .st2) (hR : v10ColState C r (j + 1) = .st2)
    (hm : ¬ MergedAt C r j) : FreePairAt C r (j - 1) := by
  have hcL := (v10ColState_st2_iff j).mp hL
  have hcR := (v10ColState_st2_iff (j + 1)).mp hR
  have hd := (not_merged_iff_upper_disjoint hS hj hend).mp hm
  have hi : j - 1 + 1 = j := by omega
  refine ⟨cleanAt_of_cleanStrip hS (by omega), cleanAt_of_cleanStrip hS (by omega),
    cleanAt_of_cleanStrip hS (by omega), hcL.ge, ?_, ?_⟩
  · simpa only [v10Upper, Nat.add_sub_cancel, hi] using hcR.ge
  · simpa only [v10Upper, Nat.add_sub_cancel, hi] using hd

theorem lFreeAt_of_st2 (hS : CleanStrip C r) (hend : 3 ≤ intLen C r)
    (h : v10ColState C r 1 = .st2) : LFreeAt C r :=
  ⟨cleanAt_of_cleanStrip hS (by omega), cleanAt_of_cleanStrip hS (by omega),
    (v10ColState_st2_iff 1).mp h |>.ge⟩

theorem rFreeAt_of_st2 (hS : CleanStrip C r) {n : ℕ} (hend : intLen C r = n + 3)
    (h : v10ColState C r (n + 1) = .st2) : RFreeAt C r n := by
  refine ⟨hend, cleanAt_of_cleanStrip hS (by omega), cleanAt_of_cleanStrip hS (by omega), ?_⟩
  simpa only [v10Upper, Nat.add_sub_cancel] using ((v10ColState_st2_iff _).mp h).ge

theorem l1TauAt_of_st2_freePair (hS : CleanStrip C r) (hend : 5 ≤ intLen C r)
    (h1 : v10ColState C r 1 = .st2) (h2 : v10ColState C r 2 = .st2)
    (h3 : v10ColState C r 3 = .st2) (hm : ¬ MergedAt C r 2) : L1TauAt C r :=
  ⟨lFreeAt_of_st2 hS (by omega) h1, freePairAt_of_st2_not_merged hS (j := 2) (by omega) hend h2 h3 hm⟩

theorem r1TauAt_of_st2_freePair (hS : CleanStrip C r) {k : ℕ}
    (hend : intLen C r = k + 5)
    (h1 : v10ColState C r (k + 1) = .st2) (h2 : v10ColState C r (k + 2) = .st2)
    (h3 : v10ColState C r (k + 3) = .st2) (hm : ¬ MergedAt C r (k + 1)) :
    R1TauAt C r k := by
  refine ⟨?_, rFreeAt_of_st2 hS (by omega) h3⟩
  simpa only [Nat.add_sub_cancel] using
    freePairAt_of_st2_not_merged hS (by omega) (by omega) h1 h2 hm

/-- Three spacing-two free pairs give exactly the needed 900-unit lower bound. -/
theorem three_freePairs_credit (hS : CleanStrip C r) {a b c : ℕ}
    (hab : a + 2 ≤ b) (hbc : b + 2 ≤ c) (hend : c + 3 ≤ intLen C r - 1)
    (ha : FreePairAt C r a) (hb : FreePairAt C r b) (hc : FreePairAt C r c) :
    ConcCredit C r (win C r 0 (intLen C r - 1)) (900 * ddeg) := by
  classical
  have hspace : TwoSpaced {a, b, c} := by
    intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> omega
  have hbound : ∀ m ∈ ({a, b, c} : Finset ℕ), m + 3 ≤ intLen C r - 1 := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> omega
  have hpairs : ∀ m ∈ ({a, b, c} : Finset ℕ), FreePairAt C r m := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  have hcard : ({a, b, c} : Finset ℕ).card = 3 := by
    simp [Finset.card_insert_of_notMem, show a ≠ b by omega,
      show a ≠ c by omega, show b ≠ c by omega]
  have h := freePairs_weighted_credit hS hspace hbound hpairs
  rw [hcard] at h
  convert h using 1; push_cast; ring

theorem three_freePairs_le_cleanConc (hS : CleanStrip C r) {a b c : ℕ}
    (hab : a + 2 ≤ b) (hbc : b + 2 ≤ c) (hend : c + 3 ≤ intLen C r - 1)
    (ha : FreePairAt C r a) (hb : FreePairAt C r b) (hc : FreePairAt C r c) :
    900 * ddeg ≤ cleanConc C r :=
  concCredit_le_cleanConc (three_freePairs_credit hS hab hbc hend ha hb hc)

/-- The separate spacing-three case retains the sharp 671-unit credit. -/
theorem two_freePairs_disjoint_credit {a b : ℕ}
    (hab : a + 3 ≤ b) (hend : b + 3 ≤ intLen C r - 1)
    (ha : FreePairAt C r a) (hb : FreePairAt C r b) :
    ConcCredit C r (win C r a 3 ∪ win C r b 3) (671 * ddeg) := by
  have he : a + 3 + (b - (a + 3)) = b := by omega
  have h := concCredit_twoFree (m := a) (g := b - (a + 3)) (by omega) ha
    (by simpa only [he] using hb)
  simpa only [he] using h

theorem freePairs_count_le_hReal (hS : CleanStrip C r) {S : Finset ℕ}
    (hspace : TwoSpaced S) (hend : ∀ m ∈ S, m + 3 ≤ intLen C r - 1)
    (hpairs : ∀ m ∈ S, FreePairAt C r m) : S.card ≤ hReal C r :=
  (le_hReal_iff _).mpr (freePairs_weighted_le_cleanConc hS hspace hend hpairs)

/-- Endpoint-reserving form of the edge summation bound. -/
theorem sum_halfEdge_add_endpoints_le {f : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hf : ∀ j < n, 0 ≤ f j) {E : Finset ℕ}
    (hE : ∀ j ∈ E, j + 1 < n) :
    (∑ j ∈ E, halfEdge f j) + f 0 / 2 + f (n - 1) / 2 ≤
      ∑ j ∈ Finset.range n, f j := by
  have hsub : E ⊆ Finset.range (n - 1) := by
    intro j hj
    exact Finset.mem_range.mpr (by have := hE j hj; omega)
  have hle : ∑ j ∈ E, halfEdge f j ≤ ∑ j ∈ Finset.range (n - 1), halfEdge f j := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro j hj _
    have hjn := Finset.mem_range.mp hj
    exact div_nonneg (add_nonneg (hf j (by omega)) (hf (j + 1) (by omega))) (by norm_num)
  rw [sum_halfEdge] at hle
  have hn' : n = (n - 1) + 1 := by omega
  conv_rhs => rw [hn', Finset.sum_range_succ]
  linarith

/-- Half-weighted left one-tau flank consumption; the vertex shared with the next pair
retains only half its weight. -/
noncomputable def leftFlankHalf (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : ℝ :=
  intConc C r 0 + intConc C r 1 + intConc C r 2 + intConc C r 3 / 2

noncomputable def rightFlankHalf (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (k : ℕ) : ℝ :=
  intConc C r k / 2 + intConc C r (k + 1) + intConc C r (k + 2) + intConc C r (k + 3)

theorem leftFlankHalf_ge (h : L1TauAt C r) : 300 * ddeg ≤ leftFlankHalf C r := by
  have hp := freePairHalf_ge h.2
  have h0 := cleanAt_conc_nonneg h.1.1
  have h1 := cleanAt_conc_nonneg h.1.2.1
  unfold leftFlankHalf freePairHalf at *
  norm_num at hp
  linarith

theorem rightFlankHalf_ge {k : ℕ} (h : R1TauAt C r k) :
    300 * ddeg ≤ rightFlankHalf C r k := by
  have hp := freePairHalf_ge h.1
  have h2 := cleanAt_conc_nonneg h.2.2.1
  have h3 := cleanAt_conc_nonneg h.2.2.2.1
  unfold rightFlankHalf freePairHalf at *
  simp only [Nat.add_assoc] at h3
  linarith

/-- The three edge blocks are disjoint even when the original vertex windows touch. -/
theorem flank_half_sum_le {f : ℕ → ℝ} {m k : ℕ}
    (hm : 3 ≤ m) (hk : m + 2 ≤ k) (hf : ∀ j < k + 4, 0 ≤ f j) :
    (f 0 + f 1 + f 2 + f 3 / 2) +
      (f m / 2 + f (m + 1) + f (m + 2) / 2) +
      (f k / 2 + f (k + 1) + f (k + 2) + f (k + 3)) ≤
        ∑ j ∈ Finset.range (k + 4), f j := by
  classical
  let A : Finset ℕ := {0, 1, 2}
  let B : Finset ℕ := {m, m + 1}
  let D : Finset ℕ := {k, k + 1, k + 2}
  have hAB : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro j hA hB
    simp only [A, B, Finset.mem_insert, Finset.mem_singleton] at hA hB
    omega
  have hAD : Disjoint A D := by
    apply Finset.disjoint_left.mpr
    intro j hA hD
    simp only [A, D, Finset.mem_insert, Finset.mem_singleton] at hA hD
    omega
  have hBD : Disjoint B D := by
    apply Finset.disjoint_left.mpr
    intro j hB hD
    simp only [B, D, Finset.mem_insert, Finset.mem_singleton] at hB hD
    omega
  have hbound : ∀ j ∈ A ∪ B ∪ D, j + 1 < k + 4 := by
    intro j hj
    simp only [A, B, D, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hj
    omega
  have h := sum_halfEdge_add_endpoints_le (by omega : 1 ≤ k + 4) hf hbound
  rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hAD, hBD⟩),
    Finset.sum_union hAB] at h
  have hA : ∑ j ∈ A, halfEdge f j = halfEdge f 0 + halfEdge f 1 + halfEdge f 2 := by
    simp [A, add_assoc]
  have hB : ∑ j ∈ B, halfEdge f j = halfEdge f m + halfEdge f (m + 1) := by
    simp [B]
  have hD : ∑ j ∈ D, halfEdge f j =
      halfEdge f k + halfEdge f (k + 1) + halfEdge f (k + 2) := by
    simp [D, add_assoc]
  rw [hA, hB, hD] at h
  simp only [halfEdge, Nat.add_assoc] at h
  have he : k + 4 - 1 = k + 3 := by omega
  rw [he] at h
  linarith

/-- Both one-tau flank consumptions and the middle free-pair half amount fit in the
interval together, including starts `1, 3, 5`. -/
theorem flank_halves_le_cleanConc (hS : CleanStrip C r) {m k : ℕ}
    (hm : 3 ≤ m) (hk : m + 2 ≤ k) (hend : intLen C r = k + 5) :
    leftFlankHalf C r + freePairHalf C r m + rightFlankHalf C r k ≤ cleanConc C r := by
  apply concCredit_le_cleanConc
  apply concCredit_window (lo := 0) (len := k + 4) (by omega)
    (fun j _ hj => cleanAt_of_cleanStrip hS (by omega))
  simp only [zero_add]
  exact flank_half_sum_le hm hk
    (fun j hj => cleanAt_conc_nonneg (cleanAt_of_cleanStrip hS (by omega)))

/-- Simultaneous reserve accounting for the left, middle and right 300-unit credits. -/
theorem oneTau_three_zone_credit (hS : CleanStrip C r) {m k : ℕ}
    (hm : 3 ≤ m) (hk : m + 2 ≤ k) (hend : intLen C r = k + 5)
    (hL : L1TauAt C r) (hM : FreePairAt C r m) (hR : R1TauAt C r k) :
    300 * ddeg ≤ leftFlankHalf C r ∧
    300 * ddeg ≤ freePairHalf C r m ∧
    300 * ddeg ≤ rightFlankHalf C r k ∧
    leftFlankHalf C r + freePairHalf C r m + rightFlankHalf C r k ≤ cleanConc C r :=
  ⟨leftFlankHalf_ge hL, freePairHalf_ge hM, rightFlankHalf_ge hR,
    flank_halves_le_cleanConc hS hm hk hend⟩

/-- Three-upper-neighbor columns have the actual two-vertex 600-unit concavity witness. -/
theorem col3At_of_v10ColState (hS : CleanStrip C r) {j : ℕ}
    (hj : 1 ≤ j) (hend : j + 2 ≤ intLen C r) (h : v10ColState C r j = .st3) :
    Col3At C r (j - 1) :=
  ⟨cleanAt_of_cleanStrip hS (by omega), cleanAt_of_cleanStrip hS (by omega),
    ((v10ColState_st3_iff hS hj hend).mp h).ge⟩

theorem v10_col3_credit (hS : CleanStrip C r) {j : ℕ}
    (hj : 1 ≤ j) (hend : j + 2 ≤ intLen C r) (h : v10ColState C r j = .st3) :
    ConcCredit C r (win C r (j - 1) 2) (600 * ddeg) :=
  concCredit_col3 (by omega) (col3At_of_v10ColState hS hj hend h)

theorem h3OneTwoTauL_of_st2_freePair (hS : CleanStrip C r) (hend : 5 ≤ intLen C r)
    (h1 : v10ColState C r 1 = .st2) (h2 : v10ColState C r 2 = .st2)
    (h3 : v10ColState C r 3 = .st2) (hm : ¬ MergedAt C r 2) : H3OneTwoTauL C r :=
  OuterGeomDischarge.L1TauAt.h3OneTwoTauL (l1TauAt_of_st2_freePair hS hend h1 h2 h3 hm)

theorem h3OneTwoTauR_of_st2_freePair (hS : CleanStrip C r) {k : ℕ}
    (hend : intLen C r = k + 5)
    (h1 : v10ColState C r (k + 1) = .st2) (h2 : v10ColState C r (k + 2) = .st2)
    (h3 : v10ColState C r (k + 3) = .st2) (hm : ¬ MergedAt C r (k + 1)) :
    H3OneTwoTauR C r k :=
  OuterGeomDischarge.R1TauAt.h3OneTwoTauR (r1TauAt_of_st2_freePair hS hend h1 h2 h3 hm)

/-- Prefix separation is available for every merged apex, starting with `t_1`. This is
before the first run column; it follows directly from `PreBodyStd.hdeep`. -/
theorem merged_far_preBody
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    {F : Frontier M} (hpb : PreBodyStd C nodeGeom r0 rule t F)
    (hS : CleanStrip C (cycShift (numIntervals_pos C) r0 t)) {j : ℕ}
    (hj : 1 ≤ j) (hend : j + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hm : MergedAt C (cycShift (numIntervals_pos C) r0 t) j) :
    mergedApex C (cycShift (numIntervals_pos C) r0 t) j ∉ F.charged ∧
      ∀ x ∈ F.proc,
        1 < dist x (mergedApex C (cycShift (numIntervals_pos C) r0 t) j) ∧
        dist x (mergedApex C (cycShift (numIntervals_pos C) r0 t) j) ≠ 1 ∧
        x ≠ mergedApex C (cycShift (numIntervals_pos C) r0 t) j := by
  have hb : blockOf rule.la t < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length := by
    rw [ruleBlocks_length]
    by_cases h : rule.la = 1 <;> simp [blockOf, h] <;> omega
  exact hpb.hdeep hb hm.1
    (interval_tApex_rightDeep hg ht hnm1 hhasT hj hend
      (hS.htri j (by omega)) (hS.htri (j + 1) (by omega))
      (merged_hang_le ht (hS.hdeg (j + 1) (by omega) (by omega))
        (hS.htri j (by omega)) (hS.htri (j + 1) (by omega)) hm.1 hm.2))

/-- The exact processed-set formula exposed by the low-level first-column initializer
extends prefix separation; only the parent `q_1` can be adjacent to `t_1`. -/
theorem merged_far_firstProc (hS : CleanStrip C r) {P P1 : Finset Plane}
    (hproc : P1 = insert (ivP C r 1) (insert (ivQ C r 1) P)) {j : ℕ}
    (hj : 1 ≤ j) (hend : j + 2 ≤ intLen C r) (hm : MergedAt C r j)
    (hpre : ∀ x ∈ P, dist x (mergedApex C r j) ≠ 1 ∧ x ≠ mergedApex C r j) :
    mergedApex C r j ∉ P1 ∧ ∀ x ∈ P1,
      (j = 1 ∧ x = ivQ C r 1) ∨
        (dist x (mergedApex C r j) ≠ 1 ∧ x ≠ mergedApex C r j) := by
  classical
  have hp := p_far_merged hS hj hend hm
  have hqne : ivQ C r 1 ≠ mergedApex C r j := (merged_ne_q hS hend hm 1 (by omega)).symm
  constructor
  · rw [hproc]
    simp only [Finset.mem_insert, not_or]
    exact ⟨hp.2.symm, hqne.symm, fun hx => (hpre _ hx).2 rfl⟩
  · intro x hx
    rw [hproc] at hx
    simp only [Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hx
    · exact Or.inr hp
    · by_cases he : j = 1
      · exact Or.inl ⟨he, rfl⟩
      · exact Or.inr (q_far_merged hS (by omega) hend hm)
    · exact Or.inr (hpre x hx)

/-- Explicit parameter constructor with the open-flank formulas used by
`_step_open_run_col`. This defines the parameters only: geometric `MergedTColData` is a
separate obligation, not a hypothesis hidden in this definition. -/
def v10Params (a b c : V10ColState) (tPrev tNow closeNow : Bool) (te : ℕ) : RunColParams :=
  { stKm1Is3 := b.is3
    tKm2Ex := tPrev
    tEx := tNow
    uS := false
    uR := false
    sKm2Op := a.sOp tPrev
    sKm1Op := b.sOp tNow
    rKm1Op := b.rOp tPrev
    rKOp := c.rOp tNow
    closeTNow := closeNow
    te := te
    qExtK := c.qExt }

theorem v10Params_flanks (a b c : V10ColState) (tPrev tNow closeNow : Bool) (te : ℕ) :
    (v10Params a b c tPrev tNow closeNow te).sKm2Op = (a.hasR && !tPrev) ∧
    (v10Params a b c tPrev tNow closeNow te).sKm1Op = (b.hasR && !tNow) ∧
    (v10Params a b c tPrev tNow closeNow te).rKm1Op = (b.hasL && !tPrev) ∧
    (v10Params a b c tPrev tNow closeNow te).rKOp = (c.hasL && !tNow) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem v10Params_qExt_le_one (a b c : V10ColState) (tPrev tNow closeNow : Bool) (te : ℕ) :
    (v10Params a b c tPrev tNow closeNow te).qExtK ≤ 1 := by
  cases c <;> simp [v10Params, V10ColState.qExt]

theorem v10Params_merge_closes_flanks (a b c : V10ColState) (tPrev closeNow : Bool) (te : ℕ) :
    (v10Params a b c tPrev true closeNow te).sKm1Op = false ∧
    (v10Params a b c tPrev true closeNow te).rKOp = false := by
  simp [v10Params, V10ColState.sOp, V10ColState.rOp]

/-- Ordered upper neighbors with one common angular choice for all adjacent comparisons.
The angular gap, rather than independent half-window inequalities, permits telescoping. -/
structure UpperPairAngles (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (m : ℕ) where
  s : Plane
  l : Plane
  aR : ℝ
  aL : ℝ
  hs : s ∈ apexUpper C r m
  hl : l ∈ apexUpper C r m
  hs_rep : s = intApex C r (m + 1) + uVec (walkAngle C (deg3Idx C r) (m + 1) + aR)
  hl_rep : l = intApex C r (m + 1) + uVec (walkAngle C (deg3Idx C r) (m + 1) + aL)
  hR_lo : Real.pi / 3 - intConc C r (m + 1) ≤ aR
  hL_hi : aL ≤ 2 * Real.pi / 3 + intConc C r m
  gap : Real.pi / 3 ≤ aL - aR

theorem upperPairAngles_nonempty {m : ℕ}
    (hA : CleanAt C r m) (hB : CleanAt C r (m + 1))
    (h2 : 2 ≤ (apexUpper C r m).card) : Nonempty (UpperPairAngles C r m) := by
  obtain ⟨x, y, hx, hy, hxy⟩ := Finset.one_lt_card_iff.mp h2
  obtain ⟨a, hxa, ha0, hapi, halo, hahi⟩ := apexUpper_sector hA hB x hx
  obtain ⟨b, hyb, hb0, hbpi, hblo, hbhi⟩ := apexUpper_sector hA hB y hy
  have hab : a ≠ b := by
    intro he
    exact hxy (by rw [hxa, hyb, he])
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact ⟨⟨x, y, a, b, hx, hy, hxa, hyb, halo, hbhi,
      upper_angle_sep_pi_div_three hlt (by linarith [Real.pi_pos])
        (by rw [← hxa, ← hyb]; exact M.hX (apexUpper_mem_X hx) (apexUpper_mem_X hy) hxy)⟩⟩
  · exact ⟨⟨y, x, b, a, hy, hx, hyb, hxa, hblo, hahi,
      upper_angle_sep_pi_div_three hgt (by linarith [Real.pi_pos])
        (by rw [← hyb, ← hxa]; exact M.hX (apexUpper_mem_X hy) (apexUpper_mem_X hx) hxy.symm)⟩⟩

/-- An unmerged step bounds the *same* angular choices used in both neighboring columns. -/
theorem upperPairAngles_phase {m : ℕ}
    (hB : CleanAt C r (m + 1))
    (P : UpperPairAngles C r m) (Q : UpperPairAngles C r (m + 1))
    (hdj : Disjoint (apexUpper C r m) (apexUpper C r (m + 1))) :
    Q.aL - P.aR ≤ 2 * intConc C r (m + 1) := by
  have hne : P.s ≠ Q.l := by
    intro he
    exact Finset.disjoint_left.mp hdj P.hs (he ▸ Q.hl)
  have hd := M.hX (apexUpper_mem_X P.hs) (apexUpper_mem_X Q.hl) hne
  have heL := edge_uVec_eq C (deg3Idx C r) (m + 1)
  have heR := edge_uVec_eq C (deg3Idx C r) (m + 2)
  have hθ : walkAngle C (deg3Idx C r) (m + 2) =
      walkAngle C (deg3Idx C r) (m + 1) - intConc C r (m + 1) := by
    rw [intConc_eq_walkAngle_sub]
    ring
  rw [P.hs_rep, Q.hl_rep] at hd
  simp only [Nat.add_assoc] at hd
  rw [hθ] at hd heR
  exact outer_phase_shift_unmerged heL heR (cleanAt_conc_nonneg hB)
    (intConc_le_two_pi_div_three C r (m + 1)) P.hR_lo Q.hL_hi hd

/-- Any merge pattern between two-neighbor columns telescopes. Every unmerged step
contributes 300 units, including consecutive unmerged steps. -/
theorem two_column_merge_pattern_credit (hS : CleanStrip C r) {lo n : ℕ}
    (hend : lo + (n + 2) ≤ intLen C r - 1)
    (hcols : ∀ k, k ≤ n → 2 ≤ (apexUpper C r (lo + k)).card)
    (merged : ℕ → Bool)
    (hfree : ∀ k, k < n → merged k = false →
      Disjoint (apexUpper C r (lo + k)) (apexUpper C r (lo + k + 1))) :
    ConcCredit C r (win C r lo (n + 2))
      ((∑ k ∈ Finset.range n, if merged k then (0 : ℝ) else 1) * (300 * ddeg)) := by
  classical
  let A (k : ℕ) (hk : k ≤ n) : UpperPairAngles C r (lo + k) :=
    Classical.choice (upperPairAngles_nonempty
      (cleanAt_of_cleanStrip hS (by omega))
      (cleanAt_of_cleanStrip hS (by omega)) (hcols k hk))
  let aL (k : ℕ) : ℝ := if h : k ≤ n then (A k h).aL else 0
  let aR (k : ℕ) : ℝ := if h : k ≤ n then (A k h).aR else 0
  have hL0 : aL 0 ≤ 2 * Real.pi / 3 + intConc C r lo := by
    simpa only [aL, dite_eq_left (Nat.zero_le n), Nat.add_zero] using (A 0 (Nat.zero_le n)).hL_hi
  have hRn : Real.pi / 3 - intConc C r (lo + (n + 1)) ≤ aR n := by
    simpa only [aR, dite_eq_left (Nat.le_refl n), Nat.add_assoc] using (A n (Nat.le_refl n)).hR_lo
  have hdrop : ∀ k ≤ n, aR k ≤ aL k - (1 : ℝ) * (Real.pi / 3) := by
    intro k hk
    simp only [aR, aL, dite_eq_left hk, one_mul]
    linarith [(A k hk).gap]
  have hstep : ∀ k < n, aL (k + 1) - aR k ≤
      (if merged k then Real.pi / 3 else 0) + 2 * intConc C r (lo + (k + 1)) := by
    intro k hk
    have hk0 : k ≤ n := by omega
    have hk1 : k + 1 ≤ n := by omega
    simp only [aL, aR, dite_eq_left hk0, dite_eq_left hk1]
    let Q : UpperPairAngles C r (lo + k + 1) :=
      { s := (A (k + 1) hk1).s
        l := (A (k + 1) hk1).l
        aR := (A (k + 1) hk1).aR
        aL := (A (k + 1) hk1).aL
        hs := by simpa only [Nat.add_assoc] using (A (k + 1) hk1).hs
        hl := by simpa only [Nat.add_assoc] using (A (k + 1) hk1).hl
        hs_rep := by simpa only [Nat.add_assoc] using (A (k + 1) hk1).hs_rep
        hl_rep := by simpa only [Nat.add_assoc] using (A (k + 1) hk1).hl_rep
        hR_lo := by simpa only [Nat.add_assoc] using (A (k + 1) hk1).hR_lo
        hL_hi := by simpa only [Nat.add_assoc] using (A (k + 1) hk1).hL_hi
        gap := (A (k + 1) hk1).gap }
    cases he : merged k with
    | false =>
      have hp := upperPairAngles_phase (cleanAt_of_cleanStrip hS (by omega))
        (A k hk0) Q (hfree k hk he)
      simpa only [he, Bool.false_eq_true, ↓reduceIte, zero_add, Q, Nat.add_assoc] using hp
    | true =>
      have hright := (A k hk0).hR_lo
      have hleft := Q.hL_hi
      simp only [Q, Nat.add_assoc] at hright hleft
      simp only [↓reduceIte]
      linarith
  have h := (clean_strip_defect_bound_exact n (fun k => intConc C r (lo + k))
    aL aR (fun _ => 1) merged
    (fun k hk => cleanAt_conc_nonneg (cleanAt_of_cleanStrip hS (by omega)))
    hL0 hRn hdrop hstep).2
  have hcounts :
      (∑ k ∈ Finset.range n, if merged k then (0 : ℝ) else 1) +
      (∑ k ∈ Finset.range n, if merged k then (1 : ℝ) else 0) = n := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _k ∈ Finset.range n, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro k _
        cases merged k <;> simp
      _ = n := by simp
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    Nat.cast_add, Nat.cast_one] at h
  have he : (↑n + 1 - (∑ k ∈ Finset.range n, if merged k then (1 : ℝ) else 0) - 1) =
      ∑ k ∈ Finset.range n, if merged k then (0 : ℝ) else 1 := by linarith
  rw [he, pi_div_six_eq_ddeg] at h
  exact concCredit_window hend
    (fun k _ hk => cleanAt_of_cleanStrip hS (by omega)) h

/-- Consecutive free pairs telescope without double-counting their overlapping vertices. -/
theorem consecutive_freePairs_credit (hS : CleanStrip C r) {lo n : ℕ}
    (hend : lo + (n + 2) ≤ intLen C r - 1)
    (hcols : ∀ k, k ≤ n → 2 ≤ (apexUpper C r (lo + k)).card)
    (hfree : ∀ k, k < n →
      Disjoint (apexUpper C r (lo + k)) (apexUpper C r (lo + k + 1))) :
    ConcCredit C r (win C r lo (n + 2)) ((n : ℝ) * (300 * ddeg)) := by
  simpa using two_column_merge_pattern_credit hS hend hcols (fun _ => false)
    (fun k hk _ => hfree k hk)

open Classical in
/-- Oracle-free geometric specialization on an all-`st2` strip. Merge decisions come from
`MergedAt`, and every absent merge contributes one 300-unit curvature credit. -/
theorem all_st2_unmerged_credit (hS : CleanStrip C r) {lo n : ℕ}
    (hend : lo + (n + 2) ≤ intLen C r - 1)
    (hcols : ∀ k, k ≤ n → v10ColState C r (lo + k + 1) = .st2) :
    ConcCredit C r (win C r lo (n + 2))
      ((∑ k ∈ Finset.range n, if MergedAt C r (lo + k + 1) then (0 : ℝ) else 1) *
        (300 * ddeg)) := by
  classical
  have hc : ∀ k, k ≤ n → 2 ≤ (apexUpper C r (lo + k)).card := by
    intro k hk
    simpa only [v10Upper, Nat.add_sub_cancel] using ((v10ColState_st2_iff _).mp (hcols k hk)).ge
  have hp := two_column_merge_pattern_credit hS hend hc
    (fun k => decide (MergedAt C r (lo + k + 1))) (by
      intro k hk hm
      have hn : ¬ MergedAt C r (lo + k + 1) := of_decide_eq_false hm
      have hd := (not_merged_iff_upper_disjoint hS (by omega) (by omega)).mp hn
      simpa only [v10Upper, Nat.add_sub_cancel] using hd)
  simpa only [decide_eq_true_eq] using hp

theorem consecutive_freePairs_le_hReal (hS : CleanStrip C r) {lo n : ℕ}
    (hend : lo + (n + 2) ≤ intLen C r - 1)
    (hcols : ∀ k, k ≤ n → 2 ≤ (apexUpper C r (lo + k)).card)
    (hfree : ∀ k, k < n →
      Disjoint (apexUpper C r (lo + k)) (apexUpper C r (lo + k + 1))) : n ≤ hReal C r :=
  (le_hReal_iff n).mpr
    (concCredit_le_cleanConc (consecutive_freePairs_credit hS hend hcols hfree))

/-! Every theorem in this file is included in the axiom audit. -/
#print axioms cleanAt_of_cleanStrip
#print axioms v10Upper_succ
#print axioms v10Upper_eq
#print axioms v10Upper_card_le_three
#print axioms v10ColState_st0_iff
#print axioms v10ColState_st2_iff
#print axioms v10ColState_st1L_iff
#print axioms v10ColState_st1R_iff
#print axioms v10ColState_st1X_iff
#print axioms v10ColState_st3_iff
#print axioms v10ColState_qExt_le_one
#print axioms v10ColState_qExt_eq
#print axioms freePairHalf_ge
#print axioms freePairHalf_eq_edges
#print axioms sum_halfEdge
#print axioms sum_halfEdge_le
#print axioms twoSpaced_edges_disjoint
#print axioms sum_freePairHalf_eq_edges
#print axioms freePairs_weighted_credit
#print axioms freePairs_weighted_le_cleanConc
#print axioms merged_mem_v10Upper_left
#print axioms merged_mem_v10Upper_right
#print axioms v10Upper_shared_eq
#print axioms merged_iff_upper_inter_nonempty
#print axioms not_merged_iff_upper_disjoint
#print axioms consecutive_merged_ne
#print axioms merged_of_st1L
#print axioms merged_of_st1R
#print axioms st1R_next
#print axioms st1L_prev
#print axioms freePairAt_of_st2_not_merged
#print axioms lFreeAt_of_st2
#print axioms rFreeAt_of_st2
#print axioms l1TauAt_of_st2_freePair
#print axioms r1TauAt_of_st2_freePair
#print axioms three_freePairs_credit
#print axioms three_freePairs_le_cleanConc
#print axioms two_freePairs_disjoint_credit
#print axioms freePairs_count_le_hReal
#print axioms sum_halfEdge_add_endpoints_le
#print axioms leftFlankHalf_ge
#print axioms rightFlankHalf_ge
#print axioms flank_half_sum_le
#print axioms flank_halves_le_cleanConc
#print axioms oneTau_three_zone_credit
#print axioms col3At_of_v10ColState
#print axioms v10_col3_credit
#print axioms h3OneTwoTauL_of_st2_freePair
#print axioms h3OneTwoTauR_of_st2_freePair
#print axioms merged_far_preBody
#print axioms merged_far_firstProc
#print axioms v10Params_flanks
#print axioms v10Params_qExt_le_one
#print axioms v10Params_merge_closes_flanks
#print axioms upperPairAngles_nonempty
#print axioms upperPairAngles_phase
#print axioms two_column_merge_pattern_credit
#print axioms consecutive_freePairs_credit
#print axioms all_st2_unmerged_credit
#print axioms consecutive_freePairs_le_hReal

end Erdos1066.Lower19_72.OuterV10Exact
