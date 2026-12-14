module

public import Erdos1066.Lower19_72_OuterV10Exact

@[expose] public section

/-!
# Geometric external-neighbor bounds for exact v10 execution

The external set below excludes both parent apices and all modeled upper neighbors.
Its cardinal is an actual geometric count. A DP parameter of 2 or 3 is an upper bound
for that count, rather than an assertion that every geometric count equals 2 or 3.

The module derives the actual merged-pair classification, degree-six flank witnesses,
external degree bounds, the geometric `2!!` angular and concavity laws, mixed positive-upper
telescopes (including three-upper columns and arbitrarily long `1X` chains), and separation
of the merged apices on either side of a three-upper column.

The corrected component accounting is `max(kTele, if has60 then 2 else 0)`; disjoint
components add. Every prefix of the actual raw geometric trace constructs composable paths
and disjoint supports, proving its corrected defect total is bounded by `hReal`.

`MergedTCoreU`, `MergedTRunInvU`, and `MergedTTrajU` allow deferred lookahead, preserve
reservation and ownership, and use the unchanged `FixPoolTable` and `RunColParams` types.
The numerical routing lemma bounds charged external neighbors by two whenever an external
neighbor is reserved, or the whole external set already has cardinality at most two.

## Scope of this checkpoint

This is not yet a complete exact executor. The raw geometric control trace is constructed
without a budget oracle, and both its full corrected real-defect bound and normalized
finite-table admission are proved. Open-flank initialization, column-step construction and
preservation, and window/tail executors remain unproved. The arbitrary-length pool runners take actual `RunColStep` witnesses explicitly; they
are not advertised as oracle-free. Raw remembered-merge parameters are sound even after an
apex is closed at `st3`, by a proved score comparison; no replacement table is required.
Reachable-table coverage, control normalization, and left/right free-flank extraction are
proved separately from geometric trace construction. The charged-neighbor lemmas require disjointness from `mergedSupport`.
The two remote-flank escape laws and half-weighted local credits follow from an analytic
unit-arc exclusion. Actual geometric spine paths telescope, and disjoint components sum
the maximum of path credit and an individually witnessed sixty-degree event. Construction of
those paths from the raw trace and admitting its normalized control states are proved.
The two skipped-macro saturation cases have separate geometric credit lemmas.
Prefix-prepaid column semantics preserve actual prefix contacts without a flank chord oracle;
they transport the unchanged raw table checks. Open-flank freshness and the needed distant
merge separation are proved. The old additive Python counter is not identified with this budget.
-/

namespace Erdos1066.Lower19_72.OuterV10Exec

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower19_72.GeomBook
open Erdos1066.Lower19_72.GeomPentagon
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.OuterDecomp
open Erdos1066.Lower19_72.OuterInterval
open Erdos1066.Lower19_72.OuterCleanRun
open Erdos1066.Lower19_72.OuterMergedT
open Erdos1066.Lower19_72.OuterV10Geom
open Erdos1066.Lower19_72.OuterV10Exact
open Erdos1066.Lower19_72.OuterPentagonCredits
open Erdos1066.Lower19_72.OuterGeomDischarge
open Erdos1066.Lower19_72.OuterColGeo
open Erdos1066.Lower19_72.OuterChord
open Erdos1066.Lower19_72.OuterExactOffset
open Erdos1066.Lower19_72.OuterTurnBridge
open Erdos1066.Lower19_72.OuterClassifyBase

open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.ConeChord
open Erdos1066.Lower19_72.CertCheck
open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPRun (DP10 State10 RunFrontier SoundDP10 RunColStep insOpt)
open Erdos1066.Lower19_72.DPM1
open Erdos1066.Lower19_72.DPBridge
open Erdos1066.Lower19_72.DPCorner
open Erdos1066.Lower19_72.DPRuleCheck hiding poolCloseS13
open Erdos1066.Lower19_72.DPPeriodicity
open Erdos1066.Lower19_72.DPEval
open Erdos1066.Lower19_72.OuterStripGeo
open Erdos1066.Lower19_72.OuterClose
open Erdos1066.Lower19_72.OuterChordBridge
open Erdos1066.Lower19_72.OuterWindowBridge
open Erdos1066.Lower19_72.OuterWindowSound
open Erdos1066.Lower19_72.OuterWindowChord
open Erdos1066.Lower19_72.OuterStepBridge
open Erdos1066.Lower19_72.OuterRunBridge
open Erdos1066.Lower19_72.OuterCertRunner
open Erdos1066.Lower19_72.OuterIntervalDP
open Erdos1066.Lower19_72.OuterPreSwap
open Erdos1066.Lower19_72.OuterPrefixDAG
open Erdos1066.Lower19_72.OuterCertVerifier
open Erdos1066.Lower19_72.OuterChordCert
open Erdos1066.Lower19_72.OuterChordWindow
open Erdos1066.Lower19_72.OuterChordApply
open Erdos1066.Lower19_72.OuterRunFix
open Erdos1066.Lower19_72.OuterGeomBridge
open Erdos1066.Lower19_72.OuterWindowExec
open Erdos1066.Lower19_72.OuterWindowSteps
open Erdos1066.Lower19_72.OuterWindowTrans
open Erdos1066.Lower19_72.OuterColSteps
open Erdos1066.Lower19_72.OuterStripExec
open Erdos1066.Lower19_72.OuterStripRun
open Erdos1066.Lower19_72.OuterIntraSep
open Erdos1066.Lower19_72.OuterDispatch
open Erdos1066.Lower19_72.OuterMidCorner
open Erdos1066.Lower19_72.OuterCleanV10
open Erdos1066.Lower19_72.OuterCrossJunc


variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
  {r : Fin (numIntervals C)}

/-- All modeled vertices surrounding the current merged apex. -/
noncomputable def mergedSupport (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (m : ℕ) : Finset Plane :=
  {ivQ C r m, ivQ C r (m + 1)} ∪ v10Upper C r m ∪ v10Upper C r (m + 1)

/-- Neighbors of the merged apex outside the two parents and modeled upper sets. -/
noncomputable def mergedExternal (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (m : ℕ) : Finset Plane :=
  unitNbs M.X (mergedApex C r m) \ mergedSupport C r m

/-- A common neighbor of the merged apex and its left parent is either the other parent
or an upper neighbor of the left column. -/
theorem mergedCommon_left (hS : CleanStrip C r) {m : ℕ}
    (hm : 1 ≤ m) (hend : m + 2 ≤ intLen C r) (ht : MergedAt C r m)
    {u : Plane} (hut : u ∈ unitNbs M.X (mergedApex C r m))
    (huq : u ∈ unitNbs M.X (ivQ C r m)) :
    u = ivQ C r (m + 1) ∨ u ∈ v10Upper C r m := by
  classical
  by_cases he : u = ivQ C r (m + 1)
  · exact Or.inl he
  apply Or.inr
  rw [v10Upper_eq hm]
  refine Finset.mem_sdiff.mpr ⟨huq, ?_⟩
  have hd := (Finset.mem_filter.mp hut).2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  refine ⟨?_, ?_, ?_, he⟩
  · intro h
    exact (p_far_merged hS (le_refl m) hend ht).1 (by rw [h, dist_comm] at hd; exact hd)
  · intro h
    exact (merged_base_far hS hend ht) (by rw [h, dist_comm] at hd; exact hd)
  · intro h
    exact (q_far_merged hS (by omega : m - 1 + 1 ≤ m) hend ht).1
      (by rw [h, dist_comm] at hd; exact hd)

/-- Symmetric common-neighbor classification on the right parent. -/
theorem mergedCommon_right (hS : CleanStrip C r) {m : ℕ}
    (hend : m + 3 ≤ intLen C r) (ht : MergedAt C r m)
    {u : Plane} (hut : u ∈ unitNbs M.X (mergedApex C r m))
    (huq : u ∈ unitNbs M.X (ivQ C r (m + 1))) :
    u = ivQ C r m ∨ u ∈ v10Upper C r (m + 1) := by
  classical
  by_cases he : u = ivQ C r m
  · exact Or.inl he
  apply Or.inr
  rw [v10Upper_eq (by omega)]
  refine Finset.mem_sdiff.mpr ⟨huq, ?_⟩
  have hd := (Finset.mem_filter.mp hut).2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Nat.add_sub_cancel]
  refine ⟨?_, ?_, he, ?_⟩
  · intro h
    exact (merged_base_far hS (by omega) ht) (by rw [h, dist_comm] at hd; exact hd)
  · intro h
    exact (merged_far_p hS (by omega : m + 2 ≤ m + 1 + 1) (by omega) ht).1
      (by rw [h] at hd; exact hd)
  · intro h
    exact (merged_far_q hS (by omega : m + 2 ≤ m + 1 + 1) (by omega) ht).1
      (by rw [h] at hd; exact hd)

/-- Hexagon rigidity supplies a second upper neighbor on the left, adjacent to the merge. -/
theorem merged_deg6_left_flank (hS : CleanStrip C r) {m : ℕ}
    (hm : 1 ≤ m) (hend : m + 2 ≤ intLen C r) (ht : MergedAt C r m)
    (h6 : (unitNbs M.X (mergedApex C r m)).card = 6) :
    ∃ u ∈ v10Upper C r m, u ∈ unitNbs M.X (mergedApex C r m) ∧
      u ≠ mergedApex C r m := by
  have hq : ivQ C r m ∈ unitNbs M.X (mergedApex C r m) :=
    Finset.mem_filter.mpr ⟨ivQ_mem_X C r (hS.htri m (by omega)),
      by rw [dist_comm]; exact mergedApex_dist_left C r m⟩
  obtain ⟨x, y, hxt, hyt, hxq, hyq, hxy, _⟩ := unit_deg6_hexagon_rigidity M.hX hq h6
  have hnx : x ≠ mergedApex C r m := by
    intro he
    have hd := (Finset.mem_filter.mp hxt).2
    rw [he, dist_self] at hd
    exact zero_ne_one hd
  have hny : y ≠ mergedApex C r m := by
    intro he
    have hd := (Finset.mem_filter.mp hyt).2
    rw [he, dist_self] at hd
    exact zero_ne_one hd
  rcases mergedCommon_left hS hm hend ht hxt hxq with hx | hx
  · rcases mergedCommon_left hS hm hend ht hyt hyq with hy | hy
    · exact False.elim (hxy (hx.trans hy.symm))
    · exact ⟨y, hy, hyt, hny⟩
  · exact ⟨x, hx, hxt, hnx⟩

/-- Hexagon rigidity supplies a second upper neighbor on the right, adjacent to the merge. -/
theorem merged_deg6_right_flank (hS : CleanStrip C r) {m : ℕ}
    (hend : m + 3 ≤ intLen C r) (ht : MergedAt C r m)
    (h6 : (unitNbs M.X (mergedApex C r m)).card = 6) :
    ∃ u ∈ v10Upper C r (m + 1), u ∈ unitNbs M.X (mergedApex C r m) ∧
      u ≠ mergedApex C r m := by
  have hq : ivQ C r (m + 1) ∈ unitNbs M.X (mergedApex C r m) :=
    Finset.mem_filter.mpr ⟨ivQ_mem_X C r (hS.htri (m + 1) (by omega)),
      by rw [dist_comm]; exact mergedApex_dist_right C r m⟩
  obtain ⟨x, y, hxt, hyt, hxq, hyq, hxy, _⟩ := unit_deg6_hexagon_rigidity M.hX hq h6
  have hnx : x ≠ mergedApex C r m := by
    intro he
    have hd := (Finset.mem_filter.mp hxt).2
    rw [he, dist_self] at hd
    exact zero_ne_one hd
  have hny : y ≠ mergedApex C r m := by
    intro he
    have hd := (Finset.mem_filter.mp hyt).2
    rw [he, dist_self] at hd
    exact zero_ne_one hd
  rcases mergedCommon_right hS hend ht hxt hxq with hx | hx
  · rcases mergedCommon_right hS hend ht hyt hyq with hy | hy
    · exact False.elim (hxy (hx.trans hy.symm))
    · exact ⟨y, hy, hyt, hny⟩
  · exact ⟨x, hx, hxt, hnx⟩

/-- A degree-six merge forces both columns to have at least two upper neighbors. -/
theorem merged_deg6_upper_counts (hS : CleanStrip C r) {m : ℕ}
    (hm : 1 ≤ m) (hend : m + 3 ≤ intLen C r) (ht : MergedAt C r m)
    (h6 : (unitNbs M.X (mergedApex C r m)).card = 6) :
    2 ≤ (v10Upper C r m).card ∧ 2 ≤ (v10Upper C r (m + 1)).card := by
  obtain ⟨u, hu, _, hune⟩ := merged_deg6_left_flank hS hm (by omega) ht h6
  obtain ⟨v, hv, _, hvne⟩ := merged_deg6_right_flank hS hend ht h6
  exact ⟨Finset.one_lt_card_iff.mpr ⟨u, _, hu,
      merged_mem_v10Upper_left hS hm (by omega) ht, hune⟩,
    Finset.one_lt_card_iff.mpr ⟨v, _, hv, merged_mem_v10Upper_right hS hend ht, hvne⟩⟩

/-- In the five-state regime a degree-six merge can occur only on `(2,2)`. -/
theorem merged_deg6_states (hS : CleanStrip C r) {m : ℕ}
    (hm : 1 ≤ m) (hend : m + 3 ≤ intLen C r) (ht : MergedAt C r m)
    (hL : (v10Upper C r m).card ≤ 2) (hR : (v10Upper C r (m + 1)).card ≤ 2)
    (h6 : (unitNbs M.X (mergedApex C r m)).card = 6) :
    v10ColState C r m = .st2 ∧ v10ColState C r (m + 1) = .st2 := by
  obtain ⟨h1, h2⟩ := merged_deg6_upper_counts hS hm hend ht h6
  exact ⟨(v10ColState_st2_iff _).mpr (by omega),
    (v10ColState_st2_iff _).mpr (by omega)⟩

/-- A merge with either singleton parent column has degree at most five. -/
theorem merged_singleton_deg_le_five (hS : CleanStrip C r) {m : ℕ}
    (hm : 1 ≤ m) (hend : m + 3 ≤ intLen C r) (ht : MergedAt C r m)
    (h1 : (v10Upper C r m).card = 1 ∨ (v10Upper C r (m + 1)).card = 1) :
    (unitNbs M.X (mergedApex C r m)).card ≤ 5 := by
  have hle := M.deg_le_six ht.1
  by_contra hnot
  have h6 : (unitNbs M.X (mergedApex C r m)).card = 6 := by omega
  obtain ⟨hL, hR⟩ := merged_deg6_upper_counts hS hm hend ht h6
  rcases h1 with h1 | h1 <;> omega

/-- The parent apices form a two-element subset of modeled neighbors. -/
theorem merged_parents_subset (hS : CleanStrip C r) {m : ℕ}
    (hend : m + 2 ≤ intLen C r) :
    {ivQ C r m, ivQ C r (m + 1)} ⊆
      unitNbs M.X (mergedApex C r m) ∩ mergedSupport C r m := by
  classical
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
      ⟨ivQ_mem_X C r (hS.htri m (by omega)), by rw [dist_comm]; exact mergedApex_dist_left C r m⟩,
      by simp [mergedSupport]⟩
  · exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
      ⟨ivQ_mem_X C r (hS.htri (m + 1) (by omega)), by rw [dist_comm]; exact mergedApex_dist_right C r m⟩,
      by simp [mergedSupport]⟩

/-- Degree-five merges have at most three external neighbors, without any flank adjacency
assumption. -/
theorem mergedExternal_le_three_of_deg5 (hS : CleanStrip C r) {m : ℕ}
    (hend : m + 2 ≤ intLen C r)
    (h5 : (unitNbs M.X (mergedApex C r m)).card ≤ 5) :
    (mergedExternal C r m).card ≤ 3 := by
  classical
  have hcard := Finset.card_le_card (merged_parents_subset hS hend)
  rw [Finset.card_pair ((ivQ_succ_dist_ge_one C r hS.hT (by omega)).2)] at hcard
  have hsum := Finset.card_sdiff_add_card_inter
    (unitNbs M.X (mergedApex C r m)) (mergedSupport C r m)
  change (unitNbs M.X (mergedApex C r m) \ mergedSupport C r m).card ≤ 3
  omega

/-- Upper neighbors differ from both parent apices. -/
theorem upper_ne_parents {m : ℕ} (hm : 1 ≤ m) {u : Plane}
    (hu : u ∈ v10Upper C r m) :
    u ≠ ivQ C r m ∧ u ≠ ivQ C r (m + 1) := by
  classical
  rw [v10Upper_eq hm] at hu
  have hn := (Finset.mem_sdiff.mp hu).1
  have he := (Finset.mem_sdiff.mp hu).2
  constructor
  · intro h
    have hd := (Finset.mem_filter.mp hn).2
    rw [h, dist_self] at hd
    exact zero_ne_one hd
  · intro h
    exact he (by simp [h])

/-- Degree-six rigidity removes four distinct modeled neighbors, leaving at most two. -/
theorem mergedExternal_le_two_of_deg6 (hS : CleanStrip C r) {m : ℕ}
    (hm : 1 ≤ m) (hend : m + 3 ≤ intLen C r) (ht : MergedAt C r m)
    (h6 : (unitNbs M.X (mergedApex C r m)).card = 6) :
    (mergedExternal C r m).card ≤ 2 := by
  classical
  obtain ⟨u, hu, hut, hune⟩ := merged_deg6_left_flank hS hm (by omega) ht h6
  obtain ⟨v, hv, hvt, _⟩ := merged_deg6_right_flank hS hend ht h6
  have huv : u ≠ v := by
    intro he
    exact hune (v10Upper_shared_eq hS hm (by omega) hu (he ▸ hv))
  have hu0 := (upper_ne_parents hm hu).1
  have hu1 := (upper_ne_parents hm hu).2
  have hv1 := (upper_ne_parents (by omega) hv).1
  have hv0 : v ≠ ivQ C r m := by
    rw [v10Upper_eq (by omega)] at hv
    intro he
    exact (Finset.mem_sdiff.mp hv).2 (by simp [he])
  have hqq := (ivQ_succ_dist_ge_one C r hS.hT (j := m) (by omega)).2
  have hsub : {u, v, ivQ C r m, ivQ C r (m + 1)} ⊆
      unitNbs M.X (mergedApex C r m) ∩ mergedSupport C r m := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | h | h
    · exact Finset.mem_inter.mpr ⟨hut, by simp [mergedSupport, hu]⟩
    · exact Finset.mem_inter.mpr ⟨hvt, by simp [mergedSupport, hv]⟩
    · exact merged_parents_subset hS (by omega) (by simp [h])
    · exact merged_parents_subset hS (by omega) (by simp [h])
  have hcard := Finset.card_le_card hsub
  have hc : ({u, v, ivQ C r m, ivQ C r (m + 1)} : Finset Plane).card = 4 := by
    simp [huv, hu0, hu1, hv0, hv1, hqq]
  rw [hc] at hcard
  have hsum := Finset.card_sdiff_add_card_inter
    (unitNbs M.X (mergedApex C r m)) (mergedSupport C r m)
  change (unitNbs M.X (mergedApex C r m) \ mergedSupport C r m).card ≤ 2
  omega

/-- Every interior merge has at most three external neighbors. This bound needs no
upper-cardinality restriction: the degree-six exception is handled by hexagon rigidity. -/
theorem mergedExternal_le_three (hS : CleanStrip C r) {m : ℕ}
    (hm : 1 ≤ m) (hend : m + 3 ≤ intLen C r) (ht : MergedAt C r m) :
    (mergedExternal C r m).card ≤ 3 := by
  have hle := M.deg_le_six ht.1
  by_cases h6 : (unitNbs M.X (mergedApex C r m)).card = 6
  · exact le_trans (mergedExternal_le_two_of_deg6 hS hm hend ht h6) (by omega)
  · exact mergedExternal_le_three_of_deg5 hS (by omega) (by omega)

/-- An external count of three forces total degree five. -/
theorem mergedExternal_eq_three_deg_five (hS : CleanStrip C r) {m : ℕ}
    (hm : 1 ≤ m) (hend : m + 3 ≤ intLen C r) (ht : MergedAt C r m)
    (he : (mergedExternal C r m).card = 3) :
    (unitNbs M.X (mergedApex C r m)).card = 5 := by
  classical
  have hle := M.deg_le_six ht.1
  have hcard := Finset.card_le_card (merged_parents_subset hS (by omega : m + 2 ≤ intLen C r))
  rw [Finset.card_pair ((ivQ_succ_dist_ge_one C r hS.hT (by omega)).2)] at hcard
  have hsum := Finset.card_sdiff_add_card_inter
    (unitNbs M.X (mergedApex C r m)) (mergedSupport C r m)
  change (unitNbs M.X (mergedApex C r m) \ mergedSupport C r m).card = 3 at he
  by_cases h6 : (unitNbs M.X (mergedApex C r m)).card = 6
  · have htwo := mergedExternal_le_two_of_deg6 hS hm hend ht h6
    change (unitNbs M.X (mergedApex C r m) \ mergedSupport C r m).card ≤ 2 at htwo
    omega
  · omega

/-- Any additional modeled neighbor cuts a degree-five external budget to two. -/
theorem mergedExternal_le_two_of_extra (hS : CleanStrip C r) {m : ℕ}
    (hend : m + 2 ≤ intLen C r)
    (h5 : (unitNbs M.X (mergedApex C r m)).card ≤ 5)
    {u : Plane} (hu : u ∈ unitNbs M.X (mergedApex C r m) ∩ mergedSupport C r m)
    (hu0 : u ≠ ivQ C r m) (hu1 : u ≠ ivQ C r (m + 1)) :
    (mergedExternal C r m).card ≤ 2 := by
  classical
  have hsub : {u, ivQ C r m, ivQ C r (m + 1)} ⊆
      unitNbs M.X (mergedApex C r m) ∩ mergedSupport C r m := by
    intro x hx
    rcases Finset.mem_insert.mp hx with he | he
    · exact he ▸ hu
    · exact merged_parents_subset hS hend he
  have hcard := Finset.card_le_card hsub
  have hc : ({u, ivQ C r m, ivQ C r (m + 1)} : Finset Plane).card = 3 := by
    simp [hu0, hu1, (ivQ_succ_dist_ge_one C r hS.hT (j := m) (by omega)).2]
  rw [hc] at hcard
  have hsum := Finset.card_sdiff_add_card_inter
    (unitNbs M.X (mergedApex C r m)) (mergedSupport C r m)
  change (unitNbs M.X (mergedApex C r m) \ mergedSupport C r m).card ≤ 2
  omega

/-- At external count three, the only adjacent modeled vertices are the two parents. -/
theorem mergedExternal_eq_three_support (hS : CleanStrip C r) {m : ℕ}
    (hm : 1 ≤ m) (hend : m + 3 ≤ intLen C r) (ht : MergedAt C r m)
    (he : (mergedExternal C r m).card = 3) :
    unitNbs M.X (mergedApex C r m) ∩ mergedSupport C r m =
      {ivQ C r m, ivQ C r (m + 1)} := by
  classical
  apply Finset.Subset.antisymm
  · intro u hu
    by_contra hnot
    have hns : u ≠ ivQ C r m ∧ u ∉ ({ivQ C r (m + 1)} : Finset Plane) := by
      simpa only [Finset.mem_insert, not_or] using hnot
    have h0 : u ≠ ivQ C r m := hns.1
    have h1 : u ≠ ivQ C r (m + 1) := by simpa only [Finset.mem_singleton] using hns.2
    have htwo := mergedExternal_le_two_of_extra hS (by omega)
      (le_of_eq (mergedExternal_eq_three_deg_five hS hm hend ht he)) hu h0 h1
    omega
  · exact merged_parents_subset hS (by omega)

/-- At external count three, no left upper neighbor is adjacent to the merged apex. -/
theorem mergedExternal_eq_three_left_nonadj (hS : CleanStrip C r) {m : ℕ}
    (hm : 1 ≤ m) (hend : m + 3 ≤ intLen C r) (ht : MergedAt C r m)
    (he : (mergedExternal C r m).card = 3) {u : Plane} (hu : u ∈ v10Upper C r m) :
    dist (mergedApex C r m) u ≠ 1 := by
  classical
  intro hd
  have huX : u ∈ M.X := (Finset.mem_filter.mp
    (Finset.mem_sdiff.mp ((v10Upper_eq hm) ▸ hu)).1).1
  have hmem : u ∈ unitNbs M.X (mergedApex C r m) ∩ mergedSupport C r m :=
    Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨huX, hd⟩, by simp [mergedSupport, hu]⟩
  rw [mergedExternal_eq_three_support hS hm hend ht he] at hmem
  rcases Finset.mem_insert.mp hmem with h | h
  · exact (upper_ne_parents hm hu).1 h
  · exact (upper_ne_parents hm hu).2 (Finset.mem_singleton.mp h)

/-- At external count three, no right upper neighbor is adjacent to the merged apex. -/
theorem mergedExternal_eq_three_right_nonadj (hS : CleanStrip C r) {m : ℕ}
    (hm : 1 ≤ m) (hend : m + 3 ≤ intLen C r) (ht : MergedAt C r m)
    (he : (mergedExternal C r m).card = 3) {u : Plane}
    (hu : u ∈ v10Upper C r (m + 1)) : dist (mergedApex C r m) u ≠ 1 := by
  classical
  intro hd
  have hupper := (v10Upper_eq (C := C) (r := r) (by omega : 1 ≤ m + 1)) ▸ hu
  have huX : u ∈ M.X := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hupper).1).1
  have hmem : u ∈ unitNbs M.X (mergedApex C r m) ∩ mergedSupport C r m :=
    Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨huX, hd⟩, by simp [mergedSupport, hu]⟩
  rw [mergedExternal_eq_three_support hS hm hend ht he] at hmem
  rcases Finset.mem_insert.mp hmem with h | h
  · exact (Finset.mem_sdiff.mp hupper).2 (by simp [h])
  · exact (upper_ne_parents (by omega) hu).1 (Finset.mem_singleton.mp h)

/-- The numerical DP budget corresponding to the geometric external count.
This does not choose the `1L*` branch: its next-column requirement is a separate condition. -/
noncomputable def mergedBudget (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (m : ℕ) : ℕ := if (mergedExternal C r m).card ≤ 2 then 2 else 3

theorem mergedBudget_two_or_three (m : ℕ) :
    mergedBudget C r m = 2 ∨ mergedBudget C r m = 3 := by
  unfold mergedBudget
  split_ifs <;> simp

theorem mergedExternal_le_budget (hS : CleanStrip C r) {m : ℕ}
    (hm : 1 ≤ m) (hend : m + 3 ≤ intLen C r) (ht : MergedAt C r m) :
    (mergedExternal C r m).card ≤ mergedBudget C r m := by
  unfold mergedBudget
  split_ifs with h
  · exact h
  · exact mergedExternal_le_three hS hm hend ht

theorem mergedBudget_three_iff (hS : CleanStrip C r) {m : ℕ}
    (hm : 1 ≤ m) (hend : m + 3 ≤ intLen C r) (ht : MergedAt C r m) :
    mergedBudget C r m = 3 ↔ (mergedExternal C r m).card = 3 := by
  have hle := mergedExternal_le_three hS hm hend ht
  unfold mergedBudget
  split_ifs <;> omega

/-- Conversion to the charged-neighbor count used by `MergedTColData.htCur_ext`.
The disjointness hypothesis must be supplied by the exact reserve/frontier invariant. -/
theorem merged_charged_le_budget (hS : CleanStrip C r) {m : ℕ}
    (hm : 1 ≤ m) (hend : m + 3 ≤ intLen C r) (ht : MergedAt C r m)
    {charged : Finset Plane} (hd : Disjoint charged (mergedSupport C r m)) :
    (unitNbs M.X (mergedApex C r m) ∩ charged).card ≤ mergedBudget C r m := by
  apply le_trans (Finset.card_le_card ?_) (mergedExternal_le_budget hS hm hend ht)
  intro u hu
  exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hu).1,
    fun hs => Finset.disjoint_left.mp hd (Finset.mem_inter.mp hu).2 hs⟩

/-- A geometric merge uses the right slot of its left column. -/
theorem merged_left_state (hS : CleanStrip C r) {m : ℕ}
    (hm : 1 ≤ m) (hend : m + 3 ≤ intLen C r)
    (hcard : (v10Upper C r m).card ≤ 2) (ht : MergedAt C r m) :
    v10ColState C r m = .st2 ∨ v10ColState C r m = .st1R := by
  have hu := merged_mem_v10Upper_left hS hm (by omega) ht
  have hpos : 0 < (v10Upper C r m).card := Finset.card_pos.mpr ⟨_, hu⟩
  by_cases h2 : (v10Upper C r m).card = 2
  · exact Or.inl ((v10ColState_st2_iff _).mpr h2)
  · have h1 : (v10Upper C r m).card = 1 := by omega
    apply Or.inr
    apply (v10ColState_st1R_iff _).mpr
    refine ⟨h1, ?_, hu⟩
    intro hv
    have hprev := merged_of_st1L hm ((v10ColState_st1L_iff _).mpr ⟨h1, hv⟩)
    have he := Finset.card_le_one.mp h1.le _ hv _ hu
    have hn := consecutive_merged_ne hS (by omega) hprev
    have hi : m - 1 + 1 = m := by omega
    exact hn (by simpa only [hi] using he)

/-- A geometric merge uses the left slot of its right column. -/
theorem merged_right_state (hS : CleanStrip C r) {m : ℕ}
    (hend : m + 3 ≤ intLen C r)
    (hcard : (v10Upper C r (m + 1)).card ≤ 2) (ht : MergedAt C r m) :
    v10ColState C r (m + 1) = .st2 ∨ v10ColState C r (m + 1) = .st1L := by
  have hu := merged_mem_v10Upper_right hS hend ht
  have hpos : 0 < (v10Upper C r (m + 1)).card := Finset.card_pos.mpr ⟨_, hu⟩
  by_cases h2 : (v10Upper C r (m + 1)).card = 2
  · exact Or.inl ((v10ColState_st2_iff _).mpr h2)
  · exact Or.inr ((v10ColState_st1L_iff _).mpr ⟨by omega, by simpa using hu⟩)

/-- All four possible merged pairs, directly from the actual upper sets. -/
theorem merged_pair_states (hS : CleanStrip C r) {m : ℕ}
    (hm : 1 ≤ m) (hend : m + 3 ≤ intLen C r)
    (hL : (v10Upper C r m).card ≤ 2) (hR : (v10Upper C r (m + 1)).card ≤ 2)
    (ht : MergedAt C r m) :
    (v10ColState C r m = .st2 ∨ v10ColState C r m = .st1R) ∧
    (v10ColState C r (m + 1) = .st2 ∨ v10ColState C r (m + 1) = .st1L) :=
  ⟨merged_left_state hS hm hend hL ht, merged_right_state hS hend hR ht⟩

/-- Except for `(2,2)`, merge existence is completely determined by the two states. -/
theorem merged_iff_states (hS : CleanStrip C r) {m : ℕ}
    (hm : 1 ≤ m) (hend : m + 3 ≤ intLen C r)
    (hL : (v10Upper C r m).card ≤ 2) (hR : (v10Upper C r (m + 1)).card ≤ 2) :
    MergedAt C r m ↔
      v10ColState C r m = .st1R ∨ v10ColState C r (m + 1) = .st1L ∨
      (v10ColState C r m = .st2 ∧ v10ColState C r (m + 1) = .st2 ∧
        ¬ Disjoint (v10Upper C r m) (v10Upper C r (m + 1))) := by
  constructor
  · intro ht
    obtain ⟨ha | ha, hb | hb⟩ := merged_pair_states hS hm hend hL hR ht
    · exact Or.inr (Or.inr ⟨ha, hb, fun hd =>
        ((not_merged_iff_upper_disjoint hS hm hend).mpr hd) ht⟩)
    · exact Or.inr (Or.inl hb)
    · exact Or.inl ha
    · exact Or.inl ha
  · rintro (ha | hb | ⟨_, _, hnd⟩)
    · exact merged_of_st1R hm ha
    · simpa only [Nat.add_sub_cancel] using merged_of_st1L (by omega) hb
    · by_contra hn
      exact hnd ((not_merged_iff_upper_disjoint hS hm hend).mp hn)

/-- In the five-state regime, any pair outside the four slot-compatible pairs is unmerged. -/
theorem not_merged_of_incompatible (hS : CleanStrip C r) {m : ℕ}
    (hm : 1 ≤ m) (hend : m + 3 ≤ intLen C r)
    (hL : (v10Upper C r m).card ≤ 2) (hR : (v10Upper C r (m + 1)).card ≤ 2)
    (hbad : ¬ ((v10ColState C r m = .st2 ∨ v10ColState C r m = .st1R) ∧
      (v10ColState C r (m + 1) = .st2 ∨ v10ColState C r (m + 1) = .st1L))) :
    ¬ MergedAt C r m := fun ht => hbad (merged_pair_states hS hm hend hL hR ht)

/-- The merged-rhombus concavity bound is strict at a clean degree-four base vertex. -/
theorem merged_conc_lt_pi_div_three (hS : CleanStrip C r) {m : ℕ}
    (hend : m + 2 ≤ intLen C r) (ht : MergedAt C r m) :
    intConc C r m < Real.pi / 3 := by
  have hA := cleanAt_of_cleanStrip hS hend
  have hcap := (cleanAt_conc_le_600_of_merged hA ht.1 ht.2).2
  rw [← pi_div_three_eq_ddeg] at hcap
  apply lt_of_le_of_ne hcap
  intro he
  have hq := (cleanAt_apex_chord hA).2.1
  rw [he, show Real.pi / 3 + Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
    Real.cos_pi_sub, Real.cos_pi_div_three] at hq
  have hpar : dist (ivP C r (m + 1)) (mergedApex C r m) ^ 2 +
      dist (ivQ C r m) (ivQ C r (m + 1)) ^ 2 =
      2 * dist (ivP C r (m + 1)) (ivQ C r m) ^ 2 +
      2 * dist (ivP C r (m + 1)) (ivQ C r (m + 1)) ^ 2 := by
    unfold mergedApex
    rw [plane_dist_sq, plane_dist_sq, plane_dist_sq, plane_dist_sq]
    simp only [PiLp.add_apply, PiLp.sub_apply]
    ring
  have hL : dist (ivP C r (m + 1)) (ivQ C r m) = 1 := (ivQ_dists C r m).2
  have hR : dist (ivP C r (m + 1)) (ivQ C r (m + 1)) = 1 := (ivQ_dists C r (m + 1)).1
  rw [hL, hR] at hpar
  apply merged_base_far hS hend ht
  change dist (ivQ C r m) (ivQ C r (m + 1)) ^ 2 = _ at hq
  nlinarith [dist_nonneg (x := ivP C r (m + 1)) (y := mergedApex C r m)]

private lemma vec_add_pi (a : ℝ) : uVec (a + Real.pi) = -uVec a := by
  ext i
  fin_cases i <;> simp [uVec, Real.cos_add_pi, Real.sin_add_pi]

private lemma vec_two_pi (a : ℝ) : uVec (a + 2 * Real.pi) = uVec a := by
  ext i
  fin_cases i <;> simp [uVec, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Absolute angular separation on a unit circle. -/
theorem unit_angle_gap {p : Plane} {θ a b : ℝ}
    (hd : 1 ≤ dist (p + uVec (θ + a)) (p + uVec (θ + b))) :
    Real.pi / 3 ≤ |a - b| := by
  have hp := Real.pi_pos
  rcases lt_trichotomy a b with hab | hab | hab
  · rw [abs_of_neg (by linarith)]
    by_cases hspan : b - a < 2 * Real.pi
    · have h := upper_angle_sep_pi_div_three hab hspan hd
      linarith
    · linarith
  · subst b
    rw [dist_self] at hd
    linarith
  · rw [abs_of_pos (by linarith)]
    by_cases hspan : a - b < 2 * Real.pi
    · exact upper_angle_sep_pi_div_three hab hspan (by rwa [dist_comm])
    · linarith

/-- The two parent disks force every external unit neighbor into the upper arc.
The strict rhombus bound rules out the isolated lower point at the sixty-degree limit. -/
theorem merged_unit_sector {p u : Plane} {θ τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ < Real.pi / 3)
    (hu : dist p u = 1)
    (hL : 1 ≤ dist u (p + uVec (θ + (4 * Real.pi / 3 - τ))))
    (hR : 1 ≤ dist u (p + uVec (θ + (-Real.pi / 3)))) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ Real.pi - τ ∧ u = p + uVec (θ + a) := by
  obtain ⟨a, ha0, ha1, hu⟩ := exists_local_uVec_angle θ hu
  have hpi := Real.pi_pos
  have hgR := unit_angle_gap (by simpa only [hu] using hR)
  have hgL := unit_angle_gap (by simpa only [hu] using hL)
  have hlo : 0 ≤ a := by
    rcases le_abs.mp hgR with h | h <;> linarith
  have hR' : 1 ≤ dist (p + uVec (θ + a)) (p + uVec (θ + 5 * Real.pi / 3)) := by
    rw [show θ + 5 * Real.pi / 3 = (θ + (-Real.pi / 3)) + 2 * Real.pi by ring,
      vec_two_pi]
    simpa only [hu] using hR
  have hgR' := unit_angle_gap hR'
  have hhi : a ≤ 4 * Real.pi / 3 := by
    rcases le_abs.mp hgR' with h | h <;> linarith
  refine ⟨a, hlo, ?_, hu⟩
  rcases le_abs.mp hgL with h | h <;> linarith

/-- Exact parent and merge coordinates in the frame of the left triangular edge. -/
theorem merged_coordinates (m : ℕ) :
    let θ := walkAngle C (deg3Idx C r) m
    let τ := intConc C r m
    ivQ C r m = ivP C r (m + 1) + uVec (θ + 2 * Real.pi / 3) ∧
    ivQ C r (m + 1) = ivP C r (m + 1) + uVec (θ + Real.pi / 3 - τ) ∧
    mergedApex C r m = ivP C r (m + 1) + uVec (θ + 2 * Real.pi / 3) +
      uVec (θ + Real.pi / 3 - τ) := by
  dsimp only
  have hL : ivQ C r m = ivP C r (m + 1) +
      uVec (walkAngle C (deg3Idx C r) m + 2 * Real.pi / 3) :=
    qInt_eq_add_uVec_right (edge_uVec_eq C (deg3Idx C r) m)
  have hR : ivQ C r (m + 1) = ivP C r (m + 1) +
      uVec (walkAngle C (deg3Idx C r) (m + 1) + Real.pi / 3) :=
    qInt_eq_add_uVec_left (edge_uVec_eq C (deg3Idx C r) (m + 1))
  have hc := intConc_eq_walkAngle_sub C r m
  have hR' : ivQ C r (m + 1) = ivP C r (m + 1) +
      uVec (walkAngle C (deg3Idx C r) m + Real.pi / 3 - intConc C r m) := by
    rw [hR]
    congr 2
    linarith
  refine ⟨hL, hR', ?_⟩
  unfold mergedApex
  rw [hL, hR']
  abel

/-- Every actual external neighbor has the arc representation required for the `2!!` law. -/
theorem mergedExternal_sector (hS : CleanStrip C r) {m : ℕ}
    (hend : m + 2 ≤ intLen C r) (ht : MergedAt C r m)
    {u : Plane} (hu : u ∈ mergedExternal C r m) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ Real.pi - intConc C r m ∧
      u = mergedApex C r m + uVec (walkAngle C (deg3Idx C r) m + a) := by
  classical
  have hn := (Finset.mem_sdiff.mp hu).1
  have hs := (Finset.mem_sdiff.mp hu).2
  have huX := (Finset.mem_filter.mp hn).1
  have huL : u ≠ ivQ C r m := fun h => hs (by simp [mergedSupport, h])
  have huR : u ≠ ivQ C r (m + 1) := fun h => hs (by simp [mergedSupport, h])
  obtain ⟨hL, hR, htcoord⟩ := merged_coordinates (C := C) (r := r) m
  have hpL : ivQ C r m = mergedApex C r m +
      uVec (walkAngle C (deg3Idx C r) m + (4 * Real.pi / 3 - intConc C r m)) := by
    rw [htcoord, show walkAngle C (deg3Idx C r) m + (4 * Real.pi / 3 - intConc C r m) =
      (walkAngle C (deg3Idx C r) m + Real.pi / 3 - intConc C r m) + Real.pi by ring,
      vec_add_pi, hL]
    abel
  have hpR : ivQ C r (m + 1) = mergedApex C r m +
      uVec (walkAngle C (deg3Idx C r) m + (-Real.pi / 3)) := by
    have hv := vec_add_pi (walkAngle C (deg3Idx C r) m - Real.pi / 3)
    rw [show walkAngle C (deg3Idx C r) m - Real.pi / 3 + Real.pi =
      walkAngle C (deg3Idx C r) m + 2 * Real.pi / 3 by ring] at hv
    rw [htcoord, hv, hR]
    have he : walkAngle C (deg3Idx C r) m + (-Real.pi / 3) =
        walkAngle C (deg3Idx C r) m - Real.pi / 3 := by ring
    rw [he]
    abel
  apply merged_unit_sector (cleanAt_conc_nonneg (cleanAt_of_cleanStrip hS hend))
    (merged_conc_lt_pi_div_three hS hend ht) (Finset.mem_filter.mp hn).2
  · rw [← hpL]
    exact M.hX huX (ivQ_mem_X C r (hS.htri m (by omega))) huL
  · rw [← hpR]
    exact M.hX huX (ivQ_mem_X C r (hS.htri (m + 1) (by omega))) huR

/-- Three distinct real witnesses can be ordered without changing their predicate. -/
private lemma order_three {P : ℝ → Prop} {a b c : ℝ}
    (ha : P a) (hb : P b) (hc : P c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ x y z, P x ∧ P y ∧ P z ∧ x < y ∧ y < z := by
  rcases lt_or_gt_of_ne hab with hab | hab
  · by_cases h : b < c
    · exact ⟨a, b, c, ha, hb, hc, hab, h⟩
    · have hcb : c < b := lt_of_le_of_ne (le_of_not_gt h) hbc.symm
      by_cases h : a < c
      · exact ⟨a, c, b, ha, hc, hb, h, hcb⟩
      · exact ⟨c, a, b, hc, ha, hb, lt_of_le_of_ne (le_of_not_gt h) hac.symm, hab⟩
  · by_cases h : a < c
    · exact ⟨b, a, c, hb, ha, hc, hab, h⟩
    · have hca : c < a := lt_of_le_of_ne (le_of_not_gt h) hac.symm
      by_cases h : b < c
      · exact ⟨b, c, a, hb, hc, ha, h, hca⟩
      · exact ⟨c, b, a, hc, hb, ha, lt_of_le_of_ne (le_of_not_gt h) hbc.symm, hab⟩

/-- Ordered arc witnesses are extracted from the actual three-element external set. -/
theorem mergedExternal_three_angles (hS : CleanStrip C r) {m : ℕ}
    (hend : m + 2 ≤ intLen C r) (ht : MergedAt C r m)
    (he : (mergedExternal C r m).card = 3) :
    ∃ a b c : ℝ, 0 ≤ a ∧ a < b ∧ b < c ∧ c ≤ Real.pi - intConc C r m ∧
      (∀ x ∈ ({a, b, c} : Finset ℝ),
        mergedApex C r m + uVec (walkAngle C (deg3Idx C r) m + x) ∈ mergedExternal C r m) := by
  classical
  obtain ⟨u, v, w, huv, huw, hvw, hset⟩ := Finset.card_eq_three.mp he
  have hu : u ∈ mergedExternal C r m := by simp [hset]
  have hv : v ∈ mergedExternal C r m := by simp [hset]
  have hw : w ∈ mergedExternal C r m := by simp [hset]
  obtain ⟨a, ha0, ha1, hua⟩ := mergedExternal_sector hS hend ht hu
  obtain ⟨b, hb0, hb1, hvb⟩ := mergedExternal_sector hS hend ht hv
  obtain ⟨c, hc0, hc1, hwc⟩ := mergedExternal_sector hS hend ht hw
  let P : ℝ → Prop := fun x => 0 ≤ x ∧ x ≤ Real.pi - intConc C r m ∧
    mergedApex C r m + uVec (walkAngle C (deg3Idx C r) m + x) ∈ mergedExternal C r m
  have ha : P a := ⟨ha0, ha1, hua ▸ hu⟩
  have hb : P b := ⟨hb0, hb1, hvb ▸ hv⟩
  have hc : P c := ⟨hc0, hc1, hwc ▸ hw⟩
  have hab : a ≠ b := fun h => huv (by rw [hua, hvb, h])
  have hac : a ≠ c := fun h => huw (by rw [hua, hwc, h])
  have hbc : b ≠ c := fun h => hvw (by rw [hvb, hwc, h])
  obtain ⟨x, y, z, hx, hy, hz, hxy, hyz⟩ := order_three ha hb hc hab hac hbc
  refine ⟨x, y, z, hx.1, hxy, hyz, hz.2.1, ?_⟩
  intro t htm
  simp only [Finset.mem_insert, Finset.mem_singleton] at htm
  rcases htm with rfl | rfl | rfl
  · exact hx.2.2
  · exact hy.2.2
  · exact hz.2.2

/-- In a two-upper left column, the nonshared upper vertex lies to the left of the merge. -/
theorem merged_left_other_angle (hS : CleanStrip C r) {m : ℕ}
    (hm : 1 ≤ m) (hend : m + 2 ≤ intLen C r) (ht : MergedAt C r m)
    (h2 : (v10Upper C r m).card = 2) :
    ∃ u a, u ∈ v10Upper C r m ∧
      u = ivQ C r m + uVec (walkAngle C (deg3Idx C r) m + a) ∧
      2 * Real.pi / 3 - intConc C r m ≤ a ∧
      a ≤ 2 * Real.pi / 3 + intConc C r (m - 1) ∧ a < Real.pi := by
  obtain ⟨u, hu, hune⟩ := Finset.exists_mem_ne (by omega : 1 < (v10Upper C r m).card)
    (mergedApex C r m)
  have hA := cleanAt_of_cleanStrip hS (by omega : m - 1 + 2 ≤ intLen C r)
  have hB := cleanAt_of_cleanStrip hS (by omega : m - 1 + 1 + 2 ≤ intLen C r)
  obtain ⟨a, hua, ha0, ha1, _, hahi⟩ := apexUpper_sector hA hB u hu
  have hidx : m - 1 + 1 = m := by omega
  simp only [hidx] at hua hahi
  obtain ⟨hL, _, htc⟩ := merged_coordinates (C := C) (r := r) m
  have htq : mergedApex C r m = ivQ C r m +
      uVec (walkAngle C (deg3Idx C r) m + (Real.pi / 3 - intConc C r m)) := by
    rw [htc, hL]
    congr 2
    ring
  have hd := M.hX (apexUpper_mem_X hu) ht.1 hune
  rw [hua, htq] at hd
  have hgap := unit_angle_gap hd
  have hτ := cleanAt_conc_nonneg (cleanAt_of_cleanStrip hS hend)
  refine ⟨u, a, hu, hua, ?_, hahi, ha1⟩
  rcases le_abs.mp hgap with h | h <;> linarith

/-- In a two-upper right column, the nonshared upper vertex lies to the right of the merge. -/
theorem merged_right_other_angle (hS : CleanStrip C r) {m : ℕ}
    (hend : m + 3 ≤ intLen C r) (ht : MergedAt C r m)
    (h2 : (v10Upper C r (m + 1)).card = 2) :
    ∃ u a, u ∈ v10Upper C r (m + 1) ∧
      u = ivQ C r (m + 1) + uVec (walkAngle C (deg3Idx C r) (m + 1) + a) ∧
      Real.pi / 3 - intConc C r (m + 1) ≤ a ∧
      a ≤ Real.pi / 3 + intConc C r m ∧ 0 < a := by
  obtain ⟨u, hu, hune⟩ := Finset.exists_mem_ne
    (by omega : 1 < (v10Upper C r (m + 1)).card) (mergedApex C r m)
  have hA := cleanAt_of_cleanStrip hS (by omega : m + 2 ≤ intLen C r)
  have hB := cleanAt_of_cleanStrip hS (by omega : m + 1 + 2 ≤ intLen C r)
  have hum : u ∈ apexUpper C r m := by simpa only [v10Upper, Nat.add_sub_cancel] using hu
  obtain ⟨a, hua, ha0, ha1, halo, _⟩ := apexUpper_sector hA hB u hum
  obtain ⟨_, hR, htc⟩ := merged_coordinates (C := C) (r := r) m
  have htq : mergedApex C r m = ivQ C r (m + 1) +
      uVec (walkAngle C (deg3Idx C r) (m + 1) + (2 * Real.pi / 3 + intConc C r m)) := by
    rw [htc, hR]
    have hc := intConc_eq_walkAngle_sub C r m
    have he : walkAngle C (deg3Idx C r) (m + 1) + (2 * Real.pi / 3 + intConc C r m) =
        walkAngle C (deg3Idx C r) m + 2 * Real.pi / 3 := by linarith
    rw [he]
    abel
  have hd := M.hX (apexUpper_mem_X hu) ht.1 hune
  rw [hua, htq] at hd
  have hgap := unit_angle_gap hd
  have hτ := cleanAt_conc_nonneg hA
  refine ⟨u, a, hu, hua, halo, ?_, ha0⟩
  rcases le_abs.mp hgap with h | h <;> linarith

/-- Geometric `2!!` law, with all arc and flank witnesses extracted from the actual strip. -/
theorem v10_two_bang_geometry_strict (hS : CleanStrip C r) {m : ℕ}
    (hm : 1 ≤ m) (hend : m + 3 ≤ intLen C r) (ht : MergedAt C r m)
    (hL : v10ColState C r m = .st2) (hR : v10ColState C r (m + 1) = .st2)
    (he : (mergedExternal C r m).card = 3) :
    ∃ u v aL aR, u ∈ v10Upper C r m ∧ v ∈ v10Upper C r (m + 1) ∧
      u = ivQ C r m + uVec (walkAngle C (deg3Idx C r) m + aL) ∧
      v = ivQ C r (m + 1) + uVec (walkAngle C (deg3Idx C r) (m + 1) + aR) ∧
      aR - aL ≤ -2 * Real.pi / 3 + intConc C r m ∧
      600 * ddeg ≤ intConc C r (m - 1) + intConc C r m + intConc C r (m + 1) ∧
      0 < aL ∧ aL < Real.pi ∧ 0 < aR ∧ aR < Real.pi := by
  classical
  obtain ⟨u, aL, hu, hur, haLlo, haLhi, haLpi⟩ := merged_left_other_angle hS hm (by omega) ht
    ((v10ColState_st2_iff _).mp hL)
  obtain ⟨v, aR, hv, hvr, haRlo, haRhi, haR0⟩ := merged_right_other_angle hS hend ht
    ((v10ColState_st2_iff _).mp hR)
  obtain ⟨a, b, c, ha0, hab, hbc, hc1, hmem⟩ := mergedExternal_three_angles hS (by omega) ht he
  obtain ⟨hql, hqr, htc⟩ := merged_coordinates (C := C) (r := r) m
  let w : ℝ → Plane := fun x => mergedApex C r m + uVec (walkAngle C (deg3Idx C r) m + x)
  have hwa : w a ∈ mergedExternal C r m := hmem a (by simp)
  have hwb : w b ∈ mergedExternal C r m := hmem b (by simp)
  have hwc : w c ∈ mergedExternal C r m := hmem c (by simp)
  have hwX {x : ℝ} (hx : w x ∈ mergedExternal C r m) : w x ∈ M.X :=
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1
  have hτ0 := cleanAt_conc_nonneg (cleanAt_of_cleanStrip hS (by omega : m + 2 ≤ intLen C r))
  have hτ1 := merged_conc_lt_pi_div_three hS (by omega) ht
  have hpi := Real.pi_pos
  have hne {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ Real.pi - intConc C r m)
      (hxy : x < y) : w x ≠ w y := by
    intro heq
    have he : uVec (walkAngle C (deg3Idx C r) m + x) =
        uVec (walkAngle C (deg3Idx C r) m + y) := add_left_cancel heq
    have hd : dist (uVec (walkAngle C (deg3Idx C r) m + x))
        (uVec (walkAngle C (deg3Idx C r) m + y)) ^ 2 = 0 := by rw [he, dist_self]; norm_num
    rw [uVec_dist_sq] at hd
    have hc : Real.cos (y - x) < 1 := by
      have hecos := Real.strictAntiOn_cos ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ (show (0 : ℝ) < y - x by linarith)
      simpa only [Real.cos_zero] using hecos
    have harg : (walkAngle C (deg3Idx C r) m + x) -
        (walkAngle C (deg3Idx C r) m + y) = -(y - x) := by ring
    rw [harg, Real.cos_neg] at hd
    linarith
  have hdab := M.hX (hwX hwa) (hwX hwb) (hne ha0 (by linarith) hab)
  have hdbc := M.hX (hwX hwb) (hwX hwc) (hne (by linarith) hc1 hbc)
  have huc : u ≠ w c := by
    intro heq
    exact (Finset.mem_sdiff.mp hwc).2 (by rw [← heq]; simp [mergedSupport, hu])
  have hva : v ≠ w a := by
    intro heq
    exact (Finset.mem_sdiff.mp hwa).2 (by rw [← heq]; simp [mergedSupport, hv])
  have hduc := M.hX (apexUpper_mem_X hu) (hwX hwc) huc
  have hdva := M.hX (apexUpper_mem_X hv) (hwX hwa) hva
  have hθ : walkAngle C (deg3Idx C r) (m + 1) =
      walkAngle C (deg3Idx C r) m - intConc C r m := by
    rw [intConc_eq_walkAngle_sub]
    ring
  dsimp only [w] at hdab hdbc hduc hdva
  rw [htc] at hdab hdbc hduc hdva
  rw [hur, hql] at hduc
  rw [hvr, hqr, hθ] at hdva
  have hcredit := OuterColClassify.shared_t_te3_two_two_ge_sixty hτ0 hτ1.le
    haLlo haLhi haRlo haRhi ha0 hab hbc hc1 (by linarith) (by linarith)
    hdab hdbc hduc hdva
  refine ⟨u, v, aL, aR, hu, hv, hur, hvr, ?_, ?_,
    by linarith, haLpi, haR0, by linarith⟩
  · linarith [hcredit.1]
  · rw [← pi_div_three_eq_ddeg]
    exact hcredit.2

/-- The `2!!` geometric law with the original concise witness interface. -/
theorem v10_two_bang_geometry (hS : CleanStrip C r) {m : ℕ}
    (hm : 1 ≤ m) (hend : m + 3 ≤ intLen C r) (ht : MergedAt C r m)
    (hL : v10ColState C r m = .st2) (hR : v10ColState C r (m + 1) = .st2)
    (he : (mergedExternal C r m).card = 3) :
    ∃ u v aL aR, u ∈ v10Upper C r m ∧ v ∈ v10Upper C r (m + 1) ∧
      u = ivQ C r m + uVec (walkAngle C (deg3Idx C r) m + aL) ∧
      v = ivQ C r (m + 1) + uVec (walkAngle C (deg3Idx C r) (m + 1) + aR) ∧
      aR - aL ≤ -2 * Real.pi / 3 + intConc C r m ∧
      600 * ddeg ≤ intConc C r (m - 1) + intConc C r m + intConc C r (m + 1) := by
  obtain ⟨u, v, aL, aR, hu, hv, hur, hvr, hd, hc, _⟩ :=
    v10_two_bang_geometry_strict hS hm hend ht hL hR he
  exact ⟨u, v, aL, aR, hu, hv, hur, hvr, hd, hc⟩

/-- The individual sixty-degree consequence of the geometric `2!!` law. -/
theorem v10_two_bang_conc (hS : CleanStrip C r) {m : ℕ}
    (hm : 1 ≤ m) (hend : m + 3 ≤ intLen C r) (ht : MergedAt C r m)
    (hL : v10ColState C r m = .st2) (hR : v10ColState C r (m + 1) = .st2)
    (he : (mergedExternal C r m).card = 3) :
    600 * ddeg ≤ intConc C r (m - 1) + intConc C r m + intConc C r (m + 1) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hc⟩ := v10_two_bang_geometry hS hm hend ht hL hR he
  exact hc

/-- The `2!!` geometric credit is supported on precisely the three local base vertices. -/
theorem v10_two_bang_credit (hS : CleanStrip C r) {m : ℕ}
    (hm : 1 ≤ m) (hend : m + 3 ≤ intLen C r) (ht : MergedAt C r m)
    (hL : v10ColState C r m = .st2) (hR : v10ColState C r (m + 1) = .st2)
    (he : (mergedExternal C r m).card = 3) :
    ConcCredit C r (win C r (m - 1) 3) (600 * ddeg) := by
  apply concCredit_window (by omega)
    (fun j _ hj => cleanAt_of_cleanStrip hS (by omega))
  have hcredit := v10_two_bang_conc hS hm hend ht hL hR he
  have h1 : m - 1 + 1 = m := by omega
  have h2 : m - 1 + 2 = m + 1 := by omega
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero, h1, h2] using hcredit

/-- One fixed angular choice for each nonempty upper set; singleton columns have zero drop. -/
structure PositiveUpperAngles (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (m : ℕ) where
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
  gap : (if (apexUpper C r m).card = 2 then (1 : ℝ) else 0) * (Real.pi / 3) ≤ aL - aR

theorem positiveUpperAngles_nonempty {m : ℕ}
    (hA : CleanAt C r m) (hB : CleanAt C r (m + 1))
    (hpos : (apexUpper C r m).Nonempty) : Nonempty (PositiveUpperAngles C r m) := by
  classical
  by_cases h2 : (apexUpper C r m).card = 2
  · let A := Classical.choice (upperPairAngles_nonempty hA hB h2.ge)
    exact ⟨⟨A.s, A.l, A.aR, A.aL, A.hs, A.hl, A.hs_rep, A.hl_rep, A.hR_lo, A.hL_hi,
      by simpa only [h2, ↓reduceIte, one_mul] using A.gap⟩⟩
  · obtain ⟨u, hu⟩ := hpos
    obtain ⟨a, hua, _, _, haR, haL⟩ := apexUpper_sector hA hB u hu
    exact ⟨⟨u, u, a, a, hu, hu, hua, hua, haR, haL, by simp [h2]⟩⟩

/-- Phase transfer across an absent merge, valid also when either upper set is a singleton. -/
theorem positiveUpperAngles_phase {m : ℕ}
    (hB : CleanAt C r (m + 1))
    (P : PositiveUpperAngles C r m) (Q : PositiveUpperAngles C r (m + 1))
    (hdj : Disjoint (apexUpper C r m) (apexUpper C r (m + 1))) :
    Q.aL - P.aR ≤ 2 * intConc C r (m + 1) := by
  have hne : P.s ≠ Q.l := fun he => Finset.disjoint_left.mp hdj P.hs (he ▸ Q.hl)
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

open Classical in
/-- Telescoping geometric credit for mixed singleton and two-upper columns.
The signed count is `number of two-upper columns - number of merges - 1`.
It includes completed `2,1X,...,1X,2` chains but does not count `2!` or `2!!` increments. -/
theorem positive_upper_base_credit (hS : CleanStrip C r) {lo n : ℕ}
    (hend : lo + (n + 2) ≤ intLen C r - 1)
    (hcols : ∀ k, k ≤ n → (apexUpper C r (lo + k)).Nonempty) :
    ConcCredit C r (win C r lo (n + 2))
      (((∑ k ∈ Finset.range (n + 1), if (apexUpper C r (lo + k)).card = 2 then (1 : ℝ) else 0) -
        (∑ k ∈ Finset.range n, if MergedAt C r (lo + k + 1) then (1 : ℝ) else 0) - 1) *
        (300 * ddeg)) := by
  classical
  let A (k : ℕ) (hk : k ≤ n) : PositiveUpperAngles C r (lo + k) :=
    Classical.choice (positiveUpperAngles_nonempty
      (cleanAt_of_cleanStrip hS (by omega))
      (cleanAt_of_cleanStrip hS (by omega)) (hcols k hk))
  let aL (k : ℕ) : ℝ := if h : k ≤ n then (A k h).aL else 0
  let aR (k : ℕ) : ℝ := if h : k ≤ n then (A k h).aR else 0
  let merge (k : ℕ) : Bool := decide (MergedAt C r (lo + k + 1))
  have hL0 : aL 0 ≤ 2 * Real.pi / 3 + intConc C r lo := by
    simpa only [aL, dite_eq_left (Nat.zero_le n), Nat.add_zero] using (A 0 (Nat.zero_le n)).hL_hi
  have hRn : Real.pi / 3 - intConc C r (lo + (n + 1)) ≤ aR n := by
    simpa only [aR, dite_eq_left (Nat.le_refl n), Nat.add_assoc] using (A n (Nat.le_refl n)).hR_lo
  have hdrop : ∀ k ≤ n, aR k ≤ aL k -
      (if (apexUpper C r (lo + k)).card = 2 then (1 : ℝ) else 0) * (Real.pi / 3) := by
    intro k hk
    simp only [aR, aL, dite_eq_left hk]
    linarith [(A k hk).gap]
  have hstep : ∀ k < n, aL (k + 1) - aR k ≤
      (if merge k then Real.pi / 3 else 0) + 2 * intConc C r (lo + (k + 1)) := by
    intro k hk
    have hk0 : k ≤ n := by omega
    have hk1 : k + 1 ≤ n := by omega
    simp only [aL, aR, dite_eq_left hk0, dite_eq_left hk1]
    let Q : PositiveUpperAngles C r (lo + k + 1) :=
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
        gap := by simpa only [Nat.add_assoc] using (A (k + 1) hk1).gap }
    by_cases ht : MergedAt C r (lo + k + 1)
    · have hright := (A k hk0).hR_lo
      have hleft := Q.hL_hi
      simp only [Q, Nat.add_assoc] at hright hleft
      simp only [merge, ht, decide_true, ↓reduceIte]
      linarith
    · have hd := (not_merged_iff_upper_disjoint hS (by omega : 1 ≤ lo + k + 1)
        (by omega : lo + k + 1 + 3 ≤ intLen C r)).mp ht
      simp only [v10Upper, Nat.add_sub_cancel] at hd
      have hp := positiveUpperAngles_phase (cleanAt_of_cleanStrip hS (by omega)) (A k hk0) Q hd
      simp only [merge, ht, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
      simpa only [Q, Nat.add_assoc] using hp
  have h := (clean_strip_defect_bound_exact n (fun k => intConc C r (lo + k)) aL aR
    (fun k => if (apexUpper C r (lo + k)).card = 2 then 1 else 0) merge
    (fun k hk => cleanAt_conc_nonneg (cleanAt_of_cleanStrip hS (by omega)))
    hL0 hRn hdrop hstep).2
  simp only [merge, decide_eq_true_eq, pi_div_six_eq_ddeg] at h
  exact concCredit_window hend (fun k _ hk => cleanAt_of_cleanStrip hS (by omega)) h

/-- Every completed nonempty `2,1X,...,1X,2` chain earns one real-defect credit.
The proof telescopes one consistent angular choice through every singleton column. -/
theorem v10_oneX_chain_credit (hS : CleanStrip C r) {lo n : ℕ}
    (hn : 2 ≤ n) (hend : lo + (n + 2) ≤ intLen C r - 1)
    (hfirst : v10ColState C r (lo + 1) = .st2)
    (hlast : v10ColState C r (lo + n + 1) = .st2)
    (hmid : ∀ k, 0 < k → k < n → v10ColState C r (lo + k + 1) = .st1X) :
    ConcCredit C r (win C r lo (n + 2)) (300 * ddeg) := by
  classical
  have hc0 : (apexUpper C r lo).card = 2 := by
    simpa only [v10Upper, Nat.add_sub_cancel] using (v10ColState_st2_iff _).mp hfirst
  have hcn : (apexUpper C r (lo + n)).card = 2 := by
    simpa only [v10Upper, Nat.add_sub_cancel] using (v10ColState_st2_iff _).mp hlast
  have hcm : ∀ k, 0 < k → k < n → (apexUpper C r (lo + k)).card = 1 := by
    intro k hk0 hkn
    simpa only [v10Upper, Nat.add_sub_cancel] using ((v10ColState_st1X_iff _).mp (hmid k hk0 hkn)).1
  have hpos : ∀ k, k ≤ n → (apexUpper C r (lo + k)).Nonempty := by
    intro k hk
    apply Finset.card_pos.mp
    by_cases hk0 : k = 0
    · simpa only [hk0, Nat.add_zero, hc0] using (show 0 < (2 : ℕ) by omega)
    · by_cases hkn : k = n
      · rw [hkn, hcn]; omega
      · rw [hcm k (by omega) (by omega)]; omega
  have hnone : ∀ k, k < n → ¬ MergedAt C r (lo + k + 1) := by
    intro k hk ht
    by_cases hk0 : k = 0
    · subst k
      have hstate := (v10ColState_st1X_iff _).mp (hmid 1 (by omega) (by omega))
      have hmem := merged_mem_v10Upper_right hS (by omega : lo + 0 + 1 + 3 ≤ intLen C r) ht
      have hidx : lo + 1 + 1 - 1 = lo + 0 + 1 := by omega
      rw [hidx] at hstate
      exact hstate.2.1 (by simpa only [Nat.add_zero] using hmem)
    · have hstate := (v10ColState_st1X_iff _).mp (hmid k (by omega) hk)
      exact hstate.2.2 (merged_mem_v10Upper_left hS (by omega) (by omega) ht)
  have hcount : (∑ k ∈ Finset.range (n + 1),
      if (apexUpper C r (lo + k)).card = 2 then (1 : ℝ) else 0) = 2 := by
    calc
      _ = ∑ k ∈ Finset.range (n + 1),
          ((if k = 0 then (1 : ℝ) else 0) + (if k = n then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro k hk
        have hkn := Finset.mem_range.mp hk
        by_cases hk0 : k = 0
        · subst k
          simp [hc0, show (0 : ℕ) ≠ n by omega]
        · by_cases hkn' : k = n
          · subst k
            simp [hcn, show n ≠ 0 by omega]
          · simp [hk0, hkn', hcm k (by omega) (by omega)]
      _ = 2 := by rw [Finset.sum_add_distrib]; norm_num
  have hmerge : (∑ k ∈ Finset.range n,
      if MergedAt C r (lo + k + 1) then (1 : ℝ) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    simp only [ite_eq_right (hnone k (Finset.mem_range.mp hk))]
  have hcredit := positive_upper_base_credit hS hend hpos
  rw [hcount, hmerge] at hcredit
  norm_num at hcredit
  exact hcredit

/-- A `2!!` column pair forces at least two real thirty-degree units. -/
theorem v10_two_bang_le_hReal (hS : CleanStrip C r) {m : ℕ}
    (hm : 1 ≤ m) (hend : m + 3 ≤ intLen C r) (ht : MergedAt C r m)
    (hL : v10ColState C r m = .st2) (hR : v10ColState C r (m + 1) = .st2)
    (he : (mergedExternal C r m).card = 3) : 2 ≤ hReal C r := by
  apply (le_hReal_iff 2).mpr
  have hc := concCredit_le_cleanConc (v10_two_bang_credit hS hm hend ht hL hR he)
  norm_num
  linarith

/-- On a strip with at most one real defect, every `(2,2)` merge has budget two. -/
theorem v10_two_two_budget_of_hReal_le_one (hS : CleanStrip C r) {m : ℕ}
    (hm : 1 ≤ m) (hend : m + 3 ≤ intLen C r) (ht : MergedAt C r m)
    (hL : v10ColState C r m = .st2) (hR : v10ColState C r (m + 1) = .st2)
    (hreal : hReal C r ≤ 1) : mergedBudget C r m = 2 := by
  rcases mergedBudget_two_or_three (C := C) (r := r) m with h | h
  · exact h
  · have he := (mergedBudget_three_iff hS hm hend ht).mp h
    have hh := v10_two_bang_le_hReal hS hm hend ht hL hR he
    omega

/-- A completed nonempty `1X` chain forces at least one real thirty-degree unit. -/
theorem v10_oneX_chain_le_hReal (hS : CleanStrip C r) {lo n : ℕ}
    (hn : 2 ≤ n) (hend : lo + (n + 2) ≤ intLen C r - 1)
    (hfirst : v10ColState C r (lo + 1) = .st2)
    (hlast : v10ColState C r (lo + n + 1) = .st2)
    (hmid : ∀ k, 0 < k → k < n → v10ColState C r (lo + k + 1) = .st1X) :
    1 ≤ hReal C r := by
  apply (le_hReal_iff 1).mpr
  simpa only [Nat.cast_one, one_mul] using
    concCredit_le_cleanConc (v10_oneX_chain_credit hS hn hend hfirst hlast hmid)

/-- Four upper neighbors are already impossible with two clean endpoint vertices;
the existing upstream bound is stronger than a conditional 120-degree credit. -/
theorem v10Upper_ne_four (hS : CleanStrip C r) {m : ℕ}
    (hm : 1 ≤ m) (hend : m + 2 ≤ intLen C r) : (v10Upper C r m).card ≠ 4 := by
  have h := v10Upper_card_le_three hS hm hend
  omega

/-- A three-upper column separates its two neighboring merged apices by at least sqrt(3). -/
theorem st3_merges_sqrt3 (hS : CleanStrip C r) {m : ℕ}
    (hm : 1 ≤ m) (hend : m + 2 ≤ intLen C r)
    (hst : v10ColState C r m = .st3)
    (hleft : MergedAt C r (m - 1)) (hright : MergedAt C r m) :
    Real.sqrt 3 ≤ dist (mergedApex C r (m - 1)) (mergedApex C r m) := by
  have hidx : m - 1 + 1 = m := by omega
  obtain ⟨_, hqL, htL⟩ := merged_coordinates (C := C) (r := r) (m - 1)
  obtain ⟨hqR, _, htR⟩ := merged_coordinates (C := C) (r := r) m
  have hcc := intConc_eq_walkAngle_sub C r (m - 1)
  simp only [hidx] at hqL htL hcc
  have hL : mergedApex C r (m - 1) = ivQ C r m +
      uVec (walkAngle C (deg3Idx C r) m + (2 * Real.pi / 3 + intConc C r (m - 1))) := by
    have he : walkAngle C (deg3Idx C r) m + (2 * Real.pi / 3 + intConc C r (m - 1)) =
        walkAngle C (deg3Idx C r) (m - 1) + 2 * Real.pi / 3 := by linarith
    rw [htL, hqL, he]
    abel
  have hR : mergedApex C r m = ivQ C r m +
      uVec (walkAngle C (deg3Idx C r) m + (Real.pi / 3 - intConc C r m)) := by
    rw [htR, hqR]
    congr 2
    ring
  have hA := cleanAt_of_cleanStrip hS (by omega : m - 1 + 2 ≤ intLen C r)
  have hB := cleanAt_of_cleanStrip hS (by omega : m - 1 + 1 + 2 ≤ intLen C r)
  have hcard := ((v10ColState_st3_iff hS hm hend).mp hst).ge
  have hc := apexUpper_col3_conc_ge hA hB hcard
  simp only [hidx] at hc
  have hτL := merged_conc_lt_pi_div_three hS (by omega) hleft
  have hτR := merged_conc_lt_pi_div_three hS hend hright
  have hsep := uVec_dist_ge_sqrt3
    (θ₁ := walkAngle C (deg3Idx C r) m + (Real.pi / 3 - intConc C r m))
    (θ₂ := walkAngle C (deg3Idx C r) m + (2 * Real.pi / 3 + intConc C r (m - 1)))
    (by linarith) (by linarith [Real.pi_pos])
  rw [hL, hR, dist_add_left, dist_comm]
  exact hsep

theorem st3_merges_not_adj (hS : CleanStrip C r) {m : ℕ}
    (hm : 1 ≤ m) (hend : m + 2 ≤ intLen C r)
    (hst : v10ColState C r m = .st3)
    (hleft : MergedAt C r (m - 1)) (hright : MergedAt C r m) :
    dist (mergedApex C r (m - 1)) (mergedApex C r m) ≠ 1 := by
  have hsep := st3_merges_sqrt3 hS hm hend hst hleft hright
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp := Real.sqrt_nonneg (3 : ℝ)
  intro he
  rw [he] at hsep
  nlinarith

/-- Corrected per-component real-defect budget: the individual sixty-degree event is
combined with the angular telescope by maximum, never by addition. -/
def runDefect (kTele : ℕ) (has60 : Bool) : ℕ := max kTele (if has60 then 2 else 0)

/-- Combining two credits on the same support by maximum cannot double-count curvature. -/
theorem runDefect_credit {S : Finset (Fin (intLen C r - 1))} {k : ℕ} {has60 : Bool}
    (htele : ConcCredit C r S ((k : ℝ) * (300 * ddeg)))
    (h60 : has60 = true → ConcCredit C r S (600 * ddeg)) :
    ConcCredit C r S ((runDefect k has60 : ℕ) * (300 * ddeg)) := by
  cases hb : has60 with
  | false => simpa [runDefect, hb] using htele
  | true =>
    by_cases hk : 2 ≤ k
    · simpa [runDefect, hb, max_eq_left hk] using htele
    · have hc := h60 hb
      have he : runDefect k true = 2 := by simp [runDefect, max_eq_right (by omega : k ≤ 2)]
      rw [he]
      convert hc using 1; push_cast; ring

/-- Finite addition of genuinely disjoint geometric credits. -/
theorem concCredit_biUnion {I : Finset ℕ}
    {support : ℕ → Finset (Fin (intLen C r - 1))} {credit : ℕ → ℝ}
    (hc : ∀ i ∈ I, ConcCredit C r (support i) (credit i))
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (support i) (support j)) :
    ConcCredit C r (I.biUnion support) (∑ i ∈ I, credit i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.biUnion_empty, Finset.sum_empty] using
      (ConcCredit.empty (C := C) (r := r))
  | @insert i I hi ih =>
    have hci := hc i (Finset.mem_insert_self _ _)
    have hcI := ih (fun j hj => hc j (Finset.mem_insert_of_mem hj))
      (fun j hj k hk hne => hd j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk) hne)
    have hdis : Disjoint (support i) (I.biUnion support) := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hy
      have hne : i ≠ j := fun he => hi (he ▸ hj)
      exact Finset.disjoint_left.mp
        (hd i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj) hne) hx hxj
    simpa only [Finset.biUnion_insert, Finset.sum_insert hi] using hci.union hcI hdis

/-- Concavity support of a positive-upper column component `[first,last]`. -/
noncomputable def runSupport (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (first last : ℕ) : Finset (Fin (intLen C r - 1)) :=
  win C r (first - 1) (last - first + 2)

/-- A zero-upper column between two positive components separates their concavity supports. -/
theorem runSupport_disjoint {a b c d : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hgap : b + 2 ≤ c) :
    Disjoint (runSupport C r a b) (runSupport C r c d) := by
  unfold runSupport
  exact win_disjoint (by omega)

/-- Corrected global real-defect accounting for zero-separated positive-upper components.
The geometric telescope and sixty-degree witnesses are supplied on each component support. -/
theorem segmented_runDefect_le_hReal {I : Finset ℕ} {first last kTele : ℕ → ℕ}
    {has60 : ℕ → Bool}
    (hfirst : ∀ i ∈ I, 1 ≤ first i)
    (hlen : ∀ i ∈ I, first i ≤ last i)
    (hgap : ∀ i ∈ I, ∀ j ∈ I, i < j → last i + 2 ≤ first j)
    (htele : ∀ i ∈ I, ConcCredit C r (runSupport C r (first i) (last i))
      ((kTele i : ℝ) * (300 * ddeg)))
    (h60 : ∀ i ∈ I, has60 i = true →
      ConcCredit C r (runSupport C r (first i) (last i)) (600 * ddeg)) :
    (∑ i ∈ I, runDefect (kTele i) (has60 i)) ≤ hReal C r := by
  have hcredits := concCredit_biUnion
    (fun i hi => runDefect_credit (htele i hi) (h60 i hi)) (by
      intro i hi j hj hne
      rcases lt_or_gt_of_ne hne with hij | hji
      · exact runSupport_disjoint (hfirst i hi) (hlen i hi) (hgap i hi j hj hij)
      · exact (runSupport_disjoint (hfirst j hj) (hlen j hj) (hgap j hj i hi hji)).symm)
  apply (le_hReal_iff _).mpr
  push_cast
  rw [Finset.sum_mul]
  exact concCredit_le_cleanConc hcredits

/-- A sixty-degree column excludes any disjoint thirty-degree credit when `hReal ≤ 2`.
This is the support-based exclusion used on either side of a `ch2B` column. -/
theorem st3_disjoint_credit_excluded (hS : CleanStrip C r) {m : ℕ}
    (hm : 1 ≤ m) (hend : m + 2 ≤ intLen C r) (hst : v10ColState C r m = .st3)
    (hreal : hReal C r ≤ 2) {S : Finset (Fin (intLen C r - 1))}
    (hc : ConcCredit C r S (300 * ddeg))
    (hd : Disjoint (win C r (m - 1) 2) S) : False := by
  have hsum := (v10_col3_credit hS hm hend hst).union hc hd
  have hh : 3 ≤ hReal C r := by
    apply (le_hReal_iff 3).mpr
    have ht := concCredit_le_cleanConc hsum
    norm_num
    linarith
  omega

/-- A `2!!` window excludes any disjoint thirty-degree credit when `hReal ≤ 2`. -/
theorem two_bang_disjoint_credit_excluded (hS : CleanStrip C r) {m : ℕ}
    (hm : 1 ≤ m) (hend : m + 3 ≤ intLen C r) (ht : MergedAt C r m)
    (hL : v10ColState C r m = .st2) (hR : v10ColState C r (m + 1) = .st2)
    (he : (mergedExternal C r m).card = 3) (hreal : hReal C r ≤ 2)
    {S : Finset (Fin (intLen C r - 1))} (hc : ConcCredit C r S (300 * ddeg))
    (hd : Disjoint (win C r (m - 1) 3) S) : False := by
  have hsum := (v10_two_bang_credit hS hm hend ht hL hR he).union hc hd
  have hh : 3 ≤ hReal C r := by
    apply (le_hReal_iff 3).mpr
    have hbound := concCredit_le_cleanConc hsum
    norm_num
    linarith
  omega

/-- Reserving an actual external neighbor reduces the charged budget from three to two.
This is valid for both a pending left lookahead flank and an old right flank. -/
theorem merged_charged_le_two_of_reserved (hS : CleanStrip C r) {m : ℕ}
    (hm : 1 ≤ m) (hend : m + 3 ≤ intLen C r) (ht : MergedAt C r m)
    {charged : Finset Plane} (hd : Disjoint charged (mergedSupport C r m))
    {u : Plane} (hu : u ∈ mergedExternal C r m) (huc : u ∉ charged) :
    (unitNbs M.X (mergedApex C r m) ∩ charged).card ≤ 2 := by
  classical
  have hsub : unitNbs M.X (mergedApex C r m) ∩ charged ⊆ (mergedExternal C r m).erase u := by
    intro v hv
    apply Finset.mem_erase.mpr
    refine ⟨?_, Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hv).1, ?_⟩⟩
    · intro he
      exact huc (he ▸ (Finset.mem_inter.mp hv).2)
    · exact fun hs => Finset.disjoint_left.mp hd (Finset.mem_inter.mp hv).2 hs
  have hc := Finset.card_le_card hsub
  have he := Finset.card_erase_add_one hu
  have h3 := mergedExternal_le_three hS hm hend ht
  omega

/-- Either a small total external count or a reserved external neighbor gives `te = 2`.
The next-column state requirement of a star branch is independent of this numerical fact. -/
theorem merged_charged_le_two_of_route (hS : CleanStrip C r) {m : ℕ}
    (hm : 1 ≤ m) (hend : m + 3 ≤ intLen C r) (ht : MergedAt C r m)
    {charged : Finset Plane} (hd : Disjoint charged (mergedSupport C r m))
    (hroute : (mergedExternal C r m).card ≤ 2 ∨
      ∃ u ∈ mergedExternal C r m, u ∉ charged) :
    (unitNbs M.X (mergedApex C r m) ∩ charged).card ≤ 2 := by
  rcases hroute with hsmall | ⟨u, hu, huc⟩
  · apply le_trans (Finset.card_le_card ?_) hsmall
    intro v hv
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hv).1,
      fun hs => Finset.disjoint_left.mp hd (Finset.mem_inter.mp hv).2 hs⟩
  · exact merged_charged_le_two_of_reserved hS hm hend ht hd hu huc

/-- Angular choices using the full upper cardinality, including column three. -/
structure SpanUpperAngles (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (m : ℕ) where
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
  gap : ((apexUpper C r m).card - 1 : ℕ) * (Real.pi / 3) ≤ aL - aR

theorem spanUpperAngles_nonempty {m : ℕ}
    (hA : CleanAt C r m) (hB : CleanAt C r (m + 1))
    (hpos : (apexUpper C r m).Nonempty) : Nonempty (SpanUpperAngles C r m) := by
  classical
  have hle := apexUpper_card_le_three hA hB
  have hlo := Finset.card_pos.mpr hpos
  by_cases h3 : (apexUpper C r m).card = 3
  · obtain ⟨u, v, w, huv, huw, hvw, hset⟩ := Finset.card_eq_three.mp h3
    have hu : u ∈ apexUpper C r m := by simp [hset]
    have hv : v ∈ apexUpper C r m := by simp [hset]
    have hw : w ∈ apexUpper C r m := by simp [hset]
    obtain ⟨a, hua, ha0, ha1, hal, hah⟩ := apexUpper_sector hA hB u hu
    obtain ⟨b, hvb, hb0, hb1, hbl, hbh⟩ := apexUpper_sector hA hB v hv
    obtain ⟨c, hwc, hc0, hc1, hcl, hch⟩ := apexUpper_sector hA hB w hw
    let point (x : ℝ) := intApex C r (m + 1) + uVec (walkAngle C (deg3Idx C r) (m + 1) + x)
    let P (x : ℝ) := point x ∈ apexUpper C r m ∧ 0 < x ∧ x < Real.pi ∧
      Real.pi / 3 - intConc C r (m + 1) ≤ x ∧ x ≤ 2 * Real.pi / 3 + intConc C r m
    have ha : P a := ⟨by simpa only [point, ← hua] using hu, ha0, ha1, hal, hah⟩
    have hb : P b := ⟨by simpa only [point, ← hvb] using hv, hb0, hb1, hbl, hbh⟩
    have hc : P c := ⟨by simpa only [point, ← hwc] using hw, hc0, hc1, hcl, hch⟩
    obtain ⟨x, y, z, hx, hy, hz, hxy, hyz⟩ := order_three ha hb hc
      (fun he => huv (by rw [hua, hvb, he]))
      (fun he => huw (by rw [hua, hwc, he]))
      (fun he => hvw (by rw [hvb, hwc, he]))
    have hinj {a b : ℝ} (ha : P a) (hb : P b) (hlt : a < b) : point a ≠ point b := by
      intro he
      have hd : dist (point a) (point b) ^ 2 = 0 := by rw [he, dist_self]; norm_num
      dsimp only [point] at hd
      rw [dist_add_left, uVec_dist_sq] at hd
      have hcos : Real.cos (b - a) < 1 := by
        have hc := Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith, by linarith [ha.2.1, hb.2.2.1]⟩ (show (0 : ℝ) < b - a by linarith)
        simpa only [Real.cos_zero] using hc
      have hearg : walkAngle C (deg3Idx C r) (m + 1) + a -
          (walkAngle C (deg3Idx C r) (m + 1) + b) = -(b - a) := by ring
      rw [hearg, Real.cos_neg] at hd
      linarith
    have hdxy := M.hX (apexUpper_mem_X hx.1) (apexUpper_mem_X hy.1) (hinj hx hy hxy)
    have hdyz := M.hX (apexUpper_mem_X hy.1) (apexUpper_mem_X hz.1) (hinj hy hz hyz)
    have hgxy := upper_angle_sep_pi_div_three hxy (by linarith [hx.2.1, hy.2.2.1, Real.pi_pos]) hdxy
    have hgyz := upper_angle_sep_pi_div_three hyz (by linarith [hy.2.1, hz.2.2.1, Real.pi_pos]) hdyz
    refine ⟨⟨point x, point z, x, z, hx.1, hz.1, rfl, rfl, hx.2.2.2.1, hz.2.2.2.2, ?_⟩⟩
    simp only [h3]
    norm_num
    linarith
  · let A := Classical.choice (positiveUpperAngles_nonempty hA hB hpos)
    refine ⟨⟨A.s, A.l, A.aR, A.aL, A.hs, A.hl, A.hs_rep, A.hl_rep, A.hR_lo, A.hL_hi, ?_⟩⟩
    have hg := A.gap
    by_cases h2 : (apexUpper C r m).card = 2
    · simpa [h2] using hg
    · have h1 : (apexUpper C r m).card = 1 := by omega
      simpa [h1] using hg

theorem spanUpperAngles_phase {m : ℕ}
    (hB : CleanAt C r (m + 1))
    (P : SpanUpperAngles C r m) (Q : SpanUpperAngles C r (m + 1))
    (hdj : Disjoint (apexUpper C r m) (apexUpper C r (m + 1))) :
    Q.aL - P.aR ≤ 2 * intConc C r (m + 1) := by
  have hne : P.s ≠ Q.l := fun he => Finset.disjoint_left.mp hdj P.hs (he ▸ Q.hl)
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

open Classical in
/-- Telescoping geometric credit for mixed singleton and two-upper columns.
The signed count is `sum of (upper cardinality - 1) - number of merges - 1`.
A three-upper column contributes two internal angular drops; merged adjacent three-upper
columns therefore are not assigned two disjoint sixty-degree credits. -/
theorem positive_upper_span_credit (hS : CleanStrip C r) {lo n : ℕ}
    (hend : lo + (n + 2) ≤ intLen C r - 1)
    (hcols : ∀ k, k ≤ n → (apexUpper C r (lo + k)).Nonempty) :
    ConcCredit C r (win C r lo (n + 2))
      (((∑ k ∈ Finset.range (n + 1), ((apexUpper C r (lo + k)).card - 1 : ℕ)) -
        (∑ k ∈ Finset.range n, if MergedAt C r (lo + k + 1) then (1 : ℝ) else 0) - 1) *
        (300 * ddeg)) := by
  classical
  let A (k : ℕ) (hk : k ≤ n) : SpanUpperAngles C r (lo + k) :=
    Classical.choice (spanUpperAngles_nonempty
      (cleanAt_of_cleanStrip hS (by omega))
      (cleanAt_of_cleanStrip hS (by omega)) (hcols k hk))
  let aL (k : ℕ) : ℝ := if h : k ≤ n then (A k h).aL else 0
  let aR (k : ℕ) : ℝ := if h : k ≤ n then (A k h).aR else 0
  let merge (k : ℕ) : Bool := decide (MergedAt C r (lo + k + 1))
  have hL0 : aL 0 ≤ 2 * Real.pi / 3 + intConc C r lo := by
    simpa only [aL, dite_eq_left (Nat.zero_le n), Nat.add_zero] using (A 0 (Nat.zero_le n)).hL_hi
  have hRn : Real.pi / 3 - intConc C r (lo + (n + 1)) ≤ aR n := by
    simpa only [aR, dite_eq_left (Nat.le_refl n), Nat.add_assoc] using (A n (Nat.le_refl n)).hR_lo
  have hdrop : ∀ k ≤ n, aR k ≤ aL k -
      (((apexUpper C r (lo + k)).card - 1 : ℕ)) * (Real.pi / 3) := by
    intro k hk
    simp only [aR, aL, dite_eq_left hk]
    linarith [(A k hk).gap]
  have hstep : ∀ k < n, aL (k + 1) - aR k ≤
      (if merge k then Real.pi / 3 else 0) + 2 * intConc C r (lo + (k + 1)) := by
    intro k hk
    have hk0 : k ≤ n := by omega
    have hk1 : k + 1 ≤ n := by omega
    simp only [aL, aR, dite_eq_left hk0, dite_eq_left hk1]
    let Q : SpanUpperAngles C r (lo + k + 1) :=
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
        gap := by simpa only [Nat.add_assoc] using (A (k + 1) hk1).gap }
    by_cases ht : MergedAt C r (lo + k + 1)
    · have hright := (A k hk0).hR_lo
      have hleft := Q.hL_hi
      simp only [Q, Nat.add_assoc] at hright hleft
      simp only [merge, ht, decide_true, ↓reduceIte]
      linarith
    · have hd := (not_merged_iff_upper_disjoint hS (by omega : 1 ≤ lo + k + 1)
        (by omega : lo + k + 1 + 3 ≤ intLen C r)).mp ht
      simp only [v10Upper, Nat.add_sub_cancel] at hd
      have hp := spanUpperAngles_phase (cleanAt_of_cleanStrip hS (by omega)) (A k hk0) Q hd
      simp only [merge, ht, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
      simpa only [Q, Nat.add_assoc] using hp
  have h := (clean_strip_defect_bound_exact n (fun k => intConc C r (lo + k)) aL aR
    (fun k => ((apexUpper C r (lo + k)).card - 1 : ℕ)) merge
    (fun k hk => cleanAt_conc_nonneg (cleanAt_of_cleanStrip hS (by omega)))
    hL0 hRn hdrop hstep).2
  simp only [merge, decide_eq_true_eq, pi_div_six_eq_ddeg] at h
  apply concCredit_window hend (fun k _ hk => cleanAt_of_cleanStrip hS (by omega))
  simpa only [Nat.cast_sum] using h

private lemma mt_mem_insOpt {o : Option Plane} {s : Finset Plane} {x : Plane} :
    x ∈ insOpt o s ↔ o = some x ∨ x ∈ s := by
  classical
  cases o with
  | none => simp [insOpt]
  | some v => simp [insOpt, eq_comm]

private lemma mt_mem_runDeferred {M : MinimalCounterexample19_72} (F : RunFrontier M) (x : Plane) :
    x ∈ runDeferred F ↔
      x = F.pPrev ∨ x = F.qPrev ∨ F.tPrev = some x ∨ F.sPrev = some x ∨ F.rCur = some x ∨
        F.rNext = some x := by
  classical
  simp [runDeferred, mt_mem_insOpt]

/-- Extended merged-run core: lookahead may be deferred, and the current merged apex
may be adjacent to that lookahead. No upstream invariant is changed. -/
structure MergedTCoreU {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (E m : ℕ) (Wx U : Finset Plane) (F : RunFrontier M) : Prop where
  hm_pos : 1 ≤ m
  hm_end : m + 2 ≤ E
  hend : E ≤ intLen C r
  hcov : RunFrontierCov C F (intVert C r m)
  hqPrev : F.qPrev = ivQ C r m
  hrNext_spec : ∀ u, F.rNext = some u → u ∉ Wx ∧ u ∉ runFutureSet C r E m
  htPrev_spec : ∀ t0, F.tPrev = some t0 →
    t0 ∉ Wx ∧ unitNbs M.X t0 ⊆ insert F.qPrev (insOpt F.rNext (F.charged ∪ U))
  hsPrev_spec : ∀ u, F.sPrev = some u →
    u ∉ Wx ∧ u ∉ runFutureSet C r E m ∧ dist (ivQ C r (m + 1)) u ≠ 1
  hrCur_spec : ∀ u, F.rCur = some u →
    u ∉ Wx ∧ u ∉ runFutureSet C r E m ∧ dist (ivQ C r (m + 1)) u ≠ 1
  hpPrev_nbs : unitNbs M.X F.pPrev ⊆ insert (ivP C r (m + 1)) (insert F.qPrev F.charged)
  hcompl : RunCompl F (Wx ∪ runFutureSet C r E m ∪ U)
  hfresh : ∀ y ∈ runFutureSet C r E m, y ∉ F.proc ∧ y ∉ F.charged
  hU : ∀ u ∈ U, u ∈ M.X ∧ u ∉ F.proc ∧ u ∉ F.charged ∧ u ∉ runDeferred F ∧ u ∉ Wx ∧
    u ∉ runFutureSet C r E m
  hWx_sep : ∀ y ∈ Wx, (∀ j, j + 2 ≤ E → dist (ivQ C r j) y ≠ 1 ∧ ivQ C r j ≠ y) ∧
    (∀ j, j ≤ E → ivP C r j ≠ y)
  hWx_ch : ∀ y ∈ Wx, y ∉ F.charged
  hproc_ch : ∀ x ∈ F.proc, x ≠ F.pPrev → x ≠ F.qPrev → F.tPrev ≠ some x →
    x ∈ F.charged ∨ ∀ j, m ≤ j → j < E → dist x (ivQ C r j) ≠ 1

/-- The active boundary vertex of a `MergedTCoreU` frontier is `p_m`. -/
theorem MergedTCoreU.hpPrev {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {E m : ℕ} {Wx U : Finset Plane} {F : RunFrontier M}
    (h : MergedTCoreU C r E m Wx U F) : F.pPrev = ivP C r m :=
  h.hcov.hpPrev

/-- A closed processed vertex is never adjacent to an un-charged, non-deferred vertex. -/
theorem MergedTCoreU.closed_far {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {E m : ℕ} {Wx U : Finset Plane} {F : RunFrontier M}
    (h : MergedTCoreU C r E m Wx U F) {x : Plane} (hx : x ∈ F.proc)
    (hact : ¬ runIsActive F x) {y : Plane} (hyX : y ∈ M.X) (hyc : y ∉ F.charged)
    (hyd : y ∉ runDeferred F) : dist x y ≠ 1 := by
  intro hd
  rcases Finset.mem_union.mp
    (h.hcov.hcov_inner x hx hact (Finset.mem_filter.mpr ⟨hyX, hd⟩)) with hc | hdf
  · exact hyc hc
  · exact hyd hdf

/-- Reserved run vertices are not deferred. -/
theorem MergedTCoreU.fut_not_deferred {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {E m : ℕ} {Wx U : Finset Plane} {F : RunFrontier M}
    (h : MergedTCoreU C r E m Wx U F) {y : Plane} (hy : y ∈ runFutureSet C r E m) :
    y ∉ runDeferred F := by
  intro hdf
  rcases (mt_mem_runDeferred F y).mp hdf with h1 | h1 | h1 | h1 | h1 | h1
  · exact (h.hfresh y hy).1 (h1 ▸ F.hp_mem)
  · exact (h.hfresh y hy).1 (h1 ▸ F.hq_mem)
  · exact (h.hfresh y hy).1 (F.ht_mem y h1).1
  · exact (h.hsPrev_spec y h1).2.1 hy
  · exact (h.hrCur_spec y h1).2.1 hy
  · exact (h.hrNext_spec y h1).2 hy

/-- Under `MergedTCoreU`, a closed processed vertex is never adjacent to a reserved run vertex. -/
theorem MergedTCoreU.sep_future {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {E m : ℕ} {Wx U : Finset Plane} {F : RunFrontier M}
    (h : MergedTCoreU C r E m Wx U F) {x : Plane} (hx : x ∈ F.proc)
    (hact : ¬ runIsActive F x) {y : Plane} (hy : y ∈ runFutureSet C r E m) : dist x y ≠ 1 :=
  h.closed_far hx hact ((mem_runFutureSet_iff C r E m).mp hy).1 (h.hfresh y hy).2
    (h.fut_not_deferred hy)

/-- **Separation of reserved upper vertices.** A processed neighbor of a reserved vertex `u ∈ U`
is the active apex `q_m` or the deferred merged apex `t_{m-1}`. -/
theorem MergedTCoreU.reserved_far {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {E m : ℕ} {Wx U : Finset Plane} {F : RunFrontier M}
    (h : MergedTCoreU C r E m Wx U F) {u : Plane} (hu : u ∈ U) {x : Plane} (hx : x ∈ F.proc)
    (hd : dist x u = 1) : x = F.qPrev ∨ F.tPrev = some x := by
  classical
  obtain ⟨huX, huP, huC, huD, -, huF⟩ := h.hU u hu
  by_cases hxq : x = F.qPrev
  · exact Or.inl hxq
  by_cases hxt : F.tPrev = some x
  · exact Or.inr hxt
  exfalso
  by_cases hxp : x = F.pPrev
  · have hmem : u ∈ unitNbs M.X F.pPrev :=
      Finset.mem_filter.mpr ⟨huX, by rw [← hxp]; exact hd⟩
    have h3 := h.hpPrev_nbs hmem
    simp only [Finset.mem_insert] at h3
    rcases h3 with h3 | h3 | h3
    · exact huF (by rw [h3]; exact ivP_mem_runFutureSet C r le_rfl (by have := h.hm_end; omega))
    · exact huP (by rw [h3]; exact F.hq_mem)
    · exact huC h3
  · refine h.closed_far hx ?_ huX huC huD hd
    rintro (h1 | h1 | h1)
    · exact hxp h1
    · exact hxq h1
    · exact hxt h1

/-- Every unit neighbor of a remaining apex `q_j` (`m ≤ j < E`) is reserved (`Wx`, run, `U`),
deferred, or already charged. -/
theorem MergedTCoreU.q_nbs {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {E m : ℕ} {Wx U : Finset Plane} {F : RunFrontier M}
    (hinv : MergedTCoreU C r E m Wx U F) {j : ℕ} (hj : m ≤ j) (hj' : j < E)
    {v : Plane} (hv : v ∈ unitNbs M.X (ivQ C r j)) :
    v ∈ Wx ∨ v ∈ runFutureSet C r E m ∨ v ∈ U ∨ v ∈ runDeferred F ∨ v ∈ F.charged := by
  classical
  have hvX : v ∈ M.X := (Finset.mem_filter.mp hv).1
  have hdv : dist (ivQ C r j) v = 1 := (Finset.mem_filter.mp hv).2
  by_cases hvWx : v ∈ Wx
  · exact Or.inl hvWx
  by_cases hvW : v ∈ runFutureSet C r E m
  · exact Or.inr (Or.inl hvW)
  by_cases hvU : v ∈ U
  · exact Or.inr (Or.inr (Or.inl hvU))
  by_cases hvP : v ∈ F.proc
  · by_cases hvp : v = F.pPrev
    · exact Or.inr (Or.inr (Or.inr (Or.inl ((mt_mem_runDeferred F v).mpr (Or.inl hvp)))))
    by_cases hvq : v = F.qPrev
    · exact Or.inr (Or.inr (Or.inr (Or.inl ((mt_mem_runDeferred F v).mpr (Or.inr (Or.inl hvq))))))
    by_cases hvt : F.tPrev = some v
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        ((mt_mem_runDeferred F v).mpr (Or.inr (Or.inr (Or.inl hvt)))))))
    rcases hinv.hproc_ch v hvP hvp hvq hvt with hc | hfar
    · exact Or.inr (Or.inr (Or.inr (Or.inr hc)))
    · exact absurd (by rwa [dist_comm]) (hfar j hj hj')
  · have hcd := hinv.hcompl v hvX (fun h => by
      rcases Finset.mem_union.mp h with h | h
      · rcases Finset.mem_union.mp h with h | h
        · exact hvWx h
        · exact hvW h
      · exact hvU h) hvP
    rcases Finset.mem_union.mp hcd with hc | hd
    · exact Or.inr (Or.inr (Or.inr (Or.inr hc)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hd)))

/-- The original no-lookahead invariant embeds in the extended invariant. -/
theorem MergedTCore.toCoreU {E m : ℕ} {Wx U : Finset Plane} {F : RunFrontier M}
    (h : MergedTCore C r E m Wx U F) : MergedTCoreU C r E m Wx U F where
  hm_pos := h.hm_pos
  hm_end := h.hm_end
  hend := h.hend
  hcov := h.hcov
  hqPrev := h.hqPrev
  hrNext_spec := fun u hu => by rw [h.hrNext_spec] at hu; cases hu
  htPrev_spec := fun t ht => ⟨(h.htPrev_spec t ht).1, by
    simpa only [h.hrNext_spec, insOpt] using (h.htPrev_spec t ht).2⟩
  hsPrev_spec := h.hsPrev_spec
  hrCur_spec := h.hrCur_spec
  hpPrev_nbs := h.hpPrev_nbs
  hcompl := h.hcompl
  hfresh := h.hfresh
  hU := h.hU
  hWx_sep := h.hWx_sep
  hWx_ch := h.hWx_ch
  hproc_ch := h.hproc_ch

/-- Once lookahead is empty, the original merged-run consumers apply unchanged. -/
theorem MergedTCoreU.toCore {E m : ℕ} {Wx U : Finset Plane} {F : RunFrontier M}
    (h : MergedTCoreU C r E m Wx U F) (hrn : F.rNext = none) :
    MergedTCore C r E m Wx U F where
  hm_pos := h.hm_pos
  hm_end := h.hm_end
  hend := h.hend
  hcov := h.hcov
  hqPrev := h.hqPrev
  hrNext_spec := hrn
  htPrev_spec := fun t ht => ⟨(h.htPrev_spec t ht).1, by
    simpa only [hrn, insOpt] using (h.htPrev_spec t ht).2⟩
  hsPrev_spec := h.hsPrev_spec
  hrCur_spec := h.hrCur_spec
  hpPrev_nbs := h.hpPrev_nbs
  hcompl := h.hcompl
  hfresh := h.hfresh
  hU := h.hU
  hWx_sep := h.hWx_sep
  hWx_ch := h.hWx_ch
  hproc_ch := h.hproc_ch

/-- Window ownership paired with the lookahead-capable core. -/
structure MergedTRunInvU (C : OuterBoundary M.X)
    (nodeGeom : Nat → GeomBlockSpec) (r0 : Fin (numIntervals C)) (rule : RuleSpec)
    (t endIdx m : Nat) (U : Finset Plane) (F : RunFrontier M) : Prop where
  core : MergedTCoreU C (cycShift (numIntervals_pos C) r0 t) endIdx m
    (cleanWx C nodeGeom r0 rule t) U F
  hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
    (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F.proc

theorem MergedTRunInv.toInvU {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)}
    {rule : RuleSpec} {t E m : ℕ} {U : Finset Plane} {F : RunFrontier M}
    (h : MergedTRunInv C nodeGeom r0 rule t E m U F) :
    MergedTRunInvU C nodeGeom r0 rule t E m U F := ⟨MergedTCore.toCoreU h.core, h.hown⟩

theorem MergedTRunInvU.toInv {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)}
    {rule : RuleSpec} {t E m : ℕ} {U : Finset Plane} {F : RunFrontier M}
    (h : MergedTRunInvU C nodeGeom r0 rule t E m U F) (hrn : F.rNext = none) :
    MergedTRunInv C nodeGeom r0 rule t E m U F := ⟨h.core.toCore hrn, h.hown⟩

/-- Reserving additional vertices also preserves the extended lookahead invariant. -/
theorem mergedTCoreU_reserve {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {E m : ℕ} {Wx U : Finset Plane} {F : RunFrontier M}
    {P : List DP10} (h : MergedTCoreU C r E m Wx U F) (hP : SoundPool10 F P)
    {R : Finset Plane} (hR : ReserveOK C r E m Wx F R) :
    MergedTCoreU C r E m Wx (U ∪ R) (eraseChargedRun F R) ∧
      SoundPool10 (eraseChargedRun F R) P := by
  classical
  have hch : ∀ v, v ∈ (eraseChargedRun F R).charged ↔ v ∈ F.charged ∧ v ∉ R := fun v =>
    Finset.mem_sdiff
  have hprocR : ∀ v ∈ F.proc, v ∉ R := fun v hv hvR => (hR v hvR).2.1 hv
  have hdefer : runDeferred (eraseChargedRun F R) = runDeferred F := rfl
  have hfarR : ∀ x ∈ F.proc, x ≠ F.qPrev → F.tPrev ≠ some x →
      ∀ v ∈ unitNbs M.X x, v ∉ R := by
    intro x hx hxq hxt v hv hvR
    exact (hR v hvR).2.2.2.2.2 x hx hxq hxt (Finset.mem_filter.mp hv).2
  refine ⟨?_, soundPool10_preSwap R hP⟩
  refine
    { hm_pos := h.hm_pos
      hm_end := h.hm_end
      hend := h.hend
      hcov := ⟨h.hcov.hpPrev, h.hcov.hpPrev2_proc,
        (hch _).mpr ⟨h.hcov.hpPrev2_ch, hprocR _ h.hcov.hpPrev2_proc⟩, ?_⟩
      hqPrev := h.hqPrev
      hrNext_spec := h.hrNext_spec
      htPrev_spec := ?_
      hsPrev_spec := h.hsPrev_spec
      hrCur_spec := h.hrCur_spec
      hpPrev_nbs := ?_
      hcompl := ?_
      hfresh := fun y hy => ⟨(h.hfresh y hy).1, fun hc => (h.hfresh y hy).2 ((hch y).mp hc).1⟩
      hU := ?_
      hWx_sep := h.hWx_sep
      hWx_ch := fun y hy hc => h.hWx_ch y hy ((hch y).mp hc).1
      hproc_ch := ?_ }
  · -- coverage of closed vertices
    intro x hx hact v hv
    have hact' : ¬ runIsActive F x := hact
    rw [hdefer]
    rcases Finset.mem_union.mp (h.hcov.hcov_inner x hx hact' hv) with hc | hd
    · refine Finset.mem_union_left _ ((hch v).mpr ⟨hc, ?_⟩)
      exact hfarR x hx (fun h1 => hact' (Or.inr (Or.inl h1)))
        (fun h1 => hact' (Or.inr (Or.inr h1))) v hv
    · exact Finset.mem_union_right _ hd
  · -- deferred merged apex
    intro t0 h0
    refine ⟨(h.htPrev_spec t0 h0).1, ?_⟩
    intro v hv
    have h3 := (h.htPrev_spec t0 h0).2 hv
    rcases Finset.mem_insert.mp h3 with h3 | h3
    · exact Finset.mem_insert.mpr (Or.inl h3)
    · refine Finset.mem_insert_of_mem ?_
      rcases mt_mem_insOpt.mp h3 with hrn | h3
      · exact mt_mem_insOpt.mpr (Or.inl hrn)
      · apply mt_mem_insOpt.mpr
        apply Or.inr
        rcases Finset.mem_union.mp h3 with h3 | h3
        · by_cases hvR : v ∈ R
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ hvR)
          · exact Finset.mem_union_left _ ((hch v).mpr ⟨h3, hvR⟩)
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ h3)
  · -- neighbors of `p_m`
    intro v hv
    have h3 := h.hpPrev_nbs hv
    simp only [Finset.mem_insert] at h3 ⊢
    rcases h3 with h3 | h3 | h3
    · exact Or.inl h3
    · exact Or.inr (Or.inl h3)
    · refine Or.inr (Or.inr ((hch v).mpr ⟨h3, ?_⟩))
      exact hfarR F.pPrev F.hp_mem F.hpq_ne (fun h1 => (F.ht_mem _ h1).2.2.1 rfl) v hv
  · -- complement coverage
    intro v hvX hvW hvP
    have hvR : v ∉ R := fun hr =>
      hvW (Finset.mem_union_right _ (Finset.mem_union_right _ hr))
    have hcd := h.hcompl v hvX (fun hw => by
      rcases Finset.mem_union.mp hw with hw | hw
      · exact hvW (Finset.mem_union_left _ hw)
      · exact hvW (Finset.mem_union_right _ (Finset.mem_union_left _ hw))) hvP
    rw [hdefer]
    rcases Finset.mem_union.mp hcd with hc | hd
    · exact Finset.mem_union_left _ ((hch v).mpr ⟨hc, hvR⟩)
    · exact Finset.mem_union_right _ hd
  · -- reserved vertices
    intro u hu
    rw [hdefer]
    rcases Finset.mem_union.mp hu with hu | hu
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.hU u hu
      exact ⟨h1, h2, fun hc => h3 ((hch u).mp hc).1, h4, h5, h6⟩
    · obtain ⟨h1, h2, h3, h4, h5, -⟩ := hR u hu
      exact ⟨h1, h2, fun hc => ((hch u).mp hc).2 hu, h3, h4, h5⟩
  · -- closed processed vertices
    intro x hx hxp hxq hxt
    rcases h.hproc_ch x hx hxp hxq hxt with hc | hfar
    · exact Or.inl ((hch x).mpr ⟨hc, hprocR x hx⟩)
    · exact Or.inr hfar

/-- Trajectory data with both optional interaction flags and explicit deferred lookahead. -/
structure MergedTTrajU extends MergedTTraj where
  uS : ℕ → Bool
  rNN : ℕ → Option Plane
  rP : ℕ → Option Plane

/-- Uses the unchanged parameter type accepted by `FixPoolTable`. -/
def MergedTTrajU.params (τ : MergedTTrajU) (k : ℕ) : RunColParams :=
  ⟨τ.st3 k, (τ.tP k).isSome, (τ.tC k).isSome, τ.uS k, (τ.rNN k).isSome,
    (τ.sP k).isSome, (τ.sN k).isSome, (τ.rC k).isSome, (τ.rN k).isSome,
    τ.cl k, τ.te k, τ.qe k⟩

structure MergedTTrajU.Linked (τ : MergedTTrajU) (L : ℕ) : Prop extends τ.toMergedTTraj.Linked L where
  hrP : ∀ k < L, τ.rP (k + 1) = τ.rNN k
  hcarry : ∀ k < L, ∀ u, τ.rP k = some u → τ.rN k = some u

/-- One-step pool soundness with arbitrary `u_s`, `u_r`, and explicit lookahead.
Geometric construction of the `RunColStep` is a separate obligation. -/
theorem mergedTTrajU_edge_sound (T : FixPoolTable) (hT : T.closedOK = true)
    (τ : MergedTTrajU) {k : ℕ} {F : RunFrontier M}
    (S : RunColStep F (τ.st3 k) ((τ.tP k).isSome) ((τ.tC k).isSome)
      (τ.uS k) ((τ.rNN k).isSome) ((τ.sP k).isSome) ((τ.sN k).isSome)
      ((τ.rC k).isSome) ((τ.rN k).isSome) (τ.cl k) (τ.te k) (τ.qe k))
    (hP : SoundPool10 F (T.poolAt (τ.ctrl k)))
    (hedge : (τ.ctrl k, τ.ctrl (k + 1), τ.params k) ∈ T.edges) :
    SoundPool10 S.nextFrontier (T.poolAt (τ.ctrl (k + 1))) :=
  soundPool10_of_checkFixEdge_eq S rfl hP (T.edge_sound hT hedge)

/-- Window-level reservation preserves ownership and the pool with pending lookahead. -/
theorem mergedTRunInvU_reserve {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)}
    {rule : RuleSpec} {t E m : ℕ} {U R : Finset Plane} {F : RunFrontier M} {P : List DP10}
    (h : MergedTRunInvU C nodeGeom r0 rule t E m U F) (hP : SoundPool10 F P)
    (hR : ReserveOK C (cycShift (numIntervals_pos C) r0 t) E m
      (cleanWx C nodeGeom r0 rule t) F R) :
    MergedTRunInvU C nodeGeom r0 rule t E m (U ∪ R) (eraseChargedRun F R) ∧
      SoundPool10 (eraseChargedRun F R) P := by
  obtain ⟨hc, hP'⟩ := mergedTCoreU_reserve h.core hP hR
  exact ⟨⟨hc, h.hown⟩, hP'⟩

/-- Parameter compatibility when both optional interactions are disabled. -/
theorem MergedTTrajU.params_eq_old (τ : MergedTTrajU) (k : ℕ)
    (hs : τ.uS k = false) (hr : τ.rNN k = none) :
    τ.params k = τ.toMergedTTraj.params k := by
  simp only [MergedTTrajU.params, MergedTTraj.params, hs, hr, Option.isSome_none]

/-! ## Frozen composable-path control automaton

The transition relation below records the frozen combinatorial specification. Branch
membership is separate from its geometric realization. In particular, no branch membership
hypothesis is presented as a substitute for a geometric `RunColStep` construction.
-/

/-- The only permitted merged-apex budgets. -/
inductive FrozenBudget where
  | absent | two | three
  deriving DecidableEq, Repr

def FrozenBudget.value : FrozenBudget → ℕ
  | .absent => 0 | .two => 2 | .three => 3

def FrozenBudget.exists : FrozenBudget → Bool
  | .absent => false | _ => true

/-- `merged` remembers geometric existence, including an apex closed at a `st3` column.
The physically deferred flag is consequently a separate derived quantity. -/
structure FrozenState where
  prevPrev : V10ColState
  prev : V10ColState
  merged : Bool
  reqNext : Bool
  rClosed : ℕ
  rTele : ℕ
  has60 : Bool
  leftBusy : Bool
  inOneX : Fin 3
  age : ℤ
  atR : Fin 3
  deriving DecidableEq, Repr

def FrozenState.total (s : FrozenState) : ℕ :=
  s.rClosed + runDefect s.rTele s.has60

def FrozenState.deferred (s : FrozenState) : Bool := s.merged && !s.prev.is3

def FrozenState.ageStep (s : FrozenState) : ℤ :=
  if s.total > 0 then min 3 (s.age + 1) else 0

def FrozenState.leftFree (s : FrozenState) (cols : ℕ) : Bool :=
  decide (2 ≤ cols) && !s.leftBusy

def FrozenState.rightFree (s : FrozenState) (cols : ℕ) : Bool :=
  decide (2 ≤ cols) && decide (s.prev = .st2) &&
    (decide (s.total = 0) || decide (2 ≤ s.age))

/-- Both multi-upper column types can terminate a one-external chain. -/
def frozenMulti (c : V10ColState) : Bool :=
  decide (c = .st2 ∨ c = .st3)

/-- Entry increments precede the pair-specific transition. -/
structure FrozenEntry where
  add : ℕ
  age : ℤ
  busy : Bool
  deriving DecidableEq, Repr

def frozenEntry (s : FrozenState) (k : ℕ) (c : V10ColState) : FrozenEntry :=
  let e : FrozenEntry :=
    if s.inOneX.val > 0 ∧ frozenMulti c = true then
      ⟨1, 0, s.leftBusy || decide (s.inOneX.val = 1)⟩
    else if s.reqNext = false ∧ s.prevPrev = .st2 ∧
        s.prev = .st1L ∧ frozenMulti c = true ∧ s.atR.val ≠ 2 then
      ⟨1, -1, s.leftBusy || decide (k < 5)⟩
    else ⟨0, s.ageStep, s.leftBusy⟩
  if c = .st3 then ⟨e.add + 1, 0, e.busy || decide (k < 3)⟩ else e

/-- One selected transition, before updating the component counters. -/
structure FrozenBranch where
  budget : FrozenBudget
  uS : Bool := false
  uR : Bool := false
  reqNext : Bool := false
  closeNow : Bool := false
  addTele : ℕ
  set60 : Bool := false
  age : ℤ
  busy : Bool
  atR : Fin 3 := 0
  deriving DecidableEq, Repr

/-- An exact list of allowed control branches; geometry must select a member of this list.
Compatibility and the requested real-defect budget are checked by `frozenTransitions`. -/
def frozenBranches (s : FrozenState) (k : ℕ) (c : V10ColState) : List FrozenBranch :=
  let e := frozenEntry s k c
  let plain : FrozenBranch :=
    { budget := .absent, addTele := e.add, age := e.age, busy := e.busy }
  let merge : FrozenBranch := { plain with budget := .three }
  let free : FrozenBranch :=
    { plain with addTele := e.add + 1, age := 0, busy := e.busy || decide (k < 4) }
  if c = .st0 then [plain]
  else if c = .st3 then
    let triple : FrozenBranch :=
      { plain with set60 := true, busy := e.busy || decide (k < 4) }
    if s.prev.hasR then
      [{ triple with budget := .three, closeNow := true },
       { triple with addTele := e.add + 1, age := 0 }]
    else [triple]
  else if s.prev = .st3 then
    if c.hasL then [merge, free] else [plain]
  else if s.prev = .st2 ∧ c = .st2 then
    [{ plain with budget := .two }] ++
      (if e.add = 0 then
        let inc : Fin 3 := if s.atR.val = 1 then 0 else 1
        [free, { merge with addTele := inc.val, set60 := true, age := 0, busy := e.busy || decide (k < 4), atR := inc }]
       else [])
  else if s.prev = .st1R ∧ c = .st2 then
    if s.prevPrev = .st2 then
      [{ plain with budget := .two, uS := true }] ++
        (if e.add = 0 then
          [{ merge with addTele := 1, age := -1, busy := e.busy || decide (k < 5), atR := 1 }] else [])
    else [merge]
  else if s.prev = .st2 ∧ c = .st1L then
    [{ plain with budget := .two, uR := true, reqNext := true },
     { merge with atR := if s.atR.val = 1 then 2 else 0 }]
  else if s.prev = .st1R ∧ c = .st1L then [merge]
  else [plain]

/-- Singleton shared-neighbor constraints and completion of a starred left transition. -/
def frozenCompatible (s : FrozenState) (c : V10ColState) : Bool :=
  (decide (c ≠ .st1L) || s.prev.hasR) &&
  (decide (s.prev ≠ .st1R) || c.hasL) && (!s.reqNext || frozenMulti c)

def frozenNextOneX (s : FrozenState) (k : ℕ) (c : V10ColState) : Fin 3 :=
  if c = .st1X then
    if frozenMulti s.prev then (if k - 1 ≤ 2 then 1 else 2) else s.inOneX
  else 0

/-- Update before finite-table normalization. A zero column closes the whole component. -/
def frozenAdvance (s : FrozenState) (k : ℕ) (c : V10ColState)
    (b : FrozenBranch) : FrozenState :=
  { prevPrev := s.prev, prev := c, merged := b.budget.exists, reqNext := b.reqNext,
    rClosed := if c = .st0 then s.total else s.rClosed,
    rTele := if c = .st0 then 0 else s.rTele + b.addTele,
    has60 := if c = .st0 then false else s.has60 || b.set60,
    leftBusy := b.busy, inOneX := frozenNextOneX s k c,
    age := b.age, atR := if c = .st0 then 0 else b.atR }

/-- Canonicalization preserves `inOneX`, even when the numerical budget is exhausted. -/
def frozenNormalize (cap : ℕ) (s : FrozenState) : FrozenState :=
  let s' := if 2 ≤ s.rTele then { s with has60 := false } else s
  if s'.rClosed + s'.rTele = cap then
    { s' with rClosed := cap, rTele := 0, has60 := false }
  else s'

/-- Raw table parameters keep geometric merge existence for both flank flags and `tKm2Ex`.
After a `st3` closes its incoming apex, geometric execution uses `physicalParams` instead. -/
def FrozenBranch.params (s : FrozenState) (c : V10ColState) (b : FrozenBranch) : RunColParams :=
  ⟨s.prev.is3, s.merged, b.budget.exists, b.uS, b.uR,
    s.prevPrev.sOp s.merged, s.prev.sOp b.budget.exists,
    s.prev.rOp s.merged, c.rOp b.budget.exists, b.closeNow, b.budget.value, c.qExt⟩

def FrozenBranch.physicalParams (s : FrozenState) (c : V10ColState)
    (b : FrozenBranch) : RunColParams :=
  { b.params s c with tKm2Ex := s.deferred }

/-- The accepted frozen transition function; no geometric hypotheses are built into it. -/
def frozenTransitions (cap : ℕ) (s : FrozenState) (k : ℕ) (c : V10ColState) :
    List (FrozenBranch × FrozenState) :=
  if frozenCompatible s c then
    ((frozenBranches s k c).filter fun b => (frozenAdvance s k c b).total ≤ cap).map
      fun b => (b, frozenNormalize cap (frozenAdvance s k c b))
  else []

/-- Raw parameter coverage and physical parameter coverage are deliberately distinguished. -/
def FrozenTableCovers (T : FixPoolTable) (ctrlOf : FrozenState → ℕ) (cap : ℕ) : Prop :=
  ∀ s k c b s', (b, s') ∈ frozenTransitions cap s k c →
    (ctrlOf s, ctrlOf s', b.params s c) ∈ T.edges

def FrozenPhysicalTableCovers (T : FixPoolTable) (ctrlOf : FrozenState → ℕ)
    (cap : ℕ) : Prop :=
  ∀ s k c b s', (b, s') ∈ frozenTransitions cap s k c →
    (ctrlOf s, ctrlOf s', b.physicalParams s c) ∈ T.edges

theorem frozenBudget_range (b : FrozenBudget) :
    b.value = 0 ∨ b.value = 2 ∨ b.value = 3 := by
  cases b <;> simp [FrozenBudget.value]

theorem frozen_qExt_range (c : V10ColState) : c.qExt = 0 ∨ c.qExt = 1 := by
  cases c <;> simp [V10ColState.qExt]

/-- Saturating a component's sixty-degree bit preserves its maximum. -/
theorem runDefect_clear (k : ℕ) (b : Bool) (hk : 2 ≤ k) :
    runDefect k b = k := by
  cases b <;> simp [runDefect, Nat.max_eq_left hk]

/-- Normalization preserves the exact corrected total on every accepted state. -/
theorem frozenNormalize_total (cap : ℕ) (s : FrozenState) (h : s.total ≤ cap) :
    (frozenNormalize cap s).total = s.total := by
  have ht : (if 2 ≤ s.rTele then { s with has60 := false } else s).total = s.total := by
    split_ifs with hk
    · simp only [FrozenState.total, runDefect_clear s.rTele s.has60 hk,
        runDefect_clear s.rTele false hk]
    · rfl
  unfold frozenNormalize
  generalize he : (if 2 ≤ s.rTele then { s with has60 := false } else s) = u at ht ⊢
  have hu : u.total ≤ cap := ht ▸ h
  dsimp only
  split_ifs with hc
  · have hl : u.rClosed + u.rTele ≤ u.total := by
      simp only [FrozenState.total, runDefect]
      omega
    have heq : u.total = cap := by omega
    simp only [FrozenState.total, runDefect, Bool.false_eq_true, ite_false,
      max_self, Nat.add_zero]
    exact heq.symm.trans ht
  · exact ht

/-- Counter canonicalization never loses a pending external chain. -/
theorem frozenNormalize_inOneX (cap : ℕ) (s : FrozenState) :
    (frozenNormalize cap s).inOneX = s.inOneX := by
  unfold frozenNormalize
  split_ifs <;> dsimp only <;> split_ifs <;> rfl

theorem frozenAdvance_zero_total (s : FrozenState) (k : ℕ) (b : FrozenBranch) :
    (frozenAdvance s k .st0 b).total = s.total := by
  simp [frozenAdvance, FrozenState.total, runDefect]

theorem frozenTransition_budget {cap k : ℕ} {s s' : FrozenState}
    {c : V10ColState} {b : FrozenBranch}
    (h : (b, s') ∈ frozenTransitions cap s k c) : s'.total ≤ cap := by
  unfold frozenTransitions at h
  split_ifs at h with hc
  · obtain ⟨b', hb', he⟩ := List.mem_map.mp h
    obtain ⟨hmem, hb⟩ := List.mem_filter.mp hb'
    have hb0 : b' = b := (Prod.mk.inj he).1
    subst b'
    have he0 : frozenNormalize cap (frozenAdvance s k c b) = s' := (Prod.mk.inj he).2
    rw [← he0, frozenNormalize_total cap _ (of_decide_eq_true hb)]
    exact of_decide_eq_true hb
  · simp only [List.not_mem_nil] at h

/-- A closed apex is absent physically but still closes both geometric flank slots. -/
theorem frozen_closed_flanks (s : FrozenState) (h3 : s.prev = .st3)
    (hm : s.merged = true) :
    s.deferred = false ∧ s.prevPrev.sOp s.merged = false ∧
      s.prev.rOp s.merged = false := by
  simp [FrozenState.deferred, h3, hm, V10ColState.is3,
    V10ColState.sOp, V10ColState.rOp]

/-- Physical and raw parameters coincide when the preceding column was not `st3`. -/
theorem frozen_params_eq_of_not_three (s : FrozenState) (c : V10ColState)
    (b : FrozenBranch) (h3 : s.prev ≠ .st3) : b.physicalParams s c = b.params s c := by
  have hi : s.prev.is3 = false := by cases h : s.prev <;> simp_all [V10ColState.is3]
  simp [FrozenBranch.physicalParams, FrozenBranch.params, FrozenState.deferred, hi]

/-- The table interface gives the usual one-step soundness once geometry supplies the step.
The physical-parameter coverage hypothesis is explicit, not inferred from raw coverage. -/
theorem frozen_physical_edge_sound (T : FixPoolTable) (hT : T.closedOK = true)
    (ctrlOf : FrozenState → ℕ) (cap : ℕ) (hcov : FrozenPhysicalTableCovers T ctrlOf cap)
    {s s' : FrozenState} {k : ℕ} {c : V10ColState} {b : FrozenBranch}
    (he : (b, s') ∈ frozenTransitions cap s k c) {F : RunFrontier M}
    (S : RunColStep F (b.physicalParams s c).stKm1Is3 (b.physicalParams s c).tKm2Ex
      (b.physicalParams s c).tEx (b.physicalParams s c).uS (b.physicalParams s c).uR
      (b.physicalParams s c).sKm2Op (b.physicalParams s c).sKm1Op
      (b.physicalParams s c).rKm1Op (b.physicalParams s c).rKOp
      (b.physicalParams s c).closeTNow (b.physicalParams s c).te (b.physicalParams s c).qExtK)
    (hP : SoundPool10 F (T.poolAt (ctrlOf s))) :
    SoundPool10 S.nextFrontier (T.poolAt (ctrlOf s')) :=
  soundPool10_of_checkFixEdge_eq S rfl hP (T.edge_sound hT (hcov s k c b s' he))

private lemma v10_insertMax_mem_old {k0 : State10} {v0 : Int} {dp : DP10} {k : State10} {v : Int}
    (hmem : (k, v) ∈ dp) :
    ∃ v', (k, v') ∈ DP10.insertMax k0 v0 dp ∧ v ≤ v' := by
  induction dp with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨kh, vh⟩
    dsimp only [DP10.insertMax]
    rcases List.mem_cons.mp hmem with hEq | htl
    · injection hEq with hk hv; subst hk; subst hv
      by_cases hbeq : (k0 == k) = true
      · simp only [hbeq, ↓reduceIte]
        exact ⟨max v0 v, List.mem_cons_self .., le_max_right _ _⟩
      · simp only [Bool.eq_false_iff.mpr hbeq, Bool.false_eq_true, ↓reduceIte]
        exact ⟨v, List.mem_cons_self .., le_refl _⟩
    · by_cases hbeq : (k0 == kh) = true
      · simp only [hbeq, ↓reduceIte]
        exact ⟨v, List.mem_cons_of_mem _ htl, le_refl _⟩
      · simp only [Bool.eq_false_iff.mpr hbeq, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨v', hv'mem, hv'le⟩ := ih htl
        exact ⟨v', List.mem_cons_of_mem _ hv'mem, hv'le⟩

private lemma v10_insertMax_mem_new {k0 : State10} {v0 : Int} {dp : DP10} (hgt : NEG < v0) :
    ∃ v', (k0, v') ∈ DP10.insertMax k0 v0 dp ∧ v0 ≤ v' := by
  induction dp with
  | nil =>
    dsimp only [DP10.insertMax]
    have hnot : ¬ (v0 ≤ NEG) := not_le.mpr hgt
    simp only [hnot, ↓reduceIte]
    exact ⟨v0, List.mem_cons_self .., le_refl _⟩
  | cons hd tl ih =>
    rcases hd with ⟨kh, vh⟩
    dsimp only [DP10.insertMax]
    by_cases hbeq : (k0 == kh) = true
    · simp only [hbeq, ↓reduceIte]
      have hk : k0 = kh := eq_of_beq hbeq
      subst hk
      exact ⟨max v0 vh, List.mem_cons_self .., le_max_left _ _⟩
    · simp only [Bool.eq_false_iff.mpr hbeq, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨v', hv'mem, hv'le⟩ := ih
      exact ⟨v', List.mem_cons_of_mem _ hv'mem, hv'le⟩

theorem v10_stepCol_mem_of_source
    (st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now : Bool)
    (te q_ext_k : Nat) (dp : DP10) {s s' : State10} {sc sc_out : Int} {ch : Bool × Bool × Bool}
    (hmem : (s, sc) ∈ dp) (hch : ch ∈ DP10.colChoices t_ex)
    (hstep : DP10.stepColEntry st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op
      close_t_now te q_ext_k s sc ch = some (s', sc_out))
    (hgt : NEG < sc_out) :
    ∃ v'', (s', v'') ∈ DP10.stepCol st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op
      close_t_now te q_ext_k dp ∧ sc_out ≤ v'' := by
  let f := DP10.stepColEntry st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op
    close_t_now te q_ext_k
  have hinner_pres : ∀ (kv : State10 × Int) (chs : List (Bool × Bool × Bool)) (acc : DP10) (v : Int),
      (s', v) ∈ acc →
      ∃ v'', (s', v'') ∈ chs.foldl (fun a ch =>
        match f kv.1 kv.2 ch with | none => a | some (k, sc) => DP10.insertMax k sc a) acc ∧ v ≤ v'' := by
    intro kv chs
    induction chs with
    | nil => intro acc v hm; exact ⟨v, hm, le_refl _⟩
    | cons ch0 tl ih =>
      intro acc v hm
      simp only [List.foldl_cons]
      cases hfc : f kv.1 kv.2 ch0 with
      | none => exact ih acc v hm
      | some res =>
        obtain ⟨v1, hm1, hle1⟩ := v10_insertMax_mem_old (k0 := res.1) (v0 := res.2) hm
        obtain ⟨v2, hm2, hle2⟩ := ih _ v1 hm1
        exact ⟨v2, hm2, le_trans hle1 hle2⟩
  have hinner_ins : ∀ (kv : State10 × Int) (chs : List (Bool × Bool × Bool)) (acc : DP10),
      kv = (s, sc) → ch ∈ chs →
      ∃ v'', (s', v'') ∈ chs.foldl (fun a ch0 =>
        match f kv.1 kv.2 ch0 with | none => a | some (k, sc0) => DP10.insertMax k sc0 a) acc ∧ sc_out ≤ v'' := by
    intro kv chs
    induction chs with
    | nil => intro _ _ h; cases h
    | cons ch0 tl ih =>
      intro acc hkv hmc
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hmc with rfl | htl
      · subst hkv
        rw [show f s sc ch = some (s', sc_out) from hstep]
        obtain ⟨v1, hm1, hle1⟩ := v10_insertMax_mem_new (dp := acc) hgt
        obtain ⟨v2, hm2, hle2⟩ := hinner_pres (s, sc) tl _ v1 hm1
        exact ⟨v2, hm2, le_trans hle1 hle2⟩
      · exact ih _ hkv htl
  have houter_pres : ∀ (ls acc : DP10) (v : Int),
      (s', v) ∈ acc →
      ∃ v'', (s', v'') ∈ ls.foldl (fun a kv =>
        (DP10.colChoices t_ex).foldl (fun a2 ch0 =>
          match f kv.1 kv.2 ch0 with | none => a2 | some (k, sc0) => DP10.insertMax k sc0 a2) a) acc ∧ v ≤ v'' := by
    intro ls
    induction ls with
    | nil => intro acc v hm; exact ⟨v, hm, le_refl _⟩
    | cons kv tl ih =>
      intro acc v hm
      simp only [List.foldl_cons]
      obtain ⟨v1, hm1, hle1⟩ := hinner_pres kv (DP10.colChoices t_ex) acc v hm
      obtain ⟨v2, hm2, hle2⟩ := ih _ v1 hm1
      exact ⟨v2, hm2, le_trans hle1 hle2⟩
  have houter_ins : ∀ (ls acc : DP10),
      (s, sc) ∈ ls →
      ∃ v'', (s', v'') ∈ ls.foldl (fun a kv =>
        (DP10.colChoices t_ex).foldl (fun a2 ch0 =>
          match f kv.1 kv.2 ch0 with | none => a2 | some (k, sc0) => DP10.insertMax k sc0 a2) a) acc ∧ sc_out ≤ v'' := by
    intro ls
    induction ls with
    | nil => intro _ h; cases h
    | cons kv tl ih =>
      intro acc hml
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hml with hEq | htl
      · obtain ⟨v1, hm1, hle1⟩ := hinner_ins kv (DP10.colChoices t_ex) acc hEq.symm hch
        obtain ⟨v2, hm2, hle2⟩ := houter_pres tl _ v1 hm1
        exact ⟨v2, hm2, le_trans hle1 hle2⟩
      · exact ih _ htl
  exact houter_ins dp [] hmem


/-- Charging a remembered but already closed apex can only lower the computed score.
This statement holds for every DP entry, without a reachability assumption. -/
theorem remembered_merge_entry_le (p : RunColParams) (x : State10) (v : ℤ)
    (ch : Bool × Bool × Bool) {y : State10} {w : ℤ}
    (h : DP10.stepColEntry p.stKm1Is3 p.tKm2Ex p.tEx p.uS p.uR
      p.sKm2Op p.sKm1Op p.rKm1Op p.rKOp p.closeTNow p.te p.qExtK x v ch = some (y, w)) :
    ∃ w', DP10.stepColEntry p.stKm1Is3 false p.tEx p.uS p.uR
      p.sKm2Op p.sKm1Op p.rKm1Op p.rKOp p.closeTNow p.te p.qExtK x v ch = some (y, w') ∧
      w ≤ w' := by
  dsimp only [DP10.stepColEntry] at h ⊢
  by_cases h0 : v ≤ NEG
  · simp only [h0, ite_true] at h
    contradiction
  by_cases h1 : (x.xp && ch.1 || x.xq && ch.1) = true
  · simp only [h0, h1, ite_false, ite_true] at h
    contradiction
  by_cases h2 : (ch.1 && ch.2.1 || x.xq && ch.2.1) = true
  · simp only [h0, h1, h2, ite_false, ite_true] at h
    contradiction
  by_cases h3 : (ch.2.2 && (!p.tEx || x.xq || ch.2.1 || x.xt)) = true
  · simp only [h0, h1, h2, h3, ite_false, ite_true] at h
    contradiction
  simp only [h0, h1, h2, h3, ite_false] at h ⊢
  obtain ⟨hy, hw⟩ := Prod.mk.inj (Option.some.inj h)
  subst y
  refine ⟨_, rfl, ?_⟩
  rw [← hw]
  have hn : (if p.tKm2Ex && !x.xt && (x.ct || ch.2.2) then W_N else 0) ≤ 0 := by
    cases (p.tKm2Ex && !x.xt && (x.ct || ch.2.2)) <;> decide
  simp only [Bool.false_and, Bool.false_eq_true, ite_false]
  omega

/-- Soundness transfers from a physical step to the raw remembered-merge parameters. -/
theorem remembered_merge_step_sound {F : RunFrontier M} (p : RunColParams)
    (S : RunColStep F p.stKm1Is3 false p.tEx p.uS p.uR
      p.sKm2Op p.sKm1Op p.rKm1Op p.rKOp p.closeTNow p.te p.qExtK)
    {d : DP10} (hd : SoundDP10 F d) : SoundDP10 S.nextFrontier (stepColP p d) := by
  apply SoundDP10.stepCol_of_entry hd
  intro x v ch y w hx hv hch he hw
  obtain ⟨w', he', hww⟩ := remembered_merge_entry_le p x v ch he
  have hsingle : SoundDP10 F [(x, v)] := by
    intro z hz _
    simpa only [List.mem_singleton.mp hz] using hx
  have hout := SoundDP10.stepCol S hsingle
  obtain ⟨w'', hmem, hle⟩ := v10_stepCol_mem_of_source p.stKm1Is3 false p.tEx p.uS p.uR
    p.sKm2Op p.sKm1Op p.rKm1Op p.rKOp p.closeTNow p.te p.qExtK [(x, v)]
    (List.mem_cons_self ..) hch he' (lt_of_lt_of_le hw hww)
  exact Erdos1066.Lower19_72.DPPeriodicity.RunFrontier.Realizes.mono (hww.trans hle)
    (hout (y, w'') hmem (lt_of_lt_of_le hw (hww.trans hle)))

/-- The raw frozen edge checker is sufficient: its extra remembered-apex charge is safe. -/
theorem frozen_raw_step_sound {F : RunFrontier M} (s : FrozenState) (c : V10ColState)
    (b : FrozenBranch)
    (S : RunColStep F (b.physicalParams s c).stKm1Is3 (b.physicalParams s c).tKm2Ex
      (b.physicalParams s c).tEx (b.physicalParams s c).uS (b.physicalParams s c).uR
      (b.physicalParams s c).sKm2Op (b.physicalParams s c).sKm1Op
      (b.physicalParams s c).rKm1Op (b.physicalParams s c).rKOp
      (b.physicalParams s c).closeTNow (b.physicalParams s c).te (b.physicalParams s c).qExtK)
    {d : DP10} (hd : SoundDP10 F d) :
    SoundDP10 S.nextFrontier (stepColP (b.params s c) d) := by
  by_cases h : s.prev = .st3
  · have ht : (b.physicalParams s c).tKm2Ex = false := by
      simp [FrozenBranch.physicalParams, FrozenState.deferred, h, V10ColState.is3]
    have H := remembered_merge_step_sound (F := F) (b.params s c)
    have hp : b.physicalParams s c = { b.params s c with tKm2Ex := false } := by
      exact congrArg (fun z => { b.params s c with tKm2Ex := z }) ht
    generalize he : b.physicalParams s c = p at S ⊢
    have he' : p = { b.params s c with tKm2Ex := false } := he.symm.trans hp
    clear he
    cases he'
    exact H S hd
  · rw [← frozen_params_eq_of_not_three s c b h]
    exact SoundDP10.stepCol S hd

/-- Table-parametric transfer using precisely the raw frozen transition parameters.
The geometric step remains an explicit input. -/
theorem frozen_raw_edge_sound (T : FixPoolTable) (hT : T.closedOK = true)
    (ctrlOf : FrozenState → ℕ) (cap : ℕ) (hcov : FrozenTableCovers T ctrlOf cap)
    {s s' : FrozenState} {k : ℕ} {c : V10ColState} {b : FrozenBranch}
    (he : (b, s') ∈ frozenTransitions cap s k c) {F : RunFrontier M}
    (S : RunColStep F (b.physicalParams s c).stKm1Is3 (b.physicalParams s c).tKm2Ex
      (b.physicalParams s c).tEx (b.physicalParams s c).uS (b.physicalParams s c).uR
      (b.physicalParams s c).sKm2Op (b.physicalParams s c).sKm1Op
      (b.physicalParams s c).rKm1Op (b.physicalParams s c).rKOp
      (b.physicalParams s c).closeTNow (b.physicalParams s c).te (b.physicalParams s c).qExtK)
    (hP : SoundPool10 F (T.poolAt (ctrlOf s))) :
    SoundPool10 S.nextFrontier (T.poolAt (ctrlOf s')) := by
  obtain ⟨d, hd, hs⟩ := hP
  have hc := T.edge_sound hT (hcov s k c b s' he)
  obtain ⟨w, hw, hle⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc d hd)
  have hr := frozen_raw_step_sound s c b S hs
  have hf := SoundDP10.of_leShiftBool hle hr
  exact ⟨w, hw, by simpa [DP10.shift] using hf⟩

/-- Initial control state before processing the second column. The absent predecessor uses
`st0` only as a sentinel: neither of its flank slots is occupied. -/
def frozenInit (c : V10ColState) : FrozenState :=
  { prevPrev := .st0, prev := c, merged := false, reqNext := false,
    rClosed := 0, rTele := if c = .st3 then 1 else 0, has60 := c.is3,
    leftBusy := decide (c ≠ .st2), inOneX := 0, age := 0, atR := 0 }

/-- A control trace stores column zero as the geometric first column, so edge `i` is
Python step `k = i + 2`. It records combinatorial transitions, not geometric step oracles. -/
structure FrozenTrace (cap : ℕ) (cols : ℕ → V10ColState) (states : ℕ → FrozenState)
    (branches : ℕ → FrozenBranch) (L : ℕ) : Prop where
  initial : states 0 = frozenInit (cols 0)
  initialBudget : (states 0).total ≤ cap
  step : ∀ i < L, (branches i, states (i + 1)) ∈
    frozenTransitions cap (states i) (i + 2) (cols (i + 1))

theorem frozenNormalize_prev (cap : ℕ) (s : FrozenState) :
    (frozenNormalize cap s).prev = s.prev := by
  unfold frozenNormalize
  split_ifs <;> dsimp only <;> split_ifs <;> rfl

theorem frozenNormalize_busy (cap : ℕ) (s : FrozenState) :
    (frozenNormalize cap s).leftBusy = s.leftBusy := by
  unfold frozenNormalize
  split_ifs <;> dsimp only <;> split_ifs <;> rfl

theorem frozenEntry_busy {s : FrozenState} (k : ℕ) (c : V10ColState)
    (h : s.leftBusy = true) : (frozenEntry s k c).busy = true := by
  unfold frozenEntry
  split_ifs <;> simp_all

theorem frozenBranch_busy {s : FrozenState} {k : ℕ} {c : V10ColState}
    {b : FrozenBranch} (hb : b ∈ frozenBranches s k c)
    (h : s.leftBusy = true) : b.busy = true := by
  have he := frozenEntry_busy k c h
  unfold frozenBranches at hb
  dsimp only at hb
  split_ifs at hb <;> simp_all <;> aesop

/-- Exact membership decomposition, useful for connecting a geometric branch selection. -/
theorem frozenTransition_iff {cap k : ℕ} {s s' : FrozenState}
    {c : V10ColState} {b : FrozenBranch} :
    (b, s') ∈ frozenTransitions cap s k c ↔
    frozenCompatible s c = true ∧ b ∈ frozenBranches s k c ∧
      (frozenAdvance s k c b).total ≤ cap ∧
      s' = frozenNormalize cap (frozenAdvance s k c b) := by
  unfold frozenTransitions
  split_ifs with hc
  · simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨b', ⟨hm, hd⟩, he, hn⟩
      subst b'
      exact ⟨hc, hm, hd, hn.symm⟩
    · rintro ⟨_, hm, hd, hn⟩
      exact ⟨b, ⟨hm, hd⟩, rfl, hn.symm⟩
  · simp [hc]

theorem frozenTransition_prev {cap k : ℕ} {s s' : FrozenState}
    {c : V10ColState} {b : FrozenBranch}
    (h : (b, s') ∈ frozenTransitions cap s k c) : s'.prev = c := by
  rw [(frozenTransition_iff.mp h).2.2.2, frozenNormalize_prev]
  rfl

theorem frozenTransition_busy {cap k : ℕ} {s s' : FrozenState}
    {c : V10ColState} {b : FrozenBranch}
    (h : (b, s') ∈ frozenTransitions cap s k c) (hs : s.leftBusy = true) :
    s'.leftBusy = true := by
  obtain ⟨_, hb, _, he⟩ := frozenTransition_iff.mp h
  rw [he, frozenNormalize_busy]
  exact frozenBranch_busy hb hs

/-- Every state's stored current column is the specified geometric column. -/
theorem FrozenTrace.prev {cap L : ℕ} {cols : ℕ → V10ColState}
    {states : ℕ → FrozenState} {branches : ℕ → FrozenBranch}
    (h : FrozenTrace cap cols states branches L) {i : ℕ} (hi : i ≤ L) :
    (states i).prev = cols i := by
  cases i with
  | zero => rw [h.initial]; rfl
  | succ i => exact frozenTransition_prev (h.step i (by omega))

theorem FrozenTrace.budget {cap L : ℕ} {cols : ℕ → V10ColState}
    {states : ℕ → FrozenState} {branches : ℕ → FrozenBranch}
    (h : FrozenTrace cap cols states branches L) {i : ℕ} (hi : i ≤ L) :
    (states i).total ≤ cap := by
  cases i with
  | zero => exact h.initialBudget
  | succ i => exact frozenTransition_budget (h.step i (by omega))

/-- The left-busy bit can never be cleared by advancing or normalizing. -/
theorem FrozenTrace.busy {cap L : ℕ} {cols : ℕ → V10ColState}
    {states : ℕ → FrozenState} {branches : ℕ → FrozenBranch}
    (h : FrozenTrace cap cols states branches L) (h0 : (states 0).leftBusy = true)
    {i : ℕ} (hi : i ≤ L) : (states i).leftBusy = true := by
  induction i with
  | zero => exact h0
  | succ i ih => exact frozenTransition_busy (h.step i (by omega)) (ih (by omega))

/-- Left-free control flags extract the actual first-column geometric witness. -/
theorem frozen_leftFree_witness (hS : CleanStrip C r) (hend : 3 ≤ intLen C r)
    {cap L : ℕ} {cols : ℕ → V10ColState} {states : ℕ → FrozenState}
    {branches : ℕ → FrozenBranch} (h : FrozenTrace cap cols states branches L)
    (hcol : cols 0 = v10ColState C r 1)
    (hfree : (states L).leftFree (L + 1) = true) : LFreeAt C r := by
  apply lFreeAt_of_st2 hS hend
  have hb : (states L).leftBusy = false := by
    cases he : (states L).leftBusy <;> simp_all [FrozenState.leftFree]
  by_contra hn
  have hi : (states 0).leftBusy = true := by
    rw [h.initial]
    simpa only [frozenInit, decide_eq_true_eq, hcol] using hn
  have hf := h.busy hi (Nat.le_refl L)
  rw [hb] at hf
  contradiction

/-- Right-free control flags extract the actual last-column geometric witness. -/
theorem frozen_rightFree_witness (hS : CleanStrip C r) {n cap L : ℕ}
    (hend : intLen C r = n + 3) {cols : ℕ → V10ColState} {states : ℕ → FrozenState}
    {branches : ℕ → FrozenBranch} (h : FrozenTrace cap cols states branches L)
    (hcol : cols L = v10ColState C r (n + 1))
    (hfree : (states L).rightFree (L + 1) = true) : RFreeAt C r n := by
  apply rFreeAt_of_st2 hS hend
  have hp : (states L).prev = .st2 := by
    simp only [FrozenState.rightFree, Bool.and_eq_true, decide_eq_true_eq] at hfree
    exact hfree.1.2
  rw [h.prev (Nat.le_refl L), hcol] at hp
  exact hp

/-- Arbitrary-length pool execution through the raw frozen table. This is a composition
lemma: constructing each physical `RunColStep` from the strip is still required. -/
theorem frozen_fixpoint_run (T : FixPoolTable) (hT : T.closedOK = true)
    (ctrlOf : FrozenState → ℕ) {cap L : ℕ} (hcov : FrozenTableCovers T ctrlOf cap)
    {cols : ℕ → V10ColState} {states : ℕ → FrozenState} {branches : ℕ → FrozenBranch}
    (htrace : FrozenTrace cap cols states branches L) (F : ℕ → RunFrontier M)
    (hP : SoundPool10 (F 0) (T.poolAt (ctrlOf (states 0))))
    (hstep : ∀ i < L,
      let p := (branches i).physicalParams (states i) (cols (i + 1))
      ∃ S : RunColStep (F i) p.stKm1Is3 p.tKm2Ex p.tEx p.uS p.uR
        p.sKm2Op p.sKm1Op p.rKm1Op p.rKOp p.closeTNow p.te p.qExtK,
        S.nextFrontier = F (i + 1)) :
    SoundPool10 (F L) (T.poolAt (ctrlOf (states L))) := by
  suffices ∀ i ≤ L, SoundPool10 (F i) (T.poolAt (ctrlOf (states i))) from this L le_rfl
  intro i hi
  induction i with
  | zero => exact hP
  | succ i ih =>
    obtain ⟨S, hS⟩ := hstep i (by omega)
    rw [← hS]
    exact frozen_raw_edge_sound T hT ctrlOf cap hcov (htrace.step i (by omega)) S (ih (by omega))

/-- Reachability is indexed by the next Python column to process. The predicate on first
columns lets each incoming mode specify precisely its supported initial states. -/
inductive FrozenReachable (cap : ℕ) (allowedFirst : V10ColState → Prop) :
    ℕ → FrozenState → Prop where
  | initial {c : V10ColState} : allowedFirst c → (frozenInit c).total ≤ cap →
      FrozenReachable cap allowedFirst 2 (frozenInit c)
  | step {k : ℕ} {s s' : FrozenState} {c : V10ColState} {b : FrozenBranch} :
      FrozenReachable cap allowedFirst k s →
      (b, s') ∈ frozenTransitions cap s k c → FrozenReachable cap allowedFirst (k + 1) s'

/-- Finite certificates need cover only reachable transitions. Arbitrary ill-formed control
states are not silently added to a certificate's obligations. -/
def FrozenReachableTableCovers (T : FixPoolTable) (ctrlOf : FrozenState → ℕ)
    (cap : ℕ) (allowedFirst : V10ColState → Prop) : Prop :=
  ∀ s k, FrozenReachable cap allowedFirst k s → ∀ c b s',
    (b, s') ∈ frozenTransitions cap s k c →
    (ctrlOf s, ctrlOf s', b.params s c) ∈ T.edges

theorem FrozenTrace.reachable {cap L : ℕ} {cols : ℕ → V10ColState}
    {states : ℕ → FrozenState} {branches : ℕ → FrozenBranch}
    (h : FrozenTrace cap cols states branches L) (allowedFirst : V10ColState → Prop)
    (hfirst : allowedFirst (cols 0)) {i : ℕ} (hi : i ≤ L) :
    FrozenReachable cap allowedFirst (i + 2) (states i) := by
  induction i with
  | zero =>
    rw [h.initial]
    exact .initial hfirst (h.initial ▸ h.initialBudget)
  | succ i ih => exact .step (ih (by omega)) (h.step i (by omega))

/-- Pool soundness for a reachable trace using exactly the raw frozen table edges. No
coverage of unreachable control states or replacement parameter checks is needed. -/
theorem frozen_reachable_fixpoint_run (T : FixPoolTable) (hT : T.closedOK = true)
    (ctrlOf : FrozenState → ℕ) {cap L : ℕ} (allowedFirst : V10ColState → Prop)
    (hcov : FrozenReachableTableCovers T ctrlOf cap allowedFirst)
    {cols : ℕ → V10ColState} {states : ℕ → FrozenState} {branches : ℕ → FrozenBranch}
    (htrace : FrozenTrace cap cols states branches L) (hfirst : allowedFirst (cols 0))
    (F : ℕ → RunFrontier M) (hP : SoundPool10 (F 0) (T.poolAt (ctrlOf (states 0))))
    (hstep : ∀ i < L,
      let p := (branches i).physicalParams (states i) (cols (i + 1))
      ∃ S : RunColStep (F i) p.stKm1Is3 p.tKm2Ex p.tEx p.uS p.uR
        p.sKm2Op p.sKm1Op p.rKm1Op p.rKOp p.closeTNow p.te p.qExtK,
        S.nextFrontier = F (i + 1)) :
    SoundPool10 (F L) (T.poolAt (ctrlOf (states L))) := by
  suffices ∀ i ≤ L, SoundPool10 (F i) (T.poolAt (ctrlOf (states i))) from this L le_rfl
  intro i hi
  induction i with
  | zero => exact hP
  | succ i ih =>
    obtain ⟨S, hS⟩ := hstep i (by omega)
    obtain ⟨d, hd, hs⟩ := ih (by omega)
    have hre := htrace.reachable allowedFirst hfirst (show i ≤ L by omega)
    have hedge := hcov _ _ hre _ _ _ (htrace.step i (by omega))
    have hc := T.edge_sound hT hedge
    obtain ⟨w, hw, hle⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc d hd)
    have hr := frozen_raw_step_sound (states i) (cols (i + 1)) (branches i) S hs
    have hf := SoundDP10.of_leShiftBool hle hr
    rw [← hS]
    exact ⟨w, hw, by simpa [DP10.shift] using hf⟩

/-! ## Analytic arc exclusion for the remote-flank transitions -/

/-- The exact three-unit-vector identity underlying the closed and open arc exclusions. -/
theorem three_unit_dist_sq (θ c φ : ℝ) :
    dist (uVec φ + uVec θ) (uVec c) ^ 2 - 1 =
      -8 * Real.cos ((φ - θ) / 2) * Real.sin ((c - θ) / 2) * Real.sin ((φ - c) / 2) := by
  have hd : dist (uVec φ + uVec θ) (uVec c) ^ 2 =
      3 + 2 * Real.cos (φ - θ) - 2 * Real.cos (c - θ) - 2 * Real.cos (φ - c) := by
    rw [plane_dist_sq]
    simp only [uVec, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.cos_sub]
    nlinarith [Real.sin_sq_add_cos_sq θ, Real.sin_sq_add_cos_sq c,
      Real.sin_sq_add_cos_sq φ]
  have hsum := Real.cos_add_cos (c - θ) (φ - c)
  have hdiff := Real.cos_sub_cos ((φ - θ) / 2) ((c - θ - (φ - c)) / 2)
  have hdouble := Real.cos_two_mul ((φ - θ) / 2)
  rw [show 2 * ((φ - θ) / 2) = φ - θ by ring] at hdouble
  rw [show ((φ - θ) / 2 + (c - θ - (φ - c)) / 2) / 2 = (c - θ) / 2 by ring,
    show ((φ - θ) / 2 - (c - θ - (φ - c)) / 2) / 2 = (φ - c) / 2 by ring] at hdiff
  rw [show (c - θ + (φ - c)) / 2 = (φ - θ) / 2 by ring] at hsum
  rw [hd]
  linear_combination 2 * hdouble - 2 * hsum + 4 * Real.cos ((φ - θ) / 2) * hdiff

/-- A point of a unit arc of angular width at most π lies in the opposite unit disk. -/
theorem three_unit_arc_le {θ c φ : ℝ} (hc : θ ≤ c) (hφ : c ≤ φ)
    (hspan : φ - θ ≤ Real.pi) : dist (uVec φ + uVec θ) (uVec c) ≤ 1 := by
  have hcos := Real.cos_nonneg_of_mem_Icc
    (show -(Real.pi / 2) ≤ (φ - θ) / 2 ∧ (φ - θ) / 2 ≤ Real.pi / 2 by
      constructor <;> linarith [Real.pi_pos])
  have hs1 := Real.sin_nonneg_of_nonneg_of_le_pi
    (show 0 ≤ (c - θ) / 2 by linarith) (show (c - θ) / 2 ≤ Real.pi by linarith [Real.pi_pos])
  have hs2 := Real.sin_nonneg_of_nonneg_of_le_pi
    (show 0 ≤ (φ - c) / 2 by linarith) (show (φ - c) / 2 ≤ Real.pi by linarith [Real.pi_pos])
  have hp := mul_nonneg (mul_nonneg hcos hs1) hs2
  have hd := three_unit_dist_sq θ c φ
  nlinarith [dist_nonneg (x := uVec φ + uVec θ) (y := uVec c)]

/-- Strict interior exclusion, without numerical approximations. -/
theorem three_unit_arc_lt {θ c φ : ℝ} (hc : θ < c) (hφ : c < φ)
    (hspan : φ - θ < Real.pi) : dist (uVec φ + uVec θ) (uVec c) < 1 := by
  have hcos := Real.cos_pos_of_mem_Ioo
    (show -(Real.pi / 2) < (φ - θ) / 2 ∧ (φ - θ) / 2 < Real.pi / 2 by
      constructor <;> linarith [Real.pi_pos])
  have hs1 := Real.sin_pos_of_pos_of_lt_pi
    (show 0 < (c - θ) / 2 by linarith) (show (c - θ) / 2 < Real.pi by linarith [Real.pi_pos])
  have hs2 := Real.sin_pos_of_pos_of_lt_pi
    (show 0 < (φ - c) / 2 by linarith) (show (φ - c) / 2 < Real.pi by linarith [Real.pi_pos])
  have hp := mul_pos (mul_pos hcos hs1) hs2
  have hd := three_unit_dist_sq θ c φ
  nlinarith [dist_nonneg (x := uVec φ + uVec θ) (y := uVec c)]

/-- Squared distance to a scaled unit-circle point, with coordinates exposed for interpolation. -/
noncomputable def arcSq (z : Plane) (R θ : ℝ) : ℝ :=
  (R * Real.cos θ - z 0) ^ 2 + (R * Real.sin θ - z 1) ^ 2

theorem arcSq_eq_dist (z : Plane) (R θ : ℝ) : arcSq z R θ = dist (R • uVec θ) z ^ 2 := by
  rw [plane_dist_sq]
  simp [arcSq, uVec, PiLp.smul_apply]

private theorem arcSq_expand (z : Plane) (R θ : ℝ) :
    arcSq z R θ = z 0 ^ 2 + z 1 ^ 2 + R ^ 2 -
      2 * R * (Real.cos θ * z 0 + Real.sin θ * z 1) := by
  unfold arcSq
  linear_combination R ^ 2 * Real.sin_sq_add_cos_sq θ

private theorem arcSq_interp_identity (z : Plane) (R α γ β : ℝ) :
    Real.sin (β - α) * (arcSq z R γ - 1) =
      Real.sin (β - γ) * (arcSq z R α - 1) +
      Real.sin (γ - α) * (arcSq z R β - 1) -
      (Real.sin (β - γ) + Real.sin (γ - α) - Real.sin (β - α)) *
        (z 0 ^ 2 + z 1 ^ 2 + R ^ 2 - 1) := by
  rw [arcSq_expand, arcSq_expand, arcSq_expand]
  simp only [Real.sin_sub]
  ring

/-- Closed arc interpolation, and either strict endpoint version, for radius at least one. -/
theorem arcSq_interpolate {z : Plane} {R α γ β : ℝ} (hR : 1 ≤ R)
    (hαγ : α ≤ γ) (hγβ : γ ≤ β) (hspan : β - α < Real.pi)
    (ha : arcSq z R α ≤ 1) (hb : arcSq z R β ≤ 1) :
    arcSq z R γ ≤ 1 ∧
      ((arcSq z R α < 1 ∧ γ < β) ∨ (arcSq z R β < 1 ∧ α < γ) → arcSq z R γ < 1) := by
  by_cases he : α = β
  · have hg : γ = α := by linarith
    subst β; subst γ
    exact ⟨ha, by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> linarith⟩
  have hs := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr (lt_of_le_of_ne (hαγ.trans hγβ) he)) hspan
  have hsA := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ β - γ by linarith)
    (show β - γ ≤ Real.pi by linarith)
  have hsB := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ γ - α by linarith)
    (show γ - α ≤ Real.pi by linarith)
  have hsum : 0 ≤ Real.sin (β - γ) + Real.sin (γ - α) - Real.sin (β - α) := by
    have h := Real.sin_add_le_sin_add_sin hsA hsB
    rw [show β - γ + (γ - α) = β - α by ring] at h
    linarith
  have hz : 0 ≤ z 0 ^ 2 + z 1 ^ 2 + R ^ 2 - 1 := by
    nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
  have hi := arcSq_interp_identity z R α γ β
  have hA := mul_nonpos_of_nonneg_of_nonpos hsA (sub_nonpos.mpr ha)
  have hB := mul_nonpos_of_nonneg_of_nonpos hsB (sub_nonpos.mpr hb)
  have hZ := mul_nonneg hsum hz
  refine ⟨by nlinarith, ?_⟩
  rintro (⟨ha', hg⟩ | ⟨hb', hg⟩)
  · have hp := Real.sin_pos_of_pos_of_lt_pi (show 0 < β - γ by linarith)
      (show β - γ < Real.pi by linarith)
    have hn := mul_neg_of_pos_of_neg hp (sub_neg.mpr ha')
    nlinarith
  · have hp := Real.sin_pos_of_pos_of_lt_pi (show 0 < γ - α by linarith)
      (show γ - α < Real.pi by linarith)
    have hn := mul_neg_of_pos_of_neg hp (sub_neg.mpr hb')
    nlinarith

private theorem unit_pair (a b : ℝ) :
    uVec (a + b) + uVec (a - b) = (2 * Real.cos b) • uVec a := by
  ext k; fin_cases k <;>
    simp [uVec, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub] <;> ring

private theorem unit_chord (a δ : ℝ) :
    uVec (a + δ) - uVec a = (2 * Real.sin (δ / 2)) • uVec (a + (δ + Real.pi) / 2) := by
  ext k; fin_cases k
  · change Real.cos (a + δ) - Real.cos a = 2 * Real.sin (δ / 2) * Real.cos (a + (δ + Real.pi) / 2)
    rw [Real.cos_sub_cos,
      show a + (δ + Real.pi) / 2 = (a + δ / 2) + Real.pi / 2 by ring,
      Real.cos_add_pi_div_two]
    ring_nf
  · change Real.sin (a + δ) - Real.sin a = 2 * Real.sin (δ / 2) * Real.sin (a + (δ + Real.pi) / 2)
    rw [Real.sin_sub_sin,
      show a + (δ + Real.pi) / 2 = (a + δ / 2) + Real.pi / 2 by ring,
      Real.sin_add_pi_div_two]
    ring_nf

private theorem unit_pair_120 (a : ℝ) :
    uVec a + uVec (a + 2 * Real.pi / 3) = uVec (a + Real.pi / 3) := by
  rw [← uVec_add_two_pi_div_three]
  abel

private theorem two_scaled_unit_sq (a b θ φ : ℝ) :
    dist (a • uVec θ + b • uVec φ) 0 ^ 2 =
      a ^ 2 + b ^ 2 + 2 * a * b * Real.cos (θ - φ) := by
  rw [plane_dist_sq]
  simp only [uVec, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, sub_zero, Real.cos_sub]
  linear_combination a ^ 2 * Real.sin_sq_add_cos_sq θ + b ^ 2 * Real.sin_sq_add_cos_sq φ

/-- Displacement from the first apex to the merged apex two columns to its right. -/
noncomputable def escapeVec (t₁ t₂ : ℝ) : Plane :=
  uVec (-Real.pi / 3) + uVec (Real.pi / 3 - t₁) + uVec (Real.pi / 3 - t₁ - t₂)

noncomputable def escapeSq (t₁ t₂ a ψ : ℝ) : ℝ :=
  dist (escapeVec t₁ t₂ + uVec ψ) (uVec a) ^ 2

private theorem escapeSq_as_top (t₁ t₂ a ψ : ℝ) :
    escapeSq t₁ t₂ a ψ = arcSq (escapeVec t₁ t₂ + uVec ψ) 1 a := by
  rw [arcSq_eq_dist, one_smul, dist_comm]
  rfl

private theorem escapeSq_as_side (t₁ t₂ a ψ : ℝ) :
    escapeSq t₁ t₂ a ψ = arcSq (uVec a - escapeVec t₁ t₂) 1 ψ := by
  rw [arcSq_eq_dist, one_smul, escapeSq, dist_eq_norm, dist_eq_norm]
  congr 2
  abel

private theorem escapeSq_as_diag (t₁ t₂ a δ : ℝ) :
    escapeSq t₁ t₂ a (a + δ) =
      arcSq (-escapeVec t₁ t₂) (2 * Real.sin (δ / 2)) (a + (δ + Real.pi) / 2) := by
  rw [arcSq_eq_dist, escapeSq, dist_eq_norm, dist_eq_norm, ← unit_chord]
  congr 2
  abel

private theorem escapeVec_tip (t₁ t₂ : ℝ) :
    escapeVec t₁ t₂ + uVec (Real.pi - t₁ - t₂) =
      uVec (-Real.pi / 3) + uVec (Real.pi / 3 - t₁) + uVec (2 * Real.pi / 3 - t₁ - t₂) := by
  have h := unit_pair_120 (Real.pi / 3 - t₁ - t₂)
  rw [show Real.pi / 3 - t₁ - t₂ + 2 * Real.pi / 3 = Real.pi - t₁ - t₂ by ring,
    show Real.pi / 3 - t₁ - t₂ + Real.pi / 3 = 2 * Real.pi / 3 - t₁ - t₂ by ring] at h
  unfold escapeVec
  rw [add_assoc, add_assoc, h]
  abel

/-- The upper left vertex of the escape triangle is strictly inside the unit disk. -/
theorem escape_vertex_two {t₁ t₂ : ℝ} (h₁ : 0 ≤ t₁) (h₂ : 0 ≤ t₂)
    (hs : t₁ + t₂ < Real.pi / 3) :
    escapeSq t₁ t₂ (Real.pi / 3 - t₁) (Real.pi - t₁ - t₂) < 1 := by
  have hn := Erdos1066.Lower19_72.OuterM1Credits.uVec_shift_pi (-Real.pi / 3)
  rw [show -Real.pi / 3 + Real.pi = 2 * Real.pi / 3 by ring] at hn
  have he : escapeSq t₁ t₂ (Real.pi / 3 - t₁) (Real.pi - t₁ - t₂) =
      dist (uVec (2 * Real.pi / 3 - t₁ - t₂)) (uVec (2 * Real.pi / 3)) ^ 2 := by
    rw [escapeSq, escapeVec_tip, hn, dist_eq_norm, dist_eq_norm]
    congr 2
    abel
  rw [he, uVec_dist_sq,
    show 2 * Real.pi / 3 - t₁ - t₂ - 2 * Real.pi / 3 = -(t₁ + t₂) by ring, Real.cos_neg]
  have hc := Real.strictAntiOn_cos
    (show t₁ + t₂ ∈ Set.Icc 0 Real.pi by constructor <;> linarith [Real.pi_pos])
    (show Real.pi / 3 ∈ Set.Icc 0 Real.pi by constructor <;> linarith [Real.pi_pos]) hs
  rw [Real.cos_pi_div_three] at hc
  linarith

/-- The lower left vertex of the escape triangle lies in the closed disk. -/
theorem escape_vertex_one {t₁ t₂ : ℝ} (h₁ : 0 ≤ t₁) (h₂ : 0 ≤ t₂)
    (hs : t₁ + 2 * t₂ < Real.pi / 3) :
    escapeSq t₁ t₂ (Real.pi / 3 - t₁) (2 * Real.pi / 3 + t₂) ≤ 1 := by
  have hn := Erdos1066.Lower19_72.OuterM1Credits.uVec_shift_pi (-Real.pi / 3)
  rw [show -Real.pi / 3 + Real.pi = 2 * Real.pi / 3 by ring] at hn
  have he : escapeSq t₁ t₂ (Real.pi / 3 - t₁) (2 * Real.pi / 3 + t₂) =
      dist (uVec (2 * Real.pi / 3 + t₂) + uVec (Real.pi / 3 - t₁ - t₂))
        (uVec (2 * Real.pi / 3)) ^ 2 := by
    rw [escapeSq, escapeVec, hn, dist_eq_norm, dist_eq_norm]
    congr 2
    abel
  rw [he]
  have hd := three_unit_arc_le
    (show Real.pi / 3 - t₁ - t₂ ≤ 2 * Real.pi / 3 by linarith [Real.pi_pos])
    (show 2 * Real.pi / 3 ≤ 2 * Real.pi / 3 + t₂ by linarith)
    (show 2 * Real.pi / 3 + t₂ - (Real.pi / 3 - t₁ - t₂) ≤ Real.pi by linarith [Real.pi_pos])
  nlinarith [dist_nonneg (x := uVec (2 * Real.pi / 3 + t₂) + uVec (Real.pi / 3 - t₁ - t₂))
    (y := uVec (2 * Real.pi / 3))]

private theorem escape_vertex_three_right_sq (s : ℝ) :
    escapeSq s 0 (2 * Real.pi / 3 - 2 * s) (Real.pi - s) =
      3 + 4 * Real.cos s ^ 2 - 6 * Real.cos s := by
  have hA := unit_pair (Real.pi / 2 - s) (Real.pi / 6)
  rw [show Real.pi / 2 - s + Real.pi / 6 = 2 * Real.pi / 3 - s by ring,
    show Real.pi / 2 - s - Real.pi / 6 = Real.pi / 3 - s by ring,
    Real.cos_pi_div_six, show 2 * (Real.sqrt 3 / 2) = Real.sqrt 3 by ring] at hA
  have hB := unit_pair (-Real.pi / 3 - s) s
  rw [show -Real.pi / 3 - s + s = -Real.pi / 3 by ring,
    show -Real.pi / 3 - s - s = -Real.pi / 3 - 2 * s by ring] at hB
  have hn := Erdos1066.Lower19_72.OuterM1Credits.uVec_shift_pi (-Real.pi / 3 - 2 * s)
  rw [show -Real.pi / 3 - 2 * s + Real.pi = 2 * Real.pi / 3 - 2 * s by ring] at hn
  have hv : escapeVec s 0 + uVec (Real.pi - s) - uVec (2 * Real.pi / 3 - 2 * s) =
      (Real.sqrt 3) • uVec (Real.pi / 2 - s) + (2 * Real.cos s) • uVec (-Real.pi / 3 - s) := by
    have ht := escapeVec_tip s 0
    simp only [sub_zero] at ht
    rw [ht, hn, ← hA, ← hB]
    abel
  rw [escapeSq, dist_eq_norm, hv, ← dist_zero_right, two_scaled_unit_sq,
    show Real.pi / 2 - s - (-Real.pi / 3 - s) = Real.pi - Real.pi / 6 by ring,
    Real.cos_pi_sub, Real.cos_pi_div_six]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination (1 - 2 * Real.cos s) * h3

private noncomputable def escapeThreeBase (s : ℝ) : Plane :=
  uVec (-Real.pi / 3) + uVec (2 * Real.pi / 3 - s) - uVec (2 * Real.pi / 3 - 2 * s)

private theorem escapeSq_three_form (t s : ℝ) :
    escapeSq t (s - t) (2 * Real.pi / 3 - 2 * s) (Real.pi - s) =
      arcSq (-escapeThreeBase s) 1 (Real.pi / 3 - t) := by
  have ht := escapeVec_tip t (s - t)
  rw [show Real.pi - t - (s - t) = Real.pi - s by ring,
    show 2 * Real.pi / 3 - t - (s - t) = 2 * Real.pi / 3 - s by ring] at ht
  rw [escapeSq, ht, arcSq_eq_dist, one_smul, dist_eq_norm, dist_eq_norm]
  unfold escapeThreeBase
  congr 2
  abel

private theorem escape_vertex_three_zero {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ Real.pi / 6) :
    escapeSq 0 s (2 * Real.pi / 3 - 2 * s) (Real.pi - s) ≤ 1 := by
  have hp := unit_pair_120 (-Real.pi / 3)
  rw [show -Real.pi / 3 + 2 * Real.pi / 3 = Real.pi / 3 by ring,
    show -Real.pi / 3 + Real.pi / 3 = 0 by ring] at hp
  have he : escapeSq 0 s (2 * Real.pi / 3 - 2 * s) (Real.pi - s) =
      dist (uVec (2 * Real.pi / 3 - s) + uVec 0) (uVec (2 * Real.pi / 3 - 2 * s)) ^ 2 := by
    have ht := escapeVec_tip 0 s
    simp only [sub_zero] at ht
    rw [escapeSq, ht, hp, add_comm]
  rw [he]
  have hd := three_unit_arc_le
    (show 0 ≤ 2 * Real.pi / 3 - 2 * s by linarith [Real.pi_pos])
    (show 2 * Real.pi / 3 - 2 * s ≤ 2 * Real.pi / 3 - s by linarith)
    (show 2 * Real.pi / 3 - s - 0 ≤ Real.pi by linarith [Real.pi_pos])
  nlinarith [dist_nonneg (x := uVec (2 * Real.pi / 3 - s) + uVec 0)
    (y := uVec (2 * Real.pi / 3 - 2 * s))]

/-- The upper right vertex of the escape triangle lies in the closed disk. -/
theorem escape_vertex_three {t₁ t₂ : ℝ} (h₁ : 0 ≤ t₁) (h₂ : 0 ≤ t₂)
    (hs : t₁ + 2 * t₂ < Real.pi / 3) :
    escapeSq t₁ t₂ (2 * Real.pi / 3 - 2 * (t₁ + t₂)) (Real.pi - t₁ - t₂) ≤ 1 := by
  let s := t₁ + t₂
  let l := max 0 (2 * s - Real.pi / 3)
  have hs0 : 0 ≤ s := by dsimp [s]; linarith
  have hs1 : s < Real.pi / 3 := by dsimp [s]; linarith
  have hlt : l ≤ t₁ := by dsimp [l, s]; exact max_le h₁ (by linarith)
  have hts : t₁ ≤ s := by dsimp [s]; linarith
  have hl0 : 0 ≤ l := le_max_left _ _
  have hr : arcSq (-escapeThreeBase s) 1 (Real.pi / 3 - s) ≤ 1 := by
    rw [← escapeSq_three_form, sub_self, escape_vertex_three_right_sq]
    have hc := Real.cos_le_cos_of_nonneg_of_le_pi hs0
      (show Real.pi / 3 ≤ Real.pi by linarith [Real.pi_pos]) hs1.le
    rw [Real.cos_pi_div_three] at hc
    have hb := Real.cos_le_one s
    nlinarith [mul_nonneg (show 0 ≤ 2 * Real.cos s - 1 by linarith)
      (show 0 ≤ 1 - Real.cos s by linarith)]
  have hl : arcSq (-escapeThreeBase s) 1 (Real.pi / 3 - l) ≤ 1 := by
    rw [← escapeSq_three_form]
    by_cases hsmall : s ≤ Real.pi / 6
    · have he : l = 0 := max_eq_left (by linarith)
      rw [he, sub_zero]
      exact escape_vertex_three_zero hs0 hsmall
    · have he : l = 2 * s - Real.pi / 3 := max_eq_right (by linarith)
      rw [he]
      have hv := escape_vertex_two (t₁ := 2 * s - Real.pi / 3)
        (t₂ := s - (2 * s - Real.pi / 3)) (by linarith) (by linarith) (by linarith)
      convert hv.le using 1; congr 1 <;> ring
  have hi := (arcSq_interpolate (z := -escapeThreeBase s) (R := 1)
    (α := Real.pi / 3 - s) (γ := Real.pi / 3 - t₁) (β := Real.pi / 3 - l)
    le_rfl (by linarith) (by linarith) (by linarith [Real.pi_pos]) hr hl).1
  rw [← escapeSq_three_form] at hi
  have he : s - t₁ = t₂ := by dsimp [s]; ring
  rw [he] at hi
  convert hi using 1; congr 1; dsimp [s]; ring

/-- The elementary remote-flank exclusion. Its hypotheses themselves force the two turns
into the small-angle range; no additional small-curvature hypothesis is assumed. -/
theorem escape_triangle_lt {t₁ t₂ a ψ : ℝ} (h₁ : 0 ≤ t₁) (h₂ : 0 ≤ t₂)
    (ha : Real.pi / 3 - t₁ ≤ a) (hψ : ψ ≤ Real.pi - t₁ - t₂)
    (hgap : a + (Real.pi / 3 + t₁ + t₂) < ψ) : escapeSq t₁ t₂ a ψ < 1 := by
  let δ := Real.pi / 3 + t₁ + t₂
  let a₀ := Real.pi / 3 - t₁
  let a₁ := 2 * Real.pi / 3 - 2 * (t₁ + t₂)
  let ψ₁ := Real.pi - t₁ - t₂
  have ht : t₁ + 2 * t₂ < Real.pi / 3 := by linarith
  have hs : t₁ + t₂ < Real.pi / 3 := by linarith
  have had : a + δ < ψ := hgap
  have ha0 : a₀ ≤ a := ha
  have ha1 : a < a₁ := by dsimp [a₁]; linarith
  have hψ1 : ψ ≤ ψ₁ := hψ
  have he1 : a₁ + δ = ψ₁ := by dsimp [a₁, δ, ψ₁]; ring
  have hv1 : escapeSq t₁ t₂ a₀ (a₀ + δ) ≤ 1 := by
    have he : a₀ + δ = 2 * Real.pi / 3 + t₂ := by dsimp [a₀, δ]; ring
    rw [he]
    exact escape_vertex_one h₁ h₂ ht
  have hv2 : escapeSq t₁ t₂ a₀ ψ₁ < 1 := escape_vertex_two h₁ h₂ hs
  have hv3 : escapeSq t₁ t₂ a₁ ψ₁ ≤ 1 := escape_vertex_three h₁ h₂ ht
  have htop : escapeSq t₁ t₂ a ψ₁ < 1 := by
    rw [escapeSq_as_top] at hv2 hv3 ⊢
    exact (arcSq_interpolate le_rfl ha0 ha1.le
      (show a₁ - a₀ < Real.pi by dsimp [a₁, a₀]; linarith [Real.pi_pos]) hv2.le hv3).2
      (Or.inl ⟨hv2, ha1⟩)
  have hR : 1 ≤ 2 * Real.sin (δ / 2) := by
    have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two
      (x := Real.pi / 6) (y := δ / 2) (by linarith [Real.pi_pos])
      (by dsimp [δ]; linarith [Real.pi_pos]) (by dsimp [δ]; linarith)
    rw [Real.sin_pi_div_six] at hsin
    linarith
  have hdiag : escapeSq t₁ t₂ a (a + δ) ≤ 1 := by
    rw [← he1, escapeSq_as_diag] at hv3
    rw [escapeSq_as_diag] at hv1 ⊢
    exact (arcSq_interpolate hR (by linarith) (by linarith)
      (show (a₁ + (δ + Real.pi) / 2) - (a₀ + (δ + Real.pi) / 2) < Real.pi by
        dsimp [a₁, a₀]; linarith [Real.pi_pos]) hv1 hv3).1
  rw [escapeSq_as_side] at htop hdiag ⊢
  exact (arcSq_interpolate le_rfl had.le hψ1
    (show ψ₁ - (a + δ) < Real.pi by dsimp [ψ₁, δ] at *; linarith [Real.pi_pos]) hdiag htop.le).2
    (Or.inr ⟨htop, had⟩)

/-- Contrapositive form used on two distinct vertices of a penny graph. -/
theorem escape_angle_bound {t₁ t₂ a ψ : ℝ} (h₁ : 0 ≤ t₁) (h₂ : 0 ≤ t₂)
    (ha : Real.pi / 3 - t₁ ≤ a) (hψ : ψ ≤ Real.pi - t₁ - t₂)
    (hsep : 1 ≤ escapeSq t₁ t₂ a ψ) : ψ - a ≤ Real.pi / 3 + t₁ + t₂ := by
  by_contra hn
  have hg : a + (Real.pi / 3 + t₁ + t₂) < ψ := by linarith
  have h := escape_triangle_lt h₁ h₂ ha hψ hg
  linarith

open Erdos1066.Lower19_72.OuterCornerGeo

/-- Ordered extreme external neighbors with their actual two-gap separation. -/
theorem mergedExternal_extremes (hS : CleanStrip C r) {m : ℕ}
    (hend : m + 2 ≤ intLen C r) (ht : MergedAt C r m)
    (he : (mergedExternal C r m).card = 3) :
    ∃ x z : ℝ, 0 ≤ x ∧ x + 2 * Real.pi / 3 ≤ z ∧ z ≤ Real.pi - intConc C r m ∧
      mergedApex C r m + uVec (walkAngle C (deg3Idx C r) m + x) ∈ mergedExternal C r m ∧
      mergedApex C r m + uVec (walkAngle C (deg3Idx C r) m + z) ∈ mergedExternal C r m := by
  obtain ⟨x, y, z, hx, hxy, hyz, hz, hmem⟩ := mergedExternal_three_angles hS hend ht he
  let w := fun a => mergedApex C r m + uVec (walkAngle C (deg3Idx C r) m + a)
  have hwx : w x ∈ mergedExternal C r m := hmem x (by simp)
  have hwy : w y ∈ mergedExternal C r m := hmem y (by simp)
  have hwz : w z ∈ mergedExternal C r m := hmem z (by simp)
  have hτ := cleanAt_conc_nonneg (cleanAt_of_cleanStrip hS hend)
  have hne {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ Real.pi - intConc C r m)
      (hab : a < b) : w a ≠ w b := by
    intro hab'
    have hu : uVec (walkAngle C (deg3Idx C r) m + a) =
        uVec (walkAngle C (deg3Idx C r) m + b) := add_left_cancel hab'
    have hd : dist (uVec (walkAngle C (deg3Idx C r) m + a))
        (uVec (walkAngle C (deg3Idx C r) m + b)) ^ 2 = 0 := by rw [hu, dist_self]; norm_num
    rw [uVec_dist_sq, show walkAngle C (deg3Idx C r) m + a -
      (walkAngle C (deg3Idx C r) m + b) = -(b - a) by ring, Real.cos_neg] at hd
    have hc := Real.strictAntiOn_cos (show 0 ∈ Set.Icc 0 Real.pi by simp [Real.pi_pos.le])
      (show b - a ∈ Set.Icc 0 Real.pi by constructor <;> linarith) (by linarith : 0 < b - a)
    rw [Real.cos_zero] at hc
    linarith
  have hwX {a : ℝ} (ha : w a ∈ mergedExternal C r m) : w a ∈ M.X :=
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).1
  have hdxy := M.hX (hwX hwx) (hwX hwy) (hne hx (by linarith) hxy)
  have hdyz := M.hX (hwX hwy) (hwX hwz) (hne (by linarith) hz hyz)
  have hgapxy := unit_angle_gap hdxy
  have hgapyz := unit_angle_gap hdyz
  rw [abs_of_nonpos (by linarith : x - y ≤ 0)] at hgapxy
  rw [abs_of_nonpos (by linarith : y - z ≤ 0)] at hgapyz
  exact ⟨x, z, hx, by linarith, hz, hwx, hwz⟩

/-- The three-unit displacement appearing in the analytic exclusion is the actual strip
coordinate difference, with no assumption that the preceding pair is merged. -/
theorem merged_next_displacement (j : ℕ) :
    mergedApex C r (j + 1) = ivQ C r j +
      rotVec (walkAngle C (deg3Idx C r) j) (escapeVec (intConc C r j) (intConc C r (j + 1))) := by
  obtain ⟨hl, hr, _⟩ := merged_coordinates (C := C) (r := r) j
  obtain ⟨hl', _, ht'⟩ := merged_coordinates (C := C) (r := r) (j + 1)
  have hq : mergedApex C r (j + 1) = ivQ C r (j + 1) +
      uVec (walkAngle C (deg3Idx C r) (j + 1) + Real.pi / 3 - intConc C r (j + 1)) := by
    rw [hl', ht']
  have hθ : walkAngle C (deg3Idx C r) (j + 1) =
      walkAngle C (deg3Idx C r) j - intConc C r j := by
    rw [intConc_eq_walkAngle_sub]; ring
  have hn := Erdos1066.Lower19_72.OuterM1Credits.uVec_shift_pi
    (walkAngle C (deg3Idx C r) j - Real.pi / 3)
  rw [show walkAngle C (deg3Idx C r) j - Real.pi / 3 + Real.pi =
    walkAngle C (deg3Idx C r) j + 2 * Real.pi / 3 by ring] at hn
  rw [hq, hr, hl, hθ, hn]
  simp only [escapeVec, rotVec_add, rotVec_uVec]
  rw [show walkAngle C (deg3Idx C r) j + -Real.pi / 3 =
      walkAngle C (deg3Idx C r) j - Real.pi / 3 by ring,
    show walkAngle C (deg3Idx C r) j + (Real.pi / 3 - intConc C r j) =
      walkAngle C (deg3Idx C r) j + Real.pi / 3 - intConc C r j by ring,
    show walkAngle C (deg3Idx C r) j + (Real.pi / 3 - intConc C r j - intConc C r (j + 1)) =
      walkAngle C (deg3Idx C r) j - intConc C r j + Real.pi / 3 - intConc C r (j + 1) by ring]
  abel

/-- Actual curved-strip `2!` angular drop. The state of the middle column is not needed:
three external neighbors and failure of the optional old-flank adjacency suffice. -/
theorem v10_right_escape_angle (hS : CleanStrip C r) {j : ℕ}
    (hj : 1 ≤ j) (hend : j + 4 ≤ intLen C r)
    (A : SpanUpperAngles C r (j - 1)) (B : SpanUpperAngles C r (j + 1))
    (hB : v10ColState C r (j + 2) = .st2)
    (ht : MergedAt C r (j + 1)) (he : (mergedExternal C r (j + 1)).card = 3)
    (hn : dist (mergedApex C r (j + 1)) A.s ≠ 1) :
    B.aR - A.aR ≤ -Real.pi / 3 + 2 * (intConc C r j + intConc C r (j + 1)) := by
  obtain ⟨x, z, hx, hxz, hz, hxe, hze⟩ := mergedExternal_extremes hS (by omega) ht he
  have hτ₁ := cleanAt_conc_nonneg (cleanAt_of_cleanStrip hS (by omega : j + 2 ≤ intLen C r))
  have hτ₂ := cleanAt_conc_nonneg (cleanAt_of_cleanStrip hS (by omega : j + 3 ≤ intLen C r))
  have hcB : (apexUpper C r (j + 1)).card = 2 := by
    simpa only [v10Upper, show j + 2 - 1 = j + 1 by omega] using (v10ColState_st2_iff _).mp hB
  have hgap := B.gap
  rw [hcB] at hgap
  norm_num at hgap
  have hBhi := B.hL_hi
  have hbhi : B.aR - intConc C r (j + 1) < 2 * Real.pi / 3 := by linarith [Real.pi_pos]
  have hBmem : B.s ∈ v10Upper C r (j + 2) := by
    simpa only [v10Upper, show j + 2 - 1 = j + 1 by omega] using B.hs
  have hneB : mergedApex C r (j + 1) + uVec (walkAngle C (deg3Idx C r) (j + 1) + x) ≠ B.s := by
    intro h
    exact (Finset.mem_sdiff.mp hxe).2 (by rw [h]; simp [mergedSupport, hBmem])
  have hxX := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hxe).1).1
  have hdB := M.hX hxX (apexUpper_mem_X B.hs) hneB
  have hθ : walkAngle C (deg3Idx C r) (j + 2) =
      walkAngle C (deg3Idx C r) (j + 1) - intConc C r (j + 1) := by
    rw [intConc_eq_walkAngle_sub C r (j + 1)]
    ring
  obtain ⟨_, hqr, htc⟩ := merged_coordinates (C := C) (r := r) (j + 1)
  have htq : mergedApex C r (j + 1) = ivQ C r (j + 2) +
      uVec (walkAngle C (deg3Idx C r) (j + 1) + 2 * Real.pi / 3) := by
    rw [hqr, htc]; abel
  have hBr : B.s = ivQ C r (j + 2) +
      uVec (walkAngle C (deg3Idx C r) (j + 1) + (B.aR - intConc C r (j + 1))) := by
    have h := B.hs_rep
    rw [show j + 1 + 1 = j + 2 by omega, hθ] at h
    convert h using 1; congr 2; ring
  rw [htq, hBr, add_assoc, ← rotVec_uVec, ← rotVec_uVec, ← rotVec_uVec,
    ← rotVec_add, dist_translate_rotVec] at hdB
  have hright : B.aR - intConc C r (j + 1) ≤ x := by
    by_contra h
    have hd := three_unit_arc_lt (show x < B.aR - intConc C r (j + 1) by linarith)
      hbhi (show 2 * Real.pi / 3 - x < Real.pi by linarith [Real.pi_pos])
    linarith
  have hzX := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hze).1).1
  have hneA : mergedApex C r (j + 1) + uVec (walkAngle C (deg3Idx C r) (j + 1) + z) ≠ A.s := by
    intro h
    have hd := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hze).1).2
    exact hn (h ▸ hd)
  have hdA := M.hX hzX (apexUpper_mem_X A.hs) hneA
  have hθj : walkAngle C (deg3Idx C r) (j + 1) =
      walkAngle C (deg3Idx C r) j - intConc C r j := by
    rw [intConc_eq_walkAngle_sub]; ring
  have hAr : A.s = ivQ C r j + uVec (walkAngle C (deg3Idx C r) j + A.aR) := by
    simpa only [show j - 1 + 1 = j by omega, intApex] using A.hs_rep
  rw [merged_next_displacement j, hAr, hθj,
    show walkAngle C (deg3Idx C r) j - intConc C r j + z =
      walkAngle C (deg3Idx C r) j + (z - intConc C r j) by ring,
    ← rotVec_uVec, ← rotVec_uVec, add_assoc, ← rotVec_add, dist_translate_rotVec] at hdA
  have hRlo := A.hR_lo
  rw [show j - 1 + 1 = j by omega] at hRlo
  have hbound := escape_angle_bound hτ₁ hτ₂ hRlo
    (show z - intConc C r j ≤ Real.pi - intConc C r j - intConc C r (j + 1) by linarith)
    (show 1 ≤ escapeSq (intConc C r j) (intConc C r (j + 1)) A.aR (z - intConc C r j) by
      unfold escapeSq; nlinarith)
  linarith

private noncomputable def flipVec (v : Plane) : Plane := !₂[-v 0, v 1]

private theorem flipVec_add (u v : Plane) : flipVec (u + v) = flipVec u + flipVec v := by
  ext k; fin_cases k <;> simp [flipVec]; ring

private theorem flipVec_uVec (a : ℝ) : flipVec (uVec a) = uVec (Real.pi - a) := by
  ext k; fin_cases k <;> simp [flipVec, uVec, Real.cos_pi_sub, Real.sin_pi_sub]

private theorem flipVec_flip (v : Plane) : flipVec (flipVec v) = v := by
  ext k; fin_cases k <;> simp [flipVec]

private theorem dist_flipVec (u v : Plane) : dist (flipVec u) (flipVec v) = dist u v := by
  have he : dist (flipVec u) (flipVec v) ^ 2 = dist u v ^ 2 := by
    rw [plane_dist_sq, plane_dist_sq]
    simp [flipVec]
    ring
  nlinarith [dist_nonneg (x := u) (y := v), dist_nonneg (x := flipVec u) (y := flipVec v)]

private theorem merged_prev_displacement (j : ℕ) :
    mergedApex C r j = ivQ C r (j + 2) + rotVec (walkAngle C (deg3Idx C r) (j + 2))
      (flipVec (escapeVec (intConc C r (j + 1)) (intConc C r j))) := by
  obtain ⟨_, hr, ht⟩ := merged_coordinates (C := C) (r := r) j
  obtain ⟨hl', hr', _⟩ := merged_coordinates (C := C) (r := r) (j + 1)
  have hq : mergedApex C r j = ivQ C r (j + 1) +
      uVec (walkAngle C (deg3Idx C r) j + 2 * Real.pi / 3) := by
    rw [hr, ht]; abel
  rw [hq, hl', hr']
  simp only [escapeVec, flipVec_add, flipVec_uVec, rotVec_add, rotVec_uVec]
  have hθ1 : walkAngle C (deg3Idx C r) j =
      walkAngle C (deg3Idx C r) (j + 1) + intConc C r j := by
    rw [intConc_eq_walkAngle_sub]; ring
  have hθ2 : walkAngle C (deg3Idx C r) (j + 2) =
      walkAngle C (deg3Idx C r) (j + 1) - intConc C r (j + 1) := by
    rw [intConc_eq_walkAngle_sub C r (j + 1)]; ring
  rw [show walkAngle C (deg3Idx C r) (j + 2) + (Real.pi - -Real.pi / 3) =
      (walkAngle C (deg3Idx C r) (j + 1) + Real.pi / 3 - intConc C r (j + 1)) + Real.pi by rw [hθ2]; ring,
    Erdos1066.Lower19_72.OuterM1Credits.uVec_shift_pi,
    show walkAngle C (deg3Idx C r) (j + 2) + (Real.pi - (Real.pi / 3 - intConc C r (j + 1))) =
      walkAngle C (deg3Idx C r) (j + 1) + 2 * Real.pi / 3 by rw [hθ2]; ring,
    show walkAngle C (deg3Idx C r) (j + 2) +
      (Real.pi - (Real.pi / 3 - intConc C r (j + 1) - intConc C r j)) =
      walkAngle C (deg3Idx C r) j + 2 * Real.pi / 3 by rw [hθ2, hθ1]; ring]
  abel

/-- Actual curved-strip non-star `1L` angular drop, obtained from the same analytic
exclusion after reflection. Again no middle-column state hypothesis is needed. -/
theorem v10_left_escape_angle (hS : CleanStrip C r) {j : ℕ}
    (hj : 1 ≤ j) (hend : j + 4 ≤ intLen C r)
    (A : SpanUpperAngles C r (j - 1)) (B : SpanUpperAngles C r (j + 1))
    (hA : v10ColState C r j = .st2)
    (ht : MergedAt C r j) (he : (mergedExternal C r j).card = 3)
    (hn : dist (mergedApex C r j) B.l ≠ 1) :
    B.aL - A.aL ≤ -Real.pi / 3 + 2 * (intConc C r j + intConc C r (j + 1)) := by
  obtain ⟨x, z, hx, hxz, hz, hxe, hze⟩ := mergedExternal_extremes hS (by omega) ht he
  have hτ₁ := cleanAt_conc_nonneg (cleanAt_of_cleanStrip hS (by omega : j + 2 ≤ intLen C r))
  have hτ₂ := cleanAt_conc_nonneg (cleanAt_of_cleanStrip hS (by omega : j + 3 ≤ intLen C r))
  have hcA : (apexUpper C r (j - 1)).card = 2 := (v10ColState_st2_iff _).mp hA
  have hgap := A.gap
  rw [hcA] at hgap
  norm_num at hgap
  have hAlo := A.hR_lo
  rw [show j - 1 + 1 = j by omega] at hAlo
  have halo : Real.pi / 3 - intConc C r j < A.aL := by linarith [Real.pi_pos]
  have hAmem : A.l ∈ v10Upper C r j := A.hl
  have hneA : mergedApex C r j + uVec (walkAngle C (deg3Idx C r) j + z) ≠ A.l := by
    intro h
    exact (Finset.mem_sdiff.mp hze).2 (by rw [h]; simp [mergedSupport, hAmem])
  have hzX := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hze).1).1
  have hdA := M.hX hzX (apexUpper_mem_X A.hl) hneA
  obtain ⟨hql, _, htc⟩ := merged_coordinates (C := C) (r := r) j
  have htq : mergedApex C r j = ivQ C r j +
      uVec (walkAngle C (deg3Idx C r) j + (Real.pi / 3 - intConc C r j)) := by
    rw [hql, htc]
    congr 2
    ring
  have hAr : A.l = ivQ C r j + uVec (walkAngle C (deg3Idx C r) j + A.aL) := by
    simpa only [show j - 1 + 1 = j by omega, intApex] using A.hl_rep
  rw [htq, hAr, add_assoc, ← rotVec_uVec, ← rotVec_uVec, ← rotVec_uVec,
    ← rotVec_add, dist_translate_rotVec] at hdA
  have hleft : z ≤ A.aL := by
    by_contra h
    have hd := three_unit_arc_lt halo (show A.aL < z by linarith)
      (show z - (Real.pi / 3 - intConc C r j) < Real.pi by linarith [Real.pi_pos])
    rw [add_comm (uVec z)] at hd
    linarith
  have hxX := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hxe).1).1
  have hneB : mergedApex C r j + uVec (walkAngle C (deg3Idx C r) j + x) ≠ B.l := by
    intro h
    have hd := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hxe).1).2
    exact hn (h ▸ hd)
  have hdB := M.hX hxX (apexUpper_mem_X B.hl) hneB
  have hθ : walkAngle C (deg3Idx C r) j = walkAngle C (deg3Idx C r) (j + 2) +
      intConc C r j + intConc C r (j + 1) := by
    rw [intConc_eq_walkAngle_sub, intConc_eq_walkAngle_sub]; ring
  have hBr : B.l = ivQ C r (j + 2) + uVec (walkAngle C (deg3Idx C r) (j + 2) + B.aL) := by
    simpa only [show j + 1 + 1 = j + 2 by omega, intApex] using B.hl_rep
  rw [merged_prev_displacement j, hBr, hθ,
    show walkAngle C (deg3Idx C r) (j + 2) + intConc C r j + intConc C r (j + 1) + x =
      walkAngle C (deg3Idx C r) (j + 2) + (x + intConc C r j + intConc C r (j + 1)) by ring,
    ← rotVec_uVec (walkAngle C (deg3Idx C r) (j + 2)) (x + intConc C r j + intConc C r (j + 1)),
    ← rotVec_uVec (walkAngle C (deg3Idx C r) (j + 2)) B.aL,
    add_assoc, ← rotVec_add, dist_translate_rotVec,
    ← dist_flipVec, flipVec_add, flipVec_flip, flipVec_uVec, flipVec_uVec] at hdB
  have hBhi := B.hL_hi
  have hbound := escape_angle_bound hτ₂ hτ₁
    (show Real.pi / 3 - intConc C r (j + 1) ≤ Real.pi - B.aL by linarith)
    (show Real.pi - (x + intConc C r j + intConc C r (j + 1)) ≤
      Real.pi - intConc C r (j + 1) - intConc C r j by linarith)
    (show 1 ≤ escapeSq (intConc C r (j + 1)) (intConc C r j)
      (Real.pi - B.aL) (Real.pi - (x + intConc C r j + intConc C r (j + 1))) by
      unfold escapeSq; nlinarith)
  linarith

/-- Half-weighted local `2!` credit. The endpoint halves are exposed for later path
composition instead of declaring overlapping four-vertex supports disjoint. -/
theorem v10_right_escape_half_credit (hS : CleanStrip C r) {j : ℕ}
    (hj : 1 ≤ j) (hend : j + 4 ≤ intLen C r)
    (A : SpanUpperAngles C r (j - 1)) (B : SpanUpperAngles C r (j + 1))
    (hA : v10ColState C r j = .st2) (hB : v10ColState C r (j + 2) = .st2)
    (ht : MergedAt C r (j + 1)) (he : (mergedExternal C r (j + 1)).card = 3)
    (hn : dist (mergedApex C r (j + 1)) A.s ≠ 1) :
    300 * ddeg ≤ intConc C r (j - 1) / 2 + intConc C r j +
      intConc C r (j + 1) + intConc C r (j + 2) / 2 := by
  have ha := v10_right_escape_angle hS hj hend A B hB ht he hn
  have hcA : (apexUpper C r (j - 1)).card = 2 := (v10ColState_st2_iff _).mp hA
  have hg := A.gap
  rw [hcA] at hg
  norm_num at hg
  have hhi := A.hL_hi
  have hlo := B.hR_lo
  rw [show j + 1 + 1 = j + 2 by omega] at hlo
  rw [← pi_div_six_eq_ddeg]
  linarith

/-- Half-weighted local non-star `1L` credit. -/
theorem v10_left_escape_half_credit (hS : CleanStrip C r) {j : ℕ}
    (hj : 1 ≤ j) (hend : j + 4 ≤ intLen C r)
    (A : SpanUpperAngles C r (j - 1)) (B : SpanUpperAngles C r (j + 1))
    (hA : v10ColState C r j = .st2) (hB : v10ColState C r (j + 2) = .st2)
    (ht : MergedAt C r j) (he : (mergedExternal C r j).card = 3)
    (hn : dist (mergedApex C r j) B.l ≠ 1) :
    300 * ddeg ≤ intConc C r (j - 1) / 2 + intConc C r j +
      intConc C r (j + 1) + intConc C r (j + 2) / 2 := by
  have ha := v10_left_escape_angle hS hj hend A B hA ht he hn
  have hcB : (apexUpper C r (j + 1)).card = 2 := by
    simpa only [v10Upper, show j + 2 - 1 = j + 1 by omega] using (v10ColState_st2_iff _).mp hB
  have hg := B.gap
  rw [hcB] at hg
  norm_num at hg
  have hhi := A.hL_hi
  have hlo := B.hR_lo
  rw [show j + 1 + 1 = j + 2 by omega] at hlo
  rw [← pi_div_six_eq_ddeg]
  linarith

private theorem escape_half_to_credit (hS : CleanStrip C r) {j : ℕ}
    (hj : 1 ≤ j) (hend : j + 4 ≤ intLen C r)
    (hh : 300 * ddeg ≤ intConc C r (j - 1) / 2 + intConc C r j +
      intConc C r (j + 1) + intConc C r (j + 2) / 2) :
    ConcCredit C r (win C r (j - 1) 4) (300 * ddeg) := by
  apply concCredit_window (by omega)
    (fun i _ hi => cleanAt_of_cleanStrip hS (by omega))
  have h0 := cleanAt_conc_nonneg (cleanAt_of_cleanStrip hS (by omega : j - 1 + 2 ≤ intLen C r))
  have h3 := cleanAt_conc_nonneg (cleanAt_of_cleanStrip hS (by omega : j + 2 + 2 ≤ intLen C r))
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero,
    show j - 1 + 1 = j by omega, show j - 1 + 2 = j + 1 by omega,
    show j - 1 + 3 = j + 2 by omega]
  linarith

theorem v10_right_escape_credit (hS : CleanStrip C r) {j : ℕ}
    (hj : 1 ≤ j) (hend : j + 4 ≤ intLen C r)
    (A : SpanUpperAngles C r (j - 1)) (B : SpanUpperAngles C r (j + 1))
    (hA : v10ColState C r j = .st2) (hB : v10ColState C r (j + 2) = .st2)
    (ht : MergedAt C r (j + 1)) (he : (mergedExternal C r (j + 1)).card = 3)
    (hn : dist (mergedApex C r (j + 1)) A.s ≠ 1) :
    ConcCredit C r (win C r (j - 1) 4) (300 * ddeg) :=
  escape_half_to_credit hS hj hend (v10_right_escape_half_credit hS hj hend A B hA hB ht he hn)

theorem v10_left_escape_credit (hS : CleanStrip C r) {j : ℕ}
    (hj : 1 ≤ j) (hend : j + 4 ≤ intLen C r)
    (A : SpanUpperAngles C r (j - 1)) (B : SpanUpperAngles C r (j + 1))
    (hA : v10ColState C r j = .st2) (hB : v10ColState C r (j + 2) = .st2)
    (ht : MergedAt C r j) (he : (mergedExternal C r j).card = 3)
    (hn : dist (mergedApex C r j) B.l ≠ 1) :
    ConcCredit C r (win C r (j - 1) 4) (300 * ddeg) :=
  escape_half_to_credit hS hj hend (v10_left_escape_half_credit hS hj hend A B hA hB ht he hn)

private theorem hexSite_unit_direction (v : Plane) (a : ℝ) (k : Fin 6) :
    hexSite v (uVec a) k = v + uVec (a + k.val * (Real.pi / 3)) := by
  ext i; fin_cases i <;> simp [hexSite, rotFromX, uVec, Real.cos_add, Real.sin_add]

/-- A degree-six merged apex forces a flat shared base turn. The nearby sixth-root site
would otherwise be strictly closer than one to the other parent. -/
theorem merged_deg6_conc_zero (hS : CleanStrip C r) {m : ℕ}
    (hend : m + 2 ≤ intLen C r) (ht : MergedAt C r m)
    (h6 : (unitNbs M.X (mergedApex C r m)).card = 6) : intConc C r m = 0 := by
  classical
  have ht0 := cleanAt_conc_nonneg (cleanAt_of_cleanStrip hS hend)
  have ht1 := merged_conc_lt_pi_div_three hS hend ht
  obtain ⟨hl, hr, htc⟩ := merged_coordinates (C := C) (r := r) m
  let θ := walkAngle C (deg3Idx C r) m
  have hL : ivQ C r m - mergedApex C r m = uVec (θ + 4 * Real.pi / 3 - intConc C r m) := by
    have hn := Erdos1066.Lower19_72.OuterM1Credits.uVec_shift_pi (θ + Real.pi / 3 - intConc C r m)
    rw [show θ + Real.pi / 3 - intConc C r m + Real.pi = θ + 4 * Real.pi / 3 - intConc C r m by ring] at hn
    rw [hl, htc, hn]
    dsimp [θ]
    abel
  have hR : ivQ C r (m + 1) = mergedApex C r m + uVec (θ + 5 * Real.pi / 3) := by
    have hn := Erdos1066.Lower19_72.OuterM1Credits.uVec_shift_pi (θ + 2 * Real.pi / 3)
    rw [show θ + 2 * Real.pi / 3 + Real.pi = θ + 5 * Real.pi / 3 by ring] at hn
    rw [hr, htc, hn]
    dsimp [θ]
    abel
  have hmem : ivQ C r m ∈ unitNbs M.X (mergedApex C r m) :=
    Finset.mem_filter.mpr ⟨ivQ_mem_X C r (hS.htri m (by omega)),
      by rw [dist_comm]; exact mergedApex_dist_left C r m⟩
  have hhex := deg_six_forces_hexagon h6 hmem
    (fun u hu => by rw [dist_comm]; exact (Finset.mem_filter.mp hu).2)
    (fun u hu v hv huv => M.hX (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv).1 huv)
    ⟨1, by omega⟩
  rw [hL, hexSite_unit_direction] at hhex
  norm_num only [Nat.cast_one, one_mul] at hhex
  rw [show θ + 4 * Real.pi / 3 - intConc C r m + Real.pi / 3 =
    θ + 5 * Real.pi / 3 - intConc C r m by ring] at hhex
  let x := mergedApex C r m + uVec (θ + 5 * Real.pi / 3 - intConc C r m)
  have hxX : x ∈ M.X := (Finset.mem_filter.mp hhex).1
  have hqX := ivQ_mem_X C r (hS.htri (m + 1) (by omega))
  have hd : dist x (ivQ C r (m + 1)) ^ 2 = 2 - 2 * Real.cos (intConc C r m) := by
    rw [hR]
    dsimp only [x]
    rw [dist_add_left, uVec_dist_sq,
      show θ + 5 * Real.pi / 3 - intConc C r m - (θ + 5 * Real.pi / 3) = -intConc C r m by ring,
      Real.cos_neg]
  by_contra hn
  have htpos : 0 < intConc C r m := lt_of_le_of_ne ht0 (Ne.symm hn)
  have hc1 := Real.strictAntiOn_cos (show 0 ∈ Set.Icc 0 Real.pi by simp [Real.pi_pos.le])
    (show intConc C r m ∈ Set.Icc 0 Real.pi by constructor <;> linarith [Real.pi_pos]) htpos
  rw [Real.cos_zero] at hc1
  have hc2 := Real.strictAntiOn_cos
    (show intConc C r m ∈ Set.Icc 0 Real.pi by constructor <;> linarith [Real.pi_pos])
    (show Real.pi / 3 ∈ Set.Icc 0 Real.pi by constructor <;> linarith [Real.pi_pos]) ht1
  rw [Real.cos_pi_div_three] at hc2
  have hne : x ≠ ivQ C r (m + 1) := by intro he; rw [he, dist_self] at hd; nlinarith
  have hsep := M.hX hxX hqX hne
  nlinarith

/-- On two adjacent three-upper columns, degree six costs at least 120 degrees. This
excludes the potentially four-charged-neighbor case in the `hReal ≤ 3` regime. -/
theorem merged_three_three_deg_le_five (hS : CleanStrip C r) {m : ℕ}
    (hm : 1 ≤ m) (hend : m + 3 ≤ intLen C r) (ht : MergedAt C r m)
    (hL : v10ColState C r m = .st3) (hR : v10ColState C r (m + 1) = .st3)
    (hreal : hReal C r ≤ 3) : (unitNbs M.X (mergedApex C r m)).card ≤ 5 := by
  have hle := M.deg_le_six ht.1
  by_contra hn
  have hz := merged_deg6_conc_zero hS (by omega) ht (by omega)
  have hcolL := col3At_of_v10ColState hS hm (by omega) hL
  have hcolR := col3At_of_v10ColState hS (by omega) hend hR
  have hcl := apexUpper_col3_conc_ge_600 hcolL.1 hcolL.2.1 hcolL.2.2
  have hcr := apexUpper_col3_conc_ge_600 hcolR.1 hcolR.2.1 hcolR.2.2
  simp only [show m - 1 + 1 = m by omega, Nat.add_sub_cancel, hz, add_zero, zero_add] at hcl hcr
  have hc : ConcCredit C r (win C r (m - 1) 3) (1200 * ddeg) := by
    apply concCredit_window (by omega) (fun j _ hj => cleanAt_of_cleanStrip hS (by omega))
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero,
      show m - 1 + 1 = m by omega, show m - 1 + 2 = m + 1 by omega, hz]
    linarith
  have hh : 4 ≤ hReal C r := by
    apply (le_hReal_iff 4).mpr
    have h := concCredit_le_cleanConc hc
    norm_num
    linarith
  omega

/-- With both parents uncharged, degree at most five gives the required bound even
when a middle upper neighbor of a three-upper column is already charged. -/
theorem merged_charged_le_three_of_deg5 (hS : CleanStrip C r) {m : ℕ}
    (hend : m + 2 ≤ intLen C r) {ch : Finset Plane}
    (hL : ivQ C r m ∉ ch) (hR : ivQ C r (m + 1) ∉ ch)
    (h5 : (unitNbs M.X (mergedApex C r m)).card ≤ 5) :
    (unitNbs M.X (mergedApex C r m) ∩ ch).card ≤ 3 := by
  classical
  have hp : {ivQ C r m, ivQ C r (m + 1)} ⊆ unitNbs M.X (mergedApex C r m) :=
    (merged_parents_subset hS hend).trans Finset.inter_subset_left
  have hd : Disjoint (unitNbs M.X (mergedApex C r m) ∩ ch)
      {ivQ C r m, ivQ C r (m + 1)} := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact hL (Finset.mem_inter.mp hx).2
    · exact hR (Finset.mem_inter.mp hx).2
  have hc := Finset.card_le_card (Finset.union_subset
    (Finset.inter_subset_left : unitNbs M.X (mergedApex C r m) ∩ ch ⊆ _) hp)
  rw [Finset.card_union_of_disjoint hd,
    Finset.card_pair ((ivQ_succ_dist_ge_one C r hS.hT (by omega)).2)] at hc
  omega

/-- The merged `(3,3)` branch has charged budget three without discarding either
column's middle upper neighbor from the charged set. -/
theorem merged_three_three_charged_le_three (hS : CleanStrip C r) {m : ℕ}
    (hm : 1 ≤ m) (hend : m + 3 ≤ intLen C r) (ht : MergedAt C r m)
    (hL : v10ColState C r m = .st3) (hR : v10ColState C r (m + 1) = .st3)
    (hreal : hReal C r ≤ 3) {ch : Finset Plane}
    (hqL : ivQ C r m ∉ ch) (hqR : ivQ C r (m + 1) ∉ ch) :
    (unitNbs M.X (mergedApex C r m) ∩ ch).card ≤ 3 :=
  merged_charged_le_three_of_deg5 hS (by omega) hqL hqR
    (merged_three_three_deg_le_five hS hm hend ht hL hR hreal)

/-- Uniform physical budget three under the corrected curvature cap. Only the two
upper neighbors of a `st2` column need be uncharged; `st3` middle neighbors may stay charged. -/
theorem merged_charged_le_three (hS : CleanStrip C r) {m : ℕ}
    (hm : 1 ≤ m) (hend : m + 3 ≤ intLen C r) (ht : MergedAt C r m)
    (hreal : hReal C r ≤ 3) {ch : Finset Plane}
    (hqL : ivQ C r m ∉ ch) (hqR : ivQ C r (m + 1) ∉ ch)
    (hL : v10ColState C r m = .st2 → ∀ u ∈ v10Upper C r m, u ∉ ch)
    (hR : v10ColState C r (m + 1) = .st2 → ∀ u ∈ v10Upper C r (m + 1), u ∉ ch) :
    (unitNbs M.X (mergedApex C r m) ∩ ch).card ≤ 3 := by
  classical
  by_cases h5 : (unitNbs M.X (mergedApex C r m)).card ≤ 5
  · exact merged_charged_le_three_of_deg5 hS (by omega) hqL hqR h5
  have h6 : (unitNbs M.X (mergedApex C r m)).card = 6 := by
    have := M.deg_le_six ht.1
    omega
  have hcounts := merged_deg6_upper_counts hS hm hend ht h6
  have hcL := v10Upper_card_le_three hS hm (by omega)
  have hcR := v10Upper_card_le_three hS (by omega : 1 ≤ m + 1) hend
  have hp := merged_parents_subset hS (by omega : m + 2 ≤ intLen C r)
  have hpL := (Finset.mem_inter.mp (hp (Finset.mem_insert_self _ _))).1
  have hpR := (Finset.mem_inter.mp (hp (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))).1
  have hpne := (ivQ_succ_dist_ge_one C r hS.hT (by omega : m + 1 < intLen C r)).2
  by_cases hsL : v10ColState C r m = .st2
  · obtain ⟨u, hu, hut, _⟩ := merged_deg6_left_flank hS hm (by omega) ht h6
    have hne := upper_ne_parents hm hu
    exact te_le_three M ht.1 hpL hpR hut hpne hne.1.symm hne.2.symm hqL hqR (hL hsL u hu)
  by_cases hsR : v10ColState C r (m + 1) = .st2
  · obtain ⟨u, hu, hut, _⟩ := merged_deg6_right_flank hS hend ht h6
    have hneR := (upper_ne_parents (by omega : 1 ≤ m + 1) hu).1
    have hneL : u ≠ ivQ C r m := by
      rw [v10Upper_eq (by omega)] at hu
      intro he
      exact (Finset.mem_sdiff.mp hu).2 (by simp [he])
    exact te_le_three M ht.1 hpL hpR hut hpne hneL.symm hneR.symm hqL hqR (hR hsR u hu)
  have hs3L : v10ColState C r m = .st3 := by
    apply (v10ColState_st3_iff hS hm (by omega)).mpr
    have hn := mt (v10ColState_st2_iff m).mpr hsL
    omega
  have hs3R : v10ColState C r (m + 1) = .st3 := by
    apply (v10ColState_st3_iff hS (by omega) hend).mpr
    have hn := mt (v10ColState_st2_iff (m + 1)).mpr hsR
    omega
  exact False.elim (h5 (merged_three_three_deg_le_five hS hm hend ht hs3L hs3R hreal))

/-! ## Prefix prepayments for non-selectable open flanks

Only neighbors of selected vertices in the fixed incoming prefix must already be prepaid.
Neighbors newly created by the current strip keep their ordinary deferred DP charges.
-/
namespace PrefixPrepay
open Erdos1066.Lower19_72.DPRun

/-- Prepayment needed for neighbors of selected vertices from the incoming baseProc. -/
def Paid (baseProc pending T pre : Finset Plane) : Prop :=
  ∀ x ∈ T, x ∈ baseProc → ∀ u ∈ pending, dist x u = 1 → u ∈ pre

def RealizesPre {M : MinimalCounterexample19_72} (F : RunFrontier M)
    (baseProc pending : Finset Plane) (s : State10) (val : Int) : Prop :=
  ∃ T pre : Finset Plane,
    T ⊆ F.proc ∧
    pre ⊆ openNbPlane M.X T ∧
    IsIndepPlane T ∧
    (s.ne = true → T.Nonempty) ∧
    ((s.xp || s.xq || s.xt) = true → s.ne = true) ∧
    (F.pPrev ∈ T ↔ s.xp = true) ∧
    (F.qPrev ∈ T ↔ s.xq = true) ∧
    (∀ t, F.tPrev = some t → (t ∈ T ↔ s.xt = true)) ∧
    (F.pPrev ∈ openNbPlane M.X T → s.cp = true ∨ F.pPrev ∈ pre) ∧
    (F.qPrev ∈ openNbPlane M.X T → s.cq = true ∨ F.qPrev ∈ pre) ∧
    (∀ t, F.tPrev = some t → t ∈ openNbPlane M.X T → s.ct = true ∨ t ∈ pre) ∧
    (∀ u, F.sPrev = some u → u ∈ openNbPlane M.X T → s.cs = true ∨ u ∈ pre) ∧
    (∀ u, F.rCur = some u → u ∈ openNbPlane M.X T → s.cr = true ∨ u ∈ pre) ∧
    (∀ u, F.rNext = some u → u ∈ openNbPlane M.X T → s.crPre = true ∨ u ∈ pre) ∧
    Paid baseProc pending T pre ∧
    val ≤ F.penScorePre T pre

def SoundDP10Pre {M : MinimalCounterexample19_72} (F : RunFrontier M) (baseProc pending : Finset Plane) (dp : DP10) : Prop :=
  ∀ p ∈ dp, NEG < p.2 → RealizesPre F baseProc pending p.1 p.2

theorem SoundDP10Pre.nil {M : MinimalCounterexample19_72} {baseProc pending : Finset Plane} (F : RunFrontier M) :
    SoundDP10Pre F baseProc pending [] := by
  intro p hp; cases hp

theorem SoundDP10Pre.insertMax {M : MinimalCounterexample19_72} {baseProc pending : Finset Plane} {F : RunFrontier M}
    {dp : DP10} {k : State10} {v : Int}
    (hdp : SoundDP10Pre F baseProc pending dp) (hv : NEG < v → RealizesPre F baseProc pending k v) :
    SoundDP10Pre F baseProc pending (DP10.insertMax k v dp) := by
  induction dp with
  | nil =>
    intro p hp hgt
    dsimp only [DP10.insertMax] at hp
    by_cases hle : v ≤ NEG
    · simp [hle] at hp
    · simp only [hle, ↓reduceIte, List.mem_singleton] at hp
      subst hp; exact hv hgt
  | cons hd tl ih =>
    intro p hp hgt
    dsimp only [DP10.insertMax] at hp
    have hhd : NEG < hd.2 → RealizesPre F baseProc pending hd.1 hd.2 := fun h => hdp hd (List.mem_cons_self ..) h
    have htl : SoundDP10Pre F baseProc pending tl := fun q hq => hdp q (List.mem_cons_of_mem _ hq)
    by_cases heq : (k == hd.1) = true
    · simp only [heq, ↓reduceIte, List.mem_cons] at hp
      rcases hp with rfl | hmem
      · have hkeq : k = hd.1 := eq_of_beq heq
        rcases le_total v hd.2 with hle | hle
        · rw [max_eq_right hle] at hgt ⊢; exact hhd hgt
        · rw [max_eq_left hle] at hgt ⊢; exact hkeq ▸ hv hgt
      · exact htl p hmem hgt
    · have hf : (k == hd.1) = false := Bool.eq_false_iff.mpr heq
      simp only [hf, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hp
      rcases hp with rfl | hmem
      · exact hhd hgt
      · exact ih htl p hmem hgt

theorem SoundDP10Pre.merge {M : MinimalCounterexample19_72} {baseProc pending : Finset Plane} {F : RunFrontier M}
    {d₁ d₂ : DP10} (h1 : SoundDP10Pre F baseProc pending d₁) (h2 : SoundDP10Pre F baseProc pending d₂) :
    SoundDP10Pre F baseProc pending (DP10.merge d₁ d₂) := by
  unfold DP10.merge
  induction d₁ generalizing d₂ with
  | nil => exact h2
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    apply ih (fun q hq => h1 q (List.mem_cons_of_mem _ hq))
    exact SoundDP10Pre.insertMax h2 (fun h => h1 hd (List.mem_cons_self ..) h)

/-- Fold induction helper for `DP10.stepCol`: pointwise soundness of `stepColEntry` implies
global soundness of `DP10.stepCol`! -/
theorem SoundDP10Pre.stepCol_of_entry {M : MinimalCounterexample19_72} {baseProc pending : Finset Plane}
    {F F' : RunFrontier M}
    {st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now : Bool}
    {te q_ext_k : Nat} {dp : DP10}
    (hdp : SoundDP10Pre F baseProc pending dp)
    (hentry : ∀ s sc_p ch s' sc',
      RealizesPre F baseProc pending s sc_p → NEG < sc_p →
      ch ∈ DP10.colChoices t_ex →
      DP10.stepColEntry st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now
        te q_ext_k s sc_p ch = some (s', sc') →
      NEG < sc' →
      RealizesPre F' baseProc pending s' sc') :
    SoundDP10Pre F' baseProc pending
      (DP10.stepCol st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now
        te q_ext_k dp) := by
  unfold DP10.stepCol
  have hinner : ∀ (acc : DP10) (kv : State10 × Int) (chs : List (Bool × Bool × Bool)),
      SoundDP10Pre F' baseProc pending acc →
      (NEG < kv.2 → RealizesPre F baseProc pending kv.1 kv.2) →
      (∀ ch ∈ chs, ch ∈ DP10.colChoices t_ex) →
      SoundDP10Pre F' baseProc pending (chs.foldl (fun a ch =>
        match DP10.stepColEntry st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now
            te q_ext_k kv.1 kv.2 ch with
        | none => a
        | some (s', sc') => DP10.insertMax s' sc' a) acc) := by
    intro acc kv chs hacc hkv hchs
    induction chs generalizing acc with
    | nil => exact hacc
    | cons ch tl ih =>
      simp only [List.foldl_cons]
      refine ih _ ?_ (fun c hc => hchs c (List.mem_cons_of_mem _ hc))
      cases hstep : DP10.stepColEntry st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now
          te q_ext_k kv.1 kv.2 ch with
      | none => exact hacc
      | some res =>
        apply SoundDP10Pre.insertMax hacc
        intro hgt'
        have hkv_gt : NEG < kv.2 := by
          by_contra hle; push Not at hle
          simp [DP10.stepColEntry, hle] at hstep
        exact hentry kv.1 kv.2 ch res.1 res.2 (hkv hkv_gt) hkv_gt (hchs ch (List.mem_cons_self ..)) hstep hgt'
  have houter : ∀ (l acc : DP10),
      SoundDP10Pre F baseProc pending l → SoundDP10Pre F' baseProc pending acc →
      SoundDP10Pre F' baseProc pending (l.foldl (fun a kv =>
        (DP10.colChoices t_ex).foldl (fun a2 ch =>
          match DP10.stepColEntry st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now
              te q_ext_k kv.1 kv.2 ch with
          | none => a2
          | some (s', sc') => DP10.insertMax s' sc' a2) a) acc) := by
    intro l
    induction l with
    | nil => intro acc _ hacc; exact hacc
    | cons kv tl ih =>
      intro acc hl hacc
      simp only [List.foldl_cons]
      apply ih _ (fun q hq => hl q (List.mem_cons_of_mem _ hq))
      exact hinner acc kv (DP10.colChoices t_ex) hacc (fun h => hl kv (List.mem_cons_self ..) h) (fun _ hc => hc)
  exact houter dp [] hdp (SoundDP10Pre.nil F')

/-- Column data admitting prepaid baseProc contacts at future non-selectable flanks. -/
structure ColStep {M : MinimalCounterexample19_72} (F : RunFrontier M) (baseProc pending : Finset Plane)
    (st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now : Bool)
    (te q_ext_k : Nat) where
  pK : Plane
  qK : Plane
  tCur : Option Plane
  sNext : Option Plane
  rCurNext : Option Plane
  rNextNext : Option Plane
  ht_prev_eq : F.tPrev.isSome = t_km2_ex
  ht_cur_eq : tCur.isSome = t_ex
  hs_prev_eq : F.sPrev.isSome = s_km2_op
  hr_cur_eq : F.rCur.isSome = r_km1_op
  hs_next_eq : sNext.isSome = s_km1_op
  hr_next_eq : rCurNext.isSome = r_k_op
  hrn_next_eq : rNextNext.isSome = u_r
  hpK_X : pK ∈ M.X
  hqK_X : qK ∈ M.X
  hpK_fresh : pK ∉ F.proc ∧ pK ∉ F.charged
  hqK_fresh : qK ∉ F.proc ∧ qK ∉ F.charged ∧ qK ≠ pK
  htCur_fresh : ∀ t, tCur = some t → t ∈ M.X ∧ t ∉ F.proc ∧ t ∉ F.charged ∧ t ≠ pK ∧ t ≠ qK
  hpK_nbs_proc : ∀ x ∈ F.proc, dist x pK = 1 → x = F.pPrev ∨ x = F.qPrev
  hqK_nbs_proc : ∀ x ∈ F.proc, dist x qK = 1 → x = F.qPrev
  htCur_nbs_proc : ∀ t, tCur = some t → ∀ x ∈ F.proc, dist x t = 1 → x = F.qPrev ∨ F.tPrev = some x
  htCur_not_pK : ∀ t, tCur = some t → dist pK t ≠ 1
  hpK_ext : unitNbs M.X pK ∩ (F.charged \ colFlanks sNext rCurNext rNextNext) = ∅
  hqK_ext : (unitNbs M.X qK ∩ (F.charged \ colFlanks sNext rCurNext rNextNext)).card ≤ q_ext_k
  htCur_ext : ∀ t, tCur = some t → (unitNbs M.X t ∩ (F.charged \ colFlanks sNext rCurNext rNextNext)).card ≤ te
  hpPrev_not_qK : dist F.pPrev qK ≠ 1
  hpPrev_not_tCur : ∀ t, tCur = some t → dist F.pPrev t ≠ 1
  htPrev_not_pK : ∀ t0, F.tPrev = some t0 → dist t0 pK ≠ 1
  htPrev_not_qK : ∀ t0, F.tPrev = some t0 → dist t0 qK ≠ 1
  hsPrev_not_pKqK : ∀ u, F.sPrev = some u → dist pK u ≠ 1 ∧ dist qK u ≠ 1 ∧
    (u_s = false → ∀ t, tCur = some t → dist t u ≠ 1)
  hrCur_not_pKqK : ∀ u, F.rCur = some u → dist pK u ≠ 1 ∧ dist qK u ≠ 1 ∧
    (st_km1_is3 = true → ∀ t, tCur = some t → dist t u ≠ 1)
  hnext_flanks :
    (∀ u, sNext = some u → u ∈ M.X ∧ u ∉ colNextProc F pK qK tCur ∧
      ∀ x ∈ colNextProc F pK qK tCur, dist x u = 1 → x = F.qPrev ∨ F.tPrev = some x ∨ (x ∈ F.proc ∧ (u ∈ F.charged ∨ (x ∈ baseProc ∧ u ∈ pending)))) ∧
    (∀ u, rCurNext = some u → u ∈ M.X ∧ u ∉ colNextProc F pK qK tCur ∧
      ∀ x ∈ colNextProc F pK qK tCur, dist x u = 1 → x = qK ∨ (x ∈ F.proc ∧ (F.rNext = some u ∨ (u ∈ F.charged ∨ (x ∈ baseProc ∧ u ∈ pending))))) ∧
    (∀ u, rNextNext = some u → u ∈ M.X ∧ u ∉ colNextProc F pK qK tCur ∧
      ∀ x ∈ colNextProc F pK qK tCur, dist x u = 1 → tCur = some x ∨ (x ∈ F.proc ∧ (u ∈ F.charged ∨ (x ∈ baseProc ∧ u ∈ pending))))
  hnew_ne_old_flanks :
    (∀ u, F.rCur = some u → u ≠ pK ∧ u ≠ qK ∧ ∀ t, tCur = some t → u ≠ t) ∧
    (∀ u, F.sPrev = some u → u ≠ pK ∧ u ≠ qK ∧ ∀ t, tCur = some t → u ≠ t)

noncomputable def ColStep.nextFrontier {M : MinimalCounterexample19_72} {F : RunFrontier M} {baseProc pending : Finset Plane}
    {st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now : Bool}
    {te q_ext_k : Nat}
    (S : ColStep F baseProc pending st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now te q_ext_k) :
    RunFrontier M := by
  classical
  have hch3_sub : insOpt F.sPrev (insOpt F.rCur (insOpt F.tPrev (insert F.pPrev (insert F.qPrev F.charged)))) ⊆ M.X :=
    insOpt_subset
      (insOpt_subset
        (insOpt_subset
          (Finset.insert_subset (F.hproc_sub F.hp_mem) (Finset.insert_subset (F.hproc_sub F.hq_mem) F.hcharged_sub))
          (fun t0 ht0 => F.hproc_sub (F.ht_mem t0 ht0).1))
        (fun u hu => (F.hr_sub u hu).1))
      (fun u hu => (F.hs_sub u hu).1)
  have hnot_ch3 : ∀ z, z ∉ F.proc → z ∉ F.charged →
      (∀ u, F.rCur = some u → u ≠ z) → (∀ u, F.sPrev = some u → u ≠ z) →
      z ∉ insOpt F.sPrev (insOpt F.rCur (insOpt F.tPrev (insert F.pPrev (insert F.qPrev F.charged)))) := by
    intro z hzp hzch hzr hzs
    refine notMem_insOpt (notMem_insOpt (notMem_insOpt ?_ (fun t0 ht0 h => hzp (h ▸ (F.ht_mem t0 ht0).1))) hzr) hzs
    rw [Finset.mem_insert, Finset.mem_insert]; push Not
    exact ⟨fun h => hzp (h ▸ F.hp_mem), fun h => hzp (h ▸ F.hq_mem), hzch⟩
  exact
    { proc := colNextProc F S.pK S.qK S.tCur
      hproc_sub := Finset.insert_subset S.hpK_X (Finset.insert_subset S.hqK_X
        (insOpt_subset F.hproc_sub (fun t ht => (S.htCur_fresh t ht).1)))
      charged := colNextCharged F S.tCur close_t_now \ colFlanks S.sNext S.rCurNext S.rNextNext
      hcharged_sub := by
        refine Finset.sdiff_subset.trans ?_
        unfold colNextCharged
        by_cases hcl : close_t_now = true
        · simp only [hcl, ↓reduceIte]
          exact insOpt_subset hch3_sub (fun t ht => (S.htCur_fresh t ht).1)
        · simp only [hcl]; exact hch3_sub
      pPrev := S.pK
      qPrev := S.qK
      hp_mem := Finset.mem_insert_self S.pK _
      hq_mem := Finset.mem_insert_of_mem (Finset.mem_insert_self S.qK _)
      hp_not_ch := by
        intro hmem
        have h3 := hnot_ch3 S.pK S.hpK_fresh.1 S.hpK_fresh.2
          (fun u hu => (S.hnew_ne_old_flanks.1 u hu).1) (fun u hu => (S.hnew_ne_old_flanks.2 u hu).1)
        have h1 := (Finset.mem_sdiff.mp hmem).1
        unfold colNextCharged at h1
        by_cases hcl : close_t_now = true
        · simp only [hcl, ↓reduceIte] at h1
          exact notMem_insOpt h3 (fun t ht => (S.htCur_fresh t ht).2.2.2.1) h1
        · simp only [hcl] at h1; exact h3 h1
      hq_not_ch := by
        intro hmem
        have h3 := hnot_ch3 S.qK S.hqK_fresh.1 S.hqK_fresh.2.1
          (fun u hu => (S.hnew_ne_old_flanks.1 u hu).2.1) (fun u hu => (S.hnew_ne_old_flanks.2 u hu).2.1)
        have h1 := (Finset.mem_sdiff.mp hmem).1
        unfold colNextCharged at h1
        by_cases hcl : close_t_now = true
        · simp only [hcl, ↓reduceIte] at h1
          exact notMem_insOpt h3 (fun t ht => (S.htCur_fresh t ht).2.2.2.2) h1
        · simp only [hcl] at h1; exact h3 h1
      hpq_ne := S.hqK_fresh.2.2.symm
      tPrev := if close_t_now then none else S.tCur
      ht_mem := fun t ht => by
        by_cases hcl : close_t_now = true
        · simp [hcl] at ht
        · have hclf : close_t_now = false := Bool.eq_false_iff.mpr hcl
          simp only [hclf, Bool.false_eq_true, ↓reduceIte] at ht
          have htf := S.htCur_fresh t ht
          have h3 := hnot_ch3 t htf.2.1 htf.2.2.1
            (fun u hu => (S.hnew_ne_old_flanks.1 u hu).2.2 t ht)
            (fun u hu => (S.hnew_ne_old_flanks.2 u hu).2.2 t ht)
          refine ⟨?_, ?_, htf.2.2.2.1, htf.2.2.2.2⟩
          · unfold colNextProc insOpt
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by rw [ht]; exact Finset.mem_insert_self _ _))
          · intro hmem; have h1 := (Finset.mem_sdiff.mp hmem).1
            unfold colNextCharged at h1; simp only [hclf, Bool.false_eq_true, ↓reduceIte] at h1; exact h3 h1
      sPrev := S.sNext
      rCur := S.rCurNext
      rNext := S.rNextNext
      hs_sub := fun u hu => ⟨(S.hnext_flanks.1 u hu).1, (S.hnext_flanks.1 u hu).2.1,
        fun h => (Finset.mem_sdiff.mp h).2 (by unfold colFlanks; simp [insOpt, hu])⟩
      hr_sub := fun u hu => ⟨(S.hnext_flanks.2.1 u hu).1, (S.hnext_flanks.2.1 u hu).2.1,
        fun h => (Finset.mem_sdiff.mp h).2 (by
          unfold colFlanks
          cases hs : S.sNext <;> simp [insOpt, hu])⟩
      hrn_sub := fun u hu => ⟨(S.hnext_flanks.2.2 u hu).1, (S.hnext_flanks.2.2 u hu).2.1,
        fun h => (Finset.mem_sdiff.mp h).2 (by
          unfold colFlanks
          cases hs : S.sNext <;> cases hr : S.rCurNext <;> simp [insOpt, hu])⟩ }

private noncomputable def optSet (o : Option Plane) : Finset Plane :=
  by classical exact match o with | some v => {v} | none => ∅

private noncomputable def optNb (X : Finset Plane) (o : Option Plane) : Finset Plane :=
  by classical exact match o with | some v => unitNbs X v | none => ∅

private lemma mem_insOpt_iff {o : Option Plane} {s : Finset Plane} {x : Plane} :
    x ∈ insOpt o s ↔ o = some x ∨ x ∈ s := by
  classical
  unfold insOpt
  cases o with
  | none => simp
  | some v => simp [Finset.mem_insert, eq_comm]

private lemma bool_if_mul (b : Bool) (c : Int) :
    (if b then c else 0) = c * (if b then (1 : Int) else 0) := by
  cases b <;> simp

theorem SoundDP10Pre.stepCol {M : MinimalCounterexample19_72} {F : RunFrontier M} {baseProc pending : Finset Plane}
    {st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now : Bool}
    {te q_ext_k : Nat} {dp : DP10}
    (S : ColStep F baseProc pending st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now te q_ext_k)
    (hprefix : baseProc ⊆ F.proc)
    (hdp : SoundDP10Pre F baseProc pending dp) :
    SoundDP10Pre S.nextFrontier baseProc pending
      (DP10.stepCol st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now
        te q_ext_k dp) := by
  classical
  apply SoundDP10Pre.stepCol_of_entry hdp
  intro s sc_p ch s' sc' hreal hsc_gt _ hstep _
  rcases ch with ⟨xp_k, xq_k, xt_km1⟩
  dsimp only [DP10.stepColEntry] at hstep
  have hnot_neg : ¬ (sc_p ≤ NEG) := not_le.mpr hsc_gt
  simp only [hnot_neg, ↓reduceIte] at hstep
  by_cases hg1 : ((s.xp && xp_k) || (s.xq && xp_k)) = true
  · simp [hg1] at hstep
  have hg1f : ((s.xp && xp_k) || (s.xq && xp_k)) = false := Bool.eq_false_iff.mpr hg1
  simp only [hg1f, Bool.false_eq_true, ↓reduceIte] at hstep
  by_cases hg2 : ((xp_k && xq_k) || (s.xq && xq_k)) = true
  · simp [hg2] at hstep
  have hg2f : ((xp_k && xq_k) || (s.xq && xq_k)) = false := Bool.eq_false_iff.mpr hg2
  simp only [hg2f, Bool.false_eq_true, ↓reduceIte] at hstep
  by_cases hg3 : (xt_km1 && (!t_ex || s.xq || xq_k || s.xt)) = true
  · simp [hg3] at hstep
  have hg3f : (xt_km1 && (!t_ex || s.xq || xq_k || s.xt)) = false := Bool.eq_false_iff.mpr hg3
  simp only [hg3f, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
  rcases hstep with ⟨hs'_eq, hsc'_eq⟩
  subst hs'_eq; subst hsc'_eq
  -- Unpack the realization of `s` on `F`:
  rcases hreal with ⟨T, pre, hT_sub, hpre, hT_ind, hT_ne, _, hT_xp, hT_xq, hT_xt, hT_cp, hT_cq, hT_ct, hT_cs, hT_cr, hT_crPre, hpaid, hsc_le⟩
  -- Guard consequences:
  have hxp_no_pPrev : xp_k = true → s.xp = false := by
    intro h; cases hs : s.xp with | false => rfl | true => simp [h, hs] at hg1f
  have hxp_no_qPrev : xp_k = true → s.xq = false := by
    intro h; cases hs : s.xq with | false => rfl | true => simp [h, hs] at hg1f
  have hxq_no_xp : xq_k = true → xp_k = false := by
    intro h; cases hp : xp_k with | false => rfl | true => simp [h, hp] at hg2f
  have hxq_no_qPrev : xq_k = true → s.xq = false := by
    intro h; cases hs : s.xq with | false => rfl | true => simp [h, hs] at hg2f
  have hxt_tex : xt_km1 = true → t_ex = true := by
    intro h; cases ht : t_ex with | true => rfl | false => simp [h, ht] at hg3f
  have hxt_no_qPrev : xt_km1 = true → s.xq = false := by
    intro h; cases hs : s.xq with | false => rfl | true => simp [h, hs] at hg3f
  have hxt_no_xq : xt_km1 = true → xq_k = false := by
    intro h; cases hq : xq_k with | false => rfl | true => simp [h, hq] at hg3f
  have hxt_no_tPrev : xt_km1 = true → s.xt = false := by
    intro h; cases hs : s.xt with | false => rfl | true => simp [h, hs] at hg3f
  -- Construct `T' = T ∪ A`:
  let Ap : Finset Plane := if xp_k then {S.pK} else ∅
  let Aq : Finset Plane := if xq_k then {S.qK} else ∅
  let At : Finset Plane := if xt_km1 then optSet S.tCur else ∅
  let A : Finset Plane := Ap ∪ (Aq ∪ At)
  let T' : Finset Plane := T ∪ A
  let Sfl : Finset Plane := colFlanks S.sNext S.rCurNext S.rNextNext
  let ch_sw : Finset Plane := F.charged \ Sfl
  let pre_sw : Finset Plane := pre ∪ (openNbPlane M.X T ∩ (F.charged ∩ Sfl))
  let pre' : Finset Plane := pre_sw \ T'
  have hpre_sw_sub : pre_sw ⊆ openNbPlane M.X T := Finset.union_subset hpre Finset.inter_subset_left
  have hT_sub_T' : T ⊆ T' := Finset.subset_union_left
  have hpre'_sub : pre' ⊆ openNbPlane M.X T' := by
    intro v hv; rw [Finset.mem_sdiff] at hv
    obtain ⟨hvX, _, x, hxT, hdxv⟩ := Finset.mem_filter.mp (hpre_sw_sub hv.1)
    exact Finset.mem_filter.mpr ⟨hvX, hv.2, x, hT_sub_T' hxT, hdxv⟩
  have hmem_T' : ∀ x, x ∈ T' ↔ x ∈ T ∨ (xp_k = true ∧ x = S.pK) ∨ (xq_k = true ∧ x = S.qK) ∨ (xt_km1 = true ∧ S.tCur = some x) := by
    intro x
    simp only [T', A, Ap, Aq, At, Finset.mem_union]
    constructor
    · rintro (h | h | h | h)
      · exact Or.inl h
      · cases hp : xp_k with
        | false => simp [hp] at h
        | true => simp [hp] at h; exact Or.inr (Or.inl ⟨rfl, h⟩)
      · cases hq : xq_k with
        | false => simp [hq] at h
        | true => simp [hq] at h; exact Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))
      · cases ht : xt_km1 with
        | false => simp [ht] at h
        | true =>
          simp only [ht, ↓reduceIte, optSet] at h
          cases htc : S.tCur with
          | none => simp [htc] at h
          | some v => simp [htc] at h; subst h; exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · rintro (h | ⟨hp, rfl⟩ | ⟨hq, rfl⟩ | ⟨ht, htc⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl (by simp [hp]))
      · exact Or.inr (Or.inr (Or.inl (by simp [hq])))
      · exact Or.inr (Or.inr (Or.inr (by simp [ht, optSet, htc])))
  have hT'_sub : T' ⊆ S.nextFrontier.proc := by
    intro x hx
    change x ∈ colNextProc F S.pK S.qK S.tCur
    unfold colNextProc
    rcases (hmem_T' x).mp hx with hxT | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, htc⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mem_insOpt_iff.mpr (Or.inr (hT_sub hxT))))
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mem_insOpt_iff.mpr (Or.inl htc)))
  have hT'_ind : IsIndepPlane T' := by
    intro x hx y hy hne hd
    rcases (hmem_T' x).mp hx with hxT | ⟨hxp, rfl⟩ | ⟨hxq, rfl⟩ | ⟨hxt, htcx⟩ <;>
      rcases (hmem_T' y).mp hy with hyT | ⟨hyp, rfl⟩ | ⟨hyq, rfl⟩ | ⟨hyt, htcy⟩
    · exact hT_ind hxT hyT hne hd
    · rcases S.hpK_nbs_proc x (hT_sub hxT) hd with rfl | rfl
      · exact absurd (hT_xp.mp hxT) (by simp [hxp_no_pPrev hyp])
      · exact absurd (hT_xq.mp hxT) (by simp [hxp_no_qPrev hyp])
    · have hxq_eq := S.hqK_nbs_proc x (hT_sub hxT) hd
      subst hxq_eq; exact absurd (hT_xq.mp hxT) (by simp [hxq_no_qPrev hyq])
    · rcases S.htCur_nbs_proc y htcy x (hT_sub hxT) hd with rfl | htp
      · exact absurd (hT_xq.mp hxT) (by simp [hxt_no_qPrev hyt])
      · exact absurd ((hT_xt x htp).mp hxT) (by simp [hxt_no_tPrev hyt])
    · rw [dist_comm] at hd
      rcases S.hpK_nbs_proc y (hT_sub hyT) hd with rfl | rfl
      · exact absurd (hT_xp.mp hyT) (by simp [hxp_no_pPrev hxp])
      · exact absurd (hT_xq.mp hyT) (by simp [hxp_no_qPrev hxp])
    · exact hne rfl
    · exact absurd hxp (by simp [hxq_no_xp hyq])
    · exact S.htCur_not_pK y htcy hd
    · rw [dist_comm] at hd
      have hyq_eq := S.hqK_nbs_proc y (hT_sub hyT) hd
      subst hyq_eq; exact absurd (hT_xq.mp hyT) (by simp [hxq_no_qPrev hxq])
    · exact absurd hyp (by simp [hxq_no_xp hxq])
    · exact hne rfl
    · exact absurd hxq (by simp [hxt_no_xq hyt])
    · rw [dist_comm] at hd
      rcases S.htCur_nbs_proc x htcx y (hT_sub hyT) hd with rfl | htp
      · exact absurd (hT_xq.mp hyT) (by simp [hxt_no_qPrev hxt])
      · exact absurd ((hT_xt y htp).mp hyT) (by simp [hxt_no_tPrev hxt])
    · rw [dist_comm] at hd; exact S.htCur_not_pK x htcx hd
    · exact absurd hyq (by simp [hxt_no_xq hxt])
    · rw [htcx] at htcy; cases htcy; exact hne rfl
  have hT'_ne : (s.ne || xp_k || xq_k || xt_km1) = true → T'.Nonempty := by
    intro h
    by_cases h1 : s.ne = true
    · obtain ⟨v, hv⟩ := hT_ne h1; exact ⟨v, (hmem_T' v).mpr (Or.inl hv)⟩
    · by_cases h2 : xp_k = true
      · exact ⟨S.pK, (hmem_T' S.pK).mpr (Or.inr (Or.inl ⟨h2, rfl⟩))⟩
      · by_cases h3 : xq_k = true
        · exact ⟨S.qK, (hmem_T' S.qK).mpr (Or.inr (Or.inr (Or.inl ⟨h3, rfl⟩)))⟩
        · have h4 : xt_km1 = true := by
            cases hs1 : s.ne <;> cases hs2 : xp_k <;> cases hs3 : xq_k <;> cases hs4 : xt_km1 <;> simp_all
          have his : S.tCur.isSome = true := by rw [S.ht_cur_eq]; exact hxt_tex h4
          cases htc : S.tCur with
          | none => simp [htc] at his
          | some t => exact ⟨t, (hmem_T' t).mpr (Or.inr (Or.inr (Or.inr ⟨h4, htc⟩)))⟩
  have hT'_xp : S.pK ∈ T' ↔ xp_k = true := by
    rw [hmem_T']; constructor
    · rintro (hT | ⟨h, _⟩ | ⟨_, hne⟩ | ⟨_, htc⟩)
      · exact absurd (hT_sub hT) S.hpK_fresh.1
      · exact h
      · exact absurd hne.symm S.hqK_fresh.2.2
      · exact absurd rfl (S.htCur_fresh S.pK htc).2.2.2.1
    · intro h; exact Or.inr (Or.inl ⟨h, rfl⟩)
  have hT'_xq : S.qK ∈ T' ↔ xq_k = true := by
    rw [hmem_T']; constructor
    · rintro (hT | ⟨_, hne⟩ | ⟨h, _⟩ | ⟨_, htc⟩)
      · exact absurd (hT_sub hT) S.hqK_fresh.1
      · exact absurd hne S.hqK_fresh.2.2
      · exact h
      · exact absurd rfl (S.htCur_fresh S.qK htc).2.2.2.2
    · intro h; exact Or.inr (Or.inr (Or.inl ⟨h, rfl⟩))
  have hT'_xt : ∀ t, (if close_t_now then none else S.tCur) = some t →
      (t ∈ T' ↔ (if close_t_now then false else xt_km1) = true) := by
    intro t ht
    by_cases hcl : close_t_now = true
    · simp [hcl] at ht
    · have hclf : close_t_now = false := Bool.eq_false_iff.mpr hcl
      simp only [hclf, Bool.false_eq_true, ↓reduceIte] at ht ⊢
      have htf := S.htCur_fresh t ht
      rw [hmem_T']; constructor
      · rintro (hT | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨h, _⟩)
        · exact absurd (hT_sub hT) htf.2.1
        · exact absurd heq htf.2.2.2.1
        · exact absurd heq htf.2.2.2.2
        · exact h
      · intro h; exact Or.inr (Or.inr (Or.inr ⟨h, ht⟩))
  have hT'_cp : S.pK ∈ openNbPlane M.X T' → (s.xp || s.xq || xq_k) = true ∨ S.pK ∈ pre' := by
    intro hnb; left
    simp only [openNbPlane, Finset.mem_filter] at hnb
    obtain ⟨_, _, x, hxT', hd⟩ := hnb
    rcases (hmem_T' x).mp hxT' with hxT | ⟨_, rfl⟩ | ⟨hxq, rfl⟩ | ⟨_, htc⟩
    · rcases S.hpK_nbs_proc x (hT_sub hxT) hd with rfl | rfl
      · simp [hT_xp.mp hxT]
      · simp [hT_xq.mp hxT]
    · simp at hd
    · simp [hxq]
    · rw [dist_comm] at hd; exact absurd hd (S.htCur_not_pK x htc)
  have hT'_cq : S.qK ∈ openNbPlane M.X T' → (xp_k || s.xq || xt_km1) = true ∨ S.qK ∈ pre' := by
    intro hnb; left
    simp only [openNbPlane, Finset.mem_filter] at hnb
    obtain ⟨_, _, x, hxT', hd⟩ := hnb
    rcases (hmem_T' x).mp hxT' with hxT | ⟨hxp, rfl⟩ | ⟨_, rfl⟩ | ⟨hxt, _⟩
    · have heq := S.hqK_nbs_proc x (hT_sub hxT) hd
      subst heq; simp [hT_xq.mp hxT]
    · simp [hxp]
    · simp at hd
    · simp [hxt]
  have hcov_tCur : ∀ t, S.tCur = some t → t ∈ openNbPlane M.X T' → (t_ex && (s.xq || xq_k || s.xt)) = true := by
    intro t ht hnb
    have htex : t_ex = true := by rw [← S.ht_cur_eq, ht]; rfl
    simp only [openNbPlane, Finset.mem_filter] at hnb
    obtain ⟨_, _, x, hxT', hd⟩ := hnb
    rcases (hmem_T' x).mp hxT' with hxT | ⟨_, rfl⟩ | ⟨hxq, rfl⟩ | ⟨_, htcx⟩
    · rcases S.htCur_nbs_proc t ht x (hT_sub hxT) hd with rfl | htp
      · simp [htex, hT_xq.mp hxT]
      · simp [htex, (hT_xt x htp).mp hxT]
    · exact absurd hd (S.htCur_not_pK t ht)
    · simp [htex, hxq]
    · rw [ht] at htcx; cases htcx; simp at hd
  have hT'_ct : ∀ t, (if close_t_now then none else S.tCur) = some t →
      t ∈ openNbPlane M.X T' → (if close_t_now then false else t_ex && (s.xq || xq_k || s.xt)) = true ∨ t ∈ pre' := by
    intro t ht hnb; left
    by_cases hcl : close_t_now = true
    · simp [hcl] at ht
    · have hclf : close_t_now = false := Bool.eq_false_iff.mpr hcl
      simp only [hclf, Bool.false_eq_true, ↓reduceIte] at ht ⊢
      exact hcov_tCur t ht hnb
  have hT'_cs : ∀ u, S.sNext = some u → u ∈ openNbPlane M.X T' → (s_km1_op && (s.xq || s.xt)) = true ∨ u ∈ pre' := by
    intro u hu hnb
    have hso : s_km1_op = true := by rw [← S.hs_next_eq, hu]; rfl
    simp only [openNbPlane, Finset.mem_filter] at hnb
    obtain ⟨huX, hu_not_T', x, hxT', hd⟩ := hnb
    rcases (S.hnext_flanks.1 u hu).2.2 x (hT'_sub hxT') hd with rfl | htp | ⟨hxP, huCh⟩
    · left
      have hxT : F.qPrev ∈ T := by
        rcases (hmem_T' F.qPrev).mp hxT' with h | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, htc⟩
        · exact h
        · exact absurd (heq ▸ F.hq_mem) S.hpK_fresh.1
        · exact absurd (heq ▸ F.hq_mem) S.hqK_fresh.1
        · exact absurd F.hq_mem (S.htCur_fresh F.qPrev htc).2.1
      simp [hso, hT_xq.mp hxT]
    · left
      have hxT : x ∈ T := by
        rcases (hmem_T' x).mp hxT' with h | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, htc⟩
        · exact h
        · exact absurd (heq ▸ (F.ht_mem x htp).1) S.hpK_fresh.1
        · exact absurd (heq ▸ (F.ht_mem x htp).1) S.hqK_fresh.1
        · exact absurd (F.ht_mem x htp).1 (S.htCur_fresh x htc).2.1
      simp [hso, (hT_xt x htp).mp hxT]
    · right
      have hxT : x ∈ T := by
        rcases (hmem_T' x).mp hxT' with h | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, htc⟩
        · exact h
        · exact absurd (heq ▸ hxP) S.hpK_fresh.1
        · exact absurd (heq ▸ hxP) S.hqK_fresh.1
        · exact absurd hxP (S.htCur_fresh x htc).2.1
      have hunbT : u ∈ openNbPlane M.X T :=
        Finset.mem_filter.mpr ⟨huX, fun h => hu_not_T' (hT_sub_T' h), x, hxT, hd⟩
      have huSfl : u ∈ Sfl := by unfold Sfl colFlanks; simp [mem_insOpt_iff, hu]
      rcases huCh with huCh | ⟨hxPrefix, huPending⟩
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨hunbT, Finset.mem_inter.mpr ⟨huCh, huSfl⟩⟩), hu_not_T'⟩
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _
          (hpaid x hxT hxPrefix u huPending hd), hu_not_T'⟩
  have hT'_cr : ∀ u, S.rCurNext = some u → u ∈ openNbPlane M.X T' → (r_k_op && (s.crPre || xq_k)) = true ∨ u ∈ pre' := by
    intro u hu hnb
    have hro : r_k_op = true := by rw [← S.hr_next_eq, hu]; rfl
    simp only [openNbPlane, Finset.mem_filter] at hnb
    obtain ⟨huX, hu_not_T', x, hxT', hd⟩ := hnb
    rcases (S.hnext_flanks.2.1 u hu).2.2 x (hT'_sub hxT') hd with rfl | ⟨hxP, hrn | huCh⟩
    · left; simp [hro, hT'_xq.mp hxT']
    · have hxT : x ∈ T := by
        rcases (hmem_T' x).mp hxT' with h | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, htc⟩
        · exact h
        · exact absurd (heq ▸ hxP) S.hpK_fresh.1
        · exact absurd (heq ▸ hxP) S.hqK_fresh.1
        · exact absurd hxP (S.htCur_fresh x htc).2.1
      have hunb : u ∈ openNbPlane M.X T := by
        simp only [openNbPlane, Finset.mem_filter]
        exact ⟨huX, fun h => (F.hrn_sub u hrn).2.1 (hT_sub h), x, hxT, hd⟩
      rcases hT_crPre u hrn hunb with hcrp | hupre
      · left; simp [hro, hcrp]
      · right; exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hupre, hu_not_T'⟩
    · right
      have hxT : x ∈ T := by
        rcases (hmem_T' x).mp hxT' with h | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, htc⟩
        · exact h
        · exact absurd (heq ▸ hxP) S.hpK_fresh.1
        · exact absurd (heq ▸ hxP) S.hqK_fresh.1
        · exact absurd hxP (S.htCur_fresh x htc).2.1
      have hunbT : u ∈ openNbPlane M.X T :=
        Finset.mem_filter.mpr ⟨huX, fun h => hu_not_T' (hT_sub_T' h), x, hxT, hd⟩
      have huSfl : u ∈ Sfl := by unfold Sfl colFlanks; simp [mem_insOpt_iff, hu]
      rcases huCh with huCh | ⟨hxPrefix, huPending⟩
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨hunbT, Finset.mem_inter.mpr ⟨huCh, huSfl⟩⟩), hu_not_T'⟩
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _
          (hpaid x hxT hxPrefix u huPending hd), hu_not_T'⟩
  have hT'_crPre : ∀ u, S.rNextNext = some u → u ∈ openNbPlane M.X T' → (u_r && xt_km1) = true ∨ u ∈ pre' := by
    intro u hu hnb
    have hur : u_r = true := by rw [← S.hrn_next_eq, hu]; rfl
    simp only [openNbPlane, Finset.mem_filter] at hnb
    obtain ⟨huX, hu_not_T', x, hxT', hd⟩ := hnb
    rcases (S.hnext_flanks.2.2 u hu).2.2 x (hT'_sub hxT') hd with htcx | ⟨hxP, huCh⟩
    · left
      have htf := S.htCur_fresh x htcx
      rcases (hmem_T' x).mp hxT' with hxT | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨hxt, _⟩
      · exact absurd (hT_sub hxT) htf.2.1
      · exact absurd heq htf.2.2.2.1
      · exact absurd heq htf.2.2.2.2
      · simp [hur, hxt]
    · right
      have hxT : x ∈ T := by
        rcases (hmem_T' x).mp hxT' with h | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, htc⟩
        · exact h
        · exact absurd (heq ▸ hxP) S.hpK_fresh.1
        · exact absurd (heq ▸ hxP) S.hqK_fresh.1
        · exact absurd hxP (S.htCur_fresh x htc).2.1
      have hunbT : u ∈ openNbPlane M.X T :=
        Finset.mem_filter.mpr ⟨huX, fun h => hu_not_T' (hT_sub_T' h), x, hxT, hd⟩
      have huSfl : u ∈ Sfl := by unfold Sfl colFlanks; simp [mem_insOpt_iff, hu]
      rcases huCh with huCh | ⟨hxPrefix, huPending⟩
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨hunbT, Finset.mem_inter.mpr ⟨huCh, huSfl⟩⟩), hu_not_T'⟩
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _
          (hpaid x hxT hxPrefix u huPending hd), hu_not_T'⟩
  -- Exact cardinality `|T'| = |T| + nSel`:
  have hdisj_TA : Disjoint T A := by
    rw [Finset.disjoint_left]
    intro x hxT hxA
    have hxP := hT_sub hxT
    simp only [A, Ap, Aq, At, Finset.mem_union] at hxA
    rcases hxA with h | h | h
    · cases hp : xp_k <;> simp [hp] at h; exact S.hpK_fresh.1 (h ▸ hxP)
    · cases hq : xq_k <;> simp [hq] at h; exact S.hqK_fresh.1 (h ▸ hxP)
    · cases ht : xt_km1 <;> simp [ht, optSet] at h
      cases htc : S.tCur with
      | none => simp [htc] at h
      | some v => simp [htc] at h; exact (S.htCur_fresh v htc).2.1 (h ▸ hxP)
  have hdisj_p_qt : Disjoint Ap (Aq ∪ At) := by
    rw [Finset.disjoint_left]
    intro x hxp hqt
    cases hp : xp_k <;> simp [Ap, hp] at hxp; subst hxp
    simp only [Aq, At, Finset.mem_union] at hqt
    rcases hqt with h | h
    · cases hq : xq_k <;> simp [hq] at h; exact S.hqK_fresh.2.2 h.symm
    · cases ht : xt_km1 <;> simp [ht, optSet] at h
      cases htc : S.tCur with
      | none => simp [htc] at h
      | some v => simp [htc] at h; exact (S.htCur_fresh v htc).2.2.2.1 h.symm
  have hdisj_q_t : Disjoint Aq At := by
    rw [Finset.disjoint_left]
    intro x hxq hxt
    cases hq : xq_k <;> simp [Aq, hq] at hxq; subst hxq
    cases ht : xt_km1 <;> simp [At, ht, optSet] at hxt
    cases htc : S.tCur with
    | none => simp [htc] at hxt
    | some v => simp [htc] at hxt; exact (S.htCur_fresh v htc).2.2.2.2 hxt.symm
  have hAp_c : (Ap.card : Int) = if xp_k then 1 else 0 := by cases xp_k <;> simp [Ap]
  have hAq_c : (Aq.card : Int) = if xq_k then 1 else 0 := by cases xq_k <;> simp [Aq]
  have hAt_c : (At.card : Int) = if xt_km1 then 1 else 0 := by
    cases ht : xt_km1 with
    | false => simp [At, ht]
    | true =>
      have his : S.tCur.isSome = true := by rw [S.ht_cur_eq]; exact hxt_tex ht
      cases htc : S.tCur with
      | none => simp [htc] at his
      | some v => simp [At, ht, optSet, htc]
  have hT'_card : (T'.card : Int) = (T.card : Int) +
      ((if xp_k then (1 : Int) else 0) + (if xq_k then 1 else 0) + (if xt_km1 then 1 else 0)) := by
    have hc1 : T'.card = T.card + A.card := Finset.card_union_of_disjoint hdisj_TA
    have hc2 : A.card = Ap.card + (Aq ∪ At).card := Finset.card_union_of_disjoint hdisj_p_qt
    have hc3 : (Aq ∪ At).card = Aq.card + At.card := Finset.card_union_of_disjoint hdisj_q_t
    have hci : (T'.card : Int) = (T.card : Int) + (Ap.card : Int) + (Aq.card : Int) + (At.card : Int) := by
      exact_mod_cast (by omega : T'.card = T.card + Ap.card + Aq.card + At.card)
    linarith
  -- Bound `openNbPlane M.X T' ∩ (ch_sw ∪ pre')`:
  have hch_old : ((openNbPlane M.X T' ∩ (ch_sw ∪ pre')).card : Int) ≤
      ((openNbPlane M.X T ∩ (F.charged ∪ pre)).card : Int) +
      ((if xq_k then (q_ext_k : Int) else 0) + (if xt_km1 then (te : Int) else 0)) := by
    let EqS : Finset Plane := if xq_k then unitNbs M.X S.qK ∩ ch_sw else ∅
    let EtS : Finset Plane := if xt_km1 then optNb M.X S.tCur ∩ ch_sw else ∅
    have hsub : openNbPlane M.X T' ∩ (ch_sw ∪ pre') ⊆ (openNbPlane M.X T ∩ (ch_sw ∪ pre_sw)) ∪ (EqS ∪ EtS) := by
      intro v hv
      rw [Finset.mem_inter, Finset.mem_union] at hv
      obtain ⟨hvNb, hvCh | hvPre'⟩ := hv
      · simp only [openNbPlane, Finset.mem_filter] at hvNb
        obtain ⟨hvX, hv_not_T', x, hxT', hdxv⟩ := hvNb
        rcases (hmem_T' x).mp hxT' with hxT | ⟨_, rfl⟩ | ⟨hxq, rfl⟩ | ⟨hxt, htcx⟩
        · refine Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨?_, Finset.mem_union_left _ hvCh⟩)
          simp only [openNbPlane, Finset.mem_filter]
          exact ⟨hvX, fun h => hv_not_T' ((hmem_T' v).mpr (Or.inl h)), x, hxT, hdxv⟩
        · have hmem : v ∈ unitNbs M.X S.pK ∩ ch_sw :=
            Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hvX, hdxv⟩, hvCh⟩
          rw [S.hpK_ext] at hmem; cases hmem
        · refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
          simp only [EqS, hxq, ↓reduceIte, Finset.mem_inter, unitNbs, Finset.mem_filter]
          exact ⟨⟨hvX, hdxv⟩, hvCh⟩
        · refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
          simp only [EtS, hxt, ↓reduceIte, optNb, htcx, Finset.mem_inter, unitNbs, Finset.mem_filter]
          exact ⟨⟨hvX, hdxv⟩, hvCh⟩
      · have hvPre : v ∈ pre_sw := (Finset.mem_sdiff.mp hvPre').1
        exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hpre_sw_sub hvPre, Finset.mem_union_right _ hvPre⟩)
    have hsw_eq : openNbPlane M.X T ∩ (ch_sw ∪ pre_sw) = openNbPlane M.X T ∩ (F.charged ∪ pre) :=
      openNb_inter_preSwap_run
    rw [hsw_eq] at hsub
    have hc1 := Finset.card_le_card hsub
    have hc2 := Finset.card_union_le (openNbPlane M.X T ∩ (F.charged ∪ pre)) (EqS ∪ EtS)
    have hc3 := Finset.card_union_le EqS EtS
    have hEq_le : (EqS.card : Int) ≤ if xq_k then (q_ext_k : Int) else 0 := by
      cases hq : xq_k with
      | false => simp [EqS, hq]
      | true => simp only [EqS, hq, ↓reduceIte]; exact_mod_cast S.hqK_ext
    have hEt_le : (EtS.card : Int) ≤ if xt_km1 then (te : Int) else 0 := by
      cases ht : xt_km1 with
      | false => simp [EtS, ht]
      | true =>
        simp only [EtS, ht, ↓reduceIte, optNb]
        cases htc : S.tCur with
        | none => simp
        | some t => exact_mod_cast S.htCur_ext t htc
    have hci : ((openNbPlane M.X T' ∩ (ch_sw ∪ pre')).card : Int) ≤
        ((openNbPlane M.X T ∩ (F.charged ∪ pre)).card : Int) + (EqS.card : Int) + (EtS.card : Int) := by
      exact_mod_cast (by omega : (openNbPlane M.X T' ∩ (ch_sw ∪ pre')).card ≤
        (openNbPlane M.X T ∩ (F.charged ∪ pre)).card + EqS.card + EtS.card)
    linarith
  -- Bound the 6 newly closed vertices (ignoring vertices already in `pre'`!):
  let S1 : Finset Plane := if F.pPrev ∈ openNbPlane M.X T' ∧ F.pPrev ∉ pre' then {F.pPrev} else ∅
  let S2 : Finset Plane := if F.qPrev ∈ openNbPlane M.X T' ∧ F.qPrev ∉ pre' then {F.qPrev} else ∅
  let S3 : Finset Plane := F.tPrev.elim ∅ (fun t0 => if t0 ∈ openNbPlane M.X T' ∧ t0 ∉ pre' then {t0} else ∅)
  let S4 : Finset Plane := F.rCur.elim ∅ (fun u => if u ∈ openNbPlane M.X T' ∧ u ∉ pre' then {u} else ∅)
  let S5 : Finset Plane := F.sPrev.elim ∅ (fun u => if u ∈ openNbPlane M.X T' ∧ u ∉ pre' then {u} else ∅)
  let S6 : Finset Plane := if close_t_now then S.tCur.elim ∅ (fun t => if t ∈ openNbPlane M.X T' ∧ t ∉ pre' then {t} else ∅) else ∅
  have hS1_le : (S1.card : Int) ≤ if !s.xp && (s.cp || xp_k) then 1 else 0 := by
    by_cases hnb : F.pPrev ∈ openNbPlane M.X T' ∧ F.pPrev ∉ pre'
    · have hEq : S1 = {F.pPrev} := by simp [S1, hnb]
      rw [hEq, Finset.card_singleton, Nat.cast_one]
      obtain ⟨hpX, hp_not_T', x, hxT', hdxp⟩ := Finset.mem_filter.mp hnb.1
      have hp_not_pre : F.pPrev ∉ pre := fun h => hnb.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h, hp_not_T'⟩)
      have hsxp_f : s.xp = false := by
        cases h : s.xp with
        | false => rfl
        | true => exact absurd ((hmem_T' F.pPrev).mpr (Or.inl (hT_xp.mpr h))) hp_not_T'
      rcases (hmem_T' x).mp hxT' with hxT | ⟨hxp, rfl⟩ | ⟨_, rfl⟩ | ⟨_, htc⟩
      · have hpnbT : F.pPrev ∈ openNbPlane M.X T := by
          simp only [openNbPlane, Finset.mem_filter]
          exact ⟨hpX, fun h => hp_not_T' ((hmem_T' F.pPrev).mpr (Or.inl h)), x, hxT, hdxp⟩
        simp [hsxp_f, (hT_cp hpnbT).resolve_right hp_not_pre]
      · simp [hsxp_f, hxp]
      · rw [dist_comm] at hdxp; exact absurd hdxp S.hpPrev_not_qK
      · rw [dist_comm] at hdxp; exact absurd hdxp (S.hpPrev_not_tCur x htc)
    · have hEq : S1 = ∅ := by simp [S1, hnb]
      rw [hEq, Finset.card_empty, Nat.cast_zero]
      cases (!s.xp && (s.cp || xp_k)) <;> decide
  have hS2_le : (S2.card : Int) ≤ if !s.xq && (s.cq || xp_k || xq_k || xt_km1) then 1 else 0 := by
    by_cases hnb : F.qPrev ∈ openNbPlane M.X T' ∧ F.qPrev ∉ pre'
    · have hEq : S2 = {F.qPrev} := by simp [S2, hnb]
      rw [hEq, Finset.card_singleton, Nat.cast_one]
      obtain ⟨hqX, hq_not_T', x, hxT', hdxq⟩ := Finset.mem_filter.mp hnb.1
      have hq_not_pre : F.qPrev ∉ pre := fun h => hnb.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h, hq_not_T'⟩)
      have hsxq_f : s.xq = false := by
        cases h : s.xq with
        | false => rfl
        | true => exact absurd ((hmem_T' F.qPrev).mpr (Or.inl (hT_xq.mpr h))) hq_not_T'
      rcases (hmem_T' x).mp hxT' with hxT | ⟨hxp, rfl⟩ | ⟨hxq, rfl⟩ | ⟨hxt, _⟩
      · have hqnbT : F.qPrev ∈ openNbPlane M.X T := by
          simp only [openNbPlane, Finset.mem_filter]
          exact ⟨hqX, fun h => hq_not_T' ((hmem_T' F.qPrev).mpr (Or.inl h)), x, hxT, hdxq⟩
        simp [hsxq_f, (hT_cq hqnbT).resolve_right hq_not_pre]
      · simp [hsxq_f, hxp]
      · simp [hsxq_f, hxq]
      · simp [hsxq_f, hxt]
    · have hEq : S2 = ∅ := by simp [S2, hnb]
      rw [hEq, Finset.card_empty, Nat.cast_zero]
      cases (!s.xq && (s.cq || xp_k || xq_k || xt_km1)) <;> decide
  have hS3_le : (S3.card : Int) ≤ if t_km2_ex && !s.xt && (s.ct || xt_km1) then 1 else 0 := by
    cases ht0 : F.tPrev with
    | none =>
      simp only [S3, ht0, Option.elim_none, Finset.card_empty, Nat.cast_zero]
      cases (t_km2_ex && !s.xt && (s.ct || xt_km1)) <;> decide
    | some t0 =>
      have htkm : t_km2_ex = true := by rw [← S.ht_prev_eq, ht0]; rfl
      by_cases hnb : t0 ∈ openNbPlane M.X T' ∧ t0 ∉ pre'
      · have hEq : S3 = {t0} := by simp [S3, ht0, hnb]
        rw [hEq, Finset.card_singleton, Nat.cast_one]
        obtain ⟨htX, ht_not_T', x, hxT', hdxt⟩ := Finset.mem_filter.mp hnb.1
        have ht_not_pre : t0 ∉ pre := fun h => hnb.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h, ht_not_T'⟩)
        have hsxt_f : s.xt = false := by
          cases h : s.xt with
          | false => rfl
          | true => exact absurd ((hmem_T' t0).mpr (Or.inl ((hT_xt t0 ht0).mpr h))) ht_not_T'
        rcases (hmem_T' x).mp hxT' with hxT | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hxt, _⟩
        · have htnbT : t0 ∈ openNbPlane M.X T := by
            simp only [openNbPlane, Finset.mem_filter]
            exact ⟨htX, fun h => ht_not_T' ((hmem_T' t0).mpr (Or.inl h)), x, hxT, hdxt⟩
          simp [htkm, hsxt_f, (hT_ct t0 ht0 htnbT).resolve_right ht_not_pre]
        · rw [dist_comm] at hdxt; exact absurd hdxt (S.htPrev_not_pK t0 ht0)
        · rw [dist_comm] at hdxt; exact absurd hdxt (S.htPrev_not_qK t0 ht0)
        · simp [htkm, hsxt_f, hxt]
      · have hEq : S3 = ∅ := by simp [S3, ht0, hnb]
        rw [hEq, Finset.card_empty, Nat.cast_zero]
        cases (t_km2_ex && !s.xt && (s.ct || xt_km1)) <;> decide
  have hS4_le : (S4.card : Int) ≤ if r_km1_op && (s.cr || (xt_km1 && !st_km1_is3)) then 1 else 0 := by
    cases hr : F.rCur with
    | none =>
      simp only [S4, hr, Option.elim_none, Finset.card_empty, Nat.cast_zero]
      cases (r_km1_op && (s.cr || (xt_km1 && !st_km1_is3))) <;> decide
    | some u =>
      have hro : r_km1_op = true := by rw [← S.hr_cur_eq, hr]; rfl
      by_cases hnb : u ∈ openNbPlane M.X T' ∧ u ∉ pre'
      · have hEq : S4 = {u} := by simp [S4, hr, hnb]
        rw [hEq, Finset.card_singleton, Nat.cast_one]
        obtain ⟨huX, hu_not_T', x, hxT', hdxu⟩ := Finset.mem_filter.mp hnb.1
        have hu_not_pre : u ∉ pre := fun h => hnb.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h, hu_not_T'⟩)
        rcases (hmem_T' x).mp hxT' with hxT | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hxt, htcx⟩
        · have hunbT : u ∈ openNbPlane M.X T := by
            simp only [openNbPlane, Finset.mem_filter]
            exact ⟨huX, fun h => hu_not_T' ((hmem_T' u).mpr (Or.inl h)), x, hxT, hdxu⟩
          simp [hro, (hT_cr u hr hunbT).resolve_right hu_not_pre]
        · exact absurd hdxu (S.hrCur_not_pKqK u hr).1
        · exact absurd hdxu (S.hrCur_not_pKqK u hr).2.1
        · have hstf : st_km1_is3 = false := by
            cases hst : st_km1_is3 with
            | false => rfl
            | true => exact absurd hdxu ((S.hrCur_not_pKqK u hr).2.2 hst x htcx)
          simp [hro, hxt, hstf]
      · have hEq : S4 = ∅ := by simp [S4, hr, hnb]
        rw [hEq, Finset.card_empty, Nat.cast_zero]
        cases (r_km1_op && (s.cr || (xt_km1 && !st_km1_is3))) <;> decide
  have hS5_le : (S5.card : Int) ≤ if s_km2_op && (s.cs || (u_s && xt_km1)) then 1 else 0 := by
    cases hs : F.sPrev with
    | none =>
      simp only [S5, hs, Option.elim_none, Finset.card_empty, Nat.cast_zero]
      cases (s_km2_op && (s.cs || (u_s && xt_km1))) <;> decide
    | some u =>
      have hso : s_km2_op = true := by rw [← S.hs_prev_eq, hs]; rfl
      by_cases hnb : u ∈ openNbPlane M.X T' ∧ u ∉ pre'
      · have hEq : S5 = {u} := by simp [S5, hs, hnb]
        rw [hEq, Finset.card_singleton, Nat.cast_one]
        obtain ⟨huX, hu_not_T', x, hxT', hdxu⟩ := Finset.mem_filter.mp hnb.1
        have hu_not_pre : u ∉ pre := fun h => hnb.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h, hu_not_T'⟩)
        rcases (hmem_T' x).mp hxT' with hxT | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hxt, htcx⟩
        · have hunbT : u ∈ openNbPlane M.X T := by
            simp only [openNbPlane, Finset.mem_filter]
            exact ⟨huX, fun h => hu_not_T' ((hmem_T' u).mpr (Or.inl h)), x, hxT, hdxu⟩
          simp [hso, (hT_cs u hs hunbT).resolve_right hu_not_pre]
        · exact absurd hdxu (S.hsPrev_not_pKqK u hs).1
        · exact absurd hdxu (S.hsPrev_not_pKqK u hs).2.1
        · have hus : u_s = true := by
            cases hu_eq : u_s with
            | true => rfl
            | false => exact absurd hdxu ((S.hsPrev_not_pKqK u hs).2.2 hu_eq x htcx)
          simp [hso, hus, hxt]
      · have hEq : S5 = ∅ := by simp [S5, hs, hnb]
        rw [hEq, Finset.card_empty, Nat.cast_zero]
        cases (s_km2_op && (s.cs || (u_s && xt_km1))) <;> decide
  have hS6_le : (S6.card : Int) ≤
      if close_t_now && t_ex && !xt_km1 && (t_ex && (s.xq || xq_k || s.xt)) then 1 else 0 := by
    cases hcl : close_t_now with
    | false =>
      simp only [S6, hcl, Bool.false_eq_true, ↓reduceIte, Finset.card_empty, Nat.cast_zero, Bool.false_and]
      decide
    | true =>
      cases htc : S.tCur with
      | none =>
        simp only [S6, hcl, htc, Option.elim_none, ↓reduceIte, Finset.card_empty, Nat.cast_zero]
        cases (true && t_ex && !xt_km1 && (t_ex && (s.xq || xq_k || s.xt))) <;> decide
      | some t =>
        by_cases hnb : t ∈ openNbPlane M.X T' ∧ t ∉ pre'
        · have hEq : S6 = {t} := by simp [S6, hcl, htc, hnb]
          rw [hEq, Finset.card_singleton, Nat.cast_one]
          have htex : t_ex = true := by rw [← S.ht_cur_eq, htc]; rfl
          have hcov := hcov_tCur t htc hnb.1
          have hxtf : xt_km1 = false := by
            cases hx : xt_km1 with
            | false => rfl
            | true =>
              exact absurd ((hmem_T' t).mpr (Or.inr (Or.inr (Or.inr ⟨hx, htc⟩)))) (Finset.mem_filter.mp hnb.1).2.1
          rw [htex] at hcov
          simp only [Bool.true_and] at hcov
          simp [htex, hxtf, hcov]
        · have hEq : S6 = ∅ := by simp [S6, hcl, htc, hnb]
          rw [hEq, Finset.card_empty, Nat.cast_zero]
          cases (true && t_ex && !xt_km1 && (t_ex && (s.xq || xq_k || s.xt))) <;> decide
  -- Partition `openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre')`:
  have hsub_all : openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre') ⊆
      (openNbPlane M.X T' ∩ (ch_sw ∪ pre')) ∪ (S1 ∪ (S2 ∪ (S3 ∪ (S4 ∪ (S5 ∪ S6))))) := by
    intro v hv
    rw [Finset.mem_inter, Finset.mem_union] at hv
    obtain ⟨hvNb, hvCh | hvPre'⟩ := hv
    · by_cases hvp : v ∈ pre'
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvNb, Finset.mem_union_right _ hvp⟩)
      · have hvS : v ∈ colNextCharged F S.tCur close_t_now ∧ v ∉ Sfl := Finset.mem_sdiff.mp hvCh
        obtain ⟨hvCh1, hvNotSfl⟩ := hvS
        unfold colNextCharged at hvCh1
        have hch3_case : v ∈ insOpt F.sPrev (insOpt F.rCur (insOpt F.tPrev (insert F.pPrev (insert F.qPrev F.charged)))) →
            v ∈ (openNbPlane M.X T' ∩ (ch_sw ∪ pre')) ∪ (S1 ∪ (S2 ∪ (S3 ∪ (S4 ∪ (S5 ∪ S6))))) := by
          intro hv3
          rcases mem_insOpt_iff.mp hv3 with hs | hv2
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [S5, hs, hvNb, hvp]))))))
          · rcases mem_insOpt_iff.mp hv2 with hr | hv1
            · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
                (Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [S4, hr, hvNb, hvp])))))
            · rcases mem_insOpt_iff.mp hv1 with ht0 | hv0
              · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
                  (Finset.mem_union_left _ (by simp [S3, ht0, hvNb, hvp]))))
              · rcases Finset.mem_insert.mp hv0 with rfl | hv0'
                · exact Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [S1, hvNb, hvp]))
                · rcases Finset.mem_insert.mp hv0' with rfl | hvF
                  · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [S2, hvNb, hvp])))
                  · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvNb, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hvF, hvNotSfl⟩)⟩)
        cases hcl : close_t_now with
        | false =>
          simp only [hcl, Bool.false_eq_true, ↓reduceIte] at hvCh1
          exact hch3_case hvCh1
        | true =>
          simp only [hcl, ↓reduceIte] at hvCh1
          rcases mem_insOpt_iff.mp hvCh1 with htc | hv3
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (by simp [S6, hcl, htc, hvNb, hvp]))))))
          · exact hch3_case hv3
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvNb, Finset.mem_union_right _ hvPre'⟩)
  have hcard_all : ((openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre')).card : Int) ≤
      ((openNbPlane M.X T' ∩ (ch_sw ∪ pre')).card : Int) +
      (S1.card : Int) + (S2.card : Int) + (S3.card : Int) + (S4.card : Int) + (S5.card : Int) + (S6.card : Int) := by
    have c0 := Finset.card_le_card hsub_all
    have c1 := Finset.card_union_le (openNbPlane M.X T' ∩ (ch_sw ∪ pre')) (S1 ∪ (S2 ∪ (S3 ∪ (S4 ∪ (S5 ∪ S6)))))
    have c2 := Finset.card_union_le S1 (S2 ∪ (S3 ∪ (S4 ∪ (S5 ∪ S6))))
    have c3 := Finset.card_union_le S2 (S3 ∪ (S4 ∪ (S5 ∪ S6)))
    have c4 := Finset.card_union_le S3 (S4 ∪ (S5 ∪ S6))
    have c5 := Finset.card_union_le S4 (S5 ∪ S6)
    have c6 := Finset.card_union_le S5 S6
    exact_mod_cast (by omega : (openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre')).card ≤
      (openNbPlane M.X T' ∩ (ch_sw ∪ pre')).card + S1.card + S2.card + S3.card + S4.card + S5.card + S6.card)
  have hpaid' : Paid baseProc pending T' pre' := by
    intro x hx hxPrefix u hu hd
    have hxOld : x ∈ T := by
      rcases (hmem_T' x).mp hx with hx | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, htc⟩
      · exact hx
      · exact False.elim (S.hpK_fresh.1 (heq ▸ hprefix hxPrefix))
      · exact False.elim (S.hqK_fresh.1 (heq ▸ hprefix hxPrefix))
      · exact False.elim ((S.htCur_fresh x htc).2.1 (hprefix hxPrefix))
    have hupre := hpaid x hxOld hxPrefix u hu hd
    have hunot : u ∉ T' := by
      intro huT
      exact hT'_ind hx huT (fun he => by simp [he] at hd) hd
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hupre, hunot⟩
  refine ⟨T', pre', hT'_sub, hpre'_sub, hT'_ind, hT'_ne,
    by cases s.ne <;> cases xp_k <;> cases xq_k <;> cases xt_km1 <;> cases close_t_now <;> simp,
    hT'_xp, hT'_xq, hT'_xt, hT'_cp, hT'_cq, hT'_ct, hT'_cs, hT'_cr, hT'_crPre, hpaid', ?_⟩
  simp only [RunFrontier.penScorePre] at hsc_le ⊢
  have hWN : W_N ≤ 0 := by decide
  have hnb_bound : ((openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre')).card : Int) ≤
      ((openNbPlane M.X T ∩ (F.charged ∪ pre)).card : Int) +
      ((if xq_k then (q_ext_k : Int) else 0) + (if xt_km1 then (te : Int) else 0)) +
      (if !s.xp && (s.cp || xp_k) then (1 : Int) else 0) +
      (if !s.xq && (s.cq || xp_k || xq_k || xt_km1) then (1 : Int) else 0) +
      (if t_km2_ex && !s.xt && (s.ct || xt_km1) then (1 : Int) else 0) +
      (if r_km1_op && (s.cr || (xt_km1 && !st_km1_is3)) then (1 : Int) else 0) +
      (if s_km2_op && (s.cs || (u_s && xt_km1)) then (1 : Int) else 0) +
      (if close_t_now && t_ex && !xt_km1 && (t_ex && (s.xq || xq_k || s.xt)) then (1 : Int) else 0) := by
    linarith
  have hm := mul_le_mul_of_nonpos_left hnb_bound hWN
  rw [bool_if_mul (!s.xp && (s.cp || xp_k)) W_N,
      bool_if_mul (!s.xq && (s.cq || xp_k || xq_k || xt_km1)) W_N,
      bool_if_mul (t_km2_ex && !s.xt && (s.ct || xt_km1)) W_N,
      bool_if_mul (r_km1_op && (s.cr || (xt_km1 && !st_km1_is3))) W_N,
      bool_if_mul (s_km2_op && (s.cs || (u_s && xt_km1))) W_N,
      bool_if_mul (close_t_now && t_ex && !xt_km1 && (t_ex && (s.xq || xq_k || s.xt))) W_N]
  linarith

theorem RealizesPre.forget {F : RunFrontier M} {baseProc pending : Finset Plane}
    {s : State10} {v : Int} (h : RealizesPre F baseProc pending s v) : F.Realizes s v := by
  rcases h with ⟨T, pre, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, _, h15⟩
  exact ⟨T, pre, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

theorem SoundDP10Pre.forget {F : RunFrontier M} {baseProc pending : Finset Plane}
    {dp : DP10} (h : SoundDP10Pre F baseProc pending dp) : SoundDP10 F dp :=
  fun p hp hv => RealizesPre.forget (h p hp hv)

/-- Exact score-preserving initialization of prefix prepayments. The coverage premise
is only about old prefix contacts, not separation from them. -/
theorem SoundDP10Pre.preSwap {F : RunFrontier M} {baseProc pending : Finset Plane}
    {dp : DP10} (hd : SoundDP10 F dp) (hX : pending ⊆ M.X)
    (hcov : ∀ x ∈ F.proc, x ∈ baseProc → ∀ u ∈ pending, dist x u = 1 → u ∈ F.charged) :
    SoundDP10Pre (eraseChargedRun F pending) baseProc pending dp := by
  classical
  intro p hp hgt
  obtain ⟨T, pre, hsub, hpre, hind, hne, hne2, hxp, hxq, hxt, hcp, hcq, hct, hcs, hcr, hcrp, hsc⟩ := hd p hp hgt
  let pre' : Finset Plane := pre ∪ (openNbPlane M.X T ∩ (F.charged ∩ pending))
  have hpre_sub : pre ⊆ pre' := Finset.subset_union_left
  refine ⟨T, pre', hsub, preSwap_subset_openNb hpre, hind, hne, hne2, hxp, hxq, hxt,
    fun h => (hcp h).imp id (fun hp => hpre_sub hp),
    fun h => (hcq h).imp id (fun hp => hpre_sub hp),
    fun t ht h => (hct t ht h).imp id (fun hp => hpre_sub hp),
    fun u hu h => (hcs u hu h).imp id (fun hp => hpre_sub hp),
    fun u hu h => (hcr u hu h).imp id (fun hp => hpre_sub hp),
    fun u hu h => (hcrp u hu h).imp id (fun hp => hpre_sub hp), ?_, ?_⟩
  · intro x hx hxBase u hu hd
    have hunot : u ∉ T := fun huT => hind hx huT (fun he => by simp [he] at hd) hd
    have hunb : u ∈ openNbPlane M.X T := Finset.mem_filter.mpr ⟨hX hu, hunot, x, hx, hd⟩
    exact Finset.mem_union_right _ (Finset.mem_inter.mpr
      ⟨hunb, Finset.mem_inter.mpr ⟨hcov x (hsub hx) hxBase u hu hd, hu⟩⟩)
  · simpa [RunFrontier.penScorePre, eraseChargedRun, pre', openNb_inter_preSwap] using hsc

theorem RealizesPre.mono {F : RunFrontier M} {baseProc pending : Finset Plane}
    {s : State10} {v w : Int} (hle : v ≤ w) (h : RealizesPre F baseProc pending s w) :
    RealizesPre F baseProc pending s v := by
  rcases h with ⟨T, pre, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hp, hs⟩
  exact ⟨T, pre, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hp, hle.trans hs⟩

theorem SoundDP10Pre.mono_leBool {F : RunFrontier M} {baseProc pending : Finset Plane}
    {d₁ d₂ : DP10} (hle : DP10.leBool d₁ d₂ = true)
    (h2 : SoundDP10Pre F baseProc pending d₂) : SoundDP10Pre F baseProc pending d₁ :=
  AssocDP.sound_of_leBool (Realizes := RealizesPre F baseProc pending)
    (fun _ _ _ h hR => RealizesPre.mono h hR) hle h2

def SoundPool10Pre (F : RunFrontier M) (baseProc pending : Finset Plane) (P : List DP10) : Prop :=
  ∃ d ∈ P, SoundDP10Pre F baseProc pending d

theorem SoundPool10Pre.forget {F : RunFrontier M} {baseProc pending : Finset Plane}
    {P : List DP10} (h : SoundPool10Pre F baseProc pending P) : SoundPool10 F P := by
  obtain ⟨d, hd, hs⟩ := h
  exact ⟨d, hd, SoundDP10Pre.forget hs⟩

theorem SoundPool10Pre.preSwap {F : RunFrontier M} {baseProc pending : Finset Plane}
    {P : List DP10} (h : SoundPool10 F P) (hX : pending ⊆ M.X)
    (hcov : ∀ x ∈ F.proc, x ∈ baseProc → ∀ u ∈ pending, dist x u = 1 → u ∈ F.charged) :
    SoundPool10Pre (eraseChargedRun F pending) baseProc pending P := by
  obtain ⟨d, hd, hs⟩ := h
  exact ⟨d, hd, SoundDP10Pre.preSwap hs hX hcov⟩

/-- The usual coverage implication supplies all closed-prefix prepayments. -/
theorem prefix_contact_charged {F : RunFrontier M} {i : Fin C.poly.verts.length}
    {baseProc pending : Finset Plane} (hcov : RunFrontierCov C F i)
    (hX : pending ⊆ M.X) (hdef : Disjoint pending (runDeferred F))
    (hactive : ∀ x ∈ baseProc, runIsActive F x → ∀ u ∈ pending, dist x u ≠ 1) :
    ∀ x ∈ F.proc, x ∈ baseProc → ∀ u ∈ pending, dist x u = 1 → u ∈ F.charged := by
  intro x hx hxBase u hu hd
  have hna : ¬ runIsActive F x := fun ha => hactive x hxBase ha u hu hd
  rcases Finset.mem_union.mp (hcov.hcov_inner x hx hna
    (Finset.mem_filter.mpr ⟨hX hu, hd⟩)) with hc | hdf
  · exact hc
  · exact False.elim (Finset.disjoint_left.mp hdef hu hdf)

/-- Fixed-point edge transport with prefix prepayments and the unchanged pool checker. -/
theorem soundPool10Pre_of_checkFixEdge {F : RunFrontier M} {baseProc pending : Finset Plane}
    {p : RunColParams}
    (S : ColStep F baseProc pending p.stKm1Is3 p.tKm2Ex p.tEx p.uS p.uR
      p.sKm2Op p.sKm1Op p.rKm1Op p.rKOp p.closeTNow p.te p.qExtK)
    (hbase : baseProc ⊆ F.proc) {poolAt : Nat → List DP10} {c₁ c₂ : Nat}
    (hP : SoundPool10Pre F baseProc pending (poolAt c₁))
    (hchk : checkFixEdge poolAt c₁ c₂ p = true) :
    SoundPool10Pre S.nextFrontier baseProc pending (poolAt c₂) := by
  obtain ⟨d, hd, hs⟩ := hP
  obtain ⟨w, hw, hle⟩ := List.any_eq_true.mp (List.all_eq_true.mp hchk d hd)
  have hstep : SoundDP10Pre S.nextFrontier baseProc pending (stepColP p d) :=
    SoundDP10Pre.stepCol S hbase hs
  refine ⟨w, hw, ?_⟩
  intro kv hkv hgt
  obtain ⟨z, hz, hzle⟩ := List.any_eq_true.mp (List.all_eq_true.mp hle kv hkv)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, add_zero] at hzle
  have hreal := hstep z hz (lt_of_lt_of_le hgt hzle.2)
  rw [hzle.1.1] at hreal
  exact RealizesPre.mono hzle.2 hreal

/-- Coverage while erased non-selectable vertices are held in the pending set. -/
structure Coverage (C : OuterBoundary M.X) (F : RunFrontier M)
    (i : Fin C.poly.verts.length) (pending : Finset Plane) : Prop where
  hpPrev : F.pPrev = C.poly.v i
  hpPrev2_proc : C.poly.v (C.poly.prev i) ∈ F.proc
  hpPrev2_ch : C.poly.v (C.poly.prev i) ∈ F.charged
  hcov_inner : ∀ x ∈ F.proc, ¬ runIsActive F x →
    unitNbs M.X x ⊆ F.charged ∪ runDeferred F ∪ pending

/-- Erasure preserves coverage with the pending set explicitly recorded. -/
theorem Coverage.preSwap {F : RunFrontier M} {i : Fin C.poly.verts.length}
    {pending : Finset Plane} (h : RunFrontierCov C F i)
    (hprev : C.poly.v (C.poly.prev i) ∉ pending) :
    Coverage C (eraseChargedRun F pending) i pending where
  hpPrev := h.hpPrev
  hpPrev2_proc := h.hpPrev2_proc
  hpPrev2_ch := Finset.mem_sdiff.mpr ⟨h.hpPrev2_ch, hprev⟩
  hcov_inner := by
    intro x hx hna u hu
    have hc := h.hcov_inner x hx hna hu
    change u ∈ (F.charged \ pending) ∪ runDeferred F ∪ pending
    by_cases hp : u ∈ pending
    · exact Finset.mem_union_right _ hp
    · apply Finset.mem_union_left
      rcases Finset.mem_union.mp hc with hc | hd
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hc, hp⟩)
      · exact Finset.mem_union_right _ hd

/-- Returning all pending vertices to the charged or deferred sets restores the original
coverage interface exactly. -/
theorem Coverage.restore {F : RunFrontier M} {i : Fin C.poly.verts.length}
    {pending : Finset Plane} (h : Coverage C F i pending)
    (hpaid : pending ⊆ F.charged ∪ runDeferred F) : RunFrontierCov C F i where
  hpPrev := h.hpPrev
  hpPrev2_proc := h.hpPrev2_proc
  hpPrev2_ch := h.hpPrev2_ch
  hcov_inner := fun x hx hna u hu => by
    rcases Finset.mem_union.mp (h.hcov_inner x hx hna hu) with hc | hp
    · exact hc
    · exact hpaid hp

theorem SoundDP10Pre.of_leShiftZero {F : RunFrontier M} {baseProc pending : Finset Plane}
    {d w : DP10} (hle : DP10.leShiftBool 0 w d = true)
    (h : SoundDP10Pre F baseProc pending d) : SoundDP10Pre F baseProc pending w := by
  intro kv hkv hgt
  obtain ⟨z, hz, hzle⟩ := List.any_eq_true.mp (List.all_eq_true.mp hle kv hkv)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, add_zero] at hzle
  have hreal := h z hz (lt_of_lt_of_le hgt hzle.2)
  rw [hzle.1.1] at hreal
  exact RealizesPre.mono hzle.2 hreal

theorem remembered_merge_step_sound {F : RunFrontier M} {baseProc pending : Finset Plane} (p : RunColParams)
    (hbase : baseProc ⊆ F.proc)
    (S : ColStep F baseProc pending p.stKm1Is3 false p.tEx p.uS p.uR
      p.sKm2Op p.sKm1Op p.rKm1Op p.rKOp p.closeTNow p.te p.qExtK)
    {d : DP10} (hd : SoundDP10Pre F baseProc pending d) : SoundDP10Pre S.nextFrontier baseProc pending (stepColP p d) := by
  apply SoundDP10Pre.stepCol_of_entry hd
  intro x v ch y w hx hv hch he hw
  obtain ⟨w', he', hww⟩ := remembered_merge_entry_le p x v ch he
  have hsingle : SoundDP10Pre F baseProc pending [(x, v)] := by
    intro z hz _
    simpa only [List.mem_singleton.mp hz] using hx
  have hout := SoundDP10Pre.stepCol S hbase hsingle
  obtain ⟨w'', hmem, hle⟩ := v10_stepCol_mem_of_source p.stKm1Is3 false p.tEx p.uS p.uR
    p.sKm2Op p.sKm1Op p.rKm1Op p.rKOp p.closeTNow p.te p.qExtK [(x, v)]
    (List.mem_cons_self ..) hch he' (lt_of_lt_of_le hw hww)
  exact RealizesPre.mono (hww.trans hle)
    (hout (y, w'') hmem (lt_of_lt_of_le hw (hww.trans hle)))

theorem frozen_raw_step_sound {F : RunFrontier M} {baseProc pending : Finset Plane} (s : FrozenState) (c : V10ColState)
    (b : FrozenBranch)
    (hbase : baseProc ⊆ F.proc)
    (S : ColStep F baseProc pending (b.physicalParams s c).stKm1Is3 (b.physicalParams s c).tKm2Ex
      (b.physicalParams s c).tEx (b.physicalParams s c).uS (b.physicalParams s c).uR
      (b.physicalParams s c).sKm2Op (b.physicalParams s c).sKm1Op
      (b.physicalParams s c).rKm1Op (b.physicalParams s c).rKOp
      (b.physicalParams s c).closeTNow (b.physicalParams s c).te (b.physicalParams s c).qExtK)
    {d : DP10} (hd : SoundDP10Pre F baseProc pending d) :
    SoundDP10Pre S.nextFrontier baseProc pending (stepColP (b.params s c) d) := by
  by_cases h : s.prev = .st3
  · have ht : (b.physicalParams s c).tKm2Ex = false := by
      simp [FrozenBranch.physicalParams, FrozenState.deferred, h, V10ColState.is3]
    have H := remembered_merge_step_sound (F := F) (pending := pending) (b.params s c) hbase
    have hp : b.physicalParams s c = { b.params s c with tKm2Ex := false } := by
      exact congrArg (fun z => { b.params s c with tKm2Ex := z }) ht
    generalize he : b.physicalParams s c = p at S ⊢
    have he' : p = { b.params s c with tKm2Ex := false } := he.symm.trans hp
    clear he
    cases he'
    exact H S hd
  · rw [← frozen_params_eq_of_not_three s c b h]
    exact SoundDP10Pre.stepCol S hbase hd

/-- The unchanged frozen table runner also transports the prefix-prepaid semantics.
Geometric column construction and the global control-bound proof remain separate obligations. -/
theorem frozen_reachable_fixpoint_run {baseProc pending : Finset Plane} (T : FixPoolTable) (hT : T.closedOK = true)
    (ctrlOf : FrozenState → ℕ) {cap L : ℕ} (allowedFirst : V10ColState → Prop)
    (hcov : FrozenReachableTableCovers T ctrlOf cap allowedFirst)
    {cols : ℕ → V10ColState} {states : ℕ → FrozenState} {branches : ℕ → FrozenBranch}
    (htrace : FrozenTrace cap cols states branches L) (hfirst : allowedFirst (cols 0))
    (F : ℕ → RunFrontier M) (hbase : ∀ i ≤ L, baseProc ⊆ (F i).proc) (hP : SoundPool10Pre (F 0) baseProc pending (T.poolAt (ctrlOf (states 0))))
    (hstep : ∀ i < L,
      let p := (branches i).physicalParams (states i) (cols (i + 1))
      ∃ S : ColStep (F i) baseProc pending p.stKm1Is3 p.tKm2Ex p.tEx p.uS p.uR
        p.sKm2Op p.sKm1Op p.rKm1Op p.rKOp p.closeTNow p.te p.qExtK,
        S.nextFrontier = F (i + 1)) :
    SoundPool10Pre (F L) baseProc pending (T.poolAt (ctrlOf (states L))) := by
  suffices ∀ i ≤ L, SoundPool10Pre (F i) baseProc pending (T.poolAt (ctrlOf (states i))) from this L le_rfl
  intro i hi
  induction i with
  | zero => exact hP
  | succ i ih =>
    obtain ⟨S, hS⟩ := hstep i (by omega)
    obtain ⟨d, hd, hs⟩ := ih (by omega)
    have hre := htrace.reachable allowedFirst hfirst (show i ≤ L by omega)
    have hedge := hcov _ _ hre _ _ _ (htrace.step i (by omega))
    have hc := T.edge_sound hT hedge
    obtain ⟨w, hw, hle⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc d hd)
    have hr := frozen_raw_step_sound (states i) (cols (i + 1)) (branches i) (hbase i (by omega)) S hs
    have hf := SoundDP10Pre.of_leShiftZero hle hr
    rw [← hS]
    exact ⟨w, hw, hf⟩

end PrefixPrepay

/-- Every upper neighbor is fresh for the incoming prefix. Only the parent apex needs
an endpoint certificate; no endpoint certificate for the upper neighbor is used. -/
theorem upper_not_preBody_proc
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {F : Frontier M} (hpb : PreBodyStd C nodeGeom r0 rule t F)
    (hS : CleanStrip C (cycShift (numIntervals_pos C) r0 t)) {j : ℕ}
    (hj : 1 ≤ j) (hend : j + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    {u : Plane} (hu : u ∈ v10Upper C (cycShift (numIntervals_pos C) r0 t) j) :
    u ∉ F.proc := by
  have hb : blockOf rule.la t < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length := by
    rw [ruleBlocks_length]
    by_cases h : rule.la = 1 <;> simp [blockOf, h] <;> omega
  have hq := hpb.hdeep hb (ivQ_mem_X C _ (hS.htri j (by omega)))
    (interval_q_rightDeep hg ht hnm1 hj (by omega) (hS.htri j (by omega)))
  rw [v10Upper_eq hj] at hu
  have hd := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).2
  intro hup
  exact (hq.2 u hup).2.1 (by rwa [dist_comm])

/-- Future-window separation of the parent immediately excludes its upper neighbors
from the protected future-window set. -/
theorem upper_not_protected {Wx : Finset Plane} {j : ℕ} (hj : 1 ≤ j)
    (hsep : ∀ y ∈ Wx, dist (ivQ C r j) y ≠ 1)
    {u : Plane} (hu : u ∈ v10Upper C r j) : u ∉ Wx := by
  rw [v10Upper_eq hj] at hu
  exact fun hw => hsep u hw (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).2

/-- Strict upper half-plane coordinates for every geometric upper neighbor. -/
theorem upper_sector (hS : CleanStrip C r) {j : ℕ} (hj : 1 ≤ j)
    (hend : j + 2 ≤ intLen C r) {u : Plane} (hu : u ∈ v10Upper C r j) :
    ∃ a : ℝ, 0 < a ∧ a < Real.pi ∧
      u = ivQ C r j + uVec (walkAngle C (deg3Idx C r) j + a) := by
  obtain ⟨a, ha, ha0, ha1, _, _⟩ := apexUpper_sector
    (cleanAt_of_cleanStrip hS (by omega : j - 1 + 2 ≤ intLen C r))
    (cleanAt_of_cleanStrip hS (by omega : j - 1 + 1 + 2 ≤ intLen C r)) u hu
  exact ⟨a, ha0, ha1, by simpa only [show j - 1 + 1 = j by omega, intApex] using ha⟩

/-- Every upper neighbor is separated from non-adjacent earlier apex columns. -/
theorem upper_far_q_left (hS : CleanStrip C r) {j k : ℕ} (hj : 1 ≤ j)
    (hend : j + 2 ≤ intLen C r) (hkj : k + 2 ≤ j)
    {u : Plane} (hu : u ∈ v10Upper C r j) :
    1 < dist (ivQ C r k) u ∧ dist (ivQ C r k) u ≠ 1 ∧ ivQ C r k ≠ u := by
  obtain ⟨a, ha0, ha1, he⟩ := upper_sector hS hj hend hu
  rw [he]
  exact interval_upper_q_dist_gt_one_right C r hS.hT hkj (by omega) ha0 ha1

/-- Every upper neighbor is separated from non-adjacent later apex columns. -/
theorem upper_far_q_right (hS : CleanStrip C r) {j k : ℕ} (hj : 1 ≤ j)
    (hend : j + 2 ≤ intLen C r) (hjk : j + 2 ≤ k) (hk : k < intLen C r)
    {u : Plane} (hu : u ∈ v10Upper C r j) :
    1 < dist u (ivQ C r k) ∧ dist u (ivQ C r k) ≠ 1 ∧ u ≠ ivQ C r k := by
  obtain ⟨a, ha0, ha1, he⟩ := upper_sector hS hj hend hu
  rw [he]
  exact interval_upper_q_dist_gt_one_left C r hS.hT hjk hk ha0 ha1

/-- Upper neighbors are separated from all earlier boundary vertices. -/
theorem upper_far_p_left (hS : CleanStrip C r) {j k : ℕ} (hj : 1 ≤ j)
    (hend : j + 2 ≤ intLen C r) (hkj : k + 1 ≤ j)
    {u : Plane} (hu : u ∈ v10Upper C r j) :
    1 < dist (ivP C r k) u ∧ dist (ivP C r k) u ≠ 1 ∧ ivP C r k ≠ u := by
  obtain ⟨a, ha0, ha1, he⟩ := upper_sector hS hj hend hu
  rw [he]
  exact interval_upper_p_dist_gt_one_right C r hS.hT hkj (by omega) ha0.le ha1

/-- Upper neighbors are separated from all later boundary vertices. -/
theorem upper_far_p_right (hS : CleanStrip C r) {j k : ℕ} (hj : 1 ≤ j)
    (hend : j + 2 ≤ intLen C r) (hjk : j + 2 ≤ k) (hk : k ≤ intLen C r)
    {u : Plane} (hu : u ∈ v10Upper C r j) :
    1 < dist u (ivP C r k) ∧ dist u (ivP C r k) ≠ 1 ∧ u ≠ ivP C r k := by
  obtain ⟨a, ha0, ha1, he⟩ := upper_sector hS hj hend hu
  rw [he]
  exact interval_upper_p_dist_gt_one_left C r hS.hT hjk hk ha0 ha1.le

/-- No geometric upper neighbor coincides with any boundary vertex of the interval. -/
theorem upper_ne_p (hS : CleanStrip C r) {j k : ℕ} (hj : 1 ≤ j)
    (hend : j + 2 ≤ intLen C r) (hk : k ≤ intLen C r)
    {u : Plane} (hu : u ∈ v10Upper C r j) : u ≠ ivP C r k := by
  by_cases hleft : k < j
  · exact (upper_far_p_left hS hj hend (by omega) hu).2.2.symm
  by_cases hright : j + 1 < k
  · exact (upper_far_p_right hS hj hend (by omega) hk hu).2.2
  have hnear : k = j ∨ k = j + 1 := by omega
  rw [v10Upper_eq hj] at hu
  intro he
  exact (Finset.mem_sdiff.mp hu).2 (by rcases hnear with rfl | rfl <;> simp [he])

/-- No geometric upper neighbor coincides with any triangular apex of the interval. -/
theorem upper_ne_q (hS : CleanStrip C r) {j k : ℕ} (hj : 1 ≤ j)
    (hend : j + 2 ≤ intLen C r) (hk : k < intLen C r)
    {u : Plane} (hu : u ∈ v10Upper C r j) : u ≠ ivQ C r k := by
  by_cases hleft : k + 2 ≤ j
  · exact (upper_far_q_left hS hj hend hleft hu).2.2.symm
  by_cases hright : j + 2 ≤ k
  · exact (upper_far_q_right hS hj hend hright hk hu).2.2
  by_cases heq : k = j
  · subst k
    exact (upper_ne_parents hj hu).1
  have hnear : k = j - 1 ∨ k = j + 1 := by omega
  rw [v10Upper_eq hj] at hu
  intro he
  exact (Finset.mem_sdiff.mp hu).2 (by rcases hnear with rfl | rfl <;> simp [he])

/-- In particular, open flanks are disjoint from the entire future boundary/apex set. -/
theorem upper_not_runFuture (hS : CleanStrip C r) {j E m : ℕ} (hj : 1 ≤ j)
    (hend : j + 2 ≤ intLen C r) (hE : E ≤ intLen C r)
    {u : Plane} (hu : u ∈ v10Upper C r j) : u ∉ runFutureSet C r E m := by
  intro hf
  obtain ⟨_, h | h⟩ := (mem_runFutureSet_iff C r E m).mp hf
  · obtain ⟨k, _, hk, he⟩ := h
    exact upper_ne_p hS hj hend (by omega) hu he
  · obtain ⟨k, _, hk, he⟩ := h
    exact upper_ne_q hS hj hend (by omega) hu he

private theorem upper_angle_principal (hS : CleanStrip C r) {m : ℕ}
    (hend : m + 3 ≤ intLen C r) {u : Plane} (hu : u ∈ apexUpper C r m) {a : ℝ}
    (hrep : u = intApex C r (m + 1) + uVec (walkAngle C (deg3Idx C r) (m + 1) + a))
    (hlo : -(Real.pi / 3) ≤ a) (hhi : a ≤ 4 * Real.pi / 3) : 0 < a ∧ a < Real.pi := by
  obtain ⟨b, hb, hb0, hbpi, _, _⟩ := apexUpper_sector
    (cleanAt_of_cleanStrip hS (by omega)) (cleanAt_of_cleanStrip hS hend) u hu
  have hd : dist (uVec a) (uVec b) = 0 := by
    rw [← dist_translate_rotVec (intApex C r (m + 1)) (walkAngle C (deg3Idx C r) (m + 1)),
      rotVec_uVec, rotVec_uVec, ← hrep, ← hb, dist_self]
  have he := congrArg (fun v : Plane => v 1) (dist_eq_zero.mp hd)
  change Real.sin a = Real.sin b at he
  have hs : 0 < Real.sin a := by
    rw [he]
    exact Real.sin_pos_of_pos_of_lt_pi hb0 hbpi
  constructor
  · by_contra hn
    have h := Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.mp hn)
      (show -Real.pi ≤ a by linarith [Real.pi_pos])
    linarith
  · by_contra hn
    have h := Real.sin_nonneg_of_nonneg_of_le_pi
      (show 0 ≤ a - Real.pi by linarith [not_lt.mp hn])
      (show a - Real.pi ≤ Real.pi by linarith [Real.pi_pos])
    rw [Real.sin_sub_pi] at h
    linarith

/-- The angular witnesses already lie in the strict principal upper semicircle. -/
theorem SpanUpperAngles.strict (hS : CleanStrip C r) {m : ℕ}
    (hend : m + 3 ≤ intLen C r) (A : SpanUpperAngles C r m) :
    0 < A.aR ∧ A.aR ≤ A.aL ∧ A.aL < Real.pi := by
  have hg0 : 0 ≤ (((apexUpper C r m).card - 1 : ℕ) : ℝ) * (Real.pi / 3) := by positivity
  have hRL : A.aR ≤ A.aL := by linarith [A.gap]
  have htL := intConc_le_two_pi_div_three C r m
  have htR := intConc_le_two_pi_div_three C r (m + 1)
  have hRlo : -(Real.pi / 3) ≤ A.aR := by linarith [A.hR_lo]
  have hLhi : A.aL ≤ 4 * Real.pi / 3 := by linarith [A.hL_hi]
  have hR := upper_angle_principal hS hend A.hs A.hs_rep hRlo (hRL.trans hLhi)
  have hL := upper_angle_principal hS hend A.hl A.hl_rep (hRlo.trans hRL) hLhi
  exact ⟨hR.1, hRL, hL.2⟩

/-- A column with at least two uppers has a genuinely left-pointing left flank and
right-pointing right flank in the local frame. -/
theorem SpanUpperAngles.flank_angles (hS : CleanStrip C r) {m : ℕ}
    (hend : m + 3 ≤ intLen C r) (A : SpanUpperAngles C r m)
    (hcard : 2 ≤ (apexUpper C r m).card) :
    Real.pi / 3 < A.aL ∧ A.aL < Real.pi ∧ 0 < A.aR ∧ A.aR < 2 * Real.pi / 3 := by
  have h := A.strict hS hend
  have hn : (1 : ℝ) ≤ (((apexUpper C r m).card - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ (apexUpper C r m).card - 1)
  have hg : Real.pi / 3 ≤ A.aL - A.aR := by
    have hm := mul_le_mul_of_nonneg_right hn (by positivity : (0 : ℝ) ≤ Real.pi / 3)
    linarith [A.gap]
  exact ⟨by linarith, h.2.2, h.1, by linarith⟩

private theorem cos_le_on_symmetric_arc {a x : ℝ} (ha : 0 ≤ a) (_hapi : a ≤ Real.pi)
    (hlo : a ≤ x) (hhi : x ≤ 2 * Real.pi - a) : Real.cos x ≤ Real.cos a := by
  by_cases hx : x ≤ Real.pi
  · exact Real.cos_le_cos_of_nonneg_of_le_pi ha hx hlo
  · have h := Real.cos_le_cos_of_nonneg_of_le_pi ha
      (show 2 * Real.pi - x ≤ Real.pi by linarith [not_le.mp hx])
      (show a ≤ 2 * Real.pi - x by linarith)
    simpa only [Real.cos_two_pi_sub] using h

private theorem cos_lt_on_symmetric_arc {a x : ℝ} (ha : 0 ≤ a) (hapi : a ≤ Real.pi)
    (hlo : a < x) (hhi : x < 2 * Real.pi - a) : Real.cos x < Real.cos a := by
  by_cases hx : x ≤ Real.pi
  · exact Real.strictAntiOn_cos ⟨ha, hapi⟩ ⟨by linarith, hx⟩ hlo
  · have h := Real.strictAntiOn_cos ⟨ha, hapi⟩
      (show 2 * Real.pi - x ∈ Set.Icc 0 Real.pi by
        constructor <;> linarith [not_le.mp hx])
      (show a < 2 * Real.pi - x by linarith)
    simpa only [Real.cos_two_pi_sub] using h

private lemma one_le_cos_add_sqrt3_sin {δ : ℝ} (h0 : 0 ≤ δ) (hhi : δ ≤ 5 * Real.pi / 12) :
    1 ≤ Real.cos δ + Real.sqrt 3 * Real.sin δ := by
  have hcos_nn : 0 ≤ Real.cos δ := by linarith [cos_ge_quarter_of_le_five_pi_div_twelve h0 hhi]
  have hsin_nn : 0 ≤ Real.sin δ := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3nn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hsc := Real.sin_sq_add_cos_sq δ
  have hnn : 0 ≤ Real.cos δ + Real.sqrt 3 * Real.sin δ :=
    add_nonneg hcos_nn (mul_nonneg hs3nn hsin_nn)
  have hprod : 0 ≤ 2 * Real.sqrt 3 * Real.cos δ * Real.sin δ :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hs3nn) hcos_nn) hsin_nn
  have hexp : (Real.cos δ + Real.sqrt 3 * Real.sin δ) ^ 2 =
      Real.cos δ ^ 2 + 2 * Real.sqrt 3 * Real.cos δ * Real.sin δ +
        Real.sqrt 3 ^ 2 * Real.sin δ ^ 2 := by ring
  have hsq : 1 ≤ (Real.cos δ + Real.sqrt 3 * Real.sin δ) ^ 2 := by
    rw [hexp, hsq3]; linarith [sq_nonneg (Real.sin δ)]
  by_contra hlt
  push Not at hlt
  have h1 : (Real.cos δ + Real.sqrt 3 * Real.sin δ) ^ 2 ≤
      (Real.cos δ + Real.sqrt 3 * Real.sin δ) * 1 := by
    rw [sq]; exact mul_le_mul_of_nonneg_left hlt.le hnn
  linarith

/-- Coordinates of the merge relative to its right parent, retaining the shared turn. -/
theorem merged_right_rep (m : ℕ) :
    mergedApex C r m = ivQ C r (m + 1) +
      uVec (walkAngle C (deg3Idx C r) (m + 1) + (2 * Real.pi / 3 + intConc C r m)) := by
  obtain ⟨_, hq, ht⟩ := merged_coordinates (C := C) (r := r) m
  rw [hq, ht]
  have he : walkAngle C (deg3Idx C r) (m + 1) + (2 * Real.pi / 3 + intConc C r m) =
      walkAngle C (deg3Idx C r) m + 2 * Real.pi / 3 := by
    rw [intConc_eq_walkAngle_sub]
    ring
  rw [he]
  abel

/-- The exact bisector projection bound from an upper vertex to a later merge. -/
theorem upper_merged_projection (hS : CleanStrip C r) {j m : ℕ}
    (hjm : j ≤ m + 1) (hend : m + 2 ≤ intLen C r) {u : Plane} {a : ℝ}
    (hu : u = ivQ C r j + uVec (walkAngle C (deg3Idx C r) j + a)) :
    let δ := (walkAngle C (deg3Idx C r) j - walkAngle C (deg3Idx C r) (m + 1)) / 2
    ((m + 1 - j : ℕ) : ℝ) * Real.cos δ + Real.sqrt 3 * Real.sin δ +
      Real.cos (2 * Real.pi / 3 + intConc C r m - δ) - Real.cos (a + δ) ≤
      dist u (mergedApex C r m) := by
  have hs := interval_walkAngle_span C r hS.hT hjm (by omega)
  rw [hu, merged_right_rep]
  exact monotone_cw_upper_dist_ge C (deg3Idx C r) hjm
    (fun k hk hk' => interval_walkAngle_mono C r (by omega) k hk (by omega))
    (by linarith [hs.1]) (hs.2.trans (by linarith [Real.pi_pos]))

/-- All upper neighbors are separated from merged apices at least two positions later. -/
theorem upper_far_merged (hS : CleanStrip C r) {j m : ℕ} (hj : 1 ≤ j)
    (hjm : j + 2 ≤ m) (hend : m + 2 ≤ intLen C r) (ht : MergedAt C r m)
    {u : Plane} (hu : u ∈ v10Upper C r j) : 1 < dist u (mergedApex C r m) := by
  obtain ⟨a, ha0, hapi, hrep⟩ := upper_sector hS hj (by omega) hu
  let δ := (walkAngle C (deg3Idx C r) j - walkAngle C (deg3Idx C r) (m + 1)) / 2
  have hs := interval_walkAngle_span C r hS.hT (by omega : j ≤ m + 1) (by omega)
  have hd0 : 0 ≤ δ := by dsimp [δ]; linarith [hs.1]
  have hdhi : δ ≤ 5 * Real.pi / 12 := by dsimp [δ]; linarith [hs.2]
  have hcos0 : 0 ≤ Real.cos δ := by linarith [cos_ge_quarter_of_le_five_pi_div_twelve hd0 hdhi]
  have hbase := two_cos_add_sqrt3_sin_ge_two hd0 hdhi
  have hn : (3 : ℝ) ≤ ((m + 1 - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ m + 1 - j)
  have hmul := mul_le_mul_of_nonneg_right hn hcos0
  have hca := cos_le_on_symmetric_arc hd0 (by linarith [Real.pi_pos])
    (show δ ≤ a + δ by linarith) (show a + δ ≤ 2 * Real.pi - δ by linarith [Real.pi_pos])
  have ht0 := cleanAt_conc_nonneg (cleanAt_of_cleanStrip hS hend)
  have ht1 := merged_conc_lt_pi_div_three hS hend ht
  have hcb : -1 < Real.cos (2 * Real.pi / 3 + intConc C r m - δ) := by
    have h := Real.strictAntiOn_cos
      (show 2 * Real.pi / 3 + intConc C r m - δ ∈ Set.Icc 0 Real.pi by
        constructor <;> linarith [Real.pi_pos]) ⟨Real.pi_pos.le, le_rfl⟩
      (show 2 * Real.pi / 3 + intConc C r m - δ < Real.pi by linarith)
    simpa only [Real.cos_pi] using h
  have hp := upper_merged_projection hS (by omega : j ≤ m + 1) hend hrep
  change _ ≤ dist u (mergedApex C r m) at hp
  linarith

/-- The left flank of a multi-upper column cannot touch the next merged apex.
The right flank is deliberately not included: its contact is the `u_s` branch. -/
theorem left_flank_far_merged (hS : CleanStrip C r) {j m : ℕ}
    (hjm : j + 1 ≤ m) (hend : m + 2 ≤ intLen C r) (ht : MergedAt C r m)
    {u : Plane} {a : ℝ} (ha : Real.pi / 3 < a) (hapi : a < Real.pi)
    (hrep : u = ivQ C r j + uVec (walkAngle C (deg3Idx C r) j + a)) :
    1 < dist u (mergedApex C r m) := by
  let δ := (walkAngle C (deg3Idx C r) j - walkAngle C (deg3Idx C r) (m + 1)) / 2
  have hs := interval_walkAngle_span C r hS.hT (by omega : j ≤ m + 1) (by omega)
  have hd0 : 0 ≤ δ := by dsimp [δ]; linarith [hs.1]
  have hdhi : δ ≤ 5 * Real.pi / 12 := by dsimp [δ]; linarith [hs.2]
  have hcos0 : 0 ≤ Real.cos δ := by linarith [cos_ge_quarter_of_le_five_pi_div_twelve hd0 hdhi]
  have hn : (2 : ℝ) ≤ ((m + 1 - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 1 - j)
  have hmul := mul_le_mul_of_nonneg_right hn hcos0
  have ht0 := cleanAt_conc_nonneg (cleanAt_of_cleanStrip hS hend)
  have ht1 := merged_conc_lt_pi_div_three hS hend ht
  have htspan : intConc C r m ≤ 2 * δ := by
    have hm := walkAngle_interval_antitone C r (by omega : j ≤ m) (by omega)
    dsimp [δ]
    rw [intConc_eq_walkAngle_sub]
    linarith
  have hp := upper_merged_projection hS (by omega : j ≤ m + 1) hend hrep
  change _ ≤ dist u (mergedApex C r m) at hp
  by_cases hsmall : δ ≤ Real.pi / 6
  · have hca := cos_lt_on_symmetric_arc (a := Real.pi / 3 + δ)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      (show Real.pi / 3 + δ < a + δ by linarith)
      (show a + δ < 2 * Real.pi - (Real.pi / 3 + δ) by linarith [Real.pi_pos])
    have hcb := Real.cos_le_cos_of_nonneg_of_le_pi
      (show 0 ≤ 2 * Real.pi / 3 + intConc C r m - δ by linarith [Real.pi_pos])
      (show 2 * Real.pi / 3 + δ ≤ Real.pi by linarith [Real.pi_pos])
      (show 2 * Real.pi / 3 + intConc C r m - δ ≤ 2 * Real.pi / 3 + δ by linarith)
    have hid : Real.cos (2 * Real.pi / 3 + δ) - Real.cos (Real.pi / 3 + δ) = -Real.cos δ := by
      rw [Real.cos_add, Real.cos_add,
        show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.sin_pi_sub,
        Real.cos_pi_div_three, Real.sin_pi_div_three]
      ring
    have hbase := one_le_cos_add_sqrt3_sin hd0 hdhi
    linarith
  · have hca := Real.cos_neg_of_pi_div_two_lt_of_lt
      (show Real.pi / 2 < a + δ by linarith [not_le.mp hsmall])
      (show a + δ < Real.pi + Real.pi / 2 by linarith [Real.pi_pos])
    have hcb := Real.neg_one_le_cos (2 * Real.pi / 3 + intConc C r m - δ)
    have hbase := two_cos_add_sqrt3_sin_ge_two hd0 hdhi
    linarith

/-- All upper neighbors are separated from merged apices at least three columns earlier.
The omitted two-column case is precisely the possible `u_r` lookahead contact. -/
theorem merged_far_upper (hS : CleanStrip C r) {j m : ℕ}
    (hmj : m + 3 ≤ j) (hend : j + 2 ≤ intLen C r) (ht : MergedAt C r m)
    {u : Plane} (hu : u ∈ v10Upper C r j) : 1 < dist (mergedApex C r m) u := by
  obtain ⟨a, ha0, hapi, hrep⟩ := upper_sector hS (by omega) hend hu
  let δ := (walkAngle C (deg3Idx C r) (m + 1) - walkAngle C (deg3Idx C r) j) / 2
  have hs := interval_walkAngle_span C r hS.hT (by omega : m + 1 ≤ j) (by omega)
  have hd0 : 0 ≤ δ := by dsimp [δ]; linarith [hs.1]
  have hdhi : δ ≤ 5 * Real.pi / 12 := by dsimp [δ]; linarith [hs.2]
  have hcos0 : 0 ≤ Real.cos δ := by linarith [cos_ge_quarter_of_le_five_pi_div_twelve hd0 hdhi]
  have hn : (2 : ℝ) ≤ ((j - (m + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ j - (m + 1))
  have hmul := mul_le_mul_of_nonneg_right hn hcos0
  have hca := cos_le_on_symmetric_arc hd0 (by linarith [Real.pi_pos])
    (show δ ≤ Real.pi - (a - δ) by linarith)
    (show Real.pi - (a - δ) ≤ 2 * Real.pi - δ by linarith [Real.pi_pos])
  rw [Real.cos_pi_sub] at hca
  have ht0 := cleanAt_conc_nonneg (cleanAt_of_cleanStrip hS (by omega : m + 2 ≤ intLen C r))
  have ht1 := merged_conc_lt_pi_div_three hS (by omega) ht
  have hct := Real.cos_neg_of_pi_div_two_lt_of_lt
    (show Real.pi / 2 < 2 * Real.pi / 3 + intConc C r m + δ by linarith [Real.pi_pos])
    (show 2 * Real.pi / 3 + intConc C r m + δ < Real.pi + Real.pi / 2 by linarith [Real.pi_pos])
  have hbase := one_le_cos_add_sqrt3_sin hd0 hdhi
  have hp := monotone_cw_upper_dist_ge C (deg3Idx C r) (by omega : m + 1 ≤ j)
    (α := 2 * Real.pi / 3 + intConc C r m) (β := a)
    (fun k hk hk' => interval_walkAngle_mono C r (by omega) k hk (by omega))
    (by linarith [hs.1]) (hs.2.trans (by linarith [Real.pi_pos]))
  change ((j - (m + 1) : ℕ) : ℝ) * Real.cos δ + Real.sqrt 3 * Real.sin δ +
    Real.cos (a - δ) - Real.cos (2 * Real.pi / 3 + intConc C r m + δ) ≤
    dist (ivQ C r (m + 1) + uVec (walkAngle C (deg3Idx C r) (m + 1) +
      (2 * Real.pi / 3 + intConc C r m)))
      (ivQ C r j + uVec (walkAngle C (deg3Idx C r) j + a)) at hp
  rw [← merged_right_rep, ← hrep] at hp
  linarith

/-- The geometric left slot extracted from a multi-upper column has no contact with
any merged apex strictly beyond that column. -/
theorem SpanUpperAngles.left_far_merged (hS : CleanStrip C r) {j m : ℕ}
    (hj : 1 ≤ j) (hjm : j + 1 ≤ m) (hend : m + 2 ≤ intLen C r)
    (A : SpanUpperAngles C r (j - 1)) (hcard : 2 ≤ (v10Upper C r j).card)
    (ht : MergedAt C r m) : 1 < dist A.l (mergedApex C r m) := by
  have ha := A.flank_angles hS (by omega : j - 1 + 3 ≤ intLen C r) hcard
  apply left_flank_far_merged hS hjm hend ht ha.1 ha.2.1
  simpa only [show j - 1 + 1 = j by omega, intApex] using A.hl_rep

/-- Nonconsecutive columns have disjoint upper sets, so distinct deferred slots cannot
silently identify across a skipped column. -/
theorem upper_disjoint_of_gap (hS : CleanStrip C r) {j k : ℕ}
    (hj : 1 ≤ j) (hjk : j + 2 ≤ k) (hend : k + 2 ≤ intLen C r) :
    Disjoint (v10Upper C r j) (v10Upper C r k) := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  have hfar := (upper_far_q_right hS hj (by omega) hjk (by omega) hu).2.1
  rw [v10Upper_eq (by omega)] at hv
  exact hfar (by rw [dist_comm]; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2)

private theorem upper_rep_angle_injective {q : Plane} {θ a b : ℝ}
    (ha : a ∈ Set.Icc 0 Real.pi) (hb : b ∈ Set.Icc 0 Real.pi)
    (he : q + uVec (θ + a) = q + uVec (θ + b)) : a = b := by
  have hd : dist (uVec a) (uVec b) = 0 := by
    rw [← dist_translate_rotVec q θ, rotVec_uVec, rotVec_uVec, he, dist_self]
  have hc := congrArg (fun v : Plane => v 0) (dist_eq_zero.mp hd)
  change Real.cos a = Real.cos b at hc
  exact Real.strictAntiOn_cos.injOn ha hb hc

/-- The two occupied slots exhaust a two-upper column. -/
theorem SpanUpperAngles.upper_two (hS : CleanStrip C r) {m : ℕ}
    (hend : m + 3 ≤ intLen C r) (A : SpanUpperAngles C r m)
    (hc : (apexUpper C r m).card = 2) : apexUpper C r m = {A.l, A.s} := by
  classical
  have ha := A.flank_angles hS hend hc.ge
  have hls : A.l ≠ A.s := by
    intro he
    have hang := upper_rep_angle_injective
      (show A.aL ∈ Set.Icc 0 Real.pi by constructor <;> linarith [Real.pi_pos])
      (show A.aR ∈ Set.Icc 0 Real.pi by constructor <;> linarith [Real.pi_pos])
      (A.hl_rep.symm.trans (he.trans A.hs_rep))
    have hg := A.gap
    simp only [hc] at hg
    norm_num at hg
    linarith [Real.pi_pos]
  have hsub : {A.l, A.s} ⊆ apexUpper C r m := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact A.hl
    · exact A.hs
  exact (Finset.eq_of_subset_of_card_le hsub (by simp [hc, hls])).symm

/-- A right merge occupies the right slot of a two-upper column. -/
theorem SpanUpperAngles.right_merge (hS : CleanStrip C r) {j : ℕ}
    (hj : 1 ≤ j) (hend : j + 2 ≤ intLen C r) (A : SpanUpperAngles C r (j - 1))
    (hc : (v10Upper C r j).card = 2) (ht : MergedAt C r j) : A.s = mergedApex C r j := by
  have hm := merged_mem_v10Upper_left hS hj hend ht
  have hset := A.upper_two hS (by omega : j - 1 + 3 ≤ intLen C r) hc
  change mergedApex C r j ∈ apexUpper C r (j - 1) at hm
  rw [hset] at hm
  rcases Finset.mem_insert.mp hm with hl | hs
  · have ha := A.flank_angles hS (by omega) hc.ge
    have ht0 := cleanAt_conc_nonneg (cleanAt_of_cleanStrip hS hend)
    have ht1 := merged_conc_lt_pi_div_three hS hend ht
    have hrep : mergedApex C r j = ivQ C r j +
        uVec (walkAngle C (deg3Idx C r) j + (Real.pi / 3 - intConc C r j)) := by
      obtain ⟨hq, _, ht⟩ := merged_coordinates (C := C) (r := r) j
      rw [ht, hq]
      congr 1
      congr 1
      ring
    have hLrep : A.l = ivQ C r j + uVec (walkAngle C (deg3Idx C r) j + A.aL) := by
      simpa only [show j - 1 + 1 = j by omega, intApex] using A.hl_rep
    have hang := upper_rep_angle_injective
      (show Real.pi / 3 - intConc C r j ∈ Set.Icc 0 Real.pi by constructor <;> linarith [Real.pi_pos])
      (show A.aL ∈ Set.Icc 0 Real.pi by constructor <;> linarith [Real.pi_pos])
      (hrep.symm.trans (hl.trans hLrep))
    linarith
  · exact (Finset.mem_singleton.mp hs).symm

/-- A left merge occupies the left slot of a two-upper column. -/
theorem SpanUpperAngles.left_merge (hS : CleanStrip C r) {j : ℕ}
    (_hj : 1 ≤ j) (hend : j + 3 ≤ intLen C r) (A : SpanUpperAngles C r j)
    (hc : (v10Upper C r (j + 1)).card = 2) (ht : MergedAt C r j) :
    A.l = mergedApex C r j := by
  have hm := merged_mem_v10Upper_right hS hend ht
  have hset := A.upper_two hS hend (by simpa only [v10Upper, Nat.add_sub_cancel] using hc)
  change mergedApex C r j ∈ apexUpper C r (j + 1 - 1) at hm
  simp only [Nat.add_sub_cancel] at hm
  rw [hset] at hm
  rcases Finset.mem_insert.mp hm with hl | hs
  · exact hl.symm
  · have hs := Finset.mem_singleton.mp hs
    have ha := A.flank_angles hS hend (by simpa only [v10Upper, Nat.add_sub_cancel] using hc.ge)
    have ht0 := cleanAt_conc_nonneg (cleanAt_of_cleanStrip hS (by omega : j + 2 ≤ intLen C r))
    have ht1 := merged_conc_lt_pi_div_three hS (by omega) ht
    have hRrep : A.s = ivQ C r (j + 1) + uVec (walkAngle C (deg3Idx C r) (j + 1) + A.aR) := A.hs_rep
    have hang := upper_rep_angle_injective
      (show 2 * Real.pi / 3 + intConc C r j ∈ Set.Icc 0 Real.pi by constructor <;> linarith [Real.pi_pos])
      (show A.aR ∈ Set.Icc 0 Real.pi by constructor <;> linarith [Real.pi_pos])
      ((merged_right_rep j).symm.trans (hs.trans hRrep))
    linarith

/-- Angle bounds for every member of a two-upper column, in a fixed principal frame. -/
theorem SpanUpperAngles.two_bounds (hS : CleanStrip C r) {m : ℕ}
    (hend : m + 3 ≤ intLen C r) (A : SpanUpperAngles C r m)
    (hc : (apexUpper C r m).card = 2) {u : Plane} (hu : u ∈ apexUpper C r m)
    {a : ℝ} (ha : a ∈ Set.Icc 0 Real.pi)
    (hrep : u = intApex C r (m + 1) + uVec (walkAngle C (deg3Idx C r) (m + 1) + a)) :
    A.aR ≤ a ∧ a ≤ A.aL := by
  have hs := A.strict hS hend
  rw [A.upper_two hS hend hc] at hu
  rcases Finset.mem_insert.mp hu with hl | hr
  · have he := upper_rep_angle_injective ha
      (show A.aL ∈ Set.Icc 0 Real.pi by constructor <;> linarith)
      (hrep.symm.trans (hl.trans A.hl_rep))
    rw [he]
    exact ⟨hs.2.1, le_rfl⟩
  · have he := upper_rep_angle_injective ha
      (show A.aR ∈ Set.Icc 0 Real.pi by constructor <;> linarith)
      (hrep.symm.trans ((Finset.mem_singleton.mp hr).trans A.hs_rep))
    rw [he]
    exact ⟨le_rfl, hs.2.1⟩

/-- The `2!!` macro is compatible with the same canonical angular witnesses used by
all other edges of the spine. -/
theorem v10_two_bang_angle (hS : CleanStrip C r) {m : ℕ}
    (hm : 1 ≤ m) (hend : m + 3 ≤ intLen C r)
    (A : SpanUpperAngles C r (m - 1)) (B : SpanUpperAngles C r m)
    (ht : MergedAt C r m) (hL : v10ColState C r m = .st2)
    (hR : v10ColState C r (m + 1) = .st2) (he : (mergedExternal C r m).card = 3) :
    B.aR - A.aL ≤ -2 * Real.pi / 3 + intConc C r m := by
  obtain ⟨u, v, aL, aR, hu, hv, hur, hvr, hd, _, haL0, haLpi, haR0, haRpi⟩ :=
    v10_two_bang_geometry_strict hS hm hend ht hL hR he
  have hLA := A.two_bounds hS (by omega) ((v10ColState_st2_iff _).mp hL) hu
    ⟨haL0.le, haLpi.le⟩ (by simpa only [show m - 1 + 1 = m by omega, intApex] using hur)
  have hRB := B.two_bounds hS hend
    (by simpa only [v10Upper, Nat.add_sub_cancel] using (v10ColState_st2_iff _).mp hR)
    (by simpa only [v10Upper, Nat.add_sub_cancel] using hv)
    ⟨haR0.le, haRpi.le⟩ hvr
  linarith [hLA.2, hRB.1]

/-! ## Composable geometric paths on the angular spine -/

/-- Column-angle data share actual geometric witnesses throughout one positive component. -/
def SpineAngles (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (lo n : ℕ)
    (aL aR : ℕ → ℝ) : Prop :=
  ∀ i ≤ n, ∃ A : SpanUpperAngles C r (lo + i), A.aL = aL i ∧ A.aR = aR i

/-- Prefix curvature used to put every local angular inequality on a single axis. -/
noncomputable def spineCurve (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (lo i : ℕ) : ℝ := ∑ k ∈ Finset.range i, intConc C r (lo + k + 1)

noncomputable def spinePotential (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (lo : ℕ) (aL aR : ℕ → ℝ) (x : ℕ × Bool) : ℝ :=
  (if x.2 then aR x.1 else aL x.1) - 2 * spineCurve C r lo x.1

open Classical in
/-- Only actual geometric base links and the three verified macro types are admissible.
A path can concatenate them only when the end and start nodes coincide. -/
inductive GeomSpineArc (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (lo n : ℕ) (aL aR : ℕ → ℝ) : (ℕ × Bool) → (ℕ × Bool) → ℤ → Prop where
  | inside (i : ℕ) (hi : i ≤ n) :
      GeomSpineArc C r lo n aL aR (i, false) (i, true)
        (((apexUpper C r (lo + i)).card - 1 : ℕ) : ℤ)
  | link (i : ℕ) (hi : i + 1 ≤ n) :
      GeomSpineArc C r lo n aL aR (i, true) (i + 1, false)
        (if MergedAt C r (lo + i + 1) then -1 else 0)
  | bridge (i j : ℕ) (hij : i < j) (hj : j ≤ n) :
      GeomSpineArc C r lo n aL aR (i, true) (j, false) (-1)
  | bang (i : ℕ) (hi : i + 1 ≤ n)
      (ht : MergedAt C r (lo + i + 1))
      (hL : v10ColState C r (lo + i + 1) = .st2)
      (hR : v10ColState C r (lo + i + 2) = .st2)
      (he : (mergedExternal C r (lo + i + 1)).card = 3) :
      GeomSpineArc C r lo n aL aR (i, false) (i + 1, true) 2
  | rightEscape (i : ℕ) (hi : i + 2 ≤ n)
      (hR : v10ColState C r (lo + i + 3) = .st2)
      (ht : MergedAt C r (lo + i + 2))
      (he : (mergedExternal C r (lo + i + 2)).card = 3)
      (hn : dist (mergedApex C r (lo + i + 2))
        (ivQ C r (lo + i + 1) + uVec (walkAngle C (deg3Idx C r) (lo + i + 1) + aR i)) ≠ 1) :
      GeomSpineArc C r lo n aL aR (i, true) (i + 2, true) 1
  | leftEscape (i : ℕ) (hi : i + 2 ≤ n)
      (hL : v10ColState C r (lo + i + 1) = .st2)
      (ht : MergedAt C r (lo + i + 1))
      (he : (mergedExternal C r (lo + i + 1)).card = 3)
      (hn : dist (mergedApex C r (lo + i + 1))
        (ivQ C r (lo + i + 3) + uVec (walkAngle C (deg3Idx C r) (lo + i + 3) + aL (i + 2))) ≠ 1) :
      GeomSpineArc C r lo n aL aR (i, false) (i + 2, false) 1

private theorem spineCurve_succ (lo i : ℕ) :
    spineCurve C r lo (i + 1) = spineCurve C r lo i + intConc C r (lo + i + 1) := by
  exact Finset.sum_range_succ _ _

private theorem spineCurve_mono (hS : CleanStrip C r) {lo n i j : ℕ}
    (hend : lo + n + 3 ≤ intLen C r) (hij : i ≤ j) (hjn : j ≤ n) :
    spineCurve C r lo i ≤ spineCurve C r lo j := by
  unfold spineCurve
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij)
  intro k hk _
  have hk' := Finset.mem_range.mp hk
  exact cleanAt_conc_nonneg (cleanAt_of_cleanStrip hS (by omega))

/-- Every admitted geometric arc has its stated signed weight on the common potential. -/
theorem GeomSpineArc.drop (hS : CleanStrip C r) {lo n : ℕ}
    (hend : lo + n + 3 ≤ intLen C r) {aL aR : ℕ → ℝ}
    (hA : SpineAngles C r lo n aL aR) {x y : ℕ × Bool} {w : ℤ}
    (h : GeomSpineArc C r lo n aL aR x y w) :
    (w : ℝ) * (Real.pi / 3) ≤ spinePotential C r lo aL aR x - spinePotential C r lo aL aR y := by
  classical
  cases h with
  | inside i hi =>
    obtain ⟨A, hL, hR⟩ := hA i hi
    have hg := A.gap
    rw [hL, hR] at hg
    dsimp [spinePotential]
    push_cast
    linarith
  | link i hi =>
    obtain ⟨A, hL, hR⟩ := hA i (by omega)
    obtain ⟨B, hL', hR'⟩ := hA (i + 1) hi
    have hτ := cleanAt_conc_nonneg (cleanAt_of_cleanStrip hS (by omega : lo + i + 1 + 2 ≤ intLen C r))
    have hd : aL (i + 1) - aR i ≤
        (if MergedAt C r (lo + i + 1) then Real.pi / 3 else 0) + 2 * intConc C r (lo + i + 1) := by
      by_cases ht : MergedAt C r (lo + i + 1)
      · simp only [ht, ite_true]
        have h1 := A.hR_lo
        have h2 := B.hL_hi
        rw [hR] at h1
        rw [hL'] at h2
        simp only [Nat.add_assoc] at h1 h2 ⊢
        linarith
      · simp only [ht, ite_false, zero_add]
        have hj := (not_merged_iff_upper_disjoint hS (by omega : 1 ≤ lo + i + 1)
          (by omega : lo + i + 1 + 3 ≤ intLen C r)).mp ht
        simp only [v10Upper, Nat.add_sub_cancel] at hj
        have hh := spanUpperAngles_phase (cleanAt_of_cleanStrip hS (by omega)) A B hj
        rw [hL', hR] at hh
        exact hh
    dsimp [spinePotential]
    rw [spineCurve_succ]
    split_ifs at * <;> norm_num at * <;> linarith
  | bridge i j hij hj =>
    obtain ⟨A, _, hRA⟩ := hA i (by omega)
    obtain ⟨B, hLB, _⟩ := hA j hj
    have hlo := A.hR_lo
    have hhi := B.hL_hi
    rw [hRA] at hlo
    rw [hLB] at hhi
    have hleft := spineCurve_mono hS hend (show i + 1 ≤ j by omega) hj
    rw [spineCurve_succ] at hleft
    have hright := spineCurve_mono hS hend (show i ≤ j - 1 by omega) (show j - 1 ≤ n by omega)
    have hlast : spineCurve C r lo j = spineCurve C r lo (j - 1) + intConc C r (lo + j) := by
      have he := spineCurve_succ (C := C) (r := r) lo (j - 1)
      simpa only [show j - 1 + 1 = j by omega, show lo + (j - 1) + 1 = lo + j by omega] using he
    dsimp [spinePotential]
    norm_num
    linarith
  | bang i hi ht hL hR he =>
    obtain ⟨A, hLA, hRA⟩ := hA i (by omega)
    obtain ⟨B, hLB, hRB⟩ := hA (i + 1) hi
    have hd := v10_two_bang_angle hS (by omega : 1 ≤ lo + i + 1) (by omega) A B ht hL hR he
    rw [hRB, hLA] at hd
    have hτ := cleanAt_conc_nonneg (cleanAt_of_cleanStrip hS (by omega : lo + i + 1 + 2 ≤ intLen C r))
    dsimp [spinePotential]
    rw [spineCurve_succ]
    norm_num
    linarith
  | rightEscape i hi hR ht he hn =>
    obtain ⟨A, hLA, hRA⟩ := hA i (by omega)
    obtain ⟨B, hLB, hRB⟩ := hA (i + 2) hi
    have hrep : A.s = ivQ C r (lo + i + 1) +
        uVec (walkAngle C (deg3Idx C r) (lo + i + 1) + aR i) := by
      simpa only [hRA, intApex] using A.hs_rep
    have hd := v10_right_escape_angle hS (by omega : 1 ≤ lo + i + 1) (by omega) A B hR ht he
      (by rwa [hrep])
    rw [hRB, hRA] at hd
    dsimp [spinePotential]
    rw [show i + 2 = (i + 1) + 1 by omega, spineCurve_succ, spineCurve_succ]
    norm_num
    simp only [Nat.add_assoc] at hd ⊢
    linarith
  | leftEscape i hi hL ht he hn =>
    obtain ⟨A, hLA, hRA⟩ := hA i (by omega)
    obtain ⟨B, hLB, hRB⟩ := hA (i + 2) hi
    have hrep : B.l = ivQ C r (lo + i + 3) +
        uVec (walkAngle C (deg3Idx C r) (lo + i + 3) + aL (i + 2)) := by
      simpa only [hLB, intApex, ivQ, Nat.add_assoc, Nat.reduceAdd] using B.hl_rep
    have hd := v10_left_escape_angle hS (by omega : 1 ≤ lo + i + 1) (by omega) A B hL ht he
      (by rwa [hrep])
    rw [hLB, hLA] at hd
    dsimp [spinePotential]
    rw [show i + 2 = (i + 1) + 1 by omega, spineCurve_succ, spineCurve_succ]
    norm_num
    simp only [Nat.add_assoc] at hd ⊢
    linarith

/-- Concatenation uses an identical intermediate spine node. Overlapping macros that
cannot be concatenated therefore cannot contribute additive weights. -/
inductive GeomSpinePath (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (lo n : ℕ) (aL aR : ℕ → ℝ) : (ℕ × Bool) → (ℕ × Bool) → ℤ → Prop where
  | nil (x) : GeomSpinePath C r lo n aL aR x x 0
  | cons {x y z w v} : GeomSpineArc C r lo n aL aR x y w →
      GeomSpinePath C r lo n aL aR y z v → GeomSpinePath C r lo n aL aR x z (w + v)

theorem GeomSpinePath.drop (hS : CleanStrip C r) {lo n : ℕ}
    (hend : lo + n + 3 ≤ intLen C r) {aL aR : ℕ → ℝ}
    (hA : SpineAngles C r lo n aL aR) {x y : ℕ × Bool} {w : ℤ}
    (h : GeomSpinePath C r lo n aL aR x y w) :
    (w : ℝ) * (Real.pi / 3) ≤ spinePotential C r lo aL aR x - spinePotential C r lo aL aR y := by
  induction h with
  | nil => simp
  | cons he _ ih =>
    have hd := he.drop hS hend hA
    push_cast
    linarith

/-- Every composable geometric path of weight `k+1` earns `k` thirty-degree credits
on this component, with half-weighted endpoint concavities. -/
theorem GeomSpinePath.half_credit (hS : CleanStrip C r) {lo n k : ℕ}
    (hend : lo + n + 3 ≤ intLen C r) {aL aR : ℕ → ℝ}
    (hA : SpineAngles C r lo n aL aR)
    (h : GeomSpinePath C r lo n aL aR (0, false) (n, true) ((k : ℤ) + 1)) :
    (k : ℝ) * (300 * ddeg) ≤ intConc C r lo / 2 + spineCurve C r lo n +
      intConc C r (lo + n + 1) / 2 := by
  have hd := h.drop hS hend hA
  obtain ⟨A, hL, _⟩ := hA 0 (by omega)
  obtain ⟨B, _, hR⟩ := hA n le_rfl
  have ha := A.hL_hi
  have hb := B.hR_lo
  rw [hL] at ha
  rw [hR] at hb
  simp only [Nat.add_zero] at ha
  simp only [spinePotential, Bool.false_eq_true, ite_false, ite_true, spineCurve,
    Finset.sum_range_zero, mul_zero, sub_zero] at hd
  change _ ≤ intConc C r lo / 2 + (∑ i ∈ Finset.range n, intConc C r (lo + i + 1)) +
    intConc C r (lo + n + 1) / 2
  push_cast at hd
  rw [← pi_div_six_eq_ddeg]
  linarith

/-- Geometric path credit on an ordinary finite concavity support. This theorem assumes
an actual composable path, not an additive list of overlapping local defect events. -/
theorem GeomSpinePath.concCredit (hS : CleanStrip C r) {lo n k : ℕ}
    (hend : lo + n + 3 ≤ intLen C r) {aL aR : ℕ → ℝ}
    (hA : SpineAngles C r lo n aL aR)
    (h : GeomSpinePath C r lo n aL aR (0, false) (n, true) ((k : ℤ) + 1)) :
    ConcCredit C r (win C r lo (n + 2)) ((k : ℝ) * (300 * ddeg)) := by
  apply concCredit_window (by omega) (fun i _ hi => cleanAt_of_cleanStrip hS (by omega))
  have hc := h.half_credit hS hend hA
  have h0 := cleanAt_conc_nonneg (cleanAt_of_cleanStrip hS (by omega : lo + 2 ≤ intLen C r))
  have hn := cleanAt_conc_nonneg (cleanAt_of_cleanStrip hS (by omega : lo + n + 1 + 2 ≤ intLen C r))
  have hsum : (∑ i ∈ Finset.range (n + 2), intConc C r (lo + i)) =
      intConc C r lo + spineCurve C r lo n + intConc C r (lo + n + 1) := by
    rw [show n + 2 = (n + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [spineCurve, Nat.add_zero, Nat.add_assoc]
    ring
  rw [hsum]
  linarith

/-- A positive-upper component admits one consistent choice of geometric angular witnesses. -/
theorem spineAngles_exists (hS : CleanStrip C r) {lo n : ℕ}
    (hend : lo + n + 3 ≤ intLen C r)
    (hpos : ∀ i ≤ n, (apexUpper C r (lo + i)).Nonempty) :
    ∃ aL aR, SpineAngles C r lo n aL aR := by
  classical
  let A (i : ℕ) (hi : i ≤ n) := Classical.choice
    (spanUpperAngles_nonempty (cleanAt_of_cleanStrip hS (by omega : lo + i + 2 ≤ intLen C r))
      (cleanAt_of_cleanStrip hS (by omega : lo + i + 1 + 2 ≤ intLen C r)) (hpos i hi))
  refine ⟨fun i => if hi : i ≤ n then (A i hi).aL else 0,
    fun i => if hi : i ≤ n then (A i hi).aR else 0, ?_⟩
  intro i hi
  exact ⟨A i hi, by simp [hi], by simp [hi]⟩

/-- Enlarging a support inside a clean strip preserves its concavity credit. -/
theorem concCredit_enlarge (hS : CleanStrip C r)
    {S U : Finset (Fin (intLen C r - 1))} {v : ℝ}
    (hc : ConcCredit C r S v) (hsub : S ⊆ U) : ConcCredit C r U v := by
  have hclean : ∀ j : Fin (intLen C r - 1), CleanAt C r j.val := fun j =>
    cleanAt_of_cleanStrip hS (by have := j.isLt; omega)
  refine ⟨fun j _ => hclean j, hc.2.trans ?_⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun j _ _ => cleanAt_conc_nonneg (hclean j))

/-- The sixty-degree flag has an actual `st3` or `2!!` witness inside the component. -/
def ComponentSixty (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (lo n : ℕ) : Prop :=
  (∃ i ≤ n, v10ColState C r (lo + i + 1) = .st3) ∨
  (∃ i, i + 1 ≤ n ∧ MergedAt C r (lo + i + 1) ∧
    v10ColState C r (lo + i + 1) = .st2 ∧ v10ColState C r (lo + i + 2) = .st2 ∧
    (mergedExternal C r (lo + i + 1)).card = 3)

theorem ComponentSixty.credit (hS : CleanStrip C r) {lo n : ℕ}
    (hend : lo + n + 3 ≤ intLen C r) (h : ComponentSixty C r lo n) :
    ConcCredit C r (win C r lo (n + 2)) (600 * ddeg) := by
  rcases h with ⟨i, hi, hc⟩ | ⟨i, hi, ht, hL, hR, he⟩
  · have hlocal := v10_col3_credit hS (by omega : 1 ≤ lo + i + 1) (by omega) hc
    apply concCredit_enlarge hS hlocal
    exact win_subset (by omega) (by omega)
  · have hlocal := v10_two_bang_credit hS (by omega : 1 ≤ lo + i + 1) (by omega) ht hL hR he
    apply concCredit_enlarge hS hlocal
    exact win_subset (by omega) (by omega)

/-- The corrected component budget is a maximum of a composable path credit and an
individual sixty-degree event, even when their supports overlap. -/
theorem geometric_component_budget (hS : CleanStrip C r) {lo n k : ℕ} {has60 : Bool}
    (hend : lo + n + 3 ≤ intLen C r)
    (hpath : k = 0 ∨ ∃ aL aR, SpineAngles C r lo n aL aR ∧
      GeomSpinePath C r lo n aL aR (0, false) (n, true) ((k : ℤ) + 1))
    (h60 : has60 = true → ComponentSixty C r lo n) :
    ConcCredit C r (win C r lo (n + 2)) ((runDefect k has60 : ℕ) * (300 * ddeg)) := by
  apply runDefect_credit
  · rcases hpath with hk | ⟨aL, aR, hA, hp⟩
    · subst k
      have hc := concCredit_enlarge (S := ∅) (U := win C r lo (n + 2)) hS ConcCredit.empty (Finset.empty_subset _)
      simpa using hc
    · exact hp.concCredit hS hend hA
  · intro hh
    exact (h60 hh).credit hS hend

/-- Disjoint component supports add their corrected geometric budgets. No additive
assumption is made about macro events within one component. -/
theorem geometric_path_budget_le_hReal (hS : CleanStrip C r)
    {I : Finset ℕ} {lo n k : ℕ → ℕ} {has60 : ℕ → Bool}
    (hend : ∀ i ∈ I, lo i + n i + 3 ≤ intLen C r)
    (hgap : ∀ i ∈ I, ∀ j ∈ I, i < j → lo i + n i + 2 ≤ lo j)
    (hpath : ∀ i ∈ I, k i = 0 ∨ ∃ aL aR, SpineAngles C r (lo i) (n i) aL aR ∧
      GeomSpinePath C r (lo i) (n i) aL aR (0, false) (n i, true) ((k i : ℤ) + 1))
    (h60 : ∀ i ∈ I, has60 i = true → ComponentSixty C r (lo i) (n i)) :
    (∑ i ∈ I, runDefect (k i) (has60 i)) ≤ hReal C r := by
  have hc := concCredit_biUnion
    (fun i hi => geometric_component_budget hS (hend i hi) (hpath i hi) (h60 i hi)) (by
      intro i hi j hj hne
      rcases lt_or_gt_of_ne hne with hij | hji
      · exact win_disjoint (hgap i hi j hj hij)
      · exact (win_disjoint (C := C) (r := r) (lo₁ := lo j) (len₁ := n j + 2)
          (lo₂ := lo i) (len₂ := n i + 2) (by have := hgap j hj i hi hji; omega)).symm)
  apply (le_hReal_iff _).mpr
  push_cast
  rw [Finset.sum_mul]
  exact concCredit_le_cleanConc hc

/-- The actual modeled upper slots, omitting the external singleton and the middle
neighbor of a three-upper column. -/
noncomputable def v10ModeledUpper (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (j : ℕ) (A : SpanUpperAngles C r (j - 1)) : Finset Plane :=
  (if (v10ColState C r j).hasL then {A.l} else ∅) ∪
    (if (v10ColState C r j).hasR then {A.s} else ∅)

theorem v10ModeledUpper_subset (j : ℕ) (A : SpanUpperAngles C r (j - 1)) :
    v10ModeledUpper C r j A ⊆ v10Upper C r j := by
  classical
  unfold v10ModeledUpper
  apply Finset.union_subset
  · split_ifs
    · exact Finset.singleton_subset_iff.mpr A.hl
    · exact Finset.empty_subset _
  · split_ifs
    · exact Finset.singleton_subset_iff.mpr A.hs
    · exact Finset.empty_subset _

/-- The left and right angular slots are distinct as soon as both slots are needed. -/
theorem SpanUpperAngles.sl_ne (hS : CleanStrip C r) {m : ℕ}
    (hend : m + 3 ≤ intLen C r) (A : SpanUpperAngles C r m)
    (hc : 2 ≤ (apexUpper C r m).card) : A.s ≠ A.l := by
  have ha := A.flank_angles hS hend hc
  have hn : (1 : ℝ) ≤ (((apexUpper C r m).card - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ (apexUpper C r m).card - 1)
  intro he
  have hang := upper_rep_angle_injective
    (show A.aR ∈ Set.Icc 0 Real.pi by constructor <;> linarith [Real.pi_pos])
    (show A.aL ∈ Set.Icc 0 Real.pi by constructor <;> linarith [Real.pi_pos])
    (A.hs_rep.symm.trans (he.trans A.hl_rep))
  have hm := mul_le_mul_of_nonneg_right hn (by positivity : (0 : ℝ) ≤ Real.pi / 3)
  linarith [A.gap, Real.pi_pos]

/-- Exact apex external count: one only for `st1X` and `st3`, zero for all other states. -/
theorem v10_remaining_upper_card (hS : CleanStrip C r) {j : ℕ} (hj : 1 ≤ j)
    (hend : j + 2 ≤ intLen C r) (A : SpanUpperAngles C r (j - 1)) :
    (v10Upper C r j \ v10ModeledUpper C r j A).card = (v10ColState C r j).qExt := by
  classical
  rw [Finset.card_sdiff_of_subset (v10ModeledUpper_subset j A)]
  cases hs : v10ColState C r j with
  | st2 =>
    have hc := (v10ColState_st2_iff j).mp hs
    have hne := A.sl_ne hS (by omega) hc.ge
    simp [v10ModeledUpper, hs, V10ColState.hasL, V10ColState.hasR, V10ColState.qExt, hc, hne.symm]
  | st1L =>
    have hc := ((v10ColState_st1L_iff j).mp hs).1
    simp [v10ModeledUpper, hs, V10ColState.hasL, V10ColState.hasR, V10ColState.qExt, hc]
  | st1R =>
    have hc := ((v10ColState_st1R_iff j).mp hs).1
    simp [v10ModeledUpper, hs, V10ColState.hasL, V10ColState.hasR, V10ColState.qExt, hc]
  | st1X =>
    have hc := ((v10ColState_st1X_iff j).mp hs).1
    simp [v10ModeledUpper, hs, V10ColState.hasL, V10ColState.hasR, V10ColState.qExt, hc]
  | st0 =>
    have hc := (v10ColState_st0_iff j).mp hs
    simp [v10ModeledUpper, hs, V10ColState.hasL, V10ColState.hasR, V10ColState.qExt, hc]
  | st3 =>
    have hc := (v10ColState_st3_iff hS hj hend).mp hs
    have hne := A.sl_ne hS (by omega) (by change 2 ≤ (v10Upper C r j).card; omega)
    simp [v10ModeledUpper, hs, V10ColState.hasL, V10ColState.hasR, V10ColState.qExt, hc, hne.symm]

/-- The exact apex budget follows by excluding the four lower vertices and the actual
modeled slots from the charged set; no uniform external-neighbor fallback is used. -/
theorem v10_q_charged_exact (hS : CleanStrip C r) {j : ℕ} (hj : 1 ≤ j)
    (hend : j + 2 ≤ intLen C r) (A : SpanUpperAngles C r (j - 1)) {ch : Finset Plane}
    (hp : ivP C r j ∉ ch) (hp' : ivP C r (j + 1) ∉ ch)
    (hq : ivQ C r (j - 1) ∉ ch) (hq' : ivQ C r (j + 1) ∉ ch)
    (hslots : Disjoint ch (v10ModeledUpper C r j A)) :
    (unitNbs M.X (ivQ C r j) ∩ ch).card ≤ (v10ColState C r j).qExt := by
  rw [← v10_remaining_upper_card hS hj hend A]
  apply Finset.card_le_card
  intro u hu
  obtain ⟨hn, hc⟩ := Finset.mem_inter.mp hu
  refine Finset.mem_sdiff.mpr ⟨?_, fun hs => Finset.disjoint_left.mp hslots hc hs⟩
  rw [v10Upper_eq hj]
  refine Finset.mem_sdiff.mpr ⟨hn, ?_⟩
  intro hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact hp hc
  · exact hp' hc
  · exact hq hc
  · exact hq' hc

/-- The zero-upper case needs no angular witness. -/
theorem v10_q_charged_zero {j : ℕ} (hj : 1 ≤ j) {ch : Finset Plane}
    (hs : v10ColState C r j = .st0)
    (hp : ivP C r j ∉ ch) (hp' : ivP C r (j + 1) ∉ ch)
    (hq : ivQ C r (j - 1) ∉ ch) (hq' : ivQ C r (j + 1) ∉ ch) :
    unitNbs M.X (ivQ C r j) ∩ ch = ∅ := by
  have hc := Finset.card_eq_zero.mp ((v10ColState_st0_iff j).mp hs)
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro u hu
  obtain ⟨hn, hch⟩ := Finset.mem_inter.mp hu
  have hh : u ∈ v10Upper C r j := by
    rw [v10Upper_eq hj]
    refine Finset.mem_sdiff.mpr ⟨hn, ?_⟩
    intro hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact hp hch
    · exact hp' hch
    · exact hq hch
    · exact hq' hch
  rw [hc] at hh
  exact Finset.notMem_empty _ hh

/-- The angular endpoints are extremal for every nonempty upper set, including `st3`. -/
theorem SpanUpperAngles.bounds (hS : CleanStrip C r) {m : ℕ}
    (hend : m + 3 ≤ intLen C r) (A : SpanUpperAngles C r m)
    {u : Plane} (hu : u ∈ apexUpper C r m) {a : ℝ}
    (ha : a ∈ Set.Icc 0 Real.pi)
    (hrep : u = intApex C r (m + 1) + uVec (walkAngle C (deg3Idx C r) (m + 1) + a)) :
    A.aR ≤ a ∧ a ≤ A.aL := by
  classical
  have hc := apexUpper_card_le_three
    (cleanAt_of_cleanStrip hS (by omega : m + 2 ≤ intLen C r))
    (cleanAt_of_cleanStrip hS hend)
  have hp := Finset.card_pos.mpr ⟨u, hu⟩
  have hA := A.strict hS hend
  have hprincipalL : A.aL ∈ Set.Icc 0 Real.pi := ⟨by linarith, hA.2.2.le⟩
  have hprincipalR : A.aR ∈ Set.Icc 0 Real.pi := ⟨hA.1.le, by linarith⟩
  by_cases h1 : (apexUpper C r m).card = 1
  · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1
    have he (x : Plane) (hx : x ∈ apexUpper C r m) : x = v := by simpa [hv] using hx
    have hL := upper_rep_angle_injective ha hprincipalL
      (hrep.symm.trans (((he u hu).trans (he A.l A.hl).symm).trans A.hl_rep))
    have hR := upper_rep_angle_injective ha hprincipalR
      (hrep.symm.trans (((he u hu).trans (he A.s A.hs).symm).trans A.hs_rep))
    exact ⟨hR.symm.le, hL.le⟩
  by_cases h2 : (apexUpper C r m).card = 2
  · exact A.two_bounds hS hend h2 hu ha hrep
  have h3 : (apexUpper C r m).card = 3 := by omega
  have hg := A.gap
  simp only [h3] at hg
  norm_num at hg
  constructor
  · by_contra hh
    have hlt : a < A.aR := not_le.mp hh
    have hne : u ≠ A.s := by
      intro he
      have heq := upper_rep_angle_injective ha hprincipalR (hrep.symm.trans (he.trans A.hs_rep))
      linarith
    have hd := M.hX (apexUpper_mem_X hu) (apexUpper_mem_X A.hs) hne
    rw [hrep, A.hs_rep] at hd
    have hgap := unit_angle_gap hd
    rw [abs_of_neg (by linarith)] at hgap
    linarith [ha.1]
  · by_contra hh
    have hlt : A.aL < a := not_le.mp hh
    have hne : A.l ≠ u := by
      intro he
      have heq := upper_rep_angle_injective hprincipalL ha (A.hl_rep.symm.trans (he.trans hrep))
      linarith
    have hd := M.hX (apexUpper_mem_X A.hl) (apexUpper_mem_X hu) hne
    rw [A.hl_rep, hrep] at hd
    have hgap := unit_angle_gap hd
    rw [abs_of_neg (by linarith)] at hgap
    linarith [ha.2]

/-- A geometric right merge is the rightmost upper slot for every positive state. -/
theorem SpanUpperAngles.right_merge_all (hS : CleanStrip C r) {j : ℕ}
    (hj : 1 ≤ j) (hend : j + 2 ≤ intLen C r) (A : SpanUpperAngles C r (j - 1))
    (ht : MergedAt C r j) : A.s = mergedApex C r j := by
  have ht0 := cleanAt_conc_nonneg (cleanAt_of_cleanStrip hS hend)
  have ht1 := merged_conc_lt_pi_div_three hS hend ht
  have hrep : mergedApex C r j = ivQ C r j +
      uVec (walkAngle C (deg3Idx C r) j + (Real.pi / 3 - intConc C r j)) := by
    obtain ⟨hq, _, ht⟩ := merged_coordinates (C := C) (r := r) j
    rw [ht, hq]
    congr 1
    congr 1
    ring
  have hb := A.bounds hS (by omega) (merged_mem_v10Upper_left hS hj hend ht)
    (show Real.pi / 3 - intConc C r j ∈ Set.Icc 0 Real.pi by constructor <;> linarith [Real.pi_pos])
    (by simpa only [show j - 1 + 1 = j by omega, intApex] using hrep)
  have hlo := A.hR_lo
  simp only [show j - 1 + 1 = j by omega] at hlo
  have he : A.aR = Real.pi / 3 - intConc C r j := le_antisymm hb.1 hlo
  rw [hrep]
  simpa only [show j - 1 + 1 = j by omega, intApex, he] using A.hs_rep

/-- A geometric left merge is the leftmost upper slot for every positive state. -/
theorem SpanUpperAngles.left_merge_all (hS : CleanStrip C r) {j : ℕ}
    (hend : j + 3 ≤ intLen C r) (A : SpanUpperAngles C r j)
    (ht : MergedAt C r j) : A.l = mergedApex C r j := by
  have ht0 := cleanAt_conc_nonneg (cleanAt_of_cleanStrip hS (by omega : j + 2 ≤ intLen C r))
  have ht1 := merged_conc_lt_pi_div_three hS (by omega) ht
  have hb := A.bounds hS hend
    (by simpa only [v10Upper, Nat.add_sub_cancel] using merged_mem_v10Upper_right hS hend ht)
    (show 2 * Real.pi / 3 + intConc C r j ∈ Set.Icc 0 Real.pi by constructor <;> linarith [Real.pi_pos])
    (merged_right_rep j)
  have he : A.aL = 2 * Real.pi / 3 + intConc C r j := le_antisymm A.hL_hi hb.2
  rw [merged_right_rep j]
  simpa only [intApex, he] using A.hl_rep

/-- Neighboring-parent contact is exactly geometric merge membership. -/
theorem upper_adj_next_iff (hS : CleanStrip C r) {j : ℕ} (hj : 1 ≤ j)
    (hend : j + 2 ≤ intLen C r) {u : Plane} (hu : u ∈ v10Upper C r j) :
    dist (ivQ C r (j + 1)) u = 1 ↔ u = mergedApex C r j := by
  constructor
  · intro hd
    have hnb := hu
    rw [v10Upper_eq hj] at hnb
    exact shared_upper_eq_mergedApex C r hS.hT (by omega)
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hnb).1).2 hd
      (upper_ne_p hS hj hend (by omega) hu)
  · intro he
    rw [he]
    exact mergedApex_dist_right C r j

theorem upper_adj_prev_iff (hS : CleanStrip C r) {j : ℕ} (hj : 1 ≤ j)
    (hend : j + 2 ≤ intLen C r) {u : Plane} (hu : u ∈ v10Upper C r j) :
    dist (ivQ C r (j - 1)) u = 1 ↔ u = mergedApex C r (j - 1) := by
  constructor
  · intro hd
    have hnb := hu
    rw [v10Upper_eq hj] at hnb
    apply shared_upper_eq_mergedApex C r hS.hT (by omega) hd
    · simpa only [show j - 1 + 1 = j by omega] using
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hnb).1).2
    · exact upper_ne_p hS hj hend (show j - 1 + 1 ≤ intLen C r by omega) hu
  · intro he
    rw [he]
    exact mergedApex_dist_left C r (j - 1)

/-- All six states obey geometric slot compatibility. -/
theorem merged_has_slots (hS : CleanStrip C r) {j : ℕ} (hj : 1 ≤ j)
    (hend : j + 3 ≤ intLen C r) (ht : MergedAt C r j) :
    (v10ColState C r j).hasR = true ∧ (v10ColState C r (j + 1)).hasL = true := by
  constructor
  · by_cases hc : (v10Upper C r j).card ≤ 2
    · rcases merged_left_state hS hj hend hc ht with hs | hs <;> simp [hs, V10ColState.hasR]
    · have h3 := v10Upper_card_le_three hS hj (by omega)
      have hs := (v10ColState_st3_iff hS hj (by omega)).mpr (by omega)
      simp [hs, V10ColState.hasR]
  · by_cases hc : (v10Upper C r (j + 1)).card ≤ 2
    · rcases merged_right_state hS hend hc ht with hs | hs <;> simp [hs, V10ColState.hasL]
    · have h3 := v10Upper_card_le_three hS (by omega : 1 ≤ j + 1) hend
      have hs := (v10ColState_st3_iff hS (by omega) hend).mpr (by omega)
      simp [hs, V10ColState.hasL]

/-- The incoming merge at column one also occupies a left slot. -/
theorem merged_has_left_slot (hS : CleanStrip C r) {j : ℕ}
    (hend : j + 3 ≤ intLen C r) (ht : MergedAt C r j) :
    (v10ColState C r (j + 1)).hasL = true := by
  by_cases hc : (v10Upper C r (j + 1)).card ≤ 2
  · rcases merged_right_state hS hend hc ht with hs | hs <;> simp [hs, V10ColState.hasL]
  · have h3 := v10Upper_card_le_three hS (by omega : 1 ≤ j + 1) hend
    have hs := (v10ColState_st3_iff hS (by omega) hend).mpr (by omega)
    simp [hs, V10ColState.hasL]

/-- Two occupied slots characterize the multi-upper states. -/
theorem v10_both_slots_card (hS : CleanStrip C r) {j : ℕ} (hj : 1 ≤ j)
    (hend : j + 2 ≤ intLen C r)
    (hL : (v10ColState C r j).hasL = true) (hR : (v10ColState C r j).hasR = true) :
    2 ≤ (v10Upper C r j).card := by
  cases hs : v10ColState C r j <;> simp [hs, V10ColState.hasL, V10ColState.hasR] at hL hR
  · exact ((v10ColState_st2_iff j).mp hs).ge
  · have h3 := (v10ColState_st3_iff hS hj hend).mp hs
    omega

/-- The right slot cannot be shared with the previous parent. -/
theorem SpanUpperAngles.right_not_prev (hS : CleanStrip C r) {j : ℕ}
    (hj : 1 ≤ j) (hend : j + 2 ≤ intLen C r) (A : SpanUpperAngles C r (j - 1))
    (hR : (v10ColState C r j).hasR = true) : dist (ivQ C r (j - 1)) A.s ≠ 1 := by
  intro hd
  have he := (upper_adj_prev_iff hS hj hend A.hs).mp hd
  have ht : MergedAt C r (j - 1) := ⟨he ▸ apexUpper_mem_X A.hs,
    fun hn => upper_ne_p hS hj hend (by omega) A.hs (he.trans hn)⟩
  have hL := merged_has_left_slot hS (by omega : j - 1 + 3 ≤ intLen C r) ht
  simp only [show j - 1 + 1 = j by omega] at hL
  have hne := A.sl_ne hS (by omega) (v10_both_slots_card hS hj hend hL hR)
  exact hne (he.trans (A.left_merge_all hS (by omega) ht).symm)

/-- The left slot cannot be shared with the next parent. -/
theorem SpanUpperAngles.left_not_next (hS : CleanStrip C r) {j : ℕ}
    (hj : 1 ≤ j) (hend : j + 3 ≤ intLen C r) (A : SpanUpperAngles C r (j - 1))
    (hL : (v10ColState C r j).hasL = true) : dist (ivQ C r (j + 1)) A.l ≠ 1 := by
  intro hd
  have he := (upper_adj_next_iff hS hj (by omega) A.hl).mp hd
  have ht : MergedAt C r j := ⟨he ▸ apexUpper_mem_X A.hl,
    fun hn => upper_ne_p hS hj (by omega) (by omega) A.hl (he.trans hn)⟩
  have hR := (merged_has_slots hS hj hend ht).1
  have hne := A.sl_ne hS (by omega) (v10_both_slots_card hS hj (by omega) hL hR)
  exact hne ((A.right_merge_all hS hj (by omega) ht).trans he.symm)

/-- An unmerged upper set has no contact with the neighboring apex. -/
theorem upper_not_next_of_unmerged (hS : CleanStrip C r) {j : ℕ} (hj : 1 ≤ j)
    (hend : j + 2 ≤ intLen C r) (hn : ¬ MergedAt C r j)
    {u : Plane} (hu : u ∈ v10Upper C r j) : dist (ivQ C r (j + 1)) u ≠ 1 := by
  intro hd
  have he := (upper_adj_next_iff hS hj hend hu).mp hd
  exact hn ⟨he ▸ apexUpper_mem_X hu,
    fun he' => upper_ne_p hS hj hend (by omega) hu (he.trans he')⟩

theorem upper_not_prev_of_unmerged (hS : CleanStrip C r) {j : ℕ} (hj : 1 ≤ j)
    (hend : j + 2 ≤ intLen C r) (hn : ¬ MergedAt C r (j - 1))
    {u : Plane} (hu : u ∈ v10Upper C r j) : dist (ivQ C r (j - 1)) u ≠ 1 := by
  intro hd
  have he := (upper_adj_prev_iff hS hj hend hu).mp hd
  exact hn ⟨he ▸ apexUpper_mem_X hu,
    fun he' => upper_ne_p hS hj hend (by omega) hu (he.trans he')⟩

/-- Enlarging the ambient spine preserves every concrete geometric arc. -/
theorem GeomSpineArc.mono {lo n N : ℕ} {aL aR : ℕ → ℝ} {x y : ℕ × Bool} {w : ℤ}
    (h : GeomSpineArc C r lo n aL aR x y w) (hN : n ≤ N) :
    GeomSpineArc C r lo N aL aR x y w := by
  cases h with
  | inside i hi => exact .inside i (hi.trans hN)
  | link i hi => exact .link i (hi.trans hN)
  | bridge i j hij hj => exact .bridge i j hij (hj.trans hN)
  | bang i hi ht hL hR he => exact .bang i (hi.trans hN) ht hL hR he
  | rightEscape i hi hR ht he hn => exact .rightEscape i (hi.trans hN) hR ht he hn
  | leftEscape i hi hL ht he hn => exact .leftEscape i (hi.trans hN) hL ht he hn

theorem GeomSpinePath.mono {lo n N : ℕ} {aL aR : ℕ → ℝ} {x y : ℕ × Bool} {w : ℤ}
    (h : GeomSpinePath C r lo n aL aR x y w) (hN : n ≤ N) :
    GeomSpinePath C r lo N aL aR x y w := by
  induction h with
  | nil x => exact .nil x
  | cons he _ ih => exact .cons (he.mono hN) ih

theorem GeomSpinePath.trans {lo n : ℕ} {aL aR : ℕ → ℝ}
    {x y z : ℕ × Bool} {w v : ℤ}
    (h : GeomSpinePath C r lo n aL aR x y w)
    (h' : GeomSpinePath C r lo n aL aR y z v) :
    GeomSpinePath C r lo n aL aR x z (w + v) := by
  induction h with
  | nil => simpa using h'
  | cons he _ ih => simpa only [add_assoc] using GeomSpinePath.cons he (ih h')

/-- A skipped second `2!!` after a taken `2!!` cannot evade an already saturated budget.
The first macro saves half of its middle concavity, so half of the second sixty-degree
window fits without double counting. -/
theorem saturated_bang_bang_credit (hS : CleanStrip C r) {lo n k : ℕ}
    (hend : lo + n + 5 ≤ intLen C r) {aL aR : ℕ → ℝ}
    (hA : SpineAngles C r lo (n + 2) aL aR)
    (hp : GeomSpinePath C r lo (n + 2) aL aR (0, false) (n, false) ((k : ℤ) - 1))
    (ht : MergedAt C r (lo + n + 1)) (ht' : MergedAt C r (lo + n + 2))
    (hL : v10ColState C r (lo + n + 1) = .st2)
    (hM : v10ColState C r (lo + n + 2) = .st2)
    (hR : v10ColState C r (lo + n + 3) = .st2)
    (he : (mergedExternal C r (lo + n + 1)).card = 3)
    (he' : (mergedExternal C r (lo + n + 2)).card = 3) :
    ConcCredit C r (win C r lo (n + 4)) (((k + 1 : ℕ) : ℝ) * (300 * ddeg)) := by
  obtain ⟨A0, h0L, _⟩ := hA 0 (by omega)
  obtain ⟨A, hnL, _⟩ := hA n (by omega)
  obtain ⟨B, _, hnR⟩ := hA (n + 1) (by omega)
  have hd := hp.drop hS (by omega) hA
  simp only [spinePotential, Bool.false_eq_true, ite_false, spineCurve,
    Finset.sum_range_zero, mul_zero, sub_zero] at hd
  change (((k : ℤ) - 1 : ℤ) : ℝ) * (Real.pi / 3) ≤
    aL 0 - (aL n - 2 * spineCurve C r lo n) at hd
  push_cast at hd
  have hb := v10_two_bang_angle hS (by omega : 1 ≤ lo + n + 1) (by omega) A B ht hL hM he
  rw [hnR, hnL] at hb
  have hlow := B.hR_lo
  have hhigh := A0.hL_hi
  rw [hnR] at hlow
  rw [h0L] at hhigh
  simp only [Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at hlow hhigh
  have hsixty := v10_two_bang_conc hS (by omega : 1 ≤ lo + n + 2) hend ht' hM hR he'
  simp only [Nat.add_assoc] at hsixty
  rw [show lo + (n + 2) - 1 = lo + n + 1 by omega] at hsixty
  have hz := cleanAt_conc_nonneg (cleanAt_of_cleanStrip hS (by omega : lo + 2 ≤ intLen C r))
  have hez := cleanAt_conc_nonneg (cleanAt_of_cleanStrip hS (by omega : lo + n + 3 + 2 ≤ intLen C r))
  have hpi : Real.pi / 3 = 600 * ddeg := pi_div_three_eq_ddeg
  have hbound : (k + 1 : ℝ) * (300 * ddeg) ≤
      intConc C r lo + spineCurve C r lo n + intConc C r (lo + n + 1) +
        intConc C r (lo + n + 2) + intConc C r (lo + n + 3) := by
    have hpi' : Real.pi = 1800 * ddeg := by linarith
    rw [hpi'] at hd hb hhigh hlow
    simp only [Nat.add_assoc] at hb hhigh hlow hsixty hez ⊢
    have hk : (k : ℝ) * (600 * ddeg) ≤ intConc C r lo + 2 * spineCurve C r lo n +
        intConc C r (lo + (n + 1)) + intConc C r (lo + (n + 2)) := by
      nlinarith only [hd, hb, hhigh, hlow]
    nlinarith only [hk, hsixty, hz, hez]
  apply concCredit_window (by omega) (fun i _ hi => cleanAt_of_cleanStrip hS (by omega))
  have hsum : (∑ i ∈ Finset.range (n + 4), intConc C r (lo + i)) =
      intConc C r lo + spineCurve C r lo n + intConc C r (lo + n + 1) +
        intConc C r (lo + n + 2) + intConc C r (lo + n + 3) := by
    rw [show n + 4 = ((n + 1) + 1) + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [spineCurve, Nat.add_zero, Nat.add_assoc]
    ring
  rw [hsum]
  simpa only [Nat.cast_add, Nat.cast_one] using hbound

/-- After a taken right-escape macro, the preceding completed path and the new `2!!`
window are disjoint. This is the other saturation case with a skipped macro. -/
theorem saturated_right_escape_bang_credit (hS : CleanStrip C r) {lo n k : ℕ}
    (hend : lo + n + 6 ≤ intLen C r) {aL aR : ℕ → ℝ}
    (hA : SpineAngles C r lo n aL aR)
    (hp : GeomSpinePath C r lo n aL aR (0, false) (n, true) ((k : ℤ) + 1))
    (ht : MergedAt C r (lo + n + 3))
    (hL : v10ColState C r (lo + n + 3) = .st2)
    (hR : v10ColState C r (lo + n + 4) = .st2)
    (he : (mergedExternal C r (lo + n + 3)).card = 3) :
    ConcCredit C r (win C r lo (n + 5)) (((k + 2 : ℕ) : ℝ) * (300 * ddeg)) := by
  have hc := hp.concCredit hS (by omega) hA
  have hb := v10_two_bang_credit hS (by omega : 1 ≤ lo + n + 3) hend ht hL hR he
  simp only [show lo + n + 3 - 1 = lo + n + 2 by omega] at hb
  have hs := hc.union hb (win_disjoint (by omega))
  have hsub : win C r lo (n + 2) ∪ win C r (lo + n + 2) 3 ⊆ win C r lo (n + 5) :=
    Finset.union_subset (win_subset (by omega) (by omega)) (win_subset (by omega) (by omega))
  have hh := concCredit_enlarge hS hs hsub
  convert hh using 1
  push_cast
  ring

/-- A fixed angular witness determined by the geometric column, when that column has
an upper neighbor. Its default case is never used for an occupied slot. -/
noncomputable def v10ChosenSpan (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (j : ℕ) : Option (SpanUpperAngles C r (j - 1)) := by
  classical
  exact if h : Nonempty (SpanUpperAngles C r (j - 1)) then some (Classical.choice h) else none

noncomputable def v10LeftPoint (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (j : ℕ) : Plane :=
  ((v10ChosenSpan C r j).map SpanUpperAngles.l).getD 0

noncomputable def v10RightPoint (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (j : ℕ) : Plane :=
  ((v10ChosenSpan C r j).map SpanUpperAngles.s).getD 0

noncomputable def v10LeftSlot (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (j : ℕ) : Option Plane :=
  if (v10ColState C r j).hasL then some (v10LeftPoint C r j) else none

noncomputable def v10RightSlot (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (j : ℕ) : Option Plane :=
  if (v10ColState C r j).hasR then some (v10RightPoint C r j) else none

noncomputable def v10SlotSet (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (j : ℕ) : Finset Plane :=
  insOpt (v10LeftSlot C r j) (insOpt (v10RightSlot C r j) ∅)

theorem v10ChosenSpan_exists (hS : CleanStrip C r) {j : ℕ} (hj : 1 ≤ j)
    (hend : j + 2 ≤ intLen C r) (hpos : (v10Upper C r j).Nonempty) :
    ∃ A, v10ChosenSpan C r j = some A := by
  classical
  have h := spanUpperAngles_nonempty
    (cleanAt_of_cleanStrip hS (by omega : j - 1 + 2 ≤ intLen C r))
    (cleanAt_of_cleanStrip hS (by omega : j - 1 + 1 + 2 ≤ intLen C r)) hpos
  exact ⟨Classical.choice h, by simp [v10ChosenSpan, h]⟩

theorem v10_positive_of_slot {j : ℕ}
    (h : (v10ColState C r j).hasL = true ∨ (v10ColState C r j).hasR = true) :
    (v10Upper C r j).Nonempty := by
  apply Finset.card_pos.mp
  by_contra hn
  have hzero : (v10Upper C r j).card = 0 := by omega
  have hs := (v10ColState_st0_iff j).mpr hzero
  rcases h with h | h <;> simp [hs, V10ColState.hasL, V10ColState.hasR] at h

theorem v10LeftSlot_isSome (j : ℕ) : (v10LeftSlot C r j).isSome = (v10ColState C r j).hasL := by
  unfold v10LeftSlot
  split_ifs <;> simp_all

theorem v10RightSlot_isSome (j : ℕ) : (v10RightSlot C r j).isSome = (v10ColState C r j).hasR := by
  unfold v10RightSlot
  split_ifs <;> simp_all

theorem v10LeftSlot_mem (hS : CleanStrip C r) {j : ℕ} (hj : 1 ≤ j)
    (hend : j + 2 ≤ intLen C r) {u : Plane} (hu : v10LeftSlot C r j = some u) :
    u ∈ v10Upper C r j := by
  by_cases hL : (v10ColState C r j).hasL = true
  · obtain ⟨A, hA⟩ := v10ChosenSpan_exists hS hj hend (v10_positive_of_slot (Or.inl hL))
    have he : A.l = u := by simpa [v10LeftSlot, hL, v10LeftPoint, hA] using hu
    exact he ▸ A.hl
  · simp [v10LeftSlot, hL] at hu

theorem v10RightSlot_mem (hS : CleanStrip C r) {j : ℕ} (hj : 1 ≤ j)
    (hend : j + 2 ≤ intLen C r) {u : Plane} (hu : v10RightSlot C r j = some u) :
    u ∈ v10Upper C r j := by
  by_cases hR : (v10ColState C r j).hasR = true
  · obtain ⟨A, hA⟩ := v10ChosenSpan_exists hS hj hend (v10_positive_of_slot (Or.inr hR))
    have he : A.s = u := by simpa [v10RightSlot, hR, v10RightPoint, hA] using hu
    exact he ▸ A.hs
  · simp [v10RightSlot, hR] at hu

theorem v10SlotSet_eq {j : ℕ} {A : SpanUpperAngles C r (j - 1)}
    (hA : v10ChosenSpan C r j = some A) : v10SlotSet C r j = v10ModeledUpper C r j A := by
  classical
  cases hL : (v10ColState C r j).hasL <;> cases hR : (v10ColState C r j).hasR <;>
    simp [v10SlotSet, v10ModeledUpper, v10LeftSlot, v10RightSlot, v10LeftPoint, v10RightPoint, hA, hL, hR, insOpt]

/-- The canonical slots have exactly the required apex external count at every column,
including the empty state, with no angular-witness parameter. -/
theorem v10SlotSet_external_card (hS : CleanStrip C r) {j : ℕ} (hj : 1 ≤ j)
    (hend : j + 2 ≤ intLen C r) :
    (v10Upper C r j \ v10SlotSet C r j).card = (v10ColState C r j).qExt := by
  classical
  by_cases hp : (v10Upper C r j).Nonempty
  · obtain ⟨A, hA⟩ := v10ChosenSpan_exists hS hj hend hp
    rw [v10SlotSet_eq hA]
    exact v10_remaining_upper_card hS hj hend A
  · have he := Finset.not_nonempty_iff_eq_empty.mp hp
    have hs := (v10ColState_st0_iff j).mpr (by rw [he]; rfl)
    simp [he, hs, V10ColState.qExt]

/-- Canonical geometric right slots coincide with actual merges. -/
theorem v10RightSlot_merge (hS : CleanStrip C r) {j : ℕ} (hj : 1 ≤ j)
    (hend : j + 3 ≤ intLen C r) (ht : MergedAt C r j) :
    v10RightSlot C r j = some (mergedApex C r j) := by
  have hs := (merged_has_slots hS hj hend ht).1
  obtain ⟨A, hA⟩ := v10ChosenSpan_exists hS hj (by omega) (v10_positive_of_slot (Or.inr hs))
  simp only [v10RightSlot, hs, ite_true, v10RightPoint, hA, Option.map_some, Option.getD_some]
  exact congrArg some (A.right_merge_all hS hj (by omega) ht)

theorem v10LeftSlot_merge (hS : CleanStrip C r) {j : ℕ}
    (hend : j + 3 ≤ intLen C r) (ht : MergedAt C r j) :
    v10LeftSlot C r (j + 1) = some (mergedApex C r j) := by
  have hs := merged_has_left_slot hS hend ht
  obtain ⟨A, hA⟩ := v10ChosenSpan_exists hS (by omega : 1 ≤ j + 1) hend
    (v10_positive_of_slot (Or.inl hs))
  simp only [v10LeftSlot, hs, ite_true, v10LeftPoint, hA, Option.map_some, Option.getD_some]
  exact congrArg some (A.left_merge_all hS hend ht)

/-- The actual canonical slots, rather than caller-provided angular witnesses, give the
exact charged-apex budget. -/
theorem v10_q_charged (hS : CleanStrip C r) {j : ℕ} (hj : 1 ≤ j)
    (hend : j + 2 ≤ intLen C r) {ch : Finset Plane}
    (hp : ivP C r j ∉ ch) (hp' : ivP C r (j + 1) ∉ ch)
    (hq : ivQ C r (j - 1) ∉ ch) (hq' : ivQ C r (j + 1) ∉ ch)
    (hslots : Disjoint ch (v10SlotSet C r j)) :
    (unitNbs M.X (ivQ C r j) ∩ ch).card ≤ (v10ColState C r j).qExt := by
  classical
  rw [← v10SlotSet_external_card hS hj hend]
  apply Finset.card_le_card
  intro u hu
  obtain ⟨hn, hc⟩ := Finset.mem_inter.mp hu
  refine Finset.mem_sdiff.mpr ⟨?_, fun hs => Finset.disjoint_left.mp hslots hc hs⟩
  rw [v10Upper_eq hj]
  refine Finset.mem_sdiff.mpr ⟨hn, ?_⟩
  intro hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact hp hc
  · exact hp' hc
  · exact hq hc
  · exact hq' hc

theorem v10SlotSet_subset (hS : CleanStrip C r) {j : ℕ} (hj : 1 ≤ j)
    (hend : j + 2 ≤ intLen C r) : v10SlotSet C r j ⊆ v10Upper C r j := by
  intro u hu
  rcases mt_mem_insOpt.mp hu with hl | hr
  · exact v10LeftSlot_mem hS hj hend hl
  · rcases mt_mem_insOpt.mp hr with hr | he
    · exact v10RightSlot_mem hS hj hend hr
    · exact False.elim (Finset.notMem_empty _ he)

/-- A zero external count means that the canonical slots exhaust the upper set. -/
theorem v10Upper_subset_slots (hS : CleanStrip C r) {j : ℕ} (hj : 1 ≤ j)
    (hend : j + 2 ≤ intLen C r) (hq : (v10ColState C r j).qExt = 0) :
    v10Upper C r j ⊆ v10SlotSet C r j := by
  have hc := v10SlotSet_external_card hS hj hend
  rw [hq, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hc
  exact hc

/-- Slot freshness suffices for the general three-neighbor merged budget, even when
one of the two columns has its extra middle neighbor already charged. -/
theorem v10_merged_charged_three (hS : CleanStrip C r) {m : ℕ} (hm : 1 ≤ m)
    (hend : m + 3 ≤ intLen C r) (ht : MergedAt C r m) (hreal : hReal C r ≤ 3)
    {ch : Finset Plane} (hL : Disjoint ch (v10SlotSet C r m))
    (hR : Disjoint ch (v10SlotSet C r (m + 1)))
    (hqL : ivQ C r m ∉ ch) (hqR : ivQ C r (m + 1) ∉ ch) :
    (unitNbs M.X (mergedApex C r m) ∩ ch).card ≤ 3 := by
  apply merged_charged_le_three hS hm hend ht hreal hqL hqR
  · intro hs u hu hc
    have hsub := v10Upper_subset_slots hS hm (by omega) (by simp [hs, V10ColState.qExt])
    exact Finset.disjoint_left.mp hL hc (hsub hu)
  · intro hs u hu hc
    have hsub := v10Upper_subset_slots hS (by omega : 1 ≤ m + 1) hend (by simp [hs, V10ColState.qExt])
    exact Finset.disjoint_left.mp hR hc (hsub hu)

/-- Away from `st3`, fresh slots and the two fresh parents exclude the entire modeled
support of a geometric merge. -/
theorem v10_mergedSupport_disjoint (hS : CleanStrip C r) {m : ℕ} (hm : 1 ≤ m)
    (hend : m + 3 ≤ intLen C r) (ht : MergedAt C r m)
    (h3L : v10ColState C r m ≠ .st3) (h3R : v10ColState C r (m + 1) ≠ .st3)
    {ch : Finset Plane} (hL : Disjoint ch (v10SlotSet C r m))
    (hR : Disjoint ch (v10SlotSet C r (m + 1)))
    (hqL : ivQ C r m ∉ ch) (hqR : ivQ C r (m + 1) ∉ ch) :
    Disjoint ch (mergedSupport C r m) := by
  obtain ⟨hslotL, hslotR⟩ := merged_has_slots hS hm hend ht
  have heL : (v10ColState C r m).qExt = 0 := by
    cases hs : v10ColState C r m <;> simp_all [V10ColState.hasR, V10ColState.qExt]
  have heR : (v10ColState C r (m + 1)).qExt = 0 := by
    cases hs : v10ColState C r (m + 1) <;> simp_all [V10ColState.hasL, V10ColState.qExt]
  have hsubL := v10Upper_subset_slots hS hm (by omega) heL
  have hsubR := v10Upper_subset_slots hS (by omega : 1 ≤ m + 1) hend heR
  apply Finset.disjoint_left.mpr
  intro u hc hu
  simp only [mergedSupport, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with ((he | he) | hu) | hu
  · exact hqL (he ▸ hc)
  · exact hqR (he ▸ hc)
  · exact Finset.disjoint_left.mp hL hc (hsubL hu)
  · exact Finset.disjoint_left.mp hR hc (hsubR hu)

/-- The old right flank in `2-1R-2` is outside the current modeled merge support. -/
theorem upper_before_right_singleton_not_support (hS : CleanStrip C r) {j : ℕ}
    (hj : 1 ≤ j) (hend : j + 4 ≤ intLen C r)
    (hs : v10ColState C r (j + 1) = .st1R) {u : Plane} (hu : u ∈ v10Upper C r j) :
    u ∉ mergedSupport C r (j + 1) := by
  intro hv
  simp only [mergedSupport, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with ((he | he) | hv) | hv
  · exact upper_ne_q hS hj (by omega) (by omega) hu he
  · exact upper_ne_q hS hj (by omega) (by omega) hu he
  · have he := v10Upper_shared_eq hS hj (by omega) hu hv
    have hn := ((v10ColState_st1R_iff _).mp hs).2.1
    simp only [Nat.add_sub_cancel] at hn
    exact hn (he ▸ hv)
  · exact Finset.disjoint_left.mp (upper_disjoint_of_gap hS hj (by omega) hend) hu hv

/-- The future left flank in `2-1L-2/3` is outside the current modeled merge support. -/
theorem upper_after_left_singleton_not_support (hS : CleanStrip C r) {j : ℕ}
    (hj : 1 ≤ j) (hend : j + 4 ≤ intLen C r)
    (hs : v10ColState C r (j + 1) = .st1L) {u : Plane}
    (hu : u ∈ v10Upper C r (j + 2)) : u ∉ mergedSupport C r j := by
  intro hv
  simp only [mergedSupport, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with ((he | he) | hv) | hv
  · exact upper_ne_q hS (by omega) hend (by omega) hu he
  · exact upper_ne_q hS (by omega) hend (by omega) hu he
  · exact Finset.disjoint_left.mp (upper_disjoint_of_gap hS hj (by omega) hend) hv hu
  · have hcard := ((v10ColState_st1L_iff _).mp hs).1
    have hm := ((v10ColState_st1L_iff _).mp hs).2
    simp only [Nat.add_sub_cancel] at hm
    have he := Finset.card_le_one.mp hcard.le u hv _ hm
    have ht := merged_of_st1L (by omega : 1 ≤ j + 1) hs
    simp only [Nat.add_sub_cancel] at ht
    have hn := (merged_far_q hS (i := j + 2) (by omega) (by omega) ht).1
    rw [v10Upper_eq (by omega)] at hu
    apply hn
    rw [dist_comm, ← he]
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).2

/-- Geometry chooses the physical merged budget and the two optional interactions.
Metadata such as age and the composable-path cursor remains in `FrozenBranch`. -/
structure V10Route where
  budget : FrozenBudget
  uS : Bool := false
  uR : Bool := false
  closeNow : Bool := false
  deriving DecidableEq, Repr

noncomputable def v10RouteAt (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (m : ℕ) : V10Route := by
  classical
  exact if MergedAt C r m then
    if v10ColState C r m = .st2 ∧ v10ColState C r (m + 1) = .st2 then
      ⟨if (mergedExternal C r m).card ≤ 2 then .two else .three, false, false, false⟩
    else if v10ColState C r m = .st1R ∧ v10ColState C r (m + 1) = .st2 ∧
        v10ColState C r (m - 1) = .st2 then
      let star := decide ((mergedExternal C r m).card ≤ 2 ∨
        dist (mergedApex C r m) (v10RightPoint C r (m - 1)) = 1)
      ⟨if star then .two else .three, star, false, false⟩
    else if v10ColState C r m = .st2 ∧ v10ColState C r (m + 1) = .st1L ∧
        frozenMulti (v10ColState C r (m + 2)) = true then
      let star := decide ((mergedExternal C r m).card ≤ 2 ∨
        dist (mergedApex C r m) (v10LeftPoint C r (m + 2)) = 1)
      ⟨if star then .two else .three, false, star, false⟩
    else ⟨.three, false, false, (v10ColState C r (m + 1)).is3⟩
  else ⟨.absent, false, false, false⟩

theorem v10RouteAt_exists_iff (m : ℕ) : (v10RouteAt C r m).budget.exists = true ↔ MergedAt C r m := by
  classical
  unfold v10RouteAt
  split_ifs <;> simp_all [FrozenBudget.exists] <;> split_ifs <;> rfl

theorem v10RouteAt_budget_range (m : ℕ) :
    (v10RouteAt C r m).budget.value = 0 ∨ (v10RouteAt C r m).budget.value = 2 ∨
      (v10RouteAt C r m).budget.value = 3 := frozenBudget_range _

/-- A selected canonical point belongs to its actual upper set. -/
theorem v10RightPoint_mem (hS : CleanStrip C r) {j : ℕ} (hj : 1 ≤ j)
    (hend : j + 2 ≤ intLen C r) (hR : (v10ColState C r j).hasR = true) :
    v10RightPoint C r j ∈ v10Upper C r j :=
  v10RightSlot_mem hS hj hend (by simp [v10RightSlot, hR])

theorem v10LeftPoint_mem (hS : CleanStrip C r) {j : ℕ} (hj : 1 ≤ j)
    (hend : j + 2 ≤ intLen C r) (hL : (v10ColState C r j).hasL = true) :
    v10LeftPoint C r j ∈ v10Upper C r j :=
  v10LeftSlot_mem hS hj hend (by simp [v10LeftSlot, hL])

/-- Every occupied interaction flag has a two-neighbor budget. -/
theorem v10RouteAt_star_budget (m : ℕ) :
    ((v10RouteAt C r m).uS = true ∨ (v10RouteAt C r m).uR = true) →
      (v10RouteAt C r m).budget = .two := by
  classical
  unfold v10RouteAt
  split_ifs <;> simp_all

theorem v10RouteAt_right_star {m : ℕ} (h : (v10RouteAt C r m).uS = true) :
    MergedAt C r m ∧ v10ColState C r m = .st1R ∧
      v10ColState C r (m + 1) = .st2 ∧ v10ColState C r (m - 1) = .st2 ∧
      ((mergedExternal C r m).card ≤ 2 ∨
        dist (mergedApex C r m) (v10RightPoint C r (m - 1)) = 1) := by
  classical
  unfold v10RouteAt at h
  split_ifs at h
  simp_all

theorem v10RouteAt_left_star {m : ℕ} (h : (v10RouteAt C r m).uR = true) :
    MergedAt C r m ∧ v10ColState C r m = .st2 ∧
      v10ColState C r (m + 1) = .st1L ∧ frozenMulti (v10ColState C r (m + 2)) = true ∧
      ((mergedExternal C r m).card ≤ 2 ∨
        dist (mergedApex C r m) (v10LeftPoint C r (m + 2)) = 1) := by
  classical
  unfold v10RouteAt at h
  split_ifs at h
  simp_all

/-- The route chosen from geometry has the promised charged external bound. Old and
lookahead flanks are required fresh only when the corresponding interaction is selected. -/
theorem v10RouteAt_charged (hS : CleanStrip C r) {m : ℕ} (hm : 1 ≤ m)
    (hend : m + 4 ≤ intLen C r) (hreal : hReal C r ≤ 3) (ht : MergedAt C r m)
    {ch : Finset Plane} (hL : Disjoint ch (v10SlotSet C r m))
    (hR : Disjoint ch (v10SlotSet C r (m + 1)))
    (hqL : ivQ C r m ∉ ch) (hqR : ivQ C r (m + 1) ∉ ch)
    (hSfresh : (v10RouteAt C r m).uS = true → v10RightPoint C r (m - 1) ∉ ch)
    (hRfresh : (v10RouteAt C r m).uR = true → v10LeftPoint C r (m + 2) ∉ ch) :
    (unitNbs M.X (mergedApex C r m) ∩ ch).card ≤ (v10RouteAt C r m).budget.value := by
  classical
  have hthree := v10_merged_charged_three hS hm (by omega) ht hreal hL hR hqL hqR
  by_cases hSS : v10ColState C r m = .st2 ∧ v10ColState C r (m + 1) = .st2
  · have hd := v10_mergedSupport_disjoint hS hm (by omega) ht
      (by simp [hSS.1]) (by simp [hSS.2]) hL hR hqL hqR
    by_cases hsmall : (mergedExternal C r m).card ≤ 2
    · simp only [v10RouteAt, ht, hSS, hsmall, ite_true, FrozenBudget.value]
      exact merged_charged_le_two_of_route hS hm (by omega) ht hd (Or.inl hsmall)
    · simpa [v10RouteAt, ht, hSS, hsmall, FrozenBudget.value] using hthree
  by_cases hRS : v10ColState C r m = .st1R ∧ v10ColState C r (m + 1) = .st2 ∧
      v10ColState C r (m - 1) = .st2
  · have hd := v10_mergedSupport_disjoint hS hm (by omega) ht
      (by simp [hRS.1]) (by simp [hRS.2.1]) hL hR hqL hqR
    by_cases hstar : (mergedExternal C r m).card ≤ 2 ∨
        dist (mergedApex C r m) (v10RightPoint C r (m - 1)) = 1
    · have hflag : (v10RouteAt C r m).uS = true := by simp [v10RouteAt, ht, hRS, hstar]
      simp only [v10RouteAt, ht, hRS, hstar, decide_true, ite_true, FrozenBudget.value]
      apply merged_charged_le_two_of_route hS hm (by omega) ht hd
      rcases hstar with hs | ha
      · exact Or.inl hs
      · have hm2 : 2 ≤ m := by
          by_contra hn
          have he : m = 1 := by omega
          have hc0 := (v10ColState_st2_iff _).mp hRS.2.2
          have hc1 := ((v10ColState_st1R_iff _).mp hRS.1).1
          simp only [v10Upper, he, Nat.sub_self, Nat.zero_sub] at hc0 hc1
          omega
        have hu := v10RightPoint_mem hS (by omega : 1 ≤ m - 1) (by omega)
          (by simp [hRS.2.2, V10ColState.hasR])
        have hn := upper_before_right_singleton_not_support hS (by omega : 1 ≤ m - 1)
          (by omega) (by simpa only [show m - 1 + 1 = m by omega] using hRS.1) hu
        simp only [show m - 1 + 1 = m by omega] at hn
        exact Or.inr ⟨_, Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨apexUpper_mem_X hu, ha⟩, hn⟩, hSfresh hflag⟩
    · simpa [v10RouteAt, ht, hSS, hRS, hstar, FrozenBudget.value] using hthree
  by_cases hSL : v10ColState C r m = .st2 ∧ v10ColState C r (m + 1) = .st1L ∧
      frozenMulti (v10ColState C r (m + 2)) = true
  · have hd := v10_mergedSupport_disjoint hS hm (by omega) ht
      (by simp [hSL.1]) (by simp [hSL.2.1]) hL hR hqL hqR
    by_cases hstar : (mergedExternal C r m).card ≤ 2 ∨
        dist (mergedApex C r m) (v10LeftPoint C r (m + 2)) = 1
    · have hflag : (v10RouteAt C r m).uR = true := by simp [v10RouteAt, ht, hSL, hstar]
      simp only [v10RouteAt, ht, hSL, hstar, decide_true, ite_true, FrozenBudget.value]
      apply merged_charged_le_two_of_route hS hm (by omega) ht hd
      rcases hstar with hs | ha
      · exact Or.inl hs
      · have hh : (v10ColState C r (m + 2)).hasL = true := by
          have hs := hSL.2.2
          simp only [frozenMulti, decide_eq_true_eq] at hs
          rcases hs with hs | hs <;> simp [hs, V10ColState.hasL]
        have hu := v10LeftPoint_mem hS (by omega : 1 ≤ m + 2) hend hh
        have hn := upper_after_left_singleton_not_support hS hm hend hSL.2.1 hu
        exact Or.inr ⟨_, Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨apexUpper_mem_X hu, ha⟩, hn⟩, hRfresh hflag⟩
    · simpa [v10RouteAt, ht, hSS, hRS, hSL, hstar, FrozenBudget.value] using hthree
  · simpa [v10RouteAt, ht, hSS, hRS, hSL, FrozenBudget.value] using hthree

def FrozenBranch.route (b : FrozenBranch) : V10Route :=
  ⟨b.budget, b.uS, b.uR, b.closeNow⟩

/-- Physical route choices, separated from age, defect and flank metadata. -/
def frozenRouteChoices (s : FrozenState) (c : V10ColState) : List V10Route :=
  let no : V10Route := ⟨.absent, false, false, false⟩
  let three : V10Route := ⟨.three, false, false, false⟩
  if c = .st0 then [no]
  else if c = .st3 then
    if s.prev.hasR then [⟨.three, false, false, true⟩, no] else [no]
  else if s.prev = .st3 then
    if c.hasL then [three, no] else [no]
  else if s.prev = .st2 ∧ c = .st2 then [⟨.two, false, false, false⟩, no, three]
  else if s.prev = .st1R ∧ c = .st2 then
    if s.prevPrev = .st2 then [⟨.two, true, false, false⟩, three] else [three]
  else if s.prev = .st2 ∧ c = .st1L then [⟨.two, false, true, false⟩, three]
  else if s.prev = .st1R ∧ c = .st1L then [three]
  else [no]

/-- A pending one-external chain can only be recorded at a one-external column. -/
def FrozenState.OneXValid (s : FrozenState) : Prop :=
  0 < s.inOneX.val → s.prev = .st1X

theorem frozenTransition_oneXValid {cap k : ℕ} {s s' : FrozenState}
    {c : V10ColState} {b : FrozenBranch}
    (h : (b, s') ∈ frozenTransitions cap s k c) : s'.OneXValid := by
  intro hx
  rw [(frozenTransition_iff.mp h).2.2.2, frozenNormalize_inOneX] at hx
  rw [frozenTransition_prev h]
  by_contra hn
  simp [frozenAdvance, frozenNextOneX, hn] at hx

theorem FrozenTrace.oneXValid {cap L : ℕ} {cols : ℕ → V10ColState}
    {states : ℕ → FrozenState} {branches : ℕ → FrozenBranch}
    (h : FrozenTrace cap cols states branches L) {i : ℕ} (hi : i ≤ L) :
    (states i).OneXValid := by
  cases i with
  | zero => rw [h.initial]; simp [FrozenState.OneXValid, frozenInit]
  | succ i => exact frozenTransition_oneXValid (h.step i (by omega))

theorem frozenEntry_two_zero (s : FrozenState) (k : ℕ) (hx : s.OneXValid)
    (hs : s.prev = .st2 ∨ s.prev = .st1R) : (frozenEntry s k .st2).add = 0 := by
  have hzero : s.inOneX.val = 0 := by
    by_contra hn
    have hh := hx (by omega)
    rcases hs with hs | hs <;> simp_all
  rcases hs with hs | hs <;> simp [frozenEntry, hs, hzero]

set_option maxHeartbeats 1600000 in
/-- Erasing metadata from the frozen branches produces exactly the physical route list. -/
theorem frozenBranches_routes (s : FrozenState) (k : ℕ) (c : V10ColState)
    (hx : s.OneXValid) : (frozenBranches s k c).map FrozenBranch.route = frozenRouteChoices s c := by
  have he : c = .st2 → s.prev = .st2 ∨ s.prev = .st1R → (frozenEntry s k c).add = 0 := by
    rintro rfl hs
    exact frozenEntry_two_zero s k hx hs
  unfold frozenBranches frozenRouteChoices
  split_ifs <;> simp_all [FrozenBranch.route]

/-- Any physical route has a full frozen branch carrying the prescribed metadata. -/
theorem exists_frozenBranch_route (s : FrozenState) (k : ℕ) (c : V10ColState)
    (hx : s.OneXValid) {v : V10Route} (hv : v ∈ frozenRouteChoices s c) :
    ∃ b ∈ frozenBranches s k c, b.route = v := by
  rw [← frozenBranches_routes s k c hx] at hv
  exact List.mem_map.mp hv

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
/-- Actual geometry selects an allowed physical route before imposing the global budget.
The backward state alignment is needed only by the `2-1R-2` interaction. -/
theorem v10RouteAt_mem_choices (hS : CleanStrip C r) {m : ℕ} (hm : 1 ≤ m)
    (hend : m + 3 ≤ intLen C r) (s : FrozenState)
    (hprev : s.prev = v10ColState C r m)
    (hback : s.prev = .st1R → (s.prevPrev = .st2 ↔ v10ColState C r (m - 1) = .st2)) :
    v10RouteAt C r m ∈ frozenRouteChoices s (v10ColState C r (m + 1)) := by
  classical
  have hslots : MergedAt C r m →
      s.prev.hasR = true ∧ (v10ColState C r (m + 1)).hasL = true := by
    intro ht
    simpa only [hprev] using merged_has_slots hS hm hend ht
  have hleft : v10ColState C r (m + 1) = .st1L → MergedAt C r m := by
    intro hs
    simpa only [Nat.add_sub_cancel] using merged_of_st1L (by omega) hs
  have hright : s.prev = .st1R → MergedAt C r m := by
    intro hs
    exact merged_of_st1R hm (hprev.symm.trans hs)
  simp only [v10RouteAt, ← hprev, frozenRouteChoices]
  clear hprev hS hm hend
  cases hsp : s.prev <;> cases hsc : v10ColState C r (m + 1)
  all_goals simp only [hsp, hsc, V10ColState.hasR, V10ColState.hasL, V10ColState.is3,
    Bool.false_eq_true, and_false, false_and, and_true, true_and,
    ite_true, ite_false, reduceCtorEq] at hslots hleft hright hback ⊢
  all_goals split_ifs <;> simp_all

theorem frozenAdvance_oneXValid (s : FrozenState) (k : ℕ) (c : V10ColState) (b : FrozenBranch) :
    (frozenAdvance s k c b).OneXValid := by
  intro hx
  change c = .st1X
  by_contra hn
  simp [frozenAdvance, frozenNextOneX, hn] at hx

theorem frozenBranch_reqNext {s : FrozenState} {k : ℕ} {c : V10ColState} {b : FrozenBranch}
    (hb : b ∈ frozenBranches s k c) : b.reqNext = b.uR := by
  unfold frozenBranches at hb
  dsimp only at hb
  split_ifs at hb <;> simp_all <;> aesop

/-- Deterministic branch selection from geometry. The fallback is irrelevant wherever
`v10BranchAt_spec` applies; no budget or path witness is used to select the branch. -/
noncomputable def v10BranchAt (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (m : ℕ) (s : FrozenState) : FrozenBranch := by
  classical
  exact if h : ∃ b ∈ frozenBranches s (m + 1) (v10ColState C r (m + 1)),
      b.route = v10RouteAt C r m then Classical.choose h
    else { budget := .absent, addTele := 0, age := 0, busy := true }

theorem v10BranchAt_spec (hS : CleanStrip C r) {m : ℕ} (hm : 1 ≤ m)
    (hend : m + 3 ≤ intLen C r) (s : FrozenState) (hx : s.OneXValid)
    (hprev : s.prev = v10ColState C r m)
    (hback : s.prev = .st1R → (s.prevPrev = .st2 ↔ v10ColState C r (m - 1) = .st2)) :
    v10BranchAt C r m s ∈ frozenBranches s (m + 1) (v10ColState C r (m + 1)) ∧
      (v10BranchAt C r m s).route = v10RouteAt C r m := by
  have he := exists_frozenBranch_route s (m + 1) _ hx
    (v10RouteAt_mem_choices hS hm hend s hprev hback)
  simpa only [v10BranchAt, dite_eq_left he] using Classical.choose_spec he

/-- The unsaturated geometric control trajectory. Real-defect bounds and finite-table
normalization are proved separately from this unconditional branch construction. -/
noncomputable def v10RawState (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : ℕ → FrozenState
  | 0 => frozenInit (v10ColState C r 1)
  | n + 1 => frozenAdvance (v10RawState C r n) (n + 2) (v10ColState C r (n + 2))
      (v10BranchAt C r (n + 1) (v10RawState C r n))

noncomputable def v10RawBranch (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (n : ℕ) : FrozenBranch := v10BranchAt C r (n + 1) (v10RawState C r n)

theorem v10RawState_prev (n : ℕ) : (v10RawState C r n).prev = v10ColState C r (n + 1) := by
  cases n <;> rfl

theorem v10RawState_prevPrev (n : ℕ) :
    (v10RawState C r (n + 1)).prevPrev = v10ColState C r (n + 1) := v10RawState_prev n

theorem v10RawState_oneXValid (n : ℕ) : (v10RawState C r n).OneXValid := by
  cases n with
  | zero => simp [v10RawState, frozenInit, FrozenState.OneXValid]
  | succ n => exact frozenAdvance_oneXValid _ _ _ _

/-- The sentinel before column one cannot trigger the old-right-flank star case. -/
theorem v10RawState_back (n : ℕ) :
    (v10RawState C r n).prev = .st1R →
      ((v10RawState C r n).prevPrev = .st2 ↔ v10ColState C r (n + 1 - 1) = .st2) := by
  intro hs
  cases n with
  | zero =>
    have h1 := ((v10ColState_st1R_iff 1).mp ((v10RawState_prev 0).symm.trans hs)).1
    have hn : v10ColState C r 0 ≠ .st2 := by
      intro h0
      have h2 := (v10ColState_st2_iff 0).mp h0
      change (apexUpper C r 0).card = 1 at h1
      change (apexUpper C r 0).card = 2 at h2
      omega
    simp [v10RawState, frozenInit, hn]
  | succ n =>
    rw [v10RawState_prevPrev]
    simp

/-- Every step of the raw trajectory is a genuine frozen branch with the actual physical
route, without assuming a real-defect budget. -/
theorem v10RawBranch_spec (hS : CleanStrip C r) {n : ℕ} (hend : n + 4 ≤ intLen C r) :
    v10RawBranch C r n ∈ frozenBranches (v10RawState C r n) (n + 2) (v10ColState C r (n + 2)) ∧
      (v10RawBranch C r n).route = v10RouteAt C r (n + 1) :=
  v10BranchAt_spec hS (by omega) hend _ (v10RawState_oneXValid n)
    (v10RawState_prev n) (v10RawState_back n)

/-- Lookahead requests in the raw trace are fulfilled by the next geometric column. -/
theorem v10RawState_reqNext (hS : CleanStrip C r) {n : ℕ} (hend : n + 4 ≤ intLen C r)
    (hr : (v10RawState C r n).reqNext = true) : frozenMulti (v10ColState C r (n + 2)) = true := by
  cases n with
  | zero => simp [v10RawState, frozenInit] at hr
  | succ n =>
    have hb := v10RawBranch_spec hS (by omega : n + 4 ≤ intLen C r)
    change (v10RawBranch C r n).reqNext = true at hr
    have hu : (v10RouteAt C r (n + 1)).uR = true := by
      rw [← hb.2]
      change (v10RawBranch C r n).uR = true
      rwa [← frozenBranch_reqNext hb.1]
    have hh := (v10RouteAt_left_star hu).2.2.2.1
    simpa only [Nat.add_assoc, Nat.reduceAdd] using hh

/-- The geometrically constructed raw trace also satisfies the singleton and lookahead
compatibility tests. Its only remaining admission test is the numerical defect bound. -/
theorem v10RawState_compatible (hS : CleanStrip C r) {n : ℕ} (hend : n + 4 ≤ intLen C r) :
    frozenCompatible (v10RawState C r n) (v10ColState C r (n + 2)) = true := by
  have hleft : v10ColState C r (n + 2) = .st1L → (v10RawState C r n).prev.hasR = true := by
    intro hc
    have ht := merged_of_st1L (by omega : 1 ≤ n + 2) hc
    simp only [show n + 2 - 1 = n + 1 by omega] at ht
    rw [v10RawState_prev]
    exact (merged_has_slots hS (by omega) hend ht).1
  have hright : (v10RawState C r n).prev = .st1R → (v10ColState C r (n + 2)).hasL = true := by
    intro hc
    have ht := merged_of_st1R (by omega : 1 ≤ n + 1) ((v10RawState_prev n).symm.trans hc)
    exact (merged_has_slots hS (by omega) hend ht).2
  have hreq := v10RawState_reqNext hS hend
  unfold frozenCompatible
  by_cases hL : v10ColState C r (n + 2) = .st1L <;>
    by_cases hR : (v10RawState C r n).prev = .st1R <;>
    cases hr : (v10RawState C r n).reqNext <;> simp_all

/-- Oracle-free raw branch construction on every clean strip. No budget cutoff or
normalized trace is claimed by this theorem. -/
theorem v10_exact_raw_trace (hS : CleanStrip C r) {L : ℕ} (hend : L + 3 ≤ intLen C r) :
    v10RawState C r 0 = frozenInit (v10ColState C r 1) ∧
      ∀ n < L,
        v10RawBranch C r n ∈ frozenBranches (v10RawState C r n) (n + 2) (v10ColState C r (n + 2)) ∧
        (v10RawBranch C r n).route = v10RouteAt C r (n + 1) ∧
        frozenCompatible (v10RawState C r n) (v10ColState C r (n + 2)) = true ∧
        v10RawState C r (n + 1) = frozenAdvance (v10RawState C r n) (n + 2)
          (v10ColState C r (n + 2)) (v10RawBranch C r n) := by
  refine ⟨rfl, fun n hn => ?_⟩
  have he := v10RawBranch_spec hS (by omega : n + 4 ≤ intLen C r)
  exact ⟨he.1, he.2, v10RawState_compatible hS (by omega), rfl⟩

theorem GeomSpineArc.forward {lo n : ℕ} {aL aR : ℕ → ℝ} {x y : ℕ × Bool} {w : ℤ}
    (h : GeomSpineArc C r lo n aL aR x y w) : x.1 ≤ y.1 := by
  cases h <;> simp_all
  omega

theorem GeomSpineArc.restrict {lo n N : ℕ} {aL aR : ℕ → ℝ} {x y : ℕ × Bool} {w : ℤ}
    (h : GeomSpineArc C r lo n aL aR x y w) (hN : y.1 ≤ N) :
    GeomSpineArc C r lo N aL aR x y w := by
  cases h with
  | inside i _ => exact .inside i hN
  | link i _ => exact .link i hN
  | bridge i j hij _ => exact .bridge i j hij hN
  | bang i _ ht hL hR he => exact .bang i hN ht hL hR he
  | rightEscape i _ hR ht he hn => exact .rightEscape i hN hR ht he hn
  | leftEscape i _ hL ht he hn => exact .leftEscape i hN hL ht he hn

theorem GeomSpinePath.forward {lo n : ℕ} {aL aR : ℕ → ℝ} {x y : ℕ × Bool} {w : ℤ}
    (h : GeomSpinePath C r lo n aL aR x y w) : x.1 ≤ y.1 := by
  induction h with
  | nil => exact le_rfl
  | cons he _ ih => exact he.forward.trans ih

/-- A completed prefix path can be evaluated on its own concavity support, independently
of any empty columns or future components beyond its endpoint. -/
theorem GeomSpinePath.restrict {lo n N : ℕ} {aL aR : ℕ → ℝ} {x y : ℕ × Bool} {w : ℤ}
    (h : GeomSpinePath C r lo n aL aR x y w) (hN : y.1 ≤ N) :
    GeomSpinePath C r lo N aL aR x y w := by
  induction h with
  | nil x => exact .nil x
  | cons he ht ih => exact .cons (he.restrict (ht.forward.trans hN)) (ih hN)

theorem GeomSpinePath.appendArc {lo n : ℕ} {aL aR : ℕ → ℝ}
    {x y z : ℕ × Bool} {w v : ℤ} (h : GeomSpinePath C r lo n aL aR x y w)
    (he : GeomSpineArc C r lo n aL aR y z v) :
    GeomSpinePath C r lo n aL aR x z (w + v) := by
  simpa only [add_zero] using h.trans (GeomSpinePath.cons he (GeomSpinePath.nil z))

/-- A completed credit survives any subsequent non-counting columns: the endpoint bridge
spends the one unit restored by the next multi-upper column. -/
theorem GeomSpinePath.carry {lo n i j : ℕ} {aL aR : ℕ → ℝ} {k : ℤ}
    (h : GeomSpinePath C r lo n aL aR (0, false) (i, true) (k + 1))
    (hij : i < j) (hj : j ≤ n) :
    GeomSpinePath C r lo n aL aR (0, false) (j, false) k := by
  simpa only [add_neg_cancel_right] using h.appendArc (.bridge i j hij hj)

theorem GeomSpinePath.inside_two {lo n j : ℕ} {aL aR : ℕ → ℝ} {k : ℤ}
    (h : GeomSpinePath C r lo n aL aR (0, false) (j, false) k) (hj : j ≤ n)
    (hs : v10ColState C r (lo + j + 1) = .st2) :
    GeomSpinePath C r lo n aL aR (0, false) (j, true) (k + 1) := by
  have hc : (apexUpper C r (lo + j)).card = 2 := by
    simpa only [v10Upper, Nat.add_sub_cancel] using (v10ColState_st2_iff (lo + j + 1)).mp hs
  simpa only [hc, Nat.reduceSub, Nat.cast_one] using h.appendArc (.inside j hj)

theorem GeomSpinePath.inside_three (hS : CleanStrip C r) {lo n j : ℕ} {aL aR : ℕ → ℝ} {k : ℤ}
    (h : GeomSpinePath C r lo n aL aR (0, false) (j, false) k) (hj : j ≤ n)
    (hend : lo + j + 3 ≤ intLen C r) (hs : v10ColState C r (lo + j + 1) = .st3) :
    GeomSpinePath C r lo n aL aR (0, false) (j, true) (k + 2) := by
  have hc : (apexUpper C r (lo + j)).card = 3 :=
    (v10ColState_st3_iff hS (by omega) hend).mp hs
  simpa only [hc, Nat.reduceSub, Nat.cast_ofNat] using h.appendArc (.inside j hj)

theorem GeomSpinePath.unmerged {lo n j : ℕ} {aL aR : ℕ → ℝ} {k : ℤ}
    (h : GeomSpinePath C r lo n aL aR (0, false) (j, true) k) (hj : j + 1 ≤ n)
    (hn : ¬ MergedAt C r (lo + j + 1)) :
    GeomSpinePath C r lo n aL aR (0, false) (j + 1, false) k := by
  simpa only [hn, ite_false, add_zero] using h.appendArc (.link j hj)

theorem GeomSpinePath.inside_oneX {lo n j : ℕ} {aL aR : ℕ → ℝ} {k : ℤ}
    (h : GeomSpinePath C r lo n aL aR (0, false) (j, false) k) (hj : j ≤ n)
    (hs : v10ColState C r (lo + j + 1) = .st1X) :
    GeomSpinePath C r lo n aL aR (0, false) (j, true) k := by
  have hc : (apexUpper C r (lo + j)).card = 1 := ((v10ColState_st1X_iff _).mp hs).1
  simpa only [hc, Nat.sub_self, Nat.cast_zero, add_zero] using h.appendArc (.inside j hj)

noncomputable def v10AngleL (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (lo i : ℕ) : ℝ :=
  ((v10ChosenSpan C r (lo + i + 1)).map SpanUpperAngles.aL).getD 0

noncomputable def v10AngleR (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (lo i : ℕ) : ℝ :=
  ((v10ChosenSpan C r (lo + i + 1)).map SpanUpperAngles.aR).getD 0

/-- Canonical point choices supply a single consistent angular spine on each positive
component. There is no independent angular choice at different macro occurrences. -/
theorem v10_spine_angles (hS : CleanStrip C r) {lo n : ℕ} (hend : lo + n + 3 ≤ intLen C r)
    (hpos : ∀ i ≤ n, (v10Upper C r (lo + i + 1)).Nonempty) :
    SpineAngles C r lo n (v10AngleL C r lo) (v10AngleR C r lo) := by
  intro i hi
  obtain ⟨A, hA⟩ := v10ChosenSpan_exists hS (by omega : 1 ≤ lo + i + 1) (by omega) (hpos i hi)
  exact ⟨A, by simp [v10AngleL, hA], by simp [v10AngleR, hA]⟩

theorem v10RightPoint_angle (hS : CleanStrip C r) {lo i : ℕ}
    (hend : lo + i + 3 ≤ intLen C r) (hpos : (v10Upper C r (lo + i + 1)).Nonempty) :
    v10RightPoint C r (lo + i + 1) = ivQ C r (lo + i + 1) +
      uVec (walkAngle C (deg3Idx C r) (lo + i + 1) + v10AngleR C r lo i) := by
  obtain ⟨A, hA⟩ := v10ChosenSpan_exists hS (by omega : 1 ≤ lo + i + 1) hend hpos
  simpa only [v10RightPoint, v10AngleR, hA, Option.map_some, Option.getD_some, Nat.add_sub_cancel, intApex] using A.hs_rep

theorem v10LeftPoint_angle (hS : CleanStrip C r) {lo i : ℕ}
    (hend : lo + i + 3 ≤ intLen C r) (hpos : (v10Upper C r (lo + i + 1)).Nonempty) :
    v10LeftPoint C r (lo + i + 1) = ivQ C r (lo + i + 1) +
      uVec (walkAngle C (deg3Idx C r) (lo + i + 1) + v10AngleL C r lo i) := by
  obtain ⟨A, hA⟩ := v10ChosenSpan_exists hS (by omega : 1 ≤ lo + i + 1) hend hpos
  simpa only [v10LeftPoint, v10AngleL, hA, Option.map_some, Option.getD_some, Nat.add_sub_cancel, intApex] using A.hl_rep

/-- Canonical paths use a fixed ambient spine until their positive component closes. -/
def V10Path (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (lo j : ℕ) (atRight : Bool) (weight : ℤ) : Prop :=
  GeomSpinePath C r lo (intLen C r - lo - 3) (v10AngleL C r lo) (v10AngleR C r lo)
    (0, false) (j - lo - 1, atRight) weight

/-- Actual path witnesses retained during one positive-upper component. The last
multi-upper column remains available even after intervening singleton columns. -/
structure V10ActivePaths (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (m : ℕ) (s : FrozenState) where
  lo : ℕ
  last : ℕ
  hlo : lo + 1 ≤ last
  hlast : last ≤ m
  hpos : ∀ j, lo + 1 ≤ j → j ≤ m → (v10Upper C r j).Nonempty
  hmulti : frozenMulti (v10ColState C r last) = true
  hlastMulti : ∀ j, last < j → j ≤ m → frozenMulti (v10ColState C r j) = false
  rightPath : V10Path C r lo last true ((s.rTele : ℤ) + 1)
  leftPath : ((s.prev = .st2 ∧ s.atR.val ≠ 1) ∨
    (s.prev = .st1L ∧ s.prevPrev = .st2 ∧ s.reqNext = false ∧ s.atR.val ≠ 2)) →
      V10Path C r lo last false (s.rTele : ℤ)
  oneXPath : 0 < s.inOneX.val → V10Path C r lo m true ((s.rTele : ℤ) + 1)
  sixty : s.has60 = true → ComponentSixty C r lo (m - lo - 1)

/-- The active witness yields the corrected maximum credit on its current component. -/
theorem V10ActivePaths.credit (hS : CleanStrip C r) {m : ℕ} {s : FrozenState}
    (hend : m + 2 ≤ intLen C r) (A : V10ActivePaths C r m s) :
    ConcCredit C r (win C r A.lo (m - A.lo - 1 + 2))
      ((runDefect s.rTele s.has60 : ℕ) * (300 * ddeg)) := by
  have hlo := A.hlo
  have hlast := A.hlast
  have hsp := v10_spine_angles hS
    (by omega : A.lo + (A.last - A.lo - 1) + 3 ≤ intLen C r) (by
      intro i hi
      exact A.hpos (A.lo + i + 1) (by omega) (by omega))
  have hp := A.rightPath
  unfold V10Path at hp
  have hc := (hp.restrict (N := A.last - A.lo - 1) le_rfl).concCredit hS (by omega) hsp
  apply runDefect_credit (concCredit_enlarge hS hc (win_subset (by omega) (by omega)))
  intro hh
  exact (A.sixty hh).credit hS (by omega)

/-- Accounting state for an actual raw prefix. Closed components are represented by a
real concavity support; the active component carries composable paths rather than a
sum of possibly overlapping local defect windows. -/
inductive V10PathAccounting (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (m : ℕ) (s : FrozenState) : Prop where
  | idle (S : Finset (Fin (intLen C r - 1)))
      (credit : ConcCredit C r S ((s.rClosed : ℝ) * (300 * ddeg)))
      (support : ∀ j ∈ S, j.val < m)
      (tele : s.rTele = 0) (sixty : s.has60 = false)
      (current : frozenMulti s.prev = false)
      (previous : s.prev ≠ .st0 → frozenMulti s.prevPrev = false)
      (oneX : s.inOneX = 0) (req : s.reqNext = false) (cursor : s.atR = 0) :
      V10PathAccounting C r m s
  | active (S : Finset (Fin (intLen C r - 1)))
      (credit : ConcCredit C r S ((s.rClosed : ℝ) * (300 * ddeg)))
      (A : V10ActivePaths C r m s)
      (support : ∀ j ∈ S, j.val < A.lo) : V10PathAccounting C r m s

/-- The accounting invariant has exactly the geometric meaning needed for the raw total. -/
theorem V10PathAccounting.totalCredit (hS : CleanStrip C r) {m : ℕ} {s : FrozenState}
    (hend : m + 2 ≤ intLen C r) (h : V10PathAccounting C r m s) :
    ∃ S, ConcCredit C r S ((s.total : ℝ) * (300 * ddeg)) := by
  classical
  cases h with
  | idle S hc _ hk h60 _ _ _ _ _ =>
    exact ⟨S, by simpa [FrozenState.total, runDefect, hk, h60] using hc⟩
  | active S hc A hs =>
    have ha := A.credit hS hend
    have hd : Disjoint S (win C r A.lo (m - A.lo - 1 + 2)) := by
      apply Finset.disjoint_left.mpr
      intro j hj hj'
      have hlow := (mem_win.mp hj').1
      have hhigh := hs j hj
      omega
    refine ⟨S ∪ win C r A.lo (m - A.lo - 1 + 2), ?_⟩
    have hh := hc.union ha hd
    convert hh using 1
    simp only [FrozenState.total, Nat.cast_add]
    ring

theorem V10PathAccounting.le_hReal (hS : CleanStrip C r) {m : ℕ} {s : FrozenState}
    (hend : m + 2 ≤ intLen C r) (h : V10PathAccounting C r m s) : s.total ≤ hReal C r := by
  obtain ⟨S, hc⟩ := h.totalCredit hS hend
  exact (le_hReal_iff s.total).mpr (concCredit_le_cleanConc hc)

/-- A first multi-upper column starts a genuine geometric path, independently of any
preceding singleton columns that contributed no defect. -/
theorem V10ActivePaths.start (hS : CleanStrip C r) {m : ℕ} {s : FrozenState}
    (hm : 1 ≤ m) (hend : m + 2 ≤ intLen C r)
    (hp : s.prev = v10ColState C r m) (hmulti : frozenMulti (v10ColState C r m) = true)
    (hk : s.rTele = if v10ColState C r m = .st3 then 1 else 0)
    (hx : s.inOneX = 0) (h60 : s.has60 = true → v10ColState C r m = .st3) :
    ∃ A : V10ActivePaths C r m s, A.lo = m - 1 := by
  have hm1 : m - 1 + 1 = m := by omega
  have hcard : 2 ≤ (v10Upper C r m).card := by
    have hh := hmulti
    simp only [frozenMulti, decide_eq_true_eq] at hh
    rcases hh with hh | hh
    · exact ((v10ColState_st2_iff m).mp hh).ge
    · have hc := (v10ColState_st3_iff hS hm hend).mp hh
      omega
  have hpos : (v10Upper C r m).Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨{
    lo := m - 1, last := m, hlo := (by omega), hlast := le_rfl
    hpos := ?_, hmulti := hmulti, hlastMulti := ?_, rightPath := ?_, leftPath := ?_
    oneXPath := ?_, sixty := ?_ }, rfl⟩
  · intro j hj hj'
    have he : j = m := by omega
    exact he ▸ hpos
  · intro j hj hj'
    omega
  · have hh := hmulti
    simp only [frozenMulti, decide_eq_true_eq] at hh
    have hn : GeomSpinePath C r (m - 1) (intLen C r - (m - 1) - 3)
        (v10AngleL C r (m - 1)) (v10AngleR C r (m - 1)) (0, false) (0, false) 0 := .nil _
    rcases hh with h2 | h3
    · have ht := hn.inside_two (Nat.zero_le _) (by simpa only [Nat.add_zero, hm1] using h2)
      simpa [V10Path, hk, h2, show m - (m - 1) - 1 = 0 by omega] using ht
    · have ht := hn.inside_three hS (Nat.zero_le _)
        (by omega) (by simpa only [Nat.add_zero, hm1] using h3)
      simpa [V10Path, hk, h3, show m - (m - 1) - 1 = 0 by omega] using ht
  · intro hc
    have h2 : v10ColState C r m = .st2 := by
      rcases hc with hc | hc
      · exact hp.symm.trans hc.1
      · have hh := hmulti
        simp only [frozenMulti, decide_eq_true_eq] at hh
        rw [← hp, hc.1] at hh
        simp at hh
    have hn : GeomSpinePath C r (m - 1) (intLen C r - (m - 1) - 3)
        (v10AngleL C r (m - 1)) (v10AngleR C r (m - 1)) (0, false) (0, false) 0 := .nil _
    simpa [V10Path, hk, h2, show m - (m - 1) - 1 = 0 by omega] using hn
  · intro hh
    simp [hx] at hh
  · intro hh
    exact Or.inl ⟨0, by omega, by simpa only [Nat.add_zero, hm1] using h60 hh⟩

/-- Geometric accounting starts at column one with the real `st2` or `st3` internal arc,
or with an empty budget before the first multi-upper column. -/
theorem v10_path_accounting_init (hS : CleanStrip C r) (hend : 3 ≤ intLen C r) :
    V10PathAccounting C r 1 (v10RawState C r 0) := by
  classical
  let s := v10RawState C r 0
  have hc : ConcCredit C r ∅ ((s.rClosed : ℝ) * (300 * ddeg)) := by
    simpa [s, v10RawState, frozenInit] using (ConcCredit.empty (C := C) (r := r))
  by_cases hm : frozenMulti (v10ColState C r 1) = true
  · obtain ⟨A, _⟩ := V10ActivePaths.start hS (by omega : 1 ≤ 1) hend
      (s := s) rfl hm rfl rfl (by
        intro hh
        change (v10ColState C r 1).is3 = true at hh
        cases he : v10ColState C r 1 <;> simp_all [V10ColState.is3])
    exact .active ∅ hc A (by simp)
  · refine .idle ∅ hc (by simp) ?_ ?_ ?_ ?_ rfl rfl rfl
    · change (if v10ColState C r 1 = .st3 then 1 else 0) = 0
      have hn : v10ColState C r 1 ≠ .st3 := by intro hh; simp [frozenMulti, hh] at hm
      simp [hn]
    · change (v10ColState C r 1).is3 = false
      cases he : v10ColState C r 1 <;> simp_all [V10ColState.is3, frozenMulti]
    · exact Bool.eq_false_iff.mpr hm
    · simp [v10RawState, frozenInit, frozenMulti]

/-- All support used by a prefix ends before the next column. -/
theorem V10PathAccounting.totalCredit_support (hS : CleanStrip C r) {m : ℕ} {s : FrozenState}
    (hend : m + 2 ≤ intLen C r) (h : V10PathAccounting C r m s) :
    ∃ S, ConcCredit C r S ((s.total : ℝ) * (300 * ddeg)) ∧ ∀ j ∈ S, j.val < m + 1 := by
  classical
  cases h with
  | idle S hc hs hk h60 _ _ _ _ _ =>
    exact ⟨S, by simpa [FrozenState.total, runDefect, hk, h60] using hc,
      fun j hj => by have := hs j hj; omega⟩
  | active S hc A hs =>
    have ha := A.credit hS hend
    have hd : Disjoint S (win C r A.lo (m - A.lo - 1 + 2)) := by
      apply Finset.disjoint_left.mpr
      intro j hj hj'
      have hlow := (mem_win.mp hj').1
      have hhigh := hs j hj
      omega
    refine ⟨S ∪ win C r A.lo (m - A.lo - 1 + 2), ?_, ?_⟩
    · have hh := hc.union ha hd
      convert hh using 1
      simp only [FrozenState.total, Nat.cast_add]
      ring
    · intro j hj
      have hlo := A.hlo
      have hlast := A.hlast
      rcases Finset.mem_union.mp hj with hj | hj
      · have := hs j hj
        omega
      · have := (mem_win.mp hj).2
        omega

/-- An actual zero-upper column closes the current component and separates its support
from every later component. -/
theorem V10PathAccounting.close_zero (hS : CleanStrip C r) {m k : ℕ} {s : FrozenState}
    {b : FrozenBranch} (hend : m + 2 ≤ intLen C r) (h : V10PathAccounting C r m s)
    (hb : b ∈ frozenBranches s k .st0) :
    V10PathAccounting C r (m + 1) (frozenAdvance s k .st0 b) := by
  obtain ⟨S, hc, hs⟩ := h.totalCredit_support hS hend
  have hr : b.reqNext = false := by simpa [frozenBranches] using congrArg FrozenBranch.reqNext (by simpa [frozenBranches] using hb)
  refine .idle S ?_ hs rfl rfl rfl ?_ rfl hr rfl
  · simpa only [frozenAdvance, ite_true] using hc
  · intro hh
    exact False.elim (hh rfl)

/-- An actual non-star right escape has exactly three external neighbors and excludes
its old right flank. -/
theorem v10RouteAt_right_escape (hS : CleanStrip C r) {m : ℕ} (hm : 1 ≤ m)
    (hend : m + 3 ≤ intLen C r) (hp : v10ColState C r (m - 1) = .st2)
    (hL : v10ColState C r m = .st1R) (hR : v10ColState C r (m + 1) = .st2)
    (hstar : (v10RouteAt C r m).uS = false) :
    MergedAt C r m ∧ (mergedExternal C r m).card = 3 ∧
      dist (mergedApex C r m) (v10RightPoint C r (m - 1)) ≠ 1 := by
  classical
  have ht := merged_of_st1R hm hL
  have hbound := mergedExternal_le_three hS hm hend ht
  have hn : ¬ ((mergedExternal C r m).card ≤ 2 ∨
      dist (mergedApex C r m) (v10RightPoint C r (m - 1)) = 1) := by
    simpa [v10RouteAt, ht, hL, hR, hp] using hstar
  exact ⟨ht, by omega, fun h => hn (Or.inr h)⟩

/-- Non-star left completion supplies the reflected escape arc on the same canonical
angular spine. -/
theorem v10RouteAt_left_escape (hS : CleanStrip C r) {m : ℕ} (hm : 1 ≤ m)
    (hend : m + 3 ≤ intLen C r) (hL : v10ColState C r m = .st2)
    (hR : v10ColState C r (m + 1) = .st1L)
    (hnxt : frozenMulti (v10ColState C r (m + 2)) = true)
    (hstar : (v10RouteAt C r m).uR = false) :
    MergedAt C r m ∧ (mergedExternal C r m).card = 3 ∧
      dist (mergedApex C r m) (v10LeftPoint C r (m + 2)) ≠ 1 := by
  classical
  have ht := merged_of_st1L (by omega : 1 ≤ m + 1) hR
  have htm : MergedAt C r m := by simpa using ht
  have hbound := mergedExternal_le_three hS hm hend htm
  have hn : ¬ ((mergedExternal C r m).card ≤ 2 ∨
      dist (mergedApex C r m) (v10LeftPoint C r (m + 2)) = 1) := by
    simpa [v10RouteAt, htm, hL, hR, hnxt] using hstar
  exact ⟨htm, by omega, fun h => hn (Or.inr h)⟩

/-- The large budget on a merged two-two pair has an actual `2!!` witness. -/
theorem v10RouteAt_bang (hS : CleanStrip C r) {m : ℕ} (hm : 1 ≤ m)
    (hend : m + 3 ≤ intLen C r) (hL : v10ColState C r m = .st2)
    (hR : v10ColState C r (m + 1) = .st2)
    (hb : (v10RouteAt C r m).budget = .three) :
    MergedAt C r m ∧ (mergedExternal C r m).card = 3 := by
  classical
  have ht : MergedAt C r m := (v10RouteAt_exists_iff m).mp (by rw [hb]; rfl)
  have hbound := mergedExternal_le_three hS hm hend ht
  have hn : ¬ (mergedExternal C r m).card ≤ 2 := by
    simpa [v10RouteAt, ht, hL, hR, ite_eq_right_iff] using hb
  exact ⟨ht, by omega⟩

theorem ComponentSixty.mono {lo n N : ℕ} (h : ComponentSixty C r lo n) (hn : n ≤ N) :
    ComponentSixty C r lo N := by
  rcases h with ⟨i, hi, hs⟩ | ⟨i, hi, ht, hL, hR, he⟩
  · exact Or.inl ⟨i, hi.trans hn, hs⟩
  · exact Or.inr ⟨i, hi.trans hn, ht, hL, hR, he⟩

theorem V10Path.carry {lo i j : ℕ} {k : ℤ} (h : V10Path C r lo i true (k + 1))
    (hlo : lo + 1 ≤ i) (hij : i < j) (hend : j + 2 ≤ intLen C r) :
    V10Path C r lo j false k :=
  GeomSpinePath.carry h (by omega) (by omega)

theorem V10Path.inside_two {lo j : ℕ} {k : ℤ} (h : V10Path C r lo j false k)
    (hlo : lo + 1 ≤ j) (hend : j + 2 ≤ intLen C r) (hs : v10ColState C r j = .st2) :
    V10Path C r lo j true (k + 1) := by
  apply GeomSpinePath.inside_two h (by omega)
  simpa only [show lo + (j - lo - 1) + 1 = j by omega] using hs

theorem V10Path.inside_three (hS : CleanStrip C r) {lo j : ℕ} {k : ℤ}
    (h : V10Path C r lo j false k) (hlo : lo + 1 ≤ j) (hend : j + 2 ≤ intLen C r)
    (hs : v10ColState C r j = .st3) : V10Path C r lo j true (k + 2) := by
  apply GeomSpinePath.inside_three hS h (by omega) (by omega)
  simpa only [show lo + (j - lo - 1) + 1 = j by omega] using hs

theorem V10Path.unmerged {lo j : ℕ} {k : ℤ} (h : V10Path C r lo j true k)
    (hlo : lo + 1 ≤ j) (hend : j + 3 ≤ intLen C r) (ht : ¬ MergedAt C r j) :
    V10Path C r lo (j + 1) false k := by
  have hh := GeomSpinePath.unmerged h (by omega)
    (by simpa only [show lo + (j - lo - 1) + 1 = j by omega] using ht)
  simpa only [V10Path, show j - lo - 1 + 1 = j + 1 - lo - 1 by omega] using hh

theorem V10Path.inside_oneX {lo j : ℕ} {k : ℤ} (h : V10Path C r lo j false k)
    (hlo : lo + 1 ≤ j) (hend : j + 2 ≤ intLen C r) (hs : v10ColState C r j = .st1X) :
    V10Path C r lo j true k := by
  apply GeomSpinePath.inside_oneX h (by omega)
  simpa only [show lo + (j - lo - 1) + 1 = j by omega] using hs

theorem V10Path.bang {lo j : ℕ} {k : ℤ} (h : V10Path C r lo j false k)
    (hlo : lo + 1 ≤ j) (hend : j + 3 ≤ intLen C r) (ht : MergedAt C r j)
    (hL : v10ColState C r j = .st2) (hR : v10ColState C r (j + 1) = .st2)
    (he : (mergedExternal C r j).card = 3) : V10Path C r lo (j + 1) true (k + 2) := by
  have hidx : lo + (j - lo - 1) + 1 = j := by omega
  have hh := GeomSpinePath.appendArc h (.bang (j - lo - 1) (by omega)
    (by simpa only [hidx] using ht) (by simpa only [hidx] using hL)
    (by simpa only [show lo + (j - lo - 1) + 2 = j + 1 by omega] using hR)
    (by simpa only [hidx] using he))
  simpa only [V10Path, show j - lo - 1 + 1 = j + 1 - lo - 1 by omega] using hh

/-- Right escape uses the very same chosen right endpoint as the state trajectory. -/
theorem V10Path.right_escape (hS : CleanStrip C r) {lo j : ℕ} {k : ℤ}
    (h : V10Path C r lo j true k) (hlo : lo + 1 ≤ j) (hend : j + 4 ≤ intLen C r)
    (hpos : (v10Upper C r j).Nonempty) (hR : v10ColState C r (j + 2) = .st2)
    (ht : MergedAt C r (j + 1)) (he : (mergedExternal C r (j + 1)).card = 3)
    (hn : dist (mergedApex C r (j + 1)) (v10RightPoint C r j) ≠ 1) :
    V10Path C r lo (j + 2) true (k + 1) := by
  have hi : lo + (j - lo - 1) + 1 = j := by omega
  have hi' : lo + (j - lo - 1) + 2 = j + 1 := by omega
  have hi'' : lo + (j - lo - 1) + 3 = j + 2 := by omega
  have hr := v10RightPoint_angle hS (lo := lo) (i := j - lo - 1)
    (by omega) (by simpa only [hi] using hpos)
  rw [hi] at hr
  have hh := GeomSpinePath.appendArc h (.rightEscape (j - lo - 1) (by omega)
    (by simpa only [hi''] using hR) (by simpa only [hi'] using ht)
    (by simpa only [hi'] using he) (by simpa only [hi, hi', ← hr] using hn))
  simpa only [V10Path, show j - lo - 1 + 2 = j + 2 - lo - 1 by omega] using hh

/-- The reflected escape ends at the canonical left endpoint two columns later. -/
theorem V10Path.left_escape (hS : CleanStrip C r) {lo j : ℕ} {k : ℤ}
    (h : V10Path C r lo j false k) (hlo : lo + 1 ≤ j) (hend : j + 4 ≤ intLen C r)
    (hpos : (v10Upper C r (j + 2)).Nonempty) (hL : v10ColState C r j = .st2)
    (ht : MergedAt C r j) (he : (mergedExternal C r j).card = 3)
    (hn : dist (mergedApex C r j) (v10LeftPoint C r (j + 2)) ≠ 1) :
    V10Path C r lo (j + 2) false (k + 1) := by
  have hi : lo + (j - lo - 1) + 1 = j := by omega
  have hi' : lo + (j - lo - 1) + 3 = j + 2 := by omega
  have hr := v10LeftPoint_angle hS (lo := lo) (i := j - lo - 1 + 2)
    (by omega) (by simpa only [show lo + (j - lo - 1 + 2) + 1 = j + 2 by omega] using hpos)
  have hr' : v10LeftPoint C r (j + 2) = ivQ C r (j + 2) +
      uVec (walkAngle C (deg3Idx C r) (j + 2) + v10AngleL C r lo (j - lo - 1 + 2)) := by
    simpa only [show lo + (j - lo - 1 + 2) + 1 = j + 2 by omega] using hr
  have hh := GeomSpinePath.appendArc h (.leftEscape (j - lo - 1) (by omega)
    (by simpa only [hi] using hL) (by simpa only [hi] using ht)
    (by simpa only [hi] using he) (by simpa only [hi, hi', ← hr'] using hn))
  simpa only [V10Path, show j - lo - 1 + 2 = j + 2 - lo - 1 by omega] using hh

/-- A geometric nonzero column has an upper vertex, with no choice of angles needed. -/
theorem v10Upper_nonempty_of_ne_zero {j : ℕ} (h : v10ColState C r j ≠ .st0) :
    (v10Upper C r j).Nonempty := by
  apply Finset.card_pos.mp
  have hn : (v10Upper C r j).card ≠ 0 := fun hc => h ((v10ColState_st0_iff j).mpr hc)
  omega

theorem V10ActivePaths.last_eq {m : ℕ} {s : FrozenState} (A : V10ActivePaths C r m s)
    (h : frozenMulti (v10ColState C r m) = true) : A.last = m := by
  have he := A.hlast
  by_contra hn
  have hf := A.hlastMulti m (by omega) le_rfl
  rw [h] at hf
  contradiction

/-- Pure metadata for a quiet positive singleton transition. -/
theorem frozenBranch_quiet {s : FrozenState} {k : ℕ} {c : V10ColState} {b : FrozenBranch}
    (hc : c ≠ .st0) (hm : frozenMulti c = false) (hb : b ∈ frozenBranches s k c)
    (hmerge : s.prev = .st3 → c = .st1L → b.budget.exists = true) :
    b.addTele = 0 ∧ b.set60 = false ∧
    (c = .st1L → s.prev = .st2 → b.reqNext = false → b.atR.val ≠ 2 → s.atR.val ≠ 1) ∧
    (c ≠ .st1L → b.reqNext = false ∧ b.atR = 0) := by
  have he : (frozenEntry s k c).add = 0 := by
    cases c <;> simp_all [frozenEntry, frozenMulti]
  unfold frozenBranches at hb
  dsimp only at hb
  split_ifs at hb <;> simp_all [frozenMulti, V10ColState.hasL, FrozenBudget.exists] <;> aesop

/-- Positive singleton steps retain the last completed multi-upper path and extend a
live one-external chain without adding a defect prematurely. -/
theorem V10ActivePaths.quiet (hS : CleanStrip C r) {m : ℕ} {s : FrozenState}
    {b : FrozenBranch} (A : V10ActivePaths C r m s) (hm : 1 ≤ m)
    (hend : m + 3 ≤ intLen C r) (hp : s.prev = v10ColState C r m)
    (hc : v10ColState C r (m + 1) ≠ .st0)
    (hmu : frozenMulti (v10ColState C r (m + 1)) = false)
    (hb : b ∈ frozenBranches s (m + 1) (v10ColState C r (m + 1)))
    (hroute : b.route = v10RouteAt C r m) :
    ∃ B : V10ActivePaths C r (m + 1)
      (frozenAdvance s (m + 1) (v10ColState C r (m + 1)) b), B.lo = A.lo := by
  have hlo := A.hlo
  have hlast := A.hlast
  have hmerge : s.prev = .st3 → v10ColState C r (m + 1) = .st1L → b.budget.exists = true := by
    intro _ hh
    have ht : MergedAt C r m := by simpa using merged_of_st1L (by omega : 1 ≤ m + 1) hh
    have hb' := congrArg V10Route.budget hroute
    change b.budget = _ at hb'
    rw [hb']
    exact (v10RouteAt_exists_iff m).mpr ht
  obtain ⟨hadd, hset, hcursor, _⟩ := frozenBranch_quiet hc hmu hb hmerge
  have hk : (frozenAdvance s (m + 1) (v10ColState C r (m + 1)) b).rTele = s.rTele := by
    simp [frozenAdvance, hc, hadd]
  have h60 : (frozenAdvance s (m + 1) (v10ColState C r (m + 1)) b).has60 = s.has60 := by
    simp [frozenAdvance, hc, hset]
  refine ⟨{
    lo := A.lo, last := A.last, hlo := A.hlo, hlast := by omega
    hpos := ?_, hmulti := A.hmulti, hlastMulti := ?_
    rightPath := by simpa only [hk] using A.rightPath
    leftPath := ?_, oneXPath := ?_, sixty := ?_ }, rfl⟩
  · intro j hj hj'
    by_cases he : j = m + 1
    · subst j
      exact v10Upper_nonempty_of_ne_zero hc
    · exact A.hpos j hj (by omega)
  · intro j hj hj'
    by_cases he : j = m + 1
    · simpa only [he] using hmu
    · exact A.hlastMulti j hj (by omega)
  · intro hh
    rw [hk]
    rcases hh with hh | hh
    · have he : v10ColState C r (m + 1) = .st2 := hh.1
      simp [frozenMulti, he] at hmu
    · have he : v10ColState C r (m + 1) = .st1L := hh.1
      have hp2 : s.prev = .st2 := hh.2.1
      have hreq : b.reqNext = false := hh.2.2.1
      have hat : b.atR.val ≠ 2 := by simpa only [frozenAdvance, hc, ite_false] using hh.2.2.2
      exact A.leftPath (Or.inl ⟨hp2, hcursor he hp2 hreq hat⟩)
  · intro hx
    rw [hk]
    have hx' : 0 < (frozenNextOneX s (m + 1) (v10ColState C r (m + 1))).val := hx
    have he : v10ColState C r (m + 1) = .st1X := by
      by_contra hn
      simp [frozenNextOneX, hn] at hx'
    have ht : ¬ MergedAt C r m := by
      intro ht
      have hs := (merged_has_slots hS hm hend ht).2
      simp [he, V10ColState.hasL] at hs
    have hpath : V10Path C r A.lo m true ((s.rTele : ℤ) + 1) := by
      by_cases hpm : frozenMulti s.prev = true
      · have hl := A.last_eq (by simpa only [← hp] using hpm)
        simpa only [hl] using A.rightPath
      · have hx0 : 0 < s.inOneX.val := by simpa [frozenNextOneX, he, hpm] using hx'
        exact A.oneXPath hx0
    exact (hpath.unmerged (by omega) hend ht).inside_oneX (by omega) hend he
  · intro hh
    rw [h60] at hh
    exact (A.sixty hh).mono (by omega)

/-- Before the first multi-upper column, singleton transitions create no path defect.
A right singleton must take its actual merge, excluding the spurious unmerged entry. -/
theorem frozenBranch_before_multi {s : FrozenState} {k : ℕ} {c : V10ColState}
    {b : FrozenBranch} (hc : c ≠ .st0) (hcur : frozenMulti s.prev = false)
    (hprev : s.prev ≠ .st0 → frozenMulti s.prevPrev = false)
    (hx : s.inOneX = 0) (_hr : s.reqNext = false) (_ha : s.atR = 0)
    (hb : b ∈ frozenBranches s k c)
    (ht : s.prev = .st1R → b.budget.exists = true) :
    b.addTele = (if c = .st3 then 1 else 0) ∧ b.set60 = c.is3 ∧
      b.reqNext = false ∧ b.atR = 0 ∧ frozenNextOneX s k c = 0 := by
  have hp : s.prev = .st1L → s.prevPrev ≠ .st2 := by
    intro he hh
    have hf := hprev (by simp [he])
    simp [frozenMulti, hh] at hf
  have he : (frozenEntry s k c).add = if c = .st3 then 1 else 0 := by
    have hchain : ¬ (s.inOneX.val > 0 ∧ frozenMulti c = true) := by simp [hx]
    have hleft : ¬ (s.reqNext = false ∧ s.prevPrev = .st2 ∧ s.prev = .st1L ∧
        frozenMulti c = true ∧ s.atR.val ≠ 2) := fun hh => hp hh.2.2.1 hh.2.1
    simp only [frozenEntry, hchain, hleft, ite_false]
    split_ifs <;> rfl
  have hn : frozenNextOneX s k c = 0 := by simp [frozenNextOneX, hcur, hx]
  refine ⟨?_, ?_, ?_, ?_, hn⟩
  all_goals cases hsp : s.prev <;> cases hsc : c <;>
    simp_all [frozenBranches, frozenMulti, V10ColState.hasR,
      V10ColState.is3, FrozenBudget.exists] ; aesop

/-- Idle prefixes start their first path at the first actual multi-upper column. -/
theorem v10_path_accounting_from_idle (hS : CleanStrip C r) {m : ℕ} {s : FrozenState}
    {b : FrozenBranch} (hm : 1 ≤ m) (hend : m + 3 ≤ intLen C r)
    (hp : s.prev = v10ColState C r m)
    (S : Finset (Fin (intLen C r - 1)))
    (hcredit : ConcCredit C r S ((s.rClosed : ℝ) * (300 * ddeg)))
    (hsupport : ∀ j ∈ S, j.val < m) (hk : s.rTele = 0) (h60 : s.has60 = false)
    (hcur : frozenMulti s.prev = false)
    (hprev : s.prev ≠ .st0 → frozenMulti s.prevPrev = false)
    (hx : s.inOneX = 0) (hr : s.reqNext = false) (ha : s.atR = 0)
    (hc : v10ColState C r (m + 1) ≠ .st0)
    (hb : b ∈ frozenBranches s (m + 1) (v10ColState C r (m + 1)))
    (hroute : b.route = v10RouteAt C r m) :
    V10PathAccounting C r (m + 1)
      (frozenAdvance s (m + 1) (v10ColState C r (m + 1)) b) := by
  have ht : s.prev = .st1R → b.budget.exists = true := by
    intro hh
    have ht := merged_of_st1R hm (hp.symm.trans hh)
    have hb' := congrArg V10Route.budget hroute
    change b.budget = _ at hb'
    rw [hb']
    exact (v10RouteAt_exists_iff m).mpr ht
  obtain ⟨hadd, hset, hreq, hat, hnx⟩ := frozenBranch_before_multi hc hcur hprev hx hr ha hb ht
  have hclosed : (frozenAdvance s (m + 1) (v10ColState C r (m + 1)) b).rClosed = s.rClosed := by
    simp [frozenAdvance, hc]
  have htele : (frozenAdvance s (m + 1) (v10ColState C r (m + 1)) b).rTele =
      if v10ColState C r (m + 1) = .st3 then 1 else 0 := by
    simp [frozenAdvance, hc, hk, hadd]
  have hsixty : (frozenAdvance s (m + 1) (v10ColState C r (m + 1)) b).has60 =
      (v10ColState C r (m + 1)).is3 := by simp [frozenAdvance, hc, h60, hset]
  by_cases hmulti : frozenMulti (v10ColState C r (m + 1)) = true
  · obtain ⟨A, hA⟩ := V10ActivePaths.start hS (by omega : 1 ≤ m + 1) hend
      rfl hmulti htele hnx (by
        rw [hsixty]
        cases he : v10ColState C r (m + 1) <;> simp [V10ColState.is3])
    refine .active S (by simpa only [hclosed] using hcredit) A ?_
    simpa only [hA, Nat.add_sub_cancel] using hsupport
  · refine .idle S (by simpa only [hclosed] using hcredit)
      (fun j hj => by have := hsupport j hj; omega) ?_ ?_ ?_ ?_ hnx hreq ?_
    · rw [htele]
      have hn : v10ColState C r (m + 1) ≠ .st3 := by intro hh; simp [frozenMulti, hh] at hmulti
      simp [hn]
    · rw [hsixty]
      cases he : v10ColState C r (m + 1) <;> simp_all [V10ColState.is3, frozenMulti]
    · exact Bool.eq_false_iff.mpr hmulti
    · intro _
      exact hcur
    · simpa only [frozenAdvance, hc, ite_false] using hat

/-- The last multi-upper column is the preceding column when a singleton separates it
from the next macro endpoint. -/
theorem V10ActivePaths.last_eq_prev {m : ℕ} {s : FrozenState}
    (A : V10ActivePaths C r m s) (hm : 1 ≤ m)
    (hcur : frozenMulti (v10ColState C r m) = false)
    (hprev : frozenMulti (v10ColState C r (m - 1)) = true) : A.last = m - 1 := by
  have hl := A.hlast
  have hm0 := A.hlo
  have hne : A.last ≠ m := by
    intro hh
    have hf := A.hmulti
    rw [hh, hcur] at hf
    contradiction
  by_contra hn
  have hf := A.hlastMulti (m - 1) (by omega) (by omega)
  rw [hprev] at hf
  contradiction

/-- Multi-upper completion packages actual endpoint paths and the local sixty-degree
witness into the persistent component invariant. -/
theorem V10ActivePaths.finish_multi {m : ℕ} {s s' : FrozenState}
    (A : V10ActivePaths C r m s) (hp : s'.prev = v10ColState C r (m + 1))
    (hmulti : frozenMulti (v10ColState C r (m + 1)) = true) (hx : s'.inOneX = 0)
    (hr : V10Path C r A.lo (m + 1) true ((s'.rTele : ℤ) + 1))
    (hl : s'.prev = .st2 → s'.atR.val ≠ 1 → V10Path C r A.lo (m + 1) false (s'.rTele : ℤ))
    (h60 : s'.has60 = true → ComponentSixty C r A.lo (m + 1 - A.lo - 1)) :
    ∃ B : V10ActivePaths C r (m + 1) s', B.lo = A.lo := by
  have hlo := A.hlo
  have hlast := A.hlast
  refine ⟨{
    lo := A.lo, last := m + 1, hlo := (by omega), hlast := le_rfl
    hpos := ?_, hmulti := hmulti, hlastMulti := ?_, rightPath := hr
    leftPath := ?_, oneXPath := ?_, sixty := h60 }, rfl⟩
  · intro j hj hj'
    by_cases he : j = m + 1
    · subst j
      apply v10Upper_nonempty_of_ne_zero
      intro hz
      simp [frozenMulti, hz] at hmulti
    · exact A.hpos j hj (by omega)
  · intro j hj hj'
    omega
  · intro hh
    rcases hh with hh | hh
    · exact hl hh.1 hh.2
    · rw [← hp, hh.1] at hmulti
      contradiction
  · intro hh
    simp [hx] at hh

/-- The entry increment excluding the current column's own `st3` arc. -/
def frozenEntryBase (s : FrozenState) (c : V10ColState) : ℕ :=
  if s.inOneX.val > 0 ∧ frozenMulti c = true then 1
  else if s.reqNext = false ∧ s.prevPrev = .st2 ∧ s.prev = .st1L ∧
      frozenMulti c = true ∧ s.atR.val ≠ 2 then 1 else 0

theorem frozenEntry_add (s : FrozenState) (k : ℕ) (c : V10ColState) :
    (frozenEntry s k c).add = frozenEntryBase s c + if c = .st3 then 1 else 0 := by
  unfold frozenEntry frozenEntryBase
  split_ifs <;> rfl

/-- Every entry increment is represented by a composable path ending on the next left
endpoint; singleton exits use their actual geometric escape condition. -/
theorem V10ActivePaths.entry_left (hS : CleanStrip C r) {m : ℕ} {s : FrozenState}
    (A : V10ActivePaths C r m s) (hm : 1 ≤ m) (hend : m + 3 ≤ intLen C r)
    (hp : s.prev = v10ColState C r m) (hback : s.prevPrev = .st2 →
      2 ≤ m ∧ v10ColState C r (m - 1) = .st2)
    (hx : s.OneXValid)
    (hreq : 2 ≤ m → s.reqNext = (v10RouteAt C r (m - 1)).uR)
    (hmu : frozenMulti (v10ColState C r (m + 1)) = true) :
    V10Path C r A.lo (m + 1) false
      ((s.rTele : ℤ) + (frozenEntryBase s (v10ColState C r (m + 1)) : ℤ)) := by
  have hlo := A.hlo
  have hlast := A.hlast
  by_cases hx0 : 0 < s.inOneX.val
  · have hpX : s.prev = .st1X := hx hx0
    have ht : ¬ MergedAt C r m := by
      intro ht
      have hh := (merged_has_slots hS hm hend ht).1
      rw [← hp, hpX] at hh
      contradiction
    simpa [frozenEntryBase, hx0, hmu] using
      (A.oneXPath hx0).unmerged (by omega) hend ht
  · by_cases hleft : s.reqNext = false ∧ s.prevPrev = .st2 ∧ s.prev = .st1L ∧ s.atR.val ≠ 2
    · obtain ⟨hmm, hp2⟩ := hback hleft.2.1
      have hprev : frozenMulti (v10ColState C r (m - 1)) = true := by simp [frozenMulti, hp2]
      have hcur : frozenMulti (v10ColState C r m) = false := by simp [← hp, hleft.2.2.1, frozenMulti]
      have hl := A.last_eq_prev hm hcur hprev
      have hpath := A.leftPath (Or.inr ⟨hleft.2.2.1, hleft.2.1, hleft.1, hleft.2.2.2⟩)
      rw [hl] at hpath
      have hnext : (v10Upper C r (m + 1)).Nonempty := by
        apply v10Upper_nonempty_of_ne_zero
        intro hh
        simp [frozenMulti, hh] at hmu
      have hstar : (v10RouteAt C r (m - 1)).uR = false := (hreq hmm).symm.trans hleft.1
      obtain ⟨ht, he, hn⟩ := v10RouteAt_left_escape hS (by omega : 1 ≤ m - 1)
        (by omega) hp2 (by simpa only [Nat.sub_add_cancel hm] using hp.symm.trans hleft.2.2.1)
        (by simpa only [show m - 1 + 2 = m + 1 by omega] using hmu) hstar
      have hpath' := hpath.left_escape hS (by omega) (by omega)
        (by simpa only [show m - 1 + 2 = m + 1 by omega] using hnext) hp2 ht he hn
      simpa [frozenEntryBase, hx0, hmu, hleft.1, hleft.2.1, hleft.2.2.1, hleft.2.2.2,
        show m - 1 + 2 = m + 1 by omega] using hpath'
    · have hb : frozenEntryBase s (v10ColState C r (m + 1)) = 0 := by
        simp only [frozenEntryBase, hx0, ite_false, hmu, true_and, and_true]
        exact ite_eq_right hleft
      simpa only [hb, Nat.cast_zero, add_zero] using A.rightPath.carry A.hlo (by omega) hend

/-- Right-bearing columns cannot simultaneously complete a one-external or left escape. -/
theorem frozenEntryBase_hasR {s : FrozenState} {c : V10ColState}
    (hx : s.OneXValid) (hr : s.prev.hasR = true) : frozenEntryBase s c = 0 := by
  have hn : ¬ 0 < s.inOneX.val := by
    intro hh
    have hp := hx hh
    simp [hp, V10ColState.hasR] at hr
  cases hp : s.prev <;> simp_all [frozenEntryBase, V10ColState.hasR]

/-- Exhaustive path-relevant classification of a multi-upper transition. -/
theorem frozenBranch_multi_cases {s : FrozenState} {k : ℕ} {c : V10ColState}
    {b : FrozenBranch} (hx : s.OneXValid) (hm : frozenMulti c = true)
    (hb : b ∈ frozenBranches s k c) :
    (b.addTele = (frozenEntry s k c).add ∧ b.atR = 0 ∧ b.set60 = c.is3) ∨
    (b.addTele = (frozenEntry s k c).add + 1 ∧ b.atR = 0 ∧ b.set60 = c.is3 ∧
      s.prev.hasR = true ∧ b.budget = .absent ∧ frozenEntryBase s c = 0) ∨
    (s.prev = .st2 ∧ c = .st2 ∧ b.budget = .three ∧ b.set60 = true ∧
      b.addTele = (if s.atR.val = 1 then 0 else 1) ∧
      b.atR = (if s.atR.val = 1 then 0 else 1)) ∨
    (s.prev = .st1R ∧ s.prevPrev = .st2 ∧ c = .st2 ∧ b.budget = .three ∧
      b.uS = false ∧ b.addTele = 1 ∧ b.atR = 1 ∧ b.set60 = false) := by
  have hbase : s.prev.hasR = true → frozenEntryBase s c = 0 := fun hr => frozenEntryBase_hasR hx hr
  simp only [frozenMulti, decide_eq_true_eq] at hm
  rcases hm with rfl | rfl
  all_goals cases hp : s.prev <;>
    simp only [hp, frozenBranches, V10ColState.hasR, V10ColState.hasL,
      V10ColState.is3, reduceCtorEq, and_true, and_false, true_and,
      false_and, ite_true, ite_false, List.mem_append, List.mem_cons] at hb ⊢
  all_goals (try split_ifs at hb) <;> simp_all [V10ColState.hasR] <;> aesop

/-- A left endpoint with the pre-internal weight supplies both required endpoint paths. -/
theorem V10ActivePaths.finish_left (hS : CleanStrip C r) {m k : ℕ} {s s' : FrozenState}
    (A : V10ActivePaths C r m s) (hend : m + 3 ≤ intLen C r)
    (hp : s'.prev = v10ColState C r (m + 1))
    (hmulti : frozenMulti (v10ColState C r (m + 1)) = true) (hx : s'.inOneX = 0)
    (hk : s'.rTele = k + if v10ColState C r (m + 1) = .st3 then 1 else 0)
    (hl : V10Path C r A.lo (m + 1) false (k : ℤ))
    (h60 : s'.has60 = true → ComponentSixty C r A.lo (m + 1 - A.lo - 1)) :
    ∃ B : V10ActivePaths C r (m + 1) s', B.lo = A.lo := by
  have hlo := A.hlo
  have hlast := A.hlast
  apply A.finish_multi hp hmulti hx ?_ ?_ h60
  · simp only [frozenMulti, decide_eq_true_eq] at hmulti
    rcases hmulti with h2 | h3
    · simpa [hk, h2] using hl.inside_two (by omega) hend h2
    · simpa [hk, h3, Nat.cast_add, add_assoc] using hl.inside_three hS (by omega) hend h3
  · intro h2 _
    have hc := hp.symm.trans h2
    simpa [hk, hc] using hl

theorem ComponentSixty.column {lo m : ℕ} (hlo : lo + 1 ≤ m)
    (h3 : v10ColState C r m = .st3) : ComponentSixty C r lo (m - lo - 1) :=
  Or.inl ⟨m - lo - 1, le_rfl, by simpa only [show lo + (m - lo - 1) + 1 = m by omega] using h3⟩

theorem ComponentSixty.bang {lo m : ℕ} (hlo : lo + 1 ≤ m)
    (ht : MergedAt C r m) (hL : v10ColState C r m = .st2)
    (hR : v10ColState C r (m + 1) = .st2) (he : (mergedExternal C r m).card = 3) :
    ComponentSixty C r lo (m + 1 - lo - 1) := by
  have hi : lo + (m - lo - 1) + 1 = m := by omega
  have hi' : lo + (m - lo - 1) + 2 = m + 1 := by omega
  exact Or.inr ⟨m - lo - 1, by omega, by simpa only [hi] using ht,
    by simpa only [hi] using hL, by simpa only [hi'] using hR, by simpa only [hi] using he⟩

/-- The ordinary sixty flag is retained, or supplied by the current triple-upper column. -/
theorem V10ActivePaths.sixty_next {m : ℕ} {s : FrozenState} {b : FrozenBranch}
    (A : V10ActivePaths C r m s) (hc : v10ColState C r (m + 1) ≠ .st0)
    (hset : b.set60 = (v10ColState C r (m + 1)).is3)
    (h : (frozenAdvance s (m + 1) (v10ColState C r (m + 1)) b).has60 = true) :
    ComponentSixty C r A.lo (m + 1 - A.lo - 1) := by
  have hlo := A.hlo
  have hlast := A.hlast
  simp only [frozenAdvance, hc, ite_false, Bool.or_eq_true] at h
  rcases h with h | h
  · exact (A.sixty h).mono (by omega)
  · rw [hset] at h
    have h3 : v10ColState C r (m + 1) = .st3 := by
      cases he : v10ColState C r (m + 1) <;> simp_all [V10ColState.is3]
    exact ComponentSixty.column (by omega) h3

/-- Every actual multi-upper branch extends the stored composable paths. In particular,
a skipped overlapping bang retains its old weight while a taken bang ends on the right. -/
theorem V10ActivePaths.multi (hS : CleanStrip C r) {m : ℕ} {s : FrozenState}
    {b : FrozenBranch} (A : V10ActivePaths C r m s) (hm : 1 ≤ m)
    (hend : m + 3 ≤ intLen C r) (hp : s.prev = v10ColState C r m)
    (hback : s.prevPrev = .st2 → 2 ≤ m ∧ v10ColState C r (m - 1) = .st2)
    (hx : s.OneXValid) (hreq : 2 ≤ m → s.reqNext = (v10RouteAt C r (m - 1)).uR)
    (hmu : frozenMulti (v10ColState C r (m + 1)) = true)
    (hb : b ∈ frozenBranches s (m + 1) (v10ColState C r (m + 1)))
    (hroute : b.route = v10RouteAt C r m) :
    ∃ B : V10ActivePaths C r (m + 1)
      (frozenAdvance s (m + 1) (v10ColState C r (m + 1)) b), B.lo = A.lo := by
  have hlo := A.hlo
  have hlast := A.hlast
  have hc : v10ColState C r (m + 1) ≠ .st0 := by intro hh; simp [frozenMulti, hh] at hmu
  have hcX : v10ColState C r (m + 1) ≠ .st1X := by intro hh; simp [frozenMulti, hh] at hmu
  have hnx : (frozenAdvance s (m + 1) (v10ColState C r (m + 1)) b).inOneX = 0 := by
    simp [frozenAdvance, frozenNextOneX, hcX]
  have hbudget : b.budget = (v10RouteAt C r m).budget := congrArg V10Route.budget hroute
  rcases frozenBranch_multi_cases hx hmu hb with hn | hf | hb2 | he
  · obtain ⟨hadd, _, hset⟩ := hn
    apply A.finish_left hS hend rfl hmu hnx (k := s.rTele + frozenEntryBase s (v10ColState C r (m + 1)))
    · simp [frozenAdvance, hc, hadd, frozenEntry_add, Nat.add_assoc]
    · simpa only [Nat.cast_add] using A.entry_left hS hm hend hp hback hx hreq hmu
    · exact A.sixty_next hc hset
  · obtain ⟨hadd, _, hset, hR, habs, hbase⟩ := hf
    have ht : ¬ MergedAt C r m := by
      intro ht
      have hh := (v10RouteAt_exists_iff m).mpr ht
      rw [← hbudget, habs] at hh
      contradiction
    have hpm : frozenMulti (v10ColState C r m) = true := by
      have hnR : s.prev ≠ .st1R := fun hh => ht (merged_of_st1R hm (hp.symm.trans hh))
      have hh : frozenMulti s.prev = true := by
        cases hs : s.prev with
        | st2 => rfl
        | st3 => rfl
        | st1R => exact False.elim (hnR hs)
        | st1L => simp only [hs, V10ColState.hasR, Bool.false_eq_true] at hR
        | st1X => simp only [hs, V10ColState.hasR, Bool.false_eq_true] at hR
        | st0 => simp only [hs, V10ColState.hasR, Bool.false_eq_true] at hR
      simpa only [hp] using hh
    have hl := A.last_eq hpm
    have hpath := A.rightPath
    rw [hl] at hpath
    apply A.finish_left hS hend rfl hmu hnx (k := s.rTele + 1)
    · simp [frozenAdvance, hc, hadd, frozenEntry_add, hbase, Nat.add_assoc, Nat.add_comm]
    · simpa only [Nat.cast_add, Nat.cast_one] using hpath.unmerged (by omega) hend ht
    · exact A.sixty_next hc hset
  · obtain ⟨hprev, hc2, hb3, _, hadd, hat⟩ := hb2
    have hp2 := hp.symm.trans hprev
    have hl := A.last_eq (by simp [frozenMulti, hp2])
    obtain ⟨ht, he⟩ := v10RouteAt_bang hS hm hend hp2 hc2 (hbudget.symm.trans hb3)
    have h60 : ComponentSixty C r A.lo (m + 1 - A.lo - 1) := ComponentSixty.bang (by omega) ht hp2 hc2 he
    by_cases ha : s.atR.val = 1
    · apply A.finish_left hS hend rfl hmu hnx (k := s.rTele)
      · simp [frozenAdvance, hadd, ha, hc2]
      · exact A.rightPath.carry A.hlo (by omega) hend
      · exact fun _ => h60
    · have hpath := A.leftPath (Or.inl ⟨hprev, ha⟩)
      rw [hl] at hpath
      have hpath' := hpath.bang (by omega) hend ht hp2 hc2 he
      apply A.finish_multi rfl hmu hnx
      · simpa [frozenAdvance, hc, hadd, ha, Nat.cast_add, add_assoc] using hpath'
      · intro _ hh
        simp [frozenAdvance, hc, hat, ha] at hh
      · exact fun _ => h60
  · obtain ⟨hprev, hpp, hc2, _, huS, hadd, hat, hset⟩ := he
    obtain ⟨hmm, hp2⟩ := hback hpp
    have hcur : frozenMulti (v10ColState C r m) = false := by simp [← hp, hprev, frozenMulti]
    have hl := A.last_eq_prev hm hcur (by simp [frozenMulti, hp2])
    have hstar : (v10RouteAt C r m).uS = false := (congrArg V10Route.uS hroute).symm.trans huS
    obtain ⟨ht, he, hn⟩ := v10RouteAt_right_escape hS hm hend hp2 (hp.symm.trans hprev) hc2 hstar
    have hpath := A.rightPath
    rw [hl] at hpath
    have hpath' := hpath.right_escape hS (by omega) (by omega)
      (A.hpos (m - 1) (by omega) (by omega))
      (by simpa only [show m - 1 + 2 = m + 1 by omega] using hc2)
      (by simpa only [Nat.sub_add_cancel hm] using ht)
      (by simpa only [Nat.sub_add_cancel hm] using he)
      (by simpa only [Nat.sub_add_cancel hm] using hn)
    apply A.finish_multi rfl hmu hnx
    · simpa [frozenAdvance, hc, hadd, Nat.cast_add, add_assoc,
        show m - 1 + 2 = m + 1 by omega] using hpath'
    · intro _ hh
      simp [frozenAdvance, hc, hat] at hh
    · exact A.sixty_next hc (by simp [hset, hc2, V10ColState.is3])

/-- The path-accounting invariant is preserved by the actual geometric route. -/
theorem V10PathAccounting.step (hS : CleanStrip C r) {m : ℕ} {s : FrozenState}
    {b : FrozenBranch} (A : V10PathAccounting C r m s) (hm : 1 ≤ m)
    (hend : m + 3 ≤ intLen C r) (hp : s.prev = v10ColState C r m)
    (hback : s.prevPrev = .st2 → 2 ≤ m ∧ v10ColState C r (m - 1) = .st2)
    (hx : s.OneXValid) (hreq : 2 ≤ m → s.reqNext = (v10RouteAt C r (m - 1)).uR)
    (hb : b ∈ frozenBranches s (m + 1) (v10ColState C r (m + 1)))
    (hroute : b.route = v10RouteAt C r m) :
    V10PathAccounting C r (m + 1)
      (frozenAdvance s (m + 1) (v10ColState C r (m + 1)) b) := by
  by_cases hz : v10ColState C r (m + 1) = .st0
  · rw [hz] at hb ⊢
    exact A.close_zero hS (by omega) hb
  cases A with
  | idle S hc hs hk h60 hcur hprev hx0 hr ha =>
    exact v10_path_accounting_from_idle hS hm hend hp S hc hs hk h60 hcur hprev hx0 hr ha hz hb hroute
  | active S hc A hs =>
    have hh : ∃ B : V10ActivePaths C r (m + 1)
        (frozenAdvance s (m + 1) (v10ColState C r (m + 1)) b), B.lo = A.lo := by
      by_cases hmulti : frozenMulti (v10ColState C r (m + 1)) = true
      · exact A.multi hS hm hend hp hback hx hreq hmulti hb hroute
      · exact A.quiet hS hm hend hp hz (Bool.eq_false_iff.mpr hmulti) hb hroute
    obtain ⟨B, hB⟩ := hh
    exact .active S (by simpa only [frozenAdvance, hz, ite_false] using hc) B
      (by simpa only [hB] using hs)

/-- Lookahead in the raw trajectory is precisely the preceding geometric route flag. -/
theorem v10RawState_reqRoute (hS : CleanStrip C r) {n : ℕ} (hn : 1 ≤ n)
    (hend : n + 3 ≤ intLen C r) :
    (v10RawState C r n).reqNext = (v10RouteAt C r n).uR := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨hb, hr⟩ := v10RawBranch_spec hS (n := n) (by omega)
    have hh := frozenBranch_reqNext hb
    have hh' := congrArg V10Route.uR hr
    change (v10RawBranch C r n).uR = _ at hh'
    exact hh.trans hh'

/-- Every prefix of the deterministically chosen raw trace has actual composable paths
and disjoint closed-component concavity supports. -/
theorem v10_raw_path_accounting (hS : CleanStrip C r) (n : ℕ)
    (hend : n + 3 ≤ intLen C r) :
    V10PathAccounting C r (n + 1) (v10RawState C r n) := by
  induction n with
  | zero => simpa using v10_path_accounting_init hS hend
  | succ n ih =>
    have hA := ih (by omega)
    obtain ⟨hb, hr⟩ := v10RawBranch_spec hS (n := n) (by omega)
    have hback : (v10RawState C r n).prevPrev = .st2 →
        2 ≤ n + 1 ∧ v10ColState C r (n + 1 - 1) = .st2 := by
      intro hh
      cases n with
      | zero => simp [v10RawState, frozenInit] at hh
      | succ n =>
        refine ⟨by omega, ?_⟩
        simpa only [v10RawState_prevPrev, Nat.add_sub_cancel] using hh
    have hreq : 2 ≤ n + 1 → (v10RawState C r n).reqNext =
        (v10RouteAt C r (n + 1 - 1)).uR := by
      intro hn
      simpa only [Nat.add_sub_cancel] using v10RawState_reqRoute hS (by omega : 1 ≤ n) (by omega)
    exact hA.step hS (by omega) (by omega) (v10RawState_prev n) hback
      (v10RawState_oneXValid n) hreq hb hr

/-- The corrected raw real-defect counter is bounded by actual interval concavity. -/
theorem v10_full_raw_rdef_le_cleanConc (hS : CleanStrip C r) (n : ℕ)
    (hend : n + 3 ≤ intLen C r) :
    (((v10RawState C r n).total : ℕ) : ℝ) * (300 * ddeg) ≤ cleanConc C r := by
  obtain ⟨S, hc⟩ := (v10_raw_path_accounting hS n hend).totalCredit hS (by omega)
  exact concCredit_le_cleanConc hc

theorem v10_full_raw_rdef_le_hReal (hS : CleanStrip C r) (n : ℕ)
    (hend : n + 3 ≤ intLen C r) : (v10RawState C r n).total ≤ hReal C r :=
  (le_hReal_iff _).mpr (v10_full_raw_rdef_le_cleanConc hS n hend)

/-- A taken bang followed immediately by another large merged pair forces one more
credit than the cursor alone records. This is the geometric saturation guard. -/
theorem V10PathAccounting.bang_bang_guard (hS : CleanStrip C r) {m : ℕ} {s : FrozenState}
    (H : V10PathAccounting C r m s) (_hm : 1 ≤ m) (hend : m + 4 ≤ intLen C r)
    (hp : s.prev = .st2) (hL : v10ColState C r m = .st2)
    (hM : v10ColState C r (m + 1) = .st2) (hR : v10ColState C r (m + 2) = .st2)
    (hat : s.atR.val ≠ 1) (ht : MergedAt C r m) (ht' : MergedAt C r (m + 1))
    (he : (mergedExternal C r m).card = 3) (he' : (mergedExternal C r (m + 1)).card = 3) :
    s.rClosed + s.rTele + 2 ≤ hReal C r := by
  cases H with
  | idle _ _ _ _ _ hcur _ _ _ _ => simp [hp, frozenMulti] at hcur
  | active S hc A hs =>
    have hlo := A.hlo
    have hlast := A.hlast
    have hl := A.last_eq (by simp [hL, frozenMulti])
    have hpath := A.leftPath (Or.inl ⟨hp, hat⟩)
    rw [hl] at hpath
    have hsp : SpineAngles C r A.lo (m - A.lo - 1 + 2)
        (v10AngleL C r A.lo) (v10AngleR C r A.lo) := by
      apply v10_spine_angles hS (by omega)
      intro i hi
      by_cases hmi : A.lo + i + 1 ≤ m
      · exact A.hpos _ (by omega) hmi
      · have hh : A.lo + i + 1 = m + 1 ∨ A.lo + i + 1 = m + 2 := by omega
        rcases hh with hh | hh <;> rw [hh] <;> apply v10Upper_nonempty_of_ne_zero
        · simp [hM]
        · simp [hR]
    have hbound := saturated_bang_bang_credit hS (lo := A.lo) (n := m - A.lo - 1)
      (k := s.rTele + 1) (by omega) hsp
      (by simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using
        (GeomSpinePath.restrict hpath (N := m - A.lo - 1 + 2) (by omega)))
      (by simpa only [show A.lo + (m - A.lo - 1) + 1 = m by omega] using ht)
      (by simpa only [show A.lo + (m - A.lo - 1) + 2 = m + 1 by omega] using ht')
      (by simpa only [show A.lo + (m - A.lo - 1) + 1 = m by omega] using hL)
      (by simpa only [show A.lo + (m - A.lo - 1) + 2 = m + 1 by omega] using hM)
      (by simpa only [show A.lo + (m - A.lo - 1) + 3 = m + 2 by omega] using hR)
      (by simpa only [show A.lo + (m - A.lo - 1) + 1 = m by omega] using he)
      (by simpa only [show A.lo + (m - A.lo - 1) + 2 = m + 1 by omega] using he')
    have hd : Disjoint S (win C r A.lo (m - A.lo - 1 + 4)) := by
      apply Finset.disjoint_left.mpr
      intro j hj hj'
      have := hs j hj
      have := (mem_win.mp hj').1
      omega
    apply (le_hReal_iff _).mpr
    have hh := concCredit_le_cleanConc (hc.union hbound hd)
    convert hh using 1
    push_cast
    ring

/-- After a right escape, its old completed path is disjoint from the next bang window. -/
theorem V10PathAccounting.right_escape_bang_guard (hS : CleanStrip C r) {m : ℕ} {s : FrozenState}
    (H : V10PathAccounting C r m s) (hm : 2 ≤ m) (hend : m + 4 ≤ intLen C r)
    (hp : s.prev = .st1R) (hpp : s.prevPrev = .st2)
    (hprev : v10ColState C r (m - 1) = .st2) (hcur : v10ColState C r m = .st1R)
    (hL : v10ColState C r (m + 1) = .st2) (hR : v10ColState C r (m + 2) = .st2)
    (ht : MergedAt C r (m + 1)) (he : (mergedExternal C r (m + 1)).card = 3) :
    s.rClosed + s.rTele + 2 ≤ hReal C r := by
  cases H with
  | idle _ _ _ _ _ _ hback _ _ _ =>
    have hh := hback (by simp [hp])
    simp [hpp, frozenMulti] at hh
  | active S hc A hs =>
    have hlo := A.hlo
    have hlast := A.hlast
    have hl := A.last_eq_prev (by omega) (by simp [hcur, frozenMulti]) (by simp [hprev, frozenMulti])
    have hpath := A.rightPath
    rw [hl] at hpath
    have hsp : SpineAngles C r A.lo (m - 1 - A.lo - 1)
        (v10AngleL C r A.lo) (v10AngleR C r A.lo) := by
      apply v10_spine_angles hS (by omega)
      intro i hi
      exact A.hpos _ (by omega) (by omega)
    have hbound := saturated_right_escape_bang_credit hS (lo := A.lo) (n := m - 1 - A.lo - 1)
      (k := s.rTele) (by omega) hsp (GeomSpinePath.restrict hpath le_rfl)
      (by simpa only [show A.lo + (m - 1 - A.lo - 1) + 3 = m + 1 by omega] using ht)
      (by simpa only [show A.lo + (m - 1 - A.lo - 1) + 3 = m + 1 by omega] using hL)
      (by simpa only [show A.lo + (m - 1 - A.lo - 1) + 4 = m + 2 by omega] using hR)
      (by simpa only [show A.lo + (m - 1 - A.lo - 1) + 3 = m + 1 by omega] using he)
    have hd : Disjoint S (win C r A.lo (m - 1 - A.lo - 1 + 5)) := by
      apply Finset.disjoint_left.mpr
      intro j hj hj'
      have := hs j hj
      have := (mem_win.mp hj').1
      omega
    apply (le_hReal_iff _).mpr
    have hh := concCredit_le_cleanConc (hc.union hbound hd)
    convert hh using 1
    push_cast
    ring

/-- A large pair skipped because the raw cursor is already on the right still exceeds
an exhausted finite-table budget, by the preceding macro's stronger geometric support. -/
theorem v10_raw_skipped_bang_guard (hS : CleanStrip C r) {n : ℕ}
    (hend : n + 4 ≤ intLen C r) (ha : (v10RawState C r n).atR.val = 1)
    (hL : v10ColState C r (n + 1) = .st2) (hR : v10ColState C r (n + 2) = .st2)
    (ht : MergedAt C r (n + 1)) (he : (mergedExternal C r (n + 1)).card = 3) :
    (v10RawState C r n).rClosed + (v10RawState C r n).rTele + 1 ≤ hReal C r := by
  cases n with
  | zero => simp [v10RawState, frozenInit] at ha
  | succ n =>
    obtain ⟨hb, hr⟩ := v10RawBranch_spec hS (n := n) (by omega)
    have hmu : frozenMulti (v10ColState C r (n + 2)) = true := by simpa [frozenMulti] using Or.inl hL
    have hat : (v10RawBranch C r n).atR.val = 1 := by
      simpa only [v10RawBranch, v10RawState, frozenAdvance, hL, reduceCtorEq, ite_false] using ha
    have hA := v10_raw_path_accounting hS n (by omega)
    rcases frozenBranch_multi_cases (v10RawState_oneXValid n) hmu hb with hh | hh | hh | hh
    · rw [hh.2.1] at hat
      contradiction
    · rw [hh.2.1] at hat
      contradiction
    · obtain ⟨hp, _, hb3, _, hadd, hat'⟩ := hh
      have ha' : (v10RawState C r n).atR.val ≠ 1 := by
        intro hh
        simp [hat', hh] at hat
      have hbgt : (v10RouteAt C r (n + 1)).budget = .three := (congrArg V10Route.budget hr).symm.trans hb3
      have hp2 : v10ColState C r (n + 1) = .st2 := (v10RawState_prev n).symm.trans hp
      obtain ⟨ht0, he0⟩ := v10RouteAt_bang hS (by omega : 1 ≤ n + 1) (by omega) hp2 hL hbgt
      have hbound := hA.bang_bang_guard hS (by omega) (by omega) hp hp2 hL hR ha' ht0 ht he0 he
      change (v10BranchAt C r (n + 1) (v10RawState C r n)).addTele = _ at hadd
      simpa [v10RawState, frozenAdvance, hL, hadd, ha', Nat.add_assoc] using hbound
    · obtain ⟨hp, hpp, _, _, _, hadd, _, _⟩ := hh
      have hn : 1 ≤ n := by
        cases n with
        | zero => simp [v10RawState, frozenInit] at hpp
        | succ n => omega
      have hp2 : v10ColState C r n = .st2 := by
        cases n with
        | zero => omega
        | succ n => exact (v10RawState_prevPrev n).symm.trans hpp
      have hbound := hA.right_escape_bang_guard hS (by omega) (by omega) hp hpp
        (by simpa only [Nat.add_sub_cancel] using hp2) ((v10RawState_prev n).symm.trans hp) hL hR ht he
      change (v10BranchAt C r (n + 1) (v10RawState C r n)).addTele = _ at hadd
      simpa [v10RawState, frozenAdvance, hL, hadd, Nat.add_assoc] using hbound

/-- A newly set sixty-degree bit without a telescope increment is precisely a skipped
large two-two merge; it cannot arise from a triple-upper column. -/
theorem frozenBranch_zero_sixty {s : FrozenState} {k : ℕ} {c : V10ColState}
    {b : FrozenBranch} (hx : s.OneXValid) (hb : b ∈ frozenBranches s k c)
    (hadd : b.addTele = 0) (h60 : b.set60 = true) :
    s.prev = .st2 ∧ c = .st2 ∧ s.atR.val = 1 ∧ b.budget = .three := by
  have hmulti : frozenMulti c = true := by
    by_contra hn
    have hfalse : frozenMulti c = false := Bool.eq_false_iff.mpr hn
    by_cases hc : c = .st0
    · subst c
      simp [frozenBranches] at hb
      subst b
      contradiction
    · have hmerge : s.prev = .st3 → c = .st1L → b.budget.exists = true := by
        intro _ _
        unfold frozenBranches at hb
        dsimp only at hb
        split_ifs at hb <;> simp_all ; aesop
      have hh := (frozenBranch_quiet hc hfalse hb hmerge).2.1
      rw [hh] at h60
      contradiction
  rcases frozenBranch_multi_cases hx hmulti hb with hh | hh | hh | hh
  · have hc3 : c = .st3 := by cases c <;> simp_all [V10ColState.is3]
    have he := frozenEntry_add s k c
    rw [← hh.1, hadd, hc3] at he
    simp at he
  · omega
  · refine ⟨hh.1, hh.2.1, ?_, hh.2.2.1⟩
    have he := hh.2.2.2.2.1
    rw [hadd] at he
    by_contra h
    simp [h] at he
  · rw [hh.2.2.2.2.2.2.2] at h60
    contradiction

theorem v10_raw_saturation_guard (hS : CleanStrip C r) {n cap : ℕ}
    (hend : n + 4 ≤ intLen C r) (hcap : hReal C r ≤ cap)
    (hsat : (v10RawState C r n).rClosed + (v10RawState C r n).rTele = cap)
    (hadd : (v10RawBranch C r n).addTele = 0) : (v10RawBranch C r n).set60 = false := by
  apply Bool.eq_false_iff.mpr
  intro h60
  obtain ⟨hb, hr⟩ := v10RawBranch_spec hS hend
  obtain ⟨hp, hR, ha, hb3⟩ := frozenBranch_zero_sixty (v10RawState_oneXValid n) hb hadd h60
  have hL := (v10RawState_prev n).symm.trans hp
  have hbudget := (congrArg V10Route.budget hr).symm.trans hb3
  obtain ⟨ht, he⟩ := v10RouteAt_bang hS (by omega : 1 ≤ n + 1) hend hL hR hbudget
  have hh := v10_raw_skipped_bang_guard hS hend ha hL hR ht he
  omega

/-- The telescope part alone is always a lower bound on the updated total. -/
theorem frozenAdvance_add_le (s : FrozenState) (k : ℕ) {c : V10ColState}
    (b : FrozenBranch) (hc : c ≠ .st0) :
    s.rClosed + s.rTele + b.addTele ≤ (frozenAdvance s k c b).total := by
  simp only [frozenAdvance, hc, ite_false, FrozenState.total, runDefect, Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.le_max_left _ _) _

/-- Erasing a dominated sixty flag can only decrease the next arithmetic total. -/
theorem frozenAdvance_clear_sixty_le (s : FrozenState) (k : ℕ) (c : V10ColState)
    (b : FrozenBranch) :
    (frozenAdvance { s with has60 := false } k c b).total ≤ (frozenAdvance s k c b).total := by
  by_cases hc : c = .st0 <;> cases hs : s.has60 <;> cases hb : b.set60 <;>
    simp [frozenAdvance, FrozenState.total, runDefect, hc, hs, hb]

/-- Normalization preserves admission of an actual next step once the geometric
saturation guard has excluded an unpaid new sixty flag. -/
theorem frozenNormalize_advance_budget {cap : ℕ} {s : FrozenState} {k : ℕ}
    {c : V10ColState} {b : FrozenBranch} (hs : s.total ≤ cap)
    (hn : (frozenAdvance s k c b).total ≤ cap)
    (hguard : s.rClosed + s.rTele = cap → b.addTele = 0 → b.set60 = false) :
    (frozenAdvance (frozenNormalize cap s) k c b).total ≤ cap := by
  by_cases hc : c = .st0
  · subst c
    simpa only [frozenAdvance, ite_true, FrozenState.total, runDefect,
      Bool.false_eq_true, ite_false, Nat.max_self, Nat.add_zero] using
      (frozenNormalize_total cap s hs).le.trans hs
  by_cases hsum : s.rClosed + s.rTele = cap
  · have ha : b.addTele = 0 := by have hh := frozenAdvance_add_le s k b hc; omega
    have hb := hguard hsum ha
    have hf : (frozenAdvance { s with rClosed := cap, rTele := 0, has60 := false } k c b).total ≤ cap := by
      simp [frozenAdvance, hc, FrozenState.total, runDefect, ha, hb]
    by_cases hk : 2 ≤ s.rTele <;> simpa [frozenNormalize, hk, hsum] using hf
  · by_cases hk : 2 ≤ s.rTele
    · simpa [frozenNormalize, hk, hsum] using (frozenAdvance_clear_sixty_le s k c b).trans hn
    · simpa [frozenNormalize, hk, hsum] using hn

/-- The branch function depends on counters only through their corrected total. -/
theorem frozenBranches_replace_budget (s : FrozenState) (rc rt : ℕ) (h60 : Bool)
    (k : ℕ) (c : V10ColState)
    (ht : ({ s with rClosed := rc, rTele := rt, has60 := h60 } : FrozenState).total = s.total) :
    frozenBranches { s with rClosed := rc, rTele := rt, has60 := h60 } k c = frozenBranches s k c := by
  unfold frozenBranches frozenEntry FrozenState.ageStep
  simp only [ht]

/-- Normalization changes exactly the three accounting fields. -/
theorem frozenNormalize_budgetOnly (cap : ℕ) (s : FrozenState) :
    frozenNormalize cap s = { s with
      rClosed := (frozenNormalize cap s).rClosed
      rTele := (frozenNormalize cap s).rTele, has60 := (frozenNormalize cap s).has60 } := by
  unfold frozenNormalize
  split_ifs <;> dsimp only <;> split_ifs <;> rfl

theorem frozenNormalize_branches (cap : ℕ) (s : FrozenState) (k : ℕ) (c : V10ColState)
    (hs : s.total ≤ cap) : frozenBranches (frozenNormalize cap s) k c = frozenBranches s k c := by
  have ht := frozenNormalize_total cap s hs
  conv_lhs => rw [frozenNormalize_budgetOnly]
  apply frozenBranches_replace_budget
  rwa [← frozenNormalize_budgetOnly]

theorem frozenNormalize_compatible (cap : ℕ) (s : FrozenState) (c : V10ColState) :
    frozenCompatible (frozenNormalize cap s) c = frozenCompatible s c := by
  rw [frozenNormalize_budgetOnly]
  rfl

theorem frozenNormalize_params (cap : ℕ) (s : FrozenState) (c : V10ColState) (b : FrozenBranch) :
    b.params (frozenNormalize cap s) c = b.params s c := by
  rw [frozenNormalize_budgetOnly]
  rfl

theorem frozenNormalize_init (cap : ℕ) (c : V10ColState) (h : (frozenInit c).total ≤ cap) :
    frozenNormalize cap (frozenInit c) = frozenInit c := by
  cases c <;> simp_all [frozenNormalize, frozenInit, FrozenState.total, runDefect, V10ColState.is3]
  omega

/-- Actual guarded updates commute with finite-table canonicalization. -/
theorem frozenNormalize_advance {cap : ℕ} {s : FrozenState} {k : ℕ}
    {c : V10ColState} {b : FrozenBranch} (hs : s.total ≤ cap)
    (hn : (frozenAdvance s k c b).total ≤ cap)
    (hguard : s.rClosed + s.rTele = cap → b.addTele = 0 → b.set60 = false) :
    frozenNormalize cap (frozenAdvance (frozenNormalize cap s) k c b) =
      frozenNormalize cap (frozenAdvance s k c b) := by
  by_cases hc : c = .st0
  · subst c
    have ht := frozenNormalize_total cap s hs
    have he := frozenNormalize_budgetOnly cap s
    have ht' : ({ s with
        rClosed := (frozenNormalize cap s).rClosed
        rTele := (frozenNormalize cap s).rTele, has60 := (frozenNormalize cap s).has60 } : FrozenState).total = s.total := by
      rwa [← he]
    conv_lhs => rw [he]
    simp only [frozenAdvance, frozenNextOneX, ite_true, reduceCtorEq, ite_false, ht']
  by_cases hsum : s.rClosed + s.rTele = cap
  · have ha : b.addTele = 0 := by have hh := frozenAdvance_add_le s k b hc; omega
    have hb := hguard hsum ha
    by_cases hk : 2 ≤ s.rTele <;>
      simp [frozenNormalize, frozenAdvance, frozenNextOneX, hc, ha, hb, hk, hsum]
  · by_cases hk : 2 ≤ s.rTele
    · have hk' : 2 ≤ s.rTele + b.addTele := by omega
      simp [frozenNormalize, frozenAdvance, frozenNextOneX, hc, hk, hk', hsum]
    · simp only [frozenNormalize, hk, ite_false, hsum]

noncomputable def v10ExactState (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (cap n : ℕ) : FrozenState := frozenNormalize cap (v10RawState C r n)

/-- The geometry-selected branches are admitted by the exact normalized finite-table
transition function, including at saturated budgets. -/
theorem v10_exact_transition (hS : CleanStrip C r) {cap n : ℕ}
    (hend : n + 4 ≤ intLen C r) (hcap : hReal C r ≤ cap) :
    (v10RawBranch C r n, v10ExactState C r cap (n + 1)) ∈
      frozenTransitions cap (v10ExactState C r cap n) (n + 2) (v10ColState C r (n + 2)) := by
  have hs := (v10_full_raw_rdef_le_hReal hS n (by omega)).trans hcap
  have hn := (v10_full_raw_rdef_le_hReal hS (n + 1) (by omega)).trans hcap
  have hg := v10_raw_saturation_guard hS hend hcap
  have hb := (v10RawBranch_spec hS hend).1
  have hcompat := v10RawState_compatible hS hend
  have hnext : (frozenAdvance (v10RawState C r n) (n + 2) (v10ColState C r (n + 2))
      (v10RawBranch C r n)).total ≤ cap := hn
  have hn' := frozenNormalize_advance_budget hs hnext hg
  have he := frozenNormalize_advance hs hnext hg
  unfold frozenTransitions v10ExactState
  rw [frozenNormalize_compatible, hcompat]
  simp only [ite_true]
  apply List.mem_map.mpr
  refine ⟨v10RawBranch C r n, List.mem_filter.mpr ⟨?_, decide_eq_true hn'⟩, ?_⟩
  · rwa [frozenNormalize_branches cap _ _ _ hs]
  · exact congrArg (Prod.mk (v10RawBranch C r n)) he

/-- An oracle-free normalized control trace for every clean geometric prefix. -/
theorem v10_exact_trace (hS : CleanStrip C r) {cap L : ℕ}
    (hend : L + 3 ≤ intLen C r) (hcap : hReal C r ≤ cap) :
    FrozenTrace cap (fun n => v10ColState C r (n + 1)) (v10ExactState C r cap)
      (v10RawBranch C r) L := by
  have hinit := (v10_full_raw_rdef_le_hReal hS 0 (by omega)).trans hcap
  refine ⟨?_, ?_, ?_⟩
  · exact frozenNormalize_init cap _ hinit
  · exact (frozenNormalize_total cap _ hinit).le.trans hinit
  · intro n hn
    exact v10_exact_transition hS (by omega) hcap

/-- The actual normalized trajectory obeys the requested real-defect budget at each prefix. -/
theorem v10_exact_state_budget (hS : CleanStrip C r) {cap n : ℕ}
    (hend : n + 3 ≤ intLen C r) (hcap : hReal C r ≤ cap) :
    (v10ExactState C r cap n).total ≤ hReal C r := by
  have hh := v10_full_raw_rdef_le_hReal hS n hend
  exact (frozenNormalize_total cap _ (hh.trans hcap)).le.trans hh

/-- A reachable-table certificate supplies the exact actual geometric edge, with no
caller-provided trace, path, or transition-admission hypothesis. -/
theorem v10_exact_table_edge (hS : CleanStrip C r) (T : FixPoolTable)
    (ctrlOf : FrozenState → ℕ) {cap n : ℕ} (allowedFirst : V10ColState → Prop)
    (hcov : FrozenReachableTableCovers T ctrlOf cap allowedFirst)
    (hfirst : allowedFirst (v10ColState C r 1))
    (hend : n + 4 ≤ intLen C r) (hcap : hReal C r ≤ cap) :
    (ctrlOf (v10ExactState C r cap n), ctrlOf (v10ExactState C r cap (n + 1)),
      (v10RawBranch C r n).params (v10RawState C r n) (v10ColState C r (n + 2))) ∈ T.edges := by
  have htrace := v10_exact_trace hS (L := n + 1) (by omega) hcap
  have hre := htrace.reachable allowedFirst hfirst (show n ≤ n + 1 by omega)
  have hh := hcov _ _ hre _ _ _ (htrace.step n (by omega))
  simpa only [v10ExactState, frozenNormalize_params] using hh

#print axioms v10_stepCol_mem_of_source
#print axioms v10_exact_state_budget
#print axioms v10_exact_table_edge

#print axioms frozenNormalize_advance
#print axioms v10_exact_transition
#print axioms v10_exact_trace

#print axioms frozenBranches_replace_budget
#print axioms frozenNormalize_budgetOnly
#print axioms frozenNormalize_branches
#print axioms frozenNormalize_compatible
#print axioms frozenNormalize_params
#print axioms frozenNormalize_init

#print axioms v10_raw_saturation_guard
#print axioms frozenAdvance_add_le
#print axioms frozenAdvance_clear_sixty_le
#print axioms frozenNormalize_advance_budget

#print axioms v10_raw_skipped_bang_guard
#print axioms frozenBranch_zero_sixty

#print axioms V10PathAccounting.bang_bang_guard
#print axioms V10PathAccounting.right_escape_bang_guard

#print axioms V10PathAccounting.step
#print axioms v10RawState_reqRoute
#print axioms v10_raw_path_accounting
#print axioms v10_full_raw_rdef_le_cleanConc
#print axioms v10_full_raw_rdef_le_hReal

#print axioms V10ActivePaths.multi

#print axioms V10ActivePaths.finish_left
#print axioms ComponentSixty.column
#print axioms ComponentSixty.bang
#print axioms V10ActivePaths.sixty_next

#print axioms frozenEntryBase_hasR
#print axioms frozenBranch_multi_cases

#print axioms frozenEntry_add
#print axioms V10ActivePaths.entry_left

#print axioms V10ActivePaths.last_eq_prev
#print axioms V10ActivePaths.finish_multi

#print axioms v10_path_accounting_from_idle

#print axioms frozenBranch_before_multi

#print axioms V10ActivePaths.quiet

#print axioms V10Path.right_escape
#print axioms V10Path.left_escape
#print axioms v10Upper_nonempty_of_ne_zero
#print axioms V10ActivePaths.last_eq
#print axioms frozenBranch_quiet

#print axioms v10RouteAt_right_escape
#print axioms v10RouteAt_left_escape
#print axioms v10RouteAt_bang
#print axioms ComponentSixty.mono
#print axioms V10Path.carry
#print axioms V10Path.inside_two
#print axioms V10Path.inside_three
#print axioms V10Path.unmerged
#print axioms V10Path.inside_oneX
#print axioms V10Path.bang

#print axioms V10ActivePaths.start
#print axioms v10_path_accounting_init
#print axioms V10PathAccounting.totalCredit_support
#print axioms V10PathAccounting.close_zero

#print axioms V10ActivePaths.credit
#print axioms V10PathAccounting.totalCredit
#print axioms V10PathAccounting.le_hReal

#print axioms GeomSpineArc.forward
#print axioms GeomSpineArc.restrict
#print axioms GeomSpinePath.forward
#print axioms GeomSpinePath.restrict
#print axioms GeomSpinePath.appendArc
#print axioms GeomSpinePath.carry
#print axioms GeomSpinePath.inside_two
#print axioms GeomSpinePath.inside_three
#print axioms GeomSpinePath.unmerged
#print axioms GeomSpinePath.inside_oneX
#print axioms v10_spine_angles
#print axioms v10RightPoint_angle
#print axioms v10LeftPoint_angle

#print axioms frozenAdvance_oneXValid
#print axioms frozenBranch_reqNext
#print axioms v10BranchAt_spec
#print axioms v10RawState_prev
#print axioms v10RawState_prevPrev
#print axioms v10RawState_oneXValid
#print axioms v10RawState_back
#print axioms v10RawBranch_spec
#print axioms v10RawState_reqNext
#print axioms v10RawState_compatible
#print axioms v10_exact_raw_trace

#print axioms frozenTransition_oneXValid
#print axioms FrozenTrace.oneXValid
#print axioms frozenEntry_two_zero
#print axioms frozenBranches_routes
#print axioms exists_frozenBranch_route
#print axioms v10RouteAt_mem_choices

#print axioms v10RightPoint_mem
#print axioms v10LeftPoint_mem
#print axioms v10RouteAt_star_budget
#print axioms v10RouteAt_right_star
#print axioms v10RouteAt_left_star
#print axioms v10RouteAt_charged

#print axioms v10SlotSet_subset
#print axioms v10Upper_subset_slots
#print axioms v10_merged_charged_three
#print axioms v10_mergedSupport_disjoint
#print axioms upper_before_right_singleton_not_support
#print axioms upper_after_left_singleton_not_support
#print axioms v10RouteAt_exists_iff
#print axioms v10RouteAt_budget_range

#print axioms v10ChosenSpan_exists
#print axioms v10_positive_of_slot
#print axioms v10LeftSlot_isSome
#print axioms v10RightSlot_isSome
#print axioms v10LeftSlot_mem
#print axioms v10RightSlot_mem
#print axioms v10SlotSet_eq
#print axioms v10SlotSet_external_card
#print axioms v10RightSlot_merge
#print axioms v10LeftSlot_merge
#print axioms v10_q_charged

#print axioms GeomSpineArc.mono
#print axioms GeomSpinePath.mono
#print axioms GeomSpinePath.trans
#print axioms saturated_bang_bang_credit
#print axioms saturated_right_escape_bang_credit

#print axioms upper_adj_next_iff
#print axioms upper_adj_prev_iff
#print axioms merged_has_slots
#print axioms merged_has_left_slot
#print axioms v10_both_slots_card
#print axioms SpanUpperAngles.right_not_prev
#print axioms SpanUpperAngles.left_not_next
#print axioms upper_not_next_of_unmerged
#print axioms upper_not_prev_of_unmerged

#print axioms SpanUpperAngles.bounds
#print axioms SpanUpperAngles.right_merge_all
#print axioms SpanUpperAngles.left_merge_all

#print axioms v10ModeledUpper_subset
#print axioms SpanUpperAngles.sl_ne
#print axioms v10_remaining_upper_card
#print axioms v10_q_charged_exact
#print axioms v10_q_charged_zero
#print axioms spineAngles_exists
#print axioms concCredit_enlarge
#print axioms ComponentSixty.credit
#print axioms geometric_component_budget
#print axioms geometric_path_budget_le_hReal
#print axioms GeomSpineArc.drop
#print axioms GeomSpinePath.drop
#print axioms GeomSpinePath.half_credit
#print axioms GeomSpinePath.concCredit
#print axioms v10_two_bang_geometry_strict
#print axioms SpanUpperAngles.two_bounds
#print axioms v10_two_bang_angle
#print axioms SpanUpperAngles.upper_two
#print axioms SpanUpperAngles.right_merge
#print axioms SpanUpperAngles.left_merge
#print axioms merged_far_upper
#print axioms SpanUpperAngles.left_far_merged
#print axioms upper_disjoint_of_gap
#print axioms merged_right_rep
#print axioms upper_merged_projection
#print axioms upper_far_merged
#print axioms left_flank_far_merged
#print axioms SpanUpperAngles.strict
#print axioms SpanUpperAngles.flank_angles
#print axioms PrefixPrepay.SoundDP10Pre.of_leShiftZero
#print axioms PrefixPrepay.remembered_merge_step_sound
#print axioms PrefixPrepay.frozen_raw_step_sound
#print axioms PrefixPrepay.frozen_reachable_fixpoint_run
#print axioms upper_sector
#print axioms upper_far_q_left
#print axioms upper_far_q_right
#print axioms upper_far_p_left
#print axioms upper_far_p_right
#print axioms upper_ne_p
#print axioms upper_ne_q
#print axioms upper_not_runFuture
#print axioms PrefixPrepay.Coverage.preSwap
#print axioms PrefixPrepay.Coverage.restore
#print axioms upper_not_preBody_proc
#print axioms upper_not_protected
#print axioms PrefixPrepay.SoundDP10Pre.preSwap
#print axioms PrefixPrepay.RealizesPre.mono
#print axioms PrefixPrepay.SoundDP10Pre.mono_leBool
#print axioms PrefixPrepay.SoundPool10Pre.forget
#print axioms PrefixPrepay.SoundPool10Pre.preSwap
#print axioms PrefixPrepay.prefix_contact_charged
#print axioms PrefixPrepay.soundPool10Pre_of_checkFixEdge
#print axioms PrefixPrepay.SoundDP10Pre.nil
#print axioms PrefixPrepay.SoundDP10Pre.insertMax
#print axioms PrefixPrepay.SoundDP10Pre.merge
#print axioms PrefixPrepay.SoundDP10Pre.stepCol_of_entry
#print axioms PrefixPrepay.SoundDP10Pre.stepCol
#print axioms PrefixPrepay.RealizesPre.forget
#print axioms PrefixPrepay.SoundDP10Pre.forget
#print axioms merged_charged_le_three_of_deg5
#print axioms merged_three_three_charged_le_three
#print axioms merged_charged_le_three
#print axioms mergedCommon_left
#print axioms mergedCommon_right
#print axioms merged_deg6_left_flank
#print axioms merged_deg6_right_flank
#print axioms merged_deg6_upper_counts
#print axioms merged_deg6_states
#print axioms merged_singleton_deg_le_five
#print axioms merged_parents_subset
#print axioms mergedExternal_le_three_of_deg5
#print axioms upper_ne_parents
#print axioms mergedExternal_le_two_of_deg6
#print axioms mergedExternal_le_three
#print axioms mergedExternal_eq_three_deg_five
#print axioms mergedExternal_le_two_of_extra
#print axioms mergedExternal_eq_three_support
#print axioms mergedExternal_eq_three_left_nonadj
#print axioms mergedExternal_eq_three_right_nonadj
#print axioms mergedBudget_two_or_three
#print axioms mergedExternal_le_budget
#print axioms mergedBudget_three_iff
#print axioms merged_charged_le_budget
#print axioms merged_left_state
#print axioms merged_right_state
#print axioms merged_pair_states
#print axioms merged_iff_states
#print axioms not_merged_of_incompatible
#print axioms merged_conc_lt_pi_div_three
#print axioms unit_angle_gap
#print axioms merged_unit_sector
#print axioms merged_coordinates
#print axioms mergedExternal_sector
#print axioms mergedExternal_three_angles
#print axioms merged_left_other_angle
#print axioms merged_right_other_angle
#print axioms v10_two_bang_geometry
#print axioms v10_two_bang_conc
#print axioms v10_two_bang_credit
#print axioms positiveUpperAngles_nonempty
#print axioms positiveUpperAngles_phase
#print axioms positive_upper_base_credit
#print axioms v10_oneX_chain_credit
#print axioms v10_two_bang_le_hReal
#print axioms v10_two_two_budget_of_hReal_le_one
#print axioms v10_oneX_chain_le_hReal
#print axioms v10Upper_ne_four
#print axioms st3_merges_sqrt3
#print axioms st3_merges_not_adj
#print axioms runDefect_credit
#print axioms concCredit_biUnion
#print axioms runSupport_disjoint
#print axioms segmented_runDefect_le_hReal
#print axioms st3_disjoint_credit_excluded
#print axioms two_bang_disjoint_credit_excluded
#print axioms merged_charged_le_two_of_reserved
#print axioms merged_charged_le_two_of_route
#print axioms spanUpperAngles_nonempty
#print axioms spanUpperAngles_phase
#print axioms positive_upper_span_credit
#print axioms MergedTCoreU.hpPrev
#print axioms MergedTCoreU.closed_far
#print axioms MergedTCoreU.fut_not_deferred
#print axioms MergedTCoreU.sep_future
#print axioms MergedTCoreU.reserved_far
#print axioms MergedTCoreU.q_nbs
#print axioms MergedTCore.toCoreU
#print axioms MergedTCoreU.toCore
#print axioms MergedTRunInv.toInvU
#print axioms MergedTRunInvU.toInv
#print axioms mergedTCoreU_reserve
#print axioms mergedTTrajU_edge_sound
#print axioms mergedTRunInvU_reserve
#print axioms MergedTTrajU.params_eq_old

#print axioms frozenBudget_range
#print axioms frozen_qExt_range
#print axioms runDefect_clear
#print axioms frozenNormalize_total
#print axioms frozenNormalize_inOneX
#print axioms frozenAdvance_zero_total
#print axioms frozenTransition_budget
#print axioms frozen_closed_flanks
#print axioms frozen_params_eq_of_not_three
#print axioms frozen_physical_edge_sound

#print axioms remembered_merge_entry_le
#print axioms remembered_merge_step_sound
#print axioms frozen_raw_step_sound
#print axioms frozen_raw_edge_sound

#print axioms frozenNormalize_prev
#print axioms frozenNormalize_busy
#print axioms frozenEntry_busy
#print axioms frozenBranch_busy
#print axioms frozenTransition_iff
#print axioms frozenTransition_prev
#print axioms frozenTransition_busy
#print axioms FrozenTrace.prev
#print axioms FrozenTrace.budget
#print axioms FrozenTrace.busy
#print axioms frozen_leftFree_witness
#print axioms frozen_rightFree_witness
#print axioms frozen_fixpoint_run

#print axioms FrozenTrace.reachable
#print axioms frozen_reachable_fixpoint_run

#print axioms three_unit_dist_sq
#print axioms three_unit_arc_le
#print axioms three_unit_arc_lt
#print axioms arcSq_eq_dist
#print axioms arcSq_interpolate

#print axioms escape_vertex_one
#print axioms escape_vertex_two

#print axioms escape_vertex_three
#print axioms escape_triangle_lt
#print axioms escape_angle_bound

#print axioms mergedExternal_extremes
#print axioms merged_next_displacement
#print axioms v10_right_escape_angle

#print axioms v10_left_escape_angle

#print axioms v10_right_escape_half_credit
#print axioms v10_left_escape_half_credit
#print axioms v10_right_escape_credit
#print axioms v10_left_escape_credit

#print axioms merged_deg6_conc_zero
#print axioms merged_three_three_deg_le_five

end Erdos1066.Lower19_72.OuterV10Exec
