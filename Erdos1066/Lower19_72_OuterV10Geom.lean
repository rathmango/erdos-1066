module

public import Erdos1066.Lower19_72_OuterV10Traj

@[expose] public section

/-!
# Geometric `v10` Merged-`t` Trajectory (`OuterV10Geom`)

Fourth layer on top of `OuterMergedT` / `OuterMergedTExec` / `OuterV10Traj`: the
NON-conservative merged-`t` trajectory of a clean strip is CONSTRUCTED from the point set, and
the per-column oracle `htraj` of `OuterV10Traj.s3_v10_fixpoint_winInv2_step` is discharged.

* **Section 1 (interval geometry):** `MergedAt C r j` (the rhombus vertex
  `mergedApex C r j = q_j + q_{j+1} - p_{j+1}` is a point of `M.X` other than `p_{j+1}`),
  its turning-angle bound `mergedAt_hang`, and the complete separation table of a merged apex
  inside a clean interval: `p_far_merged`, `merged_far_p`, `merged_base_far`, `q_far_merged`,
  `merged_far_q`, `merged_far_merged`, `merged_ne_of_lt`, `merged_ne_p`, `merged_ne_q`.
* **Section 2 (trajectory):** merge bits `mb`, reserved sets `geomU`, the geometric trajectory
  `geomTraj` (merged apex `t_{1+k}` at every column `1 ≤ k < L` where it exists and lies in the
  admissible set `A`), its `v10` parameters (`geomParams`, `geomTraj_params_zero/succ`), table
  edges (`geomTraj_edges`).
* **Section 3 (column data & reservation):** `geom_colData` — the FULL `MergedTColData` of every
  column of `geomTraj` is derived from the run invariant (no caller-supplied geometry:
  `te ≤ 4`, `q_ext_k ≤ 3`, `close_t_now = false`), and `geom_reserveOK` — `ReserveOK` of the
  reserved set at column `1` whenever every apex of `A` is separated from the processed prefix.
* **Section 4 (window level):** `merged_far_cleanWx` (`WindowChordFree`), the trajectory
  existence theorem `exists_v10_mergedTTraj`, the oracle-free unbounded `S3` executors
  `s3_hi_geom_winInv2_step_{std,m1}_{std,m1In}` (NO `htraj`, NO `ReserveOK`, NO `MergedTColData`,
  NO geometric hypothesis beyond the clean strip) and the single-interval elimination
  `clean_v10_refute_single`. In the executors `A` is chosen AFTER the first column: the set of
  all points of `M.X` not adjacent to the processed prefix and different from the pending left
  flank, so `ReserveOK` holds by construction.

## Scope (what is NOT in this file) — honest audit

* **Which apices are merged.** A merged apex `t_j` is reserved (and enters the DP as a
  selectable vertex) only if `j ≥ 2` and it is not adjacent to any vertex processed before the
  run (and is not the pending left flank); the other apices stay conservatively charged. That
  EVERY merged apex of a clean interval satisfies this separation (true geometrically, by the
  chord-free prefix bound `PreBodyStd.hdeep`) is NOT proved here: the public first-column
  lemmas hide `F1.proc`. Soundness does not depend on it.
* **Strength.** The table hypotheses of the executors range over ALL merge-bit patterns
  (`he : ∀ a b c`, `hexit : ∀ a`), including the all-`false` (conservative) pattern, so by
  themselves these executors cannot certify more than the conservative ones: the link between
  an UNMERGED column and concavity credit (the real-defect counter `rdef`) is missing.
* The trajectory merges the apex `t_m` only at columns `m ≥ 2` (the first column is the
  conservative `CleanV10` column), uses NO open flanks (`s_k`, `r_k` stay charged), and the
  uniform bounds `te ≤ 4`, `q_ext_k ≤ 3`; the exact `v10` state classification
  (`colStateOfGeom`), `te ∈ {2, 3}`, `q_ext_k = 1` on `st1X` and the real-defect counter
  `rdef` with its concavity credits are NOT in this file.
* The `.m1In` exits use `st3 = true` (no `q_ext ≤ 2` claim on the last apex).
* Part 3 of the spec (`m5i` with `L4 = 1` / `R4 = 1` / `ext_u5 = 1` hexagon, `mnti` with
  `L4 = 0` / `R4 = 0`, non-conservative corner sides) is NOT in this file.
-/

namespace Erdos1066.Lower19_72.OuterV10Geom

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.GeomBook
open Erdos1066.Lower19_72.ConeChord
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.CertCheck
open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPRun (DP10 RunFrontier SoundDP10 RunColStep insOpt)
open Erdos1066.Lower19_72.DPM1
open Erdos1066.Lower19_72.DPBridge
open Erdos1066.Lower19_72.DPCorner
open Erdos1066.Lower19_72.DPRuleCheck hiding poolCloseS13
open Erdos1066.Lower19_72.DPPeriodicity
open Erdos1066.Lower19_72.DPEval
open Erdos1066.Lower19_72.OuterDecomp
open Erdos1066.Lower19_72.OuterChord
open Erdos1066.Lower19_72.OuterInterval
open Erdos1066.Lower19_72.OuterStripGeo
open Erdos1066.Lower19_72.OuterColGeo
open Erdos1066.Lower19_72.OuterClose
open Erdos1066.Lower19_72.OuterChordBridge
open Erdos1066.Lower19_72.OuterExactOffset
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
open Erdos1066.Lower19_72.OuterCleanRun
open Erdos1066.Lower19_72.OuterMidCorner
open Erdos1066.Lower19_72.OuterCleanV10
open Erdos1066.Lower19_72.OuterGeomDischarge
open Erdos1066.Lower19_72.OuterMergedT
open Erdos1066.Lower19_72.OuterMergedTExec
open Erdos1066.Lower19_72.OuterCornerBridge
open Erdos1066.Lower19_72.OuterMntiExec
open Erdos1066.Lower19_72.OuterV10Traj

/-! ## Section 1: Geometry of Merged Apices in a Clean Interval -/

/-- A clean strip: monotone interval (`intTEff ≤ 5π/6`), all interior boundary vertices of
degree `4`, all edges triangular. -/
structure CleanStrip {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) : Prop where
  hT : intTEff C r ≤ 5 * Real.pi / 6
  hdeg : ∀ j, 1 ≤ j → j < intLen C r → (unitNbs M.X (ivP C r j)).card = 4
  htri : ∀ j, j < intLen C r → isTriEdge M.X C (intVert C r j)

/-- **The merged apex `t_j` exists:** the rhombus vertex `q_j + q_{j+1} - p_{j+1}` is a point of
`M.X` other than `p_{j+1}` (equivalently: `q_j`, `q_{j+1}` have a common unit neighbor other than
`p_{j+1}`, see `OuterMergedT.shared_upper_eq_mergedApex`). -/
def MergedAt {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (j : ℕ) : Prop :=
  mergedApex C r j ∈ M.X ∧ mergedApex C r j ≠ ivP C r (j + 1)

/-- `x ∈ insOpt o s ↔ o = some x ∨ x ∈ s`. -/
theorem mem_insOpt {o : Option Plane} {s : Finset Plane} {x : Plane} :
    x ∈ insOpt o s ↔ o = some x ∨ x ∈ s := by
  classical
  unfold insOpt
  cases o with
  | none => simp
  | some v =>
    simp only [Finset.mem_insert, Option.some.injEq]
    constructor
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h

/-- A merged apex is a unit neighbor of its left parent `q_j`. -/
theorem mergedApex_dist_left {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (j : ℕ) : dist (ivQ C r j) (mergedApex C r j) = 1 := by
  have h := (ivQ_dists C r (j + 1)).1
  have e : ivQ C r j - mergedApex C r j = ivP C r (j + 1) - ivQ C r (j + 1) := by
    unfold mergedApex; abel
  rw [dist_eq_norm, e, ← dist_eq_norm]
  exact h

/-- A merged apex is a unit neighbor of its right parent `q_{j+1}`. -/
theorem mergedApex_dist_right {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (j : ℕ) : dist (ivQ C r (j + 1)) (mergedApex C r j) = 1 := by
  have h := (ivQ_dists C r j).2
  have e : ivQ C r (j + 1) - mergedApex C r j = ivP C r (j + 1) - ivQ C r j := by
    unfold mergedApex; abel
  rw [dist_eq_norm, e, ← dist_eq_norm]
  exact h

/-- **Turning-angle bound of a merged apex (interval frame).** If `t_j` exists over the clean
vertex `p_{j+1}`, the heading drop at `p_{j+1}` is at most `π/3`. -/
theorem mergedAt_hang {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)}
    (hS : CleanStrip C r) {j : ℕ} (hj : j + 2 ≤ intLen C r) (hm : MergedAt C r j) :
    walkAngle C (deg3Idx C r) j - walkAngle C (deg3Idx C r) (j + 1) ≤ Real.pi / 3 := by
  have hclean : Erdos1066.Lower19_72.OuterPentagonCredits.CleanAt C r j :=
    ⟨hS.hdeg (j + 1) (by omega) (by omega), hS.htri (j + 1) (by omega), hS.htri j (by omega)⟩
  have h := (Erdos1066.Lower19_72.OuterPentagonCredits.cleanAt_conc_le_600_of_merged hclean
    hm.1 hm.2).2
  rw [← Erdos1066.Lower19_72.OuterTurnBridge.pi_div_three_eq_ddeg,
    Erdos1066.Lower19_72.OuterPentagonCredits.intConc_eq_walkAngle_sub] at h
  exact h

/-- `p_i` (`i ≤ j`) is not adjacent to the merged apex `t_j`. -/
theorem p_far_merged {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)}
    (hS : CleanStrip C r) {i j : ℕ} (hij : i ≤ j) (hj : j + 2 ≤ intLen C r)
    (hm : MergedAt C r j) :
    dist (ivP C r i) (mergedApex C r j) ≠ 1 ∧ ivP C r i ≠ mergedApex C r j := by
  have h := interval_p_tApex_dist_gt_one_right C r hS.hT (j₁ := i) (j₂ := j + 1) (by omega)
    (by omega) (by rw [Nat.add_sub_cancel]; exact mergedAt_hang hS hj hm)
  simp only [Nat.add_sub_cancel] at h
  exact ⟨h.2.1, h.2.2⟩

/-- The merged apex `t_j` is not adjacent to `p_i` (`j + 2 ≤ i ≤ D`). -/
theorem merged_far_p {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)}
    (hS : CleanStrip C r) {i j : ℕ} (hji : j + 2 ≤ i) (hi : i ≤ intLen C r)
    (hm : MergedAt C r j) :
    dist (mergedApex C r j) (ivP C r i) ≠ 1 ∧ mergedApex C r j ≠ ivP C r i := by
  have h := interval_p_tApex_dist_gt_one_left C r hS.hT (j₁ := j + 1) (j₂ := i) (by omega)
    (by omega) hi (by rw [Nat.add_sub_cancel]; exact mergedAt_hang hS (by omega) hm)
  simp only [Nat.add_sub_cancel] at h
  exact ⟨h.2.1, h.2.2⟩

/-- `q_i` (`i + 1 ≤ j`) is not adjacent to the merged apex `t_j`. -/
theorem q_far_merged {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)}
    (hS : CleanStrip C r) {i j : ℕ} (hij : i + 1 ≤ j) (hj : j + 2 ≤ intLen C r)
    (hm : MergedAt C r j) :
    dist (ivQ C r i) (mergedApex C r j) ≠ 1 ∧ ivQ C r i ≠ mergedApex C r j := by
  have h := interval_q_tApex_dist_gt_one_right C r hS.hT (j₁ := i) (j₂ := j + 1) (by omega)
    (by omega) (by rw [Nat.add_sub_cancel]; exact mergedAt_hang hS hj hm)
  simp only [Nat.add_sub_cancel] at h
  exact ⟨h.2.1, h.2.2⟩

/-- The merged apex `t_j` is not adjacent to `q_i` (`j + 2 ≤ i < D`). -/
theorem merged_far_q {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)}
    (hS : CleanStrip C r) {i j : ℕ} (hji : j + 2 ≤ i) (hi : i < intLen C r)
    (hm : MergedAt C r j) :
    dist (mergedApex C r j) (ivQ C r i) ≠ 1 ∧ mergedApex C r j ≠ ivQ C r i := by
  have h := interval_q_tApex_dist_gt_one_left C r hS.hT (j₁ := j + 1) (j₂ := i) (by omega)
    (by omega) hi (by rw [Nat.add_sub_cancel]; exact mergedAt_hang hS (by omega) hm)
  simp only [Nat.add_sub_cancel] at h
  exact ⟨h.2.1, h.2.2⟩

/-- Two merged apices at index distance `≥ 2` are not adjacent. -/
theorem merged_far_merged {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)}
    (hS : CleanStrip C r) {i j : ℕ} (hij : i + 2 ≤ j) (hj : j + 2 ≤ intLen C r)
    (hmi : MergedAt C r i) (hmj : MergedAt C r j) :
    dist (mergedApex C r i) (mergedApex C r j) ≠ 1 ∧ mergedApex C r i ≠ mergedApex C r j := by
  have h := interval_tApex_tApex_dist_gt_one C r hS.hT (j₁ := i + 1) (j₂ := j + 1) (by omega)
    (by omega) (by omega)
    (by rw [Nat.add_sub_cancel]; exact mergedAt_hang hS (by omega) hmi)
    (by rw [Nat.add_sub_cancel]; exact mergedAt_hang hS hj hmj)
  simp only [Nat.add_sub_cancel] at h
  exact ⟨h.2.1, h.2.2⟩

/-- Merged apices at different indices are different points. -/
theorem merged_ne_of_lt {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)}
    (hS : CleanStrip C r) {j j' : ℕ} (hlt : j < j') (hj' : j' + 3 ≤ intLen C r)
    (hm : MergedAt C r j) : mergedApex C r j ≠ mergedApex C r j' := by
  intro he
  have h1 := mergedApex_dist_right C r j'
  have h2 := (merged_far_q hS (i := j' + 1) (by omega) (by omega) hm).1
  exact h2 (by rw [he, dist_comm]; exact h1)

/-- The merged apex `t_j` is not adjacent to the clean vertex `p_{j+1}` below it. -/
theorem merged_base_far {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)}
    (hS : CleanStrip C r) {j : ℕ} (hj : j + 2 ≤ intLen C r) (hm : MergedAt C r j) :
    dist (ivP C r (j + 1)) (mergedApex C r j) ≠ 1 := by
  classical
  intro hd
  have hnb : unitNbs M.X (ivP C r (j + 1)) =
      {ivP C r j, ivP C r (j + 2), ivQ C r j, ivQ C r (j + 1)} := by
    have h := (deg4_tri_tri_unitNbs C (intVert C r (j + 1)) (hS.hdeg (j + 1) (by omega) (by omega))
      (by rw [prev_intVert_succ]; exact hS.htri j (by omega))
      (hS.htri (j + 1) (by omega))).2.2.2.2.2.2.2
    rw [prev_intVert_succ, next_intVert] at h
    exact h
  have hmem : mergedApex C r j ∈ unitNbs M.X (ivP C r (j + 1)) :=
    Finset.mem_filter.mpr ⟨hm.1, hd⟩
  rw [hnb] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h | h
  · exact (p_far_merged hS le_rfl hj hm).2 h.symm
  · exact (merged_far_p hS le_rfl hj hm).2 h
  · have h1 := mergedApex_dist_left C r j
    rw [h, dist_self] at h1
    exact zero_ne_one h1
  · have h1 := mergedApex_dist_right C r j
    rw [h, dist_self] at h1
    exact zero_ne_one h1

/-- A merged apex is not a boundary vertex of its interval. -/
theorem merged_ne_p {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)}
    (hS : CleanStrip C r) {j : ℕ} (hj : j + 2 ≤ intLen C r) (hm : MergedAt C r j) (i : ℕ)
    (hi : i ≤ intLen C r) : mergedApex C r j ≠ ivP C r i := by
  by_cases h1 : i ≤ j
  · exact fun he => (p_far_merged hS h1 hj hm).2 he.symm
  by_cases h2 : i = j + 1
  · rw [h2]; exact hm.2
  exact (merged_far_p hS (by omega) hi hm).2

/-- A merged apex is not a triangle apex of its interval. -/
theorem merged_ne_q {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)}
    (hS : CleanStrip C r) {j : ℕ} (hj : j + 2 ≤ intLen C r) (hm : MergedAt C r j) (i : ℕ)
    (hi : i < intLen C r) : mergedApex C r j ≠ ivQ C r i := by
  by_cases h1 : i + 1 ≤ j
  · exact fun he => (q_far_merged hS h1 hj hm).2 he.symm
  by_cases h2 : i = j
  · intro he
    have h := mergedApex_dist_left C r j
    rw [he, h2, dist_self] at h
    exact zero_ne_one h
  by_cases h3 : i = j + 1
  · intro he
    have h := mergedApex_dist_right C r j
    rw [he, h3, dist_self] at h
    exact zero_ne_one h
  exact (merged_far_q hS (by omega) hi hm).2

/-! ## Section 2: The Geometric Trajectory -/

open Classical in
/-- **Merge bit** of trajectory column `k` (the column `(p_{2+k}, q_{2+k})` added at stage `k`,
whose merged apex is `t_{1+k}`): `true` iff `1 ≤ k < L`, `t_{1+k}` exists and belongs to the
admissible set `A` (the merged apices that may be reserved at the first-column frontier).
Column `0` (the second column of the interval) is never merged. -/
noncomputable def mb {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (A : Finset Plane) (L k : ℕ) : Bool :=
  decide (1 ≤ k ∧ k < L ∧ MergedAt C r (1 + k) ∧ mergedApex C r (1 + k) ∈ A)

theorem mb_iff {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {A : Finset Plane} {L k : ℕ} :
    mb C r A L k = true ↔
      1 ≤ k ∧ k < L ∧ MergedAt C r (1 + k) ∧ mergedApex C r (1 + k) ∈ A := by
  unfold mb
  simp only [decide_eq_true_eq]

theorem mb_zero {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (A : Finset Plane) (L : ℕ) : mb C r A L 0 = false := by
  cases h : mb C r A L 0
  · rfl
  · exact absurd (mb_iff.mp h).1 (by omega)

theorem mb_of_le {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (A : Finset Plane) {L k : ℕ} (hLk : L ≤ k) : mb C r A L k = false := by
  cases h : mb C r A L k
  · rfl
  · exact absurd (mb_iff.mp h).2.1 (by omega)

open Classical in
/-- **Reserved set at stage `k`:** the merged apices of all columns `≥ k`. -/
noncomputable def geomU {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (A : Finset Plane) (L k : ℕ) : Finset Plane :=
  ((Finset.range L).filter (fun i => k ≤ i ∧ mb C r A L i = true)).image
    (fun i => mergedApex C r (1 + i))

theorem mem_geomU {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {A : Finset Plane} {L k : ℕ} {u : Plane} :
    u ∈ geomU C r A L k ↔ ∃ i, k ≤ i ∧ mb C r A L i = true ∧ u = mergedApex C r (1 + i) := by
  classical
  unfold geomU
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
    exact ⟨i, (Finset.mem_filter.mp hi).2.1, (Finset.mem_filter.mp hi).2.2, rfl⟩
  · rintro ⟨i, hki, hb, rfl⟩
    exact Finset.mem_image.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (mb_iff.mp hb).2.1, hki, hb⟩, rfl⟩

/-- After the last column no merged apex is reserved. -/
theorem geomU_end {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (A : Finset Plane) (L : ℕ) : geomU C r A L L = ∅ := by
  refine Finset.eq_empty_of_forall_notMem (fun u hu => ?_)
  obtain ⟨i, hi, hb, -⟩ := mem_geomU.mp hu
  have h := (mb_iff.mp hb).2.1
  omega

/-- Merged apex of column `k`. -/
noncomputable def geomTC {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (A : Finset Plane) (L k : ℕ) : Option Plane :=
  if mb C r A L k = true then some (mergedApex C r (1 + k)) else none

theorem geomTC_some {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {A : Finset Plane} {L k : ℕ} {t' : Plane} :
    geomTC C r A L k = some t' ↔ mb C r A L k = true ∧ t' = mergedApex C r (1 + k) := by
  unfold geomTC
  split_ifs with h
  · constructor
    · intro e; exact ⟨h, (Option.some.inj e).symm⟩
    · rintro ⟨-, rfl⟩; rfl
  · constructor
    · intro e; cases e
    · rintro ⟨hb, -⟩; exact absurd hb h

theorem geomTC_isSome {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {A : Finset Plane} {L k : ℕ} : (geomTC C r A L k).isSome = mb C r A L k := by
  unfold geomTC
  cases h : mb C r A L k <;> simp

/-- Deferred merged apex at stage `k`: the merged apex of the previous column. -/
noncomputable def geomTP {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (A : Finset Plane) (L : ℕ) : ℕ → Option Plane
  | 0 => none
  | k + 1 => geomTC C r A L k

theorem geomTP_some {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {A : Finset Plane} {L k : ℕ} {t' : Plane} (h : geomTP C r A L k = some t') :
    ∃ k', k = k' + 1 ∧ mb C r A L k' = true ∧ t' = mergedApex C r (1 + k') := by
  cases k with
  | zero => simp [geomTP] at h
  | succ k' =>
    have h' : geomTC C r A L k' = some t' := h
    exact ⟨k', rfl, (geomTC_some.mp h').1, (geomTC_some.mp h').2⟩

/-- Control state at stage `k`: the entry state `c0`, then `cst (merged k-1) (merged k)`. -/
noncomputable def geomCtrl {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (A : Finset Plane) (L : ℕ) (c0 : ℕ) (cst : Bool → Bool → ℕ) : ℕ → ℕ
  | 0 => c0
  | k + 1 => cst (mb C r A L k) (mb C r A L (k + 1))

/-- **The geometric merged-`t` trajectory** of a clean interval of length `L + 3` entered with a
pending left flank `rc`: merged apex `t_{1+k}` at every column `1 ≤ k < L` where it exists, no
open flanks, `close_t_now = false`, `te = 4` on merged columns, `q_ext_k = 3`. -/
noncomputable def geomTraj {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (A : Finset Plane) (L : ℕ) (rc : Option Plane) (c0 : ℕ) (cst : Bool → Bool → ℕ) :
    MergedTTraj where
  U := geomU C r A L
  ctrl := geomCtrl C r A L c0 cst
  st3 := fun _ => false
  cl := fun _ => false
  te := fun k => if mb C r A L k = true then 4 else 0
  qe := fun _ => 3
  tC := geomTC C r A L
  sN := fun _ => none
  rN := fun _ => none
  tP := geomTP C r A L
  sP := fun _ => none
  rC := firstThen rc none

/-- The `v10` parameters of a geometric column `k ≥ 1`: `t_km2_ex = tp`, `t_ex = tc`, no flanks,
`close_t_now = false`, `te = 4` if merged, `q_ext_k = 3`. -/
def geomParams (tp tc : Bool) : RunColParams :=
  ⟨false, tp, tc, false, false, false, false, false, false, false, if tc = true then 4 else 0, 3⟩

theorem geomTraj_linked {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (A : Finset Plane) (L : ℕ) (rc : Option Plane) (c0 : ℕ) (cst : Bool → Bool → ℕ)
    (L' : ℕ) : (geomTraj C r A L rc c0 cst).Linked L' :=
  ⟨fun k _ => by
      show geomTC C r A L k = if (false = true) then none else geomTC C r A L k
      simp,
    fun _ _ => rfl, fun _ _ => rfl⟩

theorem geomTraj_params_zero {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (A : Finset Plane) (L : ℕ) (rc : Option Plane) (c0 : ℕ) (cst : Bool → Bool → ℕ) :
    (geomTraj C r A L rc c0 cst).params 0 = consParams rc.isSome := by
  show (⟨false, false, (geomTC C r A L 0).isSome, false, false, false, false, rc.isSome, false,
    false, (if mb C r A L 0 = true then 4 else 0), 3⟩ : RunColParams) = consParams rc.isSome
  rw [geomTC_isSome, mb_zero]
  rfl

theorem geomTraj_params_succ {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (A : Finset Plane) (L : ℕ) (rc : Option Plane) (c0 : ℕ) (cst : Bool → Bool → ℕ)
    (k : ℕ) :
    (geomTraj C r A L rc c0 cst).params (k + 1) = geomParams (mb C r A L k) (mb C r A L (k + 1)) := by
  show (⟨false, (geomTC C r A L k).isSome, (geomTC C r A L (k + 1)).isSome, false, false, false,
    false, false, false, false, (if mb C r A L (k + 1) = true then 4 else 0), 3⟩ : RunColParams) = _
  rw [geomTC_isSome, geomTC_isSome]
  rfl

/-- **Table edges of the geometric trajectory.** Eight interior edges
`cst a b → cst b c` with parameters `geomParams a b`, and the entry edges
`c0 → cst false b` with the conservative parameters `consParams rc.isSome`. -/
theorem geomTraj_edges {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (A : Finset Plane) (L : ℕ) (rc : Option Plane) (c0 : ℕ) (cst : Bool → Bool → ℕ)
    (T : FixPoolTable)
    (he0 : ∀ b : Bool, (c0, cst false b, consParams rc.isSome) ∈ T.edges)
    (he : ∀ a b c : Bool, (cst a b, cst b c, geomParams a b) ∈ T.edges) (k : ℕ) :
    ((geomTraj C r A L rc c0 cst).ctrl k, (geomTraj C r A L rc c0 cst).ctrl (k + 1),
      (geomTraj C r A L rc c0 cst).params k) ∈ T.edges := by
  cases k with
  | zero =>
    show (c0, cst (mb C r A L 0) (mb C r A L (0 + 1)), (geomTraj C r A L rc c0 cst).params 0) ∈ T.edges
    rw [mb_zero, geomTraj_params_zero]
    exact he0 _
  | succ k =>
    show (cst (mb C r A L k) (mb C r A L (k + 1)), cst (mb C r A L (k + 1)) (mb C r A L (k + 1 + 1)),
      (geomTraj C r A L rc c0 cst).params (k + 1)) ∈ T.edges
    rw [geomTraj_params_succ]
    exact he _ _ _

/-- Exit control state / deferred apex bit of the geometric trajectory (`L ≥ 1`). -/
theorem geomTraj_exit {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (A : Finset Plane) {L : ℕ} (rc : Option Plane) (c0 : ℕ) (cst : Bool → Bool → ℕ)
    (hL1 : 1 ≤ L) :
    ∃ a : Bool, (geomTraj C r A L rc c0 cst).ctrl L = cst a false ∧
      ((geomTraj C r A L rc c0 cst).tP L).isSome = a := by
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  refine ⟨mb C r A (L' + 1) L', ?_, ?_⟩
  · show cst (mb C r A (L' + 1) L') (mb C r A (L' + 1) (L' + 1)) = _
    rw [mb_of_le C r A (L := L' + 1) (k := L' + 1) le_rfl]
  · show (geomTC C r A (L' + 1) L').isSome = _
    exact geomTC_isSome

theorem geomTraj_rC_end {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (A : Finset Plane) {L : ℕ} (rc : Option Plane) (c0 : ℕ) (cst : Bool → Bool → ℕ)
    (hL1 : 1 ≤ L) : (geomTraj C r A L rc c0 cst).rC L = none :=
  firstThen_of_pos _ _ hL1

/-- Every merged apex of the geometric trajectory is a point of `M.X` adjacent to its two
parent apices (the input of `OuterV10Traj.mergedT_htown_of_geom`). -/
theorem geomTraj_tgeo {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (A : Finset Plane) (L : ℕ) (rc : Option Plane) (c0 : ℕ) (cst : Bool → Bool → ℕ) :
    ∀ k < L, ∀ t', (geomTraj C r A L rc c0 cst).tC k = some t' →
      t' ∈ M.X ∧ dist (ivQ C r (1 + k)) t' = 1 ∧ dist (ivQ C r (1 + k + 1)) t' = 1 ∧
        t' ≠ ivP C r (1 + k + 1) := by
  intro k _ t' ht'
  have ht'' : geomTC C r A L k = some t' := ht'
  obtain ⟨hb, rfl⟩ := geomTC_some.mp ht''
  obtain ⟨-, -, hm, -⟩ := mb_iff.mp hb
  exact ⟨hm.1, mergedApex_dist_left C r (1 + k), mergedApex_dist_right C r (1 + k), hm.2⟩

/-! ## Section 3: Column Data and Reservation, Derived Geometrically -/

/-- **Geometric column datum (`geom_colData`).** On a clean strip of length `L + 3`, for EVERY
column `k < L` of the geometric trajectory the full `MergedTColData` holds at any frontier
satisfying the run invariant with reserved set `geomU … k`: merged apex `t_{1+k}` (when it
exists) with `te ≤ 4`, no open flanks, `close_t_now = false`, `q_ext_k ≤ 3`. No geometric datum
is supplied by the caller; `hWx` is the separation of merged apices from the reserved window
set (`merged_far_cleanWx`). -/
theorem geom_colData {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {A : Finset Plane}
    (hS : CleanStrip C r) {L : ℕ} (hL : intLen C r = L + 3) {Wx : Finset Plane}
    (hWx : ∀ y ∈ Wx, ∀ j, j + 3 ≤ intLen C r → MergedAt C r j → dist (mergedApex C r j) y ≠ 1)
    {k : ℕ} (hk : k < L) {F : RunFrontier M}
    (hinv : MergedTCore C r (intLen C r) (1 + k) Wx (geomU C r A L k) F)
    (htP : F.tPrev = geomTP C r A L k) (hsP : F.sPrev = none) (hrC : 1 ≤ k → F.rCur = none) :
    MergedTColData C r (1 + k) (geomU C r A L k) (geomU C r A L (k + 1)) F false
      (if mb C r A L k = true then 4 else 0) 3 (geomTC C r A L k) none none := by
  classical
  have hmk : ∀ i, mb C r A L i = true → 1 ≤ i ∧ i < L ∧ MergedAt C r (1 + i) :=
    fun i h => ⟨(mb_iff.mp h).1, (mb_iff.mp h).2.1, (mb_iff.mp h).2.2.1⟩
  refine
    { hU'_sub := ?_
      hU_split := ?_
      htCur := ?_
      htCur_nbs := ?_
      htCur_ext := ?_
      hsNext := fun _ h => by cases h
      hrNext := fun _ h => by cases h
      hqPrev_U' := ?_
      htPrev_U' := ?_
      hqK_ext := ?_ }
  · intro u hu
    obtain ⟨i, hi, hb, rfl⟩ := mem_geomU.mp hu
    exact mem_geomU.mpr ⟨i, by omega, hb, rfl⟩
  · intro u hu
    obtain ⟨i, hi, hb, rfl⟩ := mem_geomU.mp hu
    by_cases hik : i = k
    · exact Or.inr (Or.inl (geomTC_some.mpr ⟨by rw [← hik]; exact hb, by rw [hik]⟩))
    · exact Or.inl (mem_geomU.mpr ⟨i, by omega, hb, rfl⟩)
  · intro t' ht'
    obtain ⟨hb, rfl⟩ := geomTC_some.mp ht'
    obtain ⟨-, -, hm⟩ := hmk k hb
    refine ⟨mem_geomU.mpr ⟨k, le_rfl, hb, rfl⟩, ?_, rfl, rfl⟩
    intro hu
    obtain ⟨i, hi, hbi, he⟩ := mem_geomU.mp hu
    obtain ⟨-, hiL, -⟩ := hmk i hbi
    exact merged_ne_of_lt hS (j := 1 + k) (j' := 1 + i) (by omega) (by omega) hm he
  · intro t' ht' v hv
    obtain ⟨hb, rfl⟩ := geomTC_some.mp ht'
    obtain ⟨hk1, -, hm⟩ := hmk k hb
    have hvX : v ∈ M.X := (Finset.mem_filter.mp hv).1
    have hvd : dist (mergedApex C r (1 + k)) v = 1 := (Finset.mem_filter.mp hv).2
    have htU : mergedApex C r (1 + k) ∈ geomU C r A L k := mem_geomU.mpr ⟨k, le_rfl, hb, rfl⟩
    by_cases h1 : v = ivQ C r (1 + k + 1)
    · rw [h1]; exact Finset.mem_insert_self _ _
    by_cases h2 : v = ivQ C r (1 + k)
    · rw [h2]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
    by_cases h3 : F.tPrev = some v
    · exact mem_insOpt.mpr (Or.inl h3)
    refine mem_insOpt.mpr (Or.inr ?_)
    have hU' : (if false = true then (∅ : Finset Plane) else geomU C r A L (k + 1)) =
        geomU C r A L (k + 1) := by simp
    rw [hU']
    by_cases hvP : v ∈ F.proc
    · rcases hinv.reserved_far htU hvP (by rw [dist_comm]; exact hvd) with h | h
      · exact absurd (h.trans hinv.hqPrev) h2
      · exact absurd h h3
    by_cases hvW : v ∈ Wx
    · exact absurd hvd (hWx v hvW (1 + k) (by omega) hm)
    by_cases hvF : v ∈ runFutureSet C r (intLen C r) (1 + k)
    · exfalso
      rcases ((mem_runFutureSet_iff C r _ _).mp hvF).2 with ⟨j, hj1, hj2, hje⟩ | ⟨j, hj1, hj2, hje⟩
      · by_cases hj : j = 1 + k + 1
        · rw [hje, hj, dist_comm] at hvd
          exact merged_base_far hS (by omega) hm hvd
        · rw [hje] at hvd
          exact (merged_far_p hS (i := j) (by omega) hj2 hm).1 hvd
      · by_cases hj : j = 1 + k + 1
        · exact h1 (by rw [hje, hj])
        · rw [hje] at hvd
          exact (merged_far_q hS (i := j) (by omega) hj2 hm).1 hvd
    by_cases hvU : v ∈ geomU C r A L k
    · obtain ⟨i, hi, hbi, he⟩ := mem_geomU.mp hvU
      by_cases hik : i = k
      · exfalso
        rw [he, hik, dist_self] at hvd
        exact zero_ne_one hvd
      · exact Finset.mem_union_right _ (mem_geomU.mpr ⟨i, by omega, hbi, he⟩)
    have hcd := hinv.hcompl v hvX (fun hw => by
      rcases Finset.mem_union.mp hw with hw | hw
      · rcases Finset.mem_union.mp hw with hw | hw
        · exact hvW hw
        · exact hvF hw
      · exact hvU hw) hvP
    rcases Finset.mem_union.mp hcd with hc | hd
    · exact Finset.mem_union_left _ hc
    · exfalso
      unfold runDeferred at hd
      simp only [Finset.mem_insert, mem_insOpt, Finset.notMem_empty, or_false] at hd
      rcases hd with h | h | h | h | h | h
      · exact hvP (by rw [h]; exact F.hp_mem)
      · exact hvP (by rw [h]; exact F.hq_mem)
      · exact h3 h
      · rw [hsP] at h; cases h
      · rw [hrC hk1] at h; cases h
      · rw [hinv.hrNext_spec] at h; cases h
  · intro t' ht'
    obtain ⟨hb, rfl⟩ := geomTC_some.mp ht'
    obtain ⟨-, -, hm⟩ := hmk k hb
    have h4 : (if mb C r A L k = true then 4 else 0) = 4 := by simp [hb]
    rw [h4]
    have hq1F : ivQ C r (1 + k + 1) ∈ runFutureSet C r (intLen C r) (1 + k) :=
      ivQ_mem_runFutureSet C r le_rfl (by omega) (hS.htri (1 + k + 1) (by omega))
    refine te_le_four M hm.1 (a := ivQ C r (1 + k)) (b := ivQ C r (1 + k + 1))
      (Finset.mem_filter.mpr ⟨ivQ_mem_X C r (hS.htri (1 + k) (by omega)),
        by rw [dist_comm]; exact mergedApex_dist_left C r (1 + k)⟩)
      (Finset.mem_filter.mpr ⟨ivQ_mem_X C r (hS.htri (1 + k + 1) (by omega)),
        by rw [dist_comm]; exact mergedApex_dist_right C r (1 + k)⟩)
      ?_ (fun hc => F.hq_not_ch (by rw [hinv.hqPrev]; exact hc))
      (fun hc => (hinv.hfresh _ hq1F).2 hc)
    intro he
    exact (hinv.hfresh _ hq1F).1 (by rw [← he, ← hinv.hqPrev]; exact F.hq_mem)
  · intro u hu
    obtain ⟨i, hi, hbi, rfl⟩ := mem_geomU.mp hu
    obtain ⟨-, hiL, hmi⟩ := hmk i hbi
    exact (q_far_merged hS (i := 1 + k) (j := 1 + i) (by omega) (by omega) hmi).1
  · intro t0 ht0 u hu
    obtain ⟨i, hi, hbi, rfl⟩ := mem_geomU.mp hu
    obtain ⟨-, hiL, hmi⟩ := hmk i hbi
    rw [htP] at ht0
    obtain ⟨k', hkk, hb', rfl⟩ := geomTP_some ht0
    obtain ⟨-, -, hm'⟩ := hmk k' hb'
    exact (merged_far_merged hS (i := 1 + k') (j := 1 + i) (by omega) (by omega) hm' hmi).1
  · have hE := hinv.hend
    have hPK_fut : ivP C r (1 + k + 1) ∈ runFutureSet C r (intLen C r) (1 + k) :=
      ivP_mem_runFutureSet C r le_rfl (by omega)
    have hPN_fut : ivP C r (1 + k + 2) ∈ runFutureSet C r (intLen C r) (1 + k) :=
      ivP_mem_runFutureSet C r (by omega) (by omega)
    have hQN_fut : ivQ C r (1 + k + 2) ∈ runFutureSet C r (intLen C r) (1 + k) :=
      ivQ_mem_runFutureSet C r (by omega) (by omega) (hS.htri (1 + k + 2) (by omega))
    have h4 := (clean_apex_upper_card_le3_ext C (deg3Idx C r) (1 + k)
      (hS.hdeg (1 + k + 1) (by omega) (by omega)) (hS.hdeg (1 + k + 2) (by omega) (by omega))
      (hS.htri (1 + k) (by omega)) (hS.htri (1 + k + 1) (by omega))
      (hS.htri (1 + k + 2) (by omega))
      (charged := F.charged) (flanks := ∅)
      (fun h => (hinv.hfresh _ hPK_fut).2 (Finset.mem_sdiff.mp h).1)
      (fun h => (hinv.hfresh _ hPN_fut).2 (Finset.mem_sdiff.mp h).1)
      (fun h => F.hq_not_ch (hinv.hqPrev ▸ (Finset.mem_sdiff.mp h).1))
      (fun h => (hinv.hfresh _ hQN_fut).2 (Finset.mem_sdiff.mp h).1)).2.2.2
    have h5 : (unitNbs M.X (ivQ C r (1 + k + 1)) ∩ (F.charged \ ∅)).card + _ ≤ 3 := h4
    rw [Finset.sdiff_empty] at h5
    omega

/-- **`ReserveOK` of the geometric reserved set (`geom_reserveOK`).** At a flushed first-column
frontier of a clean strip, the set `geomU … 0` of the merged apices `t_j ∈ A` (`j ≥ 2`) is an
admissible reservation as soon as every point of `A` is separated from the processed set and is
not the pending left flank: membership in `M.X`, non-deferral, `∉ Wx`, `∉ runFutureSet` are
derived. -/
theorem geom_reserveOK {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {A : Finset Plane}
    (hS : CleanStrip C r) {L : ℕ} (hL : intLen C r = L + 3) {Wx : Finset Plane}
    {F1 : RunFrontier M}
    (hWx : ∀ y ∈ Wx, ∀ j, j + 3 ≤ intLen C r → MergedAt C r j → mergedApex C r j ≠ y)
    (htP : F1.tPrev = none) (hsP : F1.sPrev = none) (hrN : F1.rNext = none)
    (hA : ∀ u ∈ A, (∀ x ∈ F1.proc, dist x u ≠ 1 ∧ x ≠ u) ∧ F1.rCur ≠ some u) :
    ReserveOK C r (intLen C r) 1 Wx F1 (geomU C r A L 0) := by
  classical
  intro u hu
  obtain ⟨i, -, hb, rfl⟩ := mem_geomU.mp hu
  obtain ⟨hi1, hiL, hm, hmA⟩ := mb_iff.mp hb
  obtain ⟨hpr, hrc⟩ := hA _ hmA
  have hnP : mergedApex C r (1 + i) ∉ F1.proc := fun h => (hpr _ h).2 rfl
  refine ⟨hm.1, hnP, ?_, fun hW => hWx _ hW (1 + i) (by omega) hm rfl, ?_,
    fun x hx _ _ => (hpr x hx).1⟩
  · intro hd
    unfold runDeferred at hd
    simp only [Finset.mem_insert, mem_insOpt, Finset.notMem_empty, or_false] at hd
    rcases hd with h | h | h | h | h | h
    · exact hnP (by rw [h]; exact F1.hp_mem)
    · exact hnP (by rw [h]; exact F1.hq_mem)
    · rw [htP] at h; cases h
    · rw [hsP] at h; cases h
    · exact hrc h
    · rw [hrN] at h; cases h
  · intro hF
    rcases ((mem_runFutureSet_iff C r _ _).mp hF).2 with ⟨j, hj1, hj2, he⟩ | ⟨j, hj1, hj2, he⟩
    · exact merged_ne_p hS (by omega) hm j hj2 he
    · exact merged_ne_q hS (by omega) hm j hj2 he

/-! ## Section 4: Window Level — Reserved Window Set, Trajectory Existence, Executors -/

/-- A `.deep` left endpoint of a non-`M1` block and the `.p1` right endpoint of the successor
block form a non-modeled pair. -/
theorem nonModeled_deep_p1 (blocks : List GeomBlockSpec) {i : Nat} (hi : i < blocks.length)
    (hnm : (blocks[i]'hi).isM1 = false) : NonModeledPair blocks i (i + 1) .deep .p1 := by
  unfold NonModeledPair
  have hbi : blocks.getD i defaultBlockSpec = blocks[i]'hi := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  simp only [↓reduceIte, hbi, hnm]
  cases (blocks.getD (i + 1) defaultBlockSpec).isM1 <;> simp

/-- The boundary vertex `p_{D+1}` just past the end junction of interval `t` is the `.p1`
`RightEndpoint` of the next block (whenever that block exists in the window). -/
theorem next_block_p1 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    {t : Nat} (ht : t < rule.nodes.length)
    (hnext : blockOf rule.la t + 1 < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length) :
    RightEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1 + 1))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t + 1]'hnext) .p1
      (ivP C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t) + 1)) := by
  have hstep := winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) ht
  have hoff : winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1) + 1 ≤
      winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1 + 1) := by
    by_cases h : t + 1 < rule.nodes.length
    · have h1 := winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) h
      rw [blockOf_succ] at h1
      have h2 := intLen_pos C (cycShift (numIntervals_pos C) r0 (t + 1))
      omega
    · have ht1 : t + 1 = rule.nodes.length := by omega
      have hb : blockOf rule.la rule.nodes.length = blockOf rule.la t + 1 := by
        rw [← ht1, blockOf_succ]
      have h1 := winOffExt_ra_succ C r0 rule.la rule.nodes.length
      rw [hb] at h1
      omega
  show RightEndpoint C _ _ _ _ .p1 (C.poly.v (intVert C _ _))
  rw [intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le
    (intLen C (cycShift (numIntervals_pos C) r0 t) + 1),
    show winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) +
        (intLen C (cycShift (numIntervals_pos C) r0 t) + 1) =
      winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1) + 1 from by omega]
  exact RightEndpoint.p1 hoff

/-- **Merged apices are separated from the reserved window set `cleanWx`** (`WindowChordFree`
against the `.p1` endpoint of the successor block; the merged apex is a `.deep` `tApex` left
endpoint by `merged_hang_le`). -/
theorem merged_far_cleanWx {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    (hS : CleanStrip C (cycShift (numIntervals_pos C) r0 t)) (j : ℕ) (hj : j + 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t)) (hm : MergedAt C (cycShift (numIntervals_pos C) r0 t) j) :
    ∀ y ∈ cleanWx C nodeGeom r0 rule t,
      dist (mergedApex C (cycShift (numIntervals_pos C) r0 t) j) y ≠ 1 ∧ mergedApex C (cycShift (numIntervals_pos C) r0 t) j ≠ y := by
  intro y hy
  obtain ⟨hnext, hye⟩ := mem_cleanWx_iff.mp hy
  have hb := blockOf_lt_length nodeGeom (rule := rule) ht
  have hbm1 : ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'hb).isM1 =
      false := by
    rw [ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht]; exact hnm1
  rw [hye]
  have h := hcf (i := blockOf rule.la t) (j := blockOf rule.la t + 1) (Nat.lt_succ_self _) hnext
    (interval_tApex_leftDeep hg ht hnm1 hhasT hj (hS.htri j (by omega))
      (hS.htri (j + 1) (by omega))
      (merged_hang_le ht (hS.hdeg (j + 1) (by omega) (by omega)) (hS.htri j (by omega))
        (hS.htri (j + 1) (by omega)) hm.1 hm.2))
    (next_block_p1 ht hnext) (nonModeled_deep_p1 _ hb hbm1)
  exact ⟨h.2.1, h.2.2⟩

/-- **Existence of the geometric `v10` merged-`t` trajectory (`exists_v10_mergedTTraj`).** On a
clean `hasT` interval of length `L + 3`, for every admissible set `A`, pending left flank `rc`
and entry control state `c0` there is a trajectory with reserved set `geomU … 0` at column `1`, empty reserved
set after the last column, linked deferred data, and — for EVERY column and EVERY frontier
satisfying the run invariant — the full `MergedTColData`; every merged apex is a point of `M.X`
adjacent to its two parent apices. No per-column geometric datum is a hypothesis. -/
theorem exists_v10_mergedTTraj {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    (hdeg : ∀ j, 1 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) → (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4)
    (htri : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (A : Finset Plane) (L : ℕ) (hL : intLen C (cycShift (numIntervals_pos C) r0 t) = L + 3) (rc : Option Plane) (c0 : ℕ)
    (cst : Bool → Bool → ℕ) :
    ∃ τ : MergedTTraj, τ.U 0 = geomU C (cycShift (numIntervals_pos C) r0 t) A L 0 ∧ τ.tP 0 = none ∧ τ.sP 0 = none ∧
      τ.rC 0 = rc ∧ τ.ctrl 0 = c0 ∧ τ.Linked L ∧
      (∀ k < L, ∀ F : RunFrontier M,
        MergedTStage C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 1 τ k F →
        MergedTColData C (cycShift (numIntervals_pos C) r0 t) (1 + k) (τ.U k) (τ.U (k + 1)) F (τ.cl k) (τ.te k) (τ.qe k)
          (τ.tC k) (τ.sN k) (τ.rN k)) ∧
      (∀ k < L, ∀ t', τ.tC k = some t' →
        t' ∈ M.X ∧ dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (1 + k)) t' = 1 ∧ dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (1 + k + 1)) t' = 1 ∧
          t' ≠ ivP C (cycShift (numIntervals_pos C) r0 t) (1 + k + 1)) ∧
      τ.U L = ∅ ∧
      (∀ k, τ.sN k = none ∧ τ.rN k = none ∧ τ.cl k = false ∧ τ.te k ≤ 4 ∧ τ.qe k = 3) := by
  have hS : CleanStrip C (cycShift (numIntervals_pos C) r0 t) := ⟨hg.hT_bound t ht hnm1, hdeg, htri⟩
  have hWxd := merged_far_cleanWx hg hcf ht hnm1 hhasT hS
  refine ⟨geomTraj C (cycShift (numIntervals_pos C) r0 t) A L rc c0 cst, rfl, rfl, rfl, rfl, rfl,
    geomTraj_linked C (cycShift (numIntervals_pos C) r0 t) A L rc c0 cst L, ?_, geomTraj_tgeo C (cycShift (numIntervals_pos C) r0 t) A L rc c0 cst,
    geomU_end C (cycShift (numIntervals_pos C) r0 t) A L, ?_⟩
  · intro k hk F hst
    obtain ⟨hinvF, h1, h2, h3⟩ := hst
    exact geom_colData hS hL (fun y hy j hj hm => (hWxd j hj hm y hy).1) hk hinvF.core h1 h2
      (fun hk1 => h3.trans (firstThen_of_pos _ _ hk1))
  · intro k
    refine ⟨rfl, rfl, rfl, ?_, rfl⟩
    show (if mb C (cycShift (numIntervals_pos C) r0 t) A L k = true then 4 else 0) ≤ 4
    split_ifs <;> omega

/-- **Oracle-free unbounded `S3` executor on the geometric trajectory (`s3_hi_geom_winInv2_step_std_std`).**
Clean `hasT` interval of ANY length `D = L + 3 ≥ 4`: standard junction entry (`mergedT_init_fromFrontier`, every `em_in`), `L` columns of the geometric
merged-`t` trajectory `geomTraj` along a `closedOK` table, general unflushed exit to a standard junction (`em_out ∈ {0, 1}`). There is NO trajectory
oracle, NO `ReserveOK` and NO `MergedTColData` hypothesis: the table hypotheses are the entry
domination `hinit`, the entry edges `he0`, the eight interior edges `he` and the exit domination
`hexit`. The merged apices actually reserved are those not adjacent to the processed prefix
(chosen after the first column), so NO geometric hypothesis beyond the clean strip remains. -/
theorem s3_hi_geom_winInv2_step_std_std {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    {Fs : Frontier M} {P : List DP13} {tL_in : Bool} {em_in : Nat}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in (.std Fs))
    (hP : SoundPool13 Fs P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.std Fs))
    (hdeg : ∀ j, 1 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) → (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4)
    (htri : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (L : ℕ) (hL : intLen C (cycShift (numIntervals_pos C) r0 t) = L + 3) (hL1 : 1 ≤ L)
    (T : FixPoolTable) (hT : T.closedOK = true)
    (hrh : em_in = 1 → t ≠ 0 → RhombusFree12 C (cycShift (numIntervals_pos C) r0 t))
    (c0 : Bool → ℕ → ℕ) (cst : Bool → Bool → ℕ)
    (hinit : ∀ (l : Bool) (q1 : ℕ), (l = true → em_in = 1 ∧ t ≠ 0) → q1 ≤ 3 →
      poolLeBool DP10.leBool (T.poolAt (c0 l q1))
        (poolInitRunFromFrontier tL_in tL_in l q1
          (poolPrepNonM1 tL_in true (t == 0) em_in P)) = true)
    (he0 : ∀ (l : Bool) (q1 : ℕ) (b : Bool), (l = true → em_in = 1 ∧ t ≠ 0) → q1 ≤ 3 →
      (c0 l q1, cst false b, consParams l) ∈ T.edges)
    (he : ∀ a b c : Bool, (cst a b, cst b c, geomParams a b) ∈ T.edges)
    (M_ge_2 st3 : Bool) {em_out : Nat} (hem2 : em_out ≠ 2) (P_exit : List DP13)
    (hexit : ∀ a : Bool, poolLeBool DP13.leBool P_exit
      (poolExtractRunToFrontier M_ge_2 false false false a st3 false 0
        (T.poolAt (cst a false))) = true) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F') ∧
      SoundJuncPool (.std F') (.std P_exit) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') := by
  have hS : CleanStrip C (cycShift (numIntervals_pos C) r0 t) := ⟨hg.hT_bound t ht hnm1, hdeg, htri⟩
  have hD : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) := by omega
  have hWxd := merged_far_cleanWx hg hcf ht hnm1 hhasT hS
  obtain ⟨l, q1, F1, hLl, hq1, hr1, htP, hsP, hinv1, hP1⟩ :=
    mergedT_init_fromFrontier hg hcf ht hnm1 hcov hP hinv hD (hdeg 1 le_rfl (by omega))
      (hdeg 2 (by omega) (by omega)) htri hrh ∅
      (fun _ _ u hu => absurd hu (Finset.notMem_empty u))
  classical
  obtain ⟨A, hA⟩ : ∃ A : Finset Plane, ∀ u ∈ A,
      (∀ x ∈ F1.proc, dist x u ≠ 1 ∧ x ≠ u) ∧ F1.rCur ≠ some u :=
    ⟨M.X.filter (fun u => (∀ x ∈ F1.proc, dist x u ≠ 1 ∧ x ≠ u) ∧ F1.rCur ≠ some u),
      fun u hu => (Finset.mem_filter.mp hu).2⟩
  obtain ⟨hinv2, hP2⟩ := mergedT_reserve hinv1 hP1 (R := geomU C (cycShift (numIntervals_pos C) r0 t) A L 0)
    (geom_reserveOK hS hL (fun y hy j hj hm => (hWxd j hj hm y hy).2) htP hsP
      hinv1.core.hrNext_spec hA)
  rw [Finset.empty_union] at hinv2
  have h₀ : MergedTStage C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 1
      (geomTraj C (cycShift (numIntervals_pos C) r0 t) A L F1.rCur (c0 l q1) cst) 0 (eraseChargedRun F1 (geomU C (cycShift (numIntervals_pos C) r0 t) A L 0)) :=
    ⟨hinv2, htP, hsP, rfl⟩
  obtain ⟨a, hca, hpa⟩ := geomTraj_exit C (cycShift (numIntervals_pos C) r0 t) A (L := L) F1.rCur (c0 l q1) cst hL1
  refine mergedT_fixpoint_exit_std_gen hg hcf ht hnm1 T hT (geomTraj C (cycShift (numIntervals_pos C) r0 t) A L F1.rCur (c0 l q1) cst) L h₀
    (SoundPool10.of_poolLeBool (hinit l q1 hLl hq1) hP2) (by omega) rfl
    (fun k hk => hdeg (1 + k + 1) (by omega) (by omega))
    (fun k hk => htri (1 + k) (by omega)) (geomTraj_linked C (cycShift (numIntervals_pos C) r0 t) A L F1.rCur (c0 l q1) cst L)
    (fun k hk F hst => by
      obtain ⟨hinvF, h1, h2, h3⟩ := hst
      exact geom_colData hS hL (fun y hy j hj hm => (hWxd j hj hm y hy).1) hk hinvF.core h1 h2
        (fun hk1 => h3.trans (firstThen_of_pos _ _ hk1)))
    (mergedT_htown_of_geom hg ht hnm1 hhasT _ L 1 (by omega)
      (fun k hk => hdeg (1 + k + 1) (by omega) (by omega))
      (fun k hk => htri (1 + k) (by omega)) (geomTraj_tgeo C (cycShift (numIntervals_pos C) r0 t) A L F1.rCur (c0 l q1) cst))
    (fun k _ => geomTraj_edges C (cycShift (numIntervals_pos C) r0 t) A L F1.rCur (c0 l q1) cst T (by rw [hr1]; exact fun b => he0 l q1 b hLl hq1) he k)
    (geomU_end C (cycShift (numIntervals_pos C) r0 t) A L) none false (fun _ _ sm h => by cases h) M_ge_2 false false st3 ?_ ?_
    hem2 (fun _ => Or.inl rfl) P_exit ?_
  · show (none : Option Plane).isSome = _
    simp
  · rw [geomTraj_rC_end C (cycShift (numIntervals_pos C) r0 t) A F1.rCur (c0 l q1) cst hL1]
    simp
  · rw [hca, hpa]
    exact hexit a

/-- **Oracle-free unbounded `S3` executor on the geometric trajectory (`s3_hi_geom_winInv2_step_std_m1In`).**
Clean `hasT` interval of ANY length `D = L + 3 ≥ 4`: standard junction entry (`mergedT_init_fromFrontier`, every `em_in`), `L` columns of the geometric
merged-`t` trajectory `geomTraj` along a `closedOK` table, general unflushed exit to an `M1` edge (`em_out = 2`, `st3 = true`). There is NO trajectory
oracle, NO `ReserveOK` and NO `MergedTColData` hypothesis: the table hypotheses are the entry
domination `hinit`, the entry edges `he0`, the eight interior edges `he` and the exit domination
`hexit`. The merged apices actually reserved are those not adjacent to the processed prefix
(chosen after the first column), so NO geometric hypothesis beyond the clean strip remains. -/
theorem s3_hi_geom_winInv2_step_std_m1In {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    (ht1 : t + 1 < rule.nodes.length)
    (hm1_next : (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true)
    {Fs : Frontier M} {P : List DP13} {tL_in : Bool} {em_in : Nat}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in (.std Fs))
    (hP : SoundPool13 Fs P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.std Fs))
    (hdeg : ∀ j, 1 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) → (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4)
    (htri : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (L : ℕ) (hL : intLen C (cycShift (numIntervals_pos C) r0 t) = L + 3) (hL1 : 1 ≤ L)
    (T : FixPoolTable) (hT : T.closedOK = true)
    (hrh : em_in = 1 → t ≠ 0 → RhombusFree12 C (cycShift (numIntervals_pos C) r0 t))
    (c0 : Bool → ℕ → ℕ) (cst : Bool → Bool → ℕ)
    (hinit : ∀ (l : Bool) (q1 : ℕ), (l = true → em_in = 1 ∧ t ≠ 0) → q1 ≤ 3 →
      poolLeBool DP10.leBool (T.poolAt (c0 l q1))
        (poolInitRunFromFrontier tL_in tL_in l q1
          (poolPrepNonM1 tL_in true (t == 0) em_in P)) = true)
    (he0 : ∀ (l : Bool) (q1 : ℕ) (b : Bool), (l = true → em_in = 1 ∧ t ≠ 0) → q1 ≤ 3 →
      (c0 l q1, cst false b, consParams l) ∈ T.edges)
    (he : ∀ a b c : Bool, (cst a b, cst b c, geomParams a b) ∈ T.edges)
    (M_ge_2 : Bool) (P_exit : List DP13)
    (hexit : ∀ a : Bool, poolLeBool DP13.leBool P_exit
      (poolExtractRunToM1In M_ge_2 false false false a true
        (T.poolAt (cst a false))) = true) :
    ∃ Fmi' : M1InFrontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In Fmi') ∧
      SoundJuncPool (.m1In Fmi') (.std P_exit) ∧
      WinInv2 C nodeGeom r0 rule 2 (t + 1) (.m1In Fmi') := by
  have hS : CleanStrip C (cycShift (numIntervals_pos C) r0 t) := ⟨hg.hT_bound t ht hnm1, hdeg, htri⟩
  have hD : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) := by omega
  have hWxd := merged_far_cleanWx hg hcf ht hnm1 hhasT hS
  obtain ⟨l, q1, F1, hLl, hq1, hr1, htP, hsP, hinv1, hP1⟩ :=
    mergedT_init_fromFrontier hg hcf ht hnm1 hcov hP hinv hD (hdeg 1 le_rfl (by omega))
      (hdeg 2 (by omega) (by omega)) htri hrh ∅
      (fun _ _ u hu => absurd hu (Finset.notMem_empty u))
  classical
  obtain ⟨A, hA⟩ : ∃ A : Finset Plane, ∀ u ∈ A,
      (∀ x ∈ F1.proc, dist x u ≠ 1 ∧ x ≠ u) ∧ F1.rCur ≠ some u :=
    ⟨M.X.filter (fun u => (∀ x ∈ F1.proc, dist x u ≠ 1 ∧ x ≠ u) ∧ F1.rCur ≠ some u),
      fun u hu => (Finset.mem_filter.mp hu).2⟩
  obtain ⟨hinv2, hP2⟩ := mergedT_reserve hinv1 hP1 (R := geomU C (cycShift (numIntervals_pos C) r0 t) A L 0)
    (geom_reserveOK hS hL (fun y hy j hj hm => (hWxd j hj hm y hy).2) htP hsP
      hinv1.core.hrNext_spec hA)
  rw [Finset.empty_union] at hinv2
  have h₀ : MergedTStage C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 1
      (geomTraj C (cycShift (numIntervals_pos C) r0 t) A L F1.rCur (c0 l q1) cst) 0 (eraseChargedRun F1 (geomU C (cycShift (numIntervals_pos C) r0 t) A L 0)) :=
    ⟨hinv2, htP, hsP, rfl⟩
  obtain ⟨a, hca, hpa⟩ := geomTraj_exit C (cycShift (numIntervals_pos C) r0 t) A (L := L) F1.rCur (c0 l q1) cst hL1
  refine mergedT_fixpoint_exit_m1In_gen hg ht hnm1 ht1 hm1_next T hT (geomTraj C (cycShift (numIntervals_pos C) r0 t) A L F1.rCur (c0 l q1) cst) L h₀
    (SoundPool10.of_poolLeBool (hinit l q1 hLl hq1) hP2) (by omega) rfl
    (fun k hk => hdeg (1 + k + 1) (by omega) (by omega))
    (fun k hk => htri (1 + k) (by omega)) (geomTraj_linked C (cycShift (numIntervals_pos C) r0 t) A L F1.rCur (c0 l q1) cst L)
    (fun k hk F hst => by
      obtain ⟨hinvF, h1, h2, h3⟩ := hst
      exact geom_colData hS hL (fun y hy j hj hm => (hWxd j hj hm y hy).1) hk hinvF.core h1 h2
        (fun hk1 => h3.trans (firstThen_of_pos _ _ hk1)))
    (mergedT_htown_of_geom hg ht hnm1 hhasT _ L 1 (by omega)
      (fun k hk => hdeg (1 + k + 1) (by omega) (by omega))
      (fun k hk => htri (1 + k) (by omega)) (geomTraj_tgeo C (cycShift (numIntervals_pos C) r0 t) A L F1.rCur (c0 l q1) cst))
    (fun k _ => geomTraj_edges C (cycShift (numIntervals_pos C) r0 t) A L F1.rCur (c0 l q1) cst T (by rw [hr1]; exact fun b => he0 l q1 b hLl hq1) he k)
    (geomU_end C (cycShift (numIntervals_pos C) r0 t) A L) none (fun _ _ sm h => by cases h) M_ge_2 false false true ?_ ?_
    (fun _ _ h => absurd h (by decide)) P_exit ?_
  · show (none : Option Plane).isSome = _
    simp
  · rw [geomTraj_rC_end C (cycShift (numIntervals_pos C) r0 t) A F1.rCur (c0 l q1) cst hL1]
    simp
  · rw [hca, hpa]
    exact hexit a

/-- **Oracle-free unbounded `S3` executor on the geometric trajectory (`s3_hi_geom_winInv2_step_m1_std`).**
Clean `hasT` interval of ANY length `D = L + 3 ≥ 4`: entry after an `M1` edge (`mergedT_init_fromM1`), `L` columns of the geometric
merged-`t` trajectory `geomTraj` along a `closedOK` table, general unflushed exit to a standard junction (`em_out ∈ {0, 1}`). There is NO trajectory
oracle, NO `ReserveOK` and NO `MergedTColData` hypothesis: the table hypotheses are the entry
domination `hinit`, the entry edges `he0`, the eight interior edges `he` and the exit domination
`hexit`. The merged apices actually reserved are those not adjacent to the processed prefix
(chosen after the first column), so NO geometric hypothesis beyond the clean strip remains. -/
theorem s3_hi_geom_winInv2_step_m1_std {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    {Fm : M1OutFrontier M} {P : List DP14} {em_in : Nat}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.m1 Fm))
    (hdeg : ∀ j, 1 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) → (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4)
    (htri : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (L : ℕ) (hL : intLen C (cycShift (numIntervals_pos C) r0 t) = L + 3) (hL1 : 1 ≤ L)
    (T : FixPoolTable) (hT : T.closedOK = true)
    (in_m1_sel st1_is_2 : Bool) (qb_ext : ℕ)
    (hqb : in_m1_sel = true →
      (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) \ {ivP C (cycShift (numIntervals_pos C) r0 t) 0, ivP C (cycShift (numIntervals_pos C) r0 t) 1, ivQ C (cycShift (numIntervals_pos C) r0 t) 1}).card ≤ qb_ext)
    (c0 : ℕ → ℕ) (cst : Bool → Bool → ℕ)
    (hinit : ∀ q1 : ℕ, q1 ≤ 3 →
      poolLeBool DP10.leBool (T.poolAt (c0 q1))
        (poolInitRunFromM1 in_m1_sel false st1_is_2 q1 qb_ext P) = true)
    (he0 : ∀ (q1 : ℕ) (b : Bool), q1 ≤ 3 → (c0 q1, cst false b, consParams false) ∈ T.edges)
    (he : ∀ a b c : Bool, (cst a b, cst b c, geomParams a b) ∈ T.edges)
    (M_ge_2 st3 : Bool) {em_out : Nat} (hem2 : em_out ≠ 2) (P_exit : List DP13)
    (hexit : ∀ a : Bool, poolLeBool DP13.leBool P_exit
      (poolExtractRunToFrontier M_ge_2 false false false a st3 false 0
        (T.poolAt (cst a false))) = true) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F') ∧
      SoundJuncPool (.std F') (.std P_exit) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') := by
  have hS : CleanStrip C (cycShift (numIntervals_pos C) r0 t) := ⟨hg.hT_bound t ht hnm1, hdeg, htri⟩
  have hD : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) := by omega
  have hWxd := merged_far_cleanWx hg hcf ht hnm1 hhasT hS
  obtain ⟨q1, F1, hq1, hr1, htP, hsP, hinv1, hP1⟩ :=
    mergedT_init_fromM1 hg hcf ht hnm1 hcov hP hinv hD (hdeg 1 le_rfl (by omega))
      (hdeg 2 (by omega) (by omega)) htri in_m1_sel st1_is_2 qb_ext hqb ∅
      (fun _ _ u hu => absurd hu (Finset.notMem_empty u))
  classical
  obtain ⟨A, hA⟩ : ∃ A : Finset Plane, ∀ u ∈ A,
      (∀ x ∈ F1.proc, dist x u ≠ 1 ∧ x ≠ u) ∧ F1.rCur ≠ some u :=
    ⟨M.X.filter (fun u => (∀ x ∈ F1.proc, dist x u ≠ 1 ∧ x ≠ u) ∧ F1.rCur ≠ some u),
      fun u hu => (Finset.mem_filter.mp hu).2⟩
  obtain ⟨hinv2, hP2⟩ := mergedT_reserve hinv1 hP1 (R := geomU C (cycShift (numIntervals_pos C) r0 t) A L 0)
    (geom_reserveOK hS hL (fun y hy j hj hm => (hWxd j hj hm y hy).2) htP hsP
      hinv1.core.hrNext_spec hA)
  rw [Finset.empty_union] at hinv2
  have h₀ : MergedTStage C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 1
      (geomTraj C (cycShift (numIntervals_pos C) r0 t) A L F1.rCur (c0 q1) cst) 0 (eraseChargedRun F1 (geomU C (cycShift (numIntervals_pos C) r0 t) A L 0)) :=
    ⟨hinv2, htP, hsP, rfl⟩
  obtain ⟨a, hca, hpa⟩ := geomTraj_exit C (cycShift (numIntervals_pos C) r0 t) A (L := L) F1.rCur (c0 q1) cst hL1
  refine mergedT_fixpoint_exit_std_gen hg hcf ht hnm1 T hT (geomTraj C (cycShift (numIntervals_pos C) r0 t) A L F1.rCur (c0 q1) cst) L h₀
    (SoundPool10.of_poolLeBool (hinit q1 hq1) hP2) (by omega) rfl
    (fun k hk => hdeg (1 + k + 1) (by omega) (by omega))
    (fun k hk => htri (1 + k) (by omega)) (geomTraj_linked C (cycShift (numIntervals_pos C) r0 t) A L F1.rCur (c0 q1) cst L)
    (fun k hk F hst => by
      obtain ⟨hinvF, h1, h2, h3⟩ := hst
      exact geom_colData hS hL (fun y hy j hj hm => (hWxd j hj hm y hy).1) hk hinvF.core h1 h2
        (fun hk1 => h3.trans (firstThen_of_pos _ _ hk1)))
    (mergedT_htown_of_geom hg ht hnm1 hhasT _ L 1 (by omega)
      (fun k hk => hdeg (1 + k + 1) (by omega) (by omega))
      (fun k hk => htri (1 + k) (by omega)) (geomTraj_tgeo C (cycShift (numIntervals_pos C) r0 t) A L F1.rCur (c0 q1) cst))
    (fun k _ => geomTraj_edges C (cycShift (numIntervals_pos C) r0 t) A L F1.rCur (c0 q1) cst T (by rw [hr1]; exact fun b => he0 q1 b hq1) he k)
    (geomU_end C (cycShift (numIntervals_pos C) r0 t) A L) none false (fun _ _ sm h => by cases h) M_ge_2 false false st3 ?_ ?_
    hem2 (fun _ => Or.inl rfl) P_exit ?_
  · show (none : Option Plane).isSome = _
    simp
  · rw [geomTraj_rC_end C (cycShift (numIntervals_pos C) r0 t) A F1.rCur (c0 q1) cst hL1]
    simp
  · rw [hca, hpa]
    exact hexit a

/-- **Oracle-free unbounded `S3` executor on the geometric trajectory (`s3_hi_geom_winInv2_step_m1_m1In`).**
Clean `hasT` interval of ANY length `D = L + 3 ≥ 4`: entry after an `M1` edge (`mergedT_init_fromM1`), `L` columns of the geometric
merged-`t` trajectory `geomTraj` along a `closedOK` table, general unflushed exit to an `M1` edge (`em_out = 2`, `st3 = true`). There is NO trajectory
oracle, NO `ReserveOK` and NO `MergedTColData` hypothesis: the table hypotheses are the entry
domination `hinit`, the entry edges `he0`, the eight interior edges `he` and the exit domination
`hexit`. The merged apices actually reserved are those not adjacent to the processed prefix
(chosen after the first column), so NO geometric hypothesis beyond the clean strip remains. -/
theorem s3_hi_geom_winInv2_step_m1_m1In {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    (ht1 : t + 1 < rule.nodes.length)
    (hm1_next : (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true)
    {Fm : M1OutFrontier M} {P : List DP14} {em_in : Nat}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.m1 Fm))
    (hdeg : ∀ j, 1 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) → (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4)
    (htri : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (L : ℕ) (hL : intLen C (cycShift (numIntervals_pos C) r0 t) = L + 3) (hL1 : 1 ≤ L)
    (T : FixPoolTable) (hT : T.closedOK = true)
    (in_m1_sel st1_is_2 : Bool) (qb_ext : ℕ)
    (hqb : in_m1_sel = true →
      (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) \ {ivP C (cycShift (numIntervals_pos C) r0 t) 0, ivP C (cycShift (numIntervals_pos C) r0 t) 1, ivQ C (cycShift (numIntervals_pos C) r0 t) 1}).card ≤ qb_ext)
    (c0 : ℕ → ℕ) (cst : Bool → Bool → ℕ)
    (hinit : ∀ q1 : ℕ, q1 ≤ 3 →
      poolLeBool DP10.leBool (T.poolAt (c0 q1))
        (poolInitRunFromM1 in_m1_sel false st1_is_2 q1 qb_ext P) = true)
    (he0 : ∀ (q1 : ℕ) (b : Bool), q1 ≤ 3 → (c0 q1, cst false b, consParams false) ∈ T.edges)
    (he : ∀ a b c : Bool, (cst a b, cst b c, geomParams a b) ∈ T.edges)
    (M_ge_2 : Bool) (P_exit : List DP13)
    (hexit : ∀ a : Bool, poolLeBool DP13.leBool P_exit
      (poolExtractRunToM1In M_ge_2 false false false a true
        (T.poolAt (cst a false))) = true) :
    ∃ Fmi' : M1InFrontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In Fmi') ∧
      SoundJuncPool (.m1In Fmi') (.std P_exit) ∧
      WinInv2 C nodeGeom r0 rule 2 (t + 1) (.m1In Fmi') := by
  have hS : CleanStrip C (cycShift (numIntervals_pos C) r0 t) := ⟨hg.hT_bound t ht hnm1, hdeg, htri⟩
  have hD : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) := by omega
  have hWxd := merged_far_cleanWx hg hcf ht hnm1 hhasT hS
  obtain ⟨q1, F1, hq1, hr1, htP, hsP, hinv1, hP1⟩ :=
    mergedT_init_fromM1 hg hcf ht hnm1 hcov hP hinv hD (hdeg 1 le_rfl (by omega))
      (hdeg 2 (by omega) (by omega)) htri in_m1_sel st1_is_2 qb_ext hqb ∅
      (fun _ _ u hu => absurd hu (Finset.notMem_empty u))
  classical
  obtain ⟨A, hA⟩ : ∃ A : Finset Plane, ∀ u ∈ A,
      (∀ x ∈ F1.proc, dist x u ≠ 1 ∧ x ≠ u) ∧ F1.rCur ≠ some u :=
    ⟨M.X.filter (fun u => (∀ x ∈ F1.proc, dist x u ≠ 1 ∧ x ≠ u) ∧ F1.rCur ≠ some u),
      fun u hu => (Finset.mem_filter.mp hu).2⟩
  obtain ⟨hinv2, hP2⟩ := mergedT_reserve hinv1 hP1 (R := geomU C (cycShift (numIntervals_pos C) r0 t) A L 0)
    (geom_reserveOK hS hL (fun y hy j hj hm => (hWxd j hj hm y hy).2) htP hsP
      hinv1.core.hrNext_spec hA)
  rw [Finset.empty_union] at hinv2
  have h₀ : MergedTStage C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 1
      (geomTraj C (cycShift (numIntervals_pos C) r0 t) A L F1.rCur (c0 q1) cst) 0 (eraseChargedRun F1 (geomU C (cycShift (numIntervals_pos C) r0 t) A L 0)) :=
    ⟨hinv2, htP, hsP, rfl⟩
  obtain ⟨a, hca, hpa⟩ := geomTraj_exit C (cycShift (numIntervals_pos C) r0 t) A (L := L) F1.rCur (c0 q1) cst hL1
  refine mergedT_fixpoint_exit_m1In_gen hg ht hnm1 ht1 hm1_next T hT (geomTraj C (cycShift (numIntervals_pos C) r0 t) A L F1.rCur (c0 q1) cst) L h₀
    (SoundPool10.of_poolLeBool (hinit q1 hq1) hP2) (by omega) rfl
    (fun k hk => hdeg (1 + k + 1) (by omega) (by omega))
    (fun k hk => htri (1 + k) (by omega)) (geomTraj_linked C (cycShift (numIntervals_pos C) r0 t) A L F1.rCur (c0 q1) cst L)
    (fun k hk F hst => by
      obtain ⟨hinvF, h1, h2, h3⟩ := hst
      exact geom_colData hS hL (fun y hy j hj hm => (hWxd j hj hm y hy).1) hk hinvF.core h1 h2
        (fun hk1 => h3.trans (firstThen_of_pos _ _ hk1)))
    (mergedT_htown_of_geom hg ht hnm1 hhasT _ L 1 (by omega)
      (fun k hk => hdeg (1 + k + 1) (by omega) (by omega))
      (fun k hk => htri (1 + k) (by omega)) (geomTraj_tgeo C (cycShift (numIntervals_pos C) r0 t) A L F1.rCur (c0 q1) cst))
    (fun k _ => geomTraj_edges C (cycShift (numIntervals_pos C) r0 t) A L F1.rCur (c0 q1) cst T (by rw [hr1]; exact fun b => he0 q1 b hq1) he k)
    (geomU_end C (cycShift (numIntervals_pos C) r0 t) A L) none (fun _ _ sm h => by cases h) M_ge_2 false false true ?_ ?_
    (fun _ _ h => absurd h (by decide)) P_exit ?_
  · show (none : Option Plane).isSome = _
    simp
  · rw [geomTraj_rC_end C (cycShift (numIntervals_pos C) r0 t) A F1.rCur (c0 q1) cst hL1]
    simp
  · rw [hca, hpa]
    exact hexit a

/-- **Single-interval long-run elimination on the geometric trajectory
(`clean_v10_refute_single`).** If the exit pool of the oracle-free executor
`s3_hi_geom_winInv2_step_std_std` closes non-negatively at the end junction
(`closeJuncPoolNonNeg`), the configuration is impossible. -/
theorem clean_v10_refute_single {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    {Fs : Frontier M} {P : List DP13} {tL_in : Bool} {em_in : Nat}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in (.std Fs))
    (hP : SoundPool13 Fs P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.std Fs))
    (hdeg : ∀ j, 1 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) → (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4)
    (htri : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (L : ℕ) (hL : intLen C (cycShift (numIntervals_pos C) r0 t) = L + 3) (hL1 : 1 ≤ L)
    (T : FixPoolTable) (hT : T.closedOK = true)
    (hrh : em_in = 1 → t ≠ 0 → RhombusFree12 C (cycShift (numIntervals_pos C) r0 t))
    (c0 : Bool → ℕ → ℕ) (cst : Bool → Bool → ℕ)
    (hinit : ∀ (l : Bool) (q1 : ℕ), (l = true → em_in = 1 ∧ t ≠ 0) → q1 ≤ 3 →
      poolLeBool DP10.leBool (T.poolAt (c0 l q1))
        (poolInitRunFromFrontier tL_in tL_in l q1
          (poolPrepNonM1 tL_in true (t == 0) em_in P)) = true)
    (he0 : ∀ (l : Bool) (q1 : ℕ) (b : Bool), (l = true → em_in = 1 ∧ t ≠ 0) → q1 ≤ 3 →
      (c0 l q1, cst false b, consParams l) ∈ T.edges)
    (he : ∀ a b c : Bool, (cst a b, cst b c, geomParams a b) ∈ T.edges)
    (M_ge_2 st3 : Bool) {em_out : Nat} (hem2 : em_out ≠ 2) (P_exit : List DP13)
    (hexit : ∀ a : Bool, poolLeBool DP13.leBool P_exit
      (poolExtractRunToFrontier M_ge_2 false false false a st3 false 0
        (T.poolAt (cst a false))) = true)
    (hclose : closeJuncPoolNonNeg (.std P_exit) true 0 = true) : False := by
  obtain ⟨F', hcov', hsound, -⟩ :=
    s3_hi_geom_winInv2_step_std_std hg hcf ht hnm1 hhasT hcov hP hinv hdeg htri L hL hL1 T hT
      hrh c0 cst hinit he0 he M_ge_2 st3 hem2 P_exit hexit
  exact outer_runFix_refute_none C (cycShift (numIntervals_pos C) r0 (t + 1)) hcov' hsound hclose

/-! ## Axiom Audit -/

#print axioms mergedAt_hang
#print axioms p_far_merged
#print axioms merged_far_p
#print axioms q_far_merged
#print axioms merged_far_q
#print axioms merged_far_merged
#print axioms merged_ne_of_lt
#print axioms merged_base_far
#print axioms merged_ne_p
#print axioms merged_ne_q
#print axioms geomTraj_linked
#print axioms geomTraj_params_zero
#print axioms geomTraj_params_succ
#print axioms geomTraj_edges
#print axioms geomTraj_exit
#print axioms geomTraj_tgeo
#print axioms geom_colData
#print axioms geom_reserveOK
#print axioms merged_far_cleanWx
#print axioms exists_v10_mergedTTraj
#print axioms s3_hi_geom_winInv2_step_std_std
#print axioms s3_hi_geom_winInv2_step_std_m1In
#print axioms s3_hi_geom_winInv2_step_m1_std
#print axioms s3_hi_geom_winInv2_step_m1_m1In
#print axioms clean_v10_refute_single

end Erdos1066.Lower19_72.OuterV10Geom
