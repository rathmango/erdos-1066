module

public import Erdos1066.Lower19_72_OuterCleanRun
public import Erdos1066.Lower19_72_OuterPentagonCredits

@[expose] public section

/-!
# Outer-Boundary Clean Run, `v10` State Machine (`CleanV10Inv`)

Generalization of `OuterCleanRun.CleanRunInv` that removes its boundary limitations:

* **generic reserved set `Wx`** instead of the hard-wired successor vertex `p_{E+1}`: the window
  level instantiates `Wx = {p_{D+1}}` when the successor block exists and `Wx = ∅` when the
  interval is the last block of the rule (`ra = 0`), so NO successor block is required;
* **`preSwap` exit**: the end junction `p_D` is entered with
  `Sw = unitNbs M.X p_D ∩ S.nextFrontier.charged` (`end_ext = 0`), and
  `Disjoint Sw (futureSelSet … (b + 1))` holds in both cases;
* **pending left flank** `rCur = some u` (`has_L1 = true`): the open `s`-flank of a `keep_s`
  entry (`em_in = 1`) is carried into `r_1` (`RunInitStep.hr1_merge_s`) and closed by the next
  column step / extraction (`r_km1_op = has_L_M = F.rCur.isSome`);
* **right flank at exit** (`leave_s = true`, `em_out = 1`): a charged upper neighbor `s_M` of
  the last apex `q_{D-2}` is swapped out of `charged` and left open in `sCur`, with the witness
  `q_{D-2} ∈ proc \ {p_D}` required by `winInv2_finish_nonM1_std`;
* **`.m1` entry** with the two `M1`-modeled facts `hq0` / `hqL` DISCHARGED from `WinInv2`,
  `winInv_qNext_fresh` and `WindowChordFree`, for both `in_m1_sel = false` and `true`;
* **`D = 2`** (single interior degree-4 tri-tri vertex) via two plain junction steps, for every
  standard entry mode `em_in` (including `keep_s`) and `em_out ≠ 2`.

Column model: the columns themselves stay in the `p/q` model of `OuterCleanRun` (merged rhombus
apices `t_k` and interior upper flanks are complement-charged neighbors of `q_k`, counted by
`q_ext_k ≤ 3`); the ONLY deferred flanks are the pending entry flank `r_1` and the exit flank
`s_M`. Every column step exposes all twelve `stepCol` parameters (all `false` / `te = 0` except
`r_km1_op = F.rCur.isSome`).

Explicit inputs that are NOT discharged here: the degree bound `qb_ext` of `q_0` for
`in_m1_sel = true`; for a pending entry flank (`has_L1`, `em_in = 1`) that `q_1`, `q_2` have no
common neighbor besides `p_2` (`hq12`); the geometric data of an exit flank `s_M`
(`leave_s = true`). `Open6Compl` (defined downstream in `OuterMidCorner`) is not produced.

* **Section 0:** local helpers. **Section 1:** `CleanV10Core`, column step `cleanV10Core_step`.
* **Section 2 / 2b:** interval-level exits (`std` with `preSwap` + optional `s_M`, `m1In`,
  `open6`) and entries (standard frontier with `has_L1`, `M1`-out frontier with `in_m1_sel`).
* **Section 3:** window-level `CleanV10Inv`, `cleanV10_step`, `cleanV10_run`.
* **Section 4:** window-level exits `cleanV10_extract_std` / `_open6` / `_m1In`.
* **Section 5:** window-level entries `cleanV10_init_fromFrontier` (`_auto`), `cleanV10_init_fromM1`.
* **Section 6:** `D = 2`: `cleanV10_D2_winInv2_step`.
* **Section 7:** sweep containment `CleanSweepOK` (Boolean kernel check `cleanSweepCheck`) and the
  unified `WinInv2 … t → WinInv2 … (t + 1)` executors `cleanV10_winInv2_step_{std,m1}_{std,m1In}`,
  `cleanV10_strip_winInv2_step` (`D ≥ 2`).
-/

namespace Erdos1066.Lower19_72.OuterCleanV10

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
open Erdos1066.Lower19_72.OuterCertFast
open Erdos1066.Lower19_72.OuterGeomBridge
open Erdos1066.Lower19_72.OuterWindowRefute
open Erdos1066.Lower19_72.OuterWindowExec
open Erdos1066.Lower19_72.OuterWindowSteps
open Erdos1066.Lower19_72.OuterWindowTrans
open Erdos1066.Lower19_72.OuterStripExec
open Erdos1066.Lower19_72.OuterStripRun
open Erdos1066.Lower19_72.OuterIntraSep
open Erdos1066.Lower19_72.OuterDispatch
open Erdos1066.Lower19_72.OuterCleanRun

/-! ## Section 0: Local Membership Helpers & Interval Separation -/

private lemma mem_insOpt_iff {o : Option Plane} {s : Finset Plane} {x : Plane} :
    x ∈ insOpt o s ↔ o = some x ∨ x ∈ s := by
  classical
  cases o with
  | none => simp [insOpt]
  | some v => simp [insOpt, eq_comm]

private lemma mem_deferred_iff {M : MinimalCounterexample19_72} (F : Frontier M) (x : Plane) :
    x ∈ F.deferred ↔ x = F.pCur ∨ F.qCur = some x ∨ F.sCur = some x := by
  classical
  unfold Frontier.deferred
  cases hq : F.qCur <;> cases hs : F.sCur <;> simp [eq_comm, or_comm, or_left_comm]

private lemma mem_runDeferred_iff {M : MinimalCounterexample19_72} (F : RunFrontier M) (x : Plane) :
    x ∈ runDeferred F ↔
      x = F.pPrev ∨ x = F.qPrev ∨ F.tPrev = some x ∨ F.sPrev = some x ∨ F.rCur = some x ∨
        F.rNext = some x := by
  classical
  simp [runDeferred, mem_insOpt_iff]

/-- `p_{j₁}` vs `q_{j₂}` (`j₁ + 1 ≤ j₂ < D`). -/
private lemma pq_right {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {j₁ j₂ : ℕ} (h12 : j₁ + 1 ≤ j₂) (hj2 : j₂ < intLen C r) :
    dist (ivP C r j₁) (ivQ C r j₂) ≠ 1 ∧ ivP C r j₁ ≠ ivQ C r j₂ :=
  (interval_p_q_dist_gt_one_right C r hT h12 hj2).2

/-- `q_{j₁}` vs `p_{j₂}` (`j₁ + 2 ≤ j₂ ≤ D`). -/
private lemma pq_left {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {j₁ j₂ : ℕ} (h12 : j₁ + 2 ≤ j₂) (hj2 : j₂ ≤ intLen C r) :
    dist (ivQ C r j₁) (ivP C r j₂) ≠ 1 ∧ ivQ C r j₁ ≠ ivP C r j₂ :=
  (interval_p_q_dist_gt_one_left C r hT h12 hj2).2

/-- `q_{j₁}` vs `q_{j₂}` (`j₁ + 2 ≤ j₂ < D`). -/
private lemma qq_sep {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {j₁ j₂ : ℕ} (h12 : j₁ + 2 ≤ j₂) (hj2 : j₂ < intLen C r) :
    dist (ivQ C r j₁) (ivQ C r j₂) ≠ 1 ∧ ivQ C r j₁ ≠ ivQ C r j₂ :=
  (interval_q_q_dist_gt_one C r hT h12 hj2).2

/-- `p_{j₁}` vs `p_{j₂}` (`j₁ + 2 ≤ j₂ ≤ D`). -/
private lemma pp_sep {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) {j₁ j₂ : ℕ} (h12 : j₁ + 2 ≤ j₂) (hj2 : j₂ ≤ intLen C r) :
    dist (ivP C r j₁) (ivP C r j₂) ≠ 1 ∧ ivP C r j₁ ≠ ivP C r j₂ :=
  (interval_p_p_dist_gt_one C r h12 hj2).2

/-- Distinct boundary vertices `p_{j₁} ≠ p_{j₂}` (`j₁ < j₂ ≤ D + 1`). -/
private lemma ivP_ne {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) {j₁ j₂ : ℕ} (h : j₁ < j₂) (h2 : j₂ ≤ intLen C r + 1) :
    ivP C r j₁ ≠ ivP C r j₂ := by
  have hD5 := intLen_add_five_le_verts_length C r
  intro heq
  have hidx : intVert C r j₁ = intVert C r j₂ := C.poly.v_inj heq
  have hsh : intVert C r j₂ = shiftVert C (intVert C r j₁) (j₂ - j₁) := by
    show shiftVert C (deg3Idx C r) j₂ = shiftVert C (shiftVert C (deg3Idx C r) j₁) (j₂ - j₁)
    rw [shiftVert_add]; congr 1; omega
  refine shiftVert_ne_self_of_pos_lt C (intVert C r j₁) (by omega : 1 ≤ j₂ - j₁) (by omega) ?_
  rw [← hsh]; exact hidx.symm

/-- `p_j ≠ q_j`, `p_{j+1} ≠ q_j`. -/
private lemma ivQ_ne_base {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (j : ℕ) :
    ivQ C r j ≠ ivP C r j ∧ ivQ C r j ≠ ivP C r (j + 1) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hd := (ivQ_dists C r j).1
    rw [h, dist_self] at hd; norm_num at hd
  · have hd := (ivQ_dists C r j).2
    rw [h, dist_self] at hd; norm_num at hd

/-- Exact neighbor set of a degree-4 tri-tri interval vertex `p_{m+1}`. -/
private lemma nb_deg4 {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (m : ℕ)
    (hdeg : (unitNbs M.X (ivP C r (m + 1))).card = 4)
    (htri0 : isTriEdge M.X C (intVert C r m))
    (htri1 : isTriEdge M.X C (intVert C r (m + 1))) :
    unitNbs M.X (ivP C r (m + 1)) =
      {ivP C r m, ivP C r (m + 2), ivQ C r m, ivQ C r (m + 1)} := by
  have h := (deg4_tri_tri_unitNbs C (intVert C r (m + 1)) hdeg
    (by rw [prev_intVert_succ]; exact htri0) htri1).2.2.2.2.2.2.2
  rw [prev_intVert_succ, next_intVert] at h
  exact h

/-- Members of the reserved future set at the last column `m` (`E = m + 2`). -/
private lemma fut_cases {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) {m : ℕ} {v : Plane} (h : v ∈ runFutureSet C r (m + 2) m) :
    v = ivP C r (m + 2) ∨ v = ivQ C r (m + 1) ∨ v = ivP C r (m + 1) := by
  obtain ⟨-, hj | hj⟩ := (mem_runFutureSet_iff C r (m + 2) m).mp h
  · obtain ⟨j, hj1, hj2, rfl⟩ := hj
    by_cases hj' : j = m + 1
    · subst hj'; exact Or.inr (Or.inr rfl)
    · have hj'' : j = m + 2 := by omega
      subst hj''; exact Or.inl rfl
  · obtain ⟨j, hj1, hj2, rfl⟩ := hj
    have hj' : j = m + 1 := by omega
    subst hj'; exact Or.inr (Or.inl rfl)

/-- Distinctness of the remaining reserved vertices from the new column `(p_{m+1}, q_{m+1})`. -/
private lemma fut_succ_ne {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6) {E m : ℕ}
    (hE : E ≤ intLen C r)
    (h1 : ivP C r (m + 1) ≠ ivP C r (m + 2)) (h2 : ivQ C r (m + 1) ≠ ivP C r (m + 2))
    (h3 : ivQ C r (m + 2) ≠ ivQ C r (m + 1))
    {y : Plane} (hy : y ∈ runFutureSet C r E (m + 1)) :
    y ≠ ivP C r (m + 1) ∧ y ≠ ivQ C r (m + 1) := by
  obtain ⟨-, hj | hj⟩ := (mem_runFutureSet_iff C r E (m + 1)).mp hy
  · obtain ⟨j, hj1, hjE, rfl⟩ := hj
    by_cases hj2 : j = m + 2
    · subst hj2; exact ⟨h1.symm, h2.symm⟩
    · exact ⟨(pp_sep C r (by omega) (by omega)).2.symm,
        (pq_left C r hT (by omega) (by omega)).2.symm⟩
  · obtain ⟨j, hj1, hjE, rfl⟩ := hj
    refine ⟨(pq_right C r hT (by omega) (by omega)).2.symm, ?_⟩
    by_cases hj2 : j = m + 2
    · subst hj2; exact h3
    · exact (qq_sep C r hT (by omega) (by omega)).2.symm

/-- Distinctness of the remaining reserved vertices from the closed column `(p_m, q_m)`. -/
private lemma fut_succ_ne_prev {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6) {E m : ℕ}
    (hE : E ≤ intLen C r)
    {y : Plane} (hy : y ∈ runFutureSet C r E (m + 1)) :
    y ≠ ivP C r m ∧ y ≠ ivQ C r m := by
  obtain ⟨-, hj | hj⟩ := (mem_runFutureSet_iff C r E (m + 1)).mp hy
  · obtain ⟨j, hj1, hjE, rfl⟩ := hj
    exact ⟨(pp_sep C r (by omega) (by omega)).2.symm,
      (pq_left C r hT (by omega) (by omega)).2.symm⟩
  · obtain ⟨j, hj1, hjE, rfl⟩ := hj
    exact ⟨(pq_right C r hT (by omega) (by omega)).2.symm,
      (qq_sep C r hT (by omega) (by omega)).2.symm⟩

/-! ## Section 1: `CleanV10Core`, `CleanV10Inv`, Column Step -/

/-- **Interval-level `v10` clean-run invariant after column `m`** (`pPrev = p_m`, `qPrev = q_m`)
of interval `r`, with end index `E` and a GENERIC extra reserved set `Wx`:

* `hcov`, `hqPrev`, `htPrev_spec`, `hsPrev_spec`, `hrNext_spec`: `RunFrontierCov` at `p_m`, the
  active apex is `q_m`, no merged apex / right flank / next-left flank is deferred;
* `hrCur_spec`: a pending left flank `rCur = some u` (the `r_1` of a `has_L1` entry) is outside
  the reserved sets and not adjacent to the next column `(p_{m+1}, q_{m+1})`;
* `hpPrev_nbs`: every neighbor of `p_m` is `p_{m+1}`, `q_m`, or already charged;
* `hcompl`: complement coverage outside `Wx ∪ runFutureSet C r E m`;
* `hfresh`: reserved run vertices are neither processed nor charged;
* `hWx_sep`, `hWx_ch`: `Wx` is never charged and separated from the run columns;
* `hproc_ch`: every closed processed vertex is charged or not adjacent to any remaining apex. -/
structure CleanV10Core {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (E m : ℕ) (Wx : Finset Plane) (F : RunFrontier M) : Prop where
  hm_pos : 1 ≤ m
  hm_end : m + 2 ≤ E
  hend : E ≤ intLen C r
  hcov : RunFrontierCov C F (intVert C r m)
  hqPrev : F.qPrev = ivQ C r m
  htPrev_spec : F.tPrev = none
  hsPrev_spec : F.sPrev = none
  hrNext_spec : F.rNext = none
  hrCur_spec : ∀ u, F.rCur = some u →
    u ∉ Wx ∧ u ∉ runFutureSet C r E m ∧ dist (ivP C r (m + 1)) u ≠ 1 ∧
      dist (ivQ C r (m + 1)) u ≠ 1
  hpPrev_nbs : unitNbs M.X F.pPrev ⊆ insert (ivP C r (m + 1)) (insert F.qPrev F.charged)
  hcompl : RunCompl F (Wx ∪ runFutureSet C r E m)
  hfresh : ∀ y ∈ runFutureSet C r E m, y ∉ F.proc ∧ y ∉ F.charged
  hWx_sep : ∀ y ∈ Wx, (∀ j, j + 2 ≤ E → dist (ivQ C r j) y ≠ 1 ∧ ivQ C r j ≠ y) ∧
    (∀ j, j ≤ E → ivP C r j ≠ y)
  hWx_ch : ∀ y ∈ Wx, y ∉ F.charged
  hproc_ch : ∀ x ∈ F.proc, x ≠ F.pPrev → x ≠ F.qPrev →
    x ∈ F.charged ∨ ∀ j, m ≤ j → j < E → dist x (ivQ C r j) ≠ 1

/-- The active boundary vertex of a `CleanV10Core` frontier is `p_m`. -/
theorem CleanV10Core.hpPrev {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {E m : ℕ} {Wx : Finset Plane} {F : RunFrontier M}
    (h : CleanV10Core C r E m Wx F) : F.pPrev = ivP C r m :=
  h.hcov.hpPrev

/-- Under `CleanV10Core`, a closed processed vertex is never adjacent to a reserved vertex. -/
theorem CleanV10Core.sep_future {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {E m : ℕ} {Wx : Finset Plane} {F : RunFrontier M}
    (h : CleanV10Core C r E m Wx F) {x : Plane} (hx : x ∈ F.proc)
    (hxp : x ≠ F.pPrev) (hxq : x ≠ F.qPrev) {y : Plane}
    (hy : y ∈ runFutureSet C r E m) : dist x y ≠ 1 := by
  intro hd
  have hact : ¬ runIsActive F x := by
    rintro (h1 | h1 | h1)
    · exact hxp h1
    · exact hxq h1
    · rw [h.htPrev_spec] at h1; cases h1
  have hyX : y ∈ M.X := ((mem_runFutureSet_iff C r E m).mp hy).1
  have hmem : y ∈ unitNbs M.X x := Finset.mem_filter.mpr ⟨hyX, hd⟩
  rcases Finset.mem_union.mp (h.hcov.hcov_inner x hx hact hmem) with hc | hdf
  · exact (h.hfresh y hy).2 hc
  · rcases (mem_runDeferred_iff F y).mp hdf with h1 | h1 | h1 | h1 | h1 | h1
    · exact (h.hfresh y hy).1 (h1 ▸ F.hp_mem)
    · exact (h.hfresh y hy).1 (h1 ▸ F.hq_mem)
    · rw [h.htPrev_spec] at h1; cases h1
    · rw [h.hsPrev_spec] at h1; cases h1
    · exact (h.hrCur_spec y h1).2.1 hy
    · rw [h.hrNext_spec] at h1; cases h1

/-- Every unit neighbor of a remaining apex `q_j` (`m ≤ j < E`) is reserved, active, the pending
left flank, or already charged. -/
theorem CleanV10Core.q_nbs {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {E m : ℕ} {Wx : Finset Plane} {F : RunFrontier M}
    (hinv : CleanV10Core C r E m Wx F) {j : ℕ} (hj : m ≤ j) (hj' : j < E)
    {v : Plane} (hv : v ∈ unitNbs M.X (ivQ C r j)) :
    v ∈ Wx ∨ v ∈ runFutureSet C r E m ∨ v = F.pPrev ∨ v = F.qPrev ∨ F.rCur = some v ∨
      v ∈ F.charged := by
  classical
  have hvX : v ∈ M.X := (Finset.mem_filter.mp hv).1
  have hdv : dist (ivQ C r j) v = 1 := (Finset.mem_filter.mp hv).2
  by_cases hvWx : v ∈ Wx
  · exact Or.inl hvWx
  by_cases hvW : v ∈ runFutureSet C r E m
  · exact Or.inr (Or.inl hvW)
  by_cases hvp : v = F.pPrev
  · exact Or.inr (Or.inr (Or.inl hvp))
  by_cases hvq : v = F.qPrev
  · exact Or.inr (Or.inr (Or.inr (Or.inl hvq)))
  by_cases hvP : v ∈ F.proc
  · rcases hinv.hproc_ch v hvP hvp hvq with hc | hfar
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hc))))
    · exact absurd (by rwa [dist_comm]) (hfar j hj hj')
  · have hcd := hinv.hcompl v hvX (fun h => by
      rcases Finset.mem_union.mp h with h | h
      · exact hvWx h
      · exact hvW h) hvP
    rcases Finset.mem_union.mp hcd with hc | hd
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hc))))
    · rcases (mem_runDeferred_iff F v).mp hd with h | h | h | h | h | h
      · exact absurd h hvp
      · exact absurd h hvq
      · rw [hinv.htPrev_spec] at h; cases h
      · rw [hinv.hsPrev_spec] at h; cases h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · rw [hinv.hrNext_spec] at h; cases h

/-- Charged set of the next frontier of a `t`-free column step that closes the pending left
flank `F.rCur` and opens no new flank. -/
private lemma colStep_charged_iff {M : MinimalCounterexample19_72} {F : RunFrontier M}
    {a b c d e f g h i : Bool} {te qe : Nat}
    (S : RunColStep F a b c d e f g h i false te qe)
    (hsN : S.sNext = none) (hrN : S.rCurNext = none) (hrNN : S.rNextNext = none)
    (hs : F.sPrev = none) (ht : F.tPrev = none) (v : Plane) :
    v ∈ S.nextFrontier.charged ↔ F.rCur = some v ∨ v = F.pPrev ∨ v = F.qPrev ∨ v ∈ F.charged := by
  classical
  show v ∈ DPRun.colNextCharged F S.tCur false \ DPRun.colFlanks S.sNext S.rCurNext S.rNextNext ↔ _
  simp [DPRun.colNextCharged, DPRun.colFlanks, mem_insOpt_iff, hs, ht, hsN, hrN, hrNN]

/-- Processed set of the next frontier of a `t`-free column step. -/
private lemma colStep_proc_iff {M : MinimalCounterexample19_72} {F : RunFrontier M}
    {a b c d e f g h i j : Bool} {te qe : Nat}
    (S : RunColStep F a b c d e f g h i j te qe) (htC : S.tCur = none) (v : Plane) :
    v ∈ S.nextFrontier.proc ↔ v = S.pK ∨ v = S.qK ∨ v ∈ F.proc := by
  classical
  show v ∈ DPRun.colNextProc F S.pK S.qK S.tCur ↔ _
  simp [DPRun.colNextProc, mem_insOpt_iff, htC]

/-- **`v10` Clean-Run Column Step (`cleanV10Core_step`), interval level.**
From `CleanV10Core C r E m Wx F` with `m + 3 ≤ E`, degree-4 vertices `p_{m+1}`, `p_{m+2}` and
triangular edges `m`, `m + 1`, `m + 2`, constructs the `RunColStep` adding column
`(p_{m+1}, q_{m+1})` — ALL geometric fields proved — closing the pending left flank
(`r_km1_op = F.rCur.isSome`), and re-establishes `CleanV10Core` at `m + 1` with no pending
flank. -/
theorem cleanV10Core_step {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {E m : ℕ} {Wx : Finset Plane} {F : RunFrontier M} {P : List DP10}
    (hinv : CleanV10Core C r E m Wx F) (hP : SoundPool10 F P) (hmE : m + 3 ≤ E)
    (hdeg1 : (unitNbs M.X (ivP C r (m + 1))).card = 4)
    (hdeg2 : (unitNbs M.X (ivP C r (m + 2))).card = 4)
    (htri0 : isTriEdge M.X C (intVert C r m))
    (htri1 : isTriEdge M.X C (intVert C r (m + 1)))
    (htri2 : isTriEdge M.X C (intVert C r (m + 2))) :
    ∃ (q_ext_k : ℕ)
      (S : RunColStep F false false false false false false false F.rCur.isSome false false 0
        q_ext_k),
      q_ext_k ≤ 3 ∧
      S.pK = ivP C r (m + 1) ∧ S.qK = ivQ C r (m + 1) ∧ S.tCur = none ∧
      S.nextFrontier.rCur = none ∧
      CleanV10Core C r E (m + 1) Wx S.nextFrontier ∧
      SoundPool10 S.nextFrontier
        (poolStepCol10 false false false false false false false F.rCur.isSome false false 0
          q_ext_k P) := by
  classical
  have hE := hinv.hend
  have hpPrev : F.pPrev = ivP C r m := hinv.hpPrev
  have hqPrev : F.qPrev = ivQ C r m := hinv.hqPrev
  -- local frame around `q_{m+1}`
  obtain ⟨-, -, hnbL, -, ⟨hqX, -, hqRX⟩, ⟨hpLq, hpRq⟩, -, -, hpLR, -, -, -, -, -, -, hqR_q⟩ :=
    clean_apex_frame C (deg3Idx C r) m hdeg1 hdeg2 htri0 htri1 htri2
  have hnbK : unitNbs M.X (ivP C r (m + 1)) =
      {ivP C r m, ivP C r (m + 2), ivQ C r m, ivQ C r (m + 1)} := hnbL
  have hQK_X : ivQ C r (m + 1) ∈ M.X := hqX
  have hPKN : ivP C r (m + 1) ≠ ivP C r (m + 2) := hpLR
  have hQN_QK : ivQ C r (m + 2) ≠ ivQ C r (m + 1) := hqR_q
  have hQK_ne_PK : ivQ C r (m + 1) ≠ ivP C r (m + 1) := (ivQ_ne_base C r (m + 1)).1
  have hQK_ne_PN : ivQ C r (m + 1) ≠ ivP C r (m + 2) := (ivQ_ne_base C r (m + 1)).2
  -- reserved vertices
  have hPK_fut : ivP C r (m + 1) ∈ runFutureSet C r E m :=
    ivP_mem_runFutureSet C r le_rfl (by omega)
  have hQK_fut : ivQ C r (m + 1) ∈ runFutureSet C r E m :=
    ivQ_mem_runFutureSet C r le_rfl (by omega) htri1
  have hPN_fut : ivP C r (m + 2) ∈ runFutureSet C r E m :=
    ivP_mem_runFutureSet C r (by omega) (by omega)
  have hQN_fut : ivQ C r (m + 2) ∈ runFutureSet C r E m :=
    ivQ_mem_runFutureSet C r (by omega) (by omega) htri2
  have hP0_QK : dist (ivP C r m) (ivQ C r (m + 1)) ≠ 1 :=
    (pq_right C r hT (by omega) (by omega)).1
  -- the column step
  let qe : ℕ := (unitNbs M.X (ivQ C r (m + 1)) ∩
    (F.charged \ DPRun.colFlanks none none none)).card
  let S : RunColStep F false false false false false false false F.rCur.isSome false false 0 qe :=
    { pK := ivP C r (m + 1)
      qK := ivQ C r (m + 1)
      tCur := none
      sNext := none
      rCurNext := none
      rNextNext := none
      ht_prev_eq := by rw [hinv.htPrev_spec]; rfl
      ht_cur_eq := rfl
      hs_prev_eq := by rw [hinv.hsPrev_spec]; rfl
      hr_cur_eq := rfl
      hs_next_eq := rfl
      hr_next_eq := rfl
      hrn_next_eq := rfl
      hpK_X := C.mem_X _
      hqK_X := hQK_X
      hpK_fresh := hinv.hfresh _ hPK_fut
      hqK_fresh := ⟨(hinv.hfresh _ hQK_fut).1, (hinv.hfresh _ hQK_fut).2, hQK_ne_PK⟩
      htCur_fresh := fun _ h => by cases h
      hpK_nbs_proc := by
        intro x hx hd
        by_contra hne
        push Not at hne
        exact hinv.sep_future hx hne.1 hne.2 hPK_fut hd
      hqK_nbs_proc := by
        intro x hx hd
        by_contra hxq
        by_cases hxp : x = F.pPrev
        · rw [hxp, hpPrev] at hd; exact hP0_QK hd
        · exact hinv.sep_future hx hxp hxq hQK_fut hd
      htCur_nbs_proc := fun _ h => by cases h
      htCur_not_pK := fun _ h => by cases h
      hpK_ext := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv
        obtain ⟨hnb, hch⟩ := Finset.mem_inter.mp hv
        have hch' : v ∈ F.charged := (Finset.mem_sdiff.mp hch).1
        rw [hnbK] at hnb
        simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
        rcases hnb with rfl | rfl | rfl | rfl
        · exact F.hp_not_ch (hpPrev ▸ hch')
        · exact (hinv.hfresh _ hPN_fut).2 hch'
        · exact F.hq_not_ch (hqPrev ▸ hch')
        · exact (hinv.hfresh _ hQK_fut).2 hch'
      hqK_ext := le_refl _
      htCur_ext := fun _ h => by cases h
      hpPrev_not_qK := by rw [hpPrev]; exact hP0_QK
      hpPrev_not_tCur := fun _ h => by cases h
      htPrev_not_pK := fun t0 h => by rw [hinv.htPrev_spec] at h; cases h
      htPrev_not_qK := fun t0 h => by rw [hinv.htPrev_spec] at h; cases h
      hsPrev_not_pKqK := fun u h => by rw [hinv.hsPrev_spec] at h; cases h
      hrCur_not_pKqK := fun u h =>
        ⟨(hinv.hrCur_spec u h).2.2.1, (hinv.hrCur_spec u h).2.2.2, fun h3 => by cases h3⟩
      hnext_flanks :=
        ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩
      hnew_ne_old_flanks :=
        ⟨(fun u h =>
            ⟨(fun h' => (hinv.hrCur_spec u h).2.1 (by rw [h']; exact hPK_fut)),
             (fun h' => (hinv.hrCur_spec u h).2.1 (by rw [h']; exact hQK_fut)),
             (fun _ h' => by cases h')⟩),
         (fun u h => by rw [hinv.hsPrev_spec] at h; cases h)⟩ }
  have hSp : S.pK = ivP C r (m + 1) := rfl
  have hSq : S.qK = ivQ C r (m + 1) := rfl
  have hSt : S.tCur = none := rfl
  have hch' : ∀ v, v ∈ S.nextFrontier.charged ↔
      F.rCur = some v ∨ v = F.pPrev ∨ v = F.qPrev ∨ v ∈ F.charged :=
    colStep_charged_iff S rfl rfl rfl hinv.hsPrev_spec hinv.htPrev_spec
  have hch_p : F.pPrev ∈ S.nextFrontier.charged := (hch' _).mpr (Or.inr (Or.inl rfl))
  have hch_q : F.qPrev ∈ S.nextFrontier.charged := (hch' _).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hch_old : ∀ {v}, v ∈ F.charged → v ∈ S.nextFrontier.charged :=
    fun h => (hch' _).mpr (Or.inr (Or.inr (Or.inr h)))
  have hch_r : ∀ {v}, F.rCur = some v → v ∈ S.nextFrontier.charged :=
    fun h => (hch' _).mpr (Or.inl h)
  have hproc' : ∀ v, v ∈ S.nextFrontier.proc ↔
      v = ivP C r (m + 1) ∨ v = ivQ C r (m + 1) ∨ v ∈ F.proc :=
    colStep_proc_iff S rfl
  have hdefP : ivP C r (m + 1) ∈ runDeferred S.nextFrontier :=
    (mem_runDeferred_iff S.nextFrontier _).mpr (Or.inl rfl)
  have hdefQ : ivQ C r (m + 1) ∈ runDeferred S.nextFrontier :=
    (mem_runDeferred_iff S.nextFrontier _).mpr (Or.inr (Or.inl rfl))
  have hrn : ∀ u, F.rNext = some u → S.rCurNext = some u := fun u h => by
    rw [hinv.hrNext_spec] at h; cases h
  have hcomplS : RunCompl S.nextFrontier (Wx ∪ runFutureSet C r E m) :=
    runCompl_stepCol S hinv.hcompl hrn
  -- coverage of the closed vertices `p_m`, `q_m`
  have hpPrev_cov : unitNbs M.X F.pPrev ⊆ S.nextFrontier.charged ∪ runDeferred S.nextFrontier := by
    intro v hv
    have h3 := hinv.hpPrev_nbs hv
    simp only [Finset.mem_insert] at h3
    rcases h3 with rfl | rfl | h3
    · exact Finset.mem_union_right _ hdefP
    · exact Finset.mem_union_left _ hch_q
    · exact Finset.mem_union_left _ (hch_old h3)
  have hqPrev_cov : unitNbs M.X F.qPrev ⊆ S.nextFrontier.charged ∪ runDeferred S.nextFrontier := by
    intro v hv
    rw [hqPrev] at hv
    rcases hinv.q_nbs le_rfl (by omega) hv with h | h | h | h | h | h
    · exact absurd (Finset.mem_filter.mp hv).2 ((hinv.hWx_sep v h).1 m (by omega)).1
    · have hdv : dist (ivQ C r m) v = 1 := (Finset.mem_filter.mp hv).2
      obtain ⟨-, hj | hj⟩ := (mem_runFutureSet_iff C r E m).mp h
      · obtain ⟨j, h1, h2, rfl⟩ := hj
        by_cases hj1 : j = m + 1
        · subst hj1; exact Finset.mem_union_right _ hdefP
        · exact absurd hdv (pq_left C r hT (by omega) (by omega)).1
      · obtain ⟨j, h1, h2, rfl⟩ := hj
        by_cases hj1 : j = m + 1
        · subst hj1; exact Finset.mem_union_right _ hdefQ
        · exact absurd hdv (qq_sep C r hT (by omega) (by omega)).1
    · rw [h]; exact Finset.mem_union_left _ hch_p
    · rw [h]; exact Finset.mem_union_left _ hch_q
    · exact Finset.mem_union_left _ (hch_r h)
    · exact Finset.mem_union_left _ (hch_old h)
  obtain ⟨hcov', hP'⟩ := outer_stepRunCol_cov C hinv.hcov hP S
    (by rw [next_intVert])
    (fun u h => by rw [hinv.hrNext_spec] at h; cases h)
    hpPrev_cov hqPrev_cov
    (fun t0 h => by rw [hinv.htPrev_spec] at h; cases h)
    (fun h => by cases h)
  rw [next_intVert] at hcov'
  refine ⟨qe, S, ?_, hSp, hSq, hSt, rfl, ?_, hP'⟩
  · -- `q_ext_k ≤ 3`
    have h4 := (clean_apex_upper_card_le3_ext C (deg3Idx C r) m hdeg1 hdeg2 htri0 htri1 htri2
      (charged := F.charged) (flanks := DPRun.colFlanks none none none)
      (fun h => (hinv.hfresh _ hPK_fut).2 (Finset.mem_sdiff.mp h).1)
      (fun h => (hinv.hfresh _ hPN_fut).2 (Finset.mem_sdiff.mp h).1)
      (fun h => F.hq_not_ch (hqPrev ▸ (Finset.mem_sdiff.mp h).1))
      (fun h => (hinv.hfresh _ hQN_fut).2 (Finset.mem_sdiff.mp h).1)).2.2.2
    have h5 : qe + _ ≤ 3 := h4
    omega
  · refine
      { hm_pos := by omega
        hm_end := by omega
        hend := hE
        hcov := hcov'
        hqPrev := rfl
        htPrev_spec := rfl
        hsPrev_spec := rfl
        hrNext_spec := rfl
        hrCur_spec := fun u h => by
          have h' : (none : Option Plane) = some u := h
          cases h'
        hpPrev_nbs := ?_
        hcompl := ?_
        hfresh := ?_
        hWx_sep := hinv.hWx_sep
        hWx_ch := ?_
        hproc_ch := ?_ }
    · -- neighbors of `p_{m+1}`
      intro v hv
      have hv' : v ∈ unitNbs M.X (ivP C r (m + 1)) := hv
      rw [hnbK] at hv'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
      rcases hv' with rfl | rfl | rfl | rfl
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hpPrev ▸ hch_p))
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hqPrev ▸ hch_q))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · -- complement coverage with the shrunken reserved set
      intro v hvX hvW hvP
      by_cases hvm : v ∈ runFutureSet C r E m
      · exfalso
        obtain ⟨-, hj | hj⟩ := (mem_runFutureSet_iff C r E m).mp hvm
        · obtain ⟨j, h1, h2, rfl⟩ := hj
          by_cases hj1 : j = m + 1
          · subst hj1; exact hvP ((hproc' _).mpr (Or.inl rfl))
          · exact hvW (Finset.mem_union_right _ (ivP_mem_runFutureSet C r (by omega) h2))
        · obtain ⟨j, h1, h2, rfl⟩ := hj
          by_cases hj1 : j = m + 1
          · subst hj1; exact hvP ((hproc' _).mpr (Or.inr (Or.inl rfl)))
          · exact hvW (Finset.mem_union_right _ ((mem_runFutureSet_iff C r E (m + 1)).mpr
              ⟨hvX, Or.inr ⟨j, by omega, h2, rfl⟩⟩))
      · refine hcomplS v hvX (fun h => ?_) hvP
        rcases Finset.mem_union.mp h with h | h
        · exact hvW (Finset.mem_union_left _ h)
        · exact hvm h
    · -- freshness of the remaining reserved vertices
      intro y hy
      have hym : y ∈ runFutureSet C r E m := runFutureSet_anti C r E (Nat.le_succ m) hy
      have hyF := hinv.hfresh y hym
      have hne := fut_succ_ne C r hT hE hPKN hQK_ne_PN hQN_QK hy
      refine ⟨fun hp => ?_, fun hc => ?_⟩
      · rcases (hproc' y).mp hp with h | h | h
        · exact hne.1 h
        · exact hne.2 h
        · exact hyF.1 h
      · rcases (hch' y).mp hc with h | h | h | h
        · exact (hinv.hrCur_spec y h).2.1 hym
        · exact hyF.1 (h ▸ F.hp_mem)
        · exact hyF.1 (h ▸ F.hq_mem)
        · exact hyF.2 h
    · -- `Wx` stays uncharged
      intro y hy hc
      rcases (hch' _).mp hc with h | h | h | h
      · exact (hinv.hrCur_spec y h).1 hy
      · rw [hpPrev] at h; exact (hinv.hWx_sep y hy).2 m (by omega) h.symm
      · rw [hqPrev] at h; exact ((hinv.hWx_sep y hy).1 m (by omega)).2 h.symm
      · exact hinv.hWx_ch y hy h
    · -- closed processed vertices
      intro x hx hxp hxq
      rcases (hproc' x).mp hx with h | h | hxF
      · exact absurd h hxp
      · exact absurd h hxq
      · by_cases hxp0 : x = F.pPrev
        · exact Or.inl (hxp0 ▸ hch_p)
        · by_cases hxq0 : x = F.qPrev
          · exact Or.inl (hxq0 ▸ hch_q)
          · rcases hinv.hproc_ch x hxF hxp0 hxq0 with hc | hfar
            · exact Or.inl (hch_old hc)
            · exact Or.inr (fun j h1 h2 => hfar j (by omega) h2)

/-! ## Section 2: Interval-Level Exits (`std` with `preSwap` & `s_M`, `m1In`, `open6`) -/

private lemma mem_extractPbCharged_imp {M : MinimalCounterexample19_72} {F : RunFrontier M}
    {sM : Option Plane} {ls : Bool} (hs : F.sPrev = none) (ht : F.tPrev = none) {v : Plane}
    (h : v ∈ extractPbCharged F sM ls) :
    v = F.pPrev ∨ v = F.qPrev ∨ F.rCur = some v ∨ sM = some v ∨ v ∈ F.charged := by
  classical
  cases ls <;> simp [extractPbCharged, mem_insOpt_iff, hs, ht] at h <;> tauto

/-- Charged set of the standard frontier produced by a `t`-free closing step whose optional
right flank `sM` is an already charged vertex. -/
private lemma extract_charged_iff {M : MinimalCounterexample19_72} {F : RunFrontier M}
    {a b c d e f ls : Bool} (S : RunExtractPbStep F a b c d e f ls)
    (hs : F.sPrev = none) (ht : F.tPrev = none)
    (hsM : ∀ sm, S.sM = some sm → sm ∈ F.charged) (v : Plane) :
    v ∈ S.nextFrontier.charged ↔
      (v = F.pPrev ∨ v = F.qPrev ∨ F.rCur = some v ∨ v ∈ F.charged) ∧
        (ls = true → S.sM ≠ some v) := by
  classical
  have h1 := hsM v
  cases ls
  · have hE : S.nextFrontier.charged = extractPbCharged F S.sM false := rfl
    rw [hE]
    simp [extractPbCharged, mem_insOpt_iff, hs, ht]
    tauto
  · have hE : S.nextFrontier.charged = extractPbCharged F S.sM true \ insOpt S.sM ∅ := rfl
    rw [hE]
    simp [extractPbCharged, mem_insOpt_iff, hs, ht]

private lemma fut_not_extractPb {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {E m : ℕ} {Wx : Finset Plane} {F : RunFrontier M}
    (hinv : CleanV10Core C r E m Wx F) {sM : Option Plane} {ls : Bool}
    (hsM : ∀ sm, sM = some sm → sm ∈ F.charged)
    {y : Plane} (hy : y ∈ runFutureSet C r E m) : y ∉ extractPbCharged F sM ls := by
  intro h
  have hyF := hinv.hfresh y hy
  rcases mem_extractPbCharged_imp hinv.hsPrev_spec hinv.htPrev_spec h with h | h | h | h | h
  · exact hyF.1 (h ▸ F.hp_mem)
  · exact hyF.1 (h ▸ F.hq_mem)
  · exact (hinv.hrCur_spec y h).2.1 hy
  · exact hyF.2 (hsM y h)
  · exact hyF.2 h

/-- **Closing step of a `v10` clean run** (`RunExtractPbStep`) at the last column `m`
(`E = m + 2`): `pB = p_{m+1}` (degree 4, tri-tri), `qB = q_{m+1}`, the pending left flank is
closed (`has_L_M = F.rCur.isSome`), and an OPTIONAL right flank `sM` — an already charged,
unprocessed vertex — is closed (`leave_s = false`) or left open (`leave_s = true`). -/
noncomputable def cleanV10ExtractStep {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {m : ℕ} {Wx : Finset Plane} {F : RunFrontier M}
    (hinv : CleanV10Core C r (m + 2) m Wx F)
    (hdeg1 : (unitNbs M.X (ivP C r (m + 1))).card = 4)
    (htri0 : isTriEdge M.X C (intVert C r m))
    (htri1 : isTriEdge M.X C (intVert C r (m + 1)))
    (sM : Option Plane) (leave_s : Bool)
    (hsM : ∀ sm, sM = some sm → sm ∈ F.charged ∧ sm ∉ F.proc)
    (M_ge_2 st3 : Bool) :
    RunExtractPbStep F M_ge_2 false sM.isSome F.rCur.isSome false st3 leave_s :=
  { pB := ivP C r (m + 1)
    qB := ivQ C r (m + 1)
    sM := sM
    hpB_X := C.mem_X _
    hqB_X := ivQ_mem_X C r htri1
    hs_eq := by rw [hinv.hsPrev_spec]; simp
    hr_eq := by simp
    ht_eq := by rw [hinv.htPrev_spec]; rfl
    hsM_eq := rfl
    hpB_fresh := by
      exact ⟨(hinv.hfresh _ (ivP_mem_runFutureSet C r (E := m + 2) (m := m) le_rfl (by omega))).1,
        fut_not_extractPb hinv (fun sm h => (hsM sm h).1)
          (ivP_mem_runFutureSet C r (E := m + 2) (m := m) le_rfl (by omega))⟩
    hpB_only_pq := by
      intro x hx hd
      by_contra hne
      push Not at hne
      exact hinv.sep_future hx hne.1 hne.2
        (ivP_mem_runFutureSet C r (E := m + 2) (m := m) le_rfl (by omega)) hd
    hpB_ext := by
      classical
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      obtain ⟨hnb, hch⟩ := Finset.mem_inter.mp hv
      have hch' : v ∈ F.charged := (Finset.mem_sdiff.mp hch).1
      rw [nb_deg4 C r m hdeg1 htri0 htri1] at hnb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
      rcases hnb with rfl | rfl | rfl | rfl
      · exact F.hp_not_ch (hinv.hpPrev ▸ hch')
      · exact (hinv.hfresh _ (ivP_mem_runFutureSet C r (by omega) le_rfl)).2 hch'
      · exact F.hq_not_ch (hinv.hqPrev ▸ hch')
      · exact (hinv.hfresh _ (ivQ_mem_runFutureSet C r le_rfl (by omega) htri1)).2 hch'
    hpB_no_closed :=
      ⟨(fun s h => by rw [hinv.hsPrev_spec] at h; cases h),
       (fun u h => (hinv.hrCur_spec u h).2.2.1),
       (fun t0 h => by rw [hinv.htPrev_spec] at h; cases h),
       (fun sm h hd => by
          classical
          have hmem : sm ∈ unitNbs M.X (ivP C r (m + 1)) :=
            Finset.mem_filter.mpr ⟨F.hcharged_sub (hsM sm h).1, hd⟩
          rw [nb_deg4 C r m hdeg1 htri0 htri1] at hmem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h' | h' | h' | h'
          · exact (hsM sm h).2 (by rw [h', ← hinv.hpPrev]; exact F.hp_mem)
          · exact (hinv.hfresh _ (ivP_mem_runFutureSet C r (E := m + 2) (m := m)
              (by omega) le_rfl)).2 (h' ▸ (hsM sm h).1)
          · exact (hsM sm h).2 (by rw [h', ← hinv.hqPrev]; exact F.hq_mem)
          · exact (hinv.hfresh _ (ivQ_mem_runFutureSet C r (E := m + 2) (m := m)
              le_rfl (by omega) htri1)).2 (h' ▸ (hsM sm h).1))⟩
    hqB_fresh := by
      classical
      have hQ := ivQ_mem_runFutureSet C r (E := m + 2) (m := m) le_rfl (by omega) htri1
      refine ⟨fun h => ?_, fut_not_extractPb hinv (fun sm h => (hsM sm h).1) hQ⟩
      rcases Finset.mem_insert.mp h with h | h
      · exact (ivQ_ne_base C r (m + 1)).1 h
      · exact (hinv.hfresh _ hQ).1 h
    hqB_only_qMpB := by
      classical
      intro x hx hd
      rcases Finset.mem_insert.mp hx with h | hxF
      · exact Or.inr h
      · left
        by_contra hxq
        by_cases hxp : x = F.pPrev
        · rw [hxp, hinv.hpPrev] at hd
          exact (pq_right C r hT (j₁ := m) (j₂ := m + 1) le_rfl (by have := hinv.hend; omega)).1 hd
        · exact hinv.sep_future hxF hxp hxq
            (ivQ_mem_runFutureSet C r (E := m + 2) (m := m) le_rfl (by omega) htri1) hd
    hsM_spec := fun sm h => by
      classical
      have hPf := ivP_mem_runFutureSet C r (E := m + 2) (m := m) le_rfl (by omega)
      have hQf := ivQ_mem_runFutureSet C r (E := m + 2) (m := m) le_rfl (by omega) htri1
      refine ⟨F.hcharged_sub (hsM sm h).1, fun hm => ?_, fun he => ?_,
        fun x _ _ => Or.inr (Or.inr (hsM sm h).1)⟩
      · rcases Finset.mem_insert.mp hm with h' | h'
        · exact (hinv.hfresh _ hPf).2 (h' ▸ (hsM sm h).1)
        · exact (hsM sm h).2 h'
      · exact (hinv.hfresh _ hQf).2 (he ▸ (hsM sm h).1) }

/-- Every unit neighbor of an active vertex (`p_m`, `q_m`) or of `p_{m+1}` at the last column
lies in `{p_{m+2}, q_{m+1}, p_{m+1}, p_m, q_m, r_cur} ∪ F.charged`. -/
private lemma v10_act_nbs {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) {m : ℕ} {Wx : Finset Plane} {F : RunFrontier M}
    (hinv : CleanV10Core C r (m + 2) m Wx F)
    (hdeg1 : (unitNbs M.X (ivP C r (m + 1))).card = 4)
    (htri0 : isTriEdge M.X C (intVert C r m))
    (htri1 : isTriEdge M.X C (intVert C r (m + 1)))
    {x : Plane} (hx : runIsActive F x ∨ x = ivP C r (m + 1))
    {v : Plane} (hv : v ∈ unitNbs M.X x) :
    v = ivP C r (m + 2) ∨ v = ivQ C r (m + 1) ∨ v = ivP C r (m + 1) ∨ v = F.pPrev ∨
      v = F.qPrev ∨ F.rCur = some v ∨ v ∈ F.charged := by
  classical
  rcases hx with hact | hx
  · rcases hact with h | h | h
    · subst h
      have h3 := hinv.hpPrev_nbs hv
      simp only [Finset.mem_insert] at h3
      rcases h3 with h3 | h3 | h3
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h3)))))
    · subst h
      rw [hinv.hqPrev] at hv
      rcases hinv.q_nbs le_rfl (by omega) hv with h | h | h | h | h | h
      · exact absurd (Finset.mem_filter.mp hv).2 ((hinv.hWx_sep v h).1 m le_rfl).1
      · rcases fut_cases C r h with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    · rw [hinv.htPrev_spec] at h; cases h
  · subst hx
    rw [nb_deg4 C r m hdeg1 htri0 htri1] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl hinv.hpPrev.symm)))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hinv.hqPrev.symm))))
    · exact Or.inr (Or.inl rfl)

/-- **`v10` Clean-Run Exit to a Standard Frontier with `preSwap` (`cleanV10Core_extract_std`).**
From `CleanV10Core C r (m + 2) m Wx F` (last column `m`, end junction `p_E = p_{m+2}` of degree
3), fires `outer_extractRunToFrontier_preSet_cov` with the `preSwap` set
`Sw = unitNbs M.X p_E ∩ S.nextFrontier.charged` and **`end_ext = 0`**, for BOTH values of
`leave_s` and an optional right flank `sM` (a charged unprocessed vertex `≠ p_{m+3}`).
The result is a standard frontier at `p_{m+2}` with `qCur = some q_{m+1}`,
`sCur = if leave_s then sM else none`, and a `preSet ⊆ {p_{m+3}} \ Wx` disjoint from
`charged ∪ deferred`. -/
theorem cleanV10Core_extract_std {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {m : ℕ} {Wx : Finset Plane} {F : RunFrontier M} {P : List DP10}
    (hinv : CleanV10Core C r (m + 2) m Wx F) (hP : SoundPool10 F P)
    (hdeg1 : (unitNbs M.X (ivP C r (m + 1))).card = 4)
    (htri0 : isTriEdge M.X C (intVert C r m))
    (htri1 : isTriEdge M.X C (intVert C r (m + 1)))
    (hnbE : unitNbs M.X (ivP C r (m + 2)) =
      {ivP C r (m + 1), ivP C r (m + 3), ivQ C r (m + 1)})
    (sM : Option Plane) (leave_s : Bool)
    (hsM : ∀ sm, sM = some sm → sm ∈ F.charged ∧ sm ∉ F.proc ∧ sm ≠ ivP C r (m + 3))
    (M_ge_2 st3 : Bool) :
    ∃ F' : Frontier M,
      F'.proc = insert (ivP C r (m + 2)) (insert (ivP C r (m + 1)) F.proc) ∧
      F'.pCur = ivP C r (m + 2) ∧ F'.qCur = some (ivQ C r (m + 1)) ∧
      F'.sCur = (if leave_s then sM else none) ∧
      F'.preSet ⊆ unitNbs M.X F'.pCur \ (F'.charged ∪ F'.deferred) ∧
      (∀ y ∈ F'.preSet, y = ivP C r (m + 3) ∧ y ∉ Wx) ∧
      FrontierCov C F' (intVert C r (m + 2)) ∧
      SoundPool13 F'
        (poolExtractRunToFrontier M_ge_2 false sM.isSome F.rCur.isSome false st3 leave_s 0 P) := by
  classical
  have hE := hinv.hend
  have hpPrev : F.pPrev = ivP C r m := hinv.hpPrev
  have hqPrev : F.qPrev = ivQ C r m := hinv.hqPrev
  let S := cleanV10ExtractStep C r hT hinv hdeg1 htri0 htri1 sM leave_s
    (fun sm h => ⟨(hsM sm h).1, (hsM sm h).2.1⟩) M_ge_2 st3
  have hchS : ∀ v, v ∈ S.nextFrontier.charged ↔
      (v = F.pPrev ∨ v = F.qPrev ∨ F.rCur = some v ∨ v ∈ F.charged) ∧
        (leave_s = true → sM ≠ some v) :=
    extract_charged_iff S hinv.hsPrev_spec hinv.htPrev_spec (fun sm h => (hsM sm h).1)
  have hprocS : ∀ v, v ∈ S.nextFrontier.proc ↔ v = ivP C r (m + 1) ∨ v ∈ F.proc := by
    intro v
    show v ∈ insert (ivP C r (m + 1)) F.proc ↔ _
    simp
  have hsCurS : ∀ u, S.nextFrontier.sCur = some u → sM = some u := by
    intro u h
    have h' : (if leave_s then sM else none) = some u := h
    by_cases hl : leave_s = true
    · simp only [hl, ↓reduceIte] at h'; exact h'
    · simp [hl] at h'
  have hPK_fut : ivP C r (m + 1) ∈ runFutureSet C r (m + 2) m :=
    ivP_mem_runFutureSet C r le_rfl (by omega)
  have hPE_fut : ivP C r (m + 2) ∈ runFutureSet C r (m + 2) m :=
    ivP_mem_runFutureSet C r (by omega) le_rfl
  have hQK_fut : ivQ C r (m + 1) ∈ runFutureSet C r (m + 2) m :=
    ivQ_mem_runFutureSet C r le_rfl (by omega) htri1
  have hnn : C.poly.next (C.poly.next (intVert C r m)) = intVert C r (m + 2) := by
    rw [next_intVert, next_intVert]
  have hPE_QK : ivP C r (m + 2) ≠ ivQ C r (m + 1) := (ivQ_ne_base C r (m + 1)).2.symm
  have hfut_notS : ∀ y ∈ runFutureSet C r (m + 2) m, y ∉ S.nextFrontier.charged := by
    intro y hy hc
    have hyF := hinv.hfresh y hy
    rcases ((hchS _).mp hc).1 with h | h | h | h
    · exact hyF.1 (h ▸ F.hp_mem)
    · exact hyF.1 (h ▸ F.hq_mem)
    · exact (hinv.hrCur_spec y h).2.1 hy
    · exact hyF.2 h
  have hWx_notS : ∀ y ∈ Wx, y ∉ S.nextFrontier.charged := by
    intro y hy hc
    rcases ((hchS _).mp hc).1 with h | h | h | h
    · rw [hpPrev] at h; exact (hinv.hWx_sep y hy).2 m (by omega) h.symm
    · rw [hqPrev] at h; exact ((hinv.hWx_sep y hy).1 m le_rfl).2 h.symm
    · exact (hinv.hrCur_spec y h).1 hy
    · exact hinv.hWx_ch y hy h
  have hsm_E : ∀ sm, sM = some sm →
      dist (ivP C r (m + 2)) sm ≠ 1 ∧ sm ≠ ivP C r (m + 2) := by
    intro sm h
    refine ⟨fun hd => ?_, fun he => (hinv.hfresh _ hPE_fut).2 (he ▸ (hsM sm h).1)⟩
    have hmem : sm ∈ unitNbs M.X (ivP C r (m + 2)) :=
      Finset.mem_filter.mpr ⟨F.hcharged_sub (hsM sm h).1, hd⟩
    rw [hnbE] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h' | h' | h'
    · exact (hinv.hfresh _ hPK_fut).2 (h' ▸ (hsM sm h).1)
    · exact (hsM sm h).2.2 h'
    · exact (hinv.hfresh _ hQK_fut).2 (h' ▸ (hsM sm h).1)
  have hbase_mem : ∀ v, (v = F.pPrev ∨ v = F.qPrev ∨ F.rCur = some v ∨ v ∈ F.charged) →
      (if leave_s then sM else none) = some v ∨ v ∈ S.nextFrontier.charged := by
    intro v hb
    by_cases hc : leave_s = true ∧ sM = some v
    · left; simp only [hc.1, ↓reduceIte]; exact hc.2
    · right; exact (hchS v).mpr ⟨hb, fun hl hs => hc ⟨hl, hs⟩⟩
  have htarget : ∀ v, (v = ivP C r (m + 2) ∨ v = ivQ C r (m + 1) ∨ v = ivP C r (m + 1) ∨
      v = F.pPrev ∨ v = F.qPrev ∨ F.rCur = some v ∨ v ∈ F.charged) →
      v ∈ insert (C.poly.v (C.poly.next (C.poly.next (intVert C r m))))
        (insert S.qB (insOpt (if leave_s then S.sM else none)
          (insert S.pB S.nextFrontier.charged))) := by
    intro v hv
    rw [hnn]
    show v ∈ insert (ivP C r (m + 2)) (insert (ivQ C r (m + 1))
      (insOpt (if leave_s then sM else none)
        (insert (ivP C r (m + 1)) S.nextFrontier.charged)))
    simp only [Finset.mem_insert, mem_insOpt_iff]
    rcases hv with h | h | h | hb
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · rcases hbase_mem v hb with h' | h'
      · exact Or.inr (Or.inr (Or.inl h'))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h')))
  obtain ⟨F', h1, h2, h3, h4, h5, h6, hcov', hP'⟩ :=
    outer_extractRunToFrontier_preSet_cov (end_ext := 0) C hinv.hcov hP S
      (unitNbs M.X (ivP C r (m + 2)) ∩ S.nextFrontier.charged)
      Finset.inter_subset_right
      (by rw [hnn]; exact Finset.inter_subset_left)
      (by rw [next_intVert]; rfl)
      (by rw [next_intVert]; exact htri1)
      (by rw [next_intVert, next_intVert]; rfl)
      (by
        rw [hnn]; intro h
        rcases (hprocS _).mp h with h | h
        · exact ivP_ne C r (by omega : m + 1 < m + 2) (by omega) h.symm
        · exact (hinv.hfresh _ hPE_fut).1 h)
      (by rw [hnn]; exact hfut_notS _ hPE_fut)
      (by rw [hnn]; exact hPE_QK)
      (by rw [hnn]; intro u h; exact (hsm_E u (hsCurS u h)).2)
      (by
        rw [hnn]; intro x hx hd
        rcases (hprocS x).mp hx with h | hxF
        · exact h
        · exfalso
          by_cases hxp : x = F.pPrev
          · rw [hxp, hpPrev] at hd
            exact (pp_sep C r (j₁ := m) (j₂ := m + 2) le_rfl hE).1 hd
          · by_cases hxq : x = F.qPrev
            · rw [hxq, hqPrev] at hd
              exact (pq_left C r hT (j₁ := m) (j₂ := m + 2) le_rfl hE).1 hd
            · exact hinv.sep_future hxF hxp hxq hPE_fut hd)
      (by
        rw [hnn]
        refine Nat.le_zero.mpr (Finset.card_eq_zero.mpr ?_)
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv
        obtain ⟨hnb, hch⟩ := Finset.mem_inter.mp hv
        obtain ⟨hch1, hch2⟩ := Finset.mem_sdiff.mp hch
        exact hch2 (Finset.mem_inter.mpr ⟨hnb, hch1⟩))
      (by rw [hnn]; intro u h; exact (hsm_E u (hsCurS u h)).1)
      (by intro u h; rw [hinv.hrNext_spec] at h; cases h)
      (by
        intro x hx v hv
        exact htarget v (v10_act_nbs C r hinv hdeg1 htri0 htri1 hx hv))
  rw [hnn] at h1 h3 hcov'
  have hSsub : ∀ y ∈ F'.preSet,
      y ∈ unitNbs M.X (ivP C r (m + 2)) ∧ y ∈ S.nextFrontier.charged := by
    intro y hy; rw [h6] at hy; exact Finset.mem_inter.mp hy
  refine ⟨F', h1, h3, h4, h5, ?_, ?_, hcov', hP'⟩
  · intro y hy
    obtain ⟨hy1, hy2⟩ := hSsub y hy
    rw [Finset.mem_sdiff, h3]
    refine ⟨hy1, fun hmem => ?_⟩
    rcases Finset.mem_union.mp hmem with hc | hd
    · rw [h2] at hc
      rcases Finset.mem_insert.mp hc with hc | hc
      · have hpb : S.pB ∈ S.nextFrontier.charged := hc ▸ hy2
        exact S.nextFrontier.hp_not_ch hpb
      · exact (Finset.mem_sdiff.mp hc).2 (by rw [h6] at hy; exact hy)
    · rcases (mem_deferred_iff F' y).mp hd with h | h | h
      · rw [h3] at h; rw [h] at hy2; exact hfut_notS _ hPE_fut hy2
      · rw [h4] at h
        have hq : S.qB = y := Option.some.inj h
        exact (S.nextFrontier.hq_sub S.qB rfl).2.2 (hq ▸ hy2)
      · rw [h5] at h; exact (S.nextFrontier.hs_sub y h).2.2 hy2
  · intro y hy
    obtain ⟨hy1, hy2⟩ := hSsub y hy
    refine ⟨?_, fun hW => hWx_notS y hW hy2⟩
    rw [hnbE] at hy1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy1
    rcases hy1 with h | h | h
    · exact absurd (h ▸ hy2) (hfut_notS _ hPK_fut)
    · exact h
    · exact absurd (h ▸ hy2) (hfut_notS _ hQK_fut)

/-- **`v10` Clean-Run Exit to an Open-Left Corner Frontier (`cleanV10Core_extract_open6`).**
The active column `(p_m, q_m)` becomes `(pM, qM)` of an `Open6Frontier`; the pending left flank
is closed (`has_L_km1 = F.rCur.isSome`). -/
theorem cleanV10Core_extract_open6 {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) {E m : ℕ} {Wx : Finset Plane} {F : RunFrontier M} {P : List DP10}
    (hinv : CleanV10Core C r E m Wx F) (hP : SoundPool10 F P) (L4_ge_2 : Bool) :
    ∃ F' : Open6Frontier M false,
      F'.proc = F.proc ∧ F'.pM = ivP C r m ∧ F'.qM = some (ivQ C r m) ∧ F'.sM = none ∧
      Open6Cov C F' (intVert C r m) ∧
      SoundPool6 F' (poolExtractRunToOpen6 L4_ge_2 false false F.rCur.isSome false P) := by
  obtain ⟨F', h1, h2, h3, h4, hcov, hP'⟩ :=
    outer_extractRunToOpen6_cov C hinv.hcov hP (L4_ge_2 := L4_ge_2) (has_R_km2 := false)
      (has_R_km1 := false) (has_L_km1 := F.rCur.isSome) (t_km2_ex := false) none
      (by rw [hinv.hsPrev_spec]; simp)
      (by simp)
      (by rw [hinv.htPrev_spec]; rfl)
      rfl
      (fun _ h => by cases h)
      (fun u h => by rw [hinv.hrNext_spec] at h; cases h)
      (fun t0 h => by rw [hinv.htPrev_spec] at h; cases h)
  exact ⟨F', h1, h2.trans hinv.hpPrev, by rw [h3, hinv.hqPrev], h4, hcov, hP'⟩

/-- **`v10` Clean-Run Exit into an `M1` Junction (`cleanV10Core_extract_m1In`), interval level.**
Same closing column as `cleanV10Core_extract_std` (`leave_s = false`, no right flank), but the
apex `q_{m+1}` over the last edge is processed as the `qSel` of an `M1InFrontier` at the end
junction `p_{m+2} = v (deg3Idx C rM1)` (`st_M_is_3 = true`). The reserved set is exactly the
successor vertex `{p_{m+3}}`. -/
theorem cleanV10Core_extract_m1In {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {m : ℕ} {Wx : Finset Plane} {F : RunFrontier M} {P : List DP10}
    (hinv : CleanV10Core C r (m + 2) m Wx F) (hP : SoundPool10 F P)
    (hdeg1 : (unitNbs M.X (ivP C r (m + 1))).card = 4)
    (htri0 : isTriEdge M.X C (intVert C r m))
    (htri1 : isTriEdge M.X C (intVert C r (m + 1)))
    (hnbE : unitNbs M.X (ivP C r (m + 2)) =
      {ivP C r (m + 1), ivP C r (m + 3), ivQ C r (m + 1)})
    (hWx : Wx = {ivP C r (m + 3)})
    (rM1 : Fin (numIntervals C)) (hrM1 : deg3Idx C rM1 = intVert C r (m + 2))
    (M_ge_2 : Bool) :
    ∃ FM : M1InFrontier M,
      FM.proc = insert (ivQ C r (m + 1))
        (insert (ivP C r (m + 2)) (insert (ivP C r (m + 1)) F.proc)) ∧
      M1InCov C FM (deg3Idx C rM1) ∧
      SoundPoolM1In FM (poolExtractRunToM1In M_ge_2 false false F.rCur.isSome false true P) := by
  classical
  have hE := hinv.hend
  have hpPrev : F.pPrev = ivP C r m := hinv.hpPrev
  have hqPrev : F.qPrev = ivQ C r m := hinv.hqPrev
  let S := cleanV10ExtractStep C r hT hinv hdeg1 htri0 htri1 none false
    (fun _ h => by cases h) M_ge_2 true
  have hE_eq : C.poly.v (deg3Idx C rM1) = ivP C r (m + 2) := by rw [hrM1]
  have hchS : ∀ v, v ∈ S.nextFrontier.charged ↔
      (v = F.pPrev ∨ v = F.qPrev ∨ F.rCur = some v ∨ v ∈ F.charged) := by
    intro v
    have h := extract_charged_iff S hinv.hsPrev_spec hinv.htPrev_spec (fun _ h => by cases h) v
    rw [h]
    exact ⟨fun h => h.1, fun h => ⟨h, fun hl => by cases hl⟩⟩
  have hprocS : ∀ v, v ∈ S.nextFrontier.proc ↔ v = ivP C r (m + 1) ∨ v ∈ F.proc := by
    intro v
    show v ∈ insert (ivP C r (m + 1)) F.proc ↔ _
    simp
  have hPK_fut : ivP C r (m + 1) ∈ runFutureSet C r (m + 2) m :=
    ivP_mem_runFutureSet C r le_rfl (by omega)
  have hPE_fut : ivP C r (m + 2) ∈ runFutureSet C r (m + 2) m :=
    ivP_mem_runFutureSet C r (by omega) le_rfl
  have hQK_fut : ivQ C r (m + 1) ∈ runFutureSet C r (m + 2) m :=
    ivQ_mem_runFutureSet C r le_rfl (by omega) htri1
  have hPE_QK : ivP C r (m + 2) ≠ ivQ C r (m + 1) := (ivQ_ne_base C r (m + 1)).2.symm
  have hE1_Wx : ivP C r (m + 3) ∈ Wx := by rw [hWx]; exact Finset.mem_singleton_self _
  have hPE1_notS : ivP C r (m + 3) ∉ S.nextFrontier.charged := by
    intro hc
    rcases (hchS _).mp hc with h | h | h | h
    · rw [hpPrev] at h; exact (hinv.hWx_sep _ hE1_Wx).2 m (by omega) h.symm
    · rw [hqPrev] at h; exact ((hinv.hWx_sep _ hE1_Wx).1 m le_rfl).2 h.symm
    · exact (hinv.hrCur_spec _ h).1 hE1_Wx
    · exact hinv.hWx_ch _ hE1_Wx h
  have hfut_notS : ∀ y ∈ runFutureSet C r (m + 2) m, y ∉ S.nextFrontier.charged := by
    intro y hy hc
    have hyF := hinv.hfresh y hy
    rcases (hchS _).mp hc with h | h | h | h
    · exact hyF.1 (h ▸ F.hp_mem)
    · exact hyF.1 (h ▸ F.hq_mem)
    · exact (hinv.hrCur_spec y h).2.1 hy
    · exact hyF.2 h
  have hmem : ∀ v, (v = ivP C r (m + 2) ∨ v = ivQ C r (m + 1) ∨ v = ivP C r (m + 1) ∨
      v = F.pPrev ∨ v = F.qPrev ∨ F.rCur = some v ∨ v ∈ F.charged) →
      v ∈ insert (ivP C r (m + 2)) (insert (ivQ C r (m + 1))
        (insert (ivP C r (m + 1)) S.nextFrontier.charged)) := by
    intro v hv
    simp only [Finset.mem_insert, hchS]
    tauto
  obtain ⟨FM, h1, -, -, -, hcov', hP'⟩ :=
    outer_extractRunToM1In_cov C rM1 (by rw [hrM1, next_intVert, next_intVert]) hinv.hcov hP S
      (by rw [next_intVert]; rfl)
      (by rw [next_intVert]; exact htri1)
      (by rw [next_intVert, hrM1]; rfl)
      (by
        rw [hE_eq]; intro h
        rcases (hprocS _).mp h with h | h
        · exact ivP_ne C r (by omega : m + 1 < m + 2) (by omega) h.symm
        · exact (hinv.hfresh _ hPE_fut).1 h)
      (by rw [hE_eq]; exact hfut_notS _ hPE_fut)
      (by rw [hE_eq]; exact hPE_QK)
      (by
        rw [hE_eq]; intro x hx hd
        rcases (hprocS x).mp hx with h | hxF
        · exact h
        · exfalso
          by_cases hxp : x = F.pPrev
          · rw [hxp, hpPrev] at hd
            exact (pp_sep C r (j₁ := m) (j₂ := m + 2) le_rfl hE).1 hd
          · by_cases hxq : x = F.qPrev
            · rw [hxq, hqPrev] at hd
              exact (pq_left C r hT (j₁ := m) (j₂ := m + 2) le_rfl hE).1 hd
            · exact hinv.sep_future hxF hxp hxq hPE_fut hd)
      (by
        rw [hE_eq, Finset.eq_empty_iff_forall_notMem]
        intro v hv
        obtain ⟨hnb, hch'⟩ := Finset.mem_inter.mp hv
        rw [hnbE] at hnb
        simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
        rcases hnb with rfl | rfl | rfl
        · exact hfut_notS _ hPK_fut hch'
        · exact hPE1_notS hch'
        · exact hfut_notS _ hQK_fut hch')
      (by
        intro x hx hd
        rcases S.hqB_only_qMpB x (Finset.mem_insert_of_mem hx) hd with h | h
        · exact h
        · exfalso
          have h' : x = ivP C r (m + 1) := h
          exact (hinv.hfresh _ hPK_fut).1 (h' ▸ hx))
      ⟨(fun s h => by rw [hinv.hsPrev_spec] at h; cases h),
       (fun u h => (hinv.hrCur_spec u h).2.2.2),
       (fun t0 h => by rw [hinv.htPrev_spec] at h; cases h)⟩
      (fun h => by cases h)
      (fun h => by cases h)
      (by intro u h; rw [hinv.hrNext_spec] at h; cases h)
      (by
        rw [hE_eq]
        intro x hx v hv
        show v ∈ insert (ivP C r (m + 2)) (insert (ivQ C r (m + 1))
          (insert (ivP C r (m + 1)) S.nextFrontier.charged)) ∪ unitNbs M.X (ivP C r (m + 2))
        rw [Finset.mem_union]
        rcases hx with hx | hx | hx
        · exact Or.inl (hmem v (v10_act_nbs C r hinv hdeg1 htri0 htri1 (Or.inl hx) hv))
        · exact Or.inl (hmem v (v10_act_nbs C r hinv hdeg1 htri0 htri1 (Or.inr hx) hv))
        · have hx' : x = ivQ C r (m + 1) := hx
          subst hx'
          rcases hinv.q_nbs (j := m + 1) (by omega) (by omega) hv with h | h | h | h | h | h
          · right
            rw [hWx, Finset.mem_singleton] at h
            rw [h]
            refine Finset.mem_filter.mpr ⟨C.mem_X _, ?_⟩
            exact ivP_edge C r (m + 2)
          · rcases fut_cases C r h with h | h | h
            · exact Or.inl (hmem v (Or.inl h))
            · exact Or.inl (hmem v (Or.inr (Or.inl h)))
            · exact Or.inl (hmem v (Or.inr (Or.inr (Or.inl h))))
          · exact Or.inl (hmem v (Or.inr (Or.inr (Or.inr (Or.inl h)))))
          · exact Or.inl (hmem v (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
          · exact Or.inl (hmem v (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
          · exact Or.inl (hmem v (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))
  rw [hE_eq] at h1
  exact ⟨FM, h1, hcov', hP'⟩

/-! ## Section 2b: Interval-Level Entries (standard frontier with `has_L1`, `M1`-out frontier) -/

/-- Charged set of the run frontier created by a `RunInitStep`. -/
private lemma initStep_charged_iff {M : MinimalCounterexample19_72} {F : Frontier M}
    {a b c : Bool} {qe : Nat} (S : RunInitStep F a b c qe)
    (hb : b = true ∨ F.qCur = none) (v : Plane) :
    v ∈ S.nextFrontier.charged ↔
      (v = S.qNew ∨ v = F.pCur ∨ (c = false ∧ F.sCur = some v) ∨ v ∈ F.charged) ∧
        S.r1 ≠ some v := by
  classical
  show v ∈ initStep1Charged F S.qNew b c \ insOpt S.r1 ∅ ↔ _
  unfold initStep1Charged
  rcases hb with rfl | hq
  · cases c <;> simp [mem_insOpt_iff]
  · cases b <;> cases c <;> simp [mem_insOpt_iff, hq]

/-- Charged set of the run frontier created by a flank-free `M1RunInitStep`. -/
private lemma m1InitStep_charged_iff {M : MinimalCounterexample19_72} {F : M1OutFrontier M}
    {a c : Bool} {qe qb : Nat} (S : M1RunInitStep F a false c qe qb)
    (hr1 : S.r1 = none) (v : Plane) :
    v ∈ S.nextFrontier.charged ↔
      v = S.qB ∨ v = F.pCur ∨ F.qLeft = some v ∨ v ∈ F.charged := by
  classical
  show v ∈ insert S.qB (insert F.pCur (insOpt F.qLeft F.charged)) \ insOpt S.r1 ∅ ↔ _
  rw [hr1]
  simp [mem_insOpt_iff]

/-- **`v10` Clean-Run Entry from a Standard Frontier (`cleanV10Core_init`), interval level.**
From a standard frontier at the degree-3 junction `p_0` of a clean interval (`D ≥ 3`),
complement-charges everything outside `{q_0} ∪ Wx ∪ runFutureSet C r D 0`, constructs the
`RunInitStep` creating column `(p_1, q_1)` and establishes `CleanV10Core C r D 1 Wx`.

A pending `s`-flank `F.sCur = some u` (a `keep_s` entry, `em_in = 1`) is handled for BOTH
values of `has_L1 = r1.isSome`:
* `r1 = none` (`has_L1 = false`): `u` is closed by the init step (needs `dist q_1 u ≠ 1`);
* `r1 = some u` (`has_L1 = true`): `u` becomes the pending left flank `r_1` of the run
  (`RunInitStep.hr1_merge_s`; needs `dist q_2 u ≠ 1`). -/
theorem cleanV10Core_init {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {F : Frontier M} {P : List DP13} (Wx : Finset Plane)
    (hcov : FrontierCov C F (intVert C r 0)) (hP : SoundPool13 F P)
    (hpre : F.preSet = ∅)
    (hD : 3 ≤ intLen C r)
    (hdeg0 : (unitNbs M.X (ivP C r 0)).card = 3)
    (hdeg1 : (unitNbs M.X (ivP C r 1)).card = 4)
    (hdeg2 : (unitNbs M.X (ivP C r 2)).card = 4)
    (htri : ∀ j, j < intLen C r → isTriEdge M.X C (intVert C r j))
    (hp1 : ivP C r 1 ∉ F.proc ∧ ivP C r 1 ∉ F.charged ∧
      ∀ x ∈ F.proc, dist x (ivP C r 1) = 1 → x = F.pCur)
    (hq0 : ivQ C r 0 ∉ F.proc ∧
      (F.qCur = none → ivQ C r 0 ∉ F.charged ∧ ∀ x ∈ F.proc, dist x (ivQ C r 0) = 1 → x = F.pCur))
    (hdeepP : ∀ j, 2 ≤ j → j ≤ intLen C r →
      ivP C r j ∉ F.charged ∧ ∀ x ∈ F.proc, dist x (ivP C r j) ≠ 1 ∧ x ≠ ivP C r j)
    (hdeepQ : ∀ j, 1 ≤ j → j < intLen C r →
      ivQ C r j ∉ F.charged ∧ ∀ x ∈ F.proc, dist x (ivQ C r j) ≠ 1 ∧ x ≠ ivQ C r j)
    (hWx_sep : ∀ y ∈ Wx,
      (∀ j, j + 2 ≤ intLen C r → dist (ivQ C r j) y ≠ 1 ∧ ivQ C r j ≠ y) ∧
      (∀ j, j ≤ intLen C r → ivP C r j ≠ y))
    (hWx_ch : ∀ y ∈ Wx, y ∉ F.charged)
    (r1 : Option Plane)
    (hs : ∀ u, F.sCur = some u →
      u ∉ Wx ∧ u ≠ ivQ C r 0 ∧ u ∉ runFutureSet C r (intLen C r) 0)
    (hr1_s : ∀ u, r1 = some u → F.sCur = some u ∧ dist (ivQ C r 2) u ≠ 1)
    (hr1_none : r1 = none → ∀ u, F.sCur = some u → dist (ivQ C r 1) u ≠ 1) :
    ∃ (q_ext1 : ℕ) (F1 : RunFrontier M), q_ext1 ≤ 3 ∧
      F1.proc = insert (ivP C r 1) (insert (ivQ C r 1) F.proc) ∧
      F1.rCur = r1 ∧
      CleanV10Core C r (intLen C r) 1 Wx F1 ∧
      SoundPool10 F1
        (poolInitRunFromFrontier F.qCur.isSome F.qCur.isSome r1.isSome q_ext1 P) := by
  classical
  have hpCur : F.pCur = ivP C r 0 := hcov.hpCur
  have htri0 := htri 0 (by omega)
  have htri1 := htri 1 (by omega)
  have htri2 := htri 2 (by omega)
  obtain ⟨-, -, -, -, hnb0'⟩ := deg3_unitNbs_of_tri_out C (intVert C r 0) hdeg0 htri0
  have hnb0 : unitNbs M.X (ivP C r 0) =
      {C.poly.v (C.poly.prev (intVert C r 0)), ivP C r 1, ivQ C r 0} := by
    have h := hnb0'; rw [next_intVert] at h; exact h
  obtain ⟨-, -, hnbL, -, ⟨hqX, hqLX, hqRX⟩, ⟨hpLq, hpRq⟩, -, -, hpLR, -, -, -, -, -, hqL_q, hqR_q⟩ :=
    clean_apex_frame C (deg3Idx C r) 0 hdeg1 hdeg2 htri0 htri1 htri2
  have hnb1 : unitNbs M.X (ivP C r 1) = {ivP C r 0, ivP C r 2, ivQ C r 0, ivQ C r 1} := hnbL
  have hnb2 : unitNbs M.X (ivP C r 2) = {ivP C r 1, ivP C r 3, ivQ C r 1, ivQ C r 2} :=
    nb_deg4 C r 1 hdeg2 htri1 htri2
  have hQ1_X : ivQ C r 1 ∈ M.X := hqX
  have hQ0_X : ivQ C r 0 ∈ M.X := hqLX
  have hP12 : ivP C r 1 ≠ ivP C r 2 := hpLR
  have hQ0_Q1 : ivQ C r 0 ≠ ivQ C r 1 := hqL_q
  have hQ2_Q1 : ivQ C r 2 ≠ ivQ C r 1 := hqR_q
  have hQ1_P2 : ivQ C r 1 ≠ ivP C r 2 := (ivQ_ne_base C r 1).2
  have hP1_Q0 : ivP C r 1 ≠ ivQ C r 0 := (ivQ_ne_base C r 0).2.symm
  have hP1_Q1 : ivP C r 1 ≠ ivQ C r 1 := (ivQ_ne_base C r 1).1.symm
  have hq_shared : ∀ q, F.qCur = some q → q = ivQ C r 0 := by
    intro q hq
    obtain ⟨htin, hqe⟩ := hcov.hq_tri q hq
    have h := (tri_deg3_shared_apex M.hX C (intVert C r 0) hdeg0 htin htri0).1
    rw [next_intVert] at h
    rw [hqe, h]
  have hP1f0 : ivP C r 1 ∈ runFutureSet C r (intLen C r) 0 :=
    ivP_mem_runFutureSet C r le_rfl (by omega)
  have hP2f0 : ivP C r 2 ∈ runFutureSet C r (intLen C r) 0 :=
    ivP_mem_runFutureSet C r (by omega) (by omega)
  have hP3f0 : ivP C r 3 ∈ runFutureSet C r (intLen C r) 0 :=
    ivP_mem_runFutureSet C r (by omega) (by omega)
  have hQ1f0 : ivQ C r 1 ∈ runFutureSet C r (intLen C r) 0 :=
    ivQ_mem_runFutureSet C r le_rfl (by omega) htri1
  have hQ2f0 : ivQ C r 2 ∈ runFutureSet C r (intLen C r) 0 :=
    ivQ_mem_runFutureSet C r (by omega) (by omega) htri2
  -- the pending flank is not adjacent to `p_1`, `p_2`
  have hu_p1 : ∀ u, F.sCur = some u → dist (ivP C r 1) u ≠ 1 := by
    intro u hu hd
    have hsub := F.hs_sub u hu
    have hmem : u ∈ unitNbs M.X (ivP C r 1) := Finset.mem_filter.mpr ⟨hsub.1, hd⟩
    rw [hnb1] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h
    · exact hsub.2.1 (by rw [h, ← hpCur]; exact F.hp_mem)
    · exact (hs u hu).2.2 (by rw [h]; exact hP2f0)
    · exact (hs u hu).2.1 h
    · exact (hs u hu).2.2 (by rw [h]; exact hQ1f0)
  have hu_p2 : ∀ u, F.sCur = some u → dist (ivP C r 2) u ≠ 1 := by
    intro u hu hd
    have hmem : u ∈ unitNbs M.X (ivP C r 2) :=
      Finset.mem_filter.mpr ⟨(F.hs_sub u hu).1, hd⟩
    rw [hnb2] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h
    · exact (hs u hu).2.2 (by rw [h]; exact hP1f0)
    · exact (hs u hu).2.2 (by rw [h]; exact hP3f0)
    · exact (hs u hu).2.2 (by rw [h]; exact hQ1f0)
    · exact (hs u hu).2.2 (by rw [h]; exact hQ2f0)
  -- complement charging outside `W`
  let W : Finset Plane := insert (ivQ C r 0) (Wx ∪ runFutureSet C r (intLen C r) 0)
  have hWfut : ∀ {y}, y ∈ runFutureSet C r (intLen C r) 0 → y ∈ W :=
    fun h => Finset.mem_insert_of_mem (Finset.mem_union_right _ h)
  have hWWx : ∀ {y}, y ∈ Wx → y ∈ W :=
    fun h => Finset.mem_insert_of_mem (Finset.mem_union_left _ h)
  have hpCurW : unitNbs M.X F.pCur ⊆ W ∪ F.charged ∪ F.deferred := by
    intro v hv
    rw [hpCur, hnb0] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hcov.hpPrev_ch)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hWfut hP1f0))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
  obtain ⟨F', hproc, hch, hpC, hqC, hsC, -, hcov', hP', hcompl'⟩ :=
    outer_complCharge13 C hcov hP hpre W hpCurW
  have hW_notch : ∀ y ∈ W, y ∉ F.charged → y ∉ F'.charged := by
    intro y hyW hyc hy'
    rw [hch] at hy'
    rcases Finset.mem_union.mp hy' with h | h
    · exact hyc h
    · exact (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ hyW)))
  have hch_mono : ∀ {y}, y ∈ F.charged → y ∈ F'.charged := fun h => by
    rw [hch]; exact Finset.mem_union_left _ h
  have hpC' : F'.pCur = ivP C r 0 := by rw [hpC, hpCur]
  have hs' : ∀ u, F'.sCur = some u → F.sCur = some u := fun u h => by rw [← hsC]; exact h
  have hu_notch' : ∀ u, F.sCur = some u → u ∉ F'.charged :=
    fun u h => (F'.hs_sub u (by rw [hsC]; exact h)).2.2
  have hQ0_notch : ivQ C r 0 ∉ F'.charged := by
    cases hq : F.qCur with
    | none => exact hW_notch _ (Finset.mem_insert_self _ _) (hq0.2 hq).1
    | some q =>
      have hqe := hq_shared q hq
      have := (F'.hq_sub q (by rw [hqC, hq])).2.2
      rwa [hqe] at this
  have hP1_notch : ivP C r 1 ∉ F'.charged := hW_notch _ (hWfut hP1f0) hp1.2.1
  have hP2_notch : ivP C r 2 ∉ F'.charged :=
    hW_notch _ (hWfut hP2f0) (hdeepP 2 le_rfl (by omega)).1
  have hQ1_notch : ivQ C r 1 ∉ F'.charged :=
    hW_notch _ (hWfut hQ1f0) (hdeepQ 1 le_rfl (by omega)).1
  have hQ2_notch : ivQ C r 2 ∉ F'.charged :=
    hW_notch _ (hWfut hQ2f0) (hdeepQ 2 (by omega) (by omega)).1
  have hQ1_notproc : ivQ C r 1 ∉ F.proc := fun h =>
    ((hdeepQ 1 le_rfl (by omega)).2 _ h).2 rfl
  -- the init step
  let qe : ℕ := (unitNbs M.X (ivQ C r 1) ∩ (F'.charged \ insOpt r1 ∅)).card
  let S : RunInitStep F' F.qCur.isSome F.qCur.isSome r1.isSome qe :=
    { p1 := ivP C r 1
      q1 := ivQ C r 1
      qNew := ivQ C r 0
      r1 := r1
      hprevq := by rw [hqC]
      hmerge_eq := by
        intro h
        obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp h
        rw [hqC, hq, hq_shared q hq]
      hr1_eq := rfl
      hr1_merge_s := by
        intro h u hu
        obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.mp h
        have h2 := (hr1_s u' hu').1
        rw [hs' u hu] at h2
        rw [hu']; exact h2.symm
      hp1_X := C.mem_X _
      hq1_X := hQ1_X
      hqNew_X := hQ0_X
      hp1_fresh :=
        ⟨by rw [hproc]; exact hp1.1, hP1_notch, hP1_Q0,
          (fun q hq => by rw [hqC] at hq; rw [hq_shared q hq]; exact hP1_Q0.symm),
          (fun u hu h => (hs u (hs' u hu)).2.2 (by rw [h]; exact hP1f0))⟩
      hq1_fresh :=
        ⟨by rw [hproc]; exact hQ1_notproc, hQ1_notch, hP1_Q1.symm, hQ0_Q1.symm,
          (fun q hq => by rw [hqC] at hq; rw [hq_shared q hq]; exact hQ0_Q1),
          (fun u hu h => (hs u (hs' u hu)).2.2 (by rw [h]; exact hQ1f0))⟩
      hp1_only_p := by
        intro x hx hd
        rw [hproc] at hx
        rw [hpC]; exact hp1.2.2 x hx hd
      hq1_no_proc := by
        intro x hx
        rw [hproc] at hx
        exact ((hdeepQ 1 le_rfl (by omega)).2 x hx).1
      hp1_ext := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv
        obtain ⟨hnb, hc⟩ := Finset.mem_inter.mp hv
        have hc' : v ∈ F'.charged := (Finset.mem_sdiff.mp hc).1
        rw [hnb1] at hnb
        simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
        rcases hnb with rfl | rfl | rfl | rfl
        · exact F'.hp_not_ch (hpC' ▸ hc')
        · exact hP2_notch hc'
        · exact hQ0_notch hc'
        · exact hQ1_notch hc'
      hq1_ext := le_refl _
      hqOld_not_p1q1 := by
        intro h q hq
        rw [hqC] at hq
        rw [hq] at h; cases h
      hsCur_not_p1q1 := by
        intro h u hu
        have hn : r1 = none := by
          cases hr : r1 with
          | none => rfl
          | some x => rw [hr] at h; cases h
        exact ⟨hu_p1 u (hs' u hu), hr1_none hn u (hs' u hu)⟩
      hqNew_nbs := by
        intro h x hx hd
        have hn : F.qCur = none := by
          cases hq : F.qCur with
          | none => rfl
          | some q => rw [hq] at h; cases h
        rw [hproc] at hx
        rw [hpC]; exact (hq0.2 hn).2 x hx hd
      hr1_spec := by
        intro u hu
        have hsu := (hr1_s u hu).1
        have hsub := F.hs_sub u hsu
        refine ⟨hsub.1, fun hm => ?_, fun x hx hd => ?_⟩
        · simp only [Finset.mem_insert] at hm
          rcases hm with h | h | h
          · exact (hs u hsu).2.2 (by rw [h]; exact hP1f0)
          · exact (hs u hsu).2.2 (by rw [h]; exact hQ1f0)
          · rw [hproc] at h; exact hsub.2.1 h
        · simp only [Finset.mem_insert] at hx
          rcases hx with h | h | h
          · rw [h] at hd; exact absurd hd (hu_p1 u hsu)
          · exact Or.inl h
          · exact Or.inr ⟨h, Or.inl (by rw [hsC]; exact hsu)⟩ }
  have hb : F.qCur.isSome = true ∨ F'.qCur = none := by
    rw [hqC]; cases F.qCur <;> simp
  have hch1 := initStep_charged_iff S hb
  have hch1_mp : ∀ {v}, v ∈ S.nextFrontier.charged →
      v = ivQ C r 0 ∨ v = F'.pCur ∨ F.sCur = some v ∨ v ∈ F'.charged := by
    intro v h
    rcases ((hch1 v).mp h).1 with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl (hs' v h.2)))
    · exact Or.inr (Or.inr (Or.inr h))
  have hch1_of : ∀ {v}, (v = ivQ C r 0 ∨ v = F'.pCur ∨ v ∈ F'.charged) →
      v ∈ S.nextFrontier.charged := by
    intro v h
    refine (hch1 v).mpr ⟨?_, fun hr => ?_⟩
    · rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
    · have hr' : r1 = some v := hr
      have hsv := (hr1_s v hr').1
      rcases h with h | h | h
      · exact (hs v hsv).2.1 h
      · exact (F.hs_sub v hsv).2.1 (by rw [h, hpC]; exact F.hp_mem)
      · exact hu_notch' v hsv h
  have hproc1 : S.nextFrontier.proc = insert (ivP C r 1) (insert (ivQ C r 1) F.proc) := by
    show insert (ivP C r 1) (insert (ivQ C r 1) F'.proc) = _
    rw [hproc]
  have hdefP : ivP C r 1 ∈ runDeferred S.nextFrontier :=
    (mem_runDeferred_iff S.nextFrontier _).mpr (Or.inl rfl)
  have hpCur_cov1 : unitNbs M.X F'.pCur ⊆ S.nextFrontier.charged ∪ runDeferred S.nextFrontier := by
    intro v hv
    rw [hpC', hnb0] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact Finset.mem_union_left _ (hch1_of (Or.inr (Or.inr (hch_mono hcov.hpPrev_ch))))
    · exact Finset.mem_union_right _ hdefP
    · exact Finset.mem_union_left _ (hch1_of (Or.inl rfl))
  obtain ⟨hcov1, hP1⟩ := outer_initRunFromFrontier_cov C hcov' hP' S
    (by rw [next_intVert]) (fun h => S.hmerge_eq h) hpCur_cov1
  rw [next_intVert] at hcov1
  have hc1 : RunCompl S.nextFrontier W := runCompl_init S hcompl'
  refine ⟨qe, S.nextFrontier, ?_, hproc1, rfl, ?_, hP1⟩
  · -- `q_ext1 ≤ 3`
    have h4 := (clean_apex_upper_card_le3_ext C (deg3Idx C r) 0 hdeg1 hdeg2 htri0 htri1 htri2
      (charged := F'.charged) (flanks := insOpt r1 ∅)
      (fun h => hP1_notch (Finset.mem_sdiff.mp h).1)
      (fun h => hP2_notch (Finset.mem_sdiff.mp h).1)
      (fun h => hQ0_notch (Finset.mem_sdiff.mp h).1)
      (fun h => hQ2_notch (Finset.mem_sdiff.mp h).1)).2.2.2
    have h5 : qe + _ ≤ 3 := h4
    omega
  · have hfut_fresh : ∀ y ∈ runFutureSet C r (intLen C r) 1, y ∉ F.proc ∧ y ∉ F.charged := by
      intro y hy
      obtain ⟨-, hj | hj⟩ := (mem_runFutureSet_iff C r _ 1).mp hy
      · obtain ⟨j, hj1, hjE, rfl⟩ := hj
        have h := hdeepP j (by omega) hjE
        exact ⟨fun hp => (h.2 _ hp).2 rfl, h.1⟩
      · obtain ⟨j, hj1, hjE, rfl⟩ := hj
        have h := hdeepQ j (by omega) hjE
        exact ⟨fun hp => (h.2 _ hp).2 rfl, h.1⟩
    refine
      { hm_pos := le_rfl
        hm_end := by omega
        hend := le_rfl
        hcov := hcov1
        hqPrev := rfl
        htPrev_spec := rfl
        hsPrev_spec := rfl
        hrNext_spec := rfl
        hrCur_spec := ?_
        hpPrev_nbs := ?_
        hcompl := ?_
        hfresh := ?_
        hWx_sep := hWx_sep
        hWx_ch := ?_
        hproc_ch := ?_ }
    · intro u hu
      have hu' : r1 = some u := hu
      have hsu := (hr1_s u hu').1
      exact ⟨(hs u hsu).1,
        fun hf => (hs u hsu).2.2 (runFutureSet_anti C r _ (Nat.zero_le 1) hf),
        hu_p2 u hsu, (hr1_s u hu').2⟩
    · intro v hv
      have hv' : v ∈ unitNbs M.X (ivP C r 1) := hv
      rw [hnb1] at hv'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
      rcases hv' with rfl | rfl | rfl | rfl
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (hch1_of (Or.inr (Or.inl hpC'.symm))))
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hch1_of (Or.inl rfl)))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · intro v hvX hvW hvP
      by_cases hvm : v ∈ W
      · rcases Finset.mem_insert.mp hvm with rfl | hvm
        · exact Finset.mem_union_left _ (hch1_of (Or.inl rfl))
        · exfalso
          rcases Finset.mem_union.mp hvm with hvm | hvm
          · exact hvW (Finset.mem_union_left _ hvm)
          obtain ⟨-, hj | hj⟩ := (mem_runFutureSet_iff C r _ 0).mp hvm
          · obtain ⟨j, h1, h2, rfl⟩ := hj
            by_cases hj1 : j = 1
            · subst hj1; exact hvP (by rw [hproc1]; exact Finset.mem_insert_self _ _)
            · exact hvW (Finset.mem_union_right _ (ivP_mem_runFutureSet C r (by omega) h2))
          · obtain ⟨j, h1, h2, rfl⟩ := hj
            by_cases hj1 : j = 1
            · subst hj1
              exact hvP (by
                rw [hproc1]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            · exact hvW (Finset.mem_union_right _ ((mem_runFutureSet_iff C r _ 1).mpr
                ⟨hvX, Or.inr ⟨j, by omega, h2, rfl⟩⟩))
      · exact hc1 v hvX hvm hvP
    · intro y hy
      have hyF := hfut_fresh y hy
      have hne := fut_succ_ne C r hT le_rfl hP12 hQ1_P2 hQ2_Q1 hy
      have hne0 := fut_succ_ne_prev C r hT le_rfl hy
      have hy0 : y ∈ runFutureSet C r (intLen C r) 0 :=
        runFutureSet_anti C r _ (Nat.zero_le 1) hy
      refine ⟨fun hp => ?_, fun hc => ?_⟩
      · rw [hproc1] at hp
        simp only [Finset.mem_insert] at hp
        rcases hp with h | h | h
        · exact hne.1 h
        · exact hne.2 h
        · exact hyF.1 h
      · rcases hch1_mp hc with h | h | h | h
        · exact hne0.2 h
        · exact hne0.1 (h.trans hpC')
        · exact (hs y h).2.2 hy0
        · exact hW_notch y (hWfut hy0) hyF.2 h
    · intro y hy hc
      rcases hch1_mp hc with h | h | h | h
      · exact ((hWx_sep y hy).1 0 (by omega)).2 h.symm
      · rw [hpC'] at h; exact (hWx_sep y hy).2 0 (Nat.zero_le _) h.symm
      · exact (hs y h).1 hy
      · exact hW_notch y (hWWx hy) (hWx_ch y hy) h
    · intro x hx hxp hxq
      rw [hproc1] at hx
      simp only [Finset.mem_insert] at hx
      rcases hx with h | h | hxF
      · exact absurd h hxp
      · exact absurd h hxq
      · by_cases hx0 : x = F.pCur
        · exact Or.inl (hch1_of (Or.inr (Or.inl (hx0.trans hpC.symm))))
        · exact Or.inr (fun j h1 h2 => ((hdeepQ j h1 h2).2 x hxF).1)

/-- **`v10` Clean-Run Entry after an `M1` Edge (`cleanV10Core_init_fromM1`), interval level.**
`M1OutFrontier` analogue of `cleanV10Core_init` for BOTH `in_m1_sel = false` and
`in_m1_sel = true` (the latter with the explicit external-degree bound `qb_ext` of the shared
apex `q_0`): complement-charges everything outside `{q_0} ∪ Wx ∪ runFutureSet C r D 0`,
constructs the `M1RunInitStep` (`p1 = p_1`, `q1 = q_1`, `qB = q_0`, no flank) and establishes
`CleanV10Core C r D 1 Wx`. -/
theorem cleanV10Core_init_fromM1 {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {F : M1OutFrontier M} {P : List DP14} (Wx : Finset Plane)
    (hcov : M1OutCov C F (intVert C r 0)) (hP : SoundPoolM1Out F P)
    (hD : 3 ≤ intLen C r)
    (hdeg0 : (unitNbs M.X (ivP C r 0)).card = 3)
    (hdeg1 : (unitNbs M.X (ivP C r 1)).card = 4)
    (hdeg2 : (unitNbs M.X (ivP C r 2)).card = 4)
    (htri : ∀ j, j < intLen C r → isTriEdge M.X C (intVert C r j))
    (hp1 : ivP C r 1 ∉ F.proc ∧ ivP C r 1 ∉ F.charged ∧
      ∀ x ∈ F.proc, dist x (ivP C r 1) = 1 → x = F.pCur)
    (hq0 : ivQ C r 0 ∉ F.proc ∧ ivQ C r 0 ∉ F.charged ∧
      ∀ x ∈ F.proc, dist x (ivQ C r 0) = 1 → x = F.pCur ∨ F.qLeft = some x)
    (hdeepP : ∀ j, 2 ≤ j → j ≤ intLen C r →
      ivP C r j ∉ F.charged ∧ ∀ x ∈ F.proc, dist x (ivP C r j) ≠ 1 ∧ x ≠ ivP C r j)
    (hdeepQ : ∀ j, 1 ≤ j → j < intLen C r →
      ivQ C r j ∉ F.charged ∧ ∀ x ∈ F.proc, dist x (ivQ C r j) ≠ 1 ∧ x ≠ ivQ C r j)
    (hqL : ∀ q, F.qLeft = some q →
      q ≠ ivQ C r 0 ∧ q ∉ Wx ∧ q ∉ runFutureSet C r (intLen C r) 0 ∧
      dist (ivP C r 1) q ≠ 1 ∧ dist (ivQ C r 1) q ≠ 1)
    (hWx_sep : ∀ y ∈ Wx,
      (∀ j, j + 2 ≤ intLen C r → dist (ivQ C r j) y ≠ 1 ∧ ivQ C r j ≠ y) ∧
      (∀ j, j ≤ intLen C r → ivP C r j ≠ y))
    (hWx_ch : ∀ y ∈ Wx, y ∉ F.charged)
    (in_m1_sel st1_is_2 : Bool) (qb_ext : ℕ)
    (hqb : in_m1_sel = true →
      (unitNbs M.X (ivQ C r 0) \ {ivP C r 0, ivP C r 1, ivQ C r 1}).card ≤ qb_ext) :
    ∃ (q_ext1 : ℕ) (F1 : RunFrontier M), q_ext1 ≤ 3 ∧
      F1.proc = insert (ivP C r 1) (insert (ivQ C r 1) (insert (ivQ C r 0) F.proc)) ∧
      F1.rCur = none ∧
      CleanV10Core C r (intLen C r) 1 Wx F1 ∧
      SoundPool10 F1 (poolInitRunFromM1 in_m1_sel false st1_is_2 q_ext1 qb_ext P) := by
  classical
  have hpCur : F.pCur = ivP C r 0 := hcov.hpCur
  have htri0 := htri 0 (by omega)
  have htri1 := htri 1 (by omega)
  have htri2 := htri 2 (by omega)
  obtain ⟨-, -, -, -, hnb0'⟩ := deg3_unitNbs_of_tri_out C (intVert C r 0) hdeg0 htri0
  have hnb0 : unitNbs M.X (ivP C r 0) =
      {C.poly.v (C.poly.prev (intVert C r 0)), ivP C r 1, ivQ C r 0} := by
    have h := hnb0'; rw [next_intVert] at h; exact h
  obtain ⟨-, -, hnbL, -, ⟨hqX, hqLX, hqRX⟩, ⟨hpLq, hpRq⟩, -, -, hpLR, -, -, -, -, -, hqL_q, hqR_q⟩ :=
    clean_apex_frame C (deg3Idx C r) 0 hdeg1 hdeg2 htri0 htri1 htri2
  have hnb1 : unitNbs M.X (ivP C r 1) = {ivP C r 0, ivP C r 2, ivQ C r 0, ivQ C r 1} := hnbL
  have hQ1_X : ivQ C r 1 ∈ M.X := hqX
  have hQ0_X : ivQ C r 0 ∈ M.X := hqLX
  have hP12 : ivP C r 1 ≠ ivP C r 2 := hpLR
  have hQ0_Q1 : ivQ C r 0 ≠ ivQ C r 1 := hqL_q
  have hQ2_Q1 : ivQ C r 2 ≠ ivQ C r 1 := hqR_q
  have hQ1_P2 : ivQ C r 1 ≠ ivP C r 2 := (ivQ_ne_base C r 1).2
  have hP1_Q0 : ivP C r 1 ≠ ivQ C r 0 := (ivQ_ne_base C r 0).2.symm
  have hP1_Q1 : ivP C r 1 ≠ ivQ C r 1 := (ivQ_ne_base C r 1).1.symm
  have hP1f0 : ivP C r 1 ∈ runFutureSet C r (intLen C r) 0 :=
    ivP_mem_runFutureSet C r le_rfl (by omega)
  have hP2f0 : ivP C r 2 ∈ runFutureSet C r (intLen C r) 0 :=
    ivP_mem_runFutureSet C r (by omega) (by omega)
  have hQ1f0 : ivQ C r 1 ∈ runFutureSet C r (intLen C r) 0 :=
    ivQ_mem_runFutureSet C r le_rfl (by omega) htri1
  have hQ2f0 : ivQ C r 2 ∈ runFutureSet C r (intLen C r) 0 :=
    ivQ_mem_runFutureSet C r (by omega) (by omega) htri2
  -- complement charging outside `W`
  let W : Finset Plane := insert (ivQ C r 0) (Wx ∪ runFutureSet C r (intLen C r) 0)
  have hWfut : ∀ {y}, y ∈ runFutureSet C r (intLen C r) 0 → y ∈ W :=
    fun h => Finset.mem_insert_of_mem (Finset.mem_union_right _ h)
  have hWWx : ∀ {y}, y ∈ Wx → y ∈ W :=
    fun h => Finset.mem_insert_of_mem (Finset.mem_union_left _ h)
  obtain ⟨F', hproc, hch, hpC, hqC, -, hcov', hP', hcompl'⟩ := outer_complChargeM1Out C hcov hP W
  have hW_notch : ∀ y ∈ W, y ∉ F.charged → y ∉ F'.charged := by
    intro y hyW hyc hy'
    rw [hch] at hy'
    rcases Finset.mem_union.mp hy' with h | h
    · exact hyc h
    · exact (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ hyW)))
  have hpC' : F'.pCur = ivP C r 0 := by rw [hpC, hpCur]
  have hQ0_notch : ivQ C r 0 ∉ F'.charged := hW_notch _ (Finset.mem_insert_self _ _) hq0.2.1
  have hP1_notch : ivP C r 1 ∉ F'.charged := hW_notch _ (hWfut hP1f0) hp1.2.1
  have hP2_notch : ivP C r 2 ∉ F'.charged :=
    hW_notch _ (hWfut hP2f0) (hdeepP 2 le_rfl (by omega)).1
  have hQ1_notch : ivQ C r 1 ∉ F'.charged :=
    hW_notch _ (hWfut hQ1f0) (hdeepQ 1 le_rfl (by omega)).1
  have hQ2_notch : ivQ C r 2 ∉ F'.charged :=
    hW_notch _ (hWfut hQ2f0) (hdeepQ 2 (by omega) (by omega)).1
  have hQ1_notproc : ivQ C r 1 ∉ F.proc := fun h =>
    ((hdeepQ 1 le_rfl (by omega)).2 _ h).2 rfl
  have hqL' : ∀ q, F'.qLeft = some q →
      q ≠ ivQ C r 0 ∧ q ∉ Wx ∧ q ∉ runFutureSet C r (intLen C r) 0 ∧
      dist (ivP C r 1) q ≠ 1 ∧ dist (ivQ C r 1) q ≠ 1 :=
    fun q hq => hqL q (by rw [← hqC]; exact hq)
  -- the init step
  let qe : ℕ := (unitNbs M.X (ivQ C r 1) ∩ (F'.charged \ insOpt none ∅)).card
  let S : M1RunInitStep F' in_m1_sel false st1_is_2 qe qb_ext :=
    { p1 := ivP C r 1
      q1 := ivQ C r 1
      qB := ivQ C r 0
      r1 := none
      hp1_X := C.mem_X _
      hq1_X := hQ1_X
      hqB_X := hQ0_X
      hr1_eq := rfl
      hp1_fresh :=
        ⟨(by rw [hproc]; exact hp1.1), hP1_notch, hP1_Q0,
          (fun q hq h => (hqL' q hq).2.2.1 (by rw [h]; exact hP1f0))⟩
      hq1_fresh :=
        ⟨(by rw [hproc]; exact hQ1_notproc), hQ1_notch, hP1_Q1.symm, hQ0_Q1.symm,
          (fun q hq h => (hqL' q hq).2.2.1 (by rw [h]; exact hQ1f0))⟩
      hqB_fresh := ⟨(by rw [hproc]; exact hq0.1), hQ0_notch, (fun q hq => (hqL' q hq).1)⟩
      hp1_only_p := by
        intro x hx hd
        rw [hproc] at hx
        rw [hpC]; exact hp1.2.2 x hx hd
      hp1_ext := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv
        obtain ⟨hnb, hc⟩ := Finset.mem_inter.mp hv
        have hc' : v ∈ F'.charged := (Finset.mem_sdiff.mp hc).1
        rw [hnb1] at hnb
        simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
        rcases hnb with rfl | rfl | rfl | rfl
        · exact F'.hp_not_ch (hpC' ▸ hc')
        · exact hP2_notch hc'
        · exact hQ0_notch hc'
        · exact hQ1_notch hc'
      hp1_no_qL := fun q hq => (hqL' q hq).2.2.2.1
      hq1_no_proc := by
        intro x hx
        rw [hproc] at hx
        exact ((hdeepQ 1 le_rfl (by omega)).2 x hx).1
      hq1_ext := le_refl _
      hq1_no_qL := fun q hq => (hqL' q hq).2.2.2.2
      hqB_only_proc := by
        intro x hx hd
        rw [hproc] at hx
        rw [hpC, hqC]; exact hq0.2.2 x hx hd
      hqB_ext := fun h => by
        refine le_trans (Finset.card_le_card ?_) (hqb h)
        intro v hv
        obtain ⟨hnb, hc⟩ := Finset.mem_inter.mp hv
        have hc' : v ∈ F'.charged := (Finset.mem_sdiff.mp hc).1
        refine Finset.mem_sdiff.mpr ⟨hnb, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (rfl | rfl | rfl)
        · exact F'.hp_not_ch (hpC' ▸ hc')
        · exact hP1_notch hc'
        · exact hQ1_notch hc'
      hr1_spec := fun _ h => by cases h }
  have hch1 : ∀ v, v ∈ S.nextFrontier.charged ↔
      v = ivQ C r 0 ∨ v = F'.pCur ∨ F'.qLeft = some v ∨ v ∈ F'.charged :=
    m1InitStep_charged_iff S rfl
  have hproc1 : S.nextFrontier.proc =
      insert (ivP C r 1) (insert (ivQ C r 1) (insert (ivQ C r 0) F.proc)) := by
    show insert (ivP C r 1) (insert (ivQ C r 1) (insert (ivQ C r 0) F'.proc)) = _
    rw [hproc]
  have hdefP : ivP C r 1 ∈ runDeferred S.nextFrontier :=
    (mem_runDeferred_iff S.nextFrontier _).mpr (Or.inl rfl)
  have hdefQ : ivQ C r 1 ∈ runDeferred S.nextFrontier :=
    (mem_runDeferred_iff S.nextFrontier _).mpr (Or.inr (Or.inl rfl))
  have hpCur_cov1 : unitNbs M.X F'.pCur ⊆ S.nextFrontier.charged ∪ runDeferred S.nextFrontier := by
    intro v hv
    rw [hpC', hnb0] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact Finset.mem_union_left _ ((hch1 _).mpr (Or.inr (Or.inr (Or.inr hcov'.hpPrev_ch))))
    · exact Finset.mem_union_right _ hdefP
    · exact Finset.mem_union_left _ ((hch1 _).mpr (Or.inl rfl))
  have hqB_cov : unitNbs M.X S.qB ⊆ S.nextFrontier.charged ∪ runDeferred S.nextFrontier := by
    intro v hv
    have hvX : v ∈ M.X := (Finset.mem_filter.mp hv).1
    have hdv : dist (ivQ C r 0) v = 1 := (Finset.mem_filter.mp hv).2
    by_cases hvW : v ∈ W
    · rcases Finset.mem_insert.mp hvW with h | hvW
      · exact Finset.mem_union_left _ ((hch1 _).mpr (Or.inl h))
      rcases Finset.mem_union.mp hvW with hvW | hvW
      · exact absurd hdv ((hWx_sep v hvW).1 0 (by omega)).1
      obtain ⟨-, hj | hj⟩ := (mem_runFutureSet_iff C r _ 0).mp hvW
      · obtain ⟨j, h1, h2, rfl⟩ := hj
        by_cases hj1 : j = 1
        · subst hj1; exact Finset.mem_union_right _ hdefP
        · exact absurd hdv (pq_left C r hT (j₁ := 0) (by omega) h2).1
      · obtain ⟨j, h1, h2, rfl⟩ := hj
        by_cases hj1 : j = 1
        · subst hj1; exact Finset.mem_union_right _ hdefQ
        · exact absurd hdv (qq_sep C r hT (j₁ := 0) (by omega) h2).1
    · by_cases hvP : v ∈ F'.proc
      · rcases S.hqB_only_proc v hvP (by rw [dist_comm]; exact hdv) with h | h
        · exact Finset.mem_union_left _ ((hch1 _).mpr (Or.inr (Or.inl h)))
        · exact Finset.mem_union_left _ ((hch1 _).mpr (Or.inr (Or.inr (Or.inl h))))
      · rcases Finset.mem_union.mp (hcompl' v hvX hvW hvP) with hk | hnb
        · rcases Finset.mem_insert.mp hk with h | h
          · exact Finset.mem_union_left _ ((hch1 _).mpr (Or.inr (Or.inl h)))
          · rcases mem_insOpt_iff.mp h with h | h
            · exact Finset.mem_union_left _ ((hch1 _).mpr (Or.inr (Or.inr (Or.inl h))))
            · exact Finset.mem_union_left _ ((hch1 _).mpr (Or.inr (Or.inr (Or.inr h))))
        · exact hpCur_cov1 hnb
  obtain ⟨hcov1, hP1⟩ := outer_initRunFromM1_cov C hcov' hP' S
    (by rw [next_intVert]) hpCur_cov1 hqB_cov
  rw [next_intVert] at hcov1
  have hc1 : RunCompl S.nextFrontier W := runCompl_initM1 S hcompl' hpCur_cov1
  refine ⟨qe, S.nextFrontier, ?_, hproc1, rfl, ?_, hP1⟩
  · have h4 := (clean_apex_upper_card_le3_ext C (deg3Idx C r) 0 hdeg1 hdeg2 htri0 htri1 htri2
      (charged := F'.charged) (flanks := insOpt none ∅)
      (fun h => hP1_notch (Finset.mem_sdiff.mp h).1)
      (fun h => hP2_notch (Finset.mem_sdiff.mp h).1)
      (fun h => hQ0_notch (Finset.mem_sdiff.mp h).1)
      (fun h => hQ2_notch (Finset.mem_sdiff.mp h).1)).2.2.2
    have h5 : qe + _ ≤ 3 := h4
    omega
  · have hfut_fresh : ∀ y ∈ runFutureSet C r (intLen C r) 1, y ∉ F.proc ∧ y ∉ F.charged := by
      intro y hy
      obtain ⟨-, hj | hj⟩ := (mem_runFutureSet_iff C r _ 1).mp hy
      · obtain ⟨j, hj1, hjE, rfl⟩ := hj
        have h := hdeepP j (by omega) hjE
        exact ⟨fun hp => (h.2 _ hp).2 rfl, h.1⟩
      · obtain ⟨j, hj1, hjE, rfl⟩ := hj
        have h := hdeepQ j (by omega) hjE
        exact ⟨fun hp => (h.2 _ hp).2 rfl, h.1⟩
    refine
      { hm_pos := le_rfl
        hm_end := by omega
        hend := le_rfl
        hcov := hcov1
        hqPrev := rfl
        htPrev_spec := rfl
        hsPrev_spec := rfl
        hrNext_spec := rfl
        hrCur_spec := fun u h => by
          have h' : (none : Option Plane) = some u := h
          cases h'
        hpPrev_nbs := ?_
        hcompl := ?_
        hfresh := ?_
        hWx_sep := hWx_sep
        hWx_ch := ?_
        hproc_ch := ?_ }
    · intro v hv
      have hv' : v ∈ unitNbs M.X (ivP C r 1) := hv
      rw [hnb1] at hv'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
      rcases hv' with rfl | rfl | rfl | rfl
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          ((hch1 _).mpr (Or.inr (Or.inl hpC'.symm))))
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((hch1 _).mpr (Or.inl rfl)))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · intro v hvX hvW hvP
      by_cases hvm : v ∈ W
      · rcases Finset.mem_insert.mp hvm with rfl | hvm
        · exact Finset.mem_union_left _ ((hch1 _).mpr (Or.inl rfl))
        · exfalso
          rcases Finset.mem_union.mp hvm with hvm | hvm
          · exact hvW (Finset.mem_union_left _ hvm)
          obtain ⟨-, hj | hj⟩ := (mem_runFutureSet_iff C r _ 0).mp hvm
          · obtain ⟨j, h1, h2, rfl⟩ := hj
            by_cases hj1 : j = 1
            · subst hj1; exact hvP (by rw [hproc1]; exact Finset.mem_insert_self _ _)
            · exact hvW (Finset.mem_union_right _ (ivP_mem_runFutureSet C r (by omega) h2))
          · obtain ⟨j, h1, h2, rfl⟩ := hj
            by_cases hj1 : j = 1
            · subst hj1
              exact hvP (by
                rw [hproc1]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            · exact hvW (Finset.mem_union_right _ ((mem_runFutureSet_iff C r _ 1).mpr
                ⟨hvX, Or.inr ⟨j, by omega, h2, rfl⟩⟩))
      · exact hc1 v hvX hvm hvP
    · intro y hy
      have hyF := hfut_fresh y hy
      have hne := fut_succ_ne C r hT le_rfl hP12 hQ1_P2 hQ2_Q1 hy
      have hne0 := fut_succ_ne_prev C r hT le_rfl hy
      have hy0 : y ∈ runFutureSet C r (intLen C r) 0 :=
        runFutureSet_anti C r _ (Nat.zero_le 1) hy
      refine ⟨fun hp => ?_, fun hc => ?_⟩
      · rw [hproc1] at hp
        simp only [Finset.mem_insert] at hp
        rcases hp with h | h | h | h
        · exact hne.1 h
        · exact hne.2 h
        · exact hne0.2 h
        · exact hyF.1 h
      · rcases (hch1 y).mp hc with h | h | h | h
        · exact hne0.2 h
        · exact hne0.1 (h.trans hpC')
        · exact (hqL' y h).2.2.1 hy0
        · exact hW_notch y (hWfut hy0) hyF.2 h
    · intro y hy hc
      rcases (hch1 _).mp hc with h | h | h | h
      · exact ((hWx_sep y hy).1 0 (by omega)).2 h.symm
      · rw [hpC'] at h; exact (hWx_sep y hy).2 0 (Nat.zero_le _) h.symm
      · exact (hqL' y h).2.1 hy
      · exact hW_notch y (hWWx hy) (hWx_ch y hy) h
    · intro x hx hxp hxq
      rw [hproc1] at hx
      simp only [Finset.mem_insert] at hx
      rcases hx with h | h | h | hxF
      · exact absurd h hxp
      · exact absurd h hxq
      · exact Or.inl ((hch1 _).mpr (Or.inl h))
      · by_cases hx0 : x = F.pCur
        · exact Or.inl ((hch1 _).mpr (Or.inr (Or.inl (hx0.trans hpC.symm))))
        · exact Or.inr (fun j h1 h2 => ((hdeepQ j h1 h2).2 x hxF).1)

/-! ## Section 3: Window-Level Invariant `CleanV10Inv`, Column Step & Run -/

private lemma cycShift_succ' {K : ℕ} (hK : 0 < K) (r0 : Fin K) (m : ℕ) :
    cycShift hK r0 (m + 1) = cycNext hK (cycShift hK r0 m) := by
  rw [← cycShift_add hK r0 m 1, ← cycNext_eq_cycShift_one hK]

private lemma blockOf_succ (la t : Nat) : blockOf la (t + 1) = blockOf la t + 1 := by
  by_cases hla : la = 1 <;> simp [blockOf, hla]

/-- `blockOf rule.la t` is a valid block index for every `t < rule.nodes.length`. -/
private lemma blockOf_lt {nodeGeom : Nat → GeomBlockSpec} {rule : RuleSpec} {t : Nat}
    (ht : t < rule.nodes.length) :
    blockOf rule.la t < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length := by
  rw [ruleBlocks_length]; by_cases h1 : rule.la = 1 <;> simp [blockOf, h1] <;> omega

/-- Ownership of `p_j` (`j + 2 ≤ D`) by the current block. -/
private lemma own_p {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {j : Nat} (hjD : j + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t)) :
    ∃ (i : Nat) (_hi : i < blockOf rule.la t + 1)
      (hbl : i < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length) (kL : EndKind),
      LeftEndpoint C (winBaseIdx C r0 rule.la)
        (winOffExt C r0 rule.la rule.nodes.length i)
        (winOffExt C r0 rule.la rule.nodes.length (i + 1))
        ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[i]'hbl) kL
        (ivP C (cycShift (numIntervals_pos C) r0 t) j) :=
  ⟨blockOf rule.la t, Nat.lt_succ_self _, blockOf_lt ht, .deep, interval_p_leftDeep hg ht hnm1 hjD⟩

/-- Ownership of `q_j` (`j + 2 ≤ D`) by the current block. -/
private lemma own_q {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {j : Nat} (hjD : j + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (htri : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j)) :
    ∃ (i : Nat) (_hi : i < blockOf rule.la t + 1)
      (hbl : i < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length) (kL : EndKind),
      LeftEndpoint C (winBaseIdx C r0 rule.la)
        (winOffExt C r0 rule.la rule.nodes.length i)
        (winOffExt C r0 rule.la rule.nodes.length (i + 1))
        ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[i]'hbl) kL
        (ivQ C (cycShift (numIntervals_pos C) r0 t) j) :=
  ⟨blockOf rule.la t, Nat.lt_succ_self _, blockOf_lt ht, .deep,
    interval_q_leftDeep hg ht hnm1 hjD htri⟩

/-- A `.deep` left endpoint of a non-`M1` block and the `.p1` right endpoint of the NEXT block
are never a modeled pair. -/
private lemma nonModeled_deep_p1 (blocks : List GeomBlockSpec) {i : Nat} (hi : i < blocks.length)
    (hnm : (blocks[i]'hi).isM1 = false) : NonModeledPair blocks i (i + 1) .deep .p1 := by
  unfold NonModeledPair
  have hbi : blocks.getD i defaultBlockSpec = blocks[i]'hi := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  simp only [↓reduceIte, hbi, hnm]
  cases (blocks.getD (i + 1) defaultBlockSpec).isM1 <;> simp

/-- The boundary vertex `p_{D+1}` just past the end junction of interval `t` is the `.p1`
`RightEndpoint` of the next block (whenever that block exists in the window). -/
private lemma next_p1 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    {t : Nat} (ht : t < rule.nodes.length)
    (hnext : blockOf rule.la t + 1 < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length) :
    RightEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1 + 1))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t + 1]'hnext) .p1
      (ivP C (cycShift (numIntervals_pos C) r0 t)
        (intLen C (cycShift (numIntervals_pos C) r0 t) + 1)) := by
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

/-- **Window-level reserved set of a clean interval `t`:** the successor vertex `p_{D+1}` when
the successor block exists in the window, and `∅` when interval `t` is the LAST block of the
rule (`t + 1 = rule.nodes.length`, `ra = 0`). -/
noncomputable def cleanWx {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (nodeGeom : Nat → GeomBlockSpec) (r0 : Fin (numIntervals C)) (rule : RuleSpec) (t : Nat) :
    Finset Plane := by
  classical
  exact
    if blockOf rule.la t + 1 < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length then
      {ivP C (cycShift (numIntervals_pos C) r0 t)
        (intLen C (cycShift (numIntervals_pos C) r0 t) + 1)}
    else ∅

lemma mem_cleanWx_iff {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec} {t : Nat}
    {y : Plane} :
    y ∈ cleanWx C nodeGeom r0 rule t ↔
      blockOf rule.la t + 1 < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length ∧
      y = ivP C (cycShift (numIntervals_pos C) r0 t)
        (intLen C (cycShift (numIntervals_pos C) r0 t) + 1) := by
  classical
  unfold cleanWx
  split_ifs with h
  · simp [h]
  · simp [h]

/-- **Window-level `v10` clean-run invariant**: `CleanV10Core` on interval
`cycShift r0 t` with the reserved set `cleanWx` (NO successor-block hypothesis), plus the
`OwnedBefore` ownership of the processed set by blocks `≤ blockOf la t`. -/
structure CleanV10Inv {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (nodeGeom : Nat → GeomBlockSpec) (r0 : Fin (numIntervals C)) (rule : RuleSpec)
    (t endIdx m : Nat) (F : RunFrontier M) : Prop where
  core : CleanV10Core C (cycShift (numIntervals_pos C) r0 t) endIdx m
    (cleanWx C nodeGeom r0 rule t) F
  hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
    (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F.proc

/-- **`v10` Clean-Run Column Step (`cleanV10_step`), window level.**
Advances `CleanV10Inv … m F` to `CleanV10Inv … (m + 1) F'` across the degree-4 tri-tri vertex
`p_{m+1}`, exposing ALL twelve column parameters
`(st_km1_is3, t_km2_ex, t_ex, u_s, u_r, s_km2_op, s_km1_op, r_km1_op, r_k_op, close_t_now, te,
q_ext_k)` of the constructed `RunColStep` with `te ≤ 3`, `q_ext_k ≤ 3`. The pending left flank
of a `has_L1` entry is closed here: `r_km1_op = F.rCur.isSome`. -/
theorem cleanV10_step {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {E m : ℕ} {F : RunFrontier M} {P : List DP10}
    (hinv : CleanV10Inv C nodeGeom r0 rule t E m F) (hP : SoundPool10 F P) (hmE : m + 3 ≤ E)
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1))).card = 4)
    (hdeg2 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 2))).card = 4)
    (htri0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) m))
    (htri1 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 1)))
    (htri2 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 2))) :
    ∃ (st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now : Bool)
      (te q_ext_k : ℕ)
      (S : RunColStep F st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op
        close_t_now te q_ext_k),
      te ≤ 3 ∧ q_ext_k ≤ 3 ∧
      (st_km1_is3 = false ∧ t_km2_ex = false ∧ t_ex = false ∧ u_s = false ∧ u_r = false ∧
        s_km2_op = false ∧ s_km1_op = false ∧ r_km1_op = F.rCur.isSome ∧ r_k_op = false ∧
        close_t_now = false ∧ te = 0) ∧
      S.nextFrontier.rCur = none ∧
      CleanV10Inv C nodeGeom r0 rule t E (m + 1) S.nextFrontier ∧
      SoundPool10 S.nextFrontier
        (poolStepCol10 st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op
          close_t_now te q_ext_k P) := by
  classical
  have hT := hg.hT_bound t ht hnm1
  obtain ⟨qe, S, hqe, hSp, hSq, hSt, hrN, hcore, hP'⟩ :=
    cleanV10Core_step C _ hT hinv.core hP hmE hdeg1 hdeg2 htri0 htri1 htri2
  have hE := hinv.core.hend
  refine ⟨false, false, false, false, false, false, false, F.rCur.isSome, false, false, 0, qe, S,
    by omega, hqe, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hrN,
    ⟨hcore, ?_⟩, hP'⟩
  intro x hx
  rcases (colStep_proc_iff S hSt x).mp hx with h | h | h
  · rw [h, hSp]; exact Or.inr (own_p hg ht hnm1 (by omega))
  · rw [h, hSq]; exact Or.inr (own_q hg ht hnm1 (by omega) htri1)
  · exact hinv.hown x h

/-- Pool after a sequence of `v10` clean-run column steps with external counts `qs`; the FIRST
step closes the pending left flank iff `l1 = true` (`r_km1_op = l1`). -/
def poolV10Cols (l1 : Bool) : List Nat → List DP10 → List DP10
  | [], P => P
  | qe :: qs, P =>
    poolCleanCols qs
      (poolStepCol10 false false false false false false false l1 false false 0 qe P)

/-- Arbitrary-length run from a frontier with NO pending flank. -/
private theorem cleanV10_run_closed {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false) {E : ℕ} (L : ℕ) :
    ∀ {m : ℕ} {F : RunFrontier M} {P : List DP10},
      CleanV10Inv C nodeGeom r0 rule t E m F → F.rCur = none → SoundPool10 F P →
      m + L + 2 ≤ E →
      (∀ j, m + 1 ≤ j → j ≤ m + L + 1 →
        (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4) →
      (∀ j, m ≤ j → j ≤ m + L + 1 →
        isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j)) →
      ∃ (qs : List Nat) (F' : RunFrontier M),
        qs.length = L ∧ (∀ q ∈ qs, q ≤ 3) ∧ F'.rCur = none ∧
        CleanV10Inv C nodeGeom r0 rule t E (m + L) F' ∧
        SoundPool10 F' (poolCleanCols qs P) := by
  induction L with
  | zero =>
    intro m F P hinv hr hP _ _ _
    exact ⟨[], F, rfl, (fun _ h => by cases h), hr, hinv, hP⟩
  | succ n ih =>
    intro m F P hinv hr hP hmE hdeg htri
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, qe, S, -, hqe, hflags, hrN, hinv1, hP1⟩ :=
      cleanV10_step hg ht hnm1 hinv hP (by omega)
        (hdeg (m + 1) le_rfl (by omega)) (hdeg (m + 2) (by omega) (by omega))
        (htri m le_rfl (by omega)) (htri (m + 1) (by omega) (by omega))
        (htri (m + 2) (by omega) (by omega))
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hflags
    have hpool : poolStepCol10 false false false false false false false F.rCur.isSome false
        false 0 qe P =
        poolStepCol10 false false false false false false false false false false 0 qe P := by
      rw [hr]; rfl
    rw [hpool] at hP1
    obtain ⟨qs, F', hlen, hqs, hrF', hinv', hP'⟩ := ih hinv1 hrN hP1 (by omega)
      (fun j h1 h2 => hdeg j (by omega) (by omega))
      (fun j h1 h2 => htri j (by omega) (by omega))
    refine ⟨qe :: qs, F', by simp [hlen], ?_, hrF', ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hqe
      · exact hqs q hq
    · rw [show m + (n + 1) = m + 1 + n by omega]; exact hinv'
    · exact hP'

/-- **Arbitrary-Length `v10` Clean Run (`cleanV10_run`).** `L` consecutive column steps
`m → m + L` inside a clean stretch; the first step closes the pending left flank
(`r_km1_op = F.rCur.isSome`), so the frontier after `L ≥ 1` steps has no pending flank. -/
theorem cleanV10_run {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false) {E : ℕ} (L : ℕ)
    {m : ℕ} {F : RunFrontier M} {P : List DP10}
    (hinv : CleanV10Inv C nodeGeom r0 rule t E m F) (hP : SoundPool10 F P)
    (hmE : m + L + 2 ≤ E)
    (hdeg : ∀ j, m + 1 ≤ j → j ≤ m + L + 1 →
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4)
    (htri : ∀ j, m ≤ j → j ≤ m + L + 1 →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j)) :
    ∃ (qs : List Nat) (F' : RunFrontier M),
      qs.length = L ∧ (∀ q ∈ qs, q ≤ 3) ∧
      F'.rCur.isSome = (F.rCur.isSome && decide (L = 0)) ∧
      CleanV10Inv C nodeGeom r0 rule t E (m + L) F' ∧
      SoundPool10 F' (poolV10Cols F.rCur.isSome qs P) := by
  cases L with
  | zero =>
    exact ⟨[], F, rfl, (fun _ h => by cases h), by simp, hinv, hP⟩
  | succ n =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, qe, S, -, hqe, hflags, hrN, hinv1, hP1⟩ :=
      cleanV10_step hg ht hnm1 hinv hP (by omega)
        (hdeg (m + 1) le_rfl (by omega)) (hdeg (m + 2) (by omega) (by omega))
        (htri m le_rfl (by omega)) (htri (m + 1) (by omega) (by omega))
        (htri (m + 2) (by omega) (by omega))
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hflags
    obtain ⟨qs, F', hlen, hqs, hrF', hinv', hP'⟩ :=
      cleanV10_run_closed hg ht hnm1 n hinv1 hrN hP1 (by omega)
        (fun j h1 h2 => hdeg j (by omega) (by omega))
        (fun j h1 h2 => htri j (by omega) (by omega))
    refine ⟨qe :: qs, F', by simp [hlen], ?_, by simp [hrF'], ?_, hP'⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hqe
      · exact hqs q hq
    · rw [show m + (n + 1) = m + 1 + n by omega]; exact hinv'

/-! ## Section 4: Window-Level Exits (`std` + `preSwap` + `s_M`, `m1In`, `open6`) -/

/-- **`v10` Clean-Run Exit to a Standard Junction (`cleanV10_extract_std`), window level.**
At the last column `m = D - 2` of a clean interval, closes `p_{D-1}` (degree 4) and lands on
the end junction `p_D` with `qCur = some q_{D-1}`, the `preSwap` set
`Sw = unitNbs M.X p_D ∩ charged` (`end_ext = 0`), and restores
`WinInv2 … em_out (t + 1) (.std F')` (`em_out ≠ 2`) via `winInv2_finish_nonM1_std`.

* NO successor-block hypothesis: when interval `t` is the last block (`ra = 0`),
  `futureSelSet … (b + 1) = ∅` and `hpre_disj` is trivial; otherwise `Sw = ∅`.
* BOTH `leave_s = false` and `leave_s = true`: an optional right flank `sM` — a charged,
  unprocessed neighbor of the last apex `q_{D-2}` other than `p_{D+1}` — is closed or left
  open in `sCur` (the latter only for `em_out = 1`), with witness `dist q_{D-2} s_M = 1`. -/
theorem cleanV10_extract_std {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {E m : ℕ} {F : RunFrontier M} {P : List DP10}
    (hinv : CleanV10Inv C nodeGeom r0 rule t E m F) (hP : SoundPool10 F P)
    (hE : E = m + 2) (hED : E = intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1))).card = 4)
    (htri0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) m))
    (htri1 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 1)))
    (sM : Option Plane) (leave_s : Bool)
    (hsM : ∀ sm, sM = some sm →
      sm ∈ F.charged ∧ sm ∉ F.proc ∧
      sm ≠ ivP C (cycShift (numIntervals_pos C) r0 t) (m + 3) ∧
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) m) sm = 1)
    (M_ge_2 st3 : Bool) {em_out : Nat} (hem2 : em_out ≠ 2)
    (hem1 : em_out ≠ 1 → leave_s = false ∨ sM = none) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F') ∧
      SoundJuncPool (.std F')
        (.std (poolExtractRunToFrontier M_ge_2 false sM.isSome F.rCur.isSome false st3
          leave_s 0 P)) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') := by
  classical
  subst hE
  have hT := hg.hT_bound t ht hnm1
  have hlast : intVert C (cycShift (numIntervals_pos C) r0 t) (m + 2) =
      deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)) := by
    rw [hED, intVert_last, cycShift_succ']
  have htriE : isTriEdge M.X C
      (C.poly.prev (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 2))) := by
    show isTriEdge M.X C (C.poly.prev (intVert C _ (m + 1 + 1)))
    rw [prev_intVert_succ]; exact htri1
  have hdegE : (unitNbs M.X (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 2)))).card
      = 3 := by
    rw [hlast]; exact deg3Idx_deg C _
  have hnbE : unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 2)) =
      {ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1),
        ivP C (cycShift (numIntervals_pos C) r0 t) (m + 3),
        ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)} := by
    have h := (deg3_unitNbs_of_tri_in C (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 2))
      hdegE htriE).2.2.2.2
    have hp : C.poly.prev (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 2)) =
        intVert C (cycShift (numIntervals_pos C) r0 t) (m + 1) := prev_intVert_succ C _ (m + 1)
    rw [hp, next_intVert] at h
    exact h
  obtain ⟨F1, hproc1, hpCur1, hqCur1, hsCur1, hpre_sub, hpre_char, hcov1, hP1⟩ :=
    cleanV10Core_extract_std C _ hT hinv.core hP hdeg1 htri0 htri1 hnbE sM leave_s
      (fun sm h => ⟨(hsM sm h).1, (hsM sm h).2.1, (hsM sm h).2.2.1⟩) M_ge_2 st3
  have htL : (nodeGeom (rule.nodes[t]'ht)).tL = true := by
    by_contra hne
    have hf : (nodeGeom (rule.nodes[t]'ht)).tL = false := by simpa using hne
    refine (hg.hmatch t ht).2.2.2.2.2.2.2.2 hf hnm1 ?_
    rw [← cycShift_succ', ← hlast]; exact htriE
  have hown1 : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F1.proc := by
    rw [hproc1, blockOf_succ]
    refine ownedBefore_insert C (ownedBefore_insert C hinv.hown (Or.inr ?_)) (Or.inl ?_)
    · refine ⟨blockOf rule.la t, Nat.lt_succ_self _, blockOf_lt ht, .p1, ?_⟩
      rw [show m + 1 = intLen C (cycShift (numIntervals_pos C) r0 t) - 1 from by omega]
      exact interval_p_leftP1 ht
    · show C.poly.v (intVert C _ (m + 2)) = _
      rw [winOffExt_blockOf_succ C r0 ht, ← hED,
        ← intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le (m + 2)]
  have hFcov1 : FrontierCov C F1 (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) := by
    rw [← hlast]; exact hcov1
  have hsCur_some : ∀ u, F1.sCur = some u → sM = some u := by
    intro u h
    rw [hsCur1] at h
    by_cases hl : leave_s = true
    · simp only [hl, ↓reduceIte] at h; exact h
    · simp [hl] at h
  refine winInv2_finish_nonM1_std hg hcf ht hnm1 (tL_out := true) htL.symm hem2
    ?_ hown1 hFcov1 (by rw [hqCur1]; rfl) ?_ hpre_sub ?_ hP1
  · intro hne
    rw [hsCur1]
    rcases hem1 hne with h | h
    · simp [h]
    · simp [h]
  · intro u hu
    have hsm := hsM u (hsCur_some u hu)
    refine ⟨ivQ C (cycShift (numIntervals_pos C) r0 t) m, ?_, ?_, hsm.2.2.2⟩
    · rw [hproc1]
      refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
      rw [← hinv.core.hqPrev]; exact F.hq_mem
    · rw [hpCur1]
      exact (pq_left C _ hT (j₁ := m) (j₂ := m + 2) le_rfl (by omega)).2
  · rw [Finset.disjoint_left]
    intro y hy hf
    obtain ⟨hy3, hyW⟩ := hpre_char y hy
    obtain ⟨-, j, hj, kR, hjge, -⟩ := (mem_futureSelSet_iff C _ _ _ _).mp hf
    rw [blockOf_succ] at hjge
    refine hyW (mem_cleanWx_iff.mpr ⟨by omega, ?_⟩)
    rw [hy3, ← hED]

/-- **`v10` Clean-Run Exit to an Open-Left Corner Frontier (`cleanV10_extract_open6`), window
level:** `cleanV10Core_extract_open6` plus the transported `OwnedBefore` ownership. -/
theorem cleanV10_extract_open6 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    {t E m : ℕ} {F : RunFrontier M} {P : List DP10}
    (hinv : CleanV10Inv C nodeGeom r0 rule t E m F) (hP : SoundPool10 F P) (L4_ge_2 : Bool) :
    ∃ F' : Open6Frontier M false,
      F'.proc = F.proc ∧
      F'.pM = ivP C (cycShift (numIntervals_pos C) r0 t) m ∧
      F'.qM = some (ivQ C (cycShift (numIntervals_pos C) r0 t) m) ∧ F'.sM = none ∧
      Open6Cov C F' (intVert C (cycShift (numIntervals_pos C) r0 t) m) ∧
      SoundPool6 F' (poolExtractRunToOpen6 L4_ge_2 false false F.rCur.isSome false P) ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F'.proc := by
  obtain ⟨F', h1, h2, h3, h4, hcov, hP'⟩ := cleanV10Core_extract_open6 C _ hinv.core hP L4_ge_2
  exact ⟨F', h1, h2, h3, h4, hcov, hP', by rw [h1]; exact hinv.hown⟩

/-- **`v10` Clean-Run Exit into an `M1` Junction (`cleanV10_extract_m1In`), window level.**
At the last column `m = D - 2` of a clean interval whose successor node is `M1`, closes
`p_{D-1}`, processes `q_{D-1}` and the end junction `p_D`, and restores
`WinInv2 … 2 (t + 1) (.m1In Fmi')` via `winInv2_finish_nonM1_m1In`. -/
theorem cleanV10_extract_m1In {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht1 : t + 1 < rule.nodes.length)
    (hm1_next : (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true)
    {E m : ℕ} {F : RunFrontier M} {P : List DP10}
    (hinv : CleanV10Inv C nodeGeom r0 rule t E m F) (hP : SoundPool10 F P)
    (hE : E = m + 2) (hED : E = intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1))).card = 4)
    (htri0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) m))
    (htri1 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 1)))
    (M_ge_2 : Bool) :
    ∃ Fmi' : M1InFrontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In Fmi') ∧
      SoundJuncPool (.m1In Fmi')
        (.std (poolExtractRunToM1In M_ge_2 false false F.rCur.isSome false true P)) ∧
      WinInv2 C nodeGeom r0 rule 2 (t + 1) (.m1In Fmi') := by
  classical
  subst hE
  have hT := hg.hT_bound t ht hnm1
  have hlast : intVert C (cycShift (numIntervals_pos C) r0 t) (m + 2) =
      deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)) := by
    rw [hED, intVert_last, cycShift_succ']
  have htriE : isTriEdge M.X C
      (C.poly.prev (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 2))) := by
    show isTriEdge M.X C (C.poly.prev (intVert C _ (m + 1 + 1)))
    rw [prev_intVert_succ]; exact htri1
  have hdegE : (unitNbs M.X (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 2)))).card
      = 3 := by
    rw [hlast]; exact deg3Idx_deg C _
  have hnbE : unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 2)) =
      {ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1),
        ivP C (cycShift (numIntervals_pos C) r0 t) (m + 3),
        ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)} := by
    have h := (deg3_unitNbs_of_tri_in C (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 2))
      hdegE htriE).2.2.2.2
    have hp : C.poly.prev (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 2)) =
        intVert C (cycShift (numIntervals_pos C) r0 t) (m + 1) := prev_intVert_succ C _ (m + 1)
    rw [hp, next_intVert] at h
    exact h
  have htL : (nodeGeom (rule.nodes[t]'ht)).tL = true := by
    by_contra hne
    have hf : (nodeGeom (rule.nodes[t]'ht)).tL = false := by simpa using hne
    refine (hg.hmatch t ht).2.2.2.2.2.2.2.2 hf hnm1 ?_
    rw [← cycShift_succ', ← hlast]; exact htriE
  have hnext : blockOf rule.la t + 1 < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length := by
    have h := blockOf_lt (nodeGeom := nodeGeom) ht1
    rwa [blockOf_succ] at h
  have hWx : cleanWx C nodeGeom r0 rule t =
      {ivP C (cycShift (numIntervals_pos C) r0 t) (m + 3)} := by
    ext y
    rw [mem_cleanWx_iff, Finset.mem_singleton, ← hED]
    exact ⟨fun h => h.2, fun h => ⟨hnext, h⟩⟩
  obtain ⟨FM, hproc, hcov, hPM⟩ :=
    cleanV10Core_extract_m1In C _ hT hinv.core hP hdeg1 htri0 htri1 hnbE hWx
      (cycShift (numIntervals_pos C) r0 (t + 1)) hlast.symm M_ge_2
  have hown1 : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) FM.proc := by
    rw [hproc, blockOf_succ]
    refine ownedBefore_insert C
      (ownedBefore_insert C (ownedBefore_insert C hinv.hown (Or.inr ?_)) (Or.inl ?_)) (Or.inr ?_)
    · refine ⟨blockOf rule.la t, Nat.lt_succ_self _, blockOf_lt ht, .p1, ?_⟩
      rw [show m + 1 = intLen C (cycShift (numIntervals_pos C) r0 t) - 1 from by omega]
      exact interval_p_leftP1 ht
    · show C.poly.v (intVert C _ (m + 2)) = _
      rw [winOffExt_blockOf_succ C r0 ht, ← hED,
        ← intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le (m + 2)]
    · refine ⟨blockOf rule.la t, Nat.lt_succ_self _, blockOf_lt ht, .q0, ?_⟩
      show LeftEndpoint C _ _ _ _ .q0
        (qInt (C.poly.v (intVert C _ (m + 1))) (C.poly.v (intVert C _ (m + 1 + 1))))
      rw [show m + 1 + 1 = intLen C (cycShift (numIntervals_pos C) r0 t) from by omega,
        show m + 1 = intLen C (cycShift (numIntervals_pos C) r0 t) - 1 from by omega]
      exact interval_q_leftQ0 ht htL
  exact winInv2_finish_nonM1_m1In ht ht1 hm1_next htL hown1 hcov hPM

/-! ## Section 5: Window-Level Entries (`PreBodyStd` / `WinInv2 (.m1)` → `CleanV10Inv`) -/

private lemma leftEndpoint_p1_eq {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {i₀ : Fin C.poly.verts.length} {aLo aHi : Nat} {b : GeomBlockSpec} {x : Plane}
    (hx : LeftEndpoint C i₀ aLo aHi b .p1 x) :
    x = C.poly.v (shiftVert C i₀ (aHi - 1)) := by
  cases hx; rfl

private lemma leftEndpoint_q0_eq {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {i₀ : Fin C.poly.verts.length} {aLo aHi : Nat} {b : GeomBlockSpec} {x : Plane}
    (hx : LeftEndpoint C i₀ aLo aHi b .q0 x) :
    x = qInt (C.poly.v (shiftVert C i₀ (aHi - 1))) (C.poly.v (shiftVert C i₀ aHi)) ∧
    (b.tL = true ∨ b.isAnc = true) := by
  cases hx with | q0 _ htr => exact ⟨rfl, htr⟩

/-- Every reserved run vertex of a non-`M1` interval `t` is a non-`q0` `RightEndpoint` of the
current block. -/
private lemma fut_rightEndpoint {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false) {y : Plane}
    (hy : y ∈ runFutureSet C (cycShift (numIntervals_pos C) r0 t)
      (intLen C (cycShift (numIntervals_pos C) r0 t)) 0) :
    ∃ kR : EndKind, kR ≠ .q0 ∧
      RightEndpoint C (winBaseIdx C r0 rule.la)
        (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
        (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
        ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'(blockOf_lt ht))
        kR y := by
  obtain ⟨hyX, hj | hj⟩ := (mem_runFutureSet_iff C _ _ 0).mp hy
  · obtain ⟨j, hj1, hjE, rfl⟩ := hj
    by_cases h1 : j = 1
    · subst h1
      refine ⟨.p1, (by intro h; cases h), ?_⟩
      show RightEndpoint C _ _ _ _ .p1 (C.poly.v (intVert C _ 1))
      rw [intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le 1]
      exact RightEndpoint.p1 (ruleWindowGeom_block_len_pos hg (blockOf_lt ht))
    · exact ⟨.deep, (by intro h; cases h), interval_p_rightDeep hg ht hnm1 (by omega) hjE⟩
  · obtain ⟨j, hj1, hjE, rfl⟩ := hj
    have htri : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j) := by
      show qInt (C.poly.v (intVert C _ j)) (C.poly.v (C.poly.next (intVert C _ j))) ∈ M.X
      rw [next_intVert]; exact hyX
    exact ⟨.deep, (by intro h; cases h), interval_q_rightDeep hg ht hnm1 (by omega) hjE htri⟩

/-- Reserved run vertices are future-selectable vertices of the current block. -/
private lemma fut_mem_futureSel {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false) {y : Plane}
    (hy : y ∈ runFutureSet C (cycShift (numIntervals_pos C) r0 t)
      (intLen C (cycShift (numIntervals_pos C) r0 t)) 0) :
    y ∈ futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t) := by
  obtain ⟨kR, -, hR⟩ := fut_rightEndpoint hg ht hnm1 hy
  exact (mem_futureSelSet_iff C _ _ _ _).mpr
    ⟨((mem_runFutureSet_iff C _ _ 0).mp hy).1, _, blockOf_lt ht, kR, le_rfl, hR⟩

/-- The window-level reserved set consists of future-selectable vertices. -/
private lemma cleanWx_mem_futureSel {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    {t : Nat} (ht : t < rule.nodes.length) {y : Plane}
    (hy : y ∈ cleanWx C nodeGeom r0 rule t) :
    y ∈ futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t) := by
  obtain ⟨hnext, hye⟩ := mem_cleanWx_iff.mp hy
  rw [hye]
  exact (mem_futureSelSet_iff C _ _ _ _).mpr
    ⟨C.mem_X _, _, hnext, .p1, Nat.le_succ _, next_p1 ht hnext⟩

/-- Separation of the window-level reserved set from the run columns. -/
private lemma cleanWx_sep {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (htri : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j)) :
    ∀ y ∈ cleanWx C nodeGeom r0 rule t,
      (∀ j, j + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) →
        dist (ivQ C (cycShift (numIntervals_pos C) r0 t) j) y ≠ 1 ∧
          ivQ C (cycShift (numIntervals_pos C) r0 t) j ≠ y) ∧
      (∀ j, j ≤ intLen C (cycShift (numIntervals_pos C) r0 t) →
        ivP C (cycShift (numIntervals_pos C) r0 t) j ≠ y) := by
  intro y hy
  obtain ⟨hnext, hye⟩ := mem_cleanWx_iff.mp hy
  have hb := blockOf_lt (nodeGeom := nodeGeom) ht
  have hbm1 : ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'hb).isM1 =
      false := by
    rw [ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht]; exact hnm1
  rw [hye]
  refine ⟨fun j hjD => ?_, fun j hj => ivP_ne C _ (by omega) le_rfl⟩
  have h := hcf (i := blockOf rule.la t) (j := blockOf rule.la t + 1) (Nat.lt_succ_self _)
    hnext (interval_q_leftDeep hg ht hnm1 hjD (htri j (by omega))) (next_p1 ht hnext)
    (nonModeled_deep_p1 _ hb hbm1)
  exact ⟨h.2.1, h.2.2⟩

/-- **`v10` Clean-Run Entry from a Standard Frontier (`cleanV10_init_fromFrontier`), window
level.** From `PreBodyStd … t F` (the output of `winInv2_prep_nonM1_std`) on a clean interval of
length `D ≥ 3` — with NO successor-block hypothesis and NO `F.sCur = none` hypothesis — builds
the first clean column: `CleanV10Inv … t D 1 F1` and
`SoundPool10 F1 (poolInitRunFromFrontier qa qa has_L1 q_ext1 P)` with `q_ext1 ≤ 3`,
`has_L1 = r1.isSome`:
* `r1 = none`: a pending `s`-flank (if any) is closed at the init step;
* `r1 = some u` (`em_in = 1`): the pending `s`-flank `u` becomes the left flank `r_1`. -/
theorem cleanV10_init_fromFrontier {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {F : Frontier M} {P : List DP13}
    (hpb : PreBodyStd C nodeGeom r0 rule t F) (hP : SoundPool13 F P)
    (hD : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card = 4)
    (hdeg2 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 2)).card = 4)
    (htri : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (r1 : Option Plane)
    (hr1_s : ∀ u, r1 = some u →
      F.sCur = some u ∧ dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 2) u ≠ 1)
    (hr1_none : r1 = none → ∀ u, F.sCur = some u →
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 1) u ≠ 1) :
    ∃ (q_ext1 : ℕ) (F1 : RunFrontier M), q_ext1 ≤ 3 ∧ F1.rCur = r1 ∧
      CleanV10Inv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 1 F1 ∧
      SoundPool10 F1
        (poolInitRunFromFrontier F.qCur.isSome F.qCur.isSome r1.isSome q_ext1 P) := by
  classical
  have hT := hg.hT_bound t ht hnm1
  have hb := blockOf_lt (nodeGeom := nodeGeom) ht
  have h0 := intVert_zero C (cycShift (numIntervals_pos C) r0 t)
  have hn0 : C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) =
      intVert C (cycShift (numIntervals_pos C) r0 t) 1 := by
    rw [← h0]; exact next_intVert C _ 0
  have htri0 := htri 0 (by omega)
  have ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = true := by
    by_contra hne
    have hf : (nodeGeom (rule.nodes[t]'ht)).t0 = false := by simpa using hne
    exact (hg.hmatch t ht).2.2.2.2.2.2.1 hf hnm1 (h0 ▸ htri0)
  have hP1eq : ivP C (cycShift (numIntervals_pos C) r0 t) 1 =
      C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 t))) := by rw [hn0]
  have hQ0eq : ivQ C (cycShift (numIntervals_pos C) r0 t) 0 =
      qInt (C.poly.v (deg3Idx C (cycShift (numIntervals_pos C) r0 t)))
        (C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 t)))) := by
    rw [hn0, ← h0]
  have hstep := winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) ht
  have hQ0_fut : ivQ C (cycShift (numIntervals_pos C) r0 t) 0 ∈
      futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t) := by
    refine (mem_futureSelSet_iff C _ _ _ _).mpr
      ⟨ivQ_mem_X C _ htri0, _, hb, .q0, le_rfl, ?_⟩
    show RightEndpoint C _ _ _ _ .q0
      (qInt (C.poly.v (intVert C _ 0)) (C.poly.v (intVert C _ 1)))
    rw [intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le 0,
      intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le 1]
    exact RightEndpoint.q0 (by rw [hstep]; omega)
      (Or.inl (by
        rw [ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht]; exact ht0))
  obtain ⟨qe, F1, hqe, hproc1, hr1, hcore, hP1⟩ :=
    cleanV10Core_init C (cycShift (numIntervals_pos C) r0 t) hT (cleanWx C nodeGeom r0 rule t)
      (by rw [h0]; exact hpb.hcov) hP hpb.hpre_empty hD
      (by
        show (unitNbs M.X (C.poly.v (intVert C _ 0))).card = 3
        rw [h0]; exact deg3Idx_deg C _)
      hdeg1 hdeg2 htri
      (by rw [hP1eq]; exact hpb.hpNext_fr)
      (by rw [hQ0eq]; exact hpb.hqNext_fr ht ht0)
      (fun j hj2 hjD => by
        have h := hpb.hdeep hb (C.mem_X _) (interval_p_rightDeep hg ht hnm1 hj2 hjD)
        exact ⟨h.1, fun x hx => ⟨(h.2 x hx).2.1, (h.2 x hx).2.2⟩⟩)
      (fun j hj1 hjD => by
        have h := hpb.hdeep hb (ivQ_mem_X C _ (htri j hjD))
          (interval_q_rightDeep hg ht hnm1 hj1 hjD (htri j hjD))
        exact ⟨h.1, fun x hx => ⟨(h.2 x hx).2.1, (h.2 x hx).2.2⟩⟩)
      (cleanWx_sep hg hcf ht hnm1 htri)
      (fun y hy hc => Finset.disjoint_left.mp hpb.hdisj hc (cleanWx_mem_futureSel ht hy))
      r1
      (fun u hu =>
        ⟨fun hW => hpb.hs_not_fut u hu (cleanWx_mem_futureSel ht hW),
          fun he => hpb.hs_not_fut u hu (he ▸ hQ0_fut),
          fun hf => hpb.hs_not_fut u hu (fut_mem_futureSel hg ht hnm1 hf)⟩)
      hr1_s hr1_none
  refine ⟨qe, F1, hqe, hr1, ⟨hcore, ?_⟩, hP1⟩
  rw [hproc1]
  have hown' : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F.proc :=
    ownedBefore_step_of_mem C hb hpb.hown (fun _ => ⟨.deep, by
      rw [shiftVert_winOffExt_blockOf C r0 (la := rule.la) (k := rule.nodes.length) ht.le, ← h0]
      exact interval_p_leftDeep hg ht hnm1 (by omega)⟩)
  exact ownedBefore_insert C
    (ownedBefore_insert C hown' (Or.inr (own_q hg ht hnm1 (by omega) (htri 1 (by omega)))))
    (Or.inr (own_p hg ht hnm1 (by omega)))

/-- **Automatic `has_L1` Selection (`cleanV10_init_fromFrontier_auto`).**
`has_L1 = true` exactly when the pending `s`-flank `u` of the entry frontier is adjacent to
the first apex `q_1` (the `v10` meaning of `has_L1`); the only geometric input is that such a
flank is not ALSO adjacent to `q_2` (i.e. it is not the merged apex `t_2`). -/
theorem cleanV10_init_fromFrontier_auto {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {F : Frontier M} {P : List DP13}
    (hpb : PreBodyStd C nodeGeom r0 rule t F) (hP : SoundPool13 F P)
    (hD : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card = 4)
    (hdeg2 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 2)).card = 4)
    (htri : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (hq12 : ∀ u, F.sCur = some u →
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 1) u = 1 →
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 2) u ≠ 1) :
    ∃ (has_L1 : Bool) (q_ext1 : ℕ) (F1 : RunFrontier M), q_ext1 ≤ 3 ∧
      F1.rCur.isSome = has_L1 ∧ (F.sCur = none → has_L1 = false) ∧
      CleanV10Inv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 1 F1 ∧
      SoundPool10 F1
        (poolInitRunFromFrontier F.qCur.isSome F.qCur.isSome has_L1 q_ext1 P) := by
  classical
  by_cases hc : ∃ u, F.sCur = some u ∧
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 1) u = 1
  · obtain ⟨u, hu, hd⟩ := hc
    obtain ⟨qe, F1, hqe, hr1, hinv, hP1⟩ :=
      cleanV10_init_fromFrontier hg hcf ht hnm1 hpb hP hD hdeg1 hdeg2 htri (some u)
        (fun u' h => by cases h; exact ⟨hu, hq12 u hu hd⟩)
        (fun h => by cases h)
    exact ⟨true, qe, F1, hqe, by rw [hr1]; rfl,
      (fun hn => by rw [hu] at hn; cases hn), hinv, hP1⟩
  · obtain ⟨qe, F1, hqe, hr1, hinv, hP1⟩ :=
      cleanV10_init_fromFrontier hg hcf ht hnm1 hpb hP hD hdeg1 hdeg2 htri none
        (fun u' h => by cases h)
        (fun _ u hu hd => hc ⟨u, hu, hd⟩)
    exact ⟨false, qe, F1, hqe, by rw [hr1]; rfl, (fun _ => rfl), hinv, hP1⟩

/-- The left apex `qLeft` of an `M1`-out junction frontier (a `.q0` `LeftEndpoint` of block
`b - 2`) is separated from EVERY non-`q0` right endpoint of the current and all later blocks. -/
private lemma qLeft_sep_right {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t ≤ rule.nodes.length) (ht_pos : 0 < t)
    (hl1 : intLen C (cycShift (numIntervals_pos C) r0 (t - 1)) = 1)
    (hnt : ¬ isTriEdge M.X C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t - 1))))
    {q : Plane} (hb2 : 1 < blockOf rule.la t)
    (hbl2 : blockOf rule.la t - 2 < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length)
    (hxL : LeftEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t - 2))
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t - 1))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t - 2]'hbl2) .q0 q)
    {j : Nat} (hj : j < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length)
    (hbj : blockOf rule.la t ≤ j) {kR : EndKind} (hkR : kR ≠ .q0) {y : Plane}
    (hy : RightEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length j)
      (winOffExt C r0 rule.la rule.nodes.length (j + 1))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[j]'hj) kR y) :
    1 < dist q y ∧ dist q y ≠ 1 ∧ q ≠ y := by
  let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
  let i₀ := winBaseIdx C r0 rule.la
  let off := winOffExt C r0 rule.la rule.nodes.length
  let b := blockOf rule.la t
  let r := cycShift (numIntervals_pos C) r0 t
  let iCur := deg3Idx C r
  have hbj' : b ≤ j := hbj
  have hb2' : 1 < b := hb2
  have hj' : j < blocks.length := hj
  have hsh_b : shiftVert C i₀ (off b) = iCur := shiftVert_winOffExt_blockOf C r0 ht
  have hlt2 : b - 2 < b := by omega
  have hxL_idx : LeftEndpoint C i₀ (off (b - 2)) (off (b - 2 + 1)) (blocks[b - 2]'hbl2) .q0 q := by
    rwa [show b - 2 + 1 = b - 1 by omega]
  obtain ⟨i', hi', kL', _, hib', hxL', hmax'⟩ := leftEndpoint_max_rep hg hlt2 (by omega) hxL_idx
  have hi'_ne : i' ≠ b - 1 := by
    intro heq
    have hbm1_lt : b - 1 < blocks.length := by omega
    have hbm1_eq : blockOf rule.la (t - 1) = b - 1 := by
      by_cases h1 : rule.la = 1 <;> simp [b, blockOf, h1]; omega
    have hstep1 : off b = off (b - 1) + 1 := by
      have h1 := winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length)
        (t := t - 1) (by omega)
      rwa [hbm1_eq, show b - 1 + 1 = b by omega, hl1] at h1
    have hxL'' : LeftEndpoint C i₀ (off (b - 1)) (off b) (blocks[b - 1]'hbm1_lt) kL' q := by
      subst heq; rwa [show b - 1 + 1 = b by omega] at hxL'
    cases hk' : kL' with
    | p1 =>
      rw [hk'] at hxL''
      have heq1 := leftEndpoint_p1_eq hxL''
      obtain ⟨heq2, _⟩ := leftEndpoint_q0_eq hxL
      have hpos2 : off (b - 2) + 1 ≤ off (b - 1) := by
        have := ruleWindowGeom_block_len_pos hg hbl2; rwa [show b - 2 + 1 = b - 1 by omega] at this
      have hd1 := (qInt_dists (C.edge_dist_one (shiftVert C i₀ (off (b - 1) - 1)))).2
      rw [shiftVert_next, show off (b - 1) - 1 + 1 = off (b - 1) by omega, ← heq2] at hd1
      rw [show off b - 1 = off (b - 1) by omega] at heq1
      rw [heq1, dist_self] at hd1; norm_num at hd1
    | q0 =>
      rw [hk'] at hxL''
      obtain ⟨_, htr⟩ := leftEndpoint_q0_eq hxL''
      have htr_in := ruleWindowGeom_tri_of_tL hg hbm1_lt htr
      dsimp only at htr_in
      rw [show b - 1 + 1 = b by omega, hsh_b] at htr_in
      have hprev_eq : C.poly.prev iCur = deg3Idx C (cycShift (numIntervals_pos C) r0 (t - 1)) := by
        dsimp only [iCur, r]
        have h1 := intLen_eq_one_next_eq C (cycShift (numIntervals_pos C) r0 (t - 1)) hl1
        rw [cycShift_add, show t - 1 + 1 = t by omega] at h1; rw [← h1, C.poly.prev_next]
      rw [hprev_eq] at htr_in; exact hnt htr_in
    | deep =>
      rw [hk'] at hxL''
      cases hxL'' with
      | pDeep _ h1 h2 _ _ => omega
      | qDeep _ h1 h2 _ _ _ => omega
      | tApex _ _ h1 h2 _ _ _ _ _ => omega
      | intNbTri _ _ _ _ h1 h2 _ _ _ _ _ _ _ _ _ => omega
      | intNbMidNt _ _ _ _ _ h1 h2 _ _ _ _ _ _ _ _ _ _ _ _ => omega
  have hnm : NonModeledPair blocks i' j kL' kR := by
    unfold NonModeledPair
    have hne_adj : j ≠ i' + 1 := by omega
    simp only [hne_adj, ↓reduceIte]
    split_ifs with h3
    · intro h; exact hkR h.2
    · exact ⟨fun hq => hmax' (by omega) hq, fun hq => absurd hq hkR⟩
  exact hcf (by omega) hj hxL' hy hnm

/-- **`v10` Clean-Run Entry after an `M1` Edge (`cleanV10_init_fromM1`), window level.**
From `WinInv2 … em_in t (.m1 Fm)` (the junction right after an `M1` edge) on a clean interval of
length `D ≥ 3` — NO successor-block hypothesis — builds the first clean column:
`CleanV10Inv … t D 1 F1` with
`SoundPool10 F1 (poolInitRunFromM1 in_m1_sel false st1_is_2 q_ext1 qb_ext P)`, `q_ext1 ≤ 3`.

The two `M1`-modeled facts about the shared apex `q_0` and the left apex `qLeft`, which were
explicit hypotheses (`hq0`, `hqL`) of `OuterCleanRun.cleanRunInv_init_fromM1`, are DISCHARGED
here from `WinInv2`, `winInv_qNext_fresh`, `winInv_pNext_fresh` and `WindowChordFree`
(`qLeft_sep_right`). For `in_m1_sel = true` the only input is the external-degree bound
`qb_ext` of `q_0`. -/
theorem cleanV10_init_fromM1 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {Fm : M1OutFrontier M} {P : List DP14} {em_in : Nat}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.m1 Fm))
    (hD : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card = 4)
    (hdeg2 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 2)).card = 4)
    (htri : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (in_m1_sel st1_is_2 : Bool) (qb_ext : ℕ)
    (hqb : in_m1_sel = true →
      (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) \
        {ivP C (cycShift (numIntervals_pos C) r0 t) 0,
          ivP C (cycShift (numIntervals_pos C) r0 t) 1,
          ivQ C (cycShift (numIntervals_pos C) r0 t) 1}).card ≤ qb_ext) :
    ∃ (q_ext1 : ℕ) (F1 : RunFrontier M), q_ext1 ≤ 3 ∧ F1.rCur = none ∧
      CleanV10Inv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 1 F1 ∧
      SoundPool10 F1 (poolInitRunFromM1 in_m1_sel false st1_is_2 q_ext1 qb_ext P) := by
  classical
  have hT := hg.hT_bound t ht hnm1
  have hb := blockOf_lt (nodeGeom := nodeGeom) ht
  have h0 := intVert_zero C (cycShift (numIntervals_pos C) r0 t)
  have hn0 : C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) =
      intVert C (cycShift (numIntervals_pos C) r0 t) 1 := by
    rw [← h0]; exact next_intVert C _ 0
  have htri0 := htri 0 (by omega)
  have htri1 := htri 1 (by omega)
  have ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = true := by
    by_contra hne
    have hf : (nodeGeom (rule.nodes[t]'ht)).t0 = false := by simpa using hne
    exact (hg.hmatch t ht).2.2.2.2.2.2.1 hf hnm1 (h0 ▸ htri0)
  have hP1eq : ivP C (cycShift (numIntervals_pos C) r0 t) 1 =
      C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 t))) := by rw [hn0]
  have hQ0eq : ivQ C (cycShift (numIntervals_pos C) r0 t) 0 =
      qInt (C.poly.v (deg3Idx C (cycShift (numIntervals_pos C) r0 t)))
        (C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 t)))) := by
    rw [hn0, ← h0]
  have hstep := winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) ht
  have hnot : ∀ Fmi, (JuncFrontier.m1 Fm : JuncFrontier M) ≠ .m1In Fmi := fun _ h => nomatch h
  have hdisj : Disjoint Fm.charged
      (futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t)) :=
    hinv.hinv.hch_disj hnot
  have hm := hinv.hinv.hm1 Fm rfl
  have hpN := winInv_pNext_fresh hg hcf ht.le hb hcov hinv.hinv.hown
    (fun _ h => nomatch h)
    (fun Fm' hF => by
      cases hF
      exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.2.1⟩)
    (fun _ h => nomatch h)
  have hqN := winInv_qNext_fresh hg hcf ht.le hb
    (Or.inl (by
      rw [ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht]; exact ht0))
    hcov hinv.hinv.hown
    (fun _ h => nomatch h) (fun _ h => nomatch h)
    (fun Fm' hF => by
      cases hF
      exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1⟩)
    hnot
  have hP1f0 : ivP C (cycShift (numIntervals_pos C) r0 t) 1 ∈
      runFutureSet C (cycShift (numIntervals_pos C) r0 t)
        (intLen C (cycShift (numIntervals_pos C) r0 t)) 0 :=
    ivP_mem_runFutureSet C _ le_rfl (by omega)
  have hQ1f0 : ivQ C (cycShift (numIntervals_pos C) r0 t) 1 ∈
      runFutureSet C (cycShift (numIntervals_pos C) r0 t)
        (intLen C (cycShift (numIntervals_pos C) r0 t)) 0 :=
    ivQ_mem_runFutureSet C _ le_rfl (by omega) htri1
  have hQ0_fut : ivQ C (cycShift (numIntervals_pos C) r0 t) 0 ∈
      futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t) := by
    refine (mem_futureSelSet_iff C _ _ _ _).mpr
      ⟨ivQ_mem_X C _ htri0, _, hb, .q0, le_rfl, ?_⟩
    show RightEndpoint C _ _ _ _ .q0
      (qInt (C.poly.v (intVert C _ 0)) (C.poly.v (intVert C _ 1)))
    rw [intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le 0,
      intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le 1]
    exact RightEndpoint.q0 (by rw [hstep]; omega)
      (Or.inl (by
        rw [ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht]; exact ht0))
  -- separation of `qLeft` from every non-`q0` right endpoint of blocks `≥ b`
  have hqsep : ∀ q, Fm.qLeft = some q →
      ∀ (j : ℕ) (hj : j < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length),
        blockOf rule.la t ≤ j → ∀ (kR : EndKind), kR ≠ .q0 → ∀ (y : Plane),
        RightEndpoint C (winBaseIdx C r0 rule.la)
          (winOffExt C r0 rule.la rule.nodes.length j)
          (winOffExt C r0 rule.la rule.nodes.length (j + 1))
          ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[j]'hj) kR y →
        1 < dist q y ∧ dist q y ≠ 1 ∧ q ≠ y := by
    intro q hq j hj hbj kR hkR y hy
    obtain ⟨hb2, hbl2, hxL⟩ := hm.2.2.2.2.1 q hq
    exact qLeft_sep_right hg hcf ht.le hm.1 hm.2.1 hm.2.2.1 hb2 hbl2 hxL hj hbj hkR hy
  have hq0 : ivQ C (cycShift (numIntervals_pos C) r0 t) 0 ∉ Fm.proc ∧
      ivQ C (cycShift (numIntervals_pos C) r0 t) 0 ∉ Fm.charged ∧
      ∀ x ∈ Fm.proc, dist x (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) = 1 →
        x = Fm.pCur ∨ Fm.qLeft = some x := by
    refine ⟨?_, fun hc => Finset.disjoint_left.mp hdisj hc hQ0_fut, ?_⟩
    · rw [hQ0eq]; exact hqN.1
    · rw [hQ0eq]
      intro x hx hd
      rcases hqN.2.2 rfl x hx hd with h | ⟨Fm', hEq, hx'⟩
      · left; rw [h]; exact hcov.1.hpCur.symm
      · cases hEq; exact Or.inr hx'
  obtain ⟨qe, F1, hqe, hproc1, hr1, hcore, hP1⟩ :=
    cleanV10Core_init_fromM1 C (cycShift (numIntervals_pos C) r0 t) hT
      (cleanWx C nodeGeom r0 rule t)
      (by rw [h0]; exact hcov.1) hP hD
      (by
        show (unitNbs M.X (C.poly.v (intVert C _ 0))).card = 3
        rw [h0]; exact deg3Idx_deg C _)
      hdeg1 hdeg2 htri
      ⟨(by rw [hP1eq]; exact hpN.1),
        (fun hc => Finset.disjoint_left.mp hdisj hc (fut_mem_futureSel hg ht hnm1 hP1f0)),
        (by rw [hP1eq, hcov.1.hpCur]; exact hpN.2.2)⟩
      hq0
      (fun j hj2 hjD => by
        have h := winInv_deep_dist_gt_one hg hcf ht hnm1 hcov hinv.hinv hnot (C.mem_X _)
          (interval_p_rightDeep hg ht hnm1 hj2 hjD)
        exact ⟨h.1, fun x hx => ⟨(h.2 x hx).2.1, (h.2 x hx).2.2⟩⟩)
      (fun j hj1 hjD => by
        have h := winInv_deep_dist_gt_one hg hcf ht hnm1 hcov hinv.hinv hnot
          (ivQ_mem_X C _ (htri j hjD)) (interval_q_rightDeep hg ht hnm1 hj1 hjD (htri j hjD))
        exact ⟨h.1, fun x hx => ⟨(h.2 x hx).2.1, (h.2 x hx).2.2⟩⟩)
      (fun q hq => by
        refine ⟨?_, fun hW => ?_, fun hf => ?_, ?_, ?_⟩
        · rw [hQ0eq]; exact hqN.2.1 Fm rfl q hq
        · obtain ⟨hnext, hqe⟩ := mem_cleanWx_iff.mp hW
          exact (hqsep q hq _ hnext (Nat.le_succ _) .p1 (by intro h; cases h) _
            (next_p1 ht hnext)).2.2 hqe
        · obtain ⟨kR, hkR, hR⟩ := fut_rightEndpoint hg ht hnm1 hf
          exact (hqsep q hq _ hb le_rfl kR hkR _ hR).2.2 rfl
        · obtain ⟨kR, hkR, hR⟩ := fut_rightEndpoint hg ht hnm1 hP1f0
          rw [dist_comm]; exact (hqsep q hq _ hb le_rfl kR hkR _ hR).2.1
        · obtain ⟨kR, hkR, hR⟩ := fut_rightEndpoint hg ht hnm1 hQ1f0
          rw [dist_comm]; exact (hqsep q hq _ hb le_rfl kR hkR _ hR).2.1)
      (cleanWx_sep hg hcf ht hnm1 htri)
      (fun y hy hc => Finset.disjoint_left.mp hdisj hc (cleanWx_mem_futureSel ht hy))
      in_m1_sel st1_is_2 qb_ext hqb
  refine ⟨qe, F1, hqe, hr1, ⟨hcore, ?_⟩, hP1⟩
  rw [hproc1]
  have hown' : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) Fm.proc :=
    ownedBefore_step_of_mem C hb hinv.hinv.hown (fun _ => ⟨.deep, by
      rw [shiftVert_winOffExt_blockOf C r0 (la := rule.la) (k := rule.nodes.length) ht.le, ← h0]
      exact interval_p_leftDeep hg ht hnm1 (by omega)⟩)
  exact ownedBefore_insert C
    (ownedBefore_insert C
      (ownedBefore_insert C hown' (Or.inr (own_q hg ht hnm1 (j := 0) (by omega) htri0)))
      (Or.inr (own_q hg ht hnm1 (by omega) (htri 1 (by omega)))))
    (Or.inr (own_p hg ht hnm1 (by omega)))

/-! ## Section 6: Clean Strips of Length `D = 2` (Two Plain Boundary Steps) -/

/-- Exact pure-kernel DP pool transition of a clean interval of length `D = 2` from a standard
junction: `_prep_non_m1` (`t0 = true`), then two `stepPlain` edges (`ext = 0`, triangular; the
first one merges the incoming apex iff `tL_in`). -/
def poolCleanD2 (tL_in is_first : Bool) (em_in : Nat) (P : List DP13) : List DP13 :=
  DPEval.poolStepPlain13 0 true true false
    (DPEval.poolStepPlain13 0 true tL_in tL_in (poolPrepNonM1 tL_in true is_first em_in P))

/-- **`D = 2` Body (`cleanV10_D2_body`).** From a prepared standard frontier (`PreBodyStd`,
`sCur = none`) on a clean interval of length `2`: two plain steps `p_0 → p_1 → p_2` with the
`preSwap` set `Sw = unitNbs M.X p_2 ∩ charged` at the end junction (NO successor-block
hypothesis), then `winInv2_finish_nonM1_std`. The intermediate pool `P1` is any pool that is
sound whenever the first-step pool is (used to replay the `keep_s` pool of `em_in = 1`). -/
theorem cleanV10_D2_body {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {F : Frontier M} {P0 P1 : List DP13} {qa : Bool} {em_out : Nat}
    (hpb : PreBodyStd C nodeGeom r0 rule t F) (hP : SoundPool13 F P0)
    (hs : F.sCur = none) (hqa : F.qCur.isSome = qa)
    (hP1 : ∀ F1 : Frontier M,
      SoundPool13 F1 (DPEval.poolStepPlain13 0 true qa qa P0) → SoundPool13 F1 P1)
    (hem2 : em_out ≠ 2)
    (hD : intLen C (cycShift (numIntervals_pos C) r0 t) = 2)
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card = 4)
    (htri : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j)) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F') ∧
      SoundJuncPool (.std F') (.std (DPEval.poolStepPlain13 0 true true false P1)) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') := by
  classical
  have hT := hg.hT_bound t ht hnm1
  have hb := blockOf_lt (nodeGeom := nodeGeom) ht
  have h0 := intVert_zero C (cycShift (numIntervals_pos C) r0 t)
  have hn0 : C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) = intVert C (cycShift (numIntervals_pos C) r0 t) 1 := by
    rw [← h0]; exact next_intVert C _ 0
  have hn1 : C.poly.next (intVert C (cycShift (numIntervals_pos C) r0 t) 1) = intVert C (cycShift (numIntervals_pos C) r0 t) 2 := next_intVert C _ 1
  have htri0 := htri 0 (by omega)
  have htri1 := htri 1 (by omega)
  have htri0' : isTriEdge M.X C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) := by rw [← h0]; exact htri0
  have ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = true := by
    by_contra hne
    have hf : (nodeGeom (rule.nodes[t]'ht)).t0 = false := by simpa using hne
    exact (hg.hmatch t ht).2.2.2.2.2.2.1 hf hnm1 htri0'
  have hP1eq : ivP C (cycShift (numIntervals_pos C) r0 t) 1 = C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 t))) := by rw [hn0]
  have hQ0eq : ivQ C (cycShift (numIntervals_pos C) r0 t) 0 =
      qInt (C.poly.v (deg3Idx C (cycShift (numIntervals_pos C) r0 t))) (C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 t)))) := by
    rw [hn0, ← h0]
  have hP2eq : C.poly.v (C.poly.next (intVert C (cycShift (numIntervals_pos C) r0 t) 1)) = ivP C (cycShift (numIntervals_pos C) r0 t) 2 := congrArg C.poly.v hn1
  have hQ1eq : qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) 1)) (C.poly.v (C.poly.next (intVert C (cycShift (numIntervals_pos C) r0 t) 1))) =
      ivQ C (cycShift (numIntervals_pos C) r0 t) 1 :=
    congrArg (fun i => qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) 1)) (C.poly.v i)) hn1
  have hstep := winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) ht
  have hQ0_fut : ivQ C (cycShift (numIntervals_pos C) r0 t) 0 ∈
      futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t) := by
    refine (mem_futureSelSet_iff C _ _ _ _).mpr
      ⟨ivQ_mem_X C _ htri0, _, hb, .q0, le_rfl, ?_⟩
    show RightEndpoint C _ _ _ _ .q0
      (qInt (C.poly.v (intVert C _ 0)) (C.poly.v (intVert C _ 1)))
    rw [intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le 0,
      intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le 1]
    exact RightEndpoint.q0 (by rw [hstep]; omega)
      (Or.inl (by
        rw [ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht]; exact ht0))
  have hnc : ∀ y, y ∈ futureSelSet C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t) → y ∉ F.charged :=
    fun y hy hc => Finset.disjoint_left.mp hpb.hdisj hc hy
  have hfutP2 : ivP C (cycShift (numIntervals_pos C) r0 t) 2 ∈ runFutureSet C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t)) 0 :=
    ivP_mem_runFutureSet C _ (by omega) (by omega)
  have hfutQ1 : ivQ C (cycShift (numIntervals_pos C) r0 t) 1 ∈ runFutureSet C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t)) 0 :=
    ivQ_mem_runFutureSet C _ le_rfl (by omega) htri1
  have hP2c : ivP C (cycShift (numIntervals_pos C) r0 t) 2 ∉ F.charged := hnc _ (fut_mem_futureSel hg ht hnm1 hfutP2)
  have hQ1c : ivQ C (cycShift (numIntervals_pos C) r0 t) 1 ∉ F.charged := hnc _ (fut_mem_futureSel hg ht hnm1 hfutQ1)
  have hQ0c : ivQ C (cycShift (numIntervals_pos C) r0 t) 0 ∉ F.charged := hnc _ hQ0_fut
  have hdP2 := hpb.hdeep hb (C.mem_X _)
    (interval_p_rightDeep hg ht hnm1 (j := 2) le_rfl (by omega))
  have hdQ1 := hpb.hdeep hb (ivQ_mem_X C _ htri1)
    (interval_q_rightDeep hg ht hnm1 (j := 1) le_rfl (by omega) htri1)
  have hnb1 : unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1) =
      {ivP C (cycShift (numIntervals_pos C) r0 t) 0, ivP C (cycShift (numIntervals_pos C) r0 t) 2, ivQ C (cycShift (numIntervals_pos C) r0 t) 0, ivQ C (cycShift (numIntervals_pos C) r0 t) 1} :=
    nb_deg4 C (cycShift (numIntervals_pos C) r0 t) 0 hdeg1 htri0 htri1
  have hQ01 : ivQ C (cycShift (numIntervals_pos C) r0 t) 0 ≠ ivQ C (cycShift (numIntervals_pos C) r0 t) 1 := by
    have h := (deg4_tri_tri_unitNbs C (intVert C (cycShift (numIntervals_pos C) r0 t) (0 + 1)) hdeg1
      (by rw [prev_intVert_succ]; exact htri0) htri1).1
    rw [prev_intVert_succ, next_intVert] at h
    exact h
  have hpc0 : F.pCur = ivP C (cycShift (numIntervals_pos C) r0 t) 0 := by
    rw [hpb.hcov.hpCur]
    show _ = C.poly.v (intVert C _ 0)
    rw [h0]
  have hqn_of : qa = false → F.qCur = none := fun hf =>
    Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp (hqa.trans hf))
  -- First plain step: `p_0 → p_1`.
  have hmerge_spec : qa = true →
      true = true ∧ isTriEdge M.X C (C.poly.prev (deg3Idx C (cycShift (numIntervals_pos C) r0 t))) ∧
        (unitNbs M.X (C.poly.v (deg3Idx C (cycShift (numIntervals_pos C) r0 t)))).card = 3 ∧
        F.qCur = some (qInt (C.poly.v (C.poly.prev (deg3Idx C (cycShift (numIntervals_pos C) r0 t)))) (C.poly.v (deg3Idx C (cycShift (numIntervals_pos C) r0 t)))) := by
    intro hq
    obtain ⟨q, hq'⟩ := Option.isSome_iff_exists.mp (hqa.trans hq)
    obtain ⟨htri_in, hqe⟩ := hpb.hcov.hq_tri q hq'
    exact ⟨rfl, htri_in, deg3Idx_deg C _, by rw [hq', hqe]⟩
  have hpN_ext : (unitNbs M.X (C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 t)))) ∩
      (F.charged \ (∅ : Finset Plane))).card ≤ 0 := by
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v hv
    obtain ⟨hnb, hsd⟩ := Finset.mem_inter.mp hv
    have hvc := (Finset.mem_sdiff.mp hsd).1
    rw [← hP1eq, hnb1] at hnb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
    rcases hnb with rfl | rfl | rfl | rfl
    · rw [← hpc0] at hvc; exact F.hp_not_ch hvc
    · exact hP2c hvc
    · exact hQ0c hvc
    · exact hQ1c hvc
  have hqOld_ne : ∀ q, F.qCur = some q → q ≠ C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 t))) := by
    intro q hq heq
    have hqe := (hpb.hcov.hq_tri q hq).2
    rw [heq] at hqe
    have hd := (qInt_dists (C.edge_dist_one (C.poly.prev (deg3Idx C (cycShift (numIntervals_pos C) r0 t))))).1
    rw [C.poly.next_prev, ← hqe] at hd
    exact dist_prev_next_ne_one C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) hd
  have hqOld_dist : qa = false → ∀ q, F.qCur = some q →
      dist (C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 t)))) q ≠ 1 := by
    intro hf q hq
    rw [hqn_of hf] at hq; cases hq
  have hqN_free : true = true →
      let qN := qInt (C.poly.v (deg3Idx C (cycShift (numIntervals_pos C) r0 t))) (C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 t))))
      qN ∉ F.proc ∧ qN ≠ C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 t))) ∧ qN ≠ F.pCur ∧
      (qa = false → qN ∉ F.charged ∧ (∀ q, F.qCur = some q → qN ≠ q) ∧
        (∀ x ∈ F.proc, dist x qN = 1 → x = F.pCur)) := by
    intro _
    have hto := deg3_unitNbs_of_tri_out C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) (deg3Idx_deg C _) htri0'
    have hqf := hpb.hqNext_fr ht ht0
    refine ⟨hqf.1, hto.2.2.1, by rw [hpb.hcov.hpCur]; exact hto.2.1, fun hf => ?_⟩
    have hqn := hqn_of hf
    exact ⟨(hqf.2 hqn).1, (fun _ hq => by rw [hqn] at hq; cases hq), (hqf.2 hqn).2⟩
  have hpCur_cov : unitNbs M.X F.pCur ⊆
      insert (C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 t))))
        (insOpt (if true then some (qInt (C.poly.v (deg3Idx C (cycShift (numIntervals_pos C) r0 t)))
            (C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 t))))) else none)
          (insert F.pCur (F.charged ∪ F.deferred))) := by
    intro v hv
    rw [hpb.hcov.hpCur,
      (deg3_unitNbs_of_tri_out C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) (deg3Idx_deg C _) htri0').2.2.2.2] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ hpb.hcov.hpPrev_ch)))
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  obtain ⟨F1, h1p, h1ch, h1pc, h1q, h1s, -, hFcov1, hPool1⟩ :=
    outer_stepPlain_preSet_cov C hpb.hcov hs hP ∅ (Finset.empty_subset _) (Finset.empty_subset _)
      0 true qa qa hqa (fun _ => htri0') hmerge_spec
      hpb.hpNext_fr.1 hpb.hpNext_fr.2.1 hpb.hpNext_fr.2.2
      hpN_ext hqOld_ne hqOld_dist hqN_free hpCur_cov
  have h1pc' : F1.pCur = ivP C (cycShift (numIntervals_pos C) r0 t) 1 := h1pc.trans hP1eq.symm
  have h1q' : F1.qCur = some (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) := by
    simp only [↓reduceIte] at h1q; rw [h1q, hQ0eq]
  have h1ch' : ∀ v ∈ F1.charged, v = F.pCur ∨ v ∈ F.charged := by
    intro v hv
    rw [h1ch, Finset.mem_insert] at hv
    rcases hv with h | hv
    · exact Or.inl h
    · right
      by_cases hq : qa = true
      · simp only [hq, ↓reduceIte] at hv; exact (Finset.mem_sdiff.mp hv).1
      · have hqf : qa = false := by simpa using hq
        simp only [hqf, Bool.false_eq_true, ↓reduceIte, hqn_of hqf] at hv
        exact (Finset.mem_sdiff.mp hv).1
  have h1ch_p0 : ivP C (cycShift (numIntervals_pos C) r0 t) 0 ∈ F1.charged := by
    rw [← hpc0, h1ch]; exact Finset.mem_insert_self _ _
  have hFcov1' : FrontierCov C F1 (intVert C (cycShift (numIntervals_pos C) r0 t) 1) := by rw [← hn0]; exact hFcov1
  have hQ1_not_ch1 : ivQ C (cycShift (numIntervals_pos C) r0 t) 1 ∉ F1.charged := by
    intro h
    rcases h1ch' _ h with h | h
    · exact (pq_right C _ hT (j₁ := 0) (j₂ := 1) le_rfl (by omega)).2 (hpc0.symm.trans h.symm)
    · exact hQ1c h
  -- Second plain step: `p_1 → p_2` with the `preSwap` set at the end junction.
  have hpN2_not_proc : C.poly.v (C.poly.next (intVert C (cycShift (numIntervals_pos C) r0 t) 1)) ∉ F1.proc := by
    rw [hP2eq, h1p, Finset.mem_insert]
    rintro (h | h)
    · exact ivP_ne C _ (j₁ := 1) (j₂ := 2) (by omega) (by omega) (hP1eq.trans h.symm)
    · exact (hdP2.2 _ h).2.2 rfl
  have hpN2_not_ch : C.poly.v (C.poly.next (intVert C (cycShift (numIntervals_pos C) r0 t) 1)) ∉ F1.charged := by
    rw [hP2eq]
    intro h
    rcases h1ch' _ h with h | h
    · exact ivP_ne C _ (j₁ := 0) (j₂ := 2) (by omega) (by omega) (hpc0.symm.trans h.symm)
    · exact hP2c h
  have hpN2_only : ∀ x ∈ F1.proc,
      dist x (C.poly.v (C.poly.next (intVert C (cycShift (numIntervals_pos C) r0 t) 1))) = 1 → x = F1.pCur := by
    intro x hx hd
    rw [hP2eq] at hd
    rw [h1p, Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact h1pc.symm
    · exact absurd hd (hdP2.2 x hx).2.1
  have hpN2_ext : (unitNbs M.X (C.poly.v (C.poly.next (intVert C (cycShift (numIntervals_pos C) r0 t) 1))) ∩
      (F1.charged \ (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 2) ∩ F1.charged))).card ≤ 0 := by
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v hv
    obtain ⟨hnb, hsd⟩ := Finset.mem_inter.mp hv
    rw [hP2eq] at hnb
    exact (Finset.mem_sdiff.mp hsd).2 (Finset.mem_inter.mpr ⟨hnb, (Finset.mem_sdiff.mp hsd).1⟩)
  have hqOld2_ne : ∀ q, F1.qCur = some q → q ≠ C.poly.v (C.poly.next (intVert C (cycShift (numIntervals_pos C) r0 t) 1)) := by
    intro q hq
    rw [h1q', Option.some.injEq] at hq; subst hq
    rw [hP2eq]; exact (pq_left C _ hT (j₁ := 0) (j₂ := 2) le_rfl (by omega)).2
  have hqOld2_dist : ∀ q, F1.qCur = some q →
      dist (C.poly.v (C.poly.next (intVert C (cycShift (numIntervals_pos C) r0 t) 1))) q ≠ 1 := by
    intro q hq
    rw [h1q', Option.some.injEq] at hq; subst hq
    rw [hP2eq, dist_comm]; exact (pq_left C _ hT (j₁ := 0) (j₂ := 2) le_rfl (by omega)).1
  have hkey : ivQ C (cycShift (numIntervals_pos C) r0 t) 1 ∉ F1.proc ∧ ivQ C (cycShift (numIntervals_pos C) r0 t) 1 ≠ ivP C (cycShift (numIntervals_pos C) r0 t) 2 ∧ ivQ C (cycShift (numIntervals_pos C) r0 t) 1 ≠ F1.pCur ∧
      (false = false → ivQ C (cycShift (numIntervals_pos C) r0 t) 1 ∉ F1.charged ∧ (∀ q, F1.qCur = some q → ivQ C (cycShift (numIntervals_pos C) r0 t) 1 ≠ q) ∧
        (∀ x ∈ F1.proc, dist x (ivQ C (cycShift (numIntervals_pos C) r0 t) 1) = 1 → x = F1.pCur)) := by
    refine ⟨?_, (ivQ_ne_base C _ 1).2, by rw [h1pc']; exact (ivQ_ne_base C _ 1).1,
      fun _ => ⟨hQ1_not_ch1, ?_, ?_⟩⟩
    · rw [h1p, Finset.mem_insert]
      rintro (h | h)
      · exact (ivQ_ne_base C _ 1).1 (h.trans hP1eq.symm)
      · exact (hdQ1.2 _ h).2.2 rfl
    · intro q hq
      rw [h1q', Option.some.injEq] at hq; subst hq
      exact hQ01.symm
    · intro x hx hd
      rw [h1p, Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact h1pc.symm
      · exact absurd hd (hdQ1.2 x hx).2.1
  have hqN2_free : true = true →
      let qN := qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) 1)) (C.poly.v (C.poly.next (intVert C (cycShift (numIntervals_pos C) r0 t) 1)))
      qN ∉ F1.proc ∧ qN ≠ C.poly.v (C.poly.next (intVert C (cycShift (numIntervals_pos C) r0 t) 1)) ∧ qN ≠ F1.pCur ∧
      (false = false → qN ∉ F1.charged ∧ (∀ q, F1.qCur = some q → qN ≠ q) ∧
        (∀ x ∈ F1.proc, dist x qN = 1 → x = F1.pCur)) := by
    intro _
    rw [hn1]
    exact hkey
  have hpCur2_cov : unitNbs M.X F1.pCur ⊆
      insert (C.poly.v (C.poly.next (intVert C (cycShift (numIntervals_pos C) r0 t) 1)))
        (insOpt (if true then some (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) 1))
            (C.poly.v (C.poly.next (intVert C (cycShift (numIntervals_pos C) r0 t) 1)))) else none)
          (insert F1.pCur (F1.charged ∪ F1.deferred))) := by
    intro v hv
    rw [h1pc', hnb1] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ h1ch_p0)))
    · rw [hP2eq]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ ((mem_deferred_iff F1 _).mpr (Or.inr (Or.inl h1q'))))))
    · rw [hQ1eq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  obtain ⟨F2, h2p, h2ch, h2pc, h2q, h2s, h2pre, hFcov2, hPool2⟩ :=
    outer_stepPlain_preSet_cov C hFcov1' h1s (hP1 F1 hPool1)
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 2) ∩ F1.charged) Finset.inter_subset_right
      (by rw [hP2eq]; exact Finset.inter_subset_left)
      0 true true false (by rw [h1q']; rfl) (fun _ => htri1) (fun h => by cases h)
      hpN2_not_proc hpN2_not_ch hpN2_only hpN2_ext hqOld2_ne (fun _ => hqOld2_dist)
      hqN2_free hpCur2_cov
  have h2q' : F2.qCur = some (ivQ C (cycShift (numIntervals_pos C) r0 t) 1) := by
    simp only [↓reduceIte] at h2q; rw [h2q, hQ1eq]
  -- Finish at the end junction.
  have hlast : intVert C (cycShift (numIntervals_pos C) r0 t) 2 = deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)) := by
    have h := intVert_last C (cycShift (numIntervals_pos C) r0 t)
    rw [hD] at h
    rw [h, cycShift_succ']
  have htriE : isTriEdge M.X C (C.poly.prev (intVert C (cycShift (numIntervals_pos C) r0 t) 2)) := by
    show isTriEdge M.X C (C.poly.prev (intVert C _ (1 + 1)))
    rw [prev_intVert_succ]; exact htri1
  have htL : (nodeGeom (rule.nodes[t]'ht)).tL = true := by
    by_contra hne
    have hf : (nodeGeom (rule.nodes[t]'ht)).tL = false := by simpa using hne
    refine (hg.hmatch t ht).2.2.2.2.2.2.2.2 hf hnm1 ?_
    rw [← cycShift_succ', ← hlast]; exact htriE
  have hown' : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F.proc :=
    ownedBefore_step_of_mem C hb hpb.hown (fun _ => ⟨.deep, by
      rw [shiftVert_winOffExt_blockOf C r0 (la := rule.la) (k := rule.nodes.length) ht.le, ← h0]
      exact interval_p_leftDeep hg ht hnm1
        (show 0 + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) by omega)⟩)
  have hown2 : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F2.proc := by
    rw [h2p, h1p, blockOf_succ]
    refine ownedBefore_insert C (ownedBefore_insert C hown' (Or.inr ?_)) (Or.inl ?_)
    · refine ⟨blockOf rule.la t, Nat.lt_succ_self _, blockOf_lt ht, .p1, ?_⟩
      rw [← hP1eq, show ivP C (cycShift (numIntervals_pos C) r0 t) 1 = ivP C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t) - 1) from by rw [hD]]
      exact interval_p_leftP1 ht
    · rw [hn1, winOffExt_blockOf_succ C r0 ht, hD,
        ← intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le 2]
  have hFcov2' : FrontierCov C F2 (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) := by
    rw [← hlast, ← hn1]; exact hFcov2
  have hpre_sub : F2.preSet ⊆ unitNbs M.X F2.pCur \ (F2.charged ∪ F2.deferred) := by
    intro v hv
    rw [h2pre] at hv
    obtain ⟨hnb, hch⟩ := Finset.mem_inter.mp hv
    refine Finset.mem_sdiff.mpr ⟨by rw [h2pc, hP2eq]; exact hnb, ?_⟩
    rw [Finset.mem_union]
    rintro (hc | hd)
    · rw [h2ch, Finset.mem_insert] at hc
      rcases hc with rfl | hc
      · exact F1.hp_not_ch hch
      · simp only [Bool.false_eq_true, ↓reduceIte, h1q', Finset.mem_insert] at hc
        rcases hc with rfl | hc
        · exact (F1.hq_sub _ h1q').2.2 hch
        · exact (Finset.mem_sdiff.mp hc).2 hv
    · rcases (mem_deferred_iff F2 v).mp hd with rfl | hq | hs'
      · rw [h2pc] at hch; exact hpN2_not_ch hch
      · rw [h2q', Option.some.injEq] at hq; subst hq; exact hQ1_not_ch1 hch
      · rw [h2s] at hs'; cases hs'
  have hpre_disj : Disjoint F2.preSet
      (futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1))) := by
    rw [h2pre, blockOf_succ, Finset.disjoint_left]
    intro v hv hf
    obtain ⟨hnb, hch⟩ := Finset.mem_inter.mp hv
    have hf' := futureSelSet_anti C _ _ _ (Nat.le_succ (blockOf rule.la t)) hf
    rcases h1ch' v hch with h | h
    · rw [h, hpc0] at hnb
      exact (pp_sep C (cycShift (numIntervals_pos C) r0 t) (j₁ := 0) (j₂ := 2) le_rfl
        (by omega)).1 (by rw [dist_comm]; exact (Finset.mem_filter.mp hnb).2)
    · exact hnc v hf' h
  exact winInv2_finish_nonM1_std hg hcf ht hnm1 (tL_out := true) htL.symm hem2
    (fun _ => h2s) hown2 hFcov2' (by rw [h2q']; rfl)
    (fun u hu => by rw [h2s] at hu; cases hu) hpre_sub hpre_disj hPool2

/-- **Clean Strip of Length `D = 2` on `WinInv2` (`cleanV10_D2_winInv2_step`).**
For a non-`M1` interval `t` of length `2` whose interior vertex `p_1` has degree `4` and whose
two edges are triangular, entered from a standard junction frontier with EVERY entry mode
`em_in` (including a pending `s`-flank, `em_in = 1`) and with NO successor-block hypothesis:
`WinInv2 … em_in t (.std Fs) → WinInv2 … em_out (t + 1) (.std F')` (`em_out ≠ 2`) with
`SoundJuncPool (.std F') (.std (poolCleanD2 tL_in (t == 0) em_in P))`.

For `em_in = 1`, `t > 0` the Python pool is `stepPlain` WITHOUT `closeS`; `sCur` is closed
geometrically on a sound singleton and `stepPlain_closeS` shows the pool is unaffected. -/
theorem cleanV10_D2_winInv2_step {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {Fs : Frontier M} {P : List DP13} {tL_in : Bool} {em_in em_out : Nat}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in (.std Fs))
    (hP : SoundPool13 Fs P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.std Fs))
    (hem2 : em_out ≠ 2)
    (hD : intLen C (cycShift (numIntervals_pos C) r0 t) = 2)
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card = 4)
    (htri : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j)) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F') ∧
      SoundJuncPool (.std F') (.std (poolCleanD2 tL_in (t == 0) em_in P)) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') := by
  classical
  have ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = true := by
    by_contra hne
    have hf : (nodeGeom (rule.nodes[t]'ht)).t0 = false := by simpa using hne
    exact (hg.hmatch t ht).2.2.2.2.2.2.1 hf hnm1
      (intVert_zero C (cycShift (numIntervals_pos C) r0 t) ▸ htri 0 (by omega))
  by_cases hkeep : em_in = 1 ∧ t ≠ 0
  · -- `keep_s`: `_prep_non_m1` is the identity; replay on a sound singleton.
    obtain ⟨hem, ht0'⟩ := hkeep
    have hf : (t == 0) = false := by simpa using ht0'
    obtain ⟨d, hd_mem, hd_snd⟩ := hP
    have hPd : SoundPool13 Fs [d] := ⟨d, List.mem_singleton_self d, hd_snd⟩
    obtain ⟨F0, -, -, -, h4, h5, h6, h7⟩ :=
      preBodyStd_of_winInv_std hg hcf ht hnm1 (t0_cur := true) (is_first := false) (em_in := 0)
        ht0.symm hf.symm hcov hPd hinv.hinv
    have hs0 : F0.sCur = none := h4 (by simp)
    have hprep : poolPrepNonM1 tL_in true (t == 0) em_in P = P := by
      simp [poolPrepNonM1, hf, hem]
    unfold poolCleanD2
    rw [hprep]
    refine cleanV10_D2_body hg hcf ht hnm1 h7 h6 hs0 h5 ?_ hem2 hD hdeg1 htri
    intro F1 hp
    have hpool : DPEval.poolStepPlain13 0 true tL_in tL_in (poolPrepNonM1 tL_in true false 0 [d]) =
        [d.stepPlain 0 true tL_in tL_in] := by
      have h1 : poolPrepNonM1 tL_in true false 0 [d] = [d.closeS] := by
        simp [poolPrepNonM1, DPEval.poolCloseS13, paretoMap_singleton]
      rw [h1]; unfold DPEval.poolStepPlain13; rw [paretoMap_singleton, stepPlain_closeS]
    rw [hpool] at hp
    obtain ⟨y, hy, hys⟩ := hp
    rw [List.mem_singleton] at hy
    have hd' : SoundDP13 F1 (d.stepPlain 0 true tL_in tL_in) := hy ▸ hys
    exact soundPool_paretoMap (leB := DP13.leBool) (SA := fun x => x = d)
      (SB := SoundDP13 F1) (fun _ _ hle hsd => SoundDP13.mono_leBool hle hsd)
      (fun x hx => by have hx' : x = d := hx; rw [hx']; exact hd') ⟨d, hd_mem, rfl⟩
  · have hem_in : em_in ≠ 1 ∨ t = 0 := by
      by_cases h : em_in = 1
      · exact Or.inr (by by_contra h0; exact hkeep ⟨h, h0⟩)
      · exact Or.inl h
    obtain ⟨F0, -, -, -, hs_em, hs_t0, hq_some, hP0, hpb⟩ :=
      winInv2_prep_nonM1_std hg hcf ht hnm1 (t0_cur := true) (is_first := (t == 0)) ht0.symm rfl
        hcov hP hinv
    exact cleanV10_D2_body hg hcf ht hnm1 hpb hP0 (hem_in.elim hs_em hs_t0) hq_some
      (fun _ h => h) hem2 hD hdeg1 htri

/-! ## Section 7: Unified `WinInv2 → WinInv2` Clean-Strip Executors (Sweep Containment) -/

/-- **Sweep containment (`CleanSweepOK`).** The certificate pool `P_out` dominates
(`DPEval.poolLeBool DP13.leBool`) the exit pool of EVERY admissible `v10` clean-run trajectory of
an interval of length `D`: left-flank bit `has_L1` (only if `allowL`), first-column extension
`q1 ≤ 3`, interior extensions `qs` (`qs.length + 3 = D`, entries `≤ 3`). `init has_L1 q1` is the
first-column pool, `exit has_L_M Q` the extraction at the last column (`has_L_M` is the left
flank still pending there, i.e. `has_L1 ∧ D = 3`). -/
def CleanSweepOK (D : ℕ) (allowL : Bool) (init : Bool → ℕ → List DP10)
    (exit : Bool → List DP10 → List DP13) (P_out : List DP13) : Prop :=
  ∀ (has_L1 : Bool) (q1 : ℕ) (qs : List ℕ), (has_L1 = true → allowL = true) → q1 ≤ 3 →
    qs.length + 3 = D → (∀ q ∈ qs, q ≤ 3) →
    DPEval.poolLeBool DP13.leBool P_out
      (exit (has_L1 && decide (qs.length = 0)) (poolV10Cols has_L1 qs (init has_L1 q1))) = true

/-- The admissible column extensions `q_ext ∈ {0, 1, 2, 3}`. -/
def colExts : List ℕ := [0, 1, 2, 3]

/-- All extension trajectories of a given length. -/
def colTrajs : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => (colTrajs n).flatMap fun l => colExts.map fun q => q :: l

lemma mem_colExts {q : ℕ} (h : q ≤ 3) : q ∈ colExts := by
  unfold colExts
  interval_cases q <;> simp

lemma mem_colTrajs : ∀ (qs : List ℕ), (∀ q ∈ qs, q ≤ 3) → qs ∈ colTrajs qs.length
  | [], _ => by simp [colTrajs]
  | q :: l, h => by
    simp only [List.length_cons, colTrajs, List.mem_flatMap, List.mem_map]
    exact ⟨l, mem_colTrajs l (fun x hx => h x (List.mem_cons_of_mem _ hx)), q,
      mem_colExts (h q (by simp)), rfl⟩

/-- **Pure-kernel (Boolean) sweep-containment check.** -/
def cleanSweepCheck (D : ℕ) (allowL : Bool) (init : Bool → ℕ → List DP10)
    (exit : Bool → List DP10 → List DP13) (P_out : List DP13) : Bool :=
  [false, true].all fun l =>
    (l && !allowL) ||
      colExts.all fun q1 =>
        (colTrajs (D - 3)).all fun qs =>
          DPEval.poolLeBool DP13.leBool P_out
            (exit (l && decide (qs.length = 0)) (poolV10Cols l qs (init l q1)))

/-- The Boolean check implies sweep containment. -/
theorem cleanSweepOK_of_check {D : ℕ} {allowL : Bool} {init : Bool → ℕ → List DP10}
    {exit : Bool → List DP10 → List DP13} {P_out : List DP13}
    (hchk : cleanSweepCheck D allowL init exit P_out = true) :
    CleanSweepOK D allowL init exit P_out := by
  intro has_L1 q1 qs hallow hq1 hlen hqs
  have hD3 : D - 3 = qs.length := by omega
  unfold cleanSweepCheck at hchk
  have h1 := List.all_eq_true.mp hchk has_L1 (by cases has_L1 <;> simp)
  rw [Bool.or_eq_true] at h1
  rcases h1 with h1 | h1
  · rw [Bool.and_eq_true] at h1
    have h2 := hallow h1.1
    rw [h2] at h1
    exact absurd h1.2 (by simp)
  · have h2 := List.all_eq_true.mp h1 q1 (mem_colExts hq1)
    exact List.all_eq_true.mp h2 qs (by rw [hD3]; exact mem_colTrajs qs hqs)

/-- **First clean column from a standard junction (`cleanV10_firstCol_std`).**
`_prep_non_m1` + `initRunFromFrontier` for EVERY entry mode `em_in`: a pending `s`-flank
(`em_in = 1`, `t > 0`) adjacent to `q_1` becomes the left flank (`has_L1 = true`). The only
geometric input (`hq12`, needed for `em_in = 1` only) is that `q_1` and `q_2` have no common
neighbor besides `p_2` (no merged apex `t_2`). -/
theorem cleanV10_firstCol_std {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {Fs : Frontier M} {P : List DP13} {tL_in : Bool} {em_in : Nat}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in (.std Fs))
    (hP : SoundPool13 Fs P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.std Fs))
    (hD : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card = 4)
    (hdeg2 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 2)).card = 4)
    (htri : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (hq12 : em_in = 1 → t ≠ 0 → ∀ u ∈ M.X, dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 1) u = 1 →
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 2) u = 1 → u = ivP C (cycShift (numIntervals_pos C) r0 t) 2) :
    ∃ (has_L1 : Bool) (q1 : ℕ) (F1 : RunFrontier M),
      (has_L1 = true → em_in = 1 ∧ t ≠ 0) ∧ q1 ≤ 3 ∧ F1.rCur.isSome = has_L1 ∧
      CleanV10Inv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 1 F1 ∧
      SoundPool10 F1 (poolInitRunFromFrontier tL_in tL_in has_L1 q1
        (poolPrepNonM1 tL_in true (t == 0) em_in P)) := by
  classical
  have ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = true := by
    by_contra hne
    have hf : (nodeGeom (rule.nodes[t]'ht)).t0 = false := by simpa using hne
    exact (hg.hmatch t ht).2.2.2.2.2.2.1 hf hnm1
      (intVert_zero C (cycShift (numIntervals_pos C) r0 t) ▸ htri 0 (by omega))
  obtain ⟨F0, -, -, -, hs_em, hs_t0, hq_some, hP0, hpb⟩ :=
    winInv2_prep_nonM1_std hg hcf ht hnm1 (t0_cur := true) (is_first := (t == 0)) ht0.symm rfl
      hcov hP hinv
  have hfutP2 : ivP C (cycShift (numIntervals_pos C) r0 t) 2 ∈ runFutureSet C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t)) 0 :=
    ivP_mem_runFutureSet C _ (by omega) (by omega)
  have hq12' : ∀ u, F0.sCur = some u → dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 1) u = 1 → dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 2) u ≠ 1 := by
    intro u hu hd1 hd2
    have hem : em_in = 1 := by
      by_contra h
      rw [hs_em h] at hu; cases hu
    have ht' : t ≠ 0 := by
      intro h
      rw [hs_t0 h] at hu; cases hu
    have hu2 := hq12 hem ht' u (F0.hs_sub u hu).1 hd1 hd2
    refine hpb.hs_not_fut u hu ?_
    rw [hu2]; exact fut_mem_futureSel hg ht hnm1 hfutP2
  obtain ⟨has_L1, q1, F1, hq1, hr1, hL1, hinv1, hP1⟩ :=
    cleanV10_init_fromFrontier_auto hg hcf ht hnm1 hpb hP0 hD hdeg1 hdeg2 htri hq12'
  rw [hq_some] at hP1
  refine ⟨has_L1, q1, F1, fun hL => ⟨?_, ?_⟩, hq1, hr1, hinv1, hP1⟩
  · by_contra h
    rw [hL1 (hs_em h)] at hL; cases hL
  · intro h
    rw [hL1 (hs_t0 h)] at hL; cases hL

/-- **Interior columns + exit to a standard junction (`cleanV10_cols_extract_std`).**
From the first clean column to the end junction of the interval: `D - 3` conservative columns
(`cleanV10_run`) and `cleanV10_extract_std` (no right flank, `end_ext = 0`, NO successor-block
hypothesis). -/
theorem cleanV10_cols_extract_std {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {F1 : RunFrontier M} {P1 : List DP10} {l : Bool}
    (hinv1 : CleanV10Inv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 1 F1) (hP1 : SoundPool10 F1 P1)
    (hl : F1.rCur.isSome = l)
    (hdeg : ∀ j, 1 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) → (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4)
    (htri : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (M_ge_2 st3 : Bool) {em_out : Nat} (hem2 : em_out ≠ 2) :
    ∃ (qs : List ℕ) (F' : Frontier M),
      qs.length + 3 = intLen C (cycShift (numIntervals_pos C) r0 t) ∧ (∀ q ∈ qs, q ≤ 3) ∧
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F') ∧
      SoundJuncPool (.std F')
        (.std (poolExtractRunToFrontier M_ge_2 false false (l && decide (qs.length = 0)) false
          st3 false 0 (poolV10Cols l qs P1))) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') := by
  classical
  have hD : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) := hinv1.core.hm_end
  subst hl
  obtain ⟨qs, F2, hlen, hqs, hr2, hinv2, hP2⟩ :=
    cleanV10_run hg ht hnm1 (intLen C (cycShift (numIntervals_pos C) r0 t) - 3) hinv1 hP1 (by omega)
      (fun j h1 h2 => hdeg j (by omega) (by omega)) (fun j h1 h2 => htri j (by omega))
  obtain ⟨F', hJ, hPool, hW⟩ :=
    cleanV10_extract_std hg hcf ht hnm1 hinv2 hP2 (by omega) rfl
      (hdeg _ (by omega) (by omega)) (htri _ (by omega)) (htri _ (by omega))
      none false (fun sm h => by cases h) M_ge_2 st3 hem2 (fun _ => Or.inl rfl)
  have e : F2.rCur.isSome = (F1.rCur.isSome && decide (qs.length = 0)) := by rw [hr2, hlen]
  rw [e] at hPool
  exact ⟨qs, F', by omega, hqs, hJ, hPool, hW⟩

/-- **Interior columns + exit into an `M1` junction (`cleanV10_cols_extract_m1In`).** -/
theorem cleanV10_cols_extract_m1In {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht1 : t + 1 < rule.nodes.length)
    (hm1_next : (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true)
    {F1 : RunFrontier M} {P1 : List DP10} {l : Bool}
    (hinv1 : CleanV10Inv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 1 F1) (hP1 : SoundPool10 F1 P1)
    (hl : F1.rCur.isSome = l)
    (hdeg : ∀ j, 1 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) → (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4)
    (htri : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (M_ge_2 : Bool) :
    ∃ (qs : List ℕ) (Fmi' : M1InFrontier M),
      qs.length + 3 = intLen C (cycShift (numIntervals_pos C) r0 t) ∧ (∀ q ∈ qs, q ≤ 3) ∧
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In Fmi') ∧
      SoundJuncPool (.m1In Fmi')
        (.std (poolExtractRunToM1In M_ge_2 false false (l && decide (qs.length = 0)) false true
          (poolV10Cols l qs P1))) ∧
      WinInv2 C nodeGeom r0 rule 2 (t + 1) (.m1In Fmi') := by
  classical
  have hD : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) := hinv1.core.hm_end
  subst hl
  obtain ⟨qs, F2, hlen, hqs, hr2, hinv2, hP2⟩ :=
    cleanV10_run hg ht hnm1 (intLen C (cycShift (numIntervals_pos C) r0 t) - 3) hinv1 hP1 (by omega)
      (fun j h1 h2 => hdeg j (by omega) (by omega)) (fun j h1 h2 => htri j (by omega))
  obtain ⟨Fmi', hJ, hPool, hW⟩ :=
    cleanV10_extract_m1In hg ht hnm1 ht1 hm1_next hinv2 hP2 (by omega) rfl
      (hdeg _ (by omega) (by omega)) (htri _ (by omega)) (htri _ (by omega)) M_ge_2
  have e : F2.rCur.isSome = (F1.rCur.isSome && decide (qs.length = 0)) := by rw [hr2, hlen]
  rw [e] at hPool
  exact ⟨qs, Fmi', by omega, hqs, hJ, hPool, hW⟩

/-- **Unified clean-strip executor, `.std → .std` (`cleanV10_winInv2_step_std_std`).**
For a clean interval `t` of length `D ≥ 3` (interior degrees `4`, all edges triangular), EVERY
entry mode `em_in` and EVERY exit mode `em_out ≠ 2`, NO successor-block hypothesis:
`WinInv2 … em_in t (.std Fs) → WinInv2 … em_out (t + 1) (.std F')` with
`SoundJuncPool (.std F') (.std P_out)` for ANY certificate pool `P_out` satisfying the sweep
containment `CleanSweepOK` (left flank allowed iff `em_in = 1 ∧ t > 0`). -/
theorem cleanV10_winInv2_step_std_std {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {Fs : Frontier M} {P : List DP13} {tL_in : Bool} {em_in : Nat}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in (.std Fs))
    (hP : SoundPool13 Fs P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.std Fs))
    {em_out : Nat} (hem2 : em_out ≠ 2)
    (hD : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg : ∀ j, 1 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) → (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4)
    (htri : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (hq12 : em_in = 1 → t ≠ 0 → ∀ u ∈ M.X, dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 1) u = 1 →
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 2) u = 1 → u = ivP C (cycShift (numIntervals_pos C) r0 t) 2)
    (M_ge_2 st3 : Bool) {P_out : List DP13}
    (hsweep : CleanSweepOK (intLen C (cycShift (numIntervals_pos C) r0 t)) (decide (em_in = 1) && !(t == 0))
      (fun l q1 => poolInitRunFromFrontier tL_in tL_in l q1
        (poolPrepNonM1 tL_in true (t == 0) em_in P))
      (fun lM Q => poolExtractRunToFrontier M_ge_2 false false lM false st3 false 0 Q) P_out) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F') ∧
      SoundJuncPool (.std F') (.std P_out) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') := by
  obtain ⟨has_L1, q1, F1, hL, hq1, hr1, hinv1, hP1⟩ :=
    cleanV10_firstCol_std hg hcf ht hnm1 hcov hP hinv hD (hdeg 1 le_rfl (by omega))
      (hdeg 2 (by omega) (by omega)) htri hq12
  obtain ⟨qs, F', hlen, hqs, hJ, hPool, hW⟩ :=
    cleanV10_cols_extract_std hg hcf ht hnm1 hinv1 hP1 hr1 hdeg htri M_ge_2 st3 hem2
  exact ⟨F', hJ, DPEval.SoundPool13.of_poolLeBool
    (hsweep has_L1 q1 qs (fun h => by obtain ⟨h1, h2⟩ := hL h; simp [h1, h2]) hq1 hlen hqs)
    hPool, hW⟩

/-- **Unified clean-strip executor, `.std → .m1In` (`cleanV10_winInv2_step_std_m1In`)**
(`em_out = 2`, successor node `M1`). -/
theorem cleanV10_winInv2_step_std_m1In {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht1 : t + 1 < rule.nodes.length)
    (hm1_next : (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true)
    {Fs : Frontier M} {P : List DP13} {tL_in : Bool} {em_in : Nat}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in (.std Fs))
    (hP : SoundPool13 Fs P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.std Fs))
    (hD : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg : ∀ j, 1 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) → (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4)
    (htri : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (hq12 : em_in = 1 → t ≠ 0 → ∀ u ∈ M.X, dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 1) u = 1 →
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 2) u = 1 → u = ivP C (cycShift (numIntervals_pos C) r0 t) 2)
    (M_ge_2 : Bool) {P_out : List DP13}
    (hsweep : CleanSweepOK (intLen C (cycShift (numIntervals_pos C) r0 t)) (decide (em_in = 1) && !(t == 0))
      (fun l q1 => poolInitRunFromFrontier tL_in tL_in l q1
        (poolPrepNonM1 tL_in true (t == 0) em_in P))
      (fun lM Q => poolExtractRunToM1In M_ge_2 false false lM false true Q) P_out) :
    ∃ Fmi' : M1InFrontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In Fmi') ∧
      SoundJuncPool (.m1In Fmi') (.std P_out) ∧
      WinInv2 C nodeGeom r0 rule 2 (t + 1) (.m1In Fmi') := by
  obtain ⟨has_L1, q1, F1, hL, hq1, hr1, hinv1, hP1⟩ :=
    cleanV10_firstCol_std hg hcf ht hnm1 hcov hP hinv hD (hdeg 1 le_rfl (by omega))
      (hdeg 2 (by omega) (by omega)) htri hq12
  obtain ⟨qs, Fmi', hlen, hqs, hJ, hPool, hW⟩ :=
    cleanV10_cols_extract_m1In hg ht hnm1 ht1 hm1_next hinv1 hP1 hr1 hdeg htri M_ge_2
  exact ⟨Fmi', hJ, DPEval.soundPool_of_poolLeBool
    (fun _ _ hle' hs => DPEval.SoundM1In.mono_leBool hle' hs)
    (hsweep has_L1 q1 qs (fun h => by obtain ⟨h1, h2⟩ := hL h; simp [h1, h2]) hq1 hlen hqs)
    hPool, hW⟩

/-- **Unified clean-strip executor, `.m1 → .std` (`cleanV10_winInv2_step_m1_std`).**
Entry right after an `M1` edge (both `in_m1_sel` values; `hq0`/`hqL` discharged internally). -/
theorem cleanV10_winInv2_step_m1_std {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {Fm : M1OutFrontier M} {P : List DP14} {em_in : Nat}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.m1 Fm))
    {em_out : Nat} (hem2 : em_out ≠ 2)
    (hD : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg : ∀ j, 1 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) → (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4)
    (htri : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (in_m1_sel st1_is_2 : Bool) (qb_ext : ℕ)
    (hqb : in_m1_sel = true →
      (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) \ {ivP C (cycShift (numIntervals_pos C) r0 t) 0, ivP C (cycShift (numIntervals_pos C) r0 t) 1, ivQ C (cycShift (numIntervals_pos C) r0 t) 1}).card ≤ qb_ext)
    (M_ge_2 st3 : Bool) {P_out : List DP13}
    (hsweep : CleanSweepOK (intLen C (cycShift (numIntervals_pos C) r0 t)) false
      (fun _ q1 => poolInitRunFromM1 in_m1_sel false st1_is_2 q1 qb_ext P)
      (fun lM Q => poolExtractRunToFrontier M_ge_2 false false lM false st3 false 0 Q) P_out) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F') ∧
      SoundJuncPool (.std F') (.std P_out) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') := by
  obtain ⟨q1, F1, hq1, hr1, hinv1, hP1⟩ :=
    cleanV10_init_fromM1 hg hcf ht hnm1 hcov hP hinv hD (hdeg 1 le_rfl (by omega))
      (hdeg 2 (by omega) (by omega)) htri in_m1_sel st1_is_2 qb_ext hqb
  obtain ⟨qs, F', hlen, hqs, hJ, hPool, hW⟩ :=
    cleanV10_cols_extract_std hg hcf ht hnm1 hinv1 hP1 (l := false) (by rw [hr1]; rfl)
      hdeg htri M_ge_2 st3 hem2
  exact ⟨F', hJ, DPEval.SoundPool13.of_poolLeBool
    (hsweep false q1 qs (fun h => by cases h) hq1 hlen hqs) hPool, hW⟩

/-- **Unified clean-strip executor, `.m1 → .m1In` (`cleanV10_winInv2_step_m1_m1In`).** -/
theorem cleanV10_winInv2_step_m1_m1In {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht1 : t + 1 < rule.nodes.length)
    (hm1_next : (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true)
    {Fm : M1OutFrontier M} {P : List DP14} {em_in : Nat}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.m1 Fm))
    (hD : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg : ∀ j, 1 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) → (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4)
    (htri : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (in_m1_sel st1_is_2 : Bool) (qb_ext : ℕ)
    (hqb : in_m1_sel = true →
      (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) \ {ivP C (cycShift (numIntervals_pos C) r0 t) 0, ivP C (cycShift (numIntervals_pos C) r0 t) 1, ivQ C (cycShift (numIntervals_pos C) r0 t) 1}).card ≤ qb_ext)
    (M_ge_2 : Bool) {P_out : List DP13}
    (hsweep : CleanSweepOK (intLen C (cycShift (numIntervals_pos C) r0 t)) false
      (fun _ q1 => poolInitRunFromM1 in_m1_sel false st1_is_2 q1 qb_ext P)
      (fun lM Q => poolExtractRunToM1In M_ge_2 false false lM false true Q) P_out) :
    ∃ Fmi' : M1InFrontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In Fmi') ∧
      SoundJuncPool (.m1In Fmi') (.std P_out) ∧
      WinInv2 C nodeGeom r0 rule 2 (t + 1) (.m1In Fmi') := by
  obtain ⟨q1, F1, hq1, hr1, hinv1, hP1⟩ :=
    cleanV10_init_fromM1 hg hcf ht hnm1 hcov hP hinv hD (hdeg 1 le_rfl (by omega))
      (hdeg 2 (by omega) (by omega)) htri in_m1_sel st1_is_2 qb_ext hqb
  obtain ⟨qs, Fmi', hlen, hqs, hJ, hPool, hW⟩ :=
    cleanV10_cols_extract_m1In hg ht hnm1 ht1 hm1_next hinv1 hP1 (l := false)
      (by rw [hr1]; rfl) hdeg htri M_ge_2
  exact ⟨Fmi', hJ, DPEval.soundPool_of_poolLeBool
    (fun _ _ hle' hs => DPEval.SoundM1In.mono_leBool hle' hs)
    (hsweep false q1 qs (fun h => by cases h) hq1 hlen hqs) hPool, hW⟩

/-- **Unified clean-strip executor for EVERY length `D ≥ 2`, `.std → .std`
(`cleanV10_strip_winInv2_step`).** `D ≥ 3`: `cleanV10_winInv2_step_std_std` under the sweep
containment; `D = 2`: `cleanV10_D2_winInv2_step` under the domination of the two-step plain pool
`poolCleanD2` by the SAME certificate pool `P_out`. All entry modes `em_in`, all exit modes
`em_out ≠ 2`, NO successor-block hypothesis. -/
theorem cleanV10_strip_winInv2_step {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {Fs : Frontier M} {P : List DP13} {tL_in : Bool} {em_in : Nat}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in (.std Fs))
    (hP : SoundPool13 Fs P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.std Fs))
    {em_out : Nat} (hem2 : em_out ≠ 2)
    (hD : 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg : ∀ j, 1 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) → (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4)
    (htri : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (hq12 : em_in = 1 → t ≠ 0 → ∀ u ∈ M.X, dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 1) u = 1 →
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 2) u = 1 → u = ivP C (cycShift (numIntervals_pos C) r0 t) 2)
    (M_ge_2 st3 : Bool) {P_out : List DP13}
    (hsweep : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) →
      CleanSweepOK (intLen C (cycShift (numIntervals_pos C) r0 t)) (decide (em_in = 1) && !(t == 0))
        (fun l q1 => poolInitRunFromFrontier tL_in tL_in l q1
          (poolPrepNonM1 tL_in true (t == 0) em_in P))
        (fun lM Q => poolExtractRunToFrontier M_ge_2 false false lM false st3 false 0 Q) P_out)
    (hD2 : intLen C (cycShift (numIntervals_pos C) r0 t) = 2 →
      DPEval.poolLeBool DP13.leBool P_out (poolCleanD2 tL_in (t == 0) em_in P) = true) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F') ∧
      SoundJuncPool (.std F') (.std P_out) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') := by
  by_cases h3 : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t)
  · exact cleanV10_winInv2_step_std_std hg hcf ht hnm1 hcov hP hinv hem2 h3 hdeg htri hq12
      M_ge_2 st3 (hsweep h3)
  · have h2 : intLen C (cycShift (numIntervals_pos C) r0 t) = 2 := by omega
    obtain ⟨F', hJ, hPool, hW⟩ :=
      cleanV10_D2_winInv2_step hg hcf ht hnm1 hcov hP hinv hem2 h2
        (hdeg 1 le_rfl (by omega)) htri
    exact ⟨F', hJ, DPEval.SoundPool13.of_poolLeBool (hD2 h2) hPool, hW⟩

end Erdos1066.Lower19_72.OuterCleanV10
