module

public import Erdos1066.Lower19_72_OuterIntraSep
public import Erdos1066.Lower19_72_OuterDispatch

@[expose] public section

/-!
# Outer-Boundary Clean Run (`CleanRunInv`): Entry / Column Step / Extraction

Geometric construction of the clean-run DP steps (`RunInitStep`, `RunColStep`,
`RunExtractPbStep`) on a clean interval `r` of `C : OuterBoundary M.X` (all interior boundary
vertices of degree `4`, all edges triangular, `intTEff C r ≤ 5π/6`), in the **conservative
`p/q` column model**:

* a column `k` consists of the boundary vertex `p_k` and the triangle apex `q_k` over the edge
  `(p_k, p_{k+1})`;
* merged rhombus apices `t_k = q_{k-1} + q_k - p_k` and upper flank neighbors are NEVER processed
  or deferred (`t_ex = false`, all flank flags `false`); they are treated as externally charged
  neighbors of `q_k` (complement charging), so `q_ext_k ≤ 3` counts ALL charged upper neighbors
  of `q_k` (`clean_apex_upper_card_le3_ext`) and `te = 0`.

Every geometric field of the step structures is PROVED here from the interval separation library
`OuterIntraSep` (no geometric hypotheses beyond degree-4 / triangular edges / `intTEff ≤ 5π/6`).

1. **Section 1:** `runFutureSet`, `CleanRunCore` (interval-level invariant; the reserved set is
   `{p_{E+1}} ∪ runFutureSet`, so that the exit has `end_ext = 0`), `CleanRunInv` (window-level
   invariant = core + `OwnedBefore … (b + 1)`).
2. **Section 2:** `cleanRunCore_step` / `cleanRunInv_step` (column step `m → m + 1`),
   `cleanRunInv_run` (arbitrarily many column steps, pool `poolCleanCols`).
3. **Section 3:** interval-level entries `cleanRunCore_init` (standard frontier,
   `RunInitStep`) and `cleanRunCore_init_fromM1` (`M1OutFrontier`, `M1RunInitStep`).
4. **Section 4:** interval-level exits `cleanRunCore_extract_std` (`RunExtractPbStep` +
   `outer_extractRunToFrontier_preSet_cov`, `end_ext = 0`), `cleanRunCore_extract_open6`,
   `cleanRunCore_extract_m1In` (`outer_extractRunToM1In_cov`).
5. **Section 5:** window-level wrappers `cleanRunInv_init_fromFrontier` (from `PreBodyStd`),
   `cleanRunInv_extract_std` (→ `WinInv2 … (t + 1) (.std F')`), `cleanRunInv_extract_open6`,
   `cleanRunInv_extract_m1In` (→ `WinInv2 … 2 (t + 1) (.m1In F')`), `cleanRunInv_init_fromM1`
   (from `WinInv2 … (.m1 Fm)`).
6. **Section 6:** end-to-end `cleanInterval_winInv2_step`
   (`WinInv2 … em_in t (.std Fs) → WinInv2 … em_out (t + 1) (.std F')`, pool
   `poolCleanInterval`).

Scope: the run needs `D = intLen ≥ 3` (entry creates column `1`, `D - 3` column steps reach
column `D - 2`, the exit closes `p_{D-1}` and lands on the junction `p_D`), and the window-level
entries need the successor block to exist in the window (so that `p_{D+1}` is a `.p1`
`RightEndpoint` covered by `WindowChordFree`).
-/

namespace Erdos1066.Lower19_72.OuterCleanRun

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

/-! ## Section 0: Local Membership Helpers & Interval Notation -/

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

/-- Boundary vertex `p_j` of interval `r`. -/
noncomputable abbrev ivP {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (j : ℕ) : Plane :=
  C.poly.v (intVert C r j)

/-- Triangle apex `q_j` over edge `(p_j, p_{j+1})` of interval `r`. -/
noncomputable abbrev ivQ {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (j : ℕ) : Plane :=
  qInt (C.poly.v (intVert C r j)) (C.poly.v (intVert C r (j + 1)))

lemma next_intVert {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (j : ℕ) :
    C.poly.next (intVert C r j) = intVert C r (j + 1) :=
  shiftVert_next C (deg3Idx C r) j

lemma prev_intVert_succ {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (j : ℕ) :
    C.poly.prev (intVert C r (j + 1)) = intVert C r j := by
  rw [← next_intVert, C.poly.prev_next]

lemma ivP_edge {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (j : ℕ) : dist (ivP C r j) (ivP C r (j + 1)) = 1 := by
  have h := C.edge_dist_one (intVert C r j)
  rwa [next_intVert] at h

lemma ivQ_dists {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (j : ℕ) :
    dist (ivP C r j) (ivQ C r j) = 1 ∧ dist (ivP C r (j + 1)) (ivQ C r j) = 1 :=
  qInt_dists (ivP_edge C r j)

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

/-! ## Section 1: `runFutureSet`, `CleanRunCore`, `CleanRunInv` -/

/-- Reserved (still unprocessed) run vertices of interval `r` after column `m`, up to the end
index `E`: boundary vertices `p_j` (`m + 1 ≤ j ≤ E`) and apices `q_j` (`m + 1 ≤ j < E`). -/
noncomputable def runFutureSet {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (E m : ℕ) : Finset Plane := by
  classical
  exact M.X.filter fun y =>
    (∃ j, m + 1 ≤ j ∧ j ≤ E ∧ y = ivP C r j) ∨ (∃ j, m + 1 ≤ j ∧ j < E ∧ y = ivQ C r j)

lemma mem_runFutureSet_iff {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (E m : ℕ) {y : Plane} :
    y ∈ runFutureSet C r E m ↔
      y ∈ M.X ∧ ((∃ j, m + 1 ≤ j ∧ j ≤ E ∧ y = ivP C r j) ∨
        (∃ j, m + 1 ≤ j ∧ j < E ∧ y = ivQ C r j)) := by
  classical
  simp [runFutureSet]

lemma runFutureSet_anti {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (E : ℕ) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    runFutureSet C r E m₂ ⊆ runFutureSet C r E m₁ := by
  intro y hy
  rw [mem_runFutureSet_iff] at hy ⊢
  obtain ⟨hyX, hj | hj⟩ := hy
  · obtain ⟨j, h1, h2, h3⟩ := hj
    exact ⟨hyX, Or.inl ⟨j, by omega, h2, h3⟩⟩
  · obtain ⟨j, h1, h2, h3⟩ := hj
    exact ⟨hyX, Or.inr ⟨j, by omega, h2, h3⟩⟩

lemma ivP_mem_runFutureSet {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) {E m j : ℕ} (h1 : m + 1 ≤ j) (h2 : j ≤ E) :
    ivP C r j ∈ runFutureSet C r E m :=
  (mem_runFutureSet_iff C r E m).mpr ⟨C.mem_X _, Or.inl ⟨j, h1, h2, rfl⟩⟩

lemma ivQ_mem_runFutureSet {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) {E m j : ℕ} (h1 : m + 1 ≤ j) (h2 : j < E)
    (htri : isTriEdge M.X C (intVert C r j)) :
    ivQ C r j ∈ runFutureSet C r E m := by
  refine (mem_runFutureSet_iff C r E m).mpr ⟨?_, Or.inr ⟨j, h1, h2, rfl⟩⟩
  have h : qInt (C.poly.v (intVert C r j)) (C.poly.v (C.poly.next (intVert C r j))) ∈ M.X := htri
  rwa [next_intVert] at h

/-- **Interval-level clean-run invariant after column `m`** (`pPrev = p_m`, `qPrev = q_m`) of
interval `r`, with end index `E` (`p_j` reserved up to `j = E`, `q_j` up to `j = E - 1`):

* `hcov`: `RunFrontierCov` at `p_m`;
* `hqPrev`, `htPrev_spec`, `hsPrev_spec`, `hrCur_spec`, `hrNext_spec`: the active apex is `q_m`
  and no merged apex / flank is deferred (conservative `p/q` model);
* `hpPrev_nbs`: every neighbor of `p_m` is `p_{m+1}`, `q_m`, or already charged (replaces any
  degree hypothesis on `p_m`);
* `hcompl`: complement coverage outside the reserved set `{p_{E+1}} ∪ runFutureSet C r E m`;
* `hfresh`: reserved run vertices are neither processed nor charged;
* `hend_sep`, `hpE1_ch`: the vertex `p_{E+1}` just beyond the end vertex is never charged and is
  separated from every run apex `q_j` (`j + 2 ≤ E`), so that the end vertex `p_E` has NO
  charged neighbor at extraction (`end_ext = 0`);
* `hproc_ch`: every closed processed vertex is charged or not adjacent to any remaining apex. -/
structure CleanRunCore {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (E m : ℕ) (F : RunFrontier M) : Prop where
  hm_pos : 1 ≤ m
  hm_end : m + 2 ≤ E
  hend : E ≤ intLen C r
  hcov : RunFrontierCov C F (intVert C r m)
  hqPrev : F.qPrev = ivQ C r m
  htPrev_spec : F.tPrev = none
  hsPrev_spec : F.sPrev = none
  hrCur_spec : F.rCur = none
  hrNext_spec : F.rNext = none
  hpPrev_nbs : unitNbs M.X F.pPrev ⊆ insert (ivP C r (m + 1)) (insert F.qPrev F.charged)
  hcompl : RunCompl F (insert (ivP C r (E + 1)) (runFutureSet C r E m))
  hfresh : ∀ y ∈ runFutureSet C r E m, y ∉ F.proc ∧ y ∉ F.charged
  hend_sep : ∀ j, j + 2 ≤ E →
    dist (ivQ C r j) (ivP C r (E + 1)) ≠ 1 ∧ ivQ C r j ≠ ivP C r (E + 1)
  hpE1_ch : ivP C r (E + 1) ∉ F.charged
  hproc_ch : ∀ x ∈ F.proc, x ≠ F.pPrev → x ≠ F.qPrev →
    x ∈ F.charged ∨ ∀ j, m ≤ j → j < E → dist x (ivQ C r j) ≠ 1

/-- **Window-level clean-run invariant** inside interval step `t` of a rule window: the
interval-level `CleanRunCore` on `r = cycShift r0 t` plus ownership of every processed vertex by
blocks `≤ blockOf rule.la t` (`OwnedBefore … (blockOf rule.la t + 1)`). -/
structure CleanRunInv {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (nodeGeom : Nat → GeomBlockSpec) (r0 : Fin (numIntervals C)) (rule : RuleSpec)
    (t endIdx m : Nat) (F : RunFrontier M) : Prop where
  core : CleanRunCore C (cycShift (numIntervals_pos C) r0 t) endIdx m F
  hown : OwnedBefore C (winBaseIdx C r0 rule.la)
    (winOffExt C r0 rule.la rule.nodes.length)
    (ruleBlocks nodeGeom rule.la rule.ra rule.nodes)
    (blockOf rule.la t + 1) F.proc

/-- The complement coverage of `CleanRunCore` in the weaker form with ANY additional reserved
set `W'` (e.g. `futureSelSet … (blockOf rule.la t + 1)`). -/
theorem CleanRunCore.hcompl_union {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {E m : ℕ} {F : RunFrontier M}
    (h : CleanRunCore C r E m F) (W' : Finset Plane) :
    RunCompl F (insert (ivP C r (E + 1)) (runFutureSet C r E m) ∪ W') :=
  h.hcompl.mono Finset.subset_union_left

/-- The active boundary vertex of a `CleanRunCore` frontier is `p_m`. -/
theorem CleanRunCore.hpPrev {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {E m : ℕ} {F : RunFrontier M}
    (h : CleanRunCore C r E m F) : F.pPrev = ivP C r m :=
  h.hcov.hpPrev

/-- Under `CleanRunCore`, a closed processed vertex is never adjacent to a reserved vertex. -/
theorem CleanRunCore.sep_future {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {E m : ℕ} {F : RunFrontier M}
    (h : CleanRunCore C r E m F) {x : Plane} (hx : x ∈ F.proc)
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
    · rw [h.hrCur_spec] at h1; cases h1
    · rw [h.hrNext_spec] at h1; cases h1

/-! ## Section 2: Column Step `m → m + 1` -/

/-- Charged set of the next frontier of a flank-free, `t`-free column step. -/
private lemma colStep_charged_iff {M : MinimalCounterexample19_72} {F : RunFrontier M}
    {a b c d e f g h i : Bool} {te qe : Nat}
    (S : RunColStep F a b c d e f g h i false te qe)
    (hsN : S.sNext = none) (hrN : S.rCurNext = none) (hrNN : S.rNextNext = none)
    (hs : F.sPrev = none) (hr : F.rCur = none) (ht : F.tPrev = none) (v : Plane) :
    v ∈ S.nextFrontier.charged ↔ v = F.pPrev ∨ v = F.qPrev ∨ v ∈ F.charged := by
  classical
  show v ∈ DPRun.colNextCharged F S.tCur false \ DPRun.colFlanks S.sNext S.rCurNext S.rNextNext ↔ _
  simp [DPRun.colNextCharged, DPRun.colFlanks, mem_insOpt_iff, hs, hr, ht, hsN, hrN, hrNN]

/-- Processed set of the next frontier of a `t`-free column step. -/
private lemma colStep_proc_iff {M : MinimalCounterexample19_72} {F : RunFrontier M}
    {a b c d e f g h i j : Bool} {te qe : Nat}
    (S : RunColStep F a b c d e f g h i j te qe) (htC : S.tCur = none) (v : Plane) :
    v ∈ S.nextFrontier.proc ↔ v = S.pK ∨ v = S.qK ∨ v ∈ F.proc := by
  classical
  show v ∈ DPRun.colNextProc F S.pK S.qK S.tCur ↔ _
  simp [DPRun.colNextProc, mem_insOpt_iff, htC]

/-- **Clean-Run Column Step (`cleanRunCore_step`), interval level.**
From `CleanRunCore C r E m F` with `m + 3 ≤ E`, degree-4 vertices `p_{m+1}`, `p_{m+2}` and
triangular edges `m`, `m + 1`, `m + 2`, constructs the `RunColStep` adding column
`(p_{m+1}, q_{m+1})` — ALL geometric fields proved — and re-establishes `CleanRunCore` at
`m + 1`. NO degree hypothesis on `p_m` is used (`hpPrev_nbs`). -/
theorem cleanRunCore_step {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {E m : ℕ} {F : RunFrontier M} {P : List DP10}
    (hinv : CleanRunCore C r E m F) (hP : SoundPool10 F P) (hmE : m + 3 ≤ E)
    (hdeg1 : (unitNbs M.X (ivP C r (m + 1))).card = 4)
    (hdeg2 : (unitNbs M.X (ivP C r (m + 2))).card = 4)
    (htri0 : isTriEdge M.X C (intVert C r m))
    (htri1 : isTriEdge M.X C (intVert C r (m + 1)))
    (htri2 : isTriEdge M.X C (intVert C r (m + 2))) :
    ∃ (q_ext_k : ℕ)
      (S : RunColStep F false false false false false false false false false false 0 q_ext_k),
      q_ext_k ≤ 3 ∧
      S.pK = ivP C r (m + 1) ∧ S.qK = ivQ C r (m + 1) ∧ S.tCur = none ∧
      CleanRunCore C r E (m + 1) S.nextFrontier ∧
      SoundPool10 S.nextFrontier
        (poolStepCol10 false false false false false false false false false false 0 q_ext_k P) := by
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
  have hQK_PK : dist (ivQ C r (m + 1)) (ivP C r (m + 1)) = 1 := (Finset.mem_filter.mp hpLq).2
  have hQK_PN : dist (ivQ C r (m + 1)) (ivP C r (m + 2)) = 1 := (Finset.mem_filter.mp hpRq).2
  have hQK_ne_PK : ivQ C r (m + 1) ≠ ivP C r (m + 1) := fun h => by
    rw [h, dist_self] at hQK_PK; norm_num at hQK_PK
  have hQK_ne_PN : ivQ C r (m + 1) ≠ ivP C r (m + 2) := fun h => by
    rw [h, dist_self] at hQK_PN; norm_num at hQK_PN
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
  let S : RunColStep F false false false false false false false false false false 0 qe :=
    { pK := ivP C r (m + 1)
      qK := ivQ C r (m + 1)
      tCur := none
      sNext := none
      rCurNext := none
      rNextNext := none
      ht_prev_eq := by rw [hinv.htPrev_spec]; rfl
      ht_cur_eq := rfl
      hs_prev_eq := by rw [hinv.hsPrev_spec]; rfl
      hr_cur_eq := by rw [hinv.hrCur_spec]; rfl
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
      hrCur_not_pKqK := fun u h => by rw [hinv.hrCur_spec] at h; cases h
      hnext_flanks :=
        ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩
      hnew_ne_old_flanks :=
        ⟨(fun u h => by rw [hinv.hrCur_spec] at h; cases h),
         (fun u h => by rw [hinv.hsPrev_spec] at h; cases h)⟩ }
  have hSp : S.pK = ivP C r (m + 1) := rfl
  have hSq : S.qK = ivQ C r (m + 1) := rfl
  have hSt : S.tCur = none := rfl
  have hch' : ∀ v, v ∈ S.nextFrontier.charged ↔ v = F.pPrev ∨ v = F.qPrev ∨ v ∈ F.charged :=
    colStep_charged_iff S rfl rfl rfl hinv.hsPrev_spec hinv.hrCur_spec hinv.htPrev_spec
  have hproc' : ∀ v, v ∈ S.nextFrontier.proc ↔
      v = ivP C r (m + 1) ∨ v = ivQ C r (m + 1) ∨ v ∈ F.proc :=
    colStep_proc_iff S rfl
  have hdefP : ivP C r (m + 1) ∈ runDeferred S.nextFrontier :=
    (mem_runDeferred_iff S.nextFrontier _).mpr (Or.inl rfl)
  have hdefQ : ivQ C r (m + 1) ∈ runDeferred S.nextFrontier :=
    (mem_runDeferred_iff S.nextFrontier _).mpr (Or.inr (Or.inl rfl))
  have hrn : ∀ u, F.rNext = some u → S.rCurNext = some u := fun u h => by
    rw [hinv.hrNext_spec] at h; cases h
  have hcomplS : RunCompl S.nextFrontier (insert (ivP C r (E + 1)) (runFutureSet C r E m)) :=
    runCompl_stepCol S hinv.hcompl hrn
  -- coverage of the closed vertices `p_m`, `q_m`
  have hpPrev_cov : unitNbs M.X F.pPrev ⊆ S.nextFrontier.charged ∪ runDeferred S.nextFrontier := by
    intro v hv
    have h3 := hinv.hpPrev_nbs hv
    simp only [Finset.mem_insert] at h3
    rcases h3 with rfl | rfl | h3
    · exact Finset.mem_union_right _ hdefP
    · exact Finset.mem_union_left _ ((hch' _).mpr (Or.inr (Or.inl rfl)))
    · exact Finset.mem_union_left _ ((hch' _).mpr (Or.inr (Or.inr h3)))
  have hqPrev_cov : unitNbs M.X F.qPrev ⊆ S.nextFrontier.charged ∪ runDeferred S.nextFrontier := by
    refine unitNbs_subset_of_runCompl hcomplS ?_
    intro v hv hvWP
    have hdv : dist (ivQ C r m) v = 1 := by
      have := (Finset.mem_filter.mp hv).2; rwa [hqPrev] at this
    rcases hvWP with hvW | hvP
    · rcases Finset.mem_insert.mp hvW with rfl | hvW
      · exact absurd hdv (hinv.hend_sep m (by omega)).1
      obtain ⟨-, hj | hj⟩ := (mem_runFutureSet_iff C r E m).mp hvW
      · obtain ⟨j, h1, h2, rfl⟩ := hj
        by_cases hj1 : j = m + 1
        · subst hj1; exact Finset.mem_union_right _ hdefP
        · exact absurd hdv (pq_left C r hT (by omega) (by omega)).1
      · obtain ⟨j, h1, h2, rfl⟩ := hj
        by_cases hj1 : j = m + 1
        · subst hj1; exact Finset.mem_union_right _ hdefQ
        · exact absurd hdv (qq_sep C r hT (by omega) (by omega)).1
    · rcases (hproc' v).mp hvP with rfl | rfl | hvF
      · exact Finset.mem_union_right _ hdefP
      · exact Finset.mem_union_right _ hdefQ
      · by_cases hvp : v = F.pPrev
        · exact Finset.mem_union_left _ ((hch' _).mpr (Or.inl hvp))
        · by_cases hvq : v = F.qPrev
          · exact Finset.mem_union_left _ ((hch' _).mpr (Or.inr (Or.inl hvq)))
          · rcases hinv.hproc_ch v hvF hvp hvq with hc | hfar
            · exact Finset.mem_union_left _ ((hch' _).mpr (Or.inr (Or.inr hc)))
            · exact absurd (by rwa [dist_comm]) (hfar m le_rfl (by omega))
  obtain ⟨hcov', hP'⟩ := outer_stepRunCol_cov C hinv.hcov hP S
    (by rw [next_intVert])
    (fun u h => by rw [hinv.hrNext_spec] at h; cases h)
    hpPrev_cov hqPrev_cov
    (fun t0 h => by rw [hinv.htPrev_spec] at h; cases h)
    (fun h => by cases h)
  rw [next_intVert] at hcov'
  refine ⟨qe, S, ?_, hSp, hSq, hSt, ?_, hP'⟩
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
        hrCur_spec := rfl
        hrNext_spec := rfl
        hpPrev_nbs := ?_
        hcompl := ?_
        hfresh := ?_
        hend_sep := hinv.hend_sep
        hpE1_ch := ?_
        hproc_ch := ?_ }
    · -- neighbors of `p_{m+1}`
      intro v hv
      have hv' : v ∈ unitNbs M.X (ivP C r (m + 1)) := hv
      rw [hnbK] at hv'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
      rcases hv' with rfl | rfl | rfl | rfl
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          ((hch' _).mpr (Or.inl hpPrev.symm)))
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          ((hch' _).mpr (Or.inr (Or.inl hqPrev.symm))))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · -- complement coverage with the shrunken reserved set
      intro v hvX hvW hvP
      by_cases hvm : v ∈ runFutureSet C r E m
      · exfalso
        obtain ⟨-, hj | hj⟩ := (mem_runFutureSet_iff C r E m).mp hvm
        · obtain ⟨j, h1, h2, rfl⟩ := hj
          by_cases hj1 : j = m + 1
          · subst hj1; exact hvP ((hproc' _).mpr (Or.inl rfl))
          · exact hvW (Finset.mem_insert_of_mem (ivP_mem_runFutureSet C r (by omega) h2))
        · obtain ⟨j, h1, h2, rfl⟩ := hj
          by_cases hj1 : j = m + 1
          · subst hj1; exact hvP ((hproc' _).mpr (Or.inr (Or.inl rfl)))
          · exact hvW (Finset.mem_insert_of_mem ((mem_runFutureSet_iff C r E (m + 1)).mpr
              ⟨hvX, Or.inr ⟨j, by omega, h2, rfl⟩⟩))
      · refine hcomplS v hvX (fun h => ?_) hvP
        rcases Finset.mem_insert.mp h with h | h
        · exact hvW (h ▸ Finset.mem_insert_self _ _)
        · exact hvm h
    · -- freshness of the remaining reserved vertices
      intro y hy
      have hym : y ∈ runFutureSet C r E m := runFutureSet_anti C r E (Nat.le_succ m) hy
      have hyF := hinv.hfresh y hym
      have hne : y ≠ ivP C r (m + 1) ∧ y ≠ ivQ C r (m + 1) := by
        obtain ⟨-, hj | hj⟩ := (mem_runFutureSet_iff C r E (m + 1)).mp hy
        · obtain ⟨j, h1, h2, rfl⟩ := hj
          by_cases hj2 : j = m + 2
          · subst hj2; exact ⟨hPKN.symm, hQK_ne_PN.symm⟩
          · exact ⟨(pp_sep C r (by omega) (by omega)).2.symm,
              (pq_left C r hT (by omega) (by omega)).2.symm⟩
        · obtain ⟨j, h1, h2, rfl⟩ := hj
          refine ⟨(pq_right C r hT (by omega) (by omega)).2.symm, ?_⟩
          by_cases hj2 : j = m + 2
          · subst hj2; exact hQN_QK
          · exact (qq_sep C r hT (by omega) (by omega)).2.symm
      refine ⟨fun hp => ?_, fun hc => ?_⟩
      · rcases (hproc' y).mp hp with h | h | h
        · exact hne.1 h
        · exact hne.2 h
        · exact hyF.1 h
      · rcases (hch' y).mp hc with h | h | h
        · exact hyF.1 (h ▸ F.hp_mem)
        · exact hyF.1 (h ▸ F.hq_mem)
        · exact hyF.2 h
    · -- `p_{E+1}` stays uncharged
      intro hc
      rcases (hch' _).mp hc with h | h | h
      · rw [hpPrev] at h; exact ivP_ne C r (by omega : m < E + 1) (by omega) h.symm
      · rw [hqPrev] at h; exact (hinv.hend_sep m (by omega)).2 h.symm
      · exact hinv.hpE1_ch h
    · -- closed processed vertices
      intro x hx hxp hxq
      rcases (hproc' x).mp hx with h | h | hxF
      · exact absurd h hxp
      · exact absurd h hxq
      · by_cases hxp0 : x = F.pPrev
        · exact Or.inl ((hch' _).mpr (Or.inl hxp0))
        · by_cases hxq0 : x = F.qPrev
          · exact Or.inl ((hch' _).mpr (Or.inr (Or.inl hxq0)))
          · rcases hinv.hproc_ch x hxF hxp0 hxq0 with hc | hfar
            · exact Or.inl ((hch' _).mpr (Or.inr (Or.inr hc)))
            · exact Or.inr (fun j h1 h2 => hfar j (by omega) h2)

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

/-- **Clean-Run Column Step (`cleanRunInv_step`), window level.**
Advances `CleanRunInv … m F` to `CleanRunInv … (m + 1) F'` across the degree-4 tri-tri vertex
`p_{m+1}` (NO degree hypothesis on `p_m`), exposing the column parameters
`(st_km1_is3, t_km2_ex, t_ex, u_s, u_r, s_km2_op, s_km1_op, r_km1_op, r_k_op, close_t_now, te,
q_ext_k)` of the constructed `RunColStep` with `te ≤ 3`, `q_ext_k ≤ 3` and
`SoundPool10 F' (poolStepCol10 … P)`. In the conservative `p/q` model all Boolean flags are
`false` and `te = 0`. -/
theorem cleanRunInv_step {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {E m : ℕ} {F : RunFrontier M} {P : List DP10}
    (hinv : CleanRunInv C nodeGeom r0 rule t E m F) (hP : SoundPool10 F P) (hmE : m + 3 ≤ E)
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
        s_km2_op = false ∧ s_km1_op = false ∧ r_km1_op = false ∧ r_k_op = false ∧
        close_t_now = false ∧ te = 0) ∧
      CleanRunInv C nodeGeom r0 rule t E (m + 1) S.nextFrontier ∧
      SoundPool10 S.nextFrontier
        (poolStepCol10 st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op
          close_t_now te q_ext_k P) := by
  classical
  have hT := hg.hT_bound t ht hnm1
  obtain ⟨qe, S, hqe, hSp, hSq, hSt, hcore, hP'⟩ :=
    cleanRunCore_step C _ hT hinv.core hP hmE hdeg1 hdeg2 htri0 htri1 htri2
  have hE := hinv.core.hend
  refine ⟨false, false, false, false, false, false, false, false, false, false, 0, qe, S,
    by omega, hqe, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨hcore, ?_⟩, hP'⟩
  intro x hx
  rcases (colStep_proc_iff S hSt x).mp hx with h | h | h
  · rw [h, hSp]; exact Or.inr (own_p hg ht hnm1 (by omega))
  · rw [h, hSq]; exact Or.inr (own_q hg ht hnm1 (by omega) htri1)
  · exact hinv.hown x h

/-- Pool after a sequence of conservative clean-run column steps with external counts `qs`. -/
def poolCleanCols (qs : List Nat) (P : List DP10) : List DP10 :=
  qs.foldl (fun acc qe =>
    poolStepCol10 false false false false false false false false false false 0 qe acc) P

/-- **Arbitrary-Length Clean Run (`cleanRunInv_run`).** `L` consecutive column steps
`m → m + L` inside a clean stretch (degree-4 vertices `p_{m+1} … p_{m+L+1}`, triangular edges
`m … m+L+1`, `m + L + 2 ≤ E`). -/
theorem cleanRunInv_run {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false) {E : ℕ} (L : ℕ) :
    ∀ {m : ℕ} {F : RunFrontier M} {P : List DP10},
      CleanRunInv C nodeGeom r0 rule t E m F → SoundPool10 F P → m + L + 2 ≤ E →
      (∀ j, m + 1 ≤ j → j ≤ m + L + 1 →
        (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4) →
      (∀ j, m ≤ j → j ≤ m + L + 1 →
        isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j)) →
      ∃ (qs : List Nat) (F' : RunFrontier M),
        qs.length = L ∧ (∀ q ∈ qs, q ≤ 3) ∧
        CleanRunInv C nodeGeom r0 rule t E (m + L) F' ∧
        SoundPool10 F' (poolCleanCols qs P) := by
  induction L with
  | zero =>
    intro m F P hinv hP _ _ _
    exact ⟨[], F, rfl, (fun _ h => by cases h), hinv, hP⟩
  | succ n ih =>
    intro m F P hinv hP hmE hdeg htri
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, qe, S, -, hqe, hflags, hinv1, hP1⟩ :=
      cleanRunInv_step hg ht hnm1 hinv hP (by omega)
        (hdeg (m + 1) le_rfl (by omega)) (hdeg (m + 2) (by omega) (by omega))
        (htri m le_rfl (by omega)) (htri (m + 1) (by omega) (by omega))
        (htri (m + 2) (by omega) (by omega))
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hflags
    obtain ⟨qs, F', hlen, hqs, hinv', hP'⟩ := ih hinv1 hP1 (by omega)
      (fun j h1 h2 => hdeg j (by omega) (by omega))
      (fun j h1 h2 => htri j (by omega) (by omega))
    refine ⟨qe :: qs, F', by simp [hlen], ?_, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hqe
      · exact hqs q hq
    · rw [show m + (n + 1) = m + 1 + n by omega]; exact hinv'
    · exact hP'

/-! ## Section 3: Run Entry (`initRunFromFrontier`, `initRunFromM1`) -/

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

/-- Charged set of the run frontier created by a flank-free `RunInitStep`. -/
private lemma initStep_charged_iff {M : MinimalCounterexample19_72} {F : Frontier M}
    {a b : Bool} {qe : Nat} (S : RunInitStep F a b false qe)
    (hr1 : S.r1 = none) (hs : F.sCur = none) (hb : b = true ∨ F.qCur = none) (v : Plane) :
    v ∈ S.nextFrontier.charged ↔ v = S.qNew ∨ v = F.pCur ∨ v ∈ F.charged := by
  classical
  show v ∈ initStep1Charged F S.qNew b false \ insOpt S.r1 ∅ ↔ _
  rw [hr1]
  unfold initStep1Charged
  rcases hb with rfl | hq
  · simp [mem_insOpt_iff, hs]
  · cases b <;> simp [mem_insOpt_iff, hs, hq]

/-- **Clean-Run Entry (`cleanRunCore_init`), interval level.**
From a standard frontier at the degree-3 junction `p_0` of a clean interval (`D ≥ 3`, edges
triangular, `p_1`, `p_2` of degree `4`), with the reserved vertices of the interval fresh,
complement-charges everything outside `{q_0} ∪ runFutureSet C r D 0` (`outer_complCharge13`),
constructs the `RunInitStep` creating column `(p_1, q_1)` — ALL geometric fields proved — and
establishes `CleanRunCore C r D 1`. Flags: `prev_q_alive = merge_here = F.qCur.isSome`,
`has_L1 = false`. -/
theorem cleanRunCore_init {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {F : Frontier M} {P : List DP13}
    (hcov : FrontierCov C F (intVert C r 0)) (hP : SoundPool13 F P)
    (hpre : F.preSet = ∅) (hs : F.sCur = none)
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
    (hend_sep : ∀ j, j + 2 ≤ intLen C r →
      dist (ivQ C r j) (ivP C r (intLen C r + 1)) ≠ 1 ∧ ivQ C r j ≠ ivP C r (intLen C r + 1))
    (hpE1 : ivP C r (intLen C r + 1) ∉ F.charged) :
    ∃ (q_ext1 : ℕ) (F1 : RunFrontier M), q_ext1 ≤ 3 ∧
      F1.proc = insert (ivP C r 1) (insert (ivQ C r 1) F.proc) ∧
      CleanRunCore C r (intLen C r) 1 F1 ∧
      SoundPool10 F1 (poolInitRunFromFrontier F.qCur.isSome F.qCur.isSome false q_ext1 P) := by
  classical
  have hpCur : F.pCur = ivP C r 0 := hcov.hpCur
  have htri0 := htri 0 (by omega)
  have htri1 := htri 1 (by omega)
  have htri2 := htri 2 (by omega)
  -- neighbors of the junction `p_0`
  obtain ⟨-, -, -, -, hnb0'⟩ := deg3_unitNbs_of_tri_out C (intVert C r 0) hdeg0 htri0
  have hnb0 : unitNbs M.X (ivP C r 0) =
      {C.poly.v (C.poly.prev (intVert C r 0)), ivP C r 1, ivQ C r 0} := by
    have h := hnb0'; rw [next_intVert] at h; exact h
  -- frame around `q_1`
  obtain ⟨-, -, hnbL, -, ⟨hqX, hqLX, hqRX⟩, ⟨hpLq, hpRq⟩, -, -, hpLR, -, -, -, -, -, hqL_q, hqR_q⟩ :=
    clean_apex_frame C (deg3Idx C r) 0 hdeg1 hdeg2 htri0 htri1 htri2
  have hnb1 : unitNbs M.X (ivP C r 1) = {ivP C r 0, ivP C r 2, ivQ C r 0, ivQ C r 1} := hnbL
  have hQ1_X : ivQ C r 1 ∈ M.X := hqX
  have hQ0_X : ivQ C r 0 ∈ M.X := hqLX
  have hP12 : ivP C r 1 ≠ ivP C r 2 := hpLR
  have hQ0_Q1 : ivQ C r 0 ≠ ivQ C r 1 := hqL_q
  have hQ2_Q1 : ivQ C r 2 ≠ ivQ C r 1 := hqR_q
  have hQ1_P2 : ivQ C r 1 ≠ ivP C r 2 := fun h => by
    have hd : dist (ivQ C r 1) (ivP C r 2) = 1 := (Finset.mem_filter.mp hpRq).2
    rw [h, dist_self] at hd; norm_num at hd
  have hP1_Q0 : ivP C r 1 ≠ ivQ C r 0 := fun h => by
    have hd := (ivQ_dists C r 0).2
    rw [h, dist_self] at hd; norm_num at hd
  have hP1_Q1 : ivP C r 1 ≠ ivQ C r 1 := fun h => by
    have hd := (ivQ_dists C r 1).1
    rw [h, dist_self] at hd; norm_num at hd
  -- the shared apex
  have hq_shared : ∀ q, F.qCur = some q → q = ivQ C r 0 := by
    intro q hq
    obtain ⟨htin, hqe⟩ := hcov.hq_tri q hq
    have h := (tri_deg3_shared_apex M.hX C (intVert C r 0) hdeg0 htin htri0).1
    rw [next_intVert] at h
    rw [hqe, h]
  -- complement charging outside `W`
  let W : Finset Plane := insert (ivQ C r 0)
    (insert (ivP C r (intLen C r + 1)) (runFutureSet C r (intLen C r) 0))
  have hWfut : ∀ {y}, y ∈ runFutureSet C r (intLen C r) 0 → y ∈ W :=
    fun h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
  have hWE1 : ivP C r (intLen C r + 1) ∈ W :=
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hpCurW : unitNbs M.X F.pCur ⊆ W ∪ F.charged ∪ F.deferred := by
    intro v hv
    rw [hpCur, hnb0] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hcov.hpPrev_ch)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (hWfut (ivP_mem_runFutureSet C r le_rfl (by omega))))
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
  have hsC' : F'.sCur = none := by rw [hsC, hs]
  have hpC' : F'.pCur = ivP C r 0 := by rw [hpC, hpCur]
  have hP1W : ivP C r 1 ∈ W := hWfut (ivP_mem_runFutureSet C r le_rfl (by omega))
  have hP2W : ivP C r 2 ∈ W := hWfut (ivP_mem_runFutureSet C r (by omega) (by omega))
  have hQ1W : ivQ C r 1 ∈ W := hWfut (ivQ_mem_runFutureSet C r le_rfl (by omega) htri1)
  have hQ2W : ivQ C r 2 ∈ W := hWfut (ivQ_mem_runFutureSet C r (by omega) (by omega) htri2)
  have hQ0_notch : ivQ C r 0 ∉ F'.charged := by
    cases hq : F.qCur with
    | none => exact hW_notch _ (Finset.mem_insert_self _ _) (hq0.2 hq).1
    | some q =>
      have hqe := hq_shared q hq
      have := (F'.hq_sub q (by rw [hqC, hq])).2.2
      rwa [hqe] at this
  have hP1_notch : ivP C r 1 ∉ F'.charged := hW_notch _ hP1W hp1.2.1
  have hP2_notch : ivP C r 2 ∉ F'.charged := hW_notch _ hP2W (hdeepP 2 le_rfl (by omega)).1
  have hQ1_notch : ivQ C r 1 ∉ F'.charged := hW_notch _ hQ1W (hdeepQ 1 le_rfl (by omega)).1
  have hQ2_notch : ivQ C r 2 ∉ F'.charged := hW_notch _ hQ2W (hdeepQ 2 (by omega) (by omega)).1
  have hQ1_notproc : ivQ C r 1 ∉ F.proc := fun h =>
    ((hdeepQ 1 le_rfl (by omega)).2 _ h).2 rfl
  -- the init step
  let qe : ℕ := (unitNbs M.X (ivQ C r 1) ∩ (F'.charged \ insOpt none ∅)).card
  let S : RunInitStep F' F.qCur.isSome F.qCur.isSome false qe :=
    { p1 := ivP C r 1
      q1 := ivQ C r 1
      qNew := ivQ C r 0
      r1 := none
      hprevq := by rw [hqC]
      hmerge_eq := by
        intro h
        obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp h
        rw [hqC, hq, hq_shared q hq]
      hr1_eq := rfl
      hr1_merge_s := fun h => by cases h
      hp1_X := C.mem_X _
      hq1_X := hQ1_X
      hqNew_X := hQ0_X
      hp1_fresh :=
        ⟨by rw [hproc]; exact hp1.1, hP1_notch, hP1_Q0,
          (fun q hq => by rw [hqC] at hq; rw [hq_shared q hq]; exact hP1_Q0.symm),
          (fun u hu => by rw [hsC'] at hu; cases hu)⟩
      hq1_fresh :=
        ⟨by rw [hproc]; exact hQ1_notproc, hQ1_notch, hP1_Q1.symm, hQ0_Q1.symm,
          (fun q hq => by rw [hqC] at hq; rw [hq_shared q hq]; exact hQ0_Q1),
          (fun u hu => by rw [hsC'] at hu; cases hu)⟩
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
      hsCur_not_p1q1 := fun _ u hu => by rw [hsC'] at hu; cases hu
      hqNew_nbs := by
        intro h x hx hd
        have hn : F.qCur = none := by
          cases hq : F.qCur with
          | none => rfl
          | some q => rw [hq] at h; cases h
        rw [hproc] at hx
        rw [hpC]; exact (hq0.2 hn).2 x hx hd
      hr1_spec := fun _ h => by cases h }
  have hb : F.qCur.isSome = true ∨ F'.qCur = none := by
    rw [hqC]; cases F.qCur <;> simp
  have hch1 : ∀ v, v ∈ S.nextFrontier.charged ↔ v = ivQ C r 0 ∨ v = F'.pCur ∨ v ∈ F'.charged :=
    initStep_charged_iff S rfl hsC' hb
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
    · exact Finset.mem_union_left _ ((hch1 _).mpr (Or.inr (Or.inr (hch_mono hcov.hpPrev_ch))))
    · exact Finset.mem_union_right _ hdefP
    · exact Finset.mem_union_left _ ((hch1 _).mpr (Or.inl rfl))
  obtain ⟨hcov1, hP1⟩ := outer_initRunFromFrontier_cov C hcov' hP' S
    (by rw [next_intVert]) (fun h => S.hmerge_eq h) hpCur_cov1
  rw [next_intVert] at hcov1
  have hc1 : RunCompl S.nextFrontier W := runCompl_init S hcompl'
  refine ⟨qe, S.nextFrontier, ?_, hproc1, ?_, hP1⟩
  · -- `q_ext1 ≤ 3`
    have h4 := (clean_apex_upper_card_le3_ext C (deg3Idx C r) 0 hdeg1 hdeg2 htri0 htri1 htri2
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
        hrCur_spec := rfl
        hrNext_spec := rfl
        hpPrev_nbs := ?_
        hcompl := ?_
        hfresh := ?_
        hend_sep := hend_sep
        hpE1_ch := ?_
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
          rcases Finset.mem_insert.mp hvm with rfl | hvm
          · exact hvW (Finset.mem_insert_self _ _)
          obtain ⟨-, hj | hj⟩ := (mem_runFutureSet_iff C r _ 0).mp hvm
          · obtain ⟨j, h1, h2, rfl⟩ := hj
            by_cases hj1 : j = 1
            · subst hj1; exact hvP (by rw [hproc1]; exact Finset.mem_insert_self _ _)
            · exact hvW (Finset.mem_insert_of_mem (ivP_mem_runFutureSet C r (by omega) h2))
          · obtain ⟨j, h1, h2, rfl⟩ := hj
            by_cases hj1 : j = 1
            · subst hj1
              exact hvP (by
                rw [hproc1]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            · exact hvW (Finset.mem_insert_of_mem ((mem_runFutureSet_iff C r _ 1).mpr
                ⟨hvX, Or.inr ⟨j, by omega, h2, rfl⟩⟩))
      · exact hc1 v hvX hvm hvP
    · intro y hy
      have hyF := hfut_fresh y hy
      have hne := fut_succ_ne C r hT le_rfl hP12 hQ1_P2 hQ2_Q1 hy
      have hne0 := fut_succ_ne_prev C r hT le_rfl hy
      have hyW : y ∈ W := hWfut (runFutureSet_anti C r _ (Nat.zero_le 1) hy)
      refine ⟨fun hp => ?_, fun hc => ?_⟩
      · rw [hproc1] at hp
        simp only [Finset.mem_insert] at hp
        rcases hp with h | h | h
        · exact hne.1 h
        · exact hne.2 h
        · exact hyF.1 h
      · rcases (hch1 y).mp hc with h | h | h
        · exact hne0.2 h
        · exact hne0.1 (h.trans hpC')
        · exact hW_notch y hyW hyF.2 h
    · intro hc
      rcases (hch1 _).mp hc with h | h | h
      · exact (hend_sep 0 (by omega)).2 h.symm
      · rw [hpC'] at h; exact ivP_ne C r (by omega : 0 < intLen C r + 1) le_rfl h.symm
      · exact hW_notch _ hWE1 hpE1 h
    · intro x hx hxp hxq
      rw [hproc1] at hx
      simp only [Finset.mem_insert] at hx
      rcases hx with h | h | hxF
      · exact absurd h hxp
      · exact absurd h hxq
      · by_cases hx0 : x = F.pCur
        · exact Or.inl ((hch1 _).mpr (Or.inr (Or.inl (hx0.trans hpC.symm))))
        · exact Or.inr (fun j h1 h2 => ((hdeepQ j h1 h2).2 x hxF).1)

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

/-- **Clean-Run Entry after an `M1` edge (`cleanRunCore_init_fromM1`), interval level.**
`M1OutFrontier` analogue of `cleanRunCore_init`: complement-charges everything outside
`{q_0, p_{D+1}} ∪ runFutureSet C r D 0` (`outer_complChargeM1Out`), constructs the
`M1RunInitStep` (`p1 = p_1`, `q1 = q_1`, `qB = q_0`, no flank, `in_m1_sel = false`) — ALL
geometric fields proved — and establishes `CleanRunCore C r D 1`. -/
theorem cleanRunCore_init_fromM1 {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {F : M1OutFrontier M} {P : List DP14}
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
      q ≠ ivQ C r 0 ∧ q ≠ ivP C r (intLen C r + 1) ∧ q ∉ runFutureSet C r (intLen C r) 0 ∧
      dist (ivP C r 1) q ≠ 1 ∧ dist (ivQ C r 1) q ≠ 1)
    (hend_sep : ∀ j, j + 2 ≤ intLen C r →
      dist (ivQ C r j) (ivP C r (intLen C r + 1)) ≠ 1 ∧ ivQ C r j ≠ ivP C r (intLen C r + 1))
    (hpE1 : ivP C r (intLen C r + 1) ∉ F.charged)
    (st1_is_2 : Bool) (qb_ext : ℕ) :
    ∃ (q_ext1 : ℕ) (F1 : RunFrontier M), q_ext1 ≤ 3 ∧
      F1.proc = insert (ivP C r 1) (insert (ivQ C r 1) (insert (ivQ C r 0) F.proc)) ∧
      CleanRunCore C r (intLen C r) 1 F1 ∧
      SoundPool10 F1 (poolInitRunFromM1 false false st1_is_2 q_ext1 qb_ext P) := by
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
  have hQ1_P2 : ivQ C r 1 ≠ ivP C r 2 := fun h => by
    have hd : dist (ivQ C r 1) (ivP C r 2) = 1 := (Finset.mem_filter.mp hpRq).2
    rw [h, dist_self] at hd; norm_num at hd
  have hP1_Q0 : ivP C r 1 ≠ ivQ C r 0 := fun h => by
    have hd := (ivQ_dists C r 0).2
    rw [h, dist_self] at hd; norm_num at hd
  have hP1_Q1 : ivP C r 1 ≠ ivQ C r 1 := fun h => by
    have hd := (ivQ_dists C r 1).1
    rw [h, dist_self] at hd; norm_num at hd
  -- complement charging outside `W`
  let W : Finset Plane := insert (ivQ C r 0)
    (insert (ivP C r (intLen C r + 1)) (runFutureSet C r (intLen C r) 0))
  have hWfut : ∀ {y}, y ∈ runFutureSet C r (intLen C r) 0 → y ∈ W :=
    fun h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
  have hWE1 : ivP C r (intLen C r + 1) ∈ W :=
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  obtain ⟨F', hproc, hch, hpC, hqC, -, hcov', hP', hcompl'⟩ := outer_complChargeM1Out C hcov hP W
  have hW_notch : ∀ y ∈ W, y ∉ F.charged → y ∉ F'.charged := by
    intro y hyW hyc hy'
    rw [hch] at hy'
    rcases Finset.mem_union.mp hy' with h | h
    · exact hyc h
    · exact (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ hyW)))
  have hpC' : F'.pCur = ivP C r 0 := by rw [hpC, hpCur]
  have hP1W : ivP C r 1 ∈ W := hWfut (ivP_mem_runFutureSet C r le_rfl (by omega))
  have hP2W : ivP C r 2 ∈ W := hWfut (ivP_mem_runFutureSet C r (by omega) (by omega))
  have hQ1W : ivQ C r 1 ∈ W := hWfut (ivQ_mem_runFutureSet C r le_rfl (by omega) htri1)
  have hQ2W : ivQ C r 2 ∈ W := hWfut (ivQ_mem_runFutureSet C r (by omega) (by omega) htri2)
  have hQ0_notch : ivQ C r 0 ∉ F'.charged := hW_notch _ (Finset.mem_insert_self _ _) hq0.2.1
  have hP1_notch : ivP C r 1 ∉ F'.charged := hW_notch _ hP1W hp1.2.1
  have hP2_notch : ivP C r 2 ∉ F'.charged := hW_notch _ hP2W (hdeepP 2 le_rfl (by omega)).1
  have hQ1_notch : ivQ C r 1 ∉ F'.charged := hW_notch _ hQ1W (hdeepQ 1 le_rfl (by omega)).1
  have hQ2_notch : ivQ C r 2 ∉ F'.charged := hW_notch _ hQ2W (hdeepQ 2 (by omega) (by omega)).1
  have hQ1_notproc : ivQ C r 1 ∉ F.proc := fun h =>
    ((hdeepQ 1 le_rfl (by omega)).2 _ h).2 rfl
  have hqL' : ∀ q, F'.qLeft = some q →
      q ≠ ivQ C r 0 ∧ q ≠ ivP C r (intLen C r + 1) ∧ q ∉ runFutureSet C r (intLen C r) 0 ∧
      dist (ivP C r 1) q ≠ 1 ∧ dist (ivQ C r 1) q ≠ 1 :=
    fun q hq => hqL q (by rw [← hqC]; exact hq)
  -- the init step
  let qe : ℕ := (unitNbs M.X (ivQ C r 1) ∩ (F'.charged \ insOpt none ∅)).card
  let S : M1RunInitStep F' false false st1_is_2 qe qb_ext :=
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
          (fun q hq h => (hqL' q hq).2.2.1
            (by rw [h]; exact ivP_mem_runFutureSet C r le_rfl (by omega)))⟩
      hq1_fresh :=
        ⟨(by rw [hproc]; exact hQ1_notproc), hQ1_notch, hP1_Q1.symm, hQ0_Q1.symm,
          (fun q hq h => (hqL' q hq).2.2.1
            (by rw [h]; exact ivQ_mem_runFutureSet C r le_rfl (by omega) htri1))⟩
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
      hqB_ext := fun h => by cases h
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
      rcases Finset.mem_insert.mp hvW with h | hvW
      · exact absurd (by rw [← h]; exact hdv) (hend_sep 0 (by omega)).1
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
  refine ⟨qe, S.nextFrontier, ?_, hproc1, ?_, hP1⟩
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
        hrCur_spec := rfl
        hrNext_spec := rfl
        hpPrev_nbs := ?_
        hcompl := ?_
        hfresh := ?_
        hend_sep := hend_sep
        hpE1_ch := ?_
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
          rcases Finset.mem_insert.mp hvm with rfl | hvm
          · exact hvW (Finset.mem_insert_self _ _)
          obtain ⟨-, hj | hj⟩ := (mem_runFutureSet_iff C r _ 0).mp hvm
          · obtain ⟨j, h1, h2, rfl⟩ := hj
            by_cases hj1 : j = 1
            · subst hj1; exact hvP (by rw [hproc1]; exact Finset.mem_insert_self _ _)
            · exact hvW (Finset.mem_insert_of_mem (ivP_mem_runFutureSet C r (by omega) h2))
          · obtain ⟨j, h1, h2, rfl⟩ := hj
            by_cases hj1 : j = 1
            · subst hj1
              exact hvP (by
                rw [hproc1]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            · exact hvW (Finset.mem_insert_of_mem ((mem_runFutureSet_iff C r _ 1).mpr
                ⟨hvX, Or.inr ⟨j, by omega, h2, rfl⟩⟩))
      · exact hc1 v hvX hvm hvP
    · intro y hy
      have hyF := hfut_fresh y hy
      have hne := fut_succ_ne C r hT le_rfl hP12 hQ1_P2 hQ2_Q1 hy
      have hne0 := fut_succ_ne_prev C r hT le_rfl hy
      have hy0 : y ∈ runFutureSet C r (intLen C r) 0 := runFutureSet_anti C r _ (Nat.zero_le 1) hy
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
    · intro hc
      rcases (hch1 _).mp hc with h | h | h | h
      · exact (hend_sep 0 (by omega)).2 h.symm
      · rw [hpC'] at h; exact ivP_ne C r (by omega : 0 < intLen C r + 1) le_rfl h.symm
      · exact (hqL' _ h).2.1 rfl
      · exact hW_notch _ hWE1 hpE1 h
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

/-! ## Section 4: Run Extraction (`extractRunToFrontier`, `extractRunToOpen6`, `extractRunToM1In`) -/

lemma ivQ_mem_X {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) {j : ℕ} (htri : isTriEdge M.X C (intVert C r j)) :
    ivQ C r j ∈ M.X := by
  have h : qInt (C.poly.v (intVert C r j)) (C.poly.v (C.poly.next (intVert C r j))) ∈ M.X := htri
  rwa [next_intVert] at h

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

private lemma mem_extractPbCharged_iff {M : MinimalCounterexample19_72} {F : RunFrontier M}
    (hs : F.sPrev = none) (hr : F.rCur = none) (ht : F.tPrev = none) (v : Plane) :
    v ∈ extractPbCharged F none false ↔ v = F.pPrev ∨ v = F.qPrev ∨ v ∈ F.charged := by
  classical
  simp [extractPbCharged, mem_insOpt_iff, hs, hr, ht]

/-- **Closing step of a clean run** (`RunExtractPbStep`) at the last column `m` (`E = m + 2`):
`pB = p_{m+1}` (degree 4, tri-tri), `qB = q_{m+1}`, no flank (`sM = none`). ALL geometric fields
proved from `CleanRunCore`. -/
noncomputable def cleanExtractStep {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {m : ℕ} {F : RunFrontier M}
    (hinv : CleanRunCore C r (m + 2) m F)
    (hdeg1 : (unitNbs M.X (ivP C r (m + 1))).card = 4)
    (htri0 : isTriEdge M.X C (intVert C r m))
    (htri1 : isTriEdge M.X C (intVert C r (m + 1)))
    (M_ge_2 st3 : Bool) :
    RunExtractPbStep F M_ge_2 false false false false st3 false :=
  { pB := ivP C r (m + 1)
    qB := ivQ C r (m + 1)
    sM := none
    hpB_X := C.mem_X _
    hqB_X := ivQ_mem_X C r htri1
    hs_eq := by rw [hinv.hsPrev_spec]; simp
    hr_eq := by rw [hinv.hrCur_spec]; rfl
    ht_eq := by rw [hinv.htPrev_spec]; rfl
    hsM_eq := rfl
    hpB_fresh := by
      have hf := hinv.hfresh _ (ivP_mem_runFutureSet C r (E := m + 2) (m := m) le_rfl (by omega))
      refine ⟨hf.1, fun h => ?_⟩
      rcases (mem_extractPbCharged_iff hinv.hsPrev_spec hinv.hrCur_spec hinv.htPrev_spec _).mp h
        with h | h | h
      · exact hf.1 (h ▸ F.hp_mem)
      · exact hf.1 (h ▸ F.hq_mem)
      · exact hf.2 h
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
       (fun u h => by rw [hinv.hrCur_spec] at h; cases h),
       (fun t0 h => by rw [hinv.htPrev_spec] at h; cases h),
       (fun _ h => by cases h)⟩
    hqB_fresh := by
      classical
      have hf := hinv.hfresh _ (ivQ_mem_runFutureSet C r (E := m + 2) (m := m) le_rfl (by omega) htri1)
      have hne : ivQ C r (m + 1) ≠ ivP C r (m + 1) := fun h => by
        have hd := (ivQ_dists C r (m + 1)).1
        rw [h, dist_self] at hd; norm_num at hd
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases Finset.mem_insert.mp h with h | h
        · exact hne h
        · exact hf.1 h
      · rcases (mem_extractPbCharged_iff hinv.hsPrev_spec hinv.hrCur_spec hinv.htPrev_spec _).mp h
          with h | h | h
        · exact hf.1 (h ▸ F.hp_mem)
        · exact hf.1 (h ▸ F.hq_mem)
        · exact hf.2 h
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
    hsM_spec := fun _ h => by cases h }

/-- **Clean-Run Exit to a Standard Frontier (`cleanRunCore_extract_std`), interval level.**
From `CleanRunCore C r (m + 2) m F` (last column `m`, end vertex `p_E = p_{m+2}` whose neighbor
set is exactly `{p_{m+1}, p_{m+3}, q_{m+1}}`), fires `outer_extractRunToFrontier_preSet_cov` with
`Sw = ∅` and **`end_ext = 0`**: the result is a standard frontier at `p_{m+2}` with
`qCur = some q_{m+1}`, `sCur = none`, `preSet = ∅`. -/
theorem cleanRunCore_extract_std {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {m : ℕ} {F : RunFrontier M} {P : List DP10}
    (hinv : CleanRunCore C r (m + 2) m F) (hP : SoundPool10 F P)
    (hdeg1 : (unitNbs M.X (ivP C r (m + 1))).card = 4)
    (htri0 : isTriEdge M.X C (intVert C r m))
    (htri1 : isTriEdge M.X C (intVert C r (m + 1)))
    (hnbE : unitNbs M.X (ivP C r (m + 2)) =
      {ivP C r (m + 1), ivP C r (m + 3), ivQ C r (m + 1)})
    (M_ge_2 st3 : Bool) :
    ∃ F' : Frontier M,
      F'.proc = insert (ivP C r (m + 2)) (insert (ivP C r (m + 1)) F.proc) ∧
      F'.pCur = ivP C r (m + 2) ∧ F'.qCur = some (ivQ C r (m + 1)) ∧
      F'.sCur = none ∧ F'.preSet = ∅ ∧
      FrontierCov C F' (intVert C r (m + 2)) ∧
      SoundPool13 F'
        (poolExtractRunToFrontier M_ge_2 false false false false st3 false 0 P) := by
  classical
  have hE := hinv.hend
  have hpPrev : F.pPrev = ivP C r m := hinv.hpPrev
  have hqPrev : F.qPrev = ivQ C r m := hinv.hqPrev
  let S := cleanExtractStep C r hT hinv hdeg1 htri0 htri1 M_ge_2 st3
  have hnbK := nb_deg4 C r m hdeg1 htri0 htri1
  have hchS : ∀ v, v ∈ S.nextFrontier.charged ↔ v = F.pPrev ∨ v = F.qPrev ∨ v ∈ F.charged := by
    intro v
    show v ∈ extractPbCharged F none false ↔ _
    exact mem_extractPbCharged_iff hinv.hsPrev_spec hinv.hrCur_spec hinv.htPrev_spec v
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
  have hnn : C.poly.next (C.poly.next (intVert C r m)) = intVert C r (m + 2) := by
    rw [next_intVert, next_intVert]
  have hPE_QK : ivP C r (m + 2) ≠ ivQ C r (m + 1) := fun h => by
    have hd := (ivQ_dists C r (m + 1)).2
    rw [h, dist_self] at hd; norm_num at hd
  have hPE1_notS : ivP C r (m + 3) ∉ S.nextFrontier.charged := by
    intro hc
    rcases (hchS _).mp hc with h | h | h
    · rw [hpPrev] at h; exact ivP_ne C r (by omega : m < m + 3) (by omega) h.symm
    · rw [hqPrev] at h; exact (hinv.hend_sep m le_rfl).2 h.symm
    · exact hinv.hpE1_ch h
  have hfut_notS : ∀ y ∈ runFutureSet C r (m + 2) m, y ∉ S.nextFrontier.charged := by
    intro y hy hc
    have hyF := hinv.hfresh y hy
    rcases (hchS _).mp hc with h | h | h
    · exact hyF.1 (h ▸ F.hp_mem)
    · exact hyF.1 (h ▸ F.hq_mem)
    · exact hyF.2 h
  have htarget : ∀ v, (v = ivP C r (m + 2) ∨ v = ivQ C r (m + 1) ∨ v = ivP C r (m + 1) ∨
      v ∈ S.nextFrontier.charged) →
      v ∈ insert (C.poly.v (C.poly.next (C.poly.next (intVert C r m))))
        (insert S.qB (insOpt (if false then S.sM else none)
          (insert S.pB S.nextFrontier.charged))) := by
    intro v hv
    rw [hnn]
    show v ∈ insert (ivP C r (m + 2)) (insert (ivQ C r (m + 1)) (insOpt none
      (insert (ivP C r (m + 1)) S.nextFrontier.charged)))
    simp only [Finset.mem_insert, mem_insOpt_iff]
    tauto
  obtain ⟨F', h1, -, h3, h4, h5, h6, hcov', hP'⟩ :=
    outer_extractRunToFrontier_preSet_cov (end_ext := 0) C hinv.hcov hP S ∅
      (Finset.empty_subset _) (Finset.empty_subset _)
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
      (by intro u h; have h' : (none : Option Plane) = some u := h; cases h')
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
        have hch' : v ∈ S.nextFrontier.charged := (Finset.mem_sdiff.mp hch).1
        have hnb' : v ∈ unitNbs M.X (ivP C r (m + 2)) := hnb
        rw [hnbE] at hnb'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hnb'
        rcases hnb' with rfl | rfl | rfl
        · exact hfut_notS _ hPK_fut hch'
        · exact hPE1_notS hch'
        · exact hfut_notS _ hQK_fut hch')
      (by intro u h; have h' : (none : Option Plane) = some u := h; cases h')
      (by intro u h; rw [hinv.hrNext_spec] at h; cases h)
      (by
        rintro x (hact | hx)
        · rcases hact with h | h | h
          · -- `x = p_m`
            subst h
            intro v hv
            have h3 := hinv.hpPrev_nbs hv
            simp only [Finset.mem_insert] at h3
            rcases h3 with h3 | h3 | h3
            · exact htarget v (Or.inr (Or.inr (Or.inl h3)))
            · exact htarget v (Or.inr (Or.inr (Or.inr ((hchS v).mpr (Or.inr (Or.inl h3))))))
            · exact htarget v (Or.inr (Or.inr (Or.inr ((hchS v).mpr (Or.inr (Or.inr h3))))))
          · -- `x = q_m`
            subst h
            intro v hv
            have hvX : v ∈ M.X := (Finset.mem_filter.mp hv).1
            have hdv : dist (ivQ C r m) v = 1 := by
              have := (Finset.mem_filter.mp hv).2; rwa [hqPrev] at this
            by_cases hvE1 : v = ivP C r (m + 2 + 1)
            · exact absurd (hvE1 ▸ hdv) (hinv.hend_sep m le_rfl).1
            by_cases hvW : v ∈ runFutureSet C r (m + 2) m
            · obtain ⟨-, hj | hj⟩ := (mem_runFutureSet_iff C r (m + 2) m).mp hvW
              · obtain ⟨j, hj1, hj2, rfl⟩ := hj
                by_cases hj' : j = m + 1
                · subst hj'; exact htarget _ (Or.inr (Or.inr (Or.inl rfl)))
                · have hj'' : j = m + 2 := by omega
                  subst hj''; exact htarget _ (Or.inl rfl)
              · obtain ⟨j, hj1, hj2, rfl⟩ := hj
                have hj' : j = m + 1 := by omega
                subst hj'; exact htarget _ (Or.inr (Or.inl rfl))
            by_cases hvP : v ∈ F.proc
            · by_cases hvp : v = F.pPrev
              · exact htarget v (Or.inr (Or.inr (Or.inr ((hchS v).mpr (Or.inl hvp)))))
              · by_cases hvq : v = F.qPrev
                · exact htarget v (Or.inr (Or.inr (Or.inr ((hchS v).mpr (Or.inr (Or.inl hvq))))))
                · rcases hinv.hproc_ch v hvP hvp hvq with hc | hfar
                  · exact htarget v (Or.inr (Or.inr (Or.inr ((hchS v).mpr (Or.inr (Or.inr hc))))))
                  · exact absurd (by rwa [dist_comm]) (hfar m le_rfl (by omega))
            · have hcd := hinv.hcompl v hvX (fun h => by
                rcases Finset.mem_insert.mp h with h | h
                · exact hvE1 h
                · exact hvW h) hvP
              rcases Finset.mem_union.mp hcd with hc | hd
              · exact htarget v (Or.inr (Or.inr (Or.inr ((hchS v).mpr (Or.inr (Or.inr hc))))))
              · rcases (mem_runDeferred_iff F v).mp hd with h | h | h | h | h | h
                · exact absurd (h ▸ F.hp_mem) hvP
                · exact absurd (h ▸ F.hq_mem) hvP
                · rw [hinv.htPrev_spec] at h; cases h
                · rw [hinv.hsPrev_spec] at h; cases h
                · rw [hinv.hrCur_spec] at h; cases h
                · rw [hinv.hrNext_spec] at h; cases h
          · rw [hinv.htPrev_spec] at h; cases h
        · -- `x = p_{m+1}`
          have hx' : x = ivP C r (m + 1) := hx
          subst hx'
          intro v hv
          rw [hnbK] at hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact htarget _ (Or.inr (Or.inr (Or.inr ((hchS _).mpr (Or.inl hpPrev.symm)))))
          · exact htarget _ (Or.inl rfl)
          · exact htarget _ (Or.inr (Or.inr (Or.inr ((hchS _).mpr (Or.inr (Or.inl hqPrev.symm))))))
          · exact htarget _ (Or.inr (Or.inl rfl)))
  rw [hnn] at h1 h3 hcov'
  exact ⟨F', h1, h3, h4, h5, h6, hcov', hP'⟩

/-- **Clean-Run Exit to an Open-Left Corner Frontier (`cleanRunCore_extract_open6`).**
In the conservative `p/q` model the open-left extraction needs NO geometry: the active column
`(p_m, q_m)` becomes `(pM, qM)` of an `Open6Frontier` with no deferred flank, `Open6Cov` at
`p_m`, the same processed set, and the complement coverage / freshness facts of `CleanRunCore`
remain available on `F` itself. -/
theorem cleanRunCore_extract_open6 {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) {E m : ℕ} {F : RunFrontier M} {P : List DP10}
    (hinv : CleanRunCore C r E m F) (hP : SoundPool10 F P) (L4_ge_2 : Bool) :
    ∃ F' : Open6Frontier M false,
      F'.proc = F.proc ∧ F'.pM = ivP C r m ∧ F'.qM = some (ivQ C r m) ∧ F'.sM = none ∧
      Open6Cov C F' (intVert C r m) ∧
      SoundPool6 F' (poolExtractRunToOpen6 L4_ge_2 false false false false P) := by
  obtain ⟨F', h1, h2, h3, h4, hcov, hP'⟩ :=
    outer_extractRunToOpen6_cov C hinv.hcov hP (L4_ge_2 := L4_ge_2) (has_R_km2 := false)
      (has_R_km1 := false) (has_L_km1 := false) (t_km2_ex := false) none
      (by rw [hinv.hsPrev_spec]; simp)
      (by rw [hinv.hrCur_spec]; rfl)
      (by rw [hinv.htPrev_spec]; rfl)
      rfl
      (fun _ h => by cases h)
      (fun u h => by rw [hinv.hrNext_spec] at h; cases h)
      (fun t0 h => by rw [hinv.htPrev_spec] at h; cases h)
  exact ⟨F', h1, h2.trans hinv.hpPrev, by rw [h3, hinv.hqPrev], h4, hcov, hP'⟩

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

/-- Every unit neighbor of an apex `q_j` (`m ≤ j < m + 2`) at the last column is `p_{m+3}`, a
reserved future vertex, an active vertex, or already charged. -/
private lemma clean_q_nbs {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) {m : ℕ} {F : RunFrontier M}
    (hinv : CleanRunCore C r (m + 2) m F) {j : ℕ} (hj : m ≤ j) (hj' : j < m + 2)
    {v : Plane} (hv : v ∈ unitNbs M.X (ivQ C r j)) :
    v = ivP C r (m + 3) ∨ v ∈ runFutureSet C r (m + 2) m ∨ v = F.pPrev ∨ v = F.qPrev ∨
      v ∈ F.charged := by
  classical
  have hvX : v ∈ M.X := (Finset.mem_filter.mp hv).1
  have hdv : dist (ivQ C r j) v = 1 := (Finset.mem_filter.mp hv).2
  by_cases hvE1 : v = ivP C r (m + 2 + 1)
  · exact Or.inl hvE1
  by_cases hvW : v ∈ runFutureSet C r (m + 2) m
  · exact Or.inr (Or.inl hvW)
  by_cases hvp : v = F.pPrev
  · exact Or.inr (Or.inr (Or.inl hvp))
  by_cases hvq : v = F.qPrev
  · exact Or.inr (Or.inr (Or.inr (Or.inl hvq)))
  refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
  by_cases hvP : v ∈ F.proc
  · rcases hinv.hproc_ch v hvP hvp hvq with hc | hfar
    · exact hc
    · exact absurd (by rwa [dist_comm]) (hfar j hj hj')
  · have hcd := hinv.hcompl v hvX (fun h => by
      rcases Finset.mem_insert.mp h with h | h
      · exact hvE1 h
      · exact hvW h) hvP
    rcases Finset.mem_union.mp hcd with hc | hd
    · exact hc
    · rcases (mem_runDeferred_iff F v).mp hd with h | h | h | h | h | h
      · exact absurd h hvp
      · exact absurd h hvq
      · rw [hinv.htPrev_spec] at h; cases h
      · rw [hinv.hsPrev_spec] at h; cases h
      · rw [hinv.hrCur_spec] at h; cases h
      · rw [hinv.hrNext_spec] at h; cases h

/-- Every unit neighbor of an active vertex (`p_m`, `q_m`) or of `p_{m+1}` at the last column
lies in `{p_{m+2}, q_{m+1}, p_{m+1}, p_m, q_m} ∪ F.charged`. -/
private lemma clean_act_nbs {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) {m : ℕ} {F : RunFrontier M}
    (hinv : CleanRunCore C r (m + 2) m F)
    (hdeg1 : (unitNbs M.X (ivP C r (m + 1))).card = 4)
    (htri0 : isTriEdge M.X C (intVert C r m))
    (htri1 : isTriEdge M.X C (intVert C r (m + 1)))
    {x : Plane} (hx : runIsActive F x ∨ x = ivP C r (m + 1))
    {v : Plane} (hv : v ∈ unitNbs M.X x) :
    v = ivP C r (m + 2) ∨ v = ivQ C r (m + 1) ∨ v = ivP C r (m + 1) ∨ v = F.pPrev ∨
      v = F.qPrev ∨ v ∈ F.charged := by
  classical
  rcases hx with hact | hx
  · rcases hact with h | h | h
    · subst h
      have h3 := hinv.hpPrev_nbs hv
      simp only [Finset.mem_insert] at h3
      rcases h3 with h3 | h3 | h3
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h3))))
    · subst h
      rw [hinv.hqPrev] at hv
      rcases clean_q_nbs C r hinv le_rfl (by omega) hv with h | h | h | h | h
      · exact absurd (h ▸ (Finset.mem_filter.mp hv).2) (hinv.hend_sep m le_rfl).1
      · rcases fut_cases C r h with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · rw [hinv.htPrev_spec] at h; cases h
  · subst hx
    rw [nb_deg4 C r m hdeg1 htri0 htri1] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl hinv.hpPrev.symm)))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hinv.hqPrev.symm))))
    · exact Or.inr (Or.inl rfl)

/-- **Clean-Run Exit into an `M1` Junction (`cleanRunCore_extract_m1In`), interval level.**
Same closing column as `cleanRunCore_extract_std`, but the apex `q_{m+1}` over the last edge is
processed as the `qSel` of an `M1InFrontier` at the end junction `p_{m+2} = v (deg3Idx C rM1)`
(`outer_extractRunToM1In_cov` with `st_M_is_3 = true`, i.e. NO bound on the charged upper
neighbors of `q_{m+1}` is needed). -/
theorem cleanRunCore_extract_m1In {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {m : ℕ} {F : RunFrontier M} {P : List DP10}
    (hinv : CleanRunCore C r (m + 2) m F) (hP : SoundPool10 F P)
    (hdeg1 : (unitNbs M.X (ivP C r (m + 1))).card = 4)
    (htri0 : isTriEdge M.X C (intVert C r m))
    (htri1 : isTriEdge M.X C (intVert C r (m + 1)))
    (hnbE : unitNbs M.X (ivP C r (m + 2)) =
      {ivP C r (m + 1), ivP C r (m + 3), ivQ C r (m + 1)})
    (rM1 : Fin (numIntervals C)) (hrM1 : deg3Idx C rM1 = intVert C r (m + 2))
    (M_ge_2 : Bool) :
    ∃ FM : M1InFrontier M,
      FM.proc = insert (ivQ C r (m + 1))
        (insert (ivP C r (m + 2)) (insert (ivP C r (m + 1)) F.proc)) ∧
      M1InCov C FM (deg3Idx C rM1) ∧
      SoundPoolM1In FM (poolExtractRunToM1In M_ge_2 false false false false true P) := by
  classical
  have hE := hinv.hend
  have hpPrev : F.pPrev = ivP C r m := hinv.hpPrev
  have hqPrev : F.qPrev = ivQ C r m := hinv.hqPrev
  let S := cleanExtractStep C r hT hinv hdeg1 htri0 htri1 M_ge_2 true
  have hE_eq : C.poly.v (deg3Idx C rM1) = ivP C r (m + 2) := by rw [hrM1]
  have hchS : ∀ v, v ∈ S.nextFrontier.charged ↔ v = F.pPrev ∨ v = F.qPrev ∨ v ∈ F.charged := by
    intro v
    show v ∈ extractPbCharged F none false ↔ _
    exact mem_extractPbCharged_iff hinv.hsPrev_spec hinv.hrCur_spec hinv.htPrev_spec v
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
  have hPE_QK : ivP C r (m + 2) ≠ ivQ C r (m + 1) := fun h => by
    have hd := (ivQ_dists C r (m + 1)).2
    rw [h, dist_self] at hd; norm_num at hd
  have hPE1_notS : ivP C r (m + 3) ∉ S.nextFrontier.charged := by
    intro hc
    rcases (hchS _).mp hc with h | h | h
    · rw [hpPrev] at h; exact ivP_ne C r (by omega : m < m + 3) (by omega) h.symm
    · rw [hqPrev] at h; exact (hinv.hend_sep m le_rfl).2 h.symm
    · exact hinv.hpE1_ch h
  have hfut_notS : ∀ y ∈ runFutureSet C r (m + 2) m, y ∉ S.nextFrontier.charged := by
    intro y hy hc
    have hyF := hinv.hfresh y hy
    rcases (hchS _).mp hc with h | h | h
    · exact hyF.1 (h ▸ F.hp_mem)
    · exact hyF.1 (h ▸ F.hq_mem)
    · exact hyF.2 h
  have hmem : ∀ v, (v = ivP C r (m + 2) ∨ v = ivQ C r (m + 1) ∨ v = ivP C r (m + 1) ∨
      v = F.pPrev ∨ v = F.qPrev ∨ v ∈ F.charged) →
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
       (fun u h => by rw [hinv.hrCur_spec] at h; cases h),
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
        · exact Or.inl (hmem v (clean_act_nbs C r hinv hdeg1 htri0 htri1 (Or.inl hx) hv))
        · exact Or.inl (hmem v (clean_act_nbs C r hinv hdeg1 htri0 htri1 (Or.inr hx) hv))
        · have hx' : x = ivQ C r (m + 1) := hx
          subst hx'
          rcases clean_q_nbs C r hinv (j := m + 1) (by omega) (by omega) hv with h | h | h | h | h
          · right
            rw [h]
            refine Finset.mem_filter.mpr ⟨C.mem_X _, ?_⟩
            exact ivP_edge C r (m + 2)
          · rcases fut_cases C r h with h | h | h
            · exact Or.inl (hmem v (Or.inl h))
            · exact Or.inl (hmem v (Or.inr (Or.inl h)))
            · exact Or.inl (hmem v (Or.inr (Or.inr (Or.inl h))))
          · exact Or.inl (hmem v (Or.inr (Or.inr (Or.inr (Or.inl h)))))
          · exact Or.inl (hmem v (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
          · exact Or.inl (hmem v (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))
  rw [hE_eq] at h1
  exact ⟨FM, h1, hcov', hP'⟩

/-! ## Section 5: Window-Level Entry / Exit (`PreBodyStd` / `WinInv2 → CleanRunInv → WinInv2`) -/

private lemma cycShift_succ' {K : ℕ} (hK : 0 < K) (r0 : Fin K) (m : ℕ) :
    cycShift hK r0 (m + 1) = cycNext hK (cycShift hK r0 m) := by
  rw [← cycShift_add hK r0 m 1, ← cycNext_eq_cycShift_one hK]

private lemma blockOf_succ (la t : Nat) : blockOf la (t + 1) = blockOf la t + 1 := by
  by_cases hla : la = 1 <;> simp [blockOf, hla]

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

/-- **Clean-Run Entry from a Standard Frontier (`cleanRunInv_init_fromFrontier`), window level.**
From `PreBodyStd … t F` (the output of `winInv2_prep_nonM1_std`) with `F.sCur = none` on a clean
interval of length `D ≥ 3` whose successor block exists in the window, builds the first clean
column: `CleanRunInv … t D 1 F1` and `SoundPool10 F1 (poolInitRunFromFrontier qa qa false q_ext1 P)`
with `q_ext1 ≤ 3`. ALL freshness / separation / coverage hypotheses of `cleanRunCore_init` are
discharged from `PreBodyStd` and `WindowChordFree`. -/
theorem cleanRunInv_init_fromFrontier {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hnext : blockOf rule.la t + 1 < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length)
    {F : Frontier M} {P : List DP13}
    (hpb : PreBodyStd C nodeGeom r0 rule t F) (hP : SoundPool13 F P)
    (hs : F.sCur = none)
    (hD : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card = 4)
    (hdeg2 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 2)).card = 4)
    (htri : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j)) :
    ∃ (q_ext1 : ℕ) (F1 : RunFrontier M), q_ext1 ≤ 3 ∧
      CleanRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 1 F1 ∧
      SoundPool10 F1 (poolInitRunFromFrontier F.qCur.isSome F.qCur.isSome false q_ext1 P) := by
  classical
  have hT := hg.hT_bound t ht hnm1
  have hb := blockOf_lt (nodeGeom := nodeGeom) ht
  have hbm1 : ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'hb).isM1 =
      false := by
    rw [ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht]; exact hnm1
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
  have hp1E := next_p1 (C := C) (nodeGeom := nodeGeom) (r0 := r0) ht hnext
  obtain ⟨qe, F1, hqe, hproc1, hcore, hP1⟩ :=
    cleanRunCore_init C (cycShift (numIntervals_pos C) r0 t) hT
      (by rw [h0]; exact hpb.hcov) hP hpb.hpre_empty hs hD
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
      (fun j hjD => by
        have h := hcf (i := blockOf rule.la t) (j := blockOf rule.la t + 1) (Nat.lt_succ_self _)
          hnext (interval_q_leftDeep hg ht hnm1 hjD (htri j (by omega))) hp1E
          (nonModeled_deep_p1 _ hb hbm1)
        exact ⟨h.2.1, h.2.2⟩)
      (by
        intro hch
        have hfut : ivP C (cycShift (numIntervals_pos C) r0 t)
            (intLen C (cycShift (numIntervals_pos C) r0 t) + 1) ∈
            futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
              (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t) :=
          (mem_futureSelSet_iff C _ _ _ _).mpr
            ⟨C.mem_X _, _, hnext, .p1, Nat.le_succ _, hp1E⟩
        exact Finset.disjoint_left.mp hpb.hdisj hch hfut)
  refine ⟨qe, F1, hqe, ⟨hcore, ?_⟩, hP1⟩
  rw [hproc1]
  have hown' : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F.proc :=
    ownedBefore_step_of_mem C hb hpb.hown (fun _ => ⟨.deep, by
      rw [shiftVert_winOffExt_blockOf C r0 (la := rule.la) (k := rule.nodes.length) ht.le, ← h0]
      exact interval_p_leftDeep hg ht hnm1 (by omega)⟩)
  exact ownedBefore_insert C
    (ownedBefore_insert C hown' (Or.inr (own_q hg ht hnm1 (by omega) (htri 1 (by omega)))))
    (Or.inr (own_p hg ht hnm1 (by omega)))

/-- **Clean-Run Exit to a Standard Junction (`cleanRunInv_extract_std`), window level.**
At the last column `m = D - 2` of a clean interval, closes `p_{D-1}` (degree 4) and lands on the
end junction `p_D` with `qCur = some q_{D-1}`, `sCur = none`, `preSet = ∅`, `end_ext = 0`, then
restores `WinInv2 … em_out (t + 1) (.std F')` (`em_out ≠ 2`) via `winInv2_finish_nonM1_std`. -/
theorem cleanRunInv_extract_std {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {E m : ℕ} {F : RunFrontier M} {P : List DP10}
    (hinv : CleanRunInv C nodeGeom r0 rule t E m F) (hP : SoundPool10 F P)
    (hE : E = m + 2) (hED : E = intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1))).card = 4)
    (htri0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) m))
    (htri1 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 1)))
    (M_ge_2 st3 : Bool) {em_out : Nat} (hem2 : em_out ≠ 2) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F') ∧
      SoundJuncPool (.std F')
        (.std (poolExtractRunToFrontier M_ge_2 false false false false st3 false 0 P)) ∧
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
  obtain ⟨F1, hproc1, hpCur1, hqCur1, hsCur1, hpre1, hcov1, hP1⟩ :=
    cleanRunCore_extract_std C _ hT hinv.core hP hdeg1 htri0 htri1 hnbE M_ge_2 st3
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
  exact winInv2_finish_nonM1_std hg hcf ht hnm1 (tL_out := true) htL.symm hem2
    (fun _ => hsCur1) hown1 hFcov1
    (by rw [hqCur1]; rfl)
    (fun u h => by rw [hsCur1] at h; cases h)
    (by rw [hpre1]; exact Finset.empty_subset _)
    (by rw [hpre1]; exact Finset.disjoint_empty_left _)
    hP1

/-- **Clean-Run Exit to an Open-Left Corner Frontier (`cleanRunInv_extract_open6`), window level:**
`cleanRunCore_extract_open6` plus the transported `OwnedBefore` ownership of the processed set. -/
theorem cleanRunInv_extract_open6 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    {t E m : ℕ} {F : RunFrontier M} {P : List DP10}
    (hinv : CleanRunInv C nodeGeom r0 rule t E m F) (hP : SoundPool10 F P) (L4_ge_2 : Bool) :
    ∃ F' : Open6Frontier M false,
      F'.proc = F.proc ∧
      F'.pM = ivP C (cycShift (numIntervals_pos C) r0 t) m ∧
      F'.qM = some (ivQ C (cycShift (numIntervals_pos C) r0 t) m) ∧ F'.sM = none ∧
      Open6Cov C F' (intVert C (cycShift (numIntervals_pos C) r0 t) m) ∧
      SoundPool6 F' (poolExtractRunToOpen6 L4_ge_2 false false false false P) ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F'.proc := by
  obtain ⟨F', h1, h2, h3, h4, hcov, hP'⟩ := cleanRunCore_extract_open6 C _ hinv.core hP L4_ge_2
  exact ⟨F', h1, h2, h3, h4, hcov, hP', by rw [h1]; exact hinv.hown⟩

/-- **Clean-Run Exit into an `M1` Junction (`cleanRunInv_extract_m1In`), window level.**
At the last column `m = D - 2` of a clean interval whose successor node is `M1`, closes
`p_{D-1}`, processes `q_{D-1}` and the end junction `p_D`, and restores
`WinInv2 … 2 (t + 1) (.m1In Fmi')` via `winInv2_finish_nonM1_m1In`. -/
theorem cleanRunInv_extract_m1In {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht1 : t + 1 < rule.nodes.length)
    (hm1_next : (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true)
    {E m : ℕ} {F : RunFrontier M} {P : List DP10}
    (hinv : CleanRunInv C nodeGeom r0 rule t E m F) (hP : SoundPool10 F P)
    (hE : E = m + 2) (hED : E = intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1))).card = 4)
    (htri0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) m))
    (htri1 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 1)))
    (M_ge_2 : Bool) :
    ∃ Fmi' : M1InFrontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In Fmi') ∧
      SoundJuncPool (.m1In Fmi')
        (.std (poolExtractRunToM1In M_ge_2 false false false false true P)) ∧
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
  obtain ⟨FM, hproc, hcov, hPM⟩ :=
    cleanRunCore_extract_m1In C _ hT hinv.core hP hdeg1 htri0 htri1 hnbE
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

/-- **Clean-Run Entry after an `M1` Edge (`cleanRunInv_init_fromM1`), window level.**
From `WinInv2 … em_in t (.m1 Fm)` (the junction right after an `M1` edge) on a clean interval of
length `D ≥ 3` whose successor block exists in the window, builds the first clean column:
`CleanRunInv … t D 1 F1` with `SoundPool10 F1 (poolInitRunFromM1 false false st1_is_2 q_ext1
qb_ext P)`, `q_ext1 ≤ 3`. The freshness of `p_1`, of all deep interval vertices, of `p_{D+1}`,
and the ownership invariant are discharged from `WinInv` / `WindowChordFree`; the two
`M1`-MODELED facts about the shared apex `q_0` (`hq0`) and the left apex `qLeft` (`hqL`) —
which the window chord certificate does NOT cover — remain explicit hypotheses. -/
theorem cleanRunInv_init_fromM1 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hnext : blockOf rule.la t + 1 < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length)
    {Fm : M1OutFrontier M} {P : List DP14} {em_in : Nat}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.m1 Fm))
    (hD : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card = 4)
    (hdeg2 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 2)).card = 4)
    (htri : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (hq0 : ivQ C (cycShift (numIntervals_pos C) r0 t) 0 ∉ Fm.proc ∧
      ∀ x ∈ Fm.proc, dist x (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) = 1 →
        x = Fm.pCur ∨ Fm.qLeft = some x)
    (hqL : ∀ q, Fm.qLeft = some q →
      q ≠ ivQ C (cycShift (numIntervals_pos C) r0 t) 0 ∧
      q ≠ ivP C (cycShift (numIntervals_pos C) r0 t)
        (intLen C (cycShift (numIntervals_pos C) r0 t) + 1) ∧
      q ∉ runFutureSet C (cycShift (numIntervals_pos C) r0 t)
        (intLen C (cycShift (numIntervals_pos C) r0 t)) 0 ∧
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 1) q ≠ 1)
    (st1_is_2 : Bool) (qb_ext : ℕ) :
    ∃ (q_ext1 : ℕ) (F1 : RunFrontier M), q_ext1 ≤ 3 ∧
      CleanRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 1 F1 ∧
      SoundPool10 F1 (poolInitRunFromM1 false false st1_is_2 q_ext1 qb_ext P) := by
  classical
  have hT := hg.hT_bound t ht hnm1
  have hb := blockOf_lt (nodeGeom := nodeGeom) ht
  have hbm1 : ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'hb).isM1 =
      false := by
    rw [ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht]; exact hnm1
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
  have hp1E := next_p1 (C := C) (nodeGeom := nodeGeom) (r0 := r0) ht hnext
  have hstep := winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) ht
  have hnot : ∀ Fmi, (JuncFrontier.m1 Fm : JuncFrontier M) ≠ .m1In Fmi := fun _ h => nomatch h
  have hdisj : Disjoint Fm.charged
      (futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t)) :=
    hinv.hinv.hch_disj hnot
  have hpN := winInv_pNext_fresh hg hcf ht.le hb hcov hinv.hinv.hown
    (fun _ h => nomatch h)
    (fun Fm' hF => by
      cases hF; let hm := hinv.hinv.hm1 Fm rfl
      exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.2.1⟩)
    (fun _ h => nomatch h)
  have hP1_fut : ivP C (cycShift (numIntervals_pos C) r0 t) 1 ∈
      futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t) := by
    refine (mem_futureSelSet_iff C _ _ _ _).mpr ⟨C.mem_X _, _, hb, .p1, le_rfl, ?_⟩
    show RightEndpoint C _ _ _ _ .p1 (C.poly.v (intVert C _ 1))
    rw [intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le 1]
    exact RightEndpoint.p1 (by rw [hstep]; omega)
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
  obtain ⟨qe, F1, hqe, hproc1, hcore, hP1⟩ :=
    cleanRunCore_init_fromM1 C (cycShift (numIntervals_pos C) r0 t) hT
      (by rw [h0]; exact hcov.1) hP hD
      (by
        show (unitNbs M.X (C.poly.v (intVert C _ 0))).card = 3
        rw [h0]; exact deg3Idx_deg C _)
      hdeg1 hdeg2 htri
      ⟨(by rw [hP1eq]; exact hpN.1),
        (fun hc => Finset.disjoint_left.mp hdisj hc hP1_fut),
        (by rw [hP1eq, hcov.1.hpCur]; exact hpN.2.2)⟩
      ⟨hq0.1, (fun hc => Finset.disjoint_left.mp hdisj hc hQ0_fut), hq0.2⟩
      (fun j hj2 hjD => by
        have h := winInv_deep_dist_gt_one hg hcf ht hnm1 hcov hinv.hinv hnot (C.mem_X _)
          (interval_p_rightDeep hg ht hnm1 hj2 hjD)
        exact ⟨h.1, fun x hx => ⟨(h.2 x hx).2.1, (h.2 x hx).2.2⟩⟩)
      (fun j hj1 hjD => by
        have h := winInv_deep_dist_gt_one hg hcf ht hnm1 hcov hinv.hinv hnot
          (ivQ_mem_X C _ (htri j hjD)) (interval_q_rightDeep hg ht hnm1 hj1 hjD (htri j hjD))
        exact ⟨h.1, fun x hx => ⟨(h.2 x hx).2.1, (h.2 x hx).2.2⟩⟩)
      (fun q hq => ⟨(hqL q hq).1, (hqL q hq).2.1, (hqL q hq).2.2.1,
        (by rw [hP1eq, dist_comm]; exact (hpN.2.1 Fm rfl q hq).2), (hqL q hq).2.2.2⟩)
      (fun j hjD => by
        have h := hcf (i := blockOf rule.la t) (j := blockOf rule.la t + 1) (Nat.lt_succ_self _)
          hnext (interval_q_leftDeep hg ht hnm1 hjD (htri j (by omega))) hp1E
          (nonModeled_deep_p1 _ hb hbm1)
        exact ⟨h.2.1, h.2.2⟩)
      (by
        intro hch
        have hfut : ivP C (cycShift (numIntervals_pos C) r0 t)
            (intLen C (cycShift (numIntervals_pos C) r0 t) + 1) ∈
            futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
              (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t) :=
          (mem_futureSelSet_iff C _ _ _ _).mpr
            ⟨C.mem_X _, _, hnext, .p1, Nat.le_succ _, hp1E⟩
        exact Finset.disjoint_left.mp hdisj hch hfut)
      st1_is_2 qb_ext
  refine ⟨qe, F1, hqe, ⟨hcore, ?_⟩, hP1⟩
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

/-! ## Section 6: End-to-End Clean Interval Step on `WinInv2` -/

/-- Exact pure-kernel DP pool transition of a clean interval of length `D = qs.length + 3` in the
conservative `p/q` column model: `_prep_non_m1` (`t0 = true`), `initRunFromFrontier`, one
`stepCol10` per interior column, `extractRunToFrontier` with `end_ext = 0`. -/
def poolCleanInterval (tL_in is_first : Bool) (em_in q1 : Nat) (qs : List Nat)
    (M_ge_2 st3 : Bool) (P : List DP13) : List DP13 :=
  poolExtractRunToFrontier M_ge_2 false false false false st3 false 0
    (poolCleanCols qs
      (poolInitRunFromFrontier tL_in tL_in false q1 (poolPrepNonM1 tL_in true is_first em_in P)))

/-- **End-to-End Clean Interval Step (`cleanInterval_winInv2_step`).**
For a non-`M1` interval `t` of length `D ≥ 3` with ALL interior boundary vertices of degree `4`
and ALL edges triangular (a `clean_h0` interval), entered from a standard junction frontier
with no pending `s`-flank (`em_in ≠ 1 ∨ t = 0`) and whose successor block exists in the window:
`WinInv2 … em_in t (.std Fs) → WinInv2 … em_out (t + 1) (.std F')` (`em_out ≠ 2`) with
`SoundJuncPool (.std F') (.std (poolCleanInterval …))` for explicit column parameters
`q1 ≤ 3`, `qs` (`qs.length = D - 3`, every entry `≤ 3`). -/
theorem cleanInterval_winInv2_step {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hnext : blockOf rule.la t + 1 < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length)
    {Fs : Frontier M} {P : List DP13} {tL_in : Bool} {em_in em_out : Nat}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in (.std Fs))
    (hP : SoundPool13 Fs P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.std Fs))
    (hem_in : em_in ≠ 1 ∨ t = 0) (hem2 : em_out ≠ 2)
    (hD : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg : ∀ j, 1 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4)
    (htri : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (M_ge_2 st3 : Bool) :
    ∃ (q1 : ℕ) (qs : List ℕ) (F' : Frontier M),
      q1 ≤ 3 ∧ qs.length = intLen C (cycShift (numIntervals_pos C) r0 t) - 3 ∧
      (∀ q ∈ qs, q ≤ 3) ∧
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F') ∧
      SoundJuncPool (.std F')
        (.std (poolCleanInterval tL_in (t == 0) em_in q1 qs M_ge_2 st3 P)) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') := by
  classical
  have ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = true := by
    by_contra hne
    have hf : (nodeGeom (rule.nodes[t]'ht)).t0 = false := by simpa using hne
    exact (hg.hmatch t ht).2.2.2.2.2.2.1 hf hnm1
      (intVert_zero C (cycShift (numIntervals_pos C) r0 t) ▸ htri 0 (by omega))
  obtain ⟨F0, -, -, -, hs_em, hs_t0, hq_some, hP0, hpb⟩ :=
    winInv2_prep_nonM1_std hg hcf ht hnm1 (t0_cur := true) (is_first := (t == 0)) ht0.symm rfl
      hcov hP hinv
  have hs0 : F0.sCur = none := hem_in.elim hs_em hs_t0
  obtain ⟨q1, F1, hq1, hinv1, hP1⟩ :=
    cleanRunInv_init_fromFrontier hg hcf ht hnm1 hnext hpb hP0 hs0 hD
      (hdeg 1 le_rfl (by omega)) (hdeg 2 (by omega) (by omega)) htri
  rw [hq_some] at hP1
  obtain ⟨qs, F2, hlen, hqs, hinv2, hP2⟩ :=
    cleanRunInv_run hg ht hnm1 (intLen C (cycShift (numIntervals_pos C) r0 t) - 3) hinv1 hP1
      (by omega) (fun j h1 h2 => hdeg j (by omega) (by omega)) (fun j h1 h2 => htri j (by omega))
  obtain ⟨F', hJ, hPool, hW⟩ :=
    cleanRunInv_extract_std hg hcf ht hnm1 hinv2 hP2 (by omega) rfl
      (hdeg _ (by omega) (by omega)) (htri _ (by omega)) (htri _ (by omega)) M_ge_2 st3 hem2
  exact ⟨q1, qs, F', hq1, hlen, hqs, hJ, hPool, hW⟩

end Erdos1066.Lower19_72.OuterCleanRun
