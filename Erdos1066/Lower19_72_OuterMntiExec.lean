module

public import Erdos1066.Lower19_72_OuterCornerBridge
public import Erdos1066.Lower19_72_OuterM1Credits

@[expose] public section

/-!
# `mnti` Corner Executors, `M1 → tri` Plain-Defect Entry, `JuncThirdGeom` Reduction (`19 / 72`)

Fully proved (no placeholders, no compiled-evaluation shortcuts, no new axioms); every headline
theorem is audited at the end of the file. No upstream file is modified; module-private upstream
lemmas that are needed here are re-proved as private `mx_*` copies or generalized variants.

## Part 1 — `mnti` executors (Sections 1–7)

An `mnti` interval has all interior degrees `4` and all edges triangular except one interior edge
`k + 3` (`p_{k+3} p_{k+4}`) with interior corner neighbors `w_A` (at `p_{k+3}`) and `w_B` (at
`p_{k+4}`); `k + 6 ≤ D`.

* **Generalized run entries** (`cleanV10Core_initE`, `cleanV10Core_initE_fromM1`,
  `mnti_init_fromFrontier(_auto)`, `mnti_init_fromM1`, `mnti_firstCol_std`): the clean `v10` run is
  started with an arbitrary end index `E ≤ D` and an enlarged reserved set `cleanWx ∪ R`
  (`R` = `.deep` right endpoints of the block), tracked by `MntiLeftInv`. The upstream entries
  need all `D` edges triangular; here only the edges `< E` are used.
* **Left strip** (`mnti_left_step`, `mnti_left_run`): conservative columns under `MntiLeftInv`.
* **`midnt` re-entry** (`cleanV10Core_of_midnt`, the analog of `cleanV10Core_of_mid5`): after
  `midnt_stepA_compl` + `midnt_toRun_compl` the run frontier satisfies `CleanV10Core` again, now
  with the full end index.
* **Corner** (`mnti_corner_cleanV10`): last left column, `cleanV10Core_lastCol_open6`,
  `midnt_stepA_compl` (`ext_wa` = exact number of further charged neighbors of `w_A`),
  `midnt_toRun_compl` (`ext_wb`, `qR1_ext`), re-entry at `E = D`. The adjacency flags
  `aqL = [w_A ~ q_{k+2}]`, `aw = [w_A ~ w_B]`, `aqR = [w_B ~ q_{k+4}]` are arbitrary (given by
  `↔`), so the `mnti` modes `all`, `only_33` and `forbid_33` are all covered; the bounds
  `ext_wa + 1 + [aqL] + [aw] ≤ 5`, `ext_wb + 1 + [aw] + [aqR] ≤ 5`, `qR1_ext ≤ 4` come from
  `deg w_A, deg w_B ≤ 5` (`mntiCornerGeom_deg_le_five`, via
  `OuterM1Credits.midnt_wA_deg_le_five` / `midnt_wB_deg_le_five`).
* **Executors** `mnti_winInv2_step_{std_std, std_m1In, m1_std, m1_m1In}`:
  `WinInv2 … t → WinInv2 … (t + 1)` with the pool
  `extract (poolV10Cols qsR (poolMntiCorner … (init …)))`.

**Residual hypotheses of Part 1** (all fields of `MntiCornerGeom`, besides the shape data
`hkD`, `hdeg`, `htri`, `hnt`, `hwA_nbs`, `hwA_ne`, `hwB_nbs`, `hwB_ne`, `haqL`, `haw`, `haqR`):

* `hwA_qL`, `hwB_qL`: `w_A`, `w_B` are not adjacent to the apexes `q_j` to their left
  (`j ≤ k + 1`, resp. `j ≤ k + 2`);
* `hwA_pR`, `hwA_qR`, `hwB_pR`, `hwB_qR`: `w_A`, `w_B` are not adjacent to the strip vertices to
  their right;
* `hphantom`: the phantom apex `qInt p_{k+3} p_{k+4}` of the non-triangular edge (not a vertex
  of `M.X`) is not at unit distance from, and differs from, the reserved successor vertex
  `p_{D+1}`. This is the only trace of the clean-run invariant `hWx_sep` at the phantom index;
  all real apexes and `w_A`, `w_B` are handled by `mntiCornerGeom_Wx` (`WindowChordFree`).

The executors additionally keep the upstream entry inputs `hq12` (`.std` entry, only used for
`em_in = 1 ∧ t ≠ 0`) and `hqb` (`.m1` entry, only used for `in_m1_sel = true`).

## Part 3 — reduction of `JuncThirdGeom` / `JuncThirdSep` (Section 8)

For a third neighbor `z` of the end junction `p_D` with `dist z p_j = 1` (`1 ≤ j ≤ D - 1`):

* `j = D - 1`: `z` is a common neighbor of `p_{D-1}`, `p_D`, so the last edge is triangular and
  `z = q_{D-1}` (`juncThird_adj_last_tri`, `juncThird_adj_last_eq_apex`). Hence `JuncThirdGeom`
  forces a non-triangular last edge (`juncThirdGeom_lastNt`), and for a non-triangular last edge
  it reduces to its deep part `j ≤ D - 2` (`juncThirdGeom_of_lastNt`).
* `j = D - 2` is the 4-cycle (rhombus) `p_{D-2} p_{D-1} p_D z`; `j < D - 2` are longer chords.
  Neither is excluded by the interval geometry alone. In the window they are chords between the
  `.deep` left endpoint `p_j` and a right endpoint of a later block, so `WindowChordFree` excludes
  them whenever the pair is non-modeled: `juncThirdSep_of_windowChordFree` proves `JuncThirdSep`
  for a non-triangular last edge from `WindowChordFree` and the bookkeeping hypothesis `hmod`
  (`NonModeledPair … .deep kR` for every right endpoint adjacent to `p_D`), which is automatic for
  the adjacent non-`M1` successor of a non-anchor block (`nonModeledPair_deep_succ`). No dedicated
  rhombus step lemma is needed in that situation; an unconditional `juncThirdGeom_of_*` (without
  `hmod`) is NOT available — the residual is exactly `hmod` for right endpoints of blocks further
  right or of an `M1` successor.

## Part 2 — plain-defect `.m1` entry with `t0 = true` (Section 9)

`plainShape_m1_t0true_exec`, `defectKind_m1_t0true_exec` and the combined
`plainShape_m1_all_exec`, `defectKind_m1_all_exec` (both `t0` values) for every plain shape of
length `D ≥ 2`. Pool: `poolPlainShapeM1T0 es degs P` =
`poolStepA5FromM1`, `poolChargeXp13 (ext 1)`, `D - 2` interior `poolStepPlain13` steps and the
final junction step. See the section header for the construction (`PlainBase`, `m1BaseFrontier`,
`plainB_*`).

**Residual hypotheses of Part 2**, both only for a NON-triangular last edge (`tL = false`):
`JuncThirdSep` (as upstream) and `hqL` — the `M1` left apex `qLeft` is not a future-selectable
neighbor of the end junction `p_D` (`m1_qLeft_junc_of_lastTri` proves it for `tL = true`).
-/

namespace Erdos1066.Lower19_72.OuterMntiExec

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
open Erdos1066.Lower19_72.DPRun (DP10 RunFrontier SoundDP10 RunColStep insOpt insOpt_subset notMem_insOpt)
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
open Erdos1066.Lower19_72.OuterCleanV10
open Erdos1066.Lower19_72.OuterMidCorner
open Erdos1066.Lower19_72.OuterS3Bridge
open Erdos1066.Lower19_72.OuterS3Exec
open Erdos1066.Lower19_72.OuterCertFast
open Erdos1066.Lower19_72.OuterWindowRefute
open Erdos1066.Lower19_72.OuterCornerBridge

/-! ## Section 0: Local Helpers (copies of module-private upstream lemmas) -/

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

/-! ## Section 1: Interval-Level Clean-Run Entries with a General End Index `E` -/

theorem cleanV10Core_initE {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {F : Frontier M} {P : List DP13} (Wx : Finset Plane)
    (hcov : FrontierCov C F (intVert C r 0)) (hP : SoundPool13 F P)
    (hpre : F.preSet = ∅)
    {E : ℕ} (hE : E ≤ intLen C r) (hD : 3 ≤ E)
    (hdeg0 : (unitNbs M.X (ivP C r 0)).card = 3)
    (hdeg1 : (unitNbs M.X (ivP C r 1)).card = 4)
    (hdeg2 : (unitNbs M.X (ivP C r 2)).card = 4)
    (htri : ∀ j, j < E → isTriEdge M.X C (intVert C r j))
    (hp1 : ivP C r 1 ∉ F.proc ∧ ivP C r 1 ∉ F.charged ∧
      ∀ x ∈ F.proc, dist x (ivP C r 1) = 1 → x = F.pCur)
    (hq0 : ivQ C r 0 ∉ F.proc ∧
      (F.qCur = none → ivQ C r 0 ∉ F.charged ∧ ∀ x ∈ F.proc, dist x (ivQ C r 0) = 1 → x = F.pCur))
    (hdeepP : ∀ j, 2 ≤ j → j ≤ E →
      ivP C r j ∉ F.charged ∧ ∀ x ∈ F.proc, dist x (ivP C r j) ≠ 1 ∧ x ≠ ivP C r j)
    (hdeepQ : ∀ j, 1 ≤ j → j < E →
      ivQ C r j ∉ F.charged ∧ ∀ x ∈ F.proc, dist x (ivQ C r j) ≠ 1 ∧ x ≠ ivQ C r j)
    (hWx_sep : ∀ y ∈ Wx,
      (∀ j, j + 2 ≤ E → dist (ivQ C r j) y ≠ 1 ∧ ivQ C r j ≠ y) ∧
      (∀ j, j ≤ E → ivP C r j ≠ y))
    (hWx_ch : ∀ y ∈ Wx, y ∉ F.charged)
    (r1 : Option Plane)
    (hs : ∀ u, F.sCur = some u →
      u ∉ Wx ∧ u ≠ ivQ C r 0 ∧ u ∉ runFutureSet C r E 0)
    (hr1_s : ∀ u, r1 = some u → F.sCur = some u ∧ dist (ivQ C r 2) u ≠ 1)
    (hr1_none : r1 = none → ∀ u, F.sCur = some u → dist (ivQ C r 1) u ≠ 1) :
    ∃ (q_ext1 : ℕ) (F1 : RunFrontier M), q_ext1 ≤ 3 ∧
      F1.proc = insert (ivP C r 1) (insert (ivQ C r 1) F.proc) ∧
      F1.rCur = r1 ∧
      CleanV10Core C r E 1 Wx F1 ∧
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
  have hP1f0 : ivP C r 1 ∈ runFutureSet C r E 0 :=
    ivP_mem_runFutureSet C r le_rfl (by omega)
  have hP2f0 : ivP C r 2 ∈ runFutureSet C r E 0 :=
    ivP_mem_runFutureSet C r (by omega) (by omega)
  have hP3f0 : ivP C r 3 ∈ runFutureSet C r E 0 :=
    ivP_mem_runFutureSet C r (by omega) (by omega)
  have hQ1f0 : ivQ C r 1 ∈ runFutureSet C r E 0 :=
    ivQ_mem_runFutureSet C r le_rfl (by omega) htri1
  have hQ2f0 : ivQ C r 2 ∈ runFutureSet C r E 0 :=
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
  let W : Finset Plane := insert (ivQ C r 0) (Wx ∪ runFutureSet C r E 0)
  have hWfut : ∀ {y}, y ∈ runFutureSet C r E 0 → y ∈ W :=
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
  · have hfut_fresh : ∀ y ∈ runFutureSet C r E 1, y ∉ F.proc ∧ y ∉ F.charged := by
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
        hend := hE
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
      have hne := fut_succ_ne C r hT hE hP12 hQ1_P2 hQ2_Q1 hy
      have hne0 := fut_succ_ne_prev C r hT hE hy
      have hy0 : y ∈ runFutureSet C r E 0 :=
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

theorem cleanV10Core_initE_fromM1 {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {F : M1OutFrontier M} {P : List DP14} (Wx : Finset Plane)
    (hcov : M1OutCov C F (intVert C r 0)) (hP : SoundPoolM1Out F P)
    {E : ℕ} (hE : E ≤ intLen C r) (hD : 3 ≤ E)
    (hdeg0 : (unitNbs M.X (ivP C r 0)).card = 3)
    (hdeg1 : (unitNbs M.X (ivP C r 1)).card = 4)
    (hdeg2 : (unitNbs M.X (ivP C r 2)).card = 4)
    (htri : ∀ j, j < E → isTriEdge M.X C (intVert C r j))
    (hp1 : ivP C r 1 ∉ F.proc ∧ ivP C r 1 ∉ F.charged ∧
      ∀ x ∈ F.proc, dist x (ivP C r 1) = 1 → x = F.pCur)
    (hq0 : ivQ C r 0 ∉ F.proc ∧ ivQ C r 0 ∉ F.charged ∧
      ∀ x ∈ F.proc, dist x (ivQ C r 0) = 1 → x = F.pCur ∨ F.qLeft = some x)
    (hdeepP : ∀ j, 2 ≤ j → j ≤ E →
      ivP C r j ∉ F.charged ∧ ∀ x ∈ F.proc, dist x (ivP C r j) ≠ 1 ∧ x ≠ ivP C r j)
    (hdeepQ : ∀ j, 1 ≤ j → j < E →
      ivQ C r j ∉ F.charged ∧ ∀ x ∈ F.proc, dist x (ivQ C r j) ≠ 1 ∧ x ≠ ivQ C r j)
    (hqL : ∀ q, F.qLeft = some q →
      q ≠ ivQ C r 0 ∧ q ∉ Wx ∧ q ∉ runFutureSet C r E 0 ∧
      dist (ivP C r 1) q ≠ 1 ∧ dist (ivQ C r 1) q ≠ 1)
    (hWx_sep : ∀ y ∈ Wx,
      (∀ j, j + 2 ≤ E → dist (ivQ C r j) y ≠ 1 ∧ ivQ C r j ≠ y) ∧
      (∀ j, j ≤ E → ivP C r j ≠ y))
    (hWx_ch : ∀ y ∈ Wx, y ∉ F.charged)
    (in_m1_sel st1_is_2 : Bool) (qb_ext : ℕ)
    (hqb : in_m1_sel = true →
      (unitNbs M.X (ivQ C r 0) \ {ivP C r 0, ivP C r 1, ivQ C r 1}).card ≤ qb_ext) :
    ∃ (q_ext1 : ℕ) (F1 : RunFrontier M), q_ext1 ≤ 3 ∧
      F1.proc = insert (ivP C r 1) (insert (ivQ C r 1) (insert (ivQ C r 0) F.proc)) ∧
      F1.rCur = none ∧
      CleanV10Core C r E 1 Wx F1 ∧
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
  have hP1f0 : ivP C r 1 ∈ runFutureSet C r E 0 :=
    ivP_mem_runFutureSet C r le_rfl (by omega)
  have hP2f0 : ivP C r 2 ∈ runFutureSet C r E 0 :=
    ivP_mem_runFutureSet C r (by omega) (by omega)
  have hQ1f0 : ivQ C r 1 ∈ runFutureSet C r E 0 :=
    ivQ_mem_runFutureSet C r le_rfl (by omega) htri1
  have hQ2f0 : ivQ C r 2 ∈ runFutureSet C r E 0 :=
    ivQ_mem_runFutureSet C r (by omega) (by omega) htri2
  -- complement charging outside `W`
  let W : Finset Plane := insert (ivQ C r 0) (Wx ∪ runFutureSet C r E 0)
  have hWfut : ∀ {y}, y ∈ runFutureSet C r E 0 → y ∈ W :=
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
      q ≠ ivQ C r 0 ∧ q ∉ Wx ∧ q ∉ runFutureSet C r E 0 ∧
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
        · exact absurd hdv (pq_left C r hT (j₁ := 0) (by omega) (le_trans h2 hE)).1
      · obtain ⟨j, h1, h2, rfl⟩ := hj
        by_cases hj1 : j = 1
        · subst hj1; exact Finset.mem_union_right _ hdefQ
        · exact absurd hdv (qq_sep C r hT (j₁ := 0) (by omega) (lt_of_lt_of_le h2 hE)).1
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
  · have hfut_fresh : ∀ y ∈ runFutureSet C r E 1, y ∉ F.proc ∧ y ∉ F.charged := by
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
        hend := hE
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
      have hne := fut_succ_ne C r hT hE hP12 hQ1_P2 hQ2_Q1 hy
      have hne0 := fut_succ_ne_prev C r hT hE hy
      have hy0 : y ∈ runFutureSet C r E 0 :=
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


/-! ## Section 2: Window-level helpers (local copies of private upstream lemmas) -/

private lemma mx_blockOf_succ (la t : Nat) : blockOf la (t + 1) = blockOf la t + 1 := by
  by_cases hla : la = 1 <;> simp [blockOf, hla]

private lemma mx_colStep_proc_iff {M : MinimalCounterexample19_72} {F : RunFrontier M}
    {a b c d e f g h i j : Bool} {te qe : Nat}
    (S : RunColStep F a b c d e f g h i j te qe) (htC : S.tCur = none) (v : Plane) :
    v ∈ S.nextFrontier.proc ↔ v = S.pK ∨ v = S.qK ∨ v ∈ F.proc := by
  classical
  show v ∈ DPRun.colNextProc F S.pK S.qK S.tCur ↔ _
  simp [DPRun.colNextProc, mem_insOpt_iff, htC]

private lemma mx_nonModeled_deep_p1 (blocks : List GeomBlockSpec) {i : Nat} (hi : i < blocks.length)
    (hnm : (blocks[i]'hi).isM1 = false) : NonModeledPair blocks i (i + 1) .deep .p1 := by
  unfold NonModeledPair
  have hbi : blocks.getD i defaultBlockSpec = blocks[i]'hi := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  simp only [↓reduceIte, hbi, hnm]
  cases (blocks.getD (i + 1) defaultBlockSpec).isM1 <;> simp


/-- Ownership of `p_j` (`j + 2 ≤ D`) by the current block. -/
private lemma mx_own_p {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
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
  ⟨blockOf rule.la t, Nat.lt_succ_self _, blockOf_lt_length nodeGeom ht, .deep, interval_p_leftDeep hg ht hnm1 hjD⟩

/-- Ownership of `q_j` (`j + 2 ≤ D`) by the current block. -/
private lemma mx_own_q {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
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
  ⟨blockOf rule.la t, Nat.lt_succ_self _, blockOf_lt_length nodeGeom ht, .deep,
    interval_q_leftDeep hg ht hnm1 hjD htri⟩


/-- The boundary vertex `p_{D+1}` just past the end junction of interval `t` is the `.p1`
`RightEndpoint` of the next block (whenever that block exists in the window). -/
private lemma mx_next_p1 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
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
      rw [mx_blockOf_succ] at h1
      have h2 := intLen_pos C (cycShift (numIntervals_pos C) r0 (t + 1))
      omega
    · have ht1 : t + 1 = rule.nodes.length := by omega
      have hb : blockOf rule.la rule.nodes.length = blockOf rule.la t + 1 := by
        rw [← ht1, mx_blockOf_succ]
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


/-- The left apex `qLeft` of an `M1`-out junction frontier (a `.q0` `LeftEndpoint` of block
`b - 2`) is separated from EVERY non-`q0` right endpoint of the current and all later blocks. -/
private lemma mx_qLeft_sep_right {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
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


/-- Every reserved run vertex (any end index `E ≤ D`) of a non-`M1` interval `t` is a non-`q0`
`RightEndpoint` of the current block. -/
private lemma mx_fut_rightEndpoint {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false) {E : ℕ}
    (hE : E ≤ intLen C (cycShift (numIntervals_pos C) r0 t)) {y : Plane}
    (hy : y ∈ runFutureSet C (cycShift (numIntervals_pos C) r0 t) E 0) :
    ∃ kR : EndKind, kR ≠ .q0 ∧
      RightEndpoint C (winBaseIdx C r0 rule.la)
        (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
        (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
        ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'(blockOf_lt_length nodeGeom ht))
        kR y := by
  obtain ⟨hyX, hj | hj⟩ := (mem_runFutureSet_iff C _ _ 0).mp hy
  · obtain ⟨j, hj1, hjE, rfl⟩ := hj
    by_cases h1 : j = 1
    · subst h1
      refine ⟨.p1, (by intro h; cases h), ?_⟩
      show RightEndpoint C _ _ _ _ .p1 (C.poly.v (intVert C _ 1))
      rw [intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le 1]
      exact RightEndpoint.p1 (ruleWindowGeom_block_len_pos hg (blockOf_lt_length nodeGeom ht))
    · exact ⟨.deep, (by intro h; cases h),
        interval_p_rightDeep hg ht hnm1 (by omega) (le_trans hjE hE)⟩
  · obtain ⟨j, hj1, hjE, rfl⟩ := hj
    have htri : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j) := by
      show qInt (C.poly.v (intVert C _ j)) (C.poly.v (C.poly.next (intVert C _ j))) ∈ M.X
      rw [next_intVert]; exact hyX
    exact ⟨.deep, (by intro h; cases h),
      interval_q_rightDeep hg ht hnm1 (by omega) (lt_of_lt_of_le hjE hE) htri⟩

private lemma mx_fut_mem_futureSel {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false) {E : ℕ}
    (hE : E ≤ intLen C (cycShift (numIntervals_pos C) r0 t)) {y : Plane}
    (hy : y ∈ runFutureSet C (cycShift (numIntervals_pos C) r0 t) E 0) :
    y ∈ futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t) := by
  obtain ⟨kR, -, hR⟩ := mx_fut_rightEndpoint hg ht hnm1 hE hy
  exact (mem_futureSelSet_iff C _ _ _ _).mpr
    ⟨((mem_runFutureSet_iff C _ _ 0).mp hy).1, _, blockOf_lt_length nodeGeom ht, kR, le_rfl, hR⟩

/-- The extended reserved set `cleanWx ∪ R` (`R` = deep right endpoints of the current block)
consists of future-selectable vertices. -/
private lemma mx_Wx_mem_futureSel {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    {t : Nat} (ht : t < rule.nodes.length) {R : Finset Plane}
    (hR : ∀ y ∈ R, y ∈ M.X ∧ RightEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'(blockOf_lt_length nodeGeom ht))
      .deep y) {y : Plane}
    (hy : y ∈ cleanWx C nodeGeom r0 rule t ∪ R) :
    y ∈ futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t) := by
  classical
  rcases Finset.mem_union.mp hy with hy | hy
  · obtain ⟨hnext, hye⟩ := mem_cleanWx_iff.mp hy
    rw [hye]
    exact (mem_futureSelSet_iff C _ _ _ _).mpr
      ⟨C.mem_X _, _, hnext, .p1, Nat.le_succ _, mx_next_p1 ht hnext⟩
  · exact (mem_futureSelSet_iff C _ _ _ _).mpr
      ⟨(hR y hy).1, _, blockOf_lt_length nodeGeom ht, .deep, le_rfl, (hR y hy).2⟩

/-- Separation of the extended reserved set from the run columns `≤ E`. -/
private lemma mx_Wx_sep {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false) {E : ℕ}
    (hE : E ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (htri : ∀ j, j < E → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    {R : Finset Plane}
    (hR_sep : ∀ y ∈ R,
      (∀ j, j + 2 ≤ E → dist (ivQ C (cycShift (numIntervals_pos C) r0 t) j) y ≠ 1 ∧
          ivQ C (cycShift (numIntervals_pos C) r0 t) j ≠ y) ∧
      (∀ j, j ≤ E → ivP C (cycShift (numIntervals_pos C) r0 t) j ≠ y)) :
    ∀ y ∈ cleanWx C nodeGeom r0 rule t ∪ R,
      (∀ j, j + 2 ≤ E → dist (ivQ C (cycShift (numIntervals_pos C) r0 t) j) y ≠ 1 ∧
          ivQ C (cycShift (numIntervals_pos C) r0 t) j ≠ y) ∧
      (∀ j, j ≤ E → ivP C (cycShift (numIntervals_pos C) r0 t) j ≠ y) := by
  classical
  intro y hy
  rcases Finset.mem_union.mp hy with hy | hy
  · obtain ⟨hnext, hye⟩ := mem_cleanWx_iff.mp hy
    have hb := blockOf_lt_length nodeGeom (rule := rule) ht
    have hbm1 : ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'hb).isM1 =
        false := by
      rw [ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht]; exact hnm1
    rw [hye]
    refine ⟨fun j hjD => ?_, fun j hj => ivP_ne C _ (by omega) le_rfl⟩
    have h := hcf (i := blockOf rule.la t) (j := blockOf rule.la t + 1) (Nat.lt_succ_self _)
      hnext (interval_q_leftDeep hg ht hnm1 (by omega) (htri j (by omega))) (mx_next_p1 ht hnext)
      (mx_nonModeled_deep_p1 _ hb hbm1)
    exact ⟨h.2.1, h.2.2⟩
  · exact hR_sep y hy

/-- **Left-half invariant of an `mnti` interval.** The clean-run core with end index `E` (the
left corner of the non-triangular edge) and reserved set `cleanWx ∪ R`, where `R` collects the
still untouched vertices to the right of the corner; plus ownership and freshness of `R`. -/
structure MntiLeftInv {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (nodeGeom : Nat → GeomBlockSpec) (r0 : Fin (numIntervals C)) (rule : RuleSpec)
    (t E m : ℕ) (R : Finset Plane) (F : RunFrontier M) : Prop where
  core : CleanV10Core C (cycShift (numIntervals_pos C) r0 t) E m
    (cleanWx C nodeGeom r0 rule t ∪ R) F
  hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
    (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F.proc
  hres : ∀ y ∈ R, y ∉ F.proc


/-! ## Section 3: Window-level entries with end index `E` and reserved set `cleanWx ∪ R` -/

/-- **`v10` Clean-Run Entry from a Standard Frontier (`cleanV10_init_fromFrontier`), window
level.** From `PreBodyStd … t F` (the output of `winInv2_prep_nonM1_std`) on a clean interval of
length `D ≥ 3` — with NO successor-block hypothesis and NO `F.sCur = none` hypothesis — builds
the first clean column: `CleanV10Inv … t D 1 F1` and
`SoundPool10 F1 (poolInitRunFromFrontier qa qa has_L1 q_ext1 P)` with `q_ext1 ≤ 3`,
`has_L1 = r1.isSome`:
* `r1 = none`: a pending `s`-flank (if any) is closed at the init step;
* `r1 = some u` (`em_in = 1`): the pending `s`-flank `u` becomes the left flank `r_1`. -/
theorem mnti_init_fromFrontier {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {F : Frontier M} {P : List DP13}
    (hpb : PreBodyStd C nodeGeom r0 rule t F) (hP : SoundPool13 F P)
    {E : ℕ} (hE : E ≤ intLen C (cycShift (numIntervals_pos C) r0 t)) (hD : 3 ≤ E)
    {R : Finset Plane}
    (hR : ∀ y ∈ R, y ∈ M.X ∧ RightEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'(blockOf_lt_length nodeGeom ht))
      .deep y)
    (hR_sep : ∀ y ∈ R,
      (∀ j, j + 2 ≤ E → dist (ivQ C (cycShift (numIntervals_pos C) r0 t) j) y ≠ 1 ∧
          ivQ C (cycShift (numIntervals_pos C) r0 t) j ≠ y) ∧
      (∀ j, j ≤ E → ivP C (cycShift (numIntervals_pos C) r0 t) j ≠ y))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card = 4)
    (hdeg2 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 2)).card = 4)
    (htri : ∀ j, j < E →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (r1 : Option Plane)
    (hr1_s : ∀ u, r1 = some u →
      F.sCur = some u ∧ dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 2) u ≠ 1)
    (hr1_none : r1 = none → ∀ u, F.sCur = some u →
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 1) u ≠ 1) :
    ∃ (q_ext1 : ℕ) (F1 : RunFrontier M), q_ext1 ≤ 3 ∧ F1.rCur = r1 ∧
      MntiLeftInv C nodeGeom r0 rule t E 1 R F1 ∧
      SoundPool10 F1
        (poolInitRunFromFrontier F.qCur.isSome F.qCur.isSome r1.isSome q_ext1 P) := by
  classical
  have hT := hg.hT_bound t ht hnm1
  have hb := blockOf_lt_length nodeGeom (rule := rule) ht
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
    cleanV10Core_initE C (cycShift (numIntervals_pos C) r0 t) hT (cleanWx C nodeGeom r0 rule t ∪ R)
      (by rw [h0]; exact hpb.hcov) hP hpb.hpre_empty hE hD
      (by
        show (unitNbs M.X (C.poly.v (intVert C _ 0))).card = 3
        rw [h0]; exact deg3Idx_deg C _)
      hdeg1 hdeg2 htri
      (by rw [hP1eq]; exact hpb.hpNext_fr)
      (by rw [hQ0eq]; exact hpb.hqNext_fr ht ht0)
      (fun j hj2 hjD => by
        have h := hpb.hdeep hb (C.mem_X _) (interval_p_rightDeep hg ht hnm1 hj2 (le_trans hjD hE))
        exact ⟨h.1, fun x hx => ⟨(h.2 x hx).2.1, (h.2 x hx).2.2⟩⟩)
      (fun j hj1 hjD => by
        have h := hpb.hdeep hb (ivQ_mem_X C _ (htri j hjD))
          (interval_q_rightDeep hg ht hnm1 hj1 (lt_of_lt_of_le hjD hE) (htri j hjD))
        exact ⟨h.1, fun x hx => ⟨(h.2 x hx).2.1, (h.2 x hx).2.2⟩⟩)
      (mx_Wx_sep hg hcf ht hnm1 hE htri hR_sep)
      (fun y hy hc => Finset.disjoint_left.mp hpb.hdisj hc (mx_Wx_mem_futureSel ht hR hy))
      r1
      (fun u hu =>
        ⟨fun hW => hpb.hs_not_fut u hu (mx_Wx_mem_futureSel ht hR hW),
          fun he => hpb.hs_not_fut u hu (he ▸ hQ0_fut),
          fun hf => hpb.hs_not_fut u hu (mx_fut_mem_futureSel hg ht hnm1 hE hf)⟩)
      hr1_s hr1_none
  refine ⟨qe, F1, hqe, hr1, ⟨hcore, ?_, ?_⟩, hP1⟩
  swap
  · intro y hy hp
    rw [hproc1] at hp
    rcases Finset.mem_insert.mp hp with h | hp
    · exact (hR_sep y hy).2 1 (by omega) h.symm
    rcases Finset.mem_insert.mp hp with h | hp
    · exact ((hR_sep y hy).1 1 (by omega)).2 h.symm
    · exact ((hpb.hdeep hb (hR y hy).1 (hR y hy).2).2 y hp).2.2 rfl
  rw [hproc1]
  have hown' : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F.proc :=
    ownedBefore_step_of_mem C hb hpb.hown (fun _ => ⟨.deep, by
      rw [shiftVert_winOffExt_blockOf C r0 (la := rule.la) (k := rule.nodes.length) ht.le, ← h0]
      exact interval_p_leftDeep hg ht hnm1 (by omega)⟩)
  exact ownedBefore_insert C
    (ownedBefore_insert C hown' (Or.inr (mx_own_q hg ht hnm1 (by omega) (htri 1 (by omega)))))
    (Or.inr (mx_own_p hg ht hnm1 (by omega)))

/-- **Automatic `has_L1` Selection (`cleanV10_init_fromFrontier_auto`).**
`has_L1 = true` exactly when the pending `s`-flank `u` of the entry frontier is adjacent to
the first apex `q_1` (the `v10` meaning of `has_L1`); the only geometric input is that such a
flank is not ALSO adjacent to `q_2` (i.e. it is not the merged apex `t_2`). -/
theorem mnti_init_fromFrontier_auto {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {F : Frontier M} {P : List DP13}
    (hpb : PreBodyStd C nodeGeom r0 rule t F) (hP : SoundPool13 F P)
    {E : ℕ} (hE : E ≤ intLen C (cycShift (numIntervals_pos C) r0 t)) (hD : 3 ≤ E)
    {R : Finset Plane}
    (hR : ∀ y ∈ R, y ∈ M.X ∧ RightEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'(blockOf_lt_length nodeGeom ht))
      .deep y)
    (hR_sep : ∀ y ∈ R,
      (∀ j, j + 2 ≤ E → dist (ivQ C (cycShift (numIntervals_pos C) r0 t) j) y ≠ 1 ∧
          ivQ C (cycShift (numIntervals_pos C) r0 t) j ≠ y) ∧
      (∀ j, j ≤ E → ivP C (cycShift (numIntervals_pos C) r0 t) j ≠ y))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card = 4)
    (hdeg2 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 2)).card = 4)
    (htri : ∀ j, j < E →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (hq12 : ∀ u, F.sCur = some u →
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 1) u = 1 →
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 2) u ≠ 1) :
    ∃ (has_L1 : Bool) (q_ext1 : ℕ) (F1 : RunFrontier M), q_ext1 ≤ 3 ∧
      F1.rCur.isSome = has_L1 ∧ (F.sCur = none → has_L1 = false) ∧
      MntiLeftInv C nodeGeom r0 rule t E 1 R F1 ∧
      SoundPool10 F1
        (poolInitRunFromFrontier F.qCur.isSome F.qCur.isSome has_L1 q_ext1 P) := by
  classical
  by_cases hc : ∃ u, F.sCur = some u ∧
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 1) u = 1
  · obtain ⟨u, hu, hd⟩ := hc
    obtain ⟨qe, F1, hqe, hr1, hinv, hP1⟩ :=
      mnti_init_fromFrontier hg hcf ht hnm1 hpb hP hE hD hR hR_sep hdeg1 hdeg2 htri (some u)
        (fun u' h => by cases h; exact ⟨hu, hq12 u hu hd⟩)
        (fun h => by cases h)
    exact ⟨true, qe, F1, hqe, by rw [hr1]; rfl,
      (fun hn => by rw [hu] at hn; cases hn), hinv, hP1⟩
  · obtain ⟨qe, F1, hqe, hr1, hinv, hP1⟩ :=
      mnti_init_fromFrontier hg hcf ht hnm1 hpb hP hE hD hR hR_sep hdeg1 hdeg2 htri none
        (fun u' h => by cases h)
        (fun _ u hu hd => hc ⟨u, hu, hd⟩)
    exact ⟨false, qe, F1, hqe, by rw [hr1]; rfl, (fun _ => rfl), hinv, hP1⟩

theorem mnti_init_fromM1 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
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
    {E : ℕ} (hE : E ≤ intLen C (cycShift (numIntervals_pos C) r0 t)) (hD : 3 ≤ E)
    {R : Finset Plane}
    (hR : ∀ y ∈ R, y ∈ M.X ∧ RightEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'(blockOf_lt_length nodeGeom ht))
      .deep y)
    (hR_sep : ∀ y ∈ R,
      (∀ j, j + 2 ≤ E → dist (ivQ C (cycShift (numIntervals_pos C) r0 t) j) y ≠ 1 ∧
          ivQ C (cycShift (numIntervals_pos C) r0 t) j ≠ y) ∧
      (∀ j, j ≤ E → ivP C (cycShift (numIntervals_pos C) r0 t) j ≠ y))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card = 4)
    (hdeg2 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 2)).card = 4)
    (htri : ∀ j, j < E →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (in_m1_sel st1_is_2 : Bool) (qb_ext : ℕ)
    (hqb : in_m1_sel = true →
      (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) \
        {ivP C (cycShift (numIntervals_pos C) r0 t) 0,
          ivP C (cycShift (numIntervals_pos C) r0 t) 1,
          ivQ C (cycShift (numIntervals_pos C) r0 t) 1}).card ≤ qb_ext) :
    ∃ (q_ext1 : ℕ) (F1 : RunFrontier M), q_ext1 ≤ 3 ∧ F1.rCur = none ∧
      MntiLeftInv C nodeGeom r0 rule t E 1 R F1 ∧
      SoundPool10 F1 (poolInitRunFromM1 in_m1_sel false st1_is_2 q_ext1 qb_ext P) := by
  classical
  have hT := hg.hT_bound t ht hnm1
  have hb := blockOf_lt_length nodeGeom (rule := rule) ht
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
    exact mx_qLeft_sep_right hg hcf ht.le hm.1 hm.2.1 hm.2.2.1 hb2 hbl2 hxL hj hbj hkR hy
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
    cleanV10Core_initE_fromM1 C (cycShift (numIntervals_pos C) r0 t) hT
      (cleanWx C nodeGeom r0 rule t ∪ R)
      (by rw [h0]; exact hcov.1) hP hE hD
      (by
        show (unitNbs M.X (C.poly.v (intVert C _ 0))).card = 3
        rw [h0]; exact deg3Idx_deg C _)
      hdeg1 hdeg2 htri
      ⟨(by rw [hP1eq]; exact hpN.1),
        (fun hc => Finset.disjoint_left.mp hdisj hc (mx_fut_mem_futureSel hg ht hnm1 le_rfl hP1f0)),
        (by rw [hP1eq, hcov.1.hpCur]; exact hpN.2.2)⟩
      hq0
      (fun j hj2 hjD => by
        have h := winInv_deep_dist_gt_one hg hcf ht hnm1 hcov hinv.hinv hnot (C.mem_X _)
          (interval_p_rightDeep hg ht hnm1 hj2 (le_trans hjD hE))
        exact ⟨h.1, fun x hx => ⟨(h.2 x hx).2.1, (h.2 x hx).2.2⟩⟩)
      (fun j hj1 hjD => by
        have h := winInv_deep_dist_gt_one hg hcf ht hnm1 hcov hinv.hinv hnot
          (ivQ_mem_X C _ (htri j hjD)) (interval_q_rightDeep hg ht hnm1 hj1 (lt_of_lt_of_le hjD hE) (htri j hjD))
        exact ⟨h.1, fun x hx => ⟨(h.2 x hx).2.1, (h.2 x hx).2.2⟩⟩)
      (fun q hq => by
        refine ⟨?_, fun hW => ?_, fun hf => ?_, ?_, ?_⟩
        · rw [hQ0eq]; exact hqN.2.1 Fm rfl q hq
        · rcases Finset.mem_union.mp hW with hW | hW
          · obtain ⟨hnext, hqe⟩ := mem_cleanWx_iff.mp hW
            exact (hqsep q hq _ hnext (Nat.le_succ _) .p1 (by intro h; cases h) _
              (mx_next_p1 ht hnext)).2.2 hqe
          · exact (hqsep q hq _ hb le_rfl .deep (by intro h; cases h) _ (hR q hW).2).2.2 rfl
        · obtain ⟨kR, hkR, hR'⟩ := mx_fut_rightEndpoint hg ht hnm1 hE hf
          exact (hqsep q hq _ hb le_rfl kR hkR _ hR').2.2 rfl
        · obtain ⟨kR, hkR, hR'⟩ := mx_fut_rightEndpoint hg ht hnm1 le_rfl hP1f0
          rw [dist_comm]; exact (hqsep q hq _ hb le_rfl kR hkR _ hR').2.1
        · obtain ⟨kR, hkR, hR'⟩ := mx_fut_rightEndpoint hg ht hnm1 le_rfl hQ1f0
          rw [dist_comm]; exact (hqsep q hq _ hb le_rfl kR hkR _ hR').2.1)
      (mx_Wx_sep hg hcf ht hnm1 hE htri hR_sep)
      (fun y hy hc => Finset.disjoint_left.mp hdisj hc (mx_Wx_mem_futureSel ht hR hy))
      in_m1_sel st1_is_2 qb_ext hqb
  refine ⟨qe, F1, hqe, hr1, ⟨hcore, ?_, ?_⟩, hP1⟩
  swap
  · intro y hy hp
    rw [hproc1] at hp
    rcases Finset.mem_insert.mp hp with h | hp
    · exact (hR_sep y hy).2 1 (by omega) h.symm
    rcases Finset.mem_insert.mp hp with h | hp
    · exact ((hR_sep y hy).1 1 (by omega)).2 h.symm
    rcases Finset.mem_insert.mp hp with h | hp
    · exact ((hR_sep y hy).1 0 (by omega)).2 h.symm
    · exact ((winInv_deep_dist_gt_one hg hcf ht hnm1 hcov hinv.hinv hnot (hR y hy).1
        (hR y hy).2).2 y hp).2.2 rfl
  rw [hproc1]
  have hown' : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) Fm.proc :=
    ownedBefore_step_of_mem C hb hinv.hinv.hown (fun _ => ⟨.deep, by
      rw [shiftVert_winOffExt_blockOf C r0 (la := rule.la) (k := rule.nodes.length) ht.le, ← h0]
      exact interval_p_leftDeep hg ht hnm1 (by omega)⟩)
  exact ownedBefore_insert C
    (ownedBefore_insert C
      (ownedBefore_insert C hown' (Or.inr (mx_own_q hg ht hnm1 (j := 0) (by omega) htri0)))
      (Or.inr (mx_own_q hg ht hnm1 (by omega) (htri 1 (by omega)))))
    (Or.inr (mx_own_p hg ht hnm1 (by omega)))

theorem mnti_firstCol_std {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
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
    {E : ℕ} (hE : E ≤ intLen C (cycShift (numIntervals_pos C) r0 t)) (hD : 3 ≤ E)
    {R : Finset Plane}
    (hR : ∀ y ∈ R, y ∈ M.X ∧ RightEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'(blockOf_lt_length nodeGeom ht))
      .deep y)
    (hR_sep : ∀ y ∈ R,
      (∀ j, j + 2 ≤ E → dist (ivQ C (cycShift (numIntervals_pos C) r0 t) j) y ≠ 1 ∧
          ivQ C (cycShift (numIntervals_pos C) r0 t) j ≠ y) ∧
      (∀ j, j ≤ E → ivP C (cycShift (numIntervals_pos C) r0 t) j ≠ y))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card = 4)
    (hdeg2 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 2)).card = 4)
    (htri : ∀ j, j < E → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (hq12 : em_in = 1 → t ≠ 0 → ∀ u ∈ M.X, dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 1) u = 1 →
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 2) u = 1 → u = ivP C (cycShift (numIntervals_pos C) r0 t) 2) :
    ∃ (has_L1 : Bool) (q1 : ℕ) (F1 : RunFrontier M),
      (has_L1 = true → em_in = 1 ∧ t ≠ 0) ∧ q1 ≤ 3 ∧ F1.rCur.isSome = has_L1 ∧
      MntiLeftInv C nodeGeom r0 rule t E 1 R F1 ∧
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
    rw [hu2]; exact mx_fut_mem_futureSel hg ht hnm1 le_rfl hfutP2
  obtain ⟨has_L1, q1, F1, hq1, hr1, hL1, hinv1, hP1⟩ :=
    mnti_init_fromFrontier_auto hg hcf ht hnm1 hpb hP0 hE hD hR hR_sep hdeg1 hdeg2 htri hq12'
  rw [hq_some] at hP1
  refine ⟨has_L1, q1, F1, fun hL => ⟨?_, ?_⟩, hq1, hr1, hinv1, hP1⟩
  · by_contra h
    rw [hL1 (hs_em h)] at hL; cases hL
  · intro h
    rw [hL1 (hs_t0 h)] at hL; cases hL



/-! ## Section 4: Left clean run with a reserved right part -/

/-- Distinctness of the remaining reserved vertices from the column `(p_{m+1}, q_{m+1})`. -/
private lemma mx_fut_ne {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6) {E m : ℕ}
    (hE : E ≤ intLen C r) {y : Plane} (hy : y ∈ runFutureSet C r E (m + 1)) :
    y ≠ ivP C r (m + 1) ∧ y ≠ ivQ C r (m + 1) := by
  have hPKN : ivP C r (m + 1) ≠ ivP C r (m + 2) := by
    have h := C.poly.v_ne_next (intVert C r (m + 1))
    rw [next_intVert] at h
    exact h
  have hQK_ne_PN : ivQ C r (m + 1) ≠ ivP C r (m + 2) := fun h => by
    have hd : dist (ivP C r (m + 2)) (ivQ C r (m + 1)) = 1 := (ivQ_dists C r (m + 1)).2
    rw [h, dist_self] at hd; norm_num at hd
  obtain ⟨-, hj | hj⟩ := (mem_runFutureSet_iff C r E (m + 1)).mp hy
  · obtain ⟨j, hj1, hjE, rfl⟩ := hj
    refine ⟨?_, ?_⟩
    · by_cases hj2 : j = m + 2
      · subst hj2; exact hPKN.symm
      · exact (interval_p_p_dist_gt_one C r (j₁ := m + 1) (j₂ := j) (by omega)
          (by omega)).2.2.symm
    · by_cases hj2 : j = m + 2
      · subst hj2; exact hQK_ne_PN.symm
      · exact (interval_p_q_dist_gt_one_left C r hT (j₁ := m + 1) (j₂ := j) (by omega)
          (by omega)).2.2.symm
  · obtain ⟨j, hj1, hjE, rfl⟩ := hj
    refine ⟨(interval_p_q_dist_gt_one_right C r hT (j₁ := m + 1) (j₂ := j) (by omega)
      (by omega)).2.2.symm, ?_⟩
    by_cases hj2 : j = m + 2
    · subst hj2; exact (ivQ_succ_ne C r hT (k := m + 1) (by omega)).symm
    · exact (interval_q_q_dist_gt_one C r hT (j₁ := m + 1) (j₂ := j) (by omega)
        (by omega)).2.2.symm


/-- One conservative column step of the left half (`MntiLeftInv`). -/
theorem mnti_left_step {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {E m : ℕ} {R : Finset Plane} {F : RunFrontier M} {P : List DP10}
    (hinv : MntiLeftInv C nodeGeom r0 rule t E m R F) (hP : SoundPool10 F P) (hmE : m + 3 ≤ E)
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
      MntiLeftInv C nodeGeom r0 rule t E (m + 1) R S.nextFrontier ∧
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
    ⟨hcore, ?_, ?_⟩, hP'⟩
  swap
  · intro y hy hp
    have hsep := hinv.core.hWx_sep y (Finset.mem_union_right _ hy)
    rcases (mx_colStep_proc_iff S hSt y).mp hp with h | h | h
    · exact hsep.2 (m + 1) (by omega) (h.trans hSp).symm
    · exact (hsep.1 (m + 1) (by omega)).2 (h.trans hSq).symm
    · exact hinv.hres y hy h
  intro x hx
  rcases (mx_colStep_proc_iff S hSt x).mp hx with h | h | h
  · rw [h, hSp]; exact Or.inr (mx_own_p hg ht hnm1 (by omega))
  · rw [h, hSq]; exact Or.inr (mx_own_q hg ht hnm1 (by omega) htri1)
  · exact hinv.hown x h

private theorem mnti_left_run_closed {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false) {E : ℕ} {R : Finset Plane} (L : ℕ) :
    ∀ {m : ℕ} {F : RunFrontier M} {P : List DP10},
      MntiLeftInv C nodeGeom r0 rule t E m R F → F.rCur = none → SoundPool10 F P →
      m + L + 2 ≤ E →
      (∀ j, m + 1 ≤ j → j ≤ m + L + 1 →
        (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4) →
      (∀ j, m ≤ j → j ≤ m + L + 1 →
        isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j)) →
      ∃ (qs : List Nat) (F' : RunFrontier M),
        qs.length = L ∧ (∀ q ∈ qs, q ≤ 3) ∧ F'.rCur = none ∧
        MntiLeftInv C nodeGeom r0 rule t E (m + L) R F' ∧
        SoundPool10 F' (poolCleanCols qs P) := by
  induction L with
  | zero =>
    intro m F P hinv hr hP _ _ _
    exact ⟨[], F, rfl, (fun _ h => by cases h), hr, hinv, hP⟩
  | succ n ih =>
    intro m F P hinv hr hP hmE hdeg htri
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, qe, S, -, hqe, hflags, hrN, hinv1, hP1⟩ :=
      mnti_left_step hg ht hnm1 hinv hP (by omega)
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

theorem mnti_left_run {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false) {E : ℕ} {R : Finset Plane} (L : ℕ)
    {m : ℕ} {F : RunFrontier M} {P : List DP10}
    (hinv : MntiLeftInv C nodeGeom r0 rule t E m R F) (hP : SoundPool10 F P)
    (hmE : m + L + 2 ≤ E)
    (hdeg : ∀ j, m + 1 ≤ j → j ≤ m + L + 1 →
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4)
    (htri : ∀ j, m ≤ j → j ≤ m + L + 1 →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j)) :
    ∃ (qs : List Nat) (F' : RunFrontier M),
      qs.length = L ∧ (∀ q ∈ qs, q ≤ 3) ∧
      F'.rCur.isSome = (F.rCur.isSome && decide (L = 0)) ∧
      MntiLeftInv C nodeGeom r0 rule t E (m + L) R F' ∧
      SoundPool10 F' (poolV10Cols F.rCur.isSome qs P) := by
  cases L with
  | zero =>
    exact ⟨[], F, rfl, (fun _ h => by cases h), by simp, hinv, hP⟩
  | succ n =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, qe, S, -, hqe, hflags, hrN, hinv1, hP1⟩ :=
      mnti_left_step hg ht hnm1 hinv hP (by omega)
        (hdeg (m + 1) le_rfl (by omega)) (hdeg (m + 2) (by omega) (by omega))
        (htri m le_rfl (by omega)) (htri (m + 1) (by omega) (by omega))
        (htri (m + 2) (by omega) (by omega))
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hflags
    obtain ⟨qs, F', hlen, hqs, hrF', hinv', hP'⟩ :=
      mnti_left_run_closed hg ht hnm1 n hinv1 hrN hP1 (by omega)
        (fun j h1 h2 => hdeg j (by omega) (by omega))
        (fun j h1 h2 => htri j (by omega) (by omega))
    refine ⟨qe :: qs, F', by simp [hlen], ?_, by simp [hrF'], ?_, hP'⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hqe
      · exact hqs q hq
    · rw [show m + (n + 1) = m + 1 + n by omega]; exact hinv'

/-! ## Section 5: Re-entry into the clean run after the non-triangular edge -/

/-- **Re-entry into the clean run after a `midnt` edge (`cleanV10Core_of_midnt`).**
The target `RunFrontier` of a `MidNtToRunStep` without right flank (`has_rR = false`) across the
right corner `p_{c+1}` of the non-triangular edge `c` of interval `r` satisfies
`CleanV10Core C r E (c + 1) Wx`, given the outputs of `midnt_toRun_compl` (`hcov`, `hcompl`,
`hnbs`) and the freshness / separation facts of the `MidNtFrontier`. -/
theorem cleanV10Core_of_midnt {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {E c : ℕ} {Wx W : Finset Plane} {F : MidNtFrontier M}
    {aw aqR ra : Bool} {ext_wb qR1_ext : Nat}
    (S : MidNtToRunStep F false aw aqR ra ext_wb qR1_ext)
    (hcE : c + 3 ≤ E) (hE : E ≤ intLen C r)
    (hpA : F.pA = ivP C r c)
    (hSp : S.pB = ivP C r (c + 1)) (hSq : S.qB = ivQ C r (c + 1))
    (hcov : RunFrontierCov C S.nextFrontier (intVert C r (c + 1)))
    (hcompl : RunCompl S.nextFrontier W)
    (hW_sub : ∀ v ∈ W, v ∈ Wx ∪ runFutureSet C r E (c + 1) ∨ v ∈ S.nextFrontier.proc)
    (hnbs : unitNbs M.X (ivP C r (c + 1)) ⊆
      insert (ivP C r (c + 2)) (insert (ivQ C r (c + 1)) S.nextFrontier.charged))
    (hfut : ∀ y ∈ runFutureSet C r E (c + 1), y ∉ F.proc ∧ y ∉ F.charged)
    (hwB_fut : S.wB ∉ runFutureSet C r E (c + 1))
    (hWx_sep : ∀ y ∈ Wx, (∀ j, j + 2 ≤ E → dist (ivQ C r j) y ≠ 1 ∧ ivQ C r j ≠ y) ∧
      (∀ j, j ≤ E → ivP C r j ≠ y))
    (hWx_ch : ∀ y ∈ Wx, y ∉ F.charged ∧ y ≠ F.wA ∧ y ≠ S.wB)
    (hproc_ch : ∀ x ∈ F.proc, x ≠ F.pA → x ≠ F.wA →
      x ∈ F.charged ∨ ∀ j, c + 1 ≤ j → j < E → dist x (ivQ C r j) ≠ 1) :
    CleanV10Core C r E (c + 1) Wx S.nextFrontier := by
  classical
  have hr1 : S.r1 = none := by
    have h := S.hr1_eq
    cases h1 : S.r1 with
    | none => rfl
    | some u => rw [h1] at h; cases h
  have hch : ∀ v, v ∈ S.nextFrontier.charged ↔
      v = S.wB ∨ v = F.pA ∨ v = F.wA ∨ v ∈ F.charged := by
    intro v
    show v ∈ insert S.wB (insert F.pA (insert F.wA F.charged)) \ insOpt S.r1 ∅ ↔ _
    rw [hr1]
    simp [mem_insOpt_iff]
  have hproc : ∀ v, v ∈ S.nextFrontier.proc ↔ v = S.pB ∨ v = S.qB ∨ v = S.wB ∨ v ∈ F.proc := by
    intro v
    show v ∈ insert S.pB (insert S.qB (insert S.wB F.proc)) ↔ _
    simp
  refine
    { hm_pos := by omega
      hm_end := by omega
      hend := hE
      hcov := hcov
      hqPrev := hSq
      htPrev_spec := rfl
      hsPrev_spec := rfl
      hrNext_spec := rfl
      hrCur_spec := fun u h => by
        have h' : S.r1 = some u := h
        rw [hr1] at h'; cases h'
      hpPrev_nbs := ?_
      hcompl := fun v hvX hvW hvP => hcompl v hvX (fun hw => (hW_sub v hw).elim hvW hvP) hvP
      hfresh := ?_
      hWx_sep := hWx_sep
      hWx_ch := ?_
      hproc_ch := ?_ }
  · intro v hv
    have hv' : v ∈ unitNbs M.X (ivP C r (c + 1)) := by rw [← hSp]; exact hv
    have h := hnbs hv'
    rw [← hSq] at h
    exact h
  · intro y hy
    obtain ⟨hyp, hyc⟩ := hfut y hy
    have hne := mx_fut_ne C r hT hE hy
    refine ⟨fun hp => ?_, fun hc => ?_⟩
    · rcases (hproc y).mp hp with h | h | h | h
      · exact hne.1 (h.trans hSp)
      · exact hne.2 (h.trans hSq)
      · exact hwB_fut (h ▸ hy)
      · exact hyp h
    · rcases (hch y).mp hc with h | h | h | h
      · exact hwB_fut (h ▸ hy)
      · exact hyp (h ▸ F.hpA_mem)
      · exact hyp (h ▸ F.hwA_mem)
      · exact hyc h
  · intro y hy hc
    rcases (hch y).mp hc with h | h | h | h
    · exact (hWx_ch y hy).2.2 h
    · exact (hWx_sep y hy).2 c (by omega) (by rw [← hpA]; exact h.symm)
    · exact (hWx_ch y hy).2.1 h
    · exact (hWx_ch y hy).1 h
  · intro x hx hxp hxq
    rcases (hproc x).mp hx with h | h | h | h
    · exact absurd h hxp
    · exact absurd h hxq
    · exact Or.inl ((hch x).mpr (Or.inl h))
    · by_cases hxA : x = F.pA
      · exact Or.inl ((hch x).mpr (Or.inr (Or.inl hxA)))
      · by_cases hxw : x = F.wA
        · exact Or.inl ((hch x).mpr (Or.inr (Or.inr (Or.inl hxw))))
        · rcases hproc_ch x h hxA hxw with hc | hfar
          · exact Or.inl ((hch x).mpr (Or.inr (Or.inr (Or.inr hc))))
          · exact Or.inr hfar

/-- **Reserved right part of an `mnti` interval:** the interior neighbors `w_A`, `w_B` of the two
corners of the non-triangular edge `c` and every run vertex strictly to the right of `p_c`. -/
noncomputable def mntiRes {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (c : ℕ) (wA wB : Plane) : Finset Plane :=
  by classical exact insert wA (insert wB (runFutureSet C r (intLen C r) c))

lemma mem_mntiRes_iff {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (c : ℕ) (wA wB : Plane) {y : Plane} :
    y ∈ mntiRes C r c wA wB ↔ y = wA ∨ y = wB ∨ y ∈ runFutureSet C r (intLen C r) c := by
  classical
  simp [mntiRes]

/-- Counting helper: charged neighbors plus up to three distinct uncharged neighbors. -/
private lemma card_avoid3 {N A : Finset Plane} {a b c : Plane} {fb fc : Bool}
    (ha : a ∈ N) (haA : a ∉ A)
    (hb : fb = true → b ∈ N ∧ b ∉ A ∧ b ≠ a)
    (hc : fc = true → c ∈ N ∧ c ∉ A ∧ c ≠ a ∧ (fb = true → c ≠ b)) :
    (N ∩ A).card + 1 + (if fb then 1 else 0) + (if fc then 1 else 0) ≤ N.card := by
  classical
  have key : ∀ T : Finset Plane, T ⊆ N → (∀ x ∈ T, x ∉ A) → (N ∩ A).card + T.card ≤ N.card := by
    intro T hT hTA
    have hsub : N ∩ A ⊆ N \ T := fun x hx => by
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_sdiff.mpr ⟨h1, fun h => hTA x h h2⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset hT] at h1
    have h2 := Finset.card_le_card hT
    omega
  cases fb <;> cases fc
  · have h := key {a} (by simpa using ha) (by simpa using haA)
    simpa using h
  · obtain ⟨hcN, hcA, hca, -⟩ := hc rfl
    have h := key {a, c} (by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption) (by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption)
    rw [Finset.card_pair (Ne.symm hca)] at h
    simp
    omega
  · obtain ⟨hbN, hbA, hba⟩ := hb rfl
    have h := key {a, b} (by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption) (by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption)
    rw [Finset.card_pair (Ne.symm hba)] at h
    simp
    omega
  · obtain ⟨hbN, hbA, hba⟩ := hb rfl
    obtain ⟨hcN, hcA, hca, hcb⟩ := hc rfl
    have h := key {a, b, c} (by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption) (by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption)
    have h3 : ({a, b, c} : Finset Plane).card = 3 := by
      rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h)
        · exact hba h.symm
        · exact hca h.symm), Finset.card_pair (Ne.symm (hcb rfl))]
    rw [h3] at h
    simp
    omega



/-! ## Section 6: The `mnti` corner, window level -/

/-- **`mnti` corner bridge (`mnti_corner_cleanV10`), window level.**
From the left-half invariant at column `m` (end index `m + 2`, reserved right part
`mntiRes … (m + 2) wA wB`) to the clean invariant `CleanV10Inv … D (m + 3)` across

* the last left column `(p_{m+1}, q_{m+1})` (`cleanV10Core_lastCol_open6`),
* the left corner `p_{m+2}` of the non-triangular edge `m + 2` with interior neighbor `w_A`
  (`midnt_stepA_compl`),
* the right corner `p_{m+3}` with interior neighbor `w_B` and its apex `q_{m+3}`
  (`midnt_toRun_compl`),
* the re-entry lemma `cleanV10Core_of_midnt`.

The external counts `ext_wa`, `ext_wb` are the exact numbers of charged neighbors of `w_A`, `w_B`;
they obey the degree bookkeeping `ext + 1 + flags ≤ 5` (`deg w_A, deg w_B ≤ 5`). -/
theorem mnti_corner_cleanV10 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {r : Fin (numIntervals C)} (hr : r = cycShift (numIntervals_pos C) r0 t)
    {m : ℕ} {wA wB : Plane} {F : RunFrontier M} {P : List DP10}
    (hinv : MntiLeftInv C nodeGeom r0 rule t (m + 2) m (mntiRes C r (m + 2) wA wB) F)
    (hP : SoundPool10 F P)
    (hmD : m + 5 ≤ intLen C r)
    (hdeg1 : (unitNbs M.X (ivP C r (m + 1))).card = 4)
    (hdegA : (unitNbs M.X (ivP C r (m + 2))).card = 4)
    (htri0 : isTriEdge M.X C (intVert C r m))
    (htri1 : isTriEdge M.X C (intVert C r (m + 1)))
    (hnt : ¬ isTriEdge M.X C (intVert C r (m + 2)))
    (htriR : ∀ j, m + 3 ≤ j → j < intLen C r → isTriEdge M.X C (intVert C r j))
    (hwA_nbs : unitNbs M.X (ivP C r (m + 2)) =
      {ivP C r (m + 1), ivP C r (m + 3), ivQ C r (m + 1), wA})
    (hwA_ne : wA ≠ ivP C r (m + 1) ∧ wA ≠ ivP C r (m + 2) ∧ wA ≠ ivP C r (m + 3) ∧
      wA ≠ ivQ C r (m + 1))
    (hwB_nbs : unitNbs M.X (ivP C r (m + 3)) =
      {ivP C r (m + 2), ivP C r (m + 4), ivQ C r (m + 3), wB})
    (hwB_ne : wB ≠ ivP C r (m + 2) ∧ wB ≠ ivP C r (m + 3) ∧ wB ≠ ivP C r (m + 4) ∧
      wB ≠ ivQ C r (m + 3))
    {aqL aw aqR : Bool}
    (haqL : dist wA (ivQ C r (m + 1)) = 1 ↔ aqL = true)
    (haw : dist wA wB = 1 ↔ aw = true)
    (haqR : dist wB (ivQ C r (m + 3)) = 1 ↔ aqR = true)
    (hwB_qM : dist wB (ivQ C r (m + 1)) ≠ 1)
    (hwA_Wx : ∀ y ∈ cleanWx C nodeGeom r0 rule t, y ≠ wA ∧ dist wA y ≠ 1)
    (hwB_Wx : ∀ y ∈ cleanWx C nodeGeom r0 rule t, y ≠ wB ∧ dist wB y ≠ 1)
    (hwA_pR : ∀ j, m + 4 ≤ j → j ≤ intLen C r → dist wA (ivP C r j) ≠ 1)
    (hwA_qR : ∀ j, m + 3 ≤ j → j < intLen C r → dist wA (ivQ C r j) ≠ 1)
    (hwB_pR : ∀ j, m + 4 ≤ j → j ≤ intLen C r → dist wB (ivP C r j) ≠ 1)
    (hwB_qR : ∀ j, m + 4 ≤ j → j < intLen C r → dist wB (ivQ C r j) ≠ 1)
    (hWx_sepD : ∀ y ∈ cleanWx C nodeGeom r0 rule t,
      (∀ j, j + 2 ≤ intLen C r → dist (ivQ C r j) y ≠ 1 ∧ ivQ C r j ≠ y) ∧
      (∀ j, j ≤ intLen C r → ivP C r j ≠ y))
    (L4_ge_2 : Bool) :
    ∃ (q_ext_k ext_wa ext_wb qR1_ext : ℕ) (F1 : RunFrontier M),
      q_ext_k ≤ 4 ∧ (dist (ivQ C r m) (ivQ C r (m + 1)) = 1 → q_ext_k ≤ 3) ∧
      ext_wa + 1 + (if aqL then 1 else 0) + (if aw then 1 else 0) ≤ 5 ∧
      ext_wb + 1 + (if aw then 1 else 0) + (if aqR then 1 else 0) ≤ 5 ∧
      qR1_ext ≤ 4 ∧ F1.rCur = none ∧
      CleanV10Inv C nodeGeom r0 rule t (intLen C r) (m + 3) F1 ∧
      SoundPool10 F1
        (poolBridgeMidNtToRun false aw aqR false ext_wb qR1_ext
          (poolBridgeMidNtStepA false false aqL false ext_wa
            (poolExtractRunToOpen6 L4_ge_2 false false false false
              (poolStepCol10 false false false false false false false F.rCur.isSome false
                false 0 q_ext_k P)))) := by
  classical
  subst hr
  set r := cycShift (numIntervals_pos C) r0 t with hr
  have hT : intTEff C r ≤ 5 * Real.pi / 6 := hg.hT_bound t ht hnm1
  set R := mntiRes C r (m + 2) wA wB with hRdef
  set Wc := cleanWx C nodeGeom r0 rule t with hWc
  have hcore : CleanV10Core C r (m + 2) m (Wc ∪ R) F := hinv.core
  have hRmem : ∀ y, y ∈ R ↔ y = wA ∨ y = wB ∨ y ∈ runFutureSet C r (intLen C r) (m + 2) :=
    fun y => mem_mntiRes_iff C r (m + 2) wA wB
  have hRwA : wA ∈ R := (hRmem wA).mpr (Or.inl rfl)
  have hRwB : wB ∈ R := (hRmem wB).mpr (Or.inr (Or.inl rfl))
  -- basic facts on `w_A`, `w_B`
  have hwA_mem : wA ∈ unitNbs M.X (ivP C r (m + 2)) := by rw [hwA_nbs]; simp
  have hwB_mem : wB ∈ unitNbs M.X (ivP C r (m + 3)) := by rw [hwB_nbs]; simp
  have hdA : dist (ivP C r (m + 2)) wA = 1 := (Finset.mem_filter.mp hwA_mem).2
  have hwAX : wA ∈ M.X := (Finset.mem_filter.mp hwA_mem).1
  have hdB : dist (ivP C r (m + 3)) wB = 1 := (Finset.mem_filter.mp hwB_mem).2
  have hwBX : wB ∈ M.X := (Finset.mem_filter.mp hwB_mem).1
  have hnocommon : ∀ w ∈ M.X, dist (ivP C r (m + 2)) w = 1 → dist (ivP C r (m + 3)) w = 1 →
      False := by
    intro w hwX h1 h2
    refine hnt ((isTriEdge_iff_exists_common_nb C _).mpr ⟨w, hwX, h1, ?_⟩)
    rw [next_intVert]; exact h2
  have hwAB : wA ≠ wB := fun h => hnocommon wA hwAX hdA (by rw [h]; exact hdB)
  have hQ1X : ivQ C r (m + 1) ∈ M.X := ivQ_mem_X C r htri1
  have htri3 : isTriEdge M.X C (intVert C r (m + 3)) := htriR _ le_rfl (by omega)
  have hQ3X : ivQ C r (m + 3) ∈ M.X := ivQ_mem_X C r htri3
  have hwB_ne_q1 : wB ≠ ivQ C r (m + 1) := fun h =>
    hnocommon wB hwBX (by rw [h]; exact (ivQ_dists C r (m + 1)).2) hdB
  have hwA_fut : wA ∉ runFutureSet C r (intLen C r) (m + 2) := by
    intro hy
    obtain ⟨-, hj | hj⟩ := (mem_runFutureSet_iff C r _ (m + 2)).mp hy
    · obtain ⟨j, hj1, hjE, h⟩ := hj
      by_cases h3 : j = m + 3
      · subst h3; exact hwA_ne.2.2.1 h
      · exact (pp_sep C r (j₁ := m + 2) (j₂ := j) (by omega) hjE).1 (by rw [← h]; exact hdA)
    · obtain ⟨j, hj1, hjE, h⟩ := hj
      exact (pq_right C r hT (j₁ := m + 2) (j₂ := j) (by omega) hjE).1 (by rw [← h]; exact hdA)
  have hwB_fut3 : wB ∉ runFutureSet C r (intLen C r) (m + 3) := by
    intro hy
    obtain ⟨-, hj | hj⟩ := (mem_runFutureSet_iff C r _ (m + 3)).mp hy
    · obtain ⟨j, hj1, hjE, h⟩ := hj
      by_cases h4 : j = m + 4
      · subst h4; exact hwB_ne.2.2.1 h
      · exact (pp_sep C r (j₁ := m + 3) (j₂ := j) (by omega) hjE).1 (by rw [← h]; exact hdB)
    · obtain ⟨j, hj1, hjE, h⟩ := hj
      exact (pq_right C r hT (j₁ := m + 3) (j₂ := j) (by omega) hjE).1 (by rw [← h]; exact hdB)
  have hP3f : ivP C r (m + 3) ∈ runFutureSet C r (intLen C r) (m + 2) :=
    ivP_mem_runFutureSet C r (by omega) (by omega)
  have hP4f : ivP C r (m + 4) ∈ runFutureSet C r (intLen C r) (m + 2) :=
    ivP_mem_runFutureSet C r (by omega) (by omega)
  have hQ3f : ivQ C r (m + 3) ∈ runFutureSet C r (intLen C r) (m + 2) :=
    ivQ_mem_runFutureSet C r (by omega) (by omega) htri3
  have hP3R : ivP C r (m + 3) ∈ R := (hRmem _).mpr (Or.inr (Or.inr hP3f))
  have hP4R : ivP C r (m + 4) ∈ R := (hRmem _).mpr (Or.inr (Or.inr hP4f))
  have hQ3R : ivQ C r (m + 3) ∈ R := (hRmem _).mpr (Or.inr (Or.inr hQ3f))
  have hP3_ne : ivP C r (m + 3) ≠ wA := fun h => hwA_ne.2.2.1 h.symm
  have hP4_ne : ivP C r (m + 4) ≠ wA := fun h => hwA_fut (by rw [← h]; exact hP4f)
  have hQ3_ne : ivQ C r (m + 3) ≠ wA := fun h => hwA_fut (by rw [← h]; exact hQ3f)
  have hWxX : ∀ y ∈ Wc ∪ R, y ∈ M.X := by
    intro y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨-, hye⟩ := mem_cleanWx_iff.mp hy
      rw [hye]; exact C.mem_X _
    · rcases (hRmem y).mp hy with h | h | h
      · rw [h]; exact hwAX
      · rw [h]; exact hwBX
      · exact ((mem_runFutureSet_iff C r _ (m + 2)).mp h).1
  -- no processed vertex of the left frontier is adjacent to a reserved vertex
  have hold : ∀ y ∈ Wc ∪ R, ∀ x ∈ F.proc, dist x y ≠ 1 := by
    intro y hy x hx hd
    have hsep := hcore.hWx_sep y hy
    have hmem : y ∈ unitNbs M.X x := Finset.mem_filter.mpr ⟨hWxX y hy, hd⟩
    by_cases hxp : x = F.pPrev
    · rw [hxp] at hmem
      rcases Finset.mem_insert.mp (hcore.hpPrev_nbs hmem) with h | h
      · exact hsep.2 (m + 1) (by omega) h.symm
      rcases Finset.mem_insert.mp h with h | h
      · exact (hsep.1 m (by omega)).2 (by rw [← hcore.hqPrev]; exact h.symm)
      · exact hcore.hWx_ch y hy h
    by_cases hxq : x = F.qPrev
    · rw [hxq, hcore.hqPrev] at hd
      exact (hsep.1 m (by omega)).1 hd
    have hact : ¬ runIsActive F x := by
      rintro (h1 | h1 | h1)
      · exact hxp h1
      · exact hxq h1
      · rw [hcore.htPrev_spec] at h1; cases h1
    rcases Finset.mem_union.mp (hcore.hcov.hcov_inner x hx hact hmem) with hc | hdf
    · exact hcore.hWx_ch y hy hc
    · rcases (mem_runDeferred_iff F y).mp hdf with h1 | h1 | h1 | h1 | h1 | h1
      · exact hsep.2 m (by omega) (by rw [← hcore.hpPrev]; exact h1.symm)
      · exact (hsep.1 m (by omega)).2 (by rw [← hcore.hqPrev]; exact h1.symm)
      · rw [hcore.htPrev_spec] at h1; cases h1
      · rw [hcore.hsPrev_spec] at h1; cases h1
      · exact (hcore.hrCur_spec y h1).1 hy
      · rw [hcore.hrNext_spec] at h1; cases h1
  -- the last left column
  obtain ⟨qe, F', hqe4, hqe3, hproc, hpM, hqM, hsM, hch, hcov, hcompl, hfresh, hWx, hpc, hPool⟩ :=
    cleanV10Core_lastCol_open6 C r hT hcore hP hdeg1 htri0 htri1 L4_ge_2
  have hPm : ivP C r m ∈ F.proc := by have h := F.hp_mem; rw [hcore.hpPrev] at h; exact h
  have hQm : ivQ C r m ∈ F.proc := by have h := F.hq_mem; rw [hcore.hqPrev] at h; exact h
  have hnbK : unitNbs M.X (ivP C r (m + 1)) =
      {ivP C r m, ivP C r (m + 2), ivQ C r m, ivQ C r (m + 1)} := nb_deg4 C r m hdeg1 htri0 htri1
  have hRq : ∀ y ∈ R, y ≠ ivQ C r (m + 1) := by
    intro y hy
    rcases (hRmem y).mp hy with h | h | h
    · rw [h]; exact hwA_ne.2.2.2
    · rw [h]; exact hwB_ne_q1
    · obtain ⟨-, hj | hj⟩ := (mem_runFutureSet_iff C r _ (m + 2)).mp h
      · obtain ⟨j, hj1, hjE, rfl⟩ := hj
        exact (pq_left C r hT (j₁ := m + 1) (j₂ := j) (by omega) hjE).2.symm
      · obtain ⟨j, hj1, hjE, rfl⟩ := hj
        exact (qq_sep C r hT (j₁ := m + 1) (j₂ := j) (by omega) hjE).2.symm
  have hR' : ∀ y ∈ R, y ∉ F'.proc := by
    intro y hy hp
    have hsep := hcore.hWx_sep y (Finset.mem_union_right _ hy)
    rcases (hproc y).mp hp with h | h | h
    · exact hsep.2 (m + 1) (by omega) h.symm
    · exact hRq y hy h
    · exact hinv.hres y hy h
  have hRch' : ∀ y ∈ R, y ∉ F'.charged := fun y hy => hWx y (Finset.mem_union_right _ hy)
  have hown' : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F'.proc := by
    rw [mx_blockOf_succ]
    intro x hx
    rcases (hproc x).mp hx with h | h | h
    · rw [h]; exact Or.inr (mx_own_p hg ht hnm1 (show m + 1 + 2 ≤ intLen C r by omega))
    · rw [h]; exact Or.inr (mx_own_q hg ht hnm1 (show m + 1 + 2 ≤ intLen C r by omega) htri1)
    · exact hinv.hown x h
  set W := (Wc ∪ R) ∪ runFutureSet C r (m + 2) m with hWdef
  have hWcases : ∀ v, v ∈ W → v ∈ Wc ∨ v = wA ∨ v = wB ∨
      (∃ j, m + 3 ≤ j ∧ j ≤ intLen C r ∧ v = ivP C r j) ∨
      (∃ j, m + 3 ≤ j ∧ j < intLen C r ∧ v = ivQ C r j) ∨
      v = ivP C r (m + 2) ∨ v = ivQ C r (m + 1) ∨ v = ivP C r (m + 1) := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · rcases Finset.mem_union.mp hv with hv | hv
      · exact Or.inl hv
      · rcases (hRmem v).mp hv with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · obtain ⟨-, hj | hj⟩ := (mem_runFutureSet_iff C r _ (m + 2)).mp h
          · obtain ⟨j, hj1, hjE, hvj⟩ := hj
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, by omega, hjE, hvj⟩)))
          · obtain ⟨j, hj1, hjE, hvj⟩ := hj
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, by omega, hjE, hvj⟩))))
    · rcases fut_cases C r hv with h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  have hPm_ch : ivP C r m ∈ F'.charged := (hch _).mpr (Or.inr (Or.inl rfl))
  have hQm_ch : ivQ C r m ∈ F'.charged := (hch _).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hPA := hfresh _ (ivP_mem_runFutureSet C r (E := m + 2) (m := m + 1) (j := m + 2)
    (by omega) (by omega))
  have hQ1_nch : ivQ C r (m + 1) ∉ F'.charged := by
    intro hc
    have hf : ivQ C r (m + 1) ∈ runFutureSet C r (m + 2) m :=
      ivQ_mem_runFutureSet C r (by omega) (by omega) htri1
    rcases (hch _).mp hc with h | h | h | h
    · exact (hcore.hrCur_spec _ h).2.1 hf
    · exact (pq_right C r hT (j₁ := m) (j₂ := m + 1) (by omega) (by omega)).2 h.symm
    · exact ivQ_succ_ne C r hT (k := m) (by omega) h.symm
    · exact (hcore.hfresh _ hf).2 h
  have hmemA : ∀ v, (v = ivP C r (m + 2) ∨ v = wA ∨ v = ivP C r (m + 1) ∨
      v = ivQ C r (m + 1) ∨ v ∈ F'.charged) →
      v ∈ insert (C.poly.v (intVert C r (m + 2)))
        (insert wA (insert F'.pM (insOpt F'.qM (insOpt F'.sM F'.charged)))) := by
    intro v hv
    rw [hqM, hsM, hpM]
    simp only [Finset.mem_insert, mem_insOpt_iff]
    rcases hv with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [h]))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  have hknownA : ∀ x, (x = F'.pM ∨ F'.qM = some x) → ∀ v ∈ unitNbs M.X x,
      v ∈ W ∨ v ∈ F'.proc →
      v ∈ insert (C.poly.v (intVert C r (m + 2)))
        (insert wA (insert F'.pM (insOpt F'.qM (insOpt F'.sM F'.charged)))) := by
    intro x hx v hv hvW
    apply hmemA
    have hvd : dist x v = 1 := (Finset.mem_filter.mp hv).2
    rcases hx with hx | hx
    · rw [hx, hpM, hnbK] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with h | h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (by rw [h]; exact hPm_ch))))
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (by rw [h]; exact hQm_ch))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · have hxq : x = ivQ C r (m + 1) := by rw [hqM] at hx; exact (Option.some.inj hx).symm
      rw [hxq] at hvd
      have hproc_case : v ∈ F'.proc →
          v = ivP C r (m + 1) ∨ v = ivQ C r (m + 1) ∨ v ∈ F'.charged := by
        intro hvP
        by_cases hvp : v = ivP C r (m + 1)
        · exact Or.inl hvp
        by_cases hvq : v = ivQ C r (m + 1)
        · exact Or.inr (Or.inl hvq)
        rcases hpc v hvP hvp hvq with hc | hfar
        · exact Or.inr (Or.inr hc)
        · exact absurd (by rw [dist_comm]; exact hvd) (hfar (m + 1) le_rfl (by omega))
      rcases hvW with hW | hW
      · rcases hWcases v hW with h | h | h | h | h | h | h | h
        · exact absurd hvd ((hWx_sepD v h).1 (m + 1) (by omega)).1
        · exact Or.inr (Or.inl h)
        · exact absurd (by rw [h, dist_comm] at hvd; exact hvd) hwB_qM
        · obtain ⟨j, hj1, hjE, rfl⟩ := h
          exact absurd hvd (pq_left C r hT (j₁ := m + 1) (j₂ := j) (by omega) hjE).1
        · obtain ⟨j, hj1, hjE, rfl⟩ := h
          exact absurd hvd (qq_sep C r hT (j₁ := m + 1) (j₂ := j) (by omega) hjE).1
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inl h))
      · rcases hproc_case hW with h | h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  have hwA_not_pM : dist (ivP C r (m + 1)) wA ≠ 1 := by
    intro hd
    have h : wA ∈ unitNbs M.X (ivP C r (m + 1)) := Finset.mem_filter.mpr ⟨hwAX, hd⟩
    rw [hnbK] at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h
    · exact hinv.hres wA hRwA (by rw [h]; exact hPm)
    · exact hwA_ne.2.1 h
    · exact hinv.hres wA hRwA (by rw [h]; exact hQm)
    · exact hwA_ne.2.2.2 h
  have hwB_not_pM : dist (ivP C r (m + 1)) wB ≠ 1 := by
    intro hd
    have h : wB ∈ unitNbs M.X (ivP C r (m + 1)) := Finset.mem_filter.mpr ⟨hwBX, hd⟩
    rw [hnbK] at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h
    · exact hinv.hres wB hRwB (by rw [h]; exact hPm)
    · exact hwB_ne.1 h
    · exact hinv.hres wB hRwB (by rw [h]; exact hQm)
    · exact hwB_ne_q1 h
  have hwA_only : ∀ x ∈ F'.proc, dist x wA = 1 → aqL = true ∧ F'.qM = some x := by
    intro x hx hd
    rcases (hproc x).mp hx with h | h | h
    · rw [h] at hd; exact absurd hd hwA_not_pM
    · exact ⟨haqL.mp (by rw [h, dist_comm] at hd; exact hd), by rw [hqM, h]⟩
    · exact absurd hd (hold wA (Finset.mem_union_right _ hRwA) x h)
  -- Phase A: the left corner `p_{m+2}` and `w_A`
  obtain ⟨SA, hSAp, hSAw, hcovA, hcomplA, hownA, hPoolA⟩ :=
    midnt_stepA_compl hg ht hnm1 (c := m + 1) (show m + 1 + 3 ≤ intLen C r by omega)
      (i := intVert C r (m + 1)) (i1 := intVert C r (m + 2)) (i2 := intVert C r (m + 3))
      rfl (next_intVert C r (m + 1)) (next_intVert C r (m + 2))
      (F := F') (has_sL := false) (aqL := aqL) (sa := false)
      (ext_wa := (unitNbs M.X wA ∩ F'.charged).card) (W := W)
      hcov hcompl hown' hPool
      (congrArg Option.isSome hsM) hdegA htri1 hnt htri3
      hqM wA hwA_nbs hwA_ne
      ⟨hPA.1, hPA.2, fun u hu => by rw [hsM] at hu; cases hu⟩
      ⟨hR' _ hP3R, hRch' _ hP3R⟩
      ⟨hR' _ hRwA, hRch' _ hRwA, fun q hq => by
          rw [hqM] at hq; rw [← Option.some.inj hq]; exact hwA_ne.2.2.2.symm,
        fun u hu => by rw [hsM] at hu; cases hu⟩
      (fun u hu => by rw [hsM] at hu; cases hu)
      hwA_only
      (fun q hq hd => by
        rw [hqM] at hq; rw [← Option.some.inj hq] at hd; exact haqL.mp hd)
      le_rfl
      (fun u hu => by rw [hsM] at hu; cases hu)
      hknownA
  have hF2proc : ∀ v, v ∈ SA.nextFrontier.proc ↔
      v = ivP C r (m + 2) ∨ v = wA ∨ v ∈ F'.proc := by
    intro v
    show v ∈ insert SA.pA (insert SA.wA F'.proc) ↔ _
    rw [hSAp, hSAw]
    constructor
    · intro h
      rcases Finset.mem_insert.mp h with h | h
      · exact Or.inl h
      rcases Finset.mem_insert.mp h with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · exact Finset.mem_insert.mpr (Or.inl h)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl h))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
  have hF2ch : ∀ v, v ∈ SA.nextFrontier.charged ↔
      v = ivP C r (m + 1) ∨ v = ivQ C r (m + 1) ∨ v ∈ F'.charged := by
    intro v
    show v ∈ insert F'.pM (insOpt F'.qM (insOpt F'.sM F'.charged)) ↔ _
    rw [hqM, hsM, hpM]
    simp only [Finset.mem_insert, mem_insOpt_iff]
    constructor
    · rintro (h | h | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl (Option.some.inj h).symm)
      · cases h
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl (by rw [h]))
      · exact Or.inr (Or.inr (Or.inr h))
  have hF2pA : SA.nextFrontier.pA = ivP C r (m + 2) := hSAp
  have hF2wA : SA.nextFrontier.wA = wA := hSAw
  have hP1c2 : ivP C r (m + 1) ∈ SA.nextFrontier.charged := (hF2ch _).mpr (Or.inl rfl)
  have hQ1c2 : ivQ C r (m + 1) ∈ SA.nextFrontier.charged := (hF2ch _).mpr (Or.inr (Or.inl rfl))
  have hR2 : ∀ y ∈ R, y ≠ wA →
      y ∉ SA.nextFrontier.proc ∧ y ∉ SA.nextFrontier.charged := by
    intro y hy hne
    have hsep := hcore.hWx_sep y (Finset.mem_union_right _ hy)
    refine ⟨fun hp => ?_, fun hc => ?_⟩
    · rcases (hF2proc y).mp hp with h | h | h
      · exact hsep.2 (m + 2) le_rfl h.symm
      · exact hne h
      · exact hR' y hy h
    · rcases (hF2ch y).mp hc with h | h | h
      · exact hsep.2 (m + 1) (by omega) h.symm
      · exact hRq y hy h
      · exact hRch' y hy h
  have hwB_only : ∀ x ∈ SA.nextFrontier.proc, dist x wB = 1 →
      aw = true ∧ x = SA.nextFrontier.wA := by
    intro x hx hd
    rcases (hF2proc x).mp hx with h | h | h
    · rw [h] at hd; exact (hnocommon wB hwBX hd hdB).elim
    · exact ⟨haw.mp (by rw [h] at hd; exact hd), h.trans hSAw.symm⟩
    · rcases (hproc x).mp h with h | h | h
      · rw [h] at hd; exact absurd hd hwB_not_pM
      · rw [h, dist_comm] at hd; exact absurd hd hwB_qM
      · exact absurd hd (hold wB (Finset.mem_union_right _ hRwB) x h)
  have hqB_no : ∀ x ∈ SA.nextFrontier.proc, dist x (ivQ C r (m + 3)) ≠ 1 := by
    intro x hx hd
    rcases (hF2proc x).mp hx with h | h | h
    · rw [h] at hd
      exact (pq_right C r hT (j₁ := m + 2) (j₂ := m + 3) (by omega) (by omega)).1 hd
    · rw [h] at hd; exact hwA_qR (m + 3) le_rfl (by omega) hd
    · rcases (hproc x).mp h with h | h | h
      · rw [h] at hd
        exact (pq_right C r hT (j₁ := m + 1) (j₂ := m + 3) (by omega) (by omega)).1 hd
      · rw [h] at hd
        exact (qq_sep C r hT (j₁ := m + 1) (j₂ := m + 3) (by omega) (by omega)).1 hd
      · exact hold _ (Finset.mem_union_right _ hQ3R) x h hd
  have hmemB : ∀ v, (v = wB ∨ v = ivP C r (m + 2) ∨ v = wA ∨ v ∈ SA.nextFrontier.charged ∨
      v = ivP C r (m + 3) ∨ v = ivQ C r (m + 3)) →
      v ∈ insert wB (insert SA.nextFrontier.pA
          (insert SA.nextFrontier.wA SA.nextFrontier.charged)) ∪
        insert (C.poly.v (intVert C r (m + 3)))
          (insert (qInt (C.poly.v (intVert C r (m + 3))) (C.poly.v (intVert C r (m + 4))))
            (insOpt (none : Option Plane) ∅)) := by
    intro v hv
    rw [Finset.mem_union]
    rcases hv with h | h | h | h | h | h
    · exact Or.inl (Finset.mem_insert.mpr (Or.inl h))
    · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl (h.trans hSAp.symm))))
    · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert.mpr (Or.inl (h.trans hSAw.symm)))))
    · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem h)))
    · exact Or.inr (Finset.mem_insert.mpr (Or.inl h))
    · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl h)))
  have hknownB : ∀ x, (x = SA.nextFrontier.pA ∨ x = SA.nextFrontier.wA ∨ x = wB) →
      ∀ v ∈ unitNbs M.X x, v ∈ W ∨ v ∈ SA.nextFrontier.proc →
      v ∈ insert wB (insert SA.nextFrontier.pA
          (insert SA.nextFrontier.wA SA.nextFrontier.charged)) ∪
        insert (C.poly.v (intVert C r (m + 3)))
          (insert (qInt (C.poly.v (intVert C r (m + 3))) (C.poly.v (intVert C r (m + 4))))
            (insOpt (none : Option Plane) ∅)) := by
    intro x hx v hv hvW
    apply hmemB
    have hvd : dist x v = 1 := (Finset.mem_filter.mp hv).2
    have hprocB : (∀ z ∈ F.proc, dist z x ≠ 1) → v ∈ SA.nextFrontier.proc →
        v = ivP C r (m + 2) ∨ v = wA ∨ v ∈ SA.nextFrontier.charged := by
      intro hfar hvP
      rcases (hF2proc v).mp hvP with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · rcases (hproc v).mp h with h | h | h
        · exact Or.inr (Or.inr (by rw [h]; exact hP1c2))
        · exact Or.inr (Or.inr (by rw [h]; exact hQ1c2))
        · exact absurd (by rw [dist_comm]; exact hvd) (hfar v h)
    rcases hx with hx | hx | hx
    · rw [hx, hF2pA, hwA_nbs] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with h | h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [h]; exact hP1c2))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [h]; exact hQ1c2))))
      · exact Or.inr (Or.inr (Or.inl h))
    · have hxA : x = wA := hx.trans hF2wA
      have hfar : ∀ z ∈ F.proc, dist z x ≠ 1 := fun z hz => by
        rw [hxA]; exact hold wA (Finset.mem_union_right _ hRwA) z hz
      have hvd' : dist wA v = 1 := by rw [← hxA]; exact hvd
      rcases hvW with hW | hW
      · rcases hWcases v hW with h | h | h | h | h | h | h | h
        · exact absurd hvd' (hwA_Wx v h).2
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inl h
        · obtain ⟨j, hj1, hjE, hvj⟩ := h
          by_cases h3 : j = m + 3
          · rw [h3] at hvj; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hvj))))
          · rw [hvj] at hvd'; exact absurd hvd' (hwA_pR j (by omega) hjE)
        · obtain ⟨j, hj1, hjE, hvj⟩ := h
          rw [hvj] at hvd'; exact absurd hvd' (hwA_qR j hj1 hjE)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [h]; exact hQ1c2))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [h]; exact hP1c2))))
      · rcases hprocB hfar hW with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · have hfar : ∀ z ∈ F.proc, dist z x ≠ 1 := fun z hz => by
        rw [hx]; exact hold wB (Finset.mem_union_right _ hRwB) z hz
      have hvd' : dist wB v = 1 := by rw [← hx]; exact hvd
      rcases hvW with hW | hW
      · rcases hWcases v hW with h | h | h | h | h | h | h | h
        · exact absurd hvd' (hwB_Wx v h).2
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inl h
        · obtain ⟨j, hj1, hjE, hvj⟩ := h
          by_cases h3 : j = m + 3
          · rw [h3] at hvj; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hvj))))
          · rw [hvj] at hvd'; exact absurd hvd' (hwB_pR j (by omega) hjE)
        · obtain ⟨j, hj1, hjE, hvj⟩ := h
          by_cases h3 : j = m + 3
          · rw [h3] at hvj; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hvj))))
          · rw [hvj] at hvd'; exact absurd hvd' (hwB_qR j (by omega) hjE)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [h]; exact hQ1c2))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [h]; exact hP1c2))))
      · rcases hprocB hfar hW with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  -- Phase B: the right corner `p_{m+3}`, `w_B` and the apex `q_{m+3}`
  obtain ⟨SB, hSBp, hSBw, hSBq, hcovR, hcomplR, hownR, hnbsR, hPoolR⟩ :=
    midnt_toRun_compl hg ht hnm1 (c := m + 2) (by omega) (show m + 2 + 3 ≤ intLen C r by omega)
      (i := intVert C r (m + 2)) (i1 := intVert C r (m + 3)) (i2 := intVert C r (m + 4))
      rfl (next_intVert C r (m + 2)) (next_intVert C r (m + 3))
      (F := SA.nextFrontier) (has_rR := false) (aw := aw) (aqR := aqR) (ra := false)
      (ext_wb := (unitNbs M.X wB ∩
        (SA.nextFrontier.charged \ insOpt (none : Option Plane) ∅)).card)
      (qR1_ext := (unitNbs M.X (ivQ C r (m + 3)) ∩
        (SA.nextFrontier.charged \ insOpt (none : Option Plane) ∅)).card)
      (W := W)
      hcovA hcomplA hownA hPoolA hnt
      (show isTriEdge M.X C (intVert C r (m + 2 - 1)) from htri1)
      htri3
      wB hwB_nbs hwB_ne none rfl
      (hR2 _ hP3R hP3_ne) (hR2 _ hP4R hP4_ne) (hR2 _ hRwB (Ne.symm hwAB)) (hR2 _ hQ3R hQ3_ne)
      hwB_only le_rfl hqB_no le_rfl
      (fun hd => haqR.mp hd)
      (fun r' hr' => by cases hr')
      hknownB
  have hr1 : SB.r1 = none := by
    have h := SB.hr1_eq
    cases h1 : SB.r1 with
    | none => rfl
    | some u => rw [h1] at h; cases h
  have hprocS : ∀ w, (w = SB.pB ∨ w = SB.qB ∨ w = SB.wB ∨ w ∈ SA.nextFrontier.proc) →
      w ∈ SB.nextFrontier.proc := by
    intro w hw
    show w ∈ insert SB.pB (insert SB.qB (insert SB.wB SA.nextFrontier.proc))
    simp only [Finset.mem_insert]
    exact hw
  have hcoreR : CleanV10Core C r (intLen C r) (m + 3) Wc SB.nextFrontier := by
    refine cleanV10Core_of_midnt C r hT SB (c := m + 2) (W := W) (by omega) le_rfl hF2pA hSBp
      hSBq hcovR hcomplR ?_ hnbsR ?_ ?_ hWx_sepD ?_ ?_
    · intro v hv
      rcases hWcases v hv with h | h | h | h | h | h | h | h
      · exact Or.inl (Finset.mem_union_left _ h)
      · exact Or.inr (hprocS _ (Or.inr (Or.inr (Or.inr ((hF2proc v).mpr (Or.inr (Or.inl h)))))))
      · exact Or.inr (hprocS _ (Or.inr (Or.inr (Or.inl (h.trans hSBw.symm)))))
      · obtain ⟨j, hj1, hjE, hvj⟩ := h
        by_cases h3 : j = m + 3
        · rw [h3] at hvj; exact Or.inr (hprocS _ (Or.inl (hvj.trans hSBp.symm)))
        · rw [hvj]
          exact Or.inl (Finset.mem_union_right _ (ivP_mem_runFutureSet C r (by omega) hjE))
      · obtain ⟨j, hj1, hjE, hvj⟩ := h
        by_cases h3 : j = m + 3
        · rw [h3] at hvj; exact Or.inr (hprocS _ (Or.inr (Or.inl (hvj.trans hSBq.symm))))
        · rw [hvj]
          exact Or.inl (Finset.mem_union_right _
            (ivQ_mem_runFutureSet C r (by omega) hjE (htriR j hj1 hjE)))
      · exact Or.inr (hprocS _ (Or.inr (Or.inr (Or.inr ((hF2proc v).mpr (Or.inl h))))))
      · exact Or.inr (hprocS _ (Or.inr (Or.inr (Or.inr ((hF2proc v).mpr
          (Or.inr (Or.inr ((hproc v).mpr (Or.inr (Or.inl h))))))))))
      · exact Or.inr (hprocS _ (Or.inr (Or.inr (Or.inr ((hF2proc v).mpr
          (Or.inr (Or.inr ((hproc v).mpr (Or.inl h)))))))))
    · intro y hy
      have hy2 : y ∈ runFutureSet C r (intLen C r) (m + 2) :=
        runFutureSet_anti C r _ (by omega) hy
      exact hR2 y ((hRmem y).mpr (Or.inr (Or.inr hy2)))
        (fun h => hwA_fut (by rw [← h]; exact hy2))
    · rw [hSBw]; exact hwB_fut3
    · intro y hy
      refine ⟨fun hc => ?_, ?_, ?_⟩
      · rcases (hF2ch y).mp hc with h | h | h
        · exact (hWx_sepD y hy).2 (m + 1) (by omega) h.symm
        · exact ((hWx_sepD y hy).1 (m + 1) (by omega)).2 h.symm
        · exact hWx y (Finset.mem_union_left _ hy) h
      · rw [hF2wA]; exact (hwA_Wx y hy).1
      · rw [hSBw]; exact (hwB_Wx y hy).1
    · intro x hx hxA hxw
      rcases (hF2proc x).mp hx with h | h | h
      · exact absurd (h.trans hF2pA.symm) hxA
      · exact absurd (h.trans hF2wA.symm) hxw
      · rcases (hproc x).mp h with h | h | h
        · exact Or.inl (by rw [h]; exact hP1c2)
        · exact Or.inl (by rw [h]; exact hQ1c2)
        · refine Or.inr fun j hj hjE => ?_
          have hjt := htriR j (by omega) hjE
          exact hold _ (Finset.mem_union_right _ ((hRmem _).mpr (Or.inr (Or.inr
            (ivQ_mem_runFutureSet C r (by omega) hjE hjt))))) x h
  -- degree bookkeeping
  have hdegA5 : (unitNbs M.X wA).card ≤ 5 := by
    refine OuterM1Credits.midnt_wA_deg_le_five (intVert C r (m + 2)) hwA_mem ?_ hnt
    rw [prev_intVert_succ, next_intVert]
    intro x hx
    have hx' : x ∈ unitNbs M.X (ivP C r (m + 2)) := hx
    rw [hwA_nbs] at hx'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx' ⊢
    rcases hx' with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inl h
  have hdegB5 : (unitNbs M.X wB).card ≤ 5 := by
    have h := OuterM1Credits.midnt_wB_deg_le_five (intVert C r (m + 2)) (w := wB)
    rw [next_intVert, next_intVert] at h
    refine h hwB_mem ?_ hnt
    intro x hx
    have hx' : x ∈ unitNbs M.X (ivP C r (m + 3)) := hx
    rw [hwB_nbs] at hx'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx' ⊢
    rcases hx' with h | h | h | h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inl h
  have hA2 : ∀ z, z ∉ SA.nextFrontier.charged →
      z ∉ SA.nextFrontier.charged \ insOpt (none : Option Plane) ∅ :=
    fun z hz h => hz (Finset.mem_sdiff.mp h).1
  have hwA_nch2 : wA ∉ SA.nextFrontier.charged := by
    have h := SA.nextFrontier.hwA_not_ch
    rw [hF2wA] at h
    exact h
  have hext_wa : (unitNbs M.X wA ∩ F'.charged).card + 1 + (if aqL then 1 else 0) +
      (if aw then 1 else 0) ≤ 5 := by
    have h := card_avoid3 (N := unitNbs M.X wA) (A := F'.charged) (a := ivP C r (m + 2))
      (b := ivQ C r (m + 1)) (c := wB) (fb := aqL) (fc := aw)
      (Finset.mem_filter.mpr ⟨C.mem_X _, by rw [dist_comm]; exact hdA⟩) hPA.2
      (fun hb => ⟨Finset.mem_filter.mpr ⟨hQ1X, haqL.mpr hb⟩, hQ1_nch,
        (ivQ_ne_base C r (m + 1)).2⟩)
      (fun hc => ⟨Finset.mem_filter.mpr ⟨hwBX, haw.mpr hc⟩, hRch' _ hRwB, hwB_ne.1,
        fun _ => hwB_ne_q1⟩)
    exact le_trans h hdegA5
  have hext_wb : (unitNbs M.X wB ∩
      (SA.nextFrontier.charged \ insOpt (none : Option Plane) ∅)).card + 1 +
      (if aw then 1 else 0) + (if aqR then 1 else 0) ≤ 5 := by
    have h := card_avoid3 (N := unitNbs M.X wB)
      (A := SA.nextFrontier.charged \ insOpt (none : Option Plane) ∅)
      (a := ivP C r (m + 3)) (b := wA) (c := ivQ C r (m + 3)) (fb := aw) (fc := aqR)
      (Finset.mem_filter.mpr ⟨C.mem_X _, by rw [dist_comm]; exact hdB⟩)
      (hA2 _ (hR2 _ hP3R hP3_ne).2)
      (fun hb => ⟨Finset.mem_filter.mpr ⟨hwAX, by rw [dist_comm]; exact haw.mpr hb⟩,
        hA2 _ hwA_nch2, hP3_ne.symm⟩)
      (fun hc => ⟨Finset.mem_filter.mpr ⟨hQ3X, haqR.mpr hc⟩, hA2 _ (hR2 _ hQ3R hQ3_ne).2,
        (ivQ_ne_base C r (m + 3)).1, fun _ => hQ3_ne⟩)
    exact le_trans h hdegB5
  have hqR4 : (unitNbs M.X (ivQ C r (m + 3)) ∩
      (SA.nextFrontier.charged \ insOpt (none : Option Plane) ∅)).card ≤ 4 := by
    have h := card_avoid3 (N := unitNbs M.X (ivQ C r (m + 3)))
      (A := SA.nextFrontier.charged \ insOpt (none : Option Plane) ∅)
      (a := ivP C r (m + 3)) (b := ivP C r (m + 4)) (c := ivP C r (m + 4))
      (fb := true) (fc := false)
      (Finset.mem_filter.mpr ⟨C.mem_X _, by rw [dist_comm]; exact (ivQ_dists C r (m + 3)).1⟩)
      (hA2 _ (hR2 _ hP3R hP3_ne).2)
      (fun _ => ⟨Finset.mem_filter.mpr ⟨C.mem_X _, by
          rw [dist_comm]; exact (ivQ_dists C r (m + 3)).2⟩,
        hA2 _ (hR2 _ hP4R hP4_ne).2, (ivP_ne C r (j₁ := m + 3) (j₂ := m + 4) (by omega)
          (by omega)).symm⟩)
      (fun h => by cases h)
    have h6 := M.deg_le_six hQ3X
    simp only [ite_true, Bool.false_eq_true, ite_false] at h
    omega
  refine ⟨qe, _, _, _, SB.nextFrontier, hqe4, hqe3, hext_wa, hext_wb, hqR4, hr1,
    ⟨hcoreR, ?_⟩, hPoolR⟩
  have h := hownR
  rw [mx_blockOf_succ] at h
  exact h


/-! ## Section 7: `MntiCornerGeom` and the four `mnti` executors -/

/-- The interior neighbor `w_A` of the LEFT corner of a mid non-triangular edge is also a `.deep`
`RightEndpoint` of its block (companion of `interval_midnt_wA_leftDeep`). -/
private lemma mx_midnt_wA_rightDeep {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {e : Nat} (he1 : 1 ≤ e) (heD : e + 1 < intLen C (cycShift (numIntervals_pos C) r0 t))
    (hnt : ¬ isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) e))
    (htriL : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (e - 1)))
    (htriR : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (e + 1)))
    {wA : Plane} (hwA_int : wA ∈ bdIntNbs M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) e))
    (hwA_ne_qL : wA ≠ qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (e - 1)))
      (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) e))) :
    let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
    let b := blockOf rule.la t
    have hb : b < blocks.length := by
      rw [ruleBlocks_length]; by_cases h1 : rule.la = 1 <;> simp [b, blockOf, h1] <;> omega
    RightEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length b)
      (winOffExt C r0 rule.la rule.nodes.length (b + 1))
      (blocks[b]'hb) .deep wA := by
  intro blocks b hb
  let i₀ := winBaseIdx C r0 rule.la
  let off := winOffExt C r0 rule.la rule.nodes.length
  let m := off b + (e - 1)
  have hoff0 : off b = winOffExt C r0 rule.la rule.nodes.length b := rfl
  have hoff1 : off (b + 1) = winOffExt C r0 rule.la rule.nodes.length (b + 1) := rfl
  have hm_def : m = off b + (e - 1) := rfl
  have hm1 : m + 1 = off b + e := by omega
  have hm2 : m + 2 = off b + (e + 1) := by omega
  have hstep : off (b + 1) = off b + intLen C (cycShift (numIntervals_pos C) r0 t) :=
    winOffExt_blockOf_succ C r0 ht
  have hget : blocks[b]'hb = nodeGeom (rule.nodes[t]'ht) :=
    ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht
  have hsh_m : shiftVert C i₀ m = intVert C (cycShift (numIntervals_pos C) r0 t) (e - 1) :=
    (intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) (le_of_lt ht) (e - 1)).symm
  have hsh_m1 : shiftVert C i₀ (m + 1) = intVert C (cycShift (numIntervals_pos C) r0 t) e := by
    rw [hm1]; exact (intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) (le_of_lt ht) e).symm
  have hsh_m2 : shiftVert C i₀ (m + 2) = intVert C (cycShift (numIntervals_pos C) r0 t) (e + 1) := by
    rw [hm2]; exact (intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) (le_of_lt ht) (e + 1)).symm
  have hdegA : 4 ≤ (unitNbs M.X (C.poly.v (shiftVert C i₀ (m + 1)))).card := by
    rw [hsh_m1]; exact intVert_interior_deg_ge_four C _ (by omega) (by omega)
  have hdegB : 4 ≤ (unitNbs M.X (C.poly.v (shiftVert C i₀ (m + 2)))).card := by
    rw [hsh_m2]; exact intVert_interior_deg_ge_four C _ (by omega) (by omega)
  have hwA_int' : wA ∈ bdIntNbs M.X C (shiftVert C i₀ (m + 1)) := by rwa [hsh_m1]
  have hwA_nb : wA ∈ unitNbs M.X (C.poly.v (shiftVert C i₀ (m + 1))) := bdIntNbs_subset C _ hwA_int'
  have hdu : dist (C.poly.v (shiftVert C i₀ (m + 1))) wA = 1 := (Finset.mem_filter.mp hwA_nb).2
  have hnext : C.poly.next (shiftVert C i₀ (m + 1)) = shiftVert C i₀ (m + 2) := shiftVert_next C i₀ (m + 1)
  have hprev : C.poly.prev (shiftVert C i₀ (m + 1)) = shiftVert C i₀ m := by
    have := shiftVert_next C i₀ m; rw [← this, C.poly.prev_next]
  have hrep := bdNb_eq_add_uVec C i₀ (m + 1) hdu
  dsimp only at hrep; rw [← hnext] at hrep
  have hlo_eR := midnt_wA_angle_ge C i₀ m (by rwa [hsh_m1]) (by omega) hdegB hwA_int'
  have hsec := bdIntNb_angle_mem_sector M.hX C i₀ m (by omega) hwA_int'
  have hlo_c : walkAngle C i₀ (m + 1) + Real.pi / 3 ≤
      walkAngle C i₀ (m + 1) + ccwAngle (dirVec (C.poly.v (shiftVert C i₀ (m + 1)))
        (C.poly.v (C.poly.next (shiftVert C i₀ (m + 1))))) (dirVec (C.poly.v (shiftVert C i₀ (m + 1))) wA) := by
    have := (bdFlank_spec M.hX C (shiftVert C i₀ (m + 1)) (by omega)).2.2.2.2.1
    linarith [hsec.1]
  -- Upper bound `γ ≤ walkAngle m + π/3` since `q_L` is at `polyAngle - π/3` and `wA ≠ q_L`:
  have hhi_eL : walkAngle C i₀ (m + 1) + ccwAngle (dirVec (C.poly.v (shiftVert C i₀ (m + 1)))
        (C.poly.v (C.poly.next (shiftVert C i₀ (m + 1))))) (dirVec (C.poly.v (shiftVert C i₀ (m + 1))) wA) ≤
      walkAngle C i₀ m + Real.pi / 3 := by
    set iA := shiftVert C i₀ (m + 1)
    set p := C.poly.v iA
    set pP := C.poly.v (shiftVert C i₀ m)
    set pN := C.poly.v (C.poly.next iA)
    set qL := qInt pP p
    have hdp : dist pP p = 1 := by
      have := C.edge_dist_one (shiftVert C i₀ m); rwa [shiftVert_next] at this
    have hqLd := qInt_dists hdp
    have hqLX : qL ∈ M.X := by
      unfold isTriEdge at htriL; rw [← hsh_m, shiftVert_next] at htriL; exact htriL
    have heN : (dirVec p pN) 0 ^ 2 + (dirVec p pN) 1 ^ 2 = 1 := dirVec_unit (C.poly.v_ne_next iA)
    have heP : (dirVec p pP) 0 ^ 2 + (dirVec p pP) 1 ^ 2 = 1 :=
      dirVec_unit (by dsimp only [p, pP]; rw [← hprev]; exact C.poly.v_ne_prev iA)
    have hew : (dirVec p wA) 0 ^ 2 + (dirVec p wA) 1 ^ 2 = 1 :=
      dirVec_unit (dist_ne_zero.mp (by rw [hdu]; norm_num))
    have heqL : (dirVec p qL) 0 ^ 2 + (dirVec p qL) 1 ^ 2 = 1 :=
      dirVec_unit (dist_ne_zero.mp (by rw [hqLd.2]; norm_num))
    have hqL_ang : ccwAngle (dirVec p qL) (dirVec p pP) = Real.pi / 3 := ccwAngle_qInt_right hdp
    have hw_sec := C.nb_in_sector iA wA hwA_nb
    have hadd_poly := ccwAngle_add heN hew heP (by simpa [SimplePoly.polyAngle, hprev] using hw_sec)
    have hsep_L := ccwAngle_unit_nb_bounds hdu hqLd.2 (M.hX (Finset.mem_filter.mp hwA_nb).1 hqLX
      (by rw [← hsh_m, ← hsh_m1] at hwA_ne_qL; exact hwA_ne_qL))
    have hβ_ge_pi3 : Real.pi / 3 ≤ ccwAngle (dirVec p wA) (dirVec p pP) := by
      have hw_ne_pP : wA ≠ pP := fun h =>
        (Finset.mem_erase.mp hwA_int').1 (by rw [h, hprev])
      exact (ccwAngle_unit_nb_bounds hdu (by rwa [dist_comm]) (M.hX (Finset.mem_filter.mp hwA_nb).1 (C.mem_X _) hw_ne_pP)).1
    have hqL_sec := C.nb_in_sector iA qL (Finset.mem_filter.mpr ⟨hqLX, hqLd.2⟩)
    have hadd_qL := ccwAngle_add heN heqL heP (by simpa [SimplePoly.polyAngle, hprev] using hqL_sec)
    have hadd_L := ccwAngle_add hew heqL heP (by
      have hsub := ccwAngle_add heN hew heqL (by linarith)
      linarith)
    have hwa := walkAngle_succ C i₀ m
    have hpoly_eq : C.poly.polyAngle iA = ccwAngle (dirVec p pN) (dirVec p pP) := by
      unfold SimplePoly.polyAngle; simp [p, pN, pP, hprev]
    linarith [hsep_L.1]
  have htriL' : isTriEdge M.X C (shiftVert C i₀ m) := by rwa [hsh_m]
  exact RightEndpoint.intNbTri (m + 1) (m + 2) _ wA (by omega) (by omega) (by omega) (by omega)
    (by rw [hget]; exact (hg.hmatch t ht).1) (by rw [hget]; exact hnm1)
    (by simpa [Nat.add_sub_cancel] using htriL') (by rwa [hsh_m2]) hrep hlo_eR
    (by simpa [Nat.add_sub_cancel] using hhi_eL)

/-- **Corner geometry of an `mnti` interval (`MntiCornerGeom`).** Interval `t` of length
`D ≥ k + 6`, all interior degrees `4`, all edges triangular except the edge `k + 3`
(`p_{k+3} p_{k+4}`), whose corners have the interior neighbors `w_A` (at `p_{k+3}`) and `w_B`
(at `p_{k+4}`). Besides the shape (`hkD`, `hdeg`, `htri`, `hnt`, `hwA_nbs`, `hwB_nbs`) this records
exactly the geometric inputs consumed by the corner transition and not derived in this file:

* `aqL`, `aw`, `aqR`: adjacency flags `w_A ~ q_{k+2}`, `w_A ~ w_B`, `w_B ~ q_{k+4}`;
* `hwA_qL`, `hwB_qL`: `w_A`, `w_B` are not adjacent to the apexes to their left;
* `hwA_pR`, `hwA_qR`, `hwB_pR`, `hwB_qR`: `w_A`, `w_B` are not adjacent to the strip vertices to
  their right;
* `hphantom`: the phantom apex `qInt p_{k+3} p_{k+4}` (not in `M.X`) is not at unit distance
  from the reserved successor vertex `p_{D+1}` (see the file header). -/
structure MntiCornerGeom {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (nodeGeom : Nat → GeomBlockSpec) (r0 : Fin (numIntervals C)) (rule : RuleSpec)
    (t k : ℕ) (wA wB : Plane) (aqL aw aqR : Bool) : Prop where
  hkD : k + 6 ≤ intLen C (cycShift (numIntervals_pos C) r0 t)
  hdeg : ∀ j, 1 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) → (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4
  htri : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) → j ≠ k + 3 → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j)
  hnt : ¬ isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 3))
  hwA_nbs : unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (k + 3)) =
    {ivP C (cycShift (numIntervals_pos C) r0 t) (k + 2), ivP C (cycShift (numIntervals_pos C) r0 t) (k + 4), ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 2), wA}
  hwA_ne : wA ≠ ivP C (cycShift (numIntervals_pos C) r0 t) (k + 2) ∧ wA ≠ ivP C (cycShift (numIntervals_pos C) r0 t) (k + 3) ∧ wA ≠ ivP C (cycShift (numIntervals_pos C) r0 t) (k + 4) ∧
    wA ≠ ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 2)
  hwB_nbs : unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (k + 4)) =
    {ivP C (cycShift (numIntervals_pos C) r0 t) (k + 3), ivP C (cycShift (numIntervals_pos C) r0 t) (k + 5), ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 4), wB}
  hwB_ne : wB ≠ ivP C (cycShift (numIntervals_pos C) r0 t) (k + 3) ∧ wB ≠ ivP C (cycShift (numIntervals_pos C) r0 t) (k + 4) ∧ wB ≠ ivP C (cycShift (numIntervals_pos C) r0 t) (k + 5) ∧
    wB ≠ ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 4)
  haqL : dist wA (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 2)) = 1 ↔ aqL = true
  haw : dist wA wB = 1 ↔ aw = true
  haqR : dist wB (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 4)) = 1 ↔ aqR = true
  hwA_qL : ∀ j, j ≤ k + 1 → dist (ivQ C (cycShift (numIntervals_pos C) r0 t) j) wA ≠ 1
  hwB_qL : ∀ j, j ≤ k + 2 → dist (ivQ C (cycShift (numIntervals_pos C) r0 t) j) wB ≠ 1
  hwA_pR : ∀ j, k + 5 ≤ j → j ≤ intLen C (cycShift (numIntervals_pos C) r0 t) → dist wA (ivP C (cycShift (numIntervals_pos C) r0 t) j) ≠ 1
  hwA_qR : ∀ j, k + 4 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) → dist wA (ivQ C (cycShift (numIntervals_pos C) r0 t) j) ≠ 1
  hwB_pR : ∀ j, k + 5 ≤ j → j ≤ intLen C (cycShift (numIntervals_pos C) r0 t) → dist wB (ivP C (cycShift (numIntervals_pos C) r0 t) j) ≠ 1
  hwB_qR : ∀ j, k + 5 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) → dist wB (ivQ C (cycShift (numIntervals_pos C) r0 t) j) ≠ 1
  hphantom : ∀ y ∈ cleanWx C nodeGeom r0 rule t,
    dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 3)) y ≠ 1 ∧ ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 3) ≠ y

private lemma mx_wA_bdInt {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    {t k : ℕ} {wA wB : Plane} {aqL aw aqR : Bool}
    (hc : MntiCornerGeom C nodeGeom r0 rule t k wA wB aqL aw aqR) :
    wA ∈ bdIntNbs M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 3)) := by
  classical
  have hmem : wA ∈ unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (k + 3)) := by rw [hc.hwA_nbs]; simp
  unfold bdIntNbs
  rw [prev_intVert_succ, next_intVert]
  exact Finset.mem_erase.mpr ⟨hc.hwA_ne.1, Finset.mem_erase.mpr ⟨hc.hwA_ne.2.2.1, hmem⟩⟩

private lemma mx_wB_bdInt {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    {t k : ℕ} {wA wB : Plane} {aqL aw aqR : Bool}
    (hc : MntiCornerGeom C nodeGeom r0 rule t k wA wB aqL aw aqR) :
    wB ∈ bdIntNbs M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 4)) := by
  classical
  have hmem : wB ∈ unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (k + 4)) := by rw [hc.hwB_nbs]; simp
  unfold bdIntNbs
  rw [prev_intVert_succ, next_intVert]
  exact Finset.mem_erase.mpr ⟨hc.hwB_ne.1, Finset.mem_erase.mpr ⟨hc.hwB_ne.2.2.1, hmem⟩⟩

/-- **Degrees of `w_A`, `w_B` (`only_33` input).** Both interior neighbors of the corners of the
non-triangular edge have degree `≤ 5` (`OuterM1Credits.midnt_wA_wB_deg_le_five`). -/
theorem mntiCornerGeom_deg_le_five {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    {t k : ℕ} {wA wB : Plane} {aqL aw aqR : Bool}
    (hc : MntiCornerGeom C nodeGeom r0 rule t k wA wB aqL aw aqR) :
    (unitNbs M.X wA).card ≤ 5 ∧ (unitNbs M.X wB).card ≤ 5 := by
  classical
  have hwA_mem : wA ∈ unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (k + 3)) := by rw [hc.hwA_nbs]; simp
  have hwB_mem : wB ∈ unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (k + 4)) := by rw [hc.hwB_nbs]; simp
  constructor
  · refine OuterM1Credits.midnt_wA_deg_le_five (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 3)) hwA_mem ?_ hc.hnt
    rw [prev_intVert_succ, next_intVert]
    intro x hx
    have hx' : x ∈ unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (k + 3)) := hx
    rw [hc.hwA_nbs] at hx'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx' ⊢
    rcases hx' with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inl h
  · have h := OuterM1Credits.midnt_wB_deg_le_five (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 3)) (w := wB)
    rw [next_intVert, next_intVert] at h
    refine h hwB_mem ?_ hc.hnt
    intro x hx
    have hx' : x ∈ unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (k + 4)) := hx
    rw [hc.hwB_nbs] at hx'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx' ⊢
    rcases hx' with h | h | h | h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inl h

/-- **The reserved right part is admissible (`mntiCornerGeom_res`).** Every vertex of
`mntiRes … (k + 3) wA wB` is a `.deep` `RightEndpoint` of the current block and is separated from
the left columns `≤ k + 3`. -/
theorem mntiCornerGeom_res {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {k : ℕ} {wA wB : Plane} {aqL aw aqR : Bool}
    (hc : MntiCornerGeom C nodeGeom r0 rule t k wA wB aqL aw aqR) :
    (∀ y ∈ mntiRes C (cycShift (numIntervals_pos C) r0 t) (k + 3) wA wB, y ∈ M.X ∧ RightEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'(blockOf_lt_length nodeGeom ht))
      .deep y) ∧
    (∀ y ∈ mntiRes C (cycShift (numIntervals_pos C) r0 t) (k + 3) wA wB,
      (∀ j, j + 2 ≤ k + 3 → dist (ivQ C (cycShift (numIntervals_pos C) r0 t) j) y ≠ 1 ∧ ivQ C (cycShift (numIntervals_pos C) r0 t) j ≠ y) ∧
      (∀ j, j ≤ k + 3 → ivP C (cycShift (numIntervals_pos C) r0 t) j ≠ y)) := by
  classical
  have hT := hg.hT_bound t ht hnm1
  have hD := hc.hkD
  have hwA_mem : wA ∈ unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (k + 3)) := by rw [hc.hwA_nbs]; simp
  have hwB_mem : wB ∈ unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (k + 4)) := by rw [hc.hwB_nbs]; simp
  have hdA := (Finset.mem_filter.mp hwA_mem).2
  have hdB := (Finset.mem_filter.mp hwB_mem).2
  have htL : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 3 - 1)) := hc.htri (k + 2) (by omega) (by omega)
  have htR : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 3 + 1)) := hc.htri (k + 4) (by omega) (by omega)
  constructor
  · intro y hy
    rcases (mem_mntiRes_iff C _ (k + 3) wA wB).mp hy with h | h | h
    · rw [h]
      exact ⟨(Finset.mem_filter.mp hwA_mem).1,
        mx_midnt_wA_rightDeep hg ht hnm1 (e := k + 3) (by omega) (by omega) hc.hnt htL htR
          (mx_wA_bdInt hc) hc.hwA_ne.2.2.2⟩
    · rw [h]
      exact ⟨(Finset.mem_filter.mp hwB_mem).1,
        interval_midnt_wB_rightDeep hg ht hnm1 (e := k + 3) (by omega) (by omega) hc.hnt htL htR
          (mx_wB_bdInt hc) hc.hwB_ne.2.2.2⟩
    · obtain ⟨hyX, hj | hj⟩ := (mem_runFutureSet_iff C _ _ (k + 3)).mp h
      · obtain ⟨j, hj1, hjE, rfl⟩ := hj
        exact ⟨hyX, interval_p_rightDeep hg ht hnm1 (by omega) hjE⟩
      · obtain ⟨j, hj1, hjE, rfl⟩ := hj
        have htj := hc.htri j hjE (by omega)
        exact ⟨hyX, interval_q_rightDeep hg ht hnm1 (by omega) hjE htj⟩
  · intro y hy
    rcases (mem_mntiRes_iff C _ (k + 3) wA wB).mp hy with h | h | h
    · rw [h]
      refine ⟨fun j hj => ⟨hc.hwA_qL j (by omega), fun he => ?_⟩, fun j hj he => ?_⟩
      · exact (pq_left C (cycShift (numIntervals_pos C) r0 t) hT (j₁ := j) (j₂ := k + 3) (by omega) (by omega)).1
          (by rw [he, dist_comm]; exact hdA)
      · by_cases h3 : j = k + 3
        · rw [h3] at he; exact hc.hwA_ne.2.1 he.symm
        by_cases h2 : j = k + 2
        · rw [h2] at he; exact hc.hwA_ne.1 he.symm
        · exact (pp_sep C (cycShift (numIntervals_pos C) r0 t) (j₁ := j) (j₂ := k + 3) (by omega) (by omega)).1
            (by rw [he, dist_comm]; exact hdA)
    · rw [h]
      refine ⟨fun j hj => ⟨hc.hwB_qL j (by omega), fun he => ?_⟩, fun j hj he => ?_⟩
      · exact (pq_left C (cycShift (numIntervals_pos C) r0 t) hT (j₁ := j) (j₂ := k + 4) (by omega) (by omega)).1
          (by rw [he, dist_comm]; exact hdB)
      · by_cases h3 : j = k + 3
        · rw [h3] at he; exact hc.hwB_ne.1 he.symm
        · exact (pp_sep C (cycShift (numIntervals_pos C) r0 t) (j₁ := j) (j₂ := k + 4) (by omega) (by omega)).1
            (by rw [he, dist_comm]; exact hdB)
    · obtain ⟨hyX, hj | hj⟩ := (mem_runFutureSet_iff C _ _ (k + 3)).mp h
      · obtain ⟨i, hi1, hiE, rfl⟩ := hj
        exact ⟨fun j hj => pq_left C (cycShift (numIntervals_pos C) r0 t) hT (by omega) hiE,
          fun j hj => ivP_ne C (cycShift (numIntervals_pos C) r0 t) (by omega) (by omega)⟩
      · obtain ⟨i, hi1, hiE, rfl⟩ := hj
        exact ⟨fun j hj => qq_sep C (cycShift (numIntervals_pos C) r0 t) hT (by omega) hiE,
          fun j hj => (pq_right C (cycShift (numIntervals_pos C) r0 t) hT (by omega) hiE).2⟩

/-- Separation facts for the reserved successor vertex `p_{D+1}` (`cleanWx`): from every real apex
(`WindowChordFree`), from the phantom apex (`hphantom`), and from `w_A`, `w_B`
(`WindowChordFree` via `interval_midnt_wA_leftDeep` / `interval_midnt_wB_leftDeep`). -/
theorem mntiCornerGeom_Wx {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {k : ℕ} {wA wB : Plane} {aqL aw aqR : Bool}
    (hc : MntiCornerGeom C nodeGeom r0 rule t k wA wB aqL aw aqR) :
    (∀ y ∈ cleanWx C nodeGeom r0 rule t,
      (∀ j, j + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) → dist (ivQ C (cycShift (numIntervals_pos C) r0 t) j) y ≠ 1 ∧ ivQ C (cycShift (numIntervals_pos C) r0 t) j ≠ y) ∧
      (∀ j, j ≤ intLen C (cycShift (numIntervals_pos C) r0 t) → ivP C (cycShift (numIntervals_pos C) r0 t) j ≠ y)) ∧
    (∀ y ∈ cleanWx C nodeGeom r0 rule t, y ≠ wA ∧ dist wA y ≠ 1) ∧
    (∀ y ∈ cleanWx C nodeGeom r0 rule t, y ≠ wB ∧ dist wB y ≠ 1) := by
  classical
  have hD := hc.hkD
  have hb := blockOf_lt_length nodeGeom (rule := rule) ht
  have hbm1 : ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'hb).isM1 =
      false := by
    rw [ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht]; exact hnm1
  have htL : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 3 - 1)) := hc.htri (k + 2) (by omega) (by omega)
  have htR : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 3 + 1)) := hc.htri (k + 4) (by omega) (by omega)
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨hnext, hye⟩ := mem_cleanWx_iff.mp hy
    refine ⟨fun j hjD => ?_, fun j hj => ?_⟩
    · by_cases h3 : j = k + 3
      · rw [h3]; exact hc.hphantom y hy
      · rw [hye]
        have h := hcf (i := blockOf rule.la t) (j := blockOf rule.la t + 1) (Nat.lt_succ_self _)
          hnext (interval_q_leftDeep hg ht hnm1 hjD (hc.htri j (by omega) h3))
          (mx_next_p1 ht hnext) (mx_nonModeled_deep_p1 _ hb hbm1)
        exact ⟨h.2.1, h.2.2⟩
    · rw [hye]; exact ivP_ne C (cycShift (numIntervals_pos C) r0 t) (by omega) le_rfl
  · obtain ⟨hnext, hye⟩ := mem_cleanWx_iff.mp hy
    rw [hye]
    have h := hcf (i := blockOf rule.la t) (j := blockOf rule.la t + 1) (Nat.lt_succ_self _)
      hnext (interval_midnt_wA_leftDeep hg ht hnm1 (e := k + 3) (by omega) (by omega) hc.hnt htL
        htR (mx_wA_bdInt hc) hc.hwA_ne.2.2.2)
      (mx_next_p1 ht hnext) (mx_nonModeled_deep_p1 _ hb hbm1)
    exact ⟨h.2.2.symm, h.2.1⟩
  · obtain ⟨hnext, hye⟩ := mem_cleanWx_iff.mp hy
    rw [hye]
    have h := hcf (i := blockOf rule.la t) (j := blockOf rule.la t + 1) (Nat.lt_succ_self _)
      hnext (interval_midnt_wB_leftDeep hg ht hnm1 (e := k + 3) (by omega) (by omega) hc.hnt htL
        htR (mx_wB_bdInt hc) hc.hwB_ne.2.2.2)
      (mx_next_p1 ht hnext) (mx_nonModeled_deep_p1 _ hb hbm1)
    exact ⟨h.2.2.symm, h.2.1⟩

/-- `DP10` pool after the `qsL.length` left clean columns (`poolV10Cols`), the last pre-corner
column (`q_ext_k`), the open-left extraction, and the two flank-free `midnt` bridges
(`poolBridgeMidNtStepA` with `ext_wa`, `poolBridgeMidNtToRun` with `ext_wb`, `qR1_ext`). -/
def poolMntiCorner (L4_ge_2 aqL aw aqR l1 : Bool) (qsL : List ℕ)
    (q_ext_k ext_wa ext_wb qR1_ext : ℕ) (P1 : List DP10) : List DP10 :=
  poolBridgeMidNtToRun false aw aqR false ext_wb qR1_ext
    (poolBridgeMidNtStepA false false aqL false ext_wa
      (poolExtractRunToOpen6 L4_ge_2 false false false false
        (poolStepCol10 false false false false false false false
          (l1 && decide (qsL.length = 0)) false false 0 q_ext_k (poolV10Cols l1 qsL P1))))

/-- **`mnti` left half + corner (`mnti_cols_corner`).** From the first left column to the clean
invariant at column `k + 4` (right corner of the non-triangular edge): `k` conservative columns
(`mnti_left_run`) and `mnti_corner_cleanV10`. -/
theorem mnti_cols_corner {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {k : ℕ} {wA wB : Plane} {aqL aw aqR : Bool}
    (hc : MntiCornerGeom C nodeGeom r0 rule t k wA wB aqL aw aqR)
    {F1 : RunFrontier M} {P1 : List DP10}
    (hinv1 : MntiLeftInv C nodeGeom r0 rule t (k + 3) 1 (mntiRes C (cycShift (numIntervals_pos C) r0 t) (k + 3) wA wB) F1)
    (hP1 : SoundPool10 F1 P1) (L4_ge_2 : Bool) :
    ∃ (qsL : List ℕ) (q_ext_k ext_wa ext_wb qR1_ext : ℕ) (Fc : RunFrontier M),
      qsL.length = k ∧ (∀ q ∈ qsL, q ≤ 3) ∧ q_ext_k ≤ 4 ∧
      (dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 1)) (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 2)) = 1 → q_ext_k ≤ 3) ∧
      ext_wa + 1 + (if aqL then 1 else 0) + (if aw then 1 else 0) ≤ 5 ∧
      ext_wb + 1 + (if aw then 1 else 0) + (if aqR then 1 else 0) ≤ 5 ∧
      qR1_ext ≤ 4 ∧ Fc.rCur = none ∧
      CleanV10Inv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) (k + 4) Fc ∧
      SoundPool10 Fc
        (poolMntiCorner L4_ge_2 aqL aw aqR F1.rCur.isSome qsL q_ext_k ext_wa ext_wb qR1_ext
          P1) := by
  classical
  have hD := hc.hkD
  obtain ⟨hsepD, hwAWx, hwBWx⟩ := mntiCornerGeom_Wx hg hcf ht hnm1 hc
  obtain ⟨qs, F2, hlen, hqs, hr2, hinv2, hP2⟩ :=
    mnti_left_run hg ht hnm1 k hinv1 hP1 (by omega)
      (fun j h1 h2 => hc.hdeg j (by omega) (by omega))
      (fun j h1 h2 => hc.htri j (by omega) (by omega))
  have e1 : 1 + k = k + 1 := by omega
  rw [e1] at hinv2
  obtain ⟨qe, ea, eb, qR, Fc, h4, h3, ha, hb, hR4, hrc, hinvc, hPc⟩ :=
    mnti_corner_cleanV10 hg ht hnm1 rfl (m := k + 1) hinv2 hP2 (by omega)
      (hc.hdeg (k + 2) (by omega) (by omega)) (hc.hdeg (k + 3) (by omega) (by omega))
      (hc.htri _ (by omega) (by omega)) (hc.htri _ (by omega) (by omega)) hc.hnt
      (fun j h1 h2 => hc.htri j h2 (by omega))
      hc.hwA_nbs hc.hwA_ne hc.hwB_nbs hc.hwB_ne hc.haqL hc.haw hc.haqR
      (by rw [dist_comm]; exact hc.hwB_qL (k + 2) le_rfl)
      hwAWx hwBWx
      (fun j h1 h2 => hc.hwA_pR j (by omega) h2) (fun j h1 h2 => hc.hwA_qR j (by omega) h2)
      (fun j h1 h2 => hc.hwB_pR j (by omega) h2) (fun j h1 h2 => hc.hwB_qR j (by omega) h2)
      hsepD L4_ge_2
  have e : F2.rCur.isSome = (F1.rCur.isSome && decide (qs.length = 0)) := by rw [hr2, hlen]
  rw [e] at hPc
  exact ⟨qs, qe, ea, eb, qR, Fc, hlen, hqs, h4, h3, ha, hb, hR4, hrc, hinvc, hPc⟩

/-- **`mnti` columns + exit (`mnti_cols_extract_std`).** Left strip, non-triangular edge, right
strip (`cleanV10_tail_extract_std` from column `k + 4`). -/
theorem mnti_cols_extract_std {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {k : ℕ} {wA wB : Plane} {aqL aw aqR : Bool}
    (hc : MntiCornerGeom C nodeGeom r0 rule t k wA wB aqL aw aqR)
    {F1 : RunFrontier M} {P1 : List DP10}
    (hinv1 : MntiLeftInv C nodeGeom r0 rule t (k + 3) 1 (mntiRes C (cycShift (numIntervals_pos C) r0 t) (k + 3) wA wB) F1)
    (hP1 : SoundPool10 F1 P1)
    (L4_ge_2 M_ge_2 st3 : Bool) {em_out : Nat} (hem2 : em_out ≠ 2) :
    ∃ (qsL : List ℕ) (q_ext_k ext_wa ext_wb qR1_ext : ℕ) (qsR : List ℕ) (F' : Frontier M),
      qsL.length = k ∧ (∀ q ∈ qsL, q ≤ 3) ∧ q_ext_k ≤ 4 ∧
      (dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 1)) (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 2)) = 1 → q_ext_k ≤ 3) ∧
      ext_wa + 1 + (if aqL then 1 else 0) + (if aw then 1 else 0) ≤ 5 ∧
      ext_wb + 1 + (if aw then 1 else 0) + (if aqR then 1 else 0) ≤ 5 ∧
      qR1_ext ≤ 4 ∧
      qsR.length + k + 6 = intLen C (cycShift (numIntervals_pos C) r0 t) ∧ (∀ q ∈ qsR, q ≤ 3) ∧
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F') ∧
      SoundJuncPool (.std F')
        (.std (poolExtractRunToFrontier M_ge_2 false false (false && decide (qsR.length = 0))
          false st3 false 0
          (poolV10Cols false qsR
            (poolMntiCorner L4_ge_2 aqL aw aqR F1.rCur.isSome qsL q_ext_k ext_wa ext_wb qR1_ext
              P1)))) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') := by
  classical
  have hD := hc.hkD
  obtain ⟨qsL, qe, ea, eb, qR, Fc, hlen, hqs, h4, h3, ha, hb, hR4, hrc, hinvc, hPc⟩ :=
    mnti_cols_corner hg hcf ht hnm1 hc hinv1 hP1 L4_ge_2
  obtain ⟨qsR, F', hlenR, hqsR, hJ, hPool, hW⟩ :=
    cleanV10_tail_extract_std hg hcf ht hnm1 (m := k + 4) hinvc hPc
      (fun j h1 h2 => hc.hdeg j (by omega) h2) (fun j h1 h2 => hc.htri j h2 (by omega))
      M_ge_2 st3 hem2
  rw [hrc] at hPool
  exact ⟨qsL, qe, ea, eb, qR, qsR, F', hlen, hqs, h4, h3, ha, hb, hR4, by omega, hqsR, hJ, hPool,
    hW⟩

/-- **`mnti` columns + exit (`mnti_cols_extract_m1In`).** Left strip, non-triangular edge, right
strip (`cleanV10_tail_extract_m1In` from column `k + 4`). -/
theorem mnti_cols_extract_m1In {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht1 : t + 1 < rule.nodes.length)
    (hm1_next : (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true)
    {k : ℕ} {wA wB : Plane} {aqL aw aqR : Bool}
    (hc : MntiCornerGeom C nodeGeom r0 rule t k wA wB aqL aw aqR)
    {F1 : RunFrontier M} {P1 : List DP10}
    (hinv1 : MntiLeftInv C nodeGeom r0 rule t (k + 3) 1 (mntiRes C (cycShift (numIntervals_pos C) r0 t) (k + 3) wA wB) F1)
    (hP1 : SoundPool10 F1 P1)
    (L4_ge_2 M_ge_2 : Bool) :
    ∃ (qsL : List ℕ) (q_ext_k ext_wa ext_wb qR1_ext : ℕ) (qsR : List ℕ) (F' : M1InFrontier M),
      qsL.length = k ∧ (∀ q ∈ qsL, q ≤ 3) ∧ q_ext_k ≤ 4 ∧
      (dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 1)) (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 2)) = 1 → q_ext_k ≤ 3) ∧
      ext_wa + 1 + (if aqL then 1 else 0) + (if aw then 1 else 0) ≤ 5 ∧
      ext_wb + 1 + (if aw then 1 else 0) + (if aqR then 1 else 0) ≤ 5 ∧
      qR1_ext ≤ 4 ∧
      qsR.length + k + 6 = intLen C (cycShift (numIntervals_pos C) r0 t) ∧ (∀ q ∈ qsR, q ≤ 3) ∧
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In F') ∧
      SoundJuncPool (.m1In F')
        (.std (poolExtractRunToM1In M_ge_2 false false (false && decide (qsR.length = 0))
          false true
          (poolV10Cols false qsR
            (poolMntiCorner L4_ge_2 aqL aw aqR F1.rCur.isSome qsL q_ext_k ext_wa ext_wb qR1_ext
              P1)))) ∧
      WinInv2 C nodeGeom r0 rule 2 (t + 1) (.m1In F') := by
  classical
  have hD := hc.hkD
  obtain ⟨qsL, qe, ea, eb, qR, Fc, hlen, hqs, h4, h3, ha, hb, hR4, hrc, hinvc, hPc⟩ :=
    mnti_cols_corner hg hcf ht hnm1 hc hinv1 hP1 L4_ge_2
  obtain ⟨qsR, F', hlenR, hqsR, hJ, hPool, hW⟩ :=
    cleanV10_tail_extract_m1In hg ht hnm1 ht1 hm1_next (m := k + 4) hinvc hPc
      (fun j h1 h2 => hc.hdeg j (by omega) h2) (fun j h1 h2 => hc.htri j h2 (by omega)) M_ge_2
  rw [hrc] at hPool
  exact ⟨qsL, qe, ea, eb, qR, qsR, F', hlen, hqs, h4, h3, ha, hb, hR4, by omega, hqsR, hJ, hPool,
    hW⟩

/-- **`mnti` executor, `.std → .std` (`mnti_winInv2_step_std_std`).**
`WinInv2 … em_in t (.std Fs) → WinInv2 … (t + 1)` across an `mnti` interval: first column
(`mnti_firstCol_std`), left clean strip, non-triangular edge (`midnt` bridges), right clean strip, exit.
All column parameters are exposed with their bounds. -/
theorem mnti_winInv2_step_std_std {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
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
    {k : ℕ} {wA wB : Plane} {aqL aw aqR : Bool}
    (hc : MntiCornerGeom C nodeGeom r0 rule t k wA wB aqL aw aqR)
    (hq12 : em_in = 1 → t ≠ 0 → ∀ u ∈ M.X, dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 1) u = 1 →
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 2) u = 1 → u = ivP C (cycShift (numIntervals_pos C) r0 t) 2)
    (L4_ge_2 M_ge_2 st3 : Bool) :
    ∃ (has_L1 : Bool) (q1 : ℕ) (qsL : List ℕ) (q_ext_k ext_wa ext_wb qR1_ext : ℕ)
      (qsR : List ℕ) (F' : Frontier M),
      (has_L1 = true → em_in = 1 ∧ t ≠ 0) ∧ q1 ≤ 3 ∧
      qsL.length = k ∧ (∀ q ∈ qsL, q ≤ 3) ∧ q_ext_k ≤ 4 ∧
      (dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 1)) (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 2)) = 1 → q_ext_k ≤ 3) ∧
      ext_wa + 1 + (if aqL then 1 else 0) + (if aw then 1 else 0) ≤ 5 ∧
      ext_wb + 1 + (if aw then 1 else 0) + (if aqR then 1 else 0) ≤ 5 ∧
      qR1_ext ≤ 4 ∧
      qsR.length + k + 6 = intLen C (cycShift (numIntervals_pos C) r0 t) ∧ (∀ q ∈ qsR, q ≤ 3) ∧
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F') ∧
      SoundJuncPool (.std F')
        (.std (poolExtractRunToFrontier M_ge_2 false false (false && decide (qsR.length = 0))
          false st3 false 0
          (poolV10Cols false qsR
            (poolMntiCorner L4_ge_2 aqL aw aqR has_L1 qsL q_ext_k ext_wa ext_wb qR1_ext
              (poolInitRunFromFrontier tL_in tL_in has_L1 q1
                (poolPrepNonM1 tL_in true (t == 0) em_in P)))))) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') := by
  have hD := hc.hkD
  obtain ⟨hR, hRsep⟩ := mntiCornerGeom_res hg ht hnm1 hc
  obtain ⟨has_L1, q1, F1, hL, hq1, hr1, hinv1, hP1⟩ :=
    mnti_firstCol_std hg hcf ht hnm1 hcov hP hinv (E := k + 3) (by omega) (by omega) hR hRsep
      (hc.hdeg 1 le_rfl (by omega)) (hc.hdeg 2 (by omega) (by omega))
      (fun j hj => hc.htri j (by omega) (by omega)) hq12
  subst hr1
  obtain ⟨qsL, qe, ea, eb, qR, qsR, F', h1, h2, h3, h3', ha, hb, h4, h5, h6, hJ, hPool, hW⟩ :=
    mnti_cols_extract_std hg hcf ht hnm1 hc hinv1 hP1 L4_ge_2 M_ge_2 st3 hem2
  exact ⟨_, q1, qsL, qe, ea, eb, qR, qsR, F', hL, hq1, h1, h2, h3, h3', ha, hb, h4, h5, h6, hJ,
    hPool, hW⟩

/-- **`mnti` executor, `.std → .m1In` (`mnti_winInv2_step_std_m1In`).**
`WinInv2 … em_in t (.std Fs) → WinInv2 … (t + 1)` across an `mnti` interval: first column
(`mnti_firstCol_std`), left clean strip, non-triangular edge (`midnt` bridges), right clean strip, exit.
All column parameters are exposed with their bounds. -/
theorem mnti_winInv2_step_std_m1In {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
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
    {k : ℕ} {wA wB : Plane} {aqL aw aqR : Bool}
    (hc : MntiCornerGeom C nodeGeom r0 rule t k wA wB aqL aw aqR)
    (hq12 : em_in = 1 → t ≠ 0 → ∀ u ∈ M.X, dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 1) u = 1 →
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 2) u = 1 → u = ivP C (cycShift (numIntervals_pos C) r0 t) 2)
    (L4_ge_2 M_ge_2 : Bool) :
    ∃ (has_L1 : Bool) (q1 : ℕ) (qsL : List ℕ) (q_ext_k ext_wa ext_wb qR1_ext : ℕ)
      (qsR : List ℕ) (F' : M1InFrontier M),
      (has_L1 = true → em_in = 1 ∧ t ≠ 0) ∧ q1 ≤ 3 ∧
      qsL.length = k ∧ (∀ q ∈ qsL, q ≤ 3) ∧ q_ext_k ≤ 4 ∧
      (dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 1)) (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 2)) = 1 → q_ext_k ≤ 3) ∧
      ext_wa + 1 + (if aqL then 1 else 0) + (if aw then 1 else 0) ≤ 5 ∧
      ext_wb + 1 + (if aw then 1 else 0) + (if aqR then 1 else 0) ≤ 5 ∧
      qR1_ext ≤ 4 ∧
      qsR.length + k + 6 = intLen C (cycShift (numIntervals_pos C) r0 t) ∧ (∀ q ∈ qsR, q ≤ 3) ∧
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In F') ∧
      SoundJuncPool (.m1In F')
        (.std (poolExtractRunToM1In M_ge_2 false false (false && decide (qsR.length = 0))
          false true
          (poolV10Cols false qsR
            (poolMntiCorner L4_ge_2 aqL aw aqR has_L1 qsL q_ext_k ext_wa ext_wb qR1_ext
              (poolInitRunFromFrontier tL_in tL_in has_L1 q1
                (poolPrepNonM1 tL_in true (t == 0) em_in P)))))) ∧
      WinInv2 C nodeGeom r0 rule 2 (t + 1) (.m1In F') := by
  have hD := hc.hkD
  obtain ⟨hR, hRsep⟩ := mntiCornerGeom_res hg ht hnm1 hc
  obtain ⟨has_L1, q1, F1, hL, hq1, hr1, hinv1, hP1⟩ :=
    mnti_firstCol_std hg hcf ht hnm1 hcov hP hinv (E := k + 3) (by omega) (by omega) hR hRsep
      (hc.hdeg 1 le_rfl (by omega)) (hc.hdeg 2 (by omega) (by omega))
      (fun j hj => hc.htri j (by omega) (by omega)) hq12
  subst hr1
  obtain ⟨qsL, qe, ea, eb, qR, qsR, F', h1, h2, h3, h3', ha, hb, h4, h5, h6, hJ, hPool, hW⟩ :=
    mnti_cols_extract_m1In hg hcf ht hnm1 ht1 hm1_next hc hinv1 hP1 L4_ge_2 M_ge_2
  exact ⟨_, q1, qsL, qe, ea, eb, qR, qsR, F', hL, hq1, h1, h2, h3, h3', ha, hb, h4, h5, h6, hJ,
    hPool, hW⟩

/-- **`mnti` executor, `.m1 → .std` (`mnti_winInv2_step_m1_std`).**
Entry right after an `M1` edge (first edge of the interval triangular, both `in_m1_sel`
values): `mnti_init_fromM1`, left clean strip, non-triangular edge, right clean strip, exit.
All column parameters are exposed with their bounds. -/
theorem mnti_winInv2_step_m1_std {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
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
    {k : ℕ} {wA wB : Plane} {aqL aw aqR : Bool}
    (hc : MntiCornerGeom C nodeGeom r0 rule t k wA wB aqL aw aqR)
    (in_m1_sel st1_is_2 : Bool) (qb_ext : ℕ)
    (hqb : in_m1_sel = true →
      (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) \
        {ivP C (cycShift (numIntervals_pos C) r0 t) 0, ivP C (cycShift (numIntervals_pos C) r0 t) 1, ivQ C (cycShift (numIntervals_pos C) r0 t) 1}).card ≤ qb_ext)
    (L4_ge_2 M_ge_2 st3 : Bool) :
    ∃ (q1 : ℕ) (qsL : List ℕ) (q_ext_k ext_wa ext_wb qR1_ext : ℕ) (qsR : List ℕ)
      (F' : Frontier M),
      q1 ≤ 3 ∧
      qsL.length = k ∧ (∀ q ∈ qsL, q ≤ 3) ∧ q_ext_k ≤ 4 ∧
      (dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 1)) (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 2)) = 1 → q_ext_k ≤ 3) ∧
      ext_wa + 1 + (if aqL then 1 else 0) + (if aw then 1 else 0) ≤ 5 ∧
      ext_wb + 1 + (if aw then 1 else 0) + (if aqR then 1 else 0) ≤ 5 ∧
      qR1_ext ≤ 4 ∧
      qsR.length + k + 6 = intLen C (cycShift (numIntervals_pos C) r0 t) ∧ (∀ q ∈ qsR, q ≤ 3) ∧
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F') ∧
      SoundJuncPool (.std F')
        (.std (poolExtractRunToFrontier M_ge_2 false false (false && decide (qsR.length = 0))
          false st3 false 0
          (poolV10Cols false qsR
            (poolMntiCorner L4_ge_2 aqL aw aqR false qsL q_ext_k ext_wa ext_wb qR1_ext
              (poolInitRunFromM1 in_m1_sel false st1_is_2 q1 qb_ext P))))) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') := by
  have hD := hc.hkD
  obtain ⟨hR, hRsep⟩ := mntiCornerGeom_res hg ht hnm1 hc
  obtain ⟨q1, F1, hq1, hr1, hinv1, hP1⟩ :=
    mnti_init_fromM1 hg hcf ht hnm1 hcov hP hinv (E := k + 3) (by omega) (by omega) hR hRsep
      (hc.hdeg 1 le_rfl (by omega)) (hc.hdeg 2 (by omega) (by omega))
      (fun j hj => hc.htri j (by omega) (by omega)) in_m1_sel st1_is_2 qb_ext hqb
  obtain ⟨qsL, qe, ea, eb, qR, qsR, F', h1, h2, h3, h3', ha, hb, h4, h5, h6, hJ, hPool, hW⟩ :=
    mnti_cols_extract_std hg hcf ht hnm1 hc hinv1 hP1 L4_ge_2 M_ge_2 st3 hem2
  rw [hr1] at hPool
  exact ⟨q1, qsL, qe, ea, eb, qR, qsR, F', hq1, h1, h2, h3, h3', ha, hb, h4, h5, h6, hJ, hPool,
    hW⟩

/-- **`mnti` executor, `.m1 → .m1In` (`mnti_winInv2_step_m1_m1In`).**
Entry right after an `M1` edge (first edge of the interval triangular, both `in_m1_sel`
values): `mnti_init_fromM1`, left clean strip, non-triangular edge, right clean strip, exit.
All column parameters are exposed with their bounds. -/
theorem mnti_winInv2_step_m1_m1In {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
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
    {k : ℕ} {wA wB : Plane} {aqL aw aqR : Bool}
    (hc : MntiCornerGeom C nodeGeom r0 rule t k wA wB aqL aw aqR)
    (in_m1_sel st1_is_2 : Bool) (qb_ext : ℕ)
    (hqb : in_m1_sel = true →
      (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) \
        {ivP C (cycShift (numIntervals_pos C) r0 t) 0, ivP C (cycShift (numIntervals_pos C) r0 t) 1, ivQ C (cycShift (numIntervals_pos C) r0 t) 1}).card ≤ qb_ext)
    (L4_ge_2 M_ge_2 : Bool) :
    ∃ (q1 : ℕ) (qsL : List ℕ) (q_ext_k ext_wa ext_wb qR1_ext : ℕ) (qsR : List ℕ)
      (F' : M1InFrontier M),
      q1 ≤ 3 ∧
      qsL.length = k ∧ (∀ q ∈ qsL, q ≤ 3) ∧ q_ext_k ≤ 4 ∧
      (dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 1)) (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 2)) = 1 → q_ext_k ≤ 3) ∧
      ext_wa + 1 + (if aqL then 1 else 0) + (if aw then 1 else 0) ≤ 5 ∧
      ext_wb + 1 + (if aw then 1 else 0) + (if aqR then 1 else 0) ≤ 5 ∧
      qR1_ext ≤ 4 ∧
      qsR.length + k + 6 = intLen C (cycShift (numIntervals_pos C) r0 t) ∧ (∀ q ∈ qsR, q ≤ 3) ∧
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In F') ∧
      SoundJuncPool (.m1In F')
        (.std (poolExtractRunToM1In M_ge_2 false false (false && decide (qsR.length = 0))
          false true
          (poolV10Cols false qsR
            (poolMntiCorner L4_ge_2 aqL aw aqR false qsL q_ext_k ext_wa ext_wb qR1_ext
              (poolInitRunFromM1 in_m1_sel false st1_is_2 q1 qb_ext P))))) ∧
      WinInv2 C nodeGeom r0 rule 2 (t + 1) (.m1In F') := by
  have hD := hc.hkD
  obtain ⟨hR, hRsep⟩ := mntiCornerGeom_res hg ht hnm1 hc
  obtain ⟨q1, F1, hq1, hr1, hinv1, hP1⟩ :=
    mnti_init_fromM1 hg hcf ht hnm1 hcov hP hinv (E := k + 3) (by omega) (by omega) hR hRsep
      (hc.hdeg 1 le_rfl (by omega)) (hc.hdeg 2 (by omega) (by omega))
      (fun j hj => hc.htri j (by omega) (by omega)) in_m1_sel st1_is_2 qb_ext hqb
  obtain ⟨qsL, qe, ea, eb, qR, qsR, F', h1, h2, h3, h3', ha, hb, h4, h5, h6, hJ, hPool, hW⟩ :=
    mnti_cols_extract_m1In hg hcf ht hnm1 ht1 hm1_next hc hinv1 hP1 L4_ge_2 M_ge_2
  rw [hr1] at hPool
  exact ⟨q1, qsL, qe, ea, eb, qR, qsR, F', hq1, h1, h2, h3, h3', ha, hb, h4, h5, h6, hJ, hPool,
    hW⟩

/-! ## Section 8: Reduction of `JuncThirdGeom` / `JuncThirdSep`

Let `z` be a unit neighbor of the end junction `p_D` other than `p_{D-1}`, `p_{D+1}`, and suppose
`dist z p_j = 1` for some `1 ≤ j ≤ D - 1`.

* `j = D - 1` (**triangle case**, `juncThird_adj_last_tri`, `juncThird_adj_last_eq_apex`): `z` is
  a common unit neighbor of `p_{D-1}`, `p_D`, so the last edge is triangular and `z = q_{D-1}`.
  Hence `JuncThirdGeom` is FALSE for a triangular last edge (`D ≥ 2`) and for a non-triangular last
  edge this case never occurs — unconditionally.
* `j = D - 2` (**rhombus case**): `z` is the fourth vertex of the unit rhombus
  `p_{D-2} p_{D-1} p_D z` (a 4-cycle through the junction). It is NOT excluded by the interval
  geometry alone (`interval_p_p_dist_gt_one` only gives `dist p_{D-2} p_D > 1`); it is a chord
  between the `.deep` left endpoint `p_{D-2}` and a vertex adjacent to the junction.
* `j ≤ D - 2` (**deep cases**, including the rhombus): `p_j` is a `.deep` `LeftEndpoint` of the
  block, so whenever `z` is a future-selectable `RightEndpoint` forming a non-modeled pair with
  `.deep`, `WindowChordFree` forbids the chord (`juncThirdSep_of_windowChordFree`). No dedicated
  step lemma is needed for the rhombus in that situation; the only residual input is the
  non-modeled-pair bookkeeping `hmod` (automatic for the adjacent non-`M1`, non-anchor successor
  block: `nonModeledPair_deep_succ`).

So `JuncThirdGeom C r` ⟸ (last edge non-triangular) ∧ (deep separation), and the window version
`JuncThirdSep` ⟸ (last edge non-triangular) ∧ `WindowChordFree` ∧ `hmod`. -/

/-- **Triangle case.** A unit neighbor `v` of `p_{d+1}` adjacent to `p_d` makes the edge `d`
triangular. -/
theorem juncThird_adj_last_tri {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) {d : ℕ} {v : Plane}
    (hv : v ∈ unitNbs M.X (ivP C r (d + 1))) (hdv : dist (ivP C r d) v = 1) :
    isTriEdge M.X C (intVert C r d) := by
  refine (isTriEdge_iff_exists_common_nb C _).mpr ⟨v, (Finset.mem_filter.mp hv).1, hdv, ?_⟩
  rw [next_intVert]; exact (Finset.mem_filter.mp hv).2

/-- **Triangle case, identification.** At the end junction `p_D` (`d + 1 = D`), a third neighbor
adjacent to `p_{D-1}` is the apex `q_{D-1}` of the (then triangular) last edge. -/
theorem juncThird_adj_last_eq_apex {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) {d : ℕ} (hd : d + 1 = intLen C r) {v : Plane}
    (hv : v ∈ unitNbs M.X (ivP C r (d + 1))) (h1 : v ≠ ivP C r d) (h2 : v ≠ ivP C r (d + 2))
    (hdv : dist (ivP C r d) v = 1) :
    isTriEdge M.X C (intVert C r d) ∧ v = ivQ C r d := by
  have htri := juncThird_adj_last_tri C r hv hdv
  refine ⟨htri, ?_⟩
  rw [endJunc_nbs_of_tri C r hd htri] at hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with h | h | h
  · exact absurd h h1
  · exact absurd h h2
  · exact h

/-- **Window-free reduction (`juncThirdGeom_of_lastNt`).** For a non-triangular last edge,
`JuncThirdGeom` reduces to its deep part `k + 3 ≤ D` (the rhombus `k + 3 = D` and beyond). -/
theorem juncThirdGeom_of_lastNt {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C))
    (hnt : ∀ d, d + 1 = intLen C r → ¬ isTriEdge M.X C (intVert C r d))
    (hdeep : ∀ d, d + 1 = intLen C r →
      ∀ v ∈ unitNbs M.X (ivP C r (d + 1)), v ≠ ivP C r d → v ≠ ivP C r (d + 2) →
        ∀ k, k + 3 ≤ intLen C r → dist (ivP C r (k + 1)) v ≠ 1) :
    JuncThirdGeom C r := by
  intro d hd v hv h1 h2 k hk
  by_cases hk3 : k + 3 ≤ intLen C r
  · exact hdeep d hd v hv h1 h2 k hk3
  · have hkd : k + 1 = d := by omega
    intro hdv
    rw [hkd] at hdv
    exact hnt d hd (juncThird_adj_last_tri C r hv hdv)

/-- **`JuncThirdGeom` forces a non-triangular last edge (`juncThirdGeom_lastNt`).** For a
triangular last edge (`D ≥ 2`) the apex `q_{D-1}` is a third neighbor of `p_D` adjacent to
`p_{D-1}`, so `JuncThirdGeom` fails at `k + 2 = D`. -/
theorem juncThirdGeom_lastNt {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hgeom : JuncThirdGeom C r)
    {d : ℕ} (hd : d + 1 = intLen C r) (hd1 : 1 ≤ d) :
    ¬ isTriEdge M.X C (intVert C r d) := by
  intro htri
  have hnbs := endJunc_nbs_of_tri C r hd htri
  have hedge : dist (ivP C r d) (ivP C r (d + 1)) = 1 := by
    have := C.edge_dist_one (intVert C r d); rwa [intVert_next] at this
  have hqd : dist (ivP C r d) (ivQ C r d) = 1 := (qInt_dists hedge).1
  have hv : ivQ C r d ∈ unitNbs M.X (ivP C r (d + 1)) := by
    rw [hnbs]; simp
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  refine hgeom (k + 1) hd (ivQ C r (k + 1)) hv ?_ ?_ k (by omega) hqd
  · intro h
    rw [h, dist_self] at hqd; norm_num at hqd
  · intro h
    rw [h] at hqd
    refine dist_prev_next_ne_one C (intVert C r (k + 1 + 1)) ?_
    rw [prev_intVert_succ, next_intVert]; exact hqd

/-- A `.deep` left endpoint and ANY right endpoint of the adjacent successor block form a
non-modeled pair when neither block is `M1`, the left block is not an anchor and its last edge is
not triangular. -/
theorem nonModeledPair_deep_succ (blocks : List GeomBlockSpec) (i : Nat) (kR : EndKind)
    (hL : (blocks.getD i defaultBlockSpec).isM1 = false)
    (hR : (blocks.getD (i + 1) defaultBlockSpec).isM1 = false)
    (hanc : (blocks.getD i defaultBlockSpec).isAnc = false)
    (htL : (blocks.getD i defaultBlockSpec).tL = false) :
    NonModeledPair blocks i (i + 1) .deep kR := by
  unfold NonModeledPair
  dsimp only
  generalize blocks.getD i defaultBlockSpec = bL at *
  generalize blocks.getD (i + 1) defaultBlockSpec = bR at *
  simp [hL, hR, hanc, htL]

/-- **`JuncThirdSep` from `WindowChordFree` (`juncThirdSep_of_windowChordFree`).** For a
non-triangular last edge, the junction separation follows from `WindowChordFree`, provided every
right endpoint adjacent to the junction forms a non-modeled pair with `.deep` (`hmod`):
the case `k + 2 = D` is the triangle case (impossible), all deeper cases — in particular the
rhombus `k + 3 = D` — are chords between the `.deep` left endpoint `p_{k+1}` and a right endpoint
of a later block. -/
theorem juncThirdSep_of_windowChordFree {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hnt : ∀ d, d + 1 = intLen C (cycShift (numIntervals_pos C) r0 t) → ¬ isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) d))
    (hmod : ∀ (j : ℕ) (hj : j < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length)
      (kR : EndKind) (y : Plane), blockOf rule.la t + 1 ≤ j →
      RightEndpoint C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length j)
        (winOffExt C r0 rule.la rule.nodes.length (j + 1))
        ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[j]'hj) kR y →
      dist (C.poly.v (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)))) y = 1 →
      NonModeledPair (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t) j
        .deep kR) :
    JuncThirdSep C nodeGeom r0 rule t := by
  intro d hd v hvfut hdD h1 h2 k hk
  obtain ⟨hvX, j, hj, kR, hjb, hR⟩ := (mem_futureSelSet_iff C _ _ _ _).mp hvfut
  rw [mx_blockOf_succ] at hjb
  by_cases hk3 : k + 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t)
  · have h := hcf (i := blockOf rule.la t) (j := j) (by omega) hj
      (interval_p_leftDeep hg ht hnm1 (j := k + 1) (by omega)) hR (hmod j hj kR v hjb hR hdD)
    exact h.2.1
  · have hkd : k + 1 = d := by omega
    have hjunc : intVert C (cycShift (numIntervals_pos C) r0 t) (d + 1) =
        deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)) := by
      rw [hd, intVert_last, cycNext_eq_cycShift_one, cycShift_add]
    have hv : v ∈ unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (d + 1)) := by
      refine Finset.mem_filter.mpr ⟨hvX, ?_⟩
      show dist (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (d + 1))) v = 1
      rw [hjunc]; exact hdD
    intro hdv
    rw [hkd] at hdv
    exact hnt d hd (juncThird_adj_last_tri C (cycShift (numIntervals_pos C) r0 t) hv hdv)

/-! ## Section 9: Plain-Defect `.m1` Entry with a Triangular First Edge (`t0 = true`)

After an `M1` edge whose successor interval starts with a triangular edge, the first step is
`poolStepA5FromM1` (`outer_stepA5FromM1_preSet_cov`). Its output frontier at `p_1` carries the
swap set `Sw = N(p_1) ∩ Fm.charged` in `preSet`, so it is not a `PlainMid` frontier, and no
`PreBodyStd` frontier exists at `p_0` (the `M1` left apex `qLeft` may be processed and adjacent
to `q_0`, which contradicts `PreBodyStd.hqNext_fr` / `FrontierCov.hcov_inner`).

The executor below therefore
1. re-proves the `M1 → tri` step with the charged set exposed (`outer_stepA5FromM1_preSet_ch`,
   `left_defect_step0_m1_ch`),
2. charges the external neighbors of `p_1` by `poolChargeXp13 (ext 1)` (absorbing the swap set,
   `outer_chargeXp_cov`) and complement-charges `M.X \ W` at zero cost (`outer_complCharge13`),
   which yields a genuine `PlainMid … 1` frontier over the synthetic base frontier
   `m1BaseFrontier Fm` (`plainB_step0_m1`),
3. continues with the plain steps re-proved over the weaker base structure `PlainBase`
   (`plainB_step_mid`, `plainB_stepLast_finish`: verbatim `OuterMidCorner` proofs, only the five
   base facts actually used are kept).

Residual hypothesis `hqL` (only for a NON-triangular last edge; `m1_qLeft_junc_of_lastTri`
discharges it otherwise): the `M1` left apex `qLeft` is not a future-selectable neighbor of the
end junction `p_D`. -/

/-- **`M1 → tri` step with explicit charged set (`outer_stepA5FromM1_preSet_ch`).** Same step as
`OuterPreSwap.outer_stepA5FromM1_preSet_cov`, additionally exposing the charged set
`insert pCur (insOpt qLeft (charged \ Sw))` and the swap set `Sw = N(p_1) ∩ charged` of the
resulting frontier (needed to continue with plain steps). -/
theorem outer_stepA5FromM1_preSet_ch {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C))
    (htri : isTriEdge M.X C (deg3Idx C r))
    {F : M1OutFrontier M} {P : List DP14}
    (hcov : M1OutCov C F (deg3Idx C r)) (hP : SoundPoolM1Out F P)
    (hp1_not_proc : C.poly.v (C.poly.next (deg3Idx C r)) ∉ F.proc)
    (hp1_not_ch : C.poly.v (C.poly.next (deg3Idx C r)) ∉ F.charged)
    (hp1_ne_qL : ∀ q, F.qLeft = some q → q ≠ C.poly.v (C.poly.next (deg3Idx C r)))
    (hp1_only_pB : ∀ x ∈ F.proc, dist x (C.poly.v (C.poly.next (deg3Idx C r))) = 1 → x = F.pCur)
    (hqB_not_proc : qInt (C.poly.v (deg3Idx C r)) (C.poly.v (C.poly.next (deg3Idx C r))) ∉ F.proc)
    (hqB_not_ch : qInt (C.poly.v (deg3Idx C r)) (C.poly.v (C.poly.next (deg3Idx C r))) ∉ F.charged)
    (hqB_ne_qL : ∀ q, F.qLeft = some q → q ≠ qInt (C.poly.v (deg3Idx C r)) (C.poly.v (C.poly.next (deg3Idx C r))))
    (hqB_only : ∀ x ∈ F.proc,
      dist x (qInt (C.poly.v (deg3Idx C r)) (C.poly.v (C.poly.next (deg3Idx C r)))) = 1 →
      x = F.pCur ∨ F.qLeft = some x) :
    ∃ F' : Frontier M,
      F'.proc = insert (C.poly.v (C.poly.next (deg3Idx C r))) F.proc ∧
      F'.pCur = C.poly.v (C.poly.next (deg3Idx C r)) ∧
      F'.qCur = some (qInt (C.poly.v (deg3Idx C r)) (C.poly.v (C.poly.next (deg3Idx C r)))) ∧
      F'.sCur = none ∧
      F'.charged = insert F.pCur (insOpt F.qLeft
        (F.charged \ (unitNbs M.X (C.poly.v (C.poly.next (deg3Idx C r))) ∩ F.charged))) ∧
      F'.preSet = unitNbs M.X (C.poly.v (C.poly.next (deg3Idx C r))) ∩ F.charged ∧
      F'.preSet ⊆ unitNbs M.X (C.poly.v (C.poly.next (deg3Idx C r))) \ (F'.charged ∪ F'.deferred) ∧
      F'.preSet ⊆ F.charged ∧
      FrontierCov C F' (C.poly.next (deg3Idx C r)) ∧
      SoundPool13 F' (poolStepA5FromM1 P) := by
  classical
  let i := deg3Idx C r
  let p1 := C.poly.v (C.poly.next i)
  let qB := qInt (C.poly.v i) p1
  let Sw := unitNbs M.X p1 ∩ F.charged
  let F0 : M1OutFrontier M :=
    { proc := F.proc
      hproc_sub := F.hproc_sub
      charged := F.charged \ Sw
      hcharged_sub := Finset.sdiff_subset.trans F.hcharged_sub
      pCur := F.pCur
      hp_mem := F.hp_mem
      hp_not_ch := fun h => F.hp_not_ch (Finset.mem_sdiff.mp h).1
      qLeft := F.qLeft
      hq_sub := fun q hq => ⟨(F.hq_sub q hq).1, fun h => (F.hq_sub q hq).2.1 (Finset.mem_sdiff.mp h).1, (F.hq_sub q hq).2.2⟩
      preSet := F.preSet ∪ Sw }
  have hP0 : SoundPoolM1Out F0 P := by
    obtain ⟨d, hd_mem, hd_snd⟩ := hP
    refine ⟨d, hd_mem, fun s hgt => ?_⟩
    obtain ⟨T, pre, hsub, hpre, hind, hne, hxp, hcp, hqT, hcq, hwBPre, hsc⟩ := hd_snd s hgt
    let pre' : Finset Plane := pre ∪ (openNbPlane M.X T ∩ (F.charged ∩ Sw))
    have hpre_sub : pre ⊆ pre' := Finset.subset_union_left
    refine ⟨T, pre', hsub, preSwap_subset_openNb hpre, hind, hne, hxp,
      fun h => (hcp h).imp id (fun hp => hpre_sub hp),
      hqT,
      fun q hq hcqT => ⟨(hcq q hq hcqT).1, (hcq q hq hcqT).2.imp id (fun hp => hpre_sub hp)⟩,
      fun w hw hnb => ?_, ?_⟩
    · rcases Finset.mem_union.mp hw with hwF | hwSw
      · exact hpre_sub (hwBPre w hwF hnb)
      · obtain ⟨hwX, hwT, x, hxT, hdxw⟩ := Finset.mem_filter.mp hnb
        have hnbT : w ∈ openNbPlane M.X T := by
          refine Finset.mem_filter.mpr ⟨hwX, ?_, x, Finset.erase_subset _ _ hxT, hdxw⟩
          intro hw_inT
          by_cases hweq : w = F0.pCur
          · exact F.hp_not_ch (hweq ▸ (Finset.mem_inter.mp hwSw).2)
          · exact hwT (Finset.mem_erase.mpr ⟨hweq, hw_inT⟩)
        exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hnbT, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hwSw).2, hwSw⟩⟩)
    · simpa [F0, pre', openNb_inter_preSwap] using hsc
  have hSw_not_proc : ∀ w ∈ Sw, w ∈ F0.preSet ∧ w ∉ insert p1 F0.proc ∧ dist F0.pCur w ≠ 1 := by
    intro w hw
    refine ⟨Finset.mem_union_right _ hw, ?_, ?_⟩
    · obtain ⟨hnb, hch⟩ := Finset.mem_inter.mp hw
      rw [Finset.mem_insert]; push Not
      refine ⟨fun h => by have hd := (Finset.mem_filter.mp hnb).2; rw [h, dist_self] at hd; norm_num at hd,
        fun hmem => F.hp_not_ch ((hp1_only_pB w hmem (by rw [dist_comm]; exact (Finset.mem_filter.mp hnb).2)) ▸ hch)⟩
    · intro hdw
      obtain ⟨hnb, hch⟩ := Finset.mem_inter.mp hw
      have hw_nb_pB : w ∈ unitNbs M.X F.pCur := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hnb).1, hdw⟩
      rw [hcov.hpCur, (deg3_unitNbs_of_tri_out C i (deg3Idx_deg C r) htri).2.2.2.2] at hw_nb_pB
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw_nb_pB
      rcases hw_nb_pB with rfl | rfl | rfl
      · exact dist_prev_next_ne_one C i (by rw [dist_comm]; exact (Finset.mem_filter.mp hnb).2)
      · exact hp1_not_ch hch
      · exact hqB_not_ch hch
  have htri_out := deg3_unitNbs_of_tri_out C i (deg3Idx_deg C r) htri
  have hqB_ne_p1 : qB ≠ p1 := htri_out.2.2.1
  have hnbs_pB : unitNbs M.X F.pCur = {C.poly.v (C.poly.prev i), p1, qB} := by
    rw [hcov.hpCur]; exact htri_out.2.2.2.2
  have hpPrev_not_Sw : C.poly.v (C.poly.prev i) ∉ Sw := fun h =>
    dist_prev_next_ne_one C i (by rw [dist_comm]; exact (Finset.mem_filter.mp (Finset.mem_inter.mp h).1).2)
  have hp1_not_ch0 : p1 ∉ F0.charged := fun h => hp1_not_ch (Finset.mem_sdiff.mp h).1
  have hqB_not_ch0 : qB ∉ F0.charged := fun h => hqB_not_ch (Finset.mem_sdiff.mp h).1
  have hp1_ext0 : (unitNbs M.X p1 ∩ insOpt F0.qLeft F0.charged).card ≤ 1 := by
    have hsub : unitNbs M.X p1 ∩ insOpt F0.qLeft F0.charged ⊆ insOpt F0.qLeft ∅ := by
      intro v hv
      obtain ⟨hnb, hins⟩ := Finset.mem_inter.mp hv
      cases hq : F0.qLeft with
      | none =>
        rw [hq, insOpt] at hins
        exfalso; exact (Finset.mem_sdiff.mp hins).2 (Finset.mem_inter.mpr ⟨hnb, (Finset.mem_sdiff.mp hins).1⟩)
      | some q =>
        rw [hq, insOpt, Finset.mem_insert] at hins
        rw [insOpt, Finset.mem_insert]
        rcases hins with rfl | hch0
        · exact Or.inl rfl
        · exfalso; exact (Finset.mem_sdiff.mp hch0).2 (Finset.mem_inter.mpr ⟨hnb, (Finset.mem_sdiff.mp hch0).1⟩)
    have hcard : (insOpt F0.qLeft ∅).card ≤ 1 := by cases F0.qLeft <;> simp [insOpt]
    exact le_trans (Finset.card_le_card hsub) hcard
  let F' : Frontier M :=
    { proc := insert p1 F0.proc
      hproc_sub := Finset.insert_subset (C.mem_X _) F0.hproc_sub
      charged := insert F0.pCur (insOpt F0.qLeft F0.charged)
      hcharged_sub := Finset.insert_subset (F0.hproc_sub F0.hp_mem)
        (DPRun.insOpt_subset F0.hcharged_sub (fun q hq => (F0.hq_sub q hq).1))
      pCur := p1
      hp_mem := Finset.mem_insert_self p1 F0.proc
      hp_not_ch := by
        rw [Finset.mem_insert]; push Not
        exact ⟨fun h => hp1_not_proc (by change p1 ∈ F.proc; rw [h]; exact F.hp_mem),
          DPRun.notMem_insOpt hp1_not_ch0 hp1_ne_qL⟩
      qCur := some qB
      sCur := none
      hq_sub := fun q hq => by
        cases hq
        refine ⟨htri, by rw [Finset.mem_insert]; push Not; exact ⟨hqB_ne_p1, hqB_not_proc⟩, ?_⟩
        rw [Finset.mem_insert]; push Not
        exact ⟨fun h => hqB_not_proc (by change qB ∈ F.proc; rw [h]; exact F.hp_mem),
          DPRun.notMem_insOpt hqB_not_ch0 hqB_ne_qL⟩
      hs_sub := fun _ h => by cases h
      hqs_ne := fun _ _ _ h => by cases h
      preSet := Sw }
  have hqL_eq : F0.qLeft = F.qLeft := rfl
  have hSw_sdiff : F'.preSet ⊆ unitNbs M.X p1 \ (F'.charged ∪ F'.deferred) := by
    intro v hv
    obtain ⟨hnb, hch⟩ := Finset.mem_inter.mp hv
    refine Finset.mem_sdiff.mpr ⟨hnb, ?_⟩
    rw [Finset.mem_union]; push Not
    refine ⟨?_, ?_⟩
    · simp only [F', Finset.mem_insert, not_or]
      refine ⟨fun h => F.hp_not_ch (h ▸ hch), ?_⟩
      cases hq : F0.qLeft with
      | none =>
        rw [insOpt]
        intro hs; exact (Finset.mem_sdiff.mp hs).2 hv
      | some q =>
        rw [insOpt, Finset.mem_insert, not_or]
        exact ⟨fun h => (F.hq_sub q (hqL_eq ▸ hq)).2.1 (h ▸ hch), fun hs => (Finset.mem_sdiff.mp hs).2 hv⟩
    · simp only [F', Frontier.deferred, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => by subst h; exact hqB_not_ch hch, fun h => by subst h; exact hp1_not_ch hch⟩
  have hmem_insOpt : ∀ {S : Finset Plane} {o : Option Plane} {z : Plane}, z ∈ S → z ∈ insOpt o S := by
    intro S o z hz; cases o <;> simp [insOpt, hz]
  refine ⟨F', rfl, rfl, rfl, rfl, rfl, rfl, hSw_sdiff, Finset.inter_subset_right, ⟨rfl, ?_, ?_, Finset.inter_subset_left, ?_⟩, ?_⟩
  · rw [C.poly.prev_next, ← hcov.hpCur]; exact Finset.mem_insert_self _ _
  · intro q hq; cases hq; rw [C.poly.prev_next]; exact ⟨htri, rfl⟩
  · intro x hx hne v hv
    have hx_old : x ∈ F.proc := (Finset.mem_insert.mp hx).resolve_left hne
    by_cases hxp : x = F.pCur
    · subst hxp
      refine Finset.mem_union_left _ ?_
      rw [hnbs_pB] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem
          (hmem_insOpt (Finset.mem_sdiff.mpr ⟨hcov.hpPrev_ch, hpPrev_not_Sw⟩)))
      · exact Finset.mem_union_right _ (by simp [F', Frontier.deferred])
      · exact Finset.mem_union_right _ (by simp [F', Frontier.deferred])
    · rcases Finset.mem_union.mp (hcov.hcov_inner x hx_old hxp hv) with hL | hR
      · rcases Finset.mem_insert.mp hL with rfl | hins
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
        · by_cases hvSw : v ∈ Sw
          · exact Finset.mem_union_right _ hvSw
          · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem ?_))
            cases hq : F0.qLeft with
            | none =>
              rw [hqL_eq] at hq; rw [hq, insOpt] at hins
              rw [insOpt]; exact Finset.mem_sdiff.mpr ⟨hins, hvSw⟩
            | some q =>
              rw [hqL_eq] at hq; rw [hq, insOpt, Finset.mem_insert] at hins
              rw [insOpt, Finset.mem_insert]
              rcases hins with rfl | hc
              · exact Or.inl rfl
              · exact Or.inr (Finset.mem_sdiff.mpr ⟨hc, hvSw⟩)
      · refine Finset.mem_union_left _ ?_
        rw [hnbs_pB] at hR; simp only [Finset.mem_insert, Finset.mem_singleton] at hR
        rcases hR with rfl | rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem
            (hmem_insOpt (Finset.mem_sdiff.mpr ⟨hcov.hpPrev_ch, hpPrev_not_Sw⟩)))
        · exact Finset.mem_union_right _ (by simp [F', Frontier.deferred])
        · exact Finset.mem_union_right _ (by simp [F', Frontier.deferred])
  · exact SoundPool13.paretoMap_from14
      (fun d hd => SoundDP13.stepA5FromM1 (F := F0) p1 qB (C.mem_X _) hp1_not_proc hp1_not_ch0 hp1_ne_qL
        hp1_only_pB hp1_ext0 htri hqB_not_proc hqB_ne_p1 hqB_not_ch0 hqB_ne_qL hqB_only hd Sw hSw_not_proc) hP0

/-- **Left defect step `0` from an `M1` output frontier, explicit form (`left_defect_step0_m1_ch`).**
`OuterMidCorner.left_defect_step0_m1` with the charged set and the swap set of the resulting
frontier exposed. -/
theorem left_defect_step0_m1_ch {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = true)
    (hD : 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    {Fm : M1OutFrontier M} {P : List DP14} {em_in : Nat}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.m1 Fm)) :
    ∃ F1 : Frontier M,
      F1.proc = insert (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (1))) Fm.proc ∧ F1.pCur = (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (1))) ∧ F1.qCur = some (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (0))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (1)))) ∧
      F1.sCur = none ∧
      F1.charged = insert Fm.pCur (insOpt Fm.qLeft
        (Fm.charged \ (unitNbs M.X (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (1))) ∩ Fm.charged))) ∧
      F1.preSet = unitNbs M.X (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (1))) ∩ Fm.charged ∧
      F1.preSet ⊆ unitNbs M.X (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (1))) \ (F1.charged ∪ F1.deferred) ∧ F1.preSet ⊆ Fm.charged ∧
      FrontierCov C F1 (intVert C (cycShift (numIntervals_pos C) r0 t) (1)) ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F1.proc ∧
      SoundPool13 F1 (DPEval.poolStepA5FromM1 P) := by
  classical
  let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
  let i₀ := winBaseIdx C r0 rule.la
  let off := winOffExt C r0 rule.la rule.nodes.length
  let b := blockOf rule.la t
  let r := cycShift (numIntervals_pos C) r0 t
  let iCur := deg3Idx C r
  let pN := C.poly.v (C.poly.next iCur)
  let qB := qInt (C.poly.v iCur) pN
  have hb_lt : b < blocks.length := blockOf_lt_length nodeGeom ht
  have hget_b : blocks[b]'hb_lt = nodeGeom (rule.nodes[t]'ht) :=
    ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht
  have hsh_b : shiftVert C i₀ (off b) = iCur := shiftVert_winOffExt_blockOf C r0 (by omega)
  have hsh_n : shiftVert C i₀ (off b + 1) = C.poly.next iCur := by rw [← shiftVert_next, hsh_b]
  have hpos_b : off b + 1 ≤ off (b + 1) := ruleWindowGeom_block_len_pos hg hb_lt
  have htri : isTriEdge M.X C iCur := (hg.hmatch t ht).2.2.2.2.2.1 ht0
  have hnot_m1In : ∀ Fmi, JuncFrontier.m1 Fm ≠ .m1In Fmi := fun _ h => by cases h
  have hqB_fut : qB ∈ futureSelSet C i₀ off blocks b :=
    (mem_futureSelSet_iff ..).mpr ⟨htri, b, hb_lt, .q0, le_rfl,
      by dsimp only [qB, pN]; rw [← hsh_n, ← hsh_b]
         exact RightEndpoint.q0 hpos_b (Or.inl (by rw [hget_b]; exact ht0))⟩
  have hpN_fut : pN ∈ futureSelSet C i₀ off blocks b :=
    (mem_futureSelSet_iff ..).mpr ⟨C.mem_X _, b, hb_lt, .p1, le_rfl,
      by dsimp only [pN]; rw [← hsh_n]; exact RightEndpoint.p1 hpos_b⟩
  have hch_d : Disjoint Fm.charged (futureSelSet C i₀ off blocks b) := hinv.hinv.hch_disj hnot_m1In
  have hpN_fr := winInv_pNext_fresh hg hcf (by omega) hb_lt hcov hinv.hinv.hown
    (fun Fs hF => (hinv.hinv.hstd Fs hF).2.1)
    (fun Fm' hF => let hm := hinv.hinv.hm1 Fm' hF; ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.2.1⟩)
    (fun Fmi hF => absurd hF (hnot_m1In Fmi))
  have hqN_fr := winInv_qNext_fresh hg hcf (by omega) hb_lt (Or.inl (by rw [hget_b]; exact ht0)) hcov
    hinv.hinv.hown
    (fun Fs hF => (hinv.hinv.hstd Fs hF).2.1)
    (fun Fs hF => (hinv.hinv.hstd Fs hF).2.2.2.2.2)
    (fun Fm' hF => let hm := hinv.hinv.hm1 Fm' hF;
      ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1⟩)
    hnot_m1In
  obtain ⟨F1, h1p, h1pc, h1q, h1s, h1ch, h1pre, h1pre_sub, h1pre_ch, hFcov1, hP1⟩ :=
    outer_stepA5FromM1_preSet_ch C r htri hcov.1 hP
      hpN_fr.1
      (Finset.disjoint_right.mp hch_d hpN_fut)
      (fun q hq => (hpN_fr.2.1 Fm rfl q hq).1)
      (fun x hx hd => by rw [hcov.1.hpCur]; exact hpN_fr.2.2 x hx hd)
      hqN_fr.1
      (Finset.disjoint_right.mp hch_d hqB_fut)
      (fun q hq => hqN_fr.2.1 Fm rfl q hq)
      (fun x hx hd => by
        rcases hqN_fr.2.2 rfl x hx hd with hcur | ⟨Fm', hEq, hqL⟩
        · exact Or.inl (by rw [hcov.1.hpCur]; exact hcur)
        · cases hEq; exact Or.inr hqL)
  have hnx : C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) = (intVert C (cycShift (numIntervals_pos C) r0 t) (1)) := by
    rw [← intVert_zero C (cycShift (numIntervals_pos C) r0 t), intVert_next]
  have h1p' : F1.proc = insert (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (1))) Fm.proc := by rw [← hnx]; exact h1p
  have hown0 : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) Fm.proc := ownedBefore_succ hg ht hnm1 hinv.hinv.hown
  refine ⟨F1, h1p', by rw [← hnx]; exact h1pc, by rw [intVert_zero, ← hnx]; exact h1q, h1s,
    by rw [← hnx]; exact h1ch, by rw [← hnx]; exact h1pre,
    by rw [← hnx]; exact h1pre_sub, h1pre_ch, by rw [← hnx]; exact hFcov1, ?_, hP1⟩
  rw [h1p']
  by_cases hD2 : intLen C (cycShift (numIntervals_pos C) r0 t) = 2
  · have hL := interval_p_leftP1 (C := C) (nodeGeom := nodeGeom) (r0 := r0) (rule := rule) ht
    rw [hD2] at hL
    exact ownedBefore_succ_insert ht hL hown0
  · exact ownedBefore_succ_insert ht (interval_p_leftDeep hg ht hnm1 (j := 1) (by omega)) hown0

/-- **Base data of a plain chain (`PlainBase`).** The five facts about the base frontier `F0` at
`p_0` that the plain steps `p_1 → … → p_D` actually use (`PreBodyStd` provides them for a standard
pre-body frontier with `qCur = none`; `m1BaseFrontier` provides them after an `M1` edge). -/
structure PlainBase {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (nodeGeom : Nat → GeomBlockSpec) (r0 : Fin (numIntervals C)) (rule : RuleSpec)
    (t : Nat) (F : Frontier M) : Prop where
  hpCur : F.pCur = C.poly.v (deg3Idx C (cycShift (numIntervals_pos C) r0 t))
  hq_none : F.qCur = none
  hdeep : ∀ (hb : blockOf rule.la t < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length)
      {y : Plane}, y ∈ M.X →
      RightEndpoint C (winBaseIdx C r0 rule.la)
        (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
        (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
        ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'hb) .deep y →
      y ∉ F.charged ∧ (∀ x ∈ F.proc, 1 < dist x y ∧ dist x y ≠ 1 ∧ x ≠ y)
  hpNext : ∀ x ∈ F.proc,
      dist x (C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 t)))) = 1 → x = F.pCur
  hjunc : ∀ v ∈ F.charged, v ∈ (futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1))) → dist (C.poly.v (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)))) v = 1 → False

/-- **Freshness of a reserved `.deep` right endpoint in a `PlainMid` frontier.** -/
theorem plainB_deep_fresh {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    {t : Nat} (ht : t < rule.nodes.length)
    {F0 : Frontier M} (hpre : PlainBase C nodeGeom r0 rule t F0)
    {W : Finset Plane} {j : Nat} {F : Frontier M} (hmid : PlainMid C r0 t W F0 j F)
    {y : Plane} (hyX : y ∈ M.X)
    (hyR : RightEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'(blockOf_lt_length nodeGeom ht))
      .deep y)
    (hyW : y ∈ W)
    (hp : ∀ i, 1 ≤ i → i ≤ j → y ≠ (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (i))))
    (hq : ∀ i, i + 1 < j → y ≠ (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (i))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (i + 1))))) :
    y ∉ F.proc ∧ y ∉ F.charged ∧
      (∀ x ∈ F.proc, dist x y = 1 → ∃ i, 1 ≤ i ∧ i ≤ j ∧ x = (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (i)))) := by
  classical
  have hb := blockOf_lt_length nodeGeom ht
  obtain ⟨hy_ch0, hy_far⟩ := hpre.hdeep hb hyX hyR
  have hp0_proc : (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (0))) ∈ F0.proc := by
    rw [intVert_zero, ← hpre.hpCur]; exact F0.hp_mem
  refine ⟨?_, ?_, ?_⟩
  · intro hmem
    rcases hmid.hproc y hmem with h0 | ⟨i, hi1, hij, hyi⟩
    · exact (hy_far y h0).2.2 rfl
    · exact hp i hi1 hij hyi
  · intro hmem
    rcases hmid.hch y hmem with h0 | ⟨hq0, _⟩ | ⟨_, hnW⟩ | ⟨i, hij, hyi⟩ | ⟨i, hij, hyi⟩
    · exact hy_ch0 h0
    · rw [hpre.hq_none] at hq0; cases hq0
    · exact hnW hyW
    · by_cases hi0 : i = 0
      · subst hi0; exact (hy_far _ hp0_proc).2.2 hyi.symm
      · exact hp i (by omega) (by omega) hyi
    · exact hq i hij hyi
  · intro x hx hd
    rcases hmid.hproc x hx with h0 | h
    · exact absurd hd (hy_far x h0).2.1
    · exact h

/-- **Side conditions of the plain step `p_{k+1} → p_{k+2}`** from a `PlainMid` frontier:
freshness and separation of `p_{k+2}` and (for a triangular edge) `q_{k+1}`, identification of
the live apex `F.qCur`, and the full neighbor cover of the retiring vertex `p_{k+1}`. -/
theorem plainB_step_core {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : Nat} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {F0 : Frontier M} (hpre : PlainBase C nodeGeom r0 rule t F0)
    {W : Finset Plane} (hW : PlainW C r0 t W)
    {k : Nat} (hkD : k + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    {F : Frontier M} (hmid : PlainMid C r0 t W F0 (k + 1) F)
    (hapex : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (k)) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1)) → (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1)))) ≠ (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2))))) :
    (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2))) ∉ F.proc ∧ (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2))) ∉ F.charged ∧
    (∀ x ∈ F.proc, dist x (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2))) = 1 → x = F.pCur) ∧
    (∀ q, F.qCur = some q → q = (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1)))) ∧ isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (k))) ∧
    (∀ q, F.qCur = some q → q ≠ (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2))) ∧ dist (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2))) q ≠ 1) ∧
    (isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1)) →
      (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2)))) ∉ F.proc ∧ (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2)))) ∉ F.charged ∧
      (∀ q, F.qCur = some q → (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2)))) ≠ q) ∧
      (∀ x ∈ F.proc, dist x (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2)))) = 1 → x = F.pCur)) ∧
    (∀ v ∈ unitNbs M.X (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))), v = (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2))) ∨
      (isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1)) ∧ v = (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2))))) ∨ v ∈ F.charged ∪ F.deferred) := by
  classical
  have hT := hg.hT_bound t ht hnm1
  have hb := blockOf_lt_length nodeGeom ht
  have hprev : C.poly.prev (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1)) = (intVert C (cycShift (numIntervals_pos C) r0 t) (k)) := by
    rw [← intVert_next C _ k, C.poly.prev_next]
  have hpc : F.pCur = (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) := hmid.hcov.hpCur
  have hpk_ch : (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k))) ∈ F.charged := by
    have := hmid.hcov.hpPrev_ch; rwa [hprev] at this
  have hd12 : dist (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2))) = 1 := by
    have := C.edge_dist_one (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1)); rwa [intVert_next] at this
  have hqid : ∀ q, F.qCur = some q → q = (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1)))) ∧ isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (k)) := by
    intro q hq
    obtain ⟨htri, hqe⟩ := hmid.hcov.hq_tri q hq
    rw [hprev] at htri hqe
    exact ⟨hqe, htri⟩
  obtain ⟨hpN_np, hpN_nc, hpN_adj⟩ := plainB_deep_fresh ht hpre hmid (C.mem_X (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2)))
    (interval_p_rightDeep hg ht hnm1 (by omega) hkD) (hW.hp (k + 2) (by omega) hkD)
    (fun i hi1 hij h => by
      by_cases hik : i ≤ k
      · exact (interval_p_p_dist_gt_one C _ (j₁ := i) (j₂ := k + 2) (by omega) hkD).2.2 h.symm
      · obtain rfl : i = k + 1 := by omega
        rw [h, dist_self] at hd12; norm_num at hd12)
    (fun i hij h =>
      (interval_p_q_dist_gt_one_left C _ hT (j₁ := i) (j₂ := k + 2) (by omega) hkD).2.2 h.symm)
  have hlq := interval_p_q_dist_gt_one_left C _ hT (j₁ := k) (j₂ := k + 2) (by omega) hkD
  refine ⟨hpN_np, hpN_nc, ?_, hqid, ?_, ?_, ?_⟩
  · intro x hx hd
    obtain ⟨i, hi1, hij, rfl⟩ := hpN_adj x hx hd
    by_cases hik : i ≤ k
    · exact absurd hd (interval_p_p_dist_gt_one C _ (j₁ := i) (j₂ := k + 2) (by omega) hkD).2.1
    · obtain rfl : i = k + 1 := by omega
      exact hpc.symm
  · intro q hq
    obtain ⟨rfl, _⟩ := hqid q hq
    exact ⟨hlq.2.2, by rw [dist_comm]; exact hlq.2.1⟩
  · intro htri
    have hqX : (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2)))) ∈ M.X := by
      have h := htri; unfold isTriEdge at h; rwa [intVert_next] at h
    have hqd := qInt_dists hd12
    obtain ⟨hqN_np, hqN_nc, hqN_adj⟩ := plainB_deep_fresh ht hpre hmid hqX
      (interval_q_rightDeep hg ht hnm1 (j := k + 1) (by omega) (by omega) htri)
      (hW.hq (k + 1) (by omega) htri)
      (fun i hi1 hij h => by
        by_cases hik : i ≤ k
        · exact (interval_p_q_dist_gt_one_right C _ hT (j₁ := i) (j₂ := k + 1) (by omega) (by omega)).2.2 h.symm
        · obtain rfl : i = k + 1 := by omega
          have h1 := hqd.1; rw [h, dist_self] at h1; norm_num at h1)
      (fun i hij h =>
        (interval_q_q_dist_gt_one C _ hT (j₁ := i) (j₂ := k + 1) (by omega) (by omega)).2.2 h.symm)
    refine ⟨hqN_np, hqN_nc, ?_, ?_⟩
    · intro q hq
      obtain ⟨rfl, htk⟩ := hqid q hq
      exact (hapex htk htri).symm
    · intro x hx hd
      obtain ⟨i, hi1, hij, rfl⟩ := hqN_adj x hx hd
      by_cases hik : i ≤ k
      · exact absurd hd (interval_p_q_dist_gt_one_right C _ hT (j₁ := i) (j₂ := k + 1) (by omega) (by omega)).2.1
      · obtain rfl : i = k + 1 := by omega
        exact hpc.symm
  · intro v hv
    have hdv : dist (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) v = 1 := (Finset.mem_filter.mp hv).2
    by_cases hvW : v ∈ W
    · rcases hW.hadj v hvW k hkD hdv with rfl | rfl | ⟨htr, rfl⟩ | ⟨htr, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Finset.mem_union_left _ hpk_ch))
      · exact Or.inr (Or.inl ⟨htr, rfl⟩)
      · exact Or.inr (Or.inr (Finset.mem_union_right _
          ((mem_deferred_iff F _).mpr (Or.inr (Or.inl (hmid.hq_some k rfl htr))))))
    · by_cases hvP : v ∈ F.proc
      · rcases hmid.hproc v hvP with h0 | ⟨i, hi1, hij, rfl⟩
        · by_cases hk0 : k = 0
          · subst hk0
            have key : ∀ x ∈ F0.proc,
                dist x (C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 t)))) = 1 → x = F0.pCur :=
              hpre.hpNext
            rw [← intVert_zero, intVert_next] at key
            have hv0 := key v h0 (by rw [dist_comm]; exact hdv)
            refine Or.inr (Or.inr (Finset.mem_union_left _ ?_))
            rw [hv0, hpre.hpCur, ← intVert_zero]; exact hpk_ch
          · have hfar := (hpre.hdeep hb (C.mem_X _)
              (interval_p_rightDeep hg ht hnm1 (j := k + 1) (by omega) (by omega))).2 v h0
            exact absurd (by rw [dist_comm]; exact hdv) hfar.2.1
        · exact absurd (hW.hp i hi1 (by omega)) hvW
      · exact Or.inr (Or.inr (hmid.hcompl v (Finset.mem_filter.mp hv).1 hvW hvP))

private lemma mx_mem_stepChargedSw {pc : Plane} {ch Sw : Finset Plane} {qc : Option Plane}
    {v : Plane} :
    v ∈ insert pc (if false = true then ch \ Sw
        else match qc with
          | some q => insert q (ch \ Sw)
          | none => ch \ Sw) ↔
      v = pc ∨ qc = some v ∨ (v ∈ ch ∧ v ∉ Sw) := by
  classical
  cases qc <;> simp [eq_comm]

/-- **Generic plain step `p_{k+1} → p_{k+2}` from a `PlainMid` frontier (`plainB_step_apply`):**
applies `outer_stepPlain_preSet_cov` (`edge_is_tri = e (k+1)`, `prev_q_alive = e k`,
`merge_q = false`) with an arbitrary swap set `Sw ⊆ N(p_{k+2}) ∩ F.charged`; every freshness and
separation side condition is discharged by `plainB_step_core`. -/
theorem plainB_step_apply {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : Nat} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {F0 : Frontier M} (hpre : PlainBase C nodeGeom r0 rule t F0)
    {W : Finset Plane} (hW : PlainW C r0 t W)
    {k : Nat} (hkD : k + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    {F : Frontier M} {P : List DP13} (hmid : PlainMid C r0 t W F0 (k + 1) F)
    (hP : SoundPool13 F P)
    {e : ℕ → Bool} (he : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) → (e j = true ↔ isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (j))))
    (hapex : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (k)) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1)) → (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1)))) ≠ (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2)))))
    (Sw : Finset Plane) (hSw_sub : Sw ⊆ F.charged) (hSw_nb : Sw ⊆ unitNbs M.X (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2))))
    (ext_next : Nat)
    (hext : (unitNbs M.X (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2))) ∩ (F.charged \ Sw)).card ≤ ext_next) :
    ∃ F' : Frontier M,
      F'.proc = insert (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2))) F.proc ∧
      (∀ v, v ∈ F'.charged ↔ v = (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) ∨ F.qCur = some v ∨ (v ∈ F.charged ∧ v ∉ Sw)) ∧
      F'.pCur = (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2))) ∧
      F'.qCur = (if e (k + 1) then some (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2)))) else none) ∧
      F'.sCur = none ∧ F'.preSet = Sw ∧
      FrontierCov C F' (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2)) ∧
      SoundPool13 F' (DPEval.poolStepPlain13 ext_next (e (k + 1)) (e k) false P) := by
  classical
  obtain ⟨hpN_np, hpN_nc, hpN_only, hqid, hqold, hqN, hnbs⟩ :=
    plainB_step_core hg ht hnm1 hpre hW hkD hmid hapex
  have e2 : C.poly.next (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1)) = (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2)) := intVert_next C _ (k + 1)
  have hpc : F.pCur = (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) := hmid.hcov.hpCur
  have hprevq : F.qCur.isSome = e k := by
    cases hek : e k with
    | true => rw [hmid.hq_some k rfl ((he k (by omega)).mp hek)]; rfl
    | false =>
      cases hq : F.qCur with
      | none => rfl
      | some q =>
        have h := (he k (by omega)).mpr (hqid q hq).2
        rw [hek] at h; cases h
  have hd12 : dist (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2))) = 1 := by
    have := C.edge_dist_one (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1)); rwa [intVert_next] at this
  have hqd := qInt_dists hd12
  have hqN_free : e (k + 1) = true →
      (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2)))) ∉ F.proc ∧ (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2)))) ≠ (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2))) ∧ (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2)))) ≠ F.pCur ∧
      (false = false → (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2)))) ∉ F.charged ∧ (∀ q, F.qCur = some q → (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2)))) ≠ q) ∧
        (∀ x ∈ F.proc, dist x (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2)))) = 1 → x = F.pCur)) := by
    intro heT
    obtain ⟨a, b, c, d⟩ := hqN ((he (k + 1) (by omega)).mp heT)
    refine ⟨a, ?_, ?_, fun _ => ⟨b, c, d⟩⟩
    · intro h; have h2 := hqd.2; rw [h, dist_self] at h2; norm_num at h2
    · rw [hpc]; intro h; have h1 := hqd.1; rw [h, dist_self] at h1; norm_num at h1
  have hpCur_cov : unitNbs M.X F.pCur ⊆
      insert (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2)))
        (insOpt (if e (k + 1) then some (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2)))) else none)
          (insert F.pCur (F.charged ∪ F.deferred))) := by
    intro v hv
    rw [hpc] at hv
    rcases hnbs v hv with rfl | ⟨htr, rfl⟩ | h
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (mem_insOpt_iff.mpr (Or.inl (by
        simp only [(he (k + 1) (by omega)).mpr htr, ↓reduceIte])))
    · exact Finset.mem_insert_of_mem (mem_insOpt_iff.mpr (Or.inr (Finset.mem_insert_of_mem h)))
  obtain ⟨F', h1p, h1ch, h1pc, h1q, h1s, h1pre, hcov1, hP1⟩ :=
    outer_stepPlain_preSet_cov C hmid.hcov hmid.hs hP Sw hSw_sub
      (by rw [e2]; exact hSw_nb) ext_next (e (k + 1)) (e k) false
      hprevq (fun h => (he (k + 1) (by omega)).mp h) (fun hm => by cases hm)
      (by rw [e2]; exact hpN_np) (by rw [e2]; exact hpN_nc) (by rw [e2]; exact hpN_only)
      (by rw [e2]; exact hext)
      (fun q hq => by rw [e2]; exact (hqold q hq).1)
      (fun _ q hq => by rw [e2]; exact (hqold q hq).2)
      (by rw [e2]; exact hqN_free) (by rw [e2]; exact hpCur_cov)
  rw [e2] at h1p h1pc h1q hcov1
  refine ⟨F', h1p, ?_, h1pc, h1q, h1s, h1pre, hcov1, hP1⟩
  intro v
  rw [h1ch, ← hpc]
  exact mx_mem_stepChargedSw

/-- **Interior Plain Step (`plainB_step_mid`):** steps `p_{k+1} → p_{k+2}` (`k + 3 ≤ D`) with an
EMPTY swap set, preserving the `PlainMid` invariant and ownership before the next block. The only
local input besides the adjacent-apex distinctness is the static degree-type bound
`|N(p_{k+2}) \ {p_{k+1}, p_{k+3}, q_{k+1}?, q_{k+2}?}| ≤ ext_next`. -/
theorem plainB_step_mid {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : Nat} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {F0 : Frontier M} (hpre : PlainBase C nodeGeom r0 rule t F0)
    {W : Finset Plane} (hW : PlainW C r0 t W)
    {k : Nat} (hkD : k + 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    {F : Frontier M} {P : List DP13} (hmid : PlainMid C r0 t W F0 (k + 1) F)
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F.proc) (hP : SoundPool13 F P)
    {e : ℕ → Bool} (he : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) → (e j = true ↔ isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (j))))
    (hapex : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (k)) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1)) → (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1)))) ≠ (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2)))))
    (ext_next : Nat)
    (hext : (unitNbs M.X (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2))) \ plainK C r0 t e (k + 1)).card ≤ ext_next) :
    ∃ F' : Frontier M,
      PlainMid C r0 t W F0 (k + 2) F' ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F'.proc ∧
      SoundPool13 F' (DPEval.poolStepPlain13 ext_next (e (k + 1)) (e k) false P) := by
  classical
  have hT := hg.hT_bound t ht hnm1
  obtain ⟨_, _, _, hqid, _, hqN, _⟩ :=
    plainB_step_core hg ht hnm1 hpre hW (by omega) hmid hapex
  have hpc : F.pCur = (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) := hmid.hcov.hpCur
  have hK : ∀ v ∈ plainK C r0 t e (k + 1), v = (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) ∨ v = (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 3))) ∨
      (e (k + 1) = true ∧ v = (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2))))) ∨ (e (k + 2) = true ∧ v = (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 3))))) :=
    fun v hv => mem_plainK.mp hv
  have hKdisj : ∀ v ∈ plainK C r0 t e (k + 1), v ∉ F.charged := by
    intro v hv
    rcases hK v hv with rfl | rfl | ⟨he1T, rfl⟩ | ⟨he2T, rfl⟩
    · rw [← hpc]; exact F.hp_not_ch
    · exact (plainB_deep_fresh ht hpre hmid (C.mem_X _)
        (interval_p_rightDeep hg ht hnm1 (j := k + 3) (by omega) hkD) (hW.hp (k + 3) (by omega) hkD)
        (fun i hi1 hij h =>
          (interval_p_p_dist_gt_one C _ (j₁ := i) (j₂ := k + 3) (by omega) hkD).2.2 h.symm)
        (fun i hij h =>
          (interval_p_q_dist_gt_one_left C _ hT (j₁ := i) (j₂ := k + 3) (by omega) hkD).2.2 h.symm)).2.1
    · exact (hqN ((he (k + 1) (by omega)).mp he1T)).2.1
    · have htri2 := (he (k + 2) (by omega)).mp he2T
      have hqX : (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 3)))) ∈ M.X := by
        have h := htri2; unfold isTriEdge at h; rwa [intVert_next] at h
      exact (plainB_deep_fresh ht hpre hmid hqX
        (interval_q_rightDeep hg ht hnm1 (j := k + 2) (by omega) (by omega) htri2)
        (hW.hq (k + 2) (by omega) htri2)
        (fun i hi1 hij h =>
          (interval_p_q_dist_gt_one_right C _ hT (j₁ := i) (j₂ := k + 2) (by omega) (by omega)).2.2 h.symm)
        (fun i hij h =>
          (interval_q_q_dist_gt_one C _ hT (j₁ := i) (j₂ := k + 2) (by omega) (by omega)).2.2 h.symm)).2.1
  obtain ⟨F', h1p, h1ch, h1pc, h1q, h1s, h1pre, hcov1, hP1⟩ :=
    plainB_step_apply hg ht hnm1 hpre hW (by omega) hmid hP he hapex ∅ (Finset.empty_subset _)
      (Finset.empty_subset _) ext_next
      (by rw [Finset.sdiff_empty]; exact (inter_charged_card_le_sdiff hKdisj).trans hext)
  refine ⟨F', ⟨hcov1, h1s, h1pre, ?_, ?_, ?_, ?_⟩, ?_, hP1⟩
  · intro k' hk' htr
    obtain rfl : k' = k + 1 := by omega
    change F'.qCur = some (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2))))
    rw [h1q]; simp only [(he (k + 1) (by omega)).mpr htr, ↓reduceIte]
  · intro x hx
    rw [h1p] at hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Or.inr ⟨k + 2, by omega, le_rfl, rfl⟩
    · rcases hmid.hproc x hx with h0 | ⟨i, hi1, hij, hxi⟩
      · exact Or.inl h0
      · exact Or.inr ⟨i, hi1, by omega, hxi⟩
  · intro v hv
    rcases (h1ch v).mp hv with rfl | hq | ⟨hc, _⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k + 1, by omega, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, by omega, (hqid v hq).1⟩)))
    · rcases hmid.hch v hc with h0 | h1 | h2 | ⟨i, hij, hvi⟩ | ⟨i, hij, hvi⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, by omega, hvi⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i, by omega, hvi⟩)))
  · intro v hvX hvW hvP
    have hvPF : v ∉ F.proc := fun h => hvP (by rw [h1p]; exact Finset.mem_insert_of_mem h)
    rcases Finset.mem_union.mp (hmid.hcompl v hvX hvW hvPF) with hc | hd
    · exact Finset.mem_union_left _
        ((h1ch v).mpr (Or.inr (Or.inr ⟨hc, Finset.notMem_empty _⟩)))
    · rcases (mem_deferred_iff F v).mp hd with rfl | hq | hs
      · exact Finset.mem_union_left _ ((h1ch _).mpr (Or.inl hpc))
      · exact Finset.mem_union_left _ ((h1ch v).mpr (Or.inr (Or.inl hq)))
      · rw [hmid.hs] at hs; cases hs
  · rw [h1p]
    by_cases hD4 : k + 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t)
    · exact ownedBefore_succ_insert ht (interval_p_leftDeep hg ht hnm1 (j := k + 2) (by omega)) hown
    · have hL := interval_p_leftP1 (C := C) (nodeGeom := nodeGeom) (r0 := r0) (rule := rule) ht
      have hidx : intLen C (cycShift (numIntervals_pos C) r0 t) - 1 = k + 2 := by omega
      rw [hidx] at hL
      exact ownedBefore_succ_insert ht hL hown

/-- **Right Defect Final Step into the Junction (`plainB_stepLast_finish`):**
from the `PlainMid` frontier at `p_{D-1}` (`sCur = none`, empty `preSet`), executes the final edge
`p_{D-1} → p_D` via `outer_stepPlain_preSet_cov` with `ext_next = 0`
(`Sw = N(p_D) ∩ F.charged`), `edge_is_tri = e (D-1) = tL`, `merge_q = false`, and closes the
interval with `winInv2_finish_nonM1_std`. The swap set avoids the future-selectable set because
every future-selectable neighbor of `p_D` is reserved (`hW_fut`). -/
theorem plainB_stepLast_finish {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {F0 : Frontier M} (hpre : PlainBase C nodeGeom r0 rule t F0)
    {W : Finset Plane} (hW : PlainW C r0 t W)
    (hW_fut : ∀ v ∈ (futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1))),
      dist (C.poly.v (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)))) v = 1 → v ∈ W)
    {k : Nat} (hkD : k + 2 = intLen C (cycShift (numIntervals_pos C) r0 t))
    {F : Frontier M} {P : List DP13} (hmid : PlainMid C r0 t W F0 (k + 1) F)
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F.proc) (hP : SoundPool13 F P)
    {e : ℕ → Bool} (he : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) → (e j = true ↔ isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (j))))
    (hapex : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (k)) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1)) → (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1)))) ≠ (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2))))) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) (e (k + 1)) (.std F') ∧
      SoundJuncPool (.std F') (.std (DPEval.poolStepPlain13 0 (e (k + 1)) (e k) false P)) ∧
      WinInv2 C nodeGeom r0 rule 0 (t + 1) (.std F') := by
  classical
  have hT := hg.hT_bound t ht hnm1
  obtain ⟨_, hpN_nc, _, _, _, hqN, _⟩ :=
    plainB_step_core hg ht hnm1 hpre hW (by omega) hmid hapex
  have e2 : C.poly.next (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1)) = (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2)) := intVert_next C _ (k + 1)
  have hjunc : (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2)) = deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)) := by
    rw [hkD, intVert_last, cycNext_eq_cycShift_one, cycShift_add]
  have hpc : F.pCur = (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) := hmid.hcov.hpCur
  have hprevD : C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) (cycShift (numIntervals_pos C) r0 t))) = (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1)) := by
    rw [← intVert_last C (cycShift (numIntervals_pos C) r0 t), ← hkD, ← e2, C.poly.prev_next]
  have htL_eq : e (k + 1) = (nodeGeom (rule.nodes[t]'ht)).tL := by
    cases h : (nodeGeom (rule.nodes[t]'ht)).tL with
    | true =>
      exact (he (k + 1) (by omega)).mpr (by
        have := (hg.hmatch t ht).2.2.2.2.2.2.2.1 h; rwa [hprevD] at this)
    | false =>
      have hnt : ¬ isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1)) := by
        have := (hg.hmatch t ht).2.2.2.2.2.2.2.2 h hnm1; rwa [hprevD] at this
      cases h1 : e (k + 1) with
      | false => rfl
      | true => exact absurd ((he (k + 1) (by omega)).mp h1) hnt
  obtain ⟨F1, h1p, h1ch, h1pc, h1q, h1s, h1pre, hcov1, hP1⟩ :=
    plainB_step_apply hg ht hnm1 hpre hW (by omega) hmid hP he hapex
      (unitNbs M.X (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2))) ∩ F.charged) Finset.inter_subset_right Finset.inter_subset_left 0
      (by
        rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro v hv; obtain ⟨hnb, hsd⟩ := Finset.mem_inter.mp hv
        exact (Finset.mem_sdiff.mp hsd).2 (Finset.mem_inter.mpr ⟨hnb, (Finset.mem_sdiff.mp hsd).1⟩))
  have hown1 : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F1.proc := by
    rw [h1p, hjunc]
    exact ownedBefore_succ_insert_junc ht hown
  have hq_eq : F1.qCur.isSome = e (k + 1) := by
    rw [h1q]; cases e (k + 1) <;> rfl
  have hpre_sub : F1.preSet ⊆ unitNbs M.X F1.pCur \ (F1.charged ∪ F1.deferred) := by
    intro v hv
    rw [h1pre] at hv
    obtain ⟨hnb, hch⟩ := Finset.mem_inter.mp hv
    refine Finset.mem_sdiff.mpr ⟨by rw [h1pc]; exact hnb, ?_⟩
    rw [Finset.mem_union]; push Not
    refine ⟨fun hc1 => ?_, fun hd1 => ?_⟩
    · rcases (h1ch v).mp hc1 with rfl | hq | ⟨_, hn⟩
      · exact F.hp_not_ch (hpc ▸ hch)
      · exact (F.hq_sub v hq).2.2 hch
      · exact hn hv
    · rcases (mem_deferred_iff F1 v).mp hd1 with rfl | hq | hs
      · exact hpN_nc (h1pc ▸ hch)
      · rw [h1q] at hq
        cases he1 : e (k + 1) with
        | false => rw [he1] at hq; simp at hq
        | true =>
          rw [he1] at hq
          simp only [↓reduceIte, Option.some.injEq] at hq
          exact (hqN ((he (k + 1) (by omega)).mp he1)).2.1 (hq ▸ hch)
      · rw [h1s] at hs; cases hs
  have hpre_disj : Disjoint F1.preSet (futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1))) := by
    rw [h1pre]
    refine Finset.disjoint_left.mpr (fun v hv hfut => ?_)
    obtain ⟨hnb, hch⟩ := Finset.mem_inter.mp hv
    have hdv : dist (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2))) v = 1 := (Finset.mem_filter.mp hnb).2
    rcases hmid.hch v hch with h0 | ⟨hq0, _⟩ | ⟨_, hnW⟩ | ⟨i, hij, rfl⟩ | ⟨i, hij, rfl⟩
    · exact hpre.hjunc v h0 hfut (by rw [← hjunc]; exact hdv)
    · rw [hpre.hq_none] at hq0; cases hq0
    · exact hnW (hW_fut v hfut (by rw [← hjunc]; exact hdv))
    · exact (interval_p_p_dist_gt_one C (cycShift (numIntervals_pos C) r0 t) (j₁ := i) (j₂ := k + 2)
        (by omega) (le_of_eq hkD)).2.1 (by rw [dist_comm]; exact hdv)
    · exact (interval_p_q_dist_gt_one_left C _ hT (j₁ := i) (j₂ := k + 2) (by omega) (by omega)).2.1
        (by rw [dist_comm]; exact hdv)
  exact winInv2_finish_nonM1_std hg hcf ht hnm1 htL_eq (em_out := 0) (by decide) (fun _ => h1s)
    hown1 (by rw [← hjunc]; exact hcov1) hq_eq (fun u hu => by rw [h1s] at hu; cases hu)
    hpre_sub hpre_disj hP1

/-- **Synthetic base frontier after an `M1` edge (`m1BaseFrontier`).** The standard frontier at
`p_0 = Fm.pCur` with the same processed set, charged set `insOpt qLeft charged` and no live apex. -/
noncomputable def m1BaseFrontier {M : MinimalCounterexample19_72} (Fm : M1OutFrontier M) :
    Frontier M :=
  { proc := Fm.proc
    hproc_sub := Fm.hproc_sub
    charged := insOpt Fm.qLeft Fm.charged
    hcharged_sub := insOpt_subset Fm.hcharged_sub (fun q hq => (Fm.hq_sub q hq).1)
    pCur := Fm.pCur
    hp_mem := Fm.hp_mem
    hp_not_ch := notMem_insOpt Fm.hp_not_ch (fun q hq => (Fm.hq_sub q hq).2.2)
    qCur := none
    sCur := none
    hq_sub := fun _ h => by cases h
    hs_sub := fun _ h => by cases h
    hqs_ne := fun _ _ h => by cases h }

/-- **Step `0` of a plain chain after an `M1` edge with `t0 = true` (`plainB_step0_m1`).**
`poolStepA5FromM1`, then `poolChargeXp13 ext1` on the external neighbors of `p_1` (absorbing the
swap set) and zero-cost complement charging of `M.X \ W`: a `PlainMid … 1` frontier over
`m1BaseFrontier Fm`. -/
theorem plainB_step0_m1 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = true)
    (hD : 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    {Fm : M1OutFrontier M} {P : List DP14} {em_in : Nat}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.m1 Fm))
    (hqL : ∀ q, Fm.qLeft = some q → q ∈ (futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1))) → dist (C.poly.v (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)))) q ≠ 1)
    {W : Finset Plane} (hW : PlainW C r0 t W)
    {e : ℕ → Bool}
    (he : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) → (e j = true ↔ isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j)))
    (ext1 : Nat)
    (hext : (unitNbs M.X (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) 1)) \ plainK C r0 t e 0).card ≤ ext1) :
    ∃ F1 : Frontier M,
      PlainBase C nodeGeom r0 rule t (m1BaseFrontier Fm) ∧
      PlainMid C r0 t W (m1BaseFrontier Fm) 1 F1 ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F1.proc ∧
      SoundPool13 F1 (DPEval.poolChargeXp13 ext1 (DPEval.poolStepA5FromM1 P)) := by
  classical
  have hb := blockOf_lt_length nodeGeom (rule := rule) ht
  have hnot : ∀ Fmi, (JuncFrontier.m1 Fm : JuncFrontier M) ≠ .m1In Fmi := fun _ h => nomatch h
  have hm := hinv.hinv.hm1 Fm rfl
  have h0 := intVert_zero C (cycShift (numIntervals_pos C) r0 t)
  have htri0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) 0) := by
    rw [h0]; exact (hg.hmatch t ht).2.2.2.2.2.1 ht0
  have hdisj : Disjoint Fm.charged
      (futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t)) :=
    hinv.hinv.hch_disj hnot
  have hpN := winInv_pNext_fresh hg hcf ht.le hb hcov hinv.hinv.hown
    (fun _ h => nomatch h)
    (fun Fm' hF => by
      cases hF
      exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.2.1⟩)
    (fun _ h => nomatch h)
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
    exact mx_qLeft_sep_right hg hcf ht.le hm.1 hm.2.1 hm.2.2.1 hb2 hbl2 hxL hj hbj hkR hy
  have hdeepF : ∀ {y : Plane}, y ∈ M.X →
      RightEndpoint C (winBaseIdx C r0 rule.la)
        (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
        (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
        ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'hb) .deep y →
      y ∉ Fm.charged ∧ (∀ x ∈ Fm.proc, 1 < dist x y ∧ dist x y ≠ 1 ∧ x ≠ y) :=
    fun hyX hyR => winInv_deep_dist_gt_one hg hcf ht hnm1 hcov hinv.hinv hnot hyX hyR
  -- the base frontier
  have hbase : PlainBase C nodeGeom r0 rule t (m1BaseFrontier Fm) := by
    refine ⟨hcov.1.hpCur, rfl, ?_, ?_, ?_⟩
    · intro _ y hyX hyR
      have h := hdeepF hyX hyR
      refine ⟨fun hc => ?_, h.2⟩
      rcases mem_insOpt_iff.mp hc with hq | hc
      · exact (hqsep y hq _ hb le_rfl .deep (by intro h; cases h) _ hyR).2.2 rfl
      · exact h.1 hc
    · intro x hx hd
      show x = Fm.pCur
      rw [hcov.1.hpCur]; exact hpN.2.2 x hx hd
    · intro v hc hfut hd
      rcases mem_insOpt_iff.mp hc with hq | hc
      · exact hqL v hq hfut hd
      · exact Finset.disjoint_left.mp hdisj hc
          (futureSelSet_anti C _ _ _ (by rw [mx_blockOf_succ]; omega) hfut)
  -- step `0`
  obtain ⟨F1, h1p, h1pc, h1q, h1s, h1ch, h1pre, h1pre_sub, h1pre_ch, hcov1, hown1, hP1⟩ :=
    left_defect_step0_m1_ch hg hcf ht hnm1 ht0 hD hcov hP hinv
  have hp0_ch : C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) 0) ∈ F1.charged := by
    rw [h1ch]
    exact Finset.mem_insert.mpr (Or.inl (by rw [hcov.1.hpCur, h0]))
  have hp2_nc : C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) 2) ∉ Fm.charged :=
    (hdeepF (C.mem_X _) (interval_p_rightDeep hg ht hnm1 (j := 2) le_rfl hD)).1
  have hq1_nc : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) 1) →
      qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) 1)) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) 2)) ∉ Fm.charged := by
    intro htri1
    have hqX : qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) 1)) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) 2)) ∈ M.X := by
      have h := htri1; unfold isTriEdge at h; rwa [intVert_next] at h
    exact (hdeepF hqX (interval_q_rightDeep hg ht hnm1 (j := 1) le_rfl (by omega) htri1)).1
  have hq0_def : qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) 0)) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) 1)) ∈ F1.deferred :=
    (mem_deferred_iff F1 _).mpr (Or.inr (Or.inl h1q))
  -- charge the external neighbors of `p_1`
  let E : Finset Plane :=
    (unitNbs M.X (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) 1)) \ plainK C r0 t e 0) \ (F1.charged ∪ F1.deferred)
  have hE_sub : E ⊆ unitNbs M.X F1.pCur \ (F1.charged ∪ F1.deferred) := by
    intro v hv
    obtain ⟨hv1, hv2⟩ := Finset.mem_sdiff.mp hv
    exact Finset.mem_sdiff.mpr ⟨by rw [h1pc]; exact (Finset.mem_sdiff.mp hv1).1, hv2⟩
  have hE_card : E.card ≤ ext1 := (Finset.card_le_card Finset.sdiff_subset).trans hext
  have hpre_E : F1.preSet ⊆ E := by
    intro v hv
    have hvch : v ∈ Fm.charged := h1pre_ch hv
    obtain ⟨hnb, hncd⟩ := Finset.mem_sdiff.mp (h1pre_sub hv)
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hnb, fun hK => ?_⟩, hncd⟩
    rcases mem_plainK.mp hK with rfl | rfl | ⟨_, rfl⟩ | ⟨he1, rfl⟩
    · exact hncd (Finset.mem_union_left _ hp0_ch)
    · exact hp2_nc hvch
    · exact hncd (Finset.mem_union_right _ hq0_def)
    · exact hq1_nc ((he 1 (by omega)).mp he1) hvch
  obtain ⟨F2, h2p, h2ch, h2pc, h2q, h2s, h2pre, hcov2, hP2⟩ :=
    outer_chargeXp_cov C hcov1 hP1 E hE_sub ext1 hE_card
  have h2pre0 : F2.preSet = ∅ := by
    rw [h2pre]; exact Finset.sdiff_eq_empty_iff_subset.mpr hpre_E
  have h2def : ∀ v, v ∈ F2.deferred ↔ v ∈ F1.deferred := by
    intro v; rw [mem_deferred_iff, mem_deferred_iff, h2pc, h2q, h2s]
  have h12ch : F1.charged ⊆ F2.charged := by
    intro v hv; rw [h2ch]; exact Finset.mem_union_left _ hv
  have hpCurW : unitNbs M.X F2.pCur ⊆ W ∪ F2.charged ∪ F2.deferred := by
    intro v hv
    rw [h2pc, h1pc] at hv
    by_cases hK : v ∈ plainK C r0 t e 0
    · rcases mem_plainK.mp hK with rfl | rfl | ⟨_, rfl⟩ | ⟨he1, rfl⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (h12ch hp0_ch))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hW.hp 2 (by omega) hD))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hW.hq 0 (by omega) htri0))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (hW.hq 1 (by omega) ((he 1 (by omega)).mp he1)))
    · by_cases hcd : v ∈ F1.charged ∪ F1.deferred
      · rcases Finset.mem_union.mp hcd with hc | hd
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (h12ch hc))
        · exact Finset.mem_union_right _ ((h2def v).mpr hd)
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        rw [h2ch]
        exact Finset.mem_union_right _
          (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hv, hK⟩, hcd⟩)
  -- zero-cost complement charging of `M.X \ W`
  obtain ⟨Fc, hcp, hcch, hcpc, hcq, hcs, hcpre, hcovc, hPc, hcomplc⟩ :=
    outer_complCharge13 C hcov2 hP2 h2pre0 W hpCurW
  refine ⟨Fc, hbase, ⟨hcovc, hcs.trans (h2s.trans h1s), hcpre, ?_, ?_, ?_, hcomplc⟩, ?_, hPc⟩
  · intro k hk _
    obtain rfl : k = 0 := by omega
    rw [hcq, h2q]; exact h1q
  · intro x hx
    rw [hcp, h2p, h1p] at hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Or.inr ⟨1, le_rfl, le_rfl, rfl⟩
    · exact Or.inl hx
  · intro v hv
    rw [hcch] at hv
    rcases Finset.mem_union.mp hv with h | h
    · rw [h2ch] at h
      rcases Finset.mem_union.mp h with h | h
      · rw [h1ch] at h
        rcases Finset.mem_insert.mp h with rfl | h
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0, by omega, by rw [hcov.1.hpCur, h0]⟩)))
        · refine Or.inl ?_
          show v ∈ insOpt Fm.qLeft Fm.charged
          rcases mem_insOpt_iff.mp h with hq | hc
          · exact mem_insOpt_iff.mpr (Or.inl hq)
          · exact mem_insOpt_iff.mpr (Or.inr (Finset.mem_sdiff.mp hc).1)
      · obtain ⟨hv1, _⟩ := Finset.mem_sdiff.mp h
        obtain ⟨hnb, hnK⟩ := Finset.mem_sdiff.mp hv1
        refine Or.inr (Or.inr (Or.inl ⟨(Finset.mem_filter.mp hnb).1, fun hvW => hnK ?_⟩))
        rcases hW.hadj v hvW 0 (by omega) (Finset.mem_filter.mp hnb).2 with
          rfl | rfl | ⟨htr, rfl⟩ | ⟨htr, rfl⟩
        · exact mem_plainK.mpr (Or.inr (Or.inl rfl))
        · exact mem_plainK.mpr (Or.inl rfl)
        · exact mem_plainK.mpr (Or.inr (Or.inr (Or.inr ⟨(he 1 (by omega)).mpr htr, rfl⟩)))
        · exact mem_plainK.mpr (Or.inr (Or.inr (Or.inl ⟨(he 0 (by omega)).mpr htr, rfl⟩)))
    · obtain ⟨hvX, hn⟩ := Finset.mem_sdiff.mp h
      exact Or.inr (Or.inr (Or.inl ⟨hvX, fun hw => hn
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hw)))⟩))
  · rw [hcp, h2p]; exact hown1

/-- Pool of a plain chain continued from a `PlainMid … 1` frontier with pool `P1`:
`plainChainFrom ext e P1 j` is the pool at `p_{j+1}` (step `j ↦ j + 1` is
`poolStepPlain13 (ext (j + 2)) (e (j + 1)) (e j) false`). -/
def plainChainFrom (ext : ℕ → ℕ) (e : ℕ → Bool) (P1 : List DP13) : ℕ → List DP13
  | 0 => P1
  | (j + 1) =>
    DPEval.poolStepPlain13 (ext (j + 2)) (e (j + 1)) (e j) false (plainChainFrom ext e P1 j)

/-- **Plain chain over a `PlainBase` (`plainB_chain`):** `k` interior steps `plainB_step_mid`
from a `PlainMid … 1` frontier, reaching the `PlainMid` frontier at `p_{k+1}` (`k + 2 ≤ D`). -/
theorem plainB_chain {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : Nat} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {F0 : Frontier M} (hpre : PlainBase C nodeGeom r0 rule t F0)
    {W : Finset Plane} (hW : PlainW C r0 t W)
    {F1 : Frontier M} {P1 : List DP13} (h1 : PlainMid C r0 t W F0 1 F1)
    (hown1 : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F1.proc)
    (hP1 : SoundPool13 F1 P1)
    {e : ℕ → Bool}
    (he : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) → (e j = true ↔ isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j)))
    (hapex : ∀ k, k + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) k) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1)) →
      qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) k)) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) ≠
        qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2))))
    (ext : ℕ → ℕ)
    (hext : ∀ k, k + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) →
      (unitNbs M.X (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) \ plainK C r0 t e k).card ≤ ext (k + 1)) :
    ∀ k, k + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) → ∃ F : Frontier M,
      PlainMid C r0 t W F0 (k + 1) F ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F.proc ∧
      SoundPool13 F (plainChainFrom ext e P1 k) := by
  intro k
  induction k with
  | zero => intro _; exact ⟨F1, h1, hown1, hP1⟩
  | succ k ih =>
    intro hk
    obtain ⟨F, hmid, hown, hPF⟩ := ih (by omega)
    exact plainB_step_mid hg ht hnm1 hpre hW hk hmid hown hPF he (hapex k (by omega)) (ext (k + 2))
      (hext (k + 1) (by omega))

/-- **Plain Defect Executor from an `M1` Junction with `t0 = true`
(`plain_defect_exec_m1_t0true`).** `WinInv2 … em_in t (.m1 Fm)` → `WinInv2 … 0 (t + 1) (.std F')`
for a plain defect interval of length `D = k + 2` whose first edge is triangular:
`poolStepA5FromM1`, `poolChargeXp13 (ext 1)`, `k` interior plain steps and the final junction
step. -/
theorem plain_defect_exec_m1_t0true {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = true)
    {Fm : M1OutFrontier M} {P : List DP14} {em_in : Nat}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.m1 Fm))
    (hqL : ∀ q, Fm.qLeft = some q → q ∈ (futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1))) → dist (C.poly.v (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)))) q ≠ 1)
    {W : Finset Plane} (hW : PlainW C r0 t W)
    (hW_fut : ∀ v ∈ (futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1))), dist (C.poly.v (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)))) v = 1 → v ∈ W)
    {e : ℕ → Bool}
    (he : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) → (e j = true ↔ isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j)))
    (hapex : ∀ k, k + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) k) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1)) →
      qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) k)) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) ≠
        qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2))))
    (ext : ℕ → ℕ)
    (hext : ∀ k, k + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) →
      (unitNbs M.X (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) \ plainK C r0 t e k).card ≤ ext (k + 1))
    {k : Nat} (hkD : k + 2 = intLen C (cycShift (numIntervals_pos C) r0 t)) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) (e (k + 1)) (.std F') ∧
      SoundJuncPool (.std F') (.std (DPEval.poolStepPlain13 0 (e (k + 1)) (e k) false
        (plainChainFrom ext e
          (DPEval.poolChargeXp13 (ext 1) (DPEval.poolStepA5FromM1 P)) k))) ∧
      WinInv2 C nodeGeom r0 rule 0 (t + 1) (.std F') := by
  obtain ⟨F1, hbase, h1, hown1, hP1⟩ :=
    plainB_step0_m1 hg hcf ht hnm1 ht0 (by omega) hcov hP hinv hqL hW he (ext 1)
      (hext 0 (by omega))
  obtain ⟨F, hmid, hown, hPF⟩ :=
    plainB_chain hg ht hnm1 hbase hW h1 hown1 hP1 he hapex ext hext k (le_of_eq hkD)
  exact plainB_stepLast_finish hg hcf ht hnm1 hbase hW hW_fut hkD hmid hown hPF he
    (hapex k (le_of_eq hkD))

/-- **`hqL` for a triangular last edge (`m1_qLeft_junc_of_lastTri`).** If the last edge of
interval `t` (`D ≥ 2`) is triangular, the end junction `p_D` has the three neighbors `p_{D-1}`,
`p_{D+1}`, `q_{D-1}`, all of which are non-`q0` right endpoints of blocks `≥ b`; the `M1` left apex
`qLeft` is separated from each of them (`WindowChordFree`). -/
theorem m1_qLeft_junc_of_lastTri {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hD : 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (htL : (nodeGeom (rule.nodes[t]'ht)).tL = true)
    {Fm : M1OutFrontier M} {em_in : Nat}
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.m1 Fm)) :
    ∀ q, Fm.qLeft = some q → q ∈ (futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1))) → dist (C.poly.v (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)))) q ≠ 1 := by
  classical
  intro q hq hfut hd
  have hb := blockOf_lt_length nodeGeom (rule := rule) ht
  have hm := hinv.hinv.hm1 Fm rfl
  obtain ⟨hb2, hbl2, hxL⟩ := hm.2.2.2.2.1 q hq
  have hqsep : ∀ (j : ℕ) (hj : j < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length),
      blockOf rule.la t ≤ j → ∀ (kR : EndKind), kR ≠ .q0 → ∀ (y : Plane),
      RightEndpoint C (winBaseIdx C r0 rule.la)
        (winOffExt C r0 rule.la rule.nodes.length j)
        (winOffExt C r0 rule.la rule.nodes.length (j + 1))
        ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[j]'hj) kR y → q ≠ y :=
    fun j hj hbj kR hkR y hy =>
      (mx_qLeft_sep_right hg hcf ht.le hm.1 hm.2.1 hm.2.2.1 hb2 hbl2 hxL hj hbj hkR hy).2.2
  obtain ⟨hqX, j, hj, kR, hjb, -⟩ := (mem_futureSelSet_iff C _ _ _ _).mp hfut
  rw [mx_blockOf_succ] at hjb
  have hnext : blockOf rule.la t + 1 <
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length := by omega
  obtain ⟨d, hdD⟩ : ∃ d, d + 1 = intLen C (cycShift (numIntervals_pos C) r0 t) := ⟨intLen C (cycShift (numIntervals_pos C) r0 t) - 1, by omega⟩
  have e2 : C.poly.next (intVert C (cycShift (numIntervals_pos C) r0 t) d) = intVert C (cycShift (numIntervals_pos C) r0 t) (d + 1) := intVert_next C _ d
  have hprevD : C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) (cycShift (numIntervals_pos C) r0 t))) = intVert C (cycShift (numIntervals_pos C) r0 t) d := by
    rw [← intVert_last C (cycShift (numIntervals_pos C) r0 t), ← hdD, ← e2, C.poly.prev_next]
  have htri : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) d) := by
    have := (hg.hmatch t ht).2.2.2.2.2.2.2.1 htL; rwa [hprevD] at this
  have hjunc : intVert C (cycShift (numIntervals_pos C) r0 t) (d + 1) = deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)) := by
    rw [hdD, intVert_last, cycNext_eq_cycShift_one, cycShift_add]
  have hv : q ∈ unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (d + 1)) := by
    refine Finset.mem_filter.mpr ⟨hqX, ?_⟩
    show dist (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (d + 1))) q = 1
    rw [hjunc]; exact hd
  rw [endJunc_nbs_of_tri C (cycShift (numIntervals_pos C) r0 t) hdD htri] at hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with h | h | h
  · obtain ⟨kR', hkR', hR'⟩ := mx_fut_rightEndpoint hg ht hnm1 le_rfl
      (ivP_mem_runFutureSet C (cycShift (numIntervals_pos C) r0 t) (m := 0) (j := d) (by omega) (by omega))
    exact hqsep _ hb le_rfl kR' hkR' _ hR' h
  · have h' : q = ivP C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t) + 1) := by rw [← hdD]; exact h
    exact hqsep _ hnext (Nat.le_succ _) .p1 (by intro h; cases h) _
      (mx_next_p1 (C := C) (nodeGeom := nodeGeom) (r0 := r0) ht hnext) h'
  · obtain ⟨kR', hkR', hR'⟩ := mx_fut_rightEndpoint hg ht hnm1 le_rfl
      (ivQ_mem_runFutureSet C (cycShift (numIntervals_pos C) r0 t) (m := 0) (j := d) (by omega) (by omega) htri)
    exact hqsep _ hb le_rfl kR' hkR' _ hR' h

/-- Pure-kernel pool transition of a plain shape entered through an `M1` edge with a triangular
first edge: `poolStepA5FromM1`, `poolChargeXp13 (ext 1)`, `D - 2` interior `poolStepPlain13`
steps and the final junction step with `ext_next = 0`. -/
def poolPlainShapeM1T0 (es : List Bool) (degs : List ℕ) (P : List DP14) : List DP13 :=
  DPEval.poolStepPlain13 0 (flagFn es (es.length - 1)) (flagFn es (es.length - 2)) false
    (plainChainFrom (extFn es degs) (flagFn es)
      (DPEval.poolChargeXp13 (extFn es degs 1) (DPEval.poolStepA5FromM1 P)) (es.length - 2))

/-- **Plain Shape Executor from an `M1` Junction with `t0 = true`
(`plainShape_m1_t0true_exec`).** For a non-`M1` interval `t` with `PlainShape … es degs` (ANY
length `D = es.length ≥ 2`) whose first edge is triangular, entered through an `M1` edge:
`WinInv2 … em_in t (.m1 Fm) → WinInv2 … em_out (t + 1) (.std F')` (`em_out ≠ 2`) with the pool
`poolPlainShapeM1T0 es degs P`. Residual hypotheses, both only for a NON-triangular last edge:
`JuncThirdSep` and `hqL`. -/
theorem plainShape_m1_t0true_exec {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = true)
    {Fm : M1OutFrontier M} {P : List DP14} {em_in em_out : Nat} (hem2 : em_out ≠ 2)
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.m1 Fm))
    {es : List Bool} {degs : List ℕ}
    (hsh : PlainShape C (cycShift (numIntervals_pos C) r0 t) es degs) (hD : 2 ≤ es.length)
    (hthird : (nodeGeom (rule.nodes[t]'ht)).tL = false → JuncThirdSep C nodeGeom r0 rule t)
    (hqL : (nodeGeom (rule.nodes[t]'ht)).tL = false →
      ∀ q, Fm.qLeft = some q → q ∈ (futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1))) → dist (C.poly.v (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)))) q ≠ 1) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)))
        (flagFn es (es.length - 1)) (.std F') ∧
      SoundJuncPool (.std F') (.std (poolPlainShapeM1T0 es degs P)) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') := by
  have hT := hg.hT_bound t ht hnm1
  obtain ⟨k, hk⟩ : ∃ k, es.length = k + 2 := ⟨es.length - 2, by omega⟩
  have hkD : k + 2 = intLen C (cycShift (numIntervals_pos C) r0 t) := by rw [hsh.hlen, hk]
  have hqL' : ∀ q, Fm.qLeft = some q → q ∈ (futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1))) → dist (C.poly.v (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)))) q ≠ 1 := by
    cases htL : (nodeGeom (rule.nodes[t]'ht)).tL with
    | false => exact hqL htL
    | true => exact m1_qLeft_junc_of_lastTri hg hcf ht hnm1 (by omega) htL hinv
  obtain ⟨F', hJ, hPool, hW⟩ :=
    plain_defect_exec_m1_t0true hg hcf ht hnm1 ht0 hcov hP hinv hqL'
      (plainW_junc hg hcf ht hnm1 hthird) (plainWjunc_fut C nodeGeom r0 rule t) hsh.htri
      (fun j hj _ _ => ivQ_succ_ne C _ hT hj) (extFn es degs) (hsh.hext hT) hkD
  have h1 : es.length - 1 = k + 1 := by omega
  have h2 : es.length - 2 = k := by omega
  refine ⟨F', ?_, ?_, winInv2_std_reindex hW (by decide) hem2⟩
  · rw [h1]; exact hJ
  · unfold poolPlainShapeM1T0; rw [h1, h2]; exact hPool

/-- **Defect Kind Executor from an `M1` Junction with `t0 = true`
(`defectKind_m1_t0true_exec`):** the kinds whose first edge is triangular (`E5_5`, `E5_nt`, `A5`,
`m5e`, `mnte`) entered through an `M1` edge, for EVERY size `n`. -/
theorem defectKind_m1_t0true_exec {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = true)
    {Fm : M1OutFrontier M} {P : List DP14} {em_in em_out : Nat} (hem2 : em_out ≠ 2)
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.m1 Fm))
    (K : DefectKind) (n : ℕ)
    (hsh : PlainShape C (cycShift (numIntervals_pos C) r0 t) (K.flags n) (K.degs n))
    (hthird : (nodeGeom (rule.nodes[t]'ht)).tL = false → JuncThirdSep C nodeGeom r0 rule t)
    (hqL : (nodeGeom (rule.nodes[t]'ht)).tL = false →
      ∀ q, Fm.qLeft = some q → q ∈ (futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1))) → dist (C.poly.v (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)))) q ≠ 1) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)))
        (flagFn (K.flags n) ((K.flags n).length - 1)) (.std F') ∧
      SoundJuncPool (.std F') (.std (poolPlainShapeM1T0 (K.flags n) (K.degs n) P)) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') :=
  plainShape_m1_t0true_exec hg hcf ht hnm1 ht0 hem2 hcov hP hinv hsh
    (by rw [DefectKind.flags_length]; omega) hthird hqL

/-- Pool of a plain shape entered through an `M1` edge, for both values of the first-edge flag
`t0`: `poolPlainShapeM1T0` (`t0 = true`) or the `closeM1NonTri + chargeXp 1` pool of
`plainShape_m1_exec` (`t0 = false`). -/
def poolPlainShapeM1 (t0 : Bool) (es : List Bool) (degs : List ℕ) (P : List DP14) : List DP13 :=
  if t0 then poolPlainShapeM1T0 es degs P
  else poolPlainShape es degs false
    (paretoMap DP13.leBool (fun d => (closeM1NonTri d).chargeXp 1) P)

/-- **Plain Shape Executor from an `M1` Junction, both `t0` values (`plainShape_m1_all_exec`).**
`plainShape_m1_exec` (`t0 = false`) and `plainShape_m1_t0true_exec` (`t0 = true`) combined. -/
theorem plainShape_m1_all_exec {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {Fm : M1OutFrontier M} {P : List DP14} {em_in em_out : Nat} (hem2 : em_out ≠ 2)
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.m1 Fm))
    {es : List Bool} {degs : List ℕ}
    (hsh : PlainShape C (cycShift (numIntervals_pos C) r0 t) es degs) (hD : 2 ≤ es.length)
    (hthird : (nodeGeom (rule.nodes[t]'ht)).tL = false → JuncThirdSep C nodeGeom r0 rule t)
    (hqL : (nodeGeom (rule.nodes[t]'ht)).t0 = true → (nodeGeom (rule.nodes[t]'ht)).tL = false →
      ∀ q, Fm.qLeft = some q → q ∈ (futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1))) → dist (C.poly.v (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)))) q ≠ 1) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)))
        (flagFn es (es.length - 1)) (.std F') ∧
      SoundJuncPool (.std F')
        (.std (poolPlainShapeM1 (nodeGeom (rule.nodes[t]'ht)).t0 es degs P)) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') := by
  cases ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 with
  | false => exact plainShape_m1_exec hg hcf ht hnm1 ht0 hem2 hcov hP hinv hsh hD hthird
  | true =>
    exact plainShape_m1_t0true_exec hg hcf ht hnm1 ht0 hem2 hcov hP hinv hsh hD hthird (hqL ht0)

/-- **Defect Kind Executor from an `M1` Junction, both `t0` values
(`defectKind_m1_all_exec`):** all eight plain defect kinds, EVERY size `n`. -/
theorem defectKind_m1_all_exec {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {Fm : M1OutFrontier M} {P : List DP14} {em_in em_out : Nat} (hem2 : em_out ≠ 2)
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.m1 Fm))
    (K : DefectKind) (n : ℕ)
    (hsh : PlainShape C (cycShift (numIntervals_pos C) r0 t) (K.flags n) (K.degs n))
    (hthird : (nodeGeom (rule.nodes[t]'ht)).tL = false → JuncThirdSep C nodeGeom r0 rule t)
    (hqL : (nodeGeom (rule.nodes[t]'ht)).t0 = true → (nodeGeom (rule.nodes[t]'ht)).tL = false →
      ∀ q, Fm.qLeft = some q → q ∈ (futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1))) → dist (C.poly.v (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)))) q ≠ 1) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)))
        (flagFn (K.flags n) ((K.flags n).length - 1)) (.std F') ∧
      SoundJuncPool (.std F')
        (.std (poolPlainShapeM1 (nodeGeom (rule.nodes[t]'ht)).t0 (K.flags n) (K.degs n) P)) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') :=
  plainShape_m1_all_exec hg hcf ht hnm1 hem2 hcov hP hinv hsh
    (by rw [DefectKind.flags_length]; omega) hthird hqL

/-! ## Axiom Audit -/

#print axioms cleanV10Core_initE
#print axioms cleanV10Core_initE_fromM1
#print axioms mnti_init_fromFrontier
#print axioms mnti_init_fromFrontier_auto
#print axioms mnti_init_fromM1
#print axioms mnti_firstCol_std
#print axioms mnti_left_step
#print axioms mnti_left_run
#print axioms cleanV10Core_of_midnt
#print axioms mnti_corner_cleanV10
#print axioms mntiCornerGeom_deg_le_five
#print axioms mntiCornerGeom_res
#print axioms mntiCornerGeom_Wx
#print axioms mnti_cols_corner
#print axioms mnti_cols_extract_std
#print axioms mnti_cols_extract_m1In
#print axioms mnti_winInv2_step_std_std
#print axioms mnti_winInv2_step_std_m1In
#print axioms mnti_winInv2_step_m1_std
#print axioms mnti_winInv2_step_m1_m1In
#print axioms juncThird_adj_last_tri
#print axioms juncThird_adj_last_eq_apex
#print axioms juncThirdGeom_of_lastNt
#print axioms juncThirdGeom_lastNt
#print axioms nonModeledPair_deep_succ
#print axioms juncThirdSep_of_windowChordFree
#print axioms outer_stepA5FromM1_preSet_ch
#print axioms left_defect_step0_m1_ch
#print axioms plainB_deep_fresh
#print axioms plainB_step_core
#print axioms plainB_step_apply
#print axioms plainB_step_mid
#print axioms plainB_stepLast_finish
#print axioms plainB_step0_m1
#print axioms plainB_chain
#print axioms plain_defect_exec_m1_t0true
#print axioms m1_qLeft_junc_of_lastTri
#print axioms plainShape_m1_t0true_exec
#print axioms defectKind_m1_t0true_exec
#print axioms plainShape_m1_all_exec
#print axioms defectKind_m1_all_exec

end Erdos1066.Lower19_72.OuterMntiExec
