module

public import Erdos1066.Lower19_72_OuterCleanV10
public import Erdos1066.Lower19_72_OuterS3Exec

@[expose] public section

/-!
# Corner Bridges between `OuterCleanV10`, `OuterMidCorner` and `OuterS3Exec` (`19 / 72`)

Fully proved bridge layer (no placeholders, no compiled-evaluation shortcuts, no new axioms).

## What is proved

1. **Section 1 (`Open6Compl` extraction):** `open6OfRun` (the literal open-left frontier of a run
   frontier, with `charged` exposed), `outer_extractRunToOpen6_compl`,
   `cleanV10Core_extract_open6Compl` (generic reserved set `Wx`) and the window-level
   `cleanV10_extract_open6Compl`: `Open6Cov`, `Open6Compl`, `SoundPool6`, `OwnedBefore` and the
   exact characterization of `charged`.
2. **Section 2 (un-charging):** `open6Uncharge` removes a set `U` from `charged`.
   `soundPool6_uncharge` (the DP tables stay sound: the score only improves),
   `open6Compl_uncharge` (`U` joins the reserved set), `open6Cov_uncharge` (coverage survives when
   no closed processed vertex is adjacent to `U`). `open6Compl_not_fresh` records why this is
   needed: under `Open6Compl F W` every vertex outside `W` is processed or charged, so the corner
   vertices `u_5`, `w_A`, `w_B` are NOT fresh after a `cleanWx` run.
3. **Section 3 (last column before a corner):** `cleanV10Core_lastCol_open6` /
   `cleanV10_lastCol_open6Compl` add the column `(p_{m+1}, q_{m+1})` using ONLY `deg p_{m+1} = 4`
   and the triangular edges `m`, `m + 1` (nothing about `p_{m+2}`, which may be a degree-5 or
   non-triangular corner) and extract the `Open6Frontier` at column `m + 1`.
4. **Section 4 (right half and the `m5i` executors):** `cleanV10Core_of_mid5` re-establishes
   `CleanV10Core` at the corner column from the output of `mid5_corner_compl`;
   `cleanV10_tail_extract_std` / `cleanV10_tail_extract_m1In` run the remaining clean columns from
   ANY column and exit. `m5i_corner_cleanV10` composes last column → un-charging → corner →
   re-entry at window level, and `m5i_winInv2_step_std_std`, `m5i_winInv2_step_std_m1In`,
   `m5i_winInv2_step_m1_std`, `m5i_winInv2_step_m1_m1In` are the full
   `WinInv2 t → WinInv2 (t + 1)` executors of an `m5i` interval (`M5iCornerGeom`), with the
   explicit output pool `poolM5iCorner` and all column parameters exposed with their bounds.
5. **Section 5 (`JuncThirdSep`):** `JuncThirdGeom` (window-free statement on `OuterBoundary C`)
   and `juncThirdSep_of_geom`; `juncThird_deep_of_lastTri`; executors `plainShape_std_exec_geom` /
   `plainShape_m1_exec_geom`.
6. **Section 6 (compact pools for the plain shapes and defect kinds):** `poolDominates`,
   `soundPool13_of_dominates`, `plainShape_std_exec_dom` / `plainShape_m1_exec_dom` and
   `defectKind_std_exec_dom` / `defectKind_m1_exec_dom` (every length `n`) replace
   `poolPlainShape` by any pool `P_out` passing a Boolean domination check.

## Residual hypotheses (NOT proved here)

* `M5iCornerGeom`: the corner geometry of an `m5i` interval is an input; in particular `hu5_far`
  (`u_5` not processed and not adjacent to a processed vertex at column `k + 1`), `hqq`,
  `hu5_Wx`, `hu5_pR`, `hu5_qR`. The executors need the corner at distance `≥ 3` from the left and
  `≥ 2` from the right junction (`p_{k+3}`, `k + 5 ≤ D`).
* The last pre-corner column and the corner apex only have the degree bounds `q_ext_k ≤ 4`
  (`≤ 3` when `q_{k+1} ~ q_{k+2}`) and `qR1_ext ≤ 4`.
* No `mnti` executor: only the generic bridges of Sections 1–4 (extraction with `Open6Compl`,
  un-charging, last column, tails) are available for the non-triangular corner.
* `JuncThirdSep` is reduced to `JuncThirdGeom`, not proved (it fails for a rhombus at the end
  junction).
* The plain executors from an `M1` junction still require `t0 = false`.
* The compact pools of Section 6 are per-length domination checks, not a length-uniform table.
-/

namespace Erdos1066.Lower19_72.OuterCornerBridge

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

/-! ## Section 0: Local Membership Helpers -/

private lemma cb_mem_insOpt {o : Option Plane} {s : Finset Plane} {x : Plane} :
    x ∈ insOpt o s ↔ o = some x ∨ x ∈ s := by
  classical
  cases o with
  | none => simp [insOpt]
  | some v => simp [insOpt, eq_comm]

private lemma cb_mem_runDeferred {M : MinimalCounterexample19_72} (F : RunFrontier M) (x : Plane) :
    x ∈ runDeferred F ↔
      x = F.pPrev ∨ x = F.qPrev ∨ F.tPrev = some x ∨ F.sPrev = some x ∨ F.rCur = some x ∨
        F.rNext = some x := by
  classical
  simp [runDeferred, cb_mem_insOpt]

private lemma cb_mem_open6Deferred {M : MinimalCounterexample19_72} {L4_is_zero : Bool}
    (F : Open6Frontier M L4_is_zero) (x : Plane) :
    x ∈ open6Deferred F ↔ x = F.pM ∨ F.qM = some x ∨ F.sM = some x := by
  classical
  simp [open6Deferred, cb_mem_insOpt]

/-- Charged set of the next frontier of a `t`-free column step that closes the pending left
flank `F.rCur` and opens no new flank. -/
private lemma cb_colStep_charged_iff {M : MinimalCounterexample19_72} {F : RunFrontier M}
    {a b c d e f g h i : Bool} {te qe : Nat}
    (S : RunColStep F a b c d e f g h i false te qe)
    (hsN : S.sNext = none) (hrN : S.rCurNext = none) (hrNN : S.rNextNext = none)
    (hs : F.sPrev = none) (ht : F.tPrev = none) (v : Plane) :
    v ∈ S.nextFrontier.charged ↔ F.rCur = some v ∨ v = F.pPrev ∨ v = F.qPrev ∨ v ∈ F.charged := by
  classical
  show v ∈ DPRun.colNextCharged F S.tCur false \ DPRun.colFlanks S.sNext S.rCurNext S.rNextNext ↔ _
  simp [DPRun.colNextCharged, DPRun.colFlanks, cb_mem_insOpt, hs, ht, hsN, hrN, hrNN]

/-- Processed set of the next frontier of a `t`-free column step. -/
private lemma cb_colStep_proc_iff {M : MinimalCounterexample19_72} {F : RunFrontier M}
    {a b c d e f g h i j : Bool} {te qe : Nat}
    (S : RunColStep F a b c d e f g h i j te qe) (htC : S.tCur = none) (v : Plane) :
    v ∈ S.nextFrontier.proc ↔ v = S.pK ∨ v = S.qK ∨ v ∈ F.proc := by
  classical
  show v ∈ DPRun.colNextProc F S.pK S.qK S.tCur ↔ _
  simp [DPRun.colNextProc, cb_mem_insOpt, htC]

/-- Distinctness of the remaining reserved vertices from the column `(p_{m+1}, q_{m+1})`. -/
private lemma cb_fut_ne {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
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

/-! ## Section 1: `Open6Compl` Extraction from a Clean Run -/

/-- **Open-left frontier of a run frontier (`open6OfRun`).** The same literal as the target of
`DPCorner.SoundDP6.extractRunToOpen6` with no right flank (`sM = none`), with `charged` exposed:
the active column `(pPrev, qPrev)` becomes `(pM, qM)` and the deferred flanks are charged. -/
noncomputable def open6OfRun {M : MinimalCounterexample19_72} (F : RunFrontier M) :
    Open6Frontier M false := by
  classical
  exact
    { proc := F.proc
      hproc_sub := F.hproc_sub
      charged := insOpt F.tPrev (insOpt F.sPrev (insOpt F.rCur F.charged)) \
        insOpt (none : Option Plane) ∅
      hcharged_sub := Finset.sdiff_subset.trans (insOpt_subset
        (insOpt_subset (insOpt_subset F.hcharged_sub (fun r hr => (F.hr_sub r hr).1))
          (fun s hs => (F.hs_sub s hs).1))
        (fun t ht => F.hproc_sub (F.ht_mem t ht).1))
      pM := F.pPrev
      hpM_mem := F.hp_mem
      hpM_not_ch := fun h => notMem_insOpt
        (notMem_insOpt
          (notMem_insOpt F.hp_not_ch (fun r hr h' => (F.hr_sub r hr).2.1 (h' ▸ F.hp_mem)))
          (fun s hs h' => (F.hs_sub s hs).2.1 (h' ▸ F.hp_mem)))
        (fun t ht h' => (F.ht_mem t ht).2.2.1 h') (Finset.mem_sdiff.mp h).1
      qM := some F.qPrev
      hqM_spec := fun q hq => by
        cases hq
        refine ⟨F.hproc_sub F.hq_mem, ?_, F.hpq_ne.symm, F.hq_mem⟩
        intro h
        exact notMem_insOpt
          (notMem_insOpt
            (notMem_insOpt F.hq_not_ch (fun r hr h' => (F.hr_sub r hr).2.1 (h' ▸ F.hq_mem)))
            (fun s hs h' => (F.hs_sub s hs).2.1 (h' ▸ F.hq_mem)))
          (fun t ht h' => (F.ht_mem t ht).2.2.2 h') (Finset.mem_sdiff.mp h).1
      sM := none
      hsM_spec := fun _ h => by cases h }

/-- Charged set of `open6OfRun F`. -/
lemma mem_open6OfRun_charged {M : MinimalCounterexample19_72} (F : RunFrontier M) (v : Plane) :
    v ∈ (open6OfRun F).charged ↔
      F.tPrev = some v ∨ F.sPrev = some v ∨ F.rCur = some v ∨ v ∈ F.charged := by
  classical
  change v ∈ insOpt F.tPrev (insOpt F.sPrev (insOpt F.rCur F.charged)) \
    insOpt (none : Option Plane) ∅ ↔ _
  simp [cb_mem_insOpt]

/-- Soundness of the open-left extraction onto the literal frontier `open6OfRun F`. -/
theorem soundDP6_open6OfRun {M : MinimalCounterexample19_72} {F : RunFrontier M}
    {L4_ge_2 has_L_km1 : Bool} {d : DP10}
    (hs : F.sPrev = none) (ht : F.tPrev = none) (hr : F.rCur.isSome = has_L_km1)
    (hd : SoundDP10 F d) :
    SoundDP6 (open6OfRun F) (extractRunToOpen6 L4_ge_2 false false has_L_km1 false d) :=
  SoundDP6.extractRunToOpen6 (L4_ge_2 := L4_ge_2) (has_R_km2 := false) (has_R_km1 := false)
    (has_L_km1 := has_L_km1) (t_km2_ex := false) none (by rw [hs]; simp) (by rw [hr]; simp)
    (by rw [ht]; rfl) rfl (fun _ h => by cases h) hd

/-- **Open-Left Run Extraction with Complement Coverage (`outer_extractRunToOpen6_compl`).**
For a run frontier with no merged apex / right flank / next-left flank, the literal frontier
`open6OfRun F` carries `Open6Cov`, `Open6Compl` (same reserved set as `RunCompl`) and the
`poolExtractRunToOpen6` pool. -/
theorem outer_extractRunToOpen6_compl {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    {F : RunFrontier M} {i : Fin C.poly.verts.length} {P : List DP10} {has_L_km1 : Bool}
    (hcov : RunFrontierCov C F i) (hP : SoundPool10 F P)
    (hs : F.sPrev = none) (ht : F.tPrev = none) (hrn : F.rNext = none)
    (hr : F.rCur.isSome = has_L_km1)
    {W : Finset Plane} (hcompl : RunCompl F W) (L4_ge_2 : Bool) :
    Open6Cov C (open6OfRun F) i ∧ Open6Compl (open6OfRun F) W ∧
      SoundPool6 (open6OfRun F) (poolExtractRunToOpen6 L4_ge_2 false false has_L_km1 false P) := by
  classical
  have hch : ∀ v, v ∈ (open6OfRun F).charged ↔ F.rCur = some v ∨ v ∈ F.charged := by
    intro v
    rw [mem_open6OfRun_charged, ht, hs]
    simp
  have hdef : ∀ v, v ∈ open6Deferred (open6OfRun F) ↔ v = F.pPrev ∨ v = F.qPrev := by
    intro v
    rw [cb_mem_open6Deferred]
    show v = F.pPrev ∨ some F.qPrev = some v ∨ (none : Option Plane) = some v ↔ _
    constructor
    · rintro (h | h | h)
      · exact Or.inl h
      · exact Or.inr (Option.some.inj h).symm
      · cases h
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl (by rw [h]))
  have hmap : ∀ v, v ∈ F.charged ∪ runDeferred F →
      v ∈ (open6OfRun F).charged ∪ open6Deferred (open6OfRun F) := by
    intro v hv
    rcases Finset.mem_union.mp hv with hc | hd
    · exact Finset.mem_union_left _ ((hch v).mpr (Or.inr hc))
    · rcases (cb_mem_runDeferred F v).mp hd with h | h | h | h | h | h
      · exact Finset.mem_union_right _ ((hdef v).mpr (Or.inl h))
      · exact Finset.mem_union_right _ ((hdef v).mpr (Or.inr h))
      · rw [ht] at h; cases h
      · rw [hs] at h; cases h
      · exact Finset.mem_union_left _ ((hch v).mpr (Or.inl h))
      · rw [hrn] at h; cases h
  refine ⟨⟨hcov.hpPrev, (hch _).mpr (Or.inr hcov.hpPrev2_ch), ?_⟩, ?_, ?_⟩
  · intro x hx hxp hxq v hv
    have hnotAct : ¬ runIsActive F x := by
      rintro (h | h | h)
      · exact hxp h
      · exact hxq (show (open6OfRun F).qM = some x by subst h; rfl)
      · rw [ht] at h; cases h
    exact hmap v (hcov.hcov_inner x hx hnotAct hv)
  · intro v hvX hvW hvP hvD
    rcases Finset.mem_union.mp (hmap v (hcompl v hvX hvW hvP)) with h | h
    · exact h
    · exact absurd h hvD
  · exact SoundPool6.paretoMap_from10 (fun d hd => soundDP6_open6OfRun hs ht hr hd) hP

/-- **`v10` Clean-Run Exit with `Open6Compl` (`cleanV10Core_extract_open6Compl`), interval level,
generic reserved set `Wx`.** Strengthening of `cleanV10Core_extract_open6`: the open-left frontier
additionally carries `Open6Compl F' (Wx ∪ runFutureSet C r E m)` and the exact `charged` set. -/
theorem cleanV10Core_extract_open6Compl {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) {E m : ℕ} {Wx : Finset Plane} {F : RunFrontier M} {P : List DP10}
    (hinv : CleanV10Core C r E m Wx F) (hP : SoundPool10 F P) (L4_ge_2 : Bool) :
    ∃ F' : Open6Frontier M false,
      F'.proc = F.proc ∧ F'.pM = ivP C r m ∧ F'.qM = some (ivQ C r m) ∧ F'.sM = none ∧
      (∀ v, v ∈ F'.charged ↔ F.rCur = some v ∨ v ∈ F.charged) ∧
      Open6Cov C F' (intVert C r m) ∧
      Open6Compl F' (Wx ∪ runFutureSet C r E m) ∧
      SoundPool6 F' (poolExtractRunToOpen6 L4_ge_2 false false F.rCur.isSome false P) := by
  obtain ⟨hcov, hcompl, hPool⟩ :=
    outer_extractRunToOpen6_compl C hinv.hcov hP hinv.hsPrev_spec hinv.htPrev_spec
      hinv.hrNext_spec rfl hinv.hcompl L4_ge_2
  refine ⟨open6OfRun F, rfl, hinv.hpPrev, ?_, rfl, ?_, hcov, hcompl, hPool⟩
  · show some F.qPrev = _
    rw [hinv.hqPrev]
  · intro v
    rw [mem_open6OfRun_charged, hinv.htPrev_spec, hinv.hsPrev_spec]
    simp

/-- **`v10` Clean-Run Exit with `Open6Compl` (`cleanV10_extract_open6Compl`), window level.**
The `Open6Compl` input of `mid5_corner_compl` / `midnt_stepA_compl`, with reserved set
`cleanWx ∪ runFutureSet`, plus the transported `OwnedBefore` ownership. -/
theorem cleanV10_extract_open6Compl {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    {t E m : ℕ} {F : RunFrontier M} {P : List DP10}
    (hinv : CleanV10Inv C nodeGeom r0 rule t E m F) (hP : SoundPool10 F P) (L4_ge_2 : Bool) :
    ∃ F' : Open6Frontier M false,
      F'.proc = F.proc ∧
      F'.pM = ivP C (cycShift (numIntervals_pos C) r0 t) m ∧
      F'.qM = some (ivQ C (cycShift (numIntervals_pos C) r0 t) m) ∧ F'.sM = none ∧
      (∀ v, v ∈ F'.charged ↔ F.rCur = some v ∨ v ∈ F.charged) ∧
      Open6Cov C F' (intVert C (cycShift (numIntervals_pos C) r0 t) m) ∧
      Open6Compl F' (cleanWx C nodeGeom r0 rule t ∪
        runFutureSet C (cycShift (numIntervals_pos C) r0 t) E m) ∧
      SoundPool6 F' (poolExtractRunToOpen6 L4_ge_2 false false F.rCur.isSome false P) ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F'.proc := by
  obtain ⟨F', h1, h2, h3, h4, h5, hcov, hcompl, hP'⟩ :=
    cleanV10Core_extract_open6Compl C _ hinv.core hP L4_ge_2
  exact ⟨F', h1, h2, h3, h4, h5, hcov, hcompl, hP', by rw [h1]; exact hinv.hown⟩

/-- **Non-freshness under complement coverage.** Under `Open6Compl F W` (no right flank) every
vertex outside the reserved set `W` is processed or charged. In particular, after a clean run
with reserved set `cleanWx ∪ runFutureSet`, the corner vertices `u_5` / `w_A` / `w_B` (which are
not run vertices) are charged, so they must be un-charged (`open6Uncharge`) before
`mid5_corner_compl` / `midnt_stepA_compl` can be applied. -/
theorem open6Compl_not_fresh {M : MinimalCounterexample19_72} {F : Open6Frontier M false}
    {W : Finset Plane} (h : Open6Compl F W) (hsM : F.sM = none) {u : Plane}
    (huX : u ∈ M.X) (huW : u ∉ W) : u ∈ F.proc ∨ u ∈ F.charged := by
  by_cases hup : u ∈ F.proc
  · exact Or.inl hup
  · refine Or.inr (h u huX huW hup ?_)
    intro hd
    rcases (cb_mem_open6Deferred F u).mp hd with h1 | h1 | h1
    · exact hup (h1 ▸ F.hpM_mem)
    · have hq : u ∈ F.proc := (F.hqM_spec u h1).2.2.2
      exact hup hq
    · rw [hsM] at h1; cases h1

/-! ## Section 2: Un-Charging an `Open6Frontier` -/

/-- **Un-charging (`open6Uncharge`).** The same open-left frontier with the set `U` removed from
`charged`. Used to make the corner vertices fresh again after a complement-charged clean run. -/
noncomputable def open6Uncharge {M : MinimalCounterexample19_72} {L4_is_zero : Bool}
    (F : Open6Frontier M L4_is_zero) (U : Finset Plane) : Open6Frontier M L4_is_zero := by
  classical
  exact
    { proc := F.proc
      hproc_sub := F.hproc_sub
      charged := F.charged \ U
      hcharged_sub := Finset.sdiff_subset.trans F.hcharged_sub
      pM := F.pM
      hpM_mem := F.hpM_mem
      hpM_not_ch := fun h => F.hpM_not_ch (Finset.mem_sdiff.mp h).1
      qM := F.qM
      hqM_spec := fun q hq =>
        ⟨(F.hqM_spec q hq).1, fun h => (F.hqM_spec q hq).2.1 (Finset.mem_sdiff.mp h).1,
          (F.hqM_spec q hq).2.2.1, (F.hqM_spec q hq).2.2.2⟩
      sM := F.sM
      hsM_spec := fun u hu =>
        ⟨(F.hsM_spec u hu).1, (F.hsM_spec u hu).2.1,
          fun h => (F.hsM_spec u hu).2.2.1 (Finset.mem_sdiff.mp h).1, (F.hsM_spec u hu).2.2.2⟩ }

/-- Charged set of `open6Uncharge F U`. -/
lemma mem_open6Uncharge_charged {M : MinimalCounterexample19_72} {L4_is_zero : Bool}
    (F : Open6Frontier M L4_is_zero) (U : Finset Plane) (v : Plane) :
    v ∈ (open6Uncharge F U).charged ↔ v ∈ F.charged ∧ v ∉ U := by
  classical
  change v ∈ F.charged \ U ↔ _
  exact Finset.mem_sdiff

/-- **Un-charging keeps every DP table sound:** the realizing sets are unchanged and the penalty
score only improves (`W_N ≤ 0`). -/
theorem soundDP6_uncharge {M : MinimalCounterexample19_72} {L4_is_zero : Bool}
    {F : Open6Frontier M L4_is_zero} {d : DP6} (U : Finset Plane) (hd : SoundDP6 F d) :
    SoundDP6 (open6Uncharge F U) d := by
  classical
  intro p hp hgt
  obtain ⟨T, pre, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hsc⟩ := hd p hp hgt
  refine ⟨T, pre, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ?_⟩
  have hsub : openNbPlane M.X T ∩ ((open6Uncharge F U).charged ∪ pre) ⊆
      openNbPlane M.X T ∩ (F.charged ∪ pre) := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
    refine Finset.mem_inter.mpr ⟨hx1, ?_⟩
    rcases Finset.mem_union.mp hx2 with h | h
    · exact Finset.mem_union_left _ ((mem_open6Uncharge_charged F U x).mp h).1
    · exact Finset.mem_union_right _ h
  have hcard : ((openNbPlane M.X T ∩ ((open6Uncharge F U).charged ∪ pre)).card : Int) ≤
      ((openNbPlane M.X T ∩ (F.charged ∪ pre)).card : Int) := by
    exact_mod_cast Finset.card_le_card hsub
  have hWN : W_N ≤ 0 := by decide
  have hm := mul_le_mul_of_nonpos_left hcard hWN
  simp only [Open6Frontier.penScorePre] at hsc ⊢
  linarith

/-- Un-charging keeps a pool sound. -/
theorem soundPool6_uncharge {M : MinimalCounterexample19_72} {L4_is_zero : Bool}
    {F : Open6Frontier M L4_is_zero} {P : List DP6} (U : Finset Plane) (hP : SoundPool6 F P) :
    SoundPool6 (open6Uncharge F U) P := by
  obtain ⟨d, hd, hs⟩ := hP
  exact ⟨d, hd, soundDP6_uncharge U hs⟩

/-- Un-charged vertices join the reserved set of the complement coverage. -/
theorem open6Compl_uncharge {M : MinimalCounterexample19_72} {L4_is_zero : Bool}
    {F : Open6Frontier M L4_is_zero} {W : Finset Plane} (U : Finset Plane)
    (h : Open6Compl F W) : Open6Compl (open6Uncharge F U) (W ∪ U) := by
  classical
  intro v hvX hvW hvP hvD
  have hvW' : v ∉ W := fun hw => hvW (Finset.mem_union_left _ hw)
  have hvU : v ∉ U := fun hu => hvW (Finset.mem_union_right _ hu)
  exact (mem_open6Uncharge_charged F U v).mpr ⟨h v hvX hvW' hvP hvD, hvU⟩

/-- **Coverage survives un-charging** as soon as no closed processed vertex is adjacent to an
un-charged vertex (and the previous boundary vertex is not un-charged). -/
theorem open6Cov_uncharge {M : MinimalCounterexample19_72} {L4_is_zero : Bool}
    {C : OuterBoundary M.X} {F : Open6Frontier M L4_is_zero} {i : Fin C.poly.verts.length}
    (U : Finset Plane) (h : Open6Cov C F i) (hprev : C.poly.v (C.poly.prev i) ∉ U)
    (hsep : ∀ x ∈ F.proc, x ≠ F.pM → F.qM ≠ some x → ∀ u ∈ U, dist x u ≠ 1) :
    Open6Cov C (open6Uncharge F U) i := by
  classical
  refine ⟨h.hpM, (mem_open6Uncharge_charged F U _).mpr ⟨h.hpPrev_ch, hprev⟩, ?_⟩
  intro x hx hxp hxq v hv
  rcases Finset.mem_union.mp (h.hcov_inner x hx hxp hxq hv) with hc | hd
  · refine Finset.mem_union_left _ ((mem_open6Uncharge_charged F U v).mpr ⟨hc, fun hu => ?_⟩)
    exact hsep x hx hxp hxq v hu (Finset.mem_filter.mp hv).2
  · exact Finset.mem_union_right _ hd

/-! ## Section 3: The Last Clean Column before a Corner -/

/-- **Last clean column before a corner (`cleanV10Core_lastCol_open6`), interval level.**
From `CleanV10Core C r E m Wx F` constructs the column step adding `(p_{m+1}, q_{m+1})` from
`deg p_{m+1} = 4` and the triangular edges `m`, `m + 1` ONLY — nothing is assumed about
`p_{m+2}`, which may be a degree-5 tri-tri corner or the left end of a non-triangular edge — and
extracts the open-left frontier at column `m + 1` with `Open6Cov`, `Open6Compl`, the exact
`proc` / `charged` sets, freshness of the remaining reserved vertices and the closed-vertex
separation. The external count `q_ext_k` of `q_{m+1}` is `≤ 4` (degree bound), and `≤ 3` whenever
`q_m`, `q_{m+1}` are adjacent. -/
theorem cleanV10Core_lastCol_open6 {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {E m : ℕ} {Wx : Finset Plane} {F : RunFrontier M} {P : List DP10}
    (hinv : CleanV10Core C r E m Wx F) (hP : SoundPool10 F P)
    (hdeg1 : (unitNbs M.X (ivP C r (m + 1))).card = 4)
    (htri0 : isTriEdge M.X C (intVert C r m))
    (htri1 : isTriEdge M.X C (intVert C r (m + 1))) (L4_ge_2 : Bool) :
    ∃ (q_ext_k : ℕ) (F' : Open6Frontier M false),
      q_ext_k ≤ 4 ∧ (dist (ivQ C r m) (ivQ C r (m + 1)) = 1 → q_ext_k ≤ 3) ∧
      (∀ v, v ∈ F'.proc ↔ v = ivP C r (m + 1) ∨ v = ivQ C r (m + 1) ∨ v ∈ F.proc) ∧
      F'.pM = ivP C r (m + 1) ∧ F'.qM = some (ivQ C r (m + 1)) ∧ F'.sM = none ∧
      (∀ v, v ∈ F'.charged ↔
        F.rCur = some v ∨ v = ivP C r m ∨ v = ivQ C r m ∨ v ∈ F.charged) ∧
      Open6Cov C F' (intVert C r (m + 1)) ∧
      Open6Compl F' (Wx ∪ runFutureSet C r E m) ∧
      (∀ y ∈ runFutureSet C r E (m + 1), y ∉ F'.proc ∧ y ∉ F'.charged) ∧
      (∀ y ∈ Wx, y ∉ F'.charged) ∧
      (∀ x ∈ F'.proc, x ≠ ivP C r (m + 1) → x ≠ ivQ C r (m + 1) →
        x ∈ F'.charged ∨ ∀ j, m + 1 ≤ j → j < E → dist x (ivQ C r j) ≠ 1) ∧
      SoundPool6 F' (poolExtractRunToOpen6 L4_ge_2 false false false false
        (poolStepCol10 false false false false false false false F.rCur.isSome false false 0
          q_ext_k P)) := by
  classical
  have hE := hinv.hend
  have hmE := hinv.hm_end
  have hpPrev : F.pPrev = ivP C r m := hinv.hpPrev
  have hqPrev : F.qPrev = ivQ C r m := hinv.hqPrev
  have hnbK : unitNbs M.X (ivP C r (m + 1)) =
      {ivP C r m, ivP C r (m + 2), ivQ C r m, ivQ C r (m + 1)} := by
    have h := (deg4_tri_tri_unitNbs C (intVert C r (m + 1)) hdeg1
      (by rw [prev_intVert_succ]; exact htri0) htri1).2.2.2.2.2.2.2
    rw [prev_intVert_succ, next_intVert] at h
    exact h
  have hQK_X : ivQ C r (m + 1) ∈ M.X := ivQ_mem_X C r htri1
  have hQ0_X : ivQ C r m ∈ M.X := ivQ_mem_X C r htri0
  have hPKN : ivP C r (m + 1) ≠ ivP C r (m + 2) := by
    have h := C.poly.v_ne_next (intVert C r (m + 1))
    rw [next_intVert] at h
    exact h
  have hQK_ne_PK : ivQ C r (m + 1) ≠ ivP C r (m + 1) := fun h => by
    have hd : dist (ivP C r (m + 1)) (ivQ C r (m + 1)) = 1 := (ivQ_dists C r (m + 1)).1
    rw [h, dist_self] at hd; norm_num at hd
  have hQK_ne_PN : ivQ C r (m + 1) ≠ ivP C r (m + 2) := fun h => by
    have hd : dist (ivP C r (m + 2)) (ivQ C r (m + 1)) = 1 := (ivQ_dists C r (m + 1)).2
    rw [h, dist_self] at hd; norm_num at hd
  have hPK_fut : ivP C r (m + 1) ∈ runFutureSet C r E m :=
    ivP_mem_runFutureSet C r le_rfl (by omega)
  have hQK_fut : ivQ C r (m + 1) ∈ runFutureSet C r E m :=
    ivQ_mem_runFutureSet C r le_rfl (by omega) htri1
  have hPN_fut : ivP C r (m + 2) ∈ runFutureSet C r E m :=
    ivP_mem_runFutureSet C r (by omega) (by omega)
  have hP0_QK : dist (ivP C r m) (ivQ C r (m + 1)) ≠ 1 :=
    (interval_p_q_dist_gt_one_right C r hT (j₁ := m) (j₂ := m + 1) (by omega) (by omega)).2.1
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
  have hch' : ∀ v, v ∈ S.nextFrontier.charged ↔
      F.rCur = some v ∨ v = F.pPrev ∨ v = F.qPrev ∨ v ∈ F.charged :=
    cb_colStep_charged_iff S rfl rfl rfl hinv.hsPrev_spec hinv.htPrev_spec
  have hch_p : F.pPrev ∈ S.nextFrontier.charged := (hch' _).mpr (Or.inr (Or.inl rfl))
  have hch_q : F.qPrev ∈ S.nextFrontier.charged := (hch' _).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hch_old : ∀ {v}, v ∈ F.charged → v ∈ S.nextFrontier.charged :=
    fun h => (hch' _).mpr (Or.inr (Or.inr (Or.inr h)))
  have hch_r : ∀ {v}, F.rCur = some v → v ∈ S.nextFrontier.charged :=
    fun h => (hch' _).mpr (Or.inl h)
  have hproc' : ∀ v, v ∈ S.nextFrontier.proc ↔
      v = ivP C r (m + 1) ∨ v = ivQ C r (m + 1) ∨ v ∈ F.proc :=
    cb_colStep_proc_iff S rfl
  have hdefP : ivP C r (m + 1) ∈ runDeferred S.nextFrontier :=
    (cb_mem_runDeferred S.nextFrontier _).mpr (Or.inl rfl)
  have hdefQ : ivQ C r (m + 1) ∈ runDeferred S.nextFrontier :=
    (cb_mem_runDeferred S.nextFrontier _).mpr (Or.inr (Or.inl rfl))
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
        · exact absurd hdv
            (interval_p_q_dist_gt_one_left C r hT (j₁ := m) (j₂ := j) (by omega) (by omega)).2.1
      · obtain ⟨j, h1, h2, rfl⟩ := hj
        by_cases hj1 : j = m + 1
        · subst hj1; exact Finset.mem_union_right _ hdefQ
        · exact absurd hdv
            (interval_q_q_dist_gt_one C r hT (j₁ := m) (j₂ := j) (by omega) (by omega)).2.1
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
  obtain ⟨hcov6, hcompl6, hP6⟩ :=
    outer_extractRunToOpen6_compl C hcov' hP' (has_L_km1 := false) rfl rfl rfl rfl hcomplS L4_ge_2
  have hch6 : ∀ v, v ∈ (open6OfRun S.nextFrontier).charged ↔
      F.rCur = some v ∨ v = ivP C r m ∨ v = ivQ C r m ∨ v ∈ F.charged := by
    intro v
    rw [mem_open6OfRun_charged, hch' v, hpPrev, hqPrev]
    constructor
    · rintro (h | h | h | h)
      · have h' : (none : Option Plane) = some v := h
        cases h'
      · have h' : (none : Option Plane) = some v := h
        cases h'
      · have h' : (none : Option Plane) = some v := h
        cases h'
      · exact h
    · exact fun h => Or.inr (Or.inr (Or.inr h))
  -- external count of `q_{m+1}`
  have hA : ivP C r (m + 1) ∈ unitNbs M.X (ivQ C r (m + 1)) :=
    Finset.mem_filter.mpr ⟨C.mem_X _, by rw [dist_comm]; exact (ivQ_dists C r (m + 1)).1⟩
  have hB : ivP C r (m + 2) ∈ unitNbs M.X (ivQ C r (m + 1)) :=
    Finset.mem_filter.mpr ⟨C.mem_X _, by rw [dist_comm]; exact (ivQ_dists C r (m + 1)).2⟩
  have hA_ch : ivP C r (m + 1) ∉ F.charged := (hinv.hfresh _ hPK_fut).2
  have hB_ch : ivP C r (m + 2) ∉ F.charged := (hinv.hfresh _ hPN_fut).2
  have h6 : (unitNbs M.X (ivQ C r (m + 1))).card ≤ 6 := M.deg_le_six hQK_X
  have hqe4 : (unitNbs M.X (ivQ C r (m + 1)) ∩
      (F.charged \ DPRun.colFlanks none none none)).card ≤ 4 := by
    have hab : ({ivP C r (m + 1), ivP C r (m + 2)} : Finset Plane) ⊆
        unitNbs M.X (ivQ C r (m + 1)) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hA
      · exact hB
    have hsub : unitNbs M.X (ivQ C r (m + 1)) ∩ (F.charged \ DPRun.colFlanks none none none) ⊆
        unitNbs M.X (ivQ C r (m + 1)) \ {ivP C r (m + 1), ivP C r (m + 2)} := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
      have hxc : x ∈ F.charged := (Finset.mem_sdiff.mp hx2).1
      refine Finset.mem_sdiff.mpr ⟨hx1, fun hx' => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
      rcases hx' with rfl | rfl
      · exact hA_ch hxc
      · exact hB_ch hxc
    have hc := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset hab, Finset.card_pair hPKN] at hc
    omega
  have hqe3 : dist (ivQ C r m) (ivQ C r (m + 1)) = 1 →
      (unitNbs M.X (ivQ C r (m + 1)) ∩
        (F.charged \ DPRun.colFlanks none none none)).card ≤ 3 := by
    intro hqq
    have hC : ivQ C r m ∈ unitNbs M.X (ivQ C r (m + 1)) :=
      Finset.mem_filter.mpr ⟨hQ0_X, by rw [dist_comm]; exact hqq⟩
    have hC_ch : ivQ C r m ∉ F.charged := fun h => F.hq_not_ch (hqPrev ▸ h)
    have hac : ivP C r (m + 1) ≠ ivQ C r m := fun h => by
      have hd : dist (ivP C r (m + 1)) (ivQ C r m) = 1 := (ivQ_dists C r m).2
      rw [h, dist_self] at hd; norm_num at hd
    have hbc : ivP C r (m + 2) ≠ ivQ C r m :=
      (interval_p_q_dist_gt_one_left C r hT (j₁ := m) (j₂ := m + 2) (by omega)
        (by omega)).2.2.symm
    have habc : ({ivP C r (m + 1), ivP C r (m + 2), ivQ C r m} : Finset Plane) ⊆
        unitNbs M.X (ivQ C r (m + 1)) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hA
      · exact hB
      · exact hC
    have hcard3 : ({ivP C r (m + 1), ivP C r (m + 2), ivQ C r m} : Finset Plane).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hPKN, hac]), Finset.card_pair hbc]
    have hsub : unitNbs M.X (ivQ C r (m + 1)) ∩ (F.charged \ DPRun.colFlanks none none none) ⊆
        unitNbs M.X (ivQ C r (m + 1)) \ {ivP C r (m + 1), ivP C r (m + 2), ivQ C r m} := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
      have hxc : x ∈ F.charged := (Finset.mem_sdiff.mp hx2).1
      refine Finset.mem_sdiff.mpr ⟨hx1, fun hx' => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
      rcases hx' with rfl | rfl | rfl
      · exact hA_ch hxc
      · exact hB_ch hxc
      · exact hC_ch hxc
    have hc := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset habc, hcard3] at hc
    omega
  have hfut_ne : ∀ y ∈ runFutureSet C r E (m + 1),
      y ≠ ivP C r (m + 1) ∧ y ≠ ivQ C r (m + 1) := fun y hy => cb_fut_ne C r hT hE hy
  refine ⟨qe, open6OfRun S.nextFrontier, hqe4, hqe3, hproc', rfl, rfl, rfl, hch6, hcov6, hcompl6,
    ?_, ?_, ?_, hP6⟩
  · -- freshness of the remaining reserved vertices
    intro y hy
    have hym : y ∈ runFutureSet C r E m := runFutureSet_anti C r E (Nat.le_succ m) hy
    have hyF := hinv.hfresh y hym
    have hne := hfut_ne y hy
    refine ⟨fun hp => ?_, fun hc => ?_⟩
    · rcases (hproc' y).mp hp with h | h | h
      · exact hne.1 h
      · exact hne.2 h
      · exact hyF.1 h
    · rcases (hch6 y).mp hc with h | h | h | h
      · exact (hinv.hrCur_spec y h).2.1 hym
      · exact hyF.1 (by rw [h, ← hpPrev]; exact F.hp_mem)
      · exact hyF.1 (by rw [h, ← hqPrev]; exact F.hq_mem)
      · exact hyF.2 h
  · -- `Wx` stays uncharged
    intro y hy hc
    rcases (hch6 y).mp hc with h | h | h | h
    · exact (hinv.hrCur_spec y h).1 hy
    · exact (hinv.hWx_sep y hy).2 m (by omega) h.symm
    · exact ((hinv.hWx_sep y hy).1 m (by omega)).2 h.symm
    · exact hinv.hWx_ch y hy h
  · -- closed processed vertices
    intro x hx hxp hxq
    rcases (hproc' x).mp hx with h | h | hxF
    · exact absurd h hxp
    · exact absurd h hxq
    · by_cases hxp0 : x = F.pPrev
      · exact Or.inl ((hch6 x).mpr (Or.inr (Or.inl (hxp0.trans hpPrev))))
      · by_cases hxq0 : x = F.qPrev
        · exact Or.inl ((hch6 x).mpr (Or.inr (Or.inr (Or.inl (hxq0.trans hqPrev)))))
        · rcases hinv.hproc_ch x hxF hxp0 hxq0 with hc | hfar
          · exact Or.inl ((hch6 x).mpr (Or.inr (Or.inr (Or.inr hc))))
          · exact Or.inr (fun j h1 h2 => hfar j (by omega) h2)

/-- **Last clean column before a corner (`cleanV10_lastCol_open6Compl`), window level.**
`cleanV10Core_lastCol_open6` on `CleanV10Inv` (reserved set `cleanWx`), with the transported
`OwnedBefore` ownership (`p_{m+1}`, `q_{m+1}` are `.deep` left endpoints: `m + 3 ≤ D`). -/
theorem cleanV10_lastCol_open6Compl {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {E m : ℕ} {F : RunFrontier M} {P : List DP10}
    (hinv : CleanV10Inv C nodeGeom r0 rule t E m F) (hP : SoundPool10 F P)
    (hmD : m + 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1))).card = 4)
    (htri0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) m))
    (htri1 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 1)))
    (L4_ge_2 : Bool) :
    ∃ (q_ext_k : ℕ) (F' : Open6Frontier M false),
      q_ext_k ≤ 4 ∧
      (dist (ivQ C (cycShift (numIntervals_pos C) r0 t) m)
        (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)) = 1 → q_ext_k ≤ 3) ∧
      (∀ v, v ∈ F'.proc ↔ v = ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1) ∨
        v = ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1) ∨ v ∈ F.proc) ∧
      F'.pM = ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1) ∧
      F'.qM = some (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)) ∧ F'.sM = none ∧
      (∀ v, v ∈ F'.charged ↔
        F.rCur = some v ∨ v = ivP C (cycShift (numIntervals_pos C) r0 t) m ∨
          v = ivQ C (cycShift (numIntervals_pos C) r0 t) m ∨ v ∈ F.charged) ∧
      Open6Cov C F' (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 1)) ∧
      Open6Compl F' (cleanWx C nodeGeom r0 rule t ∪
        runFutureSet C (cycShift (numIntervals_pos C) r0 t) E m) ∧
      (∀ y ∈ runFutureSet C (cycShift (numIntervals_pos C) r0 t) E (m + 1),
        y ∉ F'.proc ∧ y ∉ F'.charged) ∧
      (∀ y ∈ cleanWx C nodeGeom r0 rule t, y ∉ F'.charged) ∧
      (∀ x ∈ F'.proc, x ≠ ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1) →
        x ≠ ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1) →
        x ∈ F'.charged ∨
          ∀ j, m + 1 ≤ j → j < E → dist x (ivQ C (cycShift (numIntervals_pos C) r0 t) j) ≠ 1) ∧
      SoundPool6 F' (poolExtractRunToOpen6 L4_ge_2 false false false false
        (poolStepCol10 false false false false false false false F.rCur.isSome false false 0
          q_ext_k P)) ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F'.proc := by
  have hT := hg.hT_bound t ht hnm1
  obtain ⟨qe, F', h4, h3, hproc, hpM, hqM, hsM, hch, hcov, hcompl, hfresh, hWx, hpc, hPool⟩ :=
    cleanV10Core_lastCol_open6 C _ hT hinv.core hP hdeg1 htri0 htri1 L4_ge_2
  refine ⟨qe, F', h4, h3, hproc, hpM, hqM, hsM, hch, hcov, hcompl, hfresh, hWx, hpc, hPool, ?_⟩
  intro x hx
  rcases (hproc x).mp hx with h | h | h
  · rw [h]
    exact Or.inr ⟨blockOf rule.la t, Nat.lt_succ_self _, blockOf_lt_length nodeGeom ht, .deep,
      interval_p_leftDeep hg ht hnm1 (by omega)⟩
  · rw [h]
    exact Or.inr ⟨blockOf rule.la t, Nat.lt_succ_self _, blockOf_lt_length nodeGeom ht, .deep,
      interval_q_leftDeep hg ht hnm1 (by omega) htri1⟩
  · exact hinv.hown x h

/-! ## Section 4: The Right Half after a Corner -/

/-- **Re-entry into the clean run after a `mid5` corner (`cleanV10Core_of_mid5`).**
The target `RunFrontier` of a `Mid5CornerStep` without right flank (`has_rR = false`) at the
corner `p_{c+1}` of interval `r` satisfies `CleanV10Core C r E (c + 1) Wx`, given the outputs of
`mid5_corner_compl` (`hcov`, `hcompl`, `hnbs`) and the freshness / separation facts of the
open-left frontier (as produced by `cleanV10Core_lastCol_open6`). -/
theorem cleanV10Core_of_mid5 {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {E c : ℕ} {Wx W : Finset Plane} {F : Open6Frontier M false}
    {has_sL adj_L adj_R s_adj r_adj : Bool} {ext_u5 qR1_ext : Nat}
    (S : Mid5CornerStep F has_sL false adj_L adj_R s_adj r_adj ext_u5 qR1_ext)
    (hcE : c + 3 ≤ E) (hE : E ≤ intLen C r)
    (hpM : F.pM = ivP C r c) (hsM : F.sM = none) (hqM : S.qM_val = ivQ C r c)
    (hSp : S.pC = ivP C r (c + 1)) (hSq : S.qC = ivQ C r (c + 1))
    (hcov : RunFrontierCov C S.nextFrontier (intVert C r (c + 1)))
    (hcompl : RunCompl S.nextFrontier W)
    (hW_sub : ∀ v ∈ W, v ∈ Wx ∪ runFutureSet C r E (c + 1) ∨ v ∈ S.nextFrontier.proc)
    (hnbs : unitNbs M.X (ivP C r (c + 1)) ⊆
      insert (ivP C r (c + 2)) (insert (ivQ C r (c + 1)) S.nextFrontier.charged))
    (hfut : ∀ y ∈ runFutureSet C r E (c + 1), y ∉ F.proc ∧ y ∉ F.charged)
    (hu5_fut : S.u5 ∉ runFutureSet C r E (c + 1))
    (hWx_sep : ∀ y ∈ Wx, (∀ j, j + 2 ≤ E → dist (ivQ C r j) y ≠ 1 ∧ ivQ C r j ≠ y) ∧
      (∀ j, j ≤ E → ivP C r j ≠ y))
    (hWx_ch : ∀ y ∈ Wx, y ∉ F.charged ∧ y ≠ S.u5)
    (hproc_ch : ∀ x ∈ F.proc, x ≠ F.pM → F.qM ≠ some x →
      x ∈ F.charged ∨ ∀ j, c + 1 ≤ j → j < E → dist x (ivQ C r j) ≠ 1) :
    CleanV10Core C r E (c + 1) Wx S.nextFrontier := by
  classical
  have hr1 : S.r1 = none := by
    have h := S.hr1_eq
    cases h1 : S.r1 with
    | none => rfl
    | some u => rw [h1] at h; cases h
  have hqMp : S.qM_val ∈ F.proc := (F.hqM_spec S.qM_val S.hqM_eq).2.2.2
  have hch : ∀ v, v ∈ S.nextFrontier.charged ↔
      v = S.u5 ∨ v = F.pM ∨ v = S.qM_val ∨ v ∈ F.charged := by
    intro v
    show v ∈ insert S.u5 (insert F.pM (insert S.qM_val (insOpt F.sM F.charged))) \
      insOpt S.r1 ∅ ↔ _
    rw [hr1, hsM]
    simp [cb_mem_insOpt]
  have hproc : ∀ v, v ∈ S.nextFrontier.proc ↔ v = S.pC ∨ v = S.qC ∨ v = S.u5 ∨ v ∈ F.proc := by
    intro v
    show v ∈ insert S.pC (insert S.qC (insert S.u5 F.proc)) ↔ _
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
    have hne := cb_fut_ne C r hT hE hy
    refine ⟨fun hp => ?_, fun hc => ?_⟩
    · rcases (hproc y).mp hp with h | h | h | h
      · exact hne.1 (h.trans hSp)
      · exact hne.2 (h.trans hSq)
      · exact hu5_fut (h ▸ hy)
      · exact hyp h
    · rcases (hch y).mp hc with h | h | h | h
      · exact hu5_fut (h ▸ hy)
      · exact hyp (h ▸ F.hpM_mem)
      · exact hyp (h ▸ hqMp)
      · exact hyc h
  · intro y hy hc
    rcases (hch y).mp hc with h | h | h | h
    · exact (hWx_ch y hy).2 h
    · exact (hWx_sep y hy).2 c (by omega) (by rw [← hpM]; exact h.symm)
    · exact ((hWx_sep y hy).1 c (by omega)).2 (by rw [← hqM]; exact h.symm)
    · exact (hWx_ch y hy).1 h
  · intro x hx hxp hxq
    rcases (hproc x).mp hx with h | h | h | h
    · exact absurd h hxp
    · exact absurd h hxq
    · exact Or.inl ((hch x).mpr (Or.inl h))
    · by_cases hxpM : x = F.pM
      · exact Or.inl ((hch x).mpr (Or.inr (Or.inl hxpM)))
      · by_cases hxqM : F.qM = some x
        · exact Or.inl ((hch x).mpr (Or.inr (Or.inr (Or.inl
            (Option.some.inj (hxqM.symm.trans S.hqM_eq))))))
        · rcases hproc_ch x h hxpM hxqM with hc | hfar
          · exact Or.inl ((hch x).mpr (Or.inr (Or.inr (Or.inr hc))))
          · exact Or.inr hfar

/-- **Clean tail + exit to a standard junction from ANY column (`cleanV10_tail_extract_std`).**
From `CleanV10Inv … D m F1` at an arbitrary column `m` (e.g. the corner column after
`cleanV10Core_of_mid5`): the remaining `D - 2 - m` conservative columns (`cleanV10_run`) and
`cleanV10_extract_std`, restoring `WinInv2 … em_out (t + 1) (.std F')` (`em_out ≠ 2`). -/
theorem cleanV10_tail_extract_std {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {m : ℕ} {F1 : RunFrontier M} {P1 : List DP10}
    (hinv1 : CleanV10Inv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) m F1)
    (hP1 : SoundPool10 F1 P1)
    (hdeg : ∀ j, m + 1 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4)
    (htri : ∀ j, m ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (M_ge_2 st3 : Bool) {em_out : Nat} (hem2 : em_out ≠ 2) :
    ∃ (qs : List ℕ) (F' : Frontier M),
      qs.length + m + 2 = intLen C (cycShift (numIntervals_pos C) r0 t) ∧ (∀ q ∈ qs, q ≤ 3) ∧
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F') ∧
      SoundJuncPool (.std F')
        (.std (poolExtractRunToFrontier M_ge_2 false false
          (F1.rCur.isSome && decide (qs.length = 0)) false st3 false 0
          (poolV10Cols F1.rCur.isSome qs P1))) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') := by
  classical
  have hD : m + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) := hinv1.core.hm_end
  obtain ⟨qs, F2, hlen, hqs, hr2, hinv2, hP2⟩ :=
    cleanV10_run hg ht hnm1 (intLen C (cycShift (numIntervals_pos C) r0 t) - 2 - m) hinv1 hP1
      (by omega) (fun j h1 h2 => hdeg j h1 (by omega)) (fun j h1 h2 => htri j h1 (by omega))
  obtain ⟨F', hJ, hPool, hW⟩ :=
    cleanV10_extract_std hg hcf ht hnm1 hinv2 hP2 (by omega) rfl
      (hdeg _ (by omega) (by omega)) (htri _ (by omega) (by omega))
      (htri _ (by omega) (by omega))
      none false (fun sm h => by cases h) M_ge_2 st3 hem2 (fun _ => Or.inl rfl)
  have e : F2.rCur.isSome = (F1.rCur.isSome && decide (qs.length = 0)) := by rw [hr2, hlen]
  rw [e] at hPool
  exact ⟨qs, F', by omega, hqs, hJ, hPool, hW⟩

/-- **Clean tail + exit into an `M1` junction from ANY column (`cleanV10_tail_extract_m1In`).** -/
theorem cleanV10_tail_extract_m1In {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht1 : t + 1 < rule.nodes.length)
    (hm1_next : (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true)
    {m : ℕ} {F1 : RunFrontier M} {P1 : List DP10}
    (hinv1 : CleanV10Inv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) m F1)
    (hP1 : SoundPool10 F1 P1)
    (hdeg : ∀ j, m + 1 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4)
    (htri : ∀ j, m ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (M_ge_2 : Bool) :
    ∃ (qs : List ℕ) (Fmi' : M1InFrontier M),
      qs.length + m + 2 = intLen C (cycShift (numIntervals_pos C) r0 t) ∧ (∀ q ∈ qs, q ≤ 3) ∧
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In Fmi') ∧
      SoundJuncPool (.m1In Fmi')
        (.std (poolExtractRunToM1In M_ge_2 false false
          (F1.rCur.isSome && decide (qs.length = 0)) false true
          (poolV10Cols F1.rCur.isSome qs P1))) ∧
      WinInv2 C nodeGeom r0 rule 2 (t + 1) (.m1In Fmi') := by
  classical
  have hD : m + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) := hinv1.core.hm_end
  obtain ⟨qs, F2, hlen, hqs, hr2, hinv2, hP2⟩ :=
    cleanV10_run hg ht hnm1 (intLen C (cycShift (numIntervals_pos C) r0 t) - 2 - m) hinv1 hP1
      (by omega) (fun j h1 h2 => hdeg j h1 (by omega)) (fun j h1 h2 => htri j h1 (by omega))
  obtain ⟨F', hJ, hPool, hW⟩ :=
    cleanV10_extract_m1In hg ht hnm1 ht1 hm1_next hinv2 hP2 (by omega) rfl
      (hdeg _ (by omega) (by omega)) (htri _ (by omega) (by omega))
      (htri _ (by omega) (by omega)) M_ge_2
  have e : F2.rCur.isSome = (F1.rCur.isSome && decide (qs.length = 0)) := by rw [hr2, hlen]
  rw [e] at hPool
  exact ⟨qs, F', by omega, hqs, hJ, hPool, hW⟩

/-- Target membership of the `hknown` obligation of `mid5_corner_compl` (no flanks). -/
private lemma cb_known_mem {u5 pM qL pC qC v : Plane} {sM : Option Plane} {ch : Finset Plane}
    (h : v = u5 ∨ v = pM ∨ v = qL ∨ v ∈ ch ∨ v = pC ∨ v = qC) :
    v ∈ insert u5 (insert pM (insert qL (insOpt sM ch))) ∪
      insert pC (insert qC (insOpt (none : Option Plane) ∅)) := by
  classical
  simp only [Finset.mem_union, Finset.mem_insert, cb_mem_insOpt]
  tauto

/-- **`m5i` corner bridge (`m5i_corner_cleanV10`), window level.**
From the clean invariant at column `m` to the clean invariant at the corner column `m + 2`, across
the degree-4 vertex `p_{m+1}` and the degree-5 tri-tri corner `p_{m+2}` with fifth neighbor `u_5`:
`cleanV10_lastCol_open6Compl` → un-charging `u_5` (`open6Uncharge`) → `mid5_corner_compl`
(no flanks: `has_sL = has_rR = s_adj = r_adj = false`) → `cleanV10Core_of_mid5`.

The corner geometry is an explicit input: the neighbor set of `p_{m+2}`, the adjacency flags
`adj_L`, `adj_R` of `u_5` to `q_{m+1}`, `q_{m+2}`, `q_{m+1} ≁ q_{m+2}`, and the separation of
`u_5` from the processed set (`hu5_proc`, `hu5_old`), the reserved successor vertex (`hu5_Wx`) and
the right part of the strip (`hu5_pR`, `hu5_qR`). -/
theorem m5i_corner_cleanV10 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {E m : ℕ} {F : RunFrontier M} {P : List DP10}
    (hinv : CleanV10Inv C nodeGeom r0 rule t E m F) (hP : SoundPool10 F P)
    (hmE : m + 4 ≤ E)
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1))).card = 4)
    (hdeg_c : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 2))).card = 5)
    (htri0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) m))
    (htri1 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 1)))
    (htri2 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 2)))
    (u5 : Plane) {adj_L adj_R : Bool}
    (hu5_nbs : unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 2)) =
      {ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1), ivP C (cycShift (numIntervals_pos C) r0 t) (m + 3), ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1), ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2), u5})
    (hu5_ne : u5 ≠ ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1) ∧ u5 ≠ ivP C (cycShift (numIntervals_pos C) r0 t) (m + 2) ∧ u5 ≠ ivP C (cycShift (numIntervals_pos C) r0 t) (m + 3) ∧
      u5 ≠ ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1) ∧ u5 ≠ ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2))
    (hu5_not_pL : dist u5 (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1)) ≠ 1)
    (hu5_not_pR : dist u5 (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 3)) ≠ 1)
    (hu5_adjL : dist u5 (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)) = 1 ↔ adj_L = true)
    (hu5_adjR : dist u5 (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2)) = 1 ↔ adj_R = true)
    (hqq : dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)) (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2)) ≠ 1)
    (hu5_proc : u5 ∉ F.proc)
    (hu5_old : ∀ x ∈ F.proc, dist x u5 ≠ 1)
    (hu5_Wx : ∀ y ∈ cleanWx C nodeGeom r0 rule t, y ≠ u5 ∧ dist u5 y ≠ 1)
    (hu5_pR : ∀ j, m + 4 ≤ j → j ≤ E → dist u5 (ivP C (cycShift (numIntervals_pos C) r0 t) j) ≠ 1)
    (hu5_qR : ∀ j, m + 3 ≤ j → j < E → dist u5 (ivQ C (cycShift (numIntervals_pos C) r0 t) j) ≠ 1)
    (L4_ge_2 : Bool) :
    ∃ (q_ext_k qR1_ext : ℕ) (F1 : RunFrontier M),
      q_ext_k ≤ 4 ∧
      (dist (ivQ C (cycShift (numIntervals_pos C) r0 t) m) (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)) = 1 → q_ext_k ≤ 3) ∧
      qR1_ext ≤ 4 ∧ F1.rCur = none ∧
      CleanV10Inv C nodeGeom r0 rule t E (m + 2) F1 ∧
      SoundPool10 F1
        (poolBridgeMid5ToRun false false adj_L adj_R false false
          ((if adj_L && adj_R then 5 else 4) - (if adj_L then 1 else 0) -
            (if adj_R then 1 else 0) - (if false then 1 else 0) - (if false then 1 else 0))
          qR1_ext
          (poolExtractRunToOpen6 L4_ge_2 false false false false
            (poolStepCol10 false false false false false false false F.rCur.isSome false false 0
              q_ext_k P))) := by
  classical
  have hT := hg.hT_bound t ht hnm1
  have hE : E ≤ intLen C (cycShift (numIntervals_pos C) r0 t) := hinv.core.hend
  obtain ⟨qe, F', hqe4, hqe3, hproc, hpM, hqM, hsM, hch, hcov, hcompl, hfresh, hWx, hpc, hPool,
      hown⟩ :=
    cleanV10_lastCol_open6Compl hg ht hnm1 hinv hP (by omega) hdeg1 htri0 htri1 L4_ge_2
  have hd5 : dist (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 2)) u5 = 1 := by
    have h : u5 ∈ unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 2)) := by rw [hu5_nbs]; simp
    exact (Finset.mem_filter.mp h).2
  have hPm : ivP C (cycShift (numIntervals_pos C) r0 t) m ∈ F.proc := by
    have h := F.hp_mem; rw [hinv.core.hpPrev] at h; exact h
  have hu5_ne_pm : ivP C (cycShift (numIntervals_pos C) r0 t) m ≠ u5 := fun h => hu5_proc (h ▸ hPm)
  have hnbK : unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1)) =
      {ivP C (cycShift (numIntervals_pos C) r0 t) m, ivP C (cycShift (numIntervals_pos C) r0 t) (m + 2), ivQ C (cycShift (numIntervals_pos C) r0 t) m, ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)} := by
    have h := (deg4_tri_tri_unitNbs C (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 1)) hdeg1
      (by rw [prev_intVert_succ]; exact htri0) htri1).2.2.2.2.2.2.2
    rw [prev_intVert_succ, next_intVert] at h
    exact h
  have hu5_F' : u5 ∉ F'.proc := fun h => by
    rcases (hproc u5).mp h with h | h | h
    · exact hu5_ne.1 h
    · exact hu5_ne.2.2.2.1 h
    · exact hu5_proc h
  have hF2ch : ∀ v, v ∈ (open6Uncharge F' {u5}).charged ↔ v ∈ F'.charged ∧ v ≠ u5 := fun v => by
    rw [mem_open6Uncharge_charged, Finset.mem_singleton]
  have hsMnone : ∀ u, (open6Uncharge F' {u5}).sM = some u → False := fun u hu => by
    have h' : F'.sM = some u := hu
    rw [hsM] at h'; cases h'
  have hPCfut : ivP C (cycShift (numIntervals_pos C) r0 t) (m + 2) ∈ runFutureSet C (cycShift (numIntervals_pos C) r0 t) E (m + 1) :=
    ivP_mem_runFutureSet C (cycShift (numIntervals_pos C) r0 t) (by omega) (by omega)
  have hPNfut : ivP C (cycShift (numIntervals_pos C) r0 t) (m + 3) ∈ runFutureSet C (cycShift (numIntervals_pos C) r0 t) E (m + 1) :=
    ivP_mem_runFutureSet C (cycShift (numIntervals_pos C) r0 t) (by omega) (by omega)
  have hQCfut : ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2) ∈ runFutureSet C (cycShift (numIntervals_pos C) r0 t) E (m + 1) :=
    ivQ_mem_runFutureSet C (cycShift (numIntervals_pos C) r0 t) (by omega) (by omega) htri2
  have hPC := hfresh _ hPCfut
  have hPN := hfresh _ hPNfut
  have hQC := hfresh _ hQCfut
  have hQCne := cb_fut_ne C (cycShift (numIntervals_pos C) r0 t) hT hE hQCfut
  have hQCX : ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2) ∈ M.X := ivQ_mem_X C (cycShift (numIntervals_pos C) r0 t) htri2
  -- no processed vertex is adjacent to the corner apex `q_{m+2}`
  have hqC_no_proc : ∀ x ∈ F'.proc, dist x (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2)) ≠ 1 := by
    intro x hx hd
    by_cases hxp : x = ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1)
    · rw [hxp] at hd
      exact (interval_p_q_dist_gt_one_right C (cycShift (numIntervals_pos C) r0 t) hT (j₁ := m + 1) (j₂ := m + 2) (by omega)
        (by omega)).2.1 hd
    by_cases hxq : x = ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)
    · rw [hxq] at hd; exact hqq hd
    have hv : ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2) ∈ unitNbs M.X x := Finset.mem_filter.mpr ⟨hQCX, hd⟩
    rcases Finset.mem_union.mp (hcov.hcov_inner x hx (by rw [hpM]; exact hxp)
        (by rw [hqM]; exact fun h => hxq (Option.some.inj h).symm) hv) with hc | hdf
    · exact hQC.2 hc
    · rcases (cb_mem_open6Deferred F' _).mp hdf with h | h | h
      · exact hQCne.1 (h.trans hpM)
      · rw [hqM] at h; exact hQCne.2 (Option.some.inj h).symm
      · rw [hsM] at h; cases h
  -- external count of the corner apex `q_{m+2}`
  have hqR4 : (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2)) ∩
      ((open6Uncharge F' {u5}).charged \ insOpt (none : Option Plane) ∅)).card ≤ 4 := by
    have hA : ivP C (cycShift (numIntervals_pos C) r0 t) (m + 2) ∈ unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2)) :=
      Finset.mem_filter.mpr ⟨C.mem_X _, by rw [dist_comm]; exact (ivQ_dists C (cycShift (numIntervals_pos C) r0 t) (m + 2)).1⟩
    have hB : ivP C (cycShift (numIntervals_pos C) r0 t) (m + 3) ∈ unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2)) :=
      Finset.mem_filter.mpr ⟨C.mem_X _, by rw [dist_comm]; exact (ivQ_dists C (cycShift (numIntervals_pos C) r0 t) (m + 2)).2⟩
    have hAB : ivP C (cycShift (numIntervals_pos C) r0 t) (m + 2) ≠ ivP C (cycShift (numIntervals_pos C) r0 t) (m + 3) := by
      have h := C.poly.v_ne_next (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 2))
      rw [next_intVert] at h
      exact h
    have h6 : (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2))).card ≤ 6 := M.deg_le_six hQCX
    have hab : ({ivP C (cycShift (numIntervals_pos C) r0 t) (m + 2), ivP C (cycShift (numIntervals_pos C) r0 t) (m + 3)} : Finset Plane) ⊆
        unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2)) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hA
      · exact hB
    have hsub : unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2)) ∩
        ((open6Uncharge F' {u5}).charged \ insOpt (none : Option Plane) ∅) ⊆
        unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2)) \ {ivP C (cycShift (numIntervals_pos C) r0 t) (m + 2), ivP C (cycShift (numIntervals_pos C) r0 t) (m + 3)} := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
      have hxc : x ∈ F'.charged := ((hF2ch x).mp (Finset.mem_sdiff.mp hx2).1).1
      refine Finset.mem_sdiff.mpr ⟨hx1, fun hx' => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
      rcases hx' with rfl | rfl
      · exact hPC.2 hxc
      · exact hPN.2 hxc
    have hc := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset hab, Finset.card_pair hAB] at hc
    omega
  have hcov2 : Open6Cov C (open6Uncharge F' {u5}) (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 1)) := by
    refine open6Cov_uncharge {u5} hcov ?_ ?_
    · rw [prev_intVert_succ, Finset.mem_singleton]
      exact hu5_ne_pm
    · intro x hx hxp hxq u hu
      rw [Finset.mem_singleton] at hu
      rw [hu]
      rcases (hproc x).mp hx with h | h | h
      · exact absurd (h.trans hpM.symm) hxp
      · exact absurd (by rw [hqM, h]) hxq
      · exact hu5_old x h
  have hown2 : OwnedBefore C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1))
      (open6Uncharge F' {u5}).proc := by
    rw [blockOf_succ]; exact hown
  have hu5_only : ∀ x ∈ F'.proc, dist x u5 = 1 → adj_L = true ∧ x = ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1) := by
    intro x hx hd
    rcases (hproc x).mp hx with h | h | h
    · rw [h, dist_comm] at hd; exact absurd hd hu5_not_pL
    · refine ⟨hu5_adjL.mp ?_, h⟩
      rw [h, dist_comm] at hd; exact hd
    · exact absurd hd (hu5_old x h)
  have hknown : ∀ x v, (x = ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1) ∨ x = ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1) ∨ x = u5) →
      v ∈ unitNbs M.X x →
      (v ∈ (cleanWx C nodeGeom r0 rule t ∪ runFutureSet C (cycShift (numIntervals_pos C) r0 t) E m) ∪ {u5} ∨ v ∈ F'.proc) →
      v = u5 ∨ v = F'.pM ∨ v = ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1) ∨ v ∈ (open6Uncharge F' {u5}).charged ∨
        v = ivP C (cycShift (numIntervals_pos C) r0 t) (m + 2) ∨ v = ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2) := by
    intro x v hx hv hvW
    have hvd : dist x v = 1 := (Finset.mem_filter.mp hv).2
    by_cases hvu : v = u5
    · exact Or.inl hvu
    have hchg : v ∈ F'.charged → v ∈ (open6Uncharge F' {u5}).charged :=
      fun h => (hF2ch v).mpr ⟨h, hvu⟩
    rcases hx with hx | hx | hx
    · rw [hx, hnbK] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with h | h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl (hchg ((hch v).mpr (Or.inr (Or.inl h)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl
          (hchg ((hch v).mpr (Or.inr (Or.inr (Or.inl h))))))))
      · exact Or.inr (Or.inr (Or.inl h))
    · rw [hx] at hvd
      by_cases hvp : v = ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1)
      · exact Or.inr (Or.inl (hvp.trans hpM.symm))
      by_cases hvq : v = ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)
      · exact Or.inr (Or.inr (Or.inl hvq))
      have hold : v ∈ F.proc → v ∈ (open6Uncharge F' {u5}).charged := fun hvP => by
        have hvP' : v ∈ F'.proc := (hproc v).mpr (Or.inr (Or.inr hvP))
        rcases hpc v hvP' hvp hvq with hc | hfar
        · exact hchg hc
        · exact absurd (by rw [dist_comm]; exact hvd) (hfar (m + 1) le_rfl (by omega))
      rcases hvW with hW | hW
      · rcases Finset.mem_union.mp hW with hW | hW
        · rcases Finset.mem_union.mp hW with hW | hW
          · exact absurd hvd ((hinv.core.hWx_sep v hW).1 (m + 1) (by omega)).1
          · obtain ⟨-, hj | hj⟩ := (mem_runFutureSet_iff C (cycShift (numIntervals_pos C) r0 t) E m).mp hW
            · obtain ⟨j, hj1, hjE, rfl⟩ := hj
              by_cases h2 : j = m + 2
              · subst h2; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
              · have h1 : j ≠ m + 1 := fun h => hvp (by rw [h])
                exact absurd hvd (interval_p_q_dist_gt_one_left C (cycShift (numIntervals_pos C) r0 t) hT (j₁ := m + 1) (j₂ := j)
                  (by omega) (by omega)).2.1
            · obtain ⟨j, hj1, hjE, rfl⟩ := hj
              by_cases h2 : j = m + 2
              · subst h2; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
              · have h1 : j ≠ m + 1 := fun h => hvq (by rw [h])
                exact absurd hvd (interval_q_q_dist_gt_one C (cycShift (numIntervals_pos C) r0 t) hT (j₁ := m + 1) (j₂ := j)
                  (by omega) (by omega)).2.1
        · exact absurd (Finset.mem_singleton.mp hW) hvu
      · rcases (hproc v).mp hW with h | h | h
        · exact absurd h hvp
        · exact absurd h hvq
        · exact Or.inr (Or.inr (Or.inr (Or.inl (hold h))))
    · rw [hx] at hvd
      rcases hvW with hW | hW
      · rcases Finset.mem_union.mp hW with hW | hW
        · rcases Finset.mem_union.mp hW with hW | hW
          · exact absurd hvd (hu5_Wx v hW).2
          · obtain ⟨-, hj | hj⟩ := (mem_runFutureSet_iff C (cycShift (numIntervals_pos C) r0 t) E m).mp hW
            · obtain ⟨j, hj1, hjE, rfl⟩ := hj
              by_cases h1 : j = m + 1
              · subst h1; exact absurd hvd hu5_not_pL
              by_cases h2 : j = m + 2
              · subst h2; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
              by_cases h3 : j = m + 3
              · subst h3; exact absurd hvd hu5_not_pR
              exact absurd hvd (hu5_pR j (by omega) hjE)
            · obtain ⟨j, hj1, hjE, rfl⟩ := hj
              by_cases h1 : j = m + 1
              · subst h1; exact Or.inr (Or.inr (Or.inl rfl))
              by_cases h2 : j = m + 2
              · subst h2; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
              exact absurd hvd (hu5_qR j (by omega) hjE)
        · exact absurd (Finset.mem_singleton.mp hW) hvu
      · rcases (hproc v).mp hW with h | h | h
        · rw [h] at hvd; exact absurd hvd hu5_not_pL
        · exact Or.inr (Or.inr (Or.inl h))
        · exact absurd (by rw [dist_comm]; exact hvd) (hu5_old v h)
  obtain ⟨S, hSp, hSq, hSu, hcovR, hcomplR, hownR, -, hnbsR, hPoolR⟩ :=
    mid5_corner_compl hg ht hnm1 (c := m + 1) (by omega)
      (i := intVert C (cycShift (numIntervals_pos C) r0 t) (m + 1)) (i1 := intVert C (cycShift (numIntervals_pos C) r0 t) (m + 2)) (i2 := intVert C (cycShift (numIntervals_pos C) r0 t) (m + 3))
      rfl (next_intVert C (cycShift (numIntervals_pos C) r0 t) (m + 1)) (next_intVert C (cycShift (numIntervals_pos C) r0 t) (m + 2))
      (F := open6Uncharge F' {u5}) (has_sL := false) (has_rR := false) (adj_L := adj_L)
      (adj_R := adj_R) (s_adj := false) (r_adj := false)
      (W := (cleanWx C nodeGeom r0 rule t ∪ runFutureSet C (cycShift (numIntervals_pos C) r0 t) E m) ∪ {u5})
      hcov2 (open6Compl_uncharge {u5} hcompl) hown2 (soundPool6_uncharge {u5} hPool)
      hqM (congrArg Option.isSome hsM)
      hdeg_c htri1 htri2 u5 hu5_nbs hu5_ne hu5_not_pL hu5_not_pR
      none rfl
      ⟨hPC.1, fun h => hPC.2 ((hF2ch _).mp h).1, fun u hu => (hsMnone u hu).elim⟩
      ⟨hPN.1, fun h => hPN.2 ((hF2ch _).mp h).1⟩
      ⟨hu5_F', fun h => ((hF2ch _).mp h).2 rfl, fun u hu => (hsMnone u hu).elim⟩
      ⟨hQC.1, fun h => hQC.2 ((hF2ch _).mp h).1, fun u hu => (hsMnone u hu).elim⟩
      (fun u hu => (hsMnone u hu).elim)
      hu5_only hu5_adjL hu5_adjR
      (fun u hu => (hsMnone u hu).elim)
      (fun h => by cases h)
      (fun h => by cases h)
      hqC_no_proc (le_refl _)
      (fun u hu => (hsMnone u hu).elim)
      (fun r hr => by cases hr)
      (fun s r hs => (hsMnone s hs).elim)
      (fun x hx v hv hvW =>
        cb_known_mem (hknown x v (hx.imp_left fun h => h.trans hpM) hv hvW))
  have hr1 : S.r1 = none := by
    have h := S.hr1_eq
    cases h1 : S.r1 with
    | none => rfl
    | some u => rw [h1] at h; cases h
  have hprocS : ∀ w, (w = S.pC ∨ w = S.qC ∨ w = S.u5 ∨ w ∈ F'.proc) →
      w ∈ S.nextFrontier.proc := by
    intro w hw
    show w ∈ insert S.pC (insert S.qC (insert S.u5 (open6Uncharge F' {u5}).proc))
    simp only [Finset.mem_insert]
    exact hw
  have hcore : CleanV10Core C (cycShift (numIntervals_pos C) r0 t) E (m + 2) (cleanWx C nodeGeom r0 rule t) S.nextFrontier := by
    refine cleanV10Core_of_mid5 C (cycShift (numIntervals_pos C) r0 t) hT S (c := m + 1)
      (W := (cleanWx C nodeGeom r0 rule t ∪ runFutureSet C (cycShift (numIntervals_pos C) r0 t) E m) ∪ {u5}) (by omega) hE hpM hsM
      (Option.some.inj (S.hqM_eq.symm.trans hqM)) hSp hSq hcovR hcomplR ?_ hnbsR ?_ ?_
      hinv.core.hWx_sep ?_ ?_
    · intro v hv
      rcases Finset.mem_union.mp hv with hv | hv
      · rcases Finset.mem_union.mp hv with hv | hv
        · exact Or.inl (Finset.mem_union_left _ hv)
        · obtain ⟨hvX, hj | hj⟩ := (mem_runFutureSet_iff C (cycShift (numIntervals_pos C) r0 t) E m).mp hv
          · obtain ⟨j, hj1, hjE, rfl⟩ := hj
            by_cases h1 : j = m + 1
            · subst h1
              exact Or.inr (hprocS _ (Or.inr (Or.inr (Or.inr ((hproc _).mpr (Or.inl rfl))))))
            by_cases h2 : j = m + 2
            · subst h2; exact Or.inr (hprocS _ (Or.inl hSp.symm))
            exact Or.inl (Finset.mem_union_right _
              (ivP_mem_runFutureSet C (cycShift (numIntervals_pos C) r0 t) (by omega) hjE))
          · obtain ⟨j, hj1, hjE, rfl⟩ := hj
            by_cases h1 : j = m + 1
            · subst h1
              exact Or.inr (hprocS _ (Or.inr (Or.inr (Or.inr
                ((hproc _).mpr (Or.inr (Or.inl rfl)))))))
            by_cases h2 : j = m + 2
            · subst h2; exact Or.inr (hprocS _ (Or.inr (Or.inl hSq.symm)))
            exact Or.inl (Finset.mem_union_right _
              ((mem_runFutureSet_iff C (cycShift (numIntervals_pos C) r0 t) E (m + 2)).mpr
                ⟨hvX, Or.inr ⟨j, by omega, hjE, rfl⟩⟩))
      · rw [Finset.mem_singleton] at hv
        exact Or.inr (hprocS _ (Or.inr (Or.inr (Or.inl (hv.trans hSu.symm)))))
    · intro y hy
      have h := hfresh y (runFutureSet_anti C (cycShift (numIntervals_pos C) r0 t) E (by omega) hy)
      exact ⟨h.1, fun hc => h.2 ((hF2ch y).mp hc).1⟩
    · rw [hSu]
      intro hy
      obtain ⟨-, hj | hj⟩ := (mem_runFutureSet_iff C (cycShift (numIntervals_pos C) r0 t) E (m + 2)).mp hy
      · obtain ⟨j, hj1, hjE, h⟩ := hj
        by_cases h3 : j = m + 3
        · subst h3; exact hu5_ne.2.2.1 h
        · have hd : dist (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 2)) (ivP C (cycShift (numIntervals_pos C) r0 t) j) = 1 := by rw [← h]; exact hd5
          exact (interval_p_p_dist_gt_one C (cycShift (numIntervals_pos C) r0 t) (j₁ := m + 2) (j₂ := j) (by omega)
            (by omega)).2.1 hd
      · obtain ⟨j, hj1, hjE, h⟩ := hj
        have hd : dist (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 2)) (ivQ C (cycShift (numIntervals_pos C) r0 t) j) = 1 := by rw [← h]; exact hd5
        exact (interval_p_q_dist_gt_one_right C (cycShift (numIntervals_pos C) r0 t) hT (j₁ := m + 2) (j₂ := j) (by omega)
          (by omega)).2.1 hd
    · intro y hy
      exact ⟨fun hc => hWx y hy ((hF2ch y).mp hc).1, by rw [hSu]; exact (hu5_Wx y hy).1⟩
    · intro x hx hxp hxq
      have hxp' : x ≠ ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1) := fun h => hxp (h.trans hpM.symm)
      have hxq' : x ≠ ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1) := fun h => hxq (by rw [h]; exact hqM)
      rcases hpc x hx hxp' hxq' with hc | hfar
      · exact Or.inl ((hF2ch x).mpr ⟨hc, fun h => hu5_F' (by rw [← h]; exact hx)⟩)
      · exact Or.inr fun j hj hjE => hfar j (by omega) hjE
  refine ⟨qe, _, S.nextFrontier, hqe4, hqe3, hqR4, hr1, ⟨hcore, ?_⟩, hPoolR⟩
  have h := hownR
  rw [blockOf_succ] at h
  exact h


/-- **Corner geometry of an `m5i` interval (`M5iCornerGeom`).** Interval `t` of length
`D ≥ k + 5`, all edges triangular, all interior degrees `4` except the degree-5 corner `p_{k+3}`
with fifth neighbor `u_5`. Besides the shape (`hkD`, `hdeg`, `hdeg_c`, `htri`, `hu5_nbs`) this
records exactly the geometric inputs consumed by the corner transition:
* `adj_L`, `adj_R`: adjacency of `u_5` to the apexes `q_{k+2}`, `q_{k+3}`;
* `hqq`: the two apexes at the corner are not adjacent;
* `hu5_far`: `u_5` is neither processed nor adjacent to a processed vertex when the clean run
  reaches column `k + 1`;
* `hu5_Wx`, `hu5_pR`, `hu5_qR`: `u_5` is separated from the reserved successor vertex and from
  the right part of the strip. -/
structure M5iCornerGeom {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (nodeGeom : Nat → GeomBlockSpec) (r0 : Fin (numIntervals C)) (rule : RuleSpec)
    (t k : ℕ) (u5 : Plane) (adj_L adj_R : Bool) : Prop where
  hkD : k + 5 ≤ intLen C (cycShift (numIntervals_pos C) r0 t)
  hdeg : ∀ j, 1 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) → j ≠ k + 3 → (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4
  hdeg_c : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (k + 3))).card = 5
  htri : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j)
  hu5_nbs : unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (k + 3)) =
    {ivP C (cycShift (numIntervals_pos C) r0 t) (k + 2), ivP C (cycShift (numIntervals_pos C) r0 t) (k + 4), ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 2), ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 3), u5}
  hu5_ne : u5 ≠ ivP C (cycShift (numIntervals_pos C) r0 t) (k + 2) ∧ u5 ≠ ivP C (cycShift (numIntervals_pos C) r0 t) (k + 3) ∧ u5 ≠ ivP C (cycShift (numIntervals_pos C) r0 t) (k + 4) ∧
    u5 ≠ ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 2) ∧ u5 ≠ ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 3)
  hu5_not_pL : dist u5 (ivP C (cycShift (numIntervals_pos C) r0 t) (k + 2)) ≠ 1
  hu5_not_pR : dist u5 (ivP C (cycShift (numIntervals_pos C) r0 t) (k + 4)) ≠ 1
  hu5_adjL : dist u5 (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 2)) = 1 ↔ adj_L = true
  hu5_adjR : dist u5 (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 3)) = 1 ↔ adj_R = true
  hqq : dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 2)) (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 3)) ≠ 1
  hu5_far : ∀ F : RunFrontier M, CleanV10Inv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) (k + 1) F →
    u5 ∉ F.proc ∧ ∀ x ∈ F.proc, dist x u5 ≠ 1
  hu5_Wx : ∀ y ∈ cleanWx C nodeGeom r0 rule t, y ≠ u5 ∧ dist u5 y ≠ 1
  hu5_pR : ∀ j, k + 5 ≤ j → j ≤ intLen C (cycShift (numIntervals_pos C) r0 t) → dist u5 (ivP C (cycShift (numIntervals_pos C) r0 t) j) ≠ 1
  hu5_qR : ∀ j, k + 4 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) → dist u5 (ivQ C (cycShift (numIntervals_pos C) r0 t) j) ≠ 1

/-- `DP10` pool after the `qsL.length` left clean columns (`poolV10Cols`), the last pre-corner
column (`q_ext_k`), the open-left extraction and the flank-free `mid5` corner bridge. -/
def poolM5iCorner (L4_ge_2 adj_L adj_R l1 : Bool) (qsL : List ℕ) (q_ext_k qR1_ext : ℕ)
    (P1 : List DP10) : List DP10 :=
  poolBridgeMid5ToRun false false adj_L adj_R false false
    ((if adj_L && adj_R then 5 else 4) - (if adj_L then 1 else 0) -
      (if adj_R then 1 else 0) - (if false then 1 else 0) - (if false then 1 else 0))
    qR1_ext
    (poolExtractRunToOpen6 L4_ge_2 false false false false
      (poolStepCol10 false false false false false false false
        (l1 && decide (qsL.length = 0)) false false 0 q_ext_k (poolV10Cols l1 qsL P1)))

/-- **`m5i` left half + corner (`m5i_cols_corner`).** From the first clean column to the corner
column `k + 3`: `k` conservative columns (`cleanV10_run`) and `m5i_corner_cleanV10`. -/
theorem m5i_cols_corner {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {k : ℕ} {u5 : Plane} {adj_L adj_R : Bool}
    (hc : M5iCornerGeom C nodeGeom r0 rule t k u5 adj_L adj_R)
    {F1 : RunFrontier M} {P1 : List DP10}
    (hinv1 : CleanV10Inv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 1 F1) (hP1 : SoundPool10 F1 P1)
    (L4_ge_2 : Bool) :
    ∃ (qsL : List ℕ) (q_ext_k qR1_ext : ℕ) (Fc : RunFrontier M),
      qsL.length = k ∧ (∀ q ∈ qsL, q ≤ 3) ∧ q_ext_k ≤ 4 ∧
      (dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 1)) (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 2)) = 1 → q_ext_k ≤ 3) ∧ qR1_ext ≤ 4 ∧
      Fc.rCur = none ∧
      CleanV10Inv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) (k + 3) Fc ∧
      SoundPool10 Fc
        (poolM5iCorner L4_ge_2 adj_L adj_R F1.rCur.isSome qsL q_ext_k qR1_ext P1) := by
  classical
  have hD := hc.hkD
  obtain ⟨qs, F2, hlen, hqs, hr2, hinv2, hP2⟩ :=
    cleanV10_run hg ht hnm1 k hinv1 hP1 (by omega)
      (fun j h1 h2 => hc.hdeg j (by omega) (by omega) (by omega))
      (fun j h1 h2 => hc.htri j (by omega))
  have e1 : 1 + k = k + 1 := by omega
  rw [e1] at hinv2
  obtain ⟨hu5p, hu5o⟩ := hc.hu5_far F2 hinv2
  obtain ⟨qe, qR, Fc, h4, h3, hR4, hrc, hinvc, hPc⟩ :=
    m5i_corner_cleanV10 hg ht hnm1 (m := k + 1) hinv2 hP2 (by omega)
      (hc.hdeg (k + 2) (by omega) (by omega) (by omega)) hc.hdeg_c
      (hc.htri _ (by omega)) (hc.htri _ (by omega)) (hc.htri _ (by omega))
      u5 hc.hu5_nbs hc.hu5_ne hc.hu5_not_pL hc.hu5_not_pR hc.hu5_adjL hc.hu5_adjR hc.hqq
      hu5p hu5o hc.hu5_Wx (fun j h1 h2 => hc.hu5_pR j (by omega) h2)
      (fun j h1 h2 => hc.hu5_qR j (by omega) h2) L4_ge_2
  have e : F2.rCur.isSome = (F1.rCur.isSome && decide (qs.length = 0)) := by rw [hr2, hlen]
  rw [e] at hPc
  exact ⟨qs, qe, qR, Fc, hlen, hqs, h4, h3, hR4, hrc, hinvc, hPc⟩

/-- **`m5i` columns + exit to a standard junction (`m5i_cols_extract_std`).** -/
theorem m5i_cols_extract_std {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {k : ℕ} {u5 : Plane} {adj_L adj_R : Bool}
    (hc : M5iCornerGeom C nodeGeom r0 rule t k u5 adj_L adj_R)
    {F1 : RunFrontier M} {P1 : List DP10}
    (hinv1 : CleanV10Inv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 1 F1) (hP1 : SoundPool10 F1 P1)
    (L4_ge_2 M_ge_2 st3 : Bool) {em_out : Nat} (hem2 : em_out ≠ 2) :
    ∃ (qsL : List ℕ) (q_ext_k qR1_ext : ℕ) (qsR : List ℕ) (F' : Frontier M),
      qsL.length = k ∧ (∀ q ∈ qsL, q ≤ 3) ∧ q_ext_k ≤ 4 ∧
      (dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 1)) (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 2)) = 1 → q_ext_k ≤ 3) ∧ qR1_ext ≤ 4 ∧
      qsR.length + k + 5 = intLen C (cycShift (numIntervals_pos C) r0 t) ∧ (∀ q ∈ qsR, q ≤ 3) ∧
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F') ∧
      SoundJuncPool (.std F')
        (.std (poolExtractRunToFrontier M_ge_2 false false (false && decide (qsR.length = 0))
          false st3 false 0
          (poolV10Cols false qsR
            (poolM5iCorner L4_ge_2 adj_L adj_R F1.rCur.isSome qsL q_ext_k qR1_ext
              P1)))) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') := by
  classical
  obtain ⟨qsL, qe, qR, Fc, hlen, hqs, h4, h3, hR4, hrc, hinvc, hPc⟩ :=
    m5i_cols_corner hg ht hnm1 hc hinv1 hP1 L4_ge_2
  obtain ⟨qsR, F', hlenR, hqsR, hJ, hPool, hW⟩ :=
    cleanV10_tail_extract_std hg hcf ht hnm1 (m := k + 3) hinvc hPc
      (fun j h1 h2 => hc.hdeg j (by omega) h2 (by omega)) (fun j _ h2 => hc.htri j h2)
      M_ge_2 st3 hem2
  rw [hrc] at hPool
  exact ⟨qsL, qe, qR, qsR, F', hlen, hqs, h4, h3, hR4, by omega, hqsR, hJ, hPool, hW⟩

/-- **`m5i` columns + exit into an `M1` junction (`m5i_cols_extract_m1In`).** -/
theorem m5i_cols_extract_m1In {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht1 : t + 1 < rule.nodes.length)
    (hm1_next : (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true)
    {k : ℕ} {u5 : Plane} {adj_L adj_R : Bool}
    (hc : M5iCornerGeom C nodeGeom r0 rule t k u5 adj_L adj_R)
    {F1 : RunFrontier M} {P1 : List DP10}
    (hinv1 : CleanV10Inv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 1 F1) (hP1 : SoundPool10 F1 P1)
    (L4_ge_2 M_ge_2 : Bool) :
    ∃ (qsL : List ℕ) (q_ext_k qR1_ext : ℕ) (qsR : List ℕ) (Fmi' : M1InFrontier M),
      qsL.length = k ∧ (∀ q ∈ qsL, q ≤ 3) ∧ q_ext_k ≤ 4 ∧
      (dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 1)) (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 2)) = 1 → q_ext_k ≤ 3) ∧ qR1_ext ≤ 4 ∧
      qsR.length + k + 5 = intLen C (cycShift (numIntervals_pos C) r0 t) ∧ (∀ q ∈ qsR, q ≤ 3) ∧
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In Fmi') ∧
      SoundJuncPool (.m1In Fmi')
        (.std (poolExtractRunToM1In M_ge_2 false false (false && decide (qsR.length = 0))
          false true
          (poolV10Cols false qsR
            (poolM5iCorner L4_ge_2 adj_L adj_R F1.rCur.isSome qsL q_ext_k qR1_ext
              P1)))) ∧
      WinInv2 C nodeGeom r0 rule 2 (t + 1) (.m1In Fmi') := by
  classical
  obtain ⟨qsL, qe, qR, Fc, hlen, hqs, h4, h3, hR4, hrc, hinvc, hPc⟩ :=
    m5i_cols_corner hg ht hnm1 hc hinv1 hP1 L4_ge_2
  obtain ⟨qsR, Fmi', hlenR, hqsR, hJ, hPool, hW⟩ :=
    cleanV10_tail_extract_m1In hg ht hnm1 ht1 hm1_next (m := k + 3) hinvc hPc
      (fun j h1 h2 => hc.hdeg j (by omega) h2 (by omega)) (fun j _ h2 => hc.htri j h2) M_ge_2
  rw [hrc] at hPool
  exact ⟨qsL, qe, qR, qsR, Fmi', hlen, hqs, h4, h3, hR4, by omega, hqsR, hJ, hPool, hW⟩

/-- **`m5i` executor, `.std → .std` (`m5i_winInv2_step_std_std`).**
`WinInv2 … em_in t (.std Fs) → WinInv2 … em_out (t + 1) (.std F')` across an `m5i` interval
(`M5iCornerGeom`: corner `p_{k+3}`, `D ≥ k + 5`), EVERY entry mode and EVERY exit mode
`em_out ≠ 2`: first column (`cleanV10_firstCol_std`), left clean strip, corner, right clean strip,
exit. All column parameters are exposed with their bounds. -/
theorem m5i_winInv2_step_std_std {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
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
    {k : ℕ} {u5 : Plane} {adj_L adj_R : Bool}
    (hc : M5iCornerGeom C nodeGeom r0 rule t k u5 adj_L adj_R)
    (hq12 : em_in = 1 → t ≠ 0 → ∀ u ∈ M.X, dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 1) u = 1 →
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 2) u = 1 → u = ivP C (cycShift (numIntervals_pos C) r0 t) 2)
    (L4_ge_2 M_ge_2 st3 : Bool) :
    ∃ (has_L1 : Bool) (q1 : ℕ) (qsL : List ℕ) (q_ext_k qR1_ext : ℕ) (qsR : List ℕ)
      (F' : Frontier M),
      (has_L1 = true → em_in = 1 ∧ t ≠ 0) ∧ q1 ≤ 3 ∧
      qsL.length = k ∧ (∀ q ∈ qsL, q ≤ 3) ∧ q_ext_k ≤ 4 ∧
      (dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 1)) (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 2)) = 1 → q_ext_k ≤ 3) ∧ qR1_ext ≤ 4 ∧
      qsR.length + k + 5 = intLen C (cycShift (numIntervals_pos C) r0 t) ∧ (∀ q ∈ qsR, q ≤ 3) ∧
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F') ∧
      SoundJuncPool (.std F')
        (.std (poolExtractRunToFrontier M_ge_2 false false (false && decide (qsR.length = 0))
          false st3 false 0
          (poolV10Cols false qsR
            (poolM5iCorner L4_ge_2 adj_L adj_R has_L1 qsL q_ext_k qR1_ext
              (poolInitRunFromFrontier tL_in tL_in has_L1 q1
                (poolPrepNonM1 tL_in true (t == 0) em_in P)))))) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') := by
  have hD := hc.hkD
  obtain ⟨has_L1, q1, F1, hL, hq1, hr1, hinv1, hP1⟩ :=
    cleanV10_firstCol_std hg hcf ht hnm1 hcov hP hinv (by omega)
      (hc.hdeg 1 le_rfl (by omega) (by omega)) (hc.hdeg 2 (by omega) (by omega) (by omega))
      hc.htri hq12
  subst hr1
  obtain ⟨qsL, qe, qR, qsR, F', h1, h2, h3, h3', h4, h5, h6, hJ, hPool, hW⟩ :=
    m5i_cols_extract_std hg hcf ht hnm1 hc hinv1 hP1 L4_ge_2 M_ge_2 st3 hem2
  exact ⟨_, q1, qsL, qe, qR, qsR, F', hL, hq1, h1, h2, h3, h3', h4, h5, h6, hJ, hPool, hW⟩

/-- **`m5i` executor, `.std → .m1In` (`m5i_winInv2_step_std_m1In`)** (`em_out = 2`, successor
node `M1`). -/
theorem m5i_winInv2_step_std_m1In {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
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
    {k : ℕ} {u5 : Plane} {adj_L adj_R : Bool}
    (hc : M5iCornerGeom C nodeGeom r0 rule t k u5 adj_L adj_R)
    (hq12 : em_in = 1 → t ≠ 0 → ∀ u ∈ M.X, dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 1) u = 1 →
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 2) u = 1 → u = ivP C (cycShift (numIntervals_pos C) r0 t) 2)
    (L4_ge_2 M_ge_2 : Bool) :
    ∃ (has_L1 : Bool) (q1 : ℕ) (qsL : List ℕ) (q_ext_k qR1_ext : ℕ) (qsR : List ℕ)
      (Fmi' : M1InFrontier M),
      (has_L1 = true → em_in = 1 ∧ t ≠ 0) ∧ q1 ≤ 3 ∧
      qsL.length = k ∧ (∀ q ∈ qsL, q ≤ 3) ∧ q_ext_k ≤ 4 ∧
      (dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 1)) (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 2)) = 1 → q_ext_k ≤ 3) ∧ qR1_ext ≤ 4 ∧
      qsR.length + k + 5 = intLen C (cycShift (numIntervals_pos C) r0 t) ∧ (∀ q ∈ qsR, q ≤ 3) ∧
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In Fmi') ∧
      SoundJuncPool (.m1In Fmi')
        (.std (poolExtractRunToM1In M_ge_2 false false (false && decide (qsR.length = 0))
          false true
          (poolV10Cols false qsR
            (poolM5iCorner L4_ge_2 adj_L adj_R has_L1 qsL q_ext_k qR1_ext
              (poolInitRunFromFrontier tL_in tL_in has_L1 q1
                (poolPrepNonM1 tL_in true (t == 0) em_in P)))))) ∧
      WinInv2 C nodeGeom r0 rule 2 (t + 1) (.m1In Fmi') := by
  have hD := hc.hkD
  obtain ⟨has_L1, q1, F1, hL, hq1, hr1, hinv1, hP1⟩ :=
    cleanV10_firstCol_std hg hcf ht hnm1 hcov hP hinv (by omega)
      (hc.hdeg 1 le_rfl (by omega) (by omega)) (hc.hdeg 2 (by omega) (by omega) (by omega))
      hc.htri hq12
  subst hr1
  obtain ⟨qsL, qe, qR, qsR, F', h1, h2, h3, h3', h4, h5, h6, hJ, hPool, hW⟩ :=
    m5i_cols_extract_m1In hg ht hnm1 ht1 hm1_next hc hinv1 hP1 L4_ge_2 M_ge_2
  exact ⟨_, q1, qsL, qe, qR, qsR, F', hL, hq1, h1, h2, h3, h3', h4, h5, h6, hJ, hPool, hW⟩

/-- **`m5i` executor, `.m1 → .std` (`m5i_winInv2_step_m1_std`).** Entry right after an `M1`
edge (the first edge of an `m5i` interval is triangular, so this is the `t0 = true` entry; both
`in_m1_sel` values). -/
theorem m5i_winInv2_step_m1_std {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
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
    {k : ℕ} {u5 : Plane} {adj_L adj_R : Bool}
    (hc : M5iCornerGeom C nodeGeom r0 rule t k u5 adj_L adj_R)
    (in_m1_sel st1_is_2 : Bool) (qb_ext : ℕ)
    (hqb : in_m1_sel = true →
      (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) \ {ivP C (cycShift (numIntervals_pos C) r0 t) 0, ivP C (cycShift (numIntervals_pos C) r0 t) 1, ivQ C (cycShift (numIntervals_pos C) r0 t) 1}).card ≤ qb_ext)
    (L4_ge_2 M_ge_2 st3 : Bool) :
    ∃ (q1 : ℕ) (qsL : List ℕ) (q_ext_k qR1_ext : ℕ) (qsR : List ℕ) (F' : Frontier M),
      q1 ≤ 3 ∧
      qsL.length = k ∧ (∀ q ∈ qsL, q ≤ 3) ∧ q_ext_k ≤ 4 ∧
      (dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 1)) (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 2)) = 1 → q_ext_k ≤ 3) ∧ qR1_ext ≤ 4 ∧
      qsR.length + k + 5 = intLen C (cycShift (numIntervals_pos C) r0 t) ∧ (∀ q ∈ qsR, q ≤ 3) ∧
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F') ∧
      SoundJuncPool (.std F')
        (.std (poolExtractRunToFrontier M_ge_2 false false (false && decide (qsR.length = 0))
          false st3 false 0
          (poolV10Cols false qsR
            (poolM5iCorner L4_ge_2 adj_L adj_R false qsL q_ext_k qR1_ext
              (poolInitRunFromM1 in_m1_sel false st1_is_2 q1 qb_ext P))))) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') := by
  have hD := hc.hkD
  obtain ⟨q1, F1, hq1, hr1, hinv1, hP1⟩ :=
    cleanV10_init_fromM1 hg hcf ht hnm1 hcov hP hinv (by omega)
      (hc.hdeg 1 le_rfl (by omega) (by omega)) (hc.hdeg 2 (by omega) (by omega) (by omega))
      hc.htri in_m1_sel st1_is_2 qb_ext hqb
  obtain ⟨qsL, qe, qR, qsR, F', h1, h2, h3, h3', h4, h5, h6, hJ, hPool, hW⟩ :=
    m5i_cols_extract_std hg hcf ht hnm1 hc hinv1 hP1 L4_ge_2 M_ge_2 st3 hem2
  rw [hr1] at hPool
  exact ⟨q1, qsL, qe, qR, qsR, F', hq1, h1, h2, h3, h3', h4, h5, h6, hJ, hPool, hW⟩

/-- **`m5i` executor, `.m1 → .m1In` (`m5i_winInv2_step_m1_m1In`).** -/
theorem m5i_winInv2_step_m1_m1In {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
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
    {k : ℕ} {u5 : Plane} {adj_L adj_R : Bool}
    (hc : M5iCornerGeom C nodeGeom r0 rule t k u5 adj_L adj_R)
    (in_m1_sel st1_is_2 : Bool) (qb_ext : ℕ)
    (hqb : in_m1_sel = true →
      (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) \ {ivP C (cycShift (numIntervals_pos C) r0 t) 0, ivP C (cycShift (numIntervals_pos C) r0 t) 1, ivQ C (cycShift (numIntervals_pos C) r0 t) 1}).card ≤ qb_ext)
    (L4_ge_2 M_ge_2 : Bool) :
    ∃ (q1 : ℕ) (qsL : List ℕ) (q_ext_k qR1_ext : ℕ) (qsR : List ℕ) (Fmi' : M1InFrontier M),
      q1 ≤ 3 ∧
      qsL.length = k ∧ (∀ q ∈ qsL, q ≤ 3) ∧ q_ext_k ≤ 4 ∧
      (dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 1)) (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 2)) = 1 → q_ext_k ≤ 3) ∧ qR1_ext ≤ 4 ∧
      qsR.length + k + 5 = intLen C (cycShift (numIntervals_pos C) r0 t) ∧ (∀ q ∈ qsR, q ≤ 3) ∧
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In Fmi') ∧
      SoundJuncPool (.m1In Fmi')
        (.std (poolExtractRunToM1In M_ge_2 false false (false && decide (qsR.length = 0))
          false true
          (poolV10Cols false qsR
            (poolM5iCorner L4_ge_2 adj_L adj_R false qsL q_ext_k qR1_ext
              (poolInitRunFromM1 in_m1_sel false st1_is_2 q1 qb_ext P))))) ∧
      WinInv2 C nodeGeom r0 rule 2 (t + 1) (.m1In Fmi') := by
  have hD := hc.hkD
  obtain ⟨q1, F1, hq1, hr1, hinv1, hP1⟩ :=
    cleanV10_init_fromM1 hg hcf ht hnm1 hcov hP hinv (by omega)
      (hc.hdeg 1 le_rfl (by omega) (by omega)) (hc.hdeg 2 (by omega) (by omega) (by omega))
      hc.htri in_m1_sel st1_is_2 qb_ext hqb
  obtain ⟨qsL, qe, qR, qsR, F', h1, h2, h3, h3', h4, h5, h6, hJ, hPool, hW⟩ :=
    m5i_cols_extract_m1In hg ht hnm1 ht1 hm1_next hc hinv1 hP1 L4_ge_2 M_ge_2
  rw [hr1] at hPool
  exact ⟨q1, qsL, qe, qR, qsR, F', hq1, h1, h2, h3, h3', h4, h5, h6, hJ, hPool, hW⟩


/-! ## Section 5: `JuncThirdSep` from a Window-Free Geometric Hypothesis -/

/-- **Window-free junction separation (`JuncThirdGeom`).** Stated on `OuterBoundary C` and the
interval `r` only (no rule, no window, no `futureSelSet`): every unit neighbor of the end junction
`p_D` other than `p_{D-1}`, `p_{D+1}` — i.e. the third neighbor of the degree-3 vertex `p_D` — is
not adjacent to an interior boundary vertex `p_1 … p_{D-1}`. This is the exact residual input of
the plain executors for a non-triangular last edge (`E5_nt`, `Ent_nt`, `mnte`); it is false in
general (the rhombus `p_{D-2} p_{D-1} p_D w`), so it has to be supplied by the classification of
the interval. -/
def JuncThirdGeom {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) : Prop :=
  ∀ d, d + 1 = intLen C r →
  ∀ v ∈ unitNbs M.X (ivP C r (d + 1)), v ≠ ivP C r d → v ≠ ivP C r (d + 2) →
    ∀ k, k + 2 ≤ intLen C r → dist (ivP C r (k + 1)) v ≠ 1

/-- `JuncThirdSep` follows from the window-free hypothesis `JuncThirdGeom`. -/
theorem juncThirdSep_of_geom {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    (nodeGeom : Nat → GeomBlockSpec) (r0 : Fin (numIntervals C)) (rule : RuleSpec) (t : Nat)
    (h : JuncThirdGeom C (cycShift (numIntervals_pos C) r0 t)) :
    JuncThirdSep C nodeGeom r0 rule t := by
  intro d hd v hvfut hdD h1 h2 k hk
  have hjunc : intVert C (cycShift (numIntervals_pos C) r0 t) (d + 1) =
      deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)) := by
    rw [hd, intVert_last, cycNext_eq_cycShift_one, cycShift_add]
  refine h d hd v (Finset.mem_filter.mpr ⟨((mem_futureSelSet_iff C _ _ _ _).mp hvfut).1, ?_⟩)
    h1 h2 k hk
  show dist (C.poly.v (intVert C _ (d + 1))) v = 1
  rw [hjunc]; exact hdD

/-- `JuncThirdGeom` holds trivially when the degree-3 end junction has no third neighbor besides
the apex of a triangular last edge: every neighbor of `p_D` is `p_{D-1}`, `p_{D+1}` or `q_{D-1}`,
and `q_{D-1}` is not adjacent to a deeper `p_{k+1}` (`k + 3 ≤ D`); for `k + 2 = D` the vertex
`p_{D-1}` IS adjacent to `q_{D-1}`, so only the deep part is stated. -/
theorem juncThird_deep_of_lastTri {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {d : ℕ} (hd : d + 1 = intLen C r) (htri : isTriEdge M.X C (intVert C r d)) :
    ∀ v ∈ unitNbs M.X (ivP C r (d + 1)), v ≠ ivP C r d → v ≠ ivP C r (d + 2) →
      ∀ k, k + 3 ≤ intLen C r → dist (ivP C r (k + 1)) v ≠ 1 := by
  intro v hv h1 h2 k hk
  rw [endJunc_nbs_of_tri C r hd htri] at hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with h | h | h
  · exact absurd h h1
  · exact absurd h h2
  · rw [h]
    exact (interval_p_q_dist_gt_one_right C r hT (j₁ := k + 1) (j₂ := d) (by omega)
      (by omega)).2.1

/-- `plainShape_std_exec` with the window-free residual hypothesis `JuncThirdGeom`. -/
theorem plainShape_std_exec_geom {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {Fs : Frontier M} {P : List DP13} {tL_in : Bool} {em_in em_out : Nat}
    (hem : em_in ≠ 1 ∨ t = 0) (hem2 : em_out ≠ 2)
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in (.std Fs))
    (hP : SoundPool13 Fs P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.std Fs))
    {es : List Bool} {degs : List ℕ}
    (hsh : PlainShape C (cycShift (numIntervals_pos C) r0 t) es degs) (hD : 2 ≤ es.length)
    (hgeom : (nodeGeom (rule.nodes[t]'ht)).tL = false →
      JuncThirdGeom C (cycShift (numIntervals_pos C) r0 t)) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)))
        (flagFn es (es.length - 1)) (.std F') ∧
      SoundJuncPool (.std F')
        (.std (poolPlainShape es degs tL_in
          (poolPrepNonM1 tL_in (flagFn es 0) (t == 0) em_in P))) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') :=
  plainShape_std_exec hg hcf ht hnm1 hem hem2 hcov hP hinv hsh hD
    (fun h => juncThirdSep_of_geom nodeGeom r0 rule t (hgeom h))

/-- `plainShape_m1_exec` (`t0 = false`) with the window-free residual hypothesis
`JuncThirdGeom`. -/
theorem plainShape_m1_exec_geom {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht0f : (nodeGeom (rule.nodes[t]'ht)).t0 = false)
    {Fm : M1OutFrontier M} {P : List DP14} {em_in em_out : Nat} (hem2 : em_out ≠ 2)
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.m1 Fm))
    {es : List Bool} {degs : List ℕ}
    (hsh : PlainShape C (cycShift (numIntervals_pos C) r0 t) es degs) (hD : 2 ≤ es.length)
    (hgeom : (nodeGeom (rule.nodes[t]'ht)).tL = false →
      JuncThirdGeom C (cycShift (numIntervals_pos C) r0 t)) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)))
        (flagFn es (es.length - 1)) (.std F') ∧
      SoundJuncPool (.std F')
        (.std (poolPlainShape es degs false
          (paretoMap DP13.leBool (fun d => (closeM1NonTri d).chargeXp 1) P))) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') :=
  plainShape_m1_exec hg hcf ht hnm1 ht0f hem2 hcov hP hinv hsh hD
    (fun h => juncThirdSep_of_geom nodeGeom r0 rule t (hgeom h))

/-! ## Section 6: Compact Output Pools for the Plain Defect Kinds -/

/-- Boolean domination check: every table of `Q` is dominated by a table of `P_out`. -/
def poolDominates (P_out Q : List DP13) : Bool :=
  Q.all fun d => P_out.any fun w => DP13.leBool w d

/-- A pool dominating a sound pool is sound. -/
theorem soundPool13_of_dominates {M : MinimalCounterexample19_72} {F : Frontier M}
    {P_out Q : List DP13} (hQ : SoundPool13 F Q) (hdom : poolDominates P_out Q = true) :
    SoundPool13 F P_out := by
  obtain ⟨d, hd_mem, hd_snd⟩ := hQ
  obtain ⟨w, hw_mem, hle⟩ := List.any_eq_true.mp (List.all_eq_true.mp hdom d hd_mem)
  exact ⟨w, hw_mem, SoundDP13.mono_leBool hle hd_snd⟩

/-- **Plain shape executor with a compact output pool (`plainShape_std_exec_dom`).**
`plainShape_std_exec` followed by a pure-kernel domination check: the plain-chain pool
`poolPlainShape` is replaced by ANY pool `P_out` dominating it (e.g. the sweep / `v10` pool of the
DP table). Covers every plain shape, in particular the defect kinds of `DefectKind` and the
`m5i` / `mnti` shapes in their plain-chain model. -/
theorem plainShape_std_exec_dom {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {Fs : Frontier M} {P : List DP13} {tL_in : Bool} {em_in em_out : Nat}
    (hem : em_in ≠ 1 ∨ t = 0) (hem2 : em_out ≠ 2)
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in (.std Fs))
    (hP : SoundPool13 Fs P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.std Fs))
    {es : List Bool} {degs : List ℕ}
    (hsh : PlainShape C (cycShift (numIntervals_pos C) r0 t) es degs) (hD : 2 ≤ es.length)
    (hgeom : (nodeGeom (rule.nodes[t]'ht)).tL = false →
      JuncThirdGeom C (cycShift (numIntervals_pos C) r0 t))
    {P_out : List DP13}
    (hdom : poolDominates P_out (poolPlainShape es degs tL_in
      (poolPrepNonM1 tL_in (flagFn es 0) (t == 0) em_in P)) = true) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)))
        (flagFn es (es.length - 1)) (.std F') ∧
      SoundJuncPool (.std F') (.std P_out) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') := by
  obtain ⟨F', hJ, hPool, hW⟩ :=
    plainShape_std_exec_geom hg hcf ht hnm1 hem hem2 hcov hP hinv hsh hD hgeom
  have hPool' : SoundPool13 F' (poolPlainShape es degs tL_in
      (poolPrepNonM1 tL_in (flagFn es 0) (t == 0) em_in P)) := hPool
  refine ⟨F', hJ, ?_, hW⟩
  show SoundPool13 F' P_out
  exact soundPool13_of_dominates hPool' hdom

/-- **Plain shape executor from an `M1` junction (`t0 = false`) with a compact output pool.** -/
theorem plainShape_m1_exec_dom {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht0f : (nodeGeom (rule.nodes[t]'ht)).t0 = false)
    {Fm : M1OutFrontier M} {P : List DP14} {em_in em_out : Nat} (hem2 : em_out ≠ 2)
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.m1 Fm))
    {es : List Bool} {degs : List ℕ}
    (hsh : PlainShape C (cycShift (numIntervals_pos C) r0 t) es degs) (hD : 2 ≤ es.length)
    (hgeom : (nodeGeom (rule.nodes[t]'ht)).tL = false →
      JuncThirdGeom C (cycShift (numIntervals_pos C) r0 t))
    {P_out : List DP13}
    (hdom : poolDominates P_out (poolPlainShape es degs false
      (paretoMap DP13.leBool (fun d => (closeM1NonTri d).chargeXp 1) P)) = true) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)))
        (flagFn es (es.length - 1)) (.std F') ∧
      SoundJuncPool (.std F') (.std P_out) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') := by
  obtain ⟨F', hJ, hPool, hW⟩ :=
    plainShape_m1_exec_geom hg hcf ht hnm1 ht0f hem2 hcov hP hinv hsh hD hgeom
  have hPool' : SoundPool13 F' (poolPlainShape es degs false
      (paretoMap DP13.leBool (fun d => (closeM1NonTri d).chargeXp 1) P)) := hPool
  refine ⟨F', hJ, ?_, hW⟩
  show SoundPool13 F' P_out
  exact soundPool13_of_dominates hPool' hdom

/-- **Defect kind executor with a compact output pool, EVERY length (`defectKind_std_exec_dom`).**
For each of the kinds `E5_5`, `E5_nt`, `Ent_5`, `Ent_nt` (`k = n`), `A5`, `Ant` (`D = n + 3`),
`m5e`, `mnte` (`L4 = n + 1`) and every `n` — in particular the long ranges `D ≥ 4`, `L4 ≥ 2`,
`k ≥ 2` — the output pool is any `P_out` dominating the plain-chain pool of that length. -/
theorem defectKind_std_exec_dom {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {Fs : Frontier M} {P : List DP13} {tL_in : Bool} {em_in em_out : Nat}
    (hem : em_in ≠ 1 ∨ t = 0) (hem2 : em_out ≠ 2)
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in (.std Fs))
    (hP : SoundPool13 Fs P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.std Fs))
    (K : DefectKind) (n : ℕ)
    (hsh : PlainShape C (cycShift (numIntervals_pos C) r0 t) (K.flags n) (K.degs n))
    (hgeom : (nodeGeom (rule.nodes[t]'ht)).tL = false →
      JuncThirdGeom C (cycShift (numIntervals_pos C) r0 t))
    {P_out : List DP13}
    (hdom : poolDominates P_out (poolPlainShape (K.flags n) (K.degs n) tL_in
      (poolPrepNonM1 tL_in (flagFn (K.flags n) 0) (t == 0) em_in P)) = true) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)))
        (flagFn (K.flags n) ((K.flags n).length - 1)) (.std F') ∧
      SoundJuncPool (.std F') (.std P_out) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') :=
  plainShape_std_exec_dom hg hcf ht hnm1 hem hem2 hcov hP hinv hsh
    (by rw [DefectKind.flags_length]; omega) hgeom hdom

/-- **Defect kind executor from an `M1` junction (`t0 = false`) with a compact output pool.** -/
theorem defectKind_m1_exec_dom {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht0f : (nodeGeom (rule.nodes[t]'ht)).t0 = false)
    {Fm : M1OutFrontier M} {P : List DP14} {em_in em_out : Nat} (hem2 : em_out ≠ 2)
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.m1 Fm))
    (K : DefectKind) (n : ℕ)
    (hsh : PlainShape C (cycShift (numIntervals_pos C) r0 t) (K.flags n) (K.degs n))
    (hgeom : (nodeGeom (rule.nodes[t]'ht)).tL = false →
      JuncThirdGeom C (cycShift (numIntervals_pos C) r0 t))
    {P_out : List DP13}
    (hdom : poolDominates P_out (poolPlainShape (K.flags n) (K.degs n) false
      (paretoMap DP13.leBool (fun d => (closeM1NonTri d).chargeXp 1) P)) = true) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)))
        (flagFn (K.flags n) ((K.flags n).length - 1)) (.std F') ∧
      SoundJuncPool (.std F') (.std P_out) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') :=
  plainShape_m1_exec_dom hg hcf ht hnm1 ht0f hem2 hcov hP hinv hsh
    (by rw [DefectKind.flags_length]; omega) hgeom hdom

/-! ## Axiom Audit -/

#print axioms cleanV10Core_extract_open6Compl
#print axioms cleanV10_extract_open6Compl
#print axioms open6Compl_not_fresh
#print axioms soundPool6_uncharge
#print axioms open6Compl_uncharge
#print axioms open6Cov_uncharge
#print axioms cleanV10Core_lastCol_open6
#print axioms cleanV10_lastCol_open6Compl
#print axioms cleanV10Core_of_mid5
#print axioms cleanV10_tail_extract_std
#print axioms cleanV10_tail_extract_m1In
#print axioms m5i_corner_cleanV10
#print axioms m5i_cols_corner
#print axioms m5i_cols_extract_std
#print axioms m5i_cols_extract_m1In
#print axioms m5i_winInv2_step_std_std
#print axioms m5i_winInv2_step_std_m1In
#print axioms m5i_winInv2_step_m1_std
#print axioms m5i_winInv2_step_m1_m1In
#print axioms juncThirdSep_of_geom
#print axioms juncThird_deep_of_lastTri
#print axioms plainShape_std_exec_geom
#print axioms plainShape_m1_exec_geom
#print axioms soundPool13_of_dominates
#print axioms plainShape_std_exec_dom
#print axioms plainShape_m1_exec_dom
#print axioms defectKind_std_exec_dom
#print axioms defectKind_m1_exec_dom

end Erdos1066.Lower19_72.OuterCornerBridge
