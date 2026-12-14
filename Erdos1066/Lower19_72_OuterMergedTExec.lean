module

public import Erdos1066.Lower19_72_OuterMergedT

@[expose] public section

/-!
# Merged-`t` Executor Layer (`OuterMergedTExec`)

Second layer on top of `OuterMergedT` (`MergedTCore`, `MergedTRunInv`, `FixPoolTable`).

* **Section 1:** GENERAL open-left exit with complement coverage
  (`mergedTCore_extract_open6Compl_gen`, `mergedT_extract_open6Compl_gen`): `Open6Compl` for an
  ARBITRARY deferred merged apex `tPrev` and arbitrary open flanks `sPrev`, `rCur`, every `L4`
  (`L4_ge_2`), with the exact charged set of the open-left frontier.
* **Section 2:** merged-apex geometry: the rhombus vertex `mergedApex C r j` is at unit distance
  from both parents `q_j`, `q_{j+1}` (`mergedApex_dist_left`, `mergedApex_dist_right`), and its
  external count is `≤ 4` (`mergedApex_te_le_four`).
* **Section 3:** the conservative column datum `mergedTColData_conservative` and trajectory
  `consTraj`: for ANY clean strip a valid `MergedTColData` / `MergedTTraj` exists with NO
  caller-supplied geometric data (`q_ext_k ≤ 3` from `clean_apex_upper_card_le3_ext`); it also
  closes a deferred merged apex and open flanks (flushing step).
* **Section 4:** UNBOUNDED fixed-point executors for a clean interval of ANY length `D ≥ 3`:
  `s3_mergedT_fixpoint_winInv2_step` (`.std → .std`), `…_std_m1In`, `…_m1_std`, `…_m1_m1In`:
  a `closedOK` `FixPoolTable` with an entry control state `cE l` (`l = has_L1`) and an interior
  control state `cI`, Boolean entry / exit domination checks (`poolLeBool`), advance
  `WinInv2 … em_in t → WinInv2 … em_out (t + 1)` with NO length cutoff (`CleanSweepOK` of
  `OuterCleanV10` is a bounded-`D` sweep).

* **Section 5:** GENERAL (unflushed) exit to a standard junction: the closing step
  `mergedTExtractStep` (arbitrary `tPrev`, `sPrev`, `rCur`), `mergedTCore_extract_std_gen`
  (interval level) and `mergedT_extract_std_gen` (window level, `em_out ∈ {0, 1}`, `keep_s`
  with the `s_M` witness), with the exact `v10` exit pool
  `poolExtractRunToFrontier M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st3 leave_s 0`.
* **Section 6:** GENERAL (unflushed) exit into an `M1` junction (`em_out = 2`):
  `mergedTCore_extract_m1In_gen`, `mergedT_extract_m1In_gen` via
  `OuterDispatch.outer_extractRunToM1In_cov`, arbitrary `tPrev`, `sPrev`, `rCur`, `st3`.
* **Section 7:** `shared_upper_owned` (the `htown` datum of a merged apex from the turning-angle
  bound) and the unflushed fixed-point exits along an ARBITRARY `MergedTTraj`:
  `mergedT_fixpoint_exit_std_gen`, `mergedT_fixpoint_exit_m1In_gen`,
  `mergedT_fixpoint_exit_open6Compl_gen`.

## Scope (what is NOT in this file)

* All general exits require the reserved upper set to be flushed (`U = ∅`); the deferred merged
  apex `tPrev` and the open flanks `sPrev`, `rCur` are arbitrary.
* The unbounded `S3` executors of Section 4 run the CONSERVATIVE trajectory (no merged apex, no
  open interior flank: `q_ext_k ≤ 3` per column). The existence of a NON-conservative
  `MergedTTraj` (classification of the upper neighbors into `V10ColState`, `MergedTColData`,
  `ReserveOK`, `te ≤ 2/3`) from `intTEff ≤ 5π/6` + `WindowChordFree` is NOT derived: for a
  non-conservative trajectory `hdata` stays a hypothesis of the Section 7 exits, and `htown`
  is reduced by `shared_upper_owned` to the turning-angle bound `hang` (not derived).
* The exact `v10` first-column inits (`mergedT_init_v10_fromFrontier`, `…_fromM1`) and the
  unified corner executors (`m5i`, `mnti`, `A5`, `Ant`, `m5e`, `mnte`) with merged-`t` clean
  sides are NOT stated.
-/

namespace Erdos1066.Lower19_72.OuterMergedTExec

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


/-! ## Section 0: Local Membership Helpers -/

private lemma ex_mem_insOpt {o : Option Plane} {s : Finset Plane} {x : Plane} :
    x ∈ insOpt o s ↔ o = some x ∨ x ∈ s := by
  classical
  cases o with
  | none => simp [insOpt]
  | some v => simp [insOpt, eq_comm]

private lemma ex_mem_runDeferred {M : MinimalCounterexample19_72} (F : RunFrontier M) (x : Plane) :
    x ∈ runDeferred F ↔
      x = F.pPrev ∨ x = F.qPrev ∨ F.tPrev = some x ∨ F.sPrev = some x ∨ F.rCur = some x ∨
        F.rNext = some x := by
  classical
  simp [runDeferred, ex_mem_insOpt]

private lemma ex_mem_open6Deferred {M : MinimalCounterexample19_72} {L4_is_zero : Bool}
    (F : Open6Frontier M L4_is_zero) (x : Plane) :
    x ∈ open6Deferred F ↔ x = F.pM ∨ F.qM = some x ∨ F.sM = some x := by
  classical
  simp [open6Deferred, ex_mem_insOpt]

/-! ## Section 1: General Open-Left Exit with `Open6Compl` -/

/-- **General Merged-`t` Exit with `Open6Compl` (`mergedTCore_extract_open6Compl_gen`), interval
level.** For a merged-`t` run frontier with empty reserved set but ARBITRARY deferred merged apex
`tPrev` and open flanks `sPrev`, `rCur`, the literal open-left frontier `open6OfRun F` (no right
flank) carries `Open6Cov`, `Open6Compl` (reserved set `Wx ∪ runFutureSet`), the exact charged
set, and the `poolExtractRunToOpen6` pool with the matching `v10` flags — for every `L4`. -/
theorem mergedTCore_extract_open6Compl_gen {M : MinimalCounterexample19_72}
    (C : OuterBoundary M.X) (r : Fin (numIntervals C)) {E m : ℕ} {Wx : Finset Plane}
    {F : RunFrontier M} {P : List DP10}
    (hinv : MergedTCore C r E m Wx ∅ F) (hP : SoundPool10 F P)
    {L4_ge_2 has_R_km2 has_L_km1 : Bool}
    (hs_eq : F.sPrev.isSome = (L4_ge_2 && has_R_km2 && !F.tPrev.isSome))
    (hr_eq : F.rCur.isSome = (has_L_km1 && !F.tPrev.isSome)) :
    ∃ F' : Open6Frontier M false,
      F'.proc = F.proc ∧ F'.pM = ivP C r m ∧ F'.qM = some (ivQ C r m) ∧ F'.sM = none ∧
      (∀ v, v ∈ F'.charged ↔
        F.tPrev = some v ∨ F.sPrev = some v ∨ F.rCur = some v ∨ v ∈ F.charged) ∧
      Open6Cov C F' (intVert C r m) ∧
      Open6Compl F' (Wx ∪ runFutureSet C r E m) ∧
      SoundPool6 F'
        (poolExtractRunToOpen6 L4_ge_2 has_R_km2 false has_L_km1 F.tPrev.isSome P) := by
  classical
  have hch := Erdos1066.Lower19_72.OuterCornerBridge.mem_open6OfRun_charged F
  have hdef : ∀ v, v ∈ open6Deferred (Erdos1066.Lower19_72.OuterCornerBridge.open6OfRun F) ↔
      v = F.pPrev ∨ v = F.qPrev := by
    intro v
    rw [ex_mem_open6Deferred]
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
      v ∈ (Erdos1066.Lower19_72.OuterCornerBridge.open6OfRun F).charged ∪
        open6Deferred (Erdos1066.Lower19_72.OuterCornerBridge.open6OfRun F) := by
    intro v hv
    rcases Finset.mem_union.mp hv with hc | hd
    · exact Finset.mem_union_left _ ((hch v).mpr (Or.inr (Or.inr (Or.inr hc))))
    · rcases (ex_mem_runDeferred F v).mp hd with h | h | h | h | h | h
      · exact Finset.mem_union_right _ ((hdef v).mpr (Or.inl h))
      · exact Finset.mem_union_right _ ((hdef v).mpr (Or.inr h))
      · exact Finset.mem_union_left _ ((hch v).mpr (Or.inl h))
      · exact Finset.mem_union_left _ ((hch v).mpr (Or.inr (Or.inl h)))
      · exact Finset.mem_union_left _ ((hch v).mpr (Or.inr (Or.inr (Or.inl h))))
      · rw [hinv.hrNext_spec] at h; cases h
  refine ⟨Erdos1066.Lower19_72.OuterCornerBridge.open6OfRun F, rfl, hinv.hpPrev, ?_, rfl, hch,
    ⟨hinv.hcov.hpPrev, (hch _).mpr (Or.inr (Or.inr (Or.inr hinv.hcov.hpPrev2_ch))), ?_⟩, ?_, ?_⟩
  · show some F.qPrev = _
    rw [hinv.hqPrev]
  · -- coverage of closed vertices (including the deferred merged apex)
    intro x hx hxp hxq v hv
    have hxp' : x ≠ F.pPrev := hxp
    have hxq' : x ≠ F.qPrev := fun h => hxq (show some F.qPrev = some x by rw [h])
    by_cases hxt : F.tPrev = some x
    · have h3 := (hinv.htPrev_spec x hxt).2 hv
      rcases Finset.mem_insert.mp h3 with h3 | h3
      · exact Finset.mem_union_right _ ((hdef v).mpr (Or.inr h3))
      · rw [Finset.union_empty] at h3
        exact Finset.mem_union_left _ ((hch v).mpr (Or.inr (Or.inr (Or.inr h3))))
    · refine hmap v (hinv.hcov.hcov_inner x hx ?_ hv)
      rintro (h | h | h)
      · exact hxp' h
      · exact hxq' h
      · exact hxt h
  · -- complement coverage
    intro v hvX hvW hvP hvD
    have hcd := hinv.hcompl v hvX (by rw [Finset.union_empty]; exact hvW) hvP
    rcases Finset.mem_union.mp (hmap v hcd) with h | h
    · exact h
    · exact absurd h hvD
  · exact SoundPool6.paretoMap_from10
      (fun d hd => SoundDP6.extractRunToOpen6 (L4_ge_2 := L4_ge_2) (has_R_km2 := has_R_km2)
        (has_R_km1 := false) (has_L_km1 := has_L_km1) (t_km2_ex := F.tPrev.isSome) none
        hs_eq hr_eq rfl rfl (fun _ h => by cases h) hd) hP

/-- **General Merged-`t` Exit with `Open6Compl` (`mergedT_extract_open6Compl_gen`), window
level:** the `Open6Compl` input of the corner / defect steps (`mid5_corner_compl`,
`midnt_stepA_compl`) directly from an UNFLUSHED merged-`t` run (arbitrary `tPrev`, `sPrev`,
`rCur`), with the transported `OwnedBefore` ownership. -/
theorem mergedT_extract_open6Compl_gen {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    {t E m : ℕ} {F : RunFrontier M} {P : List DP10}
    (hinv : MergedTRunInv C nodeGeom r0 rule t E m ∅ F) (hP : SoundPool10 F P)
    {L4_ge_2 has_R_km2 has_L_km1 : Bool}
    (hs_eq : F.sPrev.isSome = (L4_ge_2 && has_R_km2 && !F.tPrev.isSome))
    (hr_eq : F.rCur.isSome = (has_L_km1 && !F.tPrev.isSome)) :
    ∃ F' : Open6Frontier M false,
      F'.proc = F.proc ∧ F'.pM = ivP C (cycShift (numIntervals_pos C) r0 t) m ∧ F'.qM = some (ivQ C (cycShift (numIntervals_pos C) r0 t) m) ∧ F'.sM = none ∧
      (∀ v, v ∈ F'.charged ↔
        F.tPrev = some v ∨ F.sPrev = some v ∨ F.rCur = some v ∨ v ∈ F.charged) ∧
      Open6Cov C F' (intVert C (cycShift (numIntervals_pos C) r0 t) m) ∧
      Open6Compl F' (cleanWx C nodeGeom r0 rule t ∪ runFutureSet C (cycShift (numIntervals_pos C) r0 t) E m) ∧
      SoundPool6 F'
        (poolExtractRunToOpen6 L4_ge_2 has_R_km2 false has_L_km1 F.tPrev.isSome P) ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
    (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F'.proc := by
  obtain ⟨F', h1, h2, h3, h4, h5, hcov, hcompl, hP'⟩ :=
    mergedTCore_extract_open6Compl_gen C _ hinv.core hP hs_eq hr_eq
  exact ⟨F', h1, h2, h3, h4, h5, hcov, hcompl, hP', by rw [h1]; exact hinv.hown⟩

/-! ## Section 2: Merged-Apex Geometry -/

/-- The rhombus vertex `mergedApex C r j` is at unit distance from its left parent `q_j`. -/
theorem mergedApex_dist_left {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (j : ℕ) : dist (ivQ C r j) (mergedApex C r j) = 1 := by
  have h : dist (ivQ C r j) (mergedApex C r j) = dist (ivP C r (j + 1)) (ivQ C r (j + 1)) := by
    unfold mergedApex
    rw [dist_eq_norm, dist_eq_norm]
    congr 1
    abel
  rw [h]; exact (ivQ_dists C r (j + 1)).1

/-- The rhombus vertex `mergedApex C r j` is at unit distance from its right parent `q_{j+1}`. -/
theorem mergedApex_dist_right {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (j : ℕ) : dist (ivQ C r (j + 1)) (mergedApex C r j) = 1 := by
  have h : dist (ivQ C r (j + 1)) (mergedApex C r j) = dist (ivP C r (j + 1)) (ivQ C r j) := by
    unfold mergedApex
    rw [dist_eq_norm, dist_eq_norm]
    congr 1
    abel
  rw [h]; exact (ivQ_dists C r j).2

/-- **`te ≤ 4` for a merged apex:** if the rhombus vertex `mergedApex C r j` and its two parents
are vertices and the parents are not counted, its external count is at most `4`. -/
theorem mergedApex_te_le_four {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6) {j : ℕ}
    (hj : j + 1 < intLen C r) (htX : mergedApex C r j ∈ M.X)
    (hqX : ivQ C r j ∈ M.X) (hqX' : ivQ C r (j + 1) ∈ M.X) {ch : Finset Plane}
    (hq : ivQ C r j ∉ ch) (hq' : ivQ C r (j + 1) ∉ ch) :
    (unitNbs M.X (mergedApex C r j) ∩ ch).card ≤ 4 :=
  te_le_four M htX
    (Finset.mem_filter.mpr ⟨hqX, by rw [dist_comm]; exact mergedApex_dist_left C r j⟩)
    (Finset.mem_filter.mpr ⟨hqX', by rw [dist_comm]; exact mergedApex_dist_right C r j⟩)
    (ivQ_succ_dist_ge_one C r hT hj).2 hq hq'

/-! ## Section 3: Conservative Column Datum and Trajectory -/

/-- **Conservative column datum (`mergedTColData_conservative`).** On ANY clean strip (degree-4
vertices `p_{m+1}`, `p_{m+2}`, triangular edges `m`, `m + 1`, `m + 2`) the column datum with no
merged apex, no open flank, empty reserved sets, `te = 0` and `q_ext_k = 3` is valid — no
caller-supplied geometric data. If the frontier carries a deferred merged apex or open flanks,
this column closes them (flushing step). -/
theorem mergedTColData_conservative {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) {E m : ℕ} {Wx : Finset Plane} {F : RunFrontier M}
    (hinv : MergedTCore C r E m Wx ∅ F) (hmE : m + 3 ≤ E)
    (hdeg1 : (unitNbs M.X (ivP C r (m + 1))).card = 4)
    (hdeg2 : (unitNbs M.X (ivP C r (m + 2))).card = 4)
    (htri0 : isTriEdge M.X C (intVert C r m))
    (htri1 : isTriEdge M.X C (intVert C r (m + 1)))
    (htri2 : isTriEdge M.X C (intVert C r (m + 2)))
    (cl : Bool) : MergedTColData C r m ∅ ∅ F cl 0 3 none none none where
  hU'_sub := Finset.Subset.refl _
  hU_split := fun u hu => absurd hu (Finset.notMem_empty u)
  htCur := fun _ h => by cases h
  htCur_nbs := fun _ h => by cases h
  htCur_ext := fun _ h => by cases h
  hsNext := fun _ h => by cases h
  hrNext := fun _ h => by cases h
  hqPrev_U' := fun u hu => absurd hu (Finset.notMem_empty u)
  htPrev_U' := fun _ _ u hu => absurd hu (Finset.notMem_empty u)
  hqK_ext := by
    classical
    have hE := hinv.hend
    have hPK_fut : ivP C r (m + 1) ∈ runFutureSet C r E m :=
      ivP_mem_runFutureSet C r le_rfl (by omega)
    have hPN_fut : ivP C r (m + 2) ∈ runFutureSet C r E m :=
      ivP_mem_runFutureSet C r (by omega) (by omega)
    have hQN_fut : ivQ C r (m + 2) ∈ runFutureSet C r E m :=
      ivQ_mem_runFutureSet C r (by omega) (by omega) htri2
    have h4 := (clean_apex_upper_card_le3_ext C (deg3Idx C r) m hdeg1 hdeg2 htri0 htri1 htri2
      (charged := F.charged) (flanks := ∅)
      (fun h => (hinv.hfresh _ hPK_fut).2 (Finset.mem_sdiff.mp h).1)
      (fun h => (hinv.hfresh _ hPN_fut).2 (Finset.mem_sdiff.mp h).1)
      (fun h => F.hq_not_ch (hinv.hqPrev ▸ (Finset.mem_sdiff.mp h).1))
      (fun h => (hinv.hfresh _ hQN_fut).2 (Finset.mem_sdiff.mp h).1)).2.2.2
    have h5 : (unitNbs M.X (ivQ C r (m + 1)) ∩ (F.charged \ ∅)).card + _ ≤ 3 := h4
    rw [Finset.sdiff_empty] at h5
    omega

/-- `a` at stage `0`, `b` at every later stage. -/
def firstThen {α : Type} (a b : α) : ℕ → α
  | 0 => a
  | _ + 1 => b

/-- The `v10` parameters of a conservative column: only `r_km1_op = l` (closing a pending left
flank) may be set; `te = 0`, `q_ext_k = 3`. -/
def consParams (l : Bool) : RunColParams :=
  ⟨false, false, false, false, false, false, false, l, false, false, 0, 3⟩

/-- **Conservative trajectory** from a flushed frontier with pending left flank `r`: no merged
apex, no open flank, empty reserved sets; control state `cE` at stage `0` and `cI` afterwards. -/
def consTraj (r : Option Plane) (cE cI : ℕ) : MergedTTraj where
  U := fun _ => ∅
  ctrl := firstThen cE cI
  st3 := fun _ => false
  cl := fun _ => false
  te := fun _ => 0
  qe := fun _ => 3
  tC := fun _ => none
  sN := fun _ => none
  rN := fun _ => none
  tP := fun _ => none
  sP := fun _ => none
  rC := firstThen r none

theorem consTraj_linked (r : Option Plane) (cE cI L : ℕ) : (consTraj r cE cI).Linked L :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- **Arbitrary-length conservative fixed-point run (`mergedT_conservative_run`).** From a
flushed merged-`t` frontier whose pool is `T.poolAt cE`, `L` conservative columns — for EVERY
`L`, with NO geometric input beyond the clean-strip hypotheses — reach a flushed frontier with
pool `T.poolAt cE` (`L = 0`) / `T.poolAt cI` (`L ≥ 1`), provided the two transitions
`cE → cI` (closing the pending left flank) and `cI → cI` are edges of the `closedOK` table. -/
theorem mergedT_conservative_run {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (T : FixPoolTable) (hT : T.closedOK = true) (cE cI L : ℕ)
    {E m₀ : ℕ} {F₁ : RunFrontier M}
    (hinv : MergedTRunInv C nodeGeom r0 rule t E m₀ ∅ F₁) (htP : F₁.tPrev = none) (hsP : F₁.sPrev = none)
    (hP₁ : SoundPool10 F₁ (T.poolAt cE))
    (hLE : m₀ + L + 2 ≤ E)
    (hdeg : ∀ k ≤ L, (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m₀ + k + 1))).card = 4)
    (htri : ∀ k ≤ L + 1, isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (m₀ + k)))
    (hedgeE : (cE, cI, consParams F₁.rCur.isSome) ∈ T.edges)
    (hedgeI : (cI, cI, consParams false) ∈ T.edges) :
    ∃ F : RunFrontier M, MergedTRunInv C nodeGeom r0 rule t E (m₀ + L) ∅ F ∧ F.tPrev = none ∧
      F.sPrev = none ∧ F.rCur = firstThen F₁.rCur none L ∧
      SoundPool10 F (T.poolAt (firstThen cE cI L)) := by
  obtain ⟨F, hst, hPL⟩ :=
    mergedT_fixpoint_run hg ht hnm1 T hT (consTraj F₁.rCur cE cI) L (F₀ := F₁)
      ⟨hinv, htP, hsP, rfl⟩ hP₁ hLE (fun k hk => hdeg k (by omega))
      (fun k hk => htri k (by omega)) (consTraj_linked _ _ _ _)
      (fun k hk F hst => by
        obtain ⟨hinvk, -, -, -⟩ := hst
        exact mergedTColData_conservative C _ hinvk.core (by omega) (hdeg k (by omega))
          (hdeg (k + 1) (by omega)) (htri k (by omega)) (htri (k + 1) (by omega))
          (htri (k + 2) (by omega)) false)
      (fun k _ t' h => by cases h)
      (fun k hk => by
        cases k with
        | zero => exact hedgeE
        | succ k => exact hedgeI)
  obtain ⟨hinvL, h1, h2, h3⟩ := hst
  exact ⟨F, hinvL, h1, h2, h3, hPL⟩

/-! ## Section 4: Unbounded Fixed-Point Executors for a Clean Interval -/

/-- End-of-interval state of the conservative fixed-point run on interval `t`: a flushed
merged-`t` frontier at the last column `m = D - 2` whose pool is `T.poolAt c`, where `c` is the
entry state `cE l'` (`D = 3`, pending left flank flag `l'`) or the interior state `cI`. -/
def S3Tail {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (nodeGeom : Nat → GeomBlockSpec) (r0 : Fin (numIntervals C)) (rule : RuleSpec) (t : ℕ)
    (T : FixPoolTable) (cE : Bool → ℕ) (cI : ℕ) : Prop :=
  ∃ (F : RunFrontier M) (m : ℕ) (l' : Bool) (c : ℕ),
    m + 2 = intLen C (cycShift (numIntervals_pos C) r0 t) ∧
    MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) m ∅ F ∧ F.tPrev = none ∧ F.sPrev = none ∧
    F.rCur.isSome = l' ∧ SoundPool10 F (T.poolAt c) ∧ (c = cE l' ∨ (c = cI ∧ l' = false))

/-- **Interior of the interval (`s3_mergedT_interior`).** From the first column (`m = 1`,
flushed, pool `T.poolAt (cE l)`) to the last column `m = D - 2`, for EVERY length `D ≥ 3`. -/
theorem s3_mergedT_interior {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (T : FixPoolTable) (hT : T.closedOK = true) (cE : Bool → ℕ) (cI : ℕ)
    {F1 : RunFrontier M}
    (hinv1 : MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 1 ∅ F1)
    (htP : F1.tPrev = none) (hsP : F1.sPrev = none) (l : Bool) (hr1 : F1.rCur.isSome = l)
    (hP1 : SoundPool10 F1 (T.poolAt (cE l)))
    (hD : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg : ∀ j, 1 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) → (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4)
    (htri : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (hedgeE : ∀ l, (cE l, cI, consParams l) ∈ T.edges)
    (hedgeI : (cI, cI, consParams false) ∈ T.edges) :
    S3Tail C nodeGeom r0 rule t T cE cI := by
  obtain ⟨L, hL⟩ : ∃ L, intLen C (cycShift (numIntervals_pos C) r0 t) = L + 3 := ⟨intLen C (cycShift (numIntervals_pos C) r0 t) - 3, by omega⟩
  obtain ⟨F, hinvL, h1, h2, h3, hPL⟩ :=
    mergedT_conservative_run hg ht hnm1 T hT (cE l) cI L hinv1 htP hsP hP1 (by omega)
      (fun k hk => hdeg (1 + k + 1) (by omega) (by omega)) (fun k hk => htri (1 + k) (by omega))
      (by rw [hr1]; exact hedgeE l) hedgeI
  cases L with
  | zero =>
    exact ⟨F, 1 + 0, l, cE l, by omega, hinvL, h1, h2, by rw [h3]; exact hr1, hPL, Or.inl rfl⟩
  | succ k =>
    exact ⟨F, 1 + (k + 1), false, cI, by omega, hinvL, h1, h2, by rw [h3]; rfl, hPL,
      Or.inr ⟨rfl, rfl⟩⟩

/-- **Exit to a standard junction from the end-of-interval state (`s3_mergedT_finish_std`).** -/
theorem s3_mergedT_finish_std {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hdeg : ∀ j, 1 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) → (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4)
    (htri : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    {T : FixPoolTable} {cE : Bool → ℕ} {cI : ℕ}
    (htail : S3Tail C nodeGeom r0 rule t T cE cI)
    (M_ge_2 st3 : Bool) {em_out : Nat} (hem2 : em_out ≠ 2) (P_exit : List DP13)
    (hexitE : ∀ l, poolLeBool DP13.leBool P_exit
      (poolExtractRunToFrontier M_ge_2 false false l false st3 false 0 (T.poolAt (cE l))) = true)
    (hexitI : poolLeBool DP13.leBool P_exit
      (poolExtractRunToFrontier M_ge_2 false false false false st3 false 0 (T.poolAt cI)) = true) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F') ∧
      SoundJuncPool (.std F') (.std P_exit) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') := by
  obtain ⟨F, m, l', c, hm, hinvL, h1, h2, hl', hPL, hc⟩ := htail
  have hm1 : 1 ≤ m := hinvL.core.hm_pos
  obtain ⟨F', hcov', hsound, hwin⟩ :=
    mergedT_extract_std hg hcf ht hnm1 hinvL hPL h1 h2 (by omega) rfl
      (hdeg (m + 1) (by omega) (by omega)) (htri m (by omega)) (htri (m + 1) (by omega))
      none false (fun _ h => by cases h) M_ge_2 st3 hem2 (fun _ => Or.inr rfl)
  rw [hl'] at hsound
  refine ⟨F', hcov', ?_, hwin⟩
  rcases hc with hc | ⟨hc, hlf⟩
  · rw [hc] at hsound
    exact SoundPool13.of_poolLeBool (hexitE l') hsound
  · rw [hc, hlf] at hsound
    exact SoundPool13.of_poolLeBool hexitI hsound

/-- **Exit into an `M1` junction from the end-of-interval state (`s3_mergedT_finish_m1In`).** -/
theorem s3_mergedT_finish_m1In {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hdeg : ∀ j, 1 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) → (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4)
    (htri : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    {T : FixPoolTable} {cE : Bool → ℕ} {cI : ℕ}
    (htail : S3Tail C nodeGeom r0 rule t T cE cI)
    (ht1 : t + 1 < rule.nodes.length)
    (hm1_next : (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true)
    (M_ge_2 : Bool) (P_exit : List DP13)
    (hexitE : ∀ l, poolLeBool DP13.leBool P_exit
      (poolExtractRunToM1In M_ge_2 false false l false true (T.poolAt (cE l))) = true)
    (hexitI : poolLeBool DP13.leBool P_exit
      (poolExtractRunToM1In M_ge_2 false false false false true (T.poolAt cI)) = true) :
    ∃ Fmi' : M1InFrontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In Fmi') ∧
      SoundJuncPool (.m1In Fmi') (.std P_exit) ∧
      WinInv2 C nodeGeom r0 rule 2 (t + 1) (.m1In Fmi') := by
  obtain ⟨F, m, l', c, hm, hinvL, h1, h2, hl', hPL, hc⟩ := htail
  have hm1 : 1 ≤ m := hinvL.core.hm_pos
  obtain ⟨F', hcov', hsound, hwin⟩ :=
    mergedT_extract_m1In hg ht hnm1 ht1 hm1_next hinvL hPL h1 h2 (by omega) rfl
      (hdeg (m + 1) (by omega) (by omega)) (htri m (by omega)) (htri (m + 1) (by omega)) M_ge_2
  rw [hl'] at hsound
  refine ⟨F', hcov', ?_, hwin⟩
  rcases hc with hc | ⟨hc, hlf⟩
  · rw [hc] at hsound
    exact SoundPoolM1In.of_poolLeBool (hexitE l') hsound
  · rw [hc, hlf] at hsound
    exact SoundPoolM1In.of_poolLeBool hexitI hsound

/-- **Entry from a standard junction to the end-of-interval state (`s3_mergedT_enter_std`).** -/
theorem s3_mergedT_enter_std {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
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
    (hdeg : ∀ j, 1 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) → (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4)
    (htri : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (hrh : em_in = 1 → t ≠ 0 → RhombusFree12 C (cycShift (numIntervals_pos C) r0 t))
    (T : FixPoolTable) (hT : T.closedOK = true) (cE : Bool → ℕ) (cI : ℕ)
    (hinit : ∀ l q, (l = true → em_in = 1 ∧ t ≠ 0) → q ≤ 3 →
      poolLeBool DP10.leBool (T.poolAt (cE l))
        (poolInitRunFromFrontier tL_in tL_in l q
          (poolPrepNonM1 tL_in true (t == 0) em_in P)) = true)
    (hedgeE : ∀ l, (cE l, cI, consParams l) ∈ T.edges)
    (hedgeI : (cI, cI, consParams false) ∈ T.edges) :
    S3Tail C nodeGeom r0 rule t T cE cI := by
  obtain ⟨l, q1, F1, hL, hq1, hr1, htP, hsP, hinv1, hP1⟩ :=
    mergedT_init_fromFrontier hg hcf ht hnm1 hcov hP hinv hD (hdeg 1 le_rfl (by omega))
      (hdeg 2 (by omega) (by omega)) htri hrh ∅
      (fun _ _ u hu => absurd hu (Finset.notMem_empty u))
  exact s3_mergedT_interior hg ht hnm1 T hT cE cI hinv1 htP hsP l hr1
    (SoundPool10.of_poolLeBool (hinit l q1 hL hq1) hP1) hD hdeg htri hedgeE hedgeI

/-- **Entry after an `M1` edge to the end-of-interval state (`s3_mergedT_enter_m1`).** -/
theorem s3_mergedT_enter_m1 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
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
    (hdeg : ∀ j, 1 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) → (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4)
    (htri : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (in_m1_sel st1_is_2 : Bool) (qb_ext : ℕ)
    (hqb : in_m1_sel = true →
      (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) \
        {ivP C (cycShift (numIntervals_pos C) r0 t) 0, ivP C (cycShift (numIntervals_pos C) r0 t) 1, ivQ C (cycShift (numIntervals_pos C) r0 t) 1}).card ≤ qb_ext)
    (T : FixPoolTable) (hT : T.closedOK = true) (cE : Bool → ℕ) (cI : ℕ)
    (hinit : ∀ q, q ≤ 3 →
      poolLeBool DP10.leBool (T.poolAt (cE false))
        (poolInitRunFromM1 in_m1_sel false st1_is_2 q qb_ext P) = true)
    (hedgeE : ∀ l, (cE l, cI, consParams l) ∈ T.edges)
    (hedgeI : (cI, cI, consParams false) ∈ T.edges) :
    S3Tail C nodeGeom r0 rule t T cE cI := by
  obtain ⟨q1, F1, hq1, hr1, htP, hsP, hinv1, hP1⟩ :=
    mergedT_init_fromM1 hg hcf ht hnm1 hcov hP hinv hD (hdeg 1 le_rfl (by omega))
      (hdeg 2 (by omega) (by omega)) htri in_m1_sel st1_is_2 qb_ext hqb ∅
      (fun _ _ u hu => absurd hu (Finset.notMem_empty u))
  exact s3_mergedT_interior hg ht hnm1 T hT cE cI hinv1 htP hsP false (by rw [hr1]; rfl)
    (SoundPool10.of_poolLeBool (hinit q1 hq1) hP1) hD hdeg htri hedgeE hedgeI

/-- **Unbounded `S3` Fixed-Point Executor (`s3_mergedT_fixpoint_winInv2_step`), `.std → .std`.**
For a clean interval of ANY length `D ≥ 3` (all interior vertices of degree 4, all edges
triangular), a `closedOK` `FixPoolTable` with entry states `cE l` and interior state `cI`, the
Boolean entry checks `hinit` and exit checks `hexitE` / `hexitI` advance
`(JuncCov, SoundJuncPool, WinInv2 … em_in t (.std Fs))` to
`(JuncCov, SoundJuncPool, WinInv2 … em_out (t + 1) (.std F'))`, `em_out ≠ 2` — NO length cutoff. -/
theorem s3_mergedT_fixpoint_winInv2_step {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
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
    (hdeg : ∀ j, 1 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) → (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4)
    (htri : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (hrh : em_in = 1 → t ≠ 0 → RhombusFree12 C (cycShift (numIntervals_pos C) r0 t))
    (T : FixPoolTable) (hT : T.closedOK = true) (cE : Bool → ℕ) (cI : ℕ)
    (hinit : ∀ l q, (l = true → em_in = 1 ∧ t ≠ 0) → q ≤ 3 →
      poolLeBool DP10.leBool (T.poolAt (cE l))
        (poolInitRunFromFrontier tL_in tL_in l q
          (poolPrepNonM1 tL_in true (t == 0) em_in P)) = true)
    (hedgeE : ∀ l, (cE l, cI, consParams l) ∈ T.edges)
    (hedgeI : (cI, cI, consParams false) ∈ T.edges)
    (M_ge_2 st3 : Bool) {em_out : Nat} (hem2 : em_out ≠ 2) (P_exit : List DP13)
    (hexitE : ∀ l, poolLeBool DP13.leBool P_exit
      (poolExtractRunToFrontier M_ge_2 false false l false st3 false 0 (T.poolAt (cE l))) = true)
    (hexitI : poolLeBool DP13.leBool P_exit
      (poolExtractRunToFrontier M_ge_2 false false false false st3 false 0 (T.poolAt cI)) = true) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F') ∧
      SoundJuncPool (.std F') (.std P_exit) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') :=
  s3_mergedT_finish_std hg hcf ht hnm1 hdeg htri
    (s3_mergedT_enter_std hg hcf ht hnm1 hcov hP hinv hD hdeg htri hrh T hT cE cI hinit hedgeE
      hedgeI) M_ge_2 st3 hem2 P_exit hexitE hexitI

/-- **Unbounded `S3` Fixed-Point Executor, `.std → .m1In`** (`em_out = 2`). -/
theorem s3_mergedT_fixpoint_winInv2_step_std_m1In {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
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
    (hdeg : ∀ j, 1 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) → (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4)
    (htri : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (hrh : em_in = 1 → t ≠ 0 → RhombusFree12 C (cycShift (numIntervals_pos C) r0 t))
    (T : FixPoolTable) (hT : T.closedOK = true) (cE : Bool → ℕ) (cI : ℕ)
    (hinit : ∀ l q, (l = true → em_in = 1 ∧ t ≠ 0) → q ≤ 3 →
      poolLeBool DP10.leBool (T.poolAt (cE l))
        (poolInitRunFromFrontier tL_in tL_in l q
          (poolPrepNonM1 tL_in true (t == 0) em_in P)) = true)
    (hedgeE : ∀ l, (cE l, cI, consParams l) ∈ T.edges)
    (hedgeI : (cI, cI, consParams false) ∈ T.edges)
    (ht1 : t + 1 < rule.nodes.length)
    (hm1_next : (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true)
    (M_ge_2 : Bool) (P_exit : List DP13)
    (hexitE : ∀ l, poolLeBool DP13.leBool P_exit
      (poolExtractRunToM1In M_ge_2 false false l false true (T.poolAt (cE l))) = true)
    (hexitI : poolLeBool DP13.leBool P_exit
      (poolExtractRunToM1In M_ge_2 false false false false true (T.poolAt cI)) = true) :
    ∃ Fmi' : M1InFrontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In Fmi') ∧
      SoundJuncPool (.m1In Fmi') (.std P_exit) ∧
      WinInv2 C nodeGeom r0 rule 2 (t + 1) (.m1In Fmi') :=
  s3_mergedT_finish_m1In hg ht hnm1 hdeg htri
    (s3_mergedT_enter_std hg hcf ht hnm1 hcov hP hinv hD hdeg htri hrh T hT cE cI hinit hedgeE
      hedgeI) ht1 hm1_next M_ge_2 P_exit hexitE hexitI

/-- **Unbounded `S3` Fixed-Point Executor, `.m1 → .std`** (`em_in = 2`). -/
theorem s3_mergedT_fixpoint_winInv2_step_m1_std {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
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
    (hdeg : ∀ j, 1 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) → (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4)
    (htri : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (in_m1_sel st1_is_2 : Bool) (qb_ext : ℕ)
    (hqb : in_m1_sel = true →
      (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) \
        {ivP C (cycShift (numIntervals_pos C) r0 t) 0, ivP C (cycShift (numIntervals_pos C) r0 t) 1, ivQ C (cycShift (numIntervals_pos C) r0 t) 1}).card ≤ qb_ext)
    (T : FixPoolTable) (hT : T.closedOK = true) (cE : Bool → ℕ) (cI : ℕ)
    (hinit : ∀ q, q ≤ 3 →
      poolLeBool DP10.leBool (T.poolAt (cE false))
        (poolInitRunFromM1 in_m1_sel false st1_is_2 q qb_ext P) = true)
    (hedgeE : ∀ l, (cE l, cI, consParams l) ∈ T.edges)
    (hedgeI : (cI, cI, consParams false) ∈ T.edges)
    (M_ge_2 st3 : Bool) {em_out : Nat} (hem2 : em_out ≠ 2) (P_exit : List DP13)
    (hexitE : ∀ l, poolLeBool DP13.leBool P_exit
      (poolExtractRunToFrontier M_ge_2 false false l false st3 false 0 (T.poolAt (cE l))) = true)
    (hexitI : poolLeBool DP13.leBool P_exit
      (poolExtractRunToFrontier M_ge_2 false false false false st3 false 0 (T.poolAt cI)) = true) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F') ∧
      SoundJuncPool (.std F') (.std P_exit) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') :=
  s3_mergedT_finish_std hg hcf ht hnm1 hdeg htri
    (s3_mergedT_enter_m1 hg hcf ht hnm1 hcov hP hinv hD hdeg htri in_m1_sel st1_is_2 qb_ext hqb
      T hT cE cI hinit hedgeE hedgeI) M_ge_2 st3 hem2 P_exit hexitE hexitI

/-- **Unbounded `S3` Fixed-Point Executor, `.m1 → .m1In`.** -/
theorem s3_mergedT_fixpoint_winInv2_step_m1_m1In {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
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
    (hdeg : ∀ j, 1 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) → (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4)
    (htri : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (in_m1_sel st1_is_2 : Bool) (qb_ext : ℕ)
    (hqb : in_m1_sel = true →
      (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) \
        {ivP C (cycShift (numIntervals_pos C) r0 t) 0, ivP C (cycShift (numIntervals_pos C) r0 t) 1, ivQ C (cycShift (numIntervals_pos C) r0 t) 1}).card ≤ qb_ext)
    (T : FixPoolTable) (hT : T.closedOK = true) (cE : Bool → ℕ) (cI : ℕ)
    (hinit : ∀ q, q ≤ 3 →
      poolLeBool DP10.leBool (T.poolAt (cE false))
        (poolInitRunFromM1 in_m1_sel false st1_is_2 q qb_ext P) = true)
    (hedgeE : ∀ l, (cE l, cI, consParams l) ∈ T.edges)
    (hedgeI : (cI, cI, consParams false) ∈ T.edges)
    (ht1 : t + 1 < rule.nodes.length)
    (hm1_next : (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true)
    (M_ge_2 : Bool) (P_exit : List DP13)
    (hexitE : ∀ l, poolLeBool DP13.leBool P_exit
      (poolExtractRunToM1In M_ge_2 false false l false true (T.poolAt (cE l))) = true)
    (hexitI : poolLeBool DP13.leBool P_exit
      (poolExtractRunToM1In M_ge_2 false false false false true (T.poolAt cI)) = true) :
    ∃ Fmi' : M1InFrontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In Fmi') ∧
      SoundJuncPool (.m1In Fmi') (.std P_exit) ∧
      WinInv2 C nodeGeom r0 rule 2 (t + 1) (.m1In Fmi') :=
  s3_mergedT_finish_m1In hg ht hnm1 hdeg htri
    (s3_mergedT_enter_m1 hg hcf ht hnm1 hcov hP hinv hD hdeg htri in_m1_sel st1_is_2 qb_ext hqb
      T hT cE cI hinit hedgeE hedgeI) ht1 hm1_next M_ge_2 P_exit hexitE hexitI

/-! ## Section 5: General (Unflushed) Exit to a Standard Junction -/

private lemma ex_mem_deferred {M : MinimalCounterexample19_72} (F : Frontier M) (x : Plane) :
    x ∈ F.deferred ↔ x = F.pCur ∨ F.qCur = some x ∨ F.sCur = some x := by
  classical
  unfold Frontier.deferred
  cases hq : F.qCur <;> cases hs : F.sCur <;> simp [eq_comm, or_comm, or_left_comm]

private lemma ex_ivP_ne {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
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

private lemma ex_ivQ_ne_base {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (j : ℕ) :
    ivQ C r j ≠ ivP C r j ∧ ivQ C r j ≠ ivP C r (j + 1) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hd := (ivQ_dists C r j).1
    rw [h, dist_self] at hd; norm_num at hd
  · have hd := (ivQ_dists C r j).2
    rw [h, dist_self] at hd; norm_num at hd

private lemma ex_nb_deg4 {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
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

private lemma ex_fut_cases {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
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

private lemma ex_cycShift_succ {K : ℕ} (hK : 0 < K) (r0 : Fin K) (m : ℕ) :
    cycShift hK r0 (m + 1) = cycNext hK (cycShift hK r0 m) := by
  rw [← cycShift_add hK r0 m 1, ← cycNext_eq_cycShift_one hK]

private lemma ex_blockOf_succ (la t : Nat) : blockOf la (t + 1) = blockOf la t + 1 := by
  by_cases hla : la = 1 <;> simp [blockOf, hla]

private lemma ex_blockOf_lt {nodeGeom : Nat → GeomBlockSpec} {rule : RuleSpec} {t : Nat}
    (ht : t < rule.nodes.length) :
    blockOf rule.la t < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length := by
  rw [ruleBlocks_length]; by_cases h1 : rule.la = 1 <;> simp [blockOf, h1] <;> omega

private lemma ex_mem_extractPb {M : MinimalCounterexample19_72} {F : RunFrontier M}
    {sM : Option Plane} {ls : Bool} {v : Plane} (h : v ∈ extractPbCharged F sM ls) :
    v = F.pPrev ∨ v = F.qPrev ∨ F.tPrev = some v ∨ F.sPrev = some v ∨ F.rCur = some v ∨
      sM = some v ∨ v ∈ F.charged := by
  classical
  cases ls <;> simp [extractPbCharged, ex_mem_insOpt] at h <;> tauto

/-- Charged set of the standard frontier produced by a closing step whose optional right flank
`sM` is an already charged vertex (arbitrary `tPrev`, `sPrev`, `rCur`). -/
private lemma ex_extract_charged_iff {M : MinimalCounterexample19_72} {F : RunFrontier M}
    {a b c d e f ls : Bool} (S : RunExtractPbStep F a b c d e f ls)
    (hsM : ∀ sm, S.sM = some sm → sm ∈ F.charged) (v : Plane) :
    v ∈ S.nextFrontier.charged ↔
      (v = F.pPrev ∨ v = F.qPrev ∨ F.tPrev = some v ∨ F.sPrev = some v ∨ F.rCur = some v ∨
        v ∈ F.charged) ∧ (ls = true → S.sM ≠ some v) := by
  classical
  have h1 := hsM v
  cases ls
  · have hE : S.nextFrontier.charged = extractPbCharged F S.sM false := rfl
    rw [hE]
    simp [extractPbCharged, ex_mem_insOpt]
    tauto
  · have hE : S.nextFrontier.charged = extractPbCharged F S.sM true \ insOpt S.sM ∅ := rfl
    rw [hE]
    simp [extractPbCharged, ex_mem_insOpt]

/-- A processed neighbor of a reserved run vertex is the active `p_m` or `q_m` (the deferred
merged apex and all closed vertices are separated from the reserved run set). -/
theorem mergedTCore_proc_fut {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {E m : ℕ} {Wx U : Finset Plane} {F : RunFrontier M}
    (hinv : MergedTCore C r E m Wx U F) {x : Plane} (hx : x ∈ F.proc) {y : Plane}
    (hy : y ∈ runFutureSet C r E m) (hd : dist x y = 1) : x = F.pPrev ∨ x = F.qPrev := by
  classical
  by_cases hxp : x = F.pPrev
  · exact Or.inl hxp
  by_cases hxq : x = F.qPrev
  · exact Or.inr hxq
  exfalso
  by_cases hxt : F.tPrev = some x
  · have h3 := (hinv.htPrev_spec x hxt).2
      (Finset.mem_filter.mpr ⟨((mem_runFutureSet_iff C r E m).mp hy).1, hd⟩)
    rcases Finset.mem_insert.mp h3 with h3 | h3
    · exact (hinv.hfresh y hy).1 (by rw [h3]; exact F.hq_mem)
    · rcases Finset.mem_union.mp h3 with h3 | h3
      · exact (hinv.hfresh y hy).2 h3
      · exact (hinv.hU y h3).2.2.2.2.2 hy
  · refine hinv.sep_future hx ?_ hy hd
    rintro (h1 | h1 | h1)
    · exact hxp h1
    · exact hxq h1
    · exact hxt h1

lemma ex_pB_far {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {E m : ℕ} {Wx U : Finset Plane} {F : RunFrontier M}
    (hinv : MergedTCore C r E m Wx U F)
    (hdeg1 : (unitNbs M.X (ivP C r (m + 1))).card = 4)
    (htri0 : isTriEdge M.X C (intVert C r m))
    (htri1 : isTriEdge M.X C (intVert C r (m + 1)))
    {v : Plane} (hvX : v ∈ M.X) (hvP : v ∉ F.proc) (hvF : v ∉ runFutureSet C r E m) :
    dist (ivP C r (m + 1)) v ≠ 1 := by
  classical
  intro hd
  have hE := hinv.hm_end
  have hmem : v ∈ unitNbs M.X (ivP C r (m + 1)) := Finset.mem_filter.mpr ⟨hvX, hd⟩
  rw [ex_nb_deg4 C r m hdeg1 htri0 htri1] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h | h
  · exact hvP (by rw [h, ← hinv.hpPrev]; exact F.hp_mem)
  · exact hvF (by rw [h]; exact ivP_mem_runFutureSet C r (by omega) (by omega))
  · exact hvP (by rw [h, ← hinv.hqPrev]; exact F.hq_mem)
  · exact hvF (by rw [h]; exact ivQ_mem_runFutureSet C r le_rfl (by omega) htri1)

lemma ex_fut_not_extractPb {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {E m : ℕ} {Wx U : Finset Plane} {F : RunFrontier M}
    (hinv : MergedTCore C r E m Wx U F) {sM : Option Plane} {ls : Bool}
    (hsM : ∀ sm, sM = some sm → sm ∈ F.charged)
    {y : Plane} (hy : y ∈ runFutureSet C r E m) : y ∉ extractPbCharged F sM ls := by
  intro h
  have hyF := hinv.hfresh y hy
  rcases ex_mem_extractPb h with h | h | h | h | h | h | h
  · exact hyF.1 (h ▸ F.hp_mem)
  · exact hyF.1 (h ▸ F.hq_mem)
  · exact hyF.1 (F.ht_mem y h).1
  · exact (hinv.hsPrev_spec y h).2.1 hy
  · exact (hinv.hrCur_spec y h).2.1 hy
  · exact hyF.2 (hsM y h)
  · exact hyF.2 h

/-- **General closing step of a merged-`t` run** (`RunExtractPbStep`) at the last column `m`
(`E = m + 2`): `pB = p_{m+1}` (degree 4, tri-tri), `qB = q_{m+1}`, with an ARBITRARY deferred
merged apex `t_{m-1}`, open right flank `s_{m-1}` and pending left flank `r_m` (all closed by
the step) and an OPTIONAL right flank `sM` of `q_m` — an already charged, unprocessed vertex —
closed (`leave_s = false`) or left open (`leave_s = true`). -/
noncomputable def mergedTExtractStep {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {m : ℕ} {Wx U : Finset Plane} {F : RunFrontier M}
    (hinv : MergedTCore C r (m + 2) m Wx U F)
    (hdeg1 : (unitNbs M.X (ivP C r (m + 1))).card = 4)
    (htri0 : isTriEdge M.X C (intVert C r m))
    (htri1 : isTriEdge M.X C (intVert C r (m + 1)))
    (sM : Option Plane) (leave_s : Bool)
    (hsM : ∀ sm, sM = some sm → sm ∈ F.charged ∧ sm ∉ F.proc)
    (M_ge_2 has_R_Mm1 has_L_M st3 : Bool)
    (hs_eq : F.sPrev.isSome = (M_ge_2 && has_R_Mm1 && !F.tPrev.isSome))
    (hr_eq : F.rCur.isSome = (has_L_M && !F.tPrev.isSome)) :
    RunExtractPbStep F M_ge_2 has_R_Mm1 sM.isSome has_L_M F.tPrev.isSome st3 leave_s :=
  { pB := ivP C r (m + 1)
    qB := ivQ C r (m + 1)
    sM := sM
    hpB_X := C.mem_X _
    hqB_X := ((mem_runFutureSet_iff C r (m + 2) m).mp
      (ivQ_mem_runFutureSet C r le_rfl (by omega) htri1)).1
    hs_eq := hs_eq
    hr_eq := hr_eq
    ht_eq := rfl
    hsM_eq := rfl
    hpB_fresh :=
      ⟨(hinv.hfresh _ (ivP_mem_runFutureSet C r (E := m + 2) (m := m) le_rfl (by omega))).1,
        ex_fut_not_extractPb hinv (fun sm h => (hsM sm h).1)
          (ivP_mem_runFutureSet C r (E := m + 2) (m := m) le_rfl (by omega))⟩
    hpB_only_pq := fun x hx hd =>
      mergedTCore_proc_fut hinv hx (ivP_mem_runFutureSet C r (E := m + 2) (m := m) le_rfl (by omega)) hd
    hpB_ext := by
      classical
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      obtain ⟨hnb, hch⟩ := Finset.mem_inter.mp hv
      have hch' : v ∈ F.charged := (Finset.mem_sdiff.mp hch).1
      rw [ex_nb_deg4 C r m hdeg1 htri0 htri1] at hnb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
      rcases hnb with rfl | rfl | rfl | rfl
      · exact F.hp_not_ch (hinv.hpPrev ▸ hch')
      · exact (hinv.hfresh _ (ivP_mem_runFutureSet C r (by omega) le_rfl)).2 hch'
      · exact F.hq_not_ch (hinv.hqPrev ▸ hch')
      · exact (hinv.hfresh _ (ivQ_mem_runFutureSet C r le_rfl (by omega) htri1)).2 hch'
    hpB_no_closed :=
      ⟨(fun s h => ex_pB_far hinv hdeg1 htri0 htri1 (F.hs_sub s h).1 (F.hs_sub s h).2.1
          (hinv.hsPrev_spec s h).2.1),
       (fun u h => ex_pB_far hinv hdeg1 htri0 htri1 (F.hr_sub u h).1 (F.hr_sub u h).2.1
          (hinv.hrCur_spec u h).2.1),
       (fun t0 h hd => by
          rcases mergedTCore_proc_fut hinv (F.ht_mem t0 h).1
            (ivP_mem_runFutureSet C r (E := m + 2) (m := m) le_rfl (by omega))
            (by rw [dist_comm]; exact hd) with h' | h'
          · exact (F.ht_mem t0 h).2.2.1 h'
          · exact (F.ht_mem t0 h).2.2.2 h'),
       (fun sm h => ex_pB_far hinv hdeg1 htri0 htri1 (F.hcharged_sub (hsM sm h).1) (hsM sm h).2
          (fun hf => (hinv.hfresh _ hf).2 (hsM sm h).1))⟩
    hqB_fresh := by
      classical
      have hQ := ivQ_mem_runFutureSet C r (E := m + 2) (m := m) le_rfl (by omega) htri1
      refine ⟨fun h => ?_, ex_fut_not_extractPb hinv (fun sm h => (hsM sm h).1) hQ⟩
      rcases Finset.mem_insert.mp h with h | h
      · exact (ex_ivQ_ne_base C r (m + 1)).1 h
      · exact (hinv.hfresh _ hQ).1 h
    hqB_only_qMpB := by
      classical
      intro x hx hd
      rcases Finset.mem_insert.mp hx with h | hxF
      · exact Or.inr h
      · rcases mergedTCore_proc_fut hinv hxF
          (ivQ_mem_runFutureSet C r (E := m + 2) (m := m) le_rfl (by omega) htri1) hd with h | h
        · exfalso
          rw [h, hinv.hpPrev] at hd
          exact (interval_p_q_dist_gt_one_right C r hT (j₁ := m) (j₂ := m + 1) le_rfl
            (by have := hinv.hend; omega)).2.1 hd
        · exact Or.inl h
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

/-- Every unit neighbor of an active vertex (`p_m`, `q_m`, the deferred merged apex) or of
`p_{m+1}` at the last column lies in `{p_{m+2}, q_{m+1}, p_{m+1}} ∪ runDeferred F ∪ F.charged`. -/
private lemma ex_act_nbs {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) {m : ℕ} {Wx : Finset Plane} {F : RunFrontier M}
    (hinv : MergedTCore C r (m + 2) m Wx ∅ F)
    (hdeg1 : (unitNbs M.X (ivP C r (m + 1))).card = 4)
    (htri0 : isTriEdge M.X C (intVert C r m))
    (htri1 : isTriEdge M.X C (intVert C r (m + 1)))
    {x : Plane} (hx : runIsActive F x ∨ x = ivP C r (m + 1))
    {v : Plane} (hv : v ∈ unitNbs M.X x) :
    v = ivP C r (m + 2) ∨ v = ivQ C r (m + 1) ∨ v = ivP C r (m + 1) ∨ v ∈ runDeferred F ∨
      v ∈ F.charged := by
  classical
  have hdp : F.pPrev ∈ runDeferred F := (ex_mem_runDeferred F _).mpr (Or.inl rfl)
  have hdq : F.qPrev ∈ runDeferred F := (ex_mem_runDeferred F _).mpr (Or.inr (Or.inl rfl))
  rcases hx with hact | hx
  · rcases hact with h | h | h
    · subst h
      have h3 := hinv.hpPrev_nbs hv
      simp only [Finset.mem_insert] at h3
      rcases h3 with h3 | h3 | h3
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (h3 ▸ hdq))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h3)))
    · subst h
      rw [hinv.hqPrev] at hv
      rcases hinv.q_nbs le_rfl (by omega) hv with h | h | h | h | h
      · exact absurd (Finset.mem_filter.mp hv).2 ((hinv.hWx_sep v h).1 m le_rfl).1
      · rcases ex_fut_cases C r h with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
      · exact absurd h (Finset.notMem_empty v)
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · have h3 := (hinv.htPrev_spec x h).2 hv
      rcases Finset.mem_insert.mp h3 with h3 | h3
      · exact Or.inr (Or.inr (Or.inr (Or.inl (h3 ▸ hdq))))
      · rw [Finset.union_empty] at h3
        exact Or.inr (Or.inr (Or.inr (Or.inr h3)))
  · subst hx
    rw [ex_nb_deg4 C r m hdeg1 htri0 htri1] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with h | h | h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [h, ← hinv.hpPrev]; exact hdp))))
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [h, ← hinv.hqPrev]; exact hdq))))
    · exact Or.inr (Or.inl h)

/-- **General Merged-`t` Exit to a Standard Frontier with `preSwap`
(`mergedTCore_extract_std_gen`), interval level.** From `MergedTCore C r (m + 2) m Wx ∅ F` (last
column `m`, end junction `p_{m+2}` of degree 3) with an ARBITRARY deferred merged apex
`t_{m-1}`, open right flank `s_{m-1}` and pending left flank `r_m`, fires
`outer_extractRunToFrontier_preSet_cov` with `Sw = unitNbs M.X p_E ∩ charged` and
`end_ext = 0`, for both values of `leave_s` and an optional right flank `sM`. The exit pool
carries the exact `v10` flags `has_R_Mm1`, `has_L_M`, `t_Mm1_ex = F.tPrev.isSome`. -/
theorem mergedTCore_extract_std_gen {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {m : ℕ} {Wx : Finset Plane} {F : RunFrontier M} {P : List DP10}
    (hinv : MergedTCore C r (m + 2) m Wx ∅ F) (hP : SoundPool10 F P)
    (hdeg1 : (unitNbs M.X (ivP C r (m + 1))).card = 4)
    (htri0 : isTriEdge M.X C (intVert C r m))
    (htri1 : isTriEdge M.X C (intVert C r (m + 1)))
    (hnbE : unitNbs M.X (ivP C r (m + 2)) =
      {ivP C r (m + 1), ivP C r (m + 3), ivQ C r (m + 1)})
    (sM : Option Plane) (leave_s : Bool)
    (hsM : ∀ sm, sM = some sm → sm ∈ F.charged ∧ sm ∉ F.proc ∧ sm ≠ ivP C r (m + 3))
    (M_ge_2 has_R_Mm1 has_L_M st3 : Bool)
    (hs_eq : F.sPrev.isSome = (M_ge_2 && has_R_Mm1 && !F.tPrev.isSome))
    (hr_eq : F.rCur.isSome = (has_L_M && !F.tPrev.isSome)) :
    ∃ F' : Frontier M,
      F'.proc = insert (ivP C r (m + 2)) (insert (ivP C r (m + 1)) F.proc) ∧
      F'.pCur = ivP C r (m + 2) ∧ F'.qCur = some (ivQ C r (m + 1)) ∧
      F'.sCur = (if leave_s then sM else none) ∧
      F'.preSet ⊆ unitNbs M.X F'.pCur \ (F'.charged ∪ F'.deferred) ∧
      (∀ y ∈ F'.preSet, y = ivP C r (m + 3) ∧ y ∉ Wx) ∧
      FrontierCov C F' (intVert C r (m + 2)) ∧
      SoundPool13 F'
        (poolExtractRunToFrontier M_ge_2 has_R_Mm1 sM.isSome has_L_M F.tPrev.isSome st3
          leave_s 0 P) := by
  classical
  have hE := hinv.hend
  have hpPrev : F.pPrev = ivP C r m := hinv.hpPrev
  have hqPrev : F.qPrev = ivQ C r m := hinv.hqPrev
  let S := mergedTExtractStep C r hT hinv hdeg1 htri0 htri1 sM leave_s
    (fun sm h => ⟨(hsM sm h).1, (hsM sm h).2.1⟩) M_ge_2 has_R_Mm1 has_L_M st3 hs_eq hr_eq
  have hchS : ∀ v, v ∈ S.nextFrontier.charged ↔
      (v = F.pPrev ∨ v = F.qPrev ∨ F.tPrev = some v ∨ F.sPrev = some v ∨ F.rCur = some v ∨
        v ∈ F.charged) ∧ (leave_s = true → sM ≠ some v) :=
    ex_extract_charged_iff S (fun sm h => (hsM sm h).1)
  have hbase_of : ∀ v, v ∈ runDeferred F ∨ v ∈ F.charged →
      (v = F.pPrev ∨ v = F.qPrev ∨ F.tPrev = some v ∨ F.sPrev = some v ∨ F.rCur = some v ∨
        v ∈ F.charged) := by
    rintro v (h | h)
    · rcases (ex_mem_runDeferred F v).mp h with h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · rw [hinv.hrNext_spec] at h; cases h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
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
  have hPE_QK : ivP C r (m + 2) ≠ ivQ C r (m + 1) := (ex_ivQ_ne_base C r (m + 1)).2.symm
  have hfut_notS : ∀ y ∈ runFutureSet C r (m + 2) m, y ∉ S.nextFrontier.charged := by
    intro y hy hc
    have hyF := hinv.hfresh y hy
    rcases ((hchS _).mp hc).1 with h | h | h | h | h | h
    · exact hyF.1 (h ▸ F.hp_mem)
    · exact hyF.1 (h ▸ F.hq_mem)
    · exact hyF.1 (F.ht_mem y h).1
    · exact (hinv.hsPrev_spec y h).2.1 hy
    · exact (hinv.hrCur_spec y h).2.1 hy
    · exact hyF.2 h
  have hWx_notS : ∀ y ∈ Wx, y ∉ S.nextFrontier.charged := by
    intro y hy hc
    rcases ((hchS _).mp hc).1 with h | h | h | h | h | h
    · rw [hpPrev] at h; exact (hinv.hWx_sep y hy).2 m (by omega) h.symm
    · rw [hqPrev] at h; exact ((hinv.hWx_sep y hy).1 m le_rfl).2 h.symm
    · exact (hinv.htPrev_spec y h).1 hy
    · exact (hinv.hsPrev_spec y h).1 hy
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
  have hbase_mem : ∀ v, v ∈ runDeferred F ∨ v ∈ F.charged →
      (if leave_s then sM else none) = some v ∨ v ∈ S.nextFrontier.charged := by
    intro v hb
    by_cases hc : leave_s = true ∧ sM = some v
    · left; simp only [hc.1, ↓reduceIte]; exact hc.2
    · right; exact (hchS v).mpr ⟨hbase_of v hb, fun hl hs => hc ⟨hl, hs⟩⟩
  have htarget : ∀ v, (v = ivP C r (m + 2) ∨ v = ivQ C r (m + 1) ∨ v = ivP C r (m + 1) ∨
      v ∈ runDeferred F ∨ v ∈ F.charged) →
      v ∈ insert (C.poly.v (C.poly.next (C.poly.next (intVert C r m))))
        (insert S.qB (insOpt (if leave_s then S.sM else none)
          (insert S.pB S.nextFrontier.charged))) := by
    intro v hv
    rw [hnn]
    show v ∈ insert (ivP C r (m + 2)) (insert (ivQ C r (m + 1))
      (insOpt (if leave_s then sM else none)
        (insert (ivP C r (m + 1)) S.nextFrontier.charged)))
    simp only [Finset.mem_insert, ex_mem_insOpt]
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
        · exact ex_ivP_ne C r (by omega : m + 1 < m + 2) (by omega) h.symm
        · exact (hinv.hfresh _ hPE_fut).1 h)
      (by rw [hnn]; exact hfut_notS _ hPE_fut)
      (by rw [hnn]; exact hPE_QK)
      (by rw [hnn]; intro u h; exact (hsm_E u (hsCurS u h)).2)
      (by
        rw [hnn]; intro x hx hd
        rcases (hprocS x).mp hx with h | hxF
        · exact h
        · exfalso
          rcases mergedTCore_proc_fut hinv hxF hPE_fut hd with hxp | hxq
          · rw [hxp, hpPrev] at hd
            exact (interval_p_p_dist_gt_one C r (j₁ := m) (j₂ := m + 2) le_rfl hE).2.1 hd
          · rw [hxq, hqPrev] at hd
            exact (interval_p_q_dist_gt_one_left C r hT (j₁ := m) (j₂ := m + 2) le_rfl hE).2.1 hd)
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
        exact htarget v (ex_act_nbs C r hinv hdeg1 htri0 htri1 hx hv))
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
    · rcases (ex_mem_deferred F' y).mp hd with h | h | h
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

/-- **General Merged-`t` Exit to a Standard Junction (`mergedT_extract_std_gen`), window level.**
At the last column `m = D - 2` of a clean interval, with an ARBITRARY deferred merged apex
`tPrev`, open right flank `sPrev` and pending left flank `rCur` (reserved set empty), closes
`p_{D-1}` and lands on the end junction `p_D`, restoring `WinInv2 … em_out (t + 1) (.std F')`
for `em_out = 0` (closed) and `em_out = 1` (`keep_s`, with the witness `dist q_{D-2} s_M = 1`),
with the exact `v10` exit pool `poolExtractRunToFrontier M_ge_2 has_R_Mm1 has_R_M has_L_M
t_Mm1_ex st3 leave_s 0`. -/
theorem mergedT_extract_std_gen {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {E m : ℕ} {F : RunFrontier M} {P : List DP10}
    (hinv : MergedTRunInv C nodeGeom r0 rule t E m ∅ F) (hP : SoundPool10 F P)
    (hE : E = m + 2) (hED : E = intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1))).card = 4)
    (htri0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) m))
    (htri1 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 1)))
    (sM : Option Plane) (leave_s : Bool)
    (hsM : ∀ sm, sM = some sm →
      sm ∈ F.charged ∧ sm ∉ F.proc ∧ sm ≠ ivP C (cycShift (numIntervals_pos C) r0 t) (m + 3) ∧ dist (ivQ C (cycShift (numIntervals_pos C) r0 t) m) sm = 1)
    (M_ge_2 has_R_Mm1 has_L_M st3 : Bool)
    (hs_eq : F.sPrev.isSome = (M_ge_2 && has_R_Mm1 && !F.tPrev.isSome))
    (hr_eq : F.rCur.isSome = (has_L_M && !F.tPrev.isSome))
    {em_out : Nat} (hem2 : em_out ≠ 2)
    (hem1 : em_out ≠ 1 → leave_s = false ∨ sM = none) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F') ∧
      SoundJuncPool (.std F')
        (.std (poolExtractRunToFrontier M_ge_2 has_R_Mm1 sM.isSome has_L_M F.tPrev.isSome st3
          leave_s 0 P)) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') := by
  classical
  subst hE
  have hT := hg.hT_bound t ht hnm1
  have hlast : intVert C (cycShift (numIntervals_pos C) r0 t) (m + 2) = deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)) := by
    rw [hED, intVert_last, ex_cycShift_succ]
  have htriE : isTriEdge M.X C (C.poly.prev (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 2))) := by
    show isTriEdge M.X C (C.poly.prev (intVert C _ (m + 1 + 1)))
    rw [prev_intVert_succ]; exact htri1
  have hdegE : (unitNbs M.X (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 2)))).card = 3 := by
    rw [hlast]; exact deg3Idx_deg C _
  have hnbE : unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 2)) =
      {ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1), ivP C (cycShift (numIntervals_pos C) r0 t) (m + 3), ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)} := by
    have h := (deg3_unitNbs_of_tri_in C (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 2)) hdegE htriE).2.2.2.2
    have hp : C.poly.prev (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 2)) = intVert C (cycShift (numIntervals_pos C) r0 t) (m + 1) :=
      prev_intVert_succ C _ (m + 1)
    rw [hp, next_intVert] at h
    exact h
  obtain ⟨F1, hproc1, hpCur1, hqCur1, hsCur1, hpre_sub, hpre_char, hcov1, hP1⟩ :=
    mergedTCore_extract_std_gen C _ hT hinv.core hP hdeg1 htri0 htri1 hnbE sM leave_s
      (fun sm h => ⟨(hsM sm h).1, (hsM sm h).2.1, (hsM sm h).2.2.1⟩) M_ge_2 has_R_Mm1 has_L_M
      st3 hs_eq hr_eq
  have htL : (nodeGeom (rule.nodes[t]'ht)).tL = true := by
    by_contra hne
    have hf : (nodeGeom (rule.nodes[t]'ht)).tL = false := by simpa using hne
    refine (hg.hmatch t ht).2.2.2.2.2.2.2.2 hf hnm1 ?_
    rw [← ex_cycShift_succ, ← hlast]; exact htriE
  have hown1 : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F1.proc := by
    rw [hproc1, ex_blockOf_succ]
    refine ownedBefore_insert C (ownedBefore_insert C hinv.hown (Or.inr ?_)) (Or.inl ?_)
    · refine ⟨blockOf rule.la t, Nat.lt_succ_self _, ex_blockOf_lt ht, .p1, ?_⟩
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
      exact (interval_p_q_dist_gt_one_left C _ hT (j₁ := m) (j₂ := m + 2) le_rfl
        (by omega)).2.2
  · rw [Finset.disjoint_left]
    intro y hy hf
    obtain ⟨hy3, hyW⟩ := hpre_char y hy
    obtain ⟨-, j, hj, kR, hjge, -⟩ := (mem_futureSelSet_iff C _ _ _ _).mp hf
    rw [ex_blockOf_succ] at hjge
    refine hyW (mem_cleanWx_iff.mpr ⟨by omega, ?_⟩)
    rw [hy3, ← hED]

/-! ## Section 6: General (Unflushed) Exit into an `M1` Junction -/

/-- **General Merged-`t` Exit into an `M1` Junction (`mergedTCore_extract_m1In_gen`), interval
level.** Same closing column as `mergedTCore_extract_std_gen` (`leave_s = false`), with an
ARBITRARY deferred merged apex `t_{m-1}`, open right flank `s_{m-1}` and pending left flank
`r_m`, but the apex `q_{m+1}` over the last edge is processed as the `qSel` of an `M1InFrontier`
at the end junction `p_{m+2} = v (deg3Idx C rM1)` (`OuterDispatch.outer_extractRunToM1In_cov`).
The optional right flank `sM` of `q_m` (already charged) and the state bit `st3` are free; for
`st3 = false` the caller supplies the `v10` witnesses (`sM` adjacent to `q_{m+1}`, at most two
charged upper neighbors of `q_{m+1}`). -/
theorem mergedTCore_extract_m1In_gen {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {m : ℕ} {Wx : Finset Plane} {F : RunFrontier M} {P : List DP10}
    (hinv : MergedTCore C r (m + 2) m Wx ∅ F) (hP : SoundPool10 F P)
    (hdeg1 : (unitNbs M.X (ivP C r (m + 1))).card = 4)
    (htri0 : isTriEdge M.X C (intVert C r m))
    (htri1 : isTriEdge M.X C (intVert C r (m + 1)))
    (hnbE : unitNbs M.X (ivP C r (m + 2)) =
      {ivP C r (m + 1), ivP C r (m + 3), ivQ C r (m + 1)})
    (hWx : Wx = {ivP C r (m + 3)})
    (rM1 : Fin (numIntervals C)) (hrM1 : deg3Idx C rM1 = intVert C r (m + 2))
    (sM : Option Plane)
    (hsM : ∀ sm, sM = some sm → sm ∈ F.charged ∧ sm ∉ F.proc)
    (M_ge_2 has_R_Mm1 has_L_M st3 : Bool)
    (hs_eq : F.sPrev.isSome = (M_ge_2 && has_R_Mm1 && !F.tPrev.isSome))
    (hr_eq : F.rCur.isSome = (has_L_M && !F.tPrev.isSome))
    (hst3 : st3 = false →
      (∀ sm, sM = some sm → dist (ivQ C r (m + 1)) sm = 1) ∧
      (unitNbs M.X (ivQ C r (m + 1)) ∩ insOpt sM F.charged).card ≤ 2) :
    ∃ FM : M1InFrontier M,
      FM.proc = insert (ivQ C r (m + 1))
        (insert (ivP C r (m + 2)) (insert (ivP C r (m + 1)) F.proc)) ∧
      M1InCov C FM (deg3Idx C rM1) ∧
      SoundPoolM1In FM
        (poolExtractRunToM1In M_ge_2 has_R_Mm1 sM.isSome has_L_M F.tPrev.isSome st3 P) := by
  classical
  have hE := hinv.hend
  have hpPrev : F.pPrev = ivP C r m := hinv.hpPrev
  have hqPrev : F.qPrev = ivQ C r m := hinv.hqPrev
  let S := mergedTExtractStep C r hT hinv hdeg1 htri0 htri1 sM false hsM
    M_ge_2 has_R_Mm1 has_L_M st3 hs_eq hr_eq
  have hE_eq : C.poly.v (deg3Idx C rM1) = ivP C r (m + 2) := by rw [hrM1]
  have hchS : ∀ v, v ∈ S.nextFrontier.charged ↔
      (v = F.pPrev ∨ v = F.qPrev ∨ F.tPrev = some v ∨ F.sPrev = some v ∨ F.rCur = some v ∨
        v ∈ F.charged) := by
    intro v
    have h := ex_extract_charged_iff S (fun sm h => (hsM sm h).1) v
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
  have hPE_QK : ivP C r (m + 2) ≠ ivQ C r (m + 1) := (ex_ivQ_ne_base C r (m + 1)).2.symm
  have hE1_Wx : ivP C r (m + 3) ∈ Wx := by rw [hWx]; exact Finset.mem_singleton_self _
  have hWx_notS : ∀ y ∈ Wx, y ∉ S.nextFrontier.charged := by
    intro y hy hc
    rcases (hchS _).mp hc with h | h | h | h | h | h
    · rw [hpPrev] at h; exact (hinv.hWx_sep y hy).2 m (by omega) h.symm
    · rw [hqPrev] at h; exact ((hinv.hWx_sep y hy).1 m le_rfl).2 h.symm
    · exact (hinv.htPrev_spec y h).1 hy
    · exact (hinv.hsPrev_spec y h).1 hy
    · exact (hinv.hrCur_spec y h).1 hy
    · exact hinv.hWx_ch y hy h
  have hfut_notS : ∀ y ∈ runFutureSet C r (m + 2) m, y ∉ S.nextFrontier.charged := by
    intro y hy hc
    have hyF := hinv.hfresh y hy
    rcases (hchS _).mp hc with h | h | h | h | h | h
    · exact hyF.1 (h ▸ F.hp_mem)
    · exact hyF.1 (h ▸ F.hq_mem)
    · exact hyF.1 (F.ht_mem y h).1
    · exact (hinv.hsPrev_spec y h).2.1 hy
    · exact (hinv.hrCur_spec y h).2.1 hy
    · exact hyF.2 h
  have hmem : ∀ v, (v = ivP C r (m + 2) ∨ v = ivQ C r (m + 1) ∨ v = ivP C r (m + 1) ∨
      v ∈ runDeferred F ∨ v ∈ F.charged) →
      v ∈ insert (ivP C r (m + 2)) (insert (ivQ C r (m + 1))
        (insert (ivP C r (m + 1)) S.nextFrontier.charged)) := by
    intro v hv
    simp only [Finset.mem_insert, hchS]
    rcases hv with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · rcases (ex_mem_runDeferred F v).mp h with h | h | h | h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
      · rw [hinv.hrNext_spec] at h; cases h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))
  obtain ⟨FM, h1, -, -, -, hcov', hP'⟩ :=
    outer_extractRunToM1In_cov C rM1 (by rw [hrM1, next_intVert, next_intVert]) hinv.hcov hP S
      (by rw [next_intVert]; rfl)
      (by rw [next_intVert]; exact htri1)
      (by rw [next_intVert, hrM1]; rfl)
      (by
        rw [hE_eq]; intro h
        rcases (hprocS _).mp h with h | h
        · exact ex_ivP_ne C r (by omega : m + 1 < m + 2) (by omega) h.symm
        · exact (hinv.hfresh _ hPE_fut).1 h)
      (by rw [hE_eq]; exact hfut_notS _ hPE_fut)
      (by rw [hE_eq]; exact hPE_QK)
      (by
        rw [hE_eq]; intro x hx hd
        rcases (hprocS x).mp hx with h | hxF
        · exact h
        · exfalso
          rcases mergedTCore_proc_fut hinv hxF hPE_fut hd with hxp | hxq
          · rw [hxp, hpPrev] at hd
            exact (interval_p_p_dist_gt_one C r (j₁ := m) (j₂ := m + 2) le_rfl hE).2.1 hd
          · rw [hxq, hqPrev] at hd
            exact (interval_p_q_dist_gt_one_left C r hT (j₁ := m) (j₂ := m + 2) le_rfl hE).2.1 hd)
      (by
        rw [hE_eq, Finset.eq_empty_iff_forall_notMem]
        intro v hv
        obtain ⟨hnb, hch'⟩ := Finset.mem_inter.mp hv
        rw [hnbE] at hnb
        simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
        rcases hnb with rfl | rfl | rfl
        · exact hfut_notS _ hPK_fut hch'
        · exact hWx_notS _ hE1_Wx hch'
        · exact hfut_notS _ hQK_fut hch')
      (by
        intro x hx hd
        rcases S.hqB_only_qMpB x (Finset.mem_insert_of_mem hx) hd with h | h
        · exact h
        · exfalso
          have h' : x = ivP C r (m + 1) := h
          exact (hinv.hfresh _ hPK_fut).1 (h' ▸ hx))
      ⟨(fun s h => (hinv.hsPrev_spec s h).2.2),
       (fun u h => (hinv.hrCur_spec u h).2.2),
       (fun t0 h hd => by
          have h3 := (hinv.htPrev_spec t0 h).2
            (Finset.mem_filter.mpr ⟨((mem_runFutureSet_iff C r (m + 2) m).mp hQK_fut).1,
              (by rw [dist_comm]; exact hd)⟩)
          rcases Finset.mem_insert.mp h3 with h3 | h3
          · exact (hinv.hfresh _ hQK_fut).1 (by rw [h3]; exact F.hq_mem)
          · rw [Finset.union_empty] at h3
            exact (hinv.hfresh _ hQK_fut).2 h3)⟩
      (fun h => (hst3 h).1)
      (fun h => (hst3 h).2)
      (by intro u h; rw [hinv.hrNext_spec] at h; cases h)
      (by
        rw [hE_eq]
        intro x hx v hv
        show v ∈ insert (ivP C r (m + 2)) (insert (ivQ C r (m + 1))
          (insert (ivP C r (m + 1)) S.nextFrontier.charged)) ∪ unitNbs M.X (ivP C r (m + 2))
        rw [Finset.mem_union]
        rcases hx with hx | hx | hx
        · exact Or.inl (hmem v (ex_act_nbs C r hinv hdeg1 htri0 htri1 (Or.inl hx) hv))
        · exact Or.inl (hmem v (ex_act_nbs C r hinv hdeg1 htri0 htri1 (Or.inr hx) hv))
        · have hx' : x = ivQ C r (m + 1) := hx
          subst hx'
          rcases hinv.q_nbs (j := m + 1) (by omega) (by omega) hv with h | h | h | h | h
          · right
            rw [hWx, Finset.mem_singleton] at h
            rw [h, hnbE]
            simp
          · rcases ex_fut_cases C r h with h | h | h
            · exact Or.inl (hmem v (Or.inl h))
            · exact Or.inl (hmem v (Or.inr (Or.inl h)))
            · exact Or.inl (hmem v (Or.inr (Or.inr (Or.inl h))))
          · exact absurd h (Finset.notMem_empty v)
          · exact Or.inl (hmem v (Or.inr (Or.inr (Or.inr (Or.inl h)))))
          · exact Or.inl (hmem v (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  rw [hE_eq] at h1
  exact ⟨FM, h1, hcov', hP'⟩

/-- **General Merged-`t` Exit into an `M1` Junction (`mergedT_extract_m1In_gen`), window level**
(`em_out = 2`). At the last column `m = D - 2` of a clean interval whose successor block is an
`M1` block, with an ARBITRARY deferred merged apex `tPrev`, open right flank `sPrev` and pending
left flank `rCur` (reserved set empty), closes `p_{D-1}`, processes the end junction `p_D` and
the selected apex `q_{D-1}`, and restores `WinInv2 … 2 (t + 1) (.m1In Fmi')` with the exact
`v10` exit pool `poolExtractRunToM1In M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st3`. -/
theorem mergedT_extract_m1In_gen {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht1 : t + 1 < rule.nodes.length)
    (hm1_next : (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true)
    {E m : ℕ} {F : RunFrontier M} {P : List DP10}
    (hinv : MergedTRunInv C nodeGeom r0 rule t E m ∅ F) (hP : SoundPool10 F P)
    (hE : E = m + 2) (hED : E = intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1))).card = 4)
    (htri0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) m))
    (htri1 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 1)))
    (sM : Option Plane)
    (hsM : ∀ sm, sM = some sm → sm ∈ F.charged ∧ sm ∉ F.proc)
    (M_ge_2 has_R_Mm1 has_L_M st3 : Bool)
    (hs_eq : F.sPrev.isSome = (M_ge_2 && has_R_Mm1 && !F.tPrev.isSome))
    (hr_eq : F.rCur.isSome = (has_L_M && !F.tPrev.isSome))
    (hst3 : st3 = false →
      (∀ sm, sM = some sm → dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)) sm = 1) ∧
      (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)) ∩ insOpt sM F.charged).card ≤ 2) :
    ∃ Fmi' : M1InFrontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In Fmi') ∧
      SoundJuncPool (.m1In Fmi')
        (.std (poolExtractRunToM1In M_ge_2 has_R_Mm1 sM.isSome has_L_M F.tPrev.isSome st3 P)) ∧
      WinInv2 C nodeGeom r0 rule 2 (t + 1) (.m1In Fmi') := by
  classical
  subst hE
  have hT := hg.hT_bound t ht hnm1
  have hlast : intVert C (cycShift (numIntervals_pos C) r0 t) (m + 2) = deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)) := by
    rw [hED, intVert_last, ex_cycShift_succ]
  have htriE : isTriEdge M.X C (C.poly.prev (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 2))) := by
    show isTriEdge M.X C (C.poly.prev (intVert C _ (m + 1 + 1)))
    rw [prev_intVert_succ]; exact htri1
  have hdegE : (unitNbs M.X (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 2)))).card = 3 := by
    rw [hlast]; exact deg3Idx_deg C _
  have hnbE : unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 2)) =
      {ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1), ivP C (cycShift (numIntervals_pos C) r0 t) (m + 3), ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)} := by
    have h := (deg3_unitNbs_of_tri_in C (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 2)) hdegE htriE).2.2.2.2
    have hp : C.poly.prev (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 2)) = intVert C (cycShift (numIntervals_pos C) r0 t) (m + 1) :=
      prev_intVert_succ C _ (m + 1)
    rw [hp, next_intVert] at h
    exact h
  have htL : (nodeGeom (rule.nodes[t]'ht)).tL = true := by
    by_contra hne
    have hf : (nodeGeom (rule.nodes[t]'ht)).tL = false := by simpa using hne
    refine (hg.hmatch t ht).2.2.2.2.2.2.2.2 hf hnm1 ?_
    rw [← ex_cycShift_succ, ← hlast]; exact htriE
  have hnext : blockOf rule.la t + 1 <
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length := by
    have h := ex_blockOf_lt (nodeGeom := nodeGeom) ht1
    rwa [ex_blockOf_succ] at h
  have hWx : cleanWx C nodeGeom r0 rule t = {ivP C (cycShift (numIntervals_pos C) r0 t) (m + 3)} := by
    ext y
    rw [mem_cleanWx_iff, Finset.mem_singleton, ← hED]
    exact ⟨fun h => h.2, fun h => ⟨hnext, h⟩⟩
  obtain ⟨FM, hproc, hcov, hPM⟩ :=
    mergedTCore_extract_m1In_gen C _ hT hinv.core hP hdeg1 htri0 htri1 hnbE hWx
      (cycShift (numIntervals_pos C) r0 (t + 1)) hlast.symm sM hsM M_ge_2 has_R_Mm1 has_L_M st3
      hs_eq hr_eq hst3
  have hown1 : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) FM.proc := by
    rw [hproc, ex_blockOf_succ]
    refine ownedBefore_insert C
      (ownedBefore_insert C (ownedBefore_insert C hinv.hown (Or.inr ?_)) (Or.inl ?_)) (Or.inr ?_)
    · refine ⟨blockOf rule.la t, Nat.lt_succ_self _, ex_blockOf_lt ht, .p1, ?_⟩
      rw [show m + 1 = intLen C (cycShift (numIntervals_pos C) r0 t) - 1 from by omega]
      exact interval_p_leftP1 ht
    · show C.poly.v (intVert C _ (m + 2)) = _
      rw [winOffExt_blockOf_succ C r0 ht, ← hED,
        ← intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le (m + 2)]
    · refine ⟨blockOf rule.la t, Nat.lt_succ_self _, ex_blockOf_lt ht, .q0, ?_⟩
      show LeftEndpoint C _ _ _ _ .q0
        (qInt (C.poly.v (intVert C _ (m + 1))) (C.poly.v (intVert C _ (m + 1 + 1))))
      rw [show m + 1 + 1 = intLen C (cycShift (numIntervals_pos C) r0 t) from by omega,
        show m + 1 = intLen C (cycShift (numIntervals_pos C) r0 t) - 1 from by omega]
      exact interval_q_leftQ0 ht htL
  exact winInv2_finish_nonM1_m1In ht ht1 hm1_next htL hown1 hcov hPM

/-! ## Section 7: Ownership of a Shared Upper Neighbor & Unflushed Fixed-Point Exits -/

/-- **Ownership of a shared upper neighbor (`shared_upper_owned`).** A common unit neighbor of
two consecutive apices `q_j`, `q_{j+1}` of a clean `hasT` interval, other than `p_{j+1}`, is the
rhombus vertex `mergedApex` (`shared_upper_eq_mergedApex`) and hence a `deep` left endpoint of
the interval's block: this is exactly the `htown` datum of `mergedT_col_step` /
`mergedT_fixpoint_run` for a merged apex, from the turning-angle bound `hang`. -/
theorem shared_upper_owned {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    {j : Nat} (hjD : j + 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (htri0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (htri1 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (j + 1)))
    (hang : walkAngle C (winBaseIdx C r0 rule.la)
        (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + j) -
      walkAngle C (winBaseIdx C r0 rule.la)
        (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + (j + 1)) ≤ Real.pi / 3)
    {u : Plane} (h1 : dist (ivQ C (cycShift (numIntervals_pos C) r0 t) j) u = 1) (h2 : dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (j + 1)) u = 1)
    (hne : u ≠ ivP C (cycShift (numIntervals_pos C) r0 t) (j + 1)) :
    ∃ (i : Nat) (_hi : i < blockOf rule.la t + 1)
      (hbl : i < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length) (kL : EndKind),
      LeftEndpoint C (winBaseIdx C r0 rule.la)
        (winOffExt C r0 rule.la rule.nodes.length i)
        (winOffExt C r0 rule.la rule.nodes.length (i + 1))
        ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[i]'hbl) kL u := by
  have hu := shared_upper_eq_mergedApex C _ (hg.hT_bound t ht hnm1) (by omega) h1 h2 hne
  rw [hu]
  exact mergedApex_owned hg ht hnm1 hhasT hjD htri0 htri1 hang

/-- **Unflushed Fixed-Point Exit to a Standard Junction (`mergedT_fixpoint_exit_std_gen`).**
`mergedT_fixpoint_run` along an ARBITRARY trajectory followed by the general exit
`mergedT_extract_std_gen`: the last stage may carry a deferred merged apex `τ.tP L`, an open
right flank `τ.sP L` and a pending left flank `τ.rC L` (only the reserved set is flushed,
`τ.U L = ∅`). The exit domination check is the Boolean `poolLeBool` against the exact `v10`
exit pool with flags `has_R_Mm1`, `has_L_M`, `t_Mm1_ex = (τ.tP L).isSome`. -/
theorem mergedT_fixpoint_exit_std_gen {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (T : FixPoolTable) (hT : T.closedOK = true) (τ : MergedTTraj) (L : ℕ)
    {E m₀ : ℕ} {F₀ : RunFrontier M}
    (h₀ : MergedTStage C nodeGeom r0 rule t E m₀ τ 0 F₀) (hP₀ : SoundPool10 F₀ (T.poolAt (τ.ctrl 0)))
    (hE : E = m₀ + L + 2) (hED : E = intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg : ∀ k ≤ L, (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m₀ + k + 1))).card = 4)
    (htri : ∀ k ≤ L + 1, isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (m₀ + k)))
    (hlink : τ.Linked L)
    (hdata : ∀ k < L, ∀ F : RunFrontier M, MergedTStage C nodeGeom r0 rule t E m₀ τ k F →
      MergedTColData C (cycShift (numIntervals_pos C) r0 t) (m₀ + k) (τ.U k) (τ.U (k + 1)) F (τ.cl k) (τ.te k) (τ.qe k)
        (τ.tC k) (τ.sN k) (τ.rN k))
    (htown : ∀ k < L, ∀ t', τ.tC k = some t' →
      ∃ (i : Nat) (_hi : i < blockOf rule.la t + 1)
      (hbl : i < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length) (kL : EndKind),
      LeftEndpoint C (winBaseIdx C r0 rule.la)
        (winOffExt C r0 rule.la rule.nodes.length i)
        (winOffExt C r0 rule.la rule.nodes.length (i + 1))
        ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[i]'hbl) kL t')
    (hedge : ∀ k < L, (τ.ctrl k, τ.ctrl (k + 1), τ.params k) ∈ T.edges)
    (hflushU : τ.U L = ∅)
    (sM : Option Plane) (leave_s : Bool)
    (hsM : ∀ F : RunFrontier M, MergedTStage C nodeGeom r0 rule t E m₀ τ L F → ∀ sm, sM = some sm →
      sm ∈ F.charged ∧ sm ∉ F.proc ∧ sm ≠ ivP C (cycShift (numIntervals_pos C) r0 t) (m₀ + L + 3) ∧
        dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (m₀ + L)) sm = 1)
    (M_ge_2 has_R_Mm1 has_L_M st3 : Bool)
    (hs_eq : (τ.sP L).isSome = (M_ge_2 && has_R_Mm1 && !(τ.tP L).isSome))
    (hr_eq : (τ.rC L).isSome = (has_L_M && !(τ.tP L).isSome))
    {em_out : Nat} (hem2 : em_out ≠ 2)
    (hem1 : em_out ≠ 1 → leave_s = false ∨ sM = none)
    (P_exit : List DP13)
    (hexit : poolLeBool DP13.leBool P_exit
      (poolExtractRunToFrontier M_ge_2 has_R_Mm1 sM.isSome has_L_M (τ.tP L).isSome st3 leave_s 0
        (T.poolAt (τ.ctrl L))) = true) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F') ∧
      SoundJuncPool (.std F') (.std P_exit) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') := by
  obtain ⟨F, hst, hP⟩ :=
    mergedT_fixpoint_run hg ht hnm1 T hT τ L h₀ hP₀ (by omega)
      (fun k hk => hdeg k (by omega)) (fun k hk => htri k (by omega)) hlink hdata htown hedge
  have hsMF := hsM F hst
  obtain ⟨hinv, h1, h2, h3⟩ := hst
  rw [hflushU] at hinv
  obtain ⟨F', hcov, hsound, hwin⟩ :=
    mergedT_extract_std_gen hg hcf ht hnm1 hinv hP hE hED
      (hdeg L le_rfl) (htri L (by omega)) (htri (L + 1) le_rfl) sM leave_s hsMF M_ge_2
      has_R_Mm1 has_L_M st3 (by rw [h2, h1]; exact hs_eq) (by rw [h3, h1]; exact hr_eq) hem2 hem1
  rw [h1] at hsound
  exact ⟨F', hcov, SoundPool13.of_poolLeBool hexit hsound, hwin⟩

/-- **Unflushed Fixed-Point Exit into an `M1` Junction (`mergedT_fixpoint_exit_m1In_gen`)**
(`em_out = 2`): `mergedT_fixpoint_run` along an arbitrary trajectory followed by
`mergedT_extract_m1In_gen`; the last stage may carry a deferred merged apex and open flanks. -/
theorem mergedT_fixpoint_exit_m1In_gen {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht1 : t + 1 < rule.nodes.length)
    (hm1_next : (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true)
    (T : FixPoolTable) (hT : T.closedOK = true) (τ : MergedTTraj) (L : ℕ)
    {E m₀ : ℕ} {F₀ : RunFrontier M}
    (h₀ : MergedTStage C nodeGeom r0 rule t E m₀ τ 0 F₀) (hP₀ : SoundPool10 F₀ (T.poolAt (τ.ctrl 0)))
    (hE : E = m₀ + L + 2) (hED : E = intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg : ∀ k ≤ L, (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m₀ + k + 1))).card = 4)
    (htri : ∀ k ≤ L + 1, isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (m₀ + k)))
    (hlink : τ.Linked L)
    (hdata : ∀ k < L, ∀ F : RunFrontier M, MergedTStage C nodeGeom r0 rule t E m₀ τ k F →
      MergedTColData C (cycShift (numIntervals_pos C) r0 t) (m₀ + k) (τ.U k) (τ.U (k + 1)) F (τ.cl k) (τ.te k) (τ.qe k)
        (τ.tC k) (τ.sN k) (τ.rN k))
    (htown : ∀ k < L, ∀ t', τ.tC k = some t' →
      ∃ (i : Nat) (_hi : i < blockOf rule.la t + 1)
      (hbl : i < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length) (kL : EndKind),
      LeftEndpoint C (winBaseIdx C r0 rule.la)
        (winOffExt C r0 rule.la rule.nodes.length i)
        (winOffExt C r0 rule.la rule.nodes.length (i + 1))
        ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[i]'hbl) kL t')
    (hedge : ∀ k < L, (τ.ctrl k, τ.ctrl (k + 1), τ.params k) ∈ T.edges)
    (hflushU : τ.U L = ∅)
    (sM : Option Plane)
    (hsM : ∀ F : RunFrontier M, MergedTStage C nodeGeom r0 rule t E m₀ τ L F → ∀ sm, sM = some sm →
      sm ∈ F.charged ∧ sm ∉ F.proc)
    (M_ge_2 has_R_Mm1 has_L_M st3 : Bool)
    (hs_eq : (τ.sP L).isSome = (M_ge_2 && has_R_Mm1 && !(τ.tP L).isSome))
    (hr_eq : (τ.rC L).isSome = (has_L_M && !(τ.tP L).isSome))
    (hst3 : ∀ F : RunFrontier M, MergedTStage C nodeGeom r0 rule t E m₀ τ L F → st3 = false →
      (∀ sm, sM = some sm → dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (m₀ + L + 1)) sm = 1) ∧
      (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) (m₀ + L + 1)) ∩ insOpt sM F.charged).card ≤ 2)
    (P_exit : List DP13)
    (hexit : poolLeBool DP13.leBool P_exit
      (poolExtractRunToM1In M_ge_2 has_R_Mm1 sM.isSome has_L_M (τ.tP L).isSome st3
        (T.poolAt (τ.ctrl L))) = true) :
    ∃ Fmi' : M1InFrontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In Fmi') ∧
      SoundJuncPool (.m1In Fmi') (.std P_exit) ∧
      WinInv2 C nodeGeom r0 rule 2 (t + 1) (.m1In Fmi') := by
  obtain ⟨F, hst, hP⟩ :=
    mergedT_fixpoint_run hg ht hnm1 T hT τ L h₀ hP₀ (by omega)
      (fun k hk => hdeg k (by omega)) (fun k hk => htri k (by omega)) hlink hdata htown hedge
  have hsMF := hsM F hst
  have hst3F := hst3 F hst
  obtain ⟨hinv, h1, h2, h3⟩ := hst
  rw [hflushU] at hinv
  obtain ⟨F', hcov, hsound, hwin⟩ :=
    mergedT_extract_m1In_gen hg ht hnm1 ht1 hm1_next hinv hP hE hED
      (hdeg L le_rfl) (htri L (by omega)) (htri (L + 1) le_rfl) sM hsMF M_ge_2
      has_R_Mm1 has_L_M st3 (by rw [h2, h1]; exact hs_eq) (by rw [h3, h1]; exact hr_eq) hst3F
  rw [h1] at hsound
  exact ⟨F', hcov, SoundPoolM1In.of_poolLeBool hexit hsound, hwin⟩

/-- **Unflushed Fixed-Point Exit to an Open-Left Corner Frontier with Complement Coverage
(`mergedT_fixpoint_exit_open6Compl_gen`).** `mergedT_fixpoint_run` along an arbitrary trajectory
followed by `mergedT_extract_open6Compl_gen`: `Open6Compl` for an arbitrary deferred merged apex
and open flanks at the last stage, every `L4` (`L4_ge_2`), with the exact charged set and a
Boolean `poolLeBool` exit domination check. -/
theorem mergedT_fixpoint_exit_open6Compl_gen {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (T : FixPoolTable) (hT : T.closedOK = true) (τ : MergedTTraj) (L : ℕ)
    {E m₀ : ℕ} {F₀ : RunFrontier M}
    (h₀ : MergedTStage C nodeGeom r0 rule t E m₀ τ 0 F₀) (hP₀ : SoundPool10 F₀ (T.poolAt (τ.ctrl 0)))
    (hLE : m₀ + L + 2 ≤ E)
    (hdeg : ∀ k < L, (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m₀ + k + 1))).card = 4)
    (htri : ∀ k ≤ L, isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (m₀ + k)))
    (hlink : τ.Linked L)
    (hdata : ∀ k < L, ∀ F : RunFrontier M, MergedTStage C nodeGeom r0 rule t E m₀ τ k F →
      MergedTColData C (cycShift (numIntervals_pos C) r0 t) (m₀ + k) (τ.U k) (τ.U (k + 1)) F (τ.cl k) (τ.te k) (τ.qe k)
        (τ.tC k) (τ.sN k) (τ.rN k))
    (htown : ∀ k < L, ∀ t', τ.tC k = some t' →
      ∃ (i : Nat) (_hi : i < blockOf rule.la t + 1)
      (hbl : i < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length) (kL : EndKind),
      LeftEndpoint C (winBaseIdx C r0 rule.la)
        (winOffExt C r0 rule.la rule.nodes.length i)
        (winOffExt C r0 rule.la rule.nodes.length (i + 1))
        ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[i]'hbl) kL t')
    (hedge : ∀ k < L, (τ.ctrl k, τ.ctrl (k + 1), τ.params k) ∈ T.edges)
    (hflushU : τ.U L = ∅)
    {L4_ge_2 has_R_km2 has_L_km1 : Bool}
    (hs_eq : (τ.sP L).isSome = (L4_ge_2 && has_R_km2 && !(τ.tP L).isSome))
    (hr_eq : (τ.rC L).isSome = (has_L_km1 && !(τ.tP L).isSome))
    (P_exit : List DP6)
    (hexit : poolLeBool DP6.leBool P_exit
      (poolExtractRunToOpen6 L4_ge_2 has_R_km2 false has_L_km1 (τ.tP L).isSome
        (T.poolAt (τ.ctrl L))) = true) :
    ∃ (F : RunFrontier M) (F' : Open6Frontier M false),
      MergedTStage C nodeGeom r0 rule t E m₀ τ L F ∧
      F'.proc = F.proc ∧ F'.pM = ivP C (cycShift (numIntervals_pos C) r0 t) (m₀ + L) ∧ F'.qM = some (ivQ C (cycShift (numIntervals_pos C) r0 t) (m₀ + L)) ∧
      F'.sM = none ∧
      (∀ v, v ∈ F'.charged ↔
        τ.tP L = some v ∨ τ.sP L = some v ∨ τ.rC L = some v ∨ v ∈ F.charged) ∧
      Open6Cov C F' (intVert C (cycShift (numIntervals_pos C) r0 t) (m₀ + L)) ∧
      Open6Compl F' (cleanWx C nodeGeom r0 rule t ∪ runFutureSet C (cycShift (numIntervals_pos C) r0 t) E (m₀ + L)) ∧
      SoundPool6 F' P_exit ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F'.proc := by
  obtain ⟨F, hst, hP⟩ :=
    mergedT_fixpoint_run hg ht hnm1 T hT τ L h₀ hP₀ hLE hdeg htri hlink hdata htown hedge
  obtain ⟨hinv, h1, h2, h3⟩ := hst
  have hinv' : MergedTRunInv C nodeGeom r0 rule t E (m₀ + L) ∅ F := by rw [← hflushU]; exact hinv
  obtain ⟨F', e1, e2, e3, e4, hch, hcov, hcompl, hP', hown⟩ :=
    mergedT_extract_open6Compl_gen hinv' hP
      (L4_ge_2 := L4_ge_2) (has_R_km2 := has_R_km2) (has_L_km1 := has_L_km1)
      (by rw [h2, h1]; exact hs_eq) (by rw [h3, h1]; exact hr_eq)
  rw [h1] at hP'
  refine ⟨F, F', ⟨hinv, h1, h2, h3⟩, e1, e2, e3, e4, ?_, hcov, hcompl,
    SoundPool6.of_poolLeBool hexit hP', hown⟩
  intro v
  rw [hch v, h1, h2, h3]

/-! ## Axiom Audit -/

#print axioms mergedTCore_extract_open6Compl_gen
#print axioms mergedT_extract_open6Compl_gen
#print axioms mergedApex_dist_left
#print axioms mergedApex_dist_right
#print axioms mergedApex_te_le_four
#print axioms mergedTColData_conservative
#print axioms consTraj_linked
#print axioms mergedT_conservative_run
#print axioms s3_mergedT_interior
#print axioms s3_mergedT_finish_std
#print axioms s3_mergedT_finish_m1In
#print axioms s3_mergedT_enter_std
#print axioms s3_mergedT_enter_m1
#print axioms s3_mergedT_fixpoint_winInv2_step
#print axioms s3_mergedT_fixpoint_winInv2_step_std_m1In
#print axioms s3_mergedT_fixpoint_winInv2_step_m1_std
#print axioms s3_mergedT_fixpoint_winInv2_step_m1_m1In
#print axioms mergedTCore_proc_fut
#print axioms ex_pB_far
#print axioms ex_fut_not_extractPb
#print axioms mergedTCore_extract_std_gen
#print axioms mergedT_extract_std_gen
#print axioms mergedTCore_extract_m1In_gen
#print axioms mergedT_extract_m1In_gen
#print axioms shared_upper_owned
#print axioms mergedT_fixpoint_exit_std_gen
#print axioms mergedT_fixpoint_exit_m1In_gen
#print axioms mergedT_fixpoint_exit_open6Compl_gen

end Erdos1066.Lower19_72.OuterMergedTExec
