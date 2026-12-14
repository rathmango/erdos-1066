module

public import Erdos1066.Lower19_72_OuterMergedTExec
public import Erdos1066.Lower19_72_OuterLawA

@[expose] public section

/-!
# `v10` Trajectory Layer (`OuterV10Traj`)

Third layer on top of `OuterMergedT` / `OuterMergedTExec`, importing `OuterLawA`.

* **Section 1:** the turning-angle hypothesis `hang` of `mergedApex_owned` /
  `shared_upper_owned` is DISCHARGED: a merged apex that is a point of `M.X` forces the heading
  drop `≤ π/3` (`merged_hang_le`, from `OuterPentagonCredits.cleanAt_conc_le_600_of_merged`).
  Hence `mergedApex_owned_of_mem`, `shared_upper_owned_of_mem`, and the ownership hypothesis
  `htown` of every fixed-point run / exit follows from adjacency alone
  (`mergedT_htown_of_geom`, `mergedT_fixpoint_run_geom`).
* **Section 2:** unbounded conservative tails `cons_tail_std`, `cons_tail_m1In` from ANY column.
* **Section 3:** unbounded `m5i` executors `m5i_v10_fixpoint_winInv2_step_{std,m1}_{std,m1In}`
  (`M5iCornerGeom`: corner `p_{k+3}`, `D ≥ k + 5`, EVERY `k` and `D`) driven by two `closedOK`
  `FixPoolTable`s (left / right clean side) and Boolean corner / entry / exit domination
  checks; `m5iCornerGeom_u5_deg_six`, `m5iCornerGeom_u5_deg_le_five` connect the fifth neighbor
  to `OuterLawA.m5i_deg_u5_six_hex_forcing`.
* **Section 4:** unbounded `mnti` executors
  `mnti_v10_fixpoint_winInv2_step_{std,m1}_{std,m1In}` (`MntiCornerGeom`: non-triangular edge
  `k + 3`, `D ≥ k + 6`), with the fixed-point left run `mnti_left_fixrun`.
* **Section 5:** `s3_v10_fixpoint_winInv2_step`, `s3_v10_fixpoint_winInv2_step_std_m1In`:
  `S3` executor shell along an ARBITRARY (non-conservative) merged-`t` trajectory with the
  general unflushed exits; the trajectory itself is an oracle hypothesis.

## Scope (what is NOT in this file)

* The clean sides of the `m5i` / `mnti` executors run the CONSERVATIVE trajectory (no merged
  apex; `q_ext_k ≤ 3`, corner columns `≤ 4`); the corner pools are the flank-free bridges of
  `OuterCornerBridge` / `OuterMntiExec`. `L4 = 1`, `R4 = 1` (`m5i`), `L4 = 0`, `R4 = 0`
  (`mnti`) and the `ext_u5 = 1` hexagon branch are NOT covered.
* The exact `v10` first-column inits, the geometric construction of a non-conservative
  trajectory (`V10ColState` classification, `MergedTColData`, `ReserveOK`, `te ≤ 2/3`,
  real-defect counts) and the `A5` / `Ant` / `m5e` / `mnte` executors are NOT in this file:
  in Section 5 the reserved set, `ReserveOK` and the per-column data remain hypotheses.
-/

namespace Erdos1066.Lower19_72.OuterV10Traj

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

/-! ## Section 1: The Turning-Angle Bound of a Merged Apex & Ownership -/

/-- **Turning-angle bound from a merged apex (`merged_hang_le`).** If the rhombus vertex
`mergedApex C r j = q_j + q_{j+1} - p_{j+1}` over a degree-4 tri-tri vertex `p_{j+1}` is a point
of `M.X` other than `p_{j+1}`, the heading drop at `p_{j+1}` is at most `π/3`
(`OuterPentagonCredits.cleanAt_conc_le_600_of_merged`), stated in the window walk frame: this is
exactly the hypothesis `hang` of `mergedApex_owned` / `shared_upper_owned`. -/
theorem merged_hang_le {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r0 : Fin (numIntervals C)} {rule : RuleSpec} {t : Nat} (ht : t < rule.nodes.length) {j : ℕ}
    (hdeg : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (j + 1))).card = 4)
    (htri0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (htri1 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (j + 1)))
    (hmem : mergedApex C (cycShift (numIntervals_pos C) r0 t) j ∈ M.X)
    (hne : mergedApex C (cycShift (numIntervals_pos C) r0 t) j ≠ ivP C (cycShift (numIntervals_pos C) r0 t) (j + 1)) :
    walkAngle C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + j) - walkAngle C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + (j + 1)) ≤ Real.pi / 3 := by
  have hclean : Erdos1066.Lower19_72.OuterPentagonCredits.CleanAt C (cycShift (numIntervals_pos C) r0 t) j :=
    ⟨hdeg, htri1, htri0⟩
  have h := (Erdos1066.Lower19_72.OuterPentagonCredits.cleanAt_conc_le_600_of_merged hclean
    hmem hne).2
  rw [← Erdos1066.Lower19_72.OuterTurnBridge.pi_div_three_eq_ddeg] at h
  have hv : shiftVert C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + j + 1) = intVert C (cycShift (numIntervals_pos C) r0 t) (j + 1) :=
    (intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le (j + 1)).symm
  have hw := walkAngle_succ C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + j)
  rw [hv] at hw
  have hw' : walkAngle C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + (j + 1)) = walkAngle C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + j) +
      (Real.pi - C.poly.polyAngle (intVert C (cycShift (numIntervals_pos C) r0 t) (j + 1))) := hw
  unfold Erdos1066.Lower19_72.OuterPentagonCredits.intConc at h
  linarith

/-- **Ownership of a merged apex WITHOUT the turning-angle hypothesis
(`mergedApex_owned_of_mem`).** A merged apex of a clean `hasT` interval that is a point of
`M.X` is a `.deep` left endpoint of the interval's block. -/
theorem mergedApex_owned_of_mem {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    {j : Nat} (hjD : j + 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (j + 1))).card = 4)
    (htri0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (htri1 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (j + 1)))
    (hmem : mergedApex C (cycShift (numIntervals_pos C) r0 t) j ∈ M.X)
    (hne : mergedApex C (cycShift (numIntervals_pos C) r0 t) j ≠ ivP C (cycShift (numIntervals_pos C) r0 t) (j + 1)) :
    ∃ (i : Nat) (_hi : i < blockOf rule.la t + 1)
      (hbl : i < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length) (kL : EndKind),
      LeftEndpoint C (winBaseIdx C r0 rule.la)
        (winOffExt C r0 rule.la rule.nodes.length i)
        (winOffExt C r0 rule.la rule.nodes.length (i + 1))
        ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[i]'hbl) kL (mergedApex C (cycShift (numIntervals_pos C) r0 t) j) :=
  mergedApex_owned hg ht hnm1 hhasT hjD htri0 htri1 (merged_hang_le ht hdeg htri0 htri1 hmem hne)

/-- **Ownership of a shared upper neighbor WITHOUT the turning-angle hypothesis
(`shared_upper_owned_of_mem`).** A point of `M.X` adjacent to two consecutive apices `q_j`,
`q_{j+1}` over a degree-4 tri-tri vertex `p_{j+1}` (and different from `p_{j+1}`) is owned by the
interval's block: the `htown` datum of a merged apex needs NO caller-supplied geometry. -/
theorem shared_upper_owned_of_mem {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    {j : Nat} (hjD : j + 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (j + 1))).card = 4)
    (htri0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (htri1 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (j + 1)))
    {u : Plane} (huX : u ∈ M.X) (h1 : dist (ivQ C (cycShift (numIntervals_pos C) r0 t) j) u = 1)
    (h2 : dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (j + 1)) u = 1) (hne : u ≠ ivP C (cycShift (numIntervals_pos C) r0 t) (j + 1)) :
    ∃ (i : Nat) (_hi : i < blockOf rule.la t + 1)
      (hbl : i < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length) (kL : EndKind),
      LeftEndpoint C (winBaseIdx C r0 rule.la)
        (winOffExt C r0 rule.la rule.nodes.length i)
        (winOffExt C r0 rule.la rule.nodes.length (i + 1))
        ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[i]'hbl) kL u := by
  have hu := shared_upper_eq_mergedApex C _ (hg.hT_bound t ht hnm1) (by omega) h1 h2 hne
  subst hu
  exact mergedApex_owned_of_mem hg ht hnm1 hhasT hjD hdeg htri0 htri1 huX hne

/-- **The `htown` hypothesis of the fixed-point run from adjacency (`mergedT_htown_of_geom`).**
Along any trajectory on a clean `hasT` strip, if every merged apex `τ.tC k` is a point of `M.X`
adjacent to `q_{m₀+k}` and `q_{m₀+k+1}` (and different from `p_{m₀+k+1}`), the ownership
hypothesis `htown` of `mergedT_fixpoint_run` and of all fixed-point exits holds. -/
theorem mergedT_htown_of_geom {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    (τ : MergedTTraj) (L m₀ : ℕ) (hLD : m₀ + L + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg : ∀ k < L, (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m₀ + k + 1))).card = 4)
    (htri : ∀ k ≤ L, isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (m₀ + k)))
    (htgeo : ∀ k < L, ∀ t', τ.tC k = some t' →
      t' ∈ M.X ∧ dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (m₀ + k)) t' = 1 ∧ dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (m₀ + k + 1)) t' = 1 ∧
        t' ≠ ivP C (cycShift (numIntervals_pos C) r0 t) (m₀ + k + 1)) :
    ∀ k < L, ∀ t', τ.tC k = some t' →
      ∃ (i : Nat) (_hi : i < blockOf rule.la t + 1)
      (hbl : i < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length) (kL : EndKind),
      LeftEndpoint C (winBaseIdx C r0 rule.la)
        (winOffExt C r0 rule.la rule.nodes.length i)
        (winOffExt C r0 rule.la rule.nodes.length (i + 1))
        ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[i]'hbl) kL t' := by
  intro k hk t' ht'
  obtain ⟨hX, h1, h2, hne⟩ := htgeo k hk t' ht'
  exact shared_upper_owned_of_mem hg ht hnm1 hhasT (j := m₀ + k) (by omega) (hdeg k hk)
    (htri k hk.le) (htri (k + 1) (by omega)) hX h1 h2 hne

/-- **Fixed-point run with geometric ownership (`mergedT_fixpoint_run_geom`).**
`mergedT_fixpoint_run` on a `hasT` interval with the ownership hypothesis `htown` replaced by
the adjacency of every merged apex to its two parent apices. -/
theorem mergedT_fixpoint_run_geom {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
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
    (htgeo : ∀ k < L, ∀ t', τ.tC k = some t' →
      t' ∈ M.X ∧ dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (m₀ + k)) t' = 1 ∧ dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (m₀ + k + 1)) t' = 1 ∧
        t' ≠ ivP C (cycShift (numIntervals_pos C) r0 t) (m₀ + k + 1))
    (hedge : ∀ k < L, (τ.ctrl k, τ.ctrl (k + 1), τ.params k) ∈ T.edges) :
    ∃ F : RunFrontier M, MergedTStage C nodeGeom r0 rule t E m₀ τ L F ∧
      SoundPool10 F (T.poolAt (τ.ctrl L)) := by
  have hEnd : E ≤ intLen C (cycShift (numIntervals_pos C) r0 t) := by
    obtain ⟨hinv0, -⟩ := h₀
    exact hinv0.core.hend
  exact mergedT_fixpoint_run hg ht hnm1 T hT τ L h₀ hP₀ hLE hdeg htri hlink hdata
    (mergedT_htown_of_geom hg ht hnm1 hhasT τ L m₀ (by omega) hdeg htri htgeo) hedge

/-! ## Section 2: Unbounded Conservative Tails -/

/-- **Unbounded conservative tail to a standard junction (`cons_tail_std`).** From a flushed
merged-`t` frontier at ANY column `m` (no deferred apex, no open flank, no pending left flank)
whose pool is `T.poolAt c0`, over a clean remainder `p_{m+1}, …, p_{D-1}` of ANY length, to the
end junction: conservative columns along the `closedOK` table (`c0 → cI → cI → …`) and the
flushed exit, with Boolean exit domination checks at `c0` and `cI`. -/
theorem cons_tail_std {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (T : FixPoolTable) (hT : T.closedOK = true) (c0 cI : ℕ)
    {m : ℕ} {F : RunFrontier M}
    (hinv : MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) m ∅ F)
    (htP : F.tPrev = none) (hsP : F.sPrev = none) (hrC : F.rCur = none)
    (hP : SoundPool10 F (T.poolAt c0))
    (hmD : m + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg : ∀ j, m + 1 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) → (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4)
    (htri : ∀ j, m ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (hedge0 : (c0, cI, consParams false) ∈ T.edges)
    (hedgeI : (cI, cI, consParams false) ∈ T.edges)
    (M_ge_2 st3 : Bool) {em_out : Nat} (hem2 : em_out ≠ 2) (P_exit : List DP13)
    (hexit0 : poolLeBool DP13.leBool P_exit
      (poolExtractRunToFrontier M_ge_2 false false false false st3 false 0 (T.poolAt c0)) = true)
    (hexitI : poolLeBool DP13.leBool P_exit
      (poolExtractRunToFrontier M_ge_2 false false false false st3 false 0 (T.poolAt cI)) = true) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F') ∧
      SoundJuncPool (.std F') (.std P_exit) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') := by
  obtain ⟨L, hL⟩ : ∃ L, intLen C (cycShift (numIntervals_pos C) r0 t) = m + L + 2 := ⟨intLen C (cycShift (numIntervals_pos C) r0 t) - m - 2, by omega⟩
  obtain ⟨F2, hinvL, h1, h2, h3, hPL⟩ :=
    mergedT_conservative_run hg ht hnm1 T hT c0 cI L hinv htP hsP hP (by omega)
      (fun k hk => hdeg (m + k + 1) (by omega) (by omega))
      (fun k hk => htri (m + k) (by omega) (by omega))
      (by rw [hrC]; exact hedge0) hedgeI
  have hr2 : F2.rCur.isSome = false := by rw [h3, hrC]; cases L <;> rfl
  obtain ⟨F', hcov', hsound, hwin⟩ :=
    mergedT_extract_std hg hcf ht hnm1 hinvL hPL h1 h2 hL rfl
      (hdeg (m + L + 1) (by omega) (by omega)) (htri (m + L) (by omega) (by omega))
      (htri (m + L + 1) (by omega) (by omega))
      none false (fun _ h => by cases h) M_ge_2 st3 hem2 (fun _ => Or.inr rfl)
  rw [hr2] at hsound
  refine ⟨F', hcov', ?_, hwin⟩
  cases L with
  | zero => exact SoundPool13.of_poolLeBool hexit0 hsound
  | succ n => exact SoundPool13.of_poolLeBool hexitI hsound

/-- **Unbounded conservative tail into an `M1` junction (`cons_tail_m1In`)** (`em_out = 2`). -/
theorem cons_tail_m1In {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht1 : t + 1 < rule.nodes.length)
    (hm1_next : (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true)
    (T : FixPoolTable) (hT : T.closedOK = true) (c0 cI : ℕ)
    {m : ℕ} {F : RunFrontier M}
    (hinv : MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) m ∅ F)
    (htP : F.tPrev = none) (hsP : F.sPrev = none) (hrC : F.rCur = none)
    (hP : SoundPool10 F (T.poolAt c0))
    (hmD : m + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg : ∀ j, m + 1 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) → (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4)
    (htri : ∀ j, m ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (hedge0 : (c0, cI, consParams false) ∈ T.edges)
    (hedgeI : (cI, cI, consParams false) ∈ T.edges)
    (M_ge_2 : Bool) (P_exit : List DP13)
    (hexit0 : poolLeBool DP13.leBool P_exit
      (poolExtractRunToM1In M_ge_2 false false false false true (T.poolAt c0)) = true)
    (hexitI : poolLeBool DP13.leBool P_exit
      (poolExtractRunToM1In M_ge_2 false false false false true (T.poolAt cI)) = true) :
    ∃ Fmi' : M1InFrontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In Fmi') ∧
      SoundJuncPool (.m1In Fmi') (.std P_exit) ∧
      WinInv2 C nodeGeom r0 rule 2 (t + 1) (.m1In Fmi') := by
  obtain ⟨L, hL⟩ : ∃ L, intLen C (cycShift (numIntervals_pos C) r0 t) = m + L + 2 := ⟨intLen C (cycShift (numIntervals_pos C) r0 t) - m - 2, by omega⟩
  obtain ⟨F2, hinvL, h1, h2, h3, hPL⟩ :=
    mergedT_conservative_run hg ht hnm1 T hT c0 cI L hinv htP hsP hP (by omega)
      (fun k hk => hdeg (m + k + 1) (by omega) (by omega))
      (fun k hk => htri (m + k) (by omega) (by omega))
      (by rw [hrC]; exact hedge0) hedgeI
  have hr2 : F2.rCur.isSome = false := by rw [h3, hrC]; cases L <;> rfl
  obtain ⟨F', hcov', hsound, hwin⟩ :=
    mergedT_extract_m1In hg ht hnm1 ht1 hm1_next hinvL hPL h1 h2 hL rfl
      (hdeg (m + L + 1) (by omega) (by omega)) (htri (m + L) (by omega) (by omega))
      (htri (m + L + 1) (by omega) (by omega)) M_ge_2
  rw [hr2] at hsound
  refine ⟨F', hcov', ?_, hwin⟩
  cases L with
  | zero => exact SoundPoolM1In.of_poolLeBool hexit0 hsound
  | succ n => exact SoundPoolM1In.of_poolLeBool hexitI hsound

/-! ## Section 3: Unbounded `m5i` Executors (degree-5 corner, clean sides of ANY length) -/

/-- `DP10` pool right after the `m5i` corner: last pre-corner column (`q_ext_k = qe`, closing
the pending left flank `l`), open-left extraction and the flank-free `mid5` corner bridge. -/
def m5iCornerPool (L4_ge_2 adj_L adj_R l : Bool) (qe qR : ℕ) (P : List DP10) : List DP10 :=
  poolBridgeMid5ToRun false false adj_L adj_R false false
    ((if adj_L && adj_R then 5 else 4) - (if adj_L then 1 else 0) -
      (if adj_R then 1 else 0) - (if false then 1 else 0) - (if false then 1 else 0))
    qR
    (poolExtractRunToOpen6 L4_ge_2 false false false false
      (poolStepCol10 false false false false false false false l false false 0 qe P))

/-- `firstThen a b k = b` for `k ≥ 1`. -/
theorem firstThen_of_pos {α : Type} (a b : α) {k : ℕ} (hk : 0 < k) : firstThen a b k = b := by
  cases k with
  | zero => omega
  | succ n => rfl

/-- **`m5i` left clean strip + corner, unbounded (`m5i_fix_left_corner`).** From the first clean
column (pool `TL.poolAt (cE l)`), `k` conservative columns along the `closedOK` table `TL` —
for EVERY `k` — and the corner bridge `m5i_corner_cleanV10`; the corner pool is dominated by
`TR.poolAt cR` through the Boolean checks `hcornerE` (`k = 0`) / `hcornerI` (`k ≥ 1`). -/
theorem m5i_fix_left_corner {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {k : ℕ} {u5 : Plane} {adj_L adj_R : Bool}
    (hc : M5iCornerGeom C nodeGeom r0 rule t k u5 adj_L adj_R)
    (TL TR : FixPoolTable) (hTL : TL.closedOK = true) (cE : Bool → ℕ) (cI cR : ℕ)
    {F1 : RunFrontier M} (l : Bool)
    (hinv1 : CleanV10Inv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 1 F1) (hr1 : F1.rCur.isSome = l)
    (hP1 : SoundPool10 F1 (TL.poolAt (cE l)))
    (hedgeE : ∀ l, (cE l, cI, consParams l) ∈ TL.edges)
    (hedgeI : (cI, cI, consParams false) ∈ TL.edges)
    (L4_ge_2 : Bool)
    (hcornerE : ∀ l qe qR, qe ≤ 4 → qR ≤ 4 →
      poolLeBool DP10.leBool (TR.poolAt cR)
        (m5iCornerPool L4_ge_2 adj_L adj_R l qe qR (TL.poolAt (cE l))) = true)
    (hcornerI : ∀ qe qR, qe ≤ 4 → qR ≤ 4 →
      poolLeBool DP10.leBool (TR.poolAt cR)
        (m5iCornerPool L4_ge_2 adj_L adj_R false qe qR (TL.poolAt cI)) = true) :
    ∃ Fc : RunFrontier M, Fc.rCur = none ∧
      CleanV10Inv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) (k + 3) Fc ∧ SoundPool10 Fc (TR.poolAt cR) := by
  have hD := hc.hkD
  obtain ⟨F2, hinv2, h1, h2, h3, hP2⟩ :=
    mergedT_conservative_run hg ht hnm1 TL hTL (cE l) cI k (mergedTRunInv_of_clean hinv1)
      hinv1.core.htPrev_spec hinv1.core.hsPrev_spec hP1 (by omega)
      (fun j hj => hc.hdeg (1 + j + 1) (by omega) (by omega) (by omega))
      (fun j hj => hc.htri (1 + j) (by omega))
      (by rw [hr1]; exact hedgeE l) hedgeI
  have hcl2 : CleanV10Inv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) (k + 1) F2 := by
    have h := hinv2.toClean h1 h2 (hc.hdeg (1 + k + 1) (by omega) (by omega) (by omega))
      (hc.htri (1 + k) (by omega)) (hc.htri (1 + k + 1) (by omega))
    rwa [show 1 + k = k + 1 from by omega] at h
  obtain ⟨hu5p, hu5o⟩ := hc.hu5_far F2 hcl2
  obtain ⟨qe, qR, Fc, h4, -, hR4, hrc, hinvc, hPc⟩ :=
    m5i_corner_cleanV10 hg ht hnm1 (m := k + 1) hcl2 hP2 (by omega)
      (hc.hdeg (k + 2) (by omega) (by omega) (by omega)) hc.hdeg_c
      (hc.htri _ (by omega)) (hc.htri _ (by omega)) (hc.htri _ (by omega))
      u5 hc.hu5_nbs hc.hu5_ne hc.hu5_not_pL hc.hu5_not_pR hc.hu5_adjL hc.hu5_adjR hc.hqq
      hu5p hu5o hc.hu5_Wx (fun j h1 h2 => hc.hu5_pR j (by omega) h2)
      (fun j h1 h2 => hc.hu5_qR j (by omega) h2) L4_ge_2
  refine ⟨Fc, hrc, hinvc, ?_⟩
  have hPc' : SoundPool10 Fc (m5iCornerPool L4_ge_2 adj_L adj_R F2.rCur.isSome qe qR
      (TL.poolAt (firstThen (cE l) cI k))) := hPc
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    have hl : F2.rCur.isSome = l := by rw [h3]; exact hr1
    rw [hl] at hPc'
    exact SoundPool10.of_poolLeBool (hcornerE l qe qR h4 hR4) hPc'
  · have hl : F2.rCur.isSome = false := by rw [h3, firstThen_of_pos _ _ hk]; rfl
    rw [hl, firstThen_of_pos _ _ hk] at hPc'
    exact SoundPool10.of_poolLeBool (hcornerI qe qR h4 hR4) hPc'

/-- **Degree-6 fifth neighbor of an `m5i` corner (`m5iCornerGeom_u5_deg_six`).** By
`OuterLawA.m5i_deg_u5_six_hex_forcing`, if the fifth neighbor `u_5` of the corner has degree `6`
then it is adjacent to BOTH corner apices (`adj_L = adj_R = true`). -/
theorem m5iCornerGeom_u5_deg_six {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {k : ℕ} {u5 : Plane} {adj_L adj_R : Bool}
    (hc : M5iCornerGeom C nodeGeom r0 rule t k u5 adj_L adj_R)
    (hdeg6 : (unitNbs M.X u5).card = 6) : adj_L = true ∧ adj_R = true := by
  have hD := hc.hkD
  have h := Erdos1066.Lower19_72.OuterLawA.m5i_deg_u5_six_hex_forcing (C := C)
    (r := (cycShift (numIntervals_pos C) r0 t)) (c := k + 3) (u5 := u5) (by omega) (by omega) (hg.hT_bound t ht hnm1)
    (hc.htri (k + 2) (by omega)) (hc.htri (k + 3) (by omega)) hc.hu5_nbs
    ⟨hc.hu5_ne.1, hc.hu5_ne.2.2.1, hc.hu5_ne.2.2.2.1, hc.hu5_ne.2.2.2.2⟩ hdeg6
  exact ⟨hc.hu5_adjL.mp h.1.1, hc.hu5_adjR.mp h.1.2⟩

/-- **Degree bound of the fifth neighbor (`m5iCornerGeom_u5_deg_le_five`).** Unless `u_5` is
adjacent to both corner apices, its degree is at most `5` (`deg_le_six` + hexagon forcing). -/
theorem m5iCornerGeom_u5_deg_le_five {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {k : ℕ} {u5 : Plane} {adj_L adj_R : Bool}
    (hc : M5iCornerGeom C nodeGeom r0 rule t k u5 adj_L adj_R)
    (hadj : (adj_L && adj_R) = false) : (unitNbs M.X u5).card ≤ 5 := by
  have hu5X : u5 ∈ M.X := by
    have hmem : u5 ∈ unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (k + 3)) := by rw [hc.hu5_nbs]; simp
    exact (Finset.mem_filter.mp hmem).1
  have h6 := M.deg_le_six hu5X
  by_contra hlt
  have hd6 : (unitNbs M.X u5).card = 6 := by omega
  obtain ⟨hL, hR⟩ := m5iCornerGeom_u5_deg_six hg ht hnm1 hc hd6
  rw [hL, hR] at hadj
  cases hadj

/-- **Unbounded `m5i` executor, `.std → .std` (`m5i_v10_fixpoint_winInv2_step_std_std`).** Across an `m5i` interval (`M5iCornerGeom`: degree-5 corner `p_{k+3}`, `D ≥ k + 5`)
with clean sides of ANY length (every `k`, every `D`): first column, left clean strip along
the `closedOK` table `TL`, corner bridge, right clean strip along the `closedOK` table `TR`, exit
to a standard junction (`em_out ≠ 2`). All domination checks are Boolean `poolLeBool` checks. -/
theorem m5i_v10_fixpoint_winInv2_step_std_std {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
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
    {k : ℕ} {u5 : Plane} {adj_L adj_R : Bool}
    (hc : M5iCornerGeom C nodeGeom r0 rule t k u5 adj_L adj_R)
    (hq12 : em_in = 1 → t ≠ 0 → ∀ u ∈ M.X, dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 1) u = 1 →
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 2) u = 1 → u = ivP C (cycShift (numIntervals_pos C) r0 t) 2)
    (TL TR : FixPoolTable) (hTL : TL.closedOK = true) (hTR : TR.closedOK = true)
    (cE : Bool → ℕ) (cI cR cRI : ℕ)
    (hinit : ∀ l q, (l = true → em_in = 1 ∧ t ≠ 0) → q ≤ 3 →
      poolLeBool DP10.leBool (TL.poolAt (cE l))
        (poolInitRunFromFrontier tL_in tL_in l q
          (poolPrepNonM1 tL_in true (t == 0) em_in P)) = true)
    (hedgeE : ∀ l, (cE l, cI, consParams l) ∈ TL.edges)
    (hedgeI : (cI, cI, consParams false) ∈ TL.edges)
    (hedgeR0 : (cR, cRI, consParams false) ∈ TR.edges)
    (hedgeRI : (cRI, cRI, consParams false) ∈ TR.edges)
    (L4_ge_2 : Bool)
    (hcornerE : ∀ l qe qR, qe ≤ 4 → qR ≤ 4 →
      poolLeBool DP10.leBool (TR.poolAt cR)
        (m5iCornerPool L4_ge_2 adj_L adj_R l qe qR (TL.poolAt (cE l))) = true)
    (hcornerI : ∀ qe qR, qe ≤ 4 → qR ≤ 4 →
      poolLeBool DP10.leBool (TR.poolAt cR)
        (m5iCornerPool L4_ge_2 adj_L adj_R false qe qR (TL.poolAt cI)) = true)
    (M_ge_2 st3 : Bool) {em_out : Nat} (hem2 : em_out ≠ 2) (P_exit : List DP13)
    (hexit0 : poolLeBool DP13.leBool P_exit
      (poolExtractRunToFrontier M_ge_2 false false false false st3 false 0 (TR.poolAt cR)) = true)
    (hexitI : poolLeBool DP13.leBool P_exit
      (poolExtractRunToFrontier M_ge_2 false false false false st3 false 0 (TR.poolAt cRI)) =
        true) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F') ∧
      SoundJuncPool (.std F') (.std P_exit) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') := by
  have hD := hc.hkD
  obtain ⟨has_L1, q1, F1, hL, hq1, hr1, hinv1, hP1⟩ :=
    cleanV10_firstCol_std hg hcf ht hnm1 hcov hP hinv (by omega)
      (hc.hdeg 1 le_rfl (by omega) (by omega)) (hc.hdeg 2 (by omega) (by omega) (by omega))
      hc.htri hq12
  obtain ⟨Fc, hrc, hinvc, hPc⟩ :=
    m5i_fix_left_corner hg ht hnm1 hc TL TR hTL cE cI cR has_L1 hinv1 hr1
      (SoundPool10.of_poolLeBool (hinit has_L1 q1 hL hq1) hP1) hedgeE hedgeI L4_ge_2
      hcornerE hcornerI
  exact cons_tail_std hg hcf ht hnm1 TR hTR cR cRI (mergedTRunInv_of_clean hinvc)
    hinvc.core.htPrev_spec hinvc.core.hsPrev_spec hrc hPc (by omega)
    (fun j h1 h2 => hc.hdeg j (by omega) h2 (by omega)) (fun j _ h2 => hc.htri j h2)
    hedgeR0 hedgeRI M_ge_2 st3 hem2 P_exit hexit0 hexitI

/-- **Unbounded `m5i` executor, `.std → .m1In` (`m5i_v10_fixpoint_winInv2_step_std_m1In`).** Across an `m5i` interval (`M5iCornerGeom`: degree-5 corner `p_{k+3}`, `D ≥ k + 5`)
with clean sides of ANY length (every `k`, every `D`): first column, left clean strip along
the `closedOK` table `TL`, corner bridge, right clean strip along the `closedOK` table `TR`, exit
into an `M1` junction (`em_out = 2`). All domination checks are Boolean `poolLeBool` checks. -/
theorem m5i_v10_fixpoint_winInv2_step_std_m1In {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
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
    {k : ℕ} {u5 : Plane} {adj_L adj_R : Bool}
    (hc : M5iCornerGeom C nodeGeom r0 rule t k u5 adj_L adj_R)
    (hq12 : em_in = 1 → t ≠ 0 → ∀ u ∈ M.X, dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 1) u = 1 →
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 2) u = 1 → u = ivP C (cycShift (numIntervals_pos C) r0 t) 2)
    (TL TR : FixPoolTable) (hTL : TL.closedOK = true) (hTR : TR.closedOK = true)
    (cE : Bool → ℕ) (cI cR cRI : ℕ)
    (hinit : ∀ l q, (l = true → em_in = 1 ∧ t ≠ 0) → q ≤ 3 →
      poolLeBool DP10.leBool (TL.poolAt (cE l))
        (poolInitRunFromFrontier tL_in tL_in l q
          (poolPrepNonM1 tL_in true (t == 0) em_in P)) = true)
    (hedgeE : ∀ l, (cE l, cI, consParams l) ∈ TL.edges)
    (hedgeI : (cI, cI, consParams false) ∈ TL.edges)
    (hedgeR0 : (cR, cRI, consParams false) ∈ TR.edges)
    (hedgeRI : (cRI, cRI, consParams false) ∈ TR.edges)
    (L4_ge_2 : Bool)
    (hcornerE : ∀ l qe qR, qe ≤ 4 → qR ≤ 4 →
      poolLeBool DP10.leBool (TR.poolAt cR)
        (m5iCornerPool L4_ge_2 adj_L adj_R l qe qR (TL.poolAt (cE l))) = true)
    (hcornerI : ∀ qe qR, qe ≤ 4 → qR ≤ 4 →
      poolLeBool DP10.leBool (TR.poolAt cR)
        (m5iCornerPool L4_ge_2 adj_L adj_R false qe qR (TL.poolAt cI)) = true)
    (ht1 : t + 1 < rule.nodes.length)
    (hm1_next : (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true)
    (M_ge_2 : Bool) (P_exit : List DP13)
    (hexit0 : poolLeBool DP13.leBool P_exit
      (poolExtractRunToM1In M_ge_2 false false false false true (TR.poolAt cR)) = true)
    (hexitI : poolLeBool DP13.leBool P_exit
      (poolExtractRunToM1In M_ge_2 false false false false true (TR.poolAt cRI)) = true) :
    ∃ Fmi' : M1InFrontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In Fmi') ∧
      SoundJuncPool (.m1In Fmi') (.std P_exit) ∧
      WinInv2 C nodeGeom r0 rule 2 (t + 1) (.m1In Fmi') := by
  have hD := hc.hkD
  obtain ⟨has_L1, q1, F1, hL, hq1, hr1, hinv1, hP1⟩ :=
    cleanV10_firstCol_std hg hcf ht hnm1 hcov hP hinv (by omega)
      (hc.hdeg 1 le_rfl (by omega) (by omega)) (hc.hdeg 2 (by omega) (by omega) (by omega))
      hc.htri hq12
  obtain ⟨Fc, hrc, hinvc, hPc⟩ :=
    m5i_fix_left_corner hg ht hnm1 hc TL TR hTL cE cI cR has_L1 hinv1 hr1
      (SoundPool10.of_poolLeBool (hinit has_L1 q1 hL hq1) hP1) hedgeE hedgeI L4_ge_2
      hcornerE hcornerI
  exact cons_tail_m1In hg ht hnm1 ht1 hm1_next TR hTR cR cRI (mergedTRunInv_of_clean hinvc)
    hinvc.core.htPrev_spec hinvc.core.hsPrev_spec hrc hPc (by omega)
    (fun j h1 h2 => hc.hdeg j (by omega) h2 (by omega)) (fun j _ h2 => hc.htri j h2)
    hedgeR0 hedgeRI M_ge_2 P_exit hexit0 hexitI

/-- **Unbounded `m5i` executor, `.m1 → .std` (`m5i_v10_fixpoint_winInv2_step_m1_std`).** Across an `m5i` interval (`M5iCornerGeom`: degree-5 corner `p_{k+3}`, `D ≥ k + 5`)
with clean sides of ANY length (every `k`, every `D`): first column, left clean strip along
the `closedOK` table `TL`, corner bridge, right clean strip along the `closedOK` table `TR`, exit
to a standard junction (`em_out ≠ 2`). All domination checks are Boolean `poolLeBool` checks. -/
theorem m5i_v10_fixpoint_winInv2_step_m1_std {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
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
    {k : ℕ} {u5 : Plane} {adj_L adj_R : Bool}
    (hc : M5iCornerGeom C nodeGeom r0 rule t k u5 adj_L adj_R)
    (in_m1_sel st1_is_2 : Bool) (qb_ext : ℕ)
    (hqb : in_m1_sel = true →
      (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) \ {ivP C (cycShift (numIntervals_pos C) r0 t) 0, ivP C (cycShift (numIntervals_pos C) r0 t) 1, ivQ C (cycShift (numIntervals_pos C) r0 t) 1}).card ≤ qb_ext)
    (TL TR : FixPoolTable) (hTL : TL.closedOK = true) (hTR : TR.closedOK = true)
    (cE : Bool → ℕ) (cI cR cRI : ℕ)
    (hinit : ∀ q, q ≤ 3 →
      poolLeBool DP10.leBool (TL.poolAt (cE false))
        (poolInitRunFromM1 in_m1_sel false st1_is_2 q qb_ext P) = true)
    (hedgeE : ∀ l, (cE l, cI, consParams l) ∈ TL.edges)
    (hedgeI : (cI, cI, consParams false) ∈ TL.edges)
    (hedgeR0 : (cR, cRI, consParams false) ∈ TR.edges)
    (hedgeRI : (cRI, cRI, consParams false) ∈ TR.edges)
    (L4_ge_2 : Bool)
    (hcornerE : ∀ l qe qR, qe ≤ 4 → qR ≤ 4 →
      poolLeBool DP10.leBool (TR.poolAt cR)
        (m5iCornerPool L4_ge_2 adj_L adj_R l qe qR (TL.poolAt (cE l))) = true)
    (hcornerI : ∀ qe qR, qe ≤ 4 → qR ≤ 4 →
      poolLeBool DP10.leBool (TR.poolAt cR)
        (m5iCornerPool L4_ge_2 adj_L adj_R false qe qR (TL.poolAt cI)) = true)
    (M_ge_2 st3 : Bool) {em_out : Nat} (hem2 : em_out ≠ 2) (P_exit : List DP13)
    (hexit0 : poolLeBool DP13.leBool P_exit
      (poolExtractRunToFrontier M_ge_2 false false false false st3 false 0 (TR.poolAt cR)) = true)
    (hexitI : poolLeBool DP13.leBool P_exit
      (poolExtractRunToFrontier M_ge_2 false false false false st3 false 0 (TR.poolAt cRI)) =
        true) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F') ∧
      SoundJuncPool (.std F') (.std P_exit) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') := by
  have hD := hc.hkD
  obtain ⟨q1, F1, hq1, hr1, hinv1, hP1⟩ :=
    cleanV10_init_fromM1 hg hcf ht hnm1 hcov hP hinv (by omega)
      (hc.hdeg 1 le_rfl (by omega) (by omega)) (hc.hdeg 2 (by omega) (by omega) (by omega))
      hc.htri in_m1_sel st1_is_2 qb_ext hqb
  obtain ⟨Fc, hrc, hinvc, hPc⟩ :=
    m5i_fix_left_corner hg ht hnm1 hc TL TR hTL cE cI cR false hinv1 (by rw [hr1]; rfl)
      (SoundPool10.of_poolLeBool (hinit q1 hq1) hP1) hedgeE hedgeI L4_ge_2
      hcornerE hcornerI
  exact cons_tail_std hg hcf ht hnm1 TR hTR cR cRI (mergedTRunInv_of_clean hinvc)
    hinvc.core.htPrev_spec hinvc.core.hsPrev_spec hrc hPc (by omega)
    (fun j h1 h2 => hc.hdeg j (by omega) h2 (by omega)) (fun j _ h2 => hc.htri j h2)
    hedgeR0 hedgeRI M_ge_2 st3 hem2 P_exit hexit0 hexitI

/-- **Unbounded `m5i` executor, `.m1 → .m1In` (`m5i_v10_fixpoint_winInv2_step_m1_m1In`).** Across an `m5i` interval (`M5iCornerGeom`: degree-5 corner `p_{k+3}`, `D ≥ k + 5`)
with clean sides of ANY length (every `k`, every `D`): first column, left clean strip along
the `closedOK` table `TL`, corner bridge, right clean strip along the `closedOK` table `TR`, exit
into an `M1` junction (`em_out = 2`). All domination checks are Boolean `poolLeBool` checks. -/
theorem m5i_v10_fixpoint_winInv2_step_m1_m1In {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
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
    {k : ℕ} {u5 : Plane} {adj_L adj_R : Bool}
    (hc : M5iCornerGeom C nodeGeom r0 rule t k u5 adj_L adj_R)
    (in_m1_sel st1_is_2 : Bool) (qb_ext : ℕ)
    (hqb : in_m1_sel = true →
      (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) \ {ivP C (cycShift (numIntervals_pos C) r0 t) 0, ivP C (cycShift (numIntervals_pos C) r0 t) 1, ivQ C (cycShift (numIntervals_pos C) r0 t) 1}).card ≤ qb_ext)
    (TL TR : FixPoolTable) (hTL : TL.closedOK = true) (hTR : TR.closedOK = true)
    (cE : Bool → ℕ) (cI cR cRI : ℕ)
    (hinit : ∀ q, q ≤ 3 →
      poolLeBool DP10.leBool (TL.poolAt (cE false))
        (poolInitRunFromM1 in_m1_sel false st1_is_2 q qb_ext P) = true)
    (hedgeE : ∀ l, (cE l, cI, consParams l) ∈ TL.edges)
    (hedgeI : (cI, cI, consParams false) ∈ TL.edges)
    (hedgeR0 : (cR, cRI, consParams false) ∈ TR.edges)
    (hedgeRI : (cRI, cRI, consParams false) ∈ TR.edges)
    (L4_ge_2 : Bool)
    (hcornerE : ∀ l qe qR, qe ≤ 4 → qR ≤ 4 →
      poolLeBool DP10.leBool (TR.poolAt cR)
        (m5iCornerPool L4_ge_2 adj_L adj_R l qe qR (TL.poolAt (cE l))) = true)
    (hcornerI : ∀ qe qR, qe ≤ 4 → qR ≤ 4 →
      poolLeBool DP10.leBool (TR.poolAt cR)
        (m5iCornerPool L4_ge_2 adj_L adj_R false qe qR (TL.poolAt cI)) = true)
    (ht1 : t + 1 < rule.nodes.length)
    (hm1_next : (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true)
    (M_ge_2 : Bool) (P_exit : List DP13)
    (hexit0 : poolLeBool DP13.leBool P_exit
      (poolExtractRunToM1In M_ge_2 false false false false true (TR.poolAt cR)) = true)
    (hexitI : poolLeBool DP13.leBool P_exit
      (poolExtractRunToM1In M_ge_2 false false false false true (TR.poolAt cRI)) = true) :
    ∃ Fmi' : M1InFrontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In Fmi') ∧
      SoundJuncPool (.m1In Fmi') (.std P_exit) ∧
      WinInv2 C nodeGeom r0 rule 2 (t + 1) (.m1In Fmi') := by
  have hD := hc.hkD
  obtain ⟨q1, F1, hq1, hr1, hinv1, hP1⟩ :=
    cleanV10_init_fromM1 hg hcf ht hnm1 hcov hP hinv (by omega)
      (hc.hdeg 1 le_rfl (by omega) (by omega)) (hc.hdeg 2 (by omega) (by omega) (by omega))
      hc.htri in_m1_sel st1_is_2 qb_ext hqb
  obtain ⟨Fc, hrc, hinvc, hPc⟩ :=
    m5i_fix_left_corner hg ht hnm1 hc TL TR hTL cE cI cR false hinv1 (by rw [hr1]; rfl)
      (SoundPool10.of_poolLeBool (hinit q1 hq1) hP1) hedgeE hedgeI L4_ge_2
      hcornerE hcornerI
  exact cons_tail_m1In hg ht hnm1 ht1 hm1_next TR hTR cR cRI (mergedTRunInv_of_clean hinvc)
    hinvc.core.htPrev_spec hinvc.core.hsPrev_spec hrc hPc (by omega)
    (fun j h1 h2 => hc.hdeg j (by omega) h2 (by omega)) (fun j _ h2 => hc.htri j h2)
    hedgeR0 hedgeRI M_ge_2 P_exit hexit0 hexitI

/-! ## Section 4: Unbounded `mnti` Executors (non-triangular edge, clean sides of ANY length) -/

/-- The `v10` parameters of a conservative column with an explicit `q_ext_k = q`. -/
def consParamsQ (l : Bool) (q : ℕ) : RunColParams :=
  ⟨false, false, false, false, false, false, false, l, false, false, 0, q⟩

/-- **Unbounded `mnti` left clean run (`mnti_left_fixrun`).** `L` conservative columns of the
`mnti` left invariant `MntiLeftInv` (reserved set `R` kept un-charged) along a `closedOK` table,
for EVERY `L`: the fixed-point form of `OuterMntiExec.mnti_left_run`. -/
theorem mnti_left_fixrun {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (T : FixPoolTable) (hT : T.closedOK = true) (cI : ℕ) :
    ∀ (L : ℕ) (cE : ℕ) {E : ℕ} {R : Finset Plane} {m : ℕ} {F : RunFrontier M},
      MntiLeftInv C nodeGeom r0 rule t E m R F → SoundPool10 F (T.poolAt cE) → m + L + 2 ≤ E →
      (∀ j, m + 1 ≤ j → j ≤ m + L + 1 → (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4) →
      (∀ j, m ≤ j → j ≤ m + L + 1 → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j)) →
      (∀ q, q ≤ 3 → (cE, cI, consParamsQ F.rCur.isSome q) ∈ T.edges) →
      (∀ q, q ≤ 3 → (cI, cI, consParamsQ false q) ∈ T.edges) →
      ∃ F' : RunFrontier M, F'.rCur.isSome = (F.rCur.isSome && decide (L = 0)) ∧
        MntiLeftInv C nodeGeom r0 rule t E (m + L) R F' ∧ SoundPool10 F' (T.poolAt (firstThen cE cI L)) := by
  intro L
  induction L with
  | zero =>
    intro cE E R m F hinv hP _ _ _ _ _
    exact ⟨F, by simp, hinv, hP⟩
  | succ n ih =>
    intro cE E R m F hinv hP hmE hdeg htri hedgeE hedgeI
    obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, te, qe, S, -, hqe, hflags, hrN, hinv1, -⟩ :=
      mnti_left_step hg ht hnm1 hinv hP (by omega)
        (hdeg (m + 1) le_rfl (by omega)) (hdeg (m + 2) (by omega) (by omega))
        (htri m le_rfl (by omega)) (htri (m + 1) (by omega) (by omega))
        (htri (m + 2) (by omega) (by omega))
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hflags
    have hP1 : SoundPool10 S.nextFrontier (T.poolAt cI) :=
      soundPool10_of_checkFixEdge_eq S (p := consParamsQ F.rCur.isSome qe) rfl hP
        (T.edge_sound hT (hedgeE qe hqe))
    obtain ⟨F', hr', hinv', hP'⟩ :=
      ih cI hinv1 hP1 (by omega) (fun j h1 h2 => hdeg j (by omega) (by omega))
        (fun j h1 h2 => htri j (by omega) (by omega)) (by rw [hrN]; exact hedgeI) hedgeI
    refine ⟨F', ?_, ?_, ?_⟩
    · rw [hr', hrN]; simp
    · rwa [show m + (n + 1) = m + 1 + n from by omega]
    · have hft : firstThen cI cI n = cI := by cases n <;> rfl
      rw [hft] at hP'
      exact hP'

/-- `DP10` pool right after the `mnti` corner: last pre-corner column, open-left extraction and
the two `midnt` bridges across the non-triangular edge. -/
def mntiCornerPool (L4_ge_2 aqL aw aqR l : Bool) (qe ea eb qR : ℕ) (P : List DP10) :
    List DP10 :=
  poolBridgeMidNtToRun false aw aqR false eb qR
    (poolBridgeMidNtStepA false false aqL false ea
      (poolExtractRunToOpen6 L4_ge_2 false false false false
        (poolStepCol10 false false false false false false false l false false 0 qe P)))

/-- **`mnti` left clean strip + corner, unbounded (`mnti_fix_left_corner`).** From the first
left column (pool `TL.poolAt (cE l)`), `k` conservative columns along the `closedOK` table `TL`
(`mnti_left_fixrun`, EVERY `k`) and the corner bridge `mnti_corner_cleanV10`; the corner pool is
dominated by `TR.poolAt cR` through the Boolean checks `hcornerE` (`k = 0`) / `hcornerI`. -/
theorem mnti_fix_left_corner {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {k : ℕ} {wA wB : Plane} {aqL aw aqR : Bool}
    (hc : MntiCornerGeom C nodeGeom r0 rule t k wA wB aqL aw aqR)
    (TL TR : FixPoolTable) (hTL : TL.closedOK = true) (cE : Bool → ℕ) (cI cR : ℕ)
    {F1 : RunFrontier M} (l : Bool)
    (hinv1 : MntiLeftInv C nodeGeom r0 rule t (k + 3) 1 (mntiRes C (cycShift (numIntervals_pos C) r0 t) (k + 3) wA wB) F1)
    (hr1 : F1.rCur.isSome = l)
    (hP1 : SoundPool10 F1 (TL.poolAt (cE l)))
    (hedgeE : ∀ l q, q ≤ 3 → (cE l, cI, consParamsQ l q) ∈ TL.edges)
    (hedgeI : ∀ q, q ≤ 3 → (cI, cI, consParamsQ false q) ∈ TL.edges)
    (L4_ge_2 : Bool)
    (hcornerE : ∀ l qe ea eb qR, qe ≤ 4 →
      ea + 1 + (if aqL then 1 else 0) + (if aw then 1 else 0) ≤ 5 →
      eb + 1 + (if aw then 1 else 0) + (if aqR then 1 else 0) ≤ 5 → qR ≤ 4 →
      poolLeBool DP10.leBool (TR.poolAt cR)
        (mntiCornerPool L4_ge_2 aqL aw aqR l qe ea eb qR (TL.poolAt (cE l))) = true)
    (hcornerI : ∀ qe ea eb qR, qe ≤ 4 →
      ea + 1 + (if aqL then 1 else 0) + (if aw then 1 else 0) ≤ 5 →
      eb + 1 + (if aw then 1 else 0) + (if aqR then 1 else 0) ≤ 5 → qR ≤ 4 →
      poolLeBool DP10.leBool (TR.poolAt cR)
        (mntiCornerPool L4_ge_2 aqL aw aqR false qe ea eb qR (TL.poolAt cI)) = true) :
    ∃ Fc : RunFrontier M, Fc.rCur = none ∧
      CleanV10Inv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) (k + 4) Fc ∧ SoundPool10 Fc (TR.poolAt cR) := by
  classical
  have hD := hc.hkD
  obtain ⟨hsepD, hwAWx, hwBWx⟩ := mntiCornerGeom_Wx hg hcf ht hnm1 hc
  obtain ⟨F2, hr2, hinv2, hP2⟩ :=
    mnti_left_fixrun hg ht hnm1 TL hTL cI k (cE l) hinv1 hP1 (by omega)
      (fun j h1 h2 => hc.hdeg j (by omega) (by omega))
      (fun j h1 h2 => hc.htri j (by omega) (by omega))
      (by rw [hr1]; exact hedgeE l) hedgeI
  rw [show 1 + k = k + 1 from by omega] at hinv2
  obtain ⟨qe, ea, eb, qR, Fc, h4, -, ha, hb, hR4, hrc, hinvc, hPc⟩ :=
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
  refine ⟨Fc, hrc, hinvc, ?_⟩
  have hPc' : SoundPool10 Fc (mntiCornerPool L4_ge_2 aqL aw aqR F2.rCur.isSome qe ea eb qR
      (TL.poolAt (firstThen (cE l) cI k))) := hPc
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    have hl : F2.rCur.isSome = l := by rw [hr2, hr1]; simp
    rw [hl] at hPc'
    exact SoundPool10.of_poolLeBool (hcornerE l qe ea eb qR h4 ha hb hR4) hPc'
  · have hl : F2.rCur.isSome = false := by
      rw [hr2]
      have hk0 : decide (k = 0) = false := by simp; omega
      rw [hk0, Bool.and_false]
    rw [hl, firstThen_of_pos _ _ hk] at hPc'
    exact SoundPool10.of_poolLeBool (hcornerI qe ea eb qR h4 ha hb hR4) hPc'

/-- **Unbounded `mnti` executor, `.std → .std` (`mnti_v10_fixpoint_winInv2_step_std_std`).** Across an `mnti` interval (`MntiCornerGeom`: non-triangular edge `k + 3`, `D ≥ k + 6`)
with clean sides of ANY length (every `k`, every `D`): first column, left clean strip along
the `closedOK` table `TL`, corner bridge, right clean strip along the `closedOK` table `TR`, exit
to a standard junction (`em_out ≠ 2`). All domination checks are Boolean `poolLeBool` checks. -/
theorem mnti_v10_fixpoint_winInv2_step_std_std {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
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
    {k : ℕ} {wA wB : Plane} {aqL aw aqR : Bool}
    (hc : MntiCornerGeom C nodeGeom r0 rule t k wA wB aqL aw aqR)
    (hq12 : em_in = 1 → t ≠ 0 → ∀ u ∈ M.X, dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 1) u = 1 →
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 2) u = 1 → u = ivP C (cycShift (numIntervals_pos C) r0 t) 2)
    (TL TR : FixPoolTable) (hTL : TL.closedOK = true) (hTR : TR.closedOK = true)
    (cE : Bool → ℕ) (cI cR cRI : ℕ)
    (hinit : ∀ l q, (l = true → em_in = 1 ∧ t ≠ 0) → q ≤ 3 →
      poolLeBool DP10.leBool (TL.poolAt (cE l))
        (poolInitRunFromFrontier tL_in tL_in l q
          (poolPrepNonM1 tL_in true (t == 0) em_in P)) = true)
    (hedgeE : ∀ l q, q ≤ 3 → (cE l, cI, consParamsQ l q) ∈ TL.edges)
    (hedgeI : ∀ q, q ≤ 3 → (cI, cI, consParamsQ false q) ∈ TL.edges)
    (hedgeR0 : (cR, cRI, consParams false) ∈ TR.edges)
    (hedgeRI : (cRI, cRI, consParams false) ∈ TR.edges)
    (L4_ge_2 : Bool)
    (hcornerE : ∀ l qe ea eb qR, qe ≤ 4 →
      ea + 1 + (if aqL then 1 else 0) + (if aw then 1 else 0) ≤ 5 →
      eb + 1 + (if aw then 1 else 0) + (if aqR then 1 else 0) ≤ 5 → qR ≤ 4 →
      poolLeBool DP10.leBool (TR.poolAt cR)
        (mntiCornerPool L4_ge_2 aqL aw aqR l qe ea eb qR (TL.poolAt (cE l))) = true)
    (hcornerI : ∀ qe ea eb qR, qe ≤ 4 →
      ea + 1 + (if aqL then 1 else 0) + (if aw then 1 else 0) ≤ 5 →
      eb + 1 + (if aw then 1 else 0) + (if aqR then 1 else 0) ≤ 5 → qR ≤ 4 →
      poolLeBool DP10.leBool (TR.poolAt cR)
        (mntiCornerPool L4_ge_2 aqL aw aqR false qe ea eb qR (TL.poolAt cI)) = true)
    (M_ge_2 st3 : Bool) {em_out : Nat} (hem2 : em_out ≠ 2) (P_exit : List DP13)
    (hexit0 : poolLeBool DP13.leBool P_exit
      (poolExtractRunToFrontier M_ge_2 false false false false st3 false 0 (TR.poolAt cR)) = true)
    (hexitI : poolLeBool DP13.leBool P_exit
      (poolExtractRunToFrontier M_ge_2 false false false false st3 false 0 (TR.poolAt cRI)) =
        true) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F') ∧
      SoundJuncPool (.std F') (.std P_exit) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') := by
  have hD := hc.hkD
  obtain ⟨hR, hRsep⟩ := mntiCornerGeom_res hg ht hnm1 hc
  obtain ⟨has_L1, q1, F1, hL, hq1, hr1, hinv1, hP1⟩ :=
    mnti_firstCol_std hg hcf ht hnm1 hcov hP hinv (E := k + 3) (by omega) (by omega) hR hRsep
      (hc.hdeg 1 le_rfl (by omega)) (hc.hdeg 2 (by omega) (by omega))
      (fun j hj => hc.htri j (by omega) (by omega)) hq12
  obtain ⟨Fc, hrc, hinvc, hPc⟩ :=
    mnti_fix_left_corner hg hcf ht hnm1 hc TL TR hTL cE cI cR has_L1 hinv1 hr1
      (SoundPool10.of_poolLeBool (hinit has_L1 q1 hL hq1) hP1) hedgeE hedgeI L4_ge_2
      hcornerE hcornerI
  exact cons_tail_std hg hcf ht hnm1 TR hTR cR cRI (mergedTRunInv_of_clean hinvc)
    hinvc.core.htPrev_spec hinvc.core.hsPrev_spec hrc hPc (by omega)
    (fun j h1 h2 => hc.hdeg j (by omega) h2) (fun j h1 h2 => hc.htri j h2 (by omega))
    hedgeR0 hedgeRI M_ge_2 st3 hem2 P_exit hexit0 hexitI

/-- **Unbounded `mnti` executor, `.std → .m1In` (`mnti_v10_fixpoint_winInv2_step_std_m1In`).** Across an `mnti` interval (`MntiCornerGeom`: non-triangular edge `k + 3`, `D ≥ k + 6`)
with clean sides of ANY length (every `k`, every `D`): first column, left clean strip along
the `closedOK` table `TL`, corner bridge, right clean strip along the `closedOK` table `TR`, exit
into an `M1` junction (`em_out = 2`). All domination checks are Boolean `poolLeBool` checks. -/
theorem mnti_v10_fixpoint_winInv2_step_std_m1In {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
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
    {k : ℕ} {wA wB : Plane} {aqL aw aqR : Bool}
    (hc : MntiCornerGeom C nodeGeom r0 rule t k wA wB aqL aw aqR)
    (hq12 : em_in = 1 → t ≠ 0 → ∀ u ∈ M.X, dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 1) u = 1 →
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 2) u = 1 → u = ivP C (cycShift (numIntervals_pos C) r0 t) 2)
    (TL TR : FixPoolTable) (hTL : TL.closedOK = true) (hTR : TR.closedOK = true)
    (cE : Bool → ℕ) (cI cR cRI : ℕ)
    (hinit : ∀ l q, (l = true → em_in = 1 ∧ t ≠ 0) → q ≤ 3 →
      poolLeBool DP10.leBool (TL.poolAt (cE l))
        (poolInitRunFromFrontier tL_in tL_in l q
          (poolPrepNonM1 tL_in true (t == 0) em_in P)) = true)
    (hedgeE : ∀ l q, q ≤ 3 → (cE l, cI, consParamsQ l q) ∈ TL.edges)
    (hedgeI : ∀ q, q ≤ 3 → (cI, cI, consParamsQ false q) ∈ TL.edges)
    (hedgeR0 : (cR, cRI, consParams false) ∈ TR.edges)
    (hedgeRI : (cRI, cRI, consParams false) ∈ TR.edges)
    (L4_ge_2 : Bool)
    (hcornerE : ∀ l qe ea eb qR, qe ≤ 4 →
      ea + 1 + (if aqL then 1 else 0) + (if aw then 1 else 0) ≤ 5 →
      eb + 1 + (if aw then 1 else 0) + (if aqR then 1 else 0) ≤ 5 → qR ≤ 4 →
      poolLeBool DP10.leBool (TR.poolAt cR)
        (mntiCornerPool L4_ge_2 aqL aw aqR l qe ea eb qR (TL.poolAt (cE l))) = true)
    (hcornerI : ∀ qe ea eb qR, qe ≤ 4 →
      ea + 1 + (if aqL then 1 else 0) + (if aw then 1 else 0) ≤ 5 →
      eb + 1 + (if aw then 1 else 0) + (if aqR then 1 else 0) ≤ 5 → qR ≤ 4 →
      poolLeBool DP10.leBool (TR.poolAt cR)
        (mntiCornerPool L4_ge_2 aqL aw aqR false qe ea eb qR (TL.poolAt cI)) = true)
    (ht1 : t + 1 < rule.nodes.length)
    (hm1_next : (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true)
    (M_ge_2 : Bool) (P_exit : List DP13)
    (hexit0 : poolLeBool DP13.leBool P_exit
      (poolExtractRunToM1In M_ge_2 false false false false true (TR.poolAt cR)) = true)
    (hexitI : poolLeBool DP13.leBool P_exit
      (poolExtractRunToM1In M_ge_2 false false false false true (TR.poolAt cRI)) = true) :
    ∃ Fmi' : M1InFrontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In Fmi') ∧
      SoundJuncPool (.m1In Fmi') (.std P_exit) ∧
      WinInv2 C nodeGeom r0 rule 2 (t + 1) (.m1In Fmi') := by
  have hD := hc.hkD
  obtain ⟨hR, hRsep⟩ := mntiCornerGeom_res hg ht hnm1 hc
  obtain ⟨has_L1, q1, F1, hL, hq1, hr1, hinv1, hP1⟩ :=
    mnti_firstCol_std hg hcf ht hnm1 hcov hP hinv (E := k + 3) (by omega) (by omega) hR hRsep
      (hc.hdeg 1 le_rfl (by omega)) (hc.hdeg 2 (by omega) (by omega))
      (fun j hj => hc.htri j (by omega) (by omega)) hq12
  obtain ⟨Fc, hrc, hinvc, hPc⟩ :=
    mnti_fix_left_corner hg hcf ht hnm1 hc TL TR hTL cE cI cR has_L1 hinv1 hr1
      (SoundPool10.of_poolLeBool (hinit has_L1 q1 hL hq1) hP1) hedgeE hedgeI L4_ge_2
      hcornerE hcornerI
  exact cons_tail_m1In hg ht hnm1 ht1 hm1_next TR hTR cR cRI (mergedTRunInv_of_clean hinvc)
    hinvc.core.htPrev_spec hinvc.core.hsPrev_spec hrc hPc (by omega)
    (fun j h1 h2 => hc.hdeg j (by omega) h2) (fun j h1 h2 => hc.htri j h2 (by omega))
    hedgeR0 hedgeRI M_ge_2 P_exit hexit0 hexitI

/-- **Unbounded `mnti` executor, `.m1 → .std` (`mnti_v10_fixpoint_winInv2_step_m1_std`).** Across an `mnti` interval (`MntiCornerGeom`: non-triangular edge `k + 3`, `D ≥ k + 6`)
with clean sides of ANY length (every `k`, every `D`): first column, left clean strip along
the `closedOK` table `TL`, corner bridge, right clean strip along the `closedOK` table `TR`, exit
to a standard junction (`em_out ≠ 2`). All domination checks are Boolean `poolLeBool` checks. -/
theorem mnti_v10_fixpoint_winInv2_step_m1_std {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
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
    {k : ℕ} {wA wB : Plane} {aqL aw aqR : Bool}
    (hc : MntiCornerGeom C nodeGeom r0 rule t k wA wB aqL aw aqR)
    (in_m1_sel st1_is_2 : Bool) (qb_ext : ℕ)
    (hqb : in_m1_sel = true →
      (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) \ {ivP C (cycShift (numIntervals_pos C) r0 t) 0, ivP C (cycShift (numIntervals_pos C) r0 t) 1, ivQ C (cycShift (numIntervals_pos C) r0 t) 1}).card ≤ qb_ext)
    (TL TR : FixPoolTable) (hTL : TL.closedOK = true) (hTR : TR.closedOK = true)
    (cE : Bool → ℕ) (cI cR cRI : ℕ)
    (hinit : ∀ q, q ≤ 3 →
      poolLeBool DP10.leBool (TL.poolAt (cE false))
        (poolInitRunFromM1 in_m1_sel false st1_is_2 q qb_ext P) = true)
    (hedgeE : ∀ l q, q ≤ 3 → (cE l, cI, consParamsQ l q) ∈ TL.edges)
    (hedgeI : ∀ q, q ≤ 3 → (cI, cI, consParamsQ false q) ∈ TL.edges)
    (hedgeR0 : (cR, cRI, consParams false) ∈ TR.edges)
    (hedgeRI : (cRI, cRI, consParams false) ∈ TR.edges)
    (L4_ge_2 : Bool)
    (hcornerE : ∀ l qe ea eb qR, qe ≤ 4 →
      ea + 1 + (if aqL then 1 else 0) + (if aw then 1 else 0) ≤ 5 →
      eb + 1 + (if aw then 1 else 0) + (if aqR then 1 else 0) ≤ 5 → qR ≤ 4 →
      poolLeBool DP10.leBool (TR.poolAt cR)
        (mntiCornerPool L4_ge_2 aqL aw aqR l qe ea eb qR (TL.poolAt (cE l))) = true)
    (hcornerI : ∀ qe ea eb qR, qe ≤ 4 →
      ea + 1 + (if aqL then 1 else 0) + (if aw then 1 else 0) ≤ 5 →
      eb + 1 + (if aw then 1 else 0) + (if aqR then 1 else 0) ≤ 5 → qR ≤ 4 →
      poolLeBool DP10.leBool (TR.poolAt cR)
        (mntiCornerPool L4_ge_2 aqL aw aqR false qe ea eb qR (TL.poolAt cI)) = true)
    (M_ge_2 st3 : Bool) {em_out : Nat} (hem2 : em_out ≠ 2) (P_exit : List DP13)
    (hexit0 : poolLeBool DP13.leBool P_exit
      (poolExtractRunToFrontier M_ge_2 false false false false st3 false 0 (TR.poolAt cR)) = true)
    (hexitI : poolLeBool DP13.leBool P_exit
      (poolExtractRunToFrontier M_ge_2 false false false false st3 false 0 (TR.poolAt cRI)) =
        true) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F') ∧
      SoundJuncPool (.std F') (.std P_exit) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') := by
  have hD := hc.hkD
  obtain ⟨hR, hRsep⟩ := mntiCornerGeom_res hg ht hnm1 hc
  obtain ⟨q1, F1, hq1, hr1, hinv1, hP1⟩ :=
    mnti_init_fromM1 hg hcf ht hnm1 hcov hP hinv (E := k + 3) (by omega) (by omega) hR hRsep
      (hc.hdeg 1 le_rfl (by omega)) (hc.hdeg 2 (by omega) (by omega))
      (fun j hj => hc.htri j (by omega) (by omega)) in_m1_sel st1_is_2 qb_ext hqb
  obtain ⟨Fc, hrc, hinvc, hPc⟩ :=
    mnti_fix_left_corner hg hcf ht hnm1 hc TL TR hTL cE cI cR false hinv1 (by rw [hr1]; rfl)
      (SoundPool10.of_poolLeBool (hinit q1 hq1) hP1) hedgeE hedgeI L4_ge_2
      hcornerE hcornerI
  exact cons_tail_std hg hcf ht hnm1 TR hTR cR cRI (mergedTRunInv_of_clean hinvc)
    hinvc.core.htPrev_spec hinvc.core.hsPrev_spec hrc hPc (by omega)
    (fun j h1 h2 => hc.hdeg j (by omega) h2) (fun j h1 h2 => hc.htri j h2 (by omega))
    hedgeR0 hedgeRI M_ge_2 st3 hem2 P_exit hexit0 hexitI

/-- **Unbounded `mnti` executor, `.m1 → .m1In` (`mnti_v10_fixpoint_winInv2_step_m1_m1In`).** Across an `mnti` interval (`MntiCornerGeom`: non-triangular edge `k + 3`, `D ≥ k + 6`)
with clean sides of ANY length (every `k`, every `D`): first column, left clean strip along
the `closedOK` table `TL`, corner bridge, right clean strip along the `closedOK` table `TR`, exit
into an `M1` junction (`em_out = 2`). All domination checks are Boolean `poolLeBool` checks. -/
theorem mnti_v10_fixpoint_winInv2_step_m1_m1In {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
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
    {k : ℕ} {wA wB : Plane} {aqL aw aqR : Bool}
    (hc : MntiCornerGeom C nodeGeom r0 rule t k wA wB aqL aw aqR)
    (in_m1_sel st1_is_2 : Bool) (qb_ext : ℕ)
    (hqb : in_m1_sel = true →
      (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) \ {ivP C (cycShift (numIntervals_pos C) r0 t) 0, ivP C (cycShift (numIntervals_pos C) r0 t) 1, ivQ C (cycShift (numIntervals_pos C) r0 t) 1}).card ≤ qb_ext)
    (TL TR : FixPoolTable) (hTL : TL.closedOK = true) (hTR : TR.closedOK = true)
    (cE : Bool → ℕ) (cI cR cRI : ℕ)
    (hinit : ∀ q, q ≤ 3 →
      poolLeBool DP10.leBool (TL.poolAt (cE false))
        (poolInitRunFromM1 in_m1_sel false st1_is_2 q qb_ext P) = true)
    (hedgeE : ∀ l q, q ≤ 3 → (cE l, cI, consParamsQ l q) ∈ TL.edges)
    (hedgeI : ∀ q, q ≤ 3 → (cI, cI, consParamsQ false q) ∈ TL.edges)
    (hedgeR0 : (cR, cRI, consParams false) ∈ TR.edges)
    (hedgeRI : (cRI, cRI, consParams false) ∈ TR.edges)
    (L4_ge_2 : Bool)
    (hcornerE : ∀ l qe ea eb qR, qe ≤ 4 →
      ea + 1 + (if aqL then 1 else 0) + (if aw then 1 else 0) ≤ 5 →
      eb + 1 + (if aw then 1 else 0) + (if aqR then 1 else 0) ≤ 5 → qR ≤ 4 →
      poolLeBool DP10.leBool (TR.poolAt cR)
        (mntiCornerPool L4_ge_2 aqL aw aqR l qe ea eb qR (TL.poolAt (cE l))) = true)
    (hcornerI : ∀ qe ea eb qR, qe ≤ 4 →
      ea + 1 + (if aqL then 1 else 0) + (if aw then 1 else 0) ≤ 5 →
      eb + 1 + (if aw then 1 else 0) + (if aqR then 1 else 0) ≤ 5 → qR ≤ 4 →
      poolLeBool DP10.leBool (TR.poolAt cR)
        (mntiCornerPool L4_ge_2 aqL aw aqR false qe ea eb qR (TL.poolAt cI)) = true)
    (ht1 : t + 1 < rule.nodes.length)
    (hm1_next : (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true)
    (M_ge_2 : Bool) (P_exit : List DP13)
    (hexit0 : poolLeBool DP13.leBool P_exit
      (poolExtractRunToM1In M_ge_2 false false false false true (TR.poolAt cR)) = true)
    (hexitI : poolLeBool DP13.leBool P_exit
      (poolExtractRunToM1In M_ge_2 false false false false true (TR.poolAt cRI)) = true) :
    ∃ Fmi' : M1InFrontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In Fmi') ∧
      SoundJuncPool (.m1In Fmi') (.std P_exit) ∧
      WinInv2 C nodeGeom r0 rule 2 (t + 1) (.m1In Fmi') := by
  have hD := hc.hkD
  obtain ⟨hR, hRsep⟩ := mntiCornerGeom_res hg ht hnm1 hc
  obtain ⟨q1, F1, hq1, hr1, hinv1, hP1⟩ :=
    mnti_init_fromM1 hg hcf ht hnm1 hcov hP hinv (E := k + 3) (by omega) (by omega) hR hRsep
      (hc.hdeg 1 le_rfl (by omega)) (hc.hdeg 2 (by omega) (by omega))
      (fun j hj => hc.htri j (by omega) (by omega)) in_m1_sel st1_is_2 qb_ext hqb
  obtain ⟨Fc, hrc, hinvc, hPc⟩ :=
    mnti_fix_left_corner hg hcf ht hnm1 hc TL TR hTL cE cI cR false hinv1 (by rw [hr1]; rfl)
      (SoundPool10.of_poolLeBool (hinit q1 hq1) hP1) hedgeE hedgeI L4_ge_2
      hcornerE hcornerI
  exact cons_tail_m1In hg ht hnm1 ht1 hm1_next TR hTR cR cRI (mergedTRunInv_of_clean hinvc)
    hinvc.core.htPrev_spec hinvc.core.hsPrev_spec hrc hPc (by omega)
    (fun j h1 h2 => hc.hdeg j (by omega) h2) (fun j h1 h2 => hc.htri j h2 (by omega))
    hedgeR0 hedgeRI M_ge_2 P_exit hexit0 hexitI

/-! ## Section 5: `S3` Executor Shell for an ARBITRARY (non-conservative) Trajectory -/

/-- **Unbounded `S3` executor along an arbitrary merged-`t` trajectory
(`s3_v10_fixpoint_winInv2_step`), `.std → .std`.** For a clean `hasT` interval of ANY length
`D = L + 3`: first column with a reserved upper set `R` (`mergedT_init_fromFrontier`), `L`
merged-`t` columns along a `closedOK` table (`mergedT_fixpoint_run`), and the GENERAL unflushed
exit (`mergedT_extract_std_gen`: a deferred merged apex and open flanks may remain at the last
column). The trajectory is supplied by the oracle `htraj` (per-column `MergedTColData`, table
edges, entry / exit domination checks); the ownership `htown` of every merged apex is DERIVED
from its adjacency to the two parent apices (`mergedT_htown_of_geom`). -/
theorem s3_v10_fixpoint_winInv2_step {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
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
    (hD : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg : ∀ j, 1 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) → (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4)
    (htri : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (hrh : em_in = 1 → t ≠ 0 → RhombusFree12 C (cycShift (numIntervals_pos C) r0 t))
    (R : Finset Plane)
    (hR : ∀ F1 : RunFrontier M, CleanV10Inv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 1 F1 →
      ReserveOK C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t)) 1 (cleanWx C nodeGeom r0 rule t) F1 R)
    (T : FixPoolTable) (hT : T.closedOK = true) (L : ℕ) (hL : intLen C (cycShift (numIntervals_pos C) r0 t) = L + 3)
    (M_ge_2 st3 : Bool) {em_out : Nat} (hem2 : em_out ≠ 2) (P_exit : List DP13)
    (htraj : ∀ (l : Bool) (q1 : ℕ) (F1 : RunFrontier M),
      (l = true → em_in = 1 ∧ t ≠ 0) → q1 ≤ 3 → F1.rCur.isSome = l → F1.tPrev = none →
      F1.sPrev = none → MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 1 R F1 →
      ∃ (τ : MergedTTraj) (sM : Option Plane) (leave_s has_R_Mm1 has_L_M : Bool),
        τ.U 0 = R ∧ τ.tP 0 = none ∧ τ.sP 0 = none ∧ τ.rC 0 = F1.rCur ∧
        poolLeBool DP10.leBool (T.poolAt (τ.ctrl 0))
          (poolInitRunFromFrontier tL_in tL_in l q1
            (poolPrepNonM1 tL_in true (t == 0) em_in P)) = true ∧
        τ.Linked L ∧
        (∀ k < L, ∀ F : RunFrontier M, MergedTStage C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 1 τ k F →
          MergedTColData C (cycShift (numIntervals_pos C) r0 t) (1 + k) (τ.U k) (τ.U (k + 1)) F (τ.cl k) (τ.te k) (τ.qe k)
            (τ.tC k) (τ.sN k) (τ.rN k)) ∧
        (∀ k < L, ∀ t', τ.tC k = some t' →
          t' ∈ M.X ∧ dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (1 + k)) t' = 1 ∧ dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (1 + k + 1)) t' = 1 ∧
            t' ≠ ivP C (cycShift (numIntervals_pos C) r0 t) (1 + k + 1)) ∧
        (∀ k < L, (τ.ctrl k, τ.ctrl (k + 1), τ.params k) ∈ T.edges) ∧
        τ.U L = ∅ ∧
        (∀ F : RunFrontier M, MergedTStage C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 1 τ L F → ∀ sm, sM = some sm →
          sm ∈ F.charged ∧ sm ∉ F.proc ∧ sm ≠ ivP C (cycShift (numIntervals_pos C) r0 t) (1 + L + 3) ∧
            dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (1 + L)) sm = 1) ∧
        (τ.sP L).isSome = (M_ge_2 && has_R_Mm1 && !(τ.tP L).isSome) ∧
        (τ.rC L).isSome = (has_L_M && !(τ.tP L).isSome) ∧
        (em_out ≠ 1 → leave_s = false ∨ sM = none) ∧
        poolLeBool DP13.leBool P_exit
          (poolExtractRunToFrontier M_ge_2 has_R_Mm1 sM.isSome has_L_M (τ.tP L).isSome st3
            leave_s 0 (T.poolAt (τ.ctrl L))) = true) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F') ∧
      SoundJuncPool (.std F') (.std P_exit) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') := by
  obtain ⟨l, q1, F1, hLl, hq1, hr1, htP, hsP, hinv1, hP1⟩ :=
    mergedT_init_fromFrontier hg hcf ht hnm1 hcov hP hinv hD (hdeg 1 le_rfl (by omega))
      (hdeg 2 (by omega) (by omega)) htri hrh R hR
  obtain ⟨τ, sM, leave_s, has_R_Mm1, has_L_M, hU0, htP0, hsP0, hrC0, hinit, hlink, hdata, htgeo,
    hedge, hUL, hsM, hs_eq, hr_eq, hem1, hexit⟩ := htraj l q1 F1 hLl hq1 hr1 htP hsP hinv1
  have h₀ : MergedTStage C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 1 τ 0 F1 :=
    ⟨by rw [hU0]; exact hinv1, by rw [htP, htP0], by rw [hsP, hsP0], hrC0.symm⟩
  exact mergedT_fixpoint_exit_std_gen hg hcf ht hnm1 T hT τ L h₀
    (SoundPool10.of_poolLeBool hinit hP1) (by omega) rfl
    (fun k hk => hdeg (1 + k + 1) (by omega) (by omega))
    (fun k hk => htri (1 + k) (by omega)) hlink hdata
    (mergedT_htown_of_geom hg ht hnm1 hhasT τ L 1 (by omega)
      (fun k hk => hdeg (1 + k + 1) (by omega) (by omega))
      (fun k hk => htri (1 + k) (by omega)) htgeo)
    hedge hUL sM leave_s hsM M_ge_2 has_R_Mm1 has_L_M st3 hs_eq hr_eq hem2 hem1 P_exit hexit

/-- **Unbounded `S3` executor along an arbitrary merged-`t` trajectory, `.std → .m1In`
(`s3_v10_fixpoint_winInv2_step_std_m1In`)** (`em_out = 2`): as
`s3_v10_fixpoint_winInv2_step`, with the general unflushed exit `mergedT_extract_m1In_gen`. -/
theorem s3_v10_fixpoint_winInv2_step_std_m1In {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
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
    (hD : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg : ∀ j, 1 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) → (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4)
    (htri : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (hrh : em_in = 1 → t ≠ 0 → RhombusFree12 C (cycShift (numIntervals_pos C) r0 t))
    (R : Finset Plane)
    (hR : ∀ F1 : RunFrontier M, CleanV10Inv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 1 F1 →
      ReserveOK C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t)) 1 (cleanWx C nodeGeom r0 rule t) F1 R)
    (T : FixPoolTable) (hT : T.closedOK = true) (L : ℕ) (hL : intLen C (cycShift (numIntervals_pos C) r0 t) = L + 3)
    (M_ge_2 st3 : Bool) (P_exit : List DP13)
    (htraj : ∀ (l : Bool) (q1 : ℕ) (F1 : RunFrontier M),
      (l = true → em_in = 1 ∧ t ≠ 0) → q1 ≤ 3 → F1.rCur.isSome = l → F1.tPrev = none →
      F1.sPrev = none → MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 1 R F1 →
      ∃ (τ : MergedTTraj) (sM : Option Plane) (has_R_Mm1 has_L_M : Bool),
        τ.U 0 = R ∧ τ.tP 0 = none ∧ τ.sP 0 = none ∧ τ.rC 0 = F1.rCur ∧
        poolLeBool DP10.leBool (T.poolAt (τ.ctrl 0))
          (poolInitRunFromFrontier tL_in tL_in l q1
            (poolPrepNonM1 tL_in true (t == 0) em_in P)) = true ∧
        τ.Linked L ∧
        (∀ k < L, ∀ F : RunFrontier M, MergedTStage C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 1 τ k F →
          MergedTColData C (cycShift (numIntervals_pos C) r0 t) (1 + k) (τ.U k) (τ.U (k + 1)) F (τ.cl k) (τ.te k) (τ.qe k)
            (τ.tC k) (τ.sN k) (τ.rN k)) ∧
        (∀ k < L, ∀ t', τ.tC k = some t' →
          t' ∈ M.X ∧ dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (1 + k)) t' = 1 ∧ dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (1 + k + 1)) t' = 1 ∧
            t' ≠ ivP C (cycShift (numIntervals_pos C) r0 t) (1 + k + 1)) ∧
        (∀ k < L, (τ.ctrl k, τ.ctrl (k + 1), τ.params k) ∈ T.edges) ∧
        τ.U L = ∅ ∧
        (∀ F : RunFrontier M, MergedTStage C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 1 τ L F → ∀ sm, sM = some sm →
          sm ∈ F.charged ∧ sm ∉ F.proc) ∧
        (τ.sP L).isSome = (M_ge_2 && has_R_Mm1 && !(τ.tP L).isSome) ∧
        (τ.rC L).isSome = (has_L_M && !(τ.tP L).isSome) ∧
        (∀ F : RunFrontier M, MergedTStage C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 1 τ L F → st3 = false →
          (∀ sm, sM = some sm → dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (1 + L + 1)) sm = 1) ∧
          (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) (1 + L + 1)) ∩ insOpt sM F.charged).card ≤ 2) ∧
        poolLeBool DP13.leBool P_exit
          (poolExtractRunToM1In M_ge_2 has_R_Mm1 sM.isSome has_L_M (τ.tP L).isSome st3
            (T.poolAt (τ.ctrl L))) = true) :
    ∃ Fmi' : M1InFrontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In Fmi') ∧
      SoundJuncPool (.m1In Fmi') (.std P_exit) ∧
      WinInv2 C nodeGeom r0 rule 2 (t + 1) (.m1In Fmi') := by
  obtain ⟨l, q1, F1, hLl, hq1, hr1, htP, hsP, hinv1, hP1⟩ :=
    mergedT_init_fromFrontier hg hcf ht hnm1 hcov hP hinv hD (hdeg 1 le_rfl (by omega))
      (hdeg 2 (by omega) (by omega)) htri hrh R hR
  obtain ⟨τ, sM, has_R_Mm1, has_L_M, hU0, htP0, hsP0, hrC0, hinit, hlink, hdata, htgeo,
    hedge, hUL, hsM, hs_eq, hr_eq, hst3, hexit⟩ := htraj l q1 F1 hLl hq1 hr1 htP hsP hinv1
  have h₀ : MergedTStage C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 1 τ 0 F1 :=
    ⟨by rw [hU0]; exact hinv1, by rw [htP, htP0], by rw [hsP, hsP0], hrC0.symm⟩
  exact mergedT_fixpoint_exit_m1In_gen hg ht hnm1 ht1 hm1_next T hT τ L h₀
    (SoundPool10.of_poolLeBool hinit hP1) (by omega) rfl
    (fun k hk => hdeg (1 + k + 1) (by omega) (by omega))
    (fun k hk => htri (1 + k) (by omega)) hlink hdata
    (mergedT_htown_of_geom hg ht hnm1 hhasT τ L 1 (by omega)
      (fun k hk => hdeg (1 + k + 1) (by omega) (by omega))
      (fun k hk => htri (1 + k) (by omega)) htgeo)
    hedge hUL sM hsM M_ge_2 has_R_Mm1 has_L_M st3 hs_eq hr_eq hst3 P_exit hexit

/-! ## Axiom Audit -/

#print axioms merged_hang_le
#print axioms mergedApex_owned_of_mem
#print axioms shared_upper_owned_of_mem
#print axioms mergedT_htown_of_geom
#print axioms mergedT_fixpoint_run_geom
#print axioms cons_tail_std
#print axioms cons_tail_m1In
#print axioms firstThen_of_pos
#print axioms m5i_fix_left_corner
#print axioms m5iCornerGeom_u5_deg_six
#print axioms m5iCornerGeom_u5_deg_le_five
#print axioms m5i_v10_fixpoint_winInv2_step_std_std
#print axioms m5i_v10_fixpoint_winInv2_step_std_m1In
#print axioms m5i_v10_fixpoint_winInv2_step_m1_std
#print axioms m5i_v10_fixpoint_winInv2_step_m1_m1In
#print axioms mnti_left_fixrun
#print axioms mnti_fix_left_corner
#print axioms mnti_v10_fixpoint_winInv2_step_std_std
#print axioms mnti_v10_fixpoint_winInv2_step_std_m1In
#print axioms mnti_v10_fixpoint_winInv2_step_m1_std
#print axioms mnti_v10_fixpoint_winInv2_step_m1_m1In
#print axioms s3_v10_fixpoint_winInv2_step
#print axioms s3_v10_fixpoint_winInv2_step_std_m1In

end Erdos1066.Lower19_72.OuterV10Traj
