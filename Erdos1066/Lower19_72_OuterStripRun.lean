module

public import Erdos1066.Lower19_72_OuterStripExec

@[expose] public section

/-!
# Zero-Cost Complement Charging & Run Complement Coverage for Clean Runs (`19 / 72`)

Zero-`sorry`, zero-`native_decide` foundation for the clean-run interval executors
(`CleanRunInv` entry / column step / exit). It supplies the one primitive that the run DP
(`DP10.stepCol`, `RunColStep`) needs but no earlier module provides:

`RunColStep.hqK_ext` and `RunInitStep.hq1_ext` count external upper neighbors of an apex `q_k` as
`unitNbs M.X q_k ∩ F.charged`, and `RunFrontierCov.hcov_inner` requires EVERY neighbor of a retired
vertex to lie in `F.charged ∪ runDeferred F`. No run step ever inserts an untracked external
neighbor into `charged`, so those vertices must ALREADY be charged when the run starts
("complement charging"). `OuterPreSwap` only provides the zero-cost ERASE direction.

1. **Section 1 (Zero-Cost Add):** `addChargedFrontier` / `addChargedM1Out` add any `E ⊆ M.X` with
   NO unit neighbor in `F.proc` to `F.charged`; `openNbPlane M.X T ∩ (charged ∪ E ∪ pre)` is
   unchanged for every `T ⊆ F.proc`, so `SoundDP13` / `SoundM1Out` (and pools) are preserved with
   the SAME pool and ZERO score loss.
2. **Section 2 (Interval-Entry Complement Charging):** `outer_complCharge13` and
   `outer_complChargeM1Out` charge the whole complement `M.X \ (W ∪ proc ∪ charged ∪ deferred)`
   of an arbitrary reserved set `W` (the vertices still to be processed), preserving
   `FrontierCov` / `M1OutCov` and returning complement coverage of `M.X \ W`.
3. **Section 3 (`RunCompl`):** complement coverage `M.X \ (W ∪ F.proc) ⊆ F.charged ∪ runDeferred F`
   of a `RunFrontier`, preserved by `RunInitStep`, `M1RunInitStep`, and EVERY `RunColStep`
   (with the SAME `W`), for arbitrarily many columns (`runCompl_runCols`), and the resulting
   one-line discharge `unitNbs_subset_of_runCompl` of the `hpPrev_cov` / `hqPrev_cov` /
   `htPrev_cov` / `htCur_closed_cov` obligations of `outer_stepRunCol_cov`.
4. **Section 4 (Fixed-Point Refutation):** `runFix_refute_frontier` composes
   `outer_runFix_to_frontier_cov` with `outer_runFix_refute_none` for EVERY run length `L`.

NOT in this file (still open): the geometric construction of `RunColStep` / `RunInitStep` /
`RunExtractPbStep` from the outer boundary (`CleanRunInv` entry, step, exit) and the per-family
interval executors.
-/

namespace Erdos1066.Lower19_72.OuterStripRun

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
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
open Erdos1066.Lower19_72.OuterClose
open Erdos1066.Lower19_72.OuterStepBridge
open Erdos1066.Lower19_72.OuterRunBridge
open Erdos1066.Lower19_72.OuterCertRunner
open Erdos1066.Lower19_72.OuterIntervalDP
open Erdos1066.Lower19_72.OuterRunFix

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
      x = F.pPrev ∨ x = F.qPrev ∨ F.tPrev = some x ∨ F.sPrev = some x ∨ F.rCur = some x ∨ F.rNext = some x := by
  classical
  simp [runDeferred, mem_insOpt_iff]

/-! ## Section 1: Zero-Cost Addition of Fresh Vertices to `charged` -/

/-- Exact open-neighborhood invariance under adding `E` to `ch` when no vertex of `E` has a unit
neighbor in `P ⊇ T`: `openNb(T) ∩ ((ch ∪ E) ∪ pre) = openNb(T) ∩ (ch ∪ pre)`. -/
lemma openNb_inter_addCharged {X T ch pre E P : Finset Plane} (hT : T ⊆ P)
    (hE : ∀ v ∈ E, ∀ x ∈ P, dist x v ≠ 1) :
    openNbPlane X T ∩ ((ch ∪ E) ∪ pre) = openNbPlane X T ∩ (ch ∪ pre) := by
  classical
  ext v
  simp only [Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨hnb, (hc | hvE) | hp⟩
    · exact ⟨hnb, Or.inl hc⟩
    · exfalso
      have h := hnb
      simp only [openNbPlane, Finset.mem_filter] at h
      obtain ⟨_, _, x, hxT, hd⟩ := h
      exact hE v hvE x (hT hxT) hd
    · exact ⟨hnb, Or.inr hp⟩
  · rintro ⟨hnb, hc | hp⟩
    · exact ⟨hnb, Or.inl (Or.inl hc)⟩
    · exact ⟨hnb, Or.inr hp⟩

/-- Add `E` to `F.charged` on a `Frontier M` (zero-cost complement charging). -/
noncomputable def addChargedFrontier {M : MinimalCounterexample19_72} (F : Frontier M)
    (E : Finset Plane) (hE_X : E ⊆ M.X) (hE_p : F.pCur ∉ E)
    (hE_q : ∀ q, F.qCur = some q → q ∉ E) (hE_s : ∀ u, F.sCur = some u → u ∉ E) : Frontier M := by
  classical
  exact
    { proc := F.proc
      hproc_sub := F.hproc_sub
      charged := F.charged ∪ E
      hcharged_sub := Finset.union_subset F.hcharged_sub hE_X
      pCur := F.pCur
      hp_mem := F.hp_mem
      hp_not_ch := fun h => (Finset.mem_union.mp h).elim F.hp_not_ch hE_p
      qCur := F.qCur
      hq_sub := fun q hq => ⟨(F.hq_sub q hq).1, (F.hq_sub q hq).2.1,
        fun h => (Finset.mem_union.mp h).elim (F.hq_sub q hq).2.2 (hE_q q hq)⟩
      sCur := F.sCur
      hs_sub := fun u hu => ⟨(F.hs_sub u hu).1, (F.hs_sub u hu).2.1,
        fun h => (Finset.mem_union.mp h).elim (F.hs_sub u hu).2.2 (hE_s u hu)⟩
      hqs_ne := F.hqs_ne
      preSet := F.preSet }

/-- **Zero-Cost Add on `SoundDP13`:** if no vertex of `E` has a unit neighbor in `F.proc`, adding
`E` to `F.charged` preserves `SoundDP13` for the SAME table `d`. -/
theorem soundDP13_addCharged {M : MinimalCounterexample19_72} {F : Frontier M} {d : DP13}
    (E : Finset Plane) (hE_X : E ⊆ M.X) (hE_p : F.pCur ∉ E)
    (hE_q : ∀ q, F.qCur = some q → q ∉ E) (hE_s : ∀ u, F.sCur = some u → u ∉ E)
    (hE_free : ∀ v ∈ E, ∀ x ∈ F.proc, dist x v ≠ 1)
    (hd : SoundDP13 F d) :
    SoundDP13 (addChargedFrontier F E hE_X hE_p hE_q hE_s) d := by
  classical
  intro s hgt
  obtain ⟨T, pre, hsub, hpre, hind, hne, hxp, hcp, hcq, hcs, hpreSet, hsc⟩ := hd s hgt
  refine ⟨T, pre, hsub, hpre, hind, hne, hxp, hcp, hcq, hcs, hpreSet, ?_⟩
  have hid : openNbPlane M.X T ∩ (F.charged ∪ (E ∪ pre)) = openNbPlane M.X T ∩ (F.charged ∪ pre) := by
    rw [← Finset.union_assoc]
    exact openNb_inter_addCharged hsub hE_free
  simpa [Frontier.penScorePre, addChargedFrontier, hid] using hsc

theorem soundPool13_addCharged {M : MinimalCounterexample19_72} {F : Frontier M} {P : List DP13}
    (E : Finset Plane) (hE_X : E ⊆ M.X) (hE_p : F.pCur ∉ E)
    (hE_q : ∀ q, F.qCur = some q → q ∉ E) (hE_s : ∀ u, F.sCur = some u → u ∉ E)
    (hE_free : ∀ v ∈ E, ∀ x ∈ F.proc, dist x v ≠ 1)
    (hP : SoundPool13 F P) :
    SoundPool13 (addChargedFrontier F E hE_X hE_p hE_q hE_s) P := by
  obtain ⟨d, hd, hsd⟩ := hP
  exact ⟨d, hd, soundDP13_addCharged E hE_X hE_p hE_q hE_s hE_free hsd⟩

/-- Add `E` to `F.charged` on an `M1OutFrontier M` (zero-cost complement charging). -/
noncomputable def addChargedM1Out {M : MinimalCounterexample19_72} (F : M1OutFrontier M)
    (E : Finset Plane) (hE_X : E ⊆ M.X) (hE_p : F.pCur ∉ E)
    (hE_q : ∀ q, F.qLeft = some q → q ∉ E) : M1OutFrontier M := by
  classical
  exact
    { proc := F.proc
      hproc_sub := F.hproc_sub
      charged := F.charged ∪ E
      hcharged_sub := Finset.union_subset F.hcharged_sub hE_X
      pCur := F.pCur
      hp_mem := F.hp_mem
      hp_not_ch := fun h => (Finset.mem_union.mp h).elim F.hp_not_ch hE_p
      qLeft := F.qLeft
      hq_sub := fun q hq => ⟨(F.hq_sub q hq).1,
        fun h => (Finset.mem_union.mp h).elim (F.hq_sub q hq).2.1 (hE_q q hq), (F.hq_sub q hq).2.2⟩
      preSet := F.preSet }

/-- **Zero-Cost Add on `SoundM1Out`:** if no vertex of `E` has a unit neighbor in `F.proc`, adding
`E` to `F.charged` preserves `SoundM1Out` for the SAME table `d`. -/
theorem soundM1Out_addCharged {M : MinimalCounterexample19_72} {F : M1OutFrontier M} {d : DP14}
    (E : Finset Plane) (hE_X : E ⊆ M.X) (hE_p : F.pCur ∉ E)
    (hE_q : ∀ q, F.qLeft = some q → q ∉ E)
    (hE_free : ∀ v ∈ E, ∀ x ∈ F.proc, dist x v ≠ 1)
    (hd : SoundM1Out F d) :
    SoundM1Out (addChargedM1Out F E hE_X hE_p hE_q) d := by
  classical
  intro s hgt
  obtain ⟨T, pre, hsub, hpre, hind, hne, hxp, hcp, hqT, hcq, hwBPre, hsc⟩ := hd s hgt
  refine ⟨T, pre, hsub, hpre, hind, hne, hxp, hcp, hqT, hcq, hwBPre, ?_⟩
  have hid : openNbPlane M.X T ∩ (F.charged ∪ (E ∪ pre)) = openNbPlane M.X T ∩ (F.charged ∪ pre) := by
    rw [← Finset.union_assoc]
    exact openNb_inter_addCharged hsub hE_free
  simpa [addChargedM1Out, hid] using hsc

theorem soundPoolM1Out_addCharged {M : MinimalCounterexample19_72} {F : M1OutFrontier M}
    {P : List DP14}
    (E : Finset Plane) (hE_X : E ⊆ M.X) (hE_p : F.pCur ∉ E)
    (hE_q : ∀ q, F.qLeft = some q → q ∉ E)
    (hE_free : ∀ v ∈ E, ∀ x ∈ F.proc, dist x v ≠ 1)
    (hP : SoundPoolM1Out F P) :
    SoundPoolM1Out (addChargedM1Out F E hE_X hE_p hE_q) P := by
  obtain ⟨d, hd, hsd⟩ := hP
  exact ⟨d, hd, soundM1Out_addCharged E hE_X hE_p hE_q hE_free hsd⟩

/-! ## Section 2: Interval-Entry Complement Charging (`Frontier`, `M1OutFrontier`) -/

/-- **Interval-Entry Complement Charging on a Standard Frontier (`outer_complCharge13`):**
For ANY reserved set `W` (the vertices still to be processed), whenever `F.preSet = ∅` and every
neighbor of `F.pCur` is reserved, charged, or deferred, the whole complement
`M.X \ (W ∪ F.proc ∪ F.charged ∪ F.deferred)` is added to `F.charged` at ZERO cost: the SAME pool
`P` stays sound, `FrontierCov` is preserved, and `M.X \ W` is covered. -/
theorem outer_complCharge13 {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    {F : Frontier M} {i : Fin C.poly.verts.length} {P : List DP13}
    (hcov : FrontierCov C F i) (hP : SoundPool13 F P) (hpre : F.preSet = ∅)
    (W : Finset Plane)
    (hpCur : unitNbs M.X F.pCur ⊆ W ∪ F.charged ∪ F.deferred) :
    ∃ F' : Frontier M,
      F'.proc = F.proc ∧
      F'.charged = F.charged ∪ (M.X \ (W ∪ F.proc ∪ F.charged ∪ F.deferred)) ∧
      F'.pCur = F.pCur ∧ F'.qCur = F.qCur ∧ F'.sCur = F.sCur ∧ F'.preSet = ∅ ∧
      FrontierCov C F' i ∧ SoundPool13 F' P ∧
      (∀ v ∈ M.X, v ∉ W → v ∉ F'.proc → v ∈ F'.charged ∪ F'.deferred) := by
  classical
  let E : Finset Plane := M.X \ (W ∪ F.proc ∪ F.charged ∪ F.deferred)
  have hE_X : E ⊆ M.X := Finset.sdiff_subset
  have hE_def : ∀ v ∈ E, v ∉ F.deferred := fun v hv hd =>
    (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_right _ hd)
  have hE_p : F.pCur ∉ E := fun h => hE_def _ h ((mem_deferred_iff F _).mpr (Or.inl rfl))
  have hE_q : ∀ q, F.qCur = some q → q ∉ E := fun q hq h =>
    hE_def _ h ((mem_deferred_iff F _).mpr (Or.inr (Or.inl hq)))
  have hE_s : ∀ u, F.sCur = some u → u ∉ E := fun u hu h =>
    hE_def _ h ((mem_deferred_iff F _).mpr (Or.inr (Or.inr hu)))
  have hE_free : ∀ v ∈ E, ∀ x ∈ F.proc, dist x v ≠ 1 := by
    intro v hv x hx hd
    have hv_nb : v ∈ unitNbs M.X x := Finset.mem_filter.mpr ⟨hE_X hv, hd⟩
    have hnot := (Finset.mem_sdiff.mp hv).2
    by_cases hxp : x = F.pCur
    · rw [hxp] at hv_nb
      rcases Finset.mem_union.mp (hpCur hv_nb) with h | h
      · rcases Finset.mem_union.mp h with hW | hc
        · exact hnot (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hW)))
        · exact hnot (Finset.mem_union_left _ (Finset.mem_union_right _ hc))
      · exact hnot (Finset.mem_union_right _ h)
    · have h := hcov.hcov_inner x hx hxp hv_nb
      rw [hpre, Finset.union_empty] at h
      rcases Finset.mem_union.mp h with hc | hdf
      · exact hnot (Finset.mem_union_left _ (Finset.mem_union_right _ hc))
      · exact hnot (Finset.mem_union_right _ hdf)
  refine ⟨addChargedFrontier F E hE_X hE_p hE_q hE_s, rfl, rfl, rfl, rfl, rfl, hpre, ?_,
    soundPool13_addCharged E hE_X hE_p hE_q hE_s hE_free hP, ?_⟩
  · refine ⟨hcov.hpCur, Finset.mem_union_left _ hcov.hpPrev_ch, hcov.hq_tri, hcov.hpre_nb, ?_⟩
    intro x hx hne v hv
    rcases Finset.mem_union.mp (hcov.hcov_inner x hx hne hv) with hcd | hp
    · rcases Finset.mem_union.mp hcd with hc | hd
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hc))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hd)
    · exact Finset.mem_union_right _ hp
  · intro v hvX hvW hvP
    by_cases hvE : v ∈ E
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hvE)
    · have hin : v ∈ W ∪ F.proc ∪ F.charged ∪ F.deferred := by
        by_contra hn
        exact hvE (Finset.mem_sdiff.mpr ⟨hvX, hn⟩)
      rcases Finset.mem_union.mp hin with h | hd
      · rcases Finset.mem_union.mp h with h | hc
        · rcases Finset.mem_union.mp h with hW | hp
          · exact absurd hW hvW
          · exact absurd hp hvP
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hc)
      · exact Finset.mem_union_right _ hd

/-- **Interval-Entry Complement Charging on an `M1`-Out Frontier (`outer_complChargeM1Out`):**
For ANY reserved set `W`, the complement
`M.X \ (W ∪ F.proc ∪ insert F.pCur (insOpt F.qLeft F.charged) ∪ unitNbs M.X F.pCur)` is added to
`F.charged` at ZERO cost: the SAME pool `P` stays sound, `M1OutCov` is preserved, and `M.X \ W`
is covered up to the (still uncharged) neighbors of `F.pCur`. -/
theorem outer_complChargeM1Out {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    {F : M1OutFrontier M} {i : Fin C.poly.verts.length} {P : List DP14}
    (hcov : M1OutCov C F i) (hP : SoundPoolM1Out F P)
    (W : Finset Plane) :
    ∃ F' : M1OutFrontier M,
      F'.proc = F.proc ∧
      F'.charged = F.charged ∪
        (M.X \ (W ∪ F.proc ∪ insert F.pCur (insOpt F.qLeft F.charged) ∪ unitNbs M.X F.pCur)) ∧
      F'.pCur = F.pCur ∧ F'.qLeft = F.qLeft ∧ F'.preSet = F.preSet ∧
      M1OutCov C F' i ∧ SoundPoolM1Out F' P ∧
      (∀ v ∈ M.X, v ∉ W → v ∉ F'.proc →
        v ∈ insert F'.pCur (insOpt F'.qLeft F'.charged) ∪ unitNbs M.X F'.pCur) := by
  classical
  let K : Finset Plane := insert F.pCur (insOpt F.qLeft F.charged)
  let E : Finset Plane := M.X \ (W ∪ F.proc ∪ K ∪ unitNbs M.X F.pCur)
  have hE_X : E ⊆ M.X := Finset.sdiff_subset
  have hE_K : ∀ v ∈ E, v ∉ K := fun v hv hk =>
    (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_left _ (Finset.mem_union_right _ hk))
  have hE_p : F.pCur ∉ E := fun h => hE_K _ h (Finset.mem_insert_self _ _)
  have hE_q : ∀ q, F.qLeft = some q → q ∉ E := fun q hq h =>
    hE_K _ h (Finset.mem_insert_of_mem (mem_insOpt_iff.mpr (Or.inl hq)))
  have hE_free : ∀ v ∈ E, ∀ x ∈ F.proc, dist x v ≠ 1 := by
    intro v hv x hx hd
    have hv_nb : v ∈ unitNbs M.X x := Finset.mem_filter.mpr ⟨hE_X hv, hd⟩
    have hnot := (Finset.mem_sdiff.mp hv).2
    by_cases hxp : x = F.pCur
    · rw [hxp] at hv_nb
      exact hnot (Finset.mem_union_right _ hv_nb)
    · rcases Finset.mem_union.mp (hcov.hcov_inner x hx hxp hv_nb) with hk | hnb
      · exact hE_K v hv hk
      · exact hnot (Finset.mem_union_right _ hnb)
  have hK_lift : ∀ v, v ∈ K → v ∈ insert F.pCur (insOpt F.qLeft (F.charged ∪ E)) := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact Finset.mem_insert_self _ _
    · rcases mem_insOpt_iff.mp hv' with hq | hc
      · exact Finset.mem_insert_of_mem (mem_insOpt_iff.mpr (Or.inl hq))
      · exact Finset.mem_insert_of_mem (mem_insOpt_iff.mpr (Or.inr (Finset.mem_union_left _ hc)))
  refine ⟨addChargedM1Out F E hE_X hE_p hE_q, rfl, rfl, rfl, rfl, rfl, ?_,
    soundPoolM1Out_addCharged E hE_X hE_p hE_q hE_free hP, ?_⟩
  · refine ⟨hcov.hpCur, Finset.mem_union_left _ hcov.hpPrev_ch, ?_⟩
    intro x hx hne v hv
    rcases Finset.mem_union.mp (hcov.hcov_inner x hx hne hv) with hk | hnb
    · exact Finset.mem_union_left _ (hK_lift v hk)
    · exact Finset.mem_union_right _ hnb
  · intro v hvX hvW hvP
    by_cases hvE : v ∈ E
    · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem
        (mem_insOpt_iff.mpr (Or.inr (Finset.mem_union_right _ hvE))))
    · have hin : v ∈ W ∪ F.proc ∪ K ∪ unitNbs M.X F.pCur := by
        by_contra hn
        exact hvE (Finset.mem_sdiff.mpr ⟨hvX, hn⟩)
      rcases Finset.mem_union.mp hin with h | hnb
      · rcases Finset.mem_union.mp h with h | hk
        · rcases Finset.mem_union.mp h with hW | hp
          · exact absurd hW hvW
          · exact absurd hp hvP
        · exact Finset.mem_union_left _ (hK_lift v hk)
      · exact Finset.mem_union_right _ hnb

/-! ## Section 3: Complement Coverage of a `RunFrontier` (`RunCompl`) -/

/-- Complement coverage of a `RunFrontier` outside the reserved (still unprocessed) set `W`:
every vertex of `M.X` that is neither reserved nor processed is charged or deferred. -/
def RunCompl {M : MinimalCounterexample19_72} (F : RunFrontier M) (W : Finset Plane) : Prop :=
  ∀ v ∈ M.X, v ∉ W → v ∉ F.proc → v ∈ F.charged ∪ runDeferred F

/-- `RunCompl` is antitone in the reserved set. -/
theorem RunCompl.mono {M : MinimalCounterexample19_72} {F : RunFrontier M} {W W' : Finset Plane}
    (h : RunCompl F W) (hsub : W ⊆ W') : RunCompl F W' :=
  fun v hvX hvW hvP => h v hvX (fun hw => hvW (hsub hw)) hvP

/-- **One-Line Coverage Discharge from `RunCompl`:** every unit neighbor of `x` that is reserved
or processed is charged/deferred ⇒ ALL unit neighbors of `x` are charged/deferred. -/
theorem unitNbs_subset_of_runCompl {M : MinimalCounterexample19_72} {F : RunFrontier M}
    {W : Finset Plane} (hcompl : RunCompl F W) {x : Plane}
    (hknown : ∀ v ∈ unitNbs M.X x, v ∈ W ∨ v ∈ F.proc → v ∈ F.charged ∪ runDeferred F) :
    unitNbs M.X x ⊆ F.charged ∪ runDeferred F := by
  intro v hv
  by_cases h : v ∈ W ∨ v ∈ F.proc
  · exact hknown v hv h
  · exact hcompl v (Finset.mem_filter.mp hv).1 (fun hw => h (Or.inl hw)) (fun hp => h (Or.inr hp))

/-- `RunCompl` after clean-run entry from a complement-charged standard `Frontier`. -/
theorem runCompl_init {M : MinimalCounterexample19_72} {F : Frontier M}
    {prev_q_alive merge_here has_L1 : Bool} {q_ext1 : Nat}
    (S : RunInitStep F prev_q_alive merge_here has_L1 q_ext1) {W : Finset Plane}
    (hcompl : ∀ v ∈ M.X, v ∉ W → v ∉ F.proc → v ∈ F.charged ∪ F.deferred) :
    RunCompl S.nextFrontier W := by
  classical
  intro v hvX hvW hvP
  have hvP0 : v ∉ F.proc := fun h =>
    hvP (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  have hlift : v ∈ initStep1Charged F S.qNew merge_here has_L1 →
      v ∈ S.nextFrontier.charged ∪ runDeferred S.nextFrontier := by
    intro hw
    by_cases hwr : v ∈ insOpt S.r1 ∅
    · rcases mem_insOpt_iff.mp hwr with hr | h0
      · exact Finset.mem_union_right _ ((mem_runDeferred_iff S.nextFrontier v).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr))))))
      · cases h0
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hw, hwr⟩)
  have hmem : (v ∈ F.charged ∨ (merge_here = false ∧ F.qCur = some v) ∨
      (has_L1 = false ∧ F.sCur = some v) ∨ v = S.qNew) →
      v ∈ initStep1Charged F S.qNew merge_here has_L1 := by
    intro hw
    unfold initStep1Charged
    cases has_L1 <;> cases merge_here <;> simp [mem_insOpt_iff] at hw ⊢ <;> tauto
  rcases Finset.mem_union.mp (hcompl v hvX hvW hvP0) with hc | hd
  · exact hlift (hmem (Or.inl hc))
  · rcases (mem_deferred_iff F v).mp hd with hp | hq | hs
    · exact absurd (hp ▸ F.hp_mem) hvP0
    · by_cases hm : merge_here = true
      · have hv_eq : v = S.qNew := (Option.some.inj ((S.hmerge_eq hm).symm.trans hq)).symm
        exact hlift (hmem (Or.inr (Or.inr (Or.inr hv_eq))))
      · exact hlift (hmem (Or.inr (Or.inl ⟨Bool.eq_false_iff.mpr hm, hq⟩)))
    · by_cases hL : has_L1 = true
      · exact Finset.mem_union_right _ ((mem_runDeferred_iff S.nextFrontier v).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (S.hr1_merge_s hL v hs)))))))
      · exact hlift (hmem (Or.inr (Or.inr (Or.inl ⟨Bool.eq_false_iff.mpr hL, hs⟩))))

/-- `RunCompl` after clean-run entry from a complement-charged `M1`-out frontier, given that the
neighbors of the retired junction vertex `F.pCur` are covered (the `hpCur_cov` hypothesis of
`outer_initRunFromM1_cov`). -/
theorem runCompl_initM1 {M : MinimalCounterexample19_72} {F : M1OutFrontier M}
    {in_m1_sel has_L1 st1_is_2 : Bool} {q_ext1 qb_ext : Nat}
    (S : M1RunInitStep F in_m1_sel has_L1 st1_is_2 q_ext1 qb_ext) {W : Finset Plane}
    (hcompl : ∀ v ∈ M.X, v ∉ W → v ∉ F.proc →
      v ∈ insert F.pCur (insOpt F.qLeft F.charged) ∪ unitNbs M.X F.pCur)
    (hpCur_cov : unitNbs M.X F.pCur ⊆ S.nextFrontier.charged ∪ runDeferred S.nextFrontier) :
    RunCompl S.nextFrontier W := by
  classical
  intro v hvX hvW hvP
  have hvP0 : v ∉ F.proc := fun h =>
    hvP (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))
  rcases Finset.mem_union.mp (hcompl v hvX hvW hvP0) with hk | hnb
  · have hw : v ∈ insert S.qB (insert F.pCur (insOpt F.qLeft F.charged)) :=
      Finset.mem_insert_of_mem hk
    by_cases hwr : v ∈ insOpt S.r1 ∅
    · rcases mem_insOpt_iff.mp hwr with hr | h0
      · exact Finset.mem_union_right _ ((mem_runDeferred_iff S.nextFrontier v).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr))))))
      · cases h0
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hw, hwr⟩)
  · exact hpCur_cov hnb

/-- **`RunCompl` Is Preserved by EVERY Clean-Run Column Step** (same reserved set `W`), provided a
pre-covered next-left flank `F.rNext` is kept as the new `rCur` (vacuous when `u_r = false`). -/
theorem runCompl_stepCol {M : MinimalCounterexample19_72} {F : RunFrontier M}
    {st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now : Bool}
    {te q_ext_k : Nat}
    (S : RunColStep F st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now te q_ext_k)
    {W : Finset Plane} (hcompl : RunCompl F W)
    (hrn : ∀ u, F.rNext = some u → S.rCurNext = some u) :
    RunCompl S.nextFrontier W := by
  classical
  intro v hvX hvW hvP
  have hin : v ∈ F.proc → v ∈ DPRun.colNextProc F S.pK S.qK S.tCur := by
    intro h; unfold DPRun.colNextProc; simp [mem_insOpt_iff, h]
  have hvP0 : v ∉ F.proc := fun h => hvP (hin h)
  have hlift : v ∈ DPRun.colNextCharged F S.tCur close_t_now →
      v ∈ S.nextFrontier.charged ∪ runDeferred S.nextFrontier := by
    intro hw
    by_cases hwfl : v ∈ DPRun.colFlanks S.sNext S.rCurNext S.rNextNext
    · unfold DPRun.colFlanks at hwfl
      simp only [mem_insOpt_iff, Finset.notMem_empty, or_false] at hwfl
      rcases hwfl with hs | hr | hrn'
      · exact Finset.mem_union_right _ ((mem_runDeferred_iff S.nextFrontier v).mpr
          (Or.inr (Or.inr (Or.inr (Or.inl hs)))))
      · exact Finset.mem_union_right _ ((mem_runDeferred_iff S.nextFrontier v).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr))))))
      · exact Finset.mem_union_right _ ((mem_runDeferred_iff S.nextFrontier v).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hrn'))))))
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hw, hwfl⟩)
  have hch3 : v ∈ insOpt F.sPrev (insOpt F.rCur (insOpt F.tPrev
      (insert F.pPrev (insert F.qPrev F.charged)))) →
      v ∈ DPRun.colNextCharged F S.tCur close_t_now := by
    intro hw
    unfold DPRun.colNextCharged
    cases close_t_now <;> simp [mem_insOpt_iff, hw]
  rcases Finset.mem_union.mp (hcompl v hvX hvW hvP0) with hc | hd
  · exact hlift (hch3 (by simp [mem_insOpt_iff, hc]))
  · rcases (mem_runDeferred_iff F v).mp hd with hp | hq | ht | hs | hr | hrn'
    · exact absurd (hp ▸ F.hp_mem) hvP0
    · exact absurd (hq ▸ F.hq_mem) hvP0
    · exact absurd (F.ht_mem v ht).1 hvP0
    · exact hlift (hch3 (by simp [mem_insOpt_iff, hs]))
    · exact hlift (hch3 (by simp [mem_insOpt_iff, hr]))
    · exact Finset.mem_union_right _ ((mem_runDeferred_iff S.nextFrontier v).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hrn v hrn')))))))

/-- **Coverage Discharge in the Exact Shape of `outer_stepRunCol_deg4_cov`:** under `RunCompl F W`,
the `hqPrev_cov` / `htPrev_cov` / `htCur_closed_cov` obligation for a vertex `x` only has to be
checked on the unit neighbors of `x` that are reserved (`W`) or already processed (`F.proc`). -/
theorem unitNbs_subset_colNext_of_runCompl {M : MinimalCounterexample19_72} {F : RunFrontier M}
    {W : Finset Plane} (hcompl : RunCompl F W) {x pK qK : Plane}
    {tCur sNext rCurNext rNextNext : Option Plane} {close_t_now : Bool}
    (hrn : ∀ u, F.rNext = some u → rCurNext = some u)
    (hknown : ∀ v ∈ unitNbs M.X x, v ∈ W ∨ v ∈ F.proc →
      v ∈ DPRun.colNextCharged F tCur close_t_now ∪
        insert pK (insert qK (insOpt (if close_t_now then none else tCur)
          (insOpt sNext (insOpt rCurNext (insOpt rNextNext ∅)))))) :
    unitNbs M.X x ⊆ DPRun.colNextCharged F tCur close_t_now ∪
      insert pK (insert qK (insOpt (if close_t_now then none else tCur)
        (insOpt sNext (insOpt rCurNext (insOpt rNextNext ∅))))) := by
  classical
  intro v hv
  by_cases h : v ∈ W ∨ v ∈ F.proc
  · exact hknown v hv h
  · have hvW : v ∉ W := fun hw => h (Or.inl hw)
    have hvP : v ∉ F.proc := fun hp => h (Or.inr hp)
    have hch3 : v ∈ insOpt F.sPrev (insOpt F.rCur (insOpt F.tPrev
        (insert F.pPrev (insert F.qPrev F.charged)))) →
        v ∈ DPRun.colNextCharged F tCur close_t_now := by
      intro hw
      unfold DPRun.colNextCharged
      cases close_t_now <;> simp [mem_insOpt_iff, hw]
    rcases Finset.mem_union.mp (hcompl v (Finset.mem_filter.mp hv).1 hvW hvP) with hc | hd
    · exact Finset.mem_union_left _ (hch3 (by simp [mem_insOpt_iff, hc]))
    · rcases (mem_runDeferred_iff F v).mp hd with hp | hq | ht | hs | hr | hrn'
      · exact absurd (hp ▸ F.hp_mem) hvP
      · exact absurd (hq ▸ F.hq_mem) hvP
      · exact absurd (F.ht_mem v ht).1 hvP
      · exact Finset.mem_union_left _ (hch3 (by simp [mem_insOpt_iff, hs]))
      · exact Finset.mem_union_left _ (hch3 (by simp [mem_insOpt_iff, hr]))
      · refine Finset.mem_union_right _ ?_
        simp [mem_insOpt_iff, hrn v hrn']

/-- **Arbitrary-Length `RunCompl` Runner (`∀ L ∈ ℕ`):** complement coverage survives ANY number of
consecutive clean-run column steps with the SAME reserved set `W`. -/
theorem runCompl_runCols {M : MinimalCounterexample19_72}
    (L : Nat) (F : Nat → RunFrontier M) (p : Nat → RunColParams) {W : Finset Plane}
    (h0 : RunCompl (F 0) W)
    (hstep : ∀ t < L,
      ∃ S : RunColStep (F t) (p t).stKm1Is3 (p t).tKm2Ex (p t).tEx (p t).uS (p t).uR
        (p t).sKm2Op (p t).sKm1Op (p t).rKm1Op (p t).rKOp (p t).closeTNow (p t).te (p t).qExtK,
        S.nextFrontier = F (t + 1) ∧
        (∀ u, (F t).rNext = some u → S.rCurNext = some u)) :
    RunCompl (F L) W := by
  induction L with
  | zero => exact h0
  | succ n ih =>
    have hn : RunCompl (F n) W := ih (fun t ht => hstep t (Nat.lt_succ_of_lt ht))
    obtain ⟨S, hSF, hrn⟩ := hstep n (Nat.lt_succ_self n)
    rw [← hSF]
    exact runCompl_stepCol S hn hrn

/-! ## Section 4: Arbitrary-Length Fixed-Point Run Refutation -/

/-- **Fixed-Point Run Refutation at `ra = none` (`runFix_refute_frontier`):**
For EVERY run length `L`, a verified fixed-point control trajectory (`checkFixEdge`), a verified
exit domination into `P_exit`, and `closeJuncPoolNonNeg (.std P_exit) tL 0 = true` at the end
junction give `False` on `MinimalCounterexample19_72`. -/
theorem runFix_refute_frontier {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (rEnd : Fin (numIntervals C)) (i0 : Fin C.poly.verts.length)
    (poolAt : Nat → List DP10) (L : Nat)
    (F : Nat → RunFrontier M) (ctrl : Nat → Nat) (p : Nat → RunColParams)
    (F_end : Frontier M) (P_exit : List DP13)
    (M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s : Bool) (end_ext : Nat)
    (hcov0 : RunFrontierCov C (F 0) (shiftVert C i0 0))
    (hP0 : SoundPool10 (F 0) (poolAt (ctrl 0)))
    (hstep : ∀ t < L,
      ∃ S : RunColStep (F t) (p t).stKm1Is3 (p t).tKm2Ex (p t).tEx (p t).uS (p t).uR
        (p t).sKm2Op (p t).sKm1Op (p t).rKm1Op (p t).rKOp (p t).closeTNow (p t).te (p t).qExtK,
        S.nextFrontier = F (t + 1) ∧
        (RunFrontierCov C (F t) (shiftVert C i0 t) →
          RunFrontierCov C (F (t + 1)) (shiftVert C i0 (t + 1))))
    (hchk : ∀ t < L, checkFixEdge poolAt (ctrl t) (ctrl (t + 1)) (p t) = true)
    (hexit_chk : (poolAt (ctrl L)).all (fun d =>
      P_exit.any (fun w =>
        DP13.leBool w (extractRunToFrontier M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s end_ext d))) = true)
    (hextract : ∀ d, SoundDP10 (F L) d →
      SoundDP13 F_end (extractRunToFrontier M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s end_ext d))
    {tL : Bool}
    (hcovEnd : JuncCov C (deg3Idx C rEnd) tL (.std F_end))
    (hclose : closeJuncPoolNonNeg (.std P_exit) tL 0 = true) :
    False :=
  outer_runFix_refute_none C rEnd hcovEnd
    (outer_runFix_to_frontier_cov C i0 poolAt L F ctrl p F_end P_exit
      M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s end_ext
      hcov0 hP0 hstep hchk hexit_chk hextract).2 hclose

end Erdos1066.Lower19_72.OuterStripRun
