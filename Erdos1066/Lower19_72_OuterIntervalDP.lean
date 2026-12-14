module

public import Erdos1066.Lower19_72_OuterPrefixDAG
public import Erdos1066.Lower19_72_OuterS3Bridge

@[expose] public section

/-!
# Unified Compositional Interval-Family DP Runners (`19 / 72`)

Zero-`sorry`, zero-`native_decide` compositional runners lifting all 12 outer-boundary DP step
constructors (`OuterStepBridge`, `OuterRunBridge`, `OuterColSteps`, `OuterRunBuilders`,
`OuterS3Bridge`) into full-interval `JuncCov` + `SoundJuncPool` transitions matching every
node family of our `19/72` automaton:
1. **`outer_prepNonM1_std_cov` & `outer_stepM1_junc_cov` & `outer_stepTriD1_junc_cov`:**
   Exact Lean 4 counterparts of `_prep_non_m1`, `merged1`, and `clean_h0` (`D = 1`).
2. **`outer_runCols_cov`:**
   Inductive multi-column clean-run runner (`L : ℕ` steps) with per-step `poolLeBool` domination,
   handling every finite clean-run, `ch2A`, `ch2B`, `A5`/`Ant`, `m5e`/`mnte`, `m5i`, `mnti`, and
   `E5`/`Ent` strip.
3. **`outer_s3_shiftPot_to_frontier_cov` & `outer_s3_shiftPot_to_open6_cov`:**
   Arbitrary-length (`L ∈ ℕ`, ZERO length cutoff!) shift-potential invariant runners for `S3_hi_4quad`
   combining `OuterS3Bridge.shiftPot_init_of_pool`, `shiftPot_run_cov_sound`, and
   `shiftPot_extract{Frontier,Open6}_of_poolLeBool`.
-/

namespace Erdos1066.Lower19_72.OuterIntervalDP

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPRun (DP10 RunFrontier SoundDP10 RunColStep insOpt)
open Erdos1066.Lower19_72.DPM1
open Erdos1066.Lower19_72.DPBridge
open Erdos1066.Lower19_72.DPCorner
open Erdos1066.Lower19_72.DPRuleCheck hiding poolCloseS13
open Erdos1066.Lower19_72.DPPeriodicity
open Erdos1066.Lower19_72.DPEval
open Erdos1066.Lower19_72.OuterDecomp
open Erdos1066.Lower19_72.OuterClose
open Erdos1066.Lower19_72.OuterChord
open Erdos1066.Lower19_72.OuterStepBridge
open Erdos1066.Lower19_72.OuterRunBridge
open Erdos1066.Lower19_72.OuterCertRunner
open Erdos1066.Lower19_72.OuterS3Bridge
open Erdos1066.Lower19_72.OuterColSteps
open Erdos1066.Lower19_72.OuterRunBuilders
open Erdos1066.Lower19_72.OuterPrefixDAG

/-! ## Section 1: Unified Interval Preparation & Single-Edge (`M1` & `triD1`) Runners -/

/-- Exact Lean 4 mirror of `_prep_non_m1` on a standard `FrontierCov` (`from_m1 = false`):
closes `sCur` if `!is_first && em_in != 1`, and charges `ext_j = 1` on `pCur` if
`!is_first && !tL_in && !t0_cur`! -/
theorem outer_prepNonM1_std_cov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    {F : Frontier M} {i : Fin C.poly.verts.length} {P : List DP13}
    {tL_in t0_cur is_first : Bool} {em_in : Nat}
    (hcov : JuncCov C i tL_in (.std F)) (hP : SoundPool13 F P)
    (hE_exists : is_first = false → tL_in = false → t0_cur = false →
      ∀ F1 : Frontier M,
        F1.proc = F.proc → F1.pCur = F.pCur → F1.qCur = F.qCur →
        (F1.sCur = F.sCur ∨ F1.sCur = none) →
        F.charged ⊆ F1.charged → F1.charged ⊆ F.charged ∪ F.deferred →
        FrontierCov C F1 i →
        ∃ E : Finset Plane,
          E ⊆ unitNbs M.X F1.pCur \ (F1.charged ∪ F1.deferred) ∧ E.card ≤ 1 ∧ F.preSet ⊆ E ∧
          unitNbs M.X F1.pCur ⊆ insert (C.poly.v (C.poly.next i)) (F1.charged ∪ E ∪ F1.deferred)) :
    let P1 := if !is_first && em_in != 1 then poolCloseS13 P else P
    let ext_j := if !is_first && !tL_in && !t0_cur then 1 else 0
    let P2 := if ext_j == 0 then P1 else poolChargeXp13 ext_j P1
    ∃ F' : Frontier M,
      F'.proc = F.proc ∧ F'.pCur = F.pCur ∧ F'.qCur = F.qCur ∧
      (F'.sCur = F.sCur ∨ F'.sCur = none) ∧
      (!is_first && em_in != 1 → F'.sCur = none) ∧
      (F.preSet = ∅ ∨ (is_first = false ∧ tL_in = false ∧ t0_cur = false) → F'.preSet = ∅) ∧
      (is_first = false ∧ tL_in = false ∧ t0_cur = false →
        unitNbs M.X F'.pCur ⊆ insert (C.poly.v (C.poly.next i)) (F'.charged ∪ F'.deferred)) ∧
      JuncCov C i tL_in (.std F') ∧ SoundPool13 F' P2 := by
  classical
  obtain ⟨hFcov, hq_eq⟩ := hcov
  -- Step A: optionally close `sCur`:
  have hStepA :
      let P1 := if !is_first && em_in != 1 then poolCloseS13 P else P
      ∃ F1 : Frontier M,
        F1.proc = F.proc ∧ F1.pCur = F.pCur ∧ F1.qCur = F.qCur ∧
        (F1.sCur = F.sCur ∨ F1.sCur = none) ∧
        (!is_first && em_in != 1 → F1.sCur = none) ∧
        F1.preSet = F.preSet ∧
        F.charged ⊆ F1.charged ∧ F1.charged ⊆ F.charged ∪ F.deferred ∧
        FrontierCov C F1 i ∧ SoundPool13 F1 P1 := by
    by_cases hcs : (!is_first && em_in != 1) = true
    · simp only [hcs, ↓reduceIte]
      obtain ⟨F1, hp, hpc, hq, hs, hpre1, hsub, hsubcd, hcov1, hP1⟩ := outer_closeS_cov C hFcov hP
      exact ⟨F1, hp, hpc, hq, Or.inr hs, fun _ => hs, hpre1, hsub, hsubcd, hcov1, hP1⟩
    · simp only [hcs, Bool.false_eq_true, ↓reduceIte]
      exact ⟨F, rfl, rfl, rfl, Or.inl rfl, fun h => False.elim h, rfl, Finset.Subset.rfl,
        Finset.subset_union_left, hFcov, hP⟩
  obtain ⟨F1, h1p, h1pc, h1q, h1s_or, h1s, h1pre, h1sub, h1subcd, hcov1, hP1⟩ := hStepA
  -- Step B: optionally charge `ext_j = 1` on `pCur`:
  by_cases hch : (!is_first && !tL_in && !t0_cur) = true
  · have hf : is_first = false := by cases is_first <;> simp at hch ⊢
    have htL : tL_in = false := by cases is_first <;> cases tL_in <;> simp at hch ⊢
    have ht0 : t0_cur = false := by cases is_first <;> cases tL_in <;> cases t0_cur <;> simp at hch ⊢
    obtain ⟨E, hEsub, hEcard, hpreE, hEcov⟩ := hE_exists hf htL ht0 F1 h1p h1pc h1q h1s_or h1sub h1subcd hcov1
    obtain ⟨F2, h2p, h2ch, h2pc, h2q, h2s, h2pre, hcov2, hP2⟩ := outer_chargeXp_cov C hcov1 hP1 E hEsub 1 hEcard
    have h2def : F2.deferred = F1.deferred := by
      unfold Frontier.deferred; rw [h2pc, h2q, h2s]
    refine ⟨F2, h2p.trans h1p, h2pc.trans h1pc, h2q.trans h1q,
      by rwa [h2s], fun h => h2s.trans (h1s h),
      fun _ => by rw [h2pre, h1pre, Finset.sdiff_eq_empty_iff_subset]; exact hpreE,
      fun _ => by rw [h2pc, h2ch, h2def]; exact hEcov,
      ⟨hcov2, by rw [h2q, h1q, hq_eq]⟩, ?_⟩
    simpa [hch] using hP2
  · refine ⟨F1, h1p, h1pc, h1q, h1s_or, h1s, ?_, ?_, ⟨hcov1, by rw [h1q, hq_eq]⟩, ?_⟩
    · rintro (hpe | ⟨hf, htL, ht0⟩)
      · rw [h1pre, hpe]
      · simp [hf, htL, ht0] at hch
    · rintro ⟨hf, htL, ht0⟩; simp [hf, htL, ht0] at hch
    · simpa [hch] using hP1

/-- Unified single-interval `M1` runner (`merged1`, `intLen C r = 1`, `¬ isTriEdge`):
handles BOTH `F = .std Fs` (via `outer_stepM1_fromFrontier_cov`) AND `F = .m1 Fm`
(via `outer_closeM1NonTri_chargeXp_cov` + `outer_stepM1_fromFrontier_cov`)! -/
theorem outer_stepM1_junc_cov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hlen : intLen C r = 1)
    (hnot_tri : ¬ isTriEdge M.X C (deg3Idx C r))
    {F : JuncFrontier M} {P : JuncPool} {tL_in : Bool}
    (hcov : JuncCov C (deg3Idx C r) tL_in F) (hP : SoundJuncPool F P)
    (hstd_ok : ∀ (Fs : Frontier M), F = .std Fs →
      C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r)) ∉ Fs.proc ∧
      C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r)) ∉ Fs.charged ∧
      (∀ x ∈ Fs.proc, dist x (C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r))) = 1 → x = Fs.pCur) ∧
      (unitNbs M.X (C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r))) ∩ Fs.charged = ∅) ∧
      (∀ u, Fs.sCur = some u →
        u ≠ C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r)) ∧
        dist (C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r))) u ≠ 1) ∧
      (unitNbs M.X Fs.pCur ⊆ insert (C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r))) (Fs.charged ∪ Fs.deferred)))
    (hm1_ok : ∀ (Fm : M1OutFrontier M), F = .m1 Fm →
      (∀ wB ∈ unitNbs M.X Fm.pCur,
        wB ≠ C.poly.v (C.poly.prev (deg3Idx C r)) →
        wB ≠ C.poly.v (C.poly.next (deg3Idx C r)) →
        wB ∉ Fm.proc ∧ (∀ x ∈ Fm.proc, dist x wB = 1 → x = Fm.pCur ∨ Fm.qLeft = some x ∨ wB ∈ Fm.preSet)) ∧
      (∀ x ∈ Fm.proc, dist x (C.poly.v (C.poly.next (deg3Idx C r))) = 1 → x = Fm.pCur) ∧
      C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r)) ∉ Fm.proc ∧
      C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r)) ∉ Fm.charged ∧
      (∀ q, Fm.qLeft = some q → q ≠ C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r))) ∧
      (unitNbs M.X (C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r))) ∩ insOpt Fm.qLeft Fm.charged = ∅) ∧
      (∀ wB ∈ unitNbs M.X Fm.pCur,
        wB ≠ C.poly.v (C.poly.prev (deg3Idx C r)) →
        wB ≠ C.poly.v (C.poly.next (deg3Idx C r)) →
        dist (C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r))) wB ≠ 1 ∧
        wB ≠ C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r))))
    (hnot_m1In : ∀ Fmi, F ≠ .m1In Fmi) :
    let P_out : List DP14 :=
      match P with
      | .std P13 => poolStepM1 tL_in false P13
      | .m1 P14 => poolStepM1 false false (paretoMap DP13.leBool (fun d => (closeM1NonTri d).chargeXp 1) P14)
    ∃ F' : M1OutFrontier M,
      JuncCov C (deg3Idx C (cycNext (numIntervals_pos C) r)) false (.m1 F') ∧
      SoundJuncPool (.m1 F') (.m1 P_out) := by
  classical
  cases F with
  | m1In Fmi => exact absurd rfl (hnot_m1In Fmi)
  | std Fs =>
    cases P with
    | m1 _ => exact False.elim hP
    | std P13 =>
      obtain ⟨hFcov, hq_eq⟩ := hcov
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hstd_ok Fs rfl
      obtain ⟨F', _, _, _, hmcov', hP'⟩ :=
        outer_stepM1_fromFrontier_cov C r hlen hnot_tri hFcov hP tL_in hq_eq h1 h2 h3 h4 h5 h6
      exact ⟨F', ⟨hmcov', rfl⟩, hP'⟩
  | m1 Fm =>
    cases P with
    | std _ => exact False.elim hP
    | m1 P14 =>
      obtain ⟨hmcov, _⟩ := hcov
      obtain ⟨hwB_free, hpN_only, hpB_np, hpB_nch, hqL_ne, hpB_ext, hwB_not_pB⟩ := hm1_ok Fm rfl
      -- Close `M1OutFrontier` into standard `Frontier` (`qCur = none, sCur = none`), then step across `M1`:
      let i := deg3Idx C r
      let pB := C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r))
      have hnext : C.poly.next i = deg3Idx C (cycNext (numIntervals_pos C) r) := by
        have h1 := intVert_next C r 0
        rw [intVert_zero, show (0 : ℕ) + 1 = intLen C r by omega, intVert_last] at h1
        exact h1
      obtain ⟨wB, hwBX, hwB_ne_pP, _, hwB_ne_pN, hwB_nbs⟩ := deg3_exists_unique_intNb C i (deg3Idx_deg C r)
      have hwB_in : wB ∈ unitNbs M.X Fm.pCur := by rw [hmcov.hpCur, hwB_nbs]; simp
      obtain ⟨hwB_not_proc, hwB_only⟩ := hwB_free wB hwB_in hwB_ne_pP hwB_ne_pN
      obtain ⟨hpB_not_wB, hwB_ne_pB⟩ := hwB_not_pB wB hwB_in hwB_ne_pP hwB_ne_pN
      let Fmid : Frontier M :=
        { proc := Fm.proc
          hproc_sub := Fm.hproc_sub
          charged := insert wB (insOpt Fm.qLeft Fm.charged)
          hcharged_sub := Finset.insert_subset hwBX
            (DPRun.insOpt_subset Fm.hcharged_sub (fun q hq => (Fm.hq_sub q hq).1))
          pCur := Fm.pCur
          hp_mem := Fm.hp_mem
          hp_not_ch := by
            rw [Finset.mem_insert]; push Not
            exact ⟨fun h => hwB_not_proc (h ▸ Fm.hp_mem),
              DPRun.notMem_insOpt Fm.hp_not_ch (fun q hq => (Fm.hq_sub q hq).2.2)⟩
          qCur := none
          sCur := none
          hq_sub := fun _ h => by cases h
          hs_sub := fun _ h => by cases h
          hqs_ne := fun _ _ _ h => by cases h }
      have hpPrev_ins : C.poly.v (C.poly.prev i) ∈ insOpt Fm.qLeft Fm.charged := by
        cases Fm.qLeft with
        | none => exact hmcov.hpPrev_ch
        | some q => exact Finset.mem_insert_of_mem hmcov.hpPrev_ch
      have hcovMid : FrontierCov C Fmid i := by
        refine ⟨hmcov.hpCur, Finset.mem_insert_of_mem hpPrev_ins,
          (fun _ h => by cases h), Finset.empty_subset _, ?_⟩
        intro x hx hne v hv
        refine Finset.mem_union_left _ ?_
        rcases Finset.mem_union.mp (hmcov.hcov_inner x hx hne hv) with hL | hR
        · rcases Finset.mem_insert.mp hL with rfl | hch
          · exact Finset.mem_union_right _ (by unfold Frontier.deferred; simp [Fmid])
          · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hch)
        · rw [hmcov.hpCur, hwB_nbs] at hR; simp only [Finset.mem_insert, Finset.mem_singleton] at hR
          rcases hR with rfl | rfl | rfl
          · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hpPrev_ins)
          · exact absurd (hpN_only x hx (Finset.mem_filter.mp hv).2) hne
          · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
      have hPmid : SoundPool13 Fmid (paretoMap DP13.leBool (fun d => (closeM1NonTri d).chargeXp 1) P14) :=
        SoundPool13.paretoMap_from14
          (fun d hd => SoundM1Out.closeNonTri_chargeXp wB hwBX hwB_not_proc hwB_only hd) hP
      have hpB_nch_mid : pB ∉ Fmid.charged := by
        rw [Finset.mem_insert]; push Not
        exact ⟨hwB_ne_pB.symm, DPRun.notMem_insOpt hpB_nch hqL_ne⟩
      have hpB_ext_mid : unitNbs M.X pB ∩ Fmid.charged = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv; obtain ⟨hnb, hch⟩ := Finset.mem_inter.mp hv
        rcases Finset.mem_insert.mp hch with rfl | hins
        · exact hpB_not_wB (Finset.mem_filter.mp hnb).2
        · have hm : v ∈ unitNbs M.X pB ∩ insOpt Fm.qLeft Fm.charged := Finset.mem_inter.mpr ⟨hnb, hins⟩
          rw [hpB_ext] at hm; exact Finset.notMem_empty _ hm
      have hpA_cov_mid : unitNbs M.X Fmid.pCur ⊆ insert pB (Fmid.charged ∪ Fmid.deferred) := by
        intro v hv
        rw [show Fmid.pCur = C.poly.v i from hmcov.hpCur, hwB_nbs] at hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_insert_of_mem hpPrev_ins))
        · rw [hnext]; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
      obtain ⟨F', _, _, _, hmcov', hP'⟩ :=
        outer_stepM1_fromFrontier_cov C r hlen hnot_tri hcovMid hPmid false rfl
          hpB_np hpB_nch_mid (fun x hx hd => hpN_only x hx (by rwa [hnext])) hpB_ext_mid
          (fun _ h => by cases h) hpA_cov_mid
      exact ⟨F', ⟨hmcov', rfl⟩, hP'⟩

/-- **2-Hop-Free `preSwap` Single-Interval `M1` Runner (`outer_stepM1_junc_wB_cov`):**
Same as `outer_stepM1_junc_cov`, automatically erasing `unitNbs M.X pB ∩ ch0` into `F'.preSet`
so `unitNbs M.X pB ∩ (charged \ F'.preSet) = ∅` needs ZERO 2-hop assumption! -/
theorem outer_stepM1_junc_wB_cov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hlen : intLen C r = 1)
    (hnot_tri : ¬ isTriEdge M.X C (deg3Idx C r))
    {F : JuncFrontier M} {P : JuncPool} {tL_in : Bool}
    (hcov : JuncCov C (deg3Idx C r) tL_in F) (hP : SoundJuncPool F P)
    (hstd_ok : ∀ (Fs : Frontier M), F = .std Fs →
      let pB := C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r))
      pB ∉ Fs.proc ∧ pB ∉ Fs.charged ∧
      (∀ x ∈ Fs.proc, dist x pB = 1 → x = Fs.pCur) ∧
      (∀ u, Fs.sCur = some u → u ≠ pB) ∧
      (unitNbs M.X Fs.pCur ⊆ insert pB (Fs.charged ∪ Fs.deferred)))
    (hm1_ok : ∀ (Fm : M1OutFrontier M), F = .m1 Fm →
      let i := deg3Idx C r
      let pB := C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r))
      (∀ wA ∈ unitNbs M.X Fm.pCur,
        wA ≠ C.poly.v (C.poly.prev i) → wA ≠ C.poly.v (C.poly.next i) →
        wA ∉ Fm.proc ∧
        (∀ x ∈ Fm.proc, dist x wA = 1 → x = Fm.pCur ∨ Fm.qLeft = some x ∨ wA ∈ Fm.preSet) ∧
        wA ≠ pB) ∧
      (∀ x ∈ Fm.proc, dist x (C.poly.v (C.poly.next i)) = 1 → x = Fm.pCur) ∧
      pB ∉ Fm.proc ∧ pB ∉ Fm.charged ∧
      (∀ q, Fm.qLeft = some q → q ≠ pB))
    (hnot_m1In : ∀ Fmi, F ≠ .m1In Fmi) :
    let P_out : List DP14 :=
      match P with
      | .std P13 => poolStepM1 tL_in false P13
      | .m1 P14 => poolStepM1 false false (paretoMap DP13.leBool (fun d => (closeM1NonTri d).chargeXp 1) P14)
    ∃ F' : M1OutFrontier M,
      (∀ w ∈ F'.preSet, w ∉ F'.proc) ∧
      (∀ w ∈ unitNbs M.X F'.pCur,
        (∀ Fs, F = .std Fs → w ∈ (match Fs.sCur with | some u => insert u Fs.charged | none => Fs.charged) → w ∈ F'.preSet) ∧
        (∀ Fm, F = .m1 Fm → w ∈ insOpt Fm.qLeft Fm.charged → w ∈ F'.preSet)) ∧
      (match F with
       | .std Fs =>
         F'.proc = insert (C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r))) Fs.proc ∧
         F'.qLeft = Fs.qCur ∧
         F'.charged ⊆ insert Fs.pCur (match Fs.sCur with | some u => insert u Fs.charged | none => Fs.charged) ∧
         (match Fs.sCur with | some u => insert u Fs.charged | none => Fs.charged) ⊆ F'.charged ∪ unitNbs M.X F'.pCur
       | .m1 Fm =>
         F'.proc = insert (C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r))) Fm.proc ∧
         F'.qLeft = none ∧
         (∃ wA ∈ unitNbs M.X Fm.pCur,
           F'.charged ⊆ insert Fm.pCur (insert wA (insOpt Fm.qLeft Fm.charged)) ∧
           insert wA (insOpt Fm.qLeft Fm.charged) ⊆ F'.charged ∪ unitNbs M.X F'.pCur)
       | .m1In _ => False) ∧
      JuncCov C (deg3Idx C (cycNext (numIntervals_pos C) r)) false (.m1 F') ∧
      SoundJuncPool (.m1 F') (.m1 P_out) := by
  classical
  cases F with
  | m1In Fmi => exact absurd rfl (hnot_m1In Fmi)
  | std Fs =>
    cases P with
    | m1 _ => exact False.elim hP
    | std P13 =>
      obtain ⟨hFcov, hq_eq⟩ := hcov
      obtain ⟨h1, h2, h3, h6, h7⟩ := hstd_ok Fs rfl
      let pB := C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r))
      let ch0 : Finset Plane := match Fs.sCur with | some u => insert u Fs.charged | none => Fs.charged
      let Sw : Finset Plane := unitNbs M.X pB ∩ ch0
      have hSw_ch : ∀ w ∈ Sw, w ∉ insert pB Fs.proc ∧ w ∈ ch0 := by
        intro w hw
        obtain ⟨hnb, hch⟩ := Finset.mem_inter.mp hw
        refine ⟨?_, hch⟩
        rw [Finset.mem_insert]; push Not
        refine ⟨fun h => by have hd := (Finset.mem_filter.mp hnb).2; rw [h, dist_self] at hd; norm_num at hd,
          fun hmem => ?_⟩
        have hEq : w = Fs.pCur := h3 w hmem (by rw [dist_comm]; exact (Finset.mem_filter.mp hnb).2)
        subst hEq
        dsimp only [ch0] at hch
        cases hs : Fs.sCur with
        | none => rw [hs] at hch; exact Fs.hp_not_ch hch
        | some u =>
          rw [hs, Finset.mem_insert] at hch
          rcases hch with heq | hch'
          · exact (Fs.hs_sub u hs).2.1 (heq ▸ Fs.hp_mem)
          · exact Fs.hp_not_ch hch'
      have hpB_ext : unitNbs M.X pB ∩ (ch0 \ Sw) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv; obtain ⟨hnb, hsd⟩ := Finset.mem_inter.mp hv
        exact (Finset.mem_sdiff.mp hsd).2 (Finset.mem_inter.mpr ⟨hnb, (Finset.mem_sdiff.mp hsd).1⟩)
      obtain ⟨F', hproc', hch', hpCur', hqL', hpre', hmcov', hP'⟩ :=
        outer_stepM1_fromFrontier_wB_cov C r hlen hnot_tri hFcov hP tL_in hq_eq
          h1 h2 h3 Sw Finset.inter_subset_left hSw_ch hpB_ext h6 h7
      refine ⟨F', fun w hw => by rw [hproc']; exact (hSw_ch w (hpre' ▸ hw)).1, ?_, ?_, ⟨hmcov', rfl⟩, hP'⟩
      · intro w hw
        refine ⟨fun Fs' hEq hwch => ?_, fun _ hEq => by cases hEq⟩
        cases hEq
        rw [hpre']; exact Finset.mem_inter.mpr ⟨by dsimp only [pB]; rwa [← hpCur'], hwch⟩
      · refine ⟨hproc', hqL', ?_, ?_⟩
        · intro z hz
          rw [hch'] at hz
          rcases Finset.mem_insert.mp hz with rfl | hsd
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hsd).1
        · intro z hz
          by_cases hzn : z ∈ unitNbs M.X F'.pCur
          · exact Finset.mem_union_right _ hzn
          · refine Finset.mem_union_left _ ?_
            rw [hch']
            exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hz, fun hSw => hzn (by rw [hpCur']; exact (Finset.mem_inter.mp hSw).1)⟩)
  | m1 Fm =>
    cases P with
    | std _ => exact False.elim hP
    | m1 P14 =>
      obtain ⟨hmcov, _⟩ := hcov
      obtain ⟨hwA_all, hpN_only, hpB_np, hpB_nch, hqL_ne⟩ := hm1_ok Fm rfl
      let i := deg3Idx C r
      let pB := C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r))
      have hnext : C.poly.next i = deg3Idx C (cycNext (numIntervals_pos C) r) := by
        have h1 := intVert_next C r 0
        rw [intVert_zero, show (0 : ℕ) + 1 = intLen C r by omega, intVert_last] at h1
        exact h1
      obtain ⟨wA, hwAX, hwA_ne_pP, _, hwA_ne_pN, hwA_nbs⟩ := deg3_exists_unique_intNb C i (deg3Idx_deg C r)
      have hwA_in : wA ∈ unitNbs M.X Fm.pCur := by rw [hmcov.hpCur, hwA_nbs]; simp
      obtain ⟨hwA_not_proc, hwA_only, hwA_ne_pB⟩ := hwA_all wA hwA_in hwA_ne_pP hwA_ne_pN
      let Fmid : Frontier M :=
        { proc := Fm.proc
          hproc_sub := Fm.hproc_sub
          charged := insert wA (insOpt Fm.qLeft Fm.charged)
          hcharged_sub := Finset.insert_subset hwAX
            (DPRun.insOpt_subset Fm.hcharged_sub (fun q hq => (Fm.hq_sub q hq).1))
          pCur := Fm.pCur
          hp_mem := Fm.hp_mem
          hp_not_ch := by
            rw [Finset.mem_insert]; push Not
            exact ⟨fun h => hwA_not_proc (h ▸ Fm.hp_mem),
              DPRun.notMem_insOpt Fm.hp_not_ch (fun q hq => (Fm.hq_sub q hq).2.2)⟩
          qCur := none
          sCur := none
          hq_sub := fun _ h => by cases h
          hs_sub := fun _ h => by cases h
          hqs_ne := fun _ _ _ h => by cases h }
      have hpPrev_ins : C.poly.v (C.poly.prev i) ∈ insOpt Fm.qLeft Fm.charged := by
        cases Fm.qLeft with
        | none => exact hmcov.hpPrev_ch
        | some q => exact Finset.mem_insert_of_mem hmcov.hpPrev_ch
      have hcovMid : FrontierCov C Fmid i := by
        refine ⟨hmcov.hpCur, Finset.mem_insert_of_mem hpPrev_ins,
          (fun _ h => by cases h), Finset.empty_subset _, ?_⟩
        intro x hx hne v hv
        refine Finset.mem_union_left _ ?_
        rcases Finset.mem_union.mp (hmcov.hcov_inner x hx hne hv) with hL | hR
        · rcases Finset.mem_insert.mp hL with rfl | hch
          · exact Finset.mem_union_right _ (by unfold Frontier.deferred; simp [Fmid])
          · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hch)
        · rw [hmcov.hpCur, hwA_nbs] at hR; simp only [Finset.mem_insert, Finset.mem_singleton] at hR
          rcases hR with rfl | rfl | rfl
          · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hpPrev_ins)
          · exact absurd (hpN_only x hx (Finset.mem_filter.mp hv).2) hne
          · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
      have hPmid : SoundPool13 Fmid (paretoMap DP13.leBool (fun d => (closeM1NonTri d).chargeXp 1) P14) :=
        SoundPool13.paretoMap_from14
          (fun d hd => SoundM1Out.closeNonTri_chargeXp wA hwAX hwA_not_proc hwA_only hd) hP
      have hpB_nch_mid : pB ∉ Fmid.charged := by
        rw [Finset.mem_insert]; push Not
        exact ⟨hwA_ne_pB.symm, DPRun.notMem_insOpt hpB_nch hqL_ne⟩
      have hpA_cov_mid : unitNbs M.X Fmid.pCur ⊆ insert pB (Fmid.charged ∪ Fmid.deferred) := by
        intro v hv
        rw [show Fmid.pCur = C.poly.v i from hmcov.hpCur, hwA_nbs] at hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_insert_of_mem hpPrev_ins))
        · rw [hnext]; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
      let Sw : Finset Plane := unitNbs M.X pB ∩ Fmid.charged
      have hSw_ch : ∀ w ∈ Sw, w ∉ insert pB Fmid.proc ∧ w ∈ Fmid.charged := by
        intro w hw
        obtain ⟨hnb, hch⟩ := Finset.mem_inter.mp hw
        refine ⟨?_, hch⟩
        rw [Finset.mem_insert]; push Not
        refine ⟨fun h => by have hd := (Finset.mem_filter.mp hnb).2; rw [h, dist_self] at hd; norm_num at hd,
          fun hmem => ?_⟩
        have hEq : w = Fmid.pCur := hpN_only w hmem (by rw [hnext, dist_comm]; exact (Finset.mem_filter.mp hnb).2)
        exact Fmid.hp_not_ch (hEq ▸ hch)
      have hpB_ext : unitNbs M.X pB ∩ (Fmid.charged \ Sw) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv; obtain ⟨hnb, hsd⟩ := Finset.mem_inter.mp hv
        exact (Finset.mem_sdiff.mp hsd).2 (Finset.mem_inter.mpr ⟨hnb, (Finset.mem_sdiff.mp hsd).1⟩)
      obtain ⟨F', hproc', hch', hpCur', hqL', hpre', hmcov', hP'⟩ :=
        outer_stepM1_fromFrontier_wB_cov C r hlen hnot_tri hcovMid hPmid false rfl
          hpB_np hpB_nch_mid (fun x hx hd => hpN_only x hx (by rwa [hnext]))
          Sw Finset.inter_subset_left hSw_ch hpB_ext (fun _ h => by cases h) hpA_cov_mid
      refine ⟨F', fun w hw => by rw [hproc']; exact (hSw_ch w (hpre' ▸ hw)).1, ?_, ?_, ⟨hmcov', rfl⟩, hP'⟩
      · intro w hw
        refine ⟨(fun _ hEq => by cases hEq), fun Fm' hEq hwch => ?_⟩
        cases hEq
        rw [hpre']
        exact Finset.mem_inter.mpr ⟨by dsimp only [pB]; rwa [← hpCur'], Finset.mem_insert_of_mem hwch⟩
      · refine ⟨hproc', hqL', wA, hwA_in, ?_, ?_⟩
        · intro z hz
          rw [hch'] at hz
          rcases Finset.mem_insert.mp hz with rfl | hsd
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hsd).1
        · intro z hz
          by_cases hzn : z ∈ unitNbs M.X F'.pCur
          · exact Finset.mem_union_right _ hzn
          · refine Finset.mem_union_left _ ?_
            rw [hch']
            exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hz, fun hSw => hzn (by rw [hpCur']; exact (Finset.mem_inter.mp hSw).1)⟩)

/-! ## Section 2: Inductive Multi-Column Clean-Run Runner (`outer_runCols_cov`) -/

/-- **Inductive Multi-Column Clean-Run Runner (`outer_runCols_cov`):**
Advances `(RunFrontierCov C (F 0) (shiftVert C i0 0), SoundPool10 (F 0) (P 0))` across ANY
`L : ℕ` consecutive columns, allowing `poolLeBool DP10.leBool` re-certification at every step! -/
theorem outer_runCols_cov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (i0 : Fin C.poly.verts.length) (L : ℕ)
    (F : ℕ → RunFrontier M) (P : ℕ → List DP10)
    (hcov0 : RunFrontierCov C (F 0) (shiftVert C i0 0))
    (hP0 : SoundPool10 (F 0) (P 0))
    (hstep : ∀ t < L,
      RunFrontierCov C (F t) (shiftVert C i0 t) →
      SoundPool10 (F t) (P t) →
      RunFrontierCov C (F (t + 1)) (shiftVert C i0 (t + 1)) ∧
      SoundPool10 (F (t + 1)) (P (t + 1))) :
    RunFrontierCov C (F L) (shiftVert C i0 L) ∧ SoundPool10 (F L) (P L) := by
  induction L with
  | zero => exact ⟨hcov0, hP0⟩
  | succ m ih =>
    obtain ⟨hc, hp⟩ := ih (fun t ht => hstep t (by omega))
    exact hstep m (Nat.lt_succ_self m) hc hp

/-! ## Section 3: Arbitrary-Length (`L ∈ ℕ`) `S3_hi_4quad` Shift-Potential Interval Runners -/

/-- **Arbitrary-Length (`L ∈ ℕ`) `S3_hi` Clean-Run → `FrontierCov` Runner (`outer_s3_shiftPot_to_frontier_cov`):**
Composes `shiftPot_init_of_pool` + `shiftPot_run_cov_sound` + `shiftPot_extractFrontier_of_poolLeBool`
to produce `SoundPool13 F_end P_exit` for **EVERY run length `L ∈ ℕ`** simultaneously (ZERO length cutoff!)! -/
theorem outer_s3_shiftPot_to_frontier_cov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (i0 : Fin C.poly.verts.length)
    (dp : Nat → DP10) (pot : Nat → Int) (initStates : List Nat) (L : Nat)
    (F : Nat → RunFrontier M) (P0 : List DP10) (F_end : Frontier M) (P_exit : List DP13)
    (u_r_same t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now : Nat → Bool)
    (t_ext q_ext_k : Nat → Nat)
    (M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s : Bool) (end_ext : Nat)
    (hcov0 : RunFrontierCov C (F 0) (shiftVert C i0 0))
    (hP0 : SoundPool10 (F 0) P0)
    (hinit_chk : P0.all (fun d => initStates.any (fun u => DP10.leShiftBool (pot u) (dp u) d)) = true)
    (hstep : ∀ t < L,
      ∃ S : RunColStep (F t) (u_r_same t) (t_km2_ex t) (t_ex t) (u_s t) (u_r t)
        (s_km2_op t) (s_km1_op t) (r_km1_op t) (r_k_op t) (close_t_now t) (t_ext t) (q_ext_k t),
        S.nextFrontier = F (t + 1) ∧
        (RunFrontierCov C (F t) (shiftVert C i0 t) →
          RunFrontierCov C (F (t + 1)) (shiftVert C i0 (t + 1))))
    (hpath : ∀ u0 ∈ initStates, ∃ (u : Nat → Nat) (g : Nat → Int),
      u 0 = u0 ∧
      (∀ t < L,
        DP10.leShiftBool (g t) (dp (u (t + 1)))
          (DP10.stepCol (u_r_same t) (t_km2_ex t) (t_ex t) (u_s t) (u_r t)
            (s_km2_op t) (s_km1_op t) (r_km1_op t) (r_k_op t) (close_t_now t) (t_ext t) (q_ext_k t) (dp (u t))) = true) ∧
      (∀ t < L, pot (u (t + 1)) ≤ pot (u t) + g t) ∧
      (∀ t ≤ L, -100000 ≤ pot (u t)) ∧
      P_exit.any (fun w =>
        DP13.leBool w (extractRunToFrontier M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s end_ext
          (DP10.shift (pot (u L)) (dp (u L))))) = true)
    (hextract : ∀ d, SoundDP10 (F L) d →
      SoundDP13 F_end (extractRunToFrontier M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s end_ext d)) :
    RunFrontierCov C (F L) (shiftVert C i0 L) ∧ SoundPool13 F_end P_exit := by
  obtain ⟨u0, hu0_mem, hsnd0⟩ := shiftPot_init_of_pool hP0 hinit_chk
  obtain ⟨u, g, hu0_eq, hdom, hpot_step, hpot_lo, hexit_dom⟩ := hpath u0 hu0_mem
  have hinit' : SoundDP10 (F 0) (DP10.shift (pot (u 0)) (dp (u 0))) := by rwa [hu0_eq]
  obtain ⟨hcovL, hsndL⟩ := shiftPot_run_cov_sound C i0 dp pot L F u g
    u_r_same t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now t_ext q_ext_k
    hstep hdom hpot_step hpot_lo hcov0 hinit'
  exact ⟨hcovL, shiftPot_extractFrontier_of_poolLeBool hsndL hextract hexit_dom⟩

/-- **Arbitrary-Length (`L ∈ ℕ`) `S3_hi` Open-Left Run → `Open6Cov` Runner (`outer_s3_shiftPot_to_open6_cov`):**
Same zero-cutoff invariant runner exiting into `SoundPool6 F_open P_exit` for left flanks of
`mid5+1def` and `midnt+1def` inside `S3_hi_4quad`! -/
theorem outer_s3_shiftPot_to_open6_cov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (i0 : Fin C.poly.verts.length)
    (dp : Nat → DP10) (pot : Nat → Int) (initStates : List Nat) (L : Nat)
    (F : Nat → RunFrontier M) (P0 : List DP10) (F_open : Open6Frontier M false) (P_exit : List DP6)
    (u_r_same t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now : Nat → Bool)
    (t_ext q_ext_k : Nat → Nat)
    (L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex_end : Bool)
    (hcov0 : RunFrontierCov C (F 0) (shiftVert C i0 0))
    (hP0 : SoundPool10 (F 0) P0)
    (hinit_chk : P0.all (fun d => initStates.any (fun u => DP10.leShiftBool (pot u) (dp u) d)) = true)
    (hstep : ∀ t < L,
      ∃ S : RunColStep (F t) (u_r_same t) (t_km2_ex t) (t_ex t) (u_s t) (u_r t)
        (s_km2_op t) (s_km1_op t) (r_km1_op t) (r_k_op t) (close_t_now t) (t_ext t) (q_ext_k t),
        S.nextFrontier = F (t + 1) ∧
        (RunFrontierCov C (F t) (shiftVert C i0 t) →
          RunFrontierCov C (F (t + 1)) (shiftVert C i0 (t + 1))))
    (hpath : ∀ u0 ∈ initStates, ∃ (u : Nat → Nat) (g : Nat → Int),
      u 0 = u0 ∧
      (∀ t < L,
        DP10.leShiftBool (g t) (dp (u (t + 1)))
          (DP10.stepCol (u_r_same t) (t_km2_ex t) (t_ex t) (u_s t) (u_r t)
            (s_km2_op t) (s_km1_op t) (r_km1_op t) (r_k_op t) (close_t_now t) (t_ext t) (q_ext_k t) (dp (u t))) = true) ∧
      (∀ t < L, pot (u (t + 1)) ≤ pot (u t) + g t) ∧
      (∀ t ≤ L, -100000 ≤ pot (u t)) ∧
      P_exit.any (fun w =>
        DP6.leBool w (extractRunToOpen6 L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex_end
          (DP10.shift (pot (u L)) (dp (u L))))) = true)
    (hextract : ∀ d, SoundDP10 (F L) d →
      SoundDP6 F_open (extractRunToOpen6 L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex_end d)) :
    RunFrontierCov C (F L) (shiftVert C i0 L) ∧ SoundPool6 F_open P_exit := by
  obtain ⟨u0, hu0_mem, hsnd0⟩ := shiftPot_init_of_pool hP0 hinit_chk
  obtain ⟨u, g, hu0_eq, hdom, hpot_step, hpot_lo, hexit_dom⟩ := hpath u0 hu0_mem
  have hinit' : SoundDP10 (F 0) (DP10.shift (pot (u 0)) (dp (u 0))) := by rwa [hu0_eq]
  obtain ⟨hcovL, hsndL⟩ := shiftPot_run_cov_sound C i0 dp pot L F u g
    u_r_same t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now t_ext q_ext_k
    hstep hdom hpot_step hpot_lo hcov0 hinit'
  exact ⟨hcovL, shiftPot_extractOpen6_of_poolLeBool hsndL hextract hexit_dom⟩

end Erdos1066.Lower19_72.OuterIntervalDP
