module

public import Erdos1066.Lower19_72_OuterS3Bridge
public import Erdos1066.Lower19_72_OuterColClassify
public import Erdos1066.Lower19_72_OuterStripStep

@[expose] public section

/-!
# Outer-Boundary Clean-Run & Corner Step Constructors, `M1`/`Open6` Bridges, & Column Classification (`19 / 72`)

Zero-`sorry`, zero-`native_decide` geometric step-constructor layer connecting `OuterBoundary M.X`
directly into ALL remaining `DPEval` transitions:
1. **Remaining Coverage Bridges (`Section 1`):**
   - `outer_m1OutToOpen6L0_cov`: lifts `SoundDP6.m1OutToOpen6L0` from `M1OutCov` into `Open6Cov M true`.
   - `outer_extractRunToM1Out_cov`: lifts `SoundM1In.extractRunToM1In` + `SoundM1Out.stepFromM1In`
     from `RunFrontierCov` directly into `M1OutCov` across `p_b[4] → p_end[3] → p_m1[3]`.
2. **Global Complement-Charging & Local Vertex Exhaustion (`Section 2`):**
   - `unitNbs_subset_of_compl_cov`, `inter_charged_card_le_sdiff`,
   - `deg4_tri_tri_inter_charged_empty`, `deg4_tri_tri_nbs_proc`,
   - `deg5_tri_tri_nbs_proc_and_ext`,
   - `deg4_tri_left_exists_unique_w` & `deg4_tri_right_exists_unique_w` (for `midnt` corners `p_a, p_b`).
3. **Concrete Clean-Run & Corner Step Constructors (`Section 3`):**
   - `outer_stepRunCol_deg4_cov`: builds `RunColStep` directly from `deg4_tri_tri_unitNbs` +
     `clean_step_dist_*` + complement coverage and fires `outer_stepRunCol_cov`!
   - `outer_bridgeMid5_deg5_cov`: builds `Mid5CornerStep` directly from `deg5_tri_tri_exists_unique_u5` +
     `mid5_ext_card_le` and fires `outer_bridgeMid5ToRun_cov`!
   - `outer_bridgeMidNtStepA_deg4_cov`, `outer_bridgeMidNtToRun_deg4_cov`, `outer_bridgeMidNtToR0_deg4_cov`:
     builds `MidNtStepA`, `MidNtToRunStep`, `MidNtToR0Step` directly from `deg4_tri_{left,right}_exists_unique_w` +
     `midnt_out_card_le` and fires `outer_bridgeMidNt*_cov`!
4. **Clean-Run Apex Upper-Neighbor & Merged-`t` Classification (`Section 4`):**
   - `classify_clean_apex_upper` (exact `{0, 1, 2, 3}` upper-neighbor partition from `apex_upperNbs_card_le` +
     `deg_ge_three_apex_zero_adj`),
   - `merged_t_ext_card_le_three` & `merged_t_ext_card_le_two_of_deg6_or_adj`.
-/

namespace Erdos1066.Lower19_72.OuterColSteps

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.GeomBook
open Erdos1066.Lower19_72.GeomPentagon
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
open Erdos1066.Lower19_72.OuterStripGeo
open Erdos1066.Lower19_72.OuterStripStep
open Erdos1066.Lower19_72.OuterClose
open Erdos1066.Lower19_72.OuterColGeo
open Erdos1066.Lower19_72.OuterColClassify
open Erdos1066.Lower19_72.OuterChordBridge
open Erdos1066.Lower19_72.OuterStepBridge
open Erdos1066.Lower19_72.OuterRunBridge

private lemma mem_insOpt_iff {o : Option Plane} {s : Finset Plane} {x : Plane} :
    x ∈ insOpt o s ↔ o = some x ∨ x ∈ s := by
  classical
  cases o with
  | none => simp [insOpt]
  | some v => simp [insOpt, eq_comm]

private lemma mem_open6Deferred_iff {M : MinimalCounterexample19_72} {L4_is_zero : Bool}
    (F : Open6Frontier M L4_is_zero) (x : Plane) :
    x ∈ open6Deferred F ↔ x = F.pM ∨ F.qM = some x ∨ F.sM = some x := by
  classical
  simp [open6Deferred, mem_insOpt_iff]

private lemma mem_runDeferred_iff {M : MinimalCounterexample19_72} (F : RunFrontier M) (x : Plane) :
    x ∈ runDeferred F ↔
      x = F.pPrev ∨ x = F.qPrev ∨ F.tPrev = some x ∨ F.sPrev = some x ∨ F.rCur = some x ∨ F.rNext = some x := by
  classical
  simp [runDeferred, mem_insOpt_iff]

/-! ## Section 1: Remaining Coverage Bridges (`m1OutToOpen6L0` & `extractRunToM1Out`) -/

/-- Pool-lifted `L4 = 0, from_m1 = true` entry from `M1OutCov C F (deg3Idx C r)` into
`Open6Cov C F' (deg3Idx C r)` (`mnti_v10`). -/
theorem outer_m1OutToOpen6L0_cov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C))
    (htri : isTriEdge M.X C (deg3Idx C r))
    {F : M1OutFrontier M} {P : List DP14}
    (hcov : M1OutCov C F (deg3Idx C r)) (hP : SoundPoolM1Out F P)
    (hqB_not_proc : qInt (C.poly.v (deg3Idx C r)) (C.poly.v (C.poly.next (deg3Idx C r))) ∉ F.proc)
    (hqB_not_ch : qInt (C.poly.v (deg3Idx C r)) (C.poly.v (C.poly.next (deg3Idx C r))) ∉ F.charged)
    (hqB_ne_qL : ∀ q, F.qLeft = some q →
      q ≠ qInt (C.poly.v (deg3Idx C r)) (C.poly.v (C.poly.next (deg3Idx C r))))
    (hqB_only : ∀ x ∈ F.proc,
      dist x (qInt (C.poly.v (deg3Idx C r)) (C.poly.v (C.poly.next (deg3Idx C r)))) = 1 →
      x = F.pCur ∨ F.qLeft = some x)
    (hpNext_only_p : ∀ x ∈ F.proc, dist x (C.poly.v (C.poly.next (deg3Idx C r))) = 1 → x = F.pCur) :
    ∃ F' : Open6Frontier M true,
      F'.proc = F.proc ∧ F'.pM = F.pCur ∧
      F'.qM = some (qInt (C.poly.v (deg3Idx C r)) (C.poly.v (C.poly.next (deg3Idx C r)))) ∧
      F'.sM = none ∧
      Open6Cov C F' (deg3Idx C r) ∧
      SoundPool6 F' (poolM1OutToOpen6L0 P) := by
  classical
  let i := deg3Idx C r
  let pN := C.poly.v (C.poly.next i)
  let qB := qInt (C.poly.v i) pN
  have hnbs := (deg3_unitNbs_of_tri_out C i (deg3Idx_deg C r) htri).2.2.2.2
  let F' : Open6Frontier M true :=
    { proc := F.proc
      hproc_sub := F.hproc_sub
      charged := insOpt F.qLeft F.charged
      hcharged_sub := insOpt_subset F.hcharged_sub (fun q hq => (F.hq_sub q hq).1)
      pM := F.pCur
      hpM_mem := F.hp_mem
      hpM_not_ch := notMem_insOpt F.hp_not_ch (fun q hq => (F.hq_sub q hq).2.2)
      qM := some qB
      hqM_spec := fun q hq => by
        cases hq
        exact ⟨htri, notMem_insOpt hqB_not_ch hqB_ne_qL,
          fun h => hqB_not_proc (by change qB ∈ F.proc; rw [h]; exact F.hp_mem), hqB_not_proc⟩
      sM := none
      hsM_spec := fun _ h => by cases h }
  refine ⟨F', rfl, rfl, rfl, rfl, ⟨hcov.hpCur, by show _ ∈ F'.charged; simp [F', mem_insOpt_iff, hcov.hpPrev_ch], ?_⟩, ?_⟩
  · intro x hx hxp _ v hv
    rcases Finset.mem_union.mp (hcov.hcov_inner x hx hxp hv) with hL | hR
    · rcases Finset.mem_insert.mp hL with rfl | hch
      · exact Finset.mem_union_right _ ((mem_open6Deferred_iff F' _).mpr (Or.inl rfl))
      · exact Finset.mem_union_left _ hch
    · rw [hcov.hpCur, hnbs] at hR; simp only [Finset.mem_insert, Finset.mem_singleton] at hR
      rcases hR with rfl | rfl | rfl
      · exact Finset.mem_union_left _ (by show _ ∈ F'.charged; simp [F', mem_insOpt_iff]; exact Or.inr hcov.hpPrev_ch)
      · exact absurd (hpNext_only_p x hx (Finset.mem_filter.mp hv).2) hxp
      · exact Finset.mem_union_right _ ((mem_open6Deferred_iff F' _).mpr (Or.inr (Or.inl rfl)))
  · exact SoundPool6.paretoMap_from14
      (fun d hd => SoundDP6.m1OutToOpen6L0 qB htri hqB_not_proc hqB_not_ch hqB_ne_qL hqB_only hd) hP

private theorem soundM1In_mono_leBool {M : MinimalCounterexample19_72} {F : M1InFrontier M}
    {d₁ d₂ : DP13} (hle : DP13.leBool d₁ d₂ = true) (h2 : SoundM1In F d₂) : SoundM1In F d₁ := by
  have hpw := DP13.le_of_leBool hle
  intro s hgt
  obtain ⟨T, pre, h1, h2', h3, h4, h5, h6, h7, h8, hsc⟩ := h2 s (lt_of_lt_of_le hgt (hpw s))
  exact ⟨T, pre, h1, h2', h3, h4, h5, h6, h7, h8, le_trans (hpw s) hsc⟩

/-- Pool-lifted clean-run exit into an `M1` interval (`out_mode = "m1_sel"`):
combines `poolExtractRunToM1In` (`p_b[4] → p_end[3]`) and `poolStepM1 true true` (`p_end[3] → p_m1[3]`),
producing `M1OutCov C F' (deg3Idx C (cycNext _ rM1))`! -/
theorem outer_extractRunToM1Out_cov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    {F : RunFrontier M} {i : Fin C.poly.verts.length} {P : List DP10}
    (rM1 : Fin (numIntervals C))
    (hrM1_idx : deg3Idx C rM1 = C.poly.next (C.poly.next i))
    (hrM1_len : intLen C rM1 = 1)
    (hrM1_not_tri : ¬ isTriEdge M.X C (deg3Idx C rM1))
    {M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 : Bool}
    (hcov : RunFrontierCov C F i) (hP : SoundPool10 F P)
    (S : RunExtractPbStep F M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false)
    (hpB_eq : S.pB = C.poly.v (C.poly.next i))
    (htri_end : isTriEdge M.X C (C.poly.next i))
    (hqB_eq : S.qB = qInt (C.poly.v (C.poly.next i)) (C.poly.v (deg3Idx C rM1)))
    (hpE_not_proc : C.poly.v (deg3Idx C rM1) ∉ S.nextFrontier.proc)
    (hpE_not_ch : C.poly.v (deg3Idx C rM1) ∉ S.nextFrontier.charged)
    (hpE_ne_qB : C.poly.v (deg3Idx C rM1) ≠ S.qB)
    (hpE_only_pB : ∀ x ∈ S.nextFrontier.proc, dist x (C.poly.v (deg3Idx C rM1)) = 1 → x = S.pB)
    (hpE_ext : unitNbs M.X (C.poly.v (deg3Idx C rM1)) ∩ S.nextFrontier.charged = ∅)
    (hqB_only_qM : ∀ x ∈ F.proc, dist x S.qB = 1 → x = F.qPrev)
    (hqB_no_closed :
      (∀ s, F.sPrev = some s → dist S.qB s ≠ 1) ∧
      (∀ r, F.rCur = some r → dist S.qB r ≠ 1) ∧
      (∀ t, F.tPrev = some t → dist S.qB t ≠ 1))
    (hqB_sM_adj : st_M_is_3 = false → ∀ sm, S.sM = some sm → dist S.qB sm = 1)
    (hqB_ext_sM : st_M_is_3 = false → (unitNbs M.X S.qB ∩ insOpt S.sM F.charged).card ≤ 2)
    (hpM1_not_proc : C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) rM1)) ∉
      insert S.qB (insert (C.poly.v (deg3Idx C rM1)) S.nextFrontier.proc))
    (hpM1_not_ch : C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) rM1)) ∉
      insert S.pB S.nextFrontier.charged)
    (hpM1_only_pE : ∀ x ∈ insert S.qB (insert (C.poly.v (deg3Idx C rM1)) S.nextFrontier.proc),
      dist x (C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) rM1))) = 1 → x = C.poly.v (deg3Idx C rM1))
    (hpM1_ext : unitNbs M.X (C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) rM1))) ∩
      insert S.pB S.nextFrontier.charged = ∅)
    (hrNext_drop : ∀ u, F.rNext = some u → ∀ x ∈ F.proc, ¬ runIsActive F x → dist x u ≠ 1)
    (hact_cov : ∀ x, (runIsActive F x ∨ x = S.pB ∨ x = S.qB) →
      unitNbs M.X x ⊆
        insert (C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) rM1)))
          (insert S.qB (insert (C.poly.v (deg3Idx C rM1)) (insert S.pB S.nextFrontier.charged)))) :
    ∃ F' : M1OutFrontier M,
      F'.proc = insert (C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) rM1)))
        (insert S.qB (insert (C.poly.v (deg3Idx C rM1)) S.nextFrontier.proc)) ∧
      F'.pCur = C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) rM1)) ∧
      F'.qLeft = some S.qB ∧
      M1OutCov C F' (deg3Idx C (cycNext (numIntervals_pos C) rM1)) ∧
      SoundPoolM1Out F'
        (poolStepM1 true true (poolExtractRunToM1In M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 P)) := by
  classical
  let iE := deg3Idx C rM1
  let iM := deg3Idx C (cycNext (numIntervals_pos C) rM1)
  let pE := C.poly.v iE
  let pM := C.poly.v iM
  have hnext_E : C.poly.next iE = iM := by
    have h1 := intVert_next C rM1 0
    rw [intVert_zero, show (0 : ℕ) + 1 = intLen C rM1 by omega, intVert_last] at h1
    exact h1
  have hprev_M : C.poly.prev iM = iE := by rw [← hnext_E, C.poly.prev_next]
  have hprev_E : C.poly.prev iE = C.poly.next i := by dsimp only [iE]; rw [hrM1_idx, C.poly.prev_next]
  have hd_pBpE : dist (C.poly.v (C.poly.next i)) pE = 1 := by
    have := C.edge_dist_one (C.poly.next i); rwa [← hrM1_idx] at this
  have hqB_dist_pE : dist S.qB pE = 1 := by
    rw [hqB_eq, dist_comm]; exact (qInt_dists hd_pBpE).2
  have hqB_dist_pM : dist pM S.qB ≠ 1 := by
    intro hd1
    have hq_dE : dist pE S.qB = 1 := by rw [dist_comm]; exact hqB_dist_pE
    exact hrM1_not_tri ((isTriEdge_iff_exists_common_nb C iE).mpr ⟨S.qB, S.hqB_X, hq_dE, by rw [hnext_E]; exact hd1⟩)
  let FM : M1InFrontier M :=
    { proc := insert S.qB (insert pE S.nextFrontier.proc)
      hproc_sub := Finset.insert_subset S.hqB_X (Finset.insert_subset (C.mem_X iE) S.nextFrontier.hproc_sub)
      charged := insert S.pB S.nextFrontier.charged
      hcharged_sub := Finset.insert_subset S.hpB_X S.nextFrontier.hcharged_sub
      pCur := pE
      qSel := S.qB
      hp_mem := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      hq_mem := Finset.mem_insert_self _ _
      hp_not_ch := by
        rw [Finset.mem_insert]; push Not
        exact ⟨fun h => hpE_not_proc (by change pE ∈ S.nextFrontier.proc; rw [h]; exact S.nextFrontier.hp_mem), hpE_not_ch⟩
      hq_not_ch := by
        rw [Finset.mem_insert]; push Not
        exact ⟨fun h => S.hqB_fresh.1 (h.symm ▸ S.nextFrontier.hp_mem), S.hqB_fresh.2⟩
      hqp_ne := hpE_ne_qB.symm }
  have hPM : ∃ d ∈ poolExtractRunToM1In M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 P, SoundM1In FM d :=
    soundPool_paretoMap (leB := DP13.leBool)
      (fun _ _ hle hs => soundM1In_mono_leBool hle hs)
      (fun d hd => SoundM1In.extractRunToM1In S pE (C.mem_X iE) hpE_not_proc hpE_not_ch hpE_ne_qB
        hpE_only_pB hpE_ext hqB_only_qM hqB_dist_pE hqB_no_closed hqB_sM_adj hqB_ext_sM hd) hP
  let F' : M1OutFrontier M :=
    { proc := insert pM FM.proc
      hproc_sub := Finset.insert_subset (C.mem_X iM) FM.hproc_sub
      charged := insert pE FM.charged
      hcharged_sub := Finset.insert_subset (FM.hproc_sub FM.hp_mem) FM.hcharged_sub
      pCur := pM
      hp_mem := Finset.mem_insert_self pM FM.proc
      hp_not_ch := by
        rw [Finset.mem_insert]; push Not
        exact ⟨fun h => hpM1_not_proc (by change pM ∈ FM.proc; rw [h]; exact FM.hp_mem), hpM1_not_ch⟩
      qLeft := some S.qB
      hq_sub := fun q hq => by
        cases hq
        refine ⟨FM.hproc_sub FM.hq_mem, ?_, fun h => hpM1_not_proc (by change pM ∈ FM.proc; rw [← h]; exact FM.hq_mem)⟩
        rw [Finset.mem_insert]; push Not; exact ⟨FM.hqp_ne, FM.hq_not_ch⟩ }
  have hPout : SoundPoolM1Out F'
      (poolStepM1 true true (poolExtractRunToM1In M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 P)) :=
    SoundPoolM1Out.paretoMap_fromM1In (F₁ := FM) (F₂ := F')
      (fun d hd => SoundM1Out.stepFromM1In (F := FM) pM (C.mem_X iM) hpM1_not_proc hpM1_not_ch
        hpM1_only_pE hpM1_ext hqB_dist_pM hd) hPM
  have hnbs_pE : unitNbs M.X pE = {S.pB, pM, S.qB} := by
    have htri_in : isTriEdge M.X C (C.poly.prev iE) := by rwa [hprev_E]
    have h := (deg3_unitNbs_of_tri_in C iE (deg3Idx_deg C rM1) htri_in).2.2.2.2
    rw [hprev_E, hnext_E, ← hqB_eq, ← hpB_eq] at h
    exact h
  have hch_old : ∀ w, w ∈ insert F.pPrev (insert F.qPrev (insOpt F.tPrev (insOpt F.sPrev (insOpt F.rCur F.charged)))) →
      w ∈ F'.charged := by
    intro w hw
    refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
    show w ∈ extractPbCharged F S.sM false
    unfold extractPbCharged
    simp only [Finset.mem_insert, mem_insOpt_iff, Bool.not_false, ↓reduceIte] at hw ⊢
    rcases hw with rfl | rfl | ht | hs | hr | hc
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl ht))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hs)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hc)))))
  refine ⟨F', rfl, rfl, rfl, ⟨rfl, ?_, ?_⟩, hPout⟩
  · rw [hprev_M]; exact Finset.mem_insert_self _ _
  · intro x hx hne v hv
    have hx1 : x = S.qB ∨ x = pE ∨ x = S.pB ∨ x ∈ F.proc := by
      have hm : x ∈ insert pM (insert S.qB (insert pE (insert S.pB F.proc))) := hx
      simp only [Finset.mem_insert] at hm
      rcases hm with rfl | h
      · exact absurd rfl hne
      · exact h
    rcases hx1 with rfl | rfl | rfl | hx_old
    · exact Finset.mem_union_left _ (hact_cov S.qB (Or.inr (Or.inr rfl)) hv)
    · rw [hnbs_pE] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (by simp [F', FM, mem_insOpt_iff]))
      · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (by simp [F', mem_insOpt_iff]))
    · exact Finset.mem_union_left _ (hact_cov S.pB (Or.inr (Or.inl rfl)) hv)
    · by_cases hact : runIsActive F x
      · exact Finset.mem_union_left _ (hact_cov x (Or.inl hact) hv)
      · rcases Finset.mem_union.mp (hcov.hcov_inner x hx_old hact hv) with hc | hd
        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (mem_insOpt_iff.mpr
            (Or.inr (hch_old v (by simp [mem_insOpt_iff, hc])))))
        · rcases (mem_runDeferred_iff F v).mp hd with rfl | rfl | ht | hs | hr | hrn
          · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (mem_insOpt_iff.mpr
              (Or.inr (hch_old _ (by simp [mem_insOpt_iff])))))
          · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (mem_insOpt_iff.mpr
              (Or.inr (hch_old _ (by simp [mem_insOpt_iff])))))
          · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (mem_insOpt_iff.mpr
              (Or.inr (hch_old _ (by simp [mem_insOpt_iff, ht])))))
          · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (mem_insOpt_iff.mpr
              (Or.inr (hch_old _ (by simp [mem_insOpt_iff, hs])))))
          · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (mem_insOpt_iff.mpr
              (Or.inr (hch_old _ (by simp [mem_insOpt_iff, hr])))))
          · exact absurd (Finset.mem_filter.mp hv).2 (hrNext_drop v hrn x hx_old hact)

/-- 2-hop-free `preSwap` variant of `outer_extractRunToM1Out_cov` carrying `preSet : Finset Plane`. -/
theorem outer_extractRunToM1Out_wB_cov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    {F : RunFrontier M} {i : Fin C.poly.verts.length} {P : List DP10}
    (rM1 : Fin (numIntervals C))
    (hrM1_idx : deg3Idx C rM1 = C.poly.next (C.poly.next i))
    (hrM1_len : intLen C rM1 = 1)
    (hrM1_not_tri : ¬ isTriEdge M.X C (deg3Idx C rM1))
    {M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 : Bool}
    (hcov : RunFrontierCov C F i) (hP : SoundPool10 F P)
    (S : RunExtractPbStep F M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false)
    (hpB_eq : S.pB = C.poly.v (C.poly.next i))
    (htri_end : isTriEdge M.X C (C.poly.next i))
    (hqB_eq : S.qB = qInt (C.poly.v (C.poly.next i)) (C.poly.v (deg3Idx C rM1)))
    (hpE_not_proc : C.poly.v (deg3Idx C rM1) ∉ S.nextFrontier.proc)
    (hpE_not_ch : C.poly.v (deg3Idx C rM1) ∉ S.nextFrontier.charged)
    (hpE_ne_qB : C.poly.v (deg3Idx C rM1) ≠ S.qB)
    (hpE_only_pB : ∀ x ∈ S.nextFrontier.proc, dist x (C.poly.v (deg3Idx C rM1)) = 1 → x = S.pB)
    (hpE_ext : unitNbs M.X (C.poly.v (deg3Idx C rM1)) ∩ S.nextFrontier.charged = ∅)
    (hqB_only_qM : ∀ x ∈ F.proc, dist x S.qB = 1 → x = F.qPrev)
    (hqB_no_closed :
      (∀ s, F.sPrev = some s → dist S.qB s ≠ 1) ∧
      (∀ r, F.rCur = some r → dist S.qB r ≠ 1) ∧
      (∀ t, F.tPrev = some t → dist S.qB t ≠ 1))
    (hqB_sM_adj : st_M_is_3 = false → ∀ sm, S.sM = some sm → dist S.qB sm = 1)
    (hqB_ext_sM : st_M_is_3 = false → (unitNbs M.X S.qB ∩ insOpt S.sM F.charged).card ≤ 2)
    (hpM1_not_proc : C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) rM1)) ∉
      insert S.qB (insert (C.poly.v (deg3Idx C rM1)) S.nextFrontier.proc))
    (hpM1_not_ch : C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) rM1)) ∉
      insert S.pB S.nextFrontier.charged)
    (hpM1_only_pE : ∀ x ∈ insert S.qB (insert (C.poly.v (deg3Idx C rM1)) S.nextFrontier.proc),
      dist x (C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) rM1))) = 1 → x = C.poly.v (deg3Idx C rM1))
    (Sw : Finset Plane)
    (hSw_nb : Sw ⊆ unitNbs M.X (C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) rM1))))
    (hSw_ch : ∀ w ∈ Sw,
      w ∉ insert (C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) rM1)))
        (insert S.qB (insert (C.poly.v (deg3Idx C rM1)) S.nextFrontier.proc)) ∧
      w ∈ insert S.pB S.nextFrontier.charged)
    (hpM1_ext : unitNbs M.X (C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) rM1))) ∩
      (insert S.pB S.nextFrontier.charged \ Sw) = ∅)
    (hrNext_drop : ∀ u, F.rNext = some u → ∀ x ∈ F.proc, ¬ runIsActive F x → dist x u ≠ 1)
    (hact_cov : ∀ x, (runIsActive F x ∨ x = S.pB ∨ x = S.qB) →
      unitNbs M.X x ⊆
        insert (C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) rM1)))
          (insert S.qB (insert (C.poly.v (deg3Idx C rM1)) (insert S.pB S.nextFrontier.charged)))) :
    ∃ F' : M1OutFrontier M,
      F'.proc = insert (C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) rM1)))
        (insert S.qB (insert (C.poly.v (deg3Idx C rM1)) S.nextFrontier.proc)) ∧
      F'.charged = insert (C.poly.v (deg3Idx C rM1)) (insert S.pB S.nextFrontier.charged \ Sw) ∧
      F'.pCur = C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) rM1)) ∧
      F'.qLeft = some S.qB ∧
      F'.preSet = Sw ∧
      M1OutCov C F' (deg3Idx C (cycNext (numIntervals_pos C) rM1)) ∧
      SoundPoolM1Out F'
        (poolStepM1 true true (poolExtractRunToM1In M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 P)) := by
  classical
  let iE := deg3Idx C rM1
  let iM := deg3Idx C (cycNext (numIntervals_pos C) rM1)
  let pE := C.poly.v iE
  let pM := C.poly.v iM
  have hnext_E : C.poly.next iE = iM := by
    have h1 := intVert_next C rM1 0
    rw [intVert_zero, show (0 : ℕ) + 1 = intLen C rM1 by omega, intVert_last] at h1
    exact h1
  have hprev_M : C.poly.prev iM = iE := by rw [← hnext_E, C.poly.prev_next]
  have hprev_E : C.poly.prev iE = C.poly.next i := by dsimp only [iE]; rw [hrM1_idx, C.poly.prev_next]
  have hd_pBpE : dist (C.poly.v (C.poly.next i)) pE = 1 := by
    have := C.edge_dist_one (C.poly.next i); rwa [← hrM1_idx] at this
  have hqB_dist_pE : dist S.qB pE = 1 := by
    rw [hqB_eq, dist_comm]; exact (qInt_dists hd_pBpE).2
  have hqB_dist_pM : dist pM S.qB ≠ 1 := by
    intro hd1
    have hq_dE : dist pE S.qB = 1 := by rw [dist_comm]; exact hqB_dist_pE
    exact hrM1_not_tri ((isTriEdge_iff_exists_common_nb C iE).mpr ⟨S.qB, S.hqB_X, hq_dE, by rw [hnext_E]; exact hd1⟩)
  let FM : M1InFrontier M :=
    { proc := insert S.qB (insert pE S.nextFrontier.proc)
      hproc_sub := Finset.insert_subset S.hqB_X (Finset.insert_subset (C.mem_X iE) S.nextFrontier.hproc_sub)
      charged := insert S.pB S.nextFrontier.charged
      hcharged_sub := Finset.insert_subset S.hpB_X S.nextFrontier.hcharged_sub
      pCur := pE
      qSel := S.qB
      hp_mem := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      hq_mem := Finset.mem_insert_self _ _
      hp_not_ch := by
        rw [Finset.mem_insert]; push Not
        exact ⟨fun h => hpE_not_proc (by change pE ∈ S.nextFrontier.proc; rw [h]; exact S.nextFrontier.hp_mem), hpE_not_ch⟩
      hq_not_ch := by
        rw [Finset.mem_insert]; push Not
        exact ⟨fun h => S.hqB_fresh.1 (h.symm ▸ S.nextFrontier.hp_mem), S.hqB_fresh.2⟩
      hqp_ne := hpE_ne_qB.symm }
  have hPM : ∃ d ∈ poolExtractRunToM1In M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 P, SoundM1In FM d :=
    soundPool_paretoMap (leB := DP13.leBool)
      (fun _ _ hle hs => soundM1In_mono_leBool hle hs)
      (fun d hd => SoundM1In.extractRunToM1In S pE (C.mem_X iE) hpE_not_proc hpE_not_ch hpE_ne_qB
        hpE_only_pB hpE_ext hqB_only_qM hqB_dist_pE hqB_no_closed hqB_sM_adj hqB_ext_sM hd) hP
  let F' : M1OutFrontier M :=
    { proc := insert pM FM.proc
      hproc_sub := Finset.insert_subset (C.mem_X iM) FM.hproc_sub
      charged := insert pE (FM.charged \ Sw)
      hcharged_sub := Finset.insert_subset (FM.hproc_sub FM.hp_mem) (Finset.sdiff_subset.trans FM.hcharged_sub)
      pCur := pM
      hp_mem := Finset.mem_insert_self pM FM.proc
      hp_not_ch := by
        rw [Finset.mem_insert]; push Not
        exact ⟨fun h => hpM1_not_proc (by change pM ∈ FM.proc; rw [h]; exact FM.hp_mem),
          fun h => hpM1_not_ch (Finset.mem_sdiff.mp h).1⟩
      qLeft := some S.qB
      hq_sub := fun q hq => by
        cases hq
        refine ⟨FM.hproc_sub FM.hq_mem, ?_, fun h => hpM1_not_proc (by change pM ∈ FM.proc; rw [← h]; exact FM.hq_mem)⟩
        rw [Finset.mem_insert]; push Not; exact ⟨FM.hqp_ne, fun h => FM.hq_not_ch (Finset.mem_sdiff.mp h).1⟩
      preSet := Sw }
  have hPout : SoundPoolM1Out F'
      (poolStepM1 true true (poolExtractRunToM1In M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 P)) :=
    SoundPoolM1Out.paretoMap_fromM1In (F₁ := FM) (F₂ := F')
      (fun d hd => SoundM1Out.stepFromM1In_wB (F := FM) pM (C.mem_X iM) hpM1_not_proc hpM1_not_ch
        hpM1_only_pE Sw hSw_ch hpM1_ext hqB_dist_pM hd) hPM
  have hnbs_pE : unitNbs M.X pE = {S.pB, pM, S.qB} := by
    have htri_in : isTriEdge M.X C (C.poly.prev iE) := by rwa [hprev_E]
    have h := (deg3_unitNbs_of_tri_in C iE (deg3Idx_deg C rM1) htri_in).2.2.2.2
    rw [hprev_E, hnext_E, ← hqB_eq, ← hpB_eq] at h
    exact h
  have hlift_cov : ∀ v, v ∈ insert pM (insert S.qB (insert pE FM.charged)) →
      v ∈ insert F'.pCur (insOpt F'.qLeft F'.charged) ∪ unitNbs M.X F'.pCur := by
    intro v hv
    by_cases hvw : v ∈ Sw
    · exact Finset.mem_union_right _ (hSw_nb hvw)
    · simp only [Finset.mem_insert] at hv
      rcases hv with rfl | rfl | rfl | hc
      · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (by simp [F', mem_insOpt_iff]))
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (mem_insOpt_iff.mpr (Or.inr (Finset.mem_insert_self _ _))))
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (mem_insOpt_iff.mpr
          (Or.inr (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hc, hvw⟩)))))
  have hch_old : ∀ w, w ∈ insert F.pPrev (insert F.qPrev (insOpt F.tPrev (insOpt F.sPrev (insOpt F.rCur F.charged)))) →
      w ∈ FM.charged := by
    intro w hw
    refine Finset.mem_insert_of_mem ?_
    show w ∈ extractPbCharged F S.sM false
    unfold extractPbCharged
    simp only [Finset.mem_insert, mem_insOpt_iff, Bool.not_false, ↓reduceIte] at hw ⊢
    rcases hw with rfl | rfl | ht | hs | hr | hc
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl ht))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hs)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hc)))))
  refine ⟨F', rfl, rfl, rfl, rfl, rfl, ⟨rfl, ?_, ?_⟩, hPout⟩
  · rw [hprev_M]; exact Finset.mem_insert_self _ _
  · intro x hx hne v hv
    have hx1 : x = S.qB ∨ x = pE ∨ x = S.pB ∨ x ∈ F.proc := by
      have hm : x ∈ insert pM (insert S.qB (insert pE (insert S.pB F.proc))) := hx
      simp only [Finset.mem_insert] at hm
      rcases hm with rfl | h
      · exact absurd rfl hne
      · exact h
    rcases hx1 with rfl | rfl | rfl | hx_old
    · exact hlift_cov v (hact_cov S.qB (Or.inr (Or.inr rfl)) hv)
    · rw [hnbs_pE] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact hlift_cov S.pB (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
      · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (by simp [F', mem_insOpt_iff]))
    · exact hlift_cov v (hact_cov S.pB (Or.inr (Or.inl rfl)) hv)
    · by_cases hact : runIsActive F x
      · exact hlift_cov v (hact_cov x (Or.inl hact) hv)
      · rcases Finset.mem_union.mp (hcov.hcov_inner x hx_old hact hv) with hc | hd
        · exact hlift_cov v (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (hch_old v (by simp [mem_insOpt_iff, hc])))))
        · rcases (mem_runDeferred_iff F v).mp hd with rfl | rfl | ht | hs | hr | hrn
          · exact hlift_cov _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (hch_old _ (by simp [mem_insOpt_iff])))))
          · exact hlift_cov _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (hch_old _ (by simp [mem_insOpt_iff])))))
          · exact hlift_cov _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (hch_old _ (by simp [mem_insOpt_iff, ht])))))
          · exact hlift_cov _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (hch_old _ (by simp [mem_insOpt_iff, hs])))))
          · exact hlift_cov _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (hch_old _ (by simp [mem_insOpt_iff, hr])))))
          · exact absurd (Finset.mem_filter.mp hv).2 (hrNext_drop v hrn x hx_old hact)

/-! ## Section 2: Global Complement-Charging & Local Vertex Neighbor Exhaustion -/

/-- **Complement-Coverage Reduction:**
Whenever `X \ W_fut ⊆ U` and `x` has no unit neighbor in `W_fut`, `unitNbs X x ⊆ U`! -/
theorem unitNbs_subset_of_compl_cov {X : Finset Plane} {W_fut U : Finset Plane} {x : Plane}
    (hcompl : X \ W_fut ⊆ U)
    (hno_fut : ∀ y ∈ W_fut, dist x y ≠ 1) :
    unitNbs X x ⊆ U := by
  intro v hv
  obtain ⟨hvX, hdv⟩ := Finset.mem_filter.mp hv
  exact hcompl (Finset.mem_sdiff.mpr ⟨hvX, fun h => hno_fut v h hdv⟩)

/-- **Disjoint-Local External-Neighbor Bound:**
Whenever `K` is disjoint from `charged`, `(unitNbs X x ∩ charged).card ≤ (unitNbs X x \ K).card`! -/
theorem inter_charged_card_le_sdiff {X : Finset Plane} {x : Plane} {charged K : Finset Plane}
    (hdisj : ∀ v ∈ K, v ∉ charged) :
    (unitNbs X x ∩ charged).card ≤ (unitNbs X x \ K).card := by
  classical
  apply Finset.card_le_card
  intro v hv
  obtain ⟨hnb, hch⟩ := Finset.mem_inter.mp hv
  exact Finset.mem_sdiff.mpr ⟨hnb, fun hK => hdisj v hK hch⟩

/-- At ANY degree-4 tri-tri vertex `p = C.poly.v i`, if none of `{pPrev, pNext, qL, qR}` is in `charged`,
then `unitNbs M.X p ∩ charged = ∅`! -/
theorem deg4_tri_tri_inter_charged_empty {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (i : Fin C.poly.verts.length)
    (hdeg : (unitNbs M.X (C.poly.v i)).card = 4)
    (htriL : isTriEdge M.X C (C.poly.prev i))
    (htriR : isTriEdge M.X C i)
    {charged : Finset Plane}
    (hpP : C.poly.v (C.poly.prev i) ∉ charged)
    (hpN : C.poly.v (C.poly.next i) ∉ charged)
    (hqL : qInt (C.poly.v (C.poly.prev i)) (C.poly.v i) ∉ charged)
    (hqR : qInt (C.poly.v i) (C.poly.v (C.poly.next i)) ∉ charged) :
    unitNbs M.X (C.poly.v i) ∩ charged = ∅ := by
  classical
  have hnbs := (deg4_tri_tri_unitNbs C i hdeg htriL htriR).2.2.2.2.2.2.2
  rw [Finset.eq_empty_iff_forall_notMem]
  intro v hv
  obtain ⟨hnb, hch⟩ := Finset.mem_inter.mp hv
  rw [hnbs] at hnb; simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
  rcases hnb with rfl | rfl | rfl | rfl <;> contradiction

/-- At ANY degree-4 tri-tri vertex `p = C.poly.v i`, if `pNext ∉ proc` and `qR ∉ proc`, then every
neighbor of `p` in `proc` is either `pPrev` or `qL`! -/
theorem deg4_tri_tri_nbs_proc {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (i : Fin C.poly.verts.length)
    (hdeg : (unitNbs M.X (C.poly.v i)).card = 4)
    (htriL : isTriEdge M.X C (C.poly.prev i))
    (htriR : isTriEdge M.X C i)
    {proc : Finset Plane} (hproc_sub : proc ⊆ M.X)
    (hpN : C.poly.v (C.poly.next i) ∉ proc)
    (hqR : qInt (C.poly.v i) (C.poly.v (C.poly.next i)) ∉ proc) :
    ∀ x ∈ proc, dist x (C.poly.v i) = 1 →
      x = C.poly.v (C.poly.prev i) ∨ x = qInt (C.poly.v (C.poly.prev i)) (C.poly.v i) := by
  classical
  have hnbs := (deg4_tri_tri_unitNbs C i hdeg htriL htriR).2.2.2.2.2.2.2
  intro x hx hdx
  have hnb : x ∈ unitNbs M.X (C.poly.v i) := Finset.mem_filter.mpr ⟨hproc_sub hx, by rwa [dist_comm]⟩
  rw [hnbs] at hnb; simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
  rcases hnb with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact absurd hx hpN
  · exact Or.inr rfl
  · exact absurd hx hqR

/-- At ANY degree-5 tri-tri corner vertex `pC = C.poly.v i` with unique fifth neighbor `u5`,
`unitNbs M.X pC = {pPrev, pNext, qL, qR, u5}` directly yields both `hpC_nbs_proc` and `hpC_ext`! -/
theorem deg5_tri_tri_nbs_proc_and_ext {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (i : Fin C.poly.verts.length)
    {u5 : Plane}
    (hnbs : unitNbs M.X (C.poly.v i) =
      {C.poly.v (C.poly.prev i), C.poly.v (C.poly.next i),
       qInt (C.poly.v (C.poly.prev i)) (C.poly.v i),
       qInt (C.poly.v i) (C.poly.v (C.poly.next i)), u5})
    {proc charged : Finset Plane} (hproc_sub : proc ⊆ M.X)
    (hpN_p : C.poly.v (C.poly.next i) ∉ proc)
    (hqR_p : qInt (C.poly.v i) (C.poly.v (C.poly.next i)) ∉ proc)
    (hu5_p : u5 ∉ proc)
    (hpP_c : C.poly.v (C.poly.prev i) ∉ charged)
    (hpN_c : C.poly.v (C.poly.next i) ∉ charged)
    (hqL_c : qInt (C.poly.v (C.poly.prev i)) (C.poly.v i) ∉ charged)
    (hqR_c : qInt (C.poly.v i) (C.poly.v (C.poly.next i)) ∉ charged)
    (hu5_c : u5 ∉ charged) :
    (∀ x ∈ proc, dist x (C.poly.v i) = 1 →
      x = C.poly.v (C.poly.prev i) ∨ x = qInt (C.poly.v (C.poly.prev i)) (C.poly.v i)) ∧
    unitNbs M.X (C.poly.v i) ∩ charged = ∅ := by
  classical
  constructor
  · intro x hx hdx
    have hnb : x ∈ unitNbs M.X (C.poly.v i) := Finset.mem_filter.mpr ⟨hproc_sub hx, by rwa [dist_comm]⟩
    rw [hnbs] at hnb; simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
    rcases hnb with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd hx hpN_p
    · exact Or.inr rfl
    · exact absurd hx hqR_p
    · exact absurd hx hu5_p
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    obtain ⟨hnb, hch⟩ := Finset.mem_inter.mp hv
    rw [hnbs] at hnb; simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
    rcases hnb with rfl | rfl | rfl | rfl | rfl <;> contradiction

/-- **Degree-4 `midnt` Left-Corner Exhaustion (`p_a`):**
At ANY degree-4 vertex `i` with incoming triangular edge `(prev i, i)` (`qL = qInt (v (prev i)) (v i)`)
and outgoing NON-triangular edge `(i, next i)`, there exists a unique fourth neighbor `wA ∈ M.X`
with `unitNbs M.X (v i) = {v (prev i), v (next i), qL, wA}` and `dist wA (v (next i)) ≠ 1`! -/
theorem deg4_tri_left_exists_unique_w {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (i : Fin C.poly.verts.length)
    (hdeg : (unitNbs M.X (C.poly.v i)).card = 4)
    (htriL : isTriEdge M.X C (C.poly.prev i))
    (hnot_triR : ¬ isTriEdge M.X C i) :
    let pPrev := C.poly.v (C.poly.prev i)
    let pA := C.poly.v i
    let pB := C.poly.v (C.poly.next i)
    let qL := qInt pPrev pA
    ∃ wA ∈ M.X,
      wA ≠ pPrev ∧ wA ≠ pA ∧ wA ≠ pB ∧ wA ≠ qL ∧
      dist pA wA = 1 ∧ dist wA pB ≠ 1 ∧
      unitNbs M.X pA = {pPrev, pB, qL, wA} := by
  classical
  set pPrev := C.poly.v (C.poly.prev i)
  set pA := C.poly.v i
  set pB := C.poly.v (C.poly.next i)
  set qL := qInt pPrev pA
  have hdp : dist pPrev pA = 1 := by
    have := C.edge_dist_one (C.poly.prev i); rwa [C.poly.next_prev] at this
  have hdn : dist pA pB = 1 := C.edge_dist_one i
  have hqd : dist pPrev qL = 1 ∧ dist pA qL = 1 := qInt_dists hdp
  have hqX : qL ∈ M.X := by unfold isTriEdge at htriL; rwa [C.poly.next_prev] at htriL
  have hpP_ne_pB : pPrev ≠ pB := fun h => (C.poly.prev_ne_next i) (C.poly.v_inj h)
  have hqL_ne_pP : qL ≠ pPrev := fun h => by rw [h, dist_self] at hqd; norm_num at hqd
  have hqL_ne_pA : qL ≠ pA := fun h => by rw [h, dist_self] at hqd; norm_num at hqd
  have hqL_ne_pB : qL ≠ pB := by
    intro h
    have hang := outer_vertex_angle_ge_deg M.hX C i
    rw [hdeg] at hang; norm_num at hang
    have hpe : C.poly.polyAngle i = Real.pi / 3 := by
      unfold SimplePoly.polyAngle; change ccwAngle (dirVec pA pB) (dirVec pA pPrev) = _
      rw [← h]; exact ccwAngle_qInt_right hdp
    linarith [Real.pi_pos]
  let S3 : Finset Plane := {pPrev, pB, qL}
  have hS3_sub : S3 ⊆ unitNbs M.X pA := by
    intro x hx; simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨C.mem_X _, by rwa [dist_comm]⟩
    · exact Finset.mem_filter.mpr ⟨C.mem_X _, hdn⟩
    · exact Finset.mem_filter.mpr ⟨hqX, hqd.2⟩
  have hS3_card : S3.card = 3 := by
    dsimp only [S3]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hqL_ne_pB.symm]
    · simp [hpP_ne_pB, hqL_ne_pP.symm]
  have hsdiff_card : (unitNbs M.X pA \ S3).card = 1 := by
    have h := Finset.card_sdiff_add_card_eq_card hS3_sub
    omega
  obtain ⟨wA, hwA_eq⟩ := Finset.card_eq_one.mp hsdiff_card
  have hwA_mem : wA ∈ unitNbs M.X pA \ S3 := by rw [hwA_eq]; simp
  obtain ⟨hwA_nb, hwA_notS3⟩ := Finset.mem_sdiff.mp hwA_mem
  obtain ⟨hwAX, hdwA⟩ := Finset.mem_filter.mp hwA_nb
  simp only [S3, Finset.mem_insert, Finset.mem_singleton, not_or] at hwA_notS3
  have hwA_ne_pA : wA ≠ pA := fun h => by rw [h, dist_self] at hdwA; norm_num at hdwA
  have hwA_not_pB : dist wA pB ≠ 1 := fun hd1 =>
    hnot_triR ((isTriEdge_iff_exists_common_nb C i).mpr ⟨wA, hwAX, hdwA, by rwa [dist_comm]⟩)
  refine ⟨wA, hwAX, hwA_notS3.1, hwA_ne_pA, hwA_notS3.2.1, hwA_notS3.2.2, hdwA, hwA_not_pB, ?_⟩
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx
    by_cases hS : x ∈ S3
    · simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    · right; right; right
      have : x ∈ unitNbs M.X pA \ S3 := Finset.mem_sdiff.mpr ⟨hx, hS⟩
      rw [hwA_eq, Finset.mem_singleton] at this; exact this
  · intro hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hS3_sub (by simp [S3])
    · exact hS3_sub (by simp [S3])
    · exact hS3_sub (by simp [S3, qL])
    · exact hwA_nb

/-- **Degree-4 `midnt` Right-Corner Exhaustion (`p_b`):**
At ANY degree-4 vertex `i` with incoming NON-triangular edge `(prev i, i)` and outgoing triangular edge
`(i, next i)` (`qR = qInt (v i) (v (next i))`), there exists a unique fourth neighbor `wB ∈ M.X`
with `unitNbs M.X (v i) = {v (prev i), v (next i), qR, wB}` and `dist wB (v (prev i)) ≠ 1`! -/
theorem deg4_tri_right_exists_unique_w {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (i : Fin C.poly.verts.length)
    (hdeg : (unitNbs M.X (C.poly.v i)).card = 4)
    (hnot_triL : ¬ isTriEdge M.X C (C.poly.prev i))
    (htriR : isTriEdge M.X C i) :
    let pA := C.poly.v (C.poly.prev i)
    let pB := C.poly.v i
    let pNext := C.poly.v (C.poly.next i)
    let qR := qInt pB pNext
    ∃ wB ∈ M.X,
      wB ≠ pA ∧ wB ≠ pB ∧ wB ≠ pNext ∧ wB ≠ qR ∧
      dist pB wB = 1 ∧ dist wB pA ≠ 1 ∧
      unitNbs M.X pB = {pA, pNext, qR, wB} := by
  classical
  set pA := C.poly.v (C.poly.prev i)
  set pB := C.poly.v i
  set pNext := C.poly.v (C.poly.next i)
  set qR := qInt pB pNext
  have hdp : dist pA pB = 1 := by
    have := C.edge_dist_one (C.poly.prev i); rwa [C.poly.next_prev] at this
  have hdn : dist pB pNext = 1 := C.edge_dist_one i
  have hqd : dist pB qR = 1 ∧ dist pNext qR = 1 := qInt_dists hdn
  have hqX : qR ∈ M.X := htriR
  have hpA_ne_pN : pA ≠ pNext := fun h => (C.poly.prev_ne_next i) (C.poly.v_inj h)
  have hqR_ne_pB : qR ≠ pB := fun h => by rw [h, dist_self] at hqd; norm_num at hqd
  have hqR_ne_pN : qR ≠ pNext := fun h => by rw [h, dist_self] at hqd; norm_num at hqd
  have hqR_ne_pA : qR ≠ pA := by
    intro h
    have hang := outer_vertex_angle_ge_deg M.hX C i
    rw [hdeg] at hang; norm_num at hang
    have hpe : C.poly.polyAngle i = Real.pi / 3 := by
      unfold SimplePoly.polyAngle; change ccwAngle (dirVec pB pNext) (dirVec pB pA) = _
      rw [← h]; exact ccwAngle_qInt_left hdn
    linarith [Real.pi_pos]
  let S3 : Finset Plane := {pA, pNext, qR}
  have hS3_sub : S3 ⊆ unitNbs M.X pB := by
    intro x hx; simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨C.mem_X _, by rwa [dist_comm]⟩
    · exact Finset.mem_filter.mpr ⟨C.mem_X _, hdn⟩
    · exact Finset.mem_filter.mpr ⟨hqX, hqd.1⟩
  have hS3_card : S3.card = 3 := by
    dsimp only [S3]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hqR_ne_pN.symm]
    · simp [hpA_ne_pN, hqR_ne_pA.symm]
  have hsdiff_card : (unitNbs M.X pB \ S3).card = 1 := by
    have h := Finset.card_sdiff_add_card_eq_card hS3_sub
    omega
  obtain ⟨wB, hwB_eq⟩ := Finset.card_eq_one.mp hsdiff_card
  have hwB_mem : wB ∈ unitNbs M.X pB \ S3 := by rw [hwB_eq]; simp
  obtain ⟨hwB_nb, hwB_notS3⟩ := Finset.mem_sdiff.mp hwB_mem
  obtain ⟨hwBX, hdwB⟩ := Finset.mem_filter.mp hwB_nb
  simp only [S3, Finset.mem_insert, Finset.mem_singleton, not_or] at hwB_notS3
  have hwB_ne_pB : wB ≠ pB := fun h => by rw [h, dist_self] at hdwB; norm_num at hdwB
  have hwB_not_pA : dist wB pA ≠ 1 := fun hd1 =>
    hnot_triL ((isTriEdge_iff_exists_common_nb C (C.poly.prev i)).mpr
      ⟨wB, hwBX, by rwa [dist_comm], by rw [C.poly.next_prev]; exact hdwB⟩)
  refine ⟨wB, hwBX, hwB_notS3.1, hwB_ne_pB, hwB_notS3.2.1, hwB_notS3.2.2, hdwB, hwB_not_pA, ?_⟩
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx
    by_cases hS : x ∈ S3
    · simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    · right; right; right
      have : x ∈ unitNbs M.X pB \ S3 := Finset.mem_sdiff.mpr ⟨hx, hS⟩
      rw [hwB_eq, Finset.mem_singleton] at this; exact this
  · intro hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hS3_sub (by simp [S3])
    · exact hS3_sub (by simp [S3])
    · exact hS3_sub (by simp [S3, qR])
    · exact hwB_nb

/-! ## Section 3: Concrete Outer-Boundary Clean-Run & Corner Step Builders -/

/-- **Degree-4 Tri-Tri Clean-Run Column Step (`outer_stepRunCol_deg4_cov`):**
Constructs `RunColStep` directly on `C : OuterBoundary M.X` across degree-4 tri-tri vertices
`pPrev = v i` and `pK = v (next i)` with `qPrev = qInt (v i) (v (next i))` and
`qK = qInt (v (next i)) (v (next (next i)))`, automatically proving `hpK_nbs_proc`, `hpK_ext`,
`hpPrev_not_qK`, and `hpPrev_cov` from `deg4_tri_tri_unitNbs` + `clean_step_dist_pPrev_qCur_gt_one`! -/
theorem outer_stepRunCol_deg4_cov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    {F : RunFrontier M} {i : Fin C.poly.verts.length} {P : List DP10}
    {st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now : Bool}
    {te q_ext_k : Nat}
    (hcov : RunFrontierCov C F i) (hP : SoundPool10 F P)
    (hqPrev_eq : F.qPrev = qInt (C.poly.v i) (C.poly.v (C.poly.next i)))
    (hqPrev2_ch : qInt (C.poly.v (C.poly.prev i)) (C.poly.v i) ∈ F.charged)
    (hdeg_prev : (unitNbs M.X (C.poly.v i)).card = 4)
    (hdeg_k : (unitNbs M.X (C.poly.v (C.poly.next i))).card = 4)
    (htri_prev : isTriEdge M.X C (C.poly.prev i))
    (htri_cur : isTriEdge M.X C i)
    (htri_next : isTriEdge M.X C (C.poly.next i))
    (tCur sNext rCurNext rNextNext : Option Plane)
    (ht_prev_eq : F.tPrev.isSome = t_km2_ex)
    (ht_cur_eq : tCur.isSome = t_ex)
    (hs_prev_eq : F.sPrev.isSome = s_km2_op)
    (hr_cur_eq : F.rCur.isSome = r_km1_op)
    (hs_next_eq : sNext.isSome = s_km1_op)
    (hr_next_eq : rCurNext.isSome = r_k_op)
    (hrn_next_eq : rNextNext.isSome = u_r)
    (hpK_fresh : C.poly.v (C.poly.next i) ∉ F.proc ∧ C.poly.v (C.poly.next i) ∉ F.charged)
    (hpNext_fresh : C.poly.v (C.poly.next (C.poly.next i)) ∉ F.proc ∧
      C.poly.v (C.poly.next (C.poly.next i)) ∉ F.charged)
    (hqK_fresh :
      let qK := qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i)))
      qK ∉ F.proc ∧ qK ∉ F.charged)
    (htCur_fresh : ∀ t, tCur = some t →
      t ∈ M.X ∧ t ∉ F.proc ∧ t ∉ F.charged ∧
      t ≠ C.poly.v (C.poly.next i) ∧
      t ≠ qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i))))
    (hqK_nbs_proc : ∀ x ∈ F.proc,
      dist x (qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i)))) = 1 → x = F.qPrev)
    (htCur_nbs_proc : ∀ t, tCur = some t → ∀ x ∈ F.proc, dist x t = 1 → x = F.qPrev ∨ F.tPrev = some x)
    (htCur_not_pK : ∀ t, tCur = some t → dist (C.poly.v (C.poly.next i)) t ≠ 1)
    (hqK_ext : (unitNbs M.X (qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i)))) ∩
      (F.charged \ DPRun.colFlanks sNext rCurNext rNextNext)).card ≤ q_ext_k)
    (htCur_ext : ∀ t, tCur = some t →
      (unitNbs M.X t ∩ (F.charged \ DPRun.colFlanks sNext rCurNext rNextNext)).card ≤ te)
    (hpPrev_not_tCur : ∀ t, tCur = some t → dist F.pPrev t ≠ 1)
    (htPrev_not_pK : ∀ t0, F.tPrev = some t0 → dist t0 (C.poly.v (C.poly.next i)) ≠ 1)
    (htPrev_not_qK : ∀ t0, F.tPrev = some t0 →
      dist t0 (qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i)))) ≠ 1)
    (hsPrev_not_pKqK : ∀ u, F.sPrev = some u →
      dist (C.poly.v (C.poly.next i)) u ≠ 1 ∧
      dist (qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i)))) u ≠ 1 ∧
      (u_s = false → ∀ t, tCur = some t → dist t u ≠ 1))
    (hrCur_not_pKqK : ∀ u, F.rCur = some u →
      dist (C.poly.v (C.poly.next i)) u ≠ 1 ∧
      dist (qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i)))) u ≠ 1 ∧
      (st_km1_is3 = true → ∀ t, tCur = some t → dist t u ≠ 1))
    (hnext_flanks :
      let pK := C.poly.v (C.poly.next i)
      let qK := qInt pK (C.poly.v (C.poly.next (C.poly.next i)))
      (∀ u, sNext = some u → u ∈ M.X ∧ u ∉ DPRun.colNextProc F pK qK tCur ∧
        ∀ x ∈ DPRun.colNextProc F pK qK tCur, dist x u = 1 → x = F.qPrev ∨ F.tPrev = some x ∨ (x ∈ F.proc ∧ u ∈ F.charged)) ∧
      (∀ u, rCurNext = some u → u ∈ M.X ∧ u ∉ DPRun.colNextProc F pK qK tCur ∧
        (∀ x ∈ DPRun.colNextProc F pK qK tCur, dist x u = 1 → x = qK ∨ (x ∈ F.proc ∧ (F.rNext = some u ∨ u ∈ F.charged)))) ∧
      (∀ u, rNextNext = some u → u ∈ M.X ∧ u ∉ DPRun.colNextProc F pK qK tCur ∧
        ∀ x ∈ DPRun.colNextProc F pK qK tCur, dist x u = 1 → tCur = some x ∨ (x ∈ F.proc ∧ u ∈ F.charged)))
    (hnew_ne_old_flanks :
      let pK := C.poly.v (C.poly.next i)
      let qK := qInt pK (C.poly.v (C.poly.next (C.poly.next i)))
      (∀ u, F.rCur = some u → u ≠ pK ∧ u ≠ qK ∧ ∀ t, tCur = some t → u ≠ t) ∧
      (∀ u, F.sPrev = some u → u ≠ pK ∧ u ≠ qK ∧ ∀ t, tCur = some t → u ≠ t))
    (hrNext_drop : ∀ u, F.rNext = some u → rCurNext ≠ some u →
      ∀ x ∈ F.proc, ¬ runIsActive F x → dist x u ≠ 1)
    (hqPrev_cov :
      let pK := C.poly.v (C.poly.next i)
      let qK := qInt pK (C.poly.v (C.poly.next (C.poly.next i)))
      unitNbs M.X F.qPrev ⊆ DPRun.colNextCharged F tCur close_t_now ∪
        insert pK (insert qK (insOpt (if close_t_now then none else tCur)
          (insOpt sNext (insOpt rCurNext (insOpt rNextNext ∅))))))
    (htPrev_cov : ∀ t, F.tPrev = some t →
      let pK := C.poly.v (C.poly.next i)
      let qK := qInt pK (C.poly.v (C.poly.next (C.poly.next i)))
      unitNbs M.X t ⊆ DPRun.colNextCharged F tCur close_t_now ∪
        insert pK (insert qK (insOpt (if close_t_now then none else tCur)
          (insOpt sNext (insOpt rCurNext (insOpt rNextNext ∅))))))
    (htCur_closed_cov : close_t_now = true → ∀ t, tCur = some t →
      let pK := C.poly.v (C.poly.next i)
      let qK := qInt pK (C.poly.v (C.poly.next (C.poly.next i)))
      unitNbs M.X t ⊆ DPRun.colNextCharged F tCur close_t_now ∪
        insert pK (insert qK (insOpt (if close_t_now then none else tCur)
          (insOpt sNext (insOpt rCurNext (insOpt rNextNext ∅)))))) :
    ∃ S : RunColStep F st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now te q_ext_k,
      S.pK = C.poly.v (C.poly.next i) ∧
      S.qK = qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i))) ∧
      S.tCur = tCur ∧ S.sNext = sNext ∧ S.rCurNext = rCurNext ∧ S.rNextNext = rNextNext ∧
      RunFrontierCov C S.nextFrontier (C.poly.next i) ∧
      SoundPool10 S.nextFrontier
        (poolStepCol10 st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now te q_ext_k P) := by
  classical
  let iK := C.poly.next i
  let pK := C.poly.v iK
  let pNext := C.poly.v (C.poly.next iK)
  let qK := qInt pK pNext
  have hprev_iK : C.poly.prev iK = i := C.poly.prev_next i
  have htri_prev_iK : isTriEdge M.X C (C.poly.prev iK) := by rwa [hprev_iK]
  have hd4_k := deg4_tri_tri_unitNbs C iK hdeg_k htri_prev_iK htri_next
  have hqK_ne_pK : qK ≠ pK := hd4_k.2.2.2.2.2.1
  have hpK_nbs_proc : ∀ x ∈ F.proc, dist x pK = 1 → x = F.pPrev ∨ x = F.qPrev := by
    intro x hx hdx
    have h := deg4_tri_tri_nbs_proc C iK hdeg_k htri_prev_iK htri_next F.hproc_sub hpNext_fresh.1 hqK_fresh.1 x hx hdx
    rwa [hprev_iK, ← hqPrev_eq, ← hcov.hpPrev] at h
  have hpK_ext0 : unitNbs M.X pK ∩ F.charged = ∅ := by
    apply deg4_tri_tri_inter_charged_empty C iK hdeg_k htri_prev_iK htri_next
    · rw [hprev_iK, ← hcov.hpPrev]; exact F.hp_not_ch
    · exact hpNext_fresh.2
    · rw [hprev_iK, ← hqPrev_eq]; exact F.hq_not_ch
    · exact hqK_fresh.2
  have hpK_ext : unitNbs M.X pK ∩ (F.charged \ DPRun.colFlanks sNext rCurNext rNextNext) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv; obtain ⟨hnb, hsd⟩ := Finset.mem_inter.mp hv
    have hm : v ∈ unitNbs M.X pK ∩ F.charged := Finset.mem_inter.mpr ⟨hnb, (Finset.mem_sdiff.mp hsd).1⟩
    rw [hpK_ext0] at hm; cases hm
  have hpPrev_not_qK : dist F.pPrev qK ≠ 1 := by
    intro hd1
    have h1 := hqK_nbs_proc F.pPrev F.hp_mem hd1
    exact F.hpq_ne h1
  let S : RunColStep F st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now te q_ext_k :=
    { pK := pK
      qK := qK
      tCur := tCur
      sNext := sNext
      rCurNext := rCurNext
      rNextNext := rNextNext
      ht_prev_eq := ht_prev_eq
      ht_cur_eq := ht_cur_eq
      hs_prev_eq := hs_prev_eq
      hr_cur_eq := hr_cur_eq
      hs_next_eq := hs_next_eq
      hr_next_eq := hr_next_eq
      hrn_next_eq := hrn_next_eq
      hpK_X := C.mem_X iK
      hqK_X := htri_next
      hpK_fresh := hpK_fresh
      hqK_fresh := ⟨hqK_fresh.1, hqK_fresh.2, hqK_ne_pK⟩
      htCur_fresh := htCur_fresh
      hpK_nbs_proc := hpK_nbs_proc
      hqK_nbs_proc := hqK_nbs_proc
      htCur_nbs_proc := htCur_nbs_proc
      htCur_not_pK := htCur_not_pK
      hpK_ext := hpK_ext
      hqK_ext := hqK_ext
      htCur_ext := htCur_ext
      hpPrev_not_qK := hpPrev_not_qK
      hpPrev_not_tCur := hpPrev_not_tCur
      htPrev_not_pK := htPrev_not_pK
      htPrev_not_qK := htPrev_not_qK
      hsPrev_not_pKqK := hsPrev_not_pKqK
      hrCur_not_pKqK := hrCur_not_pKqK
      hnext_flanks := hnext_flanks
      hnew_ne_old_flanks := hnew_ne_old_flanks }
  have hcov_lift :
      DPRun.colNextCharged F tCur close_t_now ∪
        insert pK (insert qK (insOpt (if close_t_now then none else tCur)
          (insOpt sNext (insOpt rCurNext (insOpt rNextNext ∅))))) ⊆
      S.nextFrontier.charged ∪ runDeferred S.nextFrontier := by
    intro w hw
    rcases Finset.mem_union.mp hw with hc | hd
    · by_cases hwfl : w ∈ DPRun.colFlanks sNext rCurNext rNextNext
      · unfold DPRun.colFlanks at hwfl
        simp only [mem_insOpt_iff, Finset.notMem_empty, or_false] at hwfl
        rcases hwfl with hs | hr | hrn
        · exact Finset.mem_union_right _ ((mem_runDeferred_iff S.nextFrontier w).mpr
            (Or.inr (Or.inr (Or.inr (Or.inl hs)))))
        · exact Finset.mem_union_right _ ((mem_runDeferred_iff S.nextFrontier w).mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr))))))
        · exact Finset.mem_union_right _ ((mem_runDeferred_iff S.nextFrontier w).mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hrn))))))
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hc, hwfl⟩)
    · exact Finset.mem_union_right _ hd
  -- Prove `hpPrev_cov` automatically from `deg4_tri_tri_unitNbs` at `i`:
  have hpPrev_cov : unitNbs M.X F.pPrev ⊆ S.nextFrontier.charged ∪ runDeferred S.nextFrontier := by
    intro v hv
    have hnbs_prev := (deg4_tri_tri_unitNbs C i hdeg_prev htri_prev htri_cur).2.2.2.2.2.2.2
    rw [hcov.hpPrev, hnbs_prev] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    have hch_sub : ∀ w, w ∈ insert F.qPrev F.charged → w ∈ S.nextFrontier.charged ∪ runDeferred S.nextFrontier := by
      intro w hw
      apply hcov_lift; apply Finset.mem_union_left
      unfold DPRun.colNextCharged
      have hm : w ∈ insOpt F.sPrev (insOpt F.rCur (insOpt F.tPrev (insert F.pPrev (insert F.qPrev F.charged)))) := by
        simp [mem_insOpt_iff, hw]
      cases close_t_now <;> simp [mem_insOpt_iff, hm]
    rcases hv with rfl | rfl | rfl | rfl
    · exact hch_sub _ (Finset.mem_insert_of_mem hcov.hpPrev2_ch)
    · exact Finset.mem_union_right _ ((mem_runDeferred_iff S.nextFrontier _).mpr (Or.inl rfl))
    · exact hch_sub _ (Finset.mem_insert_of_mem hqPrev2_ch)
    · exact hch_sub _ (by rw [← hqPrev_eq]; exact Finset.mem_insert_self _ _)
  have ⟨hcov', hP'⟩ := outer_stepRunCol_cov C hcov hP S rfl hrNext_drop hpPrev_cov
    (hqPrev_cov.trans hcov_lift) (fun t ht => (htPrev_cov t ht).trans hcov_lift)
    (fun hcl t ht => (htCur_closed_cov hcl t ht).trans hcov_lift)
  exact ⟨S, rfl, rfl, rfl, rfl, rfl, rfl, hcov', hP'⟩

/-- **Degree-5 Tri-Tri `mid5` Corner Bridge (`outer_bridgeMid5_deg5_cov`):**
Constructs `Mid5CornerStep` directly from `deg5_tri_tri_exists_unique_u5` + `deg5_tri_tri_nbs_proc_and_ext`
+ `mid5_ext_card_le` and fires `outer_bridgeMid5ToRun_cov`! -/
theorem outer_bridgeMid5_deg5_cov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    {F : Open6Frontier M false} {i : Fin C.poly.verts.length} {P : List DP6}
    {has_sL has_rR adj_L adj_R s_adj r_adj : Bool} {qR1_ext : Nat}
    (hcov : Open6Cov C F i) (hP : SoundPool6 F P)
    (qM_val : Plane) (hqM_eq : F.qM = some qM_val)
    (hqM_geom : qM_val = qInt (C.poly.v i) (C.poly.v (C.poly.next i)))
    (hsL_eq : F.sM.isSome = has_sL)
    (_hdeg_c : (unitNbs M.X (C.poly.v (C.poly.next i))).card = 5)
    (_htriL : isTriEdge M.X C i)
    (htriR : isTriEdge M.X C (C.poly.next i))
    (u5 : Plane)
    (hu5_nbs : unitNbs M.X (C.poly.v (C.poly.next i)) =
      {C.poly.v i, C.poly.v (C.poly.next (C.poly.next i)), qM_val,
       qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i))), u5})
    (hu5_X : u5 ∈ M.X)
    (hu5_ne : u5 ≠ C.poly.v i ∧ u5 ≠ C.poly.v (C.poly.next i) ∧
      u5 ≠ C.poly.v (C.poly.next (C.poly.next i)) ∧ u5 ≠ qM_val ∧
      u5 ≠ qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i))))
    (hu5_not_pL : dist u5 (C.poly.v i) ≠ 1)
    (hu5_not_pR : dist u5 (C.poly.v (C.poly.next (C.poly.next i))) ≠ 1)
    (r1 : Option Plane) (hr1_eq : r1.isSome = has_rR)
    (hpC_fresh : C.poly.v (C.poly.next i) ∉ F.proc ∧ C.poly.v (C.poly.next i) ∉ F.charged ∧
      (∀ u, F.sM = some u → u ≠ C.poly.v (C.poly.next i)))
    (hpNext_fresh : C.poly.v (C.poly.next (C.poly.next i)) ∉ F.proc ∧
      C.poly.v (C.poly.next (C.poly.next i)) ∉ F.charged)
    (hu5_fresh : u5 ∉ F.proc ∧ u5 ∉ F.charged ∧ (∀ u, F.sM = some u → u ≠ u5))
    (hqC_fresh :
      let qC := qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i)))
      qC ∉ F.proc ∧ qC ∉ F.charged ∧ (∀ u, F.sM = some u → u ≠ qC))
    (hpC_no_sM : ∀ u, F.sM = some u → dist (C.poly.v (C.poly.next i)) u ≠ 1)
    (hu5_only_proc : ∀ x ∈ F.proc, dist x u5 = 1 → adj_L = true ∧ x = qM_val)
    (hu5_adjL_iff : dist u5 qM_val = 1 → adj_L = true)
    (hu5_adjR_iff : dist u5 (qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i)))) = 1 → adj_R = true)
    (hu5_sM_iff : ∀ u, F.sM = some u → dist u5 u = 1 → s_adj = true)
    (hu5_adjL_rev : adj_L = true → dist u5 qM_val = 1)
    (hu5_adjR_rev : adj_R = true → dist u5 (qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i)))) = 1)
    (hu5_sM_rev : s_adj = true → ∃ s, F.sM = some s ∧ dist u5 s = 1)
    (hu5_r1_rev : r_adj = true → ∃ r, r1 = some r ∧ dist u5 r = 1)
    (hqC_no_proc : ∀ x ∈ F.proc,
      dist x (qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i)))) ≠ 1)
    (hqC_ext : (unitNbs M.X (qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i)))) ∩ (F.charged \ insOpt r1 ∅)).card ≤ qR1_ext)
    (hqC_no_sM : ∀ u, F.sM = some u →
      dist (qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i)))) u ≠ 1)
    (hr1_spec : ∀ r, r1 = some r →
      let pC := C.poly.v (C.poly.next i)
      let qC := qInt pC (C.poly.v (C.poly.next (C.poly.next i)))
      r ∈ M.X ∧ r ∉ insert pC (insert qC (insert u5 F.proc)) ∧
      (∀ x ∈ insert pC (insert qC F.proc), dist x r = 1 → x = qC ∨ (x ∈ F.proc ∧ r ∈ F.charged)) ∧
      (dist u5 r = 1 → r_adj = true))
    (hsM_not_qC : ∀ u, F.sM = some u → u ≠ qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i))))
    (hr1_ne_sM : ∀ s r, F.sM = some s → r1 = some r → s ≠ r)
    (hclose_cov :
      let pC := C.poly.v (C.poly.next i)
      let qC := qInt pC (C.poly.v (C.poly.next (C.poly.next i)))
      ∀ x, (x = F.pM ∨ x = qM_val ∨ x = u5) →
        unitNbs M.X x ⊆
          insert u5 (insert F.pM (insert qM_val (insOpt F.sM F.charged))) ∪
            insert pC (insert qC (insOpt r1 ∅))) :
    let ext_u5 := (if adj_L && adj_R then 5 else 4) -
      (if adj_L then 1 else 0) - (if adj_R then 1 else 0) -
      (if s_adj then 1 else 0) - (if r_adj then 1 else 0)
    ∃ S : Mid5CornerStep F has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext,
      S.pC = C.poly.v (C.poly.next i) ∧
      S.qC = qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i))) ∧
      S.u5 = u5 ∧
      RunFrontierCov C S.nextFrontier (C.poly.next i) ∧
      SoundPool10 S.nextFrontier
        (poolBridgeMid5ToRun has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext P) := by
  classical
  let iC := C.poly.next i
  let pC := C.poly.v iC
  let pNext := C.poly.v (C.poly.next iC)
  let qC := qInt pC pNext
  have hprev_iC : C.poly.prev iC = i := C.poly.prev_next i
  have hpC_ne_qC : pC ≠ qC := by
    have h1 := (qInt_dists (C.edge_dist_one iC)).1
    intro h; change C.poly.v iC = qInt (C.poly.v iC) (C.poly.v (C.poly.next iC)) at h
    rw [← h, dist_self] at h1; norm_num at h1
  have hpC_ne_qM : pC ≠ qM_val := by
    have h2 := (qInt_dists (C.edge_dist_one i)).2
    intro h; rw [hqM_geom] at h; change C.poly.v (C.poly.next i) = qInt (C.poly.v i) (C.poly.v (C.poly.next i)) at h
    rw [← h, dist_self] at h2; norm_num at h2
  have hqM_ne_qC : qM_val ≠ qC := fun h => hqC_fresh.1 (by
    change qC ∈ F.proc; rw [← h]; exact (F.hqM_spec qM_val hqM_eq).2.2.2)
  have hnbs_pC_eq : unitNbs M.X pC =
      {C.poly.v (C.poly.prev iC), pNext, qInt (C.poly.v (C.poly.prev iC)) pC, qC, u5} := by
    simpa [hprev_iC, hqM_geom, iC, pC, pNext, qC] using hu5_nbs
  have ⟨hpC_only_pq, hpC_ext0⟩ := deg5_tri_tri_nbs_proc_and_ext C iC hnbs_pC_eq F.hproc_sub
    hpNext_fresh.1 hqC_fresh.1 hu5_fresh.1
    (by rw [hprev_iC, ← hcov.hpM]; exact F.hpM_not_ch) hpNext_fresh.2
    (by rw [hprev_iC, ← hqM_geom]; exact (F.hqM_spec qM_val hqM_eq).2.1)
    hqC_fresh.2.1 hu5_fresh.2.1
  have hpC_ext : unitNbs M.X pC ∩ (F.charged \ insOpt r1 ∅) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv; obtain ⟨hnb, hsd⟩ := Finset.mem_inter.mp hv
    have hm : v ∈ unitNbs M.X pC ∩ F.charged := Finset.mem_inter.mpr ⟨hnb, (Finset.mem_sdiff.mp hsd).1⟩
    rw [hpC_ext0] at hm; cases hm
  have hpC_only_pq' : ∀ x ∈ F.proc, dist x pC = 1 → x = F.pM ∨ x = qM_val := by
    intro x hx hdx
    have h := hpC_only_pq x hx hdx
    rwa [hprev_iC, ← hqM_geom, ← hcov.hpM] at h
  -- Prove `hu5_ext` directly from `OuterStripStep.mid5_ext_card_le` + `inter_charged_card_le_sdiff`!
  let K : Finset Plane := insert pC (insert qM_val (insert qC (insOpt F.sM (insOpt r1 ∅))))
  have hK_disj : ∀ v ∈ K, v ∉ F.charged \ insOpt r1 ∅ := by
    intro v hv hch
    obtain ⟨hvCh, hvNotR1⟩ := Finset.mem_sdiff.mp hch
    simp only [K, Finset.mem_insert, mem_insOpt_iff, Finset.notMem_empty, or_false] at hv
    rcases hv with rfl | hv2 | rfl | hs | hr
    · exact hpC_fresh.2.1 hvCh
    · rw [hv2] at hvCh; exact (F.hqM_spec qM_val hqM_eq).2.1 hvCh
    · exact hqC_fresh.2.1 hvCh
    · exact (F.hsM_spec v hs).2.2.1 hvCh
    · exact hvNotR1 (by simp [mem_insOpt_iff, hr])
  have hpC_nb_u5 : pC ∈ unitNbs M.X u5 := by
    have hu5_nb_pC : u5 ∈ unitNbs M.X pC := by rw [hu5_nbs]; simp
    exact Finset.mem_filter.mpr ⟨C.mem_X iC, by rw [dist_comm]; exact (Finset.mem_filter.mp hu5_nb_pC).2⟩
  have hsubP : unitNbs M.X pC ⊆ ({u5, C.poly.v i, qM_val, qC, pNext} : Finset Plane) := by
    intro x hx; rw [hu5_nbs] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inl rfl
  have hu5_card_le := mid5_ext_card_le (K := K) M.hX adj_L adj_R s_adj r_adj hpC_nb_u5 hsubP hu5_not_pL hu5_not_pR
    (Finset.mem_insert_self _ _)
    (fun hL => ⟨Finset.mem_filter.mpr ⟨(F.hqM_spec qM_val hqM_eq).1, hu5_adjL_rev hL⟩,
      Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩)
    (fun hR => ⟨Finset.mem_filter.mpr ⟨htriR, hu5_adjR_rev hR⟩,
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))⟩)
    (fun hs => by
      obtain ⟨s, hsF, hds⟩ := hu5_sM_rev hs
      exact ⟨s, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨(F.hsM_spec s hsF).1, hds⟩,
        by simp [K, mem_insOpt_iff, hsF]⟩,
        hpC_fresh.2.2 s hsF, (F.hsM_spec s hsF).2.2.2 qM_val hqM_eq |>.symm, hsM_not_qC s hsF⟩)
    (fun hr => by
      obtain ⟨r, hr1, hdr⟩ := hu5_r1_rev hr
      have hrs := hr1_spec r hr1
      refine ⟨r, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hrs.1, hdr⟩,
        by simp [K, mem_insOpt_iff, hr1]⟩, ?_, ?_, ?_, fun _ _ _ _ _ _ _ => trivial⟩
      · intro h; exact hrs.2.1 (by rw [h]; exact Finset.mem_insert_self _ _)
      · intro h; exact hrs.2.1 (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (F.hqM_spec qM_val hqM_eq).2.2.2)))
      · intro h; exact hrs.2.1 (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    (fun hs hr => by
      obtain ⟨s, hsF, hds⟩ := hu5_sM_rev hs
      obtain ⟨r, hr1, hdr⟩ := hu5_r1_rev hr
      have hrs := hr1_spec r hr1
      refine ⟨s, r,
        Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨(F.hsM_spec s hsF).1, hds⟩,
          by simp [K, mem_insOpt_iff, hsF]⟩,
        Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hrs.1, hdr⟩,
          by simp [K, mem_insOpt_iff, hr1]⟩,
        hpC_fresh.2.2 s hsF, (F.hsM_spec s hsF).2.2.2 qM_val hqM_eq |>.symm, hsM_not_qC s hsF,
        (fun h => hrs.2.1 (by rw [h]; exact Finset.mem_insert_self _ _)),
        (fun h => hrs.2.1 (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (F.hqM_spec qM_val hqM_eq).2.2.2)))),
        (fun h => hrs.2.1 (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))),
        hr1_ne_sM s r hsF hr1⟩)
    hpC_ne_qM hpC_ne_qC hqM_ne_qC hu5_adjL_iff hu5_adjR_iff
  have hu5_ext : (unitNbs M.X u5 ∩ (F.charged \ insOpt r1 ∅)).card ≤
      (if adj_L && adj_R then 5 else 4) - (if adj_L then 1 else 0) - (if adj_R then 1 else 0) -
        (if s_adj then 1 else 0) - (if r_adj then 1 else 0) :=
    le_trans (inter_charged_card_le_sdiff hK_disj) hu5_card_le
  let S : Mid5CornerStep F has_sL has_rR adj_L adj_R s_adj r_adj
      ((if adj_L && adj_R then 5 else 4) - (if adj_L then 1 else 0) - (if adj_R then 1 else 0) -
        (if s_adj then 1 else 0) - (if r_adj then 1 else 0)) qR1_ext :=
    { qM_val := qM_val
      hqM_eq := hqM_eq
      hsL_eq := hsL_eq
      pC := pC
      u5 := u5
      qC := qC
      r1 := r1
      hpC_X := C.mem_X iC
      hu5_X := hu5_X
      hqC_X := htriR
      hr1_eq := hr1_eq
      hpC_fresh := ⟨hpC_fresh.1, hpC_fresh.2.1, hu5_ne.2.1.symm, hpC_ne_qC, hpC_fresh.2.2⟩
      hu5_fresh := ⟨hu5_fresh.1, hu5_fresh.2.1, hu5_ne.2.2.2.2, hu5_fresh.2.2⟩
      hqC_fresh := hqC_fresh
      hpC_only_pq := hpC_only_pq'
      hpC_ext := hpC_ext
      hpC_no_sM := hpC_no_sM
      hu5_only_proc := hu5_only_proc
      hu5_ext := hu5_ext
      hu5_sM := hu5_sM_iff
      hqC_no_proc := hqC_no_proc
      hqC_ext := hqC_ext
      hqC_no_sM := hqC_no_sM
      hu5_qC := hu5_adjR_iff
      hr1_spec := hr1_spec }
  have ⟨hcov', hP'⟩ := outer_bridgeMid5ToRun_cov C hcov hP S rfl (by
    intro x hx v hv
    have hv' := hclose_cov x hx hv
    rcases Finset.mem_union.mp hv' with hc | hd
    · by_cases hvr : v ∈ insOpt r1 ∅
      · rcases mem_insOpt_iff.mp hvr with hr | h0
        · exact Finset.mem_union_right _ ((mem_runDeferred_iff S.nextFrontier v).mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr))))))
        · cases h0
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hc, hvr⟩)
    · exact Finset.mem_union_right _ (by simpa [Mid5CornerStep.nextFrontier, runDeferred, S, insOpt] using hd))
  exact ⟨S, rfl, rfl, rfl, hcov', hP'⟩

/-- **Degree-4 `midnt` Phase-A Bridge (`outer_bridgeMidNtStepA_deg4_cov`):**
Constructs `MidNtStepA` directly from `deg4_tri_left_exists_unique_w` + `midnt_out_card_le` and
fires `outer_bridgeMidNtStepA_cov`! -/
theorem outer_bridgeMidNtStepA_deg4_cov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    {L4_is_zero : Bool} {F : Open6Frontier M L4_is_zero} {i : Fin C.poly.verts.length} {P : List DP6}
    {has_sL aqL sa : Bool} {ext_wa : Nat}
    (hcov : Open6Cov C F i) (hP : SoundPool6 F P)
    (hsL_eq : F.sM.isSome = has_sL)
    (_hdeg_a : (unitNbs M.X (C.poly.v (C.poly.next i))).card = 4)
    (_htriL : isTriEdge M.X C i)
    (_hnot_triR : ¬ isTriEdge M.X C (C.poly.next i))
    (hqM_eq : F.qM = some (qInt (C.poly.v i) (C.poly.v (C.poly.next i))))
    (wA : Plane)
    (hwA_nbs : unitNbs M.X (C.poly.v (C.poly.next i)) =
      {C.poly.v i, C.poly.v (C.poly.next (C.poly.next i)),
       qInt (C.poly.v i) (C.poly.v (C.poly.next i)), wA})
    (hwA_X : wA ∈ M.X)
    (hwA_ne_pA : wA ≠ C.poly.v (C.poly.next i))
    (hpA_fresh : C.poly.v (C.poly.next i) ∉ F.proc ∧ C.poly.v (C.poly.next i) ∉ F.charged ∧
      (∀ u, F.sM = some u → u ≠ C.poly.v (C.poly.next i)))
    (hpB_fresh : C.poly.v (C.poly.next (C.poly.next i)) ∉ F.proc ∧
      C.poly.v (C.poly.next (C.poly.next i)) ∉ F.charged)
    (hwA_fresh : wA ∉ F.proc ∧ wA ∉ F.charged ∧
      (∀ q, F.qM = some q → q ≠ wA) ∧ (∀ u, F.sM = some u → u ≠ wA))
    (hpA_no_sM : ∀ u, F.sM = some u → dist (C.poly.v (C.poly.next i)) u ≠ 1)
    (hwA_only_proc : ∀ x ∈ F.proc, dist x wA = 1 → aqL = true ∧ F.qM = some x)
    (hwA_qM : ∀ q, F.qM = some q → dist wA q = 1 → aqL = true)
    (hwA_ext : (unitNbs M.X wA ∩ F.charged).card ≤ ext_wa)
    (hwA_sM : ∀ u, F.sM = some u → dist wA u = 1 → sa = true)
    (hclose_cov : ∀ x, (x = F.pM ∨ F.qM = some x) →
      unitNbs M.X x ⊆ insert (C.poly.v (C.poly.next i)) (insert wA (insert F.pM (insOpt F.qM (insOpt F.sM F.charged))))) :
    ∃ S : MidNtStepA F has_sL aqL sa ext_wa,
      S.pA = C.poly.v (C.poly.next i) ∧ S.wA = wA ∧
      MidNtCov C S.nextFrontier (C.poly.next i) ∧
      SoundPoolMidNt S.nextFrontier (poolBridgeMidNtStepA L4_is_zero has_sL aqL sa ext_wa P) := by
  classical
  let iA := C.poly.next i
  let pA := C.poly.v iA
  let pB := C.poly.v (C.poly.next iA)
  let qL := qInt (C.poly.v i) pA
  have hqL_ne_pA : qL ≠ pA := by
    have h2 := (qInt_dists (C.edge_dist_one i)).2
    intro h; change qInt (C.poly.v i) (C.poly.v (C.poly.next i)) = C.poly.v (C.poly.next i) at h
    rw [h, dist_self] at h2; norm_num at h2
  have hpA_only_pq : ∀ x ∈ F.proc, dist x pA = 1 → x = F.pM ∨ F.qM = some x := by
    intro x hx hdx
    have hnb : x ∈ unitNbs M.X pA := Finset.mem_filter.mpr ⟨F.hproc_sub hx, by rwa [dist_comm]⟩
    rw [hwA_nbs] at hnb; simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
    rcases hnb with rfl | rfl | rfl | rfl
    · exact Or.inl hcov.hpM.symm
    · exact absurd hx hpB_fresh.1
    · exact Or.inr hqM_eq
    · exact absurd hx hwA_fresh.1
  have hpA_ext : unitNbs M.X pA ∩ F.charged = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv; obtain ⟨hnb, hch⟩ := Finset.mem_inter.mp hv
    rw [hwA_nbs] at hnb; simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
    rcases hnb with rfl | rfl | rfl | rfl
    · exact F.hpM_not_ch (hcov.hpM.symm ▸ hch)
    · exact hpB_fresh.2 hch
    · exact (F.hqM_spec qL hqM_eq).2.1 hch
    · exact hwA_fresh.2.1 hch
  let S : MidNtStepA F has_sL aqL sa ext_wa :=
    { hsL_eq := hsL_eq
      pA := pA
      wA := wA
      hpA_X := C.mem_X iA
      hwA_X := hwA_X
      hpA_fresh := ⟨hpA_fresh.1, hpA_fresh.2.1, hwA_ne_pA.symm,
        (fun q hq => by rw [hqM_eq] at hq; cases hq; exact hqL_ne_pA), hpA_fresh.2.2⟩
      hwA_fresh := hwA_fresh
      hpA_only_pq := hpA_only_pq
      hpA_ext := hpA_ext
      hpA_no_sM := hpA_no_sM
      hwA_only_proc := hwA_only_proc
      hwA_qM := hwA_qM
      hwA_ext := hwA_ext
      hwA_sM := hwA_sM }
  have ⟨hcov', hP'⟩ := outer_bridgeMidNtStepA_cov C hcov hP S rfl hclose_cov
  exact ⟨S, rfl, rfl, hcov', hP'⟩

/-- **Degree-4 `midnt` Phase-B (`R4 ≥ 1`) Bridge (`outer_bridgeMidNtToRun_deg4_cov`):**
Constructs `MidNtToRunStep` directly from `deg4_tri_right_exists_unique_w` and fires
`outer_bridgeMidNtToRun_cov`! -/
theorem outer_bridgeMidNtToRun_deg4_cov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    {F : MidNtFrontier M} {i : Fin C.poly.verts.length} {P : List DPMidNt}
    {has_rR aw aqR ra : Bool} {ext_wb qR1_ext : Nat}
    (hcov : MidNtCov C F i) (hP : SoundPoolMidNt F P)
    (htriR : isTriEdge M.X C (C.poly.next i))
    (wB : Plane)
    (hwB_nbs : unitNbs M.X (C.poly.v (C.poly.next i)) =
      {C.poly.v i, C.poly.v (C.poly.next (C.poly.next i)),
       qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i))), wB})
    (hwB_X : wB ∈ M.X)
    (hwB_ne : wB ≠ C.poly.v (C.poly.next i) ∧
      wB ≠ qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i))))
    (r1 : Option Plane) (hr1_eq : r1.isSome = has_rR)
    (hpB_fresh : C.poly.v (C.poly.next i) ∉ F.proc ∧ C.poly.v (C.poly.next i) ∉ F.charged)
    (hpNext_fresh : C.poly.v (C.poly.next (C.poly.next i)) ∉ F.proc ∧
      C.poly.v (C.poly.next (C.poly.next i)) ∉ F.charged)
    (hwB_fresh : wB ∉ F.proc ∧ wB ∉ F.charged)
    (hqB_fresh :
      let qB := qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i)))
      qB ∉ F.proc ∧ qB ∉ F.charged)
    (hwB_only_wA : ∀ x ∈ F.proc, dist x wB = 1 → aw = true ∧ x = F.wA)
    (hwB_ext : (unitNbs M.X wB ∩ (F.charged \ insOpt r1 ∅)).card ≤ ext_wb)
    (hqB_no_proc : ∀ x ∈ F.proc,
      dist x (qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i)))) ≠ 1)
    (hqB_ext : (unitNbs M.X (qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i)))) ∩ (F.charged \ insOpt r1 ∅)).card ≤ qR1_ext)
    (hwB_qB : dist wB (qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i)))) = 1 → aqR = true)
    (hr1_spec : ∀ r, r1 = some r →
      let pB := C.poly.v (C.poly.next i)
      let qB := qInt pB (C.poly.v (C.poly.next (C.poly.next i)))
      r ∈ M.X ∧ r ∉ insert pB (insert qB (insert wB F.proc)) ∧
      (∀ x ∈ insert pB (insert qB F.proc), dist x r = 1 → x = qB ∨ (x ∈ F.proc ∧ r ∈ F.charged)) ∧
      (dist wB r = 1 → ra = true))
    (hclose_cov :
      let pB := C.poly.v (C.poly.next i)
      let qB := qInt pB (C.poly.v (C.poly.next (C.poly.next i)))
      ∀ x, (x = F.pA ∨ x = F.wA ∨ x = wB) →
        unitNbs M.X x ⊆
          insert wB (insert F.pA (insert F.wA F.charged)) ∪
            insert pB (insert qB (insOpt r1 ∅))) :
    ∃ S : MidNtToRunStep F has_rR aw aqR ra ext_wb qR1_ext,
      S.pB = C.poly.v (C.poly.next i) ∧ S.wB = wB ∧
      S.qB = qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i))) ∧
      RunFrontierCov C S.nextFrontier (C.poly.next i) ∧
      SoundPool10 S.nextFrontier (poolBridgeMidNtToRun has_rR aw aqR ra ext_wb qR1_ext P) := by
  classical
  let iB := C.poly.next i
  let pB := C.poly.v iB
  let pNext := C.poly.v (C.poly.next iB)
  let qB := qInt pB pNext
  have hpB_ne_qB : pB ≠ qB := by
    have h1 := (qInt_dists (C.edge_dist_one iB)).1
    intro h; change C.poly.v iB = qInt (C.poly.v iB) (C.poly.v (C.poly.next iB)) at h
    rw [← h, dist_self] at h1; norm_num at h1
  have hpB_only_pA : ∀ x ∈ F.proc, dist x pB = 1 → x = F.pA := by
    intro x hx hdx
    have hnb : x ∈ unitNbs M.X pB := Finset.mem_filter.mpr ⟨F.hproc_sub hx, by rwa [dist_comm]⟩
    rw [hwB_nbs] at hnb; simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
    rcases hnb with rfl | rfl | rfl | rfl
    · exact hcov.hpA.symm
    · exact absurd hx hpNext_fresh.1
    · exact absurd hx hqB_fresh.1
    · exact absurd hx hwB_fresh.1
  have hpB_ext : unitNbs M.X pB ∩ (F.charged \ insOpt r1 ∅) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv; obtain ⟨hnb, hsd⟩ := Finset.mem_inter.mp hv
    have hch := (Finset.mem_sdiff.mp hsd).1
    rw [hwB_nbs] at hnb; simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
    rcases hnb with rfl | rfl | rfl | rfl
    · exact F.hpA_not_ch (hcov.hpA.symm ▸ hch)
    · exact hpNext_fresh.2 hch
    · exact hqB_fresh.2 hch
    · exact hwB_fresh.2 hch
  let S : MidNtToRunStep F has_rR aw aqR ra ext_wb qR1_ext :=
    { pB := pB
      wB := wB
      qB := qB
      r1 := r1
      hpB_X := C.mem_X iB
      hwB_X := hwB_X
      hqB_X := htriR
      hr1_eq := hr1_eq
      hpB_fresh := ⟨hpB_fresh.1, hpB_fresh.2, hwB_ne.1.symm, hpB_ne_qB⟩
      hwB_fresh := ⟨hwB_fresh.1, hwB_fresh.2, hwB_ne.2⟩
      hqB_fresh := hqB_fresh
      hpB_only_pA := hpB_only_pA
      hpB_ext := hpB_ext
      hwB_only_wA := hwB_only_wA
      hwB_ext := hwB_ext
      hqB_no_proc := hqB_no_proc
      hqB_ext := hqB_ext
      hwB_qB := hwB_qB
      hr1_spec := hr1_spec }
  have ⟨hcov', hP'⟩ := outer_bridgeMidNtToRun_cov C hcov hP S rfl (by
    intro x hx v hv
    have hv' := hclose_cov x hx hv
    rcases Finset.mem_union.mp hv' with hc | hd
    · by_cases hvr : v ∈ insOpt r1 ∅
      · rcases mem_insOpt_iff.mp hvr with hr | h0
        · exact Finset.mem_union_right _ ((mem_runDeferred_iff S.nextFrontier v).mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr))))))
        · cases h0
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hc, hvr⟩)
    · exact Finset.mem_union_right _ (by simpa [MidNtToRunStep.nextFrontier, runDeferred, S, insOpt] using hd))
  exact ⟨S, rfl, rfl, rfl, hcov', hP'⟩

/-! ## Section 4: Clean-Run Apex Upper-Neighbor & Merged-`t` Classification -/

/-- **Clean-Run Apex Upper-Neighbor Partition (`classify_clean_apex_upper`):**
For any equilateral triangle apex `q` above `(pL, pR)` flanked by degree-4 tri-tri vertices `pL, pR`
with flanking apices `qL, qR`:
`upper := unitNbs M.X q \ {pL, pR, qL, qR}` has `upper.card ≤ 3`,
- `upper.card = 0 → dist q qL = 1 ∨ dist q qR = 1` (column `"0"`),
- `upper.card = 3 → dist q qL ≠ 1 ∧ dist q qR ≠ 1` (column `"3"`). -/
theorem classify_clean_apex_upper {M : MinimalCounterexample19_72}
    {q pL pR pLL pRR qL qR : Plane}
    (hqX : q ∈ M.X)
    (hpL : pL ∈ unitNbs M.X q) (hpR : pR ∈ unitNbs M.X q) (hpLR : pL ≠ pR)
    (hqL_X : qL ∈ M.X) (hqR_X : qR ∈ M.X)
    (hqL_ne : qL ≠ pL ∧ qL ≠ pR) (hqR_ne : qR ≠ pL ∧ qR ≠ pR) (hqLR : qL ≠ qR)
    (hsubL : unitNbs M.X pL ⊆ ({q, pLL, qL, pR} : Finset Plane))
    (hsubR : unitNbs M.X pR ⊆ ({q, pRR, qR, pL} : Finset Plane))
    (hq_pLL : dist q pLL ≠ 1) (hq_pRR : dist q pRR ≠ 1) :
    let upper := unitNbs M.X q \ ({pL, pR, qL, qR} : Finset Plane)
    upper.card ≤ 3 ∧
    (upper.card = 0 → dist q qL = 1 ∨ dist q qR = 1) ∧
    (upper.card = 3 → dist q qL ≠ 1 ∧ dist q qR ≠ 1) := by
  classical
  have ⟨h3, hadj⟩ := apex_upperNbs_card_le M.hX hpL hpR hpLR hqL_X hqR_X hqL_ne hqR_ne hqLR
    hsubL hsubR hq_pLL hq_pRR
  refine ⟨h3, ?_, ?_⟩
  · intro hc0
    exact deg_ge_three_apex_zero_adj hqX (Finset.card_eq_zero.mp hc0)
  · intro hc3
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := hadj (Or.inl h); omega
    · have := hadj (Or.inr h); omega

/-- **Unconditional Merged-`t` External-Neighbor Bound (`te ≤ 3`):**
For ANY merged rhombus apex `t` adjacent to `qL, qR` (`qL ≠ qR`) inside `K` (`qL, qR ∈ K`),
if `deg(t) ≤ 5` then `((unitNbs M.X t) \ K).card ≤ 3`. -/
theorem merged_t_ext_card_le_three_of_deg_le_five {X : Finset Plane}
    {t qL qR : Plane} {K : Finset Plane}
    (hdeg5 : (unitNbs X t).card ≤ 5)
    (hqL : qL ∈ unitNbs X t) (hqR : qR ∈ unitNbs X t)
    (hqLK : qL ∈ K) (hqRK : qR ∈ K) (hne : qL ≠ qR) :
    ((unitNbs X t) \ K).card ≤ 3 := by
  classical
  have h2sub : ({qL, qR} : Finset Plane) ⊆ unitNbs X t ∩ K := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by assumption, by assumption⟩
  have h2c : 2 ≤ (unitNbs X t ∩ K).card := by
    have h := Finset.card_le_card h2sub
    rw [Finset.card_pair hne] at h; exact h
  have hs := Finset.card_sdiff_add_card_inter (unitNbs X t) K
  omega

end Erdos1066.Lower19_72.OuterColSteps
