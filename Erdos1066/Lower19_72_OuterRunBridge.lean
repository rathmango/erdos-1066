module

public import Erdos1066.Lower19_72_OuterStepBridge

@[expose] public section

/-!
# Outer-Boundary Clean-Run (`DP10`) & Corner (`mid5` / `midnt`) Coverage Bridges (`19 / 72`)

Zero-`sorry`, zero-`native_decide` geometric bridge extending `OuterStepBridge.FrontierCov` and
`M1OutCov` across ALL remaining `DPEval` transitions:
- `RunFrontierCov` (`poolInitRunFromFrontier`, `poolInitRunFromM1`, `poolStepCol10`,
  `poolExtractRunToFrontier`, `poolExtractRunToM1In` + `poolStepM1`),
- `Open6Cov` (`poolExtractRunToOpen6`, `poolFrontierToOpen6L0`, `poolM1OutToOpen6L0`,
  `poolBridgeMid5ToRun`),
- `MidNtCov` (`poolBridgeMidNtStepA`, `poolBridgeMidNtToRun`, `poolBridgeMidNtToR0`).
-/

namespace Erdos1066.Lower19_72.OuterRunBridge

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPRun (DP10 RunFrontier SoundDP10 RunColStep insOpt insOpt_subset notMem_insOpt)
open Erdos1066.Lower19_72.DPM1
open Erdos1066.Lower19_72.DPBridge
open Erdos1066.Lower19_72.DPCorner
open Erdos1066.Lower19_72.DPRuleCheck hiding poolCloseS13
open Erdos1066.Lower19_72.DPEval
open Erdos1066.Lower19_72.OuterDecomp
open Erdos1066.Lower19_72.OuterClose
open Erdos1066.Lower19_72.OuterStepBridge

/-! ## Section 1: Coverage Invariants for `RunFrontier`, `Open6Frontier`, & `MidNtFrontier` -/

open Classical in
/-- All deferred/active frontier vertices of a `RunFrontier`. -/
noncomputable def runDeferred {M : MinimalCounterexample19_72} (F : RunFrontier M) : Finset Plane :=
  insert F.pPrev (insert F.qPrev (insOpt F.tPrev (insOpt F.sPrev (insOpt F.rCur (insOpt F.rNext ∅)))))

/-- Active vertices of a `RunFrontier` that may still receive new neighbors in subsequent steps. -/
def runIsActive {M : MinimalCounterexample19_72} (F : RunFrontier M) (x : Plane) : Prop :=
  x = F.pPrev ∨ x = F.qPrev ∨ F.tPrev = some x

/-- Geometric coverage invariant on a `RunFrontier` at boundary vertex `i`. -/
structure RunFrontierCov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (F : RunFrontier M) (i : Fin C.poly.verts.length) : Prop where
  hpPrev : F.pPrev = C.poly.v i
  hpPrev2_proc : C.poly.v (C.poly.prev i) ∈ F.proc
  hpPrev2_ch : C.poly.v (C.poly.prev i) ∈ F.charged
  hcov_inner : ∀ x ∈ F.proc, ¬ runIsActive F x → unitNbs M.X x ⊆ F.charged ∪ runDeferred F

open Classical in
/-- All deferred/active frontier vertices of an `Open6Frontier`. -/
noncomputable def open6Deferred {M : MinimalCounterexample19_72} {L4_is_zero : Bool}
    (F : Open6Frontier M L4_is_zero) : Finset Plane :=
  insert F.pM (insOpt F.qM (insOpt F.sM ∅))

/-- Geometric coverage invariant on an `Open6Frontier` at boundary vertex `i`. -/
structure Open6Cov {M : MinimalCounterexample19_72} {L4_is_zero : Bool} (C : OuterBoundary M.X)
    (F : Open6Frontier M L4_is_zero) (i : Fin C.poly.verts.length) : Prop where
  hpM : F.pM = C.poly.v i
  hpPrev_ch : C.poly.v (C.poly.prev i) ∈ F.charged
  hcov_inner : ∀ x ∈ F.proc, x ≠ F.pM → F.qM ≠ some x → unitNbs M.X x ⊆ F.charged ∪ open6Deferred F

/-- Geometric coverage invariant on a `MidNtFrontier` at boundary vertex `i`. -/
structure MidNtCov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (F : MidNtFrontier M) (i : Fin C.poly.verts.length) : Prop where
  hpA : F.pA = C.poly.v i
  hpPrev_ch : C.poly.v (C.poly.prev i) ∈ F.charged
  hcov_inner : ∀ x ∈ F.proc, x ≠ F.pA → x ≠ F.wA → unitNbs M.X x ⊆ insert F.pA (insert F.wA F.charged)

private lemma mem_insOpt_iff {o : Option Plane} {s : Finset Plane} {x : Plane} :
    x ∈ insOpt o s ↔ o = some x ∨ x ∈ s := by
  classical
  cases o with
  | none => simp [insOpt]
  | some v => simp [insOpt, eq_comm]

private lemma mem_deferred_iff' {M : MinimalCounterexample19_72} (F : Frontier M) (x : Plane) :
    x ∈ F.deferred ↔ x = F.pCur ∨ F.qCur = some x ∨ F.sCur = some x := by
  classical
  unfold Frontier.deferred
  cases hq : F.qCur <;> cases hs : F.sCur <;> simp [eq_comm, or_comm, or_left_comm]

private lemma mem_runDeferred_iff {M : MinimalCounterexample19_72} (F : RunFrontier M) (x : Plane) :
    x ∈ runDeferred F ↔
      x = F.pPrev ∨ x = F.qPrev ∨ F.tPrev = some x ∨ F.sPrev = some x ∨ F.rCur = some x ∨ F.rNext = some x := by
  classical
  simp [runDeferred, mem_insOpt_iff]

private lemma mem_open6Deferred_iff {M : MinimalCounterexample19_72} {L4_is_zero : Bool}
    (F : Open6Frontier M L4_is_zero) (x : Plane) :
    x ∈ open6Deferred F ↔ x = F.pM ∨ F.qM = some x ∨ F.sM = some x := by
  classical
  simp [open6Deferred, mem_insOpt_iff]

/-! ## Section 2: Clean-Run Entry (`initRunFromFrontier`, `initRunFromM1`) & Column Step (`stepRunCol`) -/

/-- Pool-lifted clean-run entry from `FrontierCov C F i` into `RunFrontierCov C S.nextFrontier (C.poly.next i)`. -/
theorem outer_initRunFromFrontier_cov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    {F : Frontier M} {i : Fin C.poly.verts.length} {P : List DP13}
    {prev_q_alive merge_here has_L1 : Bool} {q_ext1 : Nat}
    (hcov : FrontierCov C F i) (hP : SoundPool13 F P)
    (S : RunInitStep F prev_q_alive merge_here has_L1 q_ext1)
    (hp1_eq : S.p1 = C.poly.v (C.poly.next i))
    (hmerge_q : merge_here = true → F.qCur = some S.qNew)
    (hpCur_cov : unitNbs M.X F.pCur ⊆ S.nextFrontier.charged ∪ runDeferred S.nextFrontier) :
    RunFrontierCov C S.nextFrontier (C.poly.next i) ∧
    SoundPool10 S.nextFrontier (poolInitRunFromFrontier prev_q_alive merge_here has_L1 q_ext1 P) := by
  classical
  have hpCur_not_r1 : F.pCur ∉ insOpt S.r1 ∅ := by
    intro h; rcases mem_insOpt_iff.mp h with hr | h0
    · exact (S.hr1_spec _ hr).2.1 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem F.hp_mem))
    · cases h0
  have hmem_next : ∀ w, w ∈ initStep1Charged F S.qNew merge_here has_L1 →
      w ∈ S.nextFrontier.charged ∪ runDeferred S.nextFrontier := by
    intro w hw
    by_cases hwr : w ∈ insOpt S.r1 ∅
    · rcases mem_insOpt_iff.mp hwr with hr | h0
      · exact Finset.mem_union_right _ ((mem_runDeferred_iff S.nextFrontier w).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr))))))
      · cases h0
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hw, hwr⟩)
  refine ⟨⟨hp1_eq, ?_, ?_, ?_⟩, SoundPool10.paretoMap_from13 (fun d hd => SoundDP10.initFromFrontier S hd) hP⟩
  · rw [C.poly.prev_next, ← hcov.hpCur]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem F.hp_mem)
  · rw [C.poly.prev_next, ← hcov.hpCur]
    refine Finset.mem_sdiff.mpr ⟨?_, hpCur_not_r1⟩
    unfold initStep1Charged
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  · intro x hx hnotAct v hv
    have hx_old : x ∈ F.proc := by
      have hm : x ∈ insert S.p1 (insert S.q1 F.proc) := hx
      simp only [Finset.mem_insert] at hm
      rcases hm with rfl | rfl | h
      · exact absurd (Or.inl rfl) hnotAct
      · exact absurd (Or.inr (Or.inl rfl)) hnotAct
      · exact h
    by_cases hxp : x = F.pCur
    · subst hxp; exact hpCur_cov hv
    · rcases Finset.mem_union.mp (hcov.hcov_inner x hx_old hxp hv) with hv0 | hpre
      · have hch_sub : F.charged ⊆ initStep1Charged F S.qNew merge_here has_L1 := by
          intro w hw
          unfold initStep1Charged
          refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
          cases has_L1 <;> cases merge_here <;> simp [mem_insOpt_iff, hw]
        rcases Finset.mem_union.mp hv0 with hc | hd
        · exact hmem_next v (hch_sub hc)
        · rcases (mem_deferred_iff' F v).mp hd with rfl | hq | hs
          · exact hmem_next F.pCur (by unfold initStep1Charged; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          · apply hmem_next
            unfold initStep1Charged
            by_cases hm : merge_here = true
            · have hveq : v = S.qNew := Option.some.inj (hq.symm.trans (hmerge_q hm))
              rw [hveq]; exact Finset.mem_insert_self _ _
            · have hmf : merge_here = false := Bool.eq_false_iff.mpr hm
              exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by simp [hmf, mem_insOpt_iff, hq]))
          · by_cases hl : has_L1 = true
            · exact Finset.mem_union_right _ ((mem_runDeferred_iff S.nextFrontier v).mpr
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (S.hr1_merge_s hl v hs)))))))
            · have hlf : has_L1 = false := Bool.eq_false_iff.mpr hl
              apply hmem_next
              unfold initStep1Charged
              refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
              cases merge_here <;> simp [hlf, mem_insOpt_iff, hs]
      · exact hpCur_cov (hcov.hpre_nb hpre)

/-- Pool-lifted clean-run entry from `M1OutCov C F i` into `RunFrontierCov C S.nextFrontier (C.poly.next i)`. -/
theorem outer_initRunFromM1_cov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    {F : M1OutFrontier M} {i : Fin C.poly.verts.length} {P : List DP14}
    {in_m1_sel has_L1 st1_is_2 : Bool} {q_ext1 qb_ext : Nat}
    (hcov : M1OutCov C F i) (hP : SoundPoolM1Out F P)
    (S : M1RunInitStep F in_m1_sel has_L1 st1_is_2 q_ext1 qb_ext)
    (hp1_eq : S.p1 = C.poly.v (C.poly.next i))
    (hpCur_cov : unitNbs M.X F.pCur ⊆ S.nextFrontier.charged ∪ runDeferred S.nextFrontier)
    (hqB_cov : unitNbs M.X S.qB ⊆ S.nextFrontier.charged ∪ runDeferred S.nextFrontier) :
    RunFrontierCov C S.nextFrontier (C.poly.next i) ∧
    SoundPool10 S.nextFrontier (poolInitRunFromM1 in_m1_sel has_L1 st1_is_2 q_ext1 qb_ext P) := by
  classical
  have hpCur_not_r1 : F.pCur ∉ insOpt S.r1 ∅ := by
    intro h; rcases mem_insOpt_iff.mp h with hr | h0
    · exact (S.hr1_spec _ hr).2.1 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem F.hp_mem)))
    · cases h0
  have hmem_next : ∀ w, w ∈ insert S.qB (insert F.pCur (insOpt F.qLeft F.charged)) →
      w ∈ S.nextFrontier.charged ∪ runDeferred S.nextFrontier := by
    intro w hw
    by_cases hwr : w ∈ insOpt S.r1 ∅
    · rcases mem_insOpt_iff.mp hwr with hr | h0
      · exact Finset.mem_union_right _ ((mem_runDeferred_iff S.nextFrontier w).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr))))))
      · cases h0
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hw, hwr⟩)
  refine ⟨⟨hp1_eq, ?_, ?_, ?_⟩, SoundPool10.paretoMap_from14 (fun d hd => SoundDP10.initFromM1 S hd) hP⟩
  · rw [C.poly.prev_next, ← hcov.hpCur]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem F.hp_mem))
  · rw [C.poly.prev_next, ← hcov.hpCur]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hpCur_not_r1⟩
  · intro x hx hnotAct v hv
    have hx_cases : x = S.qB ∨ x ∈ F.proc := by
      have hm : x ∈ insert S.p1 (insert S.q1 (insert S.qB F.proc)) := hx
      simp only [Finset.mem_insert] at hm
      rcases hm with rfl | rfl | h
      · exact absurd (Or.inl rfl) hnotAct
      · exact absurd (Or.inr (Or.inl rfl)) hnotAct
      · exact h
    rcases hx_cases with rfl | hx_old
    · exact hqB_cov hv
    · by_cases hxp : x = F.pCur
      · subst hxp; exact hpCur_cov hv
      · rcases Finset.mem_union.mp (hcov.hcov_inner x hx_old hxp hv) with hL | hR
        · exact hmem_next v (Finset.mem_insert_of_mem hL)
        · exact hpCur_cov hR

/-- Pool-lifted clean-run column step advancing `RunFrontierCov C F i` to `RunFrontierCov C S.nextFrontier (C.poly.next i)`! -/
theorem outer_stepRunCol_cov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    {F : RunFrontier M} {i : Fin C.poly.verts.length} {P : List DP10}
    {st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now : Bool}
    {te q_ext_k : Nat}
    (hcov : RunFrontierCov C F i) (hP : SoundPool10 F P)
    (S : RunColStep F st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now te q_ext_k)
    (hpK_eq : S.pK = C.poly.v (C.poly.next i))
    (hrNext_drop : ∀ u, F.rNext = some u → S.rCurNext ≠ some u →
      ∀ x ∈ F.proc, ¬ runIsActive F x → dist x u ≠ 1)
    (hpPrev_cov : unitNbs M.X F.pPrev ⊆ S.nextFrontier.charged ∪ runDeferred S.nextFrontier)
    (hqPrev_cov : unitNbs M.X F.qPrev ⊆ S.nextFrontier.charged ∪ runDeferred S.nextFrontier)
    (htPrev_cov : ∀ t, F.tPrev = some t → unitNbs M.X t ⊆ S.nextFrontier.charged ∪ runDeferred S.nextFrontier)
    (htCur_closed_cov : close_t_now = true → ∀ t, S.tCur = some t →
      unitNbs M.X t ⊆ S.nextFrontier.charged ∪ runDeferred S.nextFrontier) :
    RunFrontierCov C S.nextFrontier (C.poly.next i) ∧
    SoundPool10 S.nextFrontier
      (poolStepCol10 st_km1_is3 t_km2_ex t_ex u_s u_r s_km2_op s_km1_op r_km1_op r_k_op close_t_now te q_ext_k P) := by
  classical
  have hpPrev_proc : F.pPrev ∈ DPRun.colNextProc F S.pK S.qK S.tCur := by
    unfold DPRun.colNextProc; simp [mem_insOpt_iff, F.hp_mem]
  have hpPrev_not_fl : F.pPrev ∉ DPRun.colFlanks S.sNext S.rCurNext S.rNextNext := by
    unfold DPRun.colFlanks; intro h
    simp only [mem_insOpt_iff, Finset.notMem_empty, or_false] at h
    rcases h with hs | hr | hrn
    · exact (S.hnext_flanks.1 _ hs).2.1 hpPrev_proc
    · exact (S.hnext_flanks.2.1 _ hr).2.1 hpPrev_proc
    · exact (S.hnext_flanks.2.2 _ hrn).2.1 hpPrev_proc
  have hmem_next : ∀ w, w ∈ DPRun.colNextCharged F S.tCur close_t_now →
      w ∈ S.nextFrontier.charged ∪ runDeferred S.nextFrontier := by
    intro w hw
    by_cases hwfl : w ∈ DPRun.colFlanks S.sNext S.rCurNext S.rNextNext
    · unfold DPRun.colFlanks at hwfl
      simp only [mem_insOpt_iff, Finset.notMem_empty, or_false] at hwfl
      rcases hwfl with hs | hr | hrn
      · exact Finset.mem_union_right _ ((mem_runDeferred_iff S.nextFrontier w).mpr
          (Or.inr (Or.inr (Or.inr (Or.inl hs)))))
      · exact Finset.mem_union_right _ ((mem_runDeferred_iff S.nextFrontier w).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr))))))
      · exact Finset.mem_union_right _ ((mem_runDeferred_iff S.nextFrontier w).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hrn))))))
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hw, hwfl⟩)
  refine ⟨⟨hpK_eq, ?_, ?_, ?_⟩, SoundPool10.paretoMap_from10 (fun d hd => SoundDP10.stepCol S hd) hP⟩
  · rw [C.poly.prev_next, ← hcov.hpPrev]; exact hpPrev_proc
  · rw [C.poly.prev_next, ← hcov.hpPrev]
    refine Finset.mem_sdiff.mpr ⟨?_, hpPrev_not_fl⟩
    unfold DPRun.colNextCharged
    have hm : F.pPrev ∈ insOpt F.sPrev (insOpt F.rCur (insOpt F.tPrev (insert F.pPrev (insert F.qPrev F.charged)))) := by
      simp [mem_insOpt_iff]
    cases close_t_now <;> simp [mem_insOpt_iff, hm]
  · intro x hx hnotAct v hv
    have hx_cases : S.tCur = some x ∨ x ∈ F.proc := by
      have hm : x ∈ DPRun.colNextProc F S.pK S.qK S.tCur := hx
      unfold DPRun.colNextProc at hm
      simp only [Finset.mem_insert, mem_insOpt_iff] at hm
      rcases hm with rfl | rfl | ht | h
      · exact absurd (Or.inl rfl) hnotAct
      · exact absurd (Or.inr (Or.inl rfl)) hnotAct
      · exact Or.inl ht
      · exact Or.inr h
    rcases hx_cases with htx | hx_old
    · by_cases hcl : close_t_now = true
      · exact htCur_closed_cov hcl x htx hv
      · have hclf : close_t_now = false := Bool.eq_false_iff.mpr hcl
        have ht_act : S.nextFrontier.tPrev = some x := by simp [RunColStep.nextFrontier, hclf, htx]
        exact absurd (Or.inr (Or.inr ht_act)) hnotAct
    · by_cases hact : runIsActive F x
      · rcases hact with rfl | rfl | ht
        · exact hpPrev_cov hv
        · exact hqPrev_cov hv
        · exact htPrev_cov x ht hv
      · have hch_sub : ∀ w, w ∈ insOpt F.sPrev (insOpt F.rCur (insOpt F.tPrev (insert F.pPrev (insert F.qPrev F.charged)))) →
            w ∈ S.nextFrontier.charged ∪ runDeferred S.nextFrontier := by
          intro w hw
          apply hmem_next
          unfold DPRun.colNextCharged
          cases close_t_now <;> simp [mem_insOpt_iff, hw]
        rcases Finset.mem_union.mp (hcov.hcov_inner x hx_old hact hv) with hc | hd
        · exact hch_sub v (by simp [mem_insOpt_iff, hc])
        · rcases (mem_runDeferred_iff F v).mp hd with rfl | rfl | ht | hs | hr | hrn
          · exact hch_sub _ (by simp [mem_insOpt_iff])
          · exact hch_sub _ (by simp [mem_insOpt_iff])
          · exact hch_sub _ (by simp [mem_insOpt_iff, ht])
          · exact hch_sub _ (by simp [mem_insOpt_iff, hs])
          · exact hch_sub _ (by simp [mem_insOpt_iff, hr])
          · by_cases heq : S.rCurNext = some v
            · exact Finset.mem_union_right _ ((mem_runDeferred_iff S.nextFrontier v).mpr
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl heq))))))
            · exact absurd (Finset.mem_filter.mp hv).2 (hrNext_drop v hrn heq x hx_old hact)

/-! ## Section 3: Clean-Run Exits (`extractRunToFrontier`) -/

/-- Pool-lifted clean-run exit to `FrontierCov C F' (C.poly.next (C.poly.next i))` with `preSet` swap! -/
theorem outer_extractRunToFrontier_preSet_cov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    {F : RunFrontier M} {i : Fin C.poly.verts.length} {P : List DP10}
    {M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s : Bool} {end_ext : Nat}
    (hcov : RunFrontierCov C F i) (hP : SoundPool10 F P)
    (S : RunExtractPbStep F M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s)
    (Sw : Finset Plane) (hSw_sub : Sw ⊆ S.nextFrontier.charged)
    (hSw_nb : Sw ⊆ unitNbs M.X (C.poly.v (C.poly.next (C.poly.next i))))
    (hpB_eq : S.pB = C.poly.v (C.poly.next i))
    (htri_end : isTriEdge M.X C (C.poly.next i))
    (hqB_eq : S.qB = qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i))))
    (hpE_not_proc : C.poly.v (C.poly.next (C.poly.next i)) ∉ S.nextFrontier.proc)
    (hpE_not_ch : C.poly.v (C.poly.next (C.poly.next i)) ∉ S.nextFrontier.charged)
    (hpE_ne_qB : C.poly.v (C.poly.next (C.poly.next i)) ≠ S.qB)
    (hpE_ne_sM : ∀ u, S.nextFrontier.sCur = some u → u ≠ C.poly.v (C.poly.next (C.poly.next i)))
    (hpE_only_pB : ∀ x ∈ S.nextFrontier.proc, dist x (C.poly.v (C.poly.next (C.poly.next i))) = 1 → x = S.pB)
    (hpE_ext : (unitNbs M.X (C.poly.v (C.poly.next (C.poly.next i))) ∩ (S.nextFrontier.charged \ Sw)).card ≤ end_ext)
    (hpE_no_sM : ∀ u, S.nextFrontier.sCur = some u → dist (C.poly.v (C.poly.next (C.poly.next i))) u ≠ 1)
    (hrNext_drop : ∀ u, F.rNext = some u → ∀ x ∈ F.proc, ¬ runIsActive F x → dist x u ≠ 1)
    (hact_cov : ∀ x, (runIsActive F x ∨ x = S.pB) →
      unitNbs M.X x ⊆ insert (C.poly.v (C.poly.next (C.poly.next i)))
        (insert S.qB (insOpt (if leave_s then S.sM else none) (insert S.pB S.nextFrontier.charged)))) :
    ∃ F' : Frontier M,
      F'.proc = insert (C.poly.v (C.poly.next (C.poly.next i))) S.nextFrontier.proc ∧
      F'.charged = insert S.pB (S.nextFrontier.charged \ Sw) ∧
      F'.pCur = C.poly.v (C.poly.next (C.poly.next i)) ∧
      F'.qCur = some S.qB ∧
      F'.sCur = (if leave_s then S.sM else none) ∧
      F'.preSet = Sw ∧
      FrontierCov C F' (C.poly.next (C.poly.next i)) ∧
      SoundPool13 F' (poolExtractRunToFrontier M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s end_ext P) := by
  classical
  let iEnd := C.poly.next (C.poly.next i)
  let pEnd := C.poly.v iEnd
  let F' : Frontier M :=
    { proc := insert pEnd S.nextFrontier.proc
      hproc_sub := Finset.insert_subset (C.mem_X iEnd) S.nextFrontier.hproc_sub
      charged := insert S.pB (S.nextFrontier.charged \ Sw)
      hcharged_sub := Finset.insert_subset (S.nextFrontier.hproc_sub S.nextFrontier.hp_mem)
        (Finset.sdiff_subset.trans S.nextFrontier.hcharged_sub)
      pCur := pEnd
      hp_mem := Finset.mem_insert_self _ _
      hp_not_ch := by
        rw [Finset.mem_insert]; push Not
        exact ⟨fun h => hpE_not_proc (by change pEnd ∈ S.nextFrontier.proc; rw [h]; exact S.nextFrontier.hp_mem),
          fun h => hpE_not_ch (Finset.mem_sdiff.mp h).1⟩
      qCur := some S.qB
      sCur := S.nextFrontier.sCur
      hq_sub := fun q hq => by
        cases hq
        refine ⟨S.hqB_X, ?_, ?_⟩
        · rw [Finset.mem_insert]; push Not; exact ⟨hpE_ne_qB.symm, S.hqB_fresh.1⟩
        · rw [Finset.mem_insert]; push Not; exact ⟨fun h => S.hqB_fresh.1 (h.symm ▸ S.nextFrontier.hp_mem),
            fun h => (S.nextFrontier.hq_sub S.qB rfl).2.2 (Finset.mem_sdiff.mp h).1⟩
      hs_sub := fun u hu => by
        have hs := S.nextFrontier.hs_sub u hu
        refine ⟨hs.1, ?_, ?_⟩
        · rw [Finset.mem_insert]; push Not; exact ⟨hpE_ne_sM u hu, hs.2.1⟩
        · rw [Finset.mem_insert]; push Not; exact ⟨fun h => hs.2.1 (h ▸ S.nextFrontier.hp_mem),
            fun h => hs.2.2 (Finset.mem_sdiff.mp h).1⟩
      hqs_ne := fun q u hq hu => S.nextFrontier.hqs_ne q u hq hu
      preSet := Sw }
  have hch_to_F' : ∀ v ∈ S.nextFrontier.charged, v ∈ F'.charged ∪ F'.deferred ∪ F'.preSet := by
    intro v hv
    by_cases hvSw : v ∈ Sw
    · exact Finset.mem_union_right _ hvSw
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hv, hvSw⟩)))
  have hsub_cov : insert pEnd (insert S.qB (insOpt (if leave_s then S.sM else none) (insert S.pB S.nextFrontier.charged))) ⊆
      F'.charged ∪ F'.deferred ∪ F'.preSet := by
    intro v hv
    simp only [Finset.mem_insert, mem_insOpt_iff] at hv
    rcases hv with rfl | rfl | hs | rfl | hc
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_deferred_iff' F' _).mpr (Or.inl rfl)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_deferred_iff' F' _).mpr (Or.inr (Or.inl rfl))))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_deferred_iff' F' _).mpr (Or.inr (Or.inr hs))))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
    · exact hch_to_F' v hc
  have hch_old : ∀ w, w ∈ insert F.pPrev (insert F.qPrev (insOpt F.tPrev (insOpt F.sPrev (insOpt F.rCur F.charged)))) →
      w ∈ F'.charged ∪ F'.deferred ∪ F'.preSet := by
    intro w hw
    have hw_pb : w ∈ extractPbCharged F S.sM leave_s := by
      unfold extractPbCharged
      simp only [Finset.mem_insert, mem_insOpt_iff] at hw ⊢
      rcases hw with rfl | rfl | ht | hs | hr | hc
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl ht))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hs)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr))))
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
        cases leave_s <;> simp [mem_insOpt_iff, hc]
    cases hL : leave_s with
    | false =>
      exact hch_to_F' w (by simpa [RunExtractPbStep.nextFrontier, hL] using hw_pb)
    | true =>
      by_cases hws : w ∈ insOpt S.sM ∅
      · rcases mem_insOpt_iff.mp hws with hs | h0
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            ((mem_deferred_iff' F' w).mpr (Or.inr (Or.inr (by simp [F', RunExtractPbStep.nextFrontier, hL, hs])))))
        · cases h0
      · exact hch_to_F' w (by simpa [RunExtractPbStep.nextFrontier, hL] using Finset.mem_sdiff.mpr ⟨hw_pb, hws⟩)
  refine ⟨F', rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, ?_, ?_, hSw_nb, ?_⟩, ?_⟩
  · rw [C.poly.prev_next, ← hpB_eq]; exact Finset.mem_insert_self _ _
  · intro q hq; cases hq; rw [C.poly.prev_next]; exact ⟨htri_end, hqB_eq⟩
  · intro x hx hne v hv
    have hx1 : x = S.pB ∨ x ∈ F.proc := by
      have hm : x ∈ insert pEnd (insert S.pB F.proc) := hx
      exact Finset.mem_insert.mp ((Finset.mem_insert.mp hm).resolve_left hne)
    rcases hx1 with rfl | hx_old
    · exact hsub_cov (hact_cov S.pB (Or.inr rfl) hv)
    · by_cases hact : runIsActive F x
      · exact hsub_cov (hact_cov x (Or.inl hact) hv)
      · rcases Finset.mem_union.mp (hcov.hcov_inner x hx_old hact hv) with hc | hd
        · exact hch_old v (by simp [mem_insOpt_iff, hc])
        · rcases (mem_runDeferred_iff F v).mp hd with rfl | rfl | ht | hs | hr | hrn
          · exact hch_old _ (by simp [mem_insOpt_iff])
          · exact hch_old _ (by simp [mem_insOpt_iff])
          · exact hch_old _ (by simp [mem_insOpt_iff, ht])
          · exact hch_old _ (by simp [mem_insOpt_iff, hs])
          · exact hch_old _ (by simp [mem_insOpt_iff, hr])
          · exact absurd (Finset.mem_filter.mp hv).2 (hrNext_drop v hrn x hx_old hact)
  · exact SoundPool13.paretoMap_from10
      (fun d hd => SoundDP13.extractRunToFrontier_preSet S pEnd Sw hSw_sub (C.mem_X iEnd) hpE_not_proc hpE_not_ch
        hpE_ne_qB hpE_ne_sM hpE_only_pB hpE_ext hpE_no_sM hd) hP

/-- Pool-lifted clean-run exit to `FrontierCov C F' (C.poly.next (C.poly.next i))` (`Sw = ∅` wrapper)! -/
theorem outer_extractRunToFrontier_cov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    {F : RunFrontier M} {i : Fin C.poly.verts.length} {P : List DP10}
    {M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s : Bool} {end_ext : Nat}
    (hcov : RunFrontierCov C F i) (hP : SoundPool10 F P)
    (S : RunExtractPbStep F M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s)
    (hpB_eq : S.pB = C.poly.v (C.poly.next i))
    (htri_end : isTriEdge M.X C (C.poly.next i))
    (hqB_eq : S.qB = qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i))))
    (hpE_not_proc : C.poly.v (C.poly.next (C.poly.next i)) ∉ S.nextFrontier.proc)
    (hpE_not_ch : C.poly.v (C.poly.next (C.poly.next i)) ∉ S.nextFrontier.charged)
    (hpE_ne_qB : C.poly.v (C.poly.next (C.poly.next i)) ≠ S.qB)
    (hpE_ne_sM : ∀ u, S.nextFrontier.sCur = some u → u ≠ C.poly.v (C.poly.next (C.poly.next i)))
    (hpE_only_pB : ∀ x ∈ S.nextFrontier.proc, dist x (C.poly.v (C.poly.next (C.poly.next i))) = 1 → x = S.pB)
    (hpE_ext : (unitNbs M.X (C.poly.v (C.poly.next (C.poly.next i))) ∩ S.nextFrontier.charged).card ≤ end_ext)
    (hpE_no_sM : ∀ u, S.nextFrontier.sCur = some u → dist (C.poly.v (C.poly.next (C.poly.next i))) u ≠ 1)
    (hrNext_drop : ∀ u, F.rNext = some u → ∀ x ∈ F.proc, ¬ runIsActive F x → dist x u ≠ 1)
    (hact_cov : ∀ x, (runIsActive F x ∨ x = S.pB) →
      unitNbs M.X x ⊆ insert (C.poly.v (C.poly.next (C.poly.next i)))
        (insert S.qB (insOpt (if leave_s then S.sM else none) (insert S.pB S.nextFrontier.charged)))) :
    ∃ F' : Frontier M,
      F'.proc = insert (C.poly.v (C.poly.next (C.poly.next i))) S.nextFrontier.proc ∧
      F'.pCur = C.poly.v (C.poly.next (C.poly.next i)) ∧
      F'.qCur = some S.qB ∧
      F'.sCur = (if leave_s then S.sM else none) ∧
      FrontierCov C F' (C.poly.next (C.poly.next i)) ∧
      SoundPool13 F' (poolExtractRunToFrontier M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s end_ext P) := by
  obtain ⟨F', h1, _, h2, h3, h4, _, hcov', hP'⟩ :=
    outer_extractRunToFrontier_preSet_cov C hcov hP S ∅ (Finset.empty_subset _) (Finset.empty_subset _)
      hpB_eq htri_end hqB_eq hpE_not_proc hpE_not_ch hpE_ne_qB hpE_ne_sM hpE_only_pB
      (by simpa using hpE_ext) hpE_no_sM hrNext_drop hact_cov
  exact ⟨F', h1, h2, h3, h4, hcov', hP'⟩

/-! ## Section 4: Corner Bridges (`Open6Cov`, `MidNtCov`, `mid5`, & `midnt`) -/

/-- Pool-lifted open-left run extraction `RunFrontierCov C F i` → `Open6Cov C F' i` (`L4 ≥ 1`). -/
theorem outer_extractRunToOpen6_cov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    {F : RunFrontier M} {i : Fin C.poly.verts.length} {P : List DP10}
    {L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex : Bool}
    (hcov : RunFrontierCov C F i) (hP : SoundPool10 F P)
    (sM : Option Plane)
    (hs_eq : F.sPrev.isSome = (L4_ge_2 && has_R_km2 && !t_km2_ex))
    (hr_eq : F.rCur.isSome = (has_L_km1 && !t_km2_ex))
    (ht_eq : F.tPrev.isSome = t_km2_ex)
    (hsM_eq : sM.isSome = has_R_km1)
    (hsM_spec : ∀ u, sM = some u →
      u ∈ M.X ∧ u ∉ F.proc ∧
      (∀ x ∈ F.proc, dist x u = 1 → x = F.qPrev ∨ F.tPrev = some x ∨ u ∈ F.charged))
    (hrNext_drop : ∀ u, F.rNext = some u → ∀ x ∈ F.proc, ¬ runIsActive F x → dist x u ≠ 1)
    (htPrev_cov : ∀ t, F.tPrev = some t →
      unitNbs M.X t ⊆ insert F.pPrev (insert F.qPrev (insOpt sM (insOpt F.tPrev (insOpt F.sPrev (insOpt F.rCur F.charged)))))) :
    ∃ F' : Open6Frontier M false,
      F'.proc = F.proc ∧ F'.pM = F.pPrev ∧ F'.qM = some F.qPrev ∧ F'.sM = sM ∧
      Open6Cov C F' i ∧
      SoundPool6 F' (poolExtractRunToOpen6 L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex P) := by
  classical
  let F' : Open6Frontier M false :=
    { proc := F.proc
      hproc_sub := F.hproc_sub
      charged := insOpt F.tPrev (insOpt F.sPrev (insOpt F.rCur F.charged)) \ insOpt sM ∅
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
      sM := sM
      hsM_spec := fun u hu => by
        have hs := hsM_spec u hu
        exact ⟨hs.1, hs.2.1, fun h => (Finset.mem_sdiff.mp h).2 (by simp [insOpt, hu]),
          fun q hq => by cases hq; exact fun h => hs.2.1 (h ▸ F.hq_mem)⟩ }
  have hpPrev2_not_sM : C.poly.v (C.poly.prev i) ∉ insOpt sM ∅ := by
    intro h; rcases mem_insOpt_iff.mp h with hs | h0
    · exact (hsM_spec _ hs).2.1 hcov.hpPrev2_proc
    · cases h0
  have hmem_next : ∀ w, w ∈ insOpt F.tPrev (insOpt F.sPrev (insOpt F.rCur F.charged)) →
      w ∈ F'.charged ∪ open6Deferred F' := by
    intro w hw
    by_cases hws : w ∈ insOpt sM ∅
    · rcases mem_insOpt_iff.mp hws with hs | h0
      · exact Finset.mem_union_right _ ((mem_open6Deferred_iff F' w).mpr (Or.inr (Or.inr hs)))
      · cases h0
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hw, hws⟩)
  refine ⟨F', rfl, rfl, rfl, rfl, ⟨hcov.hpPrev, Finset.mem_sdiff.mpr ⟨by simp [mem_insOpt_iff, hcov.hpPrev2_ch], hpPrev2_not_sM⟩, ?_⟩, ?_⟩
  · intro x hx hxp hxq v hv
    by_cases ht : F.tPrev = some x
    · have hv1 := htPrev_cov x ht hv
      simp only [Finset.mem_insert, mem_insOpt_iff] at hv1
      rcases hv1 with rfl | rfl | hs | ht' | hs' | hr' | hc'
      · exact Finset.mem_union_right _ ((mem_open6Deferred_iff F' _).mpr (Or.inl rfl))
      · exact Finset.mem_union_right _ ((mem_open6Deferred_iff F' _).mpr (Or.inr (Or.inl rfl)))
      · exact Finset.mem_union_right _ ((mem_open6Deferred_iff F' _).mpr (Or.inr (Or.inr hs)))
      · exact hmem_next v (by simp [mem_insOpt_iff, ht'])
      · exact hmem_next v (by simp [mem_insOpt_iff, hs'])
      · exact hmem_next v (by simp [mem_insOpt_iff, hr'])
      · exact hmem_next v (by simp [mem_insOpt_iff, hc'])
    · have hnotAct : ¬ runIsActive F x := by
        rintro (rfl | rfl | ht')
        · exact hxp rfl
        · exact hxq rfl
        · exact ht ht'
      rcases Finset.mem_union.mp (hcov.hcov_inner x hx hnotAct hv) with hc | hd
      · exact hmem_next v (by simp [mem_insOpt_iff, hc])
      · rcases (mem_runDeferred_iff F v).mp hd with rfl | rfl | ht' | hs' | hr' | hrn
        · exact Finset.mem_union_right _ ((mem_open6Deferred_iff F' _).mpr (Or.inl rfl))
        · exact Finset.mem_union_right _ ((mem_open6Deferred_iff F' _).mpr (Or.inr (Or.inl rfl)))
        · exact hmem_next v (by simp [mem_insOpt_iff, ht'])
        · exact hmem_next v (by simp [mem_insOpt_iff, hs'])
        · exact hmem_next v (by simp [mem_insOpt_iff, hr'])
        · exact absurd (Finset.mem_filter.mp hv).2 (hrNext_drop v hrn x hx hnotAct)
  · exact SoundPool6.paretoMap_from10
      (fun d hd => SoundDP6.extractRunToOpen6 sM hs_eq hr_eq ht_eq hsM_eq hsM_spec hd) hP

/-- Pool-lifted `L4 = 0` entry from `FrontierCov C F i` into `Open6Cov C F' i` (`mnti_v10`). -/
theorem outer_frontierToOpen6L0_cov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    {F : Frontier M} {i : Fin C.poly.verts.length} {P : List DP13}
    (hcov : FrontierCov C F i) (hP : SoundPool13 F P)
    (hpre_empty : F.preSet = ∅)
    (qa_in : Bool) (hqa : F.qCur.isSome = qa_in) :
    ∃ F' : Open6Frontier M true,
      F'.proc = F.proc ∧ F'.pM = F.pCur ∧ F'.qM = F.qCur ∧ F'.sM = none ∧
      Open6Cov C F' i ∧
      SoundPool6 F' (poolFrontierToOpen6L0 qa_in P) := by
  classical
  let F' : Open6Frontier M true :=
    { proc := F.proc
      hproc_sub := F.hproc_sub
      charged := match F.sCur with | some u => insert u F.charged | none => F.charged
      hcharged_sub := by
        cases hs : F.sCur with
        | none => exact F.hcharged_sub
        | some u => exact Finset.insert_subset (F.hs_sub u hs).1 F.hcharged_sub
      pM := F.pCur
      hpM_mem := F.hp_mem
      hpM_not_ch := by
        cases hs : F.sCur with
        | none => exact F.hp_not_ch
        | some u => rw [Finset.mem_insert]; push Not; exact ⟨fun h => (F.hs_sub u hs).2.1 (h ▸ F.hp_mem), F.hp_not_ch⟩
      qM := F.qCur
      hqM_spec := fun q hq => by
        refine ⟨(F.hq_sub q hq).1, ?_, fun h => (F.hq_sub q hq).2.1 (h ▸ F.hp_mem), (F.hq_sub q hq).2.1⟩
        cases hs : F.sCur with
        | none => exact (F.hq_sub q hq).2.2
        | some u => rw [Finset.mem_insert]; push Not; exact ⟨F.hqs_ne q u hq hs, (F.hq_sub q hq).2.2⟩
      sM := none
      hsM_spec := fun _ h => by cases h }
  refine ⟨F', rfl, rfl, rfl, rfl, ⟨hcov.hpCur, ?_, ?_⟩,
    SoundPool6.paretoMap_from13 (fun d hd => SoundDP6.frontierToOpen6L0 qa_in hqa hd) hP⟩
  · show C.poly.v (C.poly.prev i) ∈ match F.sCur with | some u => insert u F.charged | none => F.charged
    cases F.sCur with
    | none => exact hcov.hpPrev_ch
    | some _ => exact Finset.mem_insert_of_mem hcov.hpPrev_ch
  · intro x hx hxp _ v hv
    rcases Finset.mem_union.mp (hcov.hcov_inner x hx hxp hv) with hcd | hpre
    · rcases Finset.mem_union.mp hcd with hc | hd
      · exact Finset.mem_union_left _ (by dsimp only [F']; cases F.sCur with | none => exact hc | some _ => exact Finset.mem_insert_of_mem hc)
      · rcases (mem_deferred_iff' F v).mp hd with rfl | hq | hs
        · exact Finset.mem_union_right _ ((mem_open6Deferred_iff F' _).mpr (Or.inl rfl))
        · exact Finset.mem_union_right _ ((mem_open6Deferred_iff F' _).mpr (Or.inr (Or.inl hq)))
        · exact Finset.mem_union_left _ (by simp [F', hs])
    · rw [hpre_empty] at hpre; cases hpre

/-- Pool-lifted `mid5` corner bridge `Open6Cov C F i` → `RunFrontierCov C S.nextFrontier (C.poly.next i)`! -/
theorem outer_bridgeMid5ToRun_cov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    {F : Open6Frontier M false} {i : Fin C.poly.verts.length} {P : List DP6}
    {has_sL has_rR adj_L adj_R s_adj r_adj : Bool} {ext_u5 qR1_ext : Nat}
    (hcov : Open6Cov C F i) (hP : SoundPool6 F P)
    (S : Mid5CornerStep F has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext)
    (hpC_eq : S.pC = C.poly.v (C.poly.next i))
    (hclose_cov : ∀ x, (x = F.pM ∨ x = S.qM_val ∨ x = S.u5) →
      unitNbs M.X x ⊆ S.nextFrontier.charged ∪ runDeferred S.nextFrontier) :
    RunFrontierCov C S.nextFrontier (C.poly.next i) ∧
    SoundPool10 S.nextFrontier
      (poolBridgeMid5ToRun has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext P) := by
  classical
  have hpM_not_r1 : F.pM ∉ insOpt S.r1 ∅ := by
    intro h; rcases mem_insOpt_iff.mp h with hr | h0
    · exact (S.hr1_spec _ hr).2.1 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem F.hpM_mem)))
    · cases h0
  have hmem_next : ∀ w, w ∈ insert S.u5 (insert F.pM (insert S.qM_val (insOpt F.sM F.charged))) →
      w ∈ S.nextFrontier.charged ∪ runDeferred S.nextFrontier := by
    intro w hw
    by_cases hwr : w ∈ insOpt S.r1 ∅
    · rcases mem_insOpt_iff.mp hwr with hr | h0
      · exact Finset.mem_union_right _ ((mem_runDeferred_iff S.nextFrontier w).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr))))))
      · cases h0
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hw, hwr⟩)
  refine ⟨⟨hpC_eq, ?_, ?_, ?_⟩, SoundPool10.paretoMap_from6 (fun d hd => SoundDP10.bridgeMid5ToRun S hd) hP⟩
  · rw [C.poly.prev_next, ← hcov.hpM]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem F.hpM_mem))
  · rw [C.poly.prev_next, ← hcov.hpM]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hpM_not_r1⟩
  · intro x hx hnotAct v hv
    have hx1 : x = S.u5 ∨ x ∈ F.proc := by
      have hm : x ∈ insert S.pC (insert S.qC (insert S.u5 F.proc)) := hx
      simp only [Finset.mem_insert] at hm
      rcases hm with rfl | rfl | h
      · exact absurd (Or.inl rfl) hnotAct
      · exact absurd (Or.inr (Or.inl rfl)) hnotAct
      · exact h
    rcases hx1 with rfl | hx_old
    · exact hclose_cov S.u5 (Or.inr (Or.inr rfl)) hv
    · by_cases hxp : x = F.pM
      · exact hclose_cov x (Or.inl hxp) hv
      · by_cases hxq : x = S.qM_val
        · exact hclose_cov x (Or.inr (Or.inl hxq)) hv
        · have hxqM : F.qM ≠ some x := by rw [S.hqM_eq]; exact fun h => hxq (Option.some.inj h).symm
          rcases Finset.mem_union.mp (hcov.hcov_inner x hx_old hxp hxqM hv) with hc | hd
          · exact hmem_next v (by simp [mem_insOpt_iff, hc])
          · rcases (mem_open6Deferred_iff F v).mp hd with rfl | hq | hs
            · exact hmem_next _ (by simp)
            · have hvq : v = S.qM_val := Option.some.inj (hq.symm.trans S.hqM_eq)
              exact hmem_next v (by simp [hvq])
            · exact hmem_next v (by simp [mem_insOpt_iff, hs])

/-- Pool-lifted `midnt` Phase A (`Open6Cov C F i` → `MidNtCov C S.nextFrontier (C.poly.next i)`). -/
theorem outer_bridgeMidNtStepA_cov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    {L4_is_zero : Bool} {F : Open6Frontier M L4_is_zero} {i : Fin C.poly.verts.length} {P : List DP6}
    {has_sL aqL sa : Bool} {ext_wa : Nat}
    (hcov : Open6Cov C F i) (hP : SoundPool6 F P)
    (S : MidNtStepA F has_sL aqL sa ext_wa)
    (hpA_eq : S.pA = C.poly.v (C.poly.next i))
    (hclose_cov : ∀ x, (x = F.pM ∨ F.qM = some x) →
      unitNbs M.X x ⊆ insert S.pA (insert S.wA S.nextFrontier.charged)) :
    MidNtCov C S.nextFrontier (C.poly.next i) ∧
    SoundPoolMidNt S.nextFrontier (poolBridgeMidNtStepA L4_is_zero has_sL aqL sa ext_wa P) := by
  classical
  refine ⟨⟨hpA_eq, ?_, ?_⟩, SoundPoolMidNt.paretoMap_from6 (fun d hd => SoundDPMidNt.stepA S hd) hP⟩
  · rw [C.poly.prev_next, ← hcov.hpM]
    exact Finset.mem_insert_self _ _
  · intro x hx hxpA hxwA v hv
    have hx_old : x ∈ F.proc := by
      have hm : x ∈ insert S.pA (insert S.wA F.proc) := hx
      simp only [Finset.mem_insert] at hm
      rcases hm with rfl | rfl | h
      · exact absurd rfl hxpA
      · exact absurd rfl hxwA
      · exact h
    by_cases hxp : x = F.pM
    · exact hclose_cov x (Or.inl hxp) hv
    · by_cases hxq : F.qM = some x
      · exact hclose_cov x (Or.inr hxq) hv
      · rcases Finset.mem_union.mp (hcov.hcov_inner x hx_old hxp hxq hv) with hc | hd
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by simp [MidNtStepA.nextFrontier, mem_insOpt_iff, hc]))
        · rcases (mem_open6Deferred_iff F v).mp hd with rfl | hq | hs
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by simp [MidNtStepA.nextFrontier]))
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by simp [MidNtStepA.nextFrontier, mem_insOpt_iff, hq]))
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by simp [MidNtStepA.nextFrontier, mem_insOpt_iff, hs]))

/-- Pool-lifted `midnt` Phase B (`R4 ≥ 1`: `MidNtCov C F i` → `RunFrontierCov C S.nextFrontier (C.poly.next i)`). -/
theorem outer_bridgeMidNtToRun_cov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    {F : MidNtFrontier M} {i : Fin C.poly.verts.length} {P : List DPMidNt}
    {has_rR aw aqR ra : Bool} {ext_wb qR1_ext : Nat}
    (hcov : MidNtCov C F i) (hP : SoundPoolMidNt F P)
    (S : MidNtToRunStep F has_rR aw aqR ra ext_wb qR1_ext)
    (hpB_eq : S.pB = C.poly.v (C.poly.next i))
    (hclose_cov : ∀ x, (x = F.pA ∨ x = F.wA ∨ x = S.wB) →
      unitNbs M.X x ⊆ S.nextFrontier.charged ∪ runDeferred S.nextFrontier) :
    RunFrontierCov C S.nextFrontier (C.poly.next i) ∧
    SoundPool10 S.nextFrontier (poolBridgeMidNtToRun has_rR aw aqR ra ext_wb qR1_ext P) := by
  classical
  have hpA_not_r1 : F.pA ∉ insOpt S.r1 ∅ := by
    intro h; rcases mem_insOpt_iff.mp h with hr | h0
    · exact (S.hr1_spec _ hr).2.1 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem F.hpA_mem)))
    · cases h0
  have hmem_next : ∀ w, w ∈ insert S.wB (insert F.pA (insert F.wA F.charged)) →
      w ∈ S.nextFrontier.charged ∪ runDeferred S.nextFrontier := by
    intro w hw
    by_cases hwr : w ∈ insOpt S.r1 ∅
    · rcases mem_insOpt_iff.mp hwr with hr | h0
      · exact Finset.mem_union_right _ ((mem_runDeferred_iff S.nextFrontier w).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr))))))
      · cases h0
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hw, hwr⟩)
  refine ⟨⟨hpB_eq, ?_, ?_, ?_⟩, SoundPool10.paretoMap_fromMidNt (fun d hd => SoundDP10.bridgeMidNtToRun S hd) hP⟩
  · rw [C.poly.prev_next, ← hcov.hpA]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem F.hpA_mem))
  · rw [C.poly.prev_next, ← hcov.hpA]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hpA_not_r1⟩
  · intro x hx hnotAct v hv
    have hx1 : x = S.wB ∨ x ∈ F.proc := by
      have hm : x ∈ insert S.pB (insert S.qB (insert S.wB F.proc)) := hx
      simp only [Finset.mem_insert] at hm
      rcases hm with rfl | rfl | h
      · exact absurd (Or.inl rfl) hnotAct
      · exact absurd (Or.inr (Or.inl rfl)) hnotAct
      · exact h
    rcases hx1 with rfl | hx_old
    · exact hclose_cov S.wB (Or.inr (Or.inr rfl)) hv
    · by_cases hxp : x = F.pA
      · exact hclose_cov x (Or.inl hxp) hv
      · by_cases hxw : x = F.wA
        · exact hclose_cov x (Or.inr (Or.inl hxw)) hv
        · exact hmem_next v (Finset.mem_insert_of_mem (hcov.hcov_inner x hx_old hxp hxw hv))

/-- Pool-lifted `midnt` Phase B (`R4 = 0`: `MidNtCov C F i` → `FrontierCov C S.nextFrontier (C.poly.next (C.poly.next i))`). -/
theorem outer_bridgeMidNtToR0_cov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    {F : MidNtFrontier M} {i : Fin C.poly.verts.length} {P : List DPMidNt}
    {aw aqR : Bool} {ext_wb : Nat}
    (hcov : MidNtCov C F i) (hP : SoundPoolMidNt F P)
    (S : MidNtToR0Step F aw aqR ext_wb)
    (hpB_eq : S.pB = C.poly.v (C.poly.next i))
    (hpD_eq : S.pD = C.poly.v (C.poly.next (C.poly.next i)))
    (htri_end : isTriEdge M.X C (C.poly.next i))
    (hqB_eq : S.qB = qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i))))
    (hclose_cov : ∀ x, (x = F.pA ∨ x = F.wA ∨ x = S.pB ∨ x = S.wB) →
      unitNbs M.X x ⊆ S.nextFrontier.charged ∪ S.nextFrontier.deferred) :
    FrontierCov C S.nextFrontier (C.poly.next (C.poly.next i)) ∧
    SoundPool13 S.nextFrontier (poolBridgeMidNtToR0 aw aqR ext_wb P) := by
  classical
  refine ⟨⟨hpD_eq, ?_, ?_, Finset.empty_subset _, ?_⟩, SoundPool13.paretoMap_fromMidNt (fun d hd => SoundDP13.bridgeMidNtToR0 S hd) hP⟩
  · rw [C.poly.prev_next, ← hpB_eq]
    exact Finset.mem_insert_self _ _
  · intro q hq; cases hq; rw [C.poly.prev_next]; exact ⟨htri_end, hqB_eq⟩
  · intro x hx hne v hv
    refine Finset.mem_union_left _ ?_
    have hx1 : x = S.pB ∨ x = S.wB ∨ x ∈ F.proc := by
      have hm : x ∈ insert S.pD (insert S.pB (insert S.wB F.proc)) := hx
      simp only [Finset.mem_insert] at hm
      rcases hm with rfl | h
      · exact absurd rfl hne
      · exact h
    rcases hx1 with rfl | rfl | hx_old
    · exact hclose_cov S.pB (Or.inr (Or.inr (Or.inl rfl))) hv
    · exact hclose_cov S.wB (Or.inr (Or.inr (Or.inr rfl))) hv
    · by_cases hxp : x = F.pA
      · exact hclose_cov x (Or.inl hxp) hv
      · by_cases hxw : x = F.wA
        · exact hclose_cov x (Or.inr (Or.inl hxw)) hv
        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (hcov.hcov_inner x hx_old hxp hxw hv)))

end Erdos1066.Lower19_72.OuterRunBridge
