module

public import Erdos1066.Lower19_72_OuterStripClass

@[expose] public section

/-!
# Concrete Degree-4 Clean-Run Entry/Exit & `R4 = 0` `midnt` Builders (`19 / 72`)

Zero-`sorry`, zero-`native_decide` outer-boundary step constructors completing the concrete
`OuterColSteps` suite across ALL remaining `DPEval` transitions:
1. **`outer_initRunFromFrontier_deg4_cov`:** constructs `RunInitStep` from `deg4_tri_tri_unitNbs`
   at `p1 = v (next i)` and fires `outer_initRunFromFrontier_cov`.
2. **`outer_initRunFromM1_deg4_cov`:** constructs `M1RunInitStep` from `deg4_tri_tri_unitNbs` at
   `p1 = v (next i)` and fires `outer_initRunFromM1_cov`.
3. **`outer_extractRunToFrontier_deg4_cov`:** constructs `RunExtractPbStep` from
   `deg4_tri_tri_unitNbs` at `pB = v (next i)` and fires `outer_extractRunToFrontier_cov`.
4. **`outer_bridgeMidNtToR0_deg4_cov`:** constructs `MidNtToR0Step` from
   `deg4_tri_right_exists_unique_w` at `pB = v (next i)` and fires `outer_bridgeMidNtToR0_cov`.
-/

namespace Erdos1066.Lower19_72.OuterRunBuilders

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPRun (DP10 RunFrontier insOpt)
open Erdos1066.Lower19_72.DPM1
open Erdos1066.Lower19_72.DPBridge
open Erdos1066.Lower19_72.DPCorner
open Erdos1066.Lower19_72.DPRuleCheck hiding poolCloseS13
open Erdos1066.Lower19_72.DPEval
open Erdos1066.Lower19_72.OuterDecomp
open Erdos1066.Lower19_72.OuterChordBridge
open Erdos1066.Lower19_72.OuterStepBridge
open Erdos1066.Lower19_72.OuterRunBridge
open Erdos1066.Lower19_72.OuterColSteps

private lemma mem_insOpt_iff {o : Option Plane} {s : Finset Plane} {x : Plane} :
    x ∈ insOpt o s ↔ o = some x ∨ x ∈ s := by
  classical
  cases o with
  | none => simp [insOpt]
  | some v => simp [insOpt, eq_comm]

/-! ## Section 1: Concrete Clean-Run Entry from `FrontierCov` (`outer_initRunFromFrontier_deg4_cov`) -/

/-- **Degree-4 Clean-Run Entry from `FrontierCov` (`outer_initRunFromFrontier_deg4_cov`):**
Constructs `RunInitStep` directly on `C : OuterBoundary M.X` at a degree-4 tri-tri vertex
`p1 = v (next i)` (`qNew = qInt (v i) p1`, `q1 = qInt p1 (v (next (next i)))`), automatically
discharging `hp1_only_p` and `hp1_ext` from `deg4_tri_tri_unitNbs`! -/
theorem outer_initRunFromFrontier_deg4_cov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    {F : Frontier M} {i : Fin C.poly.verts.length} {P : List DP13}
    {prev_q_alive merge_here has_L1 : Bool} {q_ext1 : Nat}
    (hcov : FrontierCov C F i) (hP : SoundPool13 F P)
    (hdeg1 : (unitNbs M.X (C.poly.v (C.poly.next i))).card = 4)
    (htri0 : isTriEdge M.X C i)
    (htri1 : isTriEdge M.X C (C.poly.next i))
    (hprevq : F.qCur.isSome = prev_q_alive)
    (hmerge_eq : merge_here = true → F.qCur = some (qInt (C.poly.v i) (C.poly.v (C.poly.next i))))
    (r1 : Option Plane)
    (hr1_eq : r1.isSome = has_L1)
    (hr1_merge_s : has_L1 = true → ∀ u, F.sCur = some u → r1 = some u)
    (hp1_fresh : C.poly.v (C.poly.next i) ∉ F.proc ∧ C.poly.v (C.poly.next i) ∉ F.charged ∧
      (∀ q, F.qCur = some q → q ≠ C.poly.v (C.poly.next i)) ∧
      (∀ u, F.sCur = some u → u ≠ C.poly.v (C.poly.next i)))
    (hp2_fresh : C.poly.v (C.poly.next (C.poly.next i)) ∉ F.proc ∧
      C.poly.v (C.poly.next (C.poly.next i)) ∉ F.charged)
    (hqNew_fresh : qInt (C.poly.v i) (C.poly.v (C.poly.next i)) ∉ F.proc ∧
      qInt (C.poly.v i) (C.poly.v (C.poly.next i)) ∉ F.charged)
    (hq1_fresh :
      let q1 := qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i)))
      q1 ∉ F.proc ∧ q1 ∉ F.charged ∧
      q1 ≠ qInt (C.poly.v i) (C.poly.v (C.poly.next i)) ∧
      (∀ q, F.qCur = some q → q ≠ q1) ∧
      (∀ u, F.sCur = some u → u ≠ q1))
    (hq1_no_proc : ∀ x ∈ F.proc,
      dist x (qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i)))) ≠ 1)
    (hq1_ext : (unitNbs M.X (qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i)))) ∩ (F.charged \ insOpt r1 ∅)).card ≤ q_ext1)
    (hqOld_not_p1q1 : merge_here = false → ∀ q, F.qCur = some q →
      dist (C.poly.v (C.poly.next i)) q ≠ 1 ∧
      dist (qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i)))) q ≠ 1)
    (hsCur_not_p1q1 : has_L1 = false → ∀ u, F.sCur = some u →
      dist (C.poly.v (C.poly.next i)) u ≠ 1 ∧
      dist (qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i)))) u ≠ 1)
    (hqNew_nbs : merge_here = false → ∀ x ∈ F.proc,
      dist x (qInt (C.poly.v i) (C.poly.v (C.poly.next i))) = 1 → x = F.pCur)
    (hr1_spec : ∀ r, r1 = some r →
      let p1 := C.poly.v (C.poly.next i)
      let q1 := qInt p1 (C.poly.v (C.poly.next (C.poly.next i)))
      r ∈ M.X ∧ r ∉ insert p1 (insert q1 F.proc) ∧
      ∀ x ∈ insert p1 (insert q1 F.proc), dist x r = 1 → x = q1 ∨ (x ∈ F.proc ∧ (F.sCur = some r ∨ r ∈ F.charged)))
    (hpCur_cov :
      let p1 := C.poly.v (C.poly.next i)
      let qNew := qInt (C.poly.v i) p1
      let q1 := qInt p1 (C.poly.v (C.poly.next (C.poly.next i)))
      unitNbs M.X F.pCur ⊆ initStep1Charged F qNew merge_here has_L1 ∪
        insert p1 (insert q1 (insOpt r1 ∅))) :
    ∃ S : RunInitStep F prev_q_alive merge_here has_L1 q_ext1,
      S.p1 = C.poly.v (C.poly.next i) ∧
      S.q1 = qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i))) ∧
      S.qNew = qInt (C.poly.v i) (C.poly.v (C.poly.next i)) ∧
      S.r1 = r1 ∧
      RunFrontierCov C S.nextFrontier (C.poly.next i) ∧
      SoundPool10 S.nextFrontier (poolInitRunFromFrontier prev_q_alive merge_here has_L1 q_ext1 P) := by
  classical
  let i1 := C.poly.next i
  let p1 := C.poly.v i1
  let p2 := C.poly.v (C.poly.next i1)
  let qNew := qInt (C.poly.v i) p1
  let q1 := qInt p1 p2
  have hprev1 : C.poly.prev i1 = i := C.poly.prev_next i
  have htri0' : isTriEdge M.X C (C.poly.prev i1) := by rwa [hprev1]
  have hd4 := deg4_tri_tri_unitNbs C i1 hdeg1 htri0' htri1
  have hp1_ne_qNew : p1 ≠ qNew := by
    have h2 := (qInt_dists (C.edge_dist_one i)).2
    intro h; change C.poly.v (C.poly.next i) = qInt (C.poly.v i) (C.poly.v (C.poly.next i)) at h
    rw [← h, dist_self] at h2; norm_num at h2
  have hq1_ne_p1 : q1 ≠ p1 := hd4.2.2.2.2.2.1
  have hp1_only_p : ∀ x ∈ F.proc, dist x p1 = 1 → x = F.pCur := by
    intro x hx hdx
    have h := deg4_tri_tri_nbs_proc C i1 hdeg1 htri0' htri1 F.hproc_sub hp2_fresh.1 hq1_fresh.1 x hx hdx
    rw [hprev1] at h
    rcases h with rfl | hq
    · exact hcov.hpCur.symm
    · exact absurd hx (hq.symm ▸ hqNew_fresh.1)
  have hp1_ext0 : unitNbs M.X p1 ∩ F.charged = ∅ := by
    apply deg4_tri_tri_inter_charged_empty C i1 hdeg1 htri0' htri1
    · rw [hprev1, ← hcov.hpCur]; exact F.hp_not_ch
    · exact hp2_fresh.2
    · rw [hprev1]; exact hqNew_fresh.2
    · exact hq1_fresh.2.1
  have hp1_ext : unitNbs M.X p1 ∩ (F.charged \ insOpt r1 ∅) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv; obtain ⟨hnb, hsd⟩ := Finset.mem_inter.mp hv
    have hm : v ∈ unitNbs M.X p1 ∩ F.charged := Finset.mem_inter.mpr ⟨hnb, (Finset.mem_sdiff.mp hsd).1⟩
    rw [hp1_ext0] at hm; cases hm
  let S : RunInitStep F prev_q_alive merge_here has_L1 q_ext1 :=
    { p1 := p1
      q1 := q1
      qNew := qNew
      r1 := r1
      hprevq := hprevq
      hmerge_eq := hmerge_eq
      hr1_eq := hr1_eq
      hr1_merge_s := hr1_merge_s
      hp1_X := C.mem_X i1
      hq1_X := htri1
      hqNew_X := htri0
      hp1_fresh := ⟨hp1_fresh.1, hp1_fresh.2.1, hp1_ne_qNew, hp1_fresh.2.2.1, hp1_fresh.2.2.2⟩
      hq1_fresh := ⟨hq1_fresh.1, hq1_fresh.2.1, hq1_ne_p1, hq1_fresh.2.2.1, hq1_fresh.2.2.2.1, hq1_fresh.2.2.2.2⟩
      hp1_only_p := hp1_only_p
      hq1_no_proc := hq1_no_proc
      hp1_ext := hp1_ext
      hq1_ext := hq1_ext
      hqOld_not_p1q1 := hqOld_not_p1q1
      hsCur_not_p1q1 := hsCur_not_p1q1
      hqNew_nbs := hqNew_nbs
      hr1_spec := hr1_spec }
  have ⟨hcov', hP'⟩ := outer_initRunFromFrontier_cov C hcov hP S rfl hmerge_eq (by
    intro v hv
    rcases Finset.mem_union.mp (hpCur_cov hv) with hc | hd
    · by_cases hvr : v ∈ insOpt r1 ∅
      · rcases mem_insOpt_iff.mp hvr with hr | h0
        · exact Finset.mem_union_right _ (by simp [RunInitStep.nextFrontier, runDeferred, S, mem_insOpt_iff, hr])
        · cases h0
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hc, hvr⟩)
    · exact Finset.mem_union_right _ (by simpa [RunInitStep.nextFrontier, runDeferred, S, insOpt] using hd))
  exact ⟨S, rfl, rfl, rfl, rfl, hcov', hP'⟩

/-! ## Section 2: Concrete Clean-Run Entry from `M1OutCov` (`outer_initRunFromM1_deg4_cov`) -/

/-- **Degree-4 Clean-Run Entry from `M1OutCov` (`outer_initRunFromM1_deg4_cov`):**
Constructs `M1RunInitStep` directly on `C : OuterBoundary M.X` at a degree-4 tri-tri vertex
`p1 = v (next i)` (`qB = qInt (v i) p1`, `q1 = qInt p1 (v (next (next i)))`), automatically
discharging `hp1_only_p` and `hp1_ext` from `deg4_tri_tri_unitNbs`! -/
theorem outer_initRunFromM1_deg4_cov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    {F : M1OutFrontier M} {i : Fin C.poly.verts.length} {P : List DP14}
    {in_m1_sel has_L1 st1_is_2 : Bool} {q_ext1 qb_ext : Nat}
    (hcov : M1OutCov C F i) (hP : SoundPoolM1Out F P)
    (hdeg1 : (unitNbs M.X (C.poly.v (C.poly.next i))).card = 4)
    (htri0 : isTriEdge M.X C i)
    (htri1 : isTriEdge M.X C (C.poly.next i))
    (r1 : Option Plane)
    (hr1_eq : r1.isSome = has_L1)
    (hp1_fresh : C.poly.v (C.poly.next i) ∉ F.proc ∧ C.poly.v (C.poly.next i) ∉ F.charged ∧
      (∀ q, F.qLeft = some q → q ≠ C.poly.v (C.poly.next i)))
    (hp2_fresh : C.poly.v (C.poly.next (C.poly.next i)) ∉ F.proc ∧
      C.poly.v (C.poly.next (C.poly.next i)) ∉ F.charged)
    (hqB_fresh : qInt (C.poly.v i) (C.poly.v (C.poly.next i)) ∉ F.proc ∧
      qInt (C.poly.v i) (C.poly.v (C.poly.next i)) ∉ F.charged ∧
      (∀ q, F.qLeft = some q → q ≠ qInt (C.poly.v i) (C.poly.v (C.poly.next i))))
    (hq1_fresh :
      let q1 := qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i)))
      q1 ∉ F.proc ∧ q1 ∉ F.charged ∧
      q1 ≠ qInt (C.poly.v i) (C.poly.v (C.poly.next i)) ∧
      (∀ q, F.qLeft = some q → q ≠ q1))
    (hp1_no_qL : ∀ q, F.qLeft = some q → dist (C.poly.v (C.poly.next i)) q ≠ 1)
    (hq1_no_proc : ∀ x ∈ F.proc,
      dist x (qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i)))) ≠ 1)
    (hq1_ext : (unitNbs M.X (qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i)))) ∩ (F.charged \ insOpt r1 ∅)).card ≤ q_ext1)
    (hq1_no_qL : ∀ q, F.qLeft = some q →
      dist (qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i)))) q ≠ 1)
    (hqB_only_proc : ∀ x ∈ F.proc,
      dist x (qInt (C.poly.v i) (C.poly.v (C.poly.next i))) = 1 → x = F.pCur ∨ F.qLeft = some x)
    (hqB_ext : in_m1_sel = true →
      (unitNbs M.X (qInt (C.poly.v i) (C.poly.v (C.poly.next i))) ∩ (F.charged \ insOpt r1 ∅)).card ≤ qb_ext)
    (hr1_spec : ∀ r, r1 = some r →
      let p1 := C.poly.v (C.poly.next i)
      let qB := qInt (C.poly.v i) p1
      let q1 := qInt p1 (C.poly.v (C.poly.next (C.poly.next i)))
      r ∈ M.X ∧ r ∉ insert p1 (insert q1 (insert qB F.proc)) ∧
      (∀ x ∈ insert p1 (insert q1 F.proc), dist x r = 1 → x = q1 ∨ (x ∈ F.proc ∧ r ∈ F.charged)) ∧
      (dist qB r = 1 → st1_is_2 = true))
    (hpCur_cov :
      let p1 := C.poly.v (C.poly.next i)
      let qB := qInt (C.poly.v i) p1
      let q1 := qInt p1 (C.poly.v (C.poly.next (C.poly.next i)))
      unitNbs M.X F.pCur ⊆ insert qB (insert F.pCur (insOpt F.qLeft F.charged)) ∪
        insert p1 (insert q1 (insOpt r1 ∅)))
    (hqB_cov :
      let p1 := C.poly.v (C.poly.next i)
      let qB := qInt (C.poly.v i) p1
      let q1 := qInt p1 (C.poly.v (C.poly.next (C.poly.next i)))
      unitNbs M.X qB ⊆ insert qB (insert F.pCur (insOpt F.qLeft F.charged)) ∪
        insert p1 (insert q1 (insOpt r1 ∅))) :
    ∃ S : M1RunInitStep F in_m1_sel has_L1 st1_is_2 q_ext1 qb_ext,
      S.p1 = C.poly.v (C.poly.next i) ∧
      S.q1 = qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i))) ∧
      S.qB = qInt (C.poly.v i) (C.poly.v (C.poly.next i)) ∧
      S.r1 = r1 ∧
      RunFrontierCov C S.nextFrontier (C.poly.next i) ∧
      SoundPool10 S.nextFrontier (poolInitRunFromM1 in_m1_sel has_L1 st1_is_2 q_ext1 qb_ext P) := by
  classical
  let i1 := C.poly.next i
  let p1 := C.poly.v i1
  let p2 := C.poly.v (C.poly.next i1)
  let qB := qInt (C.poly.v i) p1
  let q1 := qInt p1 p2
  have hprev1 : C.poly.prev i1 = i := C.poly.prev_next i
  have htri0' : isTriEdge M.X C (C.poly.prev i1) := by rwa [hprev1]
  have hd4 := deg4_tri_tri_unitNbs C i1 hdeg1 htri0' htri1
  have hp1_ne_qB : p1 ≠ qB := by
    have h2 := (qInt_dists (C.edge_dist_one i)).2
    intro h; change C.poly.v (C.poly.next i) = qInt (C.poly.v i) (C.poly.v (C.poly.next i)) at h
    rw [← h, dist_self] at h2; norm_num at h2
  have hq1_ne_p1 : q1 ≠ p1 := hd4.2.2.2.2.2.1
  have hp1_only_p : ∀ x ∈ F.proc, dist x p1 = 1 → x = F.pCur := by
    intro x hx hdx
    have h := deg4_tri_tri_nbs_proc C i1 hdeg1 htri0' htri1 F.hproc_sub hp2_fresh.1 hq1_fresh.1 x hx hdx
    rw [hprev1] at h
    rcases h with rfl | hq
    · exact hcov.hpCur.symm
    · exact absurd hx (hq.symm ▸ hqB_fresh.1)
  have hp1_ext0 : unitNbs M.X p1 ∩ F.charged = ∅ := by
    apply deg4_tri_tri_inter_charged_empty C i1 hdeg1 htri0' htri1
    · rw [hprev1, ← hcov.hpCur]; exact F.hp_not_ch
    · exact hp2_fresh.2
    · rw [hprev1]; exact hqB_fresh.2.1
    · exact hq1_fresh.2.1
  have hp1_ext : unitNbs M.X p1 ∩ (F.charged \ insOpt r1 ∅) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv; obtain ⟨hnb, hsd⟩ := Finset.mem_inter.mp hv
    have hm : v ∈ unitNbs M.X p1 ∩ F.charged := Finset.mem_inter.mpr ⟨hnb, (Finset.mem_sdiff.mp hsd).1⟩
    rw [hp1_ext0] at hm; cases hm
  let S : M1RunInitStep F in_m1_sel has_L1 st1_is_2 q_ext1 qb_ext :=
    { p1 := p1
      q1 := q1
      qB := qB
      r1 := r1
      hp1_X := C.mem_X i1
      hq1_X := htri1
      hqB_X := htri0
      hr1_eq := hr1_eq
      hp1_fresh := ⟨hp1_fresh.1, hp1_fresh.2.1, hp1_ne_qB, hp1_fresh.2.2⟩
      hq1_fresh := ⟨hq1_fresh.1, hq1_fresh.2.1, hq1_ne_p1, hq1_fresh.2.2.1, hq1_fresh.2.2.2⟩
      hqB_fresh := hqB_fresh
      hp1_only_p := hp1_only_p
      hp1_ext := hp1_ext
      hp1_no_qL := hp1_no_qL
      hq1_no_proc := hq1_no_proc
      hq1_ext := hq1_ext
      hq1_no_qL := hq1_no_qL
      hqB_only_proc := hqB_only_proc
      hqB_ext := hqB_ext
      hr1_spec := hr1_spec }
  have hcov_lift :
      insert qB (insert F.pCur (insOpt F.qLeft F.charged)) ∪ insert p1 (insert q1 (insOpt r1 ∅)) ⊆
      S.nextFrontier.charged ∪ runDeferred S.nextFrontier := by
    intro v hv
    rcases Finset.mem_union.mp hv with hc | hd
    · by_cases hvr : v ∈ insOpt r1 ∅
      · rcases mem_insOpt_iff.mp hvr with hr | h0
        · exact Finset.mem_union_right _ (by simp [M1RunInitStep.nextFrontier, runDeferred, S, mem_insOpt_iff, hr])
        · cases h0
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hc, hvr⟩)
    · exact Finset.mem_union_right _ (by simpa [M1RunInitStep.nextFrontier, runDeferred, S, insOpt] using hd)
  have ⟨hcov', hP'⟩ := outer_initRunFromM1_cov C hcov hP S rfl
    (hpCur_cov.trans hcov_lift) (hqB_cov.trans hcov_lift)
  exact ⟨S, rfl, rfl, rfl, rfl, hcov', hP'⟩

/-! ## Section 3: Concrete Clean-Run Exit to `FrontierCov` (`outer_extractRunToFrontier_deg4_cov`) -/

/-- **Degree-4 Clean-Run Exit to `FrontierCov` (`outer_extractRunToFrontier_deg4_cov`):**
Constructs `RunExtractPbStep` directly on `C : OuterBoundary M.X` across degree-4 tri-tri vertex
`pB = v (next i)` and fires `outer_extractRunToFrontier_cov`! -/
theorem outer_extractRunToFrontier_deg4_cov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    {F : RunFrontier M} {i : Fin C.poly.verts.length} {P : List DP10}
    {M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s : Bool} {end_ext : Nat}
    (hcov : RunFrontierCov C F i) (hP : SoundPool10 F P)
    (hqPrev_eq : F.qPrev = qInt (C.poly.v i) (C.poly.v (C.poly.next i)))
    (hdegB : (unitNbs M.X (C.poly.v (C.poly.next i))).card = 4)
    (htri_cur : isTriEdge M.X C i)
    (htri_end : isTriEdge M.X C (C.poly.next i))
    (sM : Option Plane)
    (hs_eq : F.sPrev.isSome = (M_ge_2 && has_R_Mm1 && !t_Mm1_ex))
    (hr_eq : F.rCur.isSome = (has_L_M && !t_Mm1_ex))
    (ht_eq : F.tPrev.isSome = t_Mm1_ex)
    (hsM_eq : sM.isSome = has_R_M)
    (hpB_fresh : C.poly.v (C.poly.next i) ∉ F.proc ∧
      C.poly.v (C.poly.next i) ∉ extractPbCharged F sM leave_s)
    (hpE_fresh : C.poly.v (C.poly.next (C.poly.next i)) ∉ insert (C.poly.v (C.poly.next i)) F.proc ∧
      C.poly.v (C.poly.next (C.poly.next i)) ∉ extractPbCharged F sM leave_s)
    (hqB_fresh :
      let qB := qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i)))
      qB ∉ insert (C.poly.v (C.poly.next i)) F.proc ∧
      qB ∉ extractPbCharged F sM leave_s)
    (hpB_no_closed :
      let pB := C.poly.v (C.poly.next i)
      (∀ s, F.sPrev = some s → dist pB s ≠ 1) ∧
      (∀ r, F.rCur = some r → dist pB r ≠ 1) ∧
      (∀ t, F.tPrev = some t → dist pB t ≠ 1) ∧
      (∀ sm, sM = some sm → dist pB sm ≠ 1))
    (hqB_only_qMpB :
      let pB := C.poly.v (C.poly.next i)
      let qB := qInt pB (C.poly.v (C.poly.next (C.poly.next i)))
      ∀ x ∈ insert pB F.proc, dist x qB = 1 → x = F.qPrev ∨ x = pB)
    (hsM_spec : ∀ sm, sM = some sm →
      let pB := C.poly.v (C.poly.next i)
      let qB := qInt pB (C.poly.v (C.poly.next (C.poly.next i)))
      sm ∈ M.X ∧ sm ∉ insert pB F.proc ∧ sm ≠ qB ∧
      (∀ x ∈ F.proc, dist x sm = 1 → x = F.qPrev ∨ (st_M_is_3 = false ∧ F.tPrev = some x) ∨ sm ∈ F.charged))
    (hpE_ne_sM : ∀ u, (if leave_s then sM else none) = some u → u ≠ C.poly.v (C.poly.next (C.poly.next i)))
    (hpE_only_pB : ∀ x ∈ insert (C.poly.v (C.poly.next i)) F.proc,
      dist x (C.poly.v (C.poly.next (C.poly.next i))) = 1 → x = C.poly.v (C.poly.next i))
    (hpE_ext : (unitNbs M.X (C.poly.v (C.poly.next (C.poly.next i))) ∩
      (if leave_s then extractPbCharged F sM true \ insOpt sM ∅ else extractPbCharged F sM false)).card ≤ end_ext)
    (hpE_no_sM : ∀ u, (if leave_s then sM else none) = some u → dist (C.poly.v (C.poly.next (C.poly.next i))) u ≠ 1)
    (hrNext_drop : ∀ u, F.rNext = some u → ∀ x ∈ F.proc, ¬ runIsActive F x → dist x u ≠ 1)
    (hact_cov :
      let pB := C.poly.v (C.poly.next i)
      let qB := qInt pB (C.poly.v (C.poly.next (C.poly.next i)))
      ∀ x, (runIsActive F x ∨ x = pB) →
        unitNbs M.X x ⊆ insert (C.poly.v (C.poly.next (C.poly.next i)))
          (insert qB (insOpt (if leave_s then sM else none) (insert pB (extractPbCharged F sM leave_s))))) :
    ∃ F' : Frontier M,
      F'.proc = insert (C.poly.v (C.poly.next (C.poly.next i))) (insert (C.poly.v (C.poly.next i)) F.proc) ∧
      F'.pCur = C.poly.v (C.poly.next (C.poly.next i)) ∧
      F'.qCur = some (qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i)))) ∧
      F'.sCur = (if leave_s then sM else none) ∧
      FrontierCov C F' (C.poly.next (C.poly.next i)) ∧
      SoundPool13 F' (poolExtractRunToFrontier M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s end_ext P) := by
  classical
  let iB := C.poly.next i
  let pB := C.poly.v iB
  let iE := C.poly.next iB
  let pE := C.poly.v iE
  let qB := qInt pB pE
  have hprevB : C.poly.prev iB = i := C.poly.prev_next i
  have htri_cur' : isTriEdge M.X C (C.poly.prev iB) := by rwa [hprevB]
  have hch_sub : F.charged ⊆ extractPbCharged F sM leave_s := by
    intro w hw
    unfold extractPbCharged
    refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
    cases leave_s <;> simp [mem_insOpt_iff, hw]
  have hpE_not_procF : pE ∉ F.proc := fun h => hpE_fresh.1 (Finset.mem_insert_of_mem h)
  have hqB_not_procF : qB ∉ F.proc := fun h => hqB_fresh.1 (Finset.mem_insert_of_mem h)
  have hpB_only_pq : ∀ x ∈ F.proc, dist x pB = 1 → x = F.pPrev ∨ x = F.qPrev := by
    intro x hx hdx
    have h := deg4_tri_tri_nbs_proc C iB hdegB htri_cur' htri_end F.hproc_sub hpE_not_procF hqB_not_procF x hx hdx
    rwa [hprevB, ← hqPrev_eq, ← hcov.hpPrev] at h
  have hpB_ext0 : unitNbs M.X pB ∩ F.charged = ∅ := by
    apply deg4_tri_tri_inter_charged_empty C iB hdegB htri_cur' htri_end
    · rw [hprevB, ← hcov.hpPrev]; exact F.hp_not_ch
    · exact fun h => hpE_fresh.2 (hch_sub h)
    · rw [hprevB, ← hqPrev_eq]; exact F.hq_not_ch
    · exact fun h => hqB_fresh.2 (hch_sub h)
  have hpB_ext : unitNbs M.X pB ∩ (F.charged \ (if leave_s then insOpt sM ∅ else ∅)) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv; obtain ⟨hnb, hsd⟩ := Finset.mem_inter.mp hv
    have hm : v ∈ unitNbs M.X pB ∩ F.charged := Finset.mem_inter.mpr ⟨hnb, (Finset.mem_sdiff.mp hsd).1⟩
    rw [hpB_ext0] at hm; cases hm
  have hpE_ne_qB : pE ≠ qB := by
    have h2 := (qInt_dists (C.edge_dist_one iB)).2
    intro h; change C.poly.v (C.poly.next iB) = qInt (C.poly.v iB) (C.poly.v (C.poly.next iB)) at h
    rw [← h, dist_self] at h2; norm_num at h2
  let S : RunExtractPbStep F M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 leave_s :=
    { pB := pB
      qB := qB
      sM := sM
      hpB_X := C.mem_X iB
      hqB_X := htri_end
      hs_eq := hs_eq
      hr_eq := hr_eq
      ht_eq := ht_eq
      hsM_eq := hsM_eq
      hpB_fresh := hpB_fresh
      hpB_only_pq := hpB_only_pq
      hpB_ext := hpB_ext
      hpB_no_closed := hpB_no_closed
      hqB_fresh := hqB_fresh
      hqB_only_qMpB := hqB_only_qMpB
      hsM_spec := hsM_spec }
  have hpE_not_chS : pE ∉ S.nextFrontier.charged := by
    by_cases hL : leave_s = true
    · intro h
      simp only [S, RunExtractPbStep.nextFrontier, hL, ↓reduceIte] at h
      exact hpE_fresh.2 (by simpa [hL] using (Finset.mem_sdiff.mp h).1)
    · have hLf : leave_s = false := Bool.eq_false_iff.mpr hL
      simpa [S, RunExtractPbStep.nextFrontier, hLf] using hpE_fresh.2
  have hact_covS : ∀ x, (runIsActive F x ∨ x = S.pB) →
      unitNbs M.X x ⊆ insert pE (insert S.qB (insOpt (if leave_s then S.sM else none) (insert S.pB S.nextFrontier.charged))) := by
    intro x hx v hv
    have hv' := hact_cov x hx hv
    simp only [Finset.mem_insert, mem_insOpt_iff] at hv' ⊢
    rcases hv' with rfl | rfl | hs | rfl | hc
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl hs))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · by_cases hL : leave_s = true
      · by_cases hvs : v ∈ insOpt sM ∅
        · rcases mem_insOpt_iff.mp hvs with hs | h0
          · exact Or.inr (Or.inr (Or.inl (by simp [S, hL, hs])))
          · cases h0
        · exact Or.inr (Or.inr (Or.inr (Or.inr (by simpa [S, RunExtractPbStep.nextFrontier, hL] using Finset.mem_sdiff.mpr ⟨hc, hvs⟩))))
      · have hLf : leave_s = false := Bool.eq_false_iff.mpr hL
        exact Or.inr (Or.inr (Or.inr (Or.inr (by simpa [S, RunExtractPbStep.nextFrontier, hLf] using hc))))
  exact outer_extractRunToFrontier_cov C hcov hP S rfl htri_end rfl
    hpE_fresh.1 hpE_not_chS hpE_ne_qB hpE_ne_sM hpE_only_pB hpE_ext hpE_no_sM hrNext_drop hact_covS

/-! ## Section 4: Concrete `R4 = 0` `midnt` Exit to `FrontierCov` (`outer_bridgeMidNtToR0_deg4_cov`) -/

/-- **Degree-4 `midnt` Phase-B (`R4 = 0`) Exit (`outer_bridgeMidNtToR0_deg4_cov`):**
Constructs `MidNtToR0Step` directly from `deg4_tri_right_exists_unique_w` at `pB = v (next i)`
and fires `outer_bridgeMidNtToR0_cov`! -/
theorem outer_bridgeMidNtToR0_deg4_cov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    {F : MidNtFrontier M} {i : Fin C.poly.verts.length} {P : List DPMidNt}
    {aw aqR : Bool} {ext_wb : Nat}
    (hcov : MidNtCov C F i) (hP : SoundPoolMidNt F P)
    (htri_end : isTriEdge M.X C (C.poly.next i))
    (wB : Plane)
    (hwB_nbs : unitNbs M.X (C.poly.v (C.poly.next i)) =
      {C.poly.v i, C.poly.v (C.poly.next (C.poly.next i)),
       qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i))), wB})
    (hwB_X : wB ∈ M.X)
    (hwB_ne : wB ≠ C.poly.v (C.poly.next i) ∧
      wB ≠ C.poly.v (C.poly.next (C.poly.next i)) ∧
      wB ≠ qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i))))
    (hpB_fresh : C.poly.v (C.poly.next i) ∉ F.proc ∧ C.poly.v (C.poly.next i) ∉ F.charged)
    (hpD_fresh : C.poly.v (C.poly.next (C.poly.next i)) ∉ F.proc ∧
      C.poly.v (C.poly.next (C.poly.next i)) ∉ F.charged)
    (hwB_fresh : wB ∉ F.proc ∧ wB ∉ F.charged)
    (hqB_fresh :
      let qB := qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i)))
      qB ∉ F.proc ∧ qB ∉ F.charged)
    (hwB_only_wA : ∀ x ∈ F.proc, dist x wB = 1 → aw = true ∧ x = F.wA)
    (hwB_ext : (unitNbs M.X wB ∩ F.charged).card ≤ ext_wb)
    (hpD_no_proc : ∀ x ∈ F.proc, dist x (C.poly.v (C.poly.next (C.poly.next i))) ≠ 1)
    (hpD_no_wB : dist wB (C.poly.v (C.poly.next (C.poly.next i))) ≠ 1)
    (hpD_ext : unitNbs M.X (C.poly.v (C.poly.next (C.poly.next i))) ∩ F.charged = ∅)
    (hqB_no_proc : ∀ x ∈ F.proc,
      dist x (qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i)))) ≠ 1)
    (hqB_wB : dist wB (qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i)))) = 1 → aqR = true)
    (hclose_cov :
      let pB := C.poly.v (C.poly.next i)
      let pD := C.poly.v (C.poly.next (C.poly.next i))
      let qB := qInt pB pD
      ∀ x, (x = F.pA ∨ x = F.wA ∨ x = pB ∨ x = wB) →
        unitNbs M.X x ⊆ insert pB (insert wB (insert F.pA (insert F.wA F.charged))) ∪ {pD, qB}) :
    ∃ S : MidNtToR0Step F aw aqR ext_wb,
      S.pB = C.poly.v (C.poly.next i) ∧ S.wB = wB ∧
      S.pD = C.poly.v (C.poly.next (C.poly.next i)) ∧
      S.qB = qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i))) ∧
      FrontierCov C S.nextFrontier (C.poly.next (C.poly.next i)) ∧
      SoundPool13 S.nextFrontier (poolBridgeMidNtToR0 aw aqR ext_wb P) := by
  classical
  let iB := C.poly.next i
  let pB := C.poly.v iB
  let iD := C.poly.next iB
  let pD := C.poly.v iD
  let qB := qInt pB pD
  have hpB_ne_pD : pB ≠ pD := by
    have h1 := C.edge_dist_one iB
    intro h; change C.poly.v iB = C.poly.v (C.poly.next iB) at h
    rw [h, dist_self] at h1; norm_num at h1
  have hpB_ne_qB : pB ≠ qB := by
    have h1 := (qInt_dists (C.edge_dist_one iB)).1
    intro h; change C.poly.v iB = qInt (C.poly.v iB) (C.poly.v (C.poly.next iB)) at h
    rw [← h, dist_self] at h1; norm_num at h1
  have hpD_ne_qB : pD ≠ qB := by
    have h2 := (qInt_dists (C.edge_dist_one iB)).2
    intro h; change C.poly.v (C.poly.next iB) = qInt (C.poly.v iB) (C.poly.v (C.poly.next iB)) at h
    rw [← h, dist_self] at h2; norm_num at h2
  have hpB_only_pA : ∀ x ∈ F.proc, dist x pB = 1 → x = F.pA := by
    intro x hx hdx
    have hnb : x ∈ unitNbs M.X pB := Finset.mem_filter.mpr ⟨F.hproc_sub hx, by rwa [dist_comm]⟩
    rw [hwB_nbs] at hnb; simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
    rcases hnb with rfl | rfl | rfl | rfl
    · exact hcov.hpA.symm
    · exact absurd hx hpD_fresh.1
    · exact absurd hx hqB_fresh.1
    · exact absurd hx hwB_fresh.1
  have hpB_ext : unitNbs M.X pB ∩ F.charged = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv; obtain ⟨hnb, hch⟩ := Finset.mem_inter.mp hv
    rw [hwB_nbs] at hnb; simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
    rcases hnb with rfl | rfl | rfl | rfl
    · exact F.hpA_not_ch (hcov.hpA.symm ▸ hch)
    · exact hpD_fresh.2 hch
    · exact hqB_fresh.2 hch
    · exact hwB_fresh.2 hch
  let S : MidNtToR0Step F aw aqR ext_wb :=
    { pB := pB
      wB := wB
      pD := pD
      qB := qB
      hpB_X := C.mem_X iB
      hwB_X := hwB_X
      hpD_X := C.mem_X iD
      hqB_X := htri_end
      hpB_fresh := ⟨hpB_fresh.1, hpB_fresh.2, hwB_ne.1.symm, hpB_ne_pD, hpB_ne_qB⟩
      hwB_fresh := ⟨hwB_fresh.1, hwB_fresh.2, hwB_ne.2.1, hwB_ne.2.2⟩
      hpD_fresh := ⟨hpD_fresh.1, hpD_fresh.2, hpD_ne_qB⟩
      hqB_fresh := hqB_fresh
      hpB_only_pA := hpB_only_pA
      hpB_ext := hpB_ext
      hwB_only_wA := hwB_only_wA
      hwB_ext := hwB_ext
      hpD_no_proc := hpD_no_proc
      hpD_no_wB := hpD_no_wB
      hpD_ext := hpD_ext
      hqB_no_proc := hqB_no_proc
      hqB_wB := hqB_wB }
  have ⟨hcov', hP'⟩ := outer_bridgeMidNtToR0_cov C hcov hP S rfl rfl htri_end rfl (by
    intro x hx v hv
    have hv' := hclose_cov x hx hv
    simp only [MidNtToR0Step.nextFrontier, Frontier.deferred, S, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton] at hv' ⊢
    rcases hv' with (rfl | rfl | rfl | rfl | hc) | (rfl | rfl)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr hc))))
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl))
  exact ⟨S, rfl, rfl, rfl, rfl, hcov', hP'⟩

end Erdos1066.Lower19_72.OuterRunBuilders
