module

public import Erdos1066.Lower19_72_OuterWindowBridge
public import Erdos1066.Lower19_72_OuterChordBridge

@[expose] public section

/-!
# Outer-Boundary Frontier Coverage Invariants & Concrete Junction/Plain/`M1` Step Bridges (`19 / 72`)

Zero-`sorry`, zero-`native_decide` geometric bridge lifting `DPEval` (`poolCloseS13`, `poolChargeXp13`,
`poolStepPlain13`, `poolStepM1`, `poolCloseM1NonTri`, `poolStepA5FromM1`) directly onto
`C : OuterBoundary M.X` while preserving the unified coverage invariants **`FrontierCov`** and
**`M1OutCov`** consumed by `OuterClose.outer_closeRight13_*` and `OuterClose.outer_closeRight14_*`!
-/

namespace Erdos1066.Lower19_72.OuterStepBridge

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPRun (insOpt insOpt_subset notMem_insOpt)
open Erdos1066.Lower19_72.DPM1
open Erdos1066.Lower19_72.DPRuleCheck hiding poolCloseS13
open Erdos1066.Lower19_72.DPEval
open Erdos1066.Lower19_72.OuterDecomp
open Erdos1066.Lower19_72.OuterChord
open Erdos1066.Lower19_72.OuterStripGeo
open Erdos1066.Lower19_72.OuterM1
open Erdos1066.Lower19_72.OuterClose
open Erdos1066.Lower19_72.OuterChordBridge

/-! ## Section 1: Unified Outer-Boundary Coverage Invariants -/

/-- Geometric frontier invariant at boundary vertex `i` of `C : OuterBoundary M.X` for a standard
`Frontier M` (`DP13` pool). Matches every hypothesis required by `OuterClose.outer_closeRight13_*`. -/
structure FrontierCov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (F : Frontier M) (i : Fin C.poly.verts.length) : Prop where
  hpCur : F.pCur = C.poly.v i
  hpPrev_ch : C.poly.v (C.poly.prev i) ∈ F.charged
  hq_tri : ∀ q, F.qCur = some q →
    isTriEdge M.X C (C.poly.prev i) ∧ q = qInt (C.poly.v (C.poly.prev i)) (C.poly.v i)
  hpre_nb : F.preSet ⊆ unitNbs M.X F.pCur
  hcov_inner : ∀ x ∈ F.proc, x ≠ F.pCur → unitNbs M.X x ⊆ F.charged ∪ F.deferred ∪ F.preSet

/-- Geometric frontier invariant at boundary vertex `i` of `C : OuterBoundary M.X` immediately after
stepping across an `M1` edge (`DP14` pool). Matches `OuterClose.outer_closeRight14_*`. -/
structure M1OutCov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (F : M1OutFrontier M) (i : Fin C.poly.verts.length) : Prop where
  hpCur : F.pCur = C.poly.v i
  hpPrev_ch : C.poly.v (C.poly.prev i) ∈ F.charged
  hcov_inner : ∀ x ∈ F.proc, x ≠ F.pCur →
    unitNbs M.X x ⊆ insert F.pCur (insOpt F.qLeft F.charged) ∪ unitNbs M.X F.pCur

/-- Geometric frontier invariant at boundary vertex `i` of `C : OuterBoundary M.X` immediately before
stepping across an `M1` edge in `em = 2` (`m1_sel`) mode (`M1InFrontier`, `DP13` pool). -/
structure M1InCov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (F : M1InFrontier M) (i : Fin C.poly.verts.length) : Prop where
  hpCur : F.pCur = C.poly.v i
  hpPrev_ch : C.poly.v (C.poly.prev i) ∈ F.charged
  hq_tri : isTriEdge M.X C (C.poly.prev i) ∧
    F.qSel = qInt (C.poly.v (C.poly.prev i)) (C.poly.v i)
  hcov_inner : ∀ x ∈ F.proc, x ≠ F.pCur →
    unitNbs M.X x ⊆ insert F.pCur (insert F.qSel F.charged) ∪ unitNbs M.X F.pCur

private lemma mem_insOpt_of_mem {o : Option Plane} {s : Finset Plane} {x : Plane} (h : x ∈ s) :
    x ∈ insOpt o s := by cases o <;> simp [insOpt, h]

private lemma mem_deferred_iff {M : MinimalCounterexample19_72} (F : Frontier M) (x : Plane) :
    x ∈ F.deferred ↔ x = F.pCur ∨ F.qCur = some x ∨ F.sCur = some x := by
  classical
  unfold Frontier.deferred
  cases hq : F.qCur <;> cases hs : F.sCur <;> simp [eq_comm, or_comm, or_left_comm]

/-! ## Section 2: `poolCloseS13` and `poolChargeXp13` Preservation of `FrontierCov` -/

/-- Closing `F.sCur` via `poolCloseS13` preserves `FrontierCov C _ i` and sets `F'.sCur = none`. -/
theorem outer_closeS_cov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    {F : Frontier M} {i : Fin C.poly.verts.length} {P : List DP13}
    (hcov : FrontierCov C F i) (hP : SoundPool13 F P) :
    ∃ F' : Frontier M,
      F'.proc = F.proc ∧ F'.pCur = F.pCur ∧ F'.qCur = F.qCur ∧ F'.sCur = none ∧
      F'.preSet = F.preSet ∧ F.charged ⊆ F'.charged ∧ F'.charged ⊆ F.charged ∪ F.deferred ∧
      FrontierCov C F' i ∧ SoundPool13 F' (poolCloseS13 P) := by
  classical
  let F' : Frontier M :=
    { F with
      charged := match F.sCur with | some u => insert u F.charged | none => F.charged
      hcharged_sub := by
        cases hs : F.sCur with
        | none => exact F.hcharged_sub
        | some u => exact Finset.insert_subset (F.hs_sub u hs).1 F.hcharged_sub
      hp_not_ch := by
        cases hs : F.sCur with
        | none => exact F.hp_not_ch
        | some u =>
          rw [Finset.mem_insert]; push Not
          exact ⟨fun h => (F.hs_sub u hs).2.1 (h ▸ F.hp_mem), F.hp_not_ch⟩
      hq_sub := fun q hq => by
        refine ⟨(F.hq_sub q hq).1, (F.hq_sub q hq).2.1, ?_⟩
        cases hs : F.sCur with
        | none => exact (F.hq_sub q hq).2.2
        | some u =>
          rw [Finset.mem_insert]; push Not
          exact ⟨F.hqs_ne q u hq hs, (F.hq_sub q hq).2.2⟩
      sCur := none
      hs_sub := fun _ h => by cases h
      hqs_ne := fun _ _ _ h => by cases h }
  have hsub_ch : F.charged ⊆ F'.charged := by
    intro x hx; dsimp only [F']
    cases hs : F.sCur with
    | none => exact hx
    | some u => exact Finset.mem_insert_of_mem hx
  have hunion_eq : F.charged ∪ F.deferred ⊆ F'.charged ∪ F'.deferred := by
    intro x hx
    rcases Finset.mem_union.mp hx with hc | hd
    · exact Finset.mem_union_left _ (hsub_ch hc)
    · rcases (mem_deferred_iff F x).mp hd with rfl | hq | hs
      · exact Finset.mem_union_right _ ((mem_deferred_iff F' _).mpr (Or.inl rfl))
      · exact Finset.mem_union_right _ ((mem_deferred_iff F' _).mpr (Or.inr (Or.inl hq)))
      · exact Finset.mem_union_left _ (by simp [F', hs])
  have hch_sub_cd : F'.charged ⊆ F.charged ∪ F.deferred := by
    intro x hx; dsimp only [F'] at hx
    cases hs : F.sCur with
    | none => rw [hs] at hx; exact Finset.mem_union_left _ hx
    | some u =>
      rw [hs, Finset.mem_insert] at hx
      rcases hx with rfl | hc
      · exact Finset.mem_union_right _ ((mem_deferred_iff F _).mpr (Or.inr (Or.inr hs)))
      · exact Finset.mem_union_left _ hc
  refine ⟨F', rfl, rfl, rfl, rfl, rfl, hsub_ch, hch_sub_cd,
    ⟨hcov.hpCur, hsub_ch hcov.hpPrev_ch, hcov.hq_tri, hcov.hpre_nb,
      fun x hx hne v hv => by
        rcases Finset.mem_union.mp (hcov.hcov_inner x hx hne hv) with hcd | hpre
        · exact Finset.mem_union_left _ (hunion_eq hcd)
        · exact Finset.mem_union_right _ hpre⟩, ?_⟩
  exact SoundPool13.paretoMap_from13 (fun d hd => hd.closeS) hP

/-- Charging external neighbors `E ⊆ unitNbs M.X F.pCur \ (F.charged ∪ F.deferred)` of size `≤ ext_j`
via `poolChargeXp13` preserves `FrontierCov C _ i` and absorbs `E ∩ F.preSet` (`F'.preSet = F.preSet \ E`)! -/
theorem outer_chargeXp_cov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    {F : Frontier M} {i : Fin C.poly.verts.length} {P : List DP13}
    (hcov : FrontierCov C F i) (hP : SoundPool13 F P)
    (E : Finset Plane) (hE_sub : E ⊆ unitNbs M.X F.pCur \ (F.charged ∪ F.deferred))
    (ext_j : Nat) (hE_card : E.card ≤ ext_j) :
    ∃ F' : Frontier M,
      F'.proc = F.proc ∧ F'.charged = F.charged ∪ E ∧
      F'.pCur = F.pCur ∧ F'.qCur = F.qCur ∧ F'.sCur = F.sCur ∧
      F'.preSet = F.preSet \ E ∧
      FrontierCov C F' i ∧ SoundPool13 F' (poolChargeXp13 ext_j P) := by
  classical
  have hE_X : E ⊆ M.X := fun v hv => (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hE_sub hv)).1).1
  have hE_not_p : F.pCur ∉ E := fun hv =>
    (Finset.mem_sdiff.mp (hE_sub hv)).2 (Finset.mem_union_right _ ((mem_deferred_iff F _).mpr (Or.inl rfl)))
  have hE_not_q : ∀ q, F.qCur = some q → q ∉ E := fun q hq hv =>
    (Finset.mem_sdiff.mp (hE_sub hv)).2 (Finset.mem_union_right _ ((mem_deferred_iff F _).mpr (Or.inr (Or.inl hq))))
  have hE_not_s : ∀ u, F.sCur = some u → u ∉ E := fun u hu hv =>
    (Finset.mem_sdiff.mp (hE_sub hv)).2 (Finset.mem_union_right _ ((mem_deferred_iff F _).mpr (Or.inr (Or.inr hu))))
  have hE_only_p : ∀ v ∈ E, ∀ x ∈ F.proc, dist x v = 1 → x = F.pCur ∨ v ∈ F.preSet := by
    intro v hv x hx hdx
    by_cases hne : x = F.pCur
    · exact Or.inl hne
    · right
      have hv_nb : v ∈ unitNbs M.X x := Finset.mem_filter.mpr ⟨hE_X hv, hdx⟩
      rcases Finset.mem_union.mp (hcov.hcov_inner x hx hne hv_nb) with hcd | hpre
      · exact absurd hcd (Finset.mem_sdiff.mp (hE_sub hv)).2
      · exact hpre
  let F' : Frontier M :=
    { F with
      charged := F.charged ∪ E
      hcharged_sub := Finset.union_subset F.hcharged_sub hE_X
      hp_not_ch := by simp [F.hp_not_ch, hE_not_p]
      hq_sub := fun q hq => ⟨(F.hq_sub q hq).1, (F.hq_sub q hq).2.1, by simp [(F.hq_sub q hq).2.2, hE_not_q q hq]⟩
      hs_sub := fun u hu => ⟨(F.hs_sub u hu).1, (F.hs_sub u hu).2.1, by simp [(F.hs_sub u hu).2.2, hE_not_s u hu]⟩
      preSet := F.preSet \ E }
  refine ⟨F', rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨hcov.hpCur, Finset.mem_union_left _ hcov.hpPrev_ch, hcov.hq_tri,
      Finset.sdiff_subset.trans hcov.hpre_nb,
      fun x hx hne v hv => by
        rcases Finset.mem_union.mp (hcov.hcov_inner x hx hne hv) with hcd | hpre
        · rcases Finset.mem_union.mp hcd with hc | hd
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hc))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ hd)
        · by_cases hvE : v ∈ E
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hvE))
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hpre, hvE⟩)⟩, ?_⟩
  exact SoundPool13.paretoMap_from13
    (fun d hd => hd.chargeXp_preSet E hE_X hE_not_p hE_not_q hE_not_s hE_only_p ext_j hE_card) hP

/-! ## Section 3: Concrete Plain Boundary Edge Step (`poolStepPlain13`) -/

/-- Advance a standard `FrontierCov C F i` across ONE boundary edge `(i, C.poly.next i)` via
`poolStepPlain13` with `preSet` swap (`Sw ⊆ F.charged ∩ unitNbs M.X pN`), preserving
`FrontierCov C F' (C.poly.next i)` with `F'.preSet = Sw`! -/
theorem outer_stepPlain_preSet_cov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    {F : Frontier M} {i : Fin C.poly.verts.length} {P : List DP13}
    (hcov : FrontierCov C F i) (hsNone : F.sCur = none) (hP : SoundPool13 F P)
    (Sw : Finset Plane) (hSw_sub : Sw ⊆ F.charged)
    (hSw_nb : Sw ⊆ unitNbs M.X (C.poly.v (C.poly.next i)))
    (ext_next : Nat) (edge_is_tri prev_q_alive merge_q : Bool)
    (hprevq : F.qCur.isSome = prev_q_alive)
    (htri_iff : edge_is_tri = true → isTriEdge M.X C i)
    (hmerge_spec : merge_q = true →
      edge_is_tri = true ∧ isTriEdge M.X C (C.poly.prev i) ∧ (unitNbs M.X (C.poly.v i)).card = 3 ∧
      F.qCur = some (qInt (C.poly.v (C.poly.prev i)) (C.poly.v i)))
    (hpN_not_proc : C.poly.v (C.poly.next i) ∉ F.proc)
    (hpN_not_ch : C.poly.v (C.poly.next i) ∉ F.charged)
    (hpN_only_p : ∀ x ∈ F.proc, dist x (C.poly.v (C.poly.next i)) = 1 → x = F.pCur)
    (hpN_ext : (unitNbs M.X (C.poly.v (C.poly.next i)) ∩ (F.charged \ Sw)).card ≤ ext_next)
    (hqOld_not_pN : ∀ q, F.qCur = some q → q ≠ C.poly.v (C.poly.next i))
    (hqOld_dist_pN : merge_q = false → ∀ q, F.qCur = some q → dist (C.poly.v (C.poly.next i)) q ≠ 1)
    (hqN_free : edge_is_tri = true →
      let qN := qInt (C.poly.v i) (C.poly.v (C.poly.next i))
      qN ∉ F.proc ∧ qN ≠ C.poly.v (C.poly.next i) ∧ qN ≠ F.pCur ∧
      (merge_q = false → qN ∉ F.charged ∧ (∀ q, F.qCur = some q → qN ≠ q) ∧
        (∀ x ∈ F.proc, dist x qN = 1 → x = F.pCur)))
    (hpCur_cov : unitNbs M.X F.pCur ⊆
      insert (C.poly.v (C.poly.next i))
        (insOpt (if edge_is_tri then some (qInt (C.poly.v i) (C.poly.v (C.poly.next i))) else none)
          (insert F.pCur (F.charged ∪ F.deferred)))) :
    ∃ F' : Frontier M,
      F'.proc = insert (C.poly.v (C.poly.next i)) F.proc ∧
      F'.charged = insert F.pCur (if merge_q then F.charged \ Sw else
        match F.qCur with | some q => insert q (F.charged \ Sw) | none => F.charged \ Sw) ∧
      F'.pCur = C.poly.v (C.poly.next i) ∧
      F'.qCur = (if edge_is_tri then some (qInt (C.poly.v i) (C.poly.v (C.poly.next i))) else none) ∧
      F'.sCur = none ∧
      F'.preSet = Sw ∧
      FrontierCov C F' (C.poly.next i) ∧
      SoundPool13 F' (poolStepPlain13 ext_next edge_is_tri prev_q_alive merge_q P) := by
  classical
  let pN := C.poly.v (C.poly.next i)
  let qNext : Option Plane := if edge_is_tri then some (qInt (C.poly.v i) pN) else none
  have htri_eq : qNext.isSome = edge_is_tri := by cases edge_is_tri <;> rfl
  have hmerge_eq : merge_q = true → F.qCur = qNext := by
    intro hm
    obtain ⟨heT, htriL, hdeg3, hqF⟩ := hmerge_spec hm
    have hsh := (tri_deg3_shared_apex M.hX C i hdeg3 htriL (htri_iff heT)).1
    simp only [qNext, pN, heT, ↓reduceIte, hqF, hsh]
  have hqN_sub : ∀ q', qNext = some q' →
      q' ∈ M.X ∧ q' ∉ insert pN F.proc ∧ q' ≠ F.pCur ∧
      (merge_q = false → q' ∉ F.charged ∧ (∀ q, F.qCur = some q → q' ≠ q) ∧
        (∀ x ∈ F.proc, dist x q' = 1 → x = F.pCur)) := by
    intro q' hq'
    cases heT : edge_is_tri with
    | false => simp [qNext, heT] at hq'
    | true =>
      simp only [qNext, pN, heT, ↓reduceIte, Option.some.injEq] at hq'
      subst hq'
      obtain ⟨hnp, hneN, hneP, hmf⟩ := hqN_free heT
      exact ⟨htri_iff heT, by rw [Finset.mem_insert]; push Not; exact ⟨hneN, hnp⟩, hneP, hmf⟩
  let ch0 : Finset Plane := F.charged \ Sw
  let chNext : Finset Plane :=
    insert F.pCur (if merge_q then ch0 else match F.qCur with | some q => insert q ch0 | none => ch0)
  let F' : Frontier M :=
    { proc := insert pN F.proc
      hproc_sub := Finset.insert_subset (C.mem_X _) F.hproc_sub
      charged := chNext
      hcharged_sub := by
        have hch0 : ch0 ⊆ M.X := Finset.sdiff_subset.trans F.hcharged_sub
        refine Finset.insert_subset (F.hproc_sub F.hp_mem) ?_
        cases merge_q with
        | true => exact hch0
        | false =>
          cases hq : F.qCur with
          | none => exact hch0
          | some q => exact Finset.insert_subset (F.hq_sub q hq).1 hch0
      pCur := pN
      hp_mem := Finset.mem_insert_self pN F.proc
      hp_not_ch := by
        have hpN_not_ch0 : pN ∉ ch0 := fun h => hpN_not_ch (Finset.mem_sdiff.mp h).1
        simp only [chNext, Finset.mem_insert]; push Not
        refine ⟨fun h => hpN_not_proc (by change pN ∈ F.proc; rw [h]; exact F.hp_mem), ?_⟩
        cases hm : merge_q with
        | true => simpa [hm] using hpN_not_ch0
        | false =>
          cases hq : F.qCur with
          | none => simpa [hm, hq] using hpN_not_ch0
          | some q =>
            simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_insert, not_or]
            exact ⟨(hqOld_not_pN q hq).symm, hpN_not_ch0⟩
      qCur := qNext
      sCur := none
      hq_sub := fun q' hq' => by
        obtain ⟨hqX, hq_np, hq_neP, hmf⟩ := hqN_sub q' hq'
        refine ⟨hqX, hq_np, ?_⟩
        simp only [chNext, Finset.mem_insert]; push Not
        refine ⟨hq_neP, ?_⟩
        cases hm : merge_q with
        | true =>
          have hqF : F.qCur = some q' := (hmerge_eq hm).trans hq'
          intro h; simp only [↓reduceIte] at h
          exact (F.hq_sub q' hqF).2.2 (Finset.mem_sdiff.mp h).1
        | false =>
          obtain ⟨hnc, hneq, _⟩ := hmf hm
          have hnc0 : q' ∉ ch0 := fun h => hnc (Finset.mem_sdiff.mp h).1
          cases hq : F.qCur with
          | none => simpa [hm, hq] using hnc0
          | some q =>
            simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_insert, not_or]
            exact ⟨hneq q hq, hnc0⟩
      hs_sub := fun _ h => by cases h
      hqs_ne := fun _ _ _ h => by cases h
      preSet := Sw }
  have hdef_sub : F.charged ∪ F.deferred ⊆ F'.charged ∪ F'.deferred ∪ F'.preSet := by
    intro v hv
    rcases Finset.mem_union.mp hv with hc | hd
    · by_cases hvSw : v ∈ Sw
      · exact Finset.mem_union_right _ hvSw
      · have hvc0 : v ∈ ch0 := Finset.mem_sdiff.mpr ⟨hc, hvSw⟩
        refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem ?_))
        cases merge_q with
        | true => exact hvc0
        | false =>
          cases hq : F.qCur with
          | none => exact hvc0
          | some q => exact Finset.mem_insert_of_mem hvc0
    · rcases (mem_deferred_iff F v).mp hd with rfl | hq | hs
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
      · cases hm : merge_q with
        | true =>
          have hqN : qNext = some v := (hmerge_eq hm).symm.trans hq
          exact Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_deferred_iff F' v).mpr (Or.inr (Or.inl hqN))))
        | false =>
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (by simp [hm, hq])))
      · rw [hsNone] at hs; cases hs
  have hpCur_to_F' : ∀ v ∈ unitNbs M.X F.pCur, v ∈ F'.charged ∪ F'.deferred ∪ F'.preSet := by
    intro v hv
    have hv1 := hpCur_cov hv
    rcases Finset.mem_insert.mp hv1 with rfl | hv2
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_deferred_iff F' _).mpr (Or.inl rfl)))
    · cases hqN : qNext with
      | none =>
        simp only [qNext] at hqN
        rw [hqN] at hv2; simp only [insOpt] at hv2
        rcases Finset.mem_insert.mp hv2 with rfl | hv3
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
        · exact hdef_sub hv3
      | some q' =>
        have hqN' : (if edge_is_tri = true then some (qInt (C.poly.v i) pN) else none) = some q' := hqN
        rw [hqN'] at hv2; simp only [insOpt] at hv2
        rcases Finset.mem_insert.mp hv2 with rfl | hv3
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_deferred_iff F' _).mpr (Or.inr (Or.inl hqN))))
        · rcases Finset.mem_insert.mp hv3 with rfl | hv4
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
          · exact hdef_sub hv4
  refine ⟨F', rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, ?_, ?_, hSw_nb, ?_⟩, ?_⟩
  · rw [C.poly.prev_next, ← hcov.hpCur]; exact Finset.mem_insert_self _ _
  · intro q' hq'
    cases heT : edge_is_tri with
    | false => simp [F', qNext, heT] at hq'
    | true =>
      simp only [F', qNext, pN, heT, ↓reduceIte, Option.some.injEq] at hq'
      rw [C.poly.prev_next]; exact ⟨htri_iff heT, hq'.symm⟩
  · intro x hx hne v hv
    have hx_old : x ∈ F.proc := (Finset.mem_insert.mp hx).resolve_left hne
    by_cases hxp : x = F.pCur
    · subst hxp; exact hpCur_to_F' v hv
    · rcases Finset.mem_union.mp (hcov.hcov_inner x hx_old hxp hv) with hcd | hpre
      · exact hdef_sub hcd
      · exact hpCur_to_F' v (hcov.hpre_nb hpre)
  · exact SoundPool13.paretoMap_from13
      (fun d hd => hd.stepPlain_preSet hsNone pN (C.mem_X _) hpN_not_proc hpN_not_ch hpN_only_p
        Sw hSw_sub ext_next hpN_ext qNext edge_is_tri prev_q_alive merge_q htri_eq hprevq hmerge_eq
        hqOld_not_pN hqOld_dist_pN hqN_sub) hP

/-- Advance a standard `FrontierCov C F i` across ONE boundary edge `(i, C.poly.next i)` via
`poolStepPlain13`, automatically preserving `FrontierCov C F' (C.poly.next i)` (`Sw = ∅` wrapper). -/
theorem outer_stepPlain_cov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    {F : Frontier M} {i : Fin C.poly.verts.length} {P : List DP13}
    (hcov : FrontierCov C F i) (hsNone : F.sCur = none) (hP : SoundPool13 F P)
    (ext_next : Nat) (edge_is_tri prev_q_alive merge_q : Bool)
    (hprevq : F.qCur.isSome = prev_q_alive)
    (htri_iff : edge_is_tri = true → isTriEdge M.X C i)
    (hmerge_spec : merge_q = true →
      edge_is_tri = true ∧ isTriEdge M.X C (C.poly.prev i) ∧ (unitNbs M.X (C.poly.v i)).card = 3 ∧
      F.qCur = some (qInt (C.poly.v (C.poly.prev i)) (C.poly.v i)))
    (hpN_not_proc : C.poly.v (C.poly.next i) ∉ F.proc)
    (hpN_not_ch : C.poly.v (C.poly.next i) ∉ F.charged)
    (hpN_only_p : ∀ x ∈ F.proc, dist x (C.poly.v (C.poly.next i)) = 1 → x = F.pCur)
    (hpN_ext : (unitNbs M.X (C.poly.v (C.poly.next i)) ∩ F.charged).card ≤ ext_next)
    (hqOld_not_pN : ∀ q, F.qCur = some q → q ≠ C.poly.v (C.poly.next i))
    (hqOld_dist_pN : merge_q = false → ∀ q, F.qCur = some q → dist (C.poly.v (C.poly.next i)) q ≠ 1)
    (hqN_free : edge_is_tri = true →
      let qN := qInt (C.poly.v i) (C.poly.v (C.poly.next i))
      qN ∉ F.proc ∧ qN ≠ C.poly.v (C.poly.next i) ∧ qN ≠ F.pCur ∧
      (merge_q = false → qN ∉ F.charged ∧ (∀ q, F.qCur = some q → qN ≠ q) ∧
        (∀ x ∈ F.proc, dist x qN = 1 → x = F.pCur)))
    (hpCur_cov : unitNbs M.X F.pCur ⊆
      insert (C.poly.v (C.poly.next i))
        (insOpt (if edge_is_tri then some (qInt (C.poly.v i) (C.poly.v (C.poly.next i))) else none)
          (insert F.pCur (F.charged ∪ F.deferred)))) :
    ∃ F' : Frontier M,
      F'.proc = insert (C.poly.v (C.poly.next i)) F.proc ∧
      F'.pCur = C.poly.v (C.poly.next i) ∧
      F'.qCur = (if edge_is_tri then some (qInt (C.poly.v i) (C.poly.v (C.poly.next i))) else none) ∧
      F'.sCur = none ∧
      FrontierCov C F' (C.poly.next i) ∧
      SoundPool13 F' (poolStepPlain13 ext_next edge_is_tri prev_q_alive merge_q P) := by
  obtain ⟨F', h1, _, h2, h3, h4, _, hcov', hP'⟩ :=
    outer_stepPlain_preSet_cov C hcov hsNone hP ∅ (Finset.empty_subset _) (Finset.empty_subset _)
      ext_next edge_is_tri prev_q_alive merge_q hprevq htri_iff hmerge_spec
      hpN_not_proc hpN_not_ch hpN_only_p (by simpa using hpN_ext)
      hqOld_not_pN hqOld_dist_pN hqN_free hpCur_cov
  exact ⟨F', h1, h2, h3, h4, hcov', hP'⟩

/-! ## Section 4: Concrete `M1` Entry, Exit (`closeM1NonTri`), & `stepA5FromM1` Bridges -/

/-- Step across an `M1` interval `r` (`intLen C r = 1`, `¬ isTriEdge`) from `FrontierCov C F (deg3Idx C r)`
to `M1OutCov C F' (deg3Idx C (r + 1))` via `poolStepM1 prev_q_alive false`! -/
theorem outer_stepM1_fromFrontier_cov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hlen : intLen C r = 1)
    (hnot_tri : ¬ isTriEdge M.X C (deg3Idx C r))
    {F : Frontier M} {P : List DP13}
    (hcov : FrontierCov C F (deg3Idx C r)) (hP : SoundPool13 F P)
    (prev_q_alive : Bool) (hprevq : F.qCur.isSome = prev_q_alive)
    (hpB_not_proc : C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r)) ∉ F.proc)
    (hpB_not_ch : C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r)) ∉ F.charged)
    (hpB_only_pA : ∀ x ∈ F.proc, dist x (C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r))) = 1 → x = F.pCur)
    (hpB_ext : unitNbs M.X (C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r))) ∩ F.charged = ∅)
    (hs_not_pB : ∀ u, F.sCur = some u →
      u ≠ C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r)) ∧
      dist (C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r))) u ≠ 1)
    (hpA_cov : unitNbs M.X F.pCur ⊆
      insert (C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r))) (F.charged ∪ F.deferred)) :
    ∃ F' : M1OutFrontier M,
      F'.proc = insert (C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r))) F.proc ∧
      F'.pCur = C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r)) ∧
      F'.qLeft = F.qCur ∧
      M1OutCov C F' (deg3Idx C (cycNext (numIntervals_pos C) r)) ∧
      SoundPoolM1Out F' (poolStepM1 prev_q_alive false P) := by
  classical
  let ia := deg3Idx C r
  let ib := deg3Idx C (cycNext (numIntervals_pos C) r)
  let pB := C.poly.v ib
  have hnext : C.poly.next ia = ib := by
    have h1 := intVert_next C r 0
    rw [intVert_zero, show (0 : ℕ) + 1 = intLen C r by omega, intVert_last] at h1
    exact h1
  have hprev_b : C.poly.prev ib = ia := by rw [← hnext, C.poly.prev_next]
  have hq_not_pB : ∀ q, F.qCur = some q → q ≠ pB ∧ dist pB q ≠ 1 := by
    intro q hq
    obtain ⟨htriL, hqEq⟩ := hcov.hq_tri q hq
    have hdegA := deg3Idx_deg C r
    have hti := deg3_unitNbs_of_tri_in C ia hdegA htriL
    have hq_ne : q ≠ pB := by rw [hqEq]; change qInt _ _ ≠ C.poly.v ib; rw [← hnext]; exact hti.2.2.1
    refine ⟨hq_ne, fun hd1 => ?_⟩
    have hdpL : dist (C.poly.v (C.poly.prev ia)) (C.poly.v ia) = 1 := by
      have := C.edge_dist_one (C.poly.prev ia); rwa [C.poly.next_prev] at this
    have hqX : q ∈ M.X := (F.hq_sub q hq).1
    have hq_dA : dist (C.poly.v ia) q = 1 := by rw [hqEq]; exact (qInt_dists hdpL).2
    exact hnot_tri ((isTriEdge_iff_exists_common_nb C ia).mpr ⟨q, hqX, hq_dA, by rw [hnext]; exact hd1⟩)
  let ch0 : Finset Plane := match F.sCur with | some u => insert u F.charged | none => F.charged
  let F' : M1OutFrontier M :=
    { proc := insert pB F.proc
      hproc_sub := Finset.insert_subset (C.mem_X ib) F.hproc_sub
      charged := insert F.pCur ch0
      hcharged_sub := Finset.insert_subset (F.hproc_sub F.hp_mem) (by
        dsimp only [ch0]
        cases hs : F.sCur with
        | none => exact F.hcharged_sub
        | some u => exact Finset.insert_subset (F.hs_sub u hs).1 F.hcharged_sub)
      pCur := pB
      hp_mem := Finset.mem_insert_self pB F.proc
      hp_not_ch := by
        rw [Finset.mem_insert]; push Not
        refine ⟨fun h => hpB_not_proc (by change pB ∈ F.proc; rw [h]; exact F.hp_mem), ?_⟩
        dsimp only [ch0]
        cases hs : F.sCur with
        | none => exact hpB_not_ch
        | some u => rw [Finset.mem_insert]; push Not; exact ⟨(hs_not_pB u hs).1.symm, hpB_not_ch⟩
      qLeft := F.qCur
      hq_sub := fun q hq => by
        refine ⟨(F.hq_sub q hq).1, ?_, (hq_not_pB q hq).1⟩
        rw [Finset.mem_insert]; push Not
        refine ⟨fun h => (F.hq_sub q hq).2.1 (h ▸ F.hp_mem), ?_⟩
        dsimp only [ch0]
        cases hs : F.sCur with
        | none => exact (F.hq_sub q hq).2.2
        | some u => rw [Finset.mem_insert]; push Not; exact ⟨F.hqs_ne q u hq hs, (F.hq_sub q hq).2.2⟩ }
  have hsub_def : F.charged ∪ F.deferred ⊆ insert F'.pCur (insOpt F'.qLeft F'.charged) := by
    intro v hv
    have hch_sub : F.charged ⊆ F'.charged := fun w hw => Finset.mem_insert_of_mem (by
      dsimp only [ch0]; cases F.sCur with | none => exact hw | some _ => exact Finset.mem_insert_of_mem hw)
    rcases Finset.mem_union.mp hv with hc | hd
    · exact Finset.mem_insert_of_mem (mem_insOpt_of_mem (hch_sub hc))
    · rcases (mem_deferred_iff F v).mp hd with rfl | hq | hs
      · exact Finset.mem_insert_of_mem (mem_insOpt_of_mem (Finset.mem_insert_self _ _))
      · exact Finset.mem_insert_of_mem (by simp [F', hq, insOpt])
      · exact Finset.mem_insert_of_mem (mem_insOpt_of_mem (Finset.mem_insert_of_mem (by simp [ch0, hs])))
  refine ⟨F', rfl, rfl, rfl, ⟨rfl, ?_, ?_⟩, ?_⟩
  · rw [hprev_b, ← hcov.hpCur]; exact Finset.mem_insert_self _ _
  · intro x hx hne v hv
    have hx_old : x ∈ F.proc := (Finset.mem_insert.mp hx).resolve_left hne
    by_cases hxp : x = F.pCur
    · subst hxp
      rcases Finset.mem_insert.mp (hpA_cov hv) with rfl | hv2
      · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
      · exact Finset.mem_union_left _ (hsub_def hv2)
    · rcases Finset.mem_union.mp (hcov.hcov_inner x hx_old hxp hv) with hcd | hpre
      · exact Finset.mem_union_left _ (hsub_def hcd)
      · rcases Finset.mem_insert.mp (hpA_cov (hcov.hpre_nb hpre)) with rfl | hv2
        · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
        · exact Finset.mem_union_left _ (hsub_def hv2)
  · exact SoundPoolM1Out.paretoMap_from13
      (fun d hd => SoundM1Out.stepFromFrontier pB (C.mem_X ib) hpB_not_proc hpB_not_ch
        hpB_only_pA hpB_ext hs_not_pB hq_not_pB prev_q_alive hprevq hd) hP

/-- 2-hop-free `preSwap` variant of `outer_stepM1_fromFrontier_cov` carrying `preSet : Finset Plane`. -/
theorem outer_stepM1_fromFrontier_wB_cov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hlen : intLen C r = 1)
    (hnot_tri : ¬ isTriEdge M.X C (deg3Idx C r))
    {F : Frontier M} {P : List DP13}
    (hcov : FrontierCov C F (deg3Idx C r)) (hP : SoundPool13 F P)
    (prev_q_alive : Bool) (hprevq : F.qCur.isSome = prev_q_alive)
    (hpB_not_proc : C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r)) ∉ F.proc)
    (hpB_not_ch : C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r)) ∉ F.charged)
    (hpB_only_pA : ∀ x ∈ F.proc, dist x (C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r))) = 1 → x = F.pCur)
    (Sw : Finset Plane)
    (hSw_nb : Sw ⊆ unitNbs M.X (C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r))))
    (hSw_ch : ∀ w ∈ Sw,
      w ∉ insert (C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r))) F.proc ∧
      w ∈ (match F.sCur with | some u => insert u F.charged | none => F.charged))
    (hpB_ext : unitNbs M.X (C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r))) ∩
      ((match F.sCur with | some u => insert u F.charged | none => F.charged) \ Sw) = ∅)
    (hs_not_pB : ∀ u, F.sCur = some u → u ≠ C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r)))
    (hpA_cov : unitNbs M.X F.pCur ⊆
      insert (C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r))) (F.charged ∪ F.deferred)) :
    ∃ F' : M1OutFrontier M,
      F'.proc = insert (C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r))) F.proc ∧
      F'.charged = insert F.pCur ((match F.sCur with | some u => insert u F.charged | none => F.charged) \ Sw) ∧
      F'.pCur = C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r)) ∧
      F'.qLeft = F.qCur ∧
      F'.preSet = Sw ∧
      M1OutCov C F' (deg3Idx C (cycNext (numIntervals_pos C) r)) ∧
      SoundPoolM1Out F' (poolStepM1 prev_q_alive false P) := by
  classical
  let ia := deg3Idx C r
  let ib := deg3Idx C (cycNext (numIntervals_pos C) r)
  let pB := C.poly.v ib
  have hnext : C.poly.next ia = ib := by
    have h1 := intVert_next C r 0
    rw [intVert_zero, show (0 : ℕ) + 1 = intLen C r by omega, intVert_last] at h1
    exact h1
  have hprev_b : C.poly.prev ib = ia := by rw [← hnext, C.poly.prev_next]
  have hq_not_pB : ∀ q, F.qCur = some q → q ≠ pB ∧ dist pB q ≠ 1 := by
    intro q hq
    obtain ⟨htriL, hqEq⟩ := hcov.hq_tri q hq
    have hdegA := deg3Idx_deg C r
    have hti := deg3_unitNbs_of_tri_in C ia hdegA htriL
    have hq_ne : q ≠ pB := by rw [hqEq]; change qInt _ _ ≠ C.poly.v ib; rw [← hnext]; exact hti.2.2.1
    refine ⟨hq_ne, fun hd1 => ?_⟩
    have hdpL : dist (C.poly.v (C.poly.prev ia)) (C.poly.v ia) = 1 := by
      have := C.edge_dist_one (C.poly.prev ia); rwa [C.poly.next_prev] at this
    have hqX : q ∈ M.X := (F.hq_sub q hq).1
    have hq_dA : dist (C.poly.v ia) q = 1 := by rw [hqEq]; exact (qInt_dists hdpL).2
    exact hnot_tri ((isTriEdge_iff_exists_common_nb C ia).mpr ⟨q, hqX, hq_dA, by rw [hnext]; exact hd1⟩)
  let ch0 : Finset Plane := match F.sCur with | some u => insert u F.charged | none => F.charged
  let F' : M1OutFrontier M :=
    { proc := insert pB F.proc
      hproc_sub := Finset.insert_subset (C.mem_X ib) F.hproc_sub
      charged := insert F.pCur (ch0 \ Sw)
      hcharged_sub := Finset.insert_subset (F.hproc_sub F.hp_mem) (Finset.sdiff_subset.trans (by
        dsimp only [ch0]
        cases hs : F.sCur with
        | none => exact F.hcharged_sub
        | some u => exact Finset.insert_subset (F.hs_sub u hs).1 F.hcharged_sub))
      pCur := pB
      hp_mem := Finset.mem_insert_self pB F.proc
      hp_not_ch := by
        rw [Finset.mem_insert]; push Not
        refine ⟨fun h => hpB_not_proc (by change pB ∈ F.proc; rw [h]; exact F.hp_mem), fun h => ?_⟩
        have h1 := (Finset.mem_sdiff.mp h).1
        dsimp only [ch0] at h1
        cases hs : F.sCur with
        | none => rw [hs] at h1; exact hpB_not_ch h1
        | some u => rw [hs, Finset.mem_insert] at h1; rcases h1 with heq | h1; exact hs_not_pB u hs heq.symm; exact hpB_not_ch h1
      qLeft := F.qCur
      hq_sub := fun q hq => by
        refine ⟨(F.hq_sub q hq).1, ?_, (hq_not_pB q hq).1⟩
        rw [Finset.mem_insert]; push Not
        refine ⟨fun h => (F.hq_sub q hq).2.1 (h ▸ F.hp_mem), fun h => ?_⟩
        have h1 := (Finset.mem_sdiff.mp h).1
        dsimp only [ch0] at h1
        cases hs : F.sCur with
        | none => rw [hs] at h1; exact (F.hq_sub q hq).2.2 h1
        | some u => rw [hs, Finset.mem_insert] at h1; rcases h1 with heq | h1; exact F.hqs_ne q u hq hs heq; exact (F.hq_sub q hq).2.2 h1
      preSet := Sw }
  have hsub_def : F.charged ∪ F.deferred ⊆ insert F'.pCur (insOpt F'.qLeft F'.charged) ∪ unitNbs M.X F'.pCur := by
    intro v hv
    by_cases hvw : v ∈ Sw
    · exact Finset.mem_union_right _ (hSw_nb hvw)
    · have hch_sub : ch0 \ Sw ⊆ F'.charged := fun z hz => Finset.mem_insert_of_mem hz
      rcases Finset.mem_union.mp hv with hc | hd
      · have hvc0 : v ∈ ch0 := by dsimp only [ch0]; cases F.sCur with | none => exact hc | some _ => exact Finset.mem_insert_of_mem hc
        exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (mem_insOpt_of_mem (hch_sub (Finset.mem_sdiff.mpr ⟨hvc0, hvw⟩))))
      · rcases (mem_deferred_iff F v).mp hd with rfl | hq | hs
        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (mem_insOpt_of_mem (Finset.mem_insert_self _ _)))
        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (by simp [F', hq, insOpt]))
        · have hvc0 : v ∈ ch0 := by dsimp only [ch0]; rw [hs]; exact Finset.mem_insert_self _ _
          exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (mem_insOpt_of_mem (hch_sub (Finset.mem_sdiff.mpr ⟨hvc0, hvw⟩))))
  refine ⟨F', rfl, rfl, rfl, rfl, rfl, ⟨rfl, ?_, ?_⟩, ?_⟩
  · rw [hprev_b, ← hcov.hpCur]; exact Finset.mem_insert_self _ _
  · intro x hx hne v hv
    have hx_old : x ∈ F.proc := (Finset.mem_insert.mp hx).resolve_left hne
    by_cases hxp : x = F.pCur
    · subst hxp
      rcases Finset.mem_insert.mp (hpA_cov hv) with rfl | hv2
      · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
      · exact hsub_def hv2
    · rcases Finset.mem_union.mp (hcov.hcov_inner x hx_old hxp hv) with hcd | hpre
      · exact hsub_def hcd
      · rcases Finset.mem_insert.mp (hpA_cov (hcov.hpre_nb hpre)) with rfl | hv2
        · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
        · exact hsub_def hv2
  · exact SoundPoolM1Out.paretoMap_from13
      (fun d hd => SoundM1Out.stepFromFrontier_wB pB (C.mem_X ib) hpB_not_proc hpB_not_ch
        hpB_only_pA Sw hSw_ch hpB_ext hs_not_pB hq_not_pB prev_q_alive hprevq hd) hP

/-- 2-hop-free `preSwap` step from `M1InCov C F (deg3Idx C r)` across an `M1` interval `r`
into `M1OutCov C F' (deg3Idx C (r + 1))` via `poolStepM1 true true`! -/
theorem outer_stepM1_fromM1In_wB_cov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hlen : intLen C r = 1)
    (hnot_tri : ¬ isTriEdge M.X C (deg3Idx C r))
    {F : M1InFrontier M} {P : List DP13}
    (hcov : M1InCov C F (deg3Idx C r)) (hP : SoundPoolM1In F P)
    (hpB_not_proc : C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r)) ∉ F.proc)
    (hpB_not_ch : C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r)) ∉ F.charged)
    (hpB_only_pA : ∀ x ∈ F.proc, dist x (C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r))) = 1 → x = F.pCur)
    (Sw : Finset Plane)
    (hSw_nb : Sw ⊆ unitNbs M.X (C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r))))
    (hSw_ch : ∀ w ∈ Sw,
      w ∉ insert (C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r))) F.proc ∧ w ∈ F.charged)
    (hpB_ext : unitNbs M.X (C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r))) ∩ (F.charged \ Sw) = ∅) :
    ∃ F' : M1OutFrontier M,
      F'.proc = insert (C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r))) F.proc ∧
      F'.charged = insert F.pCur (F.charged \ Sw) ∧
      F'.pCur = C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r)) ∧
      F'.qLeft = some F.qSel ∧
      F'.preSet = Sw ∧
      M1OutCov C F' (deg3Idx C (cycNext (numIntervals_pos C) r)) ∧
      SoundPoolM1Out F' (poolStepM1 true true P) := by
  classical
  let ia := deg3Idx C r
  let ib := deg3Idx C (cycNext (numIntervals_pos C) r)
  let pB := C.poly.v ib
  have hnext : C.poly.next ia = ib := by
    have h1 := intVert_next C r 0
    rw [intVert_zero, show (0 : ℕ) + 1 = intLen C r by omega, intVert_last] at h1
    exact h1
  have hprev_b : C.poly.prev ib = ia := by rw [← hnext, C.poly.prev_next]
  have hdegA := deg3Idx_deg C r
  have hti := deg3_unitNbs_of_tri_in C ia hdegA hcov.hq_tri.1
  have hq_dist_pB : dist pB F.qSel ≠ 1 := by
    intro hd1
    have hdpL : dist (C.poly.v (C.poly.prev ia)) (C.poly.v ia) = 1 := by
      have := C.edge_dist_one (C.poly.prev ia); rwa [C.poly.next_prev] at this
    have hq_dA : dist (C.poly.v ia) F.qSel = 1 := by rw [hcov.hq_tri.2]; exact (qInt_dists hdpL).2
    exact hnot_tri ((isTriEdge_iff_exists_common_nb C ia).mpr ⟨F.qSel, F.hproc_sub F.hq_mem, hq_dA, by rw [hnext]; exact hd1⟩)
  have hnbs_pA : unitNbs M.X F.pCur = {C.poly.v (C.poly.prev ia), pB, F.qSel} := by
    dsimp only [pB]; rw [hcov.hpCur, hcov.hq_tri.2, ← hnext]; exact hti.2.2.2.2
  let F' : M1OutFrontier M :=
    { proc := insert pB F.proc
      hproc_sub := Finset.insert_subset (C.mem_X ib) F.hproc_sub
      charged := insert F.pCur (F.charged \ Sw)
      hcharged_sub := Finset.insert_subset (F.hproc_sub F.hp_mem) (Finset.sdiff_subset.trans F.hcharged_sub)
      pCur := pB
      hp_mem := Finset.mem_insert_self pB F.proc
      hp_not_ch := by
        rw [Finset.mem_insert]; push Not
        exact ⟨fun h => hpB_not_proc (by change pB ∈ F.proc; rw [h]; exact F.hp_mem),
          fun h => hpB_not_ch (Finset.mem_sdiff.mp h).1⟩
      qLeft := some F.qSel
      hq_sub := fun q hq => by
        cases hq
        refine ⟨F.hproc_sub F.hq_mem, ?_, fun h => hpB_not_proc (by change pB ∈ F.proc; rw [← h]; exact F.hq_mem)⟩
        rw [Finset.mem_insert]; push Not
        exact ⟨F.hqp_ne, fun h => F.hq_not_ch (Finset.mem_sdiff.mp h).1⟩
      preSet := Sw }
  have hlift : ∀ v, v ∈ insert F.pCur (insert F.qSel F.charged) ∪ unitNbs M.X F.pCur →
      v ∈ insert F'.pCur (insOpt F'.qLeft F'.charged) ∪ unitNbs M.X F'.pCur := by
    intro v hv
    by_cases hvw : v ∈ Sw
    · exact Finset.mem_union_right _ (hSw_nb hvw)
    · rcases Finset.mem_union.mp hv with hL | hR
      · simp only [Finset.mem_insert] at hL
        rcases hL with rfl | rfl | hc
        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (mem_insOpt_of_mem (Finset.mem_insert_self _ _)))
        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (by simp [F', insOpt]))
        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (mem_insOpt_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hc, hvw⟩))))
      · rw [hnbs_pA] at hR; simp only [Finset.mem_insert, Finset.mem_singleton] at hR
        rcases hR with rfl | rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (mem_insOpt_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hcov.hpPrev_ch, hvw⟩))))
        · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (by simp [F', insOpt]))
  refine ⟨F', rfl, rfl, rfl, rfl, rfl, ⟨rfl, ?_, ?_⟩, ?_⟩
  · rw [hprev_b, ← hcov.hpCur]; exact Finset.mem_insert_self _ _
  · intro x hx hne v hv
    have hx_old : x ∈ F.proc := (Finset.mem_insert.mp hx).resolve_left hne
    by_cases hxp : x = F.pCur
    · subst hxp; exact hlift v (Finset.mem_union_right _ hv)
    · exact hlift v (hcov.hcov_inner x hx_old hxp hv)
  · exact SoundPoolM1Out.paretoMap_fromM1In
      (fun d hd => SoundM1Out.stepFromM1In_wB pB (C.mem_X ib) hpB_not_proc hpB_not_ch
        hpB_only_pA Sw hSw_ch hpB_ext hq_dist_pB hd) hP

/-- Close `M1OutCov C F (deg3Idx C r)` into `FrontierCov C F' (deg3Idx C r)` (`qCur = none, sCur = none`)
via `closeM1NonTri` + `chargeXp 1` when entering a non-triangular edge or a second `M1`! -/
theorem outer_closeM1NonTri_chargeXp_cov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C))
    {F : M1OutFrontier M} {P : List DP14}
    (hcov : M1OutCov C F (deg3Idx C r)) (hP : SoundPoolM1Out F P)
    (hwB_free : ∀ wB ∈ unitNbs M.X F.pCur,
      wB ≠ C.poly.v (C.poly.prev (deg3Idx C r)) →
      wB ≠ C.poly.v (C.poly.next (deg3Idx C r)) →
      wB ∉ F.proc ∧ (∀ x ∈ F.proc, dist x wB = 1 → x = F.pCur ∨ F.qLeft = some x ∨ wB ∈ F.preSet))
    (hpN_only_p : ∀ x ∈ F.proc, dist x (C.poly.v (C.poly.next (deg3Idx C r))) = 1 → x = F.pCur) :
    ∃ F' : Frontier M,
      F'.proc = F.proc ∧ F'.pCur = F.pCur ∧ F'.qCur = none ∧ F'.sCur = none ∧ F'.preSet = ∅ ∧
      unitNbs M.X F'.pCur ⊆ insert (C.poly.v (C.poly.next (deg3Idx C r))) F'.charged ∧
      FrontierCov C F' (deg3Idx C r) ∧
      SoundPool13 F' (paretoMap DP13.leBool (fun d => (closeM1NonTri d).chargeXp 1) P) := by
  classical
  let i := deg3Idx C r
  obtain ⟨wB, hwBX, hwB_ne_pP, _, hwB_ne_pN, hwB_nbs⟩ := deg3_exists_unique_intNb C i (deg3Idx_deg C r)
  have hwB_in : wB ∈ unitNbs M.X F.pCur := by rw [hcov.hpCur, hwB_nbs]; simp
  obtain ⟨hwB_not_proc, hwB_only⟩ := hwB_free wB hwB_in hwB_ne_pP hwB_ne_pN
  let F' : Frontier M :=
    { proc := F.proc
      hproc_sub := F.hproc_sub
      charged := insert wB (insOpt F.qLeft F.charged)
      hcharged_sub := Finset.insert_subset hwBX (insOpt_subset F.hcharged_sub (fun q hq => (F.hq_sub q hq).1))
      pCur := F.pCur
      hp_mem := F.hp_mem
      hp_not_ch := by
        rw [Finset.mem_insert]; push Not
        exact ⟨fun h => hwB_not_proc (h ▸ F.hp_mem),
          notMem_insOpt F.hp_not_ch (fun q hq => (F.hq_sub q hq).2.2)⟩
      qCur := none
      sCur := none
      hq_sub := fun _ h => by cases h
      hs_sub := fun _ h => by cases h
      hqs_ne := fun _ _ _ h => by cases h }
  refine ⟨F', rfl, rfl, rfl, rfl, rfl, ?_,
    ⟨hcov.hpCur, Finset.mem_insert_of_mem (mem_insOpt_of_mem hcov.hpPrev_ch),
      (fun _ h => by cases h), Finset.empty_subset _, ?_⟩, ?_⟩
  · intro v hv
    dsimp only [F'] at hv ⊢
    rw [hcov.hpCur, hwB_nbs] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mem_insOpt_of_mem hcov.hpPrev_ch))
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  · intro x hx hne v hv
    refine Finset.mem_union_left _ ?_
    rcases Finset.mem_union.mp (hcov.hcov_inner x hx hne hv) with hL | hR
    · rcases Finset.mem_insert.mp hL with rfl | hch
      · exact Finset.mem_union_right _ ((mem_deferred_iff F' _).mpr (Or.inl rfl))
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hch)
    · rw [hcov.hpCur, hwB_nbs] at hR; simp only [Finset.mem_insert, Finset.mem_singleton] at hR
      rcases hR with rfl | rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (mem_insOpt_of_mem hcov.hpPrev_ch))
      · exact absurd (hpN_only_p x hx (Finset.mem_filter.mp hv).2) hne
      · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  · exact SoundPool13.paretoMap_from14
      (fun d hd => SoundM1Out.closeNonTri_chargeXp wB hwBX hwB_not_proc hwB_only hd) hP

/-- Step directly from `M1OutCov C F (deg3Idx C r)` across a triangular edge `(deg3Idx C r, p₁)`
into an `A5` interval (`FrontierCov C F' (C.poly.next (deg3Idx C r))`) via `poolStepA5FromM1`! -/
theorem outer_stepA5FromM1_cov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C))
    (htri : isTriEdge M.X C (deg3Idx C r))
    {F : M1OutFrontier M} {P : List DP14}
    (hcov : M1OutCov C F (deg3Idx C r)) (hP : SoundPoolM1Out F P)
    (hp1_not_proc : C.poly.v (C.poly.next (deg3Idx C r)) ∉ F.proc)
    (hp1_not_ch : C.poly.v (C.poly.next (deg3Idx C r)) ∉ F.charged)
    (hp1_ne_qL : ∀ q, F.qLeft = some q → q ≠ C.poly.v (C.poly.next (deg3Idx C r)))
    (hp1_only_pB : ∀ x ∈ F.proc, dist x (C.poly.v (C.poly.next (deg3Idx C r))) = 1 → x = F.pCur)
    (hp1_ext : (unitNbs M.X (C.poly.v (C.poly.next (deg3Idx C r))) ∩ insOpt F.qLeft F.charged).card ≤ 1)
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
      FrontierCov C F' (C.poly.next (deg3Idx C r)) ∧
      SoundPool13 F' (poolStepA5FromM1 P) := by
  classical
  let i := deg3Idx C r
  let p1 := C.poly.v (C.poly.next i)
  let qB := qInt (C.poly.v i) p1
  have htri_out := deg3_unitNbs_of_tri_out C i (deg3Idx_deg C r) htri
  have hqB_ne_p1 : qB ≠ p1 := htri_out.2.2.1
  have hnbs_pB : unitNbs M.X F.pCur = {C.poly.v (C.poly.prev i), p1, qB} := by
    rw [hcov.hpCur]; exact htri_out.2.2.2.2
  let F' : Frontier M :=
    { proc := insert p1 F.proc
      hproc_sub := Finset.insert_subset (C.mem_X _) F.hproc_sub
      charged := insert F.pCur (insOpt F.qLeft F.charged)
      hcharged_sub := Finset.insert_subset (F.hproc_sub F.hp_mem)
        (insOpt_subset F.hcharged_sub (fun q hq => (F.hq_sub q hq).1))
      pCur := p1
      hp_mem := Finset.mem_insert_self p1 F.proc
      hp_not_ch := by
        rw [Finset.mem_insert]; push Not
        exact ⟨fun h => hp1_not_proc (by change p1 ∈ F.proc; rw [h]; exact F.hp_mem), notMem_insOpt hp1_not_ch hp1_ne_qL⟩
      qCur := some qB
      sCur := none
      hq_sub := fun q hq => by
        cases hq
        refine ⟨htri, by rw [Finset.mem_insert]; push Not; exact ⟨hqB_ne_p1, hqB_not_proc⟩, ?_⟩
        rw [Finset.mem_insert]; push Not
        exact ⟨fun h => hqB_not_proc (by change qB ∈ F.proc; rw [h]; exact F.hp_mem), notMem_insOpt hqB_not_ch hqB_ne_qL⟩
      hs_sub := fun _ h => by cases h
      hqs_ne := fun _ _ _ h => by cases h }
  refine ⟨F', rfl, rfl, rfl, rfl, ⟨rfl, ?_, ?_, Finset.empty_subset _, ?_⟩, ?_⟩
  · rw [C.poly.prev_next, ← hcov.hpCur]; exact Finset.mem_insert_self _ _
  · intro q hq; cases hq; rw [C.poly.prev_next]; exact ⟨htri, rfl⟩
  · intro x hx hne v hv
    refine Finset.mem_union_left _ ?_
    have hx_old : x ∈ F.proc := (Finset.mem_insert.mp hx).resolve_left hne
    by_cases hxp : x = F.pCur
    · subst hxp
      rw [hnbs_pB] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (mem_insOpt_of_mem hcov.hpPrev_ch))
      · exact Finset.mem_union_right _ ((mem_deferred_iff F' _).mpr (Or.inl rfl))
      · exact Finset.mem_union_right _ ((mem_deferred_iff F' _).mpr (Or.inr (Or.inl rfl)))
    · rcases Finset.mem_union.mp (hcov.hcov_inner x hx_old hxp hv) with hL | hR
      · exact Finset.mem_union_left _ hL
      · rw [hnbs_pB] at hR; simp only [Finset.mem_insert, Finset.mem_singleton] at hR
        rcases hR with rfl | rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (mem_insOpt_of_mem hcov.hpPrev_ch))
        · exact Finset.mem_union_right _ ((mem_deferred_iff F' _).mpr (Or.inl rfl))
        · exact Finset.mem_union_right _ ((mem_deferred_iff F' _).mpr (Or.inr (Or.inl rfl)))
  · exact SoundPool13.paretoMap_from14
      (fun d hd => SoundDP13.stepA5FromM1 p1 qB (C.mem_X _) hp1_not_proc hp1_not_ch hp1_ne_qL
        hp1_only_pB hp1_ext htri hqB_not_proc hqB_ne_p1 hqB_not_ch hqB_ne_qL hqB_only hd ∅ (fun _ h => by cases h)) hP

end Erdos1066.Lower19_72.OuterStepBridge
