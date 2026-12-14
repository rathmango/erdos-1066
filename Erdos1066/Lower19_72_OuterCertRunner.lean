module

public import Erdos1066.Lower19_72_OuterTurnBridge

@[expose] public section

/-!
# Unified Outer-Boundary Junction Coverage & Master Window-Refutation Runner (`19 / 72`)

Zero-`sorry`, zero-`native_decide` master window-refutation engine connecting:
- `OuterWindow.outer_initStart_{none,tri4,m1}` (`la ∈ {0, 1, 2}`),
- `OuterStepBridge.FrontierCov` & `M1OutCov` (unified into `JuncCov`),
- `OuterWindowBridge.window_pool_induction` (multi-interval DP pool induction),
- `OuterClose.outer_closeRight{13,14}_{none,tri4,m1}` (`ra ∈ {0, 1, 2}`),
- `DPEval.JuncFrontier` / `JuncPool` / `SoundJuncPool`!

Provides the single clean entry point `outer_window_refutation` used by every active-rule
refutation theorem in `Lower19_72_RuleCert_*` to derive `¬ RuleOccursEndingAt ... rEnd rule`.
-/

namespace Erdos1066.Lower19_72.OuterCertRunner

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.CertCheck
open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPRun (insOpt)
open Erdos1066.Lower19_72.DPM1
open Erdos1066.Lower19_72.DPRuleCheck hiding poolCloseS13
open Erdos1066.Lower19_72.DPEval
open Erdos1066.Lower19_72.OuterDecomp
open Erdos1066.Lower19_72.OuterWindow
open Erdos1066.Lower19_72.OuterClose
open Erdos1066.Lower19_72.OuterWindowBridge
open Erdos1066.Lower19_72.OuterStepBridge

/-! ## Section 1: Unified `JuncCov` & Executable `closeJuncPoolNonNeg` -/

/-- Unified geometric coverage predicate on a `JuncFrontier M` at boundary vertex `i`
(`tL_out` records whether a live incoming triangle apex is open on a standard frontier). -/
def JuncCov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (i : Fin C.poly.verts.length) (tL_out : Bool) : JuncFrontier M → Prop
  | .std F => FrontierCov C F i ∧ F.qCur.isSome = tL_out
  | .m1 F  => M1OutCov C F i ∧ tL_out = false
  | .m1In F => M1InCov C F i ∧ tL_out = true

/-- Executable right-anchor refutation check on a `JuncPool` (`ra ∈ {0, 1, 2}`). -/
def closeJuncPoolNonNeg (P : JuncPool) (tL_last : Bool) (ra : Nat) : Bool :=
  match P with
  | .std P13 => poolCloseRightAnchor13NonNeg P13 tL_last ra
  | .m1 P14  => poolCloseRightAnchor14NonNeg P14 ra

/-! ## Section 2: Geometric Start-Anchor Initialization (`la ∈ {0, 1, 2}`) with `FrontierCov` -/

/-- On a minimum-degree-3 outer boundary `C`, `dist (v (prev i)) (v (next i)) ≠ 1` at every vertex `i`. -/
theorem dist_prev_next_ne_one {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (i : Fin C.poly.verts.length) :
    dist (C.poly.v (C.poly.prev i)) (C.poly.v (C.poly.next i)) ≠ 1 := by
  have hm4 : 4 ≤ C.poly.verts.length := by
    have h6 := numIntervals_ge_six C
    have hlt : numIntervals C ≤ C.poly.verts.length := by
      unfold numIntervals
      have hsub := Finset.card_le_univ (deg3Set C)
      simpa using hsub
    omega
  have hsh1 : OuterChord.shiftVert C (C.poly.prev i) 1 = i := by
    have h1 := OuterChord.shiftVert_next C (C.poly.prev i) 0
    rw [OuterChord.shiftVert_zero, C.poly.next_prev] at h1; exact h1.symm
  have hsh2 : OuterChord.shiftVert C (C.poly.prev i) 2 = C.poly.next i := by
    have h1 := OuterChord.shiftVert_next C (C.poly.prev i) 1
    rw [hsh1] at h1; exact h1.symm
  rw [← hsh2]
  apply OuterChordBridge.outer_no_chord_of_turn_sum_le M.hX C (fun j => M.deg_ge_three (C.mem_X j))
    (C.poly.prev i) le_rfl (by omega)
  have hIoo : Finset.Ioo 0 2 = {1} := by decide
  rw [hIoo, Finset.sum_singleton, hsh1]
  have hge := outer_vertex_angle_ge_deg M.hX C i
  have hd3 := M.deg_ge_three (C.mem_X i)
  have h2 : (2 : ℝ) ≤ (((unitNbs M.X (C.poly.v i)).card - 1 : ℕ) : ℝ) := by
    have : 2 ≤ (unitNbs M.X (C.poly.v i)).card - 1 := by omega
    exact_mod_cast this
  nlinarith [Real.pi_pos]

/-- Left-anchor `la = 0` (`none`) initialization with arbitrary external `charged0` and
`FrontierCov C F₀ (deg3Idx C r₀)`. -/
theorem outer_initStart_none_cov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r0 : Fin (numIntervals C)) (charged0 : Finset Plane)
    (hch_sub : charged0 ⊆ M.X)
    (hp0_not_ch : C.poly.v (deg3Idx C r0) ∉ charged0)
    (hp1_not_ch : C.poly.v (C.poly.next (deg3Idx C r0)) ∉ charged0)
    (hpPrev_mem_ch : C.poly.v (C.poly.prev (deg3Idx C r0)) ∈ charged0)
    (t0 : Bool)
    (htri0 : t0 = true →
      isTriEdge M.X C (deg3Idx C r0) ∧
      qInt (C.poly.v (deg3Idx C r0)) (C.poly.v (C.poly.next (deg3Idx C r0))) ∉ charged0) :
    ∃ F0 : Frontier M,
      F0.proc = {C.poly.v (deg3Idx C r0)} ∧
      F0.charged = charged0 ∧
      F0.qCur = none ∧
      F0.sCur = none ∧
      F0.preSet = ∅ ∧
      FrontierCov C F0 (deg3Idx C r0) ∧
      SoundPool13 F0 (initStartPool 0 t0).1 := by
  classical
  have hP0 := outer_initStart_none C r0 charged0 hch_sub hp0_not_ch hp1_not_ch t0 htri0
  refine ⟨_, rfl, rfl, rfl, rfl, rfl, ⟨rfl, hpPrev_mem_ch, (fun _ h => by cases h), Finset.empty_subset _, ?_⟩, hP0⟩
  intro x hx hne
  rw [Finset.mem_singleton] at hx
  exact absurd hx hne

/-- Left-anchor `la = 1` (`tri4`) initialization with arbitrary external `charged0` and
`FrontierCov C F₀ (deg3Idx C r₀)`. -/
theorem outer_initStart_tri4_cov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r0 : Fin (numIntervals C)) (charged0 : Finset Plane)
    (hch_sub : charged0 ⊆ M.X)
    (htri_prev : isTriEdge M.X C (C.poly.prev (deg3Idx C r0)))
    (hdeg_prev : (unitNbs M.X (C.poly.v (C.poly.prev (deg3Idx C r0)))).card ≤ 4)
    (hpP_not_ch : C.poly.v (C.poly.prev (deg3Idx C r0)) ∉ charged0)
    (hp0_not_ch : C.poly.v (deg3Idx C r0) ∉ charged0)
    (hp1_not_ch : C.poly.v (C.poly.next (deg3Idx C r0)) ∉ charged0)
    (hqP_not_ch : qInt (C.poly.v (C.poly.prev (deg3Idx C r0))) (C.poly.v (deg3Idx C r0)) ∉ charged0)
    (hpP_nbs_ch :
      unitNbs M.X (C.poly.v (C.poly.prev (deg3Idx C r0))) \
        {C.poly.v (deg3Idx C r0), qInt (C.poly.v (C.poly.prev (deg3Idx C r0))) (C.poly.v (deg3Idx C r0))} ⊆
        charged0)
    (t0 : Bool) :
    ∃ F0 : Frontier M,
      F0.proc = {C.poly.v (deg3Idx C r0), C.poly.v (C.poly.prev (deg3Idx C r0))} ∧
      F0.charged = insert (C.poly.v (C.poly.prev (deg3Idx C r0))) charged0 ∧
      F0.qCur = some (qInt (C.poly.v (C.poly.prev (deg3Idx C r0))) (C.poly.v (deg3Idx C r0))) ∧
      F0.sCur = none ∧
      F0.preSet = ∅ ∧
      FrontierCov C F0 (deg3Idx C r0) ∧
      SoundPool13 F0 (initStartPool 1 t0).1 := by
  classical
  set i0 := deg3Idx C r0
  set pPrev := C.poly.v (C.poly.prev i0)
  set p0 := C.poly.v i0
  set qPrev := qInt pPrev p0
  have hP0 := outer_initStart_tri4 C r0 charged0 hch_sub htri_prev hdeg_prev
    hpP_not_ch hp0_not_ch hp1_not_ch hqP_not_ch t0
  refine ⟨_, rfl, rfl, rfl, rfl, rfl,
    ⟨rfl, Finset.mem_insert_self _ _, (fun q hq => by cases hq; exact ⟨htri_prev, rfl⟩), Finset.empty_subset _, ?_⟩, hP0⟩
  intro x hx hne v hv
  refine Finset.mem_union_left _ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact absurd rfl hne
  · by_cases hv0 : v = p0
    · exact Finset.mem_union_right _ (by unfold Frontier.deferred; simp [hv0, p0, i0])
    · by_cases hvq : v = qPrev
      · exact Finset.mem_union_right _ (by unfold Frontier.deferred; simp [hvq, qPrev, pPrev, p0, i0])
      · exact Finset.mem_union_left _
          (Finset.mem_insert_of_mem (hpP_nbs_ch (Finset.mem_sdiff.mpr ⟨hv, by simp [hv0, hvq]⟩)))

/-- Left-anchor `la = 2` (`m1`) initialization with arbitrary external `charged0` and
`FrontierCov C F₀ (deg3Idx C r₀)`. -/
theorem outer_initStart_m1_cov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r0 : Fin (numIntervals C)) (charged0 : Finset Plane)
    (hch_sub : charged0 ⊆ M.X)
    (hdeg_prev : (unitNbs M.X (C.poly.v (C.poly.prev (deg3Idx C r0)))).card = 3)
    (hpP_not_ch : C.poly.v (C.poly.prev (deg3Idx C r0)) ∉ charged0)
    (hp0_not_ch : C.poly.v (deg3Idx C r0) ∉ charged0)
    (hp1_not_ch : C.poly.v (C.poly.next (deg3Idx C r0)) ∉ charged0)
    (hpP_nbs_ch :
      unitNbs M.X (C.poly.v (C.poly.prev (deg3Idx C r0))) \ {C.poly.v (deg3Idx C r0)} ⊆ charged0)
    (t0 : Bool)
    (htri0 : t0 = true →
      isTriEdge M.X C (deg3Idx C r0) ∧
      qInt (C.poly.v (deg3Idx C r0)) (C.poly.v (C.poly.next (deg3Idx C r0))) ∉ charged0) :
    ∃ F0 : Frontier M,
      F0.proc = {C.poly.v (deg3Idx C r0), C.poly.v (C.poly.prev (deg3Idx C r0))} ∧
      F0.charged = insert (C.poly.v (C.poly.prev (deg3Idx C r0))) charged0 ∧
      F0.qCur = none ∧
      F0.sCur = none ∧
      FrontierCov C F0 (deg3Idx C r0) ∧
      SoundPool13 F0 (initStartPool 2 t0).1 := by
  classical
  set i0 := deg3Idx C r0
  set pPrev := C.poly.v (C.poly.prev i0)
  set p0 := C.poly.v i0
  have hP0 := outer_initStart_m1 C r0 charged0 hch_sub hdeg_prev
    hpP_not_ch hp0_not_ch hp1_not_ch t0 htri0
  refine ⟨_, rfl, rfl, rfl, rfl,
    ⟨rfl, Finset.mem_insert_self _ _, (fun _ h => by cases h), Finset.empty_subset _, ?_⟩, hP0⟩
  intro x hx hne v hv
  refine Finset.mem_union_left _ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact absurd rfl hne
  · by_cases hv0 : v = p0
    · exact Finset.mem_union_right _ (by unfold Frontier.deferred; simp [hv0, p0, i0])
    · exact Finset.mem_union_left _
        (Finset.mem_insert_of_mem (hpP_nbs_ch (Finset.mem_sdiff.mpr ⟨hv, by simp [hv0]⟩)))

/-! ## Section 3: Right-Anchor Closures (`ra ∈ {0, 1, 2}`) from Unified `JuncCov` -/

/-- Immediate right-anchor `ra = 0` (`none`) contradiction on ANY `JuncFrontier` satisfying `JuncCov`! -/
theorem outer_closeJunc_none {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (rEnd : Fin (numIntervals C)) {F : JuncFrontier M} {P : JuncPool} {tL_last : Bool}
    (hcov : JuncCov C (deg3Idx C rEnd) tL_last F)
    (hP : SoundJuncPool F P)
    (hm1_hwB : ∀ (Fm : M1OutFrontier M), F = .m1 Fm →
      let rPrev := cycPrev (numIntervals_pos C) rEnd
      intLen C rPrev = 1 ∧
      (∀ wB ∈ unitNbs M.X Fm.pCur,
        wB ≠ C.poly.v (deg3Idx C rPrev) →
        wB ≠ C.poly.v (C.poly.next (deg3Idx C rEnd)) →
        wB ∉ Fm.proc ∧ (∀ x ∈ Fm.proc, dist x wB = 1 → x = Fm.pCur ∨ Fm.qLeft = some x ∨ wB ∈ Fm.preSet)) ∧
      (∀ x ∈ Fm.proc, dist x (C.poly.v (C.poly.next (deg3Idx C rEnd))) = 1 →
        x = Fm.pCur ∨ C.poly.v (C.poly.next (deg3Idx C rEnd)) ∈ Fm.preSet))
    (hnot_m1In : ∀ Fmi, F ≠ .m1In Fmi)
    (hall : closeJuncPoolNonNeg P tL_last 0 = true) : False := by
  cases F with
  | m1In Fmi => exact absurd rfl (hnot_m1In Fmi)
  | std Fs =>
    cases P with
    | m1 _ => exact hP
    | std P13 =>
      obtain ⟨hfcov, htL⟩ := hcov
      have hq_nb : ∀ q, Fs.qCur = some q → q ∈ unitNbs M.X Fs.pCur := by
        intro q hq
        obtain ⟨htri, hqEq⟩ := hfcov.hq_tri q hq
        have hdp : dist (C.poly.v (C.poly.prev (deg3Idx C rEnd))) (C.poly.v (deg3Idx C rEnd)) = 1 := by
          have := C.edge_dist_one (C.poly.prev (deg3Idx C rEnd)); rwa [C.poly.next_prev] at this
        refine Finset.mem_filter.mpr ⟨(Fs.hq_sub q hq).1, ?_⟩
        rw [hfcov.hpCur, hqEq]; exact (qInt_dists hdp).2
      exact outer_closeRight13_none_preSet C rEnd hfcov.hpCur htL hfcov.hpPrev_ch hq_nb
        hfcov.hpre_nb hfcov.hcov_inner hP hall
  | m1 Fm =>
    cases P with
    | std _ => exact hP
    | m1 P14 =>
      obtain ⟨hmcov, _⟩ := hcov
      obtain ⟨hlen1, hwB_free, hpN_only⟩ := hm1_hwB Fm rfl
      set rPrev := cycPrev (numIntervals_pos C) rEnd
      have hsh : cycShift (numIntervals_pos C) rPrev 1 = rEnd := by
        simpa [cycNext_eq_cycShift_one] using cycNext_cycPrev (numIntervals_pos C) rEnd
      have hpA_eq : C.poly.prev (deg3Idx C rEnd) = deg3Idx C rPrev := by
        have h1 := intLen_eq_one_next_eq C rPrev hlen1
        rw [hsh] at h1
        rw [← h1, C.poly.prev_next]
      have hpA_ch : C.poly.v (deg3Idx C rPrev) ∈ Fm.charged := hpA_eq ▸ hmcov.hpPrev_ch
      exact outer_closeRight14_none C rPrev hlen1 (hsh.symm ▸ hmcov.hpCur) hpA_ch
        (by simpa [hsh] using hwB_free) (by simpa [hsh] using hpN_only) hmcov.hcov_inner hP hall

/-- Immediate right-anchor `ra = 1` (`tri4`) contradiction on ANY `JuncFrontier` satisfying `JuncCov`! -/
theorem outer_closeJunc_tri4 {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (rEnd : Fin (numIntervals C)) {F : JuncFrontier M} {P : JuncPool} {tL_last : Bool}
    (hcov : JuncCov C (deg3Idx C rEnd) tL_last F)
    (hP : SoundJuncPool F P)
    (htri_next : isTriEdge M.X C (deg3Idx C rEnd))
    (hdeg_next : (unitNbs M.X (C.poly.v (C.poly.next (deg3Idx C rEnd)))).card ≤ 4)
    (hstd : ∀ (Fs : Frontier M), F = .std Fs →
      let pNext := C.poly.v (C.poly.next (deg3Idx C rEnd))
      let qNext := qInt (C.poly.v (deg3Idx C rEnd)) pNext
      pNext ∉ Fs.proc ∧ pNext ∉ Fs.charged ∧ (∀ u, Fs.sCur = some u → pNext ≠ u) ∧
      (∀ x ∈ Fs.proc, dist x pNext = 1 → x = Fs.pCur) ∧
      qNext ∉ Fs.proc ∧
      (tL_last = false →
        qNext ∉ Fs.charged ∧ (∀ u, Fs.sCur = some u → qNext ≠ u) ∧
        (∀ x ∈ Fs.proc, dist x qNext = 1 → x = Fs.pCur)) ∧
      (∀ v ∈ unitNbs M.X pNext \ {C.poly.v (deg3Idx C rEnd), qNext},
        ∀ x ∈ insert pNext Fs.proc, dist x v = 1 → x = pNext) ∧
      Fs.preSet = ∅)
    (hm1 : ∀ (Fm : M1OutFrontier M), F = .m1 Fm →
      let rPrev := cycPrev (numIntervals_pos C) rEnd
      let pNext := C.poly.v (C.poly.next (deg3Idx C rEnd))
      let qNext := qInt (C.poly.v (deg3Idx C rEnd)) pNext
      intLen C rPrev = 1 ∧
      pNext ∉ Fm.proc ∧
      (∀ x ∈ Fm.proc, dist x pNext = 1 → x = Fm.pCur) ∧
      qNext ∉ Fm.proc ∧
      (∀ x ∈ Fm.proc, dist x qNext = 1 → x = Fm.pCur ∨ Fm.qLeft = some x))
    (hnot_m1In : ∀ Fmi, F ≠ .m1In Fmi)
    (hall : closeJuncPoolNonNeg P tL_last 1 = true) : False := by
  cases F with
  | m1In Fmi => exact absurd rfl (hnot_m1In Fmi)
  | std Fs =>
    cases P with
    | m1 _ => exact hP
    | std P13 =>
      obtain ⟨hfcov, htL⟩ := hcov
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, hpre_e⟩ := hstd Fs rfl
      have hprev_tri : tL_last = true →
          isTriEdge M.X C (C.poly.prev (deg3Idx C rEnd)) ∧
          Fs.qCur = some (qInt (C.poly.v (C.poly.prev (deg3Idx C rEnd))) (C.poly.v (deg3Idx C rEnd))) := by
        intro ht
        cases hq : Fs.qCur with
        | none => rw [hq] at htL; simp [ht] at htL
        | some q =>
          obtain ⟨htri, hqEq⟩ := hfcov.hq_tri q hq
          exact ⟨htri, by rw [hqEq]⟩
      exact outer_closeRight13_tri4 C rEnd hfcov.hpCur htL hfcov.hpPrev_ch htri_next hdeg_next
        hprev_tri h1 h2 h3 h4 h5 h6 h7 (by simpa [hpre_e] using hfcov.hcov_inner) hP hall
  | m1 Fm =>
    cases P with
    | std _ => exact hP
    | m1 P14 =>
      obtain ⟨hmcov, _⟩ := hcov
      obtain ⟨hlen1, h1, h2, h3, h4⟩ := hm1 Fm rfl
      set rPrev := cycPrev (numIntervals_pos C) rEnd
      have hsh : cycShift (numIntervals_pos C) rPrev 1 = rEnd := by
        simpa [cycNext_eq_cycShift_one] using cycNext_cycPrev (numIntervals_pos C) rEnd
      have hpA_eq : C.poly.prev (deg3Idx C rEnd) = deg3Idx C rPrev := by
        have h := intLen_eq_one_next_eq C rPrev hlen1
        rw [hsh] at h; rw [← h, C.poly.prev_next]
      have hpA_ch : C.poly.v (deg3Idx C rPrev) ∈ Fm.charged := hpA_eq ▸ hmcov.hpPrev_ch
      exact outer_closeRight14_tri4 C rPrev hlen1 (hsh.symm ▸ hmcov.hpCur) hpA_ch
        (hsh.symm ▸ htri_next) (hsh.symm ▸ hdeg_next)
        (by simpa [hsh] using h1) (by simpa [hsh] using h2)
        (by simpa [hsh] using h3) (by simpa [hsh] using h4) hmcov.hcov_inner hP hall

/-- Immediate right-anchor `ra = 2` (`m1`) contradiction on ANY `JuncFrontier` satisfying `JuncCov`! -/
theorem outer_closeJunc_m1 {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (rEnd : Fin (numIntervals C)) {F : JuncFrontier M} {P : JuncPool} {tL_last : Bool}
    (hcov : JuncCov C (deg3Idx C rEnd) tL_last F)
    (hP : SoundJuncPool F P)
    (hnext_m1 : intLen C rEnd = 1)
    (hnot_tri_next : ¬ isTriEdge M.X C (deg3Idx C rEnd))
    (hstd : ∀ (Fs : Frontier M), F = .std Fs →
      let pNext := C.poly.v (C.poly.next (deg3Idx C rEnd))
      pNext ∉ Fs.proc ∧ pNext ∉ Fs.charged ∧ (∀ u, Fs.sCur = some u → pNext ≠ u) ∧
      (∀ x ∈ Fs.proc, dist x pNext = 1 → x = Fs.pCur) ∧
      (∀ v ∈ unitNbs M.X pNext \ {C.poly.v (deg3Idx C rEnd)},
        ∀ x ∈ insert pNext Fs.proc, dist x v = 1 → x = pNext) ∧
      Fs.preSet = ∅)
    (hm1 : ∀ (Fm : M1OutFrontier M), F = .m1 Fm →
      let rPrev := cycPrev (numIntervals_pos C) rEnd
      let pNext := C.poly.v (C.poly.next (deg3Idx C rEnd))
      intLen C rPrev = 1 ∧
      (∀ wB ∈ unitNbs M.X Fm.pCur, wB ≠ C.poly.v (deg3Idx C rPrev) → wB ≠ pNext →
        wB ∉ Fm.proc ∧ (∀ x ∈ Fm.proc, dist x wB = 1 → x = Fm.pCur ∨ Fm.qLeft = some x ∨ wB ∈ Fm.preSet)) ∧
      pNext ∉ Fm.proc ∧ pNext ∉ insOpt Fm.qLeft Fm.charged ∧
      (∀ x ∈ Fm.proc, dist x pNext = 1 → x = Fm.pCur) ∧
      (∀ v ∈ unitNbs M.X pNext \ {Fm.pCur},
        ∀ x ∈ insert pNext Fm.proc, dist x v = 1 → x = pNext))
    (hnot_m1In : ∀ Fmi, F ≠ .m1In Fmi)
    (hall : closeJuncPoolNonNeg P tL_last 2 = true) : False := by
  cases F with
  | m1In Fmi => exact absurd rfl (hnot_m1In Fmi)
  | std Fs =>
    cases P with
    | m1 _ => exact hP
    | std P13 =>
      obtain ⟨hfcov, htL⟩ := hcov
      obtain ⟨h1, h2, h3, h4, h5, hpre_e⟩ := hstd Fs rfl
      have hprev_tri : tL_last = true →
          isTriEdge M.X C (C.poly.prev (deg3Idx C rEnd)) ∧
          Fs.qCur = some (qInt (C.poly.v (C.poly.prev (deg3Idx C rEnd))) (C.poly.v (deg3Idx C rEnd))) := by
        intro ht
        cases hq : Fs.qCur with
        | none => rw [hq] at htL; simp [ht] at htL
        | some q =>
          obtain ⟨htri, hqEq⟩ := hfcov.hq_tri q hq
          exact ⟨htri, by rw [hqEq]⟩
      exact outer_closeRight13_m1 C rEnd hfcov.hpCur htL hfcov.hpPrev_ch hnext_m1 hnot_tri_next
        hprev_tri h1 h2 h3 h4 h5 (by simpa [hpre_e] using hfcov.hcov_inner) hP hall
  | m1 Fm =>
    cases P with
    | std _ => exact hP
    | m1 P14 =>
      obtain ⟨hmcov, _⟩ := hcov
      obtain ⟨hlen1, h1, h2, h3, h4, h5⟩ := hm1 Fm rfl
      set rPrev := cycPrev (numIntervals_pos C) rEnd
      have hsh : cycShift (numIntervals_pos C) rPrev 1 = rEnd := by
        simpa [cycNext_eq_cycShift_one] using cycNext_cycPrev (numIntervals_pos C) rEnd
      have hpA_eq : C.poly.prev (deg3Idx C rEnd) = deg3Idx C rPrev := by
        have h := intLen_eq_one_next_eq C rPrev hlen1
        rw [hsh] at h; rw [← h, C.poly.prev_next]
      have hpA_ch : C.poly.v (deg3Idx C rPrev) ∈ Fm.charged := hpA_eq ▸ hmcov.hpPrev_ch
      exact outer_closeRight14_m1 C rPrev hlen1 (hsh.symm ▸ hnext_m1)
        (hsh.symm ▸ hmcov.hpCur) hpA_ch
        (by simpa [hsh] using h1) (by simpa [hsh] using h2)
        (by simpa [hsh] using h3) (by simpa [hsh] using h4)
        (by simpa [hsh] using h5) hmcov.hcov_inner hP hall

/-! ## Section 4: Master Multi-Interval Window-Refutation Induction Theorem -/

/-- **Master Window-Refutation Runner (`outer_window_refutation`):**
Given a window of `k` consecutive intervals starting at `r0 : Fin (numIntervals C)` and a sequence
of executable DP pools `P : ℕ → JuncPool` with `tL : ℕ → Bool`:
if
1. Step `0` initializes `(F₀, P 0)` with `JuncCov C (deg3Idx C r0) (tL 0) F₀ ∧ SoundJuncPool F₀ (P 0)`,
2. Every interval step `t < k` advances `(F_t, P t)` to `(F_{t+1}, P (t+1))` preserving `JuncCov` and
   `SoundJuncPool` (using `DPEval.poolLeBool` / `shiftPotRun_sound` / `OuterStepBridge` / `OuterRunBridge`),
3. Closing `(F_k, P k)` at `cycShift (numIntervals_pos C) r0 k` derives `False`,
then **`False`**! -/
theorem outer_window_refutation {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r0 : Fin (numIntervals C)) (k : ℕ)
    (P : ℕ → JuncPool) (tL : ℕ → Bool)
    (hinit : ∃ F0 : JuncFrontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 0)) (tL 0) F0 ∧
      SoundJuncPool F0 (P 0))
    (hstep : ∀ t < k, ∀ F : JuncFrontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) (tL t) F →
      SoundJuncPool F (P t) →
      ∃ F' : JuncFrontier M,
        JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) (tL (t + 1)) F' ∧
        SoundJuncPool F' (P (t + 1)))
    (hclose : ∀ Fk : JuncFrontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 k)) (tL k) Fk →
      SoundJuncPool Fk (P k) → False) : False := by
  have hind : ∀ t ≤ k, ∃ Ft : JuncFrontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) (tL t) Ft ∧
      SoundJuncPool Ft (P t) := by
    intro t
    induction t with
    | zero => intro _; exact hinit
    | succ t' ih =>
      intro hle
      obtain ⟨Ft', hcov', hP'⟩ := ih (by omega)
      exact hstep t' (by omega) Ft' hcov' hP'
  obtain ⟨Fk, hcov_k, hP_k⟩ := hind k le_rfl
  exact hclose Fk hcov_k hP_k

end Erdos1066.Lower19_72.OuterCertRunner
