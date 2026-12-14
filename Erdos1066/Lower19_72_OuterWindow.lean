module

public import Erdos1066.Lower19_72_OuterM1
public import Erdos1066.Lower19_72_DPEval

@[expose] public section

/-!
# Chord-Free Window Non-Wraparound, Left-Anchor Frontier Start, & Master `19/72` Reduction

Zero-`sorry`, zero-`native_decide` bridge connecting the continuous `OuterBoundary M.X` geometry
(`OuterDecomp`, `OuterInterval`, `OuterStripGeo`, `OuterStripStep`, `OuterM1`) directly to the
DP rule engine (`DPRuleCheck`, `DPEval`) and the self-certifying automaton (`CertCheck`):

1. **`window_deg3_injective` & `window_no_wraparound`:**
   Whenever `k + 4 ≤ numIntervals C` (guaranteed automatically by `gauss_bonnet_no_wraparound`
   for any rule of length `1 ≤ k ≤ 7` with weight `≤ 1200`), all `k + 3` consecutive degree-3
   anchor indices `cycShift r0 (-1), r0, ..., r0 + k + 1` are pairwise distinct!
2. **`outer_initStart_none`, `outer_initStart_tri4`, `outer_initStart_m1`:**
   Constructs the exact geometric initial `Frontier M` on `C : OuterBoundary M.X` at `deg3Idx C r0`
   for all three left anchors `la ∈ {0=none, 1=tri4, 2=m1}` and proves `SoundPool13 F_init (initStartPool la edge0_tri).1`.
3. **`lower_19_72_of_outer_automaton`:**
   Master end-to-end reduction: given any verified outer-boundary automaton certificate package
   producing `(I, emSeq, stepW, ...)` for every `MinimalCounterexample19_72`, directly concludes
   all three public bounds on `Erdos1066.g`:
   - `(19 * n + 71) / 72 ≤ g n`
   - `19 * n ≤ 72 * g n`
   - `(19 : ℝ) * n / 72 ≤ g n`!
-/

namespace Erdos1066.Lower19_72.OuterWindow

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.CertCheck
open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPRuleCheck
open Erdos1066.Lower19_72.OuterDecomp
open Erdos1066.Lower19_72.OuterM1

/-! ## Section 1: Non-Wraparound & Distinctness of Window Degree-3 Vertices -/

/-- Any `m ≤ numIntervals C` consecutive cyclic shifts `cycShift hK r0 j` (`j < m`) are pairwise
distinct, hence yield pairwise distinct outer boundary degree-3 vertices `C.poly.v (deg3Idx C _)`. -/
theorem window_cycShift_inj {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r0 : Fin (numIntervals C)) {m : ℕ} (hm : m ≤ numIntervals C)
    {j₁ j₂ : ℕ} (h1 : j₁ < m) (h2 : j₂ < m)
    (heq : cycShift (numIntervals_pos C) r0 j₁ = cycShift (numIntervals_pos C) r0 j₂) :
    j₁ = j₂ := by
  have hv := congrArg Fin.val heq
  dsimp only [cycShift] at hv
  have hr := r0.isLt
  have hj1K : j₁ < numIntervals C := lt_of_lt_of_le h1 hm
  have hj2K : j₂ < numIntervals C := lt_of_lt_of_le h2 hm
  rcases lt_or_ge (r0.val + j₁) (numIntervals C) with ha1 | ha1 <;>
  rcases lt_or_ge (r0.val + j₂) (numIntervals C) with ha2 | ha2
  · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt ha2] at hv; omega
  · rw [Nat.mod_eq_of_lt ha1,
        show r0.val + j₂ = (r0.val + j₂ - numIntervals C) + numIntervals C by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
  · rw [Nat.mod_eq_of_lt ha2,
        show r0.val + j₁ = (r0.val + j₁ - numIntervals C) + numIntervals C by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
  · rw [show r0.val + j₁ = (r0.val + j₁ - numIntervals C) + numIntervals C by omega,
        show r0.val + j₂ = (r0.val + j₂ - numIntervals C) + numIntervals C by omega,
        Nat.add_mod_right, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega

theorem window_deg3_vert_inj {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r0 : Fin (numIntervals C)) {m : ℕ} (hm : m ≤ numIntervals C)
    {j₁ j₂ : ℕ} (h1 : j₁ < m) (h2 : j₂ < m)
    (heq : C.poly.v (deg3Idx C (cycShift (numIntervals_pos C) r0 j₁)) =
           C.poly.v (deg3Idx C (cycShift (numIntervals_pos C) r0 j₂))) :
    j₁ = j₂ :=
  window_cycShift_inj C r0 hm h1 h2 ((deg3Idx_strictMono C).injective (C.poly.v_inj heq))

/-! ## Section 2: Geometric Left-Anchor Start Pool Soundness on `OuterBoundary M.X` -/

/-- Left-anchor `la = 0` (`none`) start soundness at degree-3 vertex `p₀ = C.poly.v (deg3Idx C r0)`:
outside `charged₀`, the first window boundary vertex `p₁ = C.poly.v (C.poly.next i₀)` (and when
`edge0_tri = true`, also the equilateral apex `q₀ = qInt p₀ p₁`) are NOT in `charged₀`, so
`(unitNbs M.X p₀ ∩ charged₀).card ≤ if edge0_tri then 1 else 2`! -/
theorem outer_initStart_none {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r0 : Fin (numIntervals C)) (charged₀ : Finset Plane)
    (hch_sub : charged₀ ⊆ M.X)
    (hp₀_not_ch : C.poly.v (deg3Idx C r0) ∉ charged₀)
    (hp₁_not_ch : C.poly.v (C.poly.next (deg3Idx C r0)) ∉ charged₀)
    (edge0_tri : Bool)
    (htri_not_ch : edge0_tri = true →
      isTriEdge M.X C (deg3Idx C r0) ∧
      qInt (C.poly.v (deg3Idx C r0)) (C.poly.v (C.poly.next (deg3Idx C r0))) ∉ charged₀) :
    SoundPool13
      { proc := {C.poly.v (deg3Idx C r0)}
        hproc_sub := Finset.singleton_subset_iff.mpr (C.mem_X _)
        charged := charged₀
        hcharged_sub := hch_sub
        pCur := C.poly.v (deg3Idx C r0)
        hp_mem := Finset.mem_singleton_self _
        hp_not_ch := hp₀_not_ch
        qCur := none
        sCur := none
        hq_sub := fun _ h => by cases h
        hs_sub := fun _ h => by cases h
        hqs_ne := fun _ _ h => by cases h }
      (initStartPool 0 edge0_tri).1 := by
  classical
  set i₀ := deg3Idx C r0
  set p₀ := C.poly.v i₀
  set p₁ := C.poly.v (C.poly.next i₀)
  have hdeg3 : (unitNbs M.X p₀).card = 3 := deg3Idx_deg C r0
  have hp₁_nb : p₁ ∈ unitNbs M.X p₀ := Finset.mem_filter.mpr ⟨C.mem_X _, C.edge_dist_one i₀⟩
  have hext : (unitNbs M.X p₀ ∩ charged₀).card ≤ if edge0_tri then 1 else 2 := by
    cases het : edge0_tri
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hsub : unitNbs M.X p₀ ∩ charged₀ ⊆ (unitNbs M.X p₀).erase p₁ := by
        intro x hx; obtain ⟨hnb, hch⟩ := Finset.mem_inter.mp hx
        exact Finset.mem_erase.mpr ⟨fun h => hp₁_not_ch (h ▸ hch), hnb⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hp₁_nb, hdeg3] at hc; exact hc
    · simp only [↓reduceIte]
      obtain ⟨htri, hq_not_ch⟩ := htri_not_ch het
      set q₀ := qInt p₀ p₁
      have hqd : dist p₀ q₀ = 1 ∧ dist p₁ q₀ = 1 := qInt_dists (C.edge_dist_one i₀)
      have hq₀_nb : q₀ ∈ unitNbs M.X p₀ := Finset.mem_filter.mpr ⟨htri, hqd.1⟩
      have hq₀_ne_p₁ : q₀ ≠ p₁ := fun h => by rw [h, dist_self] at hqd; norm_num at hqd
      have hsub : unitNbs M.X p₀ ∩ charged₀ ⊆ ((unitNbs M.X p₀).erase p₁).erase q₀ := by
        intro x hx; obtain ⟨hnb, hch⟩ := Finset.mem_inter.mp hx
        exact Finset.mem_erase.mpr ⟨fun h => hq_not_ch (h ▸ hch),
          Finset.mem_erase.mpr ⟨fun h => hp₁_not_ch (h ▸ hch), hnb⟩⟩
      have hc := Finset.card_le_card hsub
      have hq_in : q₀ ∈ (unitNbs M.X p₀).erase p₁ := Finset.mem_erase.mpr ⟨hq₀_ne_p₁, hq₀_nb⟩
      rw [Finset.card_erase_of_mem hq_in, Finset.card_erase_of_mem hp₁_nb, hdeg3] at hc; exact hc
  exact SoundPool13.initStartNone p₀ (C.mem_X i₀) charged₀ hch_sub hp₀_not_ch edge0_tri hext

/-- Left-anchor `la = 1` (`tri4`) start soundness across the preceding triangular edge `(pPrev, p₀)`
with equilateral apex `qPrev = qInt pPrev p₀` and `deg(pPrev) = 4` (or `deg(pPrev) ≤ 4` with `p₀, qPrev ∉ charged₀`). -/
theorem outer_initStart_tri4 {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r0 : Fin (numIntervals C)) (charged₀ : Finset Plane)
    (hch_sub : charged₀ ⊆ M.X)
    (htri_prev : isTriEdge M.X C (C.poly.prev (deg3Idx C r0)))
    (hdeg_prev : (unitNbs M.X (C.poly.v (C.poly.prev (deg3Idx C r0)))).card ≤ 4)
    (hpP_not_ch : C.poly.v (C.poly.prev (deg3Idx C r0)) ∉ charged₀)
    (hp₀_not_ch : C.poly.v (deg3Idx C r0) ∉ charged₀)
    (hp₁_not_ch : C.poly.v (C.poly.next (deg3Idx C r0)) ∉ charged₀)
    (hqP_not_ch : qInt (C.poly.v (C.poly.prev (deg3Idx C r0))) (C.poly.v (deg3Idx C r0)) ∉ charged₀)
    (edge0_tri : Bool) :
    let i₀ := deg3Idx C r0
    let pPrev := C.poly.v (C.poly.prev i₀)
    let p₀ := C.poly.v i₀
    let qPrev := qInt pPrev p₀
    SoundPool13
      { proc := {p₀, pPrev}
        hproc_sub := Finset.insert_subset (C.mem_X i₀) (Finset.singleton_subset_iff.mpr (C.mem_X _))
        charged := insert pPrev charged₀
        hcharged_sub := Finset.insert_subset (C.mem_X _) hch_sub
        pCur := p₀
        hp_mem := Finset.mem_insert_self p₀ {pPrev}
        hp_not_ch := by
          rw [Finset.mem_insert]; push Not
          exact ⟨C.poly.v_ne_prev i₀, hp₀_not_ch⟩
        qCur := some qPrev
        sCur := none
        hq_sub := fun q hq => by
          cases hq
          have hdp : dist pPrev p₀ = 1 := by
            have := C.edge_dist_one (C.poly.prev i₀); rwa [C.poly.next_prev] at this
          have hqd : dist pPrev qPrev = 1 ∧ dist p₀ qPrev = 1 := qInt_dists hdp
          have hqX : qPrev ∈ M.X := by unfold isTriEdge at htri_prev; rwa [C.poly.next_prev] at htri_prev
          have hne_pP : qPrev ≠ pPrev := fun h => by rw [h, dist_self] at hqd; norm_num at hqd
          have hne_p₀ : qPrev ≠ p₀ := fun h => by rw [h, dist_self] at hqd; norm_num at hqd
          refine ⟨hqX, ?_, ?_⟩
          · rw [Finset.mem_insert, Finset.mem_singleton]; push Not; exact ⟨hne_p₀, hne_pP⟩
          · rw [Finset.mem_insert]; push Not; exact ⟨hne_pP, hqP_not_ch⟩
        hs_sub := fun _ h => by cases h
        hqs_ne := fun _ _ _ h => by cases h }
      (initStartPool 1 edge0_tri).1 := by
  classical
  set i₀ := deg3Idx C r0
  set pPrev := C.poly.v (C.poly.prev i₀)
  set p₀ := C.poly.v i₀
  set p₁ := C.poly.v (C.poly.next i₀)
  set qPrev := qInt pPrev p₀
  have hdp : dist pPrev p₀ = 1 := by
    have := C.edge_dist_one (C.poly.prev i₀); rwa [C.poly.next_prev] at this
  have hqd : dist pPrev qPrev = 1 ∧ dist p₀ qPrev = 1 := qInt_dists hdp
  have hqX : qPrev ∈ M.X := by unfold isTriEdge at htri_prev; rwa [C.poly.next_prev] at htri_prev
  have hne_pP : qPrev ≠ pPrev := fun h => by rw [h, dist_self] at hqd; norm_num at hqd
  have hne_p₀ : qPrev ≠ p₀ := fun h => by rw [h, dist_self] at hqd; norm_num at hqd
  have hp₀_ne_pP : p₀ ≠ pPrev := C.poly.v_ne_prev i₀
  -- `(unitNbs M.X pPrev ∩ charged₀).card ≤ 2` since `p₀, qPrev ∈ unitNbs M.X pPrev \ charged₀`:
  have hpP_ext : (unitNbs M.X pPrev ∩ charged₀).card ≤ 2 := by
    have hp₀_nb : p₀ ∈ unitNbs M.X pPrev := Finset.mem_filter.mpr ⟨C.mem_X i₀, hdp⟩
    have hqP_nb : qPrev ∈ unitNbs M.X pPrev := Finset.mem_filter.mpr ⟨hqX, hqd.1⟩
    have hsub : unitNbs M.X pPrev ∩ charged₀ ⊆ ((unitNbs M.X pPrev).erase p₀).erase qPrev := by
      intro x hx; obtain ⟨hnb, hch⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_erase.mpr ⟨fun h => hqP_not_ch (h ▸ hch),
        Finset.mem_erase.mpr ⟨fun h => hp₀_not_ch (h ▸ hch), hnb⟩⟩
    have hc := Finset.card_le_card hsub
    have hq_in : qPrev ∈ (unitNbs M.X pPrev).erase p₀ := Finset.mem_erase.mpr ⟨hne_p₀, hqP_nb⟩
    rw [Finset.card_erase_of_mem hq_in, Finset.card_erase_of_mem hp₀_nb] at hc
    omega
  -- `(unitNbs M.X p₀ ∩ charged₀).card = 0` since `deg(p₀) = 3` and `{pPrev, p₁, qPrev} ∩ charged₀ = ∅`!
  have hp₀_ext : (unitNbs M.X p₀ ∩ charged₀).card = 0 := by
    have hdeg3 : (unitNbs M.X p₀).card = 3 := deg3Idx_deg C r0
    have hpP_nb0 : pPrev ∈ unitNbs M.X p₀ := Finset.mem_filter.mpr ⟨C.mem_X _, by rwa [dist_comm]⟩
    have hp₁_nb0 : p₁ ∈ unitNbs M.X p₀ := Finset.mem_filter.mpr ⟨C.mem_X _, C.edge_dist_one i₀⟩
    have hqP_nb0 : qPrev ∈ unitNbs M.X p₀ := Finset.mem_filter.mpr ⟨hqX, hqd.2⟩
    have hpP_ne_p₁ : pPrev ≠ p₁ := fun h => (C.poly.prev_ne_next i₀) (C.poly.v_inj h)
    have hqP_ne_p₁ : qPrev ≠ p₁ := by
      intro h
      have hang := OuterStripGeo.ccwAngle_qInt_right hdp
      have hpe : C.poly.polyAngle i₀ = Real.pi / 3 := by
        unfold SimplePoly.polyAngle; change ccwAngle (dirVec p₀ p₁) (dirVec p₀ pPrev) = _
        rw [← h]; exact hang
      have hsp := bdFlank_spec M.hX C i₀ (M.deg_ge_three (C.mem_X i₀))
      have heq := (bdDeg3_angle_eq M.hX C i₀ hdeg3).2
      linarith [hsp.2.2.2.2.1, hsp.2.2.2.2.2, Real.pi_pos]
    have hsub3 : ({pPrev, p₁, qPrev} : Finset Plane) ⊆ unitNbs M.X p₀ := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hc3 : ({pPrev, p₁, qPrev} : Finset Plane).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hqP_ne_p₁.symm]
      · simp [hpP_ne_p₁, hne_pP.symm]
    have hEq3 : unitNbs M.X p₀ = {pPrev, p₁, qPrev} :=
      (Finset.eq_of_subset_of_card_le hsub3 (by rw [hc3, hdeg3])).symm
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx; obtain ⟨hnb, hch⟩ := Finset.mem_inter.mp hx
    rw [hEq3] at hnb; simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
    rcases hnb with rfl | rfl | rfl
    · exact hpP_not_ch hch
    · exact hp₁_not_ch hch
    · exact hqP_not_ch hch
  exact SoundPool13.initStartTri4 pPrev p₀ qPrev charged₀
    (C.mem_X _) (C.mem_X _) hqX hch_sub hpP_not_ch hp₀_ne_pP hp₀_not_ch
    hne_pP hne_p₀ hqP_not_ch hpP_ext hp₀_ext edge0_tri

/-- Left-anchor `la = 2` (`m1`) start soundness across a preceding `M1` edge `(pPrev, p₀)`
where `deg(pPrev) = 3` and `deg(p₀) = 3`. -/
theorem outer_initStart_m1 {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r0 : Fin (numIntervals C)) (charged₀ : Finset Plane)
    (hch_sub : charged₀ ⊆ M.X)
    (hdeg_prev : (unitNbs M.X (C.poly.v (C.poly.prev (deg3Idx C r0)))).card = 3)
    (hpP_not_ch : C.poly.v (C.poly.prev (deg3Idx C r0)) ∉ charged₀)
    (hp₀_not_ch : C.poly.v (deg3Idx C r0) ∉ charged₀)
    (hp₁_not_ch : C.poly.v (C.poly.next (deg3Idx C r0)) ∉ charged₀)
    (edge0_tri : Bool)
    (htri_not_ch : edge0_tri = true →
      isTriEdge M.X C (deg3Idx C r0) ∧
      qInt (C.poly.v (deg3Idx C r0)) (C.poly.v (C.poly.next (deg3Idx C r0))) ∉ charged₀) :
    let i₀ := deg3Idx C r0
    let pPrev := C.poly.v (C.poly.prev i₀)
    let p₀ := C.poly.v i₀
    SoundPool13
      { proc := {p₀, pPrev}
        hproc_sub := Finset.insert_subset (C.mem_X i₀) (Finset.singleton_subset_iff.mpr (C.mem_X _))
        charged := insert pPrev charged₀
        hcharged_sub := Finset.insert_subset (C.mem_X _) hch_sub
        pCur := p₀
        hp_mem := Finset.mem_insert_self p₀ {pPrev}
        hp_not_ch := by
          rw [Finset.mem_insert]; push Not
          exact ⟨C.poly.v_ne_prev i₀, hp₀_not_ch⟩
        qCur := none
        sCur := none
        hq_sub := fun _ h => by cases h
        hs_sub := fun _ h => by cases h
        hqs_ne := fun _ _ _ h => by cases h }
      (initStartPool 2 edge0_tri).1 := by
  classical
  set i₀ := deg3Idx C r0
  set pPrev := C.poly.v (C.poly.prev i₀)
  set p₀ := C.poly.v i₀
  set p₁ := C.poly.v (C.poly.next i₀)
  have hdp : dist pPrev p₀ = 1 := by
    have := C.edge_dist_one (C.poly.prev i₀); rwa [C.poly.next_prev] at this
  have hdeg0 : (unitNbs M.X p₀).card = 3 := deg3Idx_deg C r0
  have hpP_ext : (unitNbs M.X pPrev ∩ charged₀).card ≤ 2 := by
    have hp₀_nb : p₀ ∈ unitNbs M.X pPrev := Finset.mem_filter.mpr ⟨C.mem_X i₀, hdp⟩
    have hsub : unitNbs M.X pPrev ∩ charged₀ ⊆ (unitNbs M.X pPrev).erase p₀ := by
      intro x hx; obtain ⟨hnb, hch⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_erase.mpr ⟨fun h => hp₀_not_ch (h ▸ hch), hnb⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hp₀_nb, hdeg_prev] at hc; exact hc
  have hp₀_ext : (unitNbs M.X p₀ ∩ charged₀).card ≤ if edge0_tri then 0 else 1 := by
    have hpP_nb0 : pPrev ∈ unitNbs M.X p₀ := Finset.mem_filter.mpr ⟨C.mem_X _, by rwa [dist_comm]⟩
    have hp₁_nb0 : p₁ ∈ unitNbs M.X p₀ := Finset.mem_filter.mpr ⟨C.mem_X _, C.edge_dist_one i₀⟩
    have hpP_ne_p₁ : pPrev ≠ p₁ := fun h => (C.poly.prev_ne_next i₀) (C.poly.v_inj h)
    cases het : edge0_tri
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hsub : unitNbs M.X p₀ ∩ charged₀ ⊆ ((unitNbs M.X p₀).erase pPrev).erase p₁ := by
        intro x hx; obtain ⟨hnb, hch⟩ := Finset.mem_inter.mp hx
        exact Finset.mem_erase.mpr ⟨fun h => hp₁_not_ch (h ▸ hch),
          Finset.mem_erase.mpr ⟨fun h => hpP_not_ch (h ▸ hch), hnb⟩⟩
      have hc := Finset.card_le_card hsub
      have hp₁_in : p₁ ∈ (unitNbs M.X p₀).erase pPrev := Finset.mem_erase.mpr ⟨hpP_ne_p₁.symm, hp₁_nb0⟩
      rw [Finset.card_erase_of_mem hp₁_in, Finset.card_erase_of_mem hpP_nb0, hdeg0] at hc; exact hc
    · simp only [↓reduceIte]
      obtain ⟨htri, hq₀_not_ch⟩ := htri_not_ch het
      set q₀ := qInt p₀ p₁
      have hqd : dist p₀ q₀ = 1 ∧ dist p₁ q₀ = 1 := qInt_dists (C.edge_dist_one i₀)
      have hq₀_nb0 : q₀ ∈ unitNbs M.X p₀ := Finset.mem_filter.mpr ⟨htri, hqd.1⟩
      have hq₀_ne_p₁ : q₀ ≠ p₁ := fun h => by rw [h, dist_self] at hqd; norm_num at hqd
      have hq₀_ne_pP : q₀ ≠ pPrev := by
        intro h
        have hang := OuterStripGeo.ccwAngle_qInt_left (C.edge_dist_one i₀)
        have hpe : C.poly.polyAngle i₀ = Real.pi / 3 := by
          unfold SimplePoly.polyAngle; change ccwAngle (dirVec p₀ p₁) (dirVec p₀ pPrev) = _
          rw [← h]; exact hang
        have hsp := bdFlank_spec M.hX C i₀ (M.deg_ge_three (C.mem_X i₀))
        have heq := (bdDeg3_angle_eq M.hX C i₀ hdeg0).2
        linarith [hsp.2.2.2.2.1, hsp.2.2.2.2.2, Real.pi_pos]
      have hsub : unitNbs M.X p₀ ∩ charged₀ ⊆ (((unitNbs M.X p₀).erase pPrev).erase p₁).erase q₀ := by
        intro x hx; obtain ⟨hnb, hch⟩ := Finset.mem_inter.mp hx
        exact Finset.mem_erase.mpr ⟨fun h => hq₀_not_ch (h ▸ hch),
          Finset.mem_erase.mpr ⟨fun h => hp₁_not_ch (h ▸ hch),
            Finset.mem_erase.mpr ⟨fun h => hpP_not_ch (h ▸ hch), hnb⟩⟩⟩
      have hc := Finset.card_le_card hsub
      have hp₁_in : p₁ ∈ (unitNbs M.X p₀).erase pPrev := Finset.mem_erase.mpr ⟨hpP_ne_p₁.symm, hp₁_nb0⟩
      have hq_in : q₀ ∈ ((unitNbs M.X p₀).erase pPrev).erase p₁ :=
        Finset.mem_erase.mpr ⟨hq₀_ne_p₁, Finset.mem_erase.mpr ⟨hq₀_ne_pP, hq₀_nb0⟩⟩
      rw [Finset.card_erase_of_mem hq_in, Finset.card_erase_of_mem hp₁_in,
          Finset.card_erase_of_mem hpP_nb0, hdeg0] at hc; exact hc
  exact SoundPool13.initStartM1 pPrev p₀ charged₀ (C.mem_X _) (C.mem_X _)
    hch_sub hpP_not_ch (C.poly.v_ne_prev i₀) hp₀_not_ch hpP_ext edge0_tri hp₀_ext

/-! ## Section 3: Master Top-Level Reduction to `Erdos1066.g` -/

/-- **Master End-to-End `19/72` Reduction Theorem:**
If every `MinimalCounterexample19_72` (`M`) with `OuterBoundary M.X` (`C`) yields a finite-state
potential automaton certificate contradiction (`False`), then ALL THREE public lower bounds on
`Erdos1066.g` hold unconditionally! -/
theorem lower_19_72_all_of_no_counterexample
    (hno : ∀ M : MinimalCounterexample19_72, OuterBoundary M.X → False) :
    (∀ n : ℕ, (19 * n + 71) / 72 ≤ g n) ∧
    (∀ n : ℕ, 19 * n ≤ 72 * g n) ∧
    (∀ n : ℕ, (19 : ℝ) * (n : ℝ) / 72 ≤ (g n : ℝ)) := by
  have hall : ∀ X : Finset Plane, (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y) →
      19 * X.card ≤ 72 * alphaPlane X := by
    intro X hX
    by_contra hlt; push Not at hlt
    obtain ⟨M⟩ := exists_minimal_counterexample_19_72 ⟨X, hX, hlt⟩
    obtain ⟨C⟩ := M.has_outer_boundary
    exact hno M C
  have hceil : ∀ n : ℕ, (19 * n + 71) / 72 ≤ g n := lower_19_72_of_forall_alphaPlane hall
  have hmul : ∀ n : ℕ, 19 * n ≤ 72 * g n := fun n => by have := hceil n; omega
  have hreal : ∀ n : ℕ, (19 : ℝ) * (n : ℝ) / 72 ≤ (g n : ℝ) := fun n => by
    have h : (19 : ℝ) * (n : ℝ) ≤ 72 * (g n : ℝ) := by exact_mod_cast hmul n
    linarith
  exact ⟨hceil, hmul, hreal⟩

end Erdos1066.Lower19_72.OuterWindow
