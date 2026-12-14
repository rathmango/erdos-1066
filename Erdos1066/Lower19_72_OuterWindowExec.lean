module

public import Erdos1066.Lower19_72_OuterWindowRefute

@[expose] public section

/-!
# Outer-Boundary Window Execution Invariant & Lifecycle Bridges (`19 / 72`)

Zero-`sorry`, zero-`native_decide` window execution foundation connecting
`OuterWindowRefute.ruleDirectWitness_refutes` to `OuterCertRunner`, `OuterPreSwap`,
`OuterIntervalDP`, `OuterRunFix`, and `OuterChordApply`:

1. **Section 1 (`winBaseIdx`, `winOffExt`, `blockOf`, & Length/Angle Primitives):**
   Exact indexing alignment with `OuterWindowRefute` plus `intLen_add_five_le_verts_length`
   and `walkAngle_pred_sub_le` (`≤ 2π/3`).
2. **Section 2 (`singleBlock_dist_gt_one_of_deep` & Canonical Shared-`q0` Normalization):**
   Proves `1 < dist (v (deg3Idx C r)) y` for every `.deep` `RightEndpoint` `y` of any non-`M1`
   interval `r` with `intTEff C r ≤ 5π/6`, plus descending/ascending canonicalization of shared `q0`
   apices (`rightEndpoint_min_rep`, `leftEndpoint_max_rep`).
3. **Section 3 (`futureSelSet`, `WinInv`, & Zero-Cost `preSwap` Cleanup):**
   Unified window invariant `WinInv` tracking `OwnedBefore`, `Disjoint charged futureSelSet`,
   `qCur`/`sCur`/`preSet` discipline, and `M1OutFrontier` `hm1_pre`, together with automatic
   `preSwap` future-set erasure (`frontierCov_erase_futureSel`, `m1OutCov_erase_futureSel`,
   `m1InCov_erase_futureSel`).
-/

namespace Erdos1066.Lower19_72.OuterWindowExec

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
open Erdos1066.Lower19_72.DPRun (insOpt)
open Erdos1066.Lower19_72.DPM1
open Erdos1066.Lower19_72.DPRuleCheck hiding poolCloseS13
open Erdos1066.Lower19_72.DPEval
open Erdos1066.Lower19_72.OuterDecomp
open Erdos1066.Lower19_72.OuterChord
open Erdos1066.Lower19_72.OuterInterval
open Erdos1066.Lower19_72.OuterStripGeo
open Erdos1066.Lower19_72.OuterClose
open Erdos1066.Lower19_72.OuterChordBridge
open Erdos1066.Lower19_72.OuterExactOffset
open Erdos1066.Lower19_72.OuterWindowBridge
open Erdos1066.Lower19_72.OuterWindowSound
open Erdos1066.Lower19_72.OuterStepBridge
open Erdos1066.Lower19_72.OuterCertRunner
open Erdos1066.Lower19_72.OuterIntervalDP
open Erdos1066.Lower19_72.OuterPreSwap
open Erdos1066.Lower19_72.OuterChordCert
open Erdos1066.Lower19_72.OuterChordWindow
open Erdos1066.Lower19_72.OuterChordApply
open Erdos1066.Lower19_72.OuterRunFix
open Erdos1066.Lower19_72.OuterGeomBridge

/-! ## Section 1: Window Indexing, `ruleBlocks` Identities, & Local Angle Bounds -/

/-- Starting polygon vertex index for a rule window (`prev (deg3Idx r0)` iff `la = 1`). -/
noncomputable def winBaseIdx {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r0 : Fin (numIntervals C)) (la : Nat) : Fin C.poly.verts.length :=
  if la = 1 then C.poly.prev (deg3Idx C r0) else deg3Idx C r0

/-- Cumulative block edge offset matching `OuterWindowRefute.ruleDirectWitness_refutes` verbatim. -/
noncomputable def winOffExt {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r0 : Fin (numIntervals C)) (la k : Nat) : Nat → Nat :=
  if la = 1 then
    fun m => match m with
      | 0 => 0
      | m' + 1 => if m' ≤ k then 1 + winOff C r0 m' else 2 + winOff C r0 k
  else
    fun m => if m ≤ k then winOff C r0 m else 1 + winOff C r0 k

/-- Block index in `ruleBlocks nodeGeom la ra rnodes` corresponding to interval step `t ∈ 0..k`. -/
def blockOf (la t : Nat) : Nat :=
  if la = 1 then t + 1 else t

lemma winOffExt_blockOf {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r0 : Fin (numIntervals C)) {la k t : Nat} (ht : t ≤ k) :
    winOffExt C r0 la k (blockOf la t) = (if la = 1 then 1 else 0) + winOff C r0 t := by
  by_cases hla : la = 1 <;> simp [winOffExt, blockOf, hla, ht]

lemma winOffExt_blockOf_succ {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r0 : Fin (numIntervals C)) {la k t : Nat} (ht : t < k) :
    winOffExt C r0 la k (blockOf la t + 1) =
      winOffExt C r0 la k (blockOf la t) + intLen C (cycShift (numIntervals_pos C) r0 t) := by
  have h1 : blockOf la t + 1 = blockOf la (t + 1) := by by_cases hla : la = 1 <;> simp [blockOf, hla]
  rw [h1, winOffExt_blockOf C r0 (by omega), winOffExt_blockOf C r0 (by omega)]
  simp only [winOff]
  omega

lemma winOffExt_ra_succ {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r0 : Fin (numIntervals C)) (la k : Nat) :
    winOffExt C r0 la k (blockOf la k + 1) = winOffExt C r0 la k (blockOf la k) + 1 := by
  by_cases hla : la = 1 <;> simp [winOffExt, blockOf, hla] <;> omega

lemma shiftVert_winOffExt_blockOf {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r0 : Fin (numIntervals C)) {la k t : Nat} (ht : t ≤ k) :
    shiftVert C (winBaseIdx C r0 la) (winOffExt C r0 la k (blockOf la t)) =
      deg3Idx C (cycShift (numIntervals_pos C) r0 t) := by
  rw [winOffExt_blockOf C r0 ht]
  by_cases hla : la = 1
  · simp only [winBaseIdx, hla, ↓reduceIte]
    rw [← shiftVert_add]
    have h1 : shiftVert C (C.poly.prev (deg3Idx C r0)) 1 = deg3Idx C r0 := by
      have := shiftVert_next C (C.poly.prev (deg3Idx C r0)) 0
      rw [shiftVert_zero, C.poly.next_prev] at this
      exact this.symm
    rw [h1]
    exact shiftVert_winOff C r0 t
  · simp only [winBaseIdx, hla, ↓reduceIte, zero_add]
    exact shiftVert_winOff C r0 t

lemma ruleBlocks_length (nodeGeom : Nat → GeomBlockSpec) (la ra : Nat) (rnodes : List Nat) :
    (ruleBlocks nodeGeom la ra rnodes).length =
      rnodes.length + (if la = 1 then 1 else 0) + (if ra = 1 then 1 else 0) := by
  unfold ruleBlocks
  by_cases hla : la = 1 <;> by_cases hra : ra = 1 <;> simp [hla, hra]

lemma ruleBlocks_getElem_blockOf (nodeGeom : Nat → GeomBlockSpec) (la ra : Nat)
    (rnodes : List Nat) {t : Nat} (ht : t < rnodes.length) :
    (ruleBlocks nodeGeom la ra rnodes)[blockOf la t]'(by
      rw [ruleBlocks_length]; by_cases hla : la = 1 <;> simp [blockOf, hla] <;> omega) =
      nodeGeom (rnodes[t]'ht) := by
  unfold ruleBlocks
  by_cases hla : la = 1 <;> by_cases hra : ra = 1 <;> simp [blockOf, hla, hra, List.getElem_append_left, ht]

lemma ruleBlocks_getElem_la1 (nodeGeom : Nat → GeomBlockSpec) (ra : Nat) (rnodes : List Nat) :
    (ruleBlocks nodeGeom 1 ra rnodes)[0]'(by rw [ruleBlocks_length]; simp) =
      leftAncSpec ((rnodes.map nodeGeom).getD 0 defaultBlockSpec).t0 := by
  unfold ruleBlocks
  by_cases hra : ra = 1 <;> simp [hra]

lemma ruleBlocks_getElem_ra1 (nodeGeom : Nat → GeomBlockSpec) (la : Nat) (rnodes : List Nat) :
    (ruleBlocks nodeGeom la 1 rnodes)[blockOf la rnodes.length]'(by
      rw [ruleBlocks_length]; by_cases hla : la = 1 <;> simp [blockOf, hla]) =
      rightAncSpec ((rnodes.map nodeGeom).getD (rnodes.length - 1) defaultBlockSpec).tL := by
  unfold ruleBlocks
  by_cases hla : la = 1 <;> simp [blockOf, hla, List.getElem_append_right]

lemma ruleBlocks_getElem_la1' (nodeGeom : Nat → GeomBlockSpec) {la ra m : Nat} (rnodes : List Nat)
    (h1 : la = 1) (hm0 : m = 0) (hm : m < (ruleBlocks nodeGeom la ra rnodes).length) :
    (ruleBlocks nodeGeom la ra rnodes)[m]'hm =
      leftAncSpec ((rnodes.map nodeGeom).getD 0 defaultBlockSpec).t0 := by
  subst h1 hm0; exact ruleBlocks_getElem_la1 nodeGeom ra rnodes

lemma ruleBlocks_getElem_ra1' (nodeGeom : Nat → GeomBlockSpec) {la ra m : Nat} (rnodes : List Nat)
    (h2 : ra = 1) (hmeq : m = blockOf la rnodes.length)
    (hm : m < (ruleBlocks nodeGeom la ra rnodes).length) :
    (ruleBlocks nodeGeom la ra rnodes)[m]'hm =
      rightAncSpec ((rnodes.map nodeGeom).getD (rnodes.length - 1) defaultBlockSpec).tL := by
  subst h2 hmeq; exact ruleBlocks_getElem_ra1 nodeGeom la rnodes

lemma intLen_add_five_le_verts_length {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) :
    intLen C r + 5 ≤ C.poly.verts.length := by
  have hsum := sum_intLen_eq C
  have hsp := Finset.add_sum_erase Finset.univ (intLen C) (Finset.mem_univ r)
  have hrest : (Finset.univ.erase r).card ≤ ∑ s ∈ Finset.univ.erase r, intLen C s := by
    simpa using Finset.sum_le_sum (fun s (_ : s ∈ Finset.univ.erase r) => intLen_pos C s)
  have hcard : (Finset.univ.erase r).card = numIntervals C - 1 := by simp
  have h6 := numIntervals_ge_six C
  omega

lemma shiftVert_ne_self_of_pos_lt {X : Finset Plane} (C : OuterBoundary X)
    (i : Fin C.poly.verts.length) {p : ℕ} (hp1 : 1 ≤ p) (hp2 : p < C.poly.verts.length) :
    shiftVert C i p ≠ i := by
  intro heq
  have hv := congrArg Fin.val heq
  simp only [shiftVert] at hv
  have hlt := i.isLt
  have hmod : (i.val + p) % C.poly.verts.length = i.val := hv
  have hdiv : C.poly.verts.length ∣ p := by
    have h1 : (i.val + p) % C.poly.verts.length = (i.val + 0) % C.poly.verts.length := by
      rw [hmod, add_zero, Nat.mod_eq_of_lt hlt]
    have h2 : i.val + p ≡ i.val + 0 [MOD C.poly.verts.length] := h1
    have h3 : p ≡ 0 [MOD C.poly.verts.length] := Nat.ModEq.add_left_cancel' i.val h2
    exact Nat.dvd_of_mod_eq_zero h3
  have hle := Nat.le_of_dvd (by omega) hdiv
  omega

lemma shiftVert_ne_prev_of_range {X : Finset Plane} (C : OuterBoundary X)
    (i : Fin C.poly.verts.length) {p : ℕ} (hp1 : 1 ≤ p) (hp2 : p + 1 < C.poly.verts.length) :
    shiftVert C i p ≠ C.poly.prev i := by
  intro heq
  have h1 := congrArg C.poly.next heq
  rw [C.poly.next_prev, shiftVert_next] at h1
  exact shiftVert_ne_self_of_pos_lt C i (by omega) (by omega) h1

lemma polyAngle_le_five_pi_div_three {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (i : Fin C.poly.verts.length) :
    C.poly.polyAngle i ≤ 5 * Real.pi / 3 := by
  change ccwAngle (dirVec (C.poly.v i) (C.poly.v (C.poly.next i)))
      (dirVec (C.poly.v i) (C.poly.v (C.poly.prev i))) ≤ 5 * Real.pi / 3
  have hd_n : dist (C.poly.v i) (C.poly.v (C.poly.next i)) = 1 := C.edge_dist_one i
  have hd_p : dist (C.poly.v i) (C.poly.v (C.poly.prev i)) = 1 := by
    rw [dist_comm]; have := C.edge_dist_one (C.poly.prev i); rwa [C.poly.next_prev] at this
  have hne : C.poly.v (C.poly.next i) ≠ C.poly.v (C.poly.prev i) :=
    fun h => (C.poly.prev_ne_next i) (C.poly.v_inj h).symm
  have hsep : 1 ≤ dist (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.prev i)) :=
    M.hX (C.mem_X _) (C.mem_X _) hne
  exact (ccwAngle_unit_nb_bounds hd_n hd_p hsep).2

lemma walkAngle_pred_sub_le {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (i₀ : Fin C.poly.verts.length) {p : ℕ} (hp : 1 ≤ p) :
    walkAngle C i₀ (p - 1) - walkAngle C i₀ p ≤ 2 * Real.pi / 3 := by
  have hsucc := walkAngle_succ C i₀ (p - 1)
  rw [show p - 1 + 1 = p by omega] at hsucc
  have hpa := polyAngle_le_five_pi_div_three C (shiftVert C i₀ p)
  linarith

/-! ## Section 2: Single-Block `p₀`-Separation & Canonical Shared-`q0` Normalization -/

private lemma cos_ge_half_of_Icc {x : ℝ} (h1 : -(Real.pi / 3) ≤ x) (h2 : x ≤ Real.pi / 3) :
    (1 / 2 : ℝ) ≤ Real.cos x := by
  have hm := cos_ge_min_of_mem_Icc (α := -(Real.pi / 3)) (β := Real.pi / 3) (θ := x)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) h1 h2
  rw [Real.cos_neg, Real.cos_pi_div_three, min_self] at hm
  exact hm

private lemma cos_pi_div_six_gt_half : (1 / 2 : ℝ) < Real.cos (Real.pi / 6) := by
  rw [Real.cos_pi_div_six]
  have hsq : (1 : ℝ) < Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- For ANY interval `r` (`intTEff C r ≤ 5π/6`) and ANY `.deep` `RightEndpoint` `y` of interval `r`
(relative to `i₀ = deg3Idx C r`, `bLo = 0`, `bHi = intLen C r`), **`1 < dist (v (deg3Idx C r)) y`**! -/
theorem singleBlock_dist_gt_one_of_deep {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    (b : GeomBlockSpec) {y : Plane}
    (hy : RightEndpoint C (deg3Idx C r) 0 (intLen C r) b .deep y) :
    1 < dist (C.poly.v (deg3Idx C r)) y ∧ dist (C.poly.v (deg3Idx C r)) y ≠ 1 ∧
      C.poly.v (deg3Idx C r) ≠ y := by
  set i₀ := deg3Idx C r
  set D := intLen C r
  have hanti : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → k₂ < D →
      walkAngle C i₀ k₂ ≤ walkAngle C i₀ k₁ := fun h1 h2 =>
    walkAngle_interval_antitone C r h1 h2
  have hdiff_le : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → k₂ < D →
      walkAngle C i₀ k₁ - walkAngle C i₀ k₂ ≤ 5 * Real.pi / 6 := by
    intro k₁ k₂ h1 h2
    have hm1 := walkAngle_interval_mem_psi C r 0 (k := k₁) (by simpa [cycShift_zero] using (by omega : k₁ < D))
    have hm2 := walkAngle_interval_mem_psi C r 0 (k := k₂) (by simpa [cycShift_zero] using h2)
    simp only [winOff, zero_add, cycShift_zero] at hm1 hm2
    linarith
  have hfinish : ∀ z, 1 < dist (C.poly.v i₀) z →
      1 < dist (C.poly.v i₀) z ∧ dist (C.poly.v i₀) z ≠ 1 ∧ C.poly.v i₀ ≠ z := fun z hgt =>
    ⟨hgt, ne_of_gt hgt, fun heq => by rw [heq, dist_self] at hgt; linarith⟩
  cases hy with
  | pDeep p hp1 hp2 _ _ =>
    have hD5 := intLen_add_five_le_verts_length C r
    have hne_idx : shiftVert C i₀ p ≠ i₀ := shiftVert_ne_self_of_pos_lt C i₀ (by omega) (by omega)
    have hne : C.poly.v i₀ ≠ C.poly.v (shiftVert C i₀ p) := fun h => hne_idx (C.poly.v_inj h).symm
    have hsep : 1 ≤ dist (C.poly.v i₀) (C.poly.v (shiftVert C i₀ p)) :=
      M.hX (C.mem_X _) (C.mem_X _) hne
    have hsum_le : ∑ j ∈ Finset.Ioo 0 p, (Real.pi - C.poly.polyAngle (shiftVert C i₀ j)) ≤ 2 * Real.pi / 3 := by
      have hle0 : ∑ j ∈ Finset.Ioo 0 p, (Real.pi - C.poly.polyAngle (shiftVert C i₀ j)) ≤ 0 := by
        refine Finset.sum_nonpos fun j hj => ?_
        obtain ⟨hj1, hj2⟩ := Finset.mem_Ioo.mp hj
        have hdeg4 : 4 ≤ (unitNbs M.X (C.poly.v (shiftVert C i₀ j))).card :=
          intVert_interior_deg_ge_four C r hj1 (by omega)
        have hang := outer_vertex_angle_ge_deg M.hX C (shiftVert C i₀ j)
        have h3 : (3 : ℝ) ≤ (((unitNbs M.X (C.poly.v (shiftVert C i₀ j))).card - 1 : ℕ) : ℝ) := by
          have : 3 ≤ (unitNbs M.X (C.poly.v (shiftVert C i₀ j))).card - 1 := by omega
          exact_mod_cast this
        nlinarith [Real.pi_pos]
      linarith [Real.pi_pos]
    have hne1 : dist (C.poly.v i₀) (C.poly.v (shiftVert C i₀ p)) ≠ 1 :=
      outer_no_chord_of_turn_sum_le M.hX C (fun j => M.deg_ge_three (C.mem_X j))
        i₀ (by omega) (by omega) hsum_le
    exact hfinish _ (lt_of_le_of_ne hsep hne1.symm)
  | qDeep p hp1 hp2 _ _ _ =>
    apply hfinish
    let φ := walkAngle C i₀ p + Real.pi / 3
    have hproj := right_q_diff_eq C i₀ (L := 0) (b := p) (by omega)
    rw [shiftVert_zero] at hproj
    have hdot : dot2 (qInt (C.poly.v (shiftVert C i₀ p)) (C.poly.v (shiftVert C i₀ (p + 1))) - C.poly.v i₀) (uVec φ) =
        (∑ k ∈ Finset.Ico 0 p, Real.cos (walkAngle C i₀ k - φ)) + 1 := by
      rw [hproj, dot2_add_left, dot2_sum_left, dot2_uVec_eq_cos, sub_self, Real.cos_zero]
      congr 1; exact Finset.sum_congr rfl fun _ _ => dot2_uVec_eq_cos _ _
    have hsp : Finset.Ico 0 p = insert (p - 1) (Finset.Ico 0 (p - 1)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsp, Finset.sum_insert (by simp)] at hdot
    have hterm_last : (1 / 2 : ℝ) ≤ Real.cos (walkAngle C i₀ (p - 1) - φ) := by
      have ha1 := hanti (k₁ := p - 1) (k₂ := p) (by omega) (by omega)
      have ha2 := walkAngle_pred_sub_le C i₀ (by omega)
      exact cos_ge_half_of_Icc (by dsimp only [φ]; linarith) (by dsimp only [φ]; linarith)
    have hrest : 0 ≤ ∑ k ∈ Finset.Ico 0 (p - 1), Real.cos (walkAngle C i₀ k - φ) := by
      refine Finset.sum_nonneg fun k hk => ?_
      obtain ⟨_, hk2⟩ := Finset.mem_Ico.mp hk
      have ha1 := hanti (k₁ := k) (k₂ := p) (by omega) (by omega)
      have ha2 := hdiff_le (k₁ := k) (k₂ := p) (by omega) (by omega)
      exact Real.cos_nonneg_of_mem_Icc ⟨by dsimp only [φ]; linarith [Real.pi_pos], by dsimp only [φ]; linarith [Real.pi_pos]⟩
    linarith [dot2_uVec_le_dist (C.poly.v i₀) (qInt (C.poly.v (shiftVert C i₀ p)) (C.poly.v (shiftVert C i₀ (p + 1)))) φ]
  | tApex p _ hp1 hp2 _ _ _ _ hstep =>
    apply hfinish
    let φ := walkAngle C i₀ (p + 1) + Real.pi / 3
    have hproj := right_t_diff_eq C i₀ (L := 0) (b := p) (by omega)
    rw [shiftVert_zero] at hproj
    have hdot : dot2 (qInt (C.poly.v (shiftVert C i₀ p)) (C.poly.v (shiftVert C i₀ (p + 1))) +
          qInt (C.poly.v (shiftVert C i₀ (p + 1))) (C.poly.v (shiftVert C i₀ (p + 2))) -
          C.poly.v (shiftVert C i₀ (p + 1)) - C.poly.v i₀) (uVec φ) =
        (∑ k ∈ Finset.Ico 0 p, Real.cos (walkAngle C i₀ k - φ)) +
        Real.cos (walkAngle C i₀ p - walkAngle C i₀ (p + 1)) + 1 := by
      rw [hproj, dot2_add_left, dot2_add_left, dot2_sum_left, dot2_uVec_eq_cos, dot2_uVec_eq_cos]
      rw [show walkAngle C i₀ (p + 1) + Real.pi / 3 - φ = 0 by dsimp only [φ]; ring, Real.cos_zero,
          show walkAngle C i₀ p + Real.pi / 3 - φ = walkAngle C i₀ p - walkAngle C i₀ (p + 1) by dsimp only [φ]; ring]
      congr 2; exact Finset.sum_congr rfl fun _ _ => dot2_uVec_eq_cos _ _
    have h1 : (1 / 2 : ℝ) ≤ Real.cos (walkAngle C i₀ p - walkAngle C i₀ (p + 1)) := by
      have ha1 := hanti (k₁ := p) (k₂ := p + 1) (by omega) (by omega)
      exact cos_ge_half_of_Icc (by linarith [Real.pi_pos]) hstep
    have hrest : 0 ≤ ∑ k ∈ Finset.Ico 0 p, Real.cos (walkAngle C i₀ k - φ) := by
      refine Finset.sum_nonneg fun k hk => ?_
      obtain ⟨_, hk2⟩ := Finset.mem_Ico.mp hk
      have ha1 := hanti (k₁ := k) (k₂ := p + 1) (by omega) (by omega)
      have ha2 := hdiff_le (k₁ := k) (k₂ := p + 1) (by omega) (by omega)
      exact Real.cos_nonneg_of_mem_Icc ⟨by dsimp only [φ]; linarith [Real.pi_pos], by dsimp only [φ]; linarith [Real.pi_pos]⟩
    linarith [dot2_uVec_le_dist (C.poly.v i₀)
      (qInt (C.poly.v (shiftVert C i₀ p)) (C.poly.v (shiftVert C i₀ (p + 1))) +
        qInt (C.poly.v (shiftVert C i₀ (p + 1))) (C.poly.v (shiftVert C i₀ (p + 2))) -
        C.poly.v (shiftVert C i₀ (p + 1))) φ]
  | intNbTri c eR γ _ hc1 hc2 he1 he2 _ _ _ _ hu hγlo hγhi =>
    apply hfinish
    let φ := γ
    have hrew : y - C.poly.v i₀ = (∑ k ∈ Finset.Ico 0 c, uVec (walkAngle C i₀ k)) + uVec γ := by
      have hp := polyline_diff_eq_sum_Ico C i₀ (by omega : 0 ≤ c)
      rw [shiftVert_zero] at hp; rw [hu, ← hp]; abel
    have hdot : dot2 (y - C.poly.v i₀) (uVec φ) =
        (∑ k ∈ Finset.Ico 0 c, Real.cos (walkAngle C i₀ k - φ)) + 1 := by
      rw [hrew, dot2_add_left, dot2_sum_left, dot2_uVec_eq_cos, sub_self, Real.cos_zero]
      congr 1; exact Finset.sum_congr rfl fun _ _ => dot2_uVec_eq_cos _ _
    have hsp : Finset.Ico 0 c = insert 0 (Finset.Ico 1 c) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsp, Finset.sum_insert (by simp)] at hdot
    have h0 : (1 / 2 : ℝ) ≤ Real.cos (walkAngle C i₀ 0 - φ) := by
      have ha1 := hanti (k₁ := 0) (k₂ := c - 1) (by omega) (by omega)
      have ha2 := hdiff_le (k₁ := 0) (k₂ := eR) (by omega) he2
      exact cos_ge_half_of_Icc (by dsimp only [φ]; linarith) (by dsimp only [φ]; linarith [Real.pi_pos])
    have hrest : 0 ≤ ∑ k ∈ Finset.Ico 1 c, Real.cos (walkAngle C i₀ k - φ) := by
      refine Finset.sum_nonneg fun k hk => ?_
      obtain ⟨_, hk2⟩ := Finset.mem_Ico.mp hk
      have ha1 := hanti (k₁ := k) (k₂ := c - 1) (by omega) (by omega)
      have ha2 := hdiff_le (k₁ := k) (k₂ := eR) (by omega) he2
      exact Real.cos_nonneg_of_mem_Icc ⟨by dsimp only [φ]; linarith [Real.pi_pos], by dsimp only [φ]; linarith [Real.pi_pos]⟩
    linarith [dot2_uVec_le_dist (C.poly.v i₀) y φ]
  | intNbMidNt c eL eR γ _ hc1 hc2 heL1 heL2 heR1 heR2 _ _ _ _ hu hγlo hγhiL hγhiC =>
    apply hfinish
    let φ := γ - Real.pi / 6
    have hrew : y - C.poly.v i₀ = (∑ k ∈ Finset.Ico 0 c, uVec (walkAngle C i₀ k)) + uVec γ := by
      have hp := polyline_diff_eq_sum_Ico C i₀ (by omega : 0 ≤ c)
      rw [shiftVert_zero] at hp; rw [hu, ← hp]; abel
    have hdot : dot2 (y - C.poly.v i₀) (uVec φ) =
        (∑ k ∈ Finset.Ico 0 c, Real.cos (walkAngle C i₀ k - φ)) + Real.cos (Real.pi / 6) := by
      rw [hrew, dot2_add_left, dot2_sum_left, dot2_uVec_eq_cos,
          show γ - φ = Real.pi / 6 by dsimp only [φ]; ring]
      congr 1; exact Finset.sum_congr rfl fun _ _ => dot2_uVec_eq_cos _ _
    have hsp : Finset.Ico 0 c = insert 0 (Finset.Ico 1 c) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsp, Finset.sum_insert (by simp)] at hdot
    have h0 : (1 / 2 : ℝ) ≤ Real.cos (walkAngle C i₀ 0 - φ) := by
      have ha1 := hanti (k₁ := 0) (k₂ := eL) (by omega) (by omega)
      have ha2 := hdiff_le (k₁ := 0) (k₂ := eR) (by omega) heR2
      exact cos_ge_half_of_Icc (by dsimp only [φ]; linarith) (by dsimp only [φ]; linarith)
    have hrest : 0 ≤ ∑ k ∈ Finset.Ico 1 c, Real.cos (walkAngle C i₀ k - φ) := by
      refine Finset.sum_nonneg fun k hk => ?_
      obtain ⟨_, hk2⟩ := Finset.mem_Ico.mp hk
      have ha1 := hanti (k₁ := k) (k₂ := c - 1) (by omega) (by omega)
      have ha2 := hdiff_le (k₁ := k) (k₂ := eR) (by omega) heR2
      exact Real.cos_nonneg_of_mem_Icc ⟨by dsimp only [φ]; linarith, by dsimp only [φ]; linarith [Real.pi_pos]⟩
    linarith [dot2_uVec_le_dist (C.poly.v i₀) y φ, cos_pi_div_six_gt_half]

private lemma uVec_sub_walkAngle_shift {X : Finset Plane} (C : OuterBoundary X)
    (i₀ j₀ : Fin C.poly.verts.length) {bLo : ℕ} (hsh : shiftVert C i₀ bLo = j₀) (γ : ℝ) :
    uVec (γ - (walkAngle C i₀ bLo - walkAngle C j₀ 0)) = uVec γ := by
  let δ := walkAngle C i₀ bLo - walkAngle C j₀ 0
  have h1 := edge_uVec_eq C i₀ bLo
  have h2 := edge_uVec_eq C j₀ 0
  rw [← shiftVert_next C i₀ bLo, hsh] at h1
  rw [shiftVert_zero, ← shiftVert_next C j₀ 0, shiftVert_zero] at h2
  have hu_eq : uVec (walkAngle C i₀ bLo) = uVec (walkAngle C j₀ 0) := by rw [← h1, ← h2]
  have hcos : Real.cos δ = 1 ∧ Real.sin δ = 0 := by
    have hc_eq : Real.cos (walkAngle C i₀ bLo) = Real.cos (walkAngle C j₀ 0) := by
      have := congrArg (fun p : Plane => p 0) hu_eq; simpa [uVec] using this
    have hs_eq : Real.sin (walkAngle C i₀ bLo) = Real.sin (walkAngle C j₀ 0) := by
      have := congrArg (fun p : Plane => p 1) hu_eq; simpa [uVec] using this
    refine ⟨?_, ?_⟩
    · dsimp only [δ]; rw [Real.cos_sub, hc_eq, hs_eq, ← sq, ← sq]; exact Real.cos_sq_add_sin_sq _
    · dsimp only [δ]; rw [Real.sin_sub, hc_eq, hs_eq]; ring
  ext coord; fin_cases coord
  · change Real.cos (γ - δ) = Real.cos γ
    rw [Real.cos_sub, hcos.1, hcos.2]; ring
  · change Real.sin (γ - δ) = Real.sin γ
    rw [Real.sin_sub, hcos.1, hcos.2]; ring

/-- Shifted version of `singleBlock_dist_gt_one_of_deep` for any window base `i₀` and offset `bLo`
with `shiftVert C i₀ bLo = deg3Idx C r` and `bHi = bLo + intLen C r`! -/
theorem singleBlock_dist_gt_one_of_deep_shift {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (i₀ : Fin C.poly.verts.length) {bLo bHi : Nat} (r : Fin (numIntervals C))
    (hsh : shiftVert C i₀ bLo = deg3Idx C r) (hlen : bHi = bLo + intLen C r)
    (hT : intTEff C r ≤ 5 * Real.pi / 6) (b : GeomBlockSpec) {y : Plane}
    (hy : RightEndpoint C i₀ bLo bHi b .deep y) :
    1 < dist (C.poly.v (deg3Idx C r)) y ∧ dist (C.poly.v (deg3Idx C r)) y ≠ 1 ∧
      C.poly.v (deg3Idx C r) ≠ y := by
  have hrew_sh : ∀ k, shiftVert C i₀ (bLo + k) = shiftVert C (deg3Idx C r) k := fun k => by
    rw [← shiftVert_add, hsh]
  have hshift_ang : ∀ k, walkAngle C i₀ (bLo + k) =
      walkAngle C (deg3Idx C r) k + (walkAngle C i₀ bLo - walkAngle C (deg3Idx C r) 0) := fun k => by
    have hd := walkAngle_shift_diff C i₀ bLo k
    rw [hsh] at hd; linarith
  have hy0 : RightEndpoint C (deg3Idx C r) 0 (intLen C r) b .deep y := by
    cases hy with
    | pDeep p hp1 hp2 ha hm =>
      have hp' : p = bLo + (p - bLo) := by omega
      rw [hp', hrew_sh]
      exact RightEndpoint.pDeep (p - bLo) (by omega) (by omega) ha hm
    | qDeep p hp1 hp2 ha hm htri =>
      have h1 : shiftVert C i₀ p = shiftVert C (deg3Idx C r) (p - bLo) := by
        rw [← hrew_sh]; congr 1; omega
      have h2 : shiftVert C i₀ (p + 1) = shiftVert C (deg3Idx C r) (p - bLo + 1) := by
        rw [← hrew_sh]; congr 1; omega
      rw [h1] at htri; rw [h1, h2]
      exact RightEndpoint.qDeep (p - bLo) (by omega) (by omega) ha hm htri
    | tApex p hht hp1 hp2 ha hm htr1 htr2 hst =>
      have h1 : shiftVert C i₀ p = shiftVert C (deg3Idx C r) (p - bLo) := by
        rw [← hrew_sh]; congr 1; omega
      have h2 : shiftVert C i₀ (p + 1) = shiftVert C (deg3Idx C r) (p - bLo + 1) := by
        rw [← hrew_sh]; congr 1; omega
      have h3 : shiftVert C i₀ (p + 2) = shiftVert C (deg3Idx C r) (p - bLo + 2) := by
        rw [← hrew_sh]; congr 1; omega
      rw [h1] at htr1; rw [h2] at htr2; rw [h1, h2, h3]
      have ha1 := hshift_ang (p - bLo)
      have ha2 := hshift_ang (p - bLo + 1)
      rw [show bLo + (p - bLo) = p by omega] at ha1
      rw [show bLo + (p - bLo + 1) = p + 1 by omega] at ha2
      exact RightEndpoint.tApex (p - bLo) hht (by omega) (by omega) ha hm htr1 htr2 (by linarith)
    | intNbTri c eR γ _ hc1 hc2 he1 he2 ha hm htr1 htr2 hu hγlo hγhi =>
      let δ := walkAngle C i₀ bLo - walkAngle C (deg3Idx C r) 0
      have hc_sh : shiftVert C i₀ c = shiftVert C (deg3Idx C r) (c - bLo) := by
        rw [← hrew_sh]; congr 1; omega
      have hcm_sh : shiftVert C i₀ (c - 1) = shiftVert C (deg3Idx C r) (c - bLo - 1) := by
        rw [← hrew_sh]; congr 1; omega
      have he_sh : shiftVert C i₀ eR = shiftVert C (deg3Idx C r) (eR - bLo) := by
        rw [← hrew_sh]; congr 1; omega
      rw [hc_sh] at hu; rw [hcm_sh] at htr1; rw [he_sh] at htr2
      have ha_e := hshift_ang (eR - bLo); rw [show bLo + (eR - bLo) = eR by omega] at ha_e
      have ha_c := hshift_ang (c - bLo - 1); rw [show bLo + (c - bLo - 1) = c - 1 by omega] at ha_c
      have hδ_mod := uVec_sub_walkAngle_shift C i₀ (deg3Idx C r) hsh γ
      exact RightEndpoint.intNbTri (c - bLo) (eR - bLo) (γ - δ) y (by omega) (by omega)
        (by omega) (by omega) ha hm htr1 htr2 (by rwa [hδ_mod]) (by dsimp only [δ]; linarith)
        (by dsimp only [δ]; linarith)
    | intNbMidNt c eL eR γ _ hc1 hc2 heL1 heL2 heR1 heR2 ha hm htrL htrR hu hγlo hγhiL hγhiC =>
      let δ := walkAngle C i₀ bLo - walkAngle C (deg3Idx C r) 0
      have hc_sh : shiftVert C i₀ c = shiftVert C (deg3Idx C r) (c - bLo) := by
        rw [← hrew_sh]; congr 1; omega
      have heL_sh : shiftVert C i₀ eL = shiftVert C (deg3Idx C r) (eL - bLo) := by
        rw [← hrew_sh]; congr 1; omega
      have heR_sh : shiftVert C i₀ eR = shiftVert C (deg3Idx C r) (eR - bLo) := by
        rw [← hrew_sh]; congr 1; omega
      rw [hc_sh] at hu; rw [heL_sh] at htrL; rw [heR_sh] at htrR
      have ha_eL := hshift_ang (eL - bLo); rw [show bLo + (eL - bLo) = eL by omega] at ha_eL
      have ha_eR := hshift_ang (eR - bLo); rw [show bLo + (eR - bLo) = eR by omega] at ha_eR
      have ha_c := hshift_ang (c - bLo - 1); rw [show bLo + (c - bLo - 1) = c - 1 by omega] at ha_c
      have hδ_mod := uVec_sub_walkAngle_shift C i₀ (deg3Idx C r) hsh γ
      exact RightEndpoint.intNbMidNt (c - bLo) (eL - bLo) (eR - bLo) (γ - δ) y (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) ha hm htrL htrR (by rwa [hδ_mod])
        (by dsimp only [δ]; linarith) (by dsimp only [δ]; linarith) (by dsimp only [δ]; linarith)
  exact singleBlock_dist_gt_one_of_deep C r hT b hy0

/-- Abstract geometric coherence bundle for a rule window `(nodeGeom, r0, rule)` on `C`. -/
structure RuleWindowGeom {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (nodeGeom : Nat → GeomBlockSpec) (r0 : Fin (numIntervals C)) (rule : RuleSpec) : Prop where
  hnodes_pos : 1 ≤ rule.nodes.length
  hla_le : rule.la ≤ 1
  hra_le : rule.ra ≤ 1
  hmatch : ∀ t (ht : t < rule.nodes.length),
    IntervalMatchesGeom C (nodeGeom (rule.nodes[t]'ht)) (cycShift (numIntervals_pos C) r0 t)
  hla_tri : rule.la = 1 → isTriEdge M.X C (C.poly.prev (deg3Idx C r0))
  hra_tri : rule.ra = 1 → isTriEdge M.X C (deg3Idx C (cycShift (numIntervals_pos C) r0 rule.nodes.length))
  hT_bound : ∀ t (ht : t < rule.nodes.length),
    (nodeGeom (rule.nodes[t]'ht)).isM1 = false →
    intTEff C (cycShift (numIntervals_pos C) r0 t) ≤ 5 * Real.pi / 6
  hm1_nt : ∀ t (ht : t < rule.nodes.length),
    (nodeGeom (rule.nodes[t]'ht)).isM1 = true →
    (nodeGeom (rule.nodes[t]'ht)).t0 = false ∧ (nodeGeom (rule.nodes[t]'ht)).tL = false ∧
    ¬ isTriEdge M.X C (deg3Idx C (cycShift (numIntervals_pos C) r0 t))

lemma ruleWindowGeom_junc_deg3 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (_hg : RuleWindowGeom C nodeGeom r0 rule)
    {m : Nat} (hm1 : 0 < m) (hm2 : m < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length) :
    let i₀ := winBaseIdx C r0 rule.la
    let off := winOffExt C r0 rule.la rule.nodes.length
    ∃ r : Fin (numIntervals C), shiftVert C i₀ (off m) = deg3Idx C r := by
  set L := (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length
  have hlen : L = rule.nodes.length + (if rule.la = 1 then 1 else 0) + (if rule.ra = 1 then 1 else 0) :=
    ruleBlocks_length nodeGeom rule.la rule.ra rule.nodes
  by_cases h1 : rule.la = 1 <;> by_cases h2 : rule.ra = 1
  · simp only [h1, h2, ↓reduceIte] at hlen
    refine ⟨cycShift (numIntervals_pos C) r0 (m - 1), ?_⟩
    have hb : blockOf rule.la (m - 1) = m := by simp [blockOf, h1]; omega
    have hsh := shiftVert_winOffExt_blockOf C r0 (la := rule.la) (k := rule.nodes.length) (t := m - 1) (by omega)
    rwa [hb] at hsh
  · simp only [h1, h2, ↓reduceIte] at hlen
    refine ⟨cycShift (numIntervals_pos C) r0 (m - 1), ?_⟩
    have hb : blockOf rule.la (m - 1) = m := by simp [blockOf, h1]; omega
    have hsh := shiftVert_winOffExt_blockOf C r0 (la := rule.la) (k := rule.nodes.length) (t := m - 1) (by omega)
    rwa [hb] at hsh
  · simp only [h1, h2, ↓reduceIte] at hlen
    refine ⟨cycShift (numIntervals_pos C) r0 m, ?_⟩
    have hb : blockOf rule.la m = m := by simp [blockOf, h1]
    have hsh := shiftVert_winOffExt_blockOf C r0 (la := rule.la) (k := rule.nodes.length) (t := m) (by omega)
    rwa [hb] at hsh
  · simp only [h1, h2, ↓reduceIte] at hlen
    refine ⟨cycShift (numIntervals_pos C) r0 m, ?_⟩
    have hb : blockOf rule.la m = m := by simp [blockOf, h1]
    have hsh := shiftVert_winOffExt_blockOf C r0 (la := rule.la) (k := rule.nodes.length) (t := m) (by omega)
    rwa [hb] at hsh

lemma ruleWindowGeom_block_len_pos {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (_hg : RuleWindowGeom C nodeGeom r0 rule)
    {m : Nat} (hm : m < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length) :
    winOffExt C r0 rule.la rule.nodes.length m + 1 ≤
      winOffExt C r0 rule.la rule.nodes.length (m + 1) := by
  set L := (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length
  have hlen : L = rule.nodes.length + (if rule.la = 1 then 1 else 0) + (if rule.ra = 1 then 1 else 0) :=
    ruleBlocks_length nodeGeom rule.la rule.ra rule.nodes
  by_cases h1 : rule.la = 1
  · cases m with
    | zero => simp [winOffExt, h1]
    | succ m' =>
      by_cases hlt : m' < rule.nodes.length
      · have hb : blockOf rule.la m' = m' + 1 := by simp [blockOf, h1]
        rw [← hb, winOffExt_blockOf_succ C r0 hlt]
        have := intLen_pos C (cycShift (numIntervals_pos C) r0 m'); omega
      · have heq : m' = rule.nodes.length := by
          by_cases h2 : rule.ra = 1 <;> simp only [h1, h2, ↓reduceIte] at hlen <;> omega
        subst heq
        have hb : blockOf rule.la rule.nodes.length = rule.nodes.length + 1 := by simp [blockOf, h1]
        have hstep := winOffExt_ra_succ C r0 rule.la rule.nodes.length
        rw [hb] at hstep; omega
  · by_cases hlt : m < rule.nodes.length
    · have hb : blockOf rule.la m = m := by simp [blockOf, h1]
      rw [← hb, winOffExt_blockOf_succ C r0 hlt]
      have := intLen_pos C (cycShift (numIntervals_pos C) r0 m); omega
    · have heq : m = rule.nodes.length := by
        by_cases h2 : rule.ra = 1 <;> simp only [h1, h2, ↓reduceIte] at hlen <;> omega
      subst heq
      have hb : blockOf rule.la rule.nodes.length = rule.nodes.length := by simp [blockOf, h1]
      have hstep := winOffExt_ra_succ C r0 rule.la rule.nodes.length
      rw [hb] at hstep; omega

lemma ruleWindowGeom_tri_of_t0 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    {m : Nat} (hm : m < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length)
    (ht : ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[m]'hm).t0 = true ∨
          ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[m]'hm).isAnc = true) :
    isTriEdge M.X C (shiftVert C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length m)) := by
  set L := (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length
  have hlen : L = rule.nodes.length + (if rule.la = 1 then 1 else 0) + (if rule.ra = 1 then 1 else 0) :=
    ruleBlocks_length nodeGeom rule.la rule.ra rule.nodes
  by_cases h1 : rule.la = 1
  · cases m with
    | zero =>
      simp only [winBaseIdx, winOffExt, h1, ↓reduceIte, shiftVert_zero]
      exact hg.hla_tri h1
    | succ m' =>
      by_cases hlt : m' < rule.nodes.length
      · have hb : blockOf rule.la m' = m' + 1 := by simp [blockOf, h1]
        have hget := ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes hlt
        have hsh := shiftVert_winOffExt_blockOf C r0 (la := rule.la) (k := rule.nodes.length) (t := m') (by omega)
        simp only [hb] at hget hsh
        rw [hsh]
        have hm' := hg.hmatch m' hlt
        rw [hget] at ht
        rcases ht with ht0 | hanc
        · exact hm'.2.2.2.2.2.1 ht0
        · rw [hm'.1] at hanc; cases hanc
      · have h2 : rule.ra = 1 := by
          by_cases hr : rule.ra = 1
          · exact hr
          · simp only [h1, hr, ↓reduceIte] at hlen; omega
        have heq : m' = rule.nodes.length := by simp only [h1, h2, ↓reduceIte] at hlen; omega
        subst heq
        have hb : blockOf rule.la rule.nodes.length = rule.nodes.length + 1 := by simp [blockOf, h1]
        have hsh := shiftVert_winOffExt_blockOf C r0 (la := rule.la) (k := rule.nodes.length) (t := rule.nodes.length) le_rfl
        rw [hb] at hsh; rw [hsh]
        exact hg.hra_tri h2
  · by_cases hlt : m < rule.nodes.length
    · have hb : blockOf rule.la m = m := by simp [blockOf, h1]
      have hget := ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes hlt
      have hsh := shiftVert_winOffExt_blockOf C r0 (la := rule.la) (k := rule.nodes.length) (t := m) (by omega)
      simp only [hb] at hget hsh
      rw [hsh]
      have hm' := hg.hmatch m hlt
      rw [hget] at ht
      rcases ht with ht0 | hanc
      · exact hm'.2.2.2.2.2.1 ht0
      · rw [hm'.1] at hanc; cases hanc
    · have h2 : rule.ra = 1 := by
        by_cases hr : rule.ra = 1
        · exact hr
        · simp only [h1, hr, ↓reduceIte] at hlen; omega
      have heq : m = rule.nodes.length := by simp only [h1, h2, ↓reduceIte] at hlen; omega
      subst heq
      have hb : blockOf rule.la rule.nodes.length = rule.nodes.length := by simp [blockOf, h1]
      have hsh := shiftVert_winOffExt_blockOf C r0 (la := rule.la) (k := rule.nodes.length) (t := rule.nodes.length) le_rfl
      rw [hb] at hsh; rw [hsh]
      exact hg.hra_tri h2

lemma ruleWindowGeom_tri_of_tL {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    {m : Nat} (hm : m < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length)
    (ht : ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[m]'hm).tL = true ∨
          ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[m]'hm).isAnc = true) :
    let i₀ := winBaseIdx C r0 rule.la
    let off := winOffExt C r0 rule.la rule.nodes.length
    isTriEdge M.X C (C.poly.prev (shiftVert C i₀ (off (m + 1)))) := by
  set L := (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length
  have hlen : L = rule.nodes.length + (if rule.la = 1 then 1 else 0) + (if rule.ra = 1 then 1 else 0) :=
    ruleBlocks_length nodeGeom rule.la rule.ra rule.nodes
  have hpos := ruleWindowGeom_block_len_pos hg hm
  have hprev_eq : C.poly.prev (shiftVert C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length (m + 1))) =
      shiftVert C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length (m + 1) - 1) := by
    have h1 := shiftVert_next C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length (m + 1) - 1)
    rw [show winOffExt C r0 rule.la rule.nodes.length (m + 1) - 1 + 1 =
      winOffExt C r0 rule.la rule.nodes.length (m + 1) by omega] at h1
    rw [← h1, C.poly.prev_next]
  by_cases h1 : rule.la = 1
  · cases m with
    | zero =>
      dsimp only; rw [hprev_eq]
      simp only [winBaseIdx, winOffExt, h1, ↓reduceIte, Nat.zero_le, winOff, add_zero, Nat.sub_self, shiftVert_zero]
      exact hg.hla_tri h1
    | succ m' =>
      by_cases hlt : m' < rule.nodes.length
      · have hb : blockOf rule.la m' = m' + 1 := by simp [blockOf, h1]
        have hb1 : blockOf rule.la (m' + 1) = m' + 2 := by simp [blockOf, h1]
        have hget := ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes hlt
        have hsh := shiftVert_winOffExt_blockOf C r0 (la := rule.la) (k := rule.nodes.length) (t := m' + 1) (by omega)
        simp only [hb] at hget; simp only [hb1] at hsh
        dsimp only; rw [hsh]
        have hm' := hg.hmatch m' hlt
        rw [hget] at ht
        rcases ht with htL | hanc
        · have htr := hm'.2.2.2.2.2.2.2.1 htL
          rwa [cycNext_eq_cycShift_one, cycShift_add] at htr
        · rw [hm'.1] at hanc; cases hanc
      · have h2 : rule.ra = 1 := by
          by_cases hr : rule.ra = 1
          · exact hr
          · simp only [h1, hr, ↓reduceIte] at hlen; omega
        have heq : m' = rule.nodes.length := by simp only [h1, h2, ↓reduceIte] at hlen; omega
        subst heq
        dsimp only; rw [hprev_eq]
        have hb : blockOf rule.la rule.nodes.length = rule.nodes.length + 1 := by simp [blockOf, h1]
        have hstep := winOffExt_ra_succ C r0 rule.la rule.nodes.length
        rw [hb] at hstep
        rw [show winOffExt C r0 rule.la rule.nodes.length (rule.nodes.length + 1 + 1) - 1 =
            winOffExt C r0 rule.la rule.nodes.length (rule.nodes.length + 1) by omega]
        have hsh := shiftVert_winOffExt_blockOf C r0 (la := rule.la) (k := rule.nodes.length) (t := rule.nodes.length) le_rfl
        rw [hb] at hsh; rw [hsh]
        exact hg.hra_tri h2
  · by_cases hlt : m < rule.nodes.length
    · have hb : blockOf rule.la m = m := by simp [blockOf, h1]
      have hb1 : blockOf rule.la (m + 1) = m + 1 := by simp [blockOf, h1]
      have hget := ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes hlt
      have hsh := shiftVert_winOffExt_blockOf C r0 (la := rule.la) (k := rule.nodes.length) (t := m + 1) (by omega)
      simp only [hb] at hget; simp only [hb1] at hsh
      dsimp only; rw [hsh]
      have hm' := hg.hmatch m hlt
      rw [hget] at ht
      rcases ht with htL | hanc
      · have htr := hm'.2.2.2.2.2.2.2.1 htL
        rwa [cycNext_eq_cycShift_one, cycShift_add] at htr
      · rw [hm'.1] at hanc; cases hanc
    · have h2 : rule.ra = 1 := by
        by_cases hr : rule.ra = 1
        · exact hr
        · simp only [h1, hr, ↓reduceIte] at hlen; omega
      have heq : m = rule.nodes.length := by simp only [h1, h2, ↓reduceIte] at hlen; omega
      subst heq
      dsimp only; rw [hprev_eq]
      have hb : blockOf rule.la rule.nodes.length = rule.nodes.length := by simp [blockOf, h1]
      have hstep := winOffExt_ra_succ C r0 rule.la rule.nodes.length
      rw [hb] at hstep
      rw [show winOffExt C r0 rule.la rule.nodes.length (rule.nodes.length + 1) - 1 =
          winOffExt C r0 rule.la rule.nodes.length rule.nodes.length by omega]
      have hsh := shiftVert_winOffExt_blockOf C r0 (la := rule.la) (k := rule.nodes.length) (t := rule.nodes.length) le_rfl
      rw [hb] at hsh; rw [hsh]
      exact hg.hra_tri h2

/-- Helper identifying any block index `m < blocks.length` as `la = 1 ∧ m = 0`, an interior interval
`t < rule.nodes.length`, or `ra = 1 ∧ m = blockOf la rule.nodes.length`. -/
lemma ruleBlocks_index_cases (nodeGeom : Nat → GeomBlockSpec) (la ra : Nat) (rnodes : List Nat)
    {m : Nat} (hm : m < (ruleBlocks nodeGeom la ra rnodes).length) :
    (la = 1 ∧ m = 0) ∨
    (∃ (t : Nat) (_ht : t < rnodes.length), blockOf la t = m) ∨
    (ra = 1 ∧ m = blockOf la rnodes.length) := by
  set L := (ruleBlocks nodeGeom la ra rnodes).length
  have hlen : L = rnodes.length + (if la = 1 then 1 else 0) + (if ra = 1 then 1 else 0) :=
    ruleBlocks_length nodeGeom la ra rnodes
  by_cases h1 : la = 1 <;> by_cases h2 : ra = 1 <;> simp only [h1, h2, ↓reduceIte] at hlen
  · cases m with
    | zero => exact Or.inl ⟨h1, rfl⟩
    | succ m' =>
      by_cases hlt : m' < rnodes.length
      · exact Or.inr (Or.inl ⟨m', hlt, by simp [blockOf, h1]⟩)
      · exact Or.inr (Or.inr ⟨h2, by simp [blockOf, h1]; omega⟩)
  · cases m with
    | zero => exact Or.inl ⟨h1, rfl⟩
    | succ m' => exact Or.inr (Or.inl ⟨m', by omega, by simp [blockOf, h1]⟩)
  · by_cases hlt : m < rnodes.length
    · exact Or.inr (Or.inl ⟨m, hlt, by simp [blockOf, h1]⟩)
    · exact Or.inr (Or.inr ⟨h2, by simp [blockOf, h1]; omega⟩)
  · exact Or.inr (Or.inl ⟨m, by omega, by simp [blockOf, h1]⟩)

/-- **Canonical Right-Endpoint Normalization (`rightEndpoint_min_rep`):**
Every `RightEndpoint` `(j, kR, y)` (`jMin ≤ j < blocks.length`) reduces to a minimal block `j' ∈ [jMin, j]`
with `RightEndpoint ... j' kR' y` such that whenever `jMin < j'` and `kR' = .q0`, `y` is NOT shared
with block `j' - 1` (matching `NonModeledPair`'s right-side `q0` condition!). -/
theorem rightEndpoint_min_rep {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    {jMin j : Nat} (hjMin : jMin ≤ j)
    (hj : j < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length)
    {kR : EndKind} {y : Plane}
    (hy : RightEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length j)
      (winOffExt C r0 rule.la rule.nodes.length (j + 1))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[j]'hj) kR y) :
    let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
    let i₀ := winBaseIdx C r0 rule.la
    let off := winOffExt C r0 rule.la rule.nodes.length
    ∃ (j' : Nat) (hj' : j' < blocks.length) (kR' : EndKind),
      jMin ≤ j' ∧ j' ≤ j ∧
      RightEndpoint C i₀ (off j') (off (j' + 1)) (blocks[j']'hj') kR' y ∧
      (jMin < j' → kR' = .q0 →
        let bR := blocks.getD j' defaultBlockSpec
        let bPrev := blocks.getD (j' - 1) defaultBlockSpec
        (bR.isAnc = true ∧ (!bR.t0) = true) ∨
        ((!bR.isAnc) = true ∧ bR.t0 = true ∧ (!bPrev.tL) = true)) := by
  set blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
  set i₀ := winBaseIdx C r0 rule.la
  set off := winOffExt C r0 rule.la rule.nodes.length
  induction hd : j - jMin generalizing j kR with
  | zero =>
    refine ⟨j, hj, kR, by omega, le_rfl, hy, fun hlt => by omega⟩
  | succ d ih =>
    have hlt_j : jMin < j := by omega
    have hjm_lt : j - 1 < blocks.length := by omega
    by_cases hcond : kR = .q0 →
        let bR := blocks.getD j defaultBlockSpec
        let bPrev := blocks.getD (j - 1) defaultBlockSpec
        (bR.isAnc = true ∧ (!bR.t0) = true) ∨
        ((!bR.isAnc) = true ∧ bR.t0 = true ∧ (!bPrev.tL) = true)
    · exact ⟨j, hj, kR, by omega, le_rfl, hy, fun _ hq => hcond hq⟩
    · push Not at hcond
      obtain ⟨rfl, hnot_unsh⟩ := hcond
      have hget_j : blocks.getD j defaultBlockSpec = blocks[j]'hj := list_getD_eq_getElem' ..
      have hget_p : blocks.getD (j - 1) defaultBlockSpec = blocks[j - 1]'hjm_lt := list_getD_eq_getElem' ..
      rw [hget_j, hget_p] at hnot_unsh
      have htrR : (blocks[j]'hj).t0 = true ∨ (blocks[j]'hj).isAnc = true := RightEndpoint.tri_of_q0 hy
      have htL_prev : (blocks[j - 1]'hjm_lt).tL = true ∨ (blocks[j - 1]'hjm_lt).isAnc = true := by
        cases hanc_j : (blocks[j]'hj).isAnc with
        | true =>
          have ht0_j : (blocks[j]'hj).t0 = true := by
            by_contra hf
            exact hnot_unsh (Or.inl ⟨hanc_j, by simp [Bool.eq_false_iff.mpr hf]⟩)
          rcases ruleBlocks_index_cases nodeGeom rule.la rule.ra rule.nodes hj with
            ⟨_, hzj⟩ | ⟨tj, htj, hbtj⟩ | ⟨hra1, hjeq⟩
          · omega
          · have hget_tj := ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes htj
            simp only [hbtj] at hget_tj
            rw [hget_tj, (hg.hmatch tj htj).1] at hanc_j; cases hanc_j
          · -- `j = blockOf la k` and `ra = 1`: `j - 1 = blockOf la (k - 1)`!
            have hkp : 0 < rule.nodes.length := hg.hnodes_pos
            have htm_lt : rule.nodes.length - 1 < rule.nodes.length := by omega
            have hbm : blockOf rule.la (rule.nodes.length - 1) = j - 1 := by
              by_cases h1 : rule.la = 1 <;> simp [blockOf, h1] at hjeq ⊢ <;> omega
            have hget_prev := ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes htm_lt
            simp only [hbm] at hget_prev
            have hbj_eq : blocks[j]'hj =
                rightAncSpec ((rule.nodes.map nodeGeom).getD (rule.nodes.length - 1) defaultBlockSpec).tL :=
              ruleBlocks_getElem_ra1' nodeGeom rule.nodes hra1 hjeq hj
            rw [hbj_eq] at ht0_j; dsimp only [rightAncSpec] at ht0_j
            rw [list_getD_eq_getElem' (rule.nodes.map nodeGeom) (rule.nodes.length - 1) defaultBlockSpec
              (by simp; omega)] at ht0_j
            simp only [List.getElem_map] at ht0_j
            left; rw [hget_prev]; exact ht0_j
        | false =>
          have ht0_j : (blocks[j]'hj).t0 = true := htrR.resolve_right (by simp [hanc_j])
          left; by_contra hf
          exact hnot_unsh (Or.inr ⟨by simp [hanc_j], ht0_j, by simp [Bool.eq_false_iff.mpr hf]⟩)
      obtain ⟨rJ, hrJ⟩ := ruleWindowGeom_junc_deg3 hg (by omega) hj
      have hdegJ : (unitNbs M.X (C.poly.v (shiftVert C i₀ (off j)))).card = 3 := by
        rw [hrJ]; exact deg3Idx_deg C rJ
      have htri_out : isTriEdge M.X C (shiftVert C i₀ (off j)) := ruleWindowGeom_tri_of_t0 hg hj htrR
      have htri_in : isTriEdge M.X C (C.poly.prev (shiftVert C i₀ (off j))) := by
        have := ruleWindowGeom_tri_of_tL hg hjm_lt htL_prev
        rwa [show j - 1 + 1 = j by omega] at this
      have hsh_ap := (tri_deg3_shared_apex M.hX C (shiftVert C i₀ (off j)) hdegJ htri_in htri_out).1
      have hpos_p : off (j - 1) + 1 ≤ off j := by
        have := ruleWindowGeom_block_len_pos hg hjm_lt
        rwa [show j - 1 + 1 = j by omega] at this
      have hprev_v : C.poly.prev (shiftVert C i₀ (off j)) = shiftVert C i₀ (off j - 1) := by
        have h1 := shiftVert_next C i₀ (off j - 1)
        rw [show off j - 1 + 1 = off j by omega] at h1
        rw [← h1, C.poly.prev_next]
      have hnext_v : C.poly.next (shiftVert C i₀ (off j)) = shiftVert C i₀ (off j + 1) :=
        shiftVert_next C i₀ (off j)
      cases hy with
      | q0 _ _ =>
        have hy_eq : qInt (C.poly.v (shiftVert C i₀ (off j))) (C.poly.v (shiftVert C i₀ (off j + 1))) =
            qInt (C.poly.v (shiftVert C i₀ (off j - 1))) (C.poly.v (shiftVert C i₀ (off j))) := by
          rw [← hnext_v, ← hprev_v]; exact hsh_ap.symm
        by_cases hlen1 : off (j - 1) + 1 = off j
        · have ht0_prev : (blocks[j - 1]'hjm_lt).t0 = true ∨ (blocks[j - 1]'hjm_lt).isAnc = true := by
            rcases htL_prev with htLp | hancp
            · rcases ruleBlocks_index_cases nodeGeom rule.la rule.ra rule.nodes hjm_lt with
                ⟨h1, hz⟩ | ⟨t, ht, hbt⟩ | ⟨hra1, hjeq⟩
              · right
                rw [ruleBlocks_getElem_la1' nodeGeom rule.nodes h1 hz hjm_lt]; rfl
              · left
                have hget := ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht
                simp only [hbt] at hget
                have hm' := hg.hmatch t ht
                have hstep : off (j - 1 + 1) = off (j - 1) + intLen C (cycShift (numIntervals_pos C) r0 t) := by
                  have := winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) ht
                  rwa [hbt] at this
                rw [show j - 1 + 1 = j by omega] at hstep
                have hl1 : intLen C (cycShift (numIntervals_pos C) r0 t) = 1 := by omega
                by_contra hnt0
                have hbf : (blocks[j - 1]'hjm_lt).t0 = false := Bool.eq_false_iff.mpr hnt0
                have hnm1 : (blocks[j - 1]'hjm_lt).isM1 = false := by
                  by_contra hm1
                  have hm1T : (blocks[j - 1]'hjm_lt).isM1 = true := Bool.eq_true_of_not_eq_false hm1
                  rw [hget] at hm1T htLp
                  rw [(hg.hm1_nt t ht hm1T).2.1] at htLp; cases htLp
                rw [hget] at hbf hnm1 htLp
                have hnot_tr := hm'.2.2.2.2.2.2.1 hbf hnm1
                have htr_end := hm'.2.2.2.2.2.2.2.1 htLp
                have hprev_eq : C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) (cycShift (numIntervals_pos C) r0 t))) =
                    deg3Idx C (cycShift (numIntervals_pos C) r0 t) := by
                  have h1 := intLen_eq_one_next_eq C (cycShift (numIntervals_pos C) r0 t) hl1
                  rw [← cycNext_eq_cycShift_one] at h1; rw [← h1, C.poly.prev_next]
                rw [hprev_eq] at htr_end
                exact hnot_tr htr_end
              · right
                rw [ruleBlocks_getElem_ra1' nodeGeom rule.nodes hra1 hjeq hjm_lt]; rfl
            · exact Or.inr hancp
          have hy_prev : RightEndpoint C i₀ (off (j - 1)) (off (j - 1 + 1)) (blocks[j - 1]'hjm_lt) .q0
              (qInt (C.poly.v (shiftVert C i₀ (off j))) (C.poly.v (shiftVert C i₀ (off j + 1)))) := by
            rw [hy_eq, show off j - 1 = off (j - 1) by omega, show off j = off (j - 1) + 1 by omega,
                show j - 1 + 1 = j by omega]
            exact RightEndpoint.q0 (by omega) ht0_prev
          obtain ⟨j', hj', kR', h1, h2, hy', hcond'⟩ := ih (by omega) hjm_lt hjm_lt hy_prev (by omega)
          exact ⟨j', hj', kR', h1, by omega, hy', hcond'⟩
        · have hge2 : off (j - 1) + 2 ≤ off j := by omega
          have hna_m1 : (blocks[j - 1]'hjm_lt).isAnc = false ∧ (blocks[j - 1]'hjm_lt).isM1 = false := by
            rcases ruleBlocks_index_cases nodeGeom rule.la rule.ra rule.nodes hjm_lt with
              ⟨h1, hz⟩ | ⟨t, ht, hbt⟩ | ⟨_, hjeq⟩
            · exfalso
              have hstep : off 0 + 1 = off 1 := by simp [off, winOffExt, h1, winOff]
              have hj1 : j = 1 := by omega
              rw [hz, hj1] at hge2; omega
            · have hget := ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht
              simp only [hbt] at hget
              have hm' := hg.hmatch t ht
              refine ⟨by rw [hget]; exact hm'.1, ?_⟩
              by_contra hm1
              have hm1T : (blocks[j - 1]'hjm_lt).isM1 = true := Bool.eq_true_of_not_eq_false hm1
              rw [hget] at hm1T
              have hl1 := hm'.2.2.2.2.1 hm1T
              have hstep : off (j - 1 + 1) = off (j - 1) + intLen C (cycShift (numIntervals_pos C) r0 t) := by
                have := winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) ht
                rwa [hbt] at this
              rw [show j - 1 + 1 = j by omega, hl1] at hstep; omega
            · exfalso
              have hstep : off (j - 1 + 1) = off (j - 1) + 1 := by
                have := winOffExt_ra_succ C r0 rule.la rule.nodes.length
                rwa [← hjeq] at this
              rw [show j - 1 + 1 = j by omega] at hstep; omega
          refine ⟨j - 1, hjm_lt, .deep, by omega, by omega, ?_, fun _ hq => by cases hq⟩
          rw [hy_eq, show j - 1 + 1 = j by omega]
          have htr_prev' : isTriEdge M.X C (shiftVert C i₀ (off j - 1)) := by rwa [← hprev_v]
          have hqd := RightEndpoint.qDeep (b := blocks[j - 1]'hjm_lt) (bLo := off (j - 1)) (bHi := off j)
            (off j - 1) (by omega) (by omega) hna_m1.1 hna_m1.2 htr_prev'
          rwa [show off j - 1 + 1 = off j by omega] at hqd

/-- Mirror **Canonical Left-Endpoint Normalization (`leftEndpoint_max_rep`):**
Every `LeftEndpoint` `(i, kL, x)` (`i < b ≤ blocks.length`) rises to a maximal block `i' ∈ [i, b - 1]`
with `LeftEndpoint ... i' kL' x` such that whenever `i' + 1 < b` and `kL' = .q0`, `x` is NOT shared
with block `i' + 1` (matching `NonModeledPair`'s left-side `q0` condition!). -/
theorem leftEndpoint_max_rep {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    {i b : Nat} (hib : i < b)
    (hb : b ≤ (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length)
    {kL : EndKind} {x : Plane}
    (hx : LeftEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length i)
      (winOffExt C r0 rule.la rule.nodes.length (i + 1))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[i]'(by omega)) kL x) :
    let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
    let i₀ := winBaseIdx C r0 rule.la
    let off := winOffExt C r0 rule.la rule.nodes.length
    ∃ (i' : Nat) (hi' : i' < blocks.length) (kL' : EndKind),
      i ≤ i' ∧ i' < b ∧
      LeftEndpoint C i₀ (off i') (off (i' + 1)) (blocks[i']'hi') kL' x ∧
      (i' + 1 < b → kL' = .q0 →
        let bL := blocks.getD i' defaultBlockSpec
        let bNext := blocks.getD (i' + 1) defaultBlockSpec
        (bL.isAnc = true ∧ (!bL.tL) = true) ∨
        ((!bL.isAnc) = true ∧ bL.tL = true ∧ (!bNext.t0) = true)) := by
  set blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
  set i₀ := winBaseIdx C r0 rule.la
  set off := winOffExt C r0 rule.la rule.nodes.length
  induction hd : b - 1 - i generalizing i kL with
  | zero =>
    refine ⟨i, by omega, kL, le_rfl, hib, hx, fun hlt => by omega⟩
  | succ d ih =>
    have hip1_lt : i + 1 < b := by omega
    have hi_lt : i < blocks.length := by omega
    have hip1_bl : i + 1 < blocks.length := by omega
    by_cases hcond : kL = .q0 →
        let bL := blocks.getD i defaultBlockSpec
        let bNext := blocks.getD (i + 1) defaultBlockSpec
        (bL.isAnc = true ∧ (!bL.tL) = true) ∨
        ((!bL.isAnc) = true ∧ bL.tL = true ∧ (!bNext.t0) = true)
    · exact ⟨i, hi_lt, kL, le_rfl, hib, hx, fun _ hq => hcond hq⟩
    · push Not at hcond
      obtain ⟨rfl, hnot_unsh⟩ := hcond
      have hget_i : blocks.getD i defaultBlockSpec = blocks[i]'hi_lt := list_getD_eq_getElem' ..
      have hget_n : blocks.getD (i + 1) defaultBlockSpec = blocks[i + 1]'hip1_bl := list_getD_eq_getElem' ..
      rw [hget_i, hget_n] at hnot_unsh
      have htrL : (blocks[i]'hi_lt).tL = true ∨ (blocks[i]'hi_lt).isAnc = true := LeftEndpoint.tri_of_q0 hx
      have ht0_next : (blocks[i + 1]'hip1_bl).t0 = true ∨ (blocks[i + 1]'hip1_bl).isAnc = true := by
        cases hanc_i : (blocks[i]'hi_lt).isAnc with
        | true =>
          have htL_i : (blocks[i]'hi_lt).tL = true := by
            by_contra hf
            exact hnot_unsh (Or.inl ⟨hanc_i, by simp [Bool.eq_false_iff.mpr hf]⟩)
          rcases ruleBlocks_index_cases nodeGeom rule.la rule.ra rule.nodes hi_lt with
            ⟨h1, hz⟩ | ⟨ti, hti, hbti⟩ | ⟨hra1, hieq⟩
          · -- `la = 1`, `i = 0`, so `i + 1 = 1 = blockOf 1 0`!
            have h0lt : 0 < rule.nodes.length := hg.hnodes_pos
            have hget_0 := ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes h0lt
            have hb0 : blockOf rule.la 0 = i + 1 := by simp [blockOf, h1, hz]
            simp only [hb0] at hget_0
            have hbi_eq : blocks[i]'hi_lt =
                leftAncSpec ((rule.nodes.map nodeGeom).getD 0 defaultBlockSpec).t0 :=
              ruleBlocks_getElem_la1' nodeGeom rule.nodes h1 hz hi_lt
            rw [hbi_eq] at htL_i; dsimp only [leftAncSpec] at htL_i
            rw [list_getD_eq_getElem' (rule.nodes.map nodeGeom) 0 defaultBlockSpec (by simp; omega)] at htL_i
            simp only [List.getElem_map] at htL_i
            left; rw [hget_0]; exact htL_i
          · have hget_ti := ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes hti
            simp only [hbti] at hget_ti
            rw [hget_ti, (hg.hmatch ti hti).1] at hanc_i; cases hanc_i
          · -- `i = blockOf la k` contradicts `i + 1 < blocks.length`!
            set L := blocks.length
            have hlen : L = rule.nodes.length + (if rule.la = 1 then 1 else 0) + (if rule.ra = 1 then 1 else 0) :=
              ruleBlocks_length nodeGeom rule.la rule.ra rule.nodes
            by_cases h1 : rule.la = 1 <;> simp only [blockOf, h1, hra1, ↓reduceIte] at hieq hlen <;> omega
        | false =>
          have htL_i : (blocks[i]'hi_lt).tL = true := htrL.resolve_right (by simp [hanc_i])
          left; by_contra hf
          exact hnot_unsh (Or.inr ⟨by simp [hanc_i], htL_i, by simp [Bool.eq_false_iff.mpr hf]⟩)
      obtain ⟨rJ, hrJ⟩ := ruleWindowGeom_junc_deg3 hg (by omega) hip1_bl
      have hdegJ : (unitNbs M.X (C.poly.v (shiftVert C i₀ (off (i + 1))))).card = 3 := by
        rw [hrJ]; exact deg3Idx_deg C rJ
      have htri_in : isTriEdge M.X C (C.poly.prev (shiftVert C i₀ (off (i + 1)))) :=
        ruleWindowGeom_tri_of_tL hg hi_lt htrL
      have htri_out : isTriEdge M.X C (shiftVert C i₀ (off (i + 1))) :=
        ruleWindowGeom_tri_of_t0 hg hip1_bl ht0_next
      have hsh_ap := (tri_deg3_shared_apex M.hX C (shiftVert C i₀ (off (i + 1))) hdegJ htri_in htri_out).1
      have hpos_i : off i + 1 ≤ off (i + 1) := ruleWindowGeom_block_len_pos hg hi_lt
      have hpos_n : off (i + 1) + 1 ≤ off (i + 2) := ruleWindowGeom_block_len_pos hg hip1_bl
      have hprev_v : C.poly.prev (shiftVert C i₀ (off (i + 1))) = shiftVert C i₀ (off (i + 1) - 1) := by
        have h1 := shiftVert_next C i₀ (off (i + 1) - 1)
        rw [show off (i + 1) - 1 + 1 = off (i + 1) by omega] at h1
        rw [← h1, C.poly.prev_next]
      have hnext_v : C.poly.next (shiftVert C i₀ (off (i + 1))) = shiftVert C i₀ (off (i + 1) + 1) :=
        shiftVert_next C i₀ (off (i + 1))
      cases hx with
      | q0 _ _ =>
        have hx_eq : qInt (C.poly.v (shiftVert C i₀ (off (i + 1) - 1))) (C.poly.v (shiftVert C i₀ (off (i + 1)))) =
            qInt (C.poly.v (shiftVert C i₀ (off (i + 1)))) (C.poly.v (shiftVert C i₀ (off (i + 1) + 1))) := by
          rw [← hprev_v, ← hnext_v]; exact hsh_ap
        by_cases hlen1 : off (i + 1) + 1 = off (i + 2)
        · have hx_next : LeftEndpoint C i₀ (off (i + 1)) (off (i + 2)) (blocks[i + 1]'hip1_bl) .q0
              (qInt (C.poly.v (shiftVert C i₀ (off (i + 1) - 1))) (C.poly.v (shiftVert C i₀ (off (i + 1))))) := by
            rw [hx_eq, show off (i + 1) = off (i + 2) - 1 by omega, show off (i + 2) - 1 + 1 = off (i + 2) by omega]
            exact LeftEndpoint.q0 (by omega) (by
              rcases ht0_next with ht0n | hancn
              · rcases ruleBlocks_index_cases nodeGeom rule.la rule.ra rule.nodes hip1_bl with
                  ⟨_, hz⟩ | ⟨t, ht, hbt⟩ | ⟨hra1, heq⟩
                · omega
                · left
                  have hget := ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht
                  simp only [hbt] at hget
                  have hm' := hg.hmatch t ht
                  have hstep : off (i + 2) = off (i + 1) + intLen C (cycShift (numIntervals_pos C) r0 t) := by
                    have := winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) ht
                    rwa [hbt] at this
                  have hl1 : intLen C (cycShift (numIntervals_pos C) r0 t) = 1 := by omega
                  by_contra hntL
                  have hbf : (blocks[i + 1]'hip1_bl).tL = false := Bool.eq_false_iff.mpr hntL
                  have hnm1 : (blocks[i + 1]'hip1_bl).isM1 = false := by
                    by_contra hm1
                    have hm1T : (blocks[i + 1]'hip1_bl).isM1 = true := Bool.eq_true_of_not_eq_false hm1
                    rw [hget] at hm1T ht0n
                    rw [(hg.hm1_nt t ht hm1T).1] at ht0n; cases ht0n
                  rw [hget] at hbf hnm1 ht0n
                  have hnot_tr := hm'.2.2.2.2.2.2.2.2 hbf hnm1
                  have hprev_eq : C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) (cycShift (numIntervals_pos C) r0 t))) =
                      deg3Idx C (cycShift (numIntervals_pos C) r0 t) := by
                    have h1 := intLen_eq_one_next_eq C (cycShift (numIntervals_pos C) r0 t) hl1
                    rw [← cycNext_eq_cycShift_one] at h1; rw [← h1, C.poly.prev_next]
                  rw [hprev_eq] at hnot_tr
                  exact hnot_tr (hm'.2.2.2.2.2.1 ht0n)
                · right
                  rw [ruleBlocks_getElem_ra1' nodeGeom rule.nodes hra1 heq hip1_bl]; rfl
              · exact Or.inr hancn)
          obtain ⟨i', hi', kL', h1, h2, hx', hcond'⟩ := ih (by omega) hx_next (by omega)
          exact ⟨i', hi', kL', by omega, h2, hx', hcond'⟩
        · have hge2 : off (i + 1) + 2 ≤ off (i + 2) := by omega
          have hna_m1 : (blocks[i + 1]'hip1_bl).isAnc = false ∧ (blocks[i + 1]'hip1_bl).isM1 = false := by
            rcases ruleBlocks_index_cases nodeGeom rule.la rule.ra rule.nodes hip1_bl with
              ⟨_, hz⟩ | ⟨t, ht, hbt⟩ | ⟨_, heq⟩
            · omega
            · have hget := ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht
              simp only [hbt] at hget
              have hm' := hg.hmatch t ht
              refine ⟨by rw [hget]; exact hm'.1, ?_⟩
              by_contra hm1
              have hm1T : (blocks[i + 1]'hip1_bl).isM1 = true := Bool.eq_true_of_not_eq_false hm1
              rw [hget] at hm1T
              have hl1 := hm'.2.2.2.2.1 hm1T
              have hstep : off (i + 2) = off (i + 1) + intLen C (cycShift (numIntervals_pos C) r0 t) := by
                have := winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) ht
                rwa [hbt] at this
              rw [hl1] at hstep; omega
            · exfalso
              have hstep : off (i + 2) = off (i + 1) + 1 := by
                have := winOffExt_ra_succ C r0 rule.la rule.nodes.length
                rwa [← heq] at this
              omega
          refine ⟨i + 1, hip1_bl, .deep, by omega, hip1_lt, ?_, fun _ hq => by cases hq⟩
          rw [hx_eq]
          exact LeftEndpoint.qDeep (off (i + 1)) le_rfl hge2 hna_m1.1 hna_m1.2 htri_out

/-! ## Section 3: `futureSelSet`, `WinInv`, & Automatic `preSwap` Cleanup -/

/-- Exact finite set of all future selectable vertices (`RightEndpoint`s of blocks `j ≥ jMin`). -/
noncomputable def futureSelSet {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (i₀ : Fin C.poly.verts.length) (off : Nat → Nat) (blocks : List GeomBlockSpec)
    (jMin : Nat) : Finset Plane := by
  classical
  exact M.X.filter fun y =>
    ∃ (j : Nat) (hj : j < blocks.length) (kR : EndKind),
      jMin ≤ j ∧ RightEndpoint C i₀ (off j) (off (j + 1)) (blocks[j]'hj) kR y

lemma mem_futureSelSet_iff {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (i₀ : Fin C.poly.verts.length) (off : Nat → Nat) (blocks : List GeomBlockSpec)
    (jMin : Nat) {y : Plane} :
    y ∈ futureSelSet C i₀ off blocks jMin ↔
      y ∈ M.X ∧ ∃ (j : Nat) (hj : j < blocks.length) (kR : EndKind),
        jMin ≤ j ∧ RightEndpoint C i₀ (off j) (off (j + 1)) (blocks[j]'hj) kR y := by
  classical
  simp [futureSelSet]

lemma futureSelSet_anti {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (i₀ : Fin C.poly.verts.length) (off : Nat → Nat) (blocks : List GeomBlockSpec)
    {j₁ j₂ : Nat} (h : j₁ ≤ j₂) :
    futureSelSet C i₀ off blocks j₂ ⊆ futureSelSet C i₀ off blocks j₁ := by
  intro y hy
  rw [mem_futureSelSet_iff] at hy ⊢
  obtain ⟨hyX, j, hj, kR, hj2, hR⟩ := hy
  exact ⟨hyX, j, hj, kR, le_trans h hj2, hR⟩

/-- Unified `proc` accessor on `JuncFrontier M`. -/
def juncProc {M : MinimalCounterexample19_72} : JuncFrontier M → Finset Plane
  | .std F => F.proc
  | .m1 F => F.proc
  | .m1In F => F.proc

/-- Unified `charged` accessor on `JuncFrontier M`. -/
def juncCharged {M : MinimalCounterexample19_72} : JuncFrontier M → Finset Plane
  | .std F => F.charged
  | .m1 F => F.charged
  | .m1In F => F.charged

/-- Master window execution invariant `WinInv` preserved at every step `t = 0 .. rule.nodes.length`. -/
structure WinInv {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (nodeGeom : Nat → GeomBlockSpec) (r0 : Fin (numIntervals C))
    (rule : RuleSpec) (t : Nat) (F : JuncFrontier M) : Prop where
  hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
           (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t) (juncProc F)
  hch_disj : (∀ Fmi, F ≠ .m1In Fmi) → Disjoint (juncCharged F)
           (futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
             (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t))
  hstd : ∀ Fs, F = .std Fs →
    (∀ q, Fs.qCur = some q →
      0 < blockOf rule.la t ∧
      ∃ hbl : blockOf rule.la t - 1 < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length,
        LeftEndpoint C (winBaseIdx C r0 rule.la)
          (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t - 1))
          (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
          ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t - 1]'hbl) .q0 q) ∧
    (Fs.qCur = none →
      blockOf rule.la t = 0 ∨
      ∃ hbl : blockOf rule.la t - 1 < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length,
        ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t - 1]'hbl).isAnc = false ∧
        ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t - 1]'hbl).tL = false) ∧
    (∀ u, Fs.sCur = some u →
      u ∉ futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
            (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t)) ∧
    Fs.preSet ⊆ unitNbs M.X Fs.pCur \
      (Fs.charged ∪ Fs.deferred ∪
       futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
         (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t)) ∧
    (t = 0 → ¬ isTriEdge M.X C (deg3Idx C r0) →
      unitNbs M.X Fs.pCur ⊆ insert (C.poly.v (C.poly.next (deg3Idx C r0))) (Fs.charged ∪ Fs.deferred)) ∧
    (0 < blockOf rule.la t → ∀ hbl : blockOf rule.la t - 1 < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length,
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t - 1]'hbl).isM1 = false)
  hm1 : ∀ Fm, F = .m1 Fm →
    0 < t ∧ intLen C (cycShift (numIntervals_pos C) r0 (t - 1)) = 1 ∧
    ¬ isTriEdge M.X C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t - 1))) ∧
    (∀ w ∈ Fm.preSet, w ∉ Fm.proc) ∧
    (∀ q, Fm.qLeft = some q →
      1 < blockOf rule.la t ∧
      ∃ hbl : blockOf rule.la t - 2 < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length,
        LeftEndpoint C (winBaseIdx C r0 rule.la)
          (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t - 2))
          (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t - 1))
          ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t - 2]'hbl) .q0 q) ∧
    (Fm.qLeft = none →
      blockOf rule.la t ≤ 1 ∨
      ∃ hbl : blockOf rule.la t - 2 < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length,
        ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t - 2]'hbl).isAnc = false ∧
        ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t - 2]'hbl).tL = false) ∧
    (∀ w ∈ unitNbs M.X Fm.pCur,
      w ≠ C.poly.v (C.poly.prev (deg3Idx C (cycShift (numIntervals_pos C) r0 t))) →
      ∀ x ∈ Fm.proc, x ≠ Fm.pCur → dist x w = 1 → w ∈ Fm.preSet)
  hm1In : ∀ Fmi, F = .m1In Fmi →
    (∃ ht : t < rule.nodes.length, (nodeGeom (rule.nodes[t]'ht)).isM1 = true) ∧
    C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 t))) ∉ Fmi.charged ∧
    0 < blockOf rule.la t ∧
    (∃ hbl : blockOf rule.la t - 1 < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length,
      LeftEndpoint C (winBaseIdx C r0 rule.la)
        (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t - 1))
        (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
        ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t - 1]'hbl) .q0 Fmi.qSel)

/-- Zero-cost `preSwap` future-set cleanup on `FrontierCov`: erasing `S = futureSelSet ... b`
from `F.charged` preserves `FrontierCov` and `SoundPool13` whenever `pPrev ∉ S` and every
`v ∈ S` adjacent to `F.proc \ {F.pCur}` already lies in `F.deferred ∪ F.preSet`! -/
theorem frontierCov_erase_futureSel {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    {F : Frontier M} {i : Fin C.poly.verts.length} {P : List DP13}
    (hcov : FrontierCov C F i) (hP : SoundPool13 F P)
    (S : Finset Plane)
    (hpPrev_not : C.poly.v (C.poly.prev i) ∉ S)
    (hno_nb : ∀ v ∈ S, ∀ x ∈ F.proc, x ≠ F.pCur → dist x v = 1 → v ∈ F.deferred ∨ v ∈ F.preSet) :
    let F' := eraseChargedFrontier F S
    F'.proc = F.proc ∧ F'.pCur = F.pCur ∧ F'.qCur = F.qCur ∧ F'.sCur = F.sCur ∧ F'.preSet = F.preSet ∧
    Disjoint F'.charged S ∧
    FrontierCov C F' i ∧ SoundPool13 F' P := by
  classical
  let F' := eraseChargedFrontier F S
  refine ⟨rfl, rfl, rfl, rfl, rfl, Finset.disjoint_left.mpr fun _ hx => (Finset.mem_sdiff.mp hx).2,
    ⟨hcov.hpCur, Finset.mem_sdiff.mpr ⟨hcov.hpPrev_ch, hpPrev_not⟩, hcov.hq_tri, hcov.hpre_nb, ?_⟩,
    soundPool13_preSwap S hP⟩
  intro x hx hne v hv
  rcases Finset.mem_union.mp (hcov.hcov_inner x hx hne hv) with hcd | hpre
  · rcases Finset.mem_union.mp hcd with hc | hd
    · by_cases hvS : v ∈ S
      · rcases hno_nb v hvS x hx hne (Finset.mem_filter.mp hv).2 with hd' | hpre'
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hd')
        · exact Finset.mem_union_right _ hpre'
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hc, hvS⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hd)
  · exact Finset.mem_union_right _ hpre

/-- Zero-cost `preSwap` future-set cleanup on `M1OutCov`: erasing `S` from `F.charged` preserves
`M1OutCov` and `SoundPoolM1Out` whenever `pPrev ∉ S` and every `v ∈ S` adjacent to `F.proc \ {F.pCur}`
already lies in `insert F.pCur (insOpt F.qLeft ∅) ∪ unitNbs M.X F.pCur`! -/
theorem m1OutCov_erase_futureSel {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    {F : M1OutFrontier M} {i : Fin C.poly.verts.length} {P : List DP14}
    (hcov : M1OutCov C F i) (hP : SoundPoolM1Out F P)
    (S : Finset Plane)
    (hpPrev_not : C.poly.v (C.poly.prev i) ∉ S)
    (hno_nb : ∀ v ∈ S, ∀ x ∈ F.proc, x ≠ F.pCur → dist x v = 1 →
      v = F.pCur ∨ F.qLeft = some v ∨ v ∈ unitNbs M.X F.pCur) :
    let F' := eraseChargedM1Out F S
    F'.proc = F.proc ∧ F'.pCur = F.pCur ∧ F'.qLeft = F.qLeft ∧ F'.preSet = F.preSet ∧
    Disjoint F'.charged S ∧
    M1OutCov C F' i ∧ SoundPoolM1Out F' P := by
  classical
  let F' := eraseChargedM1Out F S
  have hqL_eq : F'.qLeft = F.qLeft := rfl
  have hch_eq : F'.charged = F.charged \ S := rfl
  refine ⟨rfl, rfl, rfl, rfl, Finset.disjoint_left.mpr fun _ hx => (Finset.mem_sdiff.mp hx).2,
    ⟨hcov.hpCur, Finset.mem_sdiff.mpr ⟨hcov.hpPrev_ch, hpPrev_not⟩, ?_⟩,
    soundPoolM1Out_preSwap S hP⟩
  intro x hx hne v hv
  rcases Finset.mem_union.mp (hcov.hcov_inner x hx hne hv) with hL | hR
  · rcases Finset.mem_insert.mp hL with rfl | hins
    · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
    · by_cases hvS : v ∈ S
      · rcases hno_nb v hvS x hx hne (Finset.mem_filter.mp hv).2 with rfl | hq | hnb
        · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (by rw [hqL_eq, hq]; simp [insOpt]))
        · exact Finset.mem_union_right _ hnb
      · refine Finset.mem_union_left _ (Finset.mem_insert_of_mem ?_)
        cases hq : F.qLeft with
        | none =>
          rw [hq, insOpt] at hins
          rw [hqL_eq, hq, insOpt, hch_eq]
          exact Finset.mem_sdiff.mpr ⟨hins, hvS⟩
        | some q =>
          rw [hq, insOpt, Finset.mem_insert] at hins
          rw [hqL_eq, hq, insOpt, hch_eq, Finset.mem_insert]
          rcases hins with rfl | hc
          · exact Or.inl rfl
          · exact Or.inr (Finset.mem_sdiff.mpr ⟨hc, hvS⟩)
  · exact Finset.mem_union_right _ hR

/-- Zero-cost `preSwap` future-set cleanup on `M1InCov`! -/
theorem m1InCov_erase_futureSel {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    {F : M1InFrontier M} {i : Fin C.poly.verts.length} {P : List DP13}
    (hcov : M1InCov C F i) (hP : SoundPoolM1In F P)
    (S : Finset Plane)
    (hpPrev_not : C.poly.v (C.poly.prev i) ∉ S)
    (hno_nb : ∀ v ∈ S, ∀ x ∈ F.proc, x ≠ F.pCur → dist x v = 1 →
      v = F.pCur ∨ v = F.qSel ∨ v ∈ unitNbs M.X F.pCur) :
    let F' := eraseChargedM1In F S
    F'.proc = F.proc ∧ F'.pCur = F.pCur ∧ F'.qSel = F.qSel ∧
    Disjoint F'.charged S ∧
    M1InCov C F' i ∧ SoundPoolM1In F' P := by
  classical
  let F' := eraseChargedM1In F S
  refine ⟨rfl, rfl, rfl, Finset.disjoint_left.mpr fun _ hx => (Finset.mem_sdiff.mp hx).2,
    ⟨hcov.hpCur, Finset.mem_sdiff.mpr ⟨hcov.hpPrev_ch, hpPrev_not⟩, hcov.hq_tri, ?_⟩,
    soundPoolM1In_preSwap S hP⟩
  intro x hx hne v hv
  rcases Finset.mem_union.mp (hcov.hcov_inner x hx hne hv) with hL | hR
  · simp only [Finset.mem_insert] at hL
    rcases hL with rfl | rfl | hc
    · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
    · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    · by_cases hvS : v ∈ S
      · rcases hno_nb v hvS x hx hne (Finset.mem_filter.mp hv).2 with rfl | rfl | hnb
        · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        · exact Finset.mem_union_right _ hnb
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hc, hvS⟩)))
  · exact Finset.mem_union_right _ hR

end Erdos1066.Lower19_72.OuterWindowExec
