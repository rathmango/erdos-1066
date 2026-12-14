module

public import Erdos1066.Lower19_72_OuterM1ExactOffset
public import Erdos1066.Lower19_72_OuterPreSwap

@[expose] public section

/-!
# Universal `ψ(r)` Virtual-Junction Angle Model & Endpoint-Aware Exact-Offset Bounds (`19 / 72`)

Zero-`sorry`, zero-`native_decide` geometric bridge turning the Round 18 Exact-Offset Realized-Cone
Guard (`v6`) into exact Lean 4 separation theorems over `C : OuterBoundary M.X`:

1. **Universal Virtual-Junction Angle `psiAngle` (`Section 1`):**
   Defines `intTEff C r := π/3 - intervalTurn C r` and `psiAngle C r0 m` (`ψ(m+1) = ψ(m) + π/3 - T_eff(m)`),
   proving UNIFORMLY for ALL intervals (tri, non-tri, AND `M1`!):
   - Every edge `k` of interval `m` lies in `[ψ(m) - T_eff(m), ψ(m)]` (`walkAngle_interval_mem_psi`).
   - If the left edge of interval `m` is triangular (`t0 = true`), `θ(e_0) = ψ(m)` EXACTLY (`walkAngle_first_eq_psi_of_tri`).
   - If the right edge of interval `m` is triangular (`tL = true`), `θ(e_{D-1}) = ψ(m) - T_eff(m)` EXACTLY (`walkAngle_last_eq_psi_sub_of_tri`).
   - For `la = tri4`, `θ(e_{-1}) = ψ(0) - π/3` EXACTLY (`walkAngle_la_tri4_eq`).
   - For `ra = tri4`, `θ(e_{end}) = ψ(k)` EXACTLY (`walkAngle_ra_tri4_eq`).
2. **Exact Endpoint-Aware Left/Right Projection Bounds (`Section 2`):**
   - `left_p_proj_ge_end`, `left_q_proj_ge_end`, `left_t_proj_ge_end`,
   - `right_p_proj_ge_start`, `right_q_proj_ge_start`, `right_t_proj_ge_start`,
   - `left_interiorNb_proj_ge`, `right_interiorNb_proj_ge` (covering `u_5`, `w_A`, `w_B`!).
3. **Corner-Neighbor Sector Angle Bounds (`Section 3`):**
   Proves `bdIntNb_eq_add_uVec` giving the exact `uVec (walkAngle + α)` representation for ANY
   interior unit neighbor (`u_5`, `w_A`, `w_B`) in its proved angle sector!
-/

namespace Erdos1066.Lower19_72.OuterWindowSound

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.GeomBook
open Erdos1066.Lower19_72.ConeChord
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.CertCheck
open Erdos1066.Lower19_72.OuterDecomp
open Erdos1066.Lower19_72.OuterChord
open Erdos1066.Lower19_72.OuterInterval
open Erdos1066.Lower19_72.OuterWindowBridge
open Erdos1066.Lower19_72.OuterExactOffset
open Erdos1066.Lower19_72.OuterM1ExactOffset

/-! ## Section 1: Universal Virtual-Junction Angle `psiAngle` -/

/-- Effective CW curvature defect `T_eff(r) = π/3 - intervalTurn C r ≥ 0` owned by interval `r`.
For non-`M1` intervals, `T_eff = δ_L + T_int + δ_R`; for `M1`, `T_eff = π/3 + dm1`. -/
noncomputable def intTEff {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) : ℝ :=
  Real.pi / 3 - intervalTurn C r

/-- Cumulative boundary-edge offset from `deg3Idx C r0` to `deg3Idx C (r0 + m)`. -/
noncomputable def winOff {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r0 : Fin (numIntervals C)) : ℕ → ℕ
  | 0 => 0
  | m + 1 => winOff C r0 m + intLen C (cycShift (numIntervals_pos C) r0 m)

/-- Universal virtual-junction angle `ψ(m)` at the start of interval `r0 + m`:
`ψ(m + 1) = ψ(m) + π/3 - T_eff(r0 + m) = ψ(m) + intervalTurn C (r0 + m)`. -/
noncomputable def psiAngle {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r0 : Fin (numIntervals C)) : ℕ → ℝ
  | 0 => walkAngle C (deg3Idx C r0) 0 + (bdAlphaOut M.X C (deg3Idx C r0) - Real.pi / 3)
  | m + 1 => psiAngle C r0 m + Real.pi / 3 - intTEff C (cycShift (numIntervals_pos C) r0 m)

lemma shiftVert_add {X : Finset Plane} (C : OuterBoundary X) (i₀ : Fin C.poly.verts.length) (a b : ℕ) :
    shiftVert C (shiftVert C i₀ a) b = shiftVert C i₀ (a + b) := by
  ext
  simp only [shiftVert]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

lemma shiftVert_intLen {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) :
    shiftVert C (deg3Idx C r) (intLen C r) = deg3Idx C (cycNext (numIntervals_pos C) r) := by
  exact intVert_last C r

private lemma cycShift_succ_eq {K : ℕ} (hK : 0 < K) (r0 : Fin K) (m : ℕ) :
    cycShift hK r0 (m + 1) = cycNext hK (cycShift hK r0 m) := by
  rw [← cycShift_add hK r0 m 1, ← cycNext_eq_cycShift_one hK]

lemma shiftVert_winOff {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r0 : Fin (numIntervals C)) (m : ℕ) :
    shiftVert C (deg3Idx C r0) (winOff C r0 m) = deg3Idx C (cycShift (numIntervals_pos C) r0 m) := by
  induction m with
  | zero =>
    simp only [winOff, shiftVert_zero, cycShift_zero]
  | succ m' ih =>
    simp only [winOff]
    rw [← shiftVert_add, ih, shiftVert_intLen, ← cycShift_succ_eq]

lemma walkAngle_shift_diff {X : Finset Plane} (C : OuterBoundary X)
    (i₀ : Fin C.poly.verts.length) (a k : ℕ) :
    walkAngle C i₀ (a + k) - walkAngle C i₀ a =
      walkAngle C (shiftVert C i₀ a) k - walkAngle C (shiftVert C i₀ a) 0 := by
  induction k with
  | zero => simp
  | succ k' ih =>
    rw [show a + (k' + 1) = (a + k') + 1 by omega, walkAngle_succ, walkAngle_succ, shiftVert_add,
      show a + (k' + 1) = a + k' + 1 by omega]
    linarith

lemma walkAngle_int_start_eq {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r0 : Fin (numIntervals C)) (m : ℕ) :
    walkAngle C (deg3Idx C r0) (winOff C r0 m) =
      psiAngle C r0 m - (bdAlphaOut M.X C (deg3Idx C (cycShift (numIntervals_pos C) r0 m)) - Real.pi / 3) := by
  induction m with
  | zero =>
    simp [winOff, psiAngle, cycShift_zero]
  | succ m' ih =>
    set r := cycShift (numIntervals_pos C) r0 m'
    set rNext := cycShift (numIntervals_pos C) r0 (m' + 1)
    set D := intLen C r
    have hD_pos : 1 ≤ D := intLen_pos C r
    have hrNext : rNext = cycNext (numIntervals_pos C) r := cycShift_succ_eq (numIntervals_pos C) r0 m'
    have hsh_off : shiftVert C (deg3Idx C r0) (winOff C r0 m') = deg3Idx C r := shiftVert_winOff C r0 m'
    have hstep_eq : winOff C r0 (m' + 1) = winOff C r0 m' + (D - 1) + 1 := by
      change winOff C r0 m' + D = winOff C r0 m' + (D - 1) + 1
      omega
    have hsh_end : shiftVert C (deg3Idx C r0) (winOff C r0 m' + (D - 1) + 1) = deg3Idx C rNext := by
      rw [← hstep_eq]
      exact shiftVert_winOff C r0 (m' + 1)
    have h_end_diff := walkAngle_shift_diff C (deg3Idx C r0) (winOff C r0 m') (D - 1)
    rw [hsh_off, walkAngle_interval_end_eq C r] at h_end_diff
    have h_junc := walkAngle_deg3_junction C (deg3Idx C r0) (winOff C r0 m' + (D - 1)) rNext hsh_end
    rw [hstep_eq]
    have hneg_sum : ∑ j : Fin (D - 1), (Real.pi - C.poly.polyAngle (intVert C r (j.val + 1))) =
        - ∑ j : Fin (D - 1), (C.poly.polyAngle (intVert C r (j.val + 1)) - Real.pi) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
    have hteff : psiAngle C r0 (m' + 1) = psiAngle C r0 m' + intervalTurn C r := by
      change psiAngle C r0 m' + Real.pi / 3 - intTEff C r = psiAngle C r0 m' + intervalTurn C r
      unfold intTEff; ring
    have hturn : intervalTurn C r =
        (Real.pi / 2 - bdAlphaOut M.X C (deg3Idx C r)) -
        (∑ j : Fin (D - 1), (C.poly.polyAngle (intVert C r (j.val + 1)) - Real.pi)) +
        (Real.pi / 2 - bdBetaIn M.X C (deg3Idx C rNext)) := by
      unfold intervalTurn
      rw [← hrNext, hneg_sum]; ring
    linarith

lemma walkAngle_int_end_eq {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r0 : Fin (numIntervals C)) (m : ℕ) :
    let r := cycShift (numIntervals_pos C) r0 m
    let rNext := cycShift (numIntervals_pos C) r0 (m + 1)
    walkAngle C (deg3Idx C r0) (winOff C r0 m + (intLen C r - 1)) =
      psiAngle C r0 m - intTEff C r + (bdBetaIn M.X C (deg3Idx C rNext) - Real.pi / 3) := by
  intro r rNext
  have hrNext : rNext = cycNext (numIntervals_pos C) r := cycShift_succ_eq (numIntervals_pos C) r0 m
  have hsh_off : shiftVert C (deg3Idx C r0) (winOff C r0 m) = deg3Idx C r := shiftVert_winOff C r0 m
  have hdiff := walkAngle_shift_diff C (deg3Idx C r0) (winOff C r0 m) (intLen C r - 1)
  rw [hsh_off, walkAngle_interval_end_eq C r] at hdiff
  have hst := walkAngle_int_start_eq C r0 m
  have hneg_sum : ∑ j : Fin (intLen C r - 1), (Real.pi - C.poly.polyAngle (intVert C r (j.val + 1))) =
      - ∑ j : Fin (intLen C r - 1), (C.poly.polyAngle (intVert C r (j.val + 1)) - Real.pi) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
  unfold intTEff intervalTurn
  rw [← hrNext, hneg_sum]
  linarith

/-- **Universal Monotone Interval Angle Envelope (`walkAngle_interval_mem_psi`):**
For EVERY interval `m` (`r = r0 + m`, tri, non-tri, OR `M1`) and EVERY edge `k < intLen C r`,
`walkAngle C (deg3Idx C r0) (winOff C r0 m + k) ∈ [ψ(m) - T_eff(r), ψ(m)]`! -/
theorem walkAngle_interval_mem_psi {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r0 : Fin (numIntervals C)) (m : ℕ) {k : ℕ}
    (hk : k < intLen C (cycShift (numIntervals_pos C) r0 m)) :
    let r := cycShift (numIntervals_pos C) r0 m
    psiAngle C r0 m - intTEff C r ≤ walkAngle C (deg3Idx C r0) (winOff C r0 m + k) ∧
    walkAngle C (deg3Idx C r0) (winOff C r0 m + k) ≤ psiAngle C r0 m := by
  intro r
  have hk_r : k < intLen C r := hk
  have hsh : shiftVert C (deg3Idx C r0) (winOff C r0 m) = deg3Idx C r := shiftVert_winOff C r0 m
  have hanti1 := walkAngle_interval_antitone C r (k₁ := 0) (k₂ := k) (Nat.zero_le k) hk_r
  have hanti2 := walkAngle_interval_antitone C r (k₁ := k) (k₂ := intLen C r - 1) (by omega) (by omega)
  have hd_k := walkAngle_shift_diff C (deg3Idx C r0) (winOff C r0 m) k
  have hd_end := walkAngle_shift_diff C (deg3Idx C r0) (winOff C r0 m) (intLen C r - 1)
  rw [hsh] at hd_k hd_end
  have hst := walkAngle_int_start_eq C r0 m
  have hend := walkAngle_int_end_eq C r0 m
  have hα := (bdFlank_spec M.hX C (deg3Idx C r) (M.deg_ge_three (C.mem_X _))).2.2.2.2.1
  have hβ := (bdFlank_spec M.hX C (deg3Idx C (cycShift (numIntervals_pos C) r0 (m + 1)))
    (M.deg_ge_three (C.mem_X _))).2.2.2.2.2
  constructor <;> linarith

/-- **Exact Start-Edge Identity (`t0 = true`):**
If the first edge of interval `m` is triangular, `walkAngle ... (winOff m) = ψ(m)` EXACTLY! -/
theorem walkAngle_first_eq_psi_of_tri {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r0 : Fin (numIntervals C)) (m : ℕ)
    (htri : isTriEdge M.X C (deg3Idx C (cycShift (numIntervals_pos C) r0 m))) :
    walkAngle C (deg3Idx C r0) (winOff C r0 m) = psiAngle C r0 m := by
  have hst := walkAngle_int_start_eq C r0 m
  have hα := bdAlphaOut_eq_pi_div_three_of_isTri M.hX C _ (M.deg_ge_three (C.mem_X _)) htri
  linarith

/-- **Exact End-Edge Identity (`tL = true`):**
If the last edge of interval `m` is triangular, `walkAngle ... (winOff m + D - 1) = ψ(m) - T_eff(m)` EXACTLY! -/
theorem walkAngle_last_eq_psi_sub_of_tri {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r0 : Fin (numIntervals C)) (m : ℕ)
    (htri : isTriEdge M.X C (C.poly.prev (deg3Idx C (cycShift (numIntervals_pos C) r0 (m + 1))))) :
    let r := cycShift (numIntervals_pos C) r0 m
    walkAngle C (deg3Idx C r0) (winOff C r0 m + (intLen C r - 1)) =
      psiAngle C r0 m - intTEff C r := by
  intro r
  have hend := walkAngle_int_end_eq C r0 m
  have hβ := bdBetaIn_eq_pi_div_three_of_isTri M.hX C _ (M.deg_ge_three (C.mem_X _)) htri
  linarith

/-- **Exact Left-Anchor `la = tri4` Incoming-Edge Identity:**
When `(prev (deg3Idx C r0), deg3Idx C r0)` is triangular, the walk starting at `prev (deg3Idx C r0)`
has edge `0` at exact angle `walkAngle_r0(0) + (bdAlphaOut r0 - π/3) - π/3 = ψ(0) - π/3` (shifted by constant)! -/
theorem walkAngle_la_tri4_diff {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r0 : Fin (numIntervals C))
    (htri_prev : isTriEdge M.X C (C.poly.prev (deg3Idx C r0))) :
    let iPrev := C.poly.prev (deg3Idx C r0)
    walkAngle C iPrev 1 - walkAngle C iPrev 0 =
      Real.pi / 3 - (bdAlphaOut M.X C (deg3Idx C r0) - Real.pi / 3) := by
  intro iPrev
  have hsh : shiftVert C iPrev 1 = deg3Idx C r0 := by
    rw [← shiftVert_next C iPrev 0, shiftVert_zero, C.poly.next_prev]
  have hj := walkAngle_deg3_junction C iPrev 0 r0 hsh
  have hβ := bdBetaIn_eq_pi_div_three_of_isTri M.hX C (deg3Idx C r0) (M.deg_ge_three (C.mem_X _)) htri_prev
  linarith

/-- **Exact Right-Anchor `ra = tri4` Outgoing-Edge Identity:**
When `(deg3Idx C (r0 + k), next ...)` is triangular, edge `winOff C r0 k` has exact angle `ψ(k)`! -/
theorem walkAngle_ra_tri4_eq {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r0 : Fin (numIntervals C)) (k : ℕ)
    (htri_next : isTriEdge M.X C (deg3Idx C (cycShift (numIntervals_pos C) r0 k))) :
    walkAngle C (deg3Idx C r0) (winOff C r0 k) = psiAngle C r0 k :=
  walkAngle_first_eq_psi_of_tri C r0 k htri_next

/-! ## Section 2: Exact Endpoint-Aware Left/Right Projection Lower Bounds -/

private lemma cos_ge_of_dev {θ φ dev : ℝ}
    (hdev : dev ≤ Real.pi / 2) (hlo : -dev ≤ θ - φ) (hhi : θ - φ ≤ dev) :
    Real.cos dev ≤ Real.cos (θ - φ) := by
  have hmin := cos_ge_min_of_mem_Icc (α := -dev) (β := dev) (θ := θ - φ)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hlo hhi
  simpa [Real.cos_neg] using hmin

/-- Left boundary vertex `p_a` (`a + 1 ≤ R`): peeling off the final edge `R - 1` yields
`cos (walkAngle (R - 1) - φ) ≤ ⟨p_R - p_a, uVec φ⟩` (and `+ cos dev` if `a + 2 ≤ R`)! -/
theorem left_p_proj_ge_end {X : Finset Plane} (C : OuterBoundary X)
    (i₀ : Fin C.poly.verts.length) {a R : ℕ} (haR : a + 1 ≤ R)
    {φ dev : ℝ} (hdev : dev ≤ Real.pi / 2)
    (hang : ∀ k, a ≤ k → k < R → -dev ≤ walkAngle C i₀ k - φ ∧ walkAngle C i₀ k - φ ≤ dev) :
    Real.cos (walkAngle C i₀ (R - 1) - φ) +
      ((R - 1 - a : ℕ) : ℝ) * Real.cos dev ≤
      dot2 (C.poly.v (shiftVert C i₀ R) - C.poly.v (shiftVert C i₀ a)) (uVec φ) := by
  rw [polyline_diff_eq_sum_Ico C i₀ (by omega), dot2_sum_left]
  have hsum_eq : (∑ k ∈ Finset.Ico a R, dot2 (uVec (walkAngle C i₀ k)) (uVec φ)) =
      ∑ k ∈ Finset.Ico a R, Real.cos (walkAngle C i₀ k - φ) :=
    Finset.sum_congr rfl fun k _ => dot2_uVec_eq_cos _ _
  rw [hsum_eq]
  have hsplit : Finset.Ico a R = insert (R - 1) (Finset.Ico a (R - 1)) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hnot : R - 1 ∉ Finset.Ico a (R - 1) := by simp
  rw [hsplit, Finset.sum_insert hnot]
  have hrest : ((R - 1 - a : ℕ) : ℝ) * Real.cos dev ≤
      ∑ k ∈ Finset.Ico a (R - 1), Real.cos (walkAngle C i₀ k - φ) := by
    have hc : ((R - 1 - a : ℕ) : ℝ) * Real.cos dev = ∑ _k ∈ Finset.Ico a (R - 1), Real.cos dev := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    rw [hc]
    refine Finset.sum_le_sum fun k hk => ?_
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
    obtain ⟨h1, h2⟩ := hang k hk1 (by omega)
    exact cos_ge_of_dev hdev h1 h2
  linarith

/-- Left triangle apex `q_a` (`a + 2 ≤ R`, interior before junction): peeling off final edge `R - 1` yields
`cos (walkAngle (R - 1) - φ) + cos_lo ≤ ⟨p_R - q_a, uVec φ⟩`! -/
theorem left_q_proj_ge_end {X : Finset Plane} (C : OuterBoundary X)
    (i₀ : Fin C.poly.verts.length) {a R : ℕ} (haR : a + 2 ≤ R)
    {φ dev cos_lo : ℝ} (hdev : dev ≤ Real.pi / 2)
    (hang : ∀ k, a + 1 ≤ k → k < R → -dev ≤ walkAngle C i₀ k - φ ∧ walkAngle C i₀ k - φ ≤ dev)
    (hcos_lo : cos_lo ≤ Real.cos (walkAngle C i₀ a - Real.pi / 3 - φ)) :
    Real.cos (walkAngle C i₀ (R - 1) - φ) + cos_lo ≤
      dot2 (C.poly.v (shiftVert C i₀ R) -
        qInt (C.poly.v (shiftVert C i₀ a)) (C.poly.v (shiftVert C i₀ (a + 1)))) (uVec φ) := by
  rw [left_q_diff_eq C i₀ (by omega), dot2_sub_left, dot2_sum_left, dot2_uVec_eq_cos]
  have hsum_eq : (∑ k ∈ Finset.Ico (a + 1) R, dot2 (uVec (walkAngle C i₀ k)) (uVec φ)) =
      ∑ k ∈ Finset.Ico (a + 1) R, Real.cos (walkAngle C i₀ k - φ) :=
    Finset.sum_congr rfl fun k _ => dot2_uVec_eq_cos _ _
  rw [hsum_eq]
  have hneg : -Real.cos (walkAngle C i₀ a + 2 * Real.pi / 3 - φ) =
      Real.cos (walkAngle C i₀ a - Real.pi / 3 - φ) := by
    rw [show walkAngle C i₀ a + 2 * Real.pi / 3 - φ = (walkAngle C i₀ a - Real.pi / 3 - φ) + Real.pi by ring,
        Real.cos_add_pi, neg_neg]
  have hsplit : Finset.Ico (a + 1) R = insert (R - 1) (Finset.Ico (a + 1) (R - 1)) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hnot : R - 1 ∉ Finset.Ico (a + 1) (R - 1) := by simp
  rw [hsplit, Finset.sum_insert hnot]
  have hrest : 0 ≤ ∑ k ∈ Finset.Ico (a + 1) (R - 1), Real.cos (walkAngle C i₀ k - φ) := by
    refine Finset.sum_nonneg fun k hk => ?_
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
    obtain ⟨h1, h2⟩ := hang k hk1 (by omega)
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  linarith

/-- Left rhombus apex `t_a` (`a + 3 ≤ R`): peeling off final edge `R - 1` yields
`cos (walkAngle (R - 1) - φ) + 2 * cos_lo ≤ ⟨p_R - t_a, uVec φ⟩`! -/
theorem left_t_proj_ge_end {X : Finset Plane} (C : OuterBoundary X)
    (i₀ : Fin C.poly.verts.length) {a R : ℕ} (haR : a + 3 ≤ R)
    {φ dev cos_lo : ℝ} (hdev : dev ≤ Real.pi / 2)
    (hang : ∀ k, a + 2 ≤ k → k < R → -dev ≤ walkAngle C i₀ k - φ ∧ walkAngle C i₀ k - φ ≤ dev)
    (hcos_lo1 : cos_lo ≤ Real.cos (walkAngle C i₀ a - Real.pi / 3 - φ))
    (hcos_lo2 : cos_lo ≤ Real.cos (walkAngle C i₀ (a + 1) - Real.pi / 3 - φ)) :
    let tA := qInt (C.poly.v (shiftVert C i₀ a)) (C.poly.v (shiftVert C i₀ (a + 1))) +
              qInt (C.poly.v (shiftVert C i₀ (a + 1))) (C.poly.v (shiftVert C i₀ (a + 2))) -
              C.poly.v (shiftVert C i₀ (a + 1))
    Real.cos (walkAngle C i₀ (R - 1) - φ) + 2 * cos_lo ≤
      dot2 (C.poly.v (shiftVert C i₀ R) - tA) (uVec φ) := by
  intro tA
  rw [left_t_diff_eq C i₀ (by omega), dot2_sub_left, dot2_add_left, dot2_sum_left,
      dot2_uVec_eq_cos, dot2_uVec_eq_cos]
  have hsum_eq : (∑ k ∈ Finset.Ico (a + 2) R, dot2 (uVec (walkAngle C i₀ k)) (uVec φ)) =
      ∑ k ∈ Finset.Ico (a + 2) R, Real.cos (walkAngle C i₀ k - φ) :=
    Finset.sum_congr rfl fun k _ => dot2_uVec_eq_cos _ _
  rw [hsum_eq]
  have hneg : -Real.cos (walkAngle C i₀ a + 2 * Real.pi / 3 - φ) =
      Real.cos (walkAngle C i₀ a - Real.pi / 3 - φ) := by
    rw [show walkAngle C i₀ a + 2 * Real.pi / 3 - φ = (walkAngle C i₀ a - Real.pi / 3 - φ) + Real.pi by ring,
        Real.cos_add_pi, neg_neg]
  have hsplit : Finset.Ico (a + 2) R = insert (R - 1) (Finset.Ico (a + 2) (R - 1)) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hnot : R - 1 ∉ Finset.Ico (a + 2) (R - 1) := by simp
  rw [hsplit, Finset.sum_insert hnot]
  have hrest : 0 ≤ ∑ k ∈ Finset.Ico (a + 2) (R - 1), Real.cos (walkAngle C i₀ k - φ) := by
    refine Finset.sum_nonneg fun k hk => ?_
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
    obtain ⟨h1, h2⟩ := hang k hk1 (by omega)
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  linarith

/-- Right boundary vertex `p_b` (`L + 1 ≤ b`): peeling off the first edge `L` yields
`cos (walkAngle L - φ) + (b - L - 1) * cos dev ≤ ⟨p_b - p_L, uVec φ⟩`! -/
theorem right_p_proj_ge_start {X : Finset Plane} (C : OuterBoundary X)
    (i₀ : Fin C.poly.verts.length) {L b : ℕ} (hLb : L + 1 ≤ b)
    {φ dev : ℝ} (hdev : dev ≤ Real.pi / 2)
    (hang : ∀ k, L ≤ k → k < b → -dev ≤ walkAngle C i₀ k - φ ∧ walkAngle C i₀ k - φ ≤ dev) :
    Real.cos (walkAngle C i₀ L - φ) +
      ((b - L - 1 : ℕ) : ℝ) * Real.cos dev ≤
      dot2 (C.poly.v (shiftVert C i₀ b) - C.poly.v (shiftVert C i₀ L)) (uVec φ) := by
  rw [polyline_diff_eq_sum_Ico C i₀ (by omega), dot2_sum_left]
  have hsum_eq : (∑ k ∈ Finset.Ico L b, dot2 (uVec (walkAngle C i₀ k)) (uVec φ)) =
      ∑ k ∈ Finset.Ico L b, Real.cos (walkAngle C i₀ k - φ) :=
    Finset.sum_congr rfl fun k _ => dot2_uVec_eq_cos _ _
  rw [hsum_eq]
  have hsplit : Finset.Ico L b = insert L (Finset.Ico (L + 1) b) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hnot : L ∉ Finset.Ico (L + 1) b := by simp
  rw [hsplit, Finset.sum_insert hnot]
  have hrest : ((b - L - 1 : ℕ) : ℝ) * Real.cos dev ≤
      ∑ k ∈ Finset.Ico (L + 1) b, Real.cos (walkAngle C i₀ k - φ) := by
    have hc : ((b - L - 1 : ℕ) : ℝ) * Real.cos dev = ∑ _k ∈ Finset.Ico (L + 1) b, Real.cos dev := by
      rw [Finset.sum_const, Nat.card_Ico, show b - (L + 1) = b - L - 1 by omega, nsmul_eq_mul]
    rw [hc]
    refine Finset.sum_le_sum fun k hk => ?_
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
    obtain ⟨h1, h2⟩ := hang k (by omega) hk2
    exact cos_ge_of_dev hdev h1 h2
  linarith

/-- Right triangle apex `q_b` (`L + 1 ≤ b`): peeling off first edge `L` yields
`cos (walkAngle L - φ) + cos_lo ≤ ⟨q_b - p_L, uVec φ⟩`! -/
theorem right_q_proj_ge_start {X : Finset Plane} (C : OuterBoundary X)
    (i₀ : Fin C.poly.verts.length) {L b : ℕ} (hLb : L + 1 ≤ b)
    {φ dev cos_lo : ℝ} (hdev : dev ≤ Real.pi / 2)
    (hang : ∀ k, L ≤ k → k < b → -dev ≤ walkAngle C i₀ k - φ ∧ walkAngle C i₀ k - φ ≤ dev)
    (hcos_lo : cos_lo ≤ Real.cos (walkAngle C i₀ b + Real.pi / 3 - φ)) :
    Real.cos (walkAngle C i₀ L - φ) + cos_lo ≤
      dot2 (qInt (C.poly.v (shiftVert C i₀ b)) (C.poly.v (shiftVert C i₀ (b + 1))) -
        C.poly.v (shiftVert C i₀ L)) (uVec φ) := by
  rw [right_q_diff_eq C i₀ (by omega), dot2_add_left, dot2_sum_left, dot2_uVec_eq_cos]
  have hsum_eq : (∑ k ∈ Finset.Ico L b, dot2 (uVec (walkAngle C i₀ k)) (uVec φ)) =
      ∑ k ∈ Finset.Ico L b, Real.cos (walkAngle C i₀ k - φ) :=
    Finset.sum_congr rfl fun k _ => dot2_uVec_eq_cos _ _
  rw [hsum_eq]
  have hsplit : Finset.Ico L b = insert L (Finset.Ico (L + 1) b) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hnot : L ∉ Finset.Ico (L + 1) b := by simp
  rw [hsplit, Finset.sum_insert hnot]
  have hrest : 0 ≤ ∑ k ∈ Finset.Ico (L + 1) b, Real.cos (walkAngle C i₀ k - φ) := by
    refine Finset.sum_nonneg fun k hk => ?_
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
    obtain ⟨h1, h2⟩ := hang k (by omega) hk2
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  linarith

/-- Right rhombus apex `t_b` (`L + 1 ≤ b`): peeling off first edge `L` yields
`cos (walkAngle L - φ) + 2 * cos_lo ≤ ⟨t_b - p_L, uVec φ⟩`! -/
theorem right_t_proj_ge_start {X : Finset Plane} (C : OuterBoundary X)
    (i₀ : Fin C.poly.verts.length) {L b : ℕ} (hLb : L + 1 ≤ b)
    {φ dev cos_lo : ℝ} (hdev : dev ≤ Real.pi / 2)
    (hang : ∀ k, L ≤ k → k < b → -dev ≤ walkAngle C i₀ k - φ ∧ walkAngle C i₀ k - φ ≤ dev)
    (hcos_lo1 : cos_lo ≤ Real.cos (walkAngle C i₀ b + Real.pi / 3 - φ))
    (hcos_lo2 : cos_lo ≤ Real.cos (walkAngle C i₀ (b + 1) + Real.pi / 3 - φ)) :
    let tB := qInt (C.poly.v (shiftVert C i₀ b)) (C.poly.v (shiftVert C i₀ (b + 1))) +
              qInt (C.poly.v (shiftVert C i₀ (b + 1))) (C.poly.v (shiftVert C i₀ (b + 2))) -
              C.poly.v (shiftVert C i₀ (b + 1))
    Real.cos (walkAngle C i₀ L - φ) + 2 * cos_lo ≤
      dot2 (tB - C.poly.v (shiftVert C i₀ L)) (uVec φ) := by
  intro tB
  rw [right_t_diff_eq C i₀ (by omega), dot2_add_left, dot2_add_left, dot2_sum_left,
      dot2_uVec_eq_cos, dot2_uVec_eq_cos]
  have hsum_eq : (∑ k ∈ Finset.Ico L b, dot2 (uVec (walkAngle C i₀ k)) (uVec φ)) =
      ∑ k ∈ Finset.Ico L b, Real.cos (walkAngle C i₀ k - φ) :=
    Finset.sum_congr rfl fun k _ => dot2_uVec_eq_cos _ _
  rw [hsum_eq]
  have hsplit : Finset.Ico L b = insert L (Finset.Ico (L + 1) b) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hnot : L ∉ Finset.Ico (L + 1) b := by simp
  rw [hsplit, Finset.sum_insert hnot]
  have hrest : 0 ≤ ∑ k ∈ Finset.Ico (L + 1) b, Real.cos (walkAngle C i₀ k - φ) := by
    refine Finset.sum_nonneg fun k hk => ?_
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
    obtain ⟨h1, h2⟩ := hang k (by omega) hk2
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  linarith

/-- Left interior-neighbor projection lower bound (`u = p_a + uVec γ`, covering `u_5, w_A, w_B`!):
if `a + 1 ≤ R`, then `cos (walkAngle (R - 1) - φ) + (R - 1 - a) * cos dev - cos (γ - φ) ≤ ⟨p_R - u, uVec φ⟩`. -/
theorem left_interiorNb_proj_ge {X : Finset Plane} (C : OuterBoundary X)
    (i₀ : Fin C.poly.verts.length) {a R : ℕ} (haR : a + 1 ≤ R)
    {u : Plane} {γ φ dev : ℝ} (hu : u = C.poly.v (shiftVert C i₀ a) + uVec γ)
    (hdev : dev ≤ Real.pi / 2)
    (hang : ∀ k, a ≤ k → k < R → -dev ≤ walkAngle C i₀ k - φ ∧ walkAngle C i₀ k - φ ≤ dev) :
    Real.cos (walkAngle C i₀ (R - 1) - φ) + ((R - 1 - a : ℕ) : ℝ) * Real.cos dev - Real.cos (γ - φ) ≤
      dot2 (C.poly.v (shiftVert C i₀ R) - u) (uVec φ) := by
  have hrew : C.poly.v (shiftVert C i₀ R) - u =
      (C.poly.v (shiftVert C i₀ R) - C.poly.v (shiftVert C i₀ a)) - uVec γ := by
    rw [hu]; abel
  rw [hrew, dot2_sub_left, dot2_uVec_eq_cos]
  have hp := left_p_proj_ge_end C i₀ haR hdev hang
  linarith

/-- Right interior-neighbor projection lower bound (`u = p_b + uVec γ`, covering `u_5, w_A, w_B`!):
if `L + 1 ≤ b`, then `cos (walkAngle L - φ) + (b - L - 1) * cos dev + cos (γ - φ) ≤ ⟨u - p_L, uVec φ⟩`. -/
theorem right_interiorNb_proj_ge {X : Finset Plane} (C : OuterBoundary X)
    (i₀ : Fin C.poly.verts.length) {L b : ℕ} (hLb : L + 1 ≤ b)
    {u : Plane} {γ φ dev : ℝ} (hu : u = C.poly.v (shiftVert C i₀ b) + uVec γ)
    (hdev : dev ≤ Real.pi / 2)
    (hang : ∀ k, L ≤ k → k < b → -dev ≤ walkAngle C i₀ k - φ ∧ walkAngle C i₀ k - φ ≤ dev) :
    Real.cos (walkAngle C i₀ L - φ) + ((b - L - 1 : ℕ) : ℝ) * Real.cos dev + Real.cos (γ - φ) ≤
      dot2 (u - C.poly.v (shiftVert C i₀ L)) (uVec φ) := by
  have hrew : u - C.poly.v (shiftVert C i₀ L) =
      (C.poly.v (shiftVert C i₀ b) - C.poly.v (shiftVert C i₀ L)) + uVec γ := by
    rw [hu]; abel
  rw [hrew, dot2_add_left, dot2_uVec_eq_cos]
  have hp := right_p_proj_ge_start C i₀ hLb hdev hang
  linarith

/-! ## Section 3: Exact Direction-Angle Sector Representation of Interior Unit Neighbors (`u_5, w_A, w_B`) -/

/-- Any unit neighbor `u ∈ unitNbs X (v (shiftVert i₀ b))` equals `v b + uVec (walkAngle b + α)` where
`α = ccwAngle (dirVec (v b) (v (b+1))) (dirVec (v b) u)`. -/
theorem bdNb_eq_add_uVec {X : Finset Plane} (C : OuterBoundary X)
    (i₀ : Fin C.poly.verts.length) (b : ℕ) {u : Plane}
    (hu_dist : dist (C.poly.v (shiftVert C i₀ b)) u = 1) :
    let v := C.poly.v (shiftVert C i₀ b)
    let vn := C.poly.v (shiftVert C i₀ (b + 1))
    let α := ccwAngle (dirVec v vn) (dirVec v u)
    u = v + uVec (walkAngle C i₀ b + α) := by
  intro v vn α
  have hvn_eq : vn = C.poly.v (C.poly.next (shiftVert C i₀ b)) := by
    dsimp only [vn]; rw [shiftVert_next]
  have hdv : dist v vn = 1 := by rw [hvn_eq]; exact C.edge_dist_one _
  have hedge := walkAngle_edge_eq C i₀ b
  have he0 : dirVec v vn 0 = Real.cos (walkAngle C i₀ b) := by
    rw [dirVec_of_dist_one hdv]; exact hedge.1
  have he1 : dirVec v vn 1 = Real.sin (walkAngle C i₀ b) := by
    rw [dirVec_of_dist_one hdv]; exact hedge.2
  have hu_unit : (dirVec v u) 0 ^ 2 + (dirVec v u) 1 ^ 2 = 1 :=
    dirVec_unit (dist_ne_zero.mp (by rw [hu_dist]; norm_num))
  have he_unit : (dirVec v vn) 0 ^ 2 + (dirVec v vn) 1 ^ 2 = 1 := by
    rw [he0, he1]; linarith [Real.sin_sq_add_cos_sq (walkAngle C i₀ b)]
  have hcos : Real.cos α = dot2 (dirVec v vn) (dirVec v u) := cos_ccwAngle he_unit hu_unit
  have hsin : Real.sin α = cross2 (dirVec v vn) (dirVec v u) := sin_ccwAngle he_unit hu_unit
  have hsc := Real.sin_sq_add_cos_sq (walkAngle C i₀ b)
  have hdu := dirVec_of_dist_one hu_dist
  ext c
  fin_cases c
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, uVec, Matrix.cons_val_zero, Real.cos_add]
    have hdu0 : (dirVec v u) 0 = u 0 - v 0 := by rw [hdu]; rfl
    have hdu1 : (dirVec v u) 1 = u 1 - v 1 := by rw [hdu]; rfl
    unfold dot2 at hcos; unfold cross2 at hsin
    rw [he0, he1, hdu0, hdu1] at hcos hsin
    linear_combination -(u 0 - v 0) * hsc - Real.cos (walkAngle C i₀ b) * hcos + Real.sin (walkAngle C i₀ b) * hsin
  · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, uVec, Matrix.cons_val_one, Matrix.cons_val_zero, Real.sin_add]
    have hdu0 : (dirVec v u) 0 = u 0 - v 0 := by rw [hdu]; rfl
    have hdu1 : (dirVec v u) 1 = u 1 - v 1 := by rw [hdu]; rfl
    unfold dot2 at hcos; unfold cross2 at hsin
    rw [he0, he1, hdu0, hdu1] at hcos hsin
    linear_combination -(u 1 - v 1) * hsc - Real.sin (walkAngle C i₀ b) * hcos - Real.cos (walkAngle C i₀ b) * hsin

/-- Exact sector bounds for ANY interior neighbor `u ∈ bdIntNbs X C (shiftVert i₀ (b + 1))`:
1. `walkAngle (b + 1) + bdAlphaOut ≤ walkAngle (b + 1) + α`,
2. `walkAngle (b + 1) + α ≤ walkAngle b + π - bdBetaIn`.
In particular:
- for `u_5` at a degree-5 tri-tri corner (dist ≥ 1 from `q_R` at `π/3` and `q_L` at `polyAngle - π/3`):
  `walkAngle (b + 1) + 2π/3 ≤ γ ≤ walkAngle b + π/3`,
- for `w_A` at a `midnt` left corner (incoming tri, outgoing non-tri):
  `walkAngle (b + 1) + π/3 ≤ γ ≤ walkAngle b + π/3`,
- for `w_B` at a `midnt` right corner (incoming non-tri, outgoing tri):
  `walkAngle (b + 1) + 2π/3 ≤ γ ≤ walkAngle b + 2π/3`! -/
theorem bdIntNb_angle_mem_sector {X : Finset Plane}
    (hX : (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y))
    (C : OuterBoundary X) (i₀ : Fin C.poly.verts.length) (b : ℕ)
    (hdeg3 : 3 ≤ (unitNbs X (C.poly.v (shiftVert C i₀ (b + 1)))).card)
    {u : Plane} (hu : u ∈ bdIntNbs X C (shiftVert C i₀ (b + 1))) :
    let i := shiftVert C i₀ (b + 1)
    let γ := walkAngle C i₀ (b + 1) + ccwAngle (dirVec (C.poly.v i) (C.poly.v (C.poly.next i))) (dirVec (C.poly.v i) u)
    walkAngle C i₀ (b + 1) + bdAlphaOut X C i ≤ γ ∧
    γ ≤ walkAngle C i₀ b + Real.pi - bdBetaIn X C i := by
  intro i γ
  have hsp := bdFlank_spec hX C i hdeg3
  have hu_nb : u ∈ unitNbs X (C.poly.v i) := bdIntNbs_subset C i hu
  have hdu : dist (C.poly.v i) u = 1 := (Finset.mem_filter.mp hu_nb).2
  have he0 : (dirVec (C.poly.v i) (C.poly.v (C.poly.next i))) 0 ^ 2 +
      (dirVec (C.poly.v i) (C.poly.v (C.poly.next i))) 1 ^ 2 = 1 := dirVec_unit (C.poly.v_ne_next i)
  have heu : (dirVec (C.poly.v i) u) 0 ^ 2 + (dirVec (C.poly.v i) u) 1 ^ 2 = 1 :=
    dirVec_unit (dist_ne_zero.mp (by rw [hdu]; norm_num))
  have hep : (dirVec (C.poly.v i) (C.poly.v (C.poly.prev i))) 0 ^ 2 +
      (dirVec (C.poly.v i) (C.poly.v (C.poly.prev i))) 1 ^ 2 = 1 := dirVec_unit (C.poly.v_ne_prev i)
  have hle := C.nb_in_sector i u hu_nb
  have hadd := ccwAngle_add he0 heu hep hle
  have hα_lo := hsp.2.1 u hu
  have hβ_lo := hsp.2.2.2.1 u hu
  have hwa := walkAngle_succ C i₀ b
  change ccwAngle (dirVec (C.poly.v i) (C.poly.v (C.poly.next i))) (dirVec (C.poly.v i) u) +
    ccwAngle (dirVec (C.poly.v i) u) (dirVec (C.poly.v i) (C.poly.v (C.poly.prev i))) = C.poly.polyAngle i at hadd
  constructor <;> dsimp only [γ] <;> linarith

/-! ## Section 4: Non-Tri Endpoint `60°` Drop (Theorem 2) & Universal Corner Containment (Theorem 1) -/

/-- **Theorem 2a (Non-Tri Start `60°` Drop):**
If the FIRST edge `(p_0, p_1)` of interval `m` (`intLen ≥ 2`) is NON-triangular (`t0 = false`, e.g.,
`Ant`, `Ent`), then EVERY subsequent edge `k` (`1 ≤ k < intLen`) satisfies
`walkAngle C (deg3Idx C r0) (winOff C r0 m + k) ≤ psiAngle C r0 m - π/3`! -/
theorem nonTri_start_edges_le_psi_sub {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r0 : Fin (numIntervals C)) (m : ℕ)
    (hnot_tri : ¬ isTriEdge M.X C (deg3Idx C (cycShift (numIntervals_pos C) r0 m)))
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < intLen C (cycShift (numIntervals_pos C) r0 m)) :
    walkAngle C (deg3Idx C r0) (winOff C r0 m + k) ≤ psiAngle C r0 m - Real.pi / 3 := by
  set r := cycShift (numIntervals_pos C) r0 m
  have hsh0 : shiftVert C (deg3Idx C r0) (winOff C r0 m) = deg3Idx C r := shiftVert_winOff C r0 m
  have hsh1 : shiftVert C (deg3Idx C r0) (winOff C r0 m + 1) = intVert C r 1 := by
    rw [← shiftVert_add, hsh0]; rfl
  have hanti := walkAngle_interval_antitone C r (k₁ := 1) (k₂ := k) hk1 hk2
  have hd1 := walkAngle_shift_diff C (deg3Idx C r0) (winOff C r0 m) 1
  have hdk := walkAngle_shift_diff C (deg3Idx C r0) (winOff C r0 m) k
  rw [hsh0] at hd1 hdk
  have hst := walkAngle_int_start_eq C r0 m
  have hwa1 := walkAngle_succ C (deg3Idx C r0) (winOff C r0 m)
  rw [hsh1] at hwa1
  have hdeg4 : 4 ≤ (unitNbs M.X (C.poly.v (intVert C r 1))).card :=
    intVert_interior_deg_ge_four C r le_rfl (by omega)
  have hfl := bdVertex_angle_ge_flanks M.hX C (intVert C r 1) (by omega)
  have h3le : (3 : ℝ) ≤ (((unitNbs M.X (C.poly.v (intVert C r 1))).card - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 3 ≤ (unitNbs M.X (C.poly.v (intVert C r 1))).card - 1)
  have hα1 := (bdFlank_spec M.hX C (intVert C r 1) (by omega)).2.2.2.2.1
  have hA2 := nonTriEdge_flank_sum_ge_pi M.hX C (deg3Idx C r)
    (M.deg_ge_three (C.mem_X _)) (M.deg_ge_three (C.mem_X _)) hnot_tri
  have hnext0 : C.poly.next (deg3Idx C r) = intVert C r 1 := by
    have h := intVert_next C r 0; rwa [intVert_zero] at h
  rw [hnext0] at hA2
  nlinarith [Real.pi_pos]

/-- **Theorem 2b (Non-Tri End `60°` Rise):**
If the LAST edge `(p_{D-1}, p_D)` of interval `m` (`intLen ≥ 2`) is NON-triangular (`tL = false`, e.g.,
`mnte`, `Ent`), then EVERY earlier edge `k` (`k + 1 < intLen`) satisfies
`psiAngle C r0 m - intTEff C r + π/3 ≤ walkAngle C (deg3Idx C r0) (winOff C r0 m + k)`! -/
theorem nonTri_end_edges_ge_psi_add {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r0 : Fin (numIntervals C)) (m : ℕ)
    (hnot_tri : ¬ isTriEdge M.X C (C.poly.prev (deg3Idx C (cycShift (numIntervals_pos C) r0 (m + 1)))))
    {k : ℕ} (hk : k + 1 < intLen C (cycShift (numIntervals_pos C) r0 m)) :
    let r := cycShift (numIntervals_pos C) r0 m
    psiAngle C r0 m - intTEff C r + Real.pi / 3 ≤
      walkAngle C (deg3Idx C r0) (winOff C r0 m + k) := by
  intro r
  have hk_r : k + 1 < intLen C r := hk
  set rNext := cycShift (numIntervals_pos C) r0 (m + 1)
  have hrNext : rNext = cycNext (numIntervals_pos C) r := cycShift_succ_eq (numIntervals_pos C) r0 m
  have hD2 : 2 ≤ intLen C r := by omega
  have hsh0 : shiftVert C (deg3Idx C r0) (winOff C r0 m) = deg3Idx C r := shiftVert_winOff C r0 m
  have hsh_dm1 : shiftVert C (deg3Idx C r0) (winOff C r0 m + (intLen C r - 2) + 1) = intVert C r (intLen C r - 1) := by
    rw [show winOff C r0 m + (intLen C r - 2) + 1 = winOff C r0 m + (intLen C r - 1) by omega,
      ← shiftVert_add, hsh0]; rfl
  have hanti := walkAngle_interval_antitone C r (k₁ := k) (k₂ := intLen C r - 2) (by omega) (by omega)
  have hdk := walkAngle_shift_diff C (deg3Idx C r0) (winOff C r0 m) k
  have hdm2 := walkAngle_shift_diff C (deg3Idx C r0) (winOff C r0 m) (intLen C r - 2)
  rw [hsh0] at hdk hdm2
  have hend := walkAngle_int_end_eq C r0 m
  have hwa_end := walkAngle_succ C (deg3Idx C r0) (winOff C r0 m + (intLen C r - 2))
  rw [hsh_dm1, show winOff C r0 m + (intLen C r - 2) + 1 = winOff C r0 m + (intLen C r - 1) by omega] at hwa_end
  have hdeg4 : 4 ≤ (unitNbs M.X (C.poly.v (intVert C r (intLen C r - 1)))).card :=
    intVert_interior_deg_ge_four C r (by omega) (by omega)
  have hfl := bdVertex_angle_ge_flanks M.hX C (intVert C r (intLen C r - 1)) (by omega)
  have h3le : (3 : ℝ) ≤ (((unitNbs M.X (C.poly.v (intVert C r (intLen C r - 1)))).card - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 3 ≤ (unitNbs M.X (C.poly.v (intVert C r (intLen C r - 1)))).card - 1)
  have hβ_dm1 := (bdFlank_spec M.hX C (intVert C r (intLen C r - 1)) (by omega)).2.2.2.2.2
  have hnext_dm1 : C.poly.next (intVert C r (intLen C r - 1)) = deg3Idx C rNext := by
    have h := intVert_next C r (intLen C r - 1)
    rw [show intLen C r - 1 + 1 = intLen C r by omega, intVert_last, ← hrNext] at h
    exact h
  have hprev_eq : C.poly.prev (deg3Idx C rNext) = intVert C r (intLen C r - 1) := by
    rw [← hnext_dm1, C.poly.prev_next]
  rw [hprev_eq] at hnot_tri
  have hA2 := nonTriEdge_flank_sum_ge_pi M.hX C (intVert C r (intLen C r - 1))
    (M.deg_ge_three (C.mem_X _)) (M.deg_ge_three (C.mem_X _)) hnot_tri
  rw [hnext_dm1] at hA2
  nlinarith [Real.pi_pos]

/-- **Theorem 1a (`midnt` Left-Corner Neighbor `w_A` Lower Angle Bound):**
For `w_A ∈ bdIntNbs` at `p_A = shiftVert (b+1)` where outgoing edge `b+1` (`p_A → p_B`) is NON-tri
and `p_B = shiftVert (b+2)` has `deg ≥ 4`, `walkAngle (b + 2) + 2π/3 ≤ γ_A`! -/
theorem midnt_wA_angle_ge {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (i₀ : Fin C.poly.verts.length) (b : ℕ)
    (hnot_tri : ¬ isTriEdge M.X C (shiftVert C i₀ (b + 1)))
    (hdegA : 3 ≤ (unitNbs M.X (C.poly.v (shiftVert C i₀ (b + 1)))).card)
    (hdegB : 4 ≤ (unitNbs M.X (C.poly.v (shiftVert C i₀ (b + 2)))).card)
    {wA : Plane} (hwA : wA ∈ bdIntNbs M.X C (shiftVert C i₀ (b + 1))) :
    let iA := shiftVert C i₀ (b + 1)
    let γA := walkAngle C i₀ (b + 1) + ccwAngle (dirVec (C.poly.v iA) (C.poly.v (C.poly.next iA))) (dirVec (C.poly.v iA) wA)
    walkAngle C i₀ (b + 2) + 2 * Real.pi / 3 ≤ γA := by
  intro iA γA
  have hsec := (bdIntNb_angle_mem_sector M.hX C i₀ b hdegA hwA).1
  have hnextA : C.poly.next iA = shiftVert C i₀ (b + 2) := shiftVert_next C i₀ (b + 1)
  have hA2 := nonTriEdge_flank_sum_ge_pi M.hX C iA hdegA (by rw [hnextA]; omega) hnot_tri
  rw [hnextA] at hA2
  have hflB := bdVertex_angle_ge_flanks M.hX C (shiftVert C i₀ (b + 2)) (by omega)
  have h3le : (3 : ℝ) ≤ (((unitNbs M.X (C.poly.v (shiftVert C i₀ (b + 2)))).card - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 3 ≤ (unitNbs M.X (C.poly.v (shiftVert C i₀ (b + 2)))).card - 1)
  have h3pi : Real.pi ≤ (((unitNbs M.X (C.poly.v (shiftVert C i₀ (b + 2)))).card - 1 : ℕ) : ℝ) * (Real.pi / 3) := by
    nlinarith [Real.pi_pos]
  have hαB := (bdFlank_spec M.hX C (shiftVert C i₀ (b + 2)) (by omega)).2.2.2.2.1
  have hwa2 := walkAngle_succ C i₀ (b + 1)
  dsimp only [γA] at hsec ⊢
  linarith

/-- **Theorem 1b (`midnt` Right-Corner Neighbor `w_B` Upper Angle Bound):**
For `w_B ∈ bdIntNbs` at `p_B = shiftVert (b+2)` where incoming edge `b+1` (`p_A → p_B`) is NON-tri
and `p_A = shiftVert (b+1)` has `deg ≥ 4`, `γ_B ≤ walkAngle b + π/3`! -/
theorem midnt_wB_angle_le {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (i₀ : Fin C.poly.verts.length) (b : ℕ)
    (hnot_tri : ¬ isTriEdge M.X C (shiftVert C i₀ (b + 1)))
    (hdegA : 4 ≤ (unitNbs M.X (C.poly.v (shiftVert C i₀ (b + 1)))).card)
    (hdegB : 3 ≤ (unitNbs M.X (C.poly.v (shiftVert C i₀ (b + 2)))).card)
    {wB : Plane} (hwB : wB ∈ bdIntNbs M.X C (shiftVert C i₀ (b + 2))) :
    let iB := shiftVert C i₀ (b + 2)
    let γB := walkAngle C i₀ (b + 2) + ccwAngle (dirVec (C.poly.v iB) (C.poly.v (C.poly.next iB))) (dirVec (C.poly.v iB) wB)
    γB ≤ walkAngle C i₀ b + Real.pi / 3 := by
  intro iB γB
  have hsec := (bdIntNb_angle_mem_sector M.hX C i₀ (b + 1) hdegB hwB).2
  have hnextA : C.poly.next (shiftVert C i₀ (b + 1)) = iB := shiftVert_next C i₀ (b + 1)
  have hA2 := nonTriEdge_flank_sum_ge_pi M.hX C (shiftVert C i₀ (b + 1)) (by omega) (by rw [hnextA]; exact hdegB) hnot_tri
  rw [hnextA] at hA2
  have hflA := bdVertex_angle_ge_flanks M.hX C (shiftVert C i₀ (b + 1)) (by omega)
  have h3le : (3 : ℝ) ≤ (((unitNbs M.X (C.poly.v (shiftVert C i₀ (b + 1)))).card - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 3 ≤ (unitNbs M.X (C.poly.v (shiftVert C i₀ (b + 1)))).card - 1)
  have h3pi : Real.pi ≤ (((unitNbs M.X (C.poly.v (shiftVert C i₀ (b + 1)))).card - 1 : ℕ) : ℝ) * (Real.pi / 3) := by
    nlinarith [Real.pi_pos]
  have hβA := (bdFlank_spec M.hX C (shiftVert C i₀ (b + 1)) (by omega)).2.2.2.2.2
  have hwa1 := walkAngle_succ C i₀ b
  dsimp only [γB] at hsec ⊢
  linarith

end Erdos1066.Lower19_72.OuterWindowSound
