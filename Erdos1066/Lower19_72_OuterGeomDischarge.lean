module

public import Erdos1066.Lower19_72_OuterMntiExec
public import Erdos1066.Lower19_72_OuterCrossJunc

@[expose] public section

/-!
# Geometric Discharge of Residual Corner / Strip / Junction Hypotheses (`19 / 72`)

Fully proved (no placeholders, no compiled-evaluation shortcuts, no new axioms); every headline
theorem is audited at the end of the file. No upstream file is modified; module-private upstream
lemmas that are needed here are re-proved as private `gd_*` copies.

The upstream executors (`OuterCleanV10`, `OuterCornerBridge`, `OuterMntiExec`, `OuterCrossJunc`)
carry residual geometric hypotheses. This file discharges every one of them that follows from the
monotone-clockwise interval geometry (`T ≤ 5π/6`, i.e. `RuleWindowGeom.hT_bound`) and
`WindowChordFree`, and reduces the others to clean graph-level predicates.

## Part 1 — plane lemmas (Sections 0–2)

* `corner_nb_sector`: for a unit neighbor `u` of the boundary vertex `p_{m+1}` (other than the two
  boundary neighbors), `u = p_{m+1} + uVec γ` with `θ_{m+1} + π/3 ≤ γ ≤ θ_m + 2π/3`; a triangular
  right (left) edge with `u ≠ q_{m+1}` (`u ≠ q_m`) sharpens this to `θ_{m+1} + 2π/3 ≤ γ`
  (`γ ≤ θ_m + π/3`).
* `corner_nb_p_right`, `corner_nb_q_right`, `corner_nb_q_left`: a corner neighbor
  `u = p_c + uVec γ` is at distance `> 1` from the boundary vertices `p_j` (`j ≥ c + 2`), the
  apexes `q_j` to its right (`j ≥ c + 1`) and to its left (`j ≤ c - 2`). The proofs use the law
  of cosines at the boundary neighbor `p_{c ± 1}`: the two legs enclose an angle `≥ π/2`.
* `unit_common_nb_eq_or_rhombus`: two unit circles with distinct centers `a`, `b` through `c`
  meet again only in the rhombus vertex `a + b - c`.
* `phantom_apex_sep`: a point at distance `> 1` from both ends of a unit segment and not above
  the apex line is not at unit distance from the apex.

## Part 2 — `M5iCornerGeom` (Section 4)

`M5iCornerShape` is the local shape data (`hkD`, `hdeg`, `hdeg_c`, `htri`, `hu5_nbs`, `hu5_ne`,
`hu5_adjL`, `hu5_adjR`). From it, `RuleWindowGeom` and `WindowChordFree`:
`m5i_hqq`, `m5i_hu5_not_pL`, `m5i_hu5_not_pR`, `m5i_hu5_pR`, `m5i_hu5_qR`, `m5i_hu5_Wx` and the
constructor `mkM5iCornerGeom_of_monotone`. **Remaining:** `hu5_far` (a statement about the
processed set of an arbitrary `CleanV10Inv` frontier; not a monotone separation).

## Part 3 — `MntiCornerGeom` (Section 5)

`MntiCornerShape` is the local shape data (`hkD`, `hdeg`, `htri`, `hnt`, `hwA_nbs`, `hwA_ne`,
`hwB_nbs`, `hwB_ne`, `haqL`, `haw`, `haqR`). From it, `RuleWindowGeom` and `WindowChordFree`:
`mnti_hwA_qL`, `mnti_hwB_qL`, `mnti_hwA_pR`, `mnti_hwA_qR`, `mnti_hwB_pR`, `mnti_hwB_qR`,
`mnti_hphantom` and the constructor `mkMntiCornerGeom_of_monotone` — **no residual hypothesis**.

## Part 4 — `hq12` (Section 3)

`hq12` is false in general (the rhombus vertex `q_1 + q_2 - p_2` may be a vertex, e.g. in the
triangular lattice). `hq12_of_rhombus_not_mem` reduces it to exactly that: `RhombusFree12`.

## Part 5 — cross-junction `h = 3` `12τ` half-credit (Section 6)

`H3OneTwoTauL C r` / `H3OneTwoTauR C r k`: a free flank whose neighboring inner apex columns carry
a `τ` (an in-interval free pair, or a column `"3"`). `H3OneTwoTauL.inner_half`,
`H3OneTwoTauR.inner_half` prove the inner half-credits of `JuncEdge.free_l2tau` /
`JuncEdge.r2tau_free`; `free_l2tau_of_h3`, `r2tau_free_of_h3` are the discharged edges, and
`H3OneTwoTauL.concCredit`, `H3OneTwoTauR.concCredit`, `concCredit_h3_12tau_of_col3` connect to
`OuterM1Credits.concCredit_h3_12tau_free_gt_110`.

## Part 6 — wrapper executors (Section 7)

`m5i_winInv2_step_*_of_monotone`, `mnti_winInv2_step_*_of_monotone`,
`cleanV10_winInv2_step_std_*_of_rhombusFree`, `cleanV10_strip_winInv2_step_of_rhombusFree`.
-/

namespace Erdos1066.Lower19_72.OuterGeomDischarge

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
open Erdos1066.Lower19_72.DPRun (DP10 RunFrontier SoundDP10 RunColStep insOpt insOpt_subset notMem_insOpt)
open Erdos1066.Lower19_72.DPM1
open Erdos1066.Lower19_72.DPBridge
open Erdos1066.Lower19_72.DPCorner
open Erdos1066.Lower19_72.DPRuleCheck hiding poolCloseS13
open Erdos1066.Lower19_72.DPEval
open Erdos1066.Lower19_72.OuterDecomp
open Erdos1066.Lower19_72.OuterChord
open Erdos1066.Lower19_72.OuterInterval
open Erdos1066.Lower19_72.OuterStripGeo
open Erdos1066.Lower19_72.OuterColGeo
open Erdos1066.Lower19_72.OuterClose
open Erdos1066.Lower19_72.OuterChordBridge
open Erdos1066.Lower19_72.OuterExactOffset
open Erdos1066.Lower19_72.OuterWindowBridge
open Erdos1066.Lower19_72.OuterWindowSound
open Erdos1066.Lower19_72.OuterWindowChord
open Erdos1066.Lower19_72.OuterStepBridge
open Erdos1066.Lower19_72.OuterRunBridge
open Erdos1066.Lower19_72.OuterCertRunner
open Erdos1066.Lower19_72.OuterIntervalDP
open Erdos1066.Lower19_72.OuterPreSwap
open Erdos1066.Lower19_72.OuterPrefixDAG
open Erdos1066.Lower19_72.OuterCertVerifier
open Erdos1066.Lower19_72.OuterChordCert
open Erdos1066.Lower19_72.OuterChordWindow
open Erdos1066.Lower19_72.OuterChordApply
open Erdos1066.Lower19_72.OuterRunFix
open Erdos1066.Lower19_72.OuterGeomBridge
open Erdos1066.Lower19_72.OuterWindowExec
open Erdos1066.Lower19_72.OuterWindowSteps
open Erdos1066.Lower19_72.OuterWindowTrans
open Erdos1066.Lower19_72.OuterColSteps
open Erdos1066.Lower19_72.OuterStripExec
open Erdos1066.Lower19_72.OuterStripRun
open Erdos1066.Lower19_72.OuterIntraSep
open Erdos1066.Lower19_72.OuterDispatch
open Erdos1066.Lower19_72.OuterCleanRun
open Erdos1066.Lower19_72.OuterCleanV10
open Erdos1066.Lower19_72.OuterMidCorner
open Erdos1066.Lower19_72.OuterCornerBridge
open Erdos1066.Lower19_72.OuterMntiExec
open Erdos1066.Lower19_72.OuterPentagonCredits
open Erdos1066.Lower19_72.OuterTurnBridge
open Erdos1066.Lower19_72.OuterV6Classes
open Erdos1066.Lower19_72.OuterNodeSpec
open Erdos1066.Lower19_72.OuterCrossJunc

/-! ## Section 0: Elementary plane and trigonometric helpers -/

private lemma gd_triple {x y : Plane} (hgt : 1 < dist x y) :
    1 < dist x y ∧ dist x y ≠ 1 ∧ x ≠ y :=
  ⟨hgt, ne_of_gt hgt, fun h => by rw [h, dist_self] at hgt; linarith⟩

/-- **Law of cosines finisher.** If `u` is at distance `≥ 1` from `b`, `t ≠ b`, and the legs
`u - b`, `t - b` enclose an angle `≥ π/2`, then `dist u t > 1`. -/
theorem one_lt_dist_of_dot_nonpos {u b t : Plane} (hub : 1 ≤ dist u b) (htb : t ≠ b)
    (h : dot2 (u - b) (t - b) ≤ 0) : 1 < dist u t := by
  have h1 := plane_dist_sq u b
  have h2 := plane_dist_sq t b
  have h3 := plane_dist_sq u t
  have hpos : 0 < dist t b := dist_pos.mpr htb
  unfold dot2 at h
  simp only [PiLp.sub_apply] at h
  have hnn := dist_nonneg (x := u) (y := t)
  have ha : 1 ≤ dist u b ^ 2 := by nlinarith
  have hb : 0 < dist t b ^ 2 := by positivity
  have hsq : 1 < dist u t ^ 2 := by
    rw [h3]; rw [h1] at ha; rw [h2] at hb; nlinarith
  by_contra hle
  have hle' := not_lt.mp hle
  nlinarith

private lemma gd_uVec_add_pi (x : ℝ) : uVec (x + Real.pi) = -uVec x := by
  ext c; fin_cases c <;> simp [uVec, Real.cos_add_pi, Real.sin_add_pi]

/-- Right edge term: `cos (γ - θ_k) ≤ cos (θ_c - θ_k)`. -/
private lemma gd_right_edge_term {γ θc θk θa : ℝ} (h1 : θc ≤ γ)
    (h4 : γ ≤ θa + Real.pi / 3) (hk : θk ≤ θc) (hc : θc ≤ θa)
    (hspan : θa - θk ≤ 5 * Real.pi / 6) :
    Real.cos (γ - θk) - Real.cos (θc - θk) ≤ 0 := by
  have hpi := Real.pi_pos
  rw [Real.cos_sub_cos]
  have s1 : 0 ≤ Real.sin ((γ - θk + (θc - θk)) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have s2 : 0 ≤ Real.sin ((γ - θk - (θc - θk)) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  nlinarith [mul_nonneg s1 s2]

/-- Right apex term: `cos (γ - (θ_j + π/3)) ≤ cos (θ_c - (θ_j + π/3))`. -/
private lemma gd_right_q_term {γ θc θj θa : ℝ} (h1 : θc ≤ γ)
    (h3 : θj + 2 * Real.pi / 3 ≤ γ) (h4 : γ ≤ θa + Real.pi / 3) (hj : θj ≤ θc) (_hc : θc ≤ θa)
    (hspan : θa - θj ≤ 5 * Real.pi / 6) :
    Real.cos (γ - (θj + Real.pi / 3)) - Real.cos (θc - (θj + Real.pi / 3)) ≤ 0 := by
  have hpi := Real.pi_pos
  rw [Real.cos_sub_cos]
  have s1 : 0 ≤ Real.sin ((γ - (θj + Real.pi / 3) + (θc - (θj + Real.pi / 3))) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have s2 : 0 ≤ Real.sin ((γ - (θj + Real.pi / 3) - (θc - (θj + Real.pi / 3))) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  nlinarith [mul_nonneg s1 s2]

/-- Left edge term: `0 ≤ cos (θ_m - θ_k) + cos (γ - θ_k)`. -/
private lemma gd_left_edge_term {γ θm θk θa' : ℝ} (h2 : γ ≤ θm + Real.pi)
    (h3 : θa' + 2 * Real.pi / 3 ≤ γ) (hk : θm ≤ θk) (ha : θa' ≤ θm)
    (hspan : θk - θa' ≤ 5 * Real.pi / 6) :
    0 ≤ Real.cos (θm - θk) + Real.cos (γ - θk) := by
  have hpi := Real.pi_pos
  rw [Real.cos_add_cos]
  have c1 : 0 ≤ Real.cos ((θm - θk + (γ - θk)) / 2) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  have c2 : 0 ≤ Real.cos ((θm - θk - (γ - θk)) / 2) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  nlinarith [mul_nonneg c1 c2]

/-- Left apex term: `cos (θ_m - (θ_j + 2π/3)) + cos (γ - (θ_j + 2π/3)) ≤ 0`. -/
private lemma gd_left_q_term {γ θm θj θa θa' : ℝ} (h2 : γ ≤ θm + Real.pi)
    (h3 : θa' + 2 * Real.pi / 3 ≤ γ) (h4 : γ ≤ θa + Real.pi / 3)
    (hma : θm ≤ θa) (haj : θa ≤ θj) (_ha' : θa' ≤ θm)
    (hspan : θj - θa' ≤ 5 * Real.pi / 6) :
    Real.cos (θm - (θj + 2 * Real.pi / 3)) + Real.cos (γ - (θj + 2 * Real.pi / 3)) ≤ 0 := by
  have hpi := Real.pi_pos
  rw [Real.cos_add_cos]
  have c1 : Real.cos ((θm - (θj + 2 * Real.pi / 3) + (γ - (θj + 2 * Real.pi / 3))) / 2) ≤ 0 := by
    rw [← Real.cos_neg]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
  have c2 : 0 ≤ Real.cos ((θm - (θj + 2 * Real.pi / 3) - (γ - (θj + 2 * Real.pi / 3))) / 2) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  nlinarith [mul_nonneg (neg_nonneg.mpr c1) c2]

/-! ## Section 1: Interval bookkeeping (private copies) -/

/-- Distinct boundary vertices `p_{j₁} ≠ p_{j₂}` (`j₁ < j₂ ≤ D + 1`). -/
private lemma gd_ivP_ne {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) {j₁ j₂ : ℕ} (h : j₁ < j₂) (h2 : j₂ ≤ intLen C r + 1) :
    ivP C r j₁ ≠ ivP C r j₂ := by
  have hD5 := intLen_add_five_le_verts_length C r
  intro heq
  have hidx : intVert C r j₁ = intVert C r j₂ := C.poly.v_inj heq
  have hsh : intVert C r j₂ = shiftVert C (intVert C r j₁) (j₂ - j₁) := by
    show shiftVert C (deg3Idx C r) j₂ = shiftVert C (shiftVert C (deg3Idx C r) j₁) (j₂ - j₁)
    rw [shiftVert_add]; congr 1; omega
  refine shiftVert_ne_self_of_pos_lt C (intVert C r j₁) (by omega : 1 ≤ j₂ - j₁) (by omega) ?_
  rw [← hsh]; exact hidx.symm

/-- `q_j ≠ p_m` for `m ≤ j < D`. -/
private lemma gd_ivQ_ne_ivP_of_le {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {m j : ℕ} (hmj : m ≤ j) (hjD : j < intLen C r) : ivQ C r j ≠ ivP C r m := by
  rcases Nat.eq_or_lt_of_le hmj with rfl | hlt
  · intro h
    have hd := (ivQ_dists C r m).1
    rw [h, dist_self] at hd; norm_num at hd
  · exact (interval_p_q_dist_gt_one_right C r hT (j₁ := m) (j₂ := j) (by omega) hjD).2.2.symm

/-- `q_j ≠ p_m` for `j + 1 ≤ m ≤ D`. -/
private lemma gd_ivQ_ne_ivP_of_ge {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {m j : ℕ} (hjm : j + 1 ≤ m) (hmD : m ≤ intLen C r) : ivQ C r j ≠ ivP C r m := by
  rcases Nat.eq_or_lt_of_le hjm with rfl | hlt
  · intro h
    have hd := (ivQ_dists C r j).2
    rw [h, dist_self] at hd; norm_num at hd
  · exact (interval_p_q_dist_gt_one_left C r hT (j₁ := j) (j₂ := m) (by omega) hmD).2.2

private lemma gd_edge {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (j : ℕ) :
    ivP C r (j + 1) - ivP C r j = uVec (walkAngle C (deg3Idx C r) j) :=
  edge_uVec_eq C (deg3Idx C r) j

/-! ## Section 2: Corner-neighbor separation on a monotone-CW interval -/

/-- Edge part of the right law of cosines: the leg `u - p_{c+1} = uVec γ - uVec θ_c` and the
polyline `p_{c+1} → p_j` enclose an angle `≥ π/2`. -/
private lemma gd_right_edges_nonpos {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6) {c a j : ℕ} {γ : ℝ}
    (h1 : walkAngle C (deg3Idx C r) c ≤ γ)
    (h4 : γ ≤ walkAngle C (deg3Idx C r) a + Real.pi / 3) (hac : a ≤ c)
    (hjD : j ≤ intLen C r) :
    dot2 (uVec γ - uVec (walkAngle C (deg3Idx C r) c))
      (∑ k ∈ Finset.Ico (c + 1) j, uVec (walkAngle C (deg3Idx C r) k)) ≤ 0 := by
  rw [dot2_comm, dot2_sum_left]
  refine Finset.sum_nonpos fun k hk => ?_
  obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
  rw [dot2_comm, dot2_sub_left, dot2_uVec_eq_cos, dot2_uVec_eq_cos]
  have hkD : k < intLen C r := by omega
  have s1 := interval_walkAngle_span C r hT (k₁ := c) (k₂ := k) (by omega) hkD
  have s2 := interval_walkAngle_span C r hT (k₁ := a) (k₂ := k) (by omega) hkD
  have s3 := interval_walkAngle_span C r hT (k₁ := a) (k₂ := c) hac (by omega)
  exact gd_right_edge_term h1 h4 s1.1 s3.1 s2.2

/-- **Corner neighbor vs boundary vertices to its right.** `u = p_c + uVec γ` with
`θ_c ≤ γ ≤ θ_a + π/3` (`a ≤ c`) and `dist u p_{c+1} ≥ 1` is at distance `> 1` from `p_j`
(`c + 2 ≤ j ≤ D`). -/
theorem corner_nb_p_right {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6) {c a j : ℕ} {u : Plane}
    {γ : ℝ} (hu : u = ivP C r c + uVec γ)
    (h1 : walkAngle C (deg3Idx C r) c ≤ γ)
    (h4 : γ ≤ walkAngle C (deg3Idx C r) a + Real.pi / 3) (hac : a ≤ c)
    (hd : 1 ≤ dist u (ivP C r (c + 1)))
    (hj : c + 2 ≤ j) (hjD : j ≤ intLen C r) :
    1 < dist u (ivP C r j) := by
  have hne : ivP C r j ≠ ivP C r (c + 1) := (gd_ivP_ne C r (by omega) (by omega)).symm
  refine one_lt_dist_of_dot_nonpos hd hne ?_
  have hedge := gd_edge C r c
  have hub : u - ivP C r (c + 1) = uVec γ - uVec (walkAngle C (deg3Idx C r) c) := by
    rw [hu, ← hedge]; abel
  have hsum : ivP C r j - ivP C r (c + 1) =
      ∑ k ∈ Finset.Ico (c + 1) j, uVec (walkAngle C (deg3Idx C r) k) :=
    polyline_diff_eq_sum_Ico C (deg3Idx C r) (by omega)
  rw [hub, hsum]
  exact gd_right_edges_nonpos C r hT h1 h4 hac hjD

/-- **Corner neighbor vs apexes to its right.** `u = p_c + uVec γ` with
`θ_c ≤ γ`, `θ_{a'} + 2π/3 ≤ γ ≤ θ_a + π/3` (`a ≤ c`, `a' ≤ j`) and `dist u p_{c+1} ≥ 1` is at
distance `> 1` from `q_j` (`c + 1 ≤ j < D`). -/
theorem corner_nb_q_right {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6) {c a a' j : ℕ} {u : Plane}
    {γ : ℝ} (hu : u = ivP C r c + uVec γ)
    (h1 : walkAngle C (deg3Idx C r) c ≤ γ)
    (h3 : walkAngle C (deg3Idx C r) a' + 2 * Real.pi / 3 ≤ γ) (ha'j : a' ≤ j)
    (h4 : γ ≤ walkAngle C (deg3Idx C r) a + Real.pi / 3) (hac : a ≤ c)
    (hd : 1 ≤ dist u (ivP C r (c + 1)))
    (hj : c + 1 ≤ j) (hjD : j < intLen C r) :
    1 < dist u (ivQ C r j) := by
  have hne : ivQ C r j ≠ ivP C r (c + 1) := gd_ivQ_ne_ivP_of_le C r hT hj hjD
  refine one_lt_dist_of_dot_nonpos hd hne ?_
  have hedge := gd_edge C r c
  have hub : u - ivP C r (c + 1) = uVec γ - uVec (walkAngle C (deg3Idx C r) c) := by
    rw [hu, ← hedge]; abel
  have hq : ivQ C r j - ivP C r (c + 1) =
      (∑ k ∈ Finset.Ico (c + 1) j, uVec (walkAngle C (deg3Idx C r) k)) +
        uVec (walkAngle C (deg3Idx C r) j + Real.pi / 3) :=
    right_q_diff_eq C (deg3Idx C r) hj
  rw [hub, hq, dot2_add_right]
  have e1 := gd_right_edges_nonpos C r hT (j := j) h1 h4 hac hjD.le
  have e2 : dot2 (uVec γ - uVec (walkAngle C (deg3Idx C r) c))
      (uVec (walkAngle C (deg3Idx C r) j + Real.pi / 3)) ≤ 0 := by
    rw [dot2_sub_left, dot2_uVec_eq_cos, dot2_uVec_eq_cos]
    have s1 := interval_walkAngle_span C r hT (k₁ := c) (k₂ := j) (by omega) hjD
    have s2 := interval_walkAngle_span C r hT (k₁ := a) (k₂ := j) (by omega) hjD
    have s3 := interval_walkAngle_span C r hT (k₁ := a) (k₂ := c) hac (by omega)
    have s4 := interval_walkAngle_span C r hT (k₁ := a') (k₂ := j) ha'j hjD
    exact gd_right_q_term h1 (by linarith [s4.1]) h4 s1.1 s3.1 s2.2
  linarith

/-- **Corner neighbor vs apexes to its left.** `u = p_{m+1} + uVec γ` with
`θ_{a'} + 2π/3 ≤ γ ≤ θ_a + π/3` (`j ≤ a ≤ m ≤ a' < D`), `γ ≤ θ_m + π` and `dist u p_m ≥ 1` is
at distance `> 1` from `q_j` (`j + 1 ≤ m`). -/
theorem corner_nb_q_left {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6) {m a a' j : ℕ} {u : Plane}
    {γ : ℝ} (hu : u = ivP C r (m + 1) + uVec γ)
    (h2 : γ ≤ walkAngle C (deg3Idx C r) m + Real.pi)
    (h3 : walkAngle C (deg3Idx C r) a' + 2 * Real.pi / 3 ≤ γ) (hma' : m ≤ a')
    (ha'D : a' < intLen C r)
    (h4 : γ ≤ walkAngle C (deg3Idx C r) a + Real.pi / 3) (hja : j ≤ a) (ham : a ≤ m)
    (hd : 1 ≤ dist u (ivP C r m))
    (hj : j + 1 ≤ m) :
    1 < dist u (ivQ C r j) := by
  have hne : ivQ C r j ≠ ivP C r m := gd_ivQ_ne_ivP_of_ge C r hT hj (by omega)
  refine one_lt_dist_of_dot_nonpos hd hne ?_
  have hedge := gd_edge C r m
  have hub : u - ivP C r m = uVec (walkAngle C (deg3Idx C r) m) + uVec γ := by
    rw [hu, ← hedge]; abel
  have hq : ivP C r m - ivQ C r j =
      (∑ k ∈ Finset.Ico (j + 1) m, uVec (walkAngle C (deg3Idx C r) k)) -
        uVec (walkAngle C (deg3Idx C r) j + 2 * Real.pi / 3) :=
    left_q_diff_eq C (deg3Idx C r) hj
  have hneg : ivQ C r j - ivP C r m = -(ivP C r m - ivQ C r j) := by abel
  rw [hneg, dot2_neg_right, hub, hq, dot2_sub_right]
  have sm := interval_walkAngle_span C r hT (k₁ := m) (k₂ := a') hma' ha'D
  have e1 : 0 ≤ dot2 (uVec (walkAngle C (deg3Idx C r) m) + uVec γ)
      (∑ k ∈ Finset.Ico (j + 1) m, uVec (walkAngle C (deg3Idx C r) k)) := by
    rw [dot2_comm, dot2_sum_left]
    refine Finset.sum_nonneg fun k hk => ?_
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
    rw [dot2_comm, dot2_add_left, dot2_uVec_eq_cos, dot2_uVec_eq_cos]
    have s1 := interval_walkAngle_span C r hT (k₁ := k) (k₂ := m) (by omega) (by omega)
    have s2 := interval_walkAngle_span C r hT (k₁ := k) (k₂ := a') (by omega) ha'D
    exact gd_left_edge_term h2 h3 s1.1 sm.1 s2.2
  have e2 : dot2 (uVec (walkAngle C (deg3Idx C r) m) + uVec γ)
      (uVec (walkAngle C (deg3Idx C r) j + 2 * Real.pi / 3)) ≤ 0 := by
    rw [dot2_add_left, dot2_uVec_eq_cos, dot2_uVec_eq_cos]
    have s1 := interval_walkAngle_span C r hT (k₁ := a) (k₂ := m) ham (by omega)
    have s2 := interval_walkAngle_span C r hT (k₁ := j) (k₂ := a) hja (by omega)
    have s3 := interval_walkAngle_span C r hT (k₁ := j) (k₂ := a') (by omega) ha'D
    exact gd_left_q_term h2 h3 h4 s1.1 s2.1 sm.1 s3.2
  linarith

/-! ## Section 2b: The angular sector of a corner neighbor -/

/-- Direction angle (in the walk frame of `i₀`) of a unit neighbor `u` of the boundary vertex
`shiftVert i₀ (m + 1)`. -/
noncomputable def cornerAngle {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (i₀ : Fin C.poly.verts.length) (m : ℕ) (u : Plane) : ℝ :=
  walkAngle C i₀ (m + 1) +
    ccwAngle (dirVec (C.poly.v (shiftVert C i₀ (m + 1)))
        (C.poly.v (C.poly.next (shiftVert C i₀ (m + 1)))))
      (dirVec (C.poly.v (shiftVert C i₀ (m + 1))) u)

/-- **Sector of a corner neighbor.** A unit neighbor `u` of `p = shiftVert i₀ (m + 1)` other than
the two boundary neighbors is `p + uVec γ` with `θ_{m+1} + π/3 ≤ γ ≤ θ_m + 2π/3`. If the right
edge is triangular and `u` is not its apex then `θ_{m+1} + 2π/3 ≤ γ`; if the left edge is
triangular and `u` is not its apex then `γ ≤ θ_m + π/3`. -/
theorem corner_nb_sector {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (i₀ : Fin C.poly.verts.length) (m : ℕ)
    {u : Plane} (hu_nb : u ∈ unitNbs M.X (C.poly.v (shiftVert C i₀ (m + 1))))
    (hu_ne_pP : u ≠ C.poly.v (shiftVert C i₀ m))
    (hu_ne_pN : u ≠ C.poly.v (shiftVert C i₀ (m + 2))) :
    u = C.poly.v (shiftVert C i₀ (m + 1)) + uVec (cornerAngle C i₀ m u) ∧
    walkAngle C i₀ (m + 1) + Real.pi / 3 ≤ cornerAngle C i₀ m u ∧
    cornerAngle C i₀ m u ≤ walkAngle C i₀ m + 2 * Real.pi / 3 ∧
    (isTriEdge M.X C (shiftVert C i₀ (m + 1)) →
      u ≠ qInt (C.poly.v (shiftVert C i₀ (m + 1))) (C.poly.v (shiftVert C i₀ (m + 2))) →
      walkAngle C i₀ (m + 1) + 2 * Real.pi / 3 ≤ cornerAngle C i₀ m u) ∧
    (isTriEdge M.X C (shiftVert C i₀ m) →
      u ≠ qInt (C.poly.v (shiftVert C i₀ m)) (C.poly.v (shiftVert C i₀ (m + 1))) →
      cornerAngle C i₀ m u ≤ walkAngle C i₀ m + Real.pi / 3) := by
  unfold cornerAngle
  set i := shiftVert C i₀ (m + 1) with hi
  set p := C.poly.v i with hp
  set pP := C.poly.v (shiftVert C i₀ m) with hpP
  set pN := C.poly.v (shiftVert C i₀ (m + 2)) with hpN
  have hnext : C.poly.next i = shiftVert C i₀ (m + 2) := shiftVert_next C i₀ (m + 1)
  have hprev : C.poly.prev i = shiftVert C i₀ m := by
    change C.poly.prev (shiftVert C i₀ (m + 1)) = shiftVert C i₀ m
    rw [← shiftVert_next C i₀ m, C.poly.prev_next]
  have hdp : dist pP p = 1 := by
    have := C.edge_dist_one (shiftVert C i₀ m); rwa [shiftVert_next] at this
  have hdn : dist p pN = 1 := by
    have := C.edge_dist_one i; rwa [hnext] at this
  have hdu : dist p u = 1 := (Finset.mem_filter.mp hu_nb).2
  have huX : u ∈ M.X := (Finset.mem_filter.mp hu_nb).1
  rw [hnext]
  have hα_rep : u = p + uVec (walkAngle C i₀ (m + 1) + ccwAngle (dirVec p pN) (dirVec p u)) := by
    have := bdNb_eq_add_uVec C i₀ (m + 1) hdu
    dsimp only at this
    exact this
  have heN : (dirVec p pN) 0 ^ 2 + (dirVec p pN) 1 ^ 2 = 1 :=
    dirVec_unit (by dsimp only [p, pN]; rw [← hnext]; exact C.poly.v_ne_next i)
  have heP : (dirVec p pP) 0 ^ 2 + (dirVec p pP) 1 ^ 2 = 1 :=
    dirVec_unit (by dsimp only [p, pP]; rw [← hprev]; exact C.poly.v_ne_prev i)
  have heu : (dirVec p u) 0 ^ 2 + (dirVec p u) 1 ^ 2 = 1 :=
    dirVec_unit (dist_ne_zero.mp (by rw [hdu]; norm_num))
  have hα_le_poly : ccwAngle (dirVec p pN) (dirVec p u) ≤ C.poly.polyAngle i := by
    have := C.nb_in_sector i u hu_nb; rwa [hnext] at this
  have hα_ge_pi3 : Real.pi / 3 ≤ ccwAngle (dirVec p pN) (dirVec p u) :=
    (ccwAngle_unit_nb_bounds hdn hdu (M.hX (C.mem_X _) huX hu_ne_pN.symm)).1
  have hadd_poly := ccwAngle_add heN heu heP (by
    simpa [SimplePoly.polyAngle, hnext, hprev] using hα_le_poly)
  have hβ_ge_pi3 : Real.pi / 3 ≤ ccwAngle (dirVec p u) (dirVec p pP) :=
    (ccwAngle_unit_nb_bounds hdu (by rwa [dist_comm]) (M.hX huX (C.mem_X _) hu_ne_pP)).1
  have hwa := walkAngle_succ C i₀ m
  have hpoly_eq : C.poly.polyAngle i = ccwAngle (dirVec p pN) (dirVec p pP) := by
    unfold SimplePoly.polyAngle; simp [p, pN, pP, hnext, hprev]
  refine ⟨hα_rep, by linarith, by linarith, fun htriR hu_ne_qR => ?_, fun htriL hu_ne_qL => ?_⟩
  · have hqRX : qInt p pN ∈ M.X := by unfold isTriEdge at htriR; rwa [shiftVert_next] at htriR
    have hqRd := qInt_dists hdn
    have heqR : (dirVec p (qInt p pN)) 0 ^ 2 + (dirVec p (qInt p pN)) 1 ^ 2 = 1 :=
      dirVec_unit (dist_ne_zero.mp (by rw [hqRd.1]; norm_num))
    have hqR_ang : ccwAngle (dirVec p pN) (dirVec p (qInt p pN)) = Real.pi / 3 :=
      ccwAngle_qInt_left hdn
    have hsep_R := ccwAngle_unit_nb_bounds hqRd.1 hdu (M.hX hqRX huX hu_ne_qR.symm)
    have hadd_R := ccwAngle_add heN heqR heu (by rw [hqR_ang]; exact hα_ge_pi3)
    linarith [hsep_R.1]
  · have hqLX : qInt pP p ∈ M.X := by unfold isTriEdge at htriL; rwa [shiftVert_next] at htriL
    have hqLd := qInt_dists hdp
    have heqL : (dirVec p (qInt pP p)) 0 ^ 2 + (dirVec p (qInt pP p)) 1 ^ 2 = 1 :=
      dirVec_unit (dist_ne_zero.mp (by rw [hqLd.2]; norm_num))
    have hqL_ang : ccwAngle (dirVec p (qInt pP p)) (dirVec p pP) = Real.pi / 3 :=
      ccwAngle_qInt_right hdp
    have hsep_L := ccwAngle_unit_nb_bounds hdu hqLd.2 (M.hX huX hqLX hu_ne_qL)
    have hadd_L : ccwAngle (dirVec p u) (dirVec p (qInt pP p)) +
        ccwAngle (dirVec p (qInt pP p)) (dirVec p pP) = ccwAngle (dirVec p u) (dirVec p pP) := by
      refine ccwAngle_add heu heqL heP ?_
      have hqL_nb : qInt pP p ∈ unitNbs M.X p := Finset.mem_filter.mpr ⟨hqLX, hqLd.2⟩
      have hqL_sec := C.nb_in_sector i (qInt pP p) hqL_nb
      have hadd_qL := ccwAngle_add heN heqL heP (by
        simpa [SimplePoly.polyAngle, hnext, hprev] using hqL_sec)
      have hqL_lt : ccwAngle (dirVec p pN) (dirVec p u) ≤
          ccwAngle (dirVec p pN) (dirVec p (qInt pP p)) := by linarith
      have hsub := ccwAngle_add heN heu heqL hqL_lt
      linarith
    linarith [hsep_L.1]

/-! ## Section 3: The `hq12` rhombus reduction -/

private lemma gd_sq_add_sq_eq_zero {x y : ℝ} (h : x ^ 2 + y ^ 2 = 0) : x = 0 ∧ y = 0 := by
  have hx : x ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  have hy : y ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  exact ⟨(pow_eq_zero_iff (by norm_num)).mp hx, (pow_eq_zero_iff (by norm_num)).mp hy⟩

/-- **Two unit circles.** If `c` and `u` are both at unit distance from two distinct points `a`,
`b`, then `u = c` or `u` is the rhombus vertex `a + b - c`. -/
theorem unit_common_nb_eq_or_rhombus {a b c u : Plane} (hac : dist a c = 1) (hbc : dist b c = 1)
    (hau : dist a u = 1) (hbu : dist b u = 1) (hab : a ≠ b) : u = c ∨ u = a + b - c := by
  have h1 := plane_dist_sq a c; rw [hac] at h1
  have h2 := plane_dist_sq b c; rw [hbc] at h2
  have h3 := plane_dist_sq a u; rw [hau] at h3
  have h4 := plane_dist_sq b u; rw [hbu] at h4
  have hd : 0 < (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
    rw [← plane_dist_sq]; have := dist_pos.mpr hab; positivity
  have hwd : (u 0 - c 0) * (b 0 - a 0) + (u 1 - c 1) * (b 1 - a 1) = 0 := by
    linear_combination (1 / 2 : ℝ) * h1 - (1 / 2 : ℝ) * h2 - (1 / 2 : ℝ) * h3 + (1 / 2 : ℝ) * h4
  have hsd : (u 0 + c 0 - a 0 - b 0) * (b 0 - a 0) + (u 1 + c 1 - a 1 - b 1) * (b 1 - a 1) = 0 := by
    linear_combination (-1 / 2 : ℝ) * h1 + (1 / 2 : ℝ) * h2 - (1 / 2 : ℝ) * h3 + (1 / 2 : ℝ) * h4
  have hws : (u 0 - c 0) * (u 0 + c 0 - a 0 - b 0) + (u 1 - c 1) * (u 1 + c 1 - a 1 - b 1) = 0 := by
    linear_combination (1 / 2 : ℝ) * h1 + (1 / 2 : ℝ) * h2 - (1 / 2 : ℝ) * h3 - (1 / 2 : ℝ) * h4
  have hcr0 : ((u 0 - c 0) * (u 1 + c 1 - a 1 - b 1) - (u 1 - c 1) * (u 0 + c 0 - a 0 - b 0)) *
      (b 0 - a 0) = 0 := by
    linear_combination (u 1 + c 1 - a 1 - b 1) * hwd - (u 1 - c 1) * hsd
  have hcr1 : ((u 0 - c 0) * (u 1 + c 1 - a 1 - b 1) - (u 1 - c 1) * (u 0 + c 0 - a 0 - b 0)) *
      (b 1 - a 1) = 0 := by
    linear_combination -(u 0 + c 0 - a 0 - b 0) * hwd + (u 0 - c 0) * hsd
  have hcr : (u 0 - c 0) * (u 1 + c 1 - a 1 - b 1) - (u 1 - c 1) * (u 0 + c 0 - a 0 - b 0) = 0 := by
    by_contra hne
    have e0 : b 0 - a 0 = 0 := (mul_eq_zero.mp hcr0).resolve_left hne
    have e1 : b 1 - a 1 = 0 := (mul_eq_zero.mp hcr1).resolve_left hne
    have f0 : a 0 - b 0 = 0 := by linarith
    have f1 : a 1 - b 1 = 0 := by linarith
    rw [f0, f1] at hd
    norm_num at hd
  have hprod : ((u 0 - c 0) ^ 2 + (u 1 - c 1) ^ 2) *
      ((u 0 + c 0 - a 0 - b 0) ^ 2 + (u 1 + c 1 - a 1 - b 1) ^ 2) = 0 := by
    linear_combination
      ((u 0 - c 0) * (u 0 + c 0 - a 0 - b 0) + (u 1 - c 1) * (u 1 + c 1 - a 1 - b 1)) * hws +
      ((u 0 - c 0) * (u 1 + c 1 - a 1 - b 1) - (u 1 - c 1) * (u 0 + c 0 - a 0 - b 0)) * hcr
  rcases mul_eq_zero.mp hprod with h | h
  · left
    obtain ⟨e0, e1⟩ := gd_sq_add_sq_eq_zero h
    ext i; fin_cases i
    · simpa using sub_eq_zero.mp e0
    · simpa using sub_eq_zero.mp e1
  · right
    obtain ⟨e0, e1⟩ := gd_sq_add_sq_eq_zero h
    ext i; fin_cases i
    · simp only [Fin.zero_eta, PiLp.sub_apply, PiLp.add_apply]; linarith
    · simp only [Fin.mk_one, PiLp.sub_apply, PiLp.add_apply]; linarith

private lemma gd_cos_le_half {x : ℝ} (h1 : Real.pi / 3 ≤ x) (h2 : x ≤ 5 * Real.pi / 3) :
    Real.cos x ≤ 1 / 2 := by
  have hpi := Real.pi_pos
  rw [← Real.cos_pi_div_three]
  by_cases hle : x ≤ Real.pi
  · exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hle h1
  · have hlt := not_le.mp hle
    rw [← Real.cos_two_pi_sub x]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)

/-- Consecutive apexes are at distance `≥ 1`, in particular distinct (`j + 1 < D`, `T ≤ 5π/6`). -/
theorem ivQ_succ_dist_ge_one {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6) {j : ℕ}
    (hj : j + 1 < intLen C r) :
    1 ≤ dist (ivQ C r j) (ivQ C r (j + 1)) ∧ ivQ C r j ≠ ivQ C r (j + 1) := by
  have hpi := Real.pi_pos
  have hsp := interval_walkAngle_span C r hT (k₁ := j) (k₂ := j + 1) (by omega) hj
  have hqL : ivQ C r j =
      ivP C r (j + 1) + uVec (walkAngle C (deg3Idx C r) j + 2 * Real.pi / 3) :=
    qInt_eq_add_uVec_right (gd_edge C r j)
  have hqR : ivQ C r (j + 1) =
      ivP C r (j + 1) + uVec (walkAngle C (deg3Idx C r) (j + 1) + Real.pi / 3) :=
    qInt_eq_add_uVec_left (gd_edge C r (j + 1))
  have hsq := dist_add_uVec_sq (ivP C r (j + 1))
    (walkAngle C (deg3Idx C r) j + 2 * Real.pi / 3)
    (walkAngle C (deg3Idx C r) (j + 1) + Real.pi / 3)
  have hcos : Real.cos (walkAngle C (deg3Idx C r) (j + 1) + Real.pi / 3 -
      (walkAngle C (deg3Idx C r) j + 2 * Real.pi / 3)) ≤ 1 / 2 := by
    rw [← Real.cos_neg]
    exact gd_cos_le_half (by linarith) (by linarith)
  rw [← hqL, ← hqR] at hsq
  have hnn := dist_nonneg (x := ivQ C r j) (y := ivQ C r (j + 1))
  have hge : 1 ≤ dist (ivQ C r j) (ivQ C r (j + 1)) := by nlinarith
  exact ⟨hge, fun h => by rw [h, dist_self] at hge; linarith⟩

/-- **Rhombus-free predicate for `hq12`.** The fourth vertex `q_1 + q_2 - p_2` of the rhombus on
`q_1, p_2, q_2` is not a vertex of the configuration (except in the degenerate antipodal case
`q_1 + q_2 = 2 p_2`, where it is `p_2` itself). -/
def RhombusFree12 {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) : Prop :=
  ivQ C r 1 + ivQ C r 2 - ivP C r 2 ∈ M.X → ivQ C r 1 + ivQ C r 2 - ivP C r 2 = ivP C r 2

theorem rhombusFree12_of_not_mem {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} (h : ivQ C r 1 + ivQ C r 2 - ivP C r 2 ∉ M.X) :
    RhombusFree12 C r := fun hmem => absurd hmem h

/-- **`hq12` from `RhombusFree12`.** On a monotone-CW interval with `D ≥ 3`, the only common unit
neighbor of `q_1`, `q_2` in `M.X` is `p_2`, unless the rhombus vertex `q_1 + q_2 - p_2` is a
further vertex. -/
theorem hq12_of_rhombusFree12 {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6) (hD : 3 ≤ intLen C r)
    (hrh : RhombusFree12 C r) :
    ∀ u ∈ M.X, dist (ivQ C r 1) u = 1 → dist (ivQ C r 2) u = 1 → u = ivP C r 2 := by
  intro u hu h1 h2
  have hne := (ivQ_succ_dist_ge_one C r hT (j := 1) (by omega)).2
  have hc1 : dist (ivQ C r 1) (ivP C r 2) = 1 := by rw [dist_comm]; exact (ivQ_dists C r 1).2
  have hc2 : dist (ivQ C r 2) (ivP C r 2) = 1 := by rw [dist_comm]; exact (ivQ_dists C r 2).1
  rcases unit_common_nb_eq_or_rhombus hc1 hc2 h1 h2 hne with h | h
  · exact h
  · rw [h]; exact hrh (h ▸ hu)

/-- Conversely, `hq12` forces `RhombusFree12`: the reduction is an equivalence, so `hq12` cannot be
discharged from the interval geometry alone. -/
theorem rhombusFree12_of_hq12 {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C))
    (hq12 : ∀ u ∈ M.X, dist (ivQ C r 1) u = 1 → dist (ivQ C r 2) u = 1 → u = ivP C r 2) :
    RhombusFree12 C r := by
  intro hmem
  have hc1 : dist (ivQ C r 1) (ivP C r 2) = 1 := by rw [dist_comm]; exact (ivQ_dists C r 1).2
  have hc2 : dist (ivQ C r 2) (ivP C r 2) = 1 := by rw [dist_comm]; exact (ivQ_dists C r 2).1
  have e1 : dist (ivQ C r 1) (ivQ C r 1 + ivQ C r 2 - ivP C r 2) = 1 := by
    rw [← hc2, dist_comm (ivQ C r 2), dist_eq_norm, dist_eq_norm]; congr 1; abel
  have e2 : dist (ivQ C r 2) (ivQ C r 1 + ivQ C r 2 - ivP C r 2) = 1 := by
    rw [← hc1, dist_comm (ivQ C r 1), dist_eq_norm, dist_eq_norm]; congr 1; abel
  exact hq12 _ hmem e1 e2

/-! ## Section 3b: The phantom apex of a non-triangular edge -/

private lemma gd_frame_contra {N G H R : ℝ} (hR2 : R ^ 2 = 3) (hRpos : 0 < R)
    (hN : N = G + R * H) (hGH : G ^ 2 + H ^ 2 = N) (h1 : 1 < N) (h2 : 2 * G < N)
    (hH : H ≤ R / 2) : False := by
  subst hN
  have hHpos : 0 < H := by
    by_contra hc
    have hc' := not_lt.mp hc
    have : R * H ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hRpos.le hc'
    linarith
  have hP : 0 < (G + R * H - 2 * G) * (G + R * H - 1) := mul_pos (by linarith) (by linarith)
  have hid : (G + R * H - 2 * G) * (G + R * H - 1) = 4 * H ^ 2 - 2 * R * H := by
    linear_combination H ^ 2 * hR2 - hGH
  have h3 : 0 ≤ H * (R - 2 * H) := mul_nonneg hHpos.le (by linarith)
  rw [hid] at hP
  nlinarith

/-- **Phantom apex.** Let `q = p + uVec (θ + π/3)` be the apex over the unit segment
`p, p + uVec θ`. A point `y` at distance `> 1` from both ends of the segment which is not strictly
above the apex line (`⟨y - q, uVec (θ + π/2)⟩ ≤ 0`) is not at unit distance from `q`. -/
theorem phantom_apex_sep {p y : Plane} {θ : ℝ} (hA : 1 < dist y p)
    (hB : 1 < dist y (p + uVec θ))
    (hh : dot2 (y - (p + uVec (θ + Real.pi / 3))) (uVec (θ + Real.pi / 2)) ≤ 0) :
    dist (p + uVec (θ + Real.pi / 3)) y ≠ 1 := by
  intro h1
  have hR2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hRpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hcs := Real.sin_sq_add_cos_sq θ
  have eA := plane_dist_sq y p
  have eB := plane_dist_sq y (p + uVec θ)
  have e1 := plane_dist_sq (p + uVec (θ + Real.pi / 3)) y
  rw [h1] at e1
  have hA2 : 1 < dist y p ^ 2 := by nlinarith [dist_nonneg (x := y) (y := p)]
  have hB2 : 1 < dist y (p + uVec θ) ^ 2 := by
    nlinarith [dist_nonneg (x := y) (y := p + uVec θ)]
  rw [eA] at hA2; rw [eB] at hB2
  unfold dot2 at hh
  simp only [PiLp.add_apply, PiLp.sub_apply, uVec, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.cos_add, Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three,
    Real.cos_pi_div_two, Real.sin_pi_div_two] at hh hB2 e1
  refine gd_frame_contra (N := (y 0 - p 0) ^ 2 + (y 1 - p 1) ^ 2)
    (G := (y 0 - p 0) * Real.cos θ + (y 1 - p 1) * Real.sin θ)
    (H := (y 1 - p 1) * Real.cos θ - (y 0 - p 0) * Real.sin θ) hR2 hRpos ?_ ?_ hA2 ?_ ?_
  · linear_combination (-1 : ℝ) * e1 - (Real.cos θ ^ 2 + Real.sin θ ^ 2) / 4 * hR2 - hcs
  · linear_combination ((y 0 - p 0) ^ 2 + (y 1 - p 1) ^ 2) * hcs
  · nlinarith [hB2, hcs]
  · have hcsR : Real.sqrt 3 / 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) = Real.sqrt 3 / 2 := by
      rw [hcs, mul_one]
    nlinarith [hh, hcsR]

private lemma gd_dot_perp (α θ : ℝ) :
    dot2 (uVec α) (uVec (θ + Real.pi / 2)) = Real.sin (α - θ) := by
  rw [dot2_uVec_eq_cos, show α - (θ + Real.pi / 2) = (α - θ) - Real.pi / 2 by ring,
    Real.cos_sub_pi_div_two]

private lemma gd_sin_le_neg_half {x : ℝ} (h1 : -(5 * Real.pi / 6) ≤ x)
    (h2 : x ≤ -(Real.pi / 3)) : Real.sin x ≤ -(1 / 2) := by
  have hpi := Real.pi_pos
  have hc : (1 / 2 : ℝ) ≤ Real.cos (x + Real.pi / 2) := by
    rw [← Real.cos_pi_div_three, ← Real.cos_abs (x + Real.pi / 2)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
      (abs_le.mpr ⟨by linarith, by linarith⟩)
  rw [Real.cos_add_pi_div_two] at hc
  linarith

private lemma gd_sin_le_sqrt3_half {x : ℝ} (h1 : -(4 * Real.pi / 3) ≤ x)
    (h2 : x ≤ Real.pi / 3) : Real.sin x ≤ Real.sqrt 3 / 2 := by
  have hpi := Real.pi_pos
  rw [← Real.sin_pi_div_three]
  by_cases hx : -(Real.pi / 2) ≤ x
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two hx (by linarith) h2
  · have hlt := not_le.mp hx
    have e : Real.sin x = Real.sin (-Real.pi - x) := by
      rw [show -Real.pi - x = -(x + Real.pi) by ring, Real.sin_neg, Real.sin_add_pi]; ring
    rw [e]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

/-- **Turn at the end junction.** The heading change at the degree-3 end junction `p_D` of an
interval lies in `(-π, π/3]`. -/
theorem junction_turn_bounds {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) {n : ℕ} (hn : n + 1 = intLen C r) :
    -Real.pi < walkAngle C (deg3Idx C r) (n + 1) - walkAngle C (deg3Idx C r) n ∧
    walkAngle C (deg3Idx C r) (n + 1) - walkAngle C (deg3Idx C r) n ≤ Real.pi / 3 := by
  classical
  have hwa := walkAngle_succ C (deg3Idx C r) n
  have hpoly := C.poly.polyAngle_mem_Ioo (shiftVert C (deg3Idx C r) (n + 1))
  refine ⟨by linarith [hpoly.2], ?_⟩
  have hlast : intVert C r (n + 1) = deg3Idx C (cycNext (numIntervals_pos C) r) := by
    rw [hn]; exact intVert_last C r
  have hcard : (unitNbs M.X (C.poly.v (shiftVert C (deg3Idx C r) (n + 1)))).card = 3 := by
    have h := deg3Idx_deg C (cycNext (numIntervals_pos C) r)
    rw [← hlast] at h; exact h
  obtain ⟨u, hu, hnot⟩ : ∃ u ∈ unitNbs M.X (C.poly.v (shiftVert C (deg3Idx C r) (n + 1))),
      u ∉ ({C.poly.v (shiftVert C (deg3Idx C r) n),
        C.poly.v (shiftVert C (deg3Idx C r) (n + 2))} : Finset Plane) := by
    by_contra hall
    have hsub : unitNbs M.X (C.poly.v (shiftVert C (deg3Idx C r) (n + 1))) ⊆
        ({C.poly.v (shiftVert C (deg3Idx C r) n),
          C.poly.v (shiftVert C (deg3Idx C r) (n + 2))} : Finset Plane) := by
      intro x hx
      by_contra hx'
      exact hall ⟨x, hx, hx'⟩
    have h2 := Finset.card_le_card hsub
    have h3 := Finset.card_le_two (a := C.poly.v (shiftVert C (deg3Idx C r) n))
      (b := C.poly.v (shiftVert C (deg3Idx C r) (n + 2)))
    omega
  have hne1 : u ≠ C.poly.v (shiftVert C (deg3Idx C r) n) := fun h => hnot (by rw [h]; simp)
  have hne2 : u ≠ C.poly.v (shiftVert C (deg3Idx C r) (n + 2)) := fun h =>
    hnot (by rw [h]; simp)
  have hs := corner_nb_sector C (deg3Idx C r) n hu hne1 hne2
  linarith [hs.2.1, hs.2.2.1]

/-- **Phantom apex vs the successor vertex `p_{D+1}`.** On a monotone-CW interval, if `p_{D+1}`
is at distance `> 1` from `p_c` and `p_{c+1}` (`c + 2 ≤ D`), then it is not at unit distance from
the apex `q_c = qInt p_c p_{c+1}` — whether or not `q_c` is a vertex. -/
theorem interval_phantom_apex_sep {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6) {c : ℕ}
    (hcD : c + 2 ≤ intLen C r)
    (hA : 1 < dist (ivP C r (intLen C r + 1)) (ivP C r c))
    (hB : 1 < dist (ivP C r (intLen C r + 1)) (ivP C r (c + 1))) :
    dist (ivQ C r c) (ivP C r (intLen C r + 1)) ≠ 1 := by
  have hpi := Real.pi_pos
  obtain ⟨n, hn⟩ : ∃ n, n + 1 = intLen C r := ⟨intLen C r - 1, by omega⟩
  have hturn := junction_turn_bounds C r hn
  rw [← hn] at hA hB ⊢
  have hq : ivQ C r c = ivP C r c + uVec (walkAngle C (deg3Idx C r) c + Real.pi / 3) :=
    qInt_eq_add_uVec_left (gd_edge C r c)
  have hq' : ivQ C r c = ivP C r (c + 1) + uVec (walkAngle C (deg3Idx C r) c + 2 * Real.pi / 3) :=
    qInt_eq_add_uVec_right (gd_edge C r c)
  have hp1 : ivP C r (c + 1) = ivP C r c + uVec (walkAngle C (deg3Idx C r) c) := sub_eq_iff_eq_add'.mp (gd_edge C r c)
  have hy : ivP C r (n + 1 + 1) - ivP C r (c + 1) =
      ∑ k ∈ Finset.Ico (c + 1) (n + 1 + 1), uVec (walkAngle C (deg3Idx C r) k) :=
    polyline_diff_eq_sum_Ico C (deg3Idx C r) (by omega)
  have hsplit : ivP C r (n + 1 + 1) - ivQ C r c =
      (∑ k ∈ Finset.Ico (c + 1) n, uVec (walkAngle C (deg3Idx C r) k)) + uVec (walkAngle C (deg3Idx C r) n) + uVec (walkAngle C (deg3Idx C r) (n + 1)) -
        uVec (walkAngle C (deg3Idx C r) c + 2 * Real.pi / 3) := by
    rw [hq', ← Finset.sum_Ico_succ_top (by omega), ← Finset.sum_Ico_succ_top (by omega), ← hy]
    abel
  have hI : dot2 (∑ k ∈ Finset.Ico (c + 1) n, uVec (walkAngle C (deg3Idx C r) k)) (uVec (walkAngle C (deg3Idx C r) c + Real.pi / 2)) ≤ 0 := by
    rw [dot2_sum_left]
    refine Finset.sum_nonpos fun k hk => ?_
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
    rw [gd_dot_perp]
    have s := interval_walkAngle_span C r hT (k₁ := c) (k₂ := k) (by omega) (by omega)
    exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [s.1]) (by linarith [s.2])
  have sn := interval_walkAngle_span C r hT (k₁ := c) (k₂ := n) (by omega) (by omega)
  have hE : dot2 (uVec (walkAngle C (deg3Idx C r) c + 2 * Real.pi / 3)) (uVec (walkAngle C (deg3Idx C r) c + Real.pi / 2)) =
      Real.sqrt 3 / 2 := by
    rw [gd_dot_perp, show walkAngle C (deg3Idx C r) c + 2 * Real.pi / 3 - walkAngle C (deg3Idx C r) c = Real.pi - Real.pi / 3 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
  have hR : 1 < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hdot : dot2 (ivP C r (n + 1 + 1) - ivQ C r c) (uVec (walkAngle C (deg3Idx C r) c + Real.pi / 2)) ≤ 0 := by
    rw [hsplit, dot2_sub_left, dot2_add_left, dot2_add_left, gd_dot_perp, gd_dot_perp, hE]
    by_cases ha : walkAngle C (deg3Idx C r) n - walkAngle C (deg3Idx C r) c ≤ -(Real.pi / 3)
    · have h1 := gd_sin_le_neg_half (x := walkAngle C (deg3Idx C r) n - walkAngle C (deg3Idx C r) c) (by linarith [sn.2]) ha
      have h2 := Real.sin_le_one (walkAngle C (deg3Idx C r) (n + 1) - walkAngle C (deg3Idx C r) c)
      linarith
    · have ha' := not_le.mp ha
      have h1 : Real.sin (walkAngle C (deg3Idx C r) n - walkAngle C (deg3Idx C r) c) ≤ 0 :=
        Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [sn.1]) (by linarith [sn.2])
      have h2 := gd_sin_le_sqrt3_half (x := walkAngle C (deg3Idx C r) (n + 1) - walkAngle C (deg3Idx C r) c)
        (by linarith [hturn.1]) (by linarith [hturn.2, sn.1])
      linarith
  rw [hq] at hdot ⊢
  rw [hp1] at hB
  exact phantom_apex_sep hA hB hdot

/-! ## Section 3c: Window bookkeeping (private copies) -/

private lemma gd_nonModeled_deep_p1 (blocks : List GeomBlockSpec) {i : Nat}
    (hi : i < blocks.length) (hnm : (blocks[i]'hi).isM1 = false) :
    NonModeledPair blocks i (i + 1) .deep .p1 := by
  unfold NonModeledPair
  have hbi : blocks.getD i defaultBlockSpec = blocks[i]'hi := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  simp only [↓reduceIte, hbi, hnm]
  cases (blocks.getD (i + 1) defaultBlockSpec).isM1 <;> simp

private lemma gd_next_p1 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    {t : Nat} (ht : t < rule.nodes.length)
    (hnext : blockOf rule.la t + 1 < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length) :
    RightEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1 + 1))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t + 1]'hnext) .p1
      (ivP C (cycShift (numIntervals_pos C) r0 t)
        (intLen C (cycShift (numIntervals_pos C) r0 t) + 1)) := by
  have hstep := winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) ht
  have hoff : winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1) + 1 ≤
      winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1 + 1) := by
    by_cases h : t + 1 < rule.nodes.length
    · have h1 := winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) h
      rw [blockOf_succ] at h1
      have h2 := intLen_pos C (cycShift (numIntervals_pos C) r0 (t + 1))
      omega
    · have ht1 : t + 1 = rule.nodes.length := by omega
      have hb : blockOf rule.la rule.nodes.length = blockOf rule.la t + 1 := by
        rw [← ht1, blockOf_succ]
      have h1 := winOffExt_ra_succ C r0 rule.la rule.nodes.length
      rw [hb] at h1
      omega
  show RightEndpoint C _ _ _ _ .p1 (C.poly.v (intVert C _ _))
  rw [intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le
    (intLen C (cycShift (numIntervals_pos C) r0 t) + 1),
    show winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) +
        (intLen C (cycShift (numIntervals_pos C) r0 t) + 1) =
      winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1) + 1 from by omega]
  exact RightEndpoint.p1 hoff

/-- A `.deep` left endpoint of the (non-`M1`) block of node `t` is separated from the reserved
successor vertex `p_{D+1}` (`WindowChordFree`). -/
theorem deep_cleanWx_sep {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {x : Plane}
    (hx : LeftEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'(blockOf_lt_length nodeGeom ht))
      .deep x)
    {y : Plane} (hy : y ∈ cleanWx C nodeGeom r0 rule t) :
    1 < dist x y ∧ dist x y ≠ 1 ∧ x ≠ y := by
  have hb := blockOf_lt_length nodeGeom (rule := rule) ht
  have hbm1 : ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'hb).isM1 =
      false := by
    rw [ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht]; exact hnm1
  obtain ⟨hnext, hye⟩ := mem_cleanWx_iff.mp hy
  rw [hye]
  exact hcf (i := blockOf rule.la t) (j := blockOf rule.la t + 1) (Nat.lt_succ_self _) hnext hx
    (gd_next_p1 ht hnext) (gd_nonModeled_deep_p1 _ hb hbm1)

/-! ## Section 4: `M5iCornerGeom` from the local corner shape -/

/-- **Local shape of an `m5i` corner** at `p_{k+3}` of interval `r`: degrees, triangular edges and
the neighbor set of the degree-5 corner with its fifth neighbor `u5` and the two adjacency flags.
Pure graph data of the interval — no separation hypotheses. -/
structure M5iCornerShape {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (k : ℕ) (u5 : Plane) (adj_L adj_R : Bool) : Prop where
  hkD : k + 5 ≤ intLen C r
  hdeg : ∀ j, 1 ≤ j → j < intLen C r → j ≠ k + 3 → (unitNbs M.X (ivP C r j)).card = 4
  hdeg_c : (unitNbs M.X (ivP C r (k + 3))).card = 5
  htri : ∀ j, j < intLen C r → isTriEdge M.X C (intVert C r j)
  hu5_nbs : unitNbs M.X (ivP C r (k + 3)) =
    {ivP C r (k + 2), ivP C r (k + 4), ivQ C r (k + 2), ivQ C r (k + 3), u5}
  hu5_ne : u5 ≠ ivP C r (k + 2) ∧ u5 ≠ ivP C r (k + 3) ∧ u5 ≠ ivP C r (k + 4) ∧
    u5 ≠ ivQ C r (k + 2) ∧ u5 ≠ ivQ C r (k + 3)
  hu5_adjL : dist u5 (ivQ C r (k + 2)) = 1 ↔ adj_L = true
  hu5_adjR : dist u5 (ivQ C r (k + 3)) = 1 ↔ adj_R = true

section M5i

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X} {r : Fin (numIntervals C)}
  {k : ℕ} {u5 : Plane} {adj_L adj_R : Bool}

theorem M5iCornerShape.mem_X (hs : M5iCornerShape C r k u5 adj_L adj_R) : u5 ∈ M.X := by
  classical
  have hnb : u5 ∈ unitNbs M.X (ivP C r (k + 3)) := by rw [hs.hu5_nbs]; simp
  exact (Finset.mem_filter.mp hnb).1

/-- Sector of the fifth neighbor: `u5 = p_{k+3} + uVec γ`, `θ_{k+3} + 2π/3 ≤ γ ≤ θ_{k+2} + π/3`. -/
theorem M5iCornerShape.sector (hs : M5iCornerShape C r k u5 adj_L adj_R) :
    u5 = ivP C r (k + 3) + uVec (cornerAngle C (deg3Idx C r) (k + 2) u5) ∧
    walkAngle C (deg3Idx C r) (k + 3) + 2 * Real.pi / 3 ≤ cornerAngle C (deg3Idx C r) (k + 2) u5 ∧
    cornerAngle C (deg3Idx C r) (k + 2) u5 ≤ walkAngle C (deg3Idx C r) (k + 2) + Real.pi / 3 := by
  classical
  have hD := hs.hkD
  have hnb : u5 ∈ unitNbs M.X (ivP C r (k + 3)) := by rw [hs.hu5_nbs]; simp
  have h := corner_nb_sector C (deg3Idx C r) (k + 2) hnb hs.hu5_ne.1 hs.hu5_ne.2.2.1
  exact ⟨h.1, h.2.2.2.1 (hs.htri (k + 3) (by omega)) hs.hu5_ne.2.2.2.2,
    h.2.2.2.2 (hs.htri (k + 2) (by omega)) hs.hu5_ne.2.2.2.1⟩

/-- **`hqq` discharged:** the two apexes at an `m5i` corner are at distance `> 1`. -/
theorem m5i_hqq (hT : intTEff C r ≤ 5 * Real.pi / 6)
    (hs : M5iCornerShape C r k u5 adj_L adj_R) :
    1 < dist (ivQ C r (k + 2)) (ivQ C r (k + 3)) := by
  have hpi := Real.pi_pos
  obtain ⟨_, hlo, hhi⟩ := hs.sector
  have hD := hs.hkD
  have hsp := interval_walkAngle_span C r hT (k₁ := k + 2) (k₂ := k + 3) (by omega) (by omega)
  have hqL : ivQ C r (k + 2) = ivP C r (k + 3) + uVec (walkAngle C (deg3Idx C r) (k + 2) + 2 * Real.pi / 3) :=
    qInt_eq_add_uVec_right (gd_edge C r (k + 2))
  have hqR : ivQ C r (k + 3) = ivP C r (k + 3) + uVec (walkAngle C (deg3Idx C r) (k + 3) + Real.pi / 3) :=
    qInt_eq_add_uVec_left (gd_edge C r (k + 3))
  rw [hqL, hqR, dist_comm]
  exact (one_lt_dist_add_uVec _ (by linarith) (by linarith)).1

/-- **`hu5_not_pR` discharged.** -/
theorem m5i_hu5_not_pR (hT : intTEff C r ≤ 5 * Real.pi / 6)
    (hs : M5iCornerShape C r k u5 adj_L adj_R) : 1 < dist u5 (ivP C r (k + 4)) := by
  have hpi := Real.pi_pos
  obtain ⟨hu, hlo, hhi⟩ := hs.sector
  have hD := hs.hkD
  have hsp := interval_walkAngle_span C r hT (k₁ := k + 2) (k₂ := k + 3) (by omega) (by omega)
  have hpN : ivP C r (k + 4) = ivP C r (k + 3) + uVec (walkAngle C (deg3Idx C r) (k + 3)) :=
    sub_eq_iff_eq_add'.mp (gd_edge C r (k + 3))
  have h := (one_lt_dist_add_uVec (ivP C r (k + 3)) (x := walkAngle C (deg3Idx C r) (k + 3))
    (y := cornerAngle C (deg3Idx C r) (k + 2) u5) (by linarith) (by linarith)).1
  rw [← hu, ← hpN, dist_comm] at h
  exact h

/-- **`hu5_not_pL` discharged.** -/
theorem m5i_hu5_not_pL (hT : intTEff C r ≤ 5 * Real.pi / 6)
    (hs : M5iCornerShape C r k u5 adj_L adj_R) : 1 < dist u5 (ivP C r (k + 2)) := by
  have hpi := Real.pi_pos
  obtain ⟨hu, hlo, hhi⟩ := hs.sector
  have hD := hs.hkD
  have hsp := interval_walkAngle_span C r hT (k₁ := k + 2) (k₂ := k + 3) (by omega) (by omega)
  have hpP : ivP C r (k + 2) = ivP C r (k + 3) + uVec (walkAngle C (deg3Idx C r) (k + 2) + Real.pi) := by
    rw [gd_uVec_add_pi, ← gd_edge C r (k + 2)]; abel
  have h := (one_lt_dist_add_uVec (ivP C r (k + 3))
    (x := cornerAngle C (deg3Idx C r) (k + 2) u5) (y := walkAngle C (deg3Idx C r) (k + 2) + Real.pi)
    (by linarith) (by linarith)).1
  rw [← hu, ← hpP] at h
  exact h

/-- **`hu5_pR` discharged:** `u5` is at distance `> 1` from `p_j`, `k + 5 ≤ j ≤ D`. -/
theorem m5i_hu5_pR (hT : intTEff C r ≤ 5 * Real.pi / 6)
    (hs : M5iCornerShape C r k u5 adj_L adj_R) {j : ℕ} (hj : k + 5 ≤ j)
    (hjD : j ≤ intLen C r) : 1 < dist u5 (ivP C r j) := by
  have hpi := Real.pi_pos
  obtain ⟨hu, hlo, hhi⟩ := hs.sector
  exact corner_nb_p_right C r hT (c := k + 3) (a := k + 2) hu (by linarith) hhi (by omega)
    (M.hX hs.mem_X (C.mem_X _) hs.hu5_ne.2.2.1) (by omega) hjD

/-- **`hu5_qR` discharged:** `u5` is at distance `> 1` from `q_j`, `k + 4 ≤ j < D`. -/
theorem m5i_hu5_qR (hT : intTEff C r ≤ 5 * Real.pi / 6)
    (hs : M5iCornerShape C r k u5 adj_L adj_R) {j : ℕ} (hj : k + 4 ≤ j)
    (hjD : j < intLen C r) : 1 < dist u5 (ivQ C r j) := by
  have hpi := Real.pi_pos
  obtain ⟨hu, hlo, hhi⟩ := hs.sector
  exact corner_nb_q_right C r hT (c := k + 3) (a := k + 2) (a' := k + 3) hu (by linarith) hlo
    (by omega) hhi (by omega) (M.hX hs.mem_X (C.mem_X _) hs.hu5_ne.2.2.1) (by omega) hjD

/-- `u5` is also at distance `> 1` from the apexes `q_j` to its left, `j ≤ k + 1`. -/
theorem m5i_hu5_qL (hT : intTEff C r ≤ 5 * Real.pi / 6)
    (hs : M5iCornerShape C r k u5 adj_L adj_R) {j : ℕ} (hj : j ≤ k + 1) :
    1 < dist u5 (ivQ C r j) := by
  have hpi := Real.pi_pos
  obtain ⟨hu, hlo, hhi⟩ := hs.sector
  have hD := hs.hkD
  exact corner_nb_q_left C r hT (m := k + 2) (a := k + 2) (a' := k + 3) hu (by linarith) hlo
    (by omega) (by omega) hhi (by omega) le_rfl (M.hX hs.mem_X (C.mem_X _) hs.hu5_ne.1)
    (by omega)

end M5i

/-- **`hu5_Wx` discharged** (`WindowChordFree`): `u5` is separated from the reserved successor
vertex. -/
theorem m5i_hu5_Wx {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {k : ℕ} {u5 : Plane} {adj_L adj_R : Bool}
    (hs : M5iCornerShape C (cycShift (numIntervals_pos C) r0 t) k u5 adj_L adj_R) :
    ∀ y ∈ cleanWx C nodeGeom r0 rule t, y ≠ u5 ∧ dist u5 y ≠ 1 := by
  classical
  intro y hy
  have hD := hs.hkD
  have hnb : u5 ∈ unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (k + 3)) := by
    rw [hs.hu5_nbs]; simp
  have hL := (interval_u5_endpoints hg ht hnm1 (c := k + 3) (by omega) (by omega)
    (hs.htri (k + 2) (by omega)) (hs.htri (k + 3) (by omega)) (u := u5) hnb
    hs.hu5_ne.1 hs.hu5_ne.2.2.1 hs.hu5_ne.2.2.2.1 hs.hu5_ne.2.2.2.2).1
  have h := deep_cleanWx_sep hcf ht hnm1 hL hy
  exact ⟨h.2.2.symm, h.2.1⟩

/-- **`M5iCornerGeom` from the local shape.** All monotone-CW separations (`hqq`, `hu5_not_pL`,
`hu5_not_pR`, `hu5_pR`, `hu5_qR`) and the reserved-vertex separation `hu5_Wx` are discharged from
`RuleWindowGeom` (`T ≤ 5π/6`) and `WindowChordFree`. The only remaining input is `hu5_far`. -/
theorem mkM5iCornerGeom_of_monotone {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {k : ℕ} {u5 : Plane} {adj_L adj_R : Bool}
    (hs : M5iCornerShape C (cycShift (numIntervals_pos C) r0 t) k u5 adj_L adj_R)
    (hfar : ∀ F : RunFrontier M,
      CleanV10Inv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) (k + 1) F →
      u5 ∉ F.proc ∧ ∀ x ∈ F.proc, dist x u5 ≠ 1) :
    M5iCornerGeom C nodeGeom r0 rule t k u5 adj_L adj_R := by
  have hT := hg.hT_bound t ht hnm1
  exact
    { hkD := hs.hkD
      hdeg := hs.hdeg
      hdeg_c := hs.hdeg_c
      htri := hs.htri
      hu5_nbs := hs.hu5_nbs
      hu5_ne := hs.hu5_ne
      hu5_not_pL := ne_of_gt (m5i_hu5_not_pL hT hs)
      hu5_not_pR := ne_of_gt (m5i_hu5_not_pR hT hs)
      hu5_adjL := hs.hu5_adjL
      hu5_adjR := hs.hu5_adjR
      hqq := ne_of_gt (m5i_hqq hT hs)
      hu5_far := hfar
      hu5_Wx := m5i_hu5_Wx hg hcf ht hnm1 hs
      hu5_pR := fun _ h1 h2 => ne_of_gt (m5i_hu5_pR hT hs h1 h2)
      hu5_qR := fun _ h1 h2 => ne_of_gt (m5i_hu5_qR hT hs h1 h2) }

/-- The local shape underlying an `M5iCornerGeom`. -/
theorem M5iCornerGeom.shape {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    {t k : ℕ} {u5 : Plane} {adj_L adj_R : Bool}
    (hc : M5iCornerGeom C nodeGeom r0 rule t k u5 adj_L adj_R) :
    M5iCornerShape C (cycShift (numIntervals_pos C) r0 t) k u5 adj_L adj_R :=
  ⟨hc.hkD, hc.hdeg, hc.hdeg_c, hc.htri, hc.hu5_nbs, hc.hu5_ne, hc.hu5_adjL, hc.hu5_adjR⟩

/-! ## Section 5: `MntiCornerGeom` from the local corner shape -/

/-- **Local shape of an `mnti` corner** on the non-triangular edge `p_{k+3} p_{k+4}` of interval
`r`: degrees, triangular edges, the neighbor sets of the two corners with their interior
neighbors `w_A`, `w_B`, and the three adjacency flags. Pure graph data of the interval — no
separation hypotheses. -/
structure MntiCornerShape {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (k : ℕ) (wA wB : Plane) (aqL aw aqR : Bool) : Prop where
  hkD : k + 6 ≤ intLen C r
  hdeg : ∀ j, 1 ≤ j → j < intLen C r → (unitNbs M.X (ivP C r j)).card = 4
  htri : ∀ j, j < intLen C r → j ≠ k + 3 → isTriEdge M.X C (intVert C r j)
  hnt : ¬ isTriEdge M.X C (intVert C r (k + 3))
  hwA_nbs : unitNbs M.X (ivP C r (k + 3)) =
    {ivP C r (k + 2), ivP C r (k + 4), ivQ C r (k + 2), wA}
  hwA_ne : wA ≠ ivP C r (k + 2) ∧ wA ≠ ivP C r (k + 3) ∧ wA ≠ ivP C r (k + 4) ∧
    wA ≠ ivQ C r (k + 2)
  hwB_nbs : unitNbs M.X (ivP C r (k + 4)) =
    {ivP C r (k + 3), ivP C r (k + 5), ivQ C r (k + 4), wB}
  hwB_ne : wB ≠ ivP C r (k + 3) ∧ wB ≠ ivP C r (k + 4) ∧ wB ≠ ivP C r (k + 5) ∧
    wB ≠ ivQ C r (k + 4)
  haqL : dist wA (ivQ C r (k + 2)) = 1 ↔ aqL = true
  haw : dist wA wB = 1 ↔ aw = true
  haqR : dist wB (ivQ C r (k + 4)) = 1 ↔ aqR = true

section Mnti

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X} {r : Fin (numIntervals C)}
  {k : ℕ} {wA wB : Plane} {aqL aw aqR : Bool}

theorem MntiCornerShape.memA (hs : MntiCornerShape C r k wA wB aqL aw aqR) :
    wA ∈ unitNbs M.X (ivP C r (k + 3)) := by
  classical
  rw [hs.hwA_nbs]; simp

theorem MntiCornerShape.memB (hs : MntiCornerShape C r k wA wB aqL aw aqR) :
    wB ∈ unitNbs M.X (ivP C r (k + 4)) := by
  classical
  rw [hs.hwB_nbs]; simp

theorem MntiCornerShape.bdIntA (hs : MntiCornerShape C r k wA wB aqL aw aqR) :
    wA ∈ bdIntNbs M.X C (intVert C r (k + 3)) := by
  classical
  unfold bdIntNbs
  rw [prev_intVert_succ, next_intVert]
  exact Finset.mem_erase.mpr ⟨hs.hwA_ne.1, Finset.mem_erase.mpr ⟨hs.hwA_ne.2.2.1, hs.memA⟩⟩

theorem MntiCornerShape.bdIntB (hs : MntiCornerShape C r k wA wB aqL aw aqR) :
    wB ∈ bdIntNbs M.X C (intVert C r (k + 4)) := by
  classical
  unfold bdIntNbs
  rw [prev_intVert_succ, next_intVert]
  exact Finset.mem_erase.mpr ⟨hs.hwB_ne.1, Finset.mem_erase.mpr ⟨hs.hwB_ne.2.2.1, hs.memB⟩⟩

/-- Sector of `w_A`: `w_A = p_{k+3} + uVec γ` with
`max (θ_{k+3} + π/3) (θ_{k+4} + 2π/3) ≤ γ ≤ θ_{k+2} + π/3`. -/
theorem MntiCornerShape.sectorA (hs : MntiCornerShape C r k wA wB aqL aw aqR) :
    wA = ivP C r (k + 3) + uVec (cornerAngle C (deg3Idx C r) (k + 2) wA) ∧
    walkAngle C (deg3Idx C r) (k + 3) + Real.pi / 3 ≤ cornerAngle C (deg3Idx C r) (k + 2) wA ∧
    walkAngle C (deg3Idx C r) (k + 4) + 2 * Real.pi / 3 ≤ cornerAngle C (deg3Idx C r) (k + 2) wA ∧
    cornerAngle C (deg3Idx C r) (k + 2) wA ≤ walkAngle C (deg3Idx C r) (k + 2) + Real.pi / 3 := by
  have hD := hs.hkD
  have h := corner_nb_sector C (deg3Idx C r) (k + 2) hs.memA hs.hwA_ne.1 hs.hwA_ne.2.2.1
  have hmid : walkAngle C (deg3Idx C r) (k + 4) + 2 * Real.pi / 3 ≤ cornerAngle C (deg3Idx C r) (k + 2) wA :=
    midnt_wA_angle_ge C (deg3Idx C r) (k + 2) hs.hnt
      (le_of_le_of_eq (by norm_num) (hs.hdeg (k + 3) (by omega) (by omega)).symm)
      (le_of_le_of_eq (by norm_num) (hs.hdeg (k + 4) (by omega) (by omega)).symm)
      hs.bdIntA
  exact ⟨h.1, h.2.1, hmid, h.2.2.2.2 (hs.htri (k + 2) (by omega) (by omega)) hs.hwA_ne.2.2.2⟩

/-- Sector of `w_B`: `w_B = p_{k+4} + uVec γ` with
`θ_{k+4} + 2π/3 ≤ γ ≤ min (θ_{k+3} + 2π/3) (θ_{k+2} + π/3)`. -/
theorem MntiCornerShape.sectorB (hs : MntiCornerShape C r k wA wB aqL aw aqR) :
    wB = ivP C r (k + 4) + uVec (cornerAngle C (deg3Idx C r) (k + 3) wB) ∧
    walkAngle C (deg3Idx C r) (k + 4) + 2 * Real.pi / 3 ≤ cornerAngle C (deg3Idx C r) (k + 3) wB ∧
    cornerAngle C (deg3Idx C r) (k + 3) wB ≤ walkAngle C (deg3Idx C r) (k + 3) + 2 * Real.pi / 3 ∧
    cornerAngle C (deg3Idx C r) (k + 3) wB ≤ walkAngle C (deg3Idx C r) (k + 2) + Real.pi / 3 := by
  have hD := hs.hkD
  have h := corner_nb_sector C (deg3Idx C r) (k + 3) hs.memB hs.hwB_ne.1 hs.hwB_ne.2.2.1
  have hmid : cornerAngle C (deg3Idx C r) (k + 3) wB ≤ walkAngle C (deg3Idx C r) (k + 2) + Real.pi / 3 :=
    midnt_wB_angle_le C (deg3Idx C r) (k + 2) hs.hnt
      (le_of_le_of_eq (by norm_num) (hs.hdeg (k + 3) (by omega) (by omega)).symm)
      (le_of_le_of_eq (by norm_num) (hs.hdeg (k + 4) (by omega) (by omega)).symm)
      hs.bdIntB
  exact ⟨h.1, h.2.2.2.1 (hs.htri (k + 4) (by omega) (by omega)) hs.hwB_ne.2.2.2, h.2.2.1, hmid⟩

theorem MntiCornerShape.memA_X (hs : MntiCornerShape C r k wA wB aqL aw aqR) : wA ∈ M.X := by
  classical
  exact (Finset.mem_filter.mp hs.memA).1

theorem MntiCornerShape.memB_X (hs : MntiCornerShape C r k wA wB aqL aw aqR) : wB ∈ M.X := by
  classical
  exact (Finset.mem_filter.mp hs.memB).1

/-- **`hwA_pR` discharged:** `w_A` is at distance `> 1` from `p_j`, `k + 5 ≤ j ≤ D`. -/
theorem mnti_hwA_pR (hT : intTEff C r ≤ 5 * Real.pi / 6)
    (hs : MntiCornerShape C r k wA wB aqL aw aqR) {j : ℕ} (hj : k + 5 ≤ j)
    (hjD : j ≤ intLen C r) : 1 < dist wA (ivP C r j) := by
  have hpi := Real.pi_pos
  obtain ⟨hu, hlo, hmid, hhi⟩ := hs.sectorA
  exact corner_nb_p_right C r hT (c := k + 3) (a := k + 2) hu (by linarith) hhi (by omega)
    (M.hX hs.memA_X (C.mem_X _) hs.hwA_ne.2.2.1) (by omega) hjD

/-- **`hwA_qR` discharged:** `w_A` is at distance `> 1` from `q_j`, `k + 4 ≤ j < D`. -/
theorem mnti_hwA_qR (hT : intTEff C r ≤ 5 * Real.pi / 6)
    (hs : MntiCornerShape C r k wA wB aqL aw aqR) {j : ℕ} (hj : k + 4 ≤ j)
    (hjD : j < intLen C r) : 1 < dist wA (ivQ C r j) := by
  have hpi := Real.pi_pos
  obtain ⟨hu, hlo, hmid, hhi⟩ := hs.sectorA
  exact corner_nb_q_right C r hT (c := k + 3) (a := k + 2) (a' := k + 4) hu (by linarith) hmid
    (by omega) hhi (by omega) (M.hX hs.memA_X (C.mem_X _) hs.hwA_ne.2.2.1) (by omega) hjD

/-- **`hwA_qL` discharged:** `w_A` is at distance `> 1` from `q_j`, `j ≤ k + 1`. -/
theorem mnti_hwA_qL (hT : intTEff C r ≤ 5 * Real.pi / 6)
    (hs : MntiCornerShape C r k wA wB aqL aw aqR) {j : ℕ} (hj : j ≤ k + 1) :
    1 < dist wA (ivQ C r j) := by
  have hpi := Real.pi_pos
  obtain ⟨hu, hlo, hmid, hhi⟩ := hs.sectorA
  have hD := hs.hkD
  exact corner_nb_q_left C r hT (m := k + 2) (a := k + 2) (a' := k + 4) hu (by linarith) hmid
    (by omega) (by omega) hhi (by omega) le_rfl (M.hX hs.memA_X (C.mem_X _) hs.hwA_ne.1)
    (by omega)

/-- **`hwB_pR` discharged:** `w_B` is at distance `> 1` from `p_j`, `k + 5 ≤ j ≤ D`. -/
theorem mnti_hwB_pR (hT : intTEff C r ≤ 5 * Real.pi / 6)
    (hs : MntiCornerShape C r k wA wB aqL aw aqR) {j : ℕ} (hj : k + 5 ≤ j)
    (hjD : j ≤ intLen C r) : 1 < dist wB (ivP C r j) := by
  have hpi := Real.pi_pos
  obtain ⟨hu, hlo, hhi1, hhi⟩ := hs.sectorB
  have hD := hs.hkD
  rcases Nat.eq_or_lt_of_le hj with rfl | hlt
  · have hsp := interval_walkAngle_span C r hT (k₁ := k + 2) (k₂ := k + 4) (by omega) (by omega)
    have hpN : ivP C r (k + 5) = ivP C r (k + 4) + uVec (walkAngle C (deg3Idx C r) (k + 4)) :=
      sub_eq_iff_eq_add'.mp (gd_edge C r (k + 4))
    have h := (one_lt_dist_add_uVec (ivP C r (k + 4)) (x := walkAngle C (deg3Idx C r) (k + 4))
      (y := cornerAngle C (deg3Idx C r) (k + 3) wB) (by linarith) (by linarith)).1
    rw [← hu, ← hpN, dist_comm] at h
    exact h
  · exact corner_nb_p_right C r hT (c := k + 4) (a := k + 2) hu (by linarith) hhi (by omega)
      (M.hX hs.memB_X (C.mem_X _) hs.hwB_ne.2.2.1) (by omega) hjD

/-- **`hwB_qR` discharged:** `w_B` is at distance `> 1` from `q_j`, `k + 5 ≤ j < D`. -/
theorem mnti_hwB_qR (hT : intTEff C r ≤ 5 * Real.pi / 6)
    (hs : MntiCornerShape C r k wA wB aqL aw aqR) {j : ℕ} (hj : k + 5 ≤ j)
    (hjD : j < intLen C r) : 1 < dist wB (ivQ C r j) := by
  have hpi := Real.pi_pos
  obtain ⟨hu, hlo, hhi1, hhi⟩ := hs.sectorB
  exact corner_nb_q_right C r hT (c := k + 4) (a := k + 2) (a' := k + 4) hu (by linarith) hlo
    (by omega) hhi (by omega) (M.hX hs.memB_X (C.mem_X _) hs.hwB_ne.2.2.1) (by omega) hjD

/-- **`hwB_qL` discharged:** `w_B` is at distance `> 1` from `q_j`, `j ≤ k + 2`. -/
theorem mnti_hwB_qL (hT : intTEff C r ≤ 5 * Real.pi / 6)
    (hs : MntiCornerShape C r k wA wB aqL aw aqR) {j : ℕ} (hj : j ≤ k + 2) :
    1 < dist wB (ivQ C r j) := by
  have hpi := Real.pi_pos
  obtain ⟨hu, hlo, hhi1, hhi⟩ := hs.sectorB
  have hD := hs.hkD
  exact corner_nb_q_left C r hT (m := k + 3) (a := k + 2) (a' := k + 4) hu (by linarith) hlo
    (by omega) (by omega) hhi (by omega) (by omega) (M.hX hs.memB_X (C.mem_X _) hs.hwB_ne.1)
    (by omega)

end Mnti

/-- **`hphantom` discharged** (`T ≤ 5π/6` + `WindowChordFree`): the phantom apex of the
non-triangular edge is not at unit distance from, and differs from, the reserved successor
vertex. -/
theorem mnti_hphantom {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {k : ℕ} (hkD : k + 6 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hnt : ¬ isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 3))) :
    ∀ y ∈ cleanWx C nodeGeom r0 rule t,
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 3)) y ≠ 1 ∧
        ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 3) ≠ y := by
  intro y hy
  have hT := hg.hT_bound t ht hnm1
  have hA := deep_cleanWx_sep hcf ht hnm1
    (interval_p_leftDeep hg ht hnm1 (j := k + 3) (by omega)) hy
  have hB := deep_cleanWx_sep hcf ht hnm1
    (interval_p_leftDeep hg ht hnm1 (j := k + 4) (by omega)) hy
  obtain ⟨hnext, hye⟩ := mem_cleanWx_iff.mp hy
  rw [hye] at hA hB ⊢
  refine ⟨interval_phantom_apex_sep C _ hT (c := k + 3) (by omega)
    (by rw [dist_comm]; exact hA.1) (by rw [dist_comm]; exact hB.1), fun h => hnt ?_⟩
  show qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 3)))
    (C.poly.v (C.poly.next (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 3)))) ∈ M.X
  rw [next_intVert]
  have hmem : ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 3) ∈ M.X := by
    rw [h]; exact C.mem_X _
  exact hmem

/-- **`MntiCornerGeom` from the local shape.** Every separation field (`hwA_qL`, `hwB_qL`,
`hwA_pR`, `hwA_qR`, `hwB_pR`, `hwB_qR`, `hphantom`) is discharged from `RuleWindowGeom`
(`T ≤ 5π/6`) and `WindowChordFree`: no residual hypothesis remains. -/
theorem mkMntiCornerGeom_of_monotone {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {k : ℕ} {wA wB : Plane} {aqL aw aqR : Bool}
    (hs : MntiCornerShape C (cycShift (numIntervals_pos C) r0 t) k wA wB aqL aw aqR) :
    MntiCornerGeom C nodeGeom r0 rule t k wA wB aqL aw aqR := by
  have hT := hg.hT_bound t ht hnm1
  exact
    { hkD := hs.hkD
      hdeg := hs.hdeg
      htri := hs.htri
      hnt := hs.hnt
      hwA_nbs := hs.hwA_nbs
      hwA_ne := hs.hwA_ne
      hwB_nbs := hs.hwB_nbs
      hwB_ne := hs.hwB_ne
      haqL := hs.haqL
      haw := hs.haw
      haqR := hs.haqR
      hwA_qL := fun _ h => by rw [dist_comm]; exact ne_of_gt (mnti_hwA_qL hT hs h)
      hwB_qL := fun _ h => by rw [dist_comm]; exact ne_of_gt (mnti_hwB_qL hT hs h)
      hwA_pR := fun _ h1 h2 => ne_of_gt (mnti_hwA_pR hT hs h1 h2)
      hwA_qR := fun _ h1 h2 => ne_of_gt (mnti_hwA_qR hT hs h1 h2)
      hwB_pR := fun _ h1 h2 => ne_of_gt (mnti_hwB_pR hT hs h1 h2)
      hwB_qR := fun _ h1 h2 => ne_of_gt (mnti_hwB_qR hT hs h1 h2)
      hphantom := mnti_hphantom hg hcf ht hnm1 hs.hkD hs.hnt }

/-- The local shape underlying an `MntiCornerGeom`. -/
theorem MntiCornerGeom.shape {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    {t k : ℕ} {wA wB : Plane} {aqL aw aqR : Bool}
    (hc : MntiCornerGeom C nodeGeom r0 rule t k wA wB aqL aw aqR) :
    MntiCornerShape C (cycShift (numIntervals_pos C) r0 t) k wA wB aqL aw aqR :=
  ⟨hc.hkD, hc.hdeg, hc.htri, hc.hnt, hc.hwA_nbs, hc.hwA_ne, hc.hwB_nbs, hc.hwB_ne, hc.haqL,
    hc.haw, hc.haqR⟩

/-! ## Section 6: Cross-junction `h = 3` `12τ` inner half-credit -/

section H3

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X} {r : Fin (numIntervals C)}

/-- **Left `12τ` flank (`L_2tau`)** of interval `r`: a left free flank (`st_1 = "2"`) whose
interior vertices `p_3`, `p_4` are clean and whose neighboring inner apex columns carry a `τ`
touching the flank — an in-interval free pair `(q_2, q_3)`, or a column `"3"` at `q_2` or at
`q_3`. Pure graph data (degrees, triangular edges, upper-neighbor counts). -/
def H3OneTwoTauL (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : Prop :=
  LFreeAt C r ∧ CleanAt C r 2 ∧ CleanAt C r 3 ∧
    (FreePairAt C r 1 ∨ Col3At C r 1 ∨ Col3At C r 2)

/-- **Right `12τ` flank (`R_2tau`)** of interval `r` (`D = k + 5`): a right free flank whose
interior vertices `p_{D-4}`, `p_{D-3}` are clean and whose neighboring inner apex columns carry a
`τ` touching the flank — an in-interval free pair `(q_{D-4}, q_{D-3})`, or a column `"3"` at
`q_{D-3}` or at `q_{D-4}`. -/
def H3OneTwoTauR (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (k : ℕ) : Prop :=
  RFreeAt C r (k + 2) ∧ CleanAt C r k ∧ CleanAt C r (k + 1) ∧
    (FreePairAt C r k ∨ Col3At C r (k + 1) ∨ Col3At C r k)

/-- A left `1τ` flank is in particular a left `12τ` flank witness. -/
theorem L1TauAt.h3OneTwoTauL (h : L1TauAt C r) : H3OneTwoTauL C r :=
  ⟨h.1, h.2.2.1, h.2.2.2.1, Or.inl h.2⟩

/-- A right `1τ` flank is in particular a right `12τ` flank witness. -/
theorem R1TauAt.h3OneTwoTauR {k : ℕ} (h : R1TauAt C r k) : H3OneTwoTauR C r k :=
  ⟨h.2, h.1.1, h.1.2.1, Or.inl h.1⟩

/-- **Inner half-credit of a left `12τ` flank:** `π/6 ≤ τ'_2 / 2 + (τ'_3 + τ'_4)` — the hypothesis
`hin` of `JuncEdge.free_l2tau` with `inner = τ'_3 + τ'_4`. -/
theorem H3OneTwoTauL.inner_half (h : H3OneTwoTauL C r) :
    Real.pi / 6 ≤ intConc C r 1 / 2 + (intConc C r 2 + intConc C r 3) := by
  obtain ⟨hF, hC2, hC3, hw⟩ := h
  have h1 : 0 ≤ intConc C r 1 := cleanAt_conc_nonneg hF.2.1
  have h2 : 0 ≤ intConc C r 2 := cleanAt_conc_nonneg hC2
  have h3 : 0 ≤ intConc C r 3 := cleanAt_conc_nonneg hC3
  rcases hw with ⟨hA, hB, hD, h2L, h2R, hdj⟩ | hc | hc
  · have hb : Real.arccos (5 / 6) ≤ intConc C r 1 + intConc C r 2 + intConc C r 3 ∧
        Real.pi / 6 ≤ intConc C r 1 / 2 + intConc C r 2 + intConc C r 3 / 2 :=
      freePair_conc_ge hA hB hD h2L h2R hdj
    linarith [hb.2]
  · have hb : Real.pi / 3 ≤ intConc C r 1 + intConc C r 2 :=
      apexUpper_col3_conc_ge hc.1 hc.2.1 hc.2.2
    linarith
  · have hb : Real.pi / 3 ≤ intConc C r 2 + intConc C r 3 :=
      apexUpper_col3_conc_ge hc.1 hc.2.1 hc.2.2
    linarith

/-- The inner part of a left `12τ` flank is non-negative. -/
theorem H3OneTwoTauL.inner_nonneg (h : H3OneTwoTauL C r) :
    0 ≤ intConc C r 2 + intConc C r 3 :=
  add_nonneg (cleanAt_conc_nonneg h.2.1) (cleanAt_conc_nonneg h.2.2.1)

theorem H3OneTwoTauL.five_le_intLen (h : H3OneTwoTauL C r) : 5 ≤ intLen C r := by
  have h0 := h.1.three_le_intLen
  have h3 := cleanAt_succ_ne_intLen h.2.1
  have h4 := cleanAt_succ_ne_intLen h.2.2.1
  omega

/-- Concavity credit of a left `12τ` flank on the FIRST four interior vertices. -/
theorem H3OneTwoTauL.concCredit (h : H3OneTwoTauL C r) :
    ConcCredit C r (win C r 0 4)
      (intConc C r 0 + intConc C r 1 + intConc C r 2 + intConc C r 3) := by
  have h5 := h.five_le_intLen
  refine concCredit_window (by omega) (fun j hj1 hj2 => ?_) ?_
  · have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hj with rfl | rfl | rfl | rfl
    · exact h.1.1
    · exact h.1.2.1
    · exact h.2.1
    · exact h.2.2.1
  · simp [Finset.sum_range_succ]

/-- **Inner half-credit of a right `12τ` flank:** `π/6 ≤ (τ_{D-4} + τ_{D-3}) + τ_{D-2} / 2` — the
hypothesis `hin` of `JuncEdge.r2tau_free` with `inner = τ_{D-4} + τ_{D-3}`. -/
theorem H3OneTwoTauR.inner_half {k : ℕ} (h : H3OneTwoTauR C r k) :
    Real.pi / 6 ≤ (intConc C r k + intConc C r (k + 1)) + intConc C r (k + 2) / 2 := by
  obtain ⟨hF, hC0, hC1, hw⟩ := h
  have h0 : 0 ≤ intConc C r k := cleanAt_conc_nonneg hC0
  have h1 : 0 ≤ intConc C r (k + 1) := cleanAt_conc_nonneg hC1
  have h2 : 0 ≤ intConc C r (k + 2) := cleanAt_conc_nonneg hF.2.1
  rcases hw with ⟨hA, hB, hD, h2L, h2R, hdj⟩ | hc | hc
  · have hb := freePair_conc_ge hA hB hD h2L h2R hdj
    linarith [hb.2]
  · have hb : Real.pi / 3 ≤ intConc C r (k + 1) + intConc C r (k + 2) :=
      apexUpper_col3_conc_ge hc.1 hc.2.1 hc.2.2
    linarith
  · have hb : Real.pi / 3 ≤ intConc C r k + intConc C r (k + 1) :=
      apexUpper_col3_conc_ge hc.1 hc.2.1 hc.2.2
    linarith

/-- The inner part of a right `12τ` flank is non-negative. -/
theorem H3OneTwoTauR.inner_nonneg {k : ℕ} (h : H3OneTwoTauR C r k) :
    0 ≤ intConc C r k + intConc C r (k + 1) :=
  add_nonneg (cleanAt_conc_nonneg h.2.1) (cleanAt_conc_nonneg h.2.2.1)

/-- Concavity credit of a right `12τ` flank on the LAST four interior vertices. -/
theorem H3OneTwoTauR.concCredit {k : ℕ} (h : H3OneTwoTauR C r k) :
    ConcCredit C r (win C r k 4)
      (intConc C r k + intConc C r (k + 1) + intConc C r (k + 2) + intConc C r (k + 3)) := by
  refine concCredit_window (by rw [h.1.1]; omega) (fun j hj1 hj2 => ?_) ?_
  · have hj : j = k ∨ j = k + 1 ∨ j = k + 2 ∨ j = k + 3 := by omega
    rcases hj with rfl | rfl | rfl | rfl
    · exact h.2.1
    · exact h.2.2.1
    · exact h.1.2.1
    · exact h.1.2.2.1
  · simp [Finset.sum_range_succ]

variable {sR sL : ℝ}

/-- **`(R_free, L_2tau, 0)` of `h = 3` with the inner half-credit discharged:**
`JuncEdge.free_l2tau` from the graph-level predicate `H3OneTwoTauL` of the left interval. -/
theorem free_l2tau_of_h3 {n : ℕ} (h : CrossFreeAt C r n)
    (hτ : H3OneTwoTauL C (cycNext (numIntervals_pos C) r))
    (hR : intConc C r n + intConc C r (n + 1) ≤ sR)
    (hL : intConc C (cycNext (numIntervals_pos C) r) 0 +
      intConc C (cycNext (numIntervals_pos C) r) 1 +
      intConc C (cycNext (numIntervals_pos C) r) 2 +
      intConc C (cycNext (numIntervals_pos C) r) 3 - (323 : ℝ) * ddeg ≤ sL) :
    JuncEdge C r (-277) sR sL :=
  JuncEdge.free_l2tau (inner := intConc C (cycNext (numIntervals_pos C) r) 2 +
    intConc C (cycNext (numIntervals_pos C) r) 3) h hτ.inner_half hR (by linarith)

/-- **`(R_2tau, L_free, 0)` of `h = 3` with the inner half-credit discharged:**
`JuncEdge.r2tau_free` from the graph-level predicate `H3OneTwoTauR` of the right interval. -/
theorem r2tau_free_of_h3 {k : ℕ} (h : CrossFreeAt C r (k + 2)) (hτ : H3OneTwoTauR C r k)
    (hR : intConc C r k + intConc C r (k + 1) + intConc C r (k + 2) + intConc C r (k + 3) -
      (323 : ℝ) * ddeg ≤ sR)
    (hL : intConc C (cycNext (numIntervals_pos C) r) 0 +
      intConc C (cycNext (numIntervals_pos C) r) 1 ≤ sL) :
    JuncEdge C r (-277) sR sL :=
  JuncEdge.r2tau_free (inner := intConc C r k + intConc C r (k + 1)) h hτ.inner_half
    (by linarith) hL

/-- Both flanks from per-interval predicates: `(R_free, L_2tau)` with the straddling pair built
from the two free flanks and the junction's unmerged bit. -/
theorem free_l2tau_of_flanks {n : ℕ} (hRf : RFreeAt C r n)
    (hτ : H3OneTwoTauL C (cycNext (numIntervals_pos C) r))
    (hd : Disjoint (apexUpper C r n) (apexUpper C (cycNext (numIntervals_pos C) r) 0))
    (hR : intConc C r n + intConc C r (n + 1) ≤ sR)
    (hL : intConc C (cycNext (numIntervals_pos C) r) 0 +
      intConc C (cycNext (numIntervals_pos C) r) 1 +
      intConc C (cycNext (numIntervals_pos C) r) 2 +
      intConc C (cycNext (numIntervals_pos C) r) 3 - (323 : ℝ) * ddeg ≤ sL) :
    JuncEdge C r (-277) sR sL :=
  free_l2tau_of_h3 (crossFreeAt_of_flanks hRf hτ.1 hd) hτ hR hL

/-- Both flanks from per-interval predicates: `(R_2tau, L_free)`. -/
theorem r2tau_free_of_flanks {k : ℕ} (hτ : H3OneTwoTauR C r k)
    (hLf : LFreeAt C (cycNext (numIntervals_pos C) r))
    (hd : Disjoint (apexUpper C r (k + 2)) (apexUpper C (cycNext (numIntervals_pos C) r) 0))
    (hR : intConc C r k + intConc C r (k + 1) + intConc C r (k + 2) + intConc C r (k + 3) -
      (323 : ℝ) * ddeg ≤ sR)
    (hL : intConc C (cycNext (numIntervals_pos C) r) 0 +
      intConc C (cycNext (numIntervals_pos C) r) 1 ≤ sL) :
    JuncEdge C r (-277) sR sL :=
  r2tau_free_of_h3 (crossFreeAt_of_flanks hτ.1 hLf hd) hτ hR hL

/-- **`12τ` node credit from two columns `"3"`:** two disjoint column-`"3"` windows carry
`1100 * ddeg` (`OuterM1Credits.concCredit_h3_12tau_free_gt_110`). -/
theorem concCredit_h3_12tau_of_col3 {m₁ m₂ : ℕ} (h₁ : Col3At C r m₁) (h₂ : Col3At C r m₂)
    (h12 : m₁ + 2 ≤ m₂) (hle : m₂ + 2 ≤ intLen C r - 1) :
    ConcCredit C r (win C r m₁ 2 ∪ win C r m₂ 2) ((1100 : ℝ) * ddeg) :=
  OuterM1Credits.concCredit_h3_12tau_free_gt_110
    ((concCredit_col3 (by omega) h₁).mono (le_of_eq pi_div_three_eq_ddeg))
    ((concCredit_col3 hle h₂).mono (le_of_eq pi_div_three_eq_ddeg)) (win_disjoint h12)

/-- **`h = 3` `12τ` zone certificate from two columns `"3"`** (`W = -323`, slack `777 ≥ 277` on
either side): `OuterV6Classes.zoneCert_h3_12tau` with both `π/3` supports discharged. -/
theorem zoneCert_h3_12tau_of_col3 {tag : FamilyTag} (hfam : IntervalNodeFamily C r tag)
    (h0 : tag.baseW = 0) {m₁ m₂ : ℕ} (h₁ : Col3At C r m₁) (h₂ : Col3At C r m₂)
    (h12 : m₁ + 2 ≤ m₂) (hle : m₂ + 2 ≤ intLen C r - 1) :
    ZoneCert C r (-323) 0 (((777 : ℤ) : ℝ) * ddeg) ∧
    ZoneCert C r (-323) (((777 : ℤ) : ℝ) * ddeg) 0 :=
  zoneCert_h3_12tau hfam h0
    ((concCredit_col3 (by omega) h₁).mono (le_of_eq pi_div_three_eq_ddeg))
    ((concCredit_col3 hle h₂).mono (le_of_eq pi_div_three_eq_ddeg)) (win_disjoint h12)

end H3

/-! ## Section 7: Wrapper executors

The upstream executors with their geometric residuals discharged:

* `m5i_winInv2_step_*_of_monotone`: `M5iCornerGeom` replaced by the local `M5iCornerShape`
  (+ the remaining `hu5_far`); `hq12` replaced by `RhombusFree12`.
* `mnti_winInv2_step_*_of_monotone`: `MntiCornerGeom` replaced by the local `MntiCornerShape`
  (no separation hypothesis left); `hq12` replaced by `RhombusFree12`.
* `cleanV10_*_of_rhombusFree`: `hq12` replaced by `RhombusFree12`.

The `.m1`-entry input `hqb` (a counting bound on the unit neighbors of the entry apex `q_0`, not
a separation) is kept unchanged. -/

/-- **`m5i` executor `std → .std` from the local corner shape**
(`m5i_winInv2_step_std_std` with every monotone-CW separation of `M5iCornerGeom` discharged and `hq12`
reduced to `RhombusFree12`; remaining corner input: `hu5_far`). -/
theorem m5i_winInv2_step_std_std_of_monotone {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {Fs : Frontier M} {P : List DP13} {tL_in : Bool} {em_in : Nat}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in (.std Fs))
    (hP : SoundPool13 Fs P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.std Fs))
    {em_out : Nat} (hem2 : em_out ≠ 2)
    {k : ℕ} {u5 : Plane} {adj_L adj_R : Bool}
    (hs : M5iCornerShape C (cycShift (numIntervals_pos C) r0 t) k u5 adj_L adj_R)
    (hfar : ∀ F : RunFrontier M,
      CleanV10Inv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) (k + 1) F →
      u5 ∉ F.proc ∧ ∀ x ∈ F.proc, dist x u5 ≠ 1)
    (hrh : em_in = 1 → t ≠ 0 → RhombusFree12 C (cycShift (numIntervals_pos C) r0 t))
    (L4_ge_2 M_ge_2 st3 : Bool) :
    ∃ (has_L1 : Bool) (q1 : ℕ) (qsL : List ℕ) (q_ext_k qR1_ext : ℕ) (qsR : List ℕ)
      (F' : Frontier M),
      (has_L1 = true → em_in = 1 ∧ t ≠ 0) ∧ q1 ≤ 3 ∧
      qsL.length = k ∧ (∀ q ∈ qsL, q ≤ 3) ∧ q_ext_k ≤ 4 ∧
      (dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 1)) (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 2)) = 1 → q_ext_k ≤ 3) ∧ qR1_ext ≤ 4 ∧
      qsR.length + k + 5 = intLen C (cycShift (numIntervals_pos C) r0 t) ∧ (∀ q ∈ qsR, q ≤ 3) ∧
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F') ∧
      SoundJuncPool (.std F')
        (.std (poolExtractRunToFrontier M_ge_2 false false (false && decide (qsR.length = 0))
          false st3 false 0
          (poolV10Cols false qsR
            (poolM5iCorner L4_ge_2 adj_L adj_R has_L1 qsL q_ext_k qR1_ext
              (poolInitRunFromFrontier tL_in tL_in has_L1 q1
                (poolPrepNonM1 tL_in true (t == 0) em_in P)))))) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') :=
  m5i_winInv2_step_std_std hg hcf ht hnm1 hcov hP hinv hem2 (mkM5iCornerGeom_of_monotone hg hcf ht
    hnm1 hs hfar) (fun h1 h2 => hq12_of_rhombusFree12 C _ (hg.hT_bound t ht hnm1) (le_trans (by
    omega : 3 ≤ k + 5) hs.hkD) (hrh h1 h2)) L4_ge_2 M_ge_2 st3

/-- **`m5i` executor `std → .m1In` from the local corner shape**
(`m5i_winInv2_step_std_m1In` with every monotone-CW separation of `M5iCornerGeom` discharged and `hq12`
reduced to `RhombusFree12`; remaining corner input: `hu5_far`). -/
theorem m5i_winInv2_step_std_m1In_of_monotone {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht1 : t + 1 < rule.nodes.length)
    (hm1_next : (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true)
    {Fs : Frontier M} {P : List DP13} {tL_in : Bool} {em_in : Nat}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in (.std Fs))
    (hP : SoundPool13 Fs P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.std Fs))
    {k : ℕ} {u5 : Plane} {adj_L adj_R : Bool}
    (hs : M5iCornerShape C (cycShift (numIntervals_pos C) r0 t) k u5 adj_L adj_R)
    (hfar : ∀ F : RunFrontier M,
      CleanV10Inv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) (k + 1) F →
      u5 ∉ F.proc ∧ ∀ x ∈ F.proc, dist x u5 ≠ 1)
    (hrh : em_in = 1 → t ≠ 0 → RhombusFree12 C (cycShift (numIntervals_pos C) r0 t))
    (L4_ge_2 M_ge_2 : Bool) :
    ∃ (has_L1 : Bool) (q1 : ℕ) (qsL : List ℕ) (q_ext_k qR1_ext : ℕ) (qsR : List ℕ)
      (Fmi' : M1InFrontier M),
      (has_L1 = true → em_in = 1 ∧ t ≠ 0) ∧ q1 ≤ 3 ∧
      qsL.length = k ∧ (∀ q ∈ qsL, q ≤ 3) ∧ q_ext_k ≤ 4 ∧
      (dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 1)) (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 2)) = 1 → q_ext_k ≤ 3) ∧ qR1_ext ≤ 4 ∧
      qsR.length + k + 5 = intLen C (cycShift (numIntervals_pos C) r0 t) ∧ (∀ q ∈ qsR, q ≤ 3) ∧
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In Fmi') ∧
      SoundJuncPool (.m1In Fmi')
        (.std (poolExtractRunToM1In M_ge_2 false false (false && decide (qsR.length = 0))
          false true
          (poolV10Cols false qsR
            (poolM5iCorner L4_ge_2 adj_L adj_R has_L1 qsL q_ext_k qR1_ext
              (poolInitRunFromFrontier tL_in tL_in has_L1 q1
                (poolPrepNonM1 tL_in true (t == 0) em_in P)))))) ∧
      WinInv2 C nodeGeom r0 rule 2 (t + 1) (.m1In Fmi') :=
  m5i_winInv2_step_std_m1In hg hcf ht hnm1 ht1 hm1_next hcov hP hinv (mkM5iCornerGeom_of_monotone
    hg hcf ht hnm1 hs hfar) (fun h1 h2 => hq12_of_rhombusFree12 C _ (hg.hT_bound t ht hnm1)
    (le_trans (by omega : 3 ≤ k + 5) hs.hkD) (hrh h1 h2)) L4_ge_2 M_ge_2

/-- **`m5i` executor `m1 → .std` from the local corner shape**
(`m5i_winInv2_step_m1_std` with every monotone-CW separation of `M5iCornerGeom` discharged; remaining corner input: `hu5_far`). -/
theorem m5i_winInv2_step_m1_std_of_monotone {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {Fm : M1OutFrontier M} {P : List DP14} {em_in : Nat}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.m1 Fm))
    {em_out : Nat} (hem2 : em_out ≠ 2)
    {k : ℕ} {u5 : Plane} {adj_L adj_R : Bool}
    (hs : M5iCornerShape C (cycShift (numIntervals_pos C) r0 t) k u5 adj_L adj_R)
    (hfar : ∀ F : RunFrontier M,
      CleanV10Inv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) (k + 1) F →
      u5 ∉ F.proc ∧ ∀ x ∈ F.proc, dist x u5 ≠ 1)
    (in_m1_sel st1_is_2 : Bool) (qb_ext : ℕ)
    (hqb : in_m1_sel = true →
      (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) \ {ivP C (cycShift (numIntervals_pos C) r0 t) 0, ivP C (cycShift (numIntervals_pos C) r0 t) 1, ivQ C (cycShift (numIntervals_pos C) r0 t) 1}).card ≤ qb_ext)
    (L4_ge_2 M_ge_2 st3 : Bool) :
    ∃ (q1 : ℕ) (qsL : List ℕ) (q_ext_k qR1_ext : ℕ) (qsR : List ℕ) (F' : Frontier M),
      q1 ≤ 3 ∧
      qsL.length = k ∧ (∀ q ∈ qsL, q ≤ 3) ∧ q_ext_k ≤ 4 ∧
      (dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 1)) (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 2)) = 1 → q_ext_k ≤ 3) ∧ qR1_ext ≤ 4 ∧
      qsR.length + k + 5 = intLen C (cycShift (numIntervals_pos C) r0 t) ∧ (∀ q ∈ qsR, q ≤ 3) ∧
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F') ∧
      SoundJuncPool (.std F')
        (.std (poolExtractRunToFrontier M_ge_2 false false (false && decide (qsR.length = 0))
          false st3 false 0
          (poolV10Cols false qsR
            (poolM5iCorner L4_ge_2 adj_L adj_R false qsL q_ext_k qR1_ext
              (poolInitRunFromM1 in_m1_sel false st1_is_2 q1 qb_ext P))))) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') :=
  m5i_winInv2_step_m1_std hg hcf ht hnm1 hcov hP hinv hem2 (mkM5iCornerGeom_of_monotone hg hcf ht
    hnm1 hs hfar) in_m1_sel st1_is_2 qb_ext hqb L4_ge_2 M_ge_2 st3

/-- **`m5i` executor `m1 → .m1In` from the local corner shape**
(`m5i_winInv2_step_m1_m1In` with every monotone-CW separation of `M5iCornerGeom` discharged; remaining corner input: `hu5_far`). -/
theorem m5i_winInv2_step_m1_m1In_of_monotone {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht1 : t + 1 < rule.nodes.length)
    (hm1_next : (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true)
    {Fm : M1OutFrontier M} {P : List DP14} {em_in : Nat}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.m1 Fm))
    {k : ℕ} {u5 : Plane} {adj_L adj_R : Bool}
    (hs : M5iCornerShape C (cycShift (numIntervals_pos C) r0 t) k u5 adj_L adj_R)
    (hfar : ∀ F : RunFrontier M,
      CleanV10Inv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) (k + 1) F →
      u5 ∉ F.proc ∧ ∀ x ∈ F.proc, dist x u5 ≠ 1)
    (in_m1_sel st1_is_2 : Bool) (qb_ext : ℕ)
    (hqb : in_m1_sel = true →
      (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) \ {ivP C (cycShift (numIntervals_pos C) r0 t) 0, ivP C (cycShift (numIntervals_pos C) r0 t) 1, ivQ C (cycShift (numIntervals_pos C) r0 t) 1}).card ≤ qb_ext)
    (L4_ge_2 M_ge_2 : Bool) :
    ∃ (q1 : ℕ) (qsL : List ℕ) (q_ext_k qR1_ext : ℕ) (qsR : List ℕ) (Fmi' : M1InFrontier M),
      q1 ≤ 3 ∧
      qsL.length = k ∧ (∀ q ∈ qsL, q ≤ 3) ∧ q_ext_k ≤ 4 ∧
      (dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 1)) (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 2)) = 1 → q_ext_k ≤ 3) ∧ qR1_ext ≤ 4 ∧
      qsR.length + k + 5 = intLen C (cycShift (numIntervals_pos C) r0 t) ∧ (∀ q ∈ qsR, q ≤ 3) ∧
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In Fmi') ∧
      SoundJuncPool (.m1In Fmi')
        (.std (poolExtractRunToM1In M_ge_2 false false (false && decide (qsR.length = 0))
          false true
          (poolV10Cols false qsR
            (poolM5iCorner L4_ge_2 adj_L adj_R false qsL q_ext_k qR1_ext
              (poolInitRunFromM1 in_m1_sel false st1_is_2 q1 qb_ext P))))) ∧
      WinInv2 C nodeGeom r0 rule 2 (t + 1) (.m1In Fmi') :=
  m5i_winInv2_step_m1_m1In hg hcf ht hnm1 ht1 hm1_next hcov hP hinv (mkM5iCornerGeom_of_monotone
    hg hcf ht hnm1 hs hfar) in_m1_sel st1_is_2 qb_ext hqb L4_ge_2 M_ge_2

/-- **`mnti` executor `std → .std` from the local corner shape**
(`mnti_winInv2_step_std_std` with ALL separation fields of `MntiCornerGeom`, including `hphantom`,
discharged and `hq12` reduced to `RhombusFree12`). -/
theorem mnti_winInv2_step_std_std_of_monotone {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {Fs : Frontier M} {P : List DP13} {tL_in : Bool} {em_in : Nat}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in (.std Fs))
    (hP : SoundPool13 Fs P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.std Fs))
    {em_out : Nat} (hem2 : em_out ≠ 2)
    {k : ℕ} {wA wB : Plane} {aqL aw aqR : Bool}
    (hs : MntiCornerShape C (cycShift (numIntervals_pos C) r0 t) k wA wB aqL aw aqR)
    (hrh : em_in = 1 → t ≠ 0 → RhombusFree12 C (cycShift (numIntervals_pos C) r0 t))
    (L4_ge_2 M_ge_2 st3 : Bool) :
    ∃ (has_L1 : Bool) (q1 : ℕ) (qsL : List ℕ) (q_ext_k ext_wa ext_wb qR1_ext : ℕ)
      (qsR : List ℕ) (F' : Frontier M),
      (has_L1 = true → em_in = 1 ∧ t ≠ 0) ∧ q1 ≤ 3 ∧
      qsL.length = k ∧ (∀ q ∈ qsL, q ≤ 3) ∧ q_ext_k ≤ 4 ∧
      (dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 1)) (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 2)) = 1 → q_ext_k ≤ 3) ∧
      ext_wa + 1 + (if aqL then 1 else 0) + (if aw then 1 else 0) ≤ 5 ∧
      ext_wb + 1 + (if aw then 1 else 0) + (if aqR then 1 else 0) ≤ 5 ∧
      qR1_ext ≤ 4 ∧
      qsR.length + k + 6 = intLen C (cycShift (numIntervals_pos C) r0 t) ∧ (∀ q ∈ qsR, q ≤ 3) ∧
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F') ∧
      SoundJuncPool (.std F')
        (.std (poolExtractRunToFrontier M_ge_2 false false (false && decide (qsR.length = 0))
          false st3 false 0
          (poolV10Cols false qsR
            (poolMntiCorner L4_ge_2 aqL aw aqR has_L1 qsL q_ext_k ext_wa ext_wb qR1_ext
              (poolInitRunFromFrontier tL_in tL_in has_L1 q1
                (poolPrepNonM1 tL_in true (t == 0) em_in P)))))) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') :=
  mnti_winInv2_step_std_std hg hcf ht hnm1 hcov hP hinv hem2 (mkMntiCornerGeom_of_monotone hg hcf
    ht hnm1 hs) (fun h1 h2 => hq12_of_rhombusFree12 C _ (hg.hT_bound t ht hnm1) (le_trans (by
    omega : 3 ≤ k + 6) hs.hkD) (hrh h1 h2)) L4_ge_2 M_ge_2 st3

/-- **`mnti` executor `std → .m1In` from the local corner shape**
(`mnti_winInv2_step_std_m1In` with ALL separation fields of `MntiCornerGeom`, including `hphantom`,
discharged and `hq12` reduced to `RhombusFree12`). -/
theorem mnti_winInv2_step_std_m1In_of_monotone {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht1 : t + 1 < rule.nodes.length)
    (hm1_next : (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true)
    {Fs : Frontier M} {P : List DP13} {tL_in : Bool} {em_in : Nat}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in (.std Fs))
    (hP : SoundPool13 Fs P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.std Fs))
    {k : ℕ} {wA wB : Plane} {aqL aw aqR : Bool}
    (hs : MntiCornerShape C (cycShift (numIntervals_pos C) r0 t) k wA wB aqL aw aqR)
    (hrh : em_in = 1 → t ≠ 0 → RhombusFree12 C (cycShift (numIntervals_pos C) r0 t))
    (L4_ge_2 M_ge_2 : Bool) :
    ∃ (has_L1 : Bool) (q1 : ℕ) (qsL : List ℕ) (q_ext_k ext_wa ext_wb qR1_ext : ℕ)
      (qsR : List ℕ) (F' : M1InFrontier M),
      (has_L1 = true → em_in = 1 ∧ t ≠ 0) ∧ q1 ≤ 3 ∧
      qsL.length = k ∧ (∀ q ∈ qsL, q ≤ 3) ∧ q_ext_k ≤ 4 ∧
      (dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 1)) (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 2)) = 1 → q_ext_k ≤ 3) ∧
      ext_wa + 1 + (if aqL then 1 else 0) + (if aw then 1 else 0) ≤ 5 ∧
      ext_wb + 1 + (if aw then 1 else 0) + (if aqR then 1 else 0) ≤ 5 ∧
      qR1_ext ≤ 4 ∧
      qsR.length + k + 6 = intLen C (cycShift (numIntervals_pos C) r0 t) ∧ (∀ q ∈ qsR, q ≤ 3) ∧
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In F') ∧
      SoundJuncPool (.m1In F')
        (.std (poolExtractRunToM1In M_ge_2 false false (false && decide (qsR.length = 0))
          false true
          (poolV10Cols false qsR
            (poolMntiCorner L4_ge_2 aqL aw aqR has_L1 qsL q_ext_k ext_wa ext_wb qR1_ext
              (poolInitRunFromFrontier tL_in tL_in has_L1 q1
                (poolPrepNonM1 tL_in true (t == 0) em_in P)))))) ∧
      WinInv2 C nodeGeom r0 rule 2 (t + 1) (.m1In F') :=
  mnti_winInv2_step_std_m1In hg hcf ht hnm1 ht1 hm1_next hcov hP hinv
    (mkMntiCornerGeom_of_monotone hg hcf ht hnm1 hs) (fun h1 h2 => hq12_of_rhombusFree12 C _
    (hg.hT_bound t ht hnm1) (le_trans (by omega : 3 ≤ k + 6) hs.hkD) (hrh h1 h2)) L4_ge_2 M_ge_2

/-- **`mnti` executor `m1 → .std` from the local corner shape**
(`mnti_winInv2_step_m1_std` with ALL separation fields of `MntiCornerGeom`, including `hphantom`,
discharged). -/
theorem mnti_winInv2_step_m1_std_of_monotone {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {Fm : M1OutFrontier M} {P : List DP14} {em_in : Nat}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.m1 Fm))
    {em_out : Nat} (hem2 : em_out ≠ 2)
    {k : ℕ} {wA wB : Plane} {aqL aw aqR : Bool}
    (hs : MntiCornerShape C (cycShift (numIntervals_pos C) r0 t) k wA wB aqL aw aqR)
    (in_m1_sel st1_is_2 : Bool) (qb_ext : ℕ)
    (hqb : in_m1_sel = true →
      (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) \
        {ivP C (cycShift (numIntervals_pos C) r0 t) 0, ivP C (cycShift (numIntervals_pos C) r0 t) 1, ivQ C (cycShift (numIntervals_pos C) r0 t) 1}).card ≤ qb_ext)
    (L4_ge_2 M_ge_2 st3 : Bool) :
    ∃ (q1 : ℕ) (qsL : List ℕ) (q_ext_k ext_wa ext_wb qR1_ext : ℕ) (qsR : List ℕ)
      (F' : Frontier M),
      q1 ≤ 3 ∧
      qsL.length = k ∧ (∀ q ∈ qsL, q ≤ 3) ∧ q_ext_k ≤ 4 ∧
      (dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 1)) (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 2)) = 1 → q_ext_k ≤ 3) ∧
      ext_wa + 1 + (if aqL then 1 else 0) + (if aw then 1 else 0) ≤ 5 ∧
      ext_wb + 1 + (if aw then 1 else 0) + (if aqR then 1 else 0) ≤ 5 ∧
      qR1_ext ≤ 4 ∧
      qsR.length + k + 6 = intLen C (cycShift (numIntervals_pos C) r0 t) ∧ (∀ q ∈ qsR, q ≤ 3) ∧
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F') ∧
      SoundJuncPool (.std F')
        (.std (poolExtractRunToFrontier M_ge_2 false false (false && decide (qsR.length = 0))
          false st3 false 0
          (poolV10Cols false qsR
            (poolMntiCorner L4_ge_2 aqL aw aqR false qsL q_ext_k ext_wa ext_wb qR1_ext
              (poolInitRunFromM1 in_m1_sel false st1_is_2 q1 qb_ext P))))) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') :=
  mnti_winInv2_step_m1_std hg hcf ht hnm1 hcov hP hinv hem2 (mkMntiCornerGeom_of_monotone hg hcf
    ht hnm1 hs) in_m1_sel st1_is_2 qb_ext hqb L4_ge_2 M_ge_2 st3

/-- **`mnti` executor `m1 → .m1In` from the local corner shape**
(`mnti_winInv2_step_m1_m1In` with ALL separation fields of `MntiCornerGeom`, including `hphantom`,
discharged). -/
theorem mnti_winInv2_step_m1_m1In_of_monotone {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht1 : t + 1 < rule.nodes.length)
    (hm1_next : (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true)
    {Fm : M1OutFrontier M} {P : List DP14} {em_in : Nat}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.m1 Fm))
    {k : ℕ} {wA wB : Plane} {aqL aw aqR : Bool}
    (hs : MntiCornerShape C (cycShift (numIntervals_pos C) r0 t) k wA wB aqL aw aqR)
    (in_m1_sel st1_is_2 : Bool) (qb_ext : ℕ)
    (hqb : in_m1_sel = true →
      (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) \
        {ivP C (cycShift (numIntervals_pos C) r0 t) 0, ivP C (cycShift (numIntervals_pos C) r0 t) 1, ivQ C (cycShift (numIntervals_pos C) r0 t) 1}).card ≤ qb_ext)
    (L4_ge_2 M_ge_2 : Bool) :
    ∃ (q1 : ℕ) (qsL : List ℕ) (q_ext_k ext_wa ext_wb qR1_ext : ℕ) (qsR : List ℕ)
      (F' : M1InFrontier M),
      q1 ≤ 3 ∧
      qsL.length = k ∧ (∀ q ∈ qsL, q ≤ 3) ∧ q_ext_k ≤ 4 ∧
      (dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 1)) (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 2)) = 1 → q_ext_k ≤ 3) ∧
      ext_wa + 1 + (if aqL then 1 else 0) + (if aw then 1 else 0) ≤ 5 ∧
      ext_wb + 1 + (if aw then 1 else 0) + (if aqR then 1 else 0) ≤ 5 ∧
      qR1_ext ≤ 4 ∧
      qsR.length + k + 6 = intLen C (cycShift (numIntervals_pos C) r0 t) ∧ (∀ q ∈ qsR, q ≤ 3) ∧
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In F') ∧
      SoundJuncPool (.m1In F')
        (.std (poolExtractRunToM1In M_ge_2 false false (false && decide (qsR.length = 0))
          false true
          (poolV10Cols false qsR
            (poolMntiCorner L4_ge_2 aqL aw aqR false qsL q_ext_k ext_wa ext_wb qR1_ext
              (poolInitRunFromM1 in_m1_sel false st1_is_2 q1 qb_ext P))))) ∧
      WinInv2 C nodeGeom r0 rule 2 (t + 1) (.m1In F') :=
  mnti_winInv2_step_m1_m1In hg hcf ht hnm1 ht1 hm1_next hcov hP hinv (mkMntiCornerGeom_of_monotone
    hg hcf ht hnm1 hs) in_m1_sel st1_is_2 qb_ext hqb L4_ge_2 M_ge_2

/-- **`cleanV10_firstCol_std` with `hq12` reduced to `RhombusFree12`.** -/
theorem cleanV10_firstCol_std_of_rhombusFree {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {Fs : Frontier M} {P : List DP13} {tL_in : Bool} {em_in : Nat}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in (.std Fs))
    (hP : SoundPool13 Fs P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.std Fs))
    (hD : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card = 4)
    (hdeg2 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 2)).card = 4)
    (htri : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (hrh : em_in = 1 → t ≠ 0 → RhombusFree12 C (cycShift (numIntervals_pos C) r0 t)) :
    ∃ (has_L1 : Bool) (q1 : ℕ) (F1 : RunFrontier M),
      (has_L1 = true → em_in = 1 ∧ t ≠ 0) ∧ q1 ≤ 3 ∧ F1.rCur.isSome = has_L1 ∧
      CleanV10Inv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 1 F1 ∧
      SoundPool10 F1 (poolInitRunFromFrontier tL_in tL_in has_L1 q1
        (poolPrepNonM1 tL_in true (t == 0) em_in P)) :=
  cleanV10_firstCol_std hg hcf ht hnm1 hcov hP hinv hD hdeg1 hdeg2 htri (fun h1 h2 =>
    hq12_of_rhombusFree12 C _ (hg.hT_bound t ht hnm1) hD (hrh h1 h2))

/-- **`cleanV10_winInv2_step_std_std` with `hq12` reduced to `RhombusFree12`.** -/
theorem cleanV10_winInv2_step_std_std_of_rhombusFree {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {Fs : Frontier M} {P : List DP13} {tL_in : Bool} {em_in : Nat}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in (.std Fs))
    (hP : SoundPool13 Fs P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.std Fs))
    {em_out : Nat} (hem2 : em_out ≠ 2)
    (hD : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg : ∀ j, 1 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) → (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4)
    (htri : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (hrh : em_in = 1 → t ≠ 0 → RhombusFree12 C (cycShift (numIntervals_pos C) r0 t))
    (M_ge_2 st3 : Bool) {P_out : List DP13}
    (hsweep : CleanSweepOK (intLen C (cycShift (numIntervals_pos C) r0 t)) (decide (em_in = 1) && !(t == 0))
      (fun l q1 => poolInitRunFromFrontier tL_in tL_in l q1
        (poolPrepNonM1 tL_in true (t == 0) em_in P))
      (fun lM Q => poolExtractRunToFrontier M_ge_2 false false lM false st3 false 0 Q) P_out) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F') ∧
      SoundJuncPool (.std F') (.std P_out) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') :=
  cleanV10_winInv2_step_std_std hg hcf ht hnm1 hcov hP hinv hem2 hD hdeg htri (fun h1 h2 =>
    hq12_of_rhombusFree12 C _ (hg.hT_bound t ht hnm1) hD (hrh h1 h2)) M_ge_2 st3 hsweep

/-- **`cleanV10_winInv2_step_std_m1In` with `hq12` reduced to `RhombusFree12`.** -/
theorem cleanV10_winInv2_step_std_m1In_of_rhombusFree {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht1 : t + 1 < rule.nodes.length)
    (hm1_next : (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true)
    {Fs : Frontier M} {P : List DP13} {tL_in : Bool} {em_in : Nat}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in (.std Fs))
    (hP : SoundPool13 Fs P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.std Fs))
    (hD : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg : ∀ j, 1 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) → (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4)
    (htri : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (hrh : em_in = 1 → t ≠ 0 → RhombusFree12 C (cycShift (numIntervals_pos C) r0 t))
    (M_ge_2 : Bool) {P_out : List DP13}
    (hsweep : CleanSweepOK (intLen C (cycShift (numIntervals_pos C) r0 t)) (decide (em_in = 1) && !(t == 0))
      (fun l q1 => poolInitRunFromFrontier tL_in tL_in l q1
        (poolPrepNonM1 tL_in true (t == 0) em_in P))
      (fun lM Q => poolExtractRunToM1In M_ge_2 false false lM false true Q) P_out) :
    ∃ Fmi' : M1InFrontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In Fmi') ∧
      SoundJuncPool (.m1In Fmi') (.std P_out) ∧
      WinInv2 C nodeGeom r0 rule 2 (t + 1) (.m1In Fmi') :=
  cleanV10_winInv2_step_std_m1In hg hcf ht hnm1 ht1 hm1_next hcov hP hinv hD hdeg htri (fun h1 h2
    => hq12_of_rhombusFree12 C _ (hg.hT_bound t ht hnm1) hD (hrh h1 h2)) M_ge_2 hsweep

/-- **`cleanV10_strip_winInv2_step` with `hq12` reduced to `RhombusFree12`** (`D ≥ 2`; for `D = 2`
no `hq12` is needed at all). -/
theorem cleanV10_strip_winInv2_step_of_rhombusFree {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {Fs : Frontier M} {P : List DP13} {tL_in : Bool} {em_in : Nat}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in (.std Fs))
    (hP : SoundPool13 Fs P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.std Fs))
    {em_out : Nat} (hem2 : em_out ≠ 2)
    (hD : 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg : ∀ j, 1 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) → (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4)
    (htri : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (hrh : em_in = 1 → t ≠ 0 → RhombusFree12 C (cycShift (numIntervals_pos C) r0 t))
    (M_ge_2 st3 : Bool) {P_out : List DP13}
    (hsweep : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) →
      CleanSweepOK (intLen C (cycShift (numIntervals_pos C) r0 t)) (decide (em_in = 1) && !(t == 0))
        (fun l q1 => poolInitRunFromFrontier tL_in tL_in l q1
          (poolPrepNonM1 tL_in true (t == 0) em_in P))
        (fun lM Q => poolExtractRunToFrontier M_ge_2 false false lM false st3 false 0 Q) P_out)
    (hD2 : intLen C (cycShift (numIntervals_pos C) r0 t) = 2 →
      DPEval.poolLeBool DP13.leBool P_out (poolCleanD2 tL_in (t == 0) em_in P) = true) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F') ∧
      SoundJuncPool (.std F') (.std P_out) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') := by
  by_cases h3 : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t)
  · exact cleanV10_winInv2_step_std_std_of_rhombusFree hg hcf ht hnm1 hcov hP hinv hem2 h3 hdeg
      htri hrh M_ge_2 st3 (hsweep h3)
  · have h2 : intLen C (cycShift (numIntervals_pos C) r0 t) = 2 := by omega
    obtain ⟨F', hJ, hPool, hW⟩ :=
      cleanV10_D2_winInv2_step hg hcf ht hnm1 hcov hP hinv hem2 h2
        (hdeg 1 le_rfl (by omega)) htri
    exact ⟨F', hJ, DPEval.SoundPool13.of_poolLeBool (hD2 h2) hPool, hW⟩

/-! ## Axiom audit -/

#print axioms one_lt_dist_of_dot_nonpos
#print axioms corner_nb_p_right
#print axioms corner_nb_q_right
#print axioms corner_nb_q_left
#print axioms corner_nb_sector
#print axioms unit_common_nb_eq_or_rhombus
#print axioms ivQ_succ_dist_ge_one
#print axioms rhombusFree12_of_not_mem
#print axioms hq12_of_rhombusFree12
#print axioms rhombusFree12_of_hq12
#print axioms phantom_apex_sep
#print axioms junction_turn_bounds
#print axioms interval_phantom_apex_sep
#print axioms deep_cleanWx_sep
#print axioms M5iCornerShape.mem_X
#print axioms M5iCornerShape.sector
#print axioms m5i_hqq
#print axioms m5i_hu5_not_pR
#print axioms m5i_hu5_not_pL
#print axioms m5i_hu5_pR
#print axioms m5i_hu5_qR
#print axioms m5i_hu5_qL
#print axioms m5i_hu5_Wx
#print axioms mkM5iCornerGeom_of_monotone
#print axioms M5iCornerGeom.shape
#print axioms MntiCornerShape.memA
#print axioms MntiCornerShape.memB
#print axioms MntiCornerShape.bdIntA
#print axioms MntiCornerShape.bdIntB
#print axioms MntiCornerShape.sectorA
#print axioms MntiCornerShape.sectorB
#print axioms MntiCornerShape.memA_X
#print axioms MntiCornerShape.memB_X
#print axioms mnti_hwA_pR
#print axioms mnti_hwA_qR
#print axioms mnti_hwA_qL
#print axioms mnti_hwB_pR
#print axioms mnti_hwB_qR
#print axioms mnti_hwB_qL
#print axioms mnti_hphantom
#print axioms mkMntiCornerGeom_of_monotone
#print axioms MntiCornerGeom.shape
#print axioms L1TauAt.h3OneTwoTauL
#print axioms R1TauAt.h3OneTwoTauR
#print axioms H3OneTwoTauL.inner_half
#print axioms H3OneTwoTauL.inner_nonneg
#print axioms H3OneTwoTauL.five_le_intLen
#print axioms H3OneTwoTauL.concCredit
#print axioms H3OneTwoTauR.inner_half
#print axioms H3OneTwoTauR.inner_nonneg
#print axioms H3OneTwoTauR.concCredit
#print axioms free_l2tau_of_h3
#print axioms r2tau_free_of_h3
#print axioms free_l2tau_of_flanks
#print axioms r2tau_free_of_flanks
#print axioms concCredit_h3_12tau_of_col3
#print axioms zoneCert_h3_12tau_of_col3
#print axioms m5i_winInv2_step_std_std_of_monotone
#print axioms m5i_winInv2_step_std_m1In_of_monotone
#print axioms m5i_winInv2_step_m1_std_of_monotone
#print axioms m5i_winInv2_step_m1_m1In_of_monotone
#print axioms mnti_winInv2_step_std_std_of_monotone
#print axioms mnti_winInv2_step_std_m1In_of_monotone
#print axioms mnti_winInv2_step_m1_std_of_monotone
#print axioms mnti_winInv2_step_m1_m1In_of_monotone
#print axioms cleanV10_firstCol_std_of_rhombusFree
#print axioms cleanV10_winInv2_step_std_std_of_rhombusFree
#print axioms cleanV10_winInv2_step_std_m1In_of_rhombusFree
#print axioms cleanV10_strip_winInv2_step_of_rhombusFree

end Erdos1066.Lower19_72.OuterGeomDischarge
