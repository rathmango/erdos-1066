module

public import Erdos1066.Lower19_72_OuterCornerGeo

@[expose] public section

/-!
# Outer-Boundary Continuous Turning-Sum Chord Exclusion, Piecewise Cone Projection, & Local Separation (`19 / 72`)

Zero-`sorry`, zero-`native_decide` geometric chord-exclusion bridge connecting `OuterBoundary M.X`
directly to:
1. **Strict Continuous Turning-Sum Chord Exclusion (`outer_cyclic_chord_turn_gt`):**
   Lifts `Lower5_19.OuterFace.splitPoly_exists` + `polygon_angle_sum_dichotomy` to prove the exact
   continuous turning-sum bound `2π/3 < ∑_{j ∈ Ioo 0 L} (π - polyAngle (shiftVert C a j))` for ANY
   unit chord `[v a, v (shiftVert C a L)]` (`2 ≤ L ≤ n - 2`) on a minimum-degree-3 outer boundary!
2. **Monotone-Cone & Piecewise Interval Cone-Projection Ball Separation:**
   - `outer_walk_monotone_cone_ball_dist_ne_one` (uniform cone width `< π`),
   - `outer_walk_piecewise_cone_ball_dist_ne_one` (exact Lean 4 counterpart of `cone_projection_certified`
     for multi-interval windows with per-block angle bounds `[eLo t, eHi t]` and global bisector `φ`).
3. **Exact Local Clean-Run Non-Adjacency & Full Neighbor Exhaustion (`deg = 4, 5`):**
   - `clean_step_dist_pPrev_qCur_ge_sqrt3`, `clean_step_dist_qPrev_pNext_ge_sqrt3`,
     `clean_step_dist_qPrev_qCur_gt_one_of_pos`,
   - `deg4_tri_tri_unitNbs` & `deg5_tri_tri_exists_unique_u5`.
-/

namespace Erdos1066.Lower19_72.OuterChordBridge

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.GeomBook
open Erdos1066.Lower19_72.ConeChord
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.OuterDecomp
open Erdos1066.Lower19_72.OuterChord
open Erdos1066.Lower19_72.OuterStripGeo
open Erdos1066.Lower19_72.OuterColGeo
open Erdos1066.Lower19_72.OuterCornerGeo

private lemma penny_openSeg_disjoint_poly_local {X : Finset Plane}
    (hX : (X : Set Plane).Pairwise (fun a b => 1 ≤ dist a b))
    (P : SimplePoly)
    (hP_mem : ∀ i : Fin P.verts.length, P.v i ∈ X)
    (hP_edge : ∀ i : Fin P.verts.length, dist (P.v i) (P.v (P.next i)) = 1)
    {x y : Plane} (hxX : x ∈ X) (hyX : y ∈ X) (hxy : dist x y = 1)
    (hnot_edge : ∀ i : Fin P.verts.length, ¬ ({x, y} = ({P.v i, P.v (P.next i)} : Set Plane))) :
    Disjoint (openSeg x y) P.boundary := by
  have hxy_ne : x ≠ y := fun h => by rw [h, dist_self] at hxy; norm_num at hxy
  rw [Set.disjoint_left]
  intro z hz_open hbd
  obtain ⟨i, hz_ei⟩ := Set.mem_iUnion.mp hbd
  have hz_cl : z ∈ closedSeg x y :=
    mem_closedSeg_iff_endpoints_or_openSeg.mpr (Or.inr (Or.inr hz_open))
  have hz_ne_x : z ≠ x := by
    intro hzx; rcases hz_open with ⟨r, hr0, hr1, hr_eq⟩
    rw [hzx] at hr_eq
    apply hxy_ne; ext c; have := congrArg (fun p : Plane => p c) hr_eq
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
    have : r * (y c - x c) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h <;> linarith
  have hz_ne_y : z ≠ y := by
    intro hzy; rcases hz_open with ⟨r, hr0, hr1, hr_eq⟩
    rw [hzy] at hr_eq
    apply hxy_ne; ext c; have := congrArg (fun p : Plane => p c) hr_eq
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
    have : (1 - r) * (y c - x c) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h <;> linarith
  have huX : P.v i ∈ X := hP_mem i
  have hvX : P.v (P.next i) ∈ X := hP_mem (P.next i)
  have huv : dist (P.v i) (P.v (P.next i)) = 1 := hP_edge i
  by_cases hxu : x = P.v i
  · have hyv : y ≠ P.v (P.next i) := fun h => hnot_edge i (by rw [hxu, h])
    have hinter := penny_edges_share_endpoint (by rw [hxu] at hxy; exact hxy) huv hyv
    have hmem : z ∈ closedSeg (P.v i) y ∩ closedSeg (P.v i) (P.v (P.next i)) :=
      ⟨by rwa [← hxu], hz_ei⟩
    rw [hinter, Set.mem_singleton_iff] at hmem; exact hz_ne_x (hmem.trans hxu.symm)
  · by_cases hxv : x = P.v (P.next i)
    · have hyu : y ≠ P.v i := fun h => hnot_edge i (by rw [hxv, h, Set.pair_comm])
      have hinter := penny_edges_share_endpoint (by rw [hxv] at hxy; exact hxy)
        (by rwa [dist_comm]) hyu
      have hz_ei' : z ∈ closedSeg (P.v (P.next i)) (P.v i) := by rwa [closedSeg_symm]
      have hmem : z ∈ closedSeg (P.v (P.next i)) y ∩ closedSeg (P.v (P.next i)) (P.v i) :=
        ⟨by rwa [← hxv], hz_ei'⟩
      rw [hinter, Set.mem_singleton_iff] at hmem; exact hz_ne_x (hmem.trans hxv.symm)
    · by_cases hyu : y = P.v i
      · have hinter := penny_edges_share_endpoint (by rw [dist_comm, hyu] at hxy; exact hxy)
          huv hxv
        have hz_cl' : z ∈ closedSeg (P.v i) x := by rw [← hyu, closedSeg_symm]; exact hz_cl
        have hmem : z ∈ closedSeg (P.v i) x ∩ closedSeg (P.v i) (P.v (P.next i)) :=
          ⟨hz_cl', hz_ei⟩
        rw [hinter, Set.mem_singleton_iff] at hmem; exact hz_ne_y (hmem.trans hyu.symm)
      · by_cases hyv : y = P.v (P.next i)
        · have hinter := penny_edges_share_endpoint (by rw [dist_comm, hyv] at hxy; exact hxy)
            (by rwa [dist_comm]) hxu
          have hz_cl' : z ∈ closedSeg (P.v (P.next i)) x := by rw [← hyv, closedSeg_symm]; exact hz_cl
          have hz_ei' : z ∈ closedSeg (P.v (P.next i)) (P.v i) := by rwa [closedSeg_symm]
          have hmem : z ∈ closedSeg (P.v (P.next i)) x ∩ closedSeg (P.v (P.next i)) (P.v i) :=
            ⟨hz_cl', hz_ei'⟩
          rw [hinter, Set.mem_singleton_iff] at hmem; exact hz_ne_y (hmem.trans hyv.symm)
        · exact Set.disjoint_left.mp (penny_edges_disjoint_aux hxy huv
            (hX hxX huX hxu) (hX hxX hvX hxv) (hX hyX huX hyu) (hX hyX hvX hyv)
            hxu hxv hyu hyv) hz_cl hz_ei

/-! ## Section 1: Exact `qInt` Uniqueness from `ccwAngle = π / 3` -/

lemma eq_qInt_of_ccwAngle_pi_div_three_left {a b c : Plane}
    (hab : dist a b = 1) (hac : dist a c = 1)
    (hang : ccwAngle (dirVec a b) (dirVec a c) = Real.pi / 3) :
    c = qInt a b := by
  have hqd := qInt_dists hab
  have hne_ab : a ≠ b := fun h => by rw [h, dist_self] at hab; norm_num at hab
  have hne_ac : a ≠ c := fun h => by rw [h, dist_self] at hac; norm_num at hac
  have hne_aq : a ≠ qInt a b := by
    have h1 := hqd.1; intro h; rw [← h, dist_self] at h1; norm_num at h1
  have hdir_eq : dirVec a c = dirVec a (qInt a b) :=
    unit_eq_of_ccwAngle_eq (dirVec_unit hne_ab) (dirVec_unit hne_ac) (dirVec_unit hne_aq)
      (hang.trans (ccwAngle_qInt_left hab).symm)
  rw [dirVec_of_dist_one hac, dirVec_of_dist_one hqd.1] at hdir_eq
  ext k
  have hk := congrArg (fun p : Plane => p k) hdir_eq
  simp only [PiLp.sub_apply] at hk
  linarith

lemma eq_qInt_of_ccwAngle_pi_div_three_right {a b c : Plane}
    (hab : dist a b = 1) (hbc : dist b c = 1)
    (hang : ccwAngle (dirVec b c) (dirVec b a) = Real.pi / 3) :
    c = qInt a b := by
  have hqd := qInt_dists hab
  have hba : dist b a = 1 := by rwa [dist_comm]
  have hne_ba : b ≠ a := fun h => by rw [h, dist_self] at hba; norm_num at hba
  have hne_bc : b ≠ c := fun h => by rw [h, dist_self] at hbc; norm_num at hbc
  have hne_bq : b ≠ qInt a b := by
    have h2 := hqd.2; intro h; rw [← h, dist_self] at h2; norm_num at h2
  have hq_ang := ccwAngle_qInt_right hab
  -- `ccwAngle (dirVec b c) (dirVec b a) = π/3 = ccwAngle (dirVec b (qInt a b)) (dirVec b a)`
  -- Use `cos_ccwAngle` and `sin_ccwAngle` to deduce `dirVec b c = dirVec b (qInt a b)`!
  set u := dirVec b c
  set v := dirVec b (qInt a b)
  set w := dirVec b a
  have hu : u 0 ^ 2 + u 1 ^ 2 = 1 := dirVec_unit hne_bc
  have hv : v 0 ^ 2 + v 1 ^ 2 = 1 := dirVec_unit hne_bq
  have hw : w 0 ^ 2 + w 1 ^ 2 = 1 := dirVec_unit hne_ba
  have hdu : dot2 u w = dot2 v w := by
    rw [← cos_ccwAngle hu hw, ← cos_ccwAngle hv hw, hang, hq_ang]
  have hcu : cross2 u w = cross2 v w := by
    rw [← sin_ccwAngle hu hw, ← sin_ccwAngle hv hw, hang, hq_ang]
  unfold dot2 at hdu
  unfold cross2 at hcu
  have h0 : u 0 = v 0 := by
    linear_combination w 0 * hdu + w 1 * hcu - (u 0 - v 0) * hw
  have h1 : u 1 = v 1 := by
    linear_combination w 1 * hdu - w 0 * hcu - (u 1 - v 1) * hw
  have hdir_eq : dirVec b c = dirVec b (qInt a b) := by
    ext k; fin_cases k
    · exact h0
    · exact h1
  rw [dirVec_of_dist_one hbc, dirVec_of_dist_one hqd.2] at hdir_eq
  ext k
  have hk := congrArg (fun p : Plane => p k) hdir_eq
  simp only [PiLp.sub_apply] at hk
  linarith

/-! ## Section 2: Strict Continuous Turning-Sum Boundary Chord Exclusion -/

/-- **Exact Continuous Turning-Sum Chord Bound:**
For ANY unit chord `[v a, v (shiftVert C a L)]` (`2 ≤ L ≤ n - 2`) on `C : OuterBoundary X`,
`2π/3 ≤ ∑ j ∈ Ioo 0 L, (π - C.poly.polyAngle (shiftVert C a j))`,
with **strict inequality `2π/3 < ...`** whenever every vertex of `C` has degree `≥ 3`! -/
theorem outer_cyclic_chord_turn_gt {X : Finset Plane}
    (hX : (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y))
    (C : OuterBoundary X)
    (hdeg3 : ∀ i : Fin C.poly.verts.length, 3 ≤ (unitNbs X (C.poly.v i)).card)
    (a : Fin C.poly.verts.length) {L : ℕ}
    (hL2 : 2 ≤ L) (hLm : L + 2 ≤ C.poly.verts.length)
    (hchord : dist (C.poly.v a) (C.poly.v (shiftVert C a L)) = 1) :
    2 * Real.pi / 3 <
      ∑ j ∈ Finset.Ioo 0 L, (Real.pi - C.poly.polyAngle (shiftVert C a j)) := by
  let R_ob := rotateOuterBoundary C a.val
  let R := R_ob.poly
  let m := C.poly.verts.length
  have hR_len : R.verts.length = m := rotateOuterBoundary_len C a.val
  have hm4 : 4 ≤ m := by omega
  have hR_v : ∀ j : ℕ, (hj : j < R.verts.length) → R.v ⟨j, hj⟩ = C.poly.v (shiftVert C a j) := by
    intro j hj
    have hv := rotateOuterBoundary_v C a.val ⟨j, hj⟩
    rw [hv]; congr 1; ext; dsimp only [shiftVert]; rw [add_comm]
  have h0 : 0 < R.verts.length := by omega
  have hL : L < R.verts.length := by omega
  have hchordR : dist (R.v ⟨0, h0⟩) (R.v ⟨L, hL⟩) = 1 := by
    rw [hR_v 0 h0, hR_v L hL, shiftVert_zero]; exact hchord
  -- Split `R` along the chord `[R.v 0, R.v L]` exactly as in `chord_curvature_bound`!
  have hdiag_disj : Disjoint (openSeg (R.v ⟨0, h0⟩) (R.v ⟨L, hL⟩)) R.boundary := by
    refine penny_openSeg_disjoint_poly_local hX R R_ob.mem_X R_ob.edge_dist_one
      (R_ob.mem_X ⟨0, h0⟩) (R_ob.mem_X ⟨L, hL⟩) hchordR ?_
    intro i heq
    have hx_in : R.v ⟨0, h0⟩ ∈ ({R.v i, R.v (R.next i)} : Set Plane) := by rw [← heq]; simp
    have hy_in : R.v ⟨L, hL⟩ ∈ ({R.v i, R.v (R.next i)} : Set Plane) := by rw [← heq]; simp
    rcases hx_in with h1 | h1
    · have hi0 : i = ⟨0, h0⟩ := R.v_inj h1.symm
      rw [hi0] at hy_in
      rcases hy_in with h2 | h2
      · have := congrArg Fin.val (R.v_inj h2); dsimp only at this; omega
      · have := congrArg Fin.val (R.v_inj h2)
        simp [SimplePoly.next, hR_len, Nat.mod_eq_of_lt (show 1 < m by omega)] at this; omega
    · have hni0 : R.next i = ⟨0, h0⟩ := R.v_inj h1.symm
      have hip : i = R.prev ⟨0, h0⟩ := by rw [← hni0, R.prev_next]
      rw [hni0, hip] at hy_in
      rcases hy_in with h2 | h2
      · have := congrArg Fin.val (R.v_inj h2)
        simp [SimplePoly.prev, hR_len, Nat.mod_eq_of_lt (show m - 1 < m by omega)] at this; omega
      · have := congrArg Fin.val (R.v_inj h2); dsimp only at this; omega
  have hdiag_in : inPoly R ((1 / 2 : ℝ) • R.v ⟨0, h0⟩ + (1 / 2 : ℝ) • R.v ⟨L, hL⟩) = leftSideVal R := by
    have hnb_L : R.v ⟨L, hL⟩ ∈ unitNbs X (R.v ⟨0, h0⟩) :=
      Finset.mem_filter.mpr ⟨R_ob.mem_X ⟨L, hL⟩, hchordR⟩
    have hle := R_ob.nb_in_sector ⟨0, h0⟩ (R.v ⟨L, hL⟩) hnb_L
    have hne_0L : R.v ⟨0, h0⟩ ≠ R.v ⟨L, hL⟩ := fun h => by
      have := congrArg Fin.val (R.v_inj h); dsimp only at this; omega
    have hne_Ln : R.v ⟨L, hL⟩ ≠ R.v (R.next ⟨0, h0⟩) := fun h => by
      have := congrArg Fin.val (R.v_inj h)
      simp [SimplePoly.next, hR_len, Nat.mod_eq_of_lt (show 1 < m by omega)] at this; omega
    have hne_Lp : R.v ⟨L, hL⟩ ≠ R.v (R.prev ⟨0, h0⟩) := fun h => by
      have := congrArg Fin.val (R.v_inj h)
      simp [SimplePoly.prev, hR_len, Nat.mod_eq_of_lt (show m - 1 < m by omega)] at this; omega
    have hdn : dist (R.v ⟨0, h0⟩) (R.v (R.next ⟨0, h0⟩)) = 1 := R_ob.edge_dist_one ⟨0, h0⟩
    have hdp : dist (R.v ⟨0, h0⟩) (R.v (R.prev ⟨0, h0⟩)) = 1 := by
      have := R_ob.edge_dist_one (R.prev ⟨0, h0⟩); rwa [R.next_prev, dist_comm] at this
    have hdir_Ln : dirVec (R.v ⟨0, h0⟩) (R.v ⟨L, hL⟩) ≠ dirVec (R.v ⟨0, h0⟩) (R.v (R.next ⟨0, h0⟩)) := by
      intro h; apply hne_Ln; rw [dirVec_of_dist_one hchordR, dirVec_of_dist_one hdn] at h
      ext c; have := congrArg (fun p : Plane => p c) h; simp at this; linarith
    have hdir_Lp : dirVec (R.v ⟨0, h0⟩) (R.v ⟨L, hL⟩) ≠ dirVec (R.v ⟨0, h0⟩) (R.v (R.prev ⟨0, h0⟩)) := by
      intro h; apply hne_Lp; rw [dirVec_of_dist_one hchordR, dirVec_of_dist_one hdp] at h
      ext c; have := congrArg (fun p : Plane => p c) h; simp at this; linarith
    have hpos : 0 < ccwAngle (dirVec (R.v ⟨0, h0⟩) (R.v (R.next ⟨0, h0⟩)))
        (dirVec (R.v ⟨0, h0⟩) (R.v ⟨L, hL⟩)) :=
      ccwAngle_pos_of_ne (dirVec_unit (R.v_ne_next _)) (dirVec_unit hne_0L) hdir_Ln.symm
    have hlt : ccwAngle (dirVec (R.v ⟨0, h0⟩) (R.v (R.next ⟨0, h0⟩)))
        (dirVec (R.v ⟨0, h0⟩) (R.v ⟨L, hL⟩)) < R.polyAngle ⟨0, h0⟩ := by
      refine lt_of_le_of_ne hle ?_
      intro heq
      exact hdir_Lp (unit_eq_of_ccwAngle_eq (dirVec_unit (R.v_ne_next ⟨0, h0⟩))
        (dirVec_unit hne_0L) (dirVec_unit (R.v_ne_prev ⟨0, h0⟩)) heq)
    obtain ⟨δ, hδ, _, _, hclear⟩ := vertex_clearance R ⟨0, h0⟩
    set r := min (δ / 2) (1 / 2)
    have hr0 : 0 < r := lt_min (half_pos hδ) (by norm_num)
    set z0 := R.v ⟨0, h0⟩ + r • dirVec (R.v ⟨0, h0⟩) (R.v ⟨L, hL⟩)
    have hz0_open : z0 ∈ openSeg (R.v ⟨0, h0⟩) (R.v ⟨L, hL⟩) :=
      add_smul_dirVec_mem_openSeg hr0 (by rw [hchordR]; exact lt_of_le_of_lt (min_le_right _ _) (by norm_num))
    have hL_in := inPoly_eq_leftValAt R ⟨0, h0⟩ hδ hclear (dirVec_unit hne_0L) hr0
      (lt_of_le_of_lt (min_le_left _ _) (by linarith)) ⟨hpos, hlt⟩
    rw [leftValAt_eq_leftSideVal] at hL_in
    rw [← inPoly_eq_mid_of_openSeg hdiag_disj hz0_open, hL_in]
  obtain ⟨Q₁, Q₂, hlen1, hlen2, hQ1_v, _, _, _, _, _, _, hsum_eq⟩ :=
    splitPoly_exists R (by omega) (k := L) (by omega) (by omega) hdiag_disj hdiag_in
  have hQ1_ge : ((Q₁.verts.length : ℝ) - 2) * Real.pi ≤ angleSum Q₁ := by
    rcases polygon_angle_sum_dichotomy Q₁ with ⟨_, h⟩ | ⟨_, h⟩
    · exact le_of_eq h.symm
    · rw [h]; linarith [Real.pi_pos]
  have hQ2_ge : ((Q₂.verts.length : ℝ) - 2) * Real.pi ≤ angleSum Q₂ := by
    rcases polygon_angle_sum_dichotomy Q₂ with ⟨_, h⟩ | ⟨_, h⟩
    · exact le_of_eq h.symm
    · rw [h]; linarith [Real.pi_pos]
  have hQ1_sum : angleSum Q₁ = ((L : ℝ) - 1) * Real.pi := by
    have hcast1 : (Q₁.verts.length : ℝ) = (L : ℝ) + 1 := by exact_mod_cast hlen1
    have hcast2 : (Q₂.verts.length : ℝ) = (m : ℝ) - (L : ℝ) + 1 := by
      have h1 : Q₂.verts.length + L = m + 1 := by omega
      have h2 : (Q₂.verts.length : ℝ) + (L : ℝ) = (m : ℝ) + 1 := by exact_mod_cast h1
      linarith
    have hR_sum : angleSum R = ((m : ℝ) - 2) * Real.pi := by
      have := R_ob.angle_sum; rw [hR_len] at this; exact this
    rw [hcast1] at hQ1_ge; rw [hcast2] at hQ2_ge; rw [hR_sum] at hsum_eq
    linarith
  have hQ1_edge_d : ∀ i : Fin Q₁.verts.length, dist (Q₁.v i) (Q₁.v (Q₁.next i)) = 1 := by
    intro i
    by_cases hiL : i.val = L
    · have hn : Q₁.next i = ⟨0, by omega⟩ := by ext; simp [SimplePoly.next, hlen1, hiL]
      rw [hn, hQ1_v, hQ1_v]; simp only [hiL]; rw [dist_comm]; exact hchordR
    · have hn : Q₁.next i = ⟨i.val + 1, by omega⟩ := by
        ext; simp [SimplePoly.next, hlen1, Nat.mod_eq_of_lt (show i.val + 1 < L + 1 by omega)]
      have hnr : R.next ⟨i.val, by omega⟩ = ⟨i.val + 1, by omega⟩ := by
        ext; simp [SimplePoly.next, hR_len, Nat.mod_eq_of_lt (show i.val + 1 < m by omega)]
      rw [hn, hQ1_v, hQ1_v]
      have hiR : i.val < R_ob.poly.verts.length := by change i.val < R.verts.length; omega
      have hedge := R_ob.edge_dist_one ⟨i.val, hiR⟩
      change dist (R.v ⟨i.val, hiR⟩) (R.v (R.next ⟨i.val, hiR⟩)) = 1 at hedge
      simpa only [hnr] using hedge
  have hQ1_ang_end : ∀ i : Fin Q₁.verts.length, Real.pi / 3 ≤ Q₁.polyAngle i := by
    intro i
    have hdn : dist (Q₁.v i) (Q₁.v (Q₁.next i)) = 1 := hQ1_edge_d i
    have hdp : dist (Q₁.v i) (Q₁.v (Q₁.prev i)) = 1 := by
      have := hQ1_edge_d (Q₁.prev i); rwa [Q₁.next_prev, dist_comm] at this
    have hnp_ne : Q₁.v (Q₁.next i) ≠ Q₁.v (Q₁.prev i) := fun h => (Q₁.prev_ne_next i) (Q₁.v_inj h).symm
    have hsep : 1 ≤ dist (Q₁.v (Q₁.next i)) (Q₁.v (Q₁.prev i)) :=
      hX (by rw [hQ1_v]; exact R_ob.mem_X _) (by rw [hQ1_v]; exact R_ob.mem_X _) hnp_ne
    exact (ccwAngle_unit_nb_bounds hdn hdp hsep).1
  have hQ1_ang_mid : ∀ r : ℕ, 1 ≤ r → (hrL : r < L) →
      Q₁.polyAngle ⟨r, by omega⟩ = C.poly.polyAngle (shiftVert C a r) := by
    intro r hr1 hrL
    have hn1 : Q₁.next ⟨r, by omega⟩ = ⟨r + 1, by omega⟩ := by
      ext; simp [SimplePoly.next, hlen1, Nat.mod_eq_of_lt (show r + 1 < L + 1 by omega)]
    have hp1 : Q₁.prev ⟨r, by omega⟩ = ⟨r - 1, by omega⟩ := by
      ext; simp only [SimplePoly.prev, hlen1]
      rw [show r + (L + 1) - 1 = (r - 1) + (L + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hv : Q₁.v ⟨r, by omega⟩ = C.poly.v (shiftVert C a r) := by rw [hQ1_v, hR_v]
    have hvn : Q₁.v (Q₁.next ⟨r, by omega⟩) = C.poly.v (C.poly.next (shiftVert C a r)) := by
      rw [hn1, hQ1_v, hR_v, shiftVert_next]
    have hvp : Q₁.v (Q₁.prev ⟨r, by omega⟩) = C.poly.v (C.poly.prev (shiftVert C a r)) := by
      rw [hp1, hQ1_v, hR_v]
      have hpr := shiftVert_prev_succ C a (r - 1)
      rw [show r - 1 + 1 = r by omega] at hpr
      rw [hpr]
    simp only [SimplePoly.polyAngle, hv, hvn, hvp]
  -- Exact identity: `∑ j ∈ Ioo 0 L, (π - polyAngle(a + j)) = Q₁.polyAngle 0 + Q₁.polyAngle L`!
  have hsum_split : angleSum Q₁ = Q₁.polyAngle ⟨0, by omega⟩ + Q₁.polyAngle ⟨L, by omega⟩ +
      ∑ r ∈ Finset.Ioo 0 L, C.poly.polyAngle (shiftVert C a r) := by
    unfold angleSum
    rw [Finset.sum_fin_eq_sum_range]
    have split_range : ∀ (p q : ℕ) (g : ℕ → ℝ), p ≤ q →
        ∑ j ∈ Finset.range q, g j = (∑ j ∈ Finset.range p, g j) + ∑ j ∈ Finset.Ico p q, g j := by
      intro p q g hpq
      rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range, Finset.sum_Ico_consecutive g (Nat.zero_le p) hpq]
    rw [split_range L Q₁.verts.length _ (by omega), split_range 1 L _ (by omega)]
    have hIco_L : Finset.Ico L Q₁.verts.length = {L} := by rw [hlen1]; exact Nat.Ico_succ_singleton L
    rw [hIco_L]
    simp only [Finset.sum_range_one, Finset.sum_singleton,
      show 0 < Q₁.verts.length by omega, show L < Q₁.verts.length by omega, dite_true]
    have hIoo : Finset.Ico 1 L = Finset.Ioo 0 L := rfl
    rw [hIoo]
    have hmid : (∑ r ∈ Finset.Ioo 0 L, if h : r < Q₁.verts.length then Q₁.polyAngle ⟨r, h⟩ else 0) =
        ∑ r ∈ Finset.Ioo 0 L, C.poly.polyAngle (shiftVert C a r) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      obtain ⟨hr0, hrL⟩ := Finset.mem_Ioo.mp hr
      rw [dite_eq_left (show r < Q₁.verts.length by omega)]
      exact hQ1_ang_mid r hr0 hrL
    rw [hmid]; ring
  have hturn_eq : ∑ j ∈ Finset.Ioo 0 L, (Real.pi - C.poly.polyAngle (shiftVert C a j)) =
      Q₁.polyAngle ⟨0, by omega⟩ + Q₁.polyAngle ⟨L, by omega⟩ := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ioo, Nat.sub_zero, nsmul_eq_mul]
    have hcast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
    rw [hcast]
    linarith [hQ1_sum, hsum_split]
  rw [hturn_eq]
  have h0_ge := hQ1_ang_end ⟨0, by omega⟩
  have hL_ge := hQ1_ang_end ⟨L, by omega⟩
  -- Strict inequality: equality `Q₁.polyAngle 0 = π/3 ∧ Q₁.polyAngle L = π/3` forces `Q₁.v 1 = Q₁.v (L - 1)`,
  -- hence `L = 2`, contradicting `deg(v (a + 1)) ≥ 3` (`polyAngle ≥ 2π/3`)!
  refine lt_of_le_of_ne (by linarith) ?_
  intro heq
  have h0_eq : Q₁.polyAngle ⟨0, by omega⟩ = Real.pi / 3 := by linarith
  have hL_eq : Q₁.polyAngle ⟨L, by omega⟩ = Real.pi / 3 := by linarith
  have hn0 : Q₁.next ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
    ext; simp [SimplePoly.next, hlen1, Nat.mod_eq_of_lt (show 1 < L + 1 by omega)]
  have hp0 : Q₁.prev ⟨0, by omega⟩ = ⟨L, by omega⟩ := by
    ext; simp [SimplePoly.prev, hlen1, Nat.mod_eq_of_lt (show L < L + 1 by omega)]
  have hnL : Q₁.next ⟨L, by omega⟩ = ⟨0, by omega⟩ := by
    ext; simp [SimplePoly.next, hlen1]
  have hpL : Q₁.prev ⟨L, by omega⟩ = ⟨L - 1, by omega⟩ := by
    ext; simp only [SimplePoly.prev, hlen1]
    rw [show L + (L + 1) - 1 = (L - 1) + (L + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hd_L0 : dist (Q₁.v ⟨L, by omega⟩) (Q₁.v ⟨0, by omega⟩) = 1 := by
    simpa [hnL] using hQ1_edge_d ⟨L, by omega⟩
  have hd_01 : dist (Q₁.v ⟨0, by omega⟩) (Q₁.v ⟨1, by omega⟩) = 1 := by
    simpa [hn0] using hQ1_edge_d ⟨0, by omega⟩
  have hd_Lm1 : dist (Q₁.v ⟨L, by omega⟩) (Q₁.v ⟨L - 1, by omega⟩) = 1 := by
    have := hQ1_edge_d (Q₁.prev ⟨L, by omega⟩); rw [Q₁.next_prev, hpL, dist_comm] at this; exact this
  have hv1_eq : Q₁.v ⟨1, by omega⟩ = qInt (Q₁.v ⟨L, by omega⟩) (Q₁.v ⟨0, by omega⟩) := by
    apply eq_qInt_of_ccwAngle_pi_div_three_right hd_L0 hd_01
    simpa [SimplePoly.polyAngle, hn0, hp0] using h0_eq
  have hvLm1_eq : Q₁.v ⟨L - 1, by omega⟩ = qInt (Q₁.v ⟨L, by omega⟩) (Q₁.v ⟨0, by omega⟩) := by
    apply eq_qInt_of_ccwAngle_pi_div_three_left hd_L0 hd_Lm1
    simpa [SimplePoly.polyAngle, hnL, hpL] using hL_eq
  have hidx_eq : (⟨1, by omega⟩ : Fin Q₁.verts.length) = ⟨L - 1, by omega⟩ :=
    Q₁.v_inj (hv1_eq.trans hvLm1_eq.symm)
  have hL_is_2 : L = 2 := by have := congrArg Fin.val hidx_eq; dsimp only at this; omega
  have hge_2pi3 : 2 * Real.pi / 3 ≤ C.poly.polyAngle (shiftVert C a 1) := by
    have hdeg := outer_vertex_angle_ge_deg hX C (shiftVert C a 1)
    have h3 : (2 : ℝ) ≤ (((unitNbs X (C.poly.v (shiftVert C a 1))).card - 1 : ℕ) : ℝ) := by
      have := hdeg3 (shiftVert C a 1)
      have hnat : 2 ≤ (unitNbs X (C.poly.v (shiftVert C a 1))).card - 1 := by omega
      exact_mod_cast hnat
    nlinarith [Real.pi_pos]
  have hIoo2 : Finset.Ioo 0 L = {1} := by subst hL_is_2; decide
  rw [hIoo2, Finset.sum_singleton] at hturn_eq
  linarith [Real.pi_pos]

/-- Immediate contrapositive: if the continuous CCW turning sum strictly between `a` and `a + L`
is `≤ 2π/3`, then `[v a, v (shiftVert C a L)]` is NOT a unit chord! -/
theorem outer_no_chord_of_turn_sum_le {X : Finset Plane}
    (hX : (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y))
    (C : OuterBoundary X)
    (hdeg3 : ∀ i : Fin C.poly.verts.length, 3 ≤ (unitNbs X (C.poly.v i)).card)
    (a : Fin C.poly.verts.length) {L : ℕ}
    (hL2 : 2 ≤ L) (hLm : L + 2 ≤ C.poly.verts.length)
    (hsum : ∑ j ∈ Finset.Ioo 0 L, (Real.pi - C.poly.polyAngle (shiftVert C a j)) ≤ 2 * Real.pi / 3) :
    dist (C.poly.v a) (C.poly.v (shiftVert C a L)) ≠ 1 :=
  fun hchord => absurd (outer_cyclic_chord_turn_gt hX C hdeg3 a hL2 hLm hchord) (not_lt.mpr hsum)

/-! ## Section 3: Monotone-Cone & Piecewise Interval Cone-Projection Ball Separation -/

private lemma shiftVert_add {X : Finset Plane} (C : OuterBoundary X)
    (i₀ : Fin C.poly.verts.length) (a b : ℕ) :
    shiftVert C (shiftVert C i₀ a) b = shiftVert C i₀ (a + b) := by
  ext; simp only [shiftVert]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

private lemma walkAngle_polyline_proj {X : Finset Plane} (C : OuterBoundary X)
    (i₀ : Fin C.poly.verts.length) (a m : ℕ) (φ : ℝ) :
    (C.poly.v (shiftVert C i₀ (a + m)) 0 - C.poly.v (shiftVert C i₀ a) 0) * Real.cos φ +
    (C.poly.v (shiftVert C i₀ (a + m)) 1 - C.poly.v (shiftVert C i₀ a) 1) * Real.sin φ =
      ∑ k ∈ Finset.range m, Real.cos (walkAngle C i₀ (a + k) - φ) := by
  induction m with
  | zero => simp
  | succ m' ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hedge := walkAngle_edge_eq C i₀ (a + m')
    rw [show a + (m' + 1) = a + m' + 1 by omega, Real.cos_sub, ← hedge.1, ← hedge.2]
    ring

/-- **Uniform Monotone-Cone Ball Separation:**
Along ANY sub-walk `p_a .. p_b` (`a ≤ b ≤ m`) whose edge angles all lie in `[θ_min, θ_max]`
(`θ_max - θ_min < π`), if `1 + r_x + r_y < (b - a) * cos ((θ_max - θ_min) / 2)`, then
**`dist x y ≠ 1 ∧ x ≠ y`** for all `x ∈ B(p_a, r_x)` and `y ∈ B(p_b, r_y)`! -/
theorem outer_walk_monotone_cone_ball_dist_ne_one {X : Finset Plane} (C : OuterBoundary X)
    (i₀ : Fin C.poly.verts.length) {m a b : ℕ} (hab : a ≤ b) (hbm : b ≤ m)
    {θ_min θ_max r_x r_y : ℝ} {x y : Plane}
    (hlo : ∀ k < m, θ_min ≤ walkAngle C i₀ k)
    (hhi : ∀ k < m, walkAngle C i₀ k ≤ θ_max)
    (hspan : θ_max - θ_min < Real.pi)
    (hrx : dist x (C.poly.v (shiftVert C i₀ a)) ≤ r_x)
    (hry : dist y (C.poly.v (shiftVert C i₀ b)) ≤ r_y)
    (hsum : 1 + r_x + r_y < ((b - a : ℕ) : ℝ) * Real.cos ((θ_max - θ_min) / 2)) :
    dist x y ≠ 1 ∧ x ≠ y := by
  let φ := (θ_min + θ_max) / 2
  let α := (θ_max - θ_min) / 2
  have hα_nn : 0 ≤ α := by
    by_cases h0 : a = b
    · subst h0; simp only [Nat.sub_self, Nat.cast_zero, zero_mul] at hsum
      have hnn_x : 0 ≤ r_x := le_trans dist_nonneg hrx
      have hnn_y : 0 ≤ r_y := le_trans dist_nonneg hry
      linarith
    · have ha_lt : a < m := by omega
      have h1 := hlo a ha_lt; have h2 := hhi a ha_lt
      dsimp only [α]; linarith
  have hproj := walkAngle_polyline_proj C i₀ a (b - a) φ
  rw [show a + (b - a) = b by omega] at hproj
  have hcos_lb : ((b - a : ℕ) : ℝ) * Real.cos α ≤
      ∑ k ∈ Finset.range (b - a), Real.cos (walkAngle C i₀ (a + k) - φ) := by
    have hconst : ((b - a : ℕ) : ℝ) * Real.cos α = ∑ _k ∈ Finset.range (b - a), Real.cos α := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hconst]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk_lt : a + k < m := by have := Finset.mem_range.mp hk; omega
    have h1 := hlo (a + k) hk_lt
    have h2 := hhi (a + k) hk_lt
    have hmin := cos_ge_min_of_mem_Icc (α := -α) (β := α) (θ := walkAngle C i₀ (a + k) - φ)
      (by dsimp only [α]; linarith [Real.pi_pos]) (by dsimp only [α]; linarith [Real.pi_pos])
      (by dsimp only [α, φ]; linarith) (by dsimp only [α, φ]; linarith)
    simpa [Real.cos_neg] using hmin
  have hcs := dot_uVec_le_dist (C.poly.v (shiftVert C i₀ a)) (C.poly.v (shiftVert C i₀ b)) φ
  have htri1 : dist (C.poly.v (shiftVert C i₀ a)) (C.poly.v (shiftVert C i₀ b)) ≤
      dist (C.poly.v (shiftVert C i₀ a)) x + dist x (C.poly.v (shiftVert C i₀ b)) := dist_triangle _ _ _
  have htri2 : dist x (C.poly.v (shiftVert C i₀ b)) ≤
      dist x y + dist y (C.poly.v (shiftVert C i₀ b)) := dist_triangle _ _ _
  rw [dist_comm (C.poly.v (shiftVert C i₀ a)) x] at htri1
  have hgt : 1 < dist x y := by linarith
  exact ⟨ne_of_gt hgt, fun h => by rw [h, dist_self] at hgt; linarith⟩

/-- **Piecewise Interval Cone-Projection Ball Separation (Exact Lean 4 Counterpart of `cone_projection_certified`):**
Given `k` consecutive boundary blocks `[off t, off (t+1))` whose edge angles all lie within
`dev t < π/2` of a common bisector `φ`:
every edge has strictly positive projection onto `uVec φ`, so ANY `x ∈ B(p_a, r_x)` in block `i`
and ANY `y ∈ B(p_b, r_y)` in block `j` (`i + 1 < j`) satisfy **`dist x y ≠ 1 ∧ x ≠ y`** whenever
`1 + r_x + r_y < ∑ m ∈ Ioo i j, (off (m+1) - off m) * cos (dev m)`! -/
theorem outer_walk_piecewise_cone_ball_dist_ne_one {X : Finset Plane} (C : OuterBoundary X)
    (i₀ : Fin C.poly.verts.length) {k : ℕ}
    (off : ℕ → ℕ) (hoff_mono : ∀ t < k, off t ≤ off (t + 1))
    (φ : ℝ) (dev : ℕ → ℝ)
    (hdev_lt : ∀ t < k, dev t < Real.pi / 2)
    (hang_blk : ∀ t < k, ∀ e, off t ≤ e → e < off (t + 1) →
      -dev t ≤ walkAngle C i₀ e - φ ∧ walkAngle C i₀ e - φ ≤ dev t)
    {i j a b : ℕ} (hi_lt : i + 1 < j) (hj_lt : j < k)
    (ha_lo : off i ≤ a) (ha_hi : a ≤ off (i + 1))
    (hb_lo : off j ≤ b) (hb_hi : b ≤ off (j + 1))
    {r_x r_y : ℝ} {x y : Plane}
    (hrx : dist x (C.poly.v (shiftVert C i₀ a)) ≤ r_x)
    (hry : dist y (C.poly.v (shiftVert C i₀ b)) ≤ r_y)
    (hsum : 1 + r_x + r_y <
      ∑ m ∈ Finset.Ioo i j, ((off (m + 1) - off m : ℕ) : ℝ) * Real.cos (dev m)) :
    dist x y ≠ 1 ∧ x ≠ y := by
  have hoff_le : ∀ p q, p ≤ q → q ≤ k → off p ≤ off q := by
    intro p q hpq hqk
    induction q with
    | zero => rw [show p = 0 by omega]
    | succ q' ih =>
      by_cases hp : p ≤ q'
      · exact le_trans (ih hp (by omega)) (hoff_mono q' (by omega))
      · have : p = q' + 1 := by omega
        subst this; exact le_rfl
  have hab : a ≤ b := le_trans ha_hi (le_trans (hoff_le (i + 1) j (by omega) (by omega)) hb_lo)
  have hcos_edge_pos : ∀ t < k, ∀ e, off t ≤ e → e < off (t + 1) →
      Real.cos (dev t) ≤ Real.cos (walkAngle C i₀ e - φ) ∧ 0 ≤ Real.cos (walkAngle C i₀ e - φ) := by
    intro t ht e he1 he2
    obtain ⟨h1, h2⟩ := hang_blk t ht e he1 he2
    have hdev_nn : 0 ≤ dev t := by linarith
    have hdt_lt := hdev_lt t ht
    have hmin := cos_ge_min_of_mem_Icc (α := -dev t) (β := dev t) (θ := walkAngle C i₀ e - φ)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) h1 h2
    simp only [Real.cos_neg, min_self] at hmin
    have hcos_nn : 0 ≤ Real.cos (dev t) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    exact ⟨hmin, le_trans hcos_nn hmin⟩
  have hcos_all_nn : ∀ e, off i ≤ e → e < off (j + 1) → 0 ≤ Real.cos (walkAngle C i₀ e - φ) := by
    intro e he1 he2
    have hex : ∀ r, r ≤ j + 1 → off i ≤ e → e < off r →
        ∃ t, i ≤ t ∧ t < r ∧ off t ≤ e ∧ e < off (t + 1) := by
      intro r hr
      induction r with
      | zero =>
        intro h1 h2
        have hi0 := hoff_le 0 i (Nat.zero_le i) (by omega)
        omega
      | succ r' ih =>
        intro h1 h2
        by_cases hlt' : e < off r'
        · obtain ⟨t, ht1, ht2, ht3, ht4⟩ := ih (by omega) h1 hlt'
          exact ⟨t, ht1, by omega, ht3, ht4⟩
        · exact ⟨r', by
            by_contra hlti
            have hle' := hoff_le (r' + 1) i (by omega) (by omega)
            omega, Nat.lt_succ_self r', by omega, h2⟩
    obtain ⟨t, _, htr, hte1, hte2⟩ := hex (j + 1) le_rfl he1 he2
    exact (hcos_edge_pos t (by omega) e hte1 hte2).2
  -- Lower bound `∑ e ∈ Ico a b, cos (walkAngle e - φ)` by splitting at `off (i+1)` and `off j`!
  have hproj := walkAngle_polyline_proj C i₀ a (b - a) φ
  rw [show a + (b - a) = b by omega] at hproj
  have hrange_eq_Ico : (∑ s ∈ Finset.range (b - a), Real.cos (walkAngle C i₀ (a + s) - φ)) =
      ∑ e ∈ Finset.Ico a b, Real.cos (walkAngle C i₀ e - φ) := by
    refine Finset.sum_bij (fun s _ => a + s) ?_ ?_ ?_ ?_
    · intro s hs; rw [Finset.mem_range] at hs; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro s₁ _ s₂ _ h; omega
    · intro e he; rcases Finset.mem_Ico.mp he with ⟨h1, h2⟩
      exact ⟨e - a, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _; rfl
  have hsub_blocks : ∑ m ∈ Finset.Ioo i j, ((off (m + 1) - off m : ℕ) : ℝ) * Real.cos (dev m) ≤
      ∑ e ∈ Finset.Ico (off (i + 1)) (off j), Real.cos (walkAngle C i₀ e - φ) := by
    -- Induction on `j` from `i + 1`!
    have hgen : ∀ q, i + 1 ≤ q → q ≤ j →
        ∑ m ∈ Finset.Ico (i + 1) q, ((off (m + 1) - off m : ℕ) : ℝ) * Real.cos (dev m) ≤
          ∑ e ∈ Finset.Ico (off (i + 1)) (off q), Real.cos (walkAngle C i₀ e - φ) := by
      intro q hq1 hqj
      induction q with
      | zero => omega
      | succ q' ih =>
        by_cases hq' : i + 1 ≤ q'
        · rw [Finset.sum_Ico_succ_top hq']
          have hcons := Finset.sum_Ico_consecutive (fun e => Real.cos (walkAngle C i₀ e - φ))
            (hoff_le (i + 1) q' hq' (by omega)) (hoff_mono q' (by omega))
          rw [← hcons]
          have hblk : ((off (q' + 1) - off q' : ℕ) : ℝ) * Real.cos (dev q') ≤
              ∑ e ∈ Finset.Ico (off q') (off (q' + 1)), Real.cos (walkAngle C i₀ e - φ) := by
            have hc : ((off (q' + 1) - off q' : ℕ) : ℝ) * Real.cos (dev q') =
                ∑ _e ∈ Finset.Ico (off q') (off (q' + 1)), Real.cos (dev q') := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
            rw [hc]
            refine Finset.sum_le_sum fun e he => ?_
            rcases Finset.mem_Ico.mp he with ⟨h1, h2⟩
            exact (hcos_edge_pos q' (by omega) e h1 h2).1
          linarith [ih hq' (by omega)]
        · have heq : q' + 1 = i + 1 := by omega
          rw [heq]; simp
    have hIoo_eq : Finset.Ioo i j = Finset.Ico (i + 1) j := rfl
    rw [hIoo_eq]
    exact hgen j (by omega) le_rfl
  have hIco_sub : ∑ e ∈ Finset.Ico (off (i + 1)) (off j), Real.cos (walkAngle C i₀ e - φ) ≤
      ∑ e ∈ Finset.Ico a b, Real.cos (walkAngle C i₀ e - φ) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro e he; rcases Finset.mem_Ico.mp he with ⟨h1, h2⟩
      exact Finset.mem_Ico.mpr ⟨le_trans ha_hi h1, lt_of_lt_of_le h2 hb_lo⟩
    · intro e he _
      rcases Finset.mem_Ico.mp he with ⟨h1, h2⟩
      exact hcos_all_nn e (le_trans ha_lo h1) (lt_of_lt_of_le h2 hb_hi)
  have hcs := dot_uVec_le_dist (C.poly.v (shiftVert C i₀ a)) (C.poly.v (shiftVert C i₀ b)) φ
  have htri1 : dist (C.poly.v (shiftVert C i₀ a)) (C.poly.v (shiftVert C i₀ b)) ≤
      dist (C.poly.v (shiftVert C i₀ a)) x + dist x (C.poly.v (shiftVert C i₀ b)) := dist_triangle _ _ _
  have htri2 : dist x (C.poly.v (shiftVert C i₀ b)) ≤
      dist x y + dist y (C.poly.v (shiftVert C i₀ b)) := dist_triangle _ _ _
  rw [dist_comm (C.poly.v (shiftVert C i₀ a)) x] at htri1
  have hgt : 1 < dist x y := by linarith
  exact ⟨ne_of_gt hgt, fun h => by rw [h, dist_self] at hgt; linarith⟩

/-! ## Section 4: Local Clean-Run Separation & Exact `deg = 4, 5` Neighbor Exhaustion -/

/-- Exact distance identity across a clean step: for `p₁ - p₀ = uVec θ` and `p₂ - p₁ = uVec (θ - τ)`
(`0 ≤ τ ≤ 2π/3`), `dist p₀ (qInt p₁ p₂) ≥ √3 > 1`! -/
theorem clean_step_dist_pPrev_qCur_gt_one {p₀ p₁ p₂ : Plane} {θ τ : ℝ}
    (h1 : p₁ - p₀ = uVec θ) (h2 : p₂ - p₁ = uVec (θ - τ))
    (hτ0 : 0 ≤ τ) (hτhi : τ ≤ 2 * Real.pi / 3) :
    1 < dist p₀ (qInt p₁ p₂) := by
  rw [qInt_eq_add_uVec_left h2]
  have hp1 : p₁ = p₀ + uVec θ := by
    have := congrArg (fun x => x + p₀) h1; simpa [sub_add_cancel, add_comm] using this
  have hsub : p₀ - (p₁ + uVec (θ - τ + Real.pi / 3)) = -(uVec θ + uVec (θ - τ + Real.pi / 3)) := by
    rw [hp1]; abel
  have hsq : dist p₀ (p₁ + uVec (θ - τ + Real.pi / 3)) ^ 2 = 2 + 2 * Real.cos (Real.pi / 3 - τ) := by
    rw [plane_dist_sq]
    have h0 : p₀ 0 - (p₁ + uVec (θ - τ + Real.pi / 3)) 0 = -(uVec θ 0 + uVec (θ - τ + Real.pi / 3) 0) := by
      have := congrArg (fun p : Plane => p 0) hsub; simpa using this
    have h1' : p₀ 1 - (p₁ + uVec (θ - τ + Real.pi / 3)) 1 = -(uVec θ 1 + uVec (θ - τ + Real.pi / 3) 1) := by
      have := congrArg (fun p : Plane => p 1) hsub; simpa using this
    rw [h0, h1']
    simp only [uVec, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hc1 := Real.sin_sq_add_cos_sq θ
    have hc2 := Real.sin_sq_add_cos_sq (θ - τ + Real.pi / 3)
    have hcs := Real.cos_sub (θ - τ + Real.pi / 3) θ
    rw [show θ - τ + Real.pi / 3 - θ = Real.pi / 3 - τ by ring] at hcs
    linear_combination hc1 + hc2 - 2 * hcs
  have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos (Real.pi / 3 - τ) := by
    have hmin := cos_ge_min_of_mem_Icc (α := -(Real.pi / 3)) (β := Real.pi / 3) (θ := Real.pi / 3 - τ)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith) (by linarith)
    simpa [Real.cos_neg, Real.cos_pi_div_three] using hmin
  nlinarith [dist_nonneg (x := p₀) (y := p₁ + uVec (θ - τ + Real.pi / 3))]

/-- Symmetric local separation: `dist (qInt p₀ p₁) p₂ > 1` for `0 ≤ τ ≤ 2π/3`! -/
theorem clean_step_dist_qPrev_pNext_gt_one {p₀ p₁ p₂ : Plane} {θ τ : ℝ}
    (h1 : p₁ - p₀ = uVec θ) (h2 : p₂ - p₁ = uVec (θ - τ))
    (hτ0 : 0 ≤ τ) (hτhi : τ ≤ 2 * Real.pi / 3) :
    1 < dist (qInt p₀ p₁) p₂ := by
  rw [qInt_eq_add_uVec_right h1]
  have hp2 : p₂ = p₁ + uVec (θ - τ) := by
    have := congrArg (fun x => x + p₁) h2; simpa [sub_add_cancel, add_comm] using this
  rw [hp2, dist_add_left]
  have hsq : dist (uVec (θ + 2 * Real.pi / 3)) (uVec (θ - τ)) ^ 2 = 2 + 2 * Real.cos (Real.pi / 3 - τ) := by
    rw [uVec_dist_sq]
    have hsub : θ + 2 * Real.pi / 3 - (θ - τ) = Real.pi - (Real.pi / 3 - τ) := by ring
    rw [hsub, Real.cos_pi_sub]; ring
  have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos (Real.pi / 3 - τ) := by
    have hmin := cos_ge_min_of_mem_Icc (α := -(Real.pi / 3)) (β := Real.pi / 3) (θ := Real.pi / 3 - τ)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith) (by linarith)
    simpa [Real.cos_neg, Real.cos_pi_div_three] using hmin
  nlinarith [dist_nonneg (x := uVec (θ + 2 * Real.pi / 3)) (y := uVec (θ - τ))]

/-- Strict non-adjacency of consecutive clean-run apexes whenever `0 < τ < π`: `1 < dist qPrev qCur`! -/
theorem clean_step_dist_qPrev_qCur_gt_one_of_pos {p₀ p₁ p₂ : Plane} {θ τ : ℝ}
    (h1 : p₁ - p₀ = uVec θ) (h2 : p₂ - p₁ = uVec (θ - τ))
    (hτ0 : 0 < τ) (hτpi : τ < Real.pi) :
    1 < dist (qInt p₀ p₁) (qInt p₁ p₂) := by
  rw [qInt_eq_add_uVec_right h1, qInt_eq_add_uVec_left h2, dist_add_left]
  have hsq : dist (uVec (θ + 2 * Real.pi / 3)) (uVec (θ - τ + Real.pi / 3)) ^ 2 =
      2 - 2 * Real.cos (Real.pi / 3 + τ) := by
    rw [uVec_dist_sq]
    rw [show θ + 2 * Real.pi / 3 - (θ - τ + Real.pi / 3) = Real.pi / 3 + τ by ring]
  have hcos_lt : Real.cos (Real.pi / 3 + τ) < 1 / 2 := by
    by_cases hle : Real.pi / 3 + τ ≤ Real.pi
    · rw [← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], hle⟩ (by linarith)
    · push Not at hle
      have hneg : Real.cos (Real.pi / 3 + τ) ≤ 0 := by
        rw [show Real.pi / 3 + τ = (τ - 2 * Real.pi / 3) + Real.pi by ring, Real.cos_add_pi]
        have hnn : 0 ≤ Real.cos (τ - 2 * Real.pi / 3) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        linarith
      linarith
  nlinarith [dist_nonneg (x := uVec (θ + 2 * Real.pi / 3)) (y := uVec (θ - τ + Real.pi / 3))]

/-- **Exact Degree-4 Tri-Tri Neighbor Exhaustion:**
At ANY degree-4 outer boundary vertex `i` flanked by two triangular edges `(prev i, i)` and `(i, next i)`,
all 4 unit neighbors are explicitly `{v (prev i), v (next i), q_L, q_R}` (pairwise distinct)! -/
theorem deg4_tri_tri_unitNbs {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (i : Fin C.poly.verts.length)
    (hdeg : (unitNbs M.X (C.poly.v i)).card = 4)
    (htriL : isTriEdge M.X C (C.poly.prev i))
    (htriR : isTriEdge M.X C i) :
    let pPrev := C.poly.v (C.poly.prev i)
    let p := C.poly.v i
    let pNext := C.poly.v (C.poly.next i)
    let qL := qInt pPrev p
    let qR := qInt p pNext
    qL ≠ qR ∧ qL ≠ pPrev ∧ qL ≠ p ∧ qL ≠ pNext ∧ qR ≠ pPrev ∧ qR ≠ p ∧ qR ≠ pNext ∧
    unitNbs M.X p = {pPrev, pNext, qL, qR} := by
  classical
  set pPrev := C.poly.v (C.poly.prev i)
  set p := C.poly.v i
  set pNext := C.poly.v (C.poly.next i)
  set qL := qInt pPrev p
  set qR := qInt p pNext
  have hdp : dist pPrev p = 1 := by
    have := C.edge_dist_one (C.poly.prev i); rwa [C.poly.next_prev] at this
  have hdn : dist p pNext = 1 := C.edge_dist_one i
  have hqLd : dist pPrev qL = 1 ∧ dist p qL = 1 := qInt_dists hdp
  have hqRd : dist p qR = 1 ∧ dist pNext qR = 1 := qInt_dists hdn
  have hqLX : qL ∈ M.X := by unfold isTriEdge at htriL; rwa [C.poly.next_prev] at htriL
  have hqRX : qR ∈ M.X := htriR
  have hang_ge : Real.pi ≤ C.poly.polyAngle i := by
    have h := outer_vertex_angle_ge_deg M.hX C i
    rw [hdeg] at h; norm_num at h; linarith
  have hpP_ne_pN : pPrev ≠ pNext := fun h => (C.poly.prev_ne_next i) (C.poly.v_inj h)
  have hqL_ne_pP : qL ≠ pPrev := fun h => by rw [h, dist_self] at hqLd; norm_num at hqLd
  have hqL_ne_p : qL ≠ p := fun h => by rw [h, dist_self] at hqLd; norm_num at hqLd
  have hqR_ne_p : qR ≠ p := fun h => by rw [h, dist_self] at hqRd; norm_num at hqRd
  have hqR_ne_pN : qR ≠ pNext := fun h => by rw [h, dist_self] at hqRd; norm_num at hqRd
  have hqL_ne_pN : qL ≠ pNext := by
    intro h
    have heq : C.poly.polyAngle i = Real.pi / 3 := by
      unfold SimplePoly.polyAngle; change ccwAngle (dirVec p pNext) (dirVec p pPrev) = _
      rw [← h]; exact ccwAngle_qInt_right hdp
    linarith [Real.pi_pos]
  have hqR_ne_pP : qR ≠ pPrev := by
    intro h
    have heq : C.poly.polyAngle i = Real.pi / 3 := by
      unfold SimplePoly.polyAngle; change ccwAngle (dirVec p pNext) (dirVec p pPrev) = _
      rw [← h]; exact ccwAngle_qInt_left hdn
    linarith [Real.pi_pos]
  have hqL_ne_qR : qL ≠ qR := by
    intro h
    have ha1 : ccwAngle (dirVec p pNext) (dirVec p qR) = Real.pi / 3 := ccwAngle_qInt_left hdn
    have ha2 : ccwAngle (dirVec p qL) (dirVec p pPrev) = Real.pi / 3 := ccwAngle_qInt_right hdp
    rw [← h] at ha1
    have hqL_nb' : qL ∈ unitNbs M.X p := Finset.mem_filter.mpr ⟨hqLX, hqLd.2⟩
    have hadd := ccwAngle_add (dirVec_unit (C.poly.v_ne_next i))
      (dirVec_unit hqL_ne_p.symm) (dirVec_unit (C.poly.v_ne_prev i))
      (C.nb_in_sector i qL hqL_nb')
    have heq : C.poly.polyAngle i = 2 * Real.pi / 3 := by
      unfold SimplePoly.polyAngle; change ccwAngle (dirVec p pNext) (dirVec p pPrev) = _
      rw [← hadd, ha1, ha2]; ring
    linarith [Real.pi_pos]
  have hpP_nb : pPrev ∈ unitNbs M.X p := Finset.mem_filter.mpr ⟨C.mem_X _, by rwa [dist_comm]⟩
  have hpN_nb : pNext ∈ unitNbs M.X p := Finset.mem_filter.mpr ⟨C.mem_X _, hdn⟩
  have hqL_nb : qL ∈ unitNbs M.X p := Finset.mem_filter.mpr ⟨hqLX, hqLd.2⟩
  have hqR_nb : qR ∈ unitNbs M.X p := Finset.mem_filter.mpr ⟨hqRX, hqRd.1⟩
  have hsub : ({pPrev, pNext, qL, qR} : Finset Plane) ⊆ unitNbs M.X p := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hcard : ({pPrev, pNext, qL, qR} : Finset Plane).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hqL_ne_qR]
    · simp [hqL_ne_pN.symm, hqR_ne_pN.symm]
    · simp [hpP_ne_pN, hqL_ne_pP.symm, hqR_ne_pP.symm]
  exact ⟨hqL_ne_qR, hqL_ne_pP, hqL_ne_p, hqL_ne_pN, hqR_ne_pP, hqR_ne_p, hqR_ne_pN,
    (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hdeg])).symm⟩

/-- **Exact Degree-5 Tri-Tri Unique Middle Neighbor (`u₅`) Exhaustion:**
At ANY degree-5 outer boundary vertex `i` flanked by two triangular edges `(prev i, i)` and `(i, next i)`,
there is a UNIQUE 5th unit neighbor `u₅ ∈ M.X` such that `unitNbs M.X p = {pPrev, pNext, qL, qR, u₅}`! -/
theorem deg5_tri_tri_exists_unique_u5 {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (i : Fin C.poly.verts.length)
    (hdeg : (unitNbs M.X (C.poly.v i)).card = 5)
    (htriL : isTriEdge M.X C (C.poly.prev i))
    (htriR : isTriEdge M.X C i) :
    let pPrev := C.poly.v (C.poly.prev i)
    let p := C.poly.v i
    let pNext := C.poly.v (C.poly.next i)
    let qL := qInt pPrev p
    let qR := qInt p pNext
    ∃ u₅ ∈ M.X, u₅ ≠ pPrev ∧ u₅ ≠ p ∧ u₅ ≠ pNext ∧ u₅ ≠ qL ∧ u₅ ≠ qR ∧
      unitNbs M.X p = {pPrev, pNext, qL, qR, u₅} := by
  classical
  set pPrev := C.poly.v (C.poly.prev i)
  set p := C.poly.v i
  set pNext := C.poly.v (C.poly.next i)
  set qL := qInt pPrev p
  set qR := qInt p pNext
  have hdp : dist pPrev p = 1 := by
    have := C.edge_dist_one (C.poly.prev i); rwa [C.poly.next_prev] at this
  have hdn : dist p pNext = 1 := C.edge_dist_one i
  have hqLd : dist pPrev qL = 1 ∧ dist p qL = 1 := qInt_dists hdp
  have hqRd : dist p qR = 1 ∧ dist pNext qR = 1 := qInt_dists hdn
  have hqLX : qL ∈ M.X := by unfold isTriEdge at htriL; rwa [C.poly.next_prev] at htriL
  have hqRX : qR ∈ M.X := htriR
  have hang_ge : 4 * Real.pi / 3 ≤ C.poly.polyAngle i := by
    have h := outer_vertex_angle_ge_deg M.hX C i
    rw [hdeg] at h; norm_num at h; linarith
  have hpP_ne_pN : pPrev ≠ pNext := fun h => (C.poly.prev_ne_next i) (C.poly.v_inj h)
  have hqL_ne_pP : qL ≠ pPrev := fun h => by rw [h, dist_self] at hqLd; norm_num at hqLd
  have hqL_ne_p : qL ≠ p := fun h => by rw [h, dist_self] at hqLd; norm_num at hqLd
  have hqR_ne_p : qR ≠ p := fun h => by rw [h, dist_self] at hqRd; norm_num at hqRd
  have hqR_ne_pN : qR ≠ pNext := fun h => by rw [h, dist_self] at hqRd; norm_num at hqRd
  have hqL_ne_pN : qL ≠ pNext := by
    intro h
    have heq : C.poly.polyAngle i = Real.pi / 3 := by
      unfold SimplePoly.polyAngle; change ccwAngle (dirVec p pNext) (dirVec p pPrev) = _
      rw [← h]; exact ccwAngle_qInt_right hdp
    linarith [Real.pi_pos]
  have hqR_ne_pP : qR ≠ pPrev := by
    intro h
    have heq : C.poly.polyAngle i = Real.pi / 3 := by
      unfold SimplePoly.polyAngle; change ccwAngle (dirVec p pNext) (dirVec p pPrev) = _
      rw [← h]; exact ccwAngle_qInt_left hdn
    linarith [Real.pi_pos]
  have hqL_ne_qR : qL ≠ qR := by
    intro h
    have ha1 : ccwAngle (dirVec p pNext) (dirVec p qR) = Real.pi / 3 := ccwAngle_qInt_left hdn
    have ha2 : ccwAngle (dirVec p qL) (dirVec p pPrev) = Real.pi / 3 := ccwAngle_qInt_right hdp
    rw [← h] at ha1
    have hqL_nb' : qL ∈ unitNbs M.X p := Finset.mem_filter.mpr ⟨hqLX, hqLd.2⟩
    have hadd := ccwAngle_add (dirVec_unit (C.poly.v_ne_next i))
      (dirVec_unit hqL_ne_p.symm) (dirVec_unit (C.poly.v_ne_prev i))
      (C.nb_in_sector i qL hqL_nb')
    have heq : C.poly.polyAngle i = 2 * Real.pi / 3 := by
      unfold SimplePoly.polyAngle; change ccwAngle (dirVec p pNext) (dirVec p pPrev) = _
      rw [← hadd, ha1, ha2]; ring
    linarith [Real.pi_pos]
  have hpP_nb : pPrev ∈ unitNbs M.X p := Finset.mem_filter.mpr ⟨C.mem_X _, by rwa [dist_comm]⟩
  have hpN_nb : pNext ∈ unitNbs M.X p := Finset.mem_filter.mpr ⟨C.mem_X _, hdn⟩
  have hqL_nb : qL ∈ unitNbs M.X p := Finset.mem_filter.mpr ⟨hqLX, hqLd.2⟩
  have hqR_nb : qR ∈ unitNbs M.X p := Finset.mem_filter.mpr ⟨hqRX, hqRd.1⟩
  let S4 : Finset Plane := {pPrev, pNext, qL, qR}
  have hS4_sub : S4 ⊆ unitNbs M.X p := by
    intro x hx; simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hS4_card : S4.card = 4 := by
    simp only [S4]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hqL_ne_qR]
    · simp [hqL_ne_pN.symm, hqR_ne_pN.symm]
    · simp [hpP_ne_pN, hqL_ne_pP.symm, hqR_ne_pP.symm]
  have hdiff_card : (unitNbs M.X p \ S4).card = 1 := by
    have hsum := Finset.card_sdiff_add_card_eq_card hS4_sub
    omega
  obtain ⟨u₅, hu₅_eq⟩ := Finset.card_eq_one.mp hdiff_card
  have hu₅_mem : u₅ ∈ unitNbs M.X p \ S4 := by rw [hu₅_eq]; simp
  obtain ⟨hu₅_nb, hu₅_not⟩ := Finset.mem_sdiff.mp hu₅_mem
  obtain ⟨hu₅X, hdu₅⟩ := Finset.mem_filter.mp hu₅_nb
  simp only [S4, Finset.mem_insert, Finset.mem_singleton, not_or] at hu₅_not
  have hu₅_ne_p : u₅ ≠ p := fun h => by rw [h, dist_self] at hdu₅; norm_num at hdu₅
  refine ⟨u₅, hu₅X, hu₅_not.1, hu₅_ne_p, hu₅_not.2.1, hu₅_not.2.2.1, hu₅_not.2.2.2, ?_⟩
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx
    by_cases h1 : x = pPrev
    · exact Or.inl h1
    · by_cases h2 : x = pNext
      · exact Or.inr (Or.inl h2)
      · by_cases h3 : x = qL
        · exact Or.inr (Or.inr (Or.inl h3))
        · by_cases h4 : x = qR
          · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
          · right; right; right; right
            have : x ∈ unitNbs M.X p \ S4 :=
              Finset.mem_sdiff.mpr ⟨hx, by simp [S4, h1, h2, h3, h4]⟩
            rw [hu₅_eq, Finset.mem_singleton] at this; exact this
  · intro hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption

end Erdos1066.Lower19_72.OuterChordBridge
