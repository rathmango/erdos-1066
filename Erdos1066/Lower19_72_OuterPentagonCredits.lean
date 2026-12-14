module

public import Erdos1066.Lower19_72_OuterNodeSpec
public import Erdos1066.Lower19_72_OuterIntraSep

@[expose] public section

/-!
# Geometric Concavity Credits, Flank-Slack Classification, & Anchor Truthfulness (`19 / 72`)

Zero-`sorry`, zero-`native_decide` layer turning the ACTUAL unit-distance graph geometry of
`C : OuterBoundary M.X` into tenth-degree (`ddeg = π / 1800`) concavity credits and plugging them
into the disjoint three-zone bounds of `OuterNodeSpec`:

1. **Section 1 (exact concavity of a degree-4 tri-tri vertex):** `intConc C r j = polyAngle - π
   = walkAngle j - walkAngle (j + 1)`, the apex chord law
   `dist q_j q_{j+1} ^ 2 = 2 - 2 cos (π/3 + intConc)`, the flat / broken dichotomy
   (`dist = 1 ↔ intConc = 0`, `1 < dist ↔ 0 < intConc`), chord thresholds (`√2 ↦ 300`, `√3 ↦ 600`),
   and the merged-rhombus cap `intConc ≤ 600 * ddeg`.
2. **Section 2 (apex columns on `C`):** every upper unit neighbor of an inner apex `q_{m+1}` sits
   at local angle `α ∈ [π/3 - τ_{m+1}, 2π/3 + τ_m]`; column `"3"` gives `600 * ddeg ≤ τ_m + τ_{m+1}`,
   column `"0"` forces a flat flank, and two unmerged columns of height `≥ 2` give the sharp
   free-pair laws `335 * ddeg < arccos (5/6) ≤ τ_m + τ_{m+1} + τ_{m+2}` and
   `300 * ddeg ≤ τ_m / 2 + τ_{m+1} + τ_{m+2} / 2`.
3. **Section 3 (`ConcCredit`, `FlankKind`, `FlankAt`):** disjoint-support credit calculus
   (`ConcCredit.union`, `concCredit_window`, `concCredit_col3`, `concCredit_freePair`,
   `concCredit_oneTau`, `concCredit_twoFree`, `concCredit_chord300 / 600`) and the concrete zone
   bound `family_turn_add_flankKinds_le`:
   `intervalTurn C r + kL.credit * ddeg + kR.credit * ddeg ≤ (tag.baseW - kM.credit) * ddeg` for
   EVERY `FamilyTag`, with the named clean-strip (`h0`, `h1`, `1τ`, `ch2A`, `ch2B`), single-defect
   (`A5`, `Ant`, `m5e`, `mnte`, `m5i`, `mnti`), double-defect, and `S3_hi_4quad` wrappers plus
   tautological `T_eff` splits (`300 / 335 / 259`).
4. **Section 4 (anchors & edge credits):** truthfulness of `tri4` anchors (`hLA` / `hRA` of
   `OuterNodeSpec.ruleWindowGeom_of_occurrence`: `anchor_tri4_left_of_prev`,
   `anchor_tri4_right_of_next`, the family truth tables `family_rightAnchorOK_iff` /
   `family_leftAnchorOK_iff`, `ruleWindowGeom_of_occurrence_of_family`) and the cyclic edge-credit
   transfer `edge_turn_credit_sum_nonneg` instantiating `OuterWindowBridge.OuterAssignment`
   (`mkOuterAssignment_of_edge_credits`, `mkOuterAssignment_of_flankKinds`).

Scope note: every credit here is derived from unit distances, degrees, and membership in `M.X`
(apex chords, apex-column cardinalities, absent rhombus vertices). The pentagon mid-non-triangle
constant (`259`) and the `M1` corner constants (`290 / 210 / 140 / 60 / 170`) are NOT derived in
this file; `259` appears only as a tautological `T_eff` split.
-/

namespace Erdos1066.Lower19_72.OuterPentagonCredits

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.IntervalKernel
open Erdos1066.Lower19_72.GeomBook
open Erdos1066.Lower19_72.GeomPentagon
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.CertCheck
open Erdos1066.Lower19_72.OuterDecomp
open Erdos1066.Lower19_72.OuterChord
open Erdos1066.Lower19_72.OuterInterval
open Erdos1066.Lower19_72.OuterStripGeo
open Erdos1066.Lower19_72.OuterColGeo
open Erdos1066.Lower19_72.OuterExactOffset
open Erdos1066.Lower19_72.OuterTurnBridge
open Erdos1066.Lower19_72.OuterStripClass
open Erdos1066.Lower19_72.OuterWindowBridge
open Erdos1066.Lower19_72.OuterWindowSound
open Erdos1066.Lower19_72.OuterWindowExec
open Erdos1066.Lower19_72.OuterChordCert
open Erdos1066.Lower19_72.OuterChordWindow
open Erdos1066.Lower19_72.OuterGeomBridge
open Erdos1066.Lower19_72.OuterIntraSep
open Erdos1066.Lower19_72.OuterNodeSpec

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X} {r : Fin (numIntervals C)}

/-! ## Section 1: Exact Concavity of a Degree-4 Tri-Tri Vertex -/

/-- `cos a ≤ cos b ↔ b ≤ a` on `[0, π]`. -/
private lemma cos_le_cos_iff_of_mem {a b : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ Real.pi)
    (hb0 : 0 ≤ b) (hb : b ≤ Real.pi) : Real.cos a ≤ Real.cos b ↔ b ≤ a := by
  constructor
  · intro h
    by_contra hlt; push Not at hlt
    have := Real.strictAntiOn_cos ⟨ha0, ha⟩ ⟨hb0, hb⟩ hlt
    linarith
  · intro h
    exact Real.strictAntiOn_cos.antitoneOn ⟨hb0, hb⟩ ⟨ha0, ha⟩ h

/-- Concavity `polyAngle - π` of the interior vertex `intVert C r (j + 1)` of interval `r`. -/
noncomputable def intConc (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (j : ℕ) : ℝ :=
  C.poly.polyAngle (intVert C r (j + 1)) - Real.pi

/-- Equilateral apex `qInt p_k p_{k+1}` over edge `k` of interval `r`. -/
noncomputable def intApex (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (k : ℕ) : Plane :=
  qInt (C.poly.v (intVert C r k)) (C.poly.v (intVert C r (k + 1)))

/-- `ℕ`-indexed form of `OuterNodeSpec.Deg4TriTri`: the interior vertex `intVert C r (m + 1)` has
degree `4` and both incident edges (`m` and `m + 1`) are triangular. -/
def CleanAt (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (m : ℕ) : Prop :=
  (unitNbs M.X (C.poly.v (intVert C r (m + 1)))).card = 4 ∧
  isTriEdge M.X C (intVert C r (m + 1)) ∧ isTriEdge M.X C (intVert C r m)

lemma deg4TriTri_iff_cleanAt (j : Fin (intLen C r - 1)) : Deg4TriTri C r j ↔ CleanAt C r j.val :=
  Iff.rfl

/-- Concavity is the heading drop: `intConc C r j = walkAngle j - walkAngle (j + 1)`. -/
lemma intConc_eq_walkAngle_sub (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (j : ℕ) :
    intConc C r j = walkAngle C (deg3Idx C r) j - walkAngle C (deg3Idx C r) (j + 1) := by
  have hsh : shiftVert C (deg3Idx C r) (j + 1) = intVert C r (j + 1) := rfl
  rw [walkAngle_succ, hsh]
  unfold intConc; ring

/-- Every strictly interior vertex is (weakly) concave. -/
lemma intConc_nonneg {j : ℕ} (hj : j + 1 < intLen C r) : 0 ≤ intConc C r j := by
  have h := intVert_interior_polyAngle_ge_pi C r (j := j + 1) (by omega) hj
  unfold intConc; linarith

/-- A degree-4 tri-tri vertex is (weakly) concave, with NO interval-length hypothesis. -/
lemma cleanAt_conc_nonneg {m : ℕ} (h : CleanAt C r m) : 0 ≤ intConc C r m := by
  have hge := outer_vertex_angle_ge_deg M.hX C (intVert C r (m + 1))
  rw [h.1] at hge
  norm_num at hge
  unfold intConc; linarith

/-- Every concavity is at most `2π/3 = 1200 * ddeg`. -/
lemma intConc_le_two_pi_div_three (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (j : ℕ) :
    intConc C r j ≤ 2 * Real.pi / 3 := by
  have h := polyAngle_le_five_pi_div_three C (intVert C r (j + 1))
  unfold intConc; linarith

lemma intVert_prev_succ (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (k : ℕ) :
    C.poly.prev (intVert C r (k + 1)) = intVert C r k := by
  rw [← intVert_next C r k, C.poly.prev_next]

/-- A triangular edge `k` has its apex in `M.X`. -/
lemma intApex_mem {k : ℕ} (h : isTriEdge M.X C (intVert C r k)) : intApex C r k ∈ M.X := by
  unfold isTriEdge at h
  rwa [intVert_next] at h

/-- **Apex chord law at a degree-4 tri-tri vertex:** the two flanking apices `q_m`, `q_{m+1}` are
distinct, `dist q_m q_{m+1} ^ 2 = 2 - 2 cos (π/3 + intConc C r m)` (apex angle
`= 600 * ddeg + intConc`), and they are adjacent iff the vertex is flat. -/
theorem cleanAt_apex_chord {m : ℕ} (h : CleanAt C r m) :
    intApex C r m ≠ intApex C r (m + 1) ∧
    dist (intApex C r m) (intApex C r (m + 1)) ^ 2 =
      2 - 2 * Real.cos (Real.pi / 3 + intConc C r m) ∧
    (dist (intApex C r m) (intApex C r (m + 1)) = 1 ↔ intConc C r m = 0) := by
  have hpi : Real.pi ≤ C.poly.polyAngle (intVert C r (m + 1)) := by
    have := cleanAt_conc_nonneg h
    unfold intConc at this; linarith
  have hprev := intVert_prev_succ C r m
  have hnext := intVert_next C r (m + 1)
  have hg := tri_deg4_apex_geometry C (intVert C r (m + 1)) h.1 hpi (by rw [hprev]; exact h.2.2) h.2.1
  simp only [hprev, hnext] at hg
  obtain ⟨hne, -, -, hsq, hiff⟩ := hg
  have harg : C.poly.polyAngle (intVert C r (m + 1)) - 2 * Real.pi / 3 =
      Real.pi / 3 + intConc C r m := by unfold intConc; ring
  rw [harg] at hsq
  refine ⟨hne, hsq, hiff.trans ⟨fun h => ?_, fun h => ?_⟩⟩
  · unfold intConc; linarith
  · unfold intConc at h; linarith

/-- **Chord threshold law:** for `c ∈ [0, 2π/3]`, the concavity is at least `c` iff the apex chord
satisfies `2 - 2 cos (π/3 + c) ≤ dist q_m q_{m+1} ^ 2`. -/
theorem cleanAt_conc_ge_iff {m : ℕ} (h : CleanAt C r m) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 2 * Real.pi / 3) :
    c ≤ intConc C r m ↔
      2 - 2 * Real.cos (Real.pi / 3 + c) ≤ dist (intApex C r m) (intApex C r (m + 1)) ^ 2 := by
  have hpi := Real.pi_pos
  have h0 := cleanAt_conc_nonneg h
  have h1 := intConc_le_two_pi_div_three C r m
  rw [(cleanAt_apex_chord h).2.1]
  have hiff := cos_le_cos_iff_of_mem
    (a := Real.pi / 3 + intConc C r m) (b := Real.pi / 3 + c)
    (by linarith) (by linarith) (by linarith) (by linarith)
  constructor
  · intro hle
    have := hiff.mpr (by linarith)
    linarith
  · intro hle
    have := hiff.mp (by linarith)
    linarith

/-- **Broken flank ⟺ strictly positive concavity:** `1 < dist q_m q_{m+1} ↔ 0 < intConc C r m`. -/
theorem cleanAt_conc_pos_iff {m : ℕ} (h : CleanAt C r m) :
    0 < intConc C r m ↔ 1 < dist (intApex C r m) (intApex C r (m + 1)) := by
  have h0 := cleanAt_conc_nonneg h
  have hflat := (cleanAt_apex_chord h).2.2
  have hge : 1 ≤ dist (intApex C r m) (intApex C r (m + 1)) :=
    M.hX (intApex_mem h.2.2) (intApex_mem h.2.1) (cleanAt_apex_chord h).1
  constructor
  · intro hpos
    rcases eq_or_lt_of_le hge with heq | hlt
    · have := hflat.mp heq.symm; linarith
    · exact hlt
  · intro hlt
    rcases eq_or_lt_of_le h0 with heq | hpos
    · have := hflat.mpr heq.symm; linarith
    · exact hpos

/-- Adjacent apices (`0`-gap): the apex angle is exactly `π/3 = 600 * ddeg` and the vertex is flat. -/
theorem cleanAt_flat_of_apex_adj {m : ℕ} (h : CleanAt C r m)
    (hadj : dist (intApex C r m) (intApex C r (m + 1)) = 1) :
    intConc C r m = 0 ∧ Real.pi / 3 + intConc C r m = (600 : ℝ) * ddeg := by
  have h0 := (cleanAt_apex_chord h).2.2.mp hadj
  exact ⟨h0, by rw [h0, add_zero, pi_div_three_eq_ddeg]⟩

/-- Apex chord `≥ √2` gives concavity `≥ π/6 = 300 * ddeg`. -/
theorem cleanAt_conc_ge_300_of_chord {m : ℕ} (h : CleanAt C r m)
    (hd : 2 ≤ dist (intApex C r m) (intApex C r (m + 1)) ^ 2) :
    (300 : ℝ) * ddeg ≤ intConc C r m := by
  have hpi := Real.pi_pos
  rw [← pi_div_six_eq_ddeg]
  refine (cleanAt_conc_ge_iff h (by linarith) (by linarith)).mpr ?_
  rw [show Real.pi / 3 + Real.pi / 6 = Real.pi / 2 by ring, Real.cos_pi_div_two]
  linarith

/-- Apex chord `≥ √3` gives concavity `≥ π/3 = 600 * ddeg`. -/
theorem cleanAt_conc_ge_600_of_chord {m : ℕ} (h : CleanAt C r m)
    (hd : 3 ≤ dist (intApex C r m) (intApex C r (m + 1)) ^ 2) :
    (600 : ℝ) * ddeg ≤ intConc C r m := by
  have hpi := Real.pi_pos
  rw [← pi_div_three_eq_ddeg]
  refine (cleanAt_conc_ge_iff h (by linarith) (by linarith)).mpr ?_
  have hcos : Real.cos (Real.pi / 3 + Real.pi / 3) = -(1 / 2) := by
    rw [show Real.pi / 3 + Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  rw [hcos]; linarith

/-- **Merged-rhombus cap:** if the fourth rhombus vertex `t = q_m + q_{m+1} - p_{m+1}` over a
degree-4 tri-tri vertex is a point of `M.X` (other than `p_{m+1}` itself), then
`0 ≤ intConc C r m ≤ π/3 = 600 * ddeg`. -/
theorem cleanAt_conc_le_600_of_merged {m : ℕ} (h : CleanAt C r m)
    (ht : intApex C r m + intApex C r (m + 1) - C.poly.v (intVert C r (m + 1)) ∈ M.X)
    (hne : intApex C r m + intApex C r (m + 1) - C.poly.v (intVert C r (m + 1)) ≠
      C.poly.v (intVert C r (m + 1))) :
    0 ≤ intConc C r m ∧ intConc C r m ≤ (600 : ℝ) * ddeg := by
  have hpi := Real.pi_pos
  have h0 := cleanAt_conc_nonneg h
  have h1 := intConc_le_two_pi_div_three C r m
  refine ⟨h0, ?_⟩
  set p := C.poly.v (intVert C r (m + 1)) with hp
  set qL := intApex C r m with hqL
  set qR := intApex C r (m + 1) with hqR
  have hdL : dist p qL = 1 := by
    have hd : dist (C.poly.v (intVert C r m)) (C.poly.v (intVert C r (m + 1))) = 1 := by
      have := C.edge_dist_one (intVert C r m); rwa [intVert_next] at this
    exact (qInt_dists hd).2
  have hdR : dist p qR = 1 := by
    have hd : dist (C.poly.v (intVert C r (m + 1))) (C.poly.v (intVert C r (m + 1 + 1))) = 1 := by
      have := C.edge_dist_one (intVert C r (m + 1)); rwa [intVert_next] at this
    exact (qInt_dists hd).1
  have hsep : 1 ≤ dist (qL + qR - p) p := M.hX ht (C.mem_X _) hne
  have hpar : dist (qL + qR - p) p ^ 2 + dist qL qR ^ 2 = 2 * dist p qL ^ 2 + 2 * dist p qR ^ 2 := by
    rw [plane_dist_sq, plane_dist_sq, plane_dist_sq, plane_dist_sq]
    simp only [PiLp.add_apply, PiLp.sub_apply]
    ring
  have hsq := (cleanAt_apex_chord h).2.1
  rw [hdL, hdR] at hpar
  have hcos : Real.cos (2 * Real.pi / 3) ≤ Real.cos (Real.pi / 3 + intConc C r m) := by
    have hc : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]
    rw [hc]; nlinarith
  have hle := (cos_le_cos_iff_of_mem
    (a := 2 * Real.pi / 3) (b := Real.pi / 3 + intConc C r m)
    (by linarith) (by linarith) (by linarith) (by linarith)).mp hcos
  rw [← pi_div_three_eq_ddeg]; linarith

/-! ## Section 2: Apex Columns on `C` (Sector Bounds, Column Laws, Free-Pair Laws) -/

/-- Upper unit neighbors of the inner apex `q_{m+1}` (over edge `m + 1`): all unit neighbors in
`M.X` other than its two base vertices `p_{m+1}`, `p_{m+2}` and the two flanking apices
`q_m`, `q_{m+2}`. -/
noncomputable def apexUpper (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (m : ℕ) :
    Finset Plane :=
  unitNbs M.X (intApex C r (m + 1)) \
    ({C.poly.v (intVert C r (m + 1)), C.poly.v (intVert C r (m + 2)), intApex C r m,
      intApex C r (m + 2)} : Finset Plane)

lemma apexUpper_mem_X {m : ℕ} {u : Plane} (hu : u ∈ apexUpper C r m) : u ∈ M.X :=
  (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).1

/-- Two points of the unit circle around `q` at local angles `a, b ∈ (0, π)` and mutual distance
`≥ 1` are separated by `|a - b| ≥ π/3`. -/
private lemma angle_sep_of_dist {q : Plane} {θ a b : ℝ} (ha0 : 0 < a) (haπ : a < Real.pi)
    (hb0 : 0 < b) (hbπ : b < Real.pi)
    (hd : 1 ≤ dist (q + uVec (θ + a)) (q + uVec (θ + b))) : Real.pi / 3 ≤ |a - b| := by
  have hpi := Real.pi_pos
  rcases lt_trichotomy a b with h | h | h
  · have hs := upper_angle_sep_pi_div_three (q := q) (θ := θ) h (by linarith) hd
    rw [abs_of_neg (by linarith)]; linarith
  · subst h; rw [dist_self] at hd; linarith
  · have hs := upper_angle_sep_pi_div_three (q := q) (θ := θ) h (by linarith)
      (by rw [dist_comm]; exact hd)
    rw [abs_of_pos (by linarith)]; linarith

/-- Three reals in `[lo, hi]` that are pairwise `δ`-separated span at least `2δ`. -/
private lemma three_sep_span {a b c δ lo hi : ℝ} (hδ : 0 < δ)
    (hab : δ ≤ |a - b|) (hac : δ ≤ |a - c|) (hbc : δ ≤ |b - c|)
    (ha : lo ≤ a ∧ a ≤ hi) (hb : lo ≤ b ∧ b ≤ hi) (hc : lo ≤ c ∧ c ≤ hi) : 2 * δ ≤ hi - lo := by
  rcases le_abs.mp hab with h1 | h1 <;> rcases le_abs.mp hac with h2 | h2 <;>
    rcases le_abs.mp hbc with h3 | h3 <;> linarith [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2]

/-- **Apex sector law on `C` (`apexUpper_sector`):** if both base vertices of the inner apex
`q_{m+1}` are degree-4 tri-tri vertices, EVERY upper unit neighbor `u` of `q_{m+1}` is
`u = q_{m+1} + uVec (walkAngle (m + 1) + α)` with `0 < α < π` and
**`π/3 - intConc C r (m + 1) ≤ α ≤ 2π/3 + intConc C r m`**. -/
theorem apexUpper_sector {m : ℕ} (hA : CleanAt C r m) (hB : CleanAt C r (m + 1)) :
    ∀ u ∈ apexUpper C r m, ∃ α : ℝ,
      u = intApex C r (m + 1) + uVec (walkAngle C (deg3Idx C r) (m + 1) + α) ∧
      0 < α ∧ α < Real.pi ∧
      Real.pi / 3 - intConc C r (m + 1) ≤ α ∧ α ≤ 2 * Real.pi / 3 + intConc C r m := by
  intro u hu
  have hpi := Real.pi_pos
  have hB1 : (unitNbs M.X (C.poly.v (shiftVert C (deg3Idx C r) (m + 2)))).card = 4 := hB.1
  have hB2 : isTriEdge M.X C (shiftVert C (deg3Idx C r) (m + 2)) := hB.2.1
  obtain ⟨α, hα0, hαπ, hrep⟩ :=
    clean_apex_upper_angle_mem_Ioo C (deg3Idx C r) m hA.1 hB1 hA.2.2 hA.2.1 hB2 u hu
  have hτL := cleanAt_conc_nonneg hA
  have hτR := cleanAt_conc_nonneg hB
  have hτL' := intConc_le_two_pi_div_three C r m
  have hτR' := intConc_le_two_pi_div_three C r (m + 1)
  rw [intConc_eq_walkAngle_sub] at hτL hτR hτL' hτR'
  have hcL := intConc_eq_walkAngle_sub C r m
  have hcR := intConc_eq_walkAngle_sub C r (m + 1)
  set θ := walkAngle C (deg3Idx C r) (m + 1) with hθ
  set θL := walkAngle C (deg3Idx C r) m with hθL
  set θR := walkAngle C (deg3Idx C r) (m + 1 + 1) with hθR
  set pL := C.poly.v (shiftVert C (deg3Idx C r) (m + 1)) with hpL
  set pR := C.poly.v (shiftVert C (deg3Idx C r) (m + 2)) with hpR
  have hq_R : qInt pL pR = pR + uVec (θ + 2 * Real.pi / 3) :=
    qInt_eq_add_uVec_right (edge_uVec_eq C (deg3Idx C r) (m + 1))
  have hq_L : qInt pL pR = pL + uVec (θ + Real.pi / 3) :=
    qInt_eq_add_uVec_left (edge_uVec_eq C (deg3Idx C r) (m + 1))
  have hqRR : intApex C r (m + 2) = pR + uVec (θR + Real.pi / 3) :=
    qInt_eq_add_uVec_left (edge_uVec_eq C (deg3Idx C r) (m + 2))
  have hqLL : intApex C r m = pL + uVec (θL + 2 * Real.pi / 3) :=
    qInt_eq_add_uVec_right (edge_uVec_eq C (deg3Idx C r) m)
  have huX : u ∈ M.X := apexUpper_mem_X hu
  have hnot := (Finset.mem_sdiff.mp hu).2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
  obtain ⟨-, -, hu_qL, hu_qR⟩ := hnot
  have hsepR : 1 ≤ dist u (intApex C r (m + 2)) := M.hX huX (intApex_mem hB.2.1) hu_qR
  have hsepL : 1 ≤ dist u (intApex C r m) := M.hX huX (intApex_mem hA.2.2) hu_qL
  refine ⟨α, hrep, hα0, hαπ, ?_, ?_⟩
  · rw [hrep, hq_R, hqRR] at hsepR
    have h := apex_neighbor_ge_alphaR (p := pR) (α_L := θ + 2 * Real.pi / 3)
      (α_R := θR + Real.pi / 3) (a := θ + α) (by linarith) (by linarith) (by linarith)
      (by linarith) hsepR
    linarith
  · rw [hrep, hq_L, hqLL] at hsepL
    have h := apex_neighbor_le_alphaL (p := pL) (α_L := θL + 2 * Real.pi / 3)
      (α_R := θ + Real.pi / 3) (b := θ + α) (by linarith) (by linarith) (by linarith)
      (by linarith) hsepL
    linarith

/-- **Column `"3"` law on `C`:** an inner apex with at least three upper unit neighbors forces
`π/3 ≤ intConc C r m + intConc C r (m + 1)` on its two base vertices. -/
theorem apexUpper_col3_conc_ge {m : ℕ} (hA : CleanAt C r m) (hB : CleanAt C r (m + 1))
    (h3 : 3 ≤ (apexUpper C r m).card) :
    Real.pi / 3 ≤ intConc C r m + intConc C r (m + 1) := by
  have hpi := Real.pi_pos
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.mp h3
  obtain ⟨a, hxr, ha0, haπ, ha_lo, ha_hi⟩ := apexUpper_sector hA hB x hx
  obtain ⟨b, hyr, hb0, hbπ, hb_lo, hb_hi⟩ := apexUpper_sector hA hB y hy
  obtain ⟨c, hzr, hc0, hcπ, hc_lo, hc_hi⟩ := apexUpper_sector hA hB z hz
  have hab := angle_sep_of_dist ha0 haπ hb0 hbπ
    (by rw [← hxr, ← hyr]; exact M.hX (apexUpper_mem_X hx) (apexUpper_mem_X hy) hxy)
  have hac := angle_sep_of_dist ha0 haπ hc0 hcπ
    (by rw [← hxr, ← hzr]; exact M.hX (apexUpper_mem_X hx) (apexUpper_mem_X hz) hxz)
  have hbc := angle_sep_of_dist hb0 hbπ hc0 hcπ
    (by rw [← hyr, ← hzr]; exact M.hX (apexUpper_mem_X hy) (apexUpper_mem_X hz) hyz)
  have hspan := three_sep_span (by linarith : (0 : ℝ) < Real.pi / 3) hab hac hbc
    ⟨ha_lo, ha_hi⟩ ⟨hb_lo, hb_hi⟩ ⟨hc_lo, hc_hi⟩
  linarith

/-- Column `"3"` in tenth-degrees: `600 * ddeg ≤ intConc C r m + intConc C r (m + 1)`. -/
theorem apexUpper_col3_conc_ge_600 {m : ℕ} (hA : CleanAt C r m) (hB : CleanAt C r (m + 1))
    (h3 : 3 ≤ (apexUpper C r m).card) :
    (600 : ℝ) * ddeg ≤ intConc C r m + intConc C r (m + 1) := by
  rw [← pi_div_three_eq_ddeg]; exact apexUpper_col3_conc_ge hA hB h3

/-- **Column `≥ 2` extremes:** an inner apex with at least two upper unit neighbors has a
right-leaning upper neighbor `s` (local angle `≤ π/3 + intConc C r m`) and a left-leaning upper
neighbor `t` (local angle `≥ 2π/3 - intConc C r (m + 1)`). -/
theorem apexUpper_two_extremes {m : ℕ} (hA : CleanAt C r m) (hB : CleanAt C r (m + 1))
    (h2 : 2 ≤ (apexUpper C r m).card) :
    ∃ s ∈ apexUpper C r m, ∃ t ∈ apexUpper C r m, ∃ a₀ a₁ : ℝ,
      s = intApex C r (m + 1) + uVec (walkAngle C (deg3Idx C r) (m + 1) + a₀) ∧
      t = intApex C r (m + 1) + uVec (walkAngle C (deg3Idx C r) (m + 1) + a₁) ∧
      (Real.pi / 3 - intConc C r (m + 1) ≤ a₀ ∧ a₀ ≤ Real.pi / 3 + intConc C r m) ∧
      (2 * Real.pi / 3 - intConc C r (m + 1) ≤ a₁ ∧ a₁ ≤ 2 * Real.pi / 3 + intConc C r m) := by
  obtain ⟨x, y, hx, hy, hxy⟩ := Finset.one_lt_card_iff.mp h2
  obtain ⟨a, hxr, ha0, haπ, ha_lo, ha_hi⟩ := apexUpper_sector hA hB x hx
  obtain ⟨b, hyr, hb0, hbπ, hb_lo, hb_hi⟩ := apexUpper_sector hA hB y hy
  have hab := angle_sep_of_dist ha0 haπ hb0 hbπ
    (by rw [← hxr, ← hyr]; exact M.hX (apexUpper_mem_X hx) (apexUpper_mem_X hy) hxy)
  rcases le_abs.mp hab with h | h
  · exact ⟨y, hy, x, hx, b, a, hyr, hxr, ⟨hb_lo, by linarith⟩, ⟨by linarith, ha_hi⟩⟩
  · exact ⟨x, hx, y, hy, a, b, hxr, hyr, ⟨ha_lo, by linarith⟩, ⟨by linarith, hb_hi⟩⟩

/-- Outer-frame lift of `GeomBook.s2_s3_half_bound` (companion of
`OuterColGeo.outer_free_tri4_arccos`): `π/6 ≤ τ_L / 2 + τ_mid + τ_R / 2`. -/
theorem outer_free_tri4_half {pPrev pK pNext : Plane} {θ τ_L τ_mid τ_R a₀ a₁ : ℝ}
    (heL : pK - pPrev = uVec θ) (heR : pNext - pK = uVec (θ - τ_mid))
    (hτL : 0 ≤ τ_L) (hτM : 0 ≤ τ_mid) (hτR : 0 ≤ τ_R)
    (ha₀_lo : Real.pi / 3 - τ_mid ≤ a₀) (ha₀_hi : a₀ ≤ Real.pi / 3 + τ_L)
    (ha₁_lo : 2 * Real.pi / 3 - τ_R ≤ a₁) (ha₁_hi : a₁ ≤ 2 * Real.pi / 3 + τ_mid)
    (hd : 1 ≤ dist (qInt pPrev pK + uVec (θ + a₀)) (qInt pK pNext + uVec ((θ - τ_mid) + a₁))) :
    Real.pi / 6 ≤ τ_L / 2 + τ_mid + τ_R / 2 := by
  rw [qInt_eq_add_uVec_right heL, qInt_eq_add_uVec_left heR] at hd
  have heq1 : (θ - τ_mid) + Real.pi / 3 = θ + (Real.pi / 3 - τ_mid) := by ring
  have heq2 : (θ - τ_mid) + a₁ = θ + (a₁ - τ_mid) := by ring
  rw [heq1, heq2, dist_rot_inv_two_uVec] at hd
  exact s2_s3_half_bound hτL hτM hτR ha₀_lo ha₀_hi (by linarith) (by linarith) hd

/-- **Phase-shift law between consecutive inner apices on `C`:** ANY upper neighbor `s` of
`q_{m+1}` and ANY distinct upper neighbor `t` of `q_{m+2}` have local angles `a₀`, `a₁` (in the
frames of edges `m + 1`, `m + 2`) with **`a₁ - a₀ ≤ 2 * intConc C r (m + 1)`**. -/
theorem apexUpper_pair_phase_shift {m : ℕ} (hA : CleanAt C r m) (hB : CleanAt C r (m + 1))
    (hD : CleanAt C r (m + 2)) {s t : Plane} (hs : s ∈ apexUpper C r m)
    (ht : t ∈ apexUpper C r (m + 1)) (hst : s ≠ t) :
    ∃ a₀ a₁ : ℝ,
      s = intApex C r (m + 1) + uVec (walkAngle C (deg3Idx C r) (m + 1) + a₀) ∧
      t = intApex C r (m + 2) + uVec (walkAngle C (deg3Idx C r) (m + 2) + a₁) ∧
      (Real.pi / 3 - intConc C r (m + 1) ≤ a₀ ∧ a₀ ≤ 2 * Real.pi / 3 + intConc C r m) ∧
      (Real.pi / 3 - intConc C r (m + 2) ≤ a₁ ∧ a₁ ≤ 2 * Real.pi / 3 + intConc C r (m + 1)) ∧
      a₁ - a₀ ≤ 2 * intConc C r (m + 1) := by
  obtain ⟨a₀, hsr, -, -, ha₀_lo, ha₀_hi⟩ := apexUpper_sector hA hB s hs
  obtain ⟨a₁, htr, -, -, ha₁_lo, ha₁_hi⟩ := apexUpper_sector hB hD t ht
  refine ⟨a₀, a₁, hsr, htr, ⟨ha₀_lo, ha₀_hi⟩, ⟨ha₁_lo, ha₁_hi⟩, ?_⟩
  have hτ0 := cleanAt_conc_nonneg hB
  have hτ1 := intConc_le_two_pi_div_three C r (m + 1)
  have hcM := intConc_eq_walkAngle_sub C r (m + 1)
  have heL := edge_uVec_eq C (deg3Idx C r) (m + 1)
  have heR := edge_uVec_eq C (deg3Idx C r) (m + 2)
  have hθ : walkAngle C (deg3Idx C r) (m + 2) =
      walkAngle C (deg3Idx C r) (m + 1) - intConc C r (m + 1) := by rw [hcM]; ring
  have hd : 1 ≤ dist s t := M.hX (apexUpper_mem_X hs) (apexUpper_mem_X ht) hst
  rw [hsr, htr, hθ] at hd
  rw [hθ] at heR
  exact outer_phase_shift_unmerged heL heR hτ0 hτ1 ha₀_lo ha₁_hi hd

/-- **Free-pair laws on `C` (`freePair_conc_ge`):** two consecutive inner apices `q_{m+1}`,
`q_{m+2}`, each with at least two upper unit neighbors and with NO shared upper neighbor
(unmerged columns), force on the three base vertices `m, m + 1, m + 2`:
* `arccos (5/6) ≤ intConc m + intConc (m + 1) + intConc (m + 2)` (sharp, `> 33.5°`),
* `π/6 ≤ intConc m / 2 + intConc (m + 1) + intConc (m + 2) / 2`. -/
theorem freePair_conc_ge {m : ℕ} (hA : CleanAt C r m) (hB : CleanAt C r (m + 1))
    (hD : CleanAt C r (m + 2))
    (h2L : 2 ≤ (apexUpper C r m).card) (h2R : 2 ≤ (apexUpper C r (m + 1)).card)
    (hdisj : Disjoint (apexUpper C r m) (apexUpper C r (m + 1))) :
    Real.arccos (5 / 6) ≤ intConc C r m + intConc C r (m + 1) + intConc C r (m + 2) ∧
    Real.pi / 6 ≤ intConc C r m / 2 + intConc C r (m + 1) + intConc C r (m + 2) / 2 := by
  obtain ⟨s, hs, -, -, a₀, -, hsr, -, ⟨ha₀_lo, ha₀_hi⟩, -⟩ := apexUpper_two_extremes hA hB h2L
  obtain ⟨-, -, t, ht, -, a₁, -, htr, -, ⟨ha₁_lo, ha₁_hi⟩⟩ := apexUpper_two_extremes hB hD h2R
  have hst : s ≠ t := fun h => Finset.disjoint_left.mp hdisj hs (h ▸ ht)
  have hτ0 := cleanAt_conc_nonneg hA
  have hτ1 := cleanAt_conc_nonneg hB
  have hτ2 := cleanAt_conc_nonneg hD
  have hcM := intConc_eq_walkAngle_sub C r (m + 1)
  have heL := edge_uVec_eq C (deg3Idx C r) (m + 1)
  have heR := edge_uVec_eq C (deg3Idx C r) (m + 2)
  have hθ : walkAngle C (deg3Idx C r) (m + 2) =
      walkAngle C (deg3Idx C r) (m + 1) - intConc C r (m + 1) := by rw [hcM]; ring
  have hd : 1 ≤ dist s t := M.hX (apexUpper_mem_X hs) (apexUpper_mem_X ht) hst
  rw [hsr, htr, hθ] at hd
  rw [hθ] at heR
  exact ⟨outer_free_tri4_arccos heL heR hτ0 hτ1 hτ2 ha₀_lo ha₀_hi ha₁_lo ha₁_hi hd,
    outer_free_tri4_half heL heR hτ0 hτ1 hτ2 ha₀_lo ha₀_hi ha₁_lo ha₁_hi hd⟩

/-- Free pair in tenth-degrees: `335 * ddeg < intConc m + intConc (m + 1) + intConc (m + 2)` and
`300 * ddeg ≤ intConc m / 2 + intConc (m + 1) + intConc (m + 2) / 2`. -/
theorem freePair_conc_gt_335 {m : ℕ} (hA : CleanAt C r m) (hB : CleanAt C r (m + 1))
    (hD : CleanAt C r (m + 2))
    (h2L : 2 ≤ (apexUpper C r m).card) (h2R : 2 ≤ (apexUpper C r (m + 1)).card)
    (hdisj : Disjoint (apexUpper C r m) (apexUpper C r (m + 1))) :
    (335 : ℝ) * ddeg < intConc C r m + intConc C r (m + 1) + intConc C r (m + 2) ∧
    (300 : ℝ) * ddeg ≤ intConc C r m / 2 + intConc C r (m + 1) + intConc C r (m + 2) / 2 := by
  obtain ⟨h1, h2⟩ := freePair_conc_ge hA hB hD h2L h2R hdisj
  exact ⟨lt_of_lt_of_le arccos_five_sixths_gt_335_ddeg h1, by rw [← pi_div_six_eq_ddeg]; exact h2⟩

/-- **Column `"0"` law on `C`:** an inner apex with NO upper unit neighbor has a flat flank:
`intConc C r m = 0 ∨ intConc C r (m + 1) = 0`. -/
theorem apexUpper_empty_flat {m : ℕ} (hA : CleanAt C r m) (hB : CleanAt C r (m + 1))
    (h0 : (apexUpper C r m).card = 0) : intConc C r m = 0 ∨ intConc C r (m + 1) = 0 := by
  have hB1 : (unitNbs M.X (C.poly.v (shiftVert C (deg3Idx C r) (m + 2)))).card = 4 := hB.1
  have hB2 : isTriEdge M.X C (shiftVert C (deg3Idx C r) (m + 2)) := hB.2.1
  have hcls := (clean_apex_upper_classify C (deg3Idx C r) m hA.1 hB1 hA.2.2 hA.2.1 hB2).2.1 h0
  rcases hcls with h | h
  · exact Or.inl ((cleanAt_apex_chord hA).2.2.mp (by rw [dist_comm]; exact h))
  · exact Or.inr ((cleanAt_apex_chord hB).2.2.mp h)

/-- Contrapositive of the column `"0"` law: an inner apex between two BROKEN flanks has an upper
unit neighbor. -/
theorem apexUpper_nonempty_of_broken {m : ℕ} (hA : CleanAt C r m) (hB : CleanAt C r (m + 1))
    (hL : 0 < intConc C r m) (hR : 0 < intConc C r (m + 1)) : (apexUpper C r m).Nonempty := by
  rw [← Finset.card_pos]
  by_contra hc
  rcases apexUpper_empty_flat hA hB (by omega) with h | h <;> linarith

/-- At most three upper unit neighbors at an inner apex. -/
theorem apexUpper_card_le_three {m : ℕ} (hA : CleanAt C r m) (hB : CleanAt C r (m + 1)) :
    (apexUpper C r m).card ≤ 3 := by
  have hB1 : (unitNbs M.X (C.poly.v (shiftVert C (deg3Idx C r) (m + 2)))).card = 4 := hB.1
  have hB2 : isTriEdge M.X C (shiftVert C (deg3Idx C r) (m + 2)) := hB.2.1
  exact (clean_apex_upper_classify C (deg3Idx C r) m hA.1 hB1 hA.2.2 hA.2.1 hB2).1

/-- **Degree formula between two broken flanks:** if both base vertices of the inner apex
`q_{m+1}` are strictly concave (neither flanking apex is adjacent to `q_{m+1}`), then
`(apexUpper C r m).card + 2 = deg q_{m+1}`. -/
theorem apexUpper_card_add_two_of_broken {m : ℕ} (hA : CleanAt C r m) (hB : CleanAt C r (m + 1))
    (hL : 0 < intConc C r m) (hR : 0 < intConc C r (m + 1)) :
    (apexUpper C r m).card + 2 = (unitNbs M.X (intApex C r (m + 1))).card := by
  have hB1 : (unitNbs M.X (C.poly.v (shiftVert C (deg3Idx C r) (m + 2)))).card = 4 := hB.1
  have hB2 : isTriEdge M.X C (shiftVert C (deg3Idx C r) (m + 2)) := hB.2.1
  obtain ⟨-, -, -, -, -, ⟨hpLq, hpRq⟩, -, -, hpLR, -⟩ :=
    clean_apex_frame C (deg3Idx C r) m hA.1 hB1 hA.2.2 hA.2.1 hB2
  have hdL : 1 < dist (intApex C r m) (intApex C r (m + 1)) := (cleanAt_conc_pos_iff hA).mp hL
  have hdR : 1 < dist (intApex C r (m + 1)) (intApex C r (m + 1 + 1)) :=
    (cleanAt_conc_pos_iff hB).mp hR
  have hinter : unitNbs M.X (intApex C r (m + 1)) ∩
      ({C.poly.v (intVert C r (m + 1)), C.poly.v (intVert C r (m + 2)), intApex C r m,
        intApex C r (m + 2)} : Finset Plane) =
      {C.poly.v (intVert C r (m + 1)), C.poly.v (intVert C r (m + 2))} := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, rfl | rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · have := (Finset.mem_filter.mp hx).2
        rw [dist_comm] at this; linarith
      · have := (Finset.mem_filter.mp hx).2
        linarith
    · rintro (rfl | rfl)
      · exact ⟨hpLq, Or.inl rfl⟩
      · exact ⟨hpRq, Or.inr (Or.inl rfl)⟩
  have hsplit := Finset.card_sdiff_add_card_inter (unitNbs M.X (intApex C r (m + 1)))
    ({C.poly.v (intVert C r (m + 1)), C.poly.v (intVert C r (m + 2)), intApex C r m,
      intApex C r (m + 2)} : Finset Plane)
  have hpLR' : C.poly.v (intVert C r (m + 1)) ≠ C.poly.v (intVert C r (m + 2)) := hpLR
  rw [hinter, Finset.card_pair hpLR'] at hsplit
  exact hsplit

/-- **Degree-5 apex between two broken flanks is a column `"3"`:**
`600 * ddeg ≤ intConc C r m + intConc C r (m + 1)` straight from the degree of `q_{m+1}`. -/
theorem apex_deg_ge_five_broken_conc_ge_600 {m : ℕ} (hA : CleanAt C r m)
    (hB : CleanAt C r (m + 1)) (hL : 0 < intConc C r m) (hR : 0 < intConc C r (m + 1))
    (hdeg : 5 ≤ (unitNbs M.X (intApex C r (m + 1))).card) :
    (600 : ℝ) * ddeg ≤ intConc C r m + intConc C r (m + 1) := by
  have h := apexUpper_card_add_two_of_broken hA hB hL hR
  exact apexUpper_col3_conc_ge_600 hA hB (by omega)

/-- A degree-`≥ 4` apex between two broken flanks has at least two upper unit neighbors. -/
theorem apexUpper_card_ge_two_of_broken {m : ℕ} (hA : CleanAt C r m)
    (hB : CleanAt C r (m + 1)) (hL : 0 < intConc C r m) (hR : 0 < intConc C r (m + 1))
    (hdeg : 4 ≤ (unitNbs M.X (intApex C r (m + 1))).card) : 2 ≤ (apexUpper C r m).card := by
  have h := apexUpper_card_add_two_of_broken hA hB hL hR
  omega

/-- In the plane, a vector orthogonal to two non-zero mutually orthogonal vectors vanishes. -/
private lemma perp_perp_zero {d0 d1 t0 t1 s0 s1 : ℝ} (hD : 0 < d0 ^ 2 + d1 ^ 2)
    (hT : 0 < t0 ^ 2 + t1 ^ 2) (hE1 : t0 * d0 + t1 * d1 = 0) (hE2 : s0 * d0 + s1 * d1 = 0)
    (hE3 : s0 * t0 + s1 * t1 = 0) : s0 = 0 ∧ s1 = 0 := by
  have hs0 : s0 * (d0 ^ 2 + d1 ^ 2) = d1 * (s0 * d1 - s1 * d0) := by linear_combination d0 * hE2
  have hs1 : s1 * (d0 ^ 2 + d1 ^ 2) = -d0 * (s0 * d1 - s1 * d0) := by linear_combination d1 * hE2
  have ht0 : t0 * (d0 ^ 2 + d1 ^ 2) = d1 * (t0 * d1 - t1 * d0) := by linear_combination d0 * hE1
  have ht1 : t1 * (d0 ^ 2 + d1 ^ 2) = -d0 * (t0 * d1 - t1 * d0) := by linear_combination d1 * hE1
  have hml : (s0 * d1 - s1 * d0) * (t0 * d1 - t1 * d0) = 0 := by
    linear_combination (d0 ^ 2 + d1 ^ 2) * hE3 - (t0 * d0 + t1 * d1) * hE2
  have hl : t0 * d1 - t1 * d0 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at ht0 ht1
    have a0 : t0 = 0 := by
      rcases mul_eq_zero.mp ht0 with h | h
      · exact h
      · exact absurd h (ne_of_gt hD)
    have a1 : t1 = 0 := by
      rcases mul_eq_zero.mp ht1 with h | h
      · exact h
      · exact absurd h (ne_of_gt hD)
    rw [a0, a1] at hT
    norm_num at hT
  have hm : s0 * d1 - s1 * d0 = 0 := by
    rcases mul_eq_zero.mp hml with h | h
    · exact h
    · exact absurd h hl
  rw [hm, mul_zero] at hs0 hs1
  constructor
  · rcases mul_eq_zero.mp hs0 with h | h
    · exact h
    · exact absurd h (ne_of_gt hD)
  · rcases mul_eq_zero.mp hs1 with h | h
    · exact h
    · exact absurd h (ne_of_gt hD)

/-- Two distinct points `u ≠ p` at unit distance from both of two distinct centres `a ≠ b` are
mirror images across the line `ab`: `u = a + b - p`. -/
private lemma two_circle_reflect {a b u p : Plane} (hab : a ≠ b)
    (hua : dist u a = 1) (hub : dist u b = 1) (hpa : dist p a = 1) (hpb : dist p b = 1)
    (hup : u ≠ p) : u = a + b - p := by
  have h1 := plane_dist_sq u a
  have h2 := plane_dist_sq u b
  have h3 := plane_dist_sq p a
  have h4 := plane_dist_sq p b
  rw [hua] at h1; rw [hub] at h2; rw [hpa] at h3; rw [hpb] at h4
  have hD : 0 < (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 := by
    have h := plane_dist_sq b a
    have hpos : 0 < dist b a := dist_pos.mpr (Ne.symm hab)
    nlinarith
  have hT : 0 < (u 0 - p 0) ^ 2 + (u 1 - p 1) ^ 2 := by
    have h := plane_dist_sq u p
    have hpos : 0 < dist u p := dist_pos.mpr hup
    nlinarith
  have hE1 : (u 0 - p 0) * (b 0 - a 0) + (u 1 - p 1) * (b 1 - a 1) = 0 := by
    linear_combination (-1 / 2) * h1 + (1 / 2) * h2 + (1 / 2) * h3 - (1 / 2) * h4
  have hE2 : (u 0 + p 0 - a 0 - b 0) * (b 0 - a 0) + (u 1 + p 1 - a 1 - b 1) * (b 1 - a 1) = 0 := by
    linear_combination (-1 / 2) * h1 + (1 / 2) * h2 - (1 / 2) * h3 + (1 / 2) * h4
  have hE3 : (u 0 + p 0 - a 0 - b 0) * (u 0 - p 0) + (u 1 + p 1 - a 1 - b 1) * (u 1 - p 1) = 0 := by
    linear_combination (-1 / 2) * h1 - (1 / 2) * h2 + (1 / 2) * h3 + (1 / 2) * h4
  obtain ⟨hs0z, hs1z⟩ := perp_perp_zero hD hT hE1 hE2 hE3
  ext c; fin_cases c
  · simp only [PiLp.add_apply, PiLp.sub_apply]
    simp; linarith
  · simp only [PiLp.add_apply, PiLp.sub_apply]
    simp; linarith

/-- **Merged-column characterization:** a common upper neighbor of the consecutive inner apices
`q_{m+1}`, `q_{m+2}` is exactly the fourth rhombus vertex `q_{m+1} + q_{m+2} - p_{m+2}`. -/
theorem apexUpper_inter_eq_rhombus {m : ℕ} (hB : CleanAt C r (m + 1)) {u : Plane}
    (hu : u ∈ apexUpper C r m) (hu' : u ∈ apexUpper C r (m + 1)) :
    u = intApex C r (m + 1) + intApex C r (m + 2) - C.poly.v (intVert C r (m + 2)) := by
  have hd1 : dist (intApex C r (m + 1)) u = 1 :=
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).2
  have hd2 : dist (intApex C r (m + 2)) u = 1 :=
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu').1).2
  have hnot := (Finset.mem_sdiff.mp hu).2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
  have hup : u ≠ C.poly.v (intVert C r (m + 2)) := hnot.2.1
  have hpa : dist (C.poly.v (intVert C r (m + 2))) (intApex C r (m + 1)) = 1 := by
    have hd : dist (C.poly.v (intVert C r (m + 1))) (C.poly.v (intVert C r (m + 1 + 1))) = 1 := by
      have := C.edge_dist_one (intVert C r (m + 1)); rwa [intVert_next] at this
    exact (qInt_dists hd).2
  have hpb : dist (C.poly.v (intVert C r (m + 2))) (intApex C r (m + 2)) = 1 := by
    have hd : dist (C.poly.v (intVert C r (m + 2))) (C.poly.v (intVert C r (m + 2 + 1))) = 1 := by
      have := C.edge_dist_one (intVert C r (m + 2)); rwa [intVert_next] at this
    exact (qInt_dists hd).1
  exact two_circle_reflect (cleanAt_apex_chord hB).1 (by rw [dist_comm]; exact hd1)
    (by rw [dist_comm]; exact hd2) hpa hpb hup

/-- **Unmerged columns from an absent rhombus vertex:** if `q_{m+1} + q_{m+2} - p_{m+2} ∉ M.X`,
the upper-neighbor sets of the consecutive inner apices `q_{m+1}`, `q_{m+2}` are disjoint. -/
theorem apexUpper_disjoint_of_rhombus_not_mem {m : ℕ} (hB : CleanAt C r (m + 1))
    (ht : intApex C r (m + 1) + intApex C r (m + 2) - C.poly.v (intVert C r (m + 2)) ∉ M.X) :
    Disjoint (apexUpper C r m) (apexUpper C r (m + 1)) :=
  Finset.disjoint_left.mpr fun _ hu hu' =>
    ht (apexUpper_inter_eq_rhombus hB hu hu' ▸ apexUpper_mem_X hu)

/-! ## Section 3: Disjoint-Support Concavity Credits & Concrete Zone Bounds -/

/-- `ConcCredit C r S c`: every `j ∈ S` is a degree-4 tri-tri interior vertex of `r` and the total
concavity `∑ j ∈ S, (polyAngle - π)` is at least `c`. Exactly the `(hq, hconc)` pair consumed by the
three-zone bounds of `OuterNodeSpec` / `OuterStripClass`. -/
def ConcCredit (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (S : Finset (Fin (intLen C r - 1))) (c : ℝ) : Prop :=
  (∀ j ∈ S, Deg4TriTri C r j) ∧
  c ≤ ∑ j ∈ S, (C.poly.polyAngle (intVert C r (j.val + 1)) - Real.pi)

namespace ConcCredit

variable {S S₁ S₂ : Finset (Fin (intLen C r - 1))} {c c₁ c₂ : ℝ}

theorem empty : ConcCredit C r ∅ 0 :=
  ⟨fun j hj => absurd hj (Finset.notMem_empty j), by simp⟩

theorem mono (h : ConcCredit C r S c) {c' : ℝ} (hc : c' ≤ c) : ConcCredit C r S c' :=
  ⟨h.1, le_trans hc h.2⟩

/-- Disjoint supports add. -/
theorem union (h₁ : ConcCredit C r S₁ c₁) (h₂ : ConcCredit C r S₂ c₂) (hd : Disjoint S₁ S₂) :
    ConcCredit C r (S₁ ∪ S₂) (c₁ + c₂) := by
  refine ⟨fun j hj => ?_, ?_⟩
  · rcases Finset.mem_union.mp hj with h | h
    · exact h₁.1 j h
    · exact h₂.1 j h
  · rw [Finset.sum_union hd]; linarith [h₁.2, h₂.2]

/-- The total concavity of a credit support is non-negative. -/
theorem sum_nonneg (h : ConcCredit C r S c) :
    0 ≤ ∑ j ∈ S, (C.poly.polyAngle (intVert C r (j.val + 1)) - Real.pi) :=
  Finset.sum_nonneg fun j hj => cleanAt_conc_nonneg (h.1 j hj)

end ConcCredit

/-- Window `[lo, lo + len)` of interior-vertex indices of `r`. -/
noncomputable def win (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (lo len : ℕ) :
    Finset (Fin (intLen C r - 1)) :=
  Finset.univ.filter (fun j => lo ≤ j.val ∧ j.val < lo + len)

lemma mem_win {lo len : ℕ} {j : Fin (intLen C r - 1)} :
    j ∈ win C r lo len ↔ lo ≤ j.val ∧ j.val < lo + len := by
  unfold win
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

lemma win_disjoint {lo₁ len₁ lo₂ len₂ : ℕ} (h : lo₁ + len₁ ≤ lo₂) :
    Disjoint (win C r lo₁ len₁) (win C r lo₂ len₂) :=
  Finset.disjoint_left.mpr fun j h1 h2 => by
    have a := mem_win.mp h1
    have b := mem_win.mp h2
    omega

lemma win_subset {lo len lo' len' : ℕ} (h1 : lo' ≤ lo) (h2 : lo + len ≤ lo' + len') :
    win C r lo len ⊆ win C r lo' len' := fun j hj => by
  have a := mem_win.mp hj
  exact mem_win.mpr ⟨by omega, by omega⟩

/-- Re-indexing of a window sum by `Finset.range`. -/
lemma sum_win (lo len : ℕ) (hle : lo + len ≤ intLen C r - 1) (g : ℕ → ℝ) :
    ∑ j ∈ win C r lo len, g j.val = ∑ i ∈ Finset.range len, g (lo + i) := by
  refine Finset.sum_bij (fun j _ => j.val - lo) (fun j hj => ?_) (fun a ha b hb hab => ?_)
    (fun i hi => ?_) (fun j hj => ?_)
  · have h := mem_win.mp hj
    exact Finset.mem_range.mpr (by omega)
  · have h1 := mem_win.mp ha
    have h2 := mem_win.mp hb
    have hab' : a.val - lo = b.val - lo := hab
    exact Fin.ext (by omega)
  · have h := Finset.mem_range.mp hi
    exact ⟨⟨lo + i, by omega⟩, mem_win.mpr ⟨Nat.le_add_right _ _, by show lo + i < lo + len; omega⟩,
      by show lo + i - lo = i; omega⟩
  · have h := mem_win.mp hj
    show g j.val = g (lo + (j.val - lo))
    congr 1; omega

/-- **Window credit:** a window of degree-4 tri-tri vertices with total concavity `≥ c`. -/
theorem concCredit_window {lo len : ℕ} (hle : lo + len ≤ intLen C r - 1)
    (hq : ∀ k, lo ≤ k → k < lo + len → CleanAt C r k) {c : ℝ}
    (hc : c ≤ ∑ i ∈ Finset.range len, intConc C r (lo + i)) :
    ConcCredit C r (win C r lo len) c := by
  refine ⟨fun j hj => hq j.val (mem_win.mp hj).1 (mem_win.mp hj).2, ?_⟩
  have h := sum_win (C := C) (r := r) lo len hle (intConc C r)
  exact le_trans hc (le_of_eq h.symm)

/-- **Single-vertex credit:** the exact concavity of one degree-4 tri-tri vertex. -/
theorem concCredit_single {m : ℕ} (hle : m + 1 ≤ intLen C r - 1) (h : CleanAt C r m) :
    ConcCredit C r (win C r m 1) (intConc C r m) :=
  concCredit_window hle (fun k h1 h2 => by have : k = m := by omega
                                           subst this; exact h) (by simp)

/-- Graph-geometric column `"3"` configuration at interior index `m`: both base vertices of the
inner apex `q_{m+1}` are degree-4 tri-tri and the apex has `≥ 3` upper unit neighbors. -/
def Col3At (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (m : ℕ) : Prop :=
  CleanAt C r m ∧ CleanAt C r (m + 1) ∧ 3 ≤ (apexUpper C r m).card

/-- Graph-geometric free-pair configuration at interior index `m`: three consecutive degree-4
tri-tri vertices whose two inner apices `q_{m+1}`, `q_{m+2}` have `≥ 2` upper unit neighbors each
and no shared one (unmerged columns). -/
def FreePairAt (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (m : ℕ) : Prop :=
  CleanAt C r m ∧ CleanAt C r (m + 1) ∧ CleanAt C r (m + 2) ∧
  2 ≤ (apexUpper C r m).card ∧ 2 ≤ (apexUpper C r (m + 1)).card ∧
  Disjoint (apexUpper C r m) (apexUpper C r (m + 1))

/-- Column `"3"` from pure degree data: a degree-`≥ 5` inner apex between two broken flanks. -/
theorem col3At_of_deg {m : ℕ} (hA : CleanAt C r m) (hB : CleanAt C r (m + 1))
    (hL : 0 < intConc C r m) (hR : 0 < intConc C r (m + 1))
    (hdeg : 5 ≤ (unitNbs M.X (intApex C r (m + 1))).card) : Col3At C r m := by
  have h := apexUpper_card_add_two_of_broken hA hB hL hR
  exact ⟨hA, hB, by omega⟩

/-- Free pair from pure degree data: three consecutive broken degree-4 tri-tri vertices whose two
inner apices have degree `≥ 4` and whose rhombus vertex `q_{m+1} + q_{m+2} - p_{m+2}` is absent. -/
theorem freePairAt_of_deg {m : ℕ} (hA : CleanAt C r m) (hB : CleanAt C r (m + 1))
    (hD : CleanAt C r (m + 2))
    (h0 : 0 < intConc C r m) (h1 : 0 < intConc C r (m + 1)) (h2 : 0 < intConc C r (m + 2))
    (hdegL : 4 ≤ (unitNbs M.X (intApex C r (m + 1))).card)
    (hdegR : 4 ≤ (unitNbs M.X (intApex C r (m + 2))).card)
    (ht : intApex C r (m + 1) + intApex C r (m + 2) - C.poly.v (intVert C r (m + 2)) ∉ M.X) :
    FreePairAt C r m :=
  ⟨hA, hB, hD, apexUpper_card_ge_two_of_broken hA hB h0 h1 hdegL,
    apexUpper_card_ge_two_of_broken hB hD h1 h2 hdegR,
    apexUpper_disjoint_of_rhombus_not_mem hB ht⟩

/-- **Column `"3"` credit (`ch2B`):** `600 * ddeg` on the window `[m, m + 2)`. -/
theorem concCredit_col3 {m : ℕ} (hle : m + 2 ≤ intLen C r - 1) (h : Col3At C r m) :
    ConcCredit C r (win C r m 2) ((600 : ℝ) * ddeg) := by
  refine concCredit_window hle (fun k h1 h2 => ?_) ?_
  · rcases (by omega : k = m ∨ k = m + 1) with rfl | rfl
    · exact h.1
    · exact h.2.1
  · have hc := apexUpper_col3_conc_ge_600 h.1 h.2.1 h.2.2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
    exact hc

/-- **Free-pair credit (`bf` / `h1`), sharp form:** `arccos (5/6)` on the window `[m, m + 3)`. -/
theorem concCredit_freePair_arccos {m : ℕ} (hle : m + 3 ≤ intLen C r - 1) (h : FreePairAt C r m) :
    ConcCredit C r (win C r m 3) (Real.arccos (5 / 6)) := by
  obtain ⟨hA, hB, hD, h2L, h2R, hdisj⟩ := h
  refine concCredit_window hle (fun k h1 h2 => ?_) ?_
  · rcases (by omega : k = m ∨ k = m + 1 ∨ k = m + 2) with rfl | rfl | rfl
    · exact hA
    · exact hB
    · exact hD
  · have hc := (freePair_conc_ge hA hB hD h2L h2R hdisj).1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
    exact hc

/-- **Free-pair credit in tenth-degrees:** `335 * ddeg` on the window `[m, m + 3)`. -/
theorem concCredit_freePair {m : ℕ} (hle : m + 3 ≤ intLen C r - 1) (h : FreePairAt C r m) :
    ConcCredit C r (win C r m 3) ((335 : ℝ) * ddeg) :=
  (concCredit_freePair_arccos hle h).mono (le_of_lt arccos_five_sixths_gt_335_ddeg)

/-- **`1τ` credit:** two free pairs centred two vertices apart (`m` and `m + 2`) share only the
half-weighted vertex `m + 2`, giving `600 * ddeg` on the window `[m, m + 5)`. -/
theorem concCredit_oneTau {m : ℕ} (hle : m + 5 ≤ intLen C r - 1)
    (h₁ : FreePairAt C r m) (h₂ : FreePairAt C r (m + 2)) :
    ConcCredit C r (win C r m 5) ((600 : ℝ) * ddeg) := by
  obtain ⟨hA, hB, hD, h2L, h2R, hdisj⟩ := h₁
  obtain ⟨-, hE, hF, h2L', h2R', hdisj'⟩ := h₂
  refine concCredit_window hle (fun k h1 h2 => ?_) ?_
  · rcases (by omega : k = m ∨ k = m + 1 ∨ k = m + 2 ∨ k = m + 3 ∨ k = m + 4) with
      rfl | rfl | rfl | rfl | rfl
    · exact hA
    · exact hB
    · exact hD
    · exact hE
    · exact hF
  · have hc1 := (freePair_conc_ge hA hB hD h2L h2R hdisj).2
    have hc2 : Real.pi / 6 ≤
        intConc C r (m + 2) / 2 + intConc C r (m + 3) + intConc C r (m + 4) / 2 :=
      (freePair_conc_ge hD hE hF h2L' h2R' hdisj').2
    have n0 := cleanAt_conc_nonneg hA
    have n4 : 0 ≤ intConc C r (m + 4) := cleanAt_conc_nonneg hF
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
    rw [← pi_div_three_eq_ddeg]
    linarith

/-- **`d2b` credit (`ch2A`):** two free pairs with disjoint windows `[m, m + 3)` and
`[m + 3 + g, m + 6 + g)` give `671 * ddeg < 2 arccos (5/6)`. -/
theorem concCredit_twoFree {m g : ℕ} (hle : m + (6 + g) ≤ intLen C r - 1)
    (h₁ : FreePairAt C r m) (h₂ : FreePairAt C r (m + 3 + g)) :
    ConcCredit C r (win C r m 3 ∪ win C r (m + 3 + g) 3) ((671 : ℝ) * ddeg) := by
  have hu := (concCredit_freePair_arccos (by omega) h₁).union
    (concCredit_freePair_arccos (by omega) h₂) (win_disjoint (by omega))
  exact hu.mono (by linarith [two_arccos_five_sixths_gt_671_ddeg])

/-- **Wide-chord single-vertex credits:** apex chord `≥ √2` gives `300 * ddeg`, `≥ √3` gives
`600 * ddeg`, on the single vertex `m`. -/
theorem concCredit_chord300 {m : ℕ} (hle : m + 1 ≤ intLen C r - 1) (h : CleanAt C r m)
    (hd : 2 ≤ dist (intApex C r m) (intApex C r (m + 1)) ^ 2) :
    ConcCredit C r (win C r m 1) ((300 : ℝ) * ddeg) :=
  (concCredit_single hle h).mono (cleanAt_conc_ge_300_of_chord h hd)

theorem concCredit_chord600 {m : ℕ} (hle : m + 1 ≤ intLen C r - 1) (h : CleanAt C r m)
    (hd : 3 ≤ dist (intApex C r m) (intApex C r (m + 1)) ^ 2) :
    ConcCredit C r (win C r m 1) ((600 : ℝ) * ddeg) :=
  (concCredit_single hle h).mono (cleanAt_conc_ge_600_of_chord h hd)

/-! ### 3.2 Three-zone bounds for every structural family -/

/-- **Parametric three-zone bound by a defect-count lower bound:** if the defect count of `r` is at
least `n`, pairwise-disjoint credits `cL, cM, cR` give
`intervalTurn C r + cL + cR ≤ (600 - 600 * n) * ddeg - cM`. -/
theorem turn_add_credits_le_of_le_defectSum (n : ℕ)
    (hsum : n ≤ intDeg5Card C r + 2 * intDeg6Card C r + intNonTriCard C r)
    {SL SM SR : Finset (Fin (intLen C r - 1))} {cL cM cR : ℝ}
    (hL : ConcCredit C r SL cL) (hM : ConcCredit C r SM cM) (hR : ConcCredit C r SR cR)
    (hLM : Disjoint SL SM) (hLR : Disjoint SL SR) (hMR : Disjoint SM SR) :
    intervalTurn C r + cL + cR ≤ ((600 - 600 * (n : ℤ) : ℤ) : ℝ) * ddeg - cM := by
  have h := intervalTurn_add_flanks_le_of_disjoint C r SL SM SR cL cM cR hLM hLR hMR
    hL.1 hM.1 hR.1 hL.2 hM.2 hR.2
  have hn : (n : ℝ) ≤
      ((intDeg5Card C r + 2 * intDeg6Card C r + intNonTriCard C r : ℕ) : ℝ) := by
    exact_mod_cast hsum
  obtain ⟨N, hN⟩ : ∃ N : ℝ,
      N = ((intDeg5Card C r + 2 * intDeg6Card C r + intNonTriCard C r : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hN] at h hn
  rw [pi_div_three_eq_ddeg] at h
  have hprod : 0 ≤ (N - (n : ℝ)) * ddeg := mul_nonneg (sub_nonneg.mpr hn) (le_of_lt ddeg_pos)
  push_cast
  nlinarith [h, hprod]

/-- **Master zone bound:** on EVERY structural family, pairwise-disjoint concavity credits satisfy
`intervalTurn C r + cL + cR ≤ tag.baseW * ddeg - cM`. -/
theorem family_turn_add_credits_le {tag : FamilyTag} (h : IntervalNodeFamily C r tag)
    {SL SM SR : Finset (Fin (intLen C r - 1))} {cL cM cR : ℝ}
    (hL : ConcCredit C r SL cL) (hM : ConcCredit C r SM cM) (hR : ConcCredit C r SR cR)
    (hLM : Disjoint SL SM) (hLR : Disjoint SL SR) (hMR : Disjoint SM SR) :
    intervalTurn C r + cL + cR ≤ (tag.baseW : ℝ) * ddeg - cM := by
  have key : ∀ n : ℕ, n ≤ intDeg5Card C r + 2 * intDeg6Card C r + intNonTriCard C r →
      intervalTurn C r + cL + cR ≤ ((600 - 600 * (n : ℤ) : ℤ) : ℝ) * ddeg - cM :=
    fun n hn => turn_add_credits_le_of_le_defectSum n hn hL hM hR hLM hLR hMR
  cases h with
  | triD1 _ _ =>
    have h0 := key 0 (Nat.zero_le _)
    simp only [FamilyTag.baseW]; push_cast at h0 ⊢; linarith
  | m1Edge hlen hnt =>
    have hz : ∀ (S : Finset (Fin (intLen C r - 1))) (c : ℝ), ConcCredit C r S c → c ≤ 0 := by
      intro S c hc
      have h0 : ∑ j ∈ S, (C.poly.polyAngle (intVert C r (j.val + 1)) - Real.pi) = 0 :=
        Finset.sum_eq_zero (fun j _ => absurd j.isLt (by omega))
      linarith [hc.2]
    have ht := IntervalNodeFamily.turn_le (IntervalNodeFamily.m1Edge hlen hnt)
    simp only [FamilyTag.baseW] at ht ⊢
    linarith [hz _ _ hL, hz _ _ hM, hz _ _ hR]
  | cleanStrip _ _ _ =>
    have h0 := key 0 (Nat.zero_le _)
    simp only [FamilyTag.baseW]; push_cast at h0 ⊢; linarith
  | E5_5 _ _ _ h5 htri =>
    have h0 := key 1 (le_of_eq (defectSum_singleDeg5 h5 htri).symm)
    simp only [FamilyTag.baseW]; push_cast at h0 ⊢; linarith
  | A5 _ _ _ h5 htri =>
    have h0 := key 1 (le_of_eq (defectSum_singleDeg5 h5 htri).symm)
    simp only [FamilyTag.baseW]; push_cast at h0 ⊢; linarith
  | m5e _ _ _ h5 htri =>
    have h0 := key 1 (le_of_eq (defectSum_singleDeg5 h5 htri).symm)
    simp only [FamilyTag.baseW]; push_cast at h0 ⊢; linarith
  | m5i _ _ _ _ h5 htri =>
    have h0 := key 1 (le_of_eq (defectSum_singleDeg5 h5 htri).symm)
    simp only [FamilyTag.baseW]; push_cast at h0 ⊢; linarith
  | Ent_5 _ _ _ hdeg4 hnt =>
    have h0 := key 1 (le_of_eq (defectSum_singleNonTri hdeg4 hnt).symm)
    simp only [FamilyTag.baseW]; push_cast at h0 ⊢; linarith
  | E5_nt _ _ _ hdeg4 hnt =>
    have h0 := key 1 (le_of_eq (defectSum_singleNonTri hdeg4 hnt).symm)
    simp only [FamilyTag.baseW]; push_cast at h0 ⊢; linarith
  | Ant _ _ _ hdeg4 hnt =>
    have h0 := key 1 (le_of_eq (defectSum_singleNonTri hdeg4 hnt).symm)
    simp only [FamilyTag.baseW]; push_cast at h0 ⊢; linarith
  | mnte _ _ _ hdeg4 hnt =>
    have h0 := key 1 (le_of_eq (defectSum_singleNonTri hdeg4 hnt).symm)
    simp only [FamilyTag.baseW]; push_cast at h0 ⊢; linarith
  | mnti _ _ _ _ hdeg4 hnt =>
    have h0 := key 1 (le_of_eq (defectSum_singleNonTri hdeg4 hnt).symm)
    simp only [FamilyTag.baseW]; push_cast at h0 ⊢; linarith
  | doubleDefect _ hsum =>
    have h0 := key 2 (le_of_eq hsum.symm)
    simp only [FamilyTag.baseW]; push_cast at h0 ⊢; linarith
  | highDefect _ hsum =>
    have h0 := key 3 hsum
    simp only [FamilyTag.baseW]; push_cast at h0 ⊢; linarith

/-! ### 3.3 Concrete flank kinds read off the graph -/

/-- Concrete graph-geometric credit configurations (in tenth-degrees) available on a window of
consecutive degree-4 tri-tri interior vertices. -/
inductive FlankKind
  | none
  | chord300
  | chord600
  | col3
  | freePair
  | oneTau
  | twoFree (gap : ℕ)
  deriving DecidableEq, Repr

namespace FlankKind

/-- Credit (tenth-degrees) of a flank kind. -/
def credit : FlankKind → ℤ
  | none => 0
  | chord300 => 300
  | chord600 => 600
  | col3 => 600
  | freePair => 335
  | oneTau => 600
  | twoFree _ => 671

/-- Number of consecutive interior vertices consumed by a flank kind. -/
def len : FlankKind → ℕ
  | none => 0
  | chord300 => 1
  | chord600 => 1
  | col3 => 2
  | freePair => 3
  | oneTau => 5
  | twoFree g => 6 + g

lemma credit_nonneg (k : FlankKind) : 0 ≤ k.credit := by
  cases k <;> simp [credit]

lemma credit_none_cast : ((FlankKind.none.credit : ℤ) : ℝ) = 0 := by
  norm_num [credit]

end FlankKind

/-- `FlankAt C r k m`: the graph of `M.X` realizes the configuration `k` on the interior vertices
`m, m + 1, …, m + k.len - 1` of interval `r`. Every clause is a statement about unit distances,
degrees, and membership in `M.X` only. -/
def FlankAt (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : FlankKind → ℕ → Prop
  | .none, _ => True
  | .chord300, m => CleanAt C r m ∧ 2 ≤ dist (intApex C r m) (intApex C r (m + 1)) ^ 2
  | .chord600, m => CleanAt C r m ∧ 3 ≤ dist (intApex C r m) (intApex C r (m + 1)) ^ 2
  | .col3, m => Col3At C r m
  | .freePair, m => FreePairAt C r m
  | .oneTau, m => FreePairAt C r m ∧ FreePairAt C r (m + 2)
  | .twoFree g, m => FreePairAt C r m ∧ FreePairAt C r (m + 3 + g)

/-- **Every realized flank kind carries its tenth-degree credit** on a support inside its window. -/
theorem FlankAt.exists_concCredit {k : FlankKind} {m : ℕ} (h : FlankAt C r k m)
    (hle : m + k.len ≤ intLen C r - 1) :
    ∃ S : Finset (Fin (intLen C r - 1)), S ⊆ win C r m k.len ∧
      ConcCredit C r S ((k.credit : ℝ) * ddeg) := by
  cases k with
  | none =>
    exact ⟨∅, Finset.empty_subset _,
      ConcCredit.empty.mono (le_of_eq (by norm_num [FlankKind.credit]))⟩
  | chord300 =>
    obtain ⟨h1, h2⟩ := h
    exact ⟨win C r m 1, Finset.Subset.refl _,
      (concCredit_chord300 hle h1 h2).mono (le_of_eq (by norm_num [FlankKind.credit]))⟩
  | chord600 =>
    obtain ⟨h1, h2⟩ := h
    exact ⟨win C r m 1, Finset.Subset.refl _,
      (concCredit_chord600 hle h1 h2).mono (le_of_eq (by norm_num [FlankKind.credit]))⟩
  | col3 =>
    exact ⟨win C r m 2, Finset.Subset.refl _,
      (concCredit_col3 hle h).mono (le_of_eq (by norm_num [FlankKind.credit]))⟩
  | freePair =>
    exact ⟨win C r m 3, Finset.Subset.refl _,
      (concCredit_freePair hle h).mono (le_of_eq (by norm_num [FlankKind.credit]))⟩
  | oneTau =>
    obtain ⟨h1, h2⟩ := h
    exact ⟨win C r m 5, Finset.Subset.refl _,
      (concCredit_oneTau hle h1 h2).mono (le_of_eq (by norm_num [FlankKind.credit]))⟩
  | twoFree g =>
    obtain ⟨h1, h2⟩ := h
    exact ⟨win C r m 3 ∪ win C r (m + 3 + g) 3,
      Finset.union_subset (win_subset (le_refl m) (by show m + 3 ≤ m + (6 + g); omega))
        (win_subset (by omega) (by show m + 3 + g + 3 ≤ m + (6 + g); omega)),
      (concCredit_twoFree hle h1 h2).mono (le_of_eq (by norm_num [FlankKind.credit]))⟩

/-- Degree-4 tri-tri interior vertices of the structural families. -/
theorem cleanAt_of_clean (hdeg4 : AllDeg4 C r) (htri : AllTri C r) {m : ℕ}
    (hm : m + 1 < intLen C r) : CleanAt C r m :=
  deg4TriTri_of_clean hdeg4 htri ⟨m, by omega⟩

theorem cleanAt_of_singleDeg5 {c : Fin (intLen C r - 1)} (h5 : UniqueDeg5 C r c)
    (htri : AllTri C r) {m : ℕ} (hm : m + 1 < intLen C r) (hne : m ≠ c.val) : CleanAt C r m :=
  deg4TriTri_of_singleDeg5 h5 htri (j := ⟨m, by omega⟩) (fun heq => hne (congrArg Fin.val heq))

theorem cleanAt_of_singleNonTri {e : Fin (intLen C r)} (hdeg4 : AllDeg4 C r)
    (hnt : UniqueNonTri C r e) {m : ℕ} (hm : m + 1 < intLen C r)
    (h1 : m ≠ e.val) (h2 : m + 1 ≠ e.val) : CleanAt C r m :=
  deg4TriTri_of_singleNonTri hdeg4 hnt (j := ⟨m, by omega⟩) h1 h2

/-- Three disjoint realized flank kinds (left at `mL`, middle at `mM`, right at `mR`). -/
private lemma three_flank_credits {kL kM kR : FlankKind} {mL mM mR : ℕ}
    (hL : FlankAt C r kL mL) (hM : FlankAt C r kM mM) (hR : FlankAt C r kR mR)
    (hLM : mL + kL.len ≤ mM) (hMR : mM + kM.len ≤ mR) (hRle : mR + kR.len ≤ intLen C r - 1) :
    ∃ SL SM SR : Finset (Fin (intLen C r - 1)),
      ConcCredit C r SL ((kL.credit : ℝ) * ddeg) ∧ ConcCredit C r SM ((kM.credit : ℝ) * ddeg) ∧
      ConcCredit C r SR ((kR.credit : ℝ) * ddeg) ∧
      Disjoint SL SM ∧ Disjoint SL SR ∧ Disjoint SM SR := by
  obtain ⟨SL, hSL, cL⟩ := hL.exists_concCredit (by omega)
  obtain ⟨SM, hSM, cM⟩ := hM.exists_concCredit (by omega)
  obtain ⟨SR, hSR, cR⟩ := hR.exists_concCredit hRle
  exact ⟨SL, SM, SR, cL, cM, cR,
    Finset.disjoint_of_subset_left hSL (Finset.disjoint_of_subset_right hSM (win_disjoint hLM)),
    Finset.disjoint_of_subset_left hSL
      (Finset.disjoint_of_subset_right hSR (win_disjoint (by omega))),
    Finset.disjoint_of_subset_left hSM (Finset.disjoint_of_subset_right hSR (win_disjoint hMR))⟩

/-- **Concrete master zone bound (no abstract `δM / slL / slR`):** for EVERY family, three realized
flank kinds at ordered positions `mL + kL.len ≤ mM`, `mM + kM.len ≤ mR`,
`mR + kR.len ≤ intLen C r - 1` give
`intervalTurn C r + kL.credit * ddeg + kR.credit * ddeg ≤ (tag.baseW - kM.credit) * ddeg`. -/
theorem family_turn_add_flankKinds_le {tag : FamilyTag} (h : IntervalNodeFamily C r tag)
    {kL kM kR : FlankKind} {mL mM mR : ℕ}
    (hL : FlankAt C r kL mL) (hM : FlankAt C r kM mM) (hR : FlankAt C r kR mR)
    (hLM : mL + kL.len ≤ mM) (hMR : mM + kM.len ≤ mR) (hRle : mR + kR.len ≤ intLen C r - 1) :
    intervalTurn C r + (kL.credit : ℝ) * ddeg + (kR.credit : ℝ) * ddeg ≤
      ((tag.baseW - kM.credit : ℤ) : ℝ) * ddeg := by
  obtain ⟨SL, SM, SR, cL, cM, cR, dLM, dLR, dMR⟩ := three_flank_credits hL hM hR hLM hMR hRle
  have h1 := family_turn_add_credits_le h cL cM cR dLM dLR dMR
  push_cast
  linarith

/-- Weight-relaxed form: any integer `W ≥ tag.baseW - kM.credit`. -/
theorem family_zone_le {tag : FamilyTag} (h : IntervalNodeFamily C r tag)
    {kL kM kR : FlankKind} {mL mM mR : ℕ}
    (hL : FlankAt C r kL mL) (hM : FlankAt C r kM mM) (hR : FlankAt C r kR mR)
    (hLM : mL + kL.len ≤ mM) (hMR : mM + kM.len ≤ mR) (hRle : mR + kR.len ≤ intLen C r - 1)
    {W : ℤ} (hW : tag.baseW - kM.credit ≤ W) :
    intervalTurn C r + (kL.credit : ℝ) * ddeg + (kR.credit : ℝ) * ddeg ≤ (W : ℝ) * ddeg := by
  have h1 := family_turn_add_flankKinds_le h hL hM hR hLM hMR hRle
  have hW' : ((tag.baseW - kM.credit : ℤ) : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW
  have := mul_le_mul_of_nonneg_right hW' (le_of_lt ddeg_pos)
  linarith

/-- Two-flank form (no interior credit): `intervalTurn + L + R ≤ tag.baseW * ddeg`. -/
theorem family_side_zone_le {tag : FamilyTag} (h : IntervalNodeFamily C r tag)
    {kL kR : FlankKind} {mL mR : ℕ}
    (hL : FlankAt C r kL mL) (hR : FlankAt C r kR mR)
    (hLR : mL + kL.len ≤ mR) (hRle : mR + kR.len ≤ intLen C r - 1) :
    intervalTurn C r + (kL.credit : ℝ) * ddeg + (kR.credit : ℝ) * ddeg ≤
      (tag.baseW : ℝ) * ddeg :=
  family_zone_le h (kM := .none) (mM := mL + kL.len) hL trivial hR (le_refl _)
    (by show mL + kL.len + 0 ≤ mR; omega) hRle (by show tag.baseW - 0 ≤ tag.baseW; omega)

/-! ### 3.4 Literal plug-ins into the `OuterNodeSpec` zone lemmas -/

/-- `OuterNodeSpec.cleanStrip_turn_add_flanks_le` with all three credits read off the graph. -/
theorem cleanStrip_flankKinds_le (hdeg4 : AllDeg4 C r) (htri : AllTri C r)
    {kL kM kR : FlankKind} {mL mM mR : ℕ}
    (hL : FlankAt C r kL mL) (hM : FlankAt C r kM mM) (hR : FlankAt C r kR mR)
    (hLM : mL + kL.len ≤ mM) (hMR : mM + kM.len ≤ mR) (hRle : mR + kR.len ≤ intLen C r - 1) :
    intervalTurn C r + (kL.credit : ℝ) * ddeg + (kR.credit : ℝ) * ddeg ≤
      ((600 : Int) : ℝ) * ddeg - (kM.credit : ℝ) * ddeg := by
  obtain ⟨SL, SM, SR, cL, cM, cR, dLM, dLR, dMR⟩ := three_flank_credits hL hM hR hLM hMR hRle
  exact cleanStrip_turn_add_flanks_le hdeg4 htri SL SM SR _ _ _ dLM dLR dMR cL.2 cM.2 cR.2

/-- `OuterNodeSpec.singleDeg5_turn_add_side_flanks_le` with a realized left flank strictly before
the degree-5 vertex `c` and a realized right flank strictly after it. -/
theorem singleDeg5_side_flankKinds_le {c : Fin (intLen C r - 1)} (h5 : UniqueDeg5 C r c)
    (htri : AllTri C r) {kL kR : FlankKind} {mL mR : ℕ}
    (hL : FlankAt C r kL mL) (hR : FlankAt C r kR mR)
    (hLc : mL + kL.len ≤ c.val) (hcR : c.val < mR) (hRle : mR + kR.len ≤ intLen C r - 1) :
    intervalTurn C r + (kL.credit : ℝ) * ddeg + (kR.credit : ℝ) * ddeg ≤
      ((0 : Int) : ℝ) * ddeg := by
  obtain ⟨SL, hSL, cL⟩ := hL.exists_concCredit (by have := c.isLt; omega)
  obtain ⟨SR, hSR, cR⟩ := hR.exists_concCredit hRle
  exact singleDeg5_turn_add_side_flanks_le h5 htri SL SR _ _
    (fun _ hj => by have := mem_win.mp (hSL hj); omega)
    (fun _ hj => by have := mem_win.mp (hSR hj); omega) cL.2 cR.2

/-- `OuterNodeSpec.singleNonTri_turn_add_side_flanks_le` with a realized left flank strictly before
the non-triangular edge `e` and a realized right flank strictly after it. -/
theorem singleNonTri_side_flankKinds_le {e : Fin (intLen C r)} (hdeg4 : AllDeg4 C r)
    (hnt : UniqueNonTri C r e) {kL kR : FlankKind} {mL mR : ℕ}
    (hL : FlankAt C r kL mL) (hR : FlankAt C r kR mR)
    (hLe : mL + kL.len + 1 ≤ e.val) (heR : e.val < mR) (hRle : mR + kR.len ≤ intLen C r - 1) :
    intervalTurn C r + (kL.credit : ℝ) * ddeg + (kR.credit : ℝ) * ddeg ≤
      ((0 : Int) : ℝ) * ddeg := by
  obtain ⟨SL, hSL, cL⟩ := hL.exists_concCredit (by have := e.isLt; omega)
  obtain ⟨SR, hSR, cR⟩ := hR.exists_concCredit hRle
  exact singleNonTri_turn_add_side_flanks_le hdeg4 hnt SL SR _ _
    (fun _ hj => by have := mem_win.mp (hSL hj); omega)
    (fun _ hj => by have := mem_win.mp (hSR hj); omega) cL.2 cR.2

/-! ### 3.5 Named clean-strip nodes -/

/-- **Clean strip `h0` (`W = 600`):** two disjoint realized flanks. -/
theorem cleanStrip_h0_zone (h : IntervalNodeFamily C r .cleanStrip) {kL kR : FlankKind}
    {mL mR : ℕ} (hL : FlankAt C r kL mL) (hR : FlankAt C r kR mR)
    (hLR : mL + kL.len ≤ mR) (hRle : mR + kR.len ≤ intLen C r - 1) :
    intervalTurn C r + (kL.credit : ℝ) * ddeg + (kR.credit : ℝ) * ddeg ≤
      ((600 : ℤ) : ℝ) * ddeg :=
  family_side_zone_le h hL hR hLR hRle

/-- **Clean strip `h1` (`W = 265`):** one interior free pair (`335 * ddeg < arccos (5/6)`). -/
theorem cleanStrip_h1_zone (h : IntervalNodeFamily C r .cleanStrip) {kL kR : FlankKind}
    {mL mM mR : ℕ} (hL : FlankAt C r kL mL) (hM : FreePairAt C r mM) (hR : FlankAt C r kR mR)
    (hLM : mL + kL.len ≤ mM) (hMR : mM + 3 ≤ mR) (hRle : mR + kR.len ≤ intLen C r - 1) :
    intervalTurn C r + (kL.credit : ℝ) * ddeg + (kR.credit : ℝ) * ddeg ≤
      ((265 : ℤ) : ℝ) * ddeg :=
  family_zone_le h (kM := .freePair) hL hM hR hLM hMR hRle (by decide)

/-- **Clean strip `h1`, wide-chord form (`W = 300`):** one interior vertex with apex chord `≥ √2`. -/
theorem cleanStrip_h1_chord_zone (h : IntervalNodeFamily C r .cleanStrip) {kL kR : FlankKind}
    {mL mM mR : ℕ} (hL : FlankAt C r kL mL) (hM : CleanAt C r mM)
    (hd : 2 ≤ dist (intApex C r mM) (intApex C r (mM + 1)) ^ 2) (hR : FlankAt C r kR mR)
    (hLM : mL + kL.len ≤ mM) (hMR : mM + 1 ≤ mR) (hRle : mR + kR.len ≤ intLen C r - 1) :
    intervalTurn C r + (kL.credit : ℝ) * ddeg + (kR.credit : ℝ) * ddeg ≤
      ((300 : ℤ) : ℝ) * ddeg :=
  family_zone_le h (kM := .chord300) hL ⟨hM, hd⟩ hR hLM hMR hRle (by decide)

/-- **Clean strip `1τ` (`W = 0`):** two interior free pairs centred two vertices apart. -/
theorem cleanStrip_oneTau_zone (h : IntervalNodeFamily C r .cleanStrip) {kL kR : FlankKind}
    {mL mM mR : ℕ} (hL : FlankAt C r kL mL)
    (hM₁ : FreePairAt C r mM) (hM₂ : FreePairAt C r (mM + 2)) (hR : FlankAt C r kR mR)
    (hLM : mL + kL.len ≤ mM) (hMR : mM + 5 ≤ mR) (hRle : mR + kR.len ≤ intLen C r - 1) :
    intervalTurn C r + (kL.credit : ℝ) * ddeg + (kR.credit : ℝ) * ddeg ≤
      ((0 : ℤ) : ℝ) * ddeg :=
  family_zone_le h (kM := .oneTau) hL ⟨hM₁, hM₂⟩ hR hLM hMR hRle (by decide)

/-- **Clean strip `ch2A` / `d2b` (`W = -71`):** two interior free pairs with disjoint windows
(`671 * ddeg < 2 arccos (5/6)`). -/
theorem cleanStrip_ch2A_zone (h : IntervalNodeFamily C r .cleanStrip) {kL kR : FlankKind}
    {mL mM mR g : ℕ} (hL : FlankAt C r kL mL)
    (hM₁ : FreePairAt C r mM) (hM₂ : FreePairAt C r (mM + 3 + g)) (hR : FlankAt C r kR mR)
    (hLM : mL + kL.len ≤ mM) (hMR : mM + (6 + g) ≤ mR) (hRle : mR + kR.len ≤ intLen C r - 1) :
    intervalTurn C r + (kL.credit : ℝ) * ddeg + (kR.credit : ℝ) * ddeg ≤
      ((-71 : ℤ) : ℝ) * ddeg :=
  family_zone_le h (kM := .twoFree g) hL ⟨hM₁, hM₂⟩ hR hLM hMR hRle
    (by show (600 : ℤ) - 671 ≤ -71; norm_num)

/-- **Clean strip `ch2B` (`W = 0`):** one interior column `"3"` (two broken flanks around an inner
apex with `≥ 3` upper neighbors). -/
theorem cleanStrip_ch2B_zone (h : IntervalNodeFamily C r .cleanStrip) {kL kR : FlankKind}
    {mL mM mR : ℕ} (hL : FlankAt C r kL mL) (hM : Col3At C r mM) (hR : FlankAt C r kR mR)
    (hLM : mL + kL.len ≤ mM) (hMR : mM + 2 ≤ mR) (hRle : mR + kR.len ≤ intLen C r - 1) :
    intervalTurn C r + (kL.credit : ℝ) * ddeg + (kR.credit : ℝ) * ddeg ≤
      ((0 : ℤ) : ℝ) * ddeg :=
  family_zone_le h (kM := .col3) hL hM hR hLM hMR hRle (by decide)

/-- **Clean strip `ch2B` from pure degree data:** an inner apex of degree `≥ 5` between two broken
flanks already forces `intervalTurn C r ≤ 0`. -/
theorem cleanStrip_ch2B_turn_le_of_deg (h : IntervalNodeFamily C r .cleanStrip) {m : ℕ}
    (hm : m + 2 < intLen C r) (hA : CleanAt C r m) (hB : CleanAt C r (m + 1))
    (hL : 0 < intConc C r m) (hR : 0 < intConc C r (m + 1))
    (hdeg : 5 ≤ (unitNbs M.X (intApex C r (m + 1))).card) :
    intervalTurn C r ≤ ((0 : ℤ) : ℝ) * ddeg := by
  have h1 := cleanStrip_ch2B_zone h (kL := .none) (kR := .none) (mL := m) (mM := m) (mR := m + 2)
    trivial (col3At_of_deg hA hB hL hR hdeg) trivial (by show m + 0 ≤ m; omega) (le_refl _)
    (by show m + 2 + 0 ≤ intLen C r - 1; omega)
  simp only [FlankKind.credit] at h1
  push_cast at h1 ⊢
  linarith

/-! ### 3.6 Single-defect, double-defect, and high-defect nodes -/

/-- **Single-defect zone bound (`E5_5`, `A5`, `m5e`, `m5i`, `Ent_5`, `E5_nt`, `Ant`, `mnte`,
`mnti`):** `intervalTurn + L + R ≤ -kM.credit * ddeg`. The flank kinds carry their own
degree-4 tri-tri hypotheses, so the three windows automatically avoid the defect. -/
theorem singleDefect_zone {tag : FamilyTag} (h : IntervalNodeFamily C r tag)
    (h0 : tag.baseW = 0) {kL kM kR : FlankKind} {mL mM mR : ℕ}
    (hL : FlankAt C r kL mL) (hM : FlankAt C r kM mM) (hR : FlankAt C r kR mR)
    (hLM : mL + kL.len ≤ mM) (hMR : mM + kM.len ≤ mR) (hRle : mR + kR.len ≤ intLen C r - 1) :
    intervalTurn C r + (kL.credit : ℝ) * ddeg + (kR.credit : ℝ) * ddeg ≤
      ((-kM.credit : ℤ) : ℝ) * ddeg :=
  family_zone_le h hL hM hR hLM hMR hRle (by rw [h0]; omega)

/-- `A5` (degree-5 vertex first): right flank + interior credit. -/
theorem A5_zone (h : IntervalNodeFamily C r .A5) {kM kR : FlankKind} {mM mR : ℕ}
    (hM : FlankAt C r kM mM) (hR : FlankAt C r kR mR)
    (hMR : mM + kM.len ≤ mR) (hRle : mR + kR.len ≤ intLen C r - 1) :
    intervalTurn C r + (kR.credit : ℝ) * ddeg ≤ ((-kM.credit : ℤ) : ℝ) * ddeg := by
  have h1 := singleDefect_zone h rfl (kL := .none) (mL := 0) trivial hM hR
    (by show 0 + 0 ≤ mM; omega) hMR hRle
  rw [FlankKind.credit_none_cast] at h1
  push_cast at h1 ⊢
  linarith

/-- `Ant` (non-triangular edge first): right flank + interior credit. -/
theorem Ant_zone (h : IntervalNodeFamily C r .Ant) {kM kR : FlankKind} {mM mR : ℕ}
    (hM : FlankAt C r kM mM) (hR : FlankAt C r kR mR)
    (hMR : mM + kM.len ≤ mR) (hRle : mR + kR.len ≤ intLen C r - 1) :
    intervalTurn C r + (kR.credit : ℝ) * ddeg ≤ ((-kM.credit : ℤ) : ℝ) * ddeg := by
  have h1 := singleDefect_zone h rfl (kL := .none) (mL := 0) trivial hM hR
    (by show 0 + 0 ≤ mM; omega) hMR hRle
  rw [FlankKind.credit_none_cast] at h1
  push_cast at h1 ⊢
  linarith

/-- `m5e` (degree-5 vertex last): left flank + interior credit. -/
theorem m5e_zone (h : IntervalNodeFamily C r .m5e) {kL kM : FlankKind} {mL mM : ℕ}
    (hL : FlankAt C r kL mL) (hM : FlankAt C r kM mM)
    (hLM : mL + kL.len ≤ mM) (hMle : mM + kM.len ≤ intLen C r - 1) :
    intervalTurn C r + (kL.credit : ℝ) * ddeg ≤ ((-kM.credit : ℤ) : ℝ) * ddeg := by
  have h1 := singleDefect_zone h rfl (kR := .none) (mR := mM + kM.len) hL hM trivial
    hLM (le_refl _) (by show mM + kM.len + 0 ≤ intLen C r - 1; omega)
  rw [FlankKind.credit_none_cast] at h1
  push_cast at h1 ⊢
  linarith

/-- `mnte` (non-triangular edge last): left flank + interior credit. -/
theorem mnte_zone (h : IntervalNodeFamily C r .mnte) {kL kM : FlankKind} {mL mM : ℕ}
    (hL : FlankAt C r kL mL) (hM : FlankAt C r kM mM)
    (hLM : mL + kL.len ≤ mM) (hMle : mM + kM.len ≤ intLen C r - 1) :
    intervalTurn C r + (kL.credit : ℝ) * ddeg ≤ ((-kM.credit : ℤ) : ℝ) * ddeg := by
  have h1 := singleDefect_zone h rfl (kR := .none) (mR := mM + kM.len) hL hM trivial
    hLM (le_refl _) (by show mM + kM.len + 0 ≤ intLen C r - 1; omega)
  rw [FlankKind.credit_none_cast] at h1
  push_cast at h1 ⊢
  linarith

/-- `m5i` (strictly interior degree-5 vertex): both flanks + interior credit. -/
theorem m5i_zone (h : IntervalNodeFamily C r .m5i) {kL kM kR : FlankKind} {mL mM mR : ℕ}
    (hL : FlankAt C r kL mL) (hM : FlankAt C r kM mM) (hR : FlankAt C r kR mR)
    (hLM : mL + kL.len ≤ mM) (hMR : mM + kM.len ≤ mR) (hRle : mR + kR.len ≤ intLen C r - 1) :
    intervalTurn C r + (kL.credit : ℝ) * ddeg + (kR.credit : ℝ) * ddeg ≤
      ((-kM.credit : ℤ) : ℝ) * ddeg :=
  singleDefect_zone h rfl hL hM hR hLM hMR hRle

/-- `mnti` (strictly interior non-triangular edge): both flanks + interior credit. -/
theorem mnti_zone (h : IntervalNodeFamily C r .mnti) {kL kM kR : FlankKind} {mL mM mR : ℕ}
    (hL : FlankAt C r kL mL) (hM : FlankAt C r kM mM) (hR : FlankAt C r kR mR)
    (hLM : mL + kL.len ≤ mM) (hMR : mM + kM.len ≤ mR) (hRle : mR + kR.len ≤ intLen C r - 1) :
    intervalTurn C r + (kL.credit : ℝ) * ddeg + (kR.credit : ℝ) * ddeg ≤
      ((-kM.credit : ℤ) : ℝ) * ddeg :=
  singleDefect_zone h rfl hL hM hR hLM hMR hRle

/-- **Double-defect zone bound (`W ≤ -600 - slL - slR`):** two disjoint realized flanks. -/
theorem doubleDefect_zone (h : IntervalNodeFamily C r .doubleDefect) {kL kR : FlankKind}
    {mL mR : ℕ} (hL : FlankAt C r kL mL) (hR : FlankAt C r kR mR)
    (hLR : mL + kL.len ≤ mR) (hRle : mR + kR.len ≤ intLen C r - 1) :
    intervalTurn C r + (kL.credit : ℝ) * ddeg + (kR.credit : ℝ) * ddeg ≤
      ((-600 : ℤ) : ℝ) * ddeg :=
  family_side_zone_le h hL hR hLR hRle

/-- **Double-defect free bound (`W ≤ -600`).** -/
theorem doubleDefect_turn_le (h : IntervalNodeFamily C r .doubleDefect) :
    intervalTurn C r ≤ ((-600 : ℤ) : ℝ) * ddeg :=
  IntervalNodeFamily.turn_le h

/-- **High-defect zone bound (`W ≤ -1200 - slL - slR`).** -/
theorem highDefect_zone (h : IntervalNodeFamily C r .highDefect) {kL kR : FlankKind}
    {mL mR : ℕ} (hL : FlankAt C r kL mL) (hR : FlankAt C r kR mR)
    (hLR : mL + kL.len ≤ mR) (hRle : mR + kR.len ≤ intLen C r - 1) :
    intervalTurn C r + (kL.credit : ℝ) * ddeg + (kR.credit : ℝ) * ddeg ≤
      ((-1200 : ℤ) : ℝ) * ddeg :=
  family_side_zone_le h hL hR hLR hRle

/-! ### 3.7 Tautological `T_eff` splits (`300 / 335 / 259`) and `S3_hi_4quad` -/

/-- **`T_eff` split of a zone bound:** a base zone bound at weight `W` together with
`(600 - W + Δ) * ddeg ≤ intTEff C r` yields the zone bound at weight `W - Δ` for the deducted
slacks `max 0 (sl - Δ * ddeg)`. -/
theorem zone_bound_hiT_split {W Δ : ℤ} {slL slR : ℝ} (hL0 : 0 ≤ slL) (hR0 : 0 ≤ slR)
    (hΔ : 0 ≤ Δ) (hbase : intervalTurn C r + slL + slR ≤ (W : ℝ) * ddeg)
    (hT : ((600 - W + Δ : ℤ) : ℝ) * ddeg ≤ intTEff C r) :
    0 ≤ max 0 (slL - (Δ : ℝ) * ddeg) ∧ 0 ≤ max 0 (slR - (Δ : ℝ) * ddeg) ∧
    intervalTurn C r + max 0 (slL - (Δ : ℝ) * ddeg) + max 0 (slR - (Δ : ℝ) * ddeg) ≤
      ((W - Δ : ℤ) : ℝ) * ddeg ∧
    slL - (Δ : ℝ) * ddeg ≤ max 0 (slL - (Δ : ℝ) * ddeg) ∧
    slR - (Δ : ℝ) * ddeg ≤ max 0 (slR - (Δ : ℝ) * ddeg) := by
  have hhi : intervalTurn C r ≤ ((W - Δ : ℤ) : ℝ) * ddeg := by
    have h := turn_le_of_intTEff_ge C r (600 - W + Δ) hT
    rwa [show (600 : ℤ) - (600 - W + Δ) = W - Δ by ring] at h
  exact taut_hiT_slack_deduct hL0 hR0 hΔ hbase hhi

/-- **`T_eff` split of a realized two-flank family bound:** on any family, realized flanks `kL`,
`kR` and `(600 - tag.baseW + Δ) * ddeg ≤ intTEff C r` give the `W = tag.baseW - Δ` zone bound for
the deducted flank credits `max 0 ((k.credit - Δ) * ddeg)`. -/
theorem family_hiT_split {tag : FamilyTag} (h : IntervalNodeFamily C r tag)
    {kL kR : FlankKind} {mL mR : ℕ} (hL : FlankAt C r kL mL) (hR : FlankAt C r kR mR)
    (hLR : mL + kL.len ≤ mR) (hRle : mR + kR.len ≤ intLen C r - 1) {Δ : ℤ} (hΔ : 0 ≤ Δ)
    (hT : ((600 - tag.baseW + Δ : ℤ) : ℝ) * ddeg ≤ intTEff C r) :
    intervalTurn C r + max 0 ((kL.credit : ℝ) * ddeg - (Δ : ℝ) * ddeg) +
        max 0 ((kR.credit : ℝ) * ddeg - (Δ : ℝ) * ddeg) ≤ ((tag.baseW - Δ : ℤ) : ℝ) * ddeg :=
  (zone_bound_hiT_split
    (mul_nonneg (by exact_mod_cast kL.credit_nonneg) (le_of_lt ddeg_pos))
    (mul_nonneg (by exact_mod_cast kR.credit_nonneg) (le_of_lt ddeg_pos)) hΔ
    (family_side_zone_le h hL hR hLR hRle) hT).2.2.1

/-- Single-defect interior split `Δ = 300`: `900 * ddeg ≤ intTEff` gives `W = -300`. -/
theorem singleDefect_hiT_300 {tag : FamilyTag} (h : IntervalNodeFamily C r tag)
    (h0 : tag.baseW = 0) {kL kR : FlankKind} {mL mR : ℕ}
    (hL : FlankAt C r kL mL) (hR : FlankAt C r kR mR)
    (hLR : mL + kL.len ≤ mR) (hRle : mR + kR.len ≤ intLen C r - 1)
    (hT : ((900 : ℤ) : ℝ) * ddeg ≤ intTEff C r) :
    intervalTurn C r + max 0 ((kL.credit : ℝ) * ddeg - ((300 : ℤ) : ℝ) * ddeg) +
        max 0 ((kR.credit : ℝ) * ddeg - ((300 : ℤ) : ℝ) * ddeg) ≤ ((-300 : ℤ) : ℝ) * ddeg := by
  have h1 := family_hiT_split h hL hR hLR hRle (Δ := 300) (by norm_num)
    (by rw [h0]; exact hT)
  rw [h0] at h1
  exact h1

/-- Single-defect interior split `Δ = 335`: `935 * ddeg ≤ intTEff` gives `W = -335`. -/
theorem singleDefect_hiT_335 {tag : FamilyTag} (h : IntervalNodeFamily C r tag)
    (h0 : tag.baseW = 0) {kL kR : FlankKind} {mL mR : ℕ}
    (hL : FlankAt C r kL mL) (hR : FlankAt C r kR mR)
    (hLR : mL + kL.len ≤ mR) (hRle : mR + kR.len ≤ intLen C r - 1)
    (hT : ((935 : ℤ) : ℝ) * ddeg ≤ intTEff C r) :
    intervalTurn C r + max 0 ((kL.credit : ℝ) * ddeg - ((335 : ℤ) : ℝ) * ddeg) +
        max 0 ((kR.credit : ℝ) * ddeg - ((335 : ℤ) : ℝ) * ddeg) ≤ ((-335 : ℤ) : ℝ) * ddeg := by
  have h1 := family_hiT_split h hL hR hLR hRle (Δ := 335) (by norm_num)
    (by rw [h0]; exact hT)
  rw [h0] at h1
  exact h1

/-- Single-defect interior split `Δ = 259`: `859 * ddeg ≤ intTEff` gives `W = -259`. -/
theorem singleDefect_hiT_259 {tag : FamilyTag} (h : IntervalNodeFamily C r tag)
    (h0 : tag.baseW = 0) {kL kR : FlankKind} {mL mR : ℕ}
    (hL : FlankAt C r kL mL) (hR : FlankAt C r kR mR)
    (hLR : mL + kL.len ≤ mR) (hRle : mR + kR.len ≤ intLen C r - 1)
    (hT : ((859 : ℤ) : ℝ) * ddeg ≤ intTEff C r) :
    intervalTurn C r + max 0 ((kL.credit : ℝ) * ddeg - ((259 : ℤ) : ℝ) * ddeg) +
        max 0 ((kR.credit : ℝ) * ddeg - ((259 : ℤ) : ℝ) * ddeg) ≤ ((-259 : ℤ) : ℝ) * ddeg := by
  have h1 := family_hiT_split h hL hR hLR hRle (Δ := 259) (by norm_num)
    (by rw [h0]; exact hT)
  rw [h0] at h1
  exact h1

/-- **`S3_hi_4quad` upper band:** `T_eff ≥ 90°` gives `intervalTurn C r ≤ -300 * ddeg`. -/
theorem s3_hi_turn_le_neg300 (h : ((900 : ℤ) : ℝ) * ddeg ≤ intTEff C r) :
    intervalTurn C r ≤ ((-300 : ℤ) : ℝ) * ddeg := by
  have h1 := turn_le_of_intTEff_ge C r 900 h
  push_cast at h1 ⊢
  linarith

/-- **`S3_hi_4quad` band (`T_eff ∈ [90°, 120°)`):** `-600 * ddeg < intervalTurn C r ≤ -300 * ddeg`. -/
theorem s3_hi_4quad_turn_band (hlo : ((900 : ℤ) : ℝ) * ddeg ≤ intTEff C r)
    (hhi : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg) :
    ((-600 : ℤ) : ℝ) * ddeg < intervalTurn C r ∧ intervalTurn C r ≤ ((-300 : ℤ) : ℝ) * ddeg := by
  refine ⟨?_, s3_hi_turn_le_neg300 hlo⟩
  have hpi := pi_div_three_eq_ddeg
  unfold intTEff at hhi
  push_cast at hhi ⊢
  linarith

/-! ## Section 4: Anchor Truthfulness & Cyclic Edge-Credit Transfer -/

/-- Truthful right `tri4` anchor of interval `r`: exactly the conclusion of hypothesis `hRA` of
`OuterNodeSpec.ruleWindowGeom_of_occurrence`. -/
def RightAnchorOK (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : Prop :=
  isTriEdge M.X C (C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) r))) ∧
  (unitNbs M.X (C.poly.v (C.poly.prev
    (deg3Idx C (cycNext (numIntervals_pos C) r))))).card ≤ 4

/-- Truthful left `tri4` anchor of interval `r`: exactly the conclusion of hypothesis `hLA` of
`OuterNodeSpec.ruleWindowGeom_of_occurrence`. -/
def LeftAnchorOK (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : Prop :=
  isTriEdge M.X C (deg3Idx C r) ∧
  (unitNbs M.X (C.poly.v (C.poly.next (deg3Idx C r)))).card ≤ 4

/-- The successor of the first vertex of `r` is `intVert C r 1`. -/
lemma next_deg3Idx_eq (C : OuterBoundary M.X) (r : Fin (numIntervals C)) :
    C.poly.next (deg3Idx C r) = intVert C r 1 := by
  have h := intVert_next C r 0
  rw [intVert_zero] at h
  exact h

theorem rightAnchorOK_iff_last : RightAnchorOK C r ↔
    isTriEdge M.X C (intVert C r (intLen C r - 1)) ∧
    (unitNbs M.X (C.poly.v (intVert C r (intLen C r - 1)))).card ≤ 4 := by
  unfold RightAnchorOK
  rw [intLastEdge_eq]

theorem leftAnchorOK_iff_first : LeftAnchorOK C r ↔
    isTriEdge M.X C (intVert C r 0) ∧ (unitNbs M.X (C.poly.v (intVert C r 1))).card ≤ 4 := by
  unfold LeftAnchorOK
  rw [next_deg3Idx_eq, intVert_zero]

/-- A degree-4 last vertex forces interval length `≥ 2` (a length-1 interval ends at a degree-3
vertex), so the `2 ≤ intLen` side condition of the anchor lemmas is automatic. -/
theorem two_le_intLen_of_last_deg4
    (hdeg : (unitNbs M.X (C.poly.v (intVert C r (intLen C r - 1)))).card = 4) :
    2 ≤ intLen C r := by
  by_contra hlt
  have hpos := intLen_pos C r
  have h1 : intLen C r = 1 := by omega
  rw [h1] at hdeg
  have h3 : (unitNbs M.X (C.poly.v (intVert C r 0))).card = 3 := by
    rw [intVert_zero]; exact deg3Idx_deg C r
  have hdeg' : (unitNbs M.X (C.poly.v (intVert C r 0))).card = 4 := hdeg
  omega

/-- A degree-4 second vertex forces interval length `≥ 2`. -/
theorem two_le_intLen_of_first_deg4
    (hdeg : (unitNbs M.X (C.poly.v (intVert C r 1))).card = 4) : 2 ≤ intLen C r := by
  by_contra hlt
  have hpos := intLen_pos C r
  have h1 : intLen C r = 1 := by omega
  have h3 : (unitNbs M.X (C.poly.v (intVert C r 1))).card = 3 := by
    have e : intVert C r 1 = deg3Idx C (cycNext (numIntervals_pos C) r) := by
      rw [← intVert_last, h1]
    rw [e]; exact deg3Idx_deg C _
  omega

/-- **`anchor_tri4_left_of_prev`:** if the interval `rp` immediately before `r0` has `tL = true`
and its penultimate vertex `intVert C rp (D - 1)` has degree `4`, then the `la = 1` anchor of `r0`
is geometrically TRUE: the edge entering `deg3Idx C r0` is triangular and starts at a degree-4
vertex. (`2 ≤ intLen C rp` is automatic: `two_le_intLen_of_last_deg4`.) -/
theorem anchor_tri4_left_of_prev {rp r0 : Fin (numIntervals C)}
    (hnext : cycNext (numIntervals_pos C) rp = r0) {isM1 t0 tL : Bool}
    (hf : IntervalFlags C rp isM1 t0 tL) (htL : tL = true)
    (hdeg : (unitNbs M.X (C.poly.v (intVert C rp (intLen C rp - 1)))).card = 4) :
    isTriEdge M.X C (C.poly.prev (deg3Idx C r0)) ∧
    (unitNbs M.X (C.poly.v (C.poly.prev (deg3Idx C r0)))).card = 4 := by
  subst hnext
  refine ⟨hf.htL.mp htL, ?_⟩
  rw [intLastEdge_eq]
  exact hdeg

/-- **`anchor_tri4_right_of_next`:** if the interval `rn` has `t0 = true` and its second vertex
`intVert C rn 1` has degree `4`, then the `ra = 1` anchor pointing into `rn` is geometrically TRUE.
(`2 ≤ intLen C rn` is automatic: `two_le_intLen_of_first_deg4`.) -/
theorem anchor_tri4_right_of_next {rn : Fin (numIntervals C)} {isM1 t0 tL : Bool}
    (hf : IntervalFlags C rn isM1 t0 tL) (ht0 : t0 = true)
    (hdeg : (unitNbs M.X (C.poly.v (intVert C rn 1))).card = 4) :
    isTriEdge M.X C (deg3Idx C rn) ∧
    (unitNbs M.X (C.poly.v (C.poly.next (deg3Idx C rn)))).card = 4 := by
  refine ⟨hf.ht0.mp ht0, ?_⟩
  rw [next_deg3Idx_eq]
  exact hdeg

/-- Flag form of the right anchor (covers `doubleDefect` / `highDefect` nodes too). -/
theorem rightAnchorOK_of_flags {isM1 t0 tL : Bool} (hf : IntervalFlags C r isM1 t0 tL)
    (htL : tL = true)
    (hdeg : (unitNbs M.X (C.poly.v (intVert C r (intLen C r - 1)))).card = 4) :
    RightAnchorOK C r := by
  have h := anchor_tri4_left_of_prev rfl hf htL hdeg
  exact ⟨h.1, le_of_eq h.2⟩

/-- Flag form of the left anchor (covers `doubleDefect` / `highDefect` nodes too). -/
theorem leftAnchorOK_of_flags {isM1 t0 tL : Bool} (hf : IntervalFlags C r isM1 t0 tL)
    (ht0 : t0 = true) (hdeg : (unitNbs M.X (C.poly.v (intVert C r 1))).card = 4) :
    LeftAnchorOK C r := by
  have h := anchor_tri4_right_of_next hf ht0 hdeg
  exact ⟨h.1, le_of_eq h.2⟩

/-- Converse flag check: a truthful right anchor forces `tL = true`. -/
theorem tL_of_rightAnchorOK {isM1 t0 tL : Bool} (hf : IntervalFlags C r isM1 t0 tL)
    (h : RightAnchorOK C r) : tL = true := hf.htL.mpr h.1

/-- Converse flag check: a truthful left anchor forces `t0 = true`. -/
theorem t0_of_leftAnchorOK {isM1 t0 tL : Bool} (hf : IntervalFlags C r isM1 t0 tL)
    (h : LeftAnchorOK C r) : t0 = true := hf.ht0.mpr h.1

/-! ### 4.1 Family-level anchor tables -/

lemma allDeg4_card (h : AllDeg4 C r) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < intLen C r) :
    (unitNbs M.X (C.poly.v (intVert C r k))).card = 4 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  exact h ⟨k', by omega⟩

lemma uniqueDeg5_card_of_ne {c : Fin (intLen C r - 1)} (h : UniqueDeg5 C r c) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k < intLen C r) (hne : k ≠ c.val + 1) :
    (unitNbs M.X (C.poly.v (intVert C r k))).card = 4 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  exact h.2 ⟨k', by omega⟩ (fun heq => hne (congrArg (fun x => x.val + 1) heq))

lemma rightAnchorOK_of_last {k : ℕ} (hk : k = intLen C r - 1)
    (htri : isTriEdge M.X C (intVert C r k))
    (hdeg : (unitNbs M.X (C.poly.v (intVert C r k))).card ≤ 4) : RightAnchorOK C r := by
  subst hk; exact rightAnchorOK_iff_last.mpr ⟨htri, hdeg⟩

lemma not_rightAnchorOK_of_nonTri {k : ℕ} (hk : k = intLen C r - 1)
    (hnt : ¬ isTriEdge M.X C (intVert C r k)) : ¬ RightAnchorOK C r := by
  subst hk; exact fun h => hnt (rightAnchorOK_iff_last.mp h).1

lemma not_rightAnchorOK_of_deg5 {k : ℕ} (hk : k = intLen C r - 1)
    (h5 : (unitNbs M.X (C.poly.v (intVert C r k))).card = 5) : ¬ RightAnchorOK C r := by
  subst hk
  intro h
  have := (rightAnchorOK_iff_last.mp h).2
  omega

lemma leftAnchorOK_of_first (htri : isTriEdge M.X C (intVert C r 0))
    (hdeg : (unitNbs M.X (C.poly.v (intVert C r 1))).card ≤ 4) : LeftAnchorOK C r :=
  leftAnchorOK_iff_first.mpr ⟨htri, hdeg⟩

lemma not_leftAnchorOK_of_nonTri {k : ℕ} (hk : k = 0)
    (hnt : ¬ isTriEdge M.X C (intVert C r k)) : ¬ LeftAnchorOK C r := by
  subst hk; exact fun h => hnt (leftAnchorOK_iff_first.mp h).1

lemma not_leftAnchorOK_of_deg5 {k : ℕ} (hk : k = 1)
    (h5 : (unitNbs M.X (C.poly.v (intVert C r k))).card = 5) : ¬ LeftAnchorOK C r := by
  subst hk
  intro h
  have := (leftAnchorOK_iff_first.mp h).2
  omega

/-- Family-forced truth value of the right `tri4` anchor (`none`: not pinned by the family). -/
def familyRightAnc4 : FamilyTag → Option Bool
  | .triD1 => some true
  | .m1Edge => some false
  | .cleanStrip => some true
  | .E5_5 => some false
  | .A5 => some true
  | .m5e => some false
  | .m5i => some true
  | .Ent_5 => some true
  | .E5_nt => some false
  | .Ant => some true
  | .mnte => some false
  | .mnti => some true
  | .doubleDefect => none
  | .highDefect => none

/-- Family-forced truth value of the left `tri4` anchor (`none`: not pinned by the family). -/
def familyLeftAnc4 : FamilyTag → Option Bool
  | .triD1 => some true
  | .m1Edge => some false
  | .cleanStrip => some true
  | .E5_5 => some false
  | .A5 => some false
  | .m5e => some true
  | .m5i => some true
  | .Ent_5 => some false
  | .E5_nt => some true
  | .Ant => some false
  | .mnte => some true
  | .mnti => some true
  | .doubleDefect => none
  | .highDefect => none

/-- **Right anchors are TRUE on every family whose right face is `tri4`.** -/
theorem family_rightAnchorOK {tag : FamilyTag} (h : IntervalNodeFamily C r tag)
    (hb : familyRightAnc4 tag = some true) : RightAnchorOK C r := by
  cases h with
  | triD1 hlen htri =>
    exact rightAnchorOK_of_last (k := 0) (by omega) (by rw [intVert_zero]; exact htri)
      (by rw [intVert_zero, deg3Idx_deg]; norm_num)
  | cleanStrip _ hdeg4 htri =>
    exact rightAnchorOK_of_last (k := intLen C r - 1) rfl (htri.tri (by omega))
      (le_of_eq (allDeg4_card hdeg4 (by omega) (by omega)))
  | A5 _ _ _ h5 htri =>
    exact rightAnchorOK_of_last (k := intLen C r - 1) rfl (htri.tri (by omega))
      (le_of_eq (uniqueDeg5_card_of_ne h5 (by omega) (by omega) (by omega)))
  | m5i _ _ _ _ h5 htri =>
    exact rightAnchorOK_of_last (k := intLen C r - 1) rfl (htri.tri (by omega))
      (le_of_eq (uniqueDeg5_card_of_ne h5 (by omega) (by omega) (by omega)))
  | Ent_5 _ _ _ hdeg4 hnt =>
    exact rightAnchorOK_of_last (k := intLen C r - 1) rfl (hnt.tri_of_ne (by omega) (by omega))
      (le_of_eq (allDeg4_card hdeg4 (by omega) (by omega)))
  | Ant _ _ _ hdeg4 hnt =>
    exact rightAnchorOK_of_last (k := intLen C r - 1) rfl (hnt.tri_of_ne (by omega) (by omega))
      (le_of_eq (allDeg4_card hdeg4 (by omega) (by omega)))
  | mnti _ _ _ _ hdeg4 hnt =>
    exact rightAnchorOK_of_last (k := intLen C r - 1) rfl (hnt.tri_of_ne (by omega) (by omega))
      (le_of_eq (allDeg4_card hdeg4 (by omega) (by omega)))
  | _ => exact absurd hb (by decide)

/-- **Right anchors are FALSE on every family whose right face is not `tri4`.** -/
theorem family_not_rightAnchorOK {tag : FamilyTag} (h : IntervalNodeFamily C r tag)
    (hb : familyRightAnc4 tag = some false) : ¬ RightAnchorOK C r := by
  cases h with
  | m1Edge hlen hnt =>
    exact not_rightAnchorOK_of_nonTri (k := 0) (by omega) (by rw [intVert_zero]; exact hnt)
  | E5_5 _ c _ h5 _ =>
    exact not_rightAnchorOK_of_deg5 (k := c.val + 1) (by omega) h5.1
  | m5e _ c _ h5 _ =>
    exact not_rightAnchorOK_of_deg5 (k := c.val + 1) (by omega) h5.1
  | E5_nt _ e _ _ hnt =>
    exact not_rightAnchorOK_of_nonTri (k := e.val) (by omega) hnt.1
  | mnte _ e _ _ hnt =>
    exact not_rightAnchorOK_of_nonTri (k := e.val) (by omega) hnt.1
  | _ => exact absurd hb (by decide)

/-- **Left anchors are TRUE on every family whose left face is `tri4`.** -/
theorem family_leftAnchorOK {tag : FamilyTag} (h : IntervalNodeFamily C r tag)
    (hb : familyLeftAnc4 tag = some true) : LeftAnchorOK C r := by
  cases h with
  | triD1 hlen htri =>
    refine leftAnchorOK_of_first (by rw [intVert_zero]; exact htri) ?_
    have e : intVert C r 1 = deg3Idx C (cycNext (numIntervals_pos C) r) := by
      rw [← intVert_last, hlen]
    rw [e, deg3Idx_deg]; norm_num
  | cleanStrip _ hdeg4 htri =>
    exact leftAnchorOK_of_first (htri.tri (by omega))
      (le_of_eq (allDeg4_card hdeg4 (by omega) (by omega)))
  | m5e _ _ _ h5 htri =>
    exact leftAnchorOK_of_first (htri.tri (by omega))
      (le_of_eq (uniqueDeg5_card_of_ne h5 (by omega) (by omega) (by omega)))
  | m5i _ _ _ _ h5 htri =>
    exact leftAnchorOK_of_first (htri.tri (by omega))
      (le_of_eq (uniqueDeg5_card_of_ne h5 (by omega) (by omega) (by omega)))
  | E5_nt _ _ _ hdeg4 hnt =>
    exact leftAnchorOK_of_first (hnt.tri_of_ne (by omega) (by omega))
      (le_of_eq (allDeg4_card hdeg4 (by omega) (by omega)))
  | mnte _ _ _ hdeg4 hnt =>
    exact leftAnchorOK_of_first (hnt.tri_of_ne (by omega) (by omega))
      (le_of_eq (allDeg4_card hdeg4 (by omega) (by omega)))
  | mnti _ _ _ _ hdeg4 hnt =>
    exact leftAnchorOK_of_first (hnt.tri_of_ne (by omega) (by omega))
      (le_of_eq (allDeg4_card hdeg4 (by omega) (by omega)))
  | _ => exact absurd hb (by decide)

/-- **Left anchors are FALSE on every family whose left face is not `tri4`.** -/
theorem family_not_leftAnchorOK {tag : FamilyTag} (h : IntervalNodeFamily C r tag)
    (hb : familyLeftAnc4 tag = some false) : ¬ LeftAnchorOK C r := by
  cases h with
  | m1Edge _ hnt =>
    exact not_leftAnchorOK_of_nonTri (k := 0) rfl (by rw [intVert_zero]; exact hnt)
  | E5_5 _ c _ h5 _ =>
    exact not_leftAnchorOK_of_deg5 (k := c.val + 1) (by omega) h5.1
  | A5 _ c _ h5 _ =>
    exact not_leftAnchorOK_of_deg5 (k := c.val + 1) (by omega) h5.1
  | Ent_5 _ e _ _ hnt =>
    exact not_leftAnchorOK_of_nonTri (k := e.val) (by omega) hnt.1
  | Ant _ e _ _ hnt =>
    exact not_leftAnchorOK_of_nonTri (k := e.val) (by omega) hnt.1
  | _ => exact absurd hb (by decide)

/-- **Family-level right-anchor truth table:** the right anchor of `r` is truthful iff the family
table says so. -/
theorem family_rightAnchorOK_iff {tag : FamilyTag} (h : IntervalNodeFamily C r tag) {b : Bool}
    (hb : familyRightAnc4 tag = some b) : RightAnchorOK C r ↔ b = true := by
  cases b with
  | true => exact iff_of_true (family_rightAnchorOK h hb) rfl
  | false => exact iff_of_false (family_not_rightAnchorOK h hb) (by decide)

/-- **Family-level left-anchor truth table.** -/
theorem family_leftAnchorOK_iff {tag : FamilyTag} (h : IntervalNodeFamily C r tag) {b : Bool}
    (hb : familyLeftAnc4 tag = some b) : LeftAnchorOK C r ↔ b = true := by
  cases b with
  | true => exact iff_of_true (family_leftAnchorOK h hb) rfl
  | false => exact iff_of_false (family_not_leftAnchorOK h hb) (by decide)

/-- **Discharge of `hRA`:** if the certificate's `rightAnc = 1` nodes are only assigned to
intervals whose family table pins a `tri4` right face, hypothesis `hRA` of
`OuterNodeSpec.ruleWindowGeom_of_occurrence` holds. -/
theorem hRA_of_family (I : Fin (numIntervals C) → Nat) (rightAnc : Nat → Nat)
    (tagOf : Fin (numIntervals C) → FamilyTag)
    (hfam : ∀ r, IntervalNodeFamily C r (tagOf r))
    (htable : ∀ r, rightAnc (I r) = 1 → familyRightAnc4 (tagOf r) = some true) :
    ∀ r, rightAnc (I r) = 1 →
      isTriEdge M.X C (C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) r))) ∧
      (unitNbs M.X (C.poly.v (C.poly.prev
        (deg3Idx C (cycNext (numIntervals_pos C) r))))).card ≤ 4 :=
  fun r h => family_rightAnchorOK (hfam r) (htable r h)

/-- **Discharge of `hLA`:** symmetric to `hRA_of_family`. -/
theorem hLA_of_family (I : Fin (numIntervals C) → Nat) (leftAnc : Nat → Nat)
    (tagOf : Fin (numIntervals C) → FamilyTag)
    (hfam : ∀ r, IntervalNodeFamily C r (tagOf r))
    (htable : ∀ r, leftAnc (I r) = 1 → familyLeftAnc4 (tagOf r) = some true) :
    ∀ r, leftAnc (I r) = 1 →
      isTriEdge M.X C (deg3Idx C r) ∧
      (unitNbs M.X (C.poly.v (C.poly.next (deg3Idx C r)))).card ≤ 4 :=
  fun r h => family_leftAnchorOK (hfam r) (htable r h)

/-- **Discharge of `hRA` from flags and degrees** (no family table; covers `doubleDefect` /
`highDefect` nodes): `rightAnc = 1` nodes sit on intervals with a triangular last edge at a
degree-4 penultimate vertex. -/
theorem hRA_of_flags (I : Fin (numIntervals C) → Nat) (rightAnc : Nat → Nat)
    (h : ∀ r, rightAnc (I r) = 1 →
      isTriEdge M.X C (intVert C r (intLen C r - 1)) ∧
      (unitNbs M.X (C.poly.v (intVert C r (intLen C r - 1)))).card = 4) :
    ∀ r, rightAnc (I r) = 1 → RightAnchorOK C r :=
  fun r hr => rightAnchorOK_iff_last.mpr ⟨(h r hr).1, le_of_eq (h r hr).2⟩

/-- **Discharge of `hLA` from flags and degrees.** -/
theorem hLA_of_flags (I : Fin (numIntervals C) → Nat) (leftAnc : Nat → Nat)
    (h : ∀ r, leftAnc (I r) = 1 →
      isTriEdge M.X C (intVert C r 0) ∧ (unitNbs M.X (C.poly.v (intVert C r 1))).card = 4) :
    ∀ r, leftAnc (I r) = 1 → LeftAnchorOK C r :=
  fun r hr => leftAnchorOK_iff_first.mpr ⟨(h r hr).1, le_of_eq (h r hr).2⟩

/-- **`ruleWindowGeom_of_occurrence` with both anchor hypotheses discharged by the family tables:**
`hRA` / `hLA` are no longer hypotheses; only the finite table checks
`rightAnc n = 1 → familyRightAnc4 tag = some true` (resp. left) on realized `(node, family)` pairs
remain. -/
theorem ruleWindowGeom_of_occurrence_of_family (nodeGeom : Nat → GeomBlockSpec)
    (I emSeq : Fin (numIntervals C) → Nat) (rightAnc leftAnc : Nat → Nat)
    (isSink : Nat → Bool)
    (hok : ∀ r, isSink (I r) = false → IntervalNodeOK C (nodeGeom (I r)) r)
    (tagOf : Fin (numIntervals C) → FamilyTag)
    (hfam : ∀ r, IntervalNodeFamily C r (tagOf r))
    (hRt : ∀ r, rightAnc (I r) = 1 → familyRightAnc4 (tagOf r) = some true)
    (hLt : ∀ r, leftAnc (I r) = 1 → familyLeftAnc4 (tagOf r) = some true)
    {rEnd : Fin (numIntervals C)} {rule : RuleSpec}
    (hocc : RuleOccursEndingAt (numIntervals_pos C) I emSeq rightAnc leftAnc rEnd rule)
    (hla : rule.la ≤ 1) (hra : rule.ra ≤ 1)
    (hnosink : ∀ n ∈ rule.nodes, isSink n = false) :
    RuleWindowGeom C nodeGeom
      (Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd) rule ∧
    (rule.la = 1 →
      (unitNbs M.X (C.poly.v (C.poly.prev (deg3Idx C
        (Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd))))).card ≤ 4) ∧
    (rule.ra = 1 →
      (unitNbs M.X (C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C)
        (Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd)
        rule.nodes.length))))).card ≤ 4) :=
  ruleWindowGeom_of_occurrence nodeGeom I emSeq rightAnc leftAnc isSink hok
    (hRA_of_family I rightAnc tagOf hfam hRt) (hLA_of_family I leftAnc tagOf hfam hLt)
    hocc hla hra hnosink

/-! ### 4.2 Cyclic edge-credit transfer -/

/-- **`edge_turn_credit_sum_nonneg` (cyclic edge-credit transfer):** if every interval `r` carries
slacks `slL r, slR r ≥ 0` with `intervalTurn C r + slL r + slR r ≤ W (assign r) * ddeg`, and at
every boundary edge `(r, cycNext r)` the edge credit satisfies
`E (assign r) (assign (cycNext r)) * ddeg ≤ slR r + slL (cycNext r)`, then
`∑ r, intervalTurn C r ≤ (∑ r, (W (assign r) - E (assign r) (assign (cycNext r)))) * ddeg`,
the Gauss–Bonnet sum `3600 ≤ ∑ r, (W - E)` holds, and each interval alone obeys
`intervalTurn C r ≤ W (assign r) * ddeg`. -/
theorem edge_turn_credit_sum_nonneg {N : Type*} (assign : Fin (numIntervals C) → N)
    (W : N → ℤ) (E : N → N → ℤ) (slL slR : Fin (numIntervals C) → ℝ)
    (hL0 : ∀ r, 0 ≤ slL r) (hR0 : ∀ r, 0 ≤ slR r)
    (hint : ∀ r, intervalTurn C r + slL r + slR r ≤ (W (assign r) : ℝ) * ddeg)
    (hedge : ∀ r, (E (assign r) (assign (cycNext (numIntervals_pos C) r)) : ℝ) * ddeg ≤
      slR r + slL (cycNext (numIntervals_pos C) r)) :
    (∑ r : Fin (numIntervals C), intervalTurn C r ≤
      ((∑ r : Fin (numIntervals C),
        (W (assign r) - E (assign r) (assign (cycNext (numIntervals_pos C) r))) : ℤ) : ℝ) * ddeg) ∧
    (3600 ≤ ∑ r : Fin (numIntervals C),
      (W (assign r) - E (assign r) (assign (cycNext (numIntervals_pos C) r)))) ∧
    (∀ r, intervalTurn C r ≤ (W (assign r) : ℝ) * ddeg) := by
  have h := cyclic_edge_credit_sum_ge_3600 C (fun r => W (assign r))
    (fun r => -E (assign r) (assign (cycNext (numIntervals_pos C) r))) slL slR hint
    (fun r => by have := hedge r; push_cast; linarith)
  have hsum : ∑ r : Fin (numIntervals C),
      (W (assign r) - E (assign r) (assign (cycNext (numIntervals_pos C) r))) =
      ∑ r : Fin (numIntervals C),
        (W (assign r) + -E (assign r) (assign (cycNext (numIntervals_pos C) r))) :=
    Finset.sum_congr rfl (fun r _ => sub_eq_add_neg _ _)
  refine ⟨?_, ?_, fun r => by linarith [hint r, hL0 r, hR0 r]⟩
  · rw [hsum, Int.cast_sum, Finset.sum_mul]
    exact h.1
  · rw [hsum]
    exact h.2

/-- **`OuterAssignment` from node weights and pairwise edge credits:** the cyclic edge-credit
transfer instantiates `OuterWindowBridge.OuterAssignment` with `w_e r := -E (I r) (I (cycNext r))`. -/
noncomputable def mkOuterAssignment_of_edge_credits (C : OuterBoundary M.X)
    (I emSeq : Fin (numIntervals C) → Nat) (rightAnc leftAnc : Nat → Nat)
    (W_node : Nat → ℤ) (E : Nat → Nat → ℤ) (slL slR : Fin (numIntervals C) → ℝ)
    (hI_lt : ∀ r, I r < 1023) (hE_lt : ∀ r, emSeq r < 4) (hR_lt : ∀ n, rightAnc n < 4)
    (hW_lo : ∀ r, -900 ≤ W_node (I r)) (hW_hi : ∀ r, W_node (I r) ≤ 600)
    (hE0 : ∀ r, 0 ≤ E (I r) (I (cycNext (numIntervals_pos C) r)))
    (hint : ∀ r, intervalTurn C r + slL r + slR r ≤ (W_node (I r) : ℝ) * ddeg)
    (hedge : ∀ r, (E (I r) (I (cycNext (numIntervals_pos C) r)) : ℝ) * ddeg ≤
      slR r + slL (cycNext (numIntervals_pos C) r)) :
    OuterAssignment M C where
  I := I
  emSeq := emSeq
  rightAnc := rightAnc
  leftAnc := leftAnc
  W_node := W_node
  w_e := fun r => -E (I r) (I (cycNext (numIntervals_pos C) r))
  hI_lt := hI_lt
  hE_lt := hE_lt
  hR_lt := hR_lt
  hW_lo := hW_lo
  hW_hi := hW_hi
  hwe_le := fun r => by
    have := hE0 r
    show -E (I r) (I (cycNext (numIntervals_pos C) r)) ≤ 0
    omega
  hturn_sum := (cyclic_edge_credit_sum_ge_3600 C (fun r => W_node (I r))
    (fun r => -E (I r) (I (cycNext (numIntervals_pos C) r))) slL slR hint
    (fun r => by have := hedge r; push_cast; linarith)).1

/-- **End-to-end: zone credits to `OuterAssignment`.** If every interval `r` has a structural
family `tagOf r` with realized flank kinds `kL r`, `kR r` (two-flank zone), node weight
`W_node (I r) = (tagOf r).baseW`, and edge credits bounded by the adjacent flank credits
(`E (I r) (I (cycNext r)) ≤ (kR r).credit + (kL (cycNext r)).credit`), the certificate assignment
exists with every slack read off the graph. -/
noncomputable def mkOuterAssignment_of_flankKinds (C : OuterBoundary M.X)
    (I emSeq : Fin (numIntervals C) → Nat) (rightAnc leftAnc : Nat → Nat)
    (W_node : Nat → ℤ) (E : Nat → Nat → ℤ)
    (tagOf : Fin (numIntervals C) → FamilyTag)
    (kL kR : Fin (numIntervals C) → FlankKind) (mL mR : Fin (numIntervals C) → ℕ)
    (hI_lt : ∀ r, I r < 1023) (hE_lt : ∀ r, emSeq r < 4) (hR_lt : ∀ n, rightAnc n < 4)
    (hW_lo : ∀ r, -900 ≤ W_node (I r))
    (hW_eq : ∀ r, W_node (I r) = (tagOf r).baseW)
    (hfam : ∀ r, IntervalNodeFamily C r (tagOf r))
    (hL : ∀ r, FlankAt C r (kL r) (mL r)) (hR : ∀ r, FlankAt C r (kR r) (mR r))
    (hLR : ∀ r, mL r + (kL r).len ≤ mR r) (hRle : ∀ r, mR r + (kR r).len ≤ intLen C r - 1)
    (hE0 : ∀ r, 0 ≤ E (I r) (I (cycNext (numIntervals_pos C) r)))
    (hEle : ∀ r, E (I r) (I (cycNext (numIntervals_pos C) r)) ≤
      (kR r).credit + (kL (cycNext (numIntervals_pos C) r)).credit) :
    OuterAssignment M C :=
  mkOuterAssignment_of_edge_credits C I emSeq rightAnc leftAnc W_node E
    (fun r => ((kL r).credit : ℝ) * ddeg) (fun r => ((kR r).credit : ℝ) * ddeg)
    hI_lt hE_lt hR_lt hW_lo
    (fun r => by
      rw [hW_eq r]
      cases tagOf r <;> decide)
    hE0
    (fun r => by
      rw [hW_eq r]
      exact family_side_zone_le (hfam r) (hL r) (hR r) (hLR r) (hRle r))
    (fun r => by
      have h1 : ((E (I r) (I (cycNext (numIntervals_pos C) r)) : ℤ) : ℝ) ≤
          (((kR r).credit + (kL (cycNext (numIntervals_pos C) r)).credit : ℤ) : ℝ) := by
        exact_mod_cast hEle r
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt ddeg_pos)
      push_cast at h2
      show (E (I r) (I (cycNext (numIntervals_pos C) r)) : ℝ) * ddeg ≤
        ((kR r).credit : ℝ) * ddeg + ((kL (cycNext (numIntervals_pos C) r)).credit : ℝ) * ddeg
      linarith)

end Erdos1066.Lower19_72.OuterPentagonCredits
