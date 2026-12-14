module

public import Erdos1066.Lower19_72_OuterMntiM1Geom

@[expose] public section

/-!
# Unconditional mnti outward packing and pentagon routing

The outward sectors use separation from the three named boundary points.
Three outward neighbors supply a low-angle witness on each side. Starting
strictly inside the opposite unit disk, continuity gives a circle exit on
each side; the two-circle rhombus identity forces those exits to coincide.
This phantom apex need not belong to the graph. Folding reflex leg angles
extends the existing numerical pentagon inequality without an orientation
assumption or a new numerical constant.
-/

namespace Erdos1066.Lower19_72.OuterMntiPack

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.GeomBook
open Erdos1066.Lower19_72.ConeChord
open Erdos1066.Lower19_72.OuterInterval
open Erdos1066.Lower19_72.OuterPentagonCredits
open Erdos1066.Lower19_72.OuterTurnBridge
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.OuterDecomp
open Erdos1066.Lower19_72.OuterM1Credits
open Erdos1066.Lower19_72.OuterLawA
open Erdos1066.Lower19_72.OuterClassifyBase
open Erdos1066.Lower19_72.OuterClassifyFine

open Erdos1066.Lower19_72.OuterCleanRun
open Erdos1066.Lower19_72.OuterIntraSep
open Erdos1066.Lower19_72.OuterChord
open Erdos1066.Lower19_72.OuterNodeSpec
open Erdos1066.Lower19_72.OuterColGeo
open Erdos1066.Lower19_72.OuterCrossJunc
open Erdos1066.Lower19_72.OuterStripGeo
open Erdos1066.Lower19_72.OuterGeomDischarge

open Erdos1066.Lower19_72.OuterMntiM1Geom
open Erdos1066.Lower19_72.GeomPentagon
open Erdos1066.Lower19_72.OuterExactOffset
open Erdos1066.Lower19_72.OuterCornerGeo
open Erdos1066.Lower19_72.OuterWindowSound
open Erdos1066.Lower19_72.OuterV6Classes

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
  {r : Fin (numIntervals C)}

/-- A unit neighbor has a representative in a full, half-open angular period. -/
theorem exists_unit_angle_nonneg {q u : Plane} (θ : ℝ) (hd : dist q u = 1) :
    ∃ a : ℝ, 0 ≤ a ∧ a < 2 * Real.pi ∧ u = q + uVec (θ + a) := by
  obtain ⟨a, ha, hb, he⟩ := exists_local_uVec_angle θ hd
  by_cases h : 0 ≤ a
  · exact ⟨a, h, by linarith [Real.pi_pos], he⟩
  · refine ⟨a + 2 * Real.pi, by linarith [Real.pi_pos], by linarith, ?_⟩
    rw [show θ + (a + 2 * Real.pi) = (θ + a) + 2 * Real.pi by ring,
      uVec_add_two_pi]
    exact he

private lemma uVec_add_pi (a : ℝ) : uVec (a + Real.pi) = -uVec a := by
  ext i; fin_cases i <;> simp [uVec, Real.cos_add, Real.sin_add]

/-- The unit circle about a point excludes sixty degrees on each side of
another point on that circle. This statement uses a full angular period. -/
theorem unit_angle_separated {q : Plane} {θ a : ℝ}
    (ha : 0 ≤ a) (hb : a < 2 * Real.pi)
    (hd : 1 ≤ dist (q + uVec (θ + a)) (q + uVec θ)) :
    Real.pi / 3 ≤ a ∧ a ≤ 5 * Real.pi / 3 := by
  have h0 : 0 < a := by
    rcases ha.eq_or_lt with he | he
    · rw [← he, add_zero, dist_self] at hd
      norm_num at hd
    · exact he
  have hl := upper_angle_sep_pi_div_three (q := q) (θ := θ) h0 (by simpa using hb)
    (by simpa only [add_zero, dist_comm] using hd)
  have hh := upper_angle_sep_pi_div_three (q := q) (θ := θ) hb
    (by linarith : 2 * Real.pi - a < 2 * Real.pi)
    (by simpa only [uVec_add_two_pi] using hd)
  exact ⟨by linarith, by linarith⟩

/-- Outward sector in an arbitrary edge frame; none of its centers is required
 to be a boundary vertex. -/
theorem outward_sector_left {p w u : Plane} {φ b t : ℝ}
    (hw : w = p + uVec (φ + b))
    (hb : Real.pi / 3 ≤ b) (hbt : b - Real.pi / 3 ≤ t)
    (ht : t < 2 * Real.pi / 3)
    (hdu : dist w u = 1) (hp : 1 ≤ dist u p)
    (hq : 1 ≤ dist u (p + uVec (φ + t + 2 * Real.pi / 3)))
    (hn : 1 ≤ dist u (p + uVec φ)) :
    ∃ a : ℝ, u = w + uVec (φ + b + Real.pi + a) ∧
      max (Real.pi / 3) (Real.pi - b) ≤ a ∧
      a ≤ 5 * Real.pi / 3 + t - b ∧ a ≤ 5 * Real.pi / 3 := by
  obtain ⟨a, ha, hah, hu⟩ := exists_unit_angle_nonneg (φ + b + Real.pi) hdu
  have hpw : p = w + uVec (φ + b + Real.pi) := by
    rw [hw, uVec_add_pi]; abel
  have hsep := unit_angle_separated ha hah (by rw [← hu, ← hpw]; exact hp)
  have hu' : u = p + uVec (φ + b) + uVec (φ + b - Real.pi + a) := by
    rw [hu, hw]
    rw [show φ + b + Real.pi + a = (φ + b - Real.pi + a) + 2 * Real.pi by ring,
      uVec_add_two_pi]
  have hl := apex_neighbor_ge_alphaR (p := p) (α_L := φ + b) (α_R := φ)
    (a := φ + b - Real.pi + a) (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]) (by rw [← hu']; exact hn)
  have hh := apex_neighbor_le_alphaL (p := p) (α_L := φ + t + 2 * Real.pi / 3)
    (α_R := φ + b) (b := φ + b - Real.pi + a)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (by rw [← hu']; exact hq)
  exact ⟨a, hu, max_le hsep.1 (by linarith), by linarith, hsep.2⟩

/-- Clockwise counterpart of `outward_sector_left`. -/
theorem outward_sector_right {p w u : Plane} {φ b t : ℝ}
    (hw : w = p + uVec (φ + Real.pi - b))
    (hb : Real.pi / 3 ≤ b) (hbt : b - Real.pi / 3 ≤ t)
    (ht : t < 2 * Real.pi / 3)
    (hdu : dist w u = 1) (hp : 1 ≤ dist u p)
    (hq : 1 ≤ dist u (p + uVec (φ - t + Real.pi / 3)))
    (hn : 1 ≤ dist u (p + uVec (φ + Real.pi))) :
    ∃ a : ℝ, u = w + uVec (φ - b - a) ∧
      max (Real.pi / 3) (Real.pi - b) ≤ a ∧
      a ≤ 5 * Real.pi / 3 + t - b ∧ a ≤ 5 * Real.pi / 3 := by
  obtain ⟨v, hv, hvh, huv⟩ := exists_unit_angle_nonneg (φ - b) hdu
  have hpw : p = w + uVec (φ - b) := by
    rw [hw, show φ + Real.pi - b = (φ - b) + Real.pi by ring, uVec_add_pi]
    abel
  have hsep := unit_angle_separated hv hvh (by rw [← huv, ← hpw]; exact hp)
  let a := 2 * Real.pi - v
  have ha : Real.pi / 3 ≤ a ∧ a ≤ 5 * Real.pi / 3 := by
    dsimp [a]; constructor <;> linarith
  have hu : u = w + uVec (φ - b - a) := by
    rw [huv, show φ - b + v = (φ - b - a) + 2 * Real.pi by dsimp [a]; ring,
      uVec_add_two_pi]
  have hu' : u = p + uVec (φ + Real.pi - b) +
      uVec (φ + 2 * Real.pi - b - a) := by
    rw [hu, hw, show φ + 2 * Real.pi - b - a = (φ - b - a) + 2 * Real.pi by ring,
      uVec_add_two_pi]
  have hl := apex_neighbor_le_alphaL (p := p) (α_L := φ + Real.pi)
    (α_R := φ + Real.pi - b) (b := φ + 2 * Real.pi - b - a)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (by rw [← hu']; exact hn)
  have hh := apex_neighbor_ge_alphaR (p := p) (α_L := φ + Real.pi - b)
    (α_R := φ - t + Real.pi / 3) (a := φ + 2 * Real.pi - b - a)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (by rw [← hu']; exact hq)
  exact ⟨a, hu, max_le ha.1 (by linarith), by linarith, ha.2⟩

/-- The previous triangular apex in the frame of the non-triangular edge. -/
theorem mnti_apexA_frame (m : ℕ) :
    ivQ C r m = ivP C r (m + 1) +
      uVec (walkAngle C (deg3Idx C r) (m + 1) + intConc C r m + 2 * Real.pi / 3) := by
  have h := qInt_eq_add_uVec_right (edge_uVec_eq C (deg3Idx C r) m)
  change ivQ C r m = ivP C r (m + 1) +
    uVec (walkAngle C (deg3Idx C r) m + 2 * Real.pi / 3) at h
  rw [intConc_eq_walkAngle_sub]
  convert h using 1; congr 2; ring

/-- The following triangular apex in the frame of the non-triangular edge. -/
theorem mnti_apexB_frame (m : ℕ) :
    ivQ C r (m + 2) = ivP C r (m + 2) +
      uVec (walkAngle C (deg3Idx C r) (m + 1) - intConc C r (m + 1) + Real.pi / 3) := by
  have h := qInt_eq_add_uVec_left (edge_uVec_eq C (deg3Idx C r) (m + 2))
  change ivQ C r (m + 2) = ivP C r (m + 2) +
    uVec (walkAngle C (deg3Idx C r) (m + 2) + Real.pi / 3) at h
  rw [intConc_eq_walkAngle_sub]
  convert h using 1; congr 2; ring

/-- The actual outward neighbors of the left fourth neighbor lie in the
claimed sector; this uses the graph's separation hypothesis at all three
excluded boundary points. -/
theorem mntiOutA_sector {m : ℕ} {wA wB : Plane}
    (d : MntiCornerData C r m wA wB) {ba : ℝ}
    (hwa : wA = ivP C r (m + 1) + uVec (walkAngle C (deg3Idx C r) (m + 1) + ba))
    (hba : Real.pi / 3 ≤ ba) (hbat : ba - Real.pi / 3 ≤ intConc C r m)
    (ht : intConc C r m < 2 * Real.pi / 3) {u : Plane}
    (hu : u ∈ mntiOutA C r m wA wB) :
    ∃ a : ℝ, u = wA + uVec (walkAngle C (deg3Idx C r) (m + 1) + ba + Real.pi + a) ∧
      max (Real.pi / 3) (Real.pi - ba) ≤ a ∧
      a ≤ 5 * Real.pi / 3 + intConc C r m - ba ∧ a ≤ 5 * Real.pi / 3 := by
  have huX := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).1
  have hdu := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).2
  have hne : u ≠ ivP C r (m + 1) ∧ u ≠ ivQ C r m ∧ u ≠ wB := by
    simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using
      (Finset.mem_sdiff.mp hu).2
  have hun : u ≠ ivP C r (m + 2) := fun he => d.cross_nonadjacent.1 (he ▸ hdu)
  have hqX : ivQ C r m ∈ M.X := by
    have hh := d.htriA
    unfold isTriEdge at hh
    rwa [intVert_next] at hh
  have hedge : ivP C r (m + 2) = ivP C r (m + 1) +
      uVec (walkAngle C (deg3Idx C r) (m + 1)) := by
    have hh := edge_uVec_eq C (deg3Idx C r) (m + 1)
    change ivP C r (m + 2) - ivP C r (m + 1) = _ at hh
    exact sub_eq_iff_eq_add.mp hh |>.trans (add_comm _ _)
  exact outward_sector_left hwa hba hbat ht hdu (M.hX huX (C.mem_X _) hne.1)
    (by rw [← mnti_apexA_frame]; exact M.hX huX hqX hne.2.1)
    (by rw [← hedge]; exact M.hX huX (C.mem_X _) hun)

/-- The clockwise sector for the actual right outward-neighbor set. -/
theorem mntiOutB_sector {m : ℕ} {wA wB : Plane}
    (d : MntiCornerData C r m wA wB) {bb : ℝ}
    (hwb : wB = ivP C r (m + 2) +
      uVec (walkAngle C (deg3Idx C r) (m + 1) + Real.pi - bb))
    (hbb : Real.pi / 3 ≤ bb) (hbbt : bb - Real.pi / 3 ≤ intConc C r (m + 1))
    (ht : intConc C r (m + 1) < 2 * Real.pi / 3) {u : Plane}
    (hu : u ∈ mntiOutB C r m wA wB) :
    ∃ a : ℝ, u = wB + uVec (walkAngle C (deg3Idx C r) (m + 1) - bb - a) ∧
      max (Real.pi / 3) (Real.pi - bb) ≤ a ∧
      a ≤ 5 * Real.pi / 3 + intConc C r (m + 1) - bb ∧ a ≤ 5 * Real.pi / 3 := by
  have huX := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).1
  have hdu := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).2
  have hne : u ≠ ivP C r (m + 2) ∧ u ≠ ivQ C r (m + 2) ∧ u ≠ wA := by
    simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using
      (Finset.mem_sdiff.mp hu).2
  have hun : u ≠ ivP C r (m + 1) := fun he => d.cross_nonadjacent.2.1 (he ▸ hdu)
  have hqX : ivQ C r (m + 2) ∈ M.X := by
    have hh := d.htriB
    unfold isTriEdge at hh
    rwa [intVert_next] at hh
  have hedge : ivP C r (m + 1) = ivP C r (m + 2) +
      uVec (walkAngle C (deg3Idx C r) (m + 1) + Real.pi) := by
    rw [uVec_add_pi]
    have hh := edge_uVec_eq C (deg3Idx C r) (m + 1)
    change ivP C r (m + 2) - ivP C r (m + 1) = _ at hh
    rw [← hh]; abel
  exact outward_sector_right hwb hbb hbbt ht hdu (M.hX huX (C.mem_X _) hne.1)
    (by rw [← mnti_apexB_frame]; exact M.hX huX hqX hne.2.1)
    (by rw [← hedge]; exact M.hX huX (C.mem_X _) hun)

private theorem angle_sep_period {q : Plane} {θ a b lo hi : ℝ}
    (ha : lo ≤ a ∧ a ≤ hi) (hb : lo ≤ b ∧ b ≤ hi)
    (hspan : hi - lo < 2 * Real.pi)
    (hd : 1 ≤ dist (q + uVec (θ + a)) (q + uVec (θ + b))) :
    Real.pi / 3 ≤ |a - b| := by
  rcases lt_trichotomy a b with h | h | h
  · have hh := upper_angle_sep_pi_div_three h (by linarith) hd
    rw [abs_of_neg (by linarith)]; linarith
  · subst b; rw [dist_self] at hd; norm_num at hd
  · have hh := upper_angle_sep_pi_div_three h (by linarith)
      (by rw [dist_comm]; exact hd)
    rw [abs_of_pos (by linarith)]; linarith

/-- Three separated unit neighbors in any interval shorter than a full period
span at least 120 degrees; a semicircle assumption is unnecessary. -/
theorem three_unit_neighbors_span_period {U : Finset Plane} {q : Plane} {θ lo hi : ℝ}
    (hU : U ⊆ M.X) (h3 : 3 ≤ U.card) (hspan : hi - lo < 2 * Real.pi)
    (hsector : ∀ u ∈ U, ∃ a : ℝ, u = q + uVec (θ + a) ∧ lo ≤ a ∧ a ≤ hi) :
    2 * (Real.pi / 3) ≤ hi - lo := by
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.mp h3
  obtain ⟨a, hxa, hal, hah⟩ := hsector x hx
  obtain ⟨b, hyb, hbl, hbh⟩ := hsector y hy
  obtain ⟨c, hzc, hcl, hch⟩ := hsector z hz
  have hab := angle_sep_period ⟨hal, hah⟩ ⟨hbl, hbh⟩ hspan
    (by rw [← hxa, ← hyb]; exact M.hX (hU hx) (hU hy) hxy)
  have hac := angle_sep_period ⟨hal, hah⟩ ⟨hcl, hch⟩ hspan
    (by rw [← hxa, ← hzc]; exact M.hX (hU hx) (hU hz) hxz)
  have hbc := angle_sep_period ⟨hbl, hbh⟩ ⟨hcl, hch⟩ hspan
    (by rw [← hyb, ← hzc]; exact M.hX (hU hy) (hU hz) hyz)
  rcases le_abs.mp hab with h1 | h1 <;> rcases le_abs.mp hac with h2 | h2 <;>
    rcases le_abs.mp hbc with h3 | h3 <;> linarith [Real.pi_pos]

/-- Clockwise version of the full-period packing bound. -/
theorem three_unit_neighbors_span_clockwise {U : Finset Plane} {q : Plane} {θ lo hi : ℝ}
    (hU : U ⊆ M.X) (h3 : 3 ≤ U.card) (hspan : hi - lo < 2 * Real.pi)
    (hsector : ∀ u ∈ U, ∃ a : ℝ, u = q + uVec (θ - a) ∧ lo ≤ a ∧ a ≤ hi) :
    2 * (Real.pi / 3) ≤ hi - lo := by
  have hh := three_unit_neighbors_span_period hU h3
    (lo := -hi) (hi := -lo) (θ := θ) (q := q) (by linarith)
    (fun u hu => by
      obtain ⟨a, he, hl, hh⟩ := hsector u hu
      exact ⟨-a, by simpa only [sub_eq_add_neg] using he, by linarith, by linarith⟩)
  linarith

/-- Adjacent fourth neighbors form the exact unit rhombus over the boundary edge. -/
theorem mnti_aw1_rhombus {m : ℕ} {wA wB : Plane}
    (d : MntiCornerData C r m wA wB) (haw : dist wA wB = 1) :
    wB = wA + uVec (walkAngle C (deg3Idx C r) (m + 1)) ∧
      wA = wB + uVec (walkAngle C (deg3Idx C r) (m + 1) + Real.pi) := by
  have he := edge_uVec_eq C (deg3Idx C r) (m + 1)
  change ivP C r (m + 2) - ivP C r (m + 1) = _ at he
  have hr := unit_common_nb_eq_or_rhombus
    (ivP_edge C r (m + 1))
    (by rw [dist_comm]; exact (Finset.mem_filter.mp d.hB).2)
    (Finset.mem_filter.mp d.hA).2
    (by rwa [dist_comm]) d.hneB.2.2.symm
  have hre : wA = ivP C r (m + 1) + wB - ivP C r (m + 2) :=
    hr.resolve_left d.hneA.2.2
  constructor
  · rw [← he, hre]; abel
  · rw [uVec_add_pi, ← he, hre]; abel

/-- The rhombus supplies the additional sixty-degree exclusion before every
left outward neighbor. -/
theorem mntiOutA_sector_aw1 {m : ℕ} {wA wB : Plane}
    (d : MntiCornerData C r m wA wB) (haw : dist wA wB = 1) {ba : ℝ}
    (hwa : wA = ivP C r (m + 1) + uVec (walkAngle C (deg3Idx C r) (m + 1) + ba))
    (hba : Real.pi / 3 ≤ ba) (hbah : ba < Real.pi)
    (hbat : ba - Real.pi / 3 ≤ intConc C r m)
    (ht : intConc C r m < 2 * Real.pi / 3) {u : Plane}
    (hu : u ∈ mntiOutA C r m wA wB) :
    ∃ a : ℝ, u = wA + uVec (walkAngle C (deg3Idx C r) (m + 1) + ba + Real.pi + a) ∧
      4 * Real.pi / 3 - ba ≤ a ∧ a ≤ 5 * Real.pi / 3 + intConc C r m - ba := by
  obtain ⟨a, he, hl, hh, ha⟩ := mntiOutA_sector d hwa hba hbat ht hu
  have hla := le_trans (le_max_right _ _) hl
  have huX := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).1
  have hne : u ≠ wB := by
    intro h; exact (Finset.mem_sdiff.mp hu).2 (by simp [h])
  have hsep := M.hX huX (Finset.mem_filter.mp d.hB).1 hne
  have hwb : wB = wA + uVec ((walkAngle C (deg3Idx C r) (m + 1) + ba + Real.pi) +
      (Real.pi - ba)) := by
    rw [show walkAngle C (deg3Idx C r) (m + 1) + ba + Real.pi + (Real.pi - ba) =
      walkAngle C (deg3Idx C r) (m + 1) + 2 * Real.pi by ring, uVec_add_two_pi]
    exact (mnti_aw1_rhombus d haw).1
  have hlt : Real.pi - ba < a := by
    rcases hla.eq_or_lt with heq | hlt
    · exfalso; apply hne; rw [he, hwb, heq]
    · exact hlt
  have hang := upper_angle_sep_pi_div_three hlt (by linarith [Real.pi_pos])
    (q := wA) (θ := walkAngle C (deg3Idx C r) (m + 1) + ba + Real.pi)
    (by rw [← hwb, ← he, dist_comm]; exact hsep)
  exact ⟨a, he, by linarith, hh⟩

/-- Mirror rhombus-sector exclusion. -/
theorem mntiOutB_sector_aw1 {m : ℕ} {wA wB : Plane}
    (d : MntiCornerData C r m wA wB) (haw : dist wA wB = 1) {bb : ℝ}
    (hwb : wB = ivP C r (m + 2) +
      uVec (walkAngle C (deg3Idx C r) (m + 1) + Real.pi - bb))
    (hbb : Real.pi / 3 ≤ bb) (hbbh : bb < Real.pi)
    (hbbt : bb - Real.pi / 3 ≤ intConc C r (m + 1))
    (ht : intConc C r (m + 1) < 2 * Real.pi / 3) {u : Plane}
    (hu : u ∈ mntiOutB C r m wA wB) :
    ∃ a : ℝ, u = wB + uVec (walkAngle C (deg3Idx C r) (m + 1) - bb - a) ∧
      4 * Real.pi / 3 - bb ≤ a ∧ a ≤ 5 * Real.pi / 3 + intConc C r (m + 1) - bb := by
  obtain ⟨a, he, hl, hh, ha⟩ := mntiOutB_sector d hwb hbb hbbt ht hu
  have hla := le_trans (le_max_right _ _) hl
  have huX := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).1
  have hne : u ≠ wA := by
    intro h; exact (Finset.mem_sdiff.mp hu).2 (by simp [h])
  have hsep := M.hX huX (Finset.mem_filter.mp d.hA).1 hne
  have hwa : wA = wB + uVec ((walkAngle C (deg3Idx C r) (m + 1) - bb) -
      (Real.pi - bb)) := by
    have hh := (mnti_aw1_rhombus d haw).2
    rw [show walkAngle C (deg3Idx C r) (m + 1) + Real.pi =
      (walkAngle C (deg3Idx C r) (m + 1) - bb - (Real.pi - bb)) + 2 * Real.pi by ring,
      uVec_add_two_pi] at hh
    exact hh
  have hlt : Real.pi - bb < a := by
    rcases hla.eq_or_lt with heq | hlt
    · exfalso; apply hne; rw [he, hwa, heq]
    · exact hlt
  have hang := upper_angle_sep_pi_div_three (show -a < -(Real.pi - bb) by linarith)
    (by linarith [Real.pi_pos]) (q := wB)
    (θ := walkAngle C (deg3Idx C r) (m + 1) - bb)
    (by simpa only [← sub_eq_add_neg, ← he, ← hwa] using hsep)
  exact ⟨a, he, by linarith, hh⟩

/-- The adjacent-neighbor only-33 case forces at least 120 degrees of local
concavity, with no outward-packing assumption. -/
theorem mnti_only33_aw1_conc {m : ℕ} {wA wB : Plane}
    (d : MntiCornerData C r m wA wB) (h33 : IsOnly33 C r m wA wB)
    (haw : dist wA wB = 1) :
    2 * Real.pi / 3 ≤ intConc C r m + intConc C r (m + 1) := by
  by_contra hn
  have ht : intConc C r m + intConc C r (m + 1) < 2 * Real.pi / 3 := lt_of_not_ge hn
  have hta := intConc_nonneg (C := C) (r := r) (j := m) (by have := d.hlen; omega)
  have htb := intConc_nonneg (C := C) (r := r) (j := m + 1) (by have := d.hlen; omega)
  obtain ⟨ba, bb, hwa, hwb, hba, hbb, hbat, hbbt⟩ := d.angles
  have hA := three_unit_neighbors_span_period (M := M)
    (U := mntiOutA C r m wA wB) (q := wA)
    (θ := walkAngle C (deg3Idx C r) (m + 1) + ba + Real.pi)
    (lo := 4 * Real.pi / 3 - ba) (hi := 5 * Real.pi / 3 + intConc C r m - ba)
    (fun _ hu => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).1) h33.1
    (by linarith [Real.pi_pos])
    (fun _ hu => mntiOutA_sector_aw1 d haw hwa hba (by linarith) hbat (by linarith) hu)
  have hB := three_unit_neighbors_span_clockwise (M := M)
    (U := mntiOutB C r m wA wB) (q := wB)
    (θ := walkAngle C (deg3Idx C r) (m + 1) - bb)
    (lo := 4 * Real.pi / 3 - bb) (hi := 5 * Real.pi / 3 + intConc C r (m + 1) - bb)
    (fun _ hu => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).1) h33.2
    (by linarith [Real.pi_pos])
    (fun _ hu => mntiOutB_sector_aw1 d haw hwb hbb (by linarith) hbbt (by linarith) hu)
  linarith

/-- Among three separated neighbors, one is at least 120 degrees below the
sector's upper endpoint. The witness remains a member of the original set. -/
theorem three_neighbors_low_witness {U : Finset Plane} {q : Plane} {θ lo hi : ℝ}
    (hU : U ⊆ M.X) (h3 : 3 ≤ U.card) (hspan : hi - lo < 2 * Real.pi)
    (hsector : ∀ u ∈ U, ∃ a : ℝ, u = q + uVec (θ + a) ∧ lo ≤ a ∧ a ≤ hi) :
    ∃ u ∈ U, ∃ a : ℝ, u = q + uVec (θ + a) ∧ lo ≤ a ∧ a + 2 * Real.pi / 3 ≤ hi := by
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.mp h3
  obtain ⟨a, hxa, hal, hah⟩ := hsector x hx
  obtain ⟨b, hyb, hbl, hbh⟩ := hsector y hy
  obtain ⟨c, hzc, hcl, hch⟩ := hsector z hz
  have hab := angle_sep_period ⟨hal, hah⟩ ⟨hbl, hbh⟩ hspan
    (by rw [← hxa, ← hyb]; exact M.hX (hU hx) (hU hy) hxy)
  have hac := angle_sep_period ⟨hal, hah⟩ ⟨hcl, hch⟩ hspan
    (by rw [← hxa, ← hzc]; exact M.hX (hU hx) (hU hz) hxz)
  have hbc := angle_sep_period ⟨hbl, hbh⟩ ⟨hcl, hch⟩ hspan
    (by rw [← hyb, ← hzc]; exact M.hX (hU hy) (hU hz) hyz)
  have he : a + 2 * Real.pi / 3 ≤ hi ∨ b + 2 * Real.pi / 3 ≤ hi ∨
      c + 2 * Real.pi / 3 ≤ hi := by
    rcases le_abs.mp hab with h1 | h1 <;> rcases le_abs.mp hac with h2 | h2 <;>
      rcases le_abs.mp hbc with h3 | h3 <;>
      first | exact Or.inl (by linarith) | exact Or.inr (Or.inl (by linarith)) |
        exact Or.inr (Or.inr (by linarith))
  rcases he with h | h | h
  · exact ⟨x, hx, a, hxa, hal, h⟩
  · exact ⟨y, hy, b, hyb, hbl, h⟩
  · exact ⟨z, hz, c, hzc, hcl, h⟩

private theorem angle_sep_period_clockwise {q : Plane} {θ a b lo hi : ℝ}
    (ha : lo ≤ a ∧ a ≤ hi) (hb : lo ≤ b ∧ b ≤ hi)
    (hspan : hi - lo < 2 * Real.pi)
    (hd : 1 ≤ dist (q + uVec (θ - a)) (q + uVec (θ - b))) :
    Real.pi / 3 ≤ |a - b| := by
  have hh := angle_sep_period (q := q) (θ := θ) (lo := -hi) (hi := -lo)
    (a := -a) (b := -b) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    (by linarith) (by simpa only [sub_eq_add_neg] using hd)
  rwa [show -a - -b = -(a - b) by ring, abs_neg] at hh

theorem three_neighbors_low_witness_clockwise {U : Finset Plane} {q : Plane} {θ lo hi : ℝ}
    (hU : U ⊆ M.X) (h3 : 3 ≤ U.card) (hspan : hi - lo < 2 * Real.pi)
    (hsector : ∀ u ∈ U, ∃ a : ℝ, u = q + uVec (θ - a) ∧ lo ≤ a ∧ a ≤ hi) :
    ∃ u ∈ U, ∃ a : ℝ, u = q + uVec (θ - a) ∧ lo ≤ a ∧ a + 2 * Real.pi / 3 ≤ hi := by
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.mp h3
  obtain ⟨a, hxa, hal, hah⟩ := hsector x hx
  obtain ⟨b, hyb, hbl, hbh⟩ := hsector y hy
  obtain ⟨c, hzc, hcl, hch⟩ := hsector z hz
  have hab := angle_sep_period_clockwise ⟨hal, hah⟩ ⟨hbl, hbh⟩ hspan
    (by rw [← hxa, ← hyb]; exact M.hX (hU hx) (hU hy) hxy)
  have hac := angle_sep_period_clockwise ⟨hal, hah⟩ ⟨hcl, hch⟩ hspan
    (by rw [← hxa, ← hzc]; exact M.hX (hU hx) (hU hz) hxz)
  have hbc := angle_sep_period_clockwise ⟨hbl, hbh⟩ ⟨hcl, hch⟩ hspan
    (by rw [← hyb, ← hzc]; exact M.hX (hU hy) (hU hz) hyz)
  have he : a + 2 * Real.pi / 3 ≤ hi ∨ b + 2 * Real.pi / 3 ≤ hi ∨
      c + 2 * Real.pi / 3 ≤ hi := by
    rcases le_abs.mp hab with h1 | h1 <;> rcases le_abs.mp hac with h2 | h2 <;>
      rcases le_abs.mp hbc with h3 | h3 <;>
      first | exact Or.inl (by linarith) | exact Or.inr (Or.inl (by linarith)) |
        exact Or.inr (Or.inr (by linarith))
  rcases he with h | h | h
  · exact ⟨x, hx, a, hxa, hal, h⟩
  · exact ⟨y, hy, b, hyb, hbl, h⟩
  · exact ⟨z, hz, c, hzc, hcl, h⟩

private theorem fold_pentagon_angle {g : ℝ}
    (hlo : Real.pi / 3 ≤ g) (hhi : g ≤ 5 * Real.pi / 3) :
    ∃ g' : ℝ, Real.pi / 3 ≤ g' ∧ g' ≤ Real.pi ∧
      Real.sin (g' / 2) = Real.sin (g / 2) ∧
      -g' / 2 + max 0 (g' - 2 * Real.pi / 3) ≤
        -g / 2 + max 0 (g - 2 * Real.pi / 3) := by
  by_cases h : g ≤ Real.pi
  · exact ⟨g, hlo, h, rfl, le_rfl⟩
  · refine ⟨2 * Real.pi - g, by linarith, by linarith, ?_, ?_⟩
    · rw [show (2 * Real.pi - g) / 2 = Real.pi - g / 2 by ring, Real.sin_pi_sub]
    · rw [max_eq_right (by linarith [Real.pi_pos] : 0 ≤ g - 2 * Real.pi / 3)]
      by_cases h' : 2 * Real.pi - g ≤ 2 * Real.pi / 3
      · rw [max_eq_left (by linarith)]; linarith [Real.pi_pos]
      · rw [max_eq_right (by linarith)]; linarith

/-- The numerical pentagon inequality also holds for reflex leg angles up to
300 degrees: reflecting such an angle preserves its chord and only reduces
the expression to which the upstream bound applies. -/
theorem pentagon_gt_259_full_angles {ga gb θ : ℝ}
    (hal : Real.pi / 3 ≤ ga) (hah : ga ≤ 5 * Real.pi / 3)
    (hbl : Real.pi / 3 ≤ gb) (hbh : gb ≤ 5 * Real.pi / 3)
    (htl : 0 ≤ θ) (hth : θ ≤ Real.pi)
    (hloc : (2 * Real.sin (ga / 2)) ^ 2 + (2 * Real.sin (gb / 2)) ^ 2 -
      2 * (2 * Real.sin (ga / 2)) * (2 * Real.sin (gb / 2)) * Real.cos θ = 1) :
    259 * Real.pi / 1800 < Real.pi - (ga + gb) / 2 - θ +
      max 0 (ga - 2 * Real.pi / 3) + max 0 (gb - 2 * Real.pi / 3) := by
  obtain ⟨a, ha, hah', hsa, hfa⟩ := fold_pentagon_angle hal hah
  obtain ⟨b, hb, hbh', hsb, hfb⟩ := fold_pentagon_angle hbl hbh
  have hh := midnt_pentagon_gt_259 ha hah' hb hbh' htl hth
    (by rw [hsa, hsb]; exact hloc)
  linarith

private theorem unit_step_dist (p : Plane) (θ : ℝ) : dist p (p + uVec θ) = 1 := by
  have hs : dist p (p + uVec θ) ^ 2 = 1 := by
    rw [plane_dist_sq]
    simp only [PiLp.add_apply, uVec, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  nlinarith [dist_nonneg (x := p) (y := p + uVec θ)]

private lemma equil_identity (x : ℝ) :
    uVec x + uVec (x + Real.pi + Real.pi / 3) = uVec (x - Real.pi / 3) := by
  have h := uVec_add_two_pi_div_three (x - Real.pi / 3)
  rw [show x - Real.pi / 3 + Real.pi / 3 = x by ring,
    show x - Real.pi / 3 + 2 * Real.pi / 3 = x + Real.pi / 3 by ring] at h
  rw [show x + Real.pi + Real.pi / 3 = (x + Real.pi / 3) + Real.pi by ring,
    uVec_add_pi, ← h]
  abel

/-- The first permitted angular position is strictly inside the opposite
unit disk. This is the exact starting point for the continuity argument. -/
theorem outward_start_in_disk {pA pB wA wB : Plane} {φ ba bb : ℝ}
    (hedge : pB - pA = uVec φ)
    (hwa : wA = pA + uVec (φ + ba))
    (hwb : wB = pB + uVec (φ + Real.pi - bb))
    (hal : Real.pi / 3 < ba) (hah : ba < Real.pi)
    (hbl : Real.pi / 3 < bb) (hbh : bb < Real.pi)
    (hsum : ba + bb < 4 * Real.pi / 3) :
    dist (wA + uVec (φ + ba + Real.pi + max (Real.pi / 3) (Real.pi - ba))) wB < 1 := by
  by_cases h : Real.pi / 3 ≤ Real.pi - ba
  · rw [max_eq_right h, show φ + ba + Real.pi + (Real.pi - ba) = φ + 2 * Real.pi by ring,
      uVec_add_two_pi, hwa, hwb]
    rw [show φ + Real.pi - bb = φ + (Real.pi - bb) by ring]
    exact outer_midnt_tpb_in_wb_disk hedge (by linarith) hsum
  · rw [max_eq_left (le_of_not_ge h), hwa, hwb, add_assoc, equil_identity]
    have hh := outer_midnt_equil_in_wb_disk hedge hal hah hbl hbh hsum
    rw [show φ + ba - Real.pi / 3 = φ + (ba - Real.pi / 3) by ring,
      show φ + Real.pi - bb = φ + (Real.pi - bb) by ring]
    exact hh

private noncomputable def mirror (v : Plane) : Plane := !₂[v 0, -v 1]

private lemma mirror_add (u v : Plane) : mirror (u + v) = mirror u + mirror v := by
  ext i; fin_cases i <;> simp [mirror]; ring

private lemma mirror_sub (u v : Plane) : mirror (u - v) = mirror u - mirror v := by
  ext i; fin_cases i <;> simp [mirror]; ring

private lemma mirror_uVec (a : ℝ) : mirror (uVec a) = uVec (-a) := by
  ext i; fin_cases i <;> simp [mirror, uVec]

private lemma mirror_dist (u v : Plane) : dist (mirror u) (mirror v) = dist u v := by
  have hs : dist (mirror u) (mirror v) ^ 2 = dist u v ^ 2 := by
    rw [plane_dist_sq, plane_dist_sq]
    simp [mirror]; ring
  nlinarith [dist_nonneg (x := mirror u) (y := mirror v), dist_nonneg (x := u) (y := v)]

/-- Clockwise version of the starting disk overlap. -/
theorem outward_start_in_disk_right {pA pB wA wB : Plane} {φ ba bb : ℝ}
    (hedge : pB - pA = uVec φ)
    (hwa : wA = pA + uVec (φ + ba))
    (hwb : wB = pB + uVec (φ + Real.pi - bb))
    (hal : Real.pi / 3 < ba) (hah : ba < Real.pi)
    (hbl : Real.pi / 3 < bb) (hbh : bb < Real.pi)
    (hsum : ba + bb < 4 * Real.pi / 3) :
    dist (wB + uVec (φ - bb - max (Real.pi / 3) (Real.pi - bb))) wA < 1 := by
  have he : mirror pA - mirror pB = uVec (-φ - Real.pi) := by
    have hh := congrArg mirror hedge
    rw [mirror_sub, mirror_uVec] at hh
    have hp : uVec (-φ - Real.pi) = -uVec (-φ) := by
      have h := uVec_add_pi (-φ - Real.pi)
      rw [sub_add_cancel] at h
      rw [h, neg_neg]
    rw [hp, ← hh]; abel
  have ha : mirror wB = mirror pB + uVec (-φ - Real.pi + bb) := by
    rw [hwb, mirror_add, mirror_uVec]; congr 2; ring
  have hb : mirror wA = mirror pA + uVec (-φ - Real.pi + Real.pi - ba) := by
    rw [hwa, mirror_add, mirror_uVec]; congr 2; ring
  have hh := outward_start_in_disk he ha hb hbl hbh hal hah (by linarith)
  have heq : mirror (wB + uVec (φ - bb - max (Real.pi / 3) (Real.pi - bb))) =
      mirror wB + uVec (-φ - Real.pi + bb + Real.pi + max (Real.pi / 3) (Real.pi - bb)) := by
    rw [mirror_add, mirror_uVec]; congr 2; ring
  rw [← heq, mirror_dist] at hh
  exact hh

/-- A continuous circular arc starting inside a unit disk and ending outside
it contains a common point of the two unit circles. -/
theorem circle_arc_exit {q w : Plane} {θ lo hi : ℝ} (hab : lo ≤ hi)
    (hl : dist (q + uVec (θ + lo)) w < 1)
    (hh : 1 ≤ dist (q + uVec (θ + hi)) w) :
    ∃ a : ℝ, lo ≤ a ∧ a ≤ hi ∧ dist (q + uVec (θ + a)) w = 1 := by
  have hc : Continuous (fun a : ℝ => dist (q + uVec (θ + a)) w ^ 2) := by
    simp_rw [plane_dist_sq]
    simp only [PiLp.add_apply, uVec, Matrix.cons_val_zero, Matrix.cons_val_one]
    fun_prop
  have hl' : dist (q + uVec (θ + lo)) w ^ 2 ≤ 1 := by
    nlinarith [dist_nonneg (x := q + uVec (θ + lo)) (y := w)]
  have hh' : 1 ≤ dist (q + uVec (θ + hi)) w ^ 2 := by nlinarith
  obtain ⟨a, ha, he⟩ := intermediate_value_Icc hab hc.continuousOn ⟨hl', hh'⟩
  exact ⟨a, ha.1, ha.2, by nlinarith [dist_nonneg (x := q + uVec (θ + a)) (y := w)]⟩

theorem circle_arc_exit_clockwise {q w : Plane} {θ lo hi : ℝ} (hab : lo ≤ hi)
    (hl : dist (q + uVec (θ - lo)) w < 1)
    (hh : 1 ≤ dist (q + uVec (θ - hi)) w) :
    ∃ a : ℝ, lo ≤ a ∧ a ≤ hi ∧ dist (q + uVec (θ - a)) w = 1 := by
  have hc : Continuous (fun a : ℝ => dist (q + uVec (θ - a)) w ^ 2) := by
    simp_rw [plane_dist_sq]
    simp only [PiLp.add_apply, uVec, Matrix.cons_val_zero, Matrix.cons_val_one]
    fun_prop
  have hl' : dist (q + uVec (θ - lo)) w ^ 2 ≤ 1 := by
    nlinarith [dist_nonneg (x := q + uVec (θ - lo)) (y := w)]
  have hh' : 1 ≤ dist (q + uVec (θ - hi)) w ^ 2 := by nlinarith
  obtain ⟨a, ha, he⟩ := intermediate_value_Icc hab hc.continuousOn ⟨hl', hh'⟩
  exact ⟨a, ha.1, ha.2, by nlinarith [dist_nonneg (x := q + uVec (θ - a)) (y := w)]⟩

/-- Two circle exits in the upward-facing arcs are the same intersection.
The alternative intersection would force the sum of the two positive
forward angles to vanish. -/
theorem upper_arc_common_point {wA wB : Plane} {φ a b : ℝ}
    (hne : wA ≠ wB) (ha : 0 < a) (hb : 0 ≤ b) (hsum : a + b < 2 * Real.pi)
    (hA : dist (wA + uVec (φ + a)) wB = 1)
    (hB : dist (wB + uVec (φ + Real.pi - b)) wA = 1) :
    wA + uVec (φ + a) = wB + uVec (φ + Real.pi - b) := by
  have hh := unit_common_nb_eq_or_rhombus (unit_step_dist wA (φ + a))
    (by rwa [dist_comm]) (by rwa [dist_comm]) (unit_step_dist wB (φ + Real.pi - b)) hne
  rcases hh with he | he
  · exact he.symm
  · have hv : uVec (φ + a) = uVec (φ - b) := by
      calc
        uVec (φ + a) = wB - (wA + wB - (wA + uVec (φ + a))) := by abel
        _ = wB - (wB + uVec (φ + Real.pi - b)) := by rw [← he]
        _ = uVec (φ - b) := by
          rw [show φ + Real.pi - b = (φ - b) + Real.pi by ring, uVec_add_pi]; abel
    have hs := uVec_dist_sq (φ + a) (φ - b)
    rw [hv, dist_self, show φ + a - (φ - b) = a + b by ring] at hs
    have hc : Real.cos (a + b) = 1 := by linarith
    have hz := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) hsum).mp hc
    exfalso; linarith

theorem pentagon_triangle_full_angles {pA pB s₁ : Plane} {γa γb ψ θ : ℝ}
    (hγa_lo : Real.pi / 3 ≤ γa) (hγa_hi : γa ≤ 5 * Real.pi / 3)
    (hγb_lo : Real.pi / 3 ≤ γb) (hγb_hi : γb ≤ 5 * Real.pi / 3)
    (hθ_lo : 0 ≤ θ) (hθ_hi : θ ≤ Real.pi)
    (hdAB : dist pA pB = 1)
    (hpA : pA = s₁ + (2 * Real.sin (γa / 2)) • uVec ψ)
    (hpB : pB = s₁ + (2 * Real.sin (γb / 2)) • uVec (ψ + θ)) :
    259 * Real.pi / 1800 <
      Real.pi - (γa + γb) / 2 - θ + max 0 (γa - 2 * Real.pi / 3) + max 0 (γb - 2 * Real.pi / 3) := by
  apply pentagon_gt_259_full_angles hγa_lo hγa_hi hγb_lo hγb_hi hθ_lo hθ_hi
  have hsq : dist pA pB ^ 2 = 1 := by rw [hdAB]; norm_num
  rw [hpA, hpB, plane_dist_sq] at hsq
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, uVec,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hsq
  set ra := 2 * Real.sin (γa / 2)
  set rb := 2 * Real.sin (γb / 2)
  have h1 := Real.sin_sq_add_cos_sq ψ
  have h2 := Real.sin_sq_add_cos_sq (ψ + θ)
  have hc := Real.cos_sub (ψ + θ) ψ
  rw [show ψ + θ - ψ = θ by ring] at hc
  linear_combination hsq - ra ^ 2 * h1 - rb ^ 2 * h2 - 2 * ra * rb * hc

theorem pentagon_frame_full_angles {pA pB wa wb s₁ : Plane} {φ ba bb γa γb : ℝ}
    (hAB : pB - pA = uVec φ)
    (hwa : wa = pA + uVec (φ + ba)) (hwb : wb = pB + uVec (φ + Real.pi - bb))
    (hsa : s₁ = wa + uVec (φ + ba + Real.pi + γa)) (hsb : s₁ = wb + uVec (φ - bb - γb))
    (hγa_lo : Real.pi / 3 ≤ γa) (hγa_hi : γa ≤ 5 * Real.pi / 3)
    (hγb_lo : Real.pi / 3 ≤ γb) (hγb_hi : γb ≤ 5 * Real.pi / 3)
    (hθ_lo : 0 ≤ 2 * Real.pi - ba - bb - (γa + γb) / 2)
    (hθ_hi : 2 * Real.pi - ba - bb - (γa + γb) / 2 ≤ Real.pi) :
    259 * Real.pi / 1800 <
      (ba + bb - Real.pi) + max 0 (γa - 2 * Real.pi / 3) + max 0 (γb - 2 * Real.pi / 3) := by
  have hdAB : dist pA pB = 1 := by
    have h0 : pB 0 - pA 0 = Real.cos φ := by
      have := congrArg (fun v : Plane => v 0) hAB
      simpa [uVec] using this
    have h1 : pB 1 - pA 1 = Real.sin φ := by
      have := congrArg (fun v : Plane => v 1) hAB
      simpa [uVec] using this
    have hsq : dist pA pB ^ 2 = 1 := by
      rw [plane_dist_sq]
      have hsc := Real.sin_sq_add_cos_sq φ
      have e : (pA 0 - pB 0) ^ 2 + (pA 1 - pB 1) ^ 2 =
          (pB 0 - pA 0) ^ 2 + (pB 1 - pA 1) ^ 2 := by ring
      rw [e, h0, h1]
      linarith
    nlinarith [dist_nonneg (x := pA) (y := pB)]
  have hpA : pA = s₁ + (2 * Real.sin (γa / 2)) •
      uVec (φ + ba + Real.pi / 2 + γa / 2) := by
    rw [hsa, hwa]
    have h := iso_leg pA (φ + ba + γa / 2) (γa / 2)
    rw [show φ + ba + γa / 2 - γa / 2 = φ + ba by ring,
      show φ + ba + γa / 2 + γa / 2 + Real.pi = φ + ba + Real.pi + γa by ring,
      show φ + ba + γa / 2 + Real.pi / 2 = φ + ba + Real.pi / 2 + γa / 2 by ring] at h
    exact h
  have hpB : pB = s₁ + (2 * Real.sin (γb / 2)) •
      uVec (φ + ba + Real.pi / 2 + γa / 2 + (2 * Real.pi - ba - bb - (γa + γb) / 2)) := by
    rw [hsb, hwb]
    have h := iso_leg' pB (φ - bb - γb / 2) (γb / 2)
    rw [show φ - bb - γb / 2 - γb / 2 = φ - bb - γb by ring,
      show φ - bb - γb / 2 + γb / 2 + Real.pi = φ + Real.pi - bb by ring] at h
    rw [show φ + ba + Real.pi / 2 + γa / 2 + (2 * Real.pi - ba - bb - (γa + γb) / 2) =
      φ - bb - γb / 2 + Real.pi / 2 + 2 * Real.pi by ring, uVec_add_two_pi]
    exact h
  have h := pentagon_triangle_full_angles hγa_lo hγa_hi hγb_lo hγb_hi hθ_lo hθ_hi hdAB hpA hpB
  linarith

/-- Two low outward neighbors yield a phantom pentagon, whether or not the
outward sets have an actual common member. Its angle inequality is sufficient
for the mnti high certificate. -/
theorem low_neighbors_pentagon_bound {pA pB wA wB : Plane} {φ ba bb ta tb a b : ℝ}
    (hedge : pB - pA = uVec φ)
    (hwa : wA = pA + uVec (φ + ba))
    (hwb : wB = pB + uVec (φ + Real.pi - bb)) (hne : wA ≠ wB)
    (hal : Real.pi / 3 < ba) (hah : ba < Real.pi)
    (hbl : Real.pi / 3 < bb) (hbh : bb < Real.pi)
    (hbat : ba - Real.pi / 3 ≤ ta) (hbbt : bb - Real.pi / 3 ≤ tb)
    (ht : ta + tb < 2 * Real.pi / 3)
    (halow : max (Real.pi / 3) (Real.pi - ba) ≤ a) (hahigh : a ≤ Real.pi + ta - ba)
    (hblow : max (Real.pi / 3) (Real.pi - bb) ≤ b) (hbhigh : b ≤ Real.pi + tb - bb)
    (hA : 1 ≤ dist (wA + uVec (φ + ba + Real.pi + a)) wB)
    (hB : 1 ≤ dist (wB + uVec (φ - bb - b)) wA) :
    Real.pi / 3 + (259 : ℝ) * ddeg < ta + tb := by
  have hs : ba + bb < 4 * Real.pi / 3 := by linarith
  have hstartA := outward_start_in_disk hedge hwa hwb hal hah hbl hbh hs
  have hstartB := outward_start_in_disk_right hedge hwa hwb hal hah hbl hbh hs
  obtain ⟨ga, hgal, hgah, hgaunit⟩ := circle_arc_exit halow hstartA hA
  obtain ⟨gb, hgbl, hgbh, hgbunit⟩ := circle_arc_exit_clockwise hblow hstartB hB
  have hga60 := le_trans (le_max_left _ _) hgal
  have hgb60 := le_trans (le_max_left _ _) hgbl
  have hgap := le_trans (le_max_right _ _) hgal
  have hgbp := le_trans (le_max_right _ _) hgbl
  have hgal' : max (Real.pi / 3) (Real.pi - ba) < ga := by
    rcases hgal.eq_or_lt with he | he
    · rw [he, hgaunit] at hstartA; norm_num at hstartA
    · exact he
  have hra : wA + uVec (φ + ba + Real.pi + ga) = wA + uVec (φ + (ba + ga - Real.pi)) := by
    rw [show φ + ba + Real.pi + ga = (φ + (ba + ga - Real.pi)) + 2 * Real.pi by ring,
      uVec_add_two_pi]
  have hrb : wB + uVec (φ - bb - gb) = wB + uVec (φ + Real.pi - (bb + gb - Real.pi)) := by
    rw [show φ + Real.pi - (bb + gb - Real.pi) = (φ - bb - gb) + 2 * Real.pi by ring,
      uVec_add_two_pi]
  have hcommon := upper_arc_common_point hne
    (a := ba + ga - Real.pi) (b := bb + gb - Real.pi)
    (by have := le_max_right (Real.pi / 3) (Real.pi - ba); linarith)
    (by linarith) (by linarith [Real.pi_pos])
    (by rw [← hra]; exact hgaunit) (by rw [← hrb]; exact hgbunit)
  have hsb : wA + uVec (φ + ba + Real.pi + ga) = wB + uVec (φ - bb - gb) := by
    rw [hra, hrb]; exact hcommon
  have hpa : ba - Real.pi / 3 + max 0 (ga - 2 * Real.pi / 3) ≤ ta := by
    rcases le_total ga (2 * Real.pi / 3) with h | h
    · rw [max_eq_left (by linarith)]; linarith
    · rw [max_eq_right (by linarith)]; linarith
  have hpb : bb - Real.pi / 3 + max 0 (gb - 2 * Real.pi / 3) ≤ tb := by
    rcases le_total gb (2 * Real.pi / 3) with h | h
    · rw [max_eq_left (by linarith)]; linarith
    · rw [max_eq_right (by linarith)]; linarith
  have hh := pentagon_frame_full_angles hedge hwa hwb rfl hsb
    hga60 (by linarith [Real.pi_pos]) hgb60 (by linarith [Real.pi_pos])
    (by linarith) (by linarith)
  unfold ddeg
  linarith

/-- The fourth neighbors' base angles are strictly greater than sixty degrees;
equality would make one of them a common neighbor of the non-triangular edge. -/
theorem mnti_base_angles_strict {m : ℕ} {wA wB : Plane}
    (d : MntiCornerData C r m wA wB) {ba bb : ℝ}
    (hwa : wA = ivP C r (m + 1) + uVec (walkAngle C (deg3Idx C r) (m + 1) + ba))
    (hwb : wB = ivP C r (m + 2) +
      uVec (walkAngle C (deg3Idx C r) (m + 1) + Real.pi - bb))
    (ha : Real.pi / 3 ≤ ba) (hb : Real.pi / 3 ≤ bb) :
    Real.pi / 3 < ba ∧ Real.pi / 3 < bb := by
  have he := edge_uVec_eq C (deg3Idx C r) (m + 1)
  have hqa := qInt_eq_add_uVec_left he
  have hqb := qInt_eq_add_uVec_right he
  change ivQ C r (m + 1) = ivP C r (m + 1) +
    uVec (walkAngle C (deg3Idx C r) (m + 1) + Real.pi / 3) at hqa
  change ivQ C r (m + 1) = ivP C r (m + 2) +
    uVec (walkAngle C (deg3Idx C r) (m + 1) + 2 * Real.pi / 3) at hqb
  constructor
  · rcases ha.eq_or_lt with h | h
    · exfalso; apply d.cross_nonadjacent.1
      rw [hwa, ← h, ← hqa, dist_comm]
      exact (ivQ_dists C r (m + 1)).2
    · exact h
  · rcases hb.eq_or_lt with h | h
    · exfalso; apply d.cross_nonadjacent.2.1
      rw [hwb, ← h, show walkAngle C (deg3Idx C r) (m + 1) + Real.pi - Real.pi / 3 =
        walkAngle C (deg3Idx C r) (m + 1) + 2 * Real.pi / 3 by ring, ← hqb, dist_comm]
      exact (ivQ_dists C r (m + 1)).1
    · exact h

/-- The full only-33 local geometric conclusion for the genuine fourth
neighbors, without a prescribed common outward neighbor or a packing premise. -/
theorem mnti_only33_local {m : ℕ} {wA wB : Plane}
    (d : MntiCornerData C r m wA wB) (h33 : IsOnly33 C r m wA wB) :
    2 * Real.pi / 3 ≤ intConc C r m + intConc C r (m + 1) ∨
      Real.pi / 3 + (259 : ℝ) * ddeg < intConc C r m + intConc C r (m + 1) := by
  by_cases ht : 2 * Real.pi / 3 ≤ intConc C r m + intConc C r (m + 1)
  · exact Or.inl ht
  right
  have ht' := lt_of_not_ge ht
  have hta := intConc_nonneg (C := C) (r := r) (j := m) (by have := d.hlen; omega)
  have htb := intConc_nonneg (C := C) (r := r) (j := m + 1) (by have := d.hlen; omega)
  obtain ⟨ba, bb, hwa, hwb, hba, hbb, hbat, hbbt⟩ := d.angles
  have hstrict := mnti_base_angles_strict d hwa hwb hba hbb
  obtain ⟨u, hu, a, hua, hal, hah⟩ := three_neighbors_low_witness (M := M)
    (U := mntiOutA C r m wA wB) (q := wA)
    (θ := walkAngle C (deg3Idx C r) (m + 1) + ba + Real.pi)
    (lo := max (Real.pi / 3) (Real.pi - ba))
    (hi := 5 * Real.pi / 3 + intConc C r m - ba)
    (fun _ hu => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).1) h33.1
    (by have := le_max_left (Real.pi / 3) (Real.pi - ba); linarith [Real.pi_pos])
    (fun u hu => by
      obtain ⟨a, he, hl, hh, _⟩ := mntiOutA_sector d hwa hba hbat (by linarith) hu
      exact ⟨a, he, hl, hh⟩)
  obtain ⟨v, hv, b, hvb, hbl, hbh⟩ := three_neighbors_low_witness_clockwise (M := M)
    (U := mntiOutB C r m wA wB) (q := wB)
    (θ := walkAngle C (deg3Idx C r) (m + 1) - bb)
    (lo := max (Real.pi / 3) (Real.pi - bb))
    (hi := 5 * Real.pi / 3 + intConc C r (m + 1) - bb)
    (fun _ hu => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).1) h33.2
    (by have := le_max_left (Real.pi / 3) (Real.pi - bb); linarith [Real.pi_pos])
    (fun u hu => by
      obtain ⟨a, he, hl, hh, _⟩ := mntiOutB_sector d hwb hbb hbbt (by linarith) hu
      exact ⟨a, he, hl, hh⟩)
  have hun : u ≠ wB := by intro he; exact (Finset.mem_sdiff.mp hu).2 (by simp [he])
  have hvn : v ≠ wA := by intro he; exact (Finset.mem_sdiff.mp hv).2 (by simp [he])
  exact low_neighbors_pentagon_bound (edge_uVec_eq C (deg3Idx C r) (m + 1))
    hwa hwb d.cross_nonadjacent.2.2 hstrict.1 (by linarith) hstrict.2 (by linarith)
    hbat hbbt ht' hal (by linarith) hbl (by linarith)
    (by
      rw [← hua]
      exact M.hX (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).1
        (Finset.mem_filter.mp d.hB).1 hun)
    (by
      rw [← hvb]
      exact M.hX (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).1
        (Finset.mem_filter.mp d.hA).1 hvn)

/-- Every genuine only-33 corner has the strict pentagon credit. The larger
120-degree local-concavity alternative implies this credit as well. -/
theorem mnti_only33_conc_gt_259 {m : ℕ} {wA wB : Plane}
    (d : MntiCornerData C r m wA wB) (h33 : IsOnly33 C r m wA wB) :
    Real.pi / 3 + (259 : ℝ) * ddeg < intConc C r m + intConc C r (m + 1) := by
  rcases mnti_only33_local d h33 with h | h
  · unfold ddeg
    linarith [Real.pi_pos]
  · exact h

/-- A 120-degree two-vertex concavity bound gives the effective-turn sink. -/
theorem mnti_two_vertex_sink {m : ℕ}
    (hf : isTriEdge M.X C (deg3Idx C r))
    (hl : isTriEdge M.X C (C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) r))))
    (hm : m + 2 ≤ intLen C r - 1)
    (hc : 2 * Real.pi / 3 ≤ intConc C r m + intConc C r (m + 1)) :
    ((1200 : ℤ) : ℝ) * ddeg ≤ intTEff C r := by
  have hemp : ∀ j ∈ (∅ : Finset (Fin (intLen C r - 1))), j.val ≠ m ∧ j.val ≠ m + 1 :=
    fun j hj => absurd hj (Finset.notMem_empty j)
  have ht := turn_add_credits_le_two_vertices hf hl hm ConcCredit.empty ConcCredit.empty
    (Finset.disjoint_empty_left _) hemp hemp
  have hb : intervalTurn C r ≤ ((-600 : ℤ) : ℝ) * ddeg := by
    unfold ddeg
    push_cast
    linarith
  exact intTEff_ge_of_turn_le C r (-600) hb

/-- Unconditional adjacent-neighbor route to the 120-degree sink. -/
theorem mnti_only33_aw1_sink {m : ℕ} {wA wB : Plane}
    (hf : isTriEdge M.X C (deg3Idx C r))
    (hl : isTriEdge M.X C (C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) r))))
    (d : MntiCornerData C r m wA wB) (h33 : IsOnly33 C r m wA wB)
    (haw : dist wA wB = 1) : ((1200 : ℤ) : ℝ) * ddeg ≤ intTEff C r :=
  mnti_two_vertex_sink hf hl (by have := d.hlen; omega) (mnti_only33_aw1_conc d h33 haw)

/-- The angle-level `MntiOnly33Geom` premise is discharged for actual only-33
corner data. This direct routing statement retains the strict high credit. -/
theorem mnti_only33_routes_unconditional {m : ℕ} {wA wB : Plane}
    (hf : isTriEdge M.X C (deg3Idx C r))
    (hl : isTriEdge M.X C (C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) r))))
    (d : MntiCornerData C r m wA wB) (h33 : IsOnly33 C r m wA wB) :
    ((1200 : ℤ) : ℝ) * ddeg ≤ intTEff C r ∨
      Real.pi / 3 + (259 : ℝ) * ddeg < intConc C r m + intConc C r (m + 1) := by
  rcases mnti_only33_local d h33 with h | h
  · exact Or.inl (mnti_two_vertex_sink hf hl (by have := d.hlen; omega) h)
  · exact Or.inr h

/-- Requested geometric existential, using the genuine fourth neighbors
returned by the family classification. -/
theorem mnti_only33_unconditional (hfam : IntervalNodeFamily C r .mnti) :
    ∃ (m : ℕ) (wA wB : Plane),
      m + 2 ≤ intLen C r - 1 ∧
      wA ∈ unitNbs M.X (ivP C r (m + 1)) ∧
      wB ∈ unitNbs M.X (ivP C r (m + 2)) ∧
      (¬ IsOnly33 C r m wA wB ∨
        ((1200 : ℤ) : ℝ) * ddeg ≤ intTEff C r ∨
        Real.pi / 3 + (259 : ℝ) * ddeg < intConc C r m + intConc C r (m + 1)) := by
  obtain ⟨m, wa, wb, d⟩ := mnti_corner_data_exists hfam
  refine ⟨m, wa, wb, by have := d.hlen; omega, d.hA, d.hB, ?_⟩
  by_cases h33 : IsOnly33 C r m wa wb
  · exact Or.inr (Or.inr (mnti_only33_conc_gt_259 d h33))
  · exact Or.inl h33

/-- Unconditional high credit with arbitrary exposed flanks avoiding the
corner; all original flank and disjoint-window hypotheses are retained. -/
theorem mnti_hi_cert_unconditional {m : ℕ} {wA wB : Plane}
    {tL tR : FlankTagV9} {lenL loR lenR : ℕ} {eL aL eR aR : ℝ} {V U : Finset Plane}
    (hfam : IntervalNodeFamily C r .mnti)
    (d : MntiCornerData C r m wA wB) (h33 : IsOnly33 C r m wA wB)
    (hL : LFlankV9 C r tL lenL eL aL 0 V) (hR : RFlankV9 C r tR loR lenR eR aR 0 U)
    (hLm : lenL ≤ m) (hmR : m + 2 ≤ loR) :
    V9Cert C r (-259) tL tR (expo eL 0) (expo eR 0) V U := by
  obtain ⟨_, _, _, _, _, hf, hl, _⟩ := mnti_corner_exists hfam
  exact mnti_hi_cert hf hl (by have := d.hlen; omega) hL hR hLm hmR
    (le_of_lt (mnti_only33_conc_gt_259 d h33))

/-- Complete geometric routing, with the full fourth-neighbor data retained
so the only-33 predicate cannot be satisfied by unrelated boundary neighbors.
No angle-packing or `MntiOnly33Geom` hypothesis remains. -/
theorem mnti_dichotomy_unconditional (hfam : IntervalNodeFamily C r .mnti) :
    V9Cert C r 0 .none .none 0 0 ∅ ∅ ∧
      ∃ (m : ℕ) (wa wb : Plane), MntiCornerData C r m wa wb ∧
        (¬ IsOnly33 C r m wa wb ∨
          (((1200 : ℤ) : ℝ) * ddeg ≤ intTEff C r ∧ V9Cert C r (-600) .none .none 0 0 ∅ ∅) ∨
          (Real.pi / 3 + (259 : ℝ) * ddeg < intConc C r m + intConc C r (m + 1) ∧
            V9Cert C r (-259) .none .none 0 0 ∅ ∅)) := by
  refine ⟨V9Cert.of_zone (ZoneCert.of_family hfam), ?_⟩
  obtain ⟨m, wa, wb, d⟩ := mnti_corner_data_exists hfam
  refine ⟨m, wa, wb, d, ?_⟩
  by_cases h33 : IsOnly33 C r m wa wb
  · obtain ⟨_, _, _, _, _, hf, hl, _⟩ := mnti_corner_exists hfam
    rcases mnti_only33_routes_unconditional hf hl d h33 with h | h
    · exact Or.inr (Or.inl ⟨h, band_120_cert h⟩)
    · have hc := mnti_hi_cert_unconditional hfam d h33
        LFlankV9.none (RFlankV9.none (m + 2)) (Nat.zero_le m) (le_refl _)
      rw [expo_zero (le_refl 0)] at hc
      exact Or.inr (Or.inr ⟨h, hc⟩)
  · exact Or.inl h33

/-! ## Scope audit

Both requested headline theorems are unconditional for an actual mnti family.
`mnti_dichotomy_unconditional` retains `MntiCornerData`, including the exclusions
that identify genuine fourth neighbors. `mnti_hi_cert_unconditional` permits
all original exposed flanks whose windows avoid the corner.

The adjacent-neighbor case additionally has the stronger 120-degree sink
certificate. For nonadjacent neighbors this file uses a phantom pentagon for
both shared and disjoint outward sets, and proves the strict 259 high credit.
It does not assert that disjoint outward sets separately force the stronger
120-degree sink, and does not assume the proposed cross-neighbor chord bound.
No caller-supplied sector, packing, circle-intersection, or `MntiOnly33Geom`
premise remains in the family-level headline statements.
-/

#print axioms exists_unit_angle_nonneg
#print axioms unit_angle_separated
#print axioms outward_sector_left
#print axioms outward_sector_right
#print axioms mnti_apexA_frame
#print axioms mnti_apexB_frame
#print axioms mntiOutA_sector
#print axioms mntiOutB_sector
#print axioms three_unit_neighbors_span_period
#print axioms three_unit_neighbors_span_clockwise
#print axioms mnti_aw1_rhombus
#print axioms mntiOutA_sector_aw1
#print axioms mntiOutB_sector_aw1
#print axioms mnti_only33_aw1_conc
#print axioms three_neighbors_low_witness
#print axioms three_neighbors_low_witness_clockwise
#print axioms pentagon_gt_259_full_angles
#print axioms outward_start_in_disk
#print axioms outward_start_in_disk_right
#print axioms circle_arc_exit
#print axioms circle_arc_exit_clockwise
#print axioms upper_arc_common_point
#print axioms pentagon_triangle_full_angles
#print axioms pentagon_frame_full_angles
#print axioms low_neighbors_pentagon_bound
#print axioms mnti_base_angles_strict
#print axioms mnti_only33_local
#print axioms mnti_only33_conc_gt_259
#print axioms mnti_two_vertex_sink
#print axioms mnti_only33_aw1_sink
#print axioms mnti_only33_routes_unconditional
#print axioms mnti_only33_unconditional
#print axioms mnti_hi_cert_unconditional
#print axioms mnti_dichotomy_unconditional

end Erdos1066.Lower19_72.OuterMntiPack
