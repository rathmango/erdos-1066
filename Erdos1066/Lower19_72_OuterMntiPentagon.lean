module

public import Erdos1066.Lower19_72_OuterClassifyFine

@[expose] public section

/-!
# Adjacent M1 exclusion and reserve-336 corner credits

This module proves the graph exclusion directly from minimality, and extends the
classical and Law A credit splits to a reserve of 336. The side realizations remain
explicit hypotheses. No unconditional pentagon or arbitrary-class supply theorem
is claimed here: the geometric packing and class-slack binding are separate obligations.
-/

namespace Erdos1066.Lower19_72.OuterMntiPentagon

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

/-- Two distinct nonadjacent degree-three vertices cannot have a common neighbor
in a minimal counterexample: their two-point independent set has at most five
open neighbors. -/
theorem no_common_neighbor_degree_three {M : MinimalCounterexample19_72}
    {a b c : Plane} (ha : a ∈ M.X) (hb : b ∈ M.X) (hab : a ≠ b)
    (hind : dist a b ≠ 1) (hda : (unitNbs M.X a).card ≤ 3)
    (hdb : (unitNbs M.X b).card ≤ 3)
    (hca : c ∈ unitNbs M.X a) (hcb : c ∈ unitNbs M.X b) : False := by
  classical
  have hi : IsIndepPlane ({a, b} : Finset Plane) := by
    intro x hx y hy hxy
    change x ∈ ({a, b} : Finset Plane) at hx
    change y ∈ ({a, b} : Finset Plane) at hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact False.elim (hxy rfl)
    · exact hind
    · simpa only [dist_comm] using hind
    · exact False.elim (hxy rfl)
  have hn : openNbPlane M.X {a, b} ⊆ unitNbs M.X a ∪ unitNbs M.X b := by
    intro y hy
    obtain ⟨hyX, _, x, hx, hxy⟩ := Finset.mem_filter.mp hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hyX, hxy⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hyX, hxy⟩)
  have hpos : 1 ≤ (unitNbs M.X a ∩ unitNbs M.X b).card :=
    Finset.card_pos.mpr ⟨c, Finset.mem_inter.mpr ⟨hca, hcb⟩⟩
  have hsum := Finset.card_union_add_card_inter (unitNbs M.X a) (unitNbs M.X b)
  have hcard := Finset.card_le_card hn
  have htwo : ({a, b} : Finset Plane).card = 2 := by simp [hab]
  have hsub : ({a, b} : Finset Plane) ⊆ M.X := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb
  have hmin := M.hmin_openNb {a, b} hsub (Finset.insert_nonempty _ _) hi
  rw [htwo] at hmin
  omega

/-- Two consecutive intervals cannot both be single non-triangular edges.
This uses no chord, window, or dynamic-programming assumptions. -/
theorem not_adj_isM1Edge {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) :
    ¬ (IsM1Edge C r ∧ IsM1Edge C (cycNext (numIntervals_pos C) r)) := by
  rintro ⟨hL, hR⟩
  let r' := cycNext (numIntervals_pos C) r
  let r'' := cycNext (numIntervals_pos C) r'
  have hnext (s : Fin (numIntervals C)) (hs : intLen C s = 1) :
      C.poly.next (deg3Idx C s) = deg3Idx C (cycNext (numIntervals_pos C) s) := by
    have h := intVert_next C s 0
    rw [intVert_zero, show (0 : ℕ) + 1 = intLen C s by omega, intVert_last] at h
    exact h
  have hLnext := hnext r hL.1
  have hRnext := hnext r' hR.1
  have hprev : C.poly.prev (deg3Idx C r') = deg3Idx C r := by
    rw [← hLnext, C.poly.prev_next]
  have hne : C.poly.v (deg3Idx C r) ≠ C.poly.v (deg3Idx C r'') := by
    intro he
    have he' := C.poly.v_inj he
    rw [← hprev, ← hRnext] at he'
    exact C.poly.prev_ne_next (deg3Idx C r') he'
  have hdL : dist (C.poly.v (deg3Idx C r)) (C.poly.v (deg3Idx C r')) = 1 := by
    simpa only [hLnext] using C.edge_dist_one (deg3Idx C r)
  have hdR : dist (C.poly.v (deg3Idx C r')) (C.poly.v (deg3Idx C r'')) = 1 := by
    simpa only [hRnext] using C.edge_dist_one (deg3Idx C r')
  have hind : dist (C.poly.v (deg3Idx C r)) (C.poly.v (deg3Idx C r'')) ≠ 1 := by
    intro hd
    apply hL.2
    apply (isTriEdge_iff_exists_common_nb C (deg3Idx C r)).mpr
    exact ⟨_, C.mem_X _, hd, by simpa only [hLnext] using hdR⟩
  exact no_common_neighbor_degree_three (C.mem_X _) (C.mem_X _) hne hind
    (deg3Idx_deg C r).le (deg3Idx_deg C r'').le
    (Finset.mem_filter.mpr ⟨C.mem_X _, hdL⟩)
    (Finset.mem_filter.mpr ⟨C.mem_X _, by rwa [dist_comm]⟩)

/-- The requested reserve, including 335 and 336, is charged only on a one-tau side. -/
def reserveAt (ρ : ℤ) : M1Side → ℤ
  | .none => 0
  | .free => 0
  | .oneTau => ρ

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
  {r : Fin (numIntervals C)}

/-- The low M1 split accepts every reserve at most 336, with the same side bounds. -/
theorem m1_lo_cap_credits (h : M1Corner C r)
    (hdm : m1Delta C r ≤ (170 : ℝ) * ddeg)
    {ρL ρR : ℤ} (hρL : ρL ≤ 336) (hρR : ρR ≤ 336)
    {kL kR : M1Side} {eL eR : ℝ}
    (hL : M1SideBound (m1Delta C r) (m1AlphaOut C r) kL eL)
    (hR : M1SideBound (m1Delta C r) (m1BetaIn C r) kR eR) :
    ∃ slL slR : ℝ, 0 ≤ slL ∧ 0 ≤ slR ∧
      intervalTurn C r + slL + slR ≤ ((0 : ℤ) : ℝ) * ddeg ∧
      ((kL.creditLo + reserveAt ρL kL : ℤ) : ℝ) * ddeg ≤ eL + slL ∧
      ((kR.creditLo + reserveAt ρR kR : ℤ) : ℝ) * ddeg ≤ slR + eR := by
  have hdd := ddeg_pos
  have hdm6 : m1Delta C r ≤ Real.pi / 6 := by rw [pi_div_six_eq_ddeg]; linarith
  obtain ⟨hL0, hLa, hL5⟩ := hL
  obtain ⟨hR0, hRa, hR5⟩ := hR
  obtain ⟨slL, slR, h1, h2, h3, h4, h5⟩ := m1_split_core (cM := 0) (dmax := 170)
    (cL := kL.creditLo + reserveAt ρL kL) (cR := kR.creditLo + reserveAt ρR kR)
    (by push_cast; linarith [h.delta_nonneg]) (by push_cast; linarith) hL0 hR0 hLa hRa
    ((h.angle_dichotomy hdm6).imp hL5 hR5)
    (by cases kL <;> simp [M1Side.creditLo, reserveAt, M1Side.allD]; omega)
    (by cases kR <;> simp [M1Side.creditLo, reserveAt, M1Side.allD]; omega)
    (by cases kL <;> cases kR <;>
      simp [M1Side.creditLo, reserveAt, M1Side.allD, M1Side.d105] <;> omega)
  refine ⟨slL, slR, h1, h2, ?_, h4, h5⟩
  rw [intervalTurn_eq_neg_m1Delta h.hlen]
  push_cast at h3 ⊢
  linarith

/-- The high M1 split also accepts every reserve at most 336. -/
theorem m1_hi_cap_credits (h : M1Corner C r)
    (hdm_lo : (170 : ℝ) * ddeg ≤ m1Delta C r)
    (hdm_hi : m1Delta C r ≤ (300 : ℝ) * ddeg)
    {ρL ρR : ℤ} (hρL : ρL ≤ 336) (hρR : ρR ≤ 336)
    {kL kR : M1Side} {eL eR : ℝ}
    (hL : M1SideBound (m1Delta C r) (m1AlphaOut C r) kL eL)
    (hR : M1SideBound (m1Delta C r) (m1BetaIn C r) kR eR) :
    ∃ slL slR : ℝ, 0 ≤ slL ∧ 0 ≤ slR ∧
      intervalTurn C r + slL + slR ≤ ((-170 : ℤ) : ℝ) * ddeg ∧
      ((kL.creditHi + reserveAt ρL kL : ℤ) : ℝ) * ddeg ≤ eL + slL ∧
      ((kR.creditHi + reserveAt ρR kR : ℤ) : ℝ) * ddeg ≤ slR + eR := by
  have hdd := ddeg_pos
  have hdm6 : m1Delta C r ≤ Real.pi / 6 := by rw [pi_div_six_eq_ddeg]; linarith
  obtain ⟨hL0, hLa, hL5⟩ := hL
  obtain ⟨hR0, hRa, hR5⟩ := hR
  obtain ⟨slL, slR, h1, h2, h3, h4, h5⟩ := m1_split_core (cM := 170) (dmax := 300)
    (cL := kL.creditHi + reserveAt ρL kL) (cR := kR.creditHi + reserveAt ρR kR)
    (by push_cast; linarith) (by push_cast; linarith) hL0 hR0 hLa hRa
    ((h.angle_dichotomy hdm6).imp hL5 hR5)
    (by cases kL <;> simp [M1Side.creditHi, reserveAt, M1Side.allD]; omega)
    (by cases kR <;> simp [M1Side.creditHi, reserveAt, M1Side.allD]; omega)
    (by cases kL <;> cases kR <;>
      simp [M1Side.creditHi, reserveAt, M1Side.allD, M1Side.d105] <;> omega)
  refine ⟨slL, slR, h1, h2, ?_, h4, h5⟩
  rw [intervalTurn_eq_neg_m1Delta h.hlen]
  push_cast at h3 ⊢
  linarith

/-! ## Realized classical and Law A sides, with the maximal reserve -/

/-- Reserve 336 for either classical or Law A sides of a low M1 corner.
The explicit side predicates carry the required cardinality and disjointness facts. -/
theorem m1_lo_cap_credits_336 {rL : Fin (numIntervals C)}
    (hr : cycNext (numIntervals_pos C) rL = r) (h : M1Corner C r)
    (hdm : m1Delta C r ≤ (170 : ℝ) * ddeg)
    {kL kR : M1Side} {eL eR : ℝ}
    (hL : M1LeftSideExt C rL kL eL) (hR : M1RightSideExt C r kR eR) :
    ∃ slL slR : ℝ, 0 ≤ slL ∧ 0 ≤ slR ∧
      intervalTurn C r + slL + slR ≤ ((0 : ℤ) : ℝ) * ddeg ∧
      ((kL.creditLo + reserveAt 336 kL : ℤ) : ℝ) * ddeg ≤ eL + slL ∧
      ((kR.creditLo + reserveAt 336 kR : ℤ) : ℝ) * ddeg ≤ slR + eR := by
  have hd : m1Delta C r ≤ Real.pi / 3 := by
    rw [pi_div_three_eq_ddeg]
    linarith [ddeg_pos]
  exact m1_lo_cap_credits h hdm (le_refl 336) (le_refl 336)
    (hL.sideBound hr h hd) (hR.sideBound h hd)

/-- Reserve 336 for either classical or Law A sides of a high M1 corner. -/
theorem m1_hi_cap_credits_336 {rL : Fin (numIntervals C)}
    (hr : cycNext (numIntervals_pos C) rL = r) (h : M1Corner C r)
    (hdm_lo : (170 : ℝ) * ddeg ≤ m1Delta C r)
    (hdm_hi : m1Delta C r ≤ (300 : ℝ) * ddeg)
    {kL kR : M1Side} {eL eR : ℝ}
    (hL : M1LeftSideExt C rL kL eL) (hR : M1RightSideExt C r kR eR) :
    ∃ slL slR : ℝ, 0 ≤ slL ∧ 0 ≤ slR ∧
      intervalTurn C r + slL + slR ≤ ((-170 : ℤ) : ℝ) * ddeg ∧
      ((kL.creditHi + reserveAt 336 kL : ℤ) : ℝ) * ddeg ≤ eL + slL ∧
      ((kR.creditHi + reserveAt 336 kR : ℤ) : ℝ) * ddeg ≤ slR + eR := by
  have hd : m1Delta C r ≤ Real.pi / 3 := by
    rw [pi_div_three_eq_ddeg]
    linarith [ddeg_pos]
  exact m1_hi_cap_credits h hdm_lo hdm_hi (le_refl 336) (le_refl 336)
    (hL.sideBound hr h hd) (hR.sideBound h hd)

/-- Classical sides are a special case of the reserve-336 low-corner split. -/
theorem m1_lo_edge_credits_336 {rL : Fin (numIntervals C)}
    (hr : cycNext (numIntervals_pos C) rL = r) (h : M1Corner C r)
    (hdm : m1Delta C r ≤ (170 : ℝ) * ddeg)
    {kL kR : M1Side} {eL eR : ℝ}
    (hL : M1LeftSide C rL kL eL) (hR : M1RightSide C r kR eR) :
    ∃ slL slR : ℝ, 0 ≤ slL ∧ 0 ≤ slR ∧
      intervalTurn C r + slL + slR ≤ ((0 : ℤ) : ℝ) * ddeg ∧
      ((kL.creditLo + reserveAt 336 kL : ℤ) : ℝ) * ddeg ≤ eL + slL ∧
      ((kR.creditLo + reserveAt 336 kR : ℤ) : ℝ) * ddeg ≤ slR + eR :=
  m1_lo_cap_credits_336 hr h hdm (.base hL) (.base hR)

/-- Classical sides are a special case of the reserve-336 high-corner split. -/
theorem m1_hi_edge_credits_336 {rL : Fin (numIntervals C)}
    (hr : cycNext (numIntervals_pos C) rL = r) (h : M1Corner C r)
    (hdm_lo : (170 : ℝ) * ddeg ≤ m1Delta C r)
    (hdm_hi : m1Delta C r ≤ (300 : ℝ) * ddeg)
    {kL kR : M1Side} {eL eR : ℝ}
    (hL : M1LeftSide C rL kL eL) (hR : M1RightSide C r kR eR) :
    ∃ slL slR : ℝ, 0 ≤ slL ∧ 0 ≤ slR ∧
      intervalTurn C r + slL + slR ≤ ((-170 : ℤ) : ℝ) * ddeg ∧
      ((kL.creditHi + reserveAt 336 kL : ℤ) : ℝ) * ddeg ≤ eL + slL ∧
      ((kR.creditHi + reserveAt 336 kR : ℤ) : ℝ) * ddeg ≤ slR + eR :=
  m1_hi_cap_credits_336 hr h hdm_lo hdm_hi (.base hL) (.base hR)

/-! ## The corner apex is not an upper neighbor of the adjacent inner apex

These exclusions concern the apex itself, not the intersection of two upper-neighbor
sets. In particular this nonmembership cannot serve as the definition of an
unmerged pair of upper-neighbor sets.
-/

/-- Both flanking apices are removed in the definition of an upper-neighbor set. -/
theorem flanking_apices_not_mem_upper (s : Fin (numIntervals C)) (n : ℕ) :
    intApex C s n ∉ apexUpper C s n ∧
      intApex C s (n + 2) ∉ apexUpper C s n := by
  classical
  constructor <;> simp [apexUpper]

/-- The left M1 apex is the last apex of its left flank. -/
theorem m1_left_apex_eq {rL : Fin (numIntervals C)} {n : ℕ}
    (hr : cycNext (numIntervals_pos C) rL = r) (h : M1Corner C r)
    (hlen : intLen C rL = n + 3) :
    m1ApexL C r = intApex C rL (n + 2) := by
  obtain ⟨e3, _, e2, _⟩ := m1_left_frame hr h hlen
  unfold m1ApexL intApex
  rw [e2, ← e3]

/-- The corner apex itself is always excluded from the left flank upper set. -/
theorem m1_left_apex_not_mem_flank_upper {rL : Fin (numIntervals C)} {n : ℕ}
    (hr : cycNext (numIntervals_pos C) rL = r) (h : M1Corner C r)
    (hlen : intLen C rL = n + 3) :
    m1ApexL C r ∉ apexUpper C rL n := by
  rw [m1_left_apex_eq hr h hlen]
  exact (flanking_apices_not_mem_upper rL n).2

/-- The right M1 apex is the first apex of the right flank. -/
theorem m1_right_apex_eq :
    m1ApexR C r = intApex C (cycNext (numIntervals_pos C) r) 0 := by
  unfold m1ApexR intApex
  rw [intVert_zero]
  congr 2

/-- The corner apex itself is always excluded from the right flank upper set. -/
theorem m1_right_apex_not_mem_flank_upper :
    m1ApexR C r ∉ apexUpper C (cycNext (numIntervals_pos C) r) 0 := by
  rw [m1_right_apex_eq]
  exact (flanking_apices_not_mem_upper _ 0).1

/-! ## Scope audit

* `not_adj_isM1Edge` is unconditional on the actual outer boundary and minimal
  counterexample. Its only graph input beyond the boundary is minimality.
* The reserve-336 arithmetic is unconditional given realized side bounds. The
  realizations are not inferred from a point-nonmembership bit. The direct import
  already has equivalent cap-336 splits and `M1JuncV9.rawL/rawR`; the new generic
  bound-package splits also allow independently chosen reserves at most 336.
* An M1 apex cannot belong to the adjacent `apexUpper` set: it is one of the
  points removed in that set's definition. A broken-case test using that point
  therefore differs from a test for a common upper neighbor. The latter still
  needs its own cardinality, geometry, and executable-junction bridges.
* `M1RawSupply` constrains the actual slacks stored in `classOf`. Existence of a
  suitable split does not constrain arbitrary stored slacks. A supply builder
  must bind the chosen split and exposed neighbor credit to those record fields.
* In `OuterMntiExec.mnti_corner_cleanV10`, `ext_wa` and `ext_wb` count neighbors
  in charged frontier sets. In the Python bridge, `only_33` uses `wa_deg3` and
  `wb_deg3`, which include adjacency to reserved flank neighbors. Neither is
  definitionally a cardinality of all neighbors minus three named points.
* No `IsOnly33` predicate is introduced with an unproved identification to these
  executable counts. No `mnti_only33_unconditional` or `m1_supply_unconditional`
  theorem is claimed. The sector-packing proof and the precise predicate bridge
  remain open; the upstream conditional pentagon results remain conditional.
-/

#print axioms no_common_neighbor_degree_three
#print axioms not_adj_isM1Edge
#print axioms m1_lo_cap_credits
#print axioms m1_hi_cap_credits
#print axioms m1_lo_cap_credits_336
#print axioms m1_hi_cap_credits_336
#print axioms m1_lo_edge_credits_336
#print axioms m1_hi_edge_credits_336
#print axioms flanking_apices_not_mem_upper
#print axioms m1_left_apex_eq
#print axioms m1_left_apex_not_mem_flank_upper
#print axioms m1_right_apex_eq
#print axioms m1_right_apex_not_mem_flank_upper

end Erdos1066.Lower19_72.OuterMntiPentagon
