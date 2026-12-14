module

public import Erdos1066.Lower19_72_OuterMntiPentagon

@[expose] public section

/-!
# Geometric M1 flank cases and exact outward-neighbor counting

The broken predicates refer to corner upper-neighbor sets, not the corner apex.
All conclusions below retain their stated boundary and flank hypotheses.
-/

namespace Erdos1066.Lower19_72.OuterMntiM1Geom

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

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
  {r : Fin (numIntervals C)}

/-- A left corner has at most one unreserved upper neighbor, either directly
or after reserving one neighbor shared with the inner apex. -/
def M1BrokenL (C : OuterBoundary M.X) (rL : Fin (numIntervals C)) (n : ℕ) : Prop :=
  (cornerUpperL C rL n).card ≤ 1 ∨
    ((cornerUpperL C rL n).card = 2 ∧
      ¬ Disjoint (apexUpper C rL n) (cornerUpperL C rL n))

/-- Mirror of `M1BrokenL`, in the frame of the M1 interval. -/
def M1BrokenR (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : Prop :=
  (cornerUpperR C r).card ≤ 1 ∨
    ((cornerUpperR C r).card = 2 ∧
      ¬ Disjoint (cornerUpperR C r) (apexUpper C r 1))

private theorem angle_sep_closed {q : Plane} {θ a b : ℝ}
    (ha0 : 0 ≤ a) (haπ : a ≤ Real.pi) (hb0 : 0 ≤ b) (hbπ : b ≤ Real.pi)
    (hd : 1 ≤ dist (q + uVec (θ + a)) (q + uVec (θ + b))) :
    Real.pi / 3 ≤ |a - b| := by
  rcases lt_trichotomy a b with h | h | h
  · have hs := upper_angle_sep_pi_div_three h (by linarith [Real.pi_pos]) hd
    rw [abs_of_neg (by linarith)]
    linarith
  · subst b
    rw [dist_self] at hd
    norm_num at hd
  · have hs := upper_angle_sep_pi_div_three h (by linarith [Real.pi_pos])
      (by rw [dist_comm]; exact hd)
    rw [abs_of_pos (by linarith)]
    linarith

/-- Three separated unit neighbors in a closed semicircle span at least 120 degrees. -/
theorem three_unit_neighbors_span {U : Finset Plane} {q : Plane} {θ lo hi : ℝ}
    (hU : U ⊆ M.X) (h3 : 3 ≤ U.card)
    (hsector : ∀ u ∈ U, ∃ a : ℝ, u = q + uVec (θ + a) ∧
      0 ≤ a ∧ a ≤ Real.pi ∧ lo ≤ a ∧ a ≤ hi) :
    2 * (Real.pi / 3) ≤ hi - lo := by
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.mp h3
  obtain ⟨a, hxa, ha0, haπ, hal, hah⟩ := hsector x hx
  obtain ⟨b, hyb, hb0, hbπ, hbl, hbh⟩ := hsector y hy
  obtain ⟨c, hzc, hc0, hcπ, hcl, hch⟩ := hsector z hz
  have hab := angle_sep_closed ha0 haπ hb0 hbπ
    (by rw [← hxa, ← hyb]; exact M.hX (hU hx) (hU hy) hxy)
  have hac := angle_sep_closed ha0 haπ hc0 hcπ
    (by rw [← hxa, ← hzc]; exact M.hX (hU hx) (hU hz) hxz)
  have hbc := angle_sep_closed hb0 hbπ hc0 hcπ
    (by rw [← hyb, ← hzc]; exact M.hX (hU hy) (hU hz) hyz)
  rcases le_abs.mp hab with h1 | h1 <;> rcases le_abs.mp hac with h2 | h2 <;>
    rcases le_abs.mp hbc with h3 | h3 <;> linarith [Real.pi_pos]

/-- Three upper neighbors at the left corner force 60 degrees of combined
M1 defect and near-flank concavity. -/
theorem cornerUpperL_three_ge_600 {rL : Fin (numIntervals C)} {n : ℕ}
    (hr : cycNext (numIntervals_pos C) rL = r) (h : M1Corner C r)
    (hlen : intLen C rL = n + 3) (hB : CleanAt C rL (n + 1))
    (hdm : m1Delta C r ≤ Real.pi / 3) (h3 : 3 ≤ (cornerUpperL C rL n).card) :
    (600 : ℝ) * ddeg ≤ m1Delta C r + intConc C rL (n + 1) := by
  have hs := three_unit_neighbors_span (M := M)
    (U := cornerUpperL C rL n) (fun _ hu => cornerUpperL_mem_X hu) h3
    (fun u hu => by
      obtain ⟨a, he, h0, hπ, hlo, hhi, _⟩ := cornerUpperL_sector hr h hlen hB hdm u hu
      exact ⟨a, he, h0, hπ, hlo, hhi⟩)
  rw [← pi_div_three_eq_ddeg]
  linarith

/-- The right-corner mirror of `cornerUpperL_three_ge_600`. -/
theorem cornerUpperR_three_ge_600 (h : M1Corner C r)
    (hB : CleanAt C r 1) (hdm : m1Delta C r ≤ Real.pi / 3)
    (h3 : 3 ≤ (cornerUpperR C r).card) :
    (600 : ℝ) * ddeg ≤ m1Delta C r + intConc C r 1 := by
  have hs := three_unit_neighbors_span (M := M)
    (U := cornerUpperR C r) (fun _ hu => cornerUpperR_mem_X hu) h3
    (fun u hu => by
      obtain ⟨a, he, h0, hπ, hlo, hhi, _⟩ := cornerUpperR_sector h hB hdm u hu
      exact ⟨a, he, h0, hπ, hlo, hhi⟩)
  rw [← pi_div_three_eq_ddeg]
  linarith

private theorem free_bound_of_600 {dm ang e : ℝ} (he : 0 ≤ e)
    (h600 : (600 : ℝ) * ddeg ≤ dm + e) : M1SideBound dm ang .free e := by
  refine ⟨he, ?_, fun _ => ?_⟩ <;>
    simp only [M1Side.allD, M1Side.d105] <;> push_cast <;> linarith [ddeg_pos]

private theorem oneTau_bound_of_900 {dm ang e : ℝ} (he : 0 ≤ e)
    (h900 : (900 : ℝ) * ddeg ≤ dm + e) : M1SideBound dm ang .oneTau e := by
  refine ⟨he, ?_, fun _ => ?_⟩ <;>
    simp only [M1Side.allD, M1Side.d105] <;> push_cast <;> linarith [ddeg_pos]

private theorem two_disjoint {U V : Finset Plane}
    (hn : ¬ (V.card ≤ 1 ∨ (V.card = 2 ∧ ¬ Disjoint U V)))
    (h3 : ¬ 3 ≤ V.card) : 2 ≤ V.card ∧ Disjoint U V := by
  have h2 : V.card = 2 := by omega
  exact ⟨by omega, by by_contra hd; exact hn (Or.inr ⟨h2, hd⟩)⟩

/-- A free left flank is broken or supplies the full M1 side bound. -/
theorem m1_left_free_dichotomy {rL : Fin (numIntervals C)} {n : ℕ}
    (hr : cycNext (numIntervals_pos C) rL = r) (h : M1Corner C r)
    (hdm : m1Delta C r ≤ Real.pi / 3) (hf : RFreeAt C rL n) :
    M1BrokenL C rL n ∨ M1SideBound (m1Delta C r) (m1AlphaOut C r) .free
      (intConc C rL n + intConc C rL (n + 1)) := by
  classical
  by_cases hb : M1BrokenL C rL n
  · exact Or.inl hb
  right
  by_cases h3 : 3 ≤ (cornerUpperL C rL n).card
  · have hs := cornerUpperL_three_ge_600 hr h hf.1 hf.2.2.1 hdm h3
    have h0 := cleanAt_conc_nonneg hf.2.1
    have h1 := cleanAt_conc_nonneg hf.2.2.1
    exact free_bound_of_600 (by linarith) (by linarith)
  · obtain ⟨h2, hd⟩ := two_disjoint hb h3
    exact m1LeftSide_sideBound hr h hdm
      (show M1LeftSide C rL .free _ from
        ⟨n, hf.1, ⟨hf.2.1, hf.2.2.1, hf.2.2.2, h2, hd⟩, rfl⟩)

/-- A one-tau left flank is broken or supplies the full one-tau side bound. -/
theorem m1_left_oneTau_dichotomy {rL : Fin (numIntervals C)} {k : ℕ}
    (hr : cycNext (numIntervals_pos C) rL = r) (h : M1Corner C r)
    (hdm : m1Delta C r ≤ Real.pi / 3) (hf : R1TauAt C rL k) :
    M1BrokenL C rL (k + 2) ∨ M1SideBound (m1Delta C r) (m1AlphaOut C r) .oneTau
      (intConc C rL k + intConc C rL (k + 1) +
        intConc C rL (k + 2) + intConc C rL (k + 3)) := by
  classical
  by_cases hb : M1BrokenL C rL (k + 2)
  · exact Or.inl hb
  right
  have h0 := cleanAt_conc_nonneg hf.1.1
  have h1 := cleanAt_conc_nonneg hf.1.2.1
  have h2 := cleanAt_conc_nonneg hf.1.2.2.1
  have h3c : 0 ≤ intConc C rL (k + 3) := cleanAt_conc_nonneg hf.2.2.2.1
  by_cases h3 : 3 ≤ (cornerUpperL C rL (k + 2)).card
  · have hs := cornerUpperL_three_ge_600 hr h hf.2.1 hf.2.2.2.1 hdm h3
    have hh := (freePair_conc_ge hf.1.1 hf.1.2.1 hf.1.2.2.1 hf.1.2.2.2.1
      hf.1.2.2.2.2.1 hf.1.2.2.2.2.2).2
    rw [pi_div_six_eq_ddeg] at hh
    exact oneTau_bound_of_900 (by linarith) (by linarith)
  · obtain ⟨h2u, hd⟩ := two_disjoint hb h3
    exact m1LeftSide_sideBound hr h hdm
      (show M1LeftSide C rL .oneTau _ from
        ⟨k, by have := hf.2.1; omega,
          ⟨hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2, h2u, hd⟩, hf.1, rfl⟩)

/-- Transport the apex past an interval consisting of one edge. -/
theorem intApex_succ_of_len_one (hlen : intLen C r = 1) (m : ℕ) :
    intApex C r (m + 1) = intApex C (cycNext (numIntervals_pos C) r) m := by
  unfold intApex
  rw [intVert_succ_of_len_one hlen m, intVert_succ_of_len_one hlen (m + 1)]

/-- Transport an entire upper-neighbor set, including all exclusions. -/
theorem apexUpper_succ_of_len_one (hlen : intLen C r = 1) (m : ℕ) :
    apexUpper C r (m + 1) = apexUpper C (cycNext (numIntervals_pos C) r) m := by
  unfold apexUpper
  rw [intApex_succ_of_len_one hlen (m + 1), intVert_succ_of_len_one hlen (m + 1)]
  rw [show m + 1 + 2 = (m + 2) + 1 by omega,
    intVert_succ_of_len_one hlen (m + 2), intApex_succ_of_len_one hlen m,
    intApex_succ_of_len_one hlen (m + 2)]

/-- Transport an in-interval free pair to the next interval's own frame. -/
theorem freePairAt_succ_of_len_one (hlen : intLen C r = 1) (m : ℕ) :
    FreePairAt C r (m + 1) ↔ FreePairAt C (cycNext (numIntervals_pos C) r) m := by
  unfold FreePairAt
  rw [cleanAt_succ_of_len_one hlen m, cleanAt_succ_of_len_one hlen (m + 1)]
  rw [show m + 1 + 2 = (m + 2) + 1 by omega,
    cleanAt_succ_of_len_one hlen (m + 2), apexUpper_succ_of_len_one hlen m,
    apexUpper_succ_of_len_one hlen (m + 1)]

/-- A free right flank is broken or supplies the full M1 side bound. -/
theorem m1_right_free_dichotomy (h : M1Corner C r)
    (hdm : m1Delta C r ≤ Real.pi / 3)
    (hf : LFreeAt C (cycNext (numIntervals_pos C) r)) :
    M1BrokenR C r ∨ M1SideBound (m1Delta C r) (m1BetaIn C r) .free
      (intConc C r 1 + intConc C r 2) := by
  classical
  by_cases hb : M1BrokenR C r
  · exact Or.inl hb
  right
  have hA : CleanAt C r 1 := (cleanAt_succ_of_len_one h.hlen 0).mpr hf.1
  have hB : CleanAt C r 2 := (cleanAt_succ_of_len_one h.hlen 1).mpr hf.2.1
  by_cases h3 : 3 ≤ (cornerUpperR C r).card
  · have hs := cornerUpperR_three_ge_600 h hA hdm h3
    have h0 := cleanAt_conc_nonneg hA
    have h1 := cleanAt_conc_nonneg hB
    exact free_bound_of_600 (by linarith) (by linarith)
  · have hb' : ¬ ((cornerUpperR C r).card ≤ 1 ∨
        ((cornerUpperR C r).card = 2 ∧
          ¬ Disjoint (apexUpper C r 1) (cornerUpperR C r))) := by
      simpa only [M1BrokenR, disjoint_comm] using hb
    obtain ⟨h2, hd⟩ := two_disjoint hb' h3
    have h2a : 2 ≤ (apexUpper C r 1).card := by
      rw [apexUpper_succ_of_len_one h.hlen 0]
      exact hf.2.2
    exact m1RightSide_sideBound h hdm
      (show M1RightSide C r .free _ from ⟨⟨hA, hB, h2, h2a, hd.symm⟩, rfl⟩)

/-- A one-tau right flank is broken or supplies the full one-tau side bound. -/
theorem m1_right_oneTau_dichotomy (h : M1Corner C r)
    (hdm : m1Delta C r ≤ Real.pi / 3)
    (hf : L1TauAt C (cycNext (numIntervals_pos C) r)) :
    M1BrokenR C r ∨ M1SideBound (m1Delta C r) (m1BetaIn C r) .oneTau
      (intConc C r 1 + intConc C r 2 + intConc C r 3 + intConc C r 4) := by
  classical
  by_cases hb : M1BrokenR C r
  · exact Or.inl hb
  right
  have hA : CleanAt C r 1 := (cleanAt_succ_of_len_one h.hlen 0).mpr hf.1.1
  have hP : FreePairAt C r 2 := (freePairAt_succ_of_len_one h.hlen 1).mpr hf.2
  have h0 := cleanAt_conc_nonneg hA
  have h1 := cleanAt_conc_nonneg hP.1
  have h2 := cleanAt_conc_nonneg hP.2.1
  have h3c := cleanAt_conc_nonneg hP.2.2.1
  by_cases h3 : 3 ≤ (cornerUpperR C r).card
  · have hs := cornerUpperR_three_ge_600 h hA hdm h3
    have hh := (freePair_conc_ge hP.1 hP.2.1 hP.2.2.1 hP.2.2.2.1
      hP.2.2.2.2.1 hP.2.2.2.2.2).2
    rw [pi_div_six_eq_ddeg] at hh
    exact oneTau_bound_of_900 (by linarith) (by linarith)
  · have hb' : ¬ ((cornerUpperR C r).card ≤ 1 ∨
        ((cornerUpperR C r).card = 2 ∧
          ¬ Disjoint (apexUpper C r 1) (cornerUpperR C r))) := by
      simpa only [M1BrokenR, disjoint_comm] using hb
    obtain ⟨h2u, hd⟩ := two_disjoint hb' h3
    have h2a : 2 ≤ (apexUpper C r 1).card := by
      rw [apexUpper_succ_of_len_one h.hlen 0]
      exact hf.1.2.2
    exact m1RightSide_sideBound h hdm
      (show M1RightSide C r .oneTau _ from
        ⟨⟨hA, hP.1, h2u, h2a, hd.symm⟩, hP, rfl⟩)

/-- A Law A left flank is broken or supplies the free-side bound. -/
theorem m1_left_lawA_dichotomy {rL : Fin (numIntervals C)} {n : ℕ} {u5 : Plane}
    (hr : cycNext (numIntervals_pos C) rL = r) (h : M1Corner C r)
    (hdm : m1Delta C r ≤ Real.pi / 3) (hf : Mid5LawAR C rL n u5) :
    M1BrokenL C rL n ∨ M1SideBound (m1Delta C r) (m1AlphaOut C r) .free
      (mid5GapR C rL (n + 1) u5 + intConc C rL (n + 1)) := by
  classical
  by_cases hb : M1BrokenL C rL n
  · exact Or.inl hb
  right
  by_cases h3 : 3 ≤ (cornerUpperL C rL n).card
  · have hs := cornerUpperL_three_ge_600 hr h hf.hlen hf.hclean hdm h3
    have h0 := hf.corner.gapR_nonneg
    have h1 := cleanAt_conc_nonneg hf.hclean
    exact free_bound_of_600 (by linarith) (by linarith)
  · obtain ⟨h2, hd⟩ := two_disjoint hb h3
    exact m1_left_ext_sideBound hr h hdm hf.rExt h2
      (Finset.disjoint_left.mpr fun _ hu hv =>
        Finset.disjoint_left.mp hd (Finset.mem_erase.mp hu).2 hv)

/-- A Law A right flank is broken or supplies the free-side bound. -/
theorem m1_right_lawA_dichotomy {u5 : Plane} (h : M1Corner C r)
    (hdm : m1Delta C r ≤ Real.pi / 3)
    (hf : Mid5LawAL C (cycNext (numIntervals_pos C) r) u5) :
    M1BrokenR C r ∨ M1SideBound (m1Delta C r) (m1BetaIn C r) .free
      (intConc C (cycNext (numIntervals_pos C) r) 0 +
        mid5GapL C (cycNext (numIntervals_pos C) r) 2 u5) := by
  classical
  by_cases hb : M1BrokenR C r
  · exact Or.inl hb
  right
  have hA : CleanAt C r 1 := (cleanAt_succ_of_len_one h.hlen 0).mpr hf.hclean
  by_cases h3 : 3 ≤ (cornerUpperR C r).card
  · have hs := cornerUpperR_three_ge_600 h hA hdm h3
    rw [intConc_succ_of_len_one h.hlen 0] at hs
    have h0 := hf.corner.gapL_nonneg
    have h1 := cleanAt_conc_nonneg hf.hclean
    exact free_bound_of_600 (by linarith) (by linarith)
  · have hb' : ¬ ((cornerUpperR C r).card ≤ 1 ∨
        ((cornerUpperR C r).card = 2 ∧
          ¬ Disjoint (apexUpper C r 1) (cornerUpperR C r))) := by
      simpa only [M1BrokenR, disjoint_comm] using hb
    obtain ⟨h2, hd⟩ := two_disjoint hb' h3
    rw [apexUpper_succ_of_len_one h.hlen 0] at hd
    exact m1_right_ext_sideBound h hdm hf.lExt h2
      (Finset.disjoint_left.mpr fun _ hu hv =>
        Finset.disjoint_left.mp hd (Finset.mem_erase.mp hv).2 hu)

private theorem broken_exists_reservation {U V : Finset Plane}
    (h : V.card ≤ 1 ∨ (V.card = 2 ∧ ¬ Disjoint U V)) :
    ∃ sOpt : Option Plane,
      (∀ s, sOpt = some s → s ∈ U ∩ V) ∧
      (V \ (match sOpt with | none => ∅ | some s => {s})).card ≤ 1 := by
  classical
  rcases h with h1 | ⟨h2, hd⟩
  · exact ⟨none, by simp, by simpa using h1⟩
  · obtain ⟨s, hsU, hsV⟩ := Finset.not_disjoint_iff.mp hd
    refine ⟨some s, ?_, ?_⟩
    · intro t ht
      have : s = t := Option.some.inj ht
      subst t
      exact Finset.mem_inter.mpr ⟨hsU, hsV⟩
    · change (V \ {s}).card ≤ 1
      rw [Finset.sdiff_singleton_eq_erase]
      have hc := Finset.card_erase_add_one hsV
      omega

/-- A broken left corner leaves at most one upper neighbor after reserving
at most one shared neighbor. -/
theorem m1BrokenL_ext_le_one {rL : Fin (numIntervals C)} {n : ℕ}
    (h : M1BrokenL C rL n) :
    ∃ sOpt : Option Plane,
      (∀ s, sOpt = some s → s ∈ apexUpper C rL n ∩ cornerUpperL C rL n) ∧
      (cornerUpperL C rL n \ (match sOpt with | none => ∅ | some s => {s})).card ≤ 1 :=
  broken_exists_reservation h

/-- The mirror reservation at a broken right corner. -/
theorem m1BrokenR_ext_le_one (h : M1BrokenR C r) :
    ∃ sOpt : Option Plane,
      (∀ s, sOpt = some s → s ∈ cornerUpperR C r ∩ apexUpper C r 1) ∧
      (cornerUpperR C r \ (match sOpt with | none => ∅ | some s => {s})).card ≤ 1 := by
  have h' : (cornerUpperR C r).card ≤ 1 ∨
      ((cornerUpperR C r).card = 2 ∧
        ¬ Disjoint (apexUpper C r 1) (cornerUpperR C r)) := by
    simpa only [M1BrokenR, disjoint_comm] using h
  obtain ⟨s, hs, hc⟩ := broken_exists_reservation h'
  exact ⟨s, fun t ht => by simpa only [Finset.inter_comm] using hs t ht, hc⟩

/-! ## Exact outward-neighbor sets and charged-neighbor bounds -/

/-- All neighbors of the left interior corner neighbor, except the base vertex,
the adjacent triangular apex, and the opposite corner neighbor. -/
noncomputable def mntiOutA (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (m : ℕ) (wA wB : Plane) : Finset Plane :=
  unitNbs M.X wA \ {ivP C r (m + 1), ivQ C r m, wB}

/-- The right-corner mirror of `mntiOutA`. -/
noncomputable def mntiOutB (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (m : ℕ) (wA wB : Plane) : Finset Plane :=
  unitNbs M.X wB \ {ivP C r (m + 2), ivQ C r (m + 2), wA}

/-- Both corners have at least three outward neighbors. -/
def IsOnly33 (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (m : ℕ) (wA wB : Plane) : Prop :=
  3 ≤ (mntiOutA C r m wA wB).card ∧ 3 ≤ (mntiOutB C r m wA wB).card

/-- The exact finite-cardinality complement of `IsOnly33`. -/
theorem not_isOnly33_iff {m : ℕ} {wA wB : Plane} :
    ¬ IsOnly33 C r m wA wB ↔
      (mntiOutA C r m wA wB).card ≤ 2 ∨ (mntiOutB C r m wA wB).card ≤ 2 := by
  unfold IsOnly33
  omega

private theorem inter_subset_sdiff_triple {N S : Finset Plane} {p q w : Plane}
    (hp : p ∉ S) (hq : q ∉ S) (hw : w ∉ S) : N ∩ S ⊆ N \ {p, q, w} := by
  classical
  intro x hx
  obtain ⟨hxN, hxS⟩ := Finset.mem_inter.mp hx
  refine Finset.mem_sdiff.mpr ⟨hxN, ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rintro (rfl | rfl | rfl)
  · exact hp hxS
  · exact hq hxS
  · exact hw hxS

private theorem card_inter_add_one_le {N S O : Finset Plane} {s : Plane}
    (hsub : N ∩ S ⊆ O) (hs : s ∈ O) (hsS : s ∉ S) :
    (N ∩ S).card + 1 ≤ O.card := by
  classical
  have hn : s ∉ N ∩ S := fun h => hsS (Finset.mem_inter.mp h).2
  have hc := Finset.card_le_card (Finset.insert_subset hs hsub)
  rwa [Finset.card_insert_of_notMem hn] at hc

/-- Every charged neighbor of the left corner is an outward neighbor if the
three explicitly modeled neighbors are absent from the charged set. -/
theorem mnti_ext_le_outCard {m : ℕ} {wA wB : Plane} {S_ch : Finset Plane}
    (hp : ivP C r (m + 1) ∉ S_ch) (hq : ivQ C r m ∉ S_ch) (hw : wB ∉ S_ch) :
    (unitNbs M.X wA ∩ S_ch).card ≤ (mntiOutA C r m wA wB).card :=
  Finset.card_le_card (inter_subset_sdiff_triple hp hq hw)

/-- A reserved outward neighbor contributes one more than the charged count. -/
theorem mnti_ext_add_one_le_outCard {m : ℕ} {wA wB sM : Plane} {S_ch : Finset Plane}
    (hp : ivP C r (m + 1) ∉ S_ch) (hq : ivQ C r m ∉ S_ch) (hw : wB ∉ S_ch)
    (hs : sM ∈ mntiOutA C r m wA wB) (hsS : sM ∉ S_ch) :
    (unitNbs M.X wA ∩ S_ch).card + 1 ≤ (mntiOutA C r m wA wB).card :=
  card_inter_add_one_le (inter_subset_sdiff_triple hp hq hw) hs hsS

/-- Mirror charged-neighbor bound at the right corner. -/
theorem mnti_extB_le_outCard {m : ℕ} {wA wB : Plane} {S_ch : Finset Plane}
    (hp : ivP C r (m + 2) ∉ S_ch) (hq : ivQ C r (m + 2) ∉ S_ch) (hw : wA ∉ S_ch) :
    (unitNbs M.X wB ∩ S_ch).card ≤ (mntiOutB C r m wA wB).card :=
  Finset.card_le_card (inter_subset_sdiff_triple hp hq hw)

/-- Mirror reserved-neighbor bound at the right corner. -/
theorem mnti_extB_add_one_le_outCard {m : ℕ} {wA wB sM : Plane} {S_ch : Finset Plane}
    (hp : ivP C r (m + 2) ∉ S_ch) (hq : ivQ C r (m + 2) ∉ S_ch) (hw : wA ∉ S_ch)
    (hs : sM ∈ mntiOutB C r m wA wB) (hsS : sM ∉ S_ch) :
    (unitNbs M.X wB ∩ S_ch).card + 1 ≤ (mntiOutB C r m wA wB).card :=
  card_inter_add_one_le (inter_subset_sdiff_triple hp hq hw) hs hsS

/-- The non-only-33 case forces at least one charged corner count to be at most two. -/
theorem mnti_forbid33_of_not_only33 {m : ℕ} {wA wB : Plane} {SA SB : Finset Plane}
    (hnot : ¬ IsOnly33 C r m wA wB)
    (hpa : ivP C r (m + 1) ∉ SA) (hqa : ivQ C r m ∉ SA) (hwb : wB ∉ SA)
    (hpb : ivP C r (m + 2) ∉ SB) (hqb : ivQ C r (m + 2) ∉ SB) (hwa : wA ∉ SB) :
    (unitNbs M.X wA ∩ SA).card ≤ 2 ∨ (unitNbs M.X wB ∩ SB).card ≤ 2 := by
  have ha := mnti_ext_le_outCard (wA := wA) hpa hqa hwb
  have hb := mnti_extB_le_outCard (wB := wB) hpb hqb hwa
  have hn := not_isOnly33_iff.mp hnot
  omega

/-- The reserved-neighbor bits give the exact subtractions in the forbid-33
charged-count condition; each active bit requires its actual geometric witness. -/
theorem mnti_forbid33_with_reserved {m : ℕ} {wA wB : Plane} {SA SB : Finset Plane}
    (sa ra : Bool) (hnot : ¬ IsOnly33 C r m wA wB)
    (hpa : ivP C r (m + 1) ∉ SA) (hqa : ivQ C r m ∉ SA) (hwb : wB ∉ SA)
    (hpb : ivP C r (m + 2) ∉ SB) (hqb : ivQ C r (m + 2) ∉ SB) (hwa : wA ∉ SB)
    (hsa : sa = true → ∃ s ∈ mntiOutA C r m wA wB, s ∉ SA)
    (hra : ra = true → ∃ s ∈ mntiOutB C r m wA wB, s ∉ SB) :
    (unitNbs M.X wA ∩ SA).card ≤ 2 - (if sa then 1 else 0) ∨
      (unitNbs M.X wB ∩ SB).card ≤ 2 - (if ra then 1 else 0) := by
  have ha : (unitNbs M.X wA ∩ SA).card + (if sa then 1 else 0) ≤
      (mntiOutA C r m wA wB).card := by
    cases sa with
    | false => simpa using mnti_ext_le_outCard (wA := wA) hpa hqa hwb
    | true =>
      obtain ⟨s, hs, hn⟩ := hsa rfl
      exact mnti_ext_add_one_le_outCard hpa hqa hwb hs hn
  have hb : (unitNbs M.X wB ∩ SB).card + (if ra then 1 else 0) ≤
      (mntiOutB C r m wA wB).card := by
    cases ra with
    | false => simpa using mnti_extB_le_outCard (wB := wB) hpb hqb hwa
    | true =>
      obtain ⟨s, hs, hn⟩ := hra rfl
      exact mnti_extB_add_one_le_outCard hpb hqb hwa hs hn
  have hn := not_isOnly33_iff.mp hnot
  omega

/-- The proposed geometric subcases are exhaustive, without an angle assumption. -/
theorem mnti_outward_cases (m : ℕ) (wA wB : Plane) :
    dist wA wB = 1 ∨
      (dist wA wB ≠ 1 ∧ Disjoint (mntiOutA C r m wA wB) (mntiOutB C r m wA wB)) ∨
      (dist wA wB ≠ 1 ∧ ∃ s ∈ mntiOutA C r m wA wB ∩ mntiOutB C r m wA wB,
        dist wA s = 1 ∧ dist wB s = 1) := by
  classical
  by_cases hd : dist wA wB = 1
  · exact Or.inl hd
  by_cases hs : Disjoint (mntiOutA C r m wA wB) (mntiOutB C r m wA wB)
  · exact Or.inr (Or.inl ⟨hd, hs⟩)
  obtain ⟨s, ha, hb⟩ := Finset.not_disjoint_iff.mp hs
  exact Or.inr (Or.inr ⟨hd, s, Finset.mem_inter.mpr ⟨ha, hb⟩,
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2,
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb).1).2⟩)

/-- Distinct points of the two disjoint outward sets are geometrically separated. -/
theorem mnti_outward_cross_separation {m : ℕ} {wA wB : Plane}
    (hd : Disjoint (mntiOutA C r m wA wB) (mntiOutB C r m wA wB)) :
    ∀ x ∈ mntiOutA C r m wA wB, ∀ y ∈ mntiOutB C r m wA wB, 1 ≤ dist x y := by
  intro x hx y hy
  have hxX := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1
  have hyX := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).1
  exact M.hX hxX hyX (fun he => Finset.disjoint_left.mp hd hx (he ▸ hy))

/-! ## Actual corner witnesses and their boundary-frame angles -/

/-- Local data retained when extracting the interior non-triangular edge.
The non-equalities distinguish the fourth neighbor from the three named ones. -/
structure MntiCornerData (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (m : ℕ) (wA wB : Plane) : Prop where
  hlen : m + 3 ≤ intLen C r
  hnt : ¬ isTriEdge M.X C (intVert C r (m + 1))
  htriA : isTriEdge M.X C (intVert C r m)
  htriB : isTriEdge M.X C (intVert C r (m + 2))
  hdegA : (unitNbs M.X (ivP C r (m + 1))).card = 4
  hdegB : (unitNbs M.X (ivP C r (m + 2))).card = 4
  hA : wA ∈ unitNbs M.X (ivP C r (m + 1))
  hneA : wA ≠ ivP C r m ∧ wA ≠ ivQ C r m ∧ wA ≠ ivP C r (m + 2)
  hB : wB ∈ unitNbs M.X (ivP C r (m + 2))
  hneB : wB ≠ ivP C r (m + 3) ∧ wB ≠ ivQ C r (m + 2) ∧ wB ≠ ivP C r (m + 1)
  hcardA : (unitNbs M.X wA).card ≤ 5
  hcardB : (unitNbs M.X wB).card ≤ 5

/-- Every mnti interval has these genuine plane-graph corner witnesses. -/
theorem mnti_corner_data_exists (hfam : IntervalNodeFamily C r .mnti) :
    ∃ (m : ℕ) (wA wB : Plane), MntiCornerData C r m wA wB := by
  cases hfam with
  | mnti hlen e he0 he1 hdeg4 hnt =>
    obtain ⟨m, hm⟩ : ∃ m, m + 1 = e.val := ⟨e.val - 1, by omega⟩
    have hntE : ¬ isTriEdge M.X C (intVert C r (m + 1)) := by rw [hm]; exact hnt.1
    have ht : ∀ k, k < intLen C r → k ≠ m + 1 → isTriEdge M.X C (intVert C r k) := by
      intro k hk hne
      exact hnt.2 ⟨k, hk⟩ (fun he => hne (by
        have he' : k = e.val := congrArg Fin.val he
        omega))
    have hdA : (unitNbs M.X (ivP C r (m + 1))).card = 4 := hdeg4 ⟨m, by omega⟩
    have hdB : (unitNbs M.X (ivP C r (m + 2))).card = 4 := hdeg4 ⟨m + 1, by omega⟩
    have htA := ht m (by omega) (by omega)
    have htB := ht (m + 2) (by omega) (by omega)
    have hA := midnt_exists_wA (intVert C r (m + 1)) hdA
      (by rw [intVert_prev_succ]; exact htA) hntE
    rw [intVert_prev_succ, intVert_next] at hA
    have hB := midnt_exists_wB (intVert C r (m + 1))
      (by rw [intVert_next]; exact hdB) (by rw [intVert_next]; exact htB) hntE
    rw [intVert_next, intVert_next] at hB
    obtain ⟨wa, ha, hna1, hna2, hna3, _, hca⟩ := hA
    obtain ⟨wb, hb, hnb1, hnb2, hnb3, _, hcb⟩ := hB
    exact ⟨m, wa, wb, ⟨by omega, hntE, htA, htB, hdA, hdB, ha,
      ⟨hna1, hna2, hna3⟩, hb, ⟨hnb1, hnb2, hnb3⟩, hca, hcb⟩⟩

/-- The two corner neighbors have boundary-frame angles whose base excesses
are bounded by the corresponding concavities. This does not assert the extra
max terms needed at a shared outward neighbor. -/
theorem MntiCornerData.angles {m : ℕ} {wA wB : Plane}
    (h : MntiCornerData C r m wA wB) :
    ∃ ba bb : ℝ,
      wA = ivP C r (m + 1) + uVec (walkAngle C (deg3Idx C r) (m + 1) + ba) ∧
      wB = ivP C r (m + 2) + uVec (walkAngle C (deg3Idx C r) (m + 1) + Real.pi - bb) ∧
      Real.pi / 3 ≤ ba ∧ Real.pi / 3 ≤ bb ∧
      ba - Real.pi / 3 ≤ intConc C r m ∧
      bb - Real.pi / 3 ≤ intConc C r (m + 1) := by
  have ha := corner_nb_sector C (deg3Idx C r) m h.hA h.hneA.1 h.hneA.2.2
  have hb := corner_nb_sector C (deg3Idx C r) (m + 1) h.hB h.hneB.2.2 h.hneB.1
  have hau := ha.2.2.2.2 h.htriA h.hneA.2.1
  have hbl := hb.2.2.2.1 h.htriB h.hneB.2.1
  let a := cornerAngle C (deg3Idx C r) m wA - walkAngle C (deg3Idx C r) (m + 1)
  let b := walkAngle C (deg3Idx C r) (m + 1) + Real.pi -
    cornerAngle C (deg3Idx C r) (m + 1) wB
  refine ⟨a, b, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show walkAngle C (deg3Idx C r) (m + 1) + a =
        cornerAngle C (deg3Idx C r) m wA by dsimp [a]; ring]
    exact ha.1
  · rw [show walkAngle C (deg3Idx C r) (m + 1) + Real.pi - b =
        cornerAngle C (deg3Idx C r) (m + 1) wB by dsimp [b]; ring]
    exact hb.1
  · dsimp [a]; linarith [ha.2.1]
  · dsimp [b]; linarith [hb.2.2.1]
  · rw [intConc_eq_walkAngle_sub]
    dsimp [a]; linarith
  · rw [intConc_eq_walkAngle_sub]
    dsimp [b]; linarith

/-- A non-triangular edge forbids each corner neighbor from reaching the opposite
base vertex, and consequently the two corner neighbors are distinct. -/
theorem MntiCornerData.cross_nonadjacent {m : ℕ} {wA wB : Plane}
    (h : MntiCornerData C r m wA wB) :
    dist wA (ivP C r (m + 2)) ≠ 1 ∧ dist wB (ivP C r (m + 1)) ≠ 1 ∧ wA ≠ wB := by
  have ha : dist wA (ivP C r (m + 2)) ≠ 1 := by
    intro hd
    apply h.hnt
    apply (isTriEdge_iff_exists_common_nb C (intVert C r (m + 1))).mpr
    refine ⟨wA, (Finset.mem_filter.mp h.hA).1, (Finset.mem_filter.mp h.hA).2, ?_⟩
    rw [intVert_next, dist_comm]
    exact hd
  have hb : dist wB (ivP C r (m + 1)) ≠ 1 := by
    intro hd
    apply h.hnt
    apply (isTriEdge_iff_exists_common_nb C (intVert C r (m + 1))).mpr
    refine ⟨wB, (Finset.mem_filter.mp h.hB).1, by rwa [dist_comm], ?_⟩
    rw [intVert_next]
    exact (Finset.mem_filter.mp h.hB).2
  refine ⟨ha, hb, fun he => ?_⟩
  apply ha
  rw [he, dist_comm]
  exact (Finset.mem_filter.mp h.hB).2

private theorem three_out_not_both {N : Finset Plane} {p q w : Plane}
    (hp : p ∈ N) (hpq : p ≠ q) (hpw : p ≠ w) (hqw : q ≠ w)
    (h5 : N.card ≤ 5) (h3 : 3 ≤ (N \ {p, q, w}).card) : ¬ (q ∈ N ∧ w ∈ N) := by
  classical
  rintro ⟨hq, hw⟩
  have hs : ({p, q, w} : Finset Plane) ⊆ N := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hp
    · exact hq
    · exact hw
  have hc := Finset.card_sdiff_add_card_eq_card hs
  have ht : ({p, q, w} : Finset Plane).card = 3 := by simp [hpq, hpw, hqw]
  rw [ht] at hc
  omega

/-- In an only-33 corner, each corner neighbor cannot be adjacent to both the
triangular apex and the opposite corner neighbor. -/
theorem mnti_only33_not_both_flags {m : ℕ} {wA wB : Plane}
    (h : MntiCornerData C r m wA wB) (h33 : IsOnly33 C r m wA wB) :
    ¬ (dist wA (ivQ C r m) = 1 ∧ dist wA wB = 1) ∧
      ¬ (dist wB (ivQ C r (m + 2)) = 1 ∧ dist wB wA = 1) := by
  have hcross := h.cross_nonadjacent
  have hqa : ivQ C r m ∈ M.X := by
    have ht := h.htriA
    unfold isTriEdge at ht
    rwa [intVert_next] at ht
  have hqb : ivQ C r (m + 2) ∈ M.X := by
    have ht := h.htriB
    unfold isTriEdge at ht
    rwa [intVert_next] at ht
  have hpaqa : ivP C r (m + 1) ≠ ivQ C r m := by
    intro he
    have hd := (ivQ_dists C r m).2
    rw [he, dist_self] at hd
    norm_num at hd
  have hpbqb : ivP C r (m + 2) ≠ ivQ C r (m + 2) := by
    intro he
    have hd := (ivQ_dists C r (m + 2)).1
    rw [he, dist_self] at hd
    norm_num at hd
  have hqawb : ivQ C r m ≠ wB := by
    intro he
    apply hcross.2.1
    rw [← he, dist_comm]
    exact (ivQ_dists C r m).2
  have hqbwa : ivQ C r (m + 2) ≠ wA := by
    intro he
    apply hcross.1
    rw [← he, dist_comm]
    exact (ivQ_dists C r (m + 2)).1
  constructor
  · rintro ⟨haq, haw⟩
    exact three_out_not_both
      (Finset.mem_filter.mpr ⟨C.mem_X _, by rw [dist_comm]; exact (Finset.mem_filter.mp h.hA).2⟩)
      hpaqa h.hneB.2.2.symm hqawb h.hcardA h33.1
      ⟨Finset.mem_filter.mpr ⟨hqa, haq⟩,
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h.hB).1, haw⟩⟩
  · rintro ⟨hbq, hbw⟩
    exact three_out_not_both
      (Finset.mem_filter.mpr ⟨C.mem_X _, by rw [dist_comm]; exact (Finset.mem_filter.mp h.hB).2⟩)
      hpbqb h.hneA.2.2.symm hqbwa h.hcardB h33.2
      ⟨Finset.mem_filter.mpr ⟨hqb, hbq⟩,
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h.hA).1, hbw⟩⟩

private theorem out_card_le_three_of_two {N : Finset Plane} {p q w : Plane}
    (hp : p ∈ N) (hw : w ∈ N) (hpw : p ≠ w) (h5 : N.card ≤ 5) :
    (N \ {p, q, w}).card ≤ 3 := by
  classical
  have hs : insert p (insert w (N \ {p, q, w})) ⊆ N :=
    Finset.insert_subset hp (Finset.insert_subset hw Finset.sdiff_subset)
  have hc := Finset.card_le_card hs
  rw [Finset.card_insert_of_notMem (by simp [hpw]),
    Finset.card_insert_of_notMem (by simp)] at hc
  omega

/-- In the adjacent-corner only-33 subcase, both outward sets have exactly three
points and both triangular-apex adjacency flags are false. -/
theorem mnti_only33_aw1_counts {m : ℕ} {wA wB : Plane}
    (h : MntiCornerData C r m wA wB) (h33 : IsOnly33 C r m wA wB)
    (haw : dist wA wB = 1) :
    (mntiOutA C r m wA wB).card = 3 ∧ (mntiOutB C r m wA wB).card = 3 ∧
      dist wA (ivQ C r m) ≠ 1 ∧ dist wB (ivQ C r (m + 2)) ≠ 1 := by
  have hba : dist wB wA = 1 := by rwa [dist_comm]
  have hflags := mnti_only33_not_both_flags h h33
  have ha : (mntiOutA C r m wA wB).card ≤ 3 :=
    out_card_le_three_of_two
      (Finset.mem_filter.mpr ⟨C.mem_X _, by rw [dist_comm]; exact (Finset.mem_filter.mp h.hA).2⟩)
      (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h.hB).1, haw⟩) h.hneB.2.2.symm h.hcardA
  have hb : (mntiOutB C r m wA wB).card ≤ 3 :=
    out_card_le_three_of_two
      (Finset.mem_filter.mpr ⟨C.mem_X _, by rw [dist_comm]; exact (Finset.mem_filter.mp h.hB).2⟩)
      (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h.hA).1, hba⟩) h.hneA.2.2.symm h.hcardB
  exact ⟨by have := h33.1; omega, by have := h33.2; omega,
    fun hq => hflags.1 ⟨hq, haw⟩, fun hq => hflags.2 ⟨hq, hba⟩⟩

/-- A shared outward neighbor gives five distinct vertices and all five unit
edges of the proposed pentagon, without asserting its orientation or angle packing. -/
theorem MntiCornerData.shared_pentagon {m : ℕ} {wA wB s : Plane}
    (h : MntiCornerData C r m wA wB)
    (hs : s ∈ mntiOutA C r m wA wB ∩ mntiOutB C r m wA wB) :
    dist (ivP C r (m + 1)) (ivP C r (m + 2)) = 1 ∧
      dist (ivP C r (m + 2)) wB = 1 ∧ dist wB s = 1 ∧ dist s wA = 1 ∧
      dist wA (ivP C r (m + 1)) = 1 ∧
      [ivP C r (m + 1), ivP C r (m + 2), wB, s, wA].Nodup := by
  classical
  obtain ⟨hsA, hsB⟩ := Finset.mem_inter.mp hs
  have ha := (Finset.mem_filter.mp h.hA).2
  have hb := (Finset.mem_filter.mp h.hB).2
  have hsa := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hsA).1).2
  have hsb := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hsB).1).2
  have he := ivP_edge C r (m + 1)
  have hsp : s ≠ ivP C r (m + 1) ∧ s ≠ ivQ C r m ∧ s ≠ wB := by
    simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using
      (Finset.mem_sdiff.mp hsA).2
  have hsq : s ≠ ivP C r (m + 2) ∧ s ≠ ivQ C r (m + 2) ∧ s ≠ wA := by
    simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using
      (Finset.mem_sdiff.mp hsB).2
  have hpa : ivP C r (m + 1) ≠ wA := by intro hh; rw [hh, dist_self] at ha; norm_num at ha
  have hpb : ivP C r (m + 2) ≠ wB := by intro hh; rw [hh, dist_self] at hb; norm_num at hb
  have hpab : ivP C r (m + 1) ≠ ivP C r (m + 2) := by
    intro hh
    rw [hh, dist_self] at he
    norm_num at he
  refine ⟨he, hb, hsb, by rwa [dist_comm], by rwa [dist_comm], ?_⟩
  simp only [List.nodup_cons, List.mem_cons, not_or,
    List.not_mem_nil, List.nodup_nil, not_false_eq_true, and_true]
  exact ⟨⟨hpab, h.hneB.2.2.symm, hsp.1.symm, hpa⟩,
    ⟨hpb, hsq.1.symm, h.hneA.2.2.symm⟩,
    ⟨hsp.2.2.symm, h.cross_nonadjacent.2.2.symm⟩, hsq.2.2⟩

/-! ## Scope audit

The M1 part proves both three-neighbor bounds, all six requested flank dichotomies,
and both optional-reservation witnesses. These are statements about actual geometric
sets, with no additional sector-packing assumptions. Binding the optional reservation
to a pre-existing execution frontier is still the caller's job.

For mnti, the outward sets and `IsOnly33` are exactly the definitions in the task.
The charged-count bounds include a reserved point, and `mnti_forbid33_with_reserved`
proves the requested subtractions for arbitrary charged sets satisfying the explicit
exclusion hypotheses. No identity between arbitrary charged sets and all outward
neighbors is assumed.

`mnti_corner_data_exists`, `MntiCornerData.angles`, the adjacency-flag exclusions,
and `MntiCornerData.shared_pentagon` are unconditional geometric preparation.
However, the three-neighbor sectors about wA and wB have not been derived. The
boundary-sector lemma locates wA and wB about their boundary base vertices; it does
not locate their outward neighbors about wA and wB. In particular the extra terms
`max 0 (gamma - 2*pi/3)`, the orientation of the shared pentagon, and the combined
four-gap bound in the disjoint case remain unproved. No unconditional pentagon
routing theorem is exported, and no `MntiOnly33Geom` hypothesis is renamed as one.
-/

#print axioms three_unit_neighbors_span
#print axioms cornerUpperL_three_ge_600
#print axioms cornerUpperR_three_ge_600
#print axioms m1_left_free_dichotomy
#print axioms m1_left_oneTau_dichotomy
#print axioms intApex_succ_of_len_one
#print axioms apexUpper_succ_of_len_one
#print axioms freePairAt_succ_of_len_one
#print axioms m1_right_free_dichotomy
#print axioms m1_right_oneTau_dichotomy
#print axioms m1_left_lawA_dichotomy
#print axioms m1_right_lawA_dichotomy
#print axioms m1BrokenL_ext_le_one
#print axioms m1BrokenR_ext_le_one
#print axioms not_isOnly33_iff
#print axioms mnti_ext_le_outCard
#print axioms mnti_ext_add_one_le_outCard
#print axioms mnti_extB_le_outCard
#print axioms mnti_extB_add_one_le_outCard
#print axioms mnti_forbid33_of_not_only33
#print axioms mnti_forbid33_with_reserved
#print axioms mnti_outward_cases
#print axioms mnti_outward_cross_separation
#print axioms mnti_corner_data_exists
#print axioms MntiCornerData.angles
#print axioms MntiCornerData.cross_nonadjacent
#print axioms mnti_only33_not_both_flags
#print axioms mnti_only33_aw1_counts
#print axioms MntiCornerData.shared_pentagon

end Erdos1066.Lower19_72.OuterMntiM1Geom
