module

public import Erdos1066.Lower19_72_OuterLawA

@[expose] public section

/-!
# Node-ID-independent structural interval classification and the `OuterAssignment` engine (`19 / 72`)

Fully proved (no placeholders, no compiled-evaluation shortcuts, no new axioms); every headline
theorem is audited at the end of the file. No upstream file is modified.

Everything is stated on an arbitrary `M : MinimalCounterexample19_72`, `C : OuterBoundary M.X`,
`r : Fin (numIntervals C)`, and never mentions a certificate node id: node ids enter only in
Part 3 through the abstract record `IntervalClass` and table-agreement hypotheses.

## Part 1 — anchors, sinks, `M1` bands

* `IsM1Edge` (`D = 1`, non-triangular edge); the truthful `tri4` anchors are the upstream
  `OuterPentagonCredits.LeftAnchorOK` / `RightAnchorOK` (`leftAnchorOK_iff_spec`,
  `rightAnchorOK_iff_spec` restate their defining formulas), with the 2-bit package
  `AnchorBits` / `exists_anchorBits`.
* `bigCW_sink` (`T_eff ≥ 150°`, `W = -900`), `s4_sink` / `s4_sink_classes` /
  `s4_sink_four_cases` (`T_eff ∈ [120°, 150°)`, `W = -600`, four truthful anchor classes).
* `M1Band` (`lo`, `loT6`, `hi`, `h3`, `s4`, `big`) partitioning `m1Delta ≥ 0` with no gap
  (`M1Band.exists_unique`, `m1_band_exhaustive`), the exact identity
  `intTEff = π/3 + m1Delta` (`IsM1Edge.intTEff_eq`), the band certificates `m1_band_zoneCert`,
  `m1_band_intTEff`, the `T6` flank-bin deduction `m1_loT6_flankBin`, and the edge-credit
  classes `m1_lo_class`, `m1_hi_class`.

## Part 2 — structural classification of non-`M1` intervals

* `defectSum`, `intTEff_ge_defectSum`, `two_defects_intTEff_ge_120`, `deg6_intTEff_ge_120`,
  `deg5_nonTri_intTEff_ge_120`, `interior_deg_four_or_five`, `family_low_of_lt_120`.
* Real defects: `cleanSet`, `cleanConc` (total concavity of the clean vertices), `hReal`
  (number of `30°` units in it), `concCredit_le_cleanConc` (EVERY disjoint-support concavity
  credit is bounded by `cleanConc`), `family_intTEff_ge_hReal`, `family_zoneCert_hReal`,
  `cleanStrip_cleanConc_eq`, `cleanStrip_hReal_cases`, `singleDefect_hReal_cases`.
* `structural_cases` / `nonM1_lt_150_cases`: every interval is `M1`, or `D = 1` triangular, or a
  clean strip, or has a single interior defect, or has `≥ 2` defects (hence `T_eff ≥ 120°`).
* `mid5`: `exists_mid5Corner`, `m5i_exists_corner`, the tautological `T75` / `T90` flank splits
  `zoneCert_flankBin_halves`, `m5i_T75_split`, `m5i_T90_split`; `mnti` only-`33`:
  `mnti_only33_zoneCert` (`W = -259`).

## Part 3 — junctions and the assignment builder

* Abstract flanks `FlankTag`, `RFlankOK`, `LFlankOK` (realized by `R_free` / `L_free`, Law A,
  `1τ` and `12τ` flanks: `rFlankOK_of_*`, `lFlankOK_of_*`, `mid5_one_one_class`), the credit
  table `juncW`, and `juncEdgeExt_of_flanks`.
* `IntervalClass`, `ClassOK`, `SpecAgrees`, `emSeqOf` (`emSeqOf_spec`), `wOrigOf`,
  `juncEdgeExt_of_classOK`, the master builder `exists_outerAssignment_of_structural_class`,
  its rule-window corollary `ruleWindowGeom_of_structural_class`, and the exhaustive coarse
  classifier `exists_classOK` / `exists_classification`.

## Residual hypotheses (by design)

The fine DP classes of the Python certificate are not derived here: a caller supplies, per
interval, a class record with `ClassOK` (built from the theorems of Parts 1–2 and the flank
constructors), the pure table agreement `SpecAgrees`, and `JuncEdgeExt` certificates for the
`M1` junctions (`emSeq = 2`; `m1_lo_juncEdges_ext`, `m1_hi_juncEdges_ext`, or the zero credit
`juncEdgeExt_zero_of_classOK`). `hReal` is the structural `30°`-unit count of clean concavity.
-/

namespace Erdos1066.Lower19_72.OuterClassifyBase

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
open Erdos1066.Lower19_72.OuterStripGeo
open Erdos1066.Lower19_72.OuterColGeo
open Erdos1066.Lower19_72.OuterExactOffset
open Erdos1066.Lower19_72.OuterStripClass
open Erdos1066.Lower19_72.OuterWindowBridge
open Erdos1066.Lower19_72.OuterWindowSound
open Erdos1066.Lower19_72.OuterWindowExec
open Erdos1066.Lower19_72.OuterChordCert
open Erdos1066.Lower19_72.OuterIntraSep
open Erdos1066.Lower19_72.OuterCleanRun
open Erdos1066.Lower19_72.OuterPentagonCredits
open Erdos1066.Lower19_72.OuterTurnBridge
open Erdos1066.Lower19_72.OuterV6Classes
open Erdos1066.Lower19_72.OuterNodeSpec
open Erdos1066.Lower19_72.OuterCrossJunc
open Erdos1066.Lower19_72.OuterCornerGeo
open Erdos1066.Lower19_72.OuterM1Credits
open Erdos1066.Lower19_72.GeomPentagon
open Erdos1066.Lower19_72.OuterGeomDischarge
open Erdos1066.Lower19_72.OuterLawA

/-! ## Part 1: anchors, sinks and `M1` bands -/

section Part1

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X} {r : Fin (numIntervals C)}

/-! ### 1.1 `M1` edges and truthful anchors -/

/-- **`M1` edge:** a one-edge interval whose edge is not triangular (`leftAnc = rightAnc = m1`). -/
def IsM1Edge (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : Prop :=
  intLen C r = 1 ∧ ¬ isTriEdge M.X C (deg3Idx C r)

/-- The left `tri4` anchor predicate is exactly the specified formula. -/
theorem leftAnchorOK_iff_spec : LeftAnchorOK C r ↔
    isTriEdge M.X C (deg3Idx C r) ∧
      (unitNbs M.X (C.poly.v (C.poly.next (deg3Idx C r)))).card ≤ 4 := Iff.rfl

/-- The right `tri4` anchor predicate is exactly the specified formula. -/
theorem rightAnchorOK_iff_spec : RightAnchorOK C r ↔
    isTriEdge M.X C (C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) r))) ∧
      (unitNbs M.X (C.poly.v (C.poly.prev
        (deg3Idx C (cycNext (numIntervals_pos C) r))))).card ≤ 4 := Iff.rfl

/-- An `M1` corner is an `M1` edge. -/
theorem isM1Edge_of_m1Corner (h : M1Corner C r) : IsM1Edge C r := ⟨h.hlen, h.hnt⟩

theorem IsM1Edge.family (h : IsM1Edge C r) : IntervalNodeFamily C r .m1Edge :=
  IntervalNodeFamily.m1Edge h.1 h.2

theorem IsM1Edge.flags (h : IsM1Edge C r) : IntervalFlags C r true false false :=
  m1Edge_flags h.1 h.2

/-- The exact flag `isM1` of `IntervalFlags` is `IsM1Edge`. -/
theorem isM1Edge_iff_flag {m a c : Bool} (hf : IntervalFlags C r m a c) :
    m = true ↔ IsM1Edge C r := hf.hm1

theorem IsM1Edge.not_leftAnchorOK (h : IsM1Edge C r) : ¬ LeftAnchorOK C r :=
  fun ha => h.2 ha.1

theorem IsM1Edge.not_rightAnchorOK (h : IsM1Edge C r) : ¬ RightAnchorOK C r :=
  family_not_rightAnchorOK h.family rfl

/-- **Exact `M1` turning identity:** `intTEff C r = π/3 + m1Delta C r`. -/
theorem IsM1Edge.intTEff_eq (h : IsM1Edge C r) : intTEff C r = Real.pi / 3 + m1Delta C r :=
  intTEff_eq_m1Delta h.1

theorem IsM1Edge.intervalTurn_eq (h : IsM1Edge C r) : intervalTurn C r = -m1Delta C r :=
  intervalTurn_eq_neg_m1Delta h.1

/-- The `M1` defect is non-negative on every `M1` edge (no hypothesis on the neighbors). -/
theorem IsM1Edge.m1Delta_nonneg (h : IsM1Edge C r) : 0 ≤ m1Delta C r := by
  have h0 := intervalTurn_m1_le_zero C r h.1 h.2
  rw [h.intervalTurn_eq] at h0
  linarith

private lemma exists_bool_iff (p : Prop) : ∃ b : Bool, b = true ↔ p := by
  by_cases h : p
  · exact ⟨true, iff_of_true rfl h⟩
  · exact ⟨false, iff_of_false Bool.false_ne_true h⟩

/-- **Truthful 2-bit anchors** of interval `r`: `aL` / `aR` are the exact truth values of the
left / right `tri4` anchor. -/
def AnchorBits (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (aL aR : Bool) : Prop :=
  (aL = true ↔ LeftAnchorOK C r) ∧ (aR = true ↔ RightAnchorOK C r)

/-- Every interval has truthful anchor bits. -/
theorem exists_anchorBits (C : OuterBoundary M.X) (r : Fin (numIntervals C)) :
    ∃ aL aR : Bool, AnchorBits C r aL aR := by
  obtain ⟨aL, hL⟩ := exists_bool_iff (LeftAnchorOK C r)
  obtain ⟨aR, hR⟩ := exists_bool_iff (RightAnchorOK C r)
  exact ⟨aL, aR, hL, hR⟩

/-- On an `M1` edge both anchor bits are `false`. -/
theorem IsM1Edge.anchorBits (h : IsM1Edge C r) : AnchorBits C r false false :=
  ⟨iff_of_false Bool.false_ne_true h.not_leftAnchorOK,
    iff_of_false Bool.false_ne_true h.not_rightAnchorOK⟩

/-- `D = 1` triangular (`c1_h0`): both anchors are truthful (`p_1` has degree `3 ≤ 4`). -/
theorem triD1_anchors (h : IntervalNodeFamily C r .triD1) :
    LeftAnchorOK C r ∧ RightAnchorOK C r :=
  ⟨family_leftAnchorOK h rfl, family_rightAnchorOK h rfl⟩

/-! ### 1.2 High-turn sinks -/

/-- **`BIG_CW_sink` (`T_eff ≥ 150°`):** `ZoneCert C r (-900) 0 0`. -/
theorem bigCW_sink (h : ((1500 : ℤ) : ℝ) * ddeg ≤ intTEff C r) : ZoneCert C r (-900) 0 0 :=
  ZoneCert.of_intTEff_ge 1500 (by norm_num) h

/-- `BIG_CW_sink` turn bound: `intervalTurn C r ≤ -900 * ddeg`. -/
theorem bigCW_sink_turn (h : ((1500 : ℤ) : ℝ) * ddeg ≤ intTEff C r) :
    intervalTurn C r ≤ ((-900 : ℤ) : ℝ) * ddeg := (bigCW_sink h).turn_le

/-- `BIG_CW_sink` in radians: `5π/6 ≤ intTEff C r`. -/
theorem bigCW_sink_of_pi (h : 5 * Real.pi / 6 ≤ intTEff C r) : ZoneCert C r (-900) 0 0 := by
  rw [five_pi_div_six_eq_ddeg] at h
  exact bigCW_sink (by push_cast; exact h)

/-- **`S4` sink (`T_eff ≥ 120°`):** `ZoneCert C r (-600) 0 0`. -/
theorem s4_sink (h : ((1200 : ℤ) : ℝ) * ddeg ≤ intTEff C r) : ZoneCert C r (-600) 0 0 :=
  ZoneCert.of_intTEff_ge 1200 (by norm_num) h

theorem s4_sink_turn (h : ((1200 : ℤ) : ℝ) * ddeg ≤ intTEff C r) :
    intervalTurn C r ≤ ((-600 : ℤ) : ℝ) * ddeg := (s4_sink h).turn_le

/-- **2-bit `S4` sink classes:** on `T_eff ∈ [120°, 150°)` the node weight is `-600` with zero
slacks (`LF = RF = false`, `Δ = 0`) and truthful anchor bits `(aL, aR)`. -/
theorem s4_sink_classes (hlo : ((1200 : ℤ) : ℝ) * ddeg ≤ intTEff C r) :
    ∃ aL aR : Bool, AnchorBits C r aL aR ∧ ZoneCert C r (-600) 0 0 ∧
      intervalTurn C r ≤ ((-600 : ℤ) : ℝ) * ddeg := by
  obtain ⟨aL, aR, h⟩ := exists_anchorBits C r
  exact ⟨aL, aR, h, s4_sink hlo, s4_sink_turn hlo⟩

/-- The four `S4` sink classes `(tri4, tri4)`, `(tri4, none)`, `(none, tri4)`, `(none, none)`. -/
theorem s4_sink_four_cases (hlo : ((1200 : ℤ) : ℝ) * ddeg ≤ intTEff C r) :
    ZoneCert C r (-600) 0 0 ∧
    ((LeftAnchorOK C r ∧ RightAnchorOK C r) ∨ (LeftAnchorOK C r ∧ ¬ RightAnchorOK C r) ∨
      (¬ LeftAnchorOK C r ∧ RightAnchorOK C r) ∨ (¬ LeftAnchorOK C r ∧ ¬ RightAnchorOK C r)) := by
  refine ⟨s4_sink hlo, ?_⟩
  by_cases hL : LeftAnchorOK C r <;> by_cases hR : RightAnchorOK C r
  · exact Or.inl ⟨hL, hR⟩
  · exact Or.inr (Or.inl ⟨hL, hR⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hL, hR⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hL, hR⟩))

/-! ### 1.3 `M1` bands -/

/-- The six `M1` bands of `dm1 = m1Delta`: `M1_lo_h2` (`[0°, 6°)`), `M1_lo_h2_T6` (`[6°, 17°)`),
`M1_hi_h2` (`[17°, 30°)`), `M1_h3` (`[30°, 60°)`), `S4_m1` (`[60°, 90°)`), `BIG_CW_sink`
(`[90°, ∞)`). -/
inductive M1Band
  | lo | loT6 | hi | h3 | s4 | big
  deriving DecidableEq, Repr

namespace M1Band

/-- Lower end of the band (tenth-degrees of `dm1`). -/
def dLo : M1Band → ℤ
  | lo => 0 | loT6 => 60 | hi => 170 | h3 => 300 | s4 => 600 | big => 900

/-- Node weight `W` of the band. -/
def W : M1Band → ℤ
  | lo => 0 | loT6 => -60 | hi => -170 | h3 => -300 | s4 => -600 | big => -900

/-- Base weight `W_lo` of the band (`loT6` is the `hiT` split of `lo`). -/
def Wlo : M1Band → ℤ
  | lo => 0 | loT6 => 0 | hi => -170 | h3 => -300 | s4 => -600 | big => -900

/-- `hiT` excess `Δ` of the band. -/
def Δ : M1Band → ℤ
  | loT6 => 60 | _ => 0

/-- Membership of `d = dm1` in the band. -/
def In : M1Band → ℝ → Prop
  | lo, d => 0 ≤ d ∧ d < (60 : ℝ) * ddeg
  | loT6, d => (60 : ℝ) * ddeg ≤ d ∧ d < (170 : ℝ) * ddeg
  | hi, d => (170 : ℝ) * ddeg ≤ d ∧ d < (300 : ℝ) * ddeg
  | h3, d => (300 : ℝ) * ddeg ≤ d ∧ d < (600 : ℝ) * ddeg
  | s4, d => (600 : ℝ) * ddeg ≤ d ∧ d < (900 : ℝ) * ddeg
  | big, d => (900 : ℝ) * ddeg ≤ d

theorem W_eq (b : M1Band) : b.W = b.Wlo - b.Δ := by cases b <;> rfl

theorem W_eq_neg_dLo (b : M1Band) : b.W = -b.dLo := by cases b <;> rfl

theorem Δ_nonneg (b : M1Band) : 0 ≤ b.Δ := by cases b <;> simp [Δ]

theorem W_bounds (b : M1Band) : -900 ≤ b.W ∧ b.W ≤ 600 := by cases b <;> simp [W]

/-- Every member of a band is at least its lower end. -/
theorem dLo_le {b : M1Band} {d : ℝ} (h : b.In d) : (b.dLo : ℝ) * ddeg ≤ d := by
  cases b <;> simp only [In] at h <;> simp only [dLo] <;> push_cast <;>
    first | linarith [h.1] | linarith

/-- The bands cover `[0, ∞)`. -/
theorem exists_in {d : ℝ} (hd : 0 ≤ d) : ∃ b : M1Band, b.In d := by
  rcases lt_or_ge d ((60 : ℝ) * ddeg) with h1 | h1
  · exact ⟨lo, hd, h1⟩
  rcases lt_or_ge d ((170 : ℝ) * ddeg) with h2 | h2
  · exact ⟨loT6, h1, h2⟩
  rcases lt_or_ge d ((300 : ℝ) * ddeg) with h3 | h3
  · exact ⟨hi, h2, h3⟩
  rcases lt_or_ge d ((600 : ℝ) * ddeg) with h4 | h4
  · exact ⟨M1Band.h3, h3, h4⟩
  rcases lt_or_ge d ((900 : ℝ) * ddeg) with h5 | h5
  · exact ⟨s4, h4, h5⟩
  · exact ⟨big, h5⟩

/-- The bands are pairwise disjoint. -/
theorem In.unique {b b' : M1Band} {d : ℝ} (h : b.In d) (h' : b'.In d) : b = b' := by
  have hd := ddeg_pos
  cases b <;> cases b' <;> simp only [In] at h h' <;>
    first
      | rfl
      | (exfalso; linarith [h.1, h.2, h'.1, h'.2])
      | (exfalso; linarith [h.1, h.2, h'])
      | (exfalso; linarith [h, h'.1, h'.2])

/-- **The `M1` bands partition `[0, ∞)` with no gap and no overlap.** -/
theorem exists_unique {d : ℝ} (hd : 0 ≤ d) : ∃! b : M1Band, b.In d := by
  obtain ⟨b, hb⟩ := exists_in hd
  exact ⟨b, hb, fun b' hb' => In.unique hb' hb⟩

end M1Band

/-- **Exhaustive `M1` band partition:** every `M1` edge lies in exactly one band. -/
theorem m1_band_exhaustive (h : IsM1Edge C r) : ∃! b : M1Band, b.In (m1Delta C r) :=
  M1Band.exists_unique h.m1Delta_nonneg

/-- **Band certificate:** on band `b` the node weight is `b.W` with zero slacks. -/
theorem m1_band_zoneCert (h : IsM1Edge C r) {b : M1Band} (hb : b.In (m1Delta C r)) :
    ZoneCert C r b.W 0 0 := by
  refine ZoneCert.of_turn_le ?_
  have h1 := M1Band.dLo_le hb
  rw [h.intervalTurn_eq, M1Band.W_eq_neg_dLo]
  push_cast
  linarith

/-- The pure `hiT` turn bound of band `b`: `intervalTurn C r ≤ (b.Wlo - b.Δ) * ddeg`. -/
theorem m1_band_hiT (h : IsM1Edge C r) {b : M1Band} (hb : b.In (m1Delta C r)) :
    intervalTurn C r ≤ ((b.Wlo - b.Δ : ℤ) : ℝ) * ddeg := by
  rw [← M1Band.W_eq]
  exact (m1_band_zoneCert h hb).turn_le

/-- **`T_eff` band of an `M1` band:** `(600 + dLo) * ddeg ≤ intTEff C r`, and
`intTEff C r = 600 * ddeg + m1Delta C r` exactly. -/
theorem m1_band_intTEff (h : IsM1Edge C r) {b : M1Band} (hb : b.In (m1Delta C r)) :
    intTEff C r = (600 : ℝ) * ddeg + m1Delta C r ∧
    ((600 + b.dLo : ℤ) : ℝ) * ddeg ≤ intTEff C r := by
  have e := intTEff_eq_m1Delta_ddeg h.1
  refine ⟨e, ?_⟩
  have h1 := M1Band.dLo_le hb
  rw [e]
  push_cast
  linarith

/-- `S4_m1` and `BIG_CW_sink` in `T_eff`: band `s4` is `T_eff ∈ [120°, 150°)` and band `big` is
`T_eff ≥ 150°`. -/
theorem m1_band_s4_big (h : IsM1Edge C r) :
    (M1Band.s4.In (m1Delta C r) ↔
      ((1200 : ℤ) : ℝ) * ddeg ≤ intTEff C r ∧ intTEff C r < ((1500 : ℤ) : ℝ) * ddeg) ∧
    (M1Band.big.In (m1Delta C r) ↔ ((1500 : ℤ) : ℝ) * ddeg ≤ intTEff C r) := by
  have e := intTEff_eq_m1Delta_ddeg h.1
  simp only [M1Band.In]
  rw [e]
  push_cast
  constructor <;> constructor <;> intro h' <;> first | constructor <;> linarith [h'.1, h'.2] | linarith

/-- **`M1_lo_h2_T6` via the flank-bin deduction:** a base certificate at `W_lo = 0` with slacks
and `dm1 ≥ 6°` give, for ANY bin cover of `[0, 60]`, a bin with the deducted certificate at
`W = -60`. -/
theorem m1_loT6_flankBin (h : IsM1Edge C r) {slL slR : ℝ} (hz : ZoneCert C r 0 slL slR)
    (hd : (60 : ℝ) * ddeg ≤ m1Delta C r) {L : List (ℤ × ℤ)} (hcov : RealBinsCover 60 L) :
    ∃ p ∈ L, FlankBinOK 60 p.1 p.2 slL ∧
      ZoneCert C r (-60) (max 0 (slL - (p.2 : ℝ) * ddeg))
        (max 0 (slR - ((60 - p.1 : ℤ) : ℝ) * ddeg)) := by
  have e := intTEff_eq_m1Delta_ddeg h.1
  have hhi : ((600 - 0 + 60 : ℤ) : ℝ) * ddeg ≤ intTEff C r := by
    rw [e]; push_cast; linarith
  obtain ⟨p, hp, hok, hz'⟩ := hz.flankBin hcov (by norm_num) hhi
  exact ⟨p, hp, hok, by simpa using hz'⟩

/-- **`M1_lo` class (`dm1 < 17°`, `W_lo = 0`)** with both adjacent extended edge certificates
(`-290` against a free / Law A side, `-210` against a `1τ` side). -/
theorem m1_lo_class {rL : Fin (numIntervals C)} (hr : cycNext (numIntervals_pos C) rL = r)
    (h : M1Corner C r) (hdm : m1Delta C r < (170 : ℝ) * ddeg)
    {kL kR : M1Side} {eL eR : ℝ} (hsL : M1LeftSideExt C rL kL eL)
    (hsR : M1RightSideExt C r kR eR) :
    ∃ slL slR : ℝ, ZoneCert C r 0 slL slR ∧
      (∀ sR : ℝ, eL - (kL.reserve : ℝ) * ddeg ≤ sR →
        JuncEdgeExt C rL (-kL.creditLo) sR slL) ∧
      (∀ sL : ℝ, eR - (kR.reserve : ℝ) * ddeg ≤ sL →
        JuncEdgeExt C r (-kR.creditLo) slR sL) :=
  m1_lo_juncEdges_ext hr h (le_of_lt hdm) hsL hsR

/-- **`M1_hi` class (`17° ≤ dm1 < 30°`, `W = -170`)** with both adjacent extended edge
certificates (`-140` against a free / Law A side, `-60` against a `1τ` side). -/
theorem m1_hi_class {rL : Fin (numIntervals C)} (hr : cycNext (numIntervals_pos C) rL = r)
    (h : M1Corner C r) (hb : M1Band.hi.In (m1Delta C r))
    {kL kR : M1Side} {eL eR : ℝ} (hsL : M1LeftSideExt C rL kL eL)
    (hsR : M1RightSideExt C r kR eR) :
    ∃ slL slR : ℝ, ZoneCert C r (-170) slL slR ∧
      (∀ sR : ℝ, eL - (kL.reserve : ℝ) * ddeg ≤ sR →
        JuncEdgeExt C rL (-kL.creditHi) sR slL) ∧
      (∀ sL : ℝ, eR - (kR.reserve : ℝ) * ddeg ≤ sL →
        JuncEdgeExt C r (-kR.creditHi) slR sL) :=
  m1_hi_juncEdges_ext hr h hb.1 (le_of_lt hb.2) hsL hsR

end Part1

/-! ## Part 2: structural classification of non-`M1` intervals -/

section Part2

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X} {r : Fin (numIntervals C)}

/-! ### 2.1 Defect counts and `T_eff` -/

/-- Weighted defect count of interval `r`: degree-5 interior vertices, twice the degree-6
interior vertices, and non-triangular edges. -/
noncomputable def defectSum (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : ℕ :=
  intDeg5Card C r + 2 * intDeg6Card C r + intNonTriCard C r

/-- Every defect unit costs `60°` of `T_eff`. -/
theorem intTEff_ge_defectSum (C : OuterBoundary M.X) (r : Fin (numIntervals C)) :
    ((defectSum C r : ℕ) : ℝ) * (Real.pi / 3) ≤ intTEff C r := by
  have h := intervalTurn_le_base C r
  unfold intTEff defectSum
  linarith

/-- **`two_defects_intTEff_ge_120`:** two defect units force `T_eff ≥ 120°`. -/
theorem two_defects_intTEff_ge_120 (h : 2 ≤ defectSum C r) :
    ((1200 : ℤ) : ℝ) * ddeg ≤ intTEff C r := by
  have h1 := intTEff_ge_defectSum C r
  have h2 : (2 : ℝ) ≤ ((defectSum C r : ℕ) : ℝ) := by exact_mod_cast h
  have hpi : (0 : ℝ) ≤ Real.pi / 3 := by positivity
  have h3 := mul_le_mul_of_nonneg_right h2 hpi
  have e := pi_div_three_eq_ddeg
  push_cast
  linarith

theorem intDeg6Card_pos_of_deg6 (j : Fin (intLen C r - 1))
    (h6 : (unitNbs M.X (C.poly.v (intVert C r (j.val + 1)))).card = 6) :
    1 ≤ intDeg6Card C r := by
  unfold intDeg6Card
  exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, h6⟩⟩

theorem intDeg5Card_pos_of_deg5 (j : Fin (intLen C r - 1))
    (h5 : (unitNbs M.X (C.poly.v (intVert C r (j.val + 1)))).card = 5) :
    1 ≤ intDeg5Card C r := by
  unfold intDeg5Card
  exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, h5⟩⟩

theorem intNonTriCard_pos_of_nonTri (e : Fin (intLen C r))
    (hnt : ¬ isTriEdge M.X C (intVert C r e.val)) : 1 ≤ intNonTriCard C r := by
  classical
  unfold intNonTriCard
  exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hnt⟩⟩

/-- **A degree-6 interior vertex forces `T_eff ≥ 120°`** (routes to the `S4` sink). -/
theorem deg6_intTEff_ge_120 (j : Fin (intLen C r - 1))
    (h6 : (unitNbs M.X (C.poly.v (intVert C r (j.val + 1)))).card = 6) :
    ((1200 : ℤ) : ℝ) * ddeg ≤ intTEff C r := by
  have h := intDeg6Card_pos_of_deg6 j h6
  exact two_defects_intTEff_ge_120 (by unfold defectSum; omega)

/-- A degree-5 interior vertex together with a non-triangular edge forces `T_eff ≥ 120°`. -/
theorem deg5_nonTri_intTEff_ge_120 (j : Fin (intLen C r - 1))
    (h5 : (unitNbs M.X (C.poly.v (intVert C r (j.val + 1)))).card = 5)
    (e : Fin (intLen C r)) (hnt : ¬ isTriEdge M.X C (intVert C r e.val)) :
    ((1200 : ℤ) : ℝ) * ddeg ≤ intTEff C r := by
  have h1 := intDeg5Card_pos_of_deg5 j h5
  have h2 := intNonTriCard_pos_of_nonTri e hnt
  exact two_defects_intTEff_ge_120 (by unfold defectSum; omega)

/-- **Below `120°` every interior vertex has degree `4` or `5`.** -/
theorem interior_deg_four_or_five (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (j : Fin (intLen C r - 1)) :
    (unitNbs M.X (C.poly.v (intVert C r (j.val + 1)))).card = 4 ∨
    (unitNbs M.X (C.poly.v (intVert C r (j.val + 1)))).card = 5 := by
  have h := intVert_deg_four_five_six C r j
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd (deg6_intTEff_ge_120 j h) (not_le.mpr hT)

/-- Below `120°` the structural family is neither `doubleDefect` nor `highDefect`. -/
theorem family_low_of_lt_120 {tag : FamilyTag} (hfam : IntervalNodeFamily C r tag)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg) :
    tag ≠ .doubleDefect ∧ tag ≠ .highDefect := by
  have hd := ddeg_pos
  have h := hfam.intTEff_ge
  push_cast at hT
  constructor <;> rintro rfl <;> simp only [FamilyTag.baseW] at h <;> push_cast at h <;> linarith

/-! ### 2.2 Real defects: clean concavity in `30°` units -/

open Classical in
/-- The clean interior vertices of `r`: degree `4` with both incident edges triangular. -/
noncomputable def cleanSet (C : OuterBoundary M.X) (r : Fin (numIntervals C)) :
    Finset (Fin (intLen C r - 1)) :=
  Finset.univ.filter (fun j => Deg4TriTri C r j)

lemma mem_cleanSet {j : Fin (intLen C r - 1)} : j ∈ cleanSet C r ↔ Deg4TriTri C r j := by
  classical
  unfold cleanSet
  exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩⟩

/-- **Total clean concavity** of `r`: the sum of the concavities of all clean interior
vertices. Every concavity credit of the calculus is a part of it. -/
noncomputable def cleanConc (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : ℝ :=
  ∑ j ∈ cleanSet C r, intConc C r j.val

theorem concCredit_cleanSet (C : OuterBoundary M.X) (r : Fin (numIntervals C)) :
    ConcCredit C r (cleanSet C r) (cleanConc C r) :=
  ⟨fun _ hj => mem_cleanSet.mp hj, le_refl _⟩

theorem cleanConc_nonneg (C : OuterBoundary M.X) (r : Fin (numIntervals C)) :
    0 ≤ cleanConc C r :=
  Finset.sum_nonneg fun j hj =>
    cleanAt_conc_nonneg ((deg4TriTri_iff_cleanAt j).mp (mem_cleanSet.mp hj))

/-- **Every disjoint-support concavity credit is bounded by the clean concavity.** -/
theorem concCredit_le_cleanConc {S : Finset (Fin (intLen C r - 1))} {c : ℝ}
    (h : ConcCredit C r S c) : c ≤ cleanConc C r := by
  refine le_trans h.2 ?_
  have hsub : S ⊆ cleanSet C r := fun j hj => mem_cleanSet.mpr (h.1 j hj)
  unfold cleanConc
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j hj _ =>
    cleanAt_conc_nonneg ((deg4TriTri_iff_cleanAt j).mp (mem_cleanSet.mp hj)))

/-- Every realized flank kind (`chord300`, `chord600`, `col3`, `freePair`, `oneTau`, `twoFree`)
is bounded by the clean concavity. -/
theorem flankAt_credit_le_cleanConc {k : FlankKind} {m : ℕ} (h : FlankAt C r k m)
    (hle : m + k.len ≤ intLen C r - 1) : (k.credit : ℝ) * ddeg ≤ cleanConc C r := by
  obtain ⟨S, -, hS⟩ := h.exists_concCredit hle
  exact concCredit_le_cleanConc hS

/-- **Master turn bound:** on every structural family the clean concavity comes on top of the
structural base weight. -/
theorem family_turn_le_cleanConc {tag : FamilyTag} (hfam : IntervalNodeFamily C r tag) :
    intervalTurn C r ≤ (tag.baseW : ℝ) * ddeg - cleanConc C r := by
  have h := family_turn_add_credits_le hfam (ConcCredit.empty (C := C) (r := r))
    (concCredit_cleanSet C r) (ConcCredit.empty (C := C) (r := r))
    (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
    (Finset.disjoint_empty_right _)
  linarith

theorem family_intTEff_ge_cleanConc {tag : FamilyTag} (hfam : IntervalNodeFamily C r tag) :
    ((600 - tag.baseW : ℤ) : ℝ) * ddeg + cleanConc C r ≤ intTEff C r := by
  have h := family_turn_le_cleanConc hfam
  have e := pi_div_three_eq_ddeg
  unfold intTEff
  push_cast
  linarith

private lemma three_hundred_ddeg_pos : (0 : ℝ) < (300 : ℝ) * ddeg :=
  mul_pos (by norm_num) ddeg_pos

/-- **Real defect count** of `r`: the number of full `30°` units in the clean concavity. Any
family of pairwise-disjoint credits worth `h` units of `30°` forces `h ≤ hReal C r`
(`le_hReal_of_concCredit`). -/
noncomputable def hReal (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : ℕ :=
  ⌊cleanConc C r / ((300 : ℝ) * ddeg)⌋₊

theorem le_hReal_iff (h : ℕ) :
    h ≤ hReal C r ↔ (h : ℝ) * ((300 : ℝ) * ddeg) ≤ cleanConc C r := by
  unfold hReal
  rw [Nat.le_floor_iff (div_nonneg (cleanConc_nonneg C r) three_hundred_ddeg_pos.le),
    le_div_iff₀ three_hundred_ddeg_pos]

theorem hReal_mul_le (C : OuterBoundary M.X) (r : Fin (numIntervals C)) :
    ((hReal C r : ℕ) : ℝ) * ((300 : ℝ) * ddeg) ≤ cleanConc C r :=
  (le_hReal_iff (hReal C r)).mp (le_refl _)

theorem cleanConc_lt_hReal_succ (C : OuterBoundary M.X) (r : Fin (numIntervals C)) :
    cleanConc C r < (((hReal C r : ℕ) : ℝ) + 1) * ((300 : ℝ) * ddeg) := by
  have h := Nat.lt_floor_add_one (cleanConc C r / ((300 : ℝ) * ddeg))
  exact (div_lt_iff₀ three_hundred_ddeg_pos).mp h

/-- A concavity credit worth `h` units of `30°` gives `h` real defects. -/
theorem le_hReal_of_concCredit {S : Finset (Fin (intLen C r - 1))} {h : ℕ}
    (hc : ConcCredit C r S ((h : ℝ) * ((300 : ℝ) * ddeg))) : h ≤ hReal C r :=
  (le_hReal_iff h).mpr (concCredit_le_cleanConc hc)

/-- **`h` real defects cost `30° · h` of `T_eff` on top of the structural base.** -/
theorem family_intTEff_ge_hReal {tag : FamilyTag} (hfam : IntervalNodeFamily C r tag) {h : ℕ}
    (hh : h ≤ hReal C r) :
    ((600 - tag.baseW + 300 * (h : ℤ) : ℤ) : ℝ) * ddeg ≤ intTEff C r := by
  have h1 := family_intTEff_ge_cleanConc hfam
  have h2 := (le_hReal_iff h).mp hh
  push_cast at h1 ⊢
  linarith

/-- The zone certificate of `h` real defects: weight `tag.baseW - 300 * h`. -/
theorem family_zoneCert_hReal {tag : FamilyTag} (hfam : IntervalNodeFamily C r tag) {h : ℕ}
    (hh : h ≤ hReal C r) : ZoneCert C r (tag.baseW - 300 * (h : ℤ)) 0 0 :=
  ZoneCert.of_intTEff_ge (600 - tag.baseW + 300 * (h : ℤ)) (by omega)
    (family_intTEff_ge_hReal hfam hh)

/-! ### 2.3 Clean strips -/

/-- **On a clean strip the clean concavity is exactly `T_eff`.** -/
theorem cleanStrip_cleanConc_eq (hfam : IntervalNodeFamily C r .cleanStrip) :
    cleanConc C r = intTEff C r := by
  cases hfam with
  | cleanStrip hlen hdeg4 htri =>
    have hset : cleanSet C r = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr
        (fun j => mem_cleanSet.mpr (deg4TriTri_of_clean hdeg4 htri j))
    rw [cleanStrip_intTEff_eq hlen htri]
    unfold cleanConc
    rw [hset]
    rfl

/-- On a clean strip, `h` real defects are exactly `T_eff ≥ 30° · h`. -/
theorem cleanStrip_le_hReal_iff (hfam : IntervalNodeFamily C r .cleanStrip) (h : ℕ) :
    h ≤ hReal C r ↔ ((300 * (h : ℤ) : ℤ) : ℝ) * ddeg ≤ intTEff C r := by
  rw [le_hReal_iff, cleanStrip_cleanConc_eq hfam]
  push_cast
  constructor <;> intro h' <;> linarith

/-- **Clean strip, classification by the real defect count** (`clean_h0`, `clean_h1`, `ch2`,
`S3_hi` clean branch, and `h ≥ 4` routing to the `S4` sink): the exact `T_eff` band and the node
certificate of each class. -/
theorem cleanStrip_hReal_cases (hfam : IntervalNodeFamily C r .cleanStrip) :
    (hReal C r = 0 ∧ intTEff C r < ((300 : ℤ) : ℝ) * ddeg ∧ ZoneCert C r 600 0 0) ∨
    (hReal C r = 1 ∧ ((300 : ℤ) : ℝ) * ddeg ≤ intTEff C r ∧
      intTEff C r < ((600 : ℤ) : ℝ) * ddeg ∧ ZoneCert C r 300 0 0) ∨
    (hReal C r = 2 ∧ ((600 : ℤ) : ℝ) * ddeg ≤ intTEff C r ∧
      intTEff C r < ((900 : ℤ) : ℝ) * ddeg ∧ ZoneCert C r 0 0 0) ∨
    (hReal C r = 3 ∧ ((900 : ℤ) : ℝ) * ddeg ≤ intTEff C r ∧
      intTEff C r < ((1200 : ℤ) : ℝ) * ddeg ∧ ZoneCert C r (-300) 0 0) ∨
    (4 ≤ hReal C r ∧ ((1200 : ℤ) : ℝ) * ddeg ≤ intTEff C r ∧ ZoneCert C r (-600) 0 0) := by
  have hle := hReal_mul_le C r
  have hlt := cleanConc_lt_hReal_succ C r
  rw [cleanStrip_cleanConc_eq hfam] at hle hlt
  have hd := ddeg_pos
  obtain ⟨h, hh⟩ : ∃ h, hReal C r = h := ⟨_, rfl⟩
  rw [hh] at hle hlt
  have hcases : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ 4 ≤ h := by omega
  rcases hcases with rfl | rfl | rfl | rfl | h4
  · push_cast at hle hlt
    have hT : intTEff C r < ((300 : ℤ) : ℝ) * ddeg := by push_cast; linarith
    exact Or.inl ⟨hh, hT, ZoneCert.of_turn_le (triD1_turn_le_600 C r)⟩
  · push_cast at hle hlt
    have h1 : ((300 : ℤ) : ℝ) * ddeg ≤ intTEff C r := by push_cast; linarith
    have h2 : intTEff C r < ((600 : ℤ) : ℝ) * ddeg := by push_cast; linarith
    exact Or.inr (Or.inl ⟨hh, h1, h2, ZoneCert.of_intTEff_ge 300 (by norm_num) h1⟩)
  · push_cast at hle hlt
    have h1 : ((600 : ℤ) : ℝ) * ddeg ≤ intTEff C r := by push_cast; linarith
    have h2 : intTEff C r < ((900 : ℤ) : ℝ) * ddeg := by push_cast; linarith
    exact Or.inr (Or.inr (Or.inl ⟨hh, h1, h2, ZoneCert.of_intTEff_ge 600 (by norm_num) h1⟩))
  · push_cast at hle hlt
    have h1 : ((900 : ℤ) : ℝ) * ddeg ≤ intTEff C r := by push_cast; linarith
    have h2 : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg := by push_cast; linarith
    exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨hh, h1, h2, ZoneCert.of_intTEff_ge 900 (by norm_num) h1⟩)))
  · have h4' : (4 : ℝ) ≤ ((h : ℕ) : ℝ) := by exact_mod_cast h4
    have hm := mul_le_mul_of_nonneg_right h4' three_hundred_ddeg_pos.le
    have h1 : ((1200 : ℤ) : ℝ) * ddeg ≤ intTEff C r := by push_cast; linarith
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, h1, s4_sink h1⟩)))

/-! ### 2.4 Single interior defect -/

/-- **Single-defect families (`baseW = 0`: `A5`, `m5e`, `m5i`, `E5_5`, `Ant`, `mnte`, `mnti`,
`Ent_5`, `E5_nt`), classification by the side defect count:** `h_side = 0` (`W = 0`,
`T_eff ≥ 60°`), `h_side = 1` (`W = -300`, `T_eff ≥ 90°`: the `S3_hi` / `_h3` branch),
`h_side ≥ 2` (`T_eff ≥ 120°`: the `S4` sink). -/
theorem singleDefect_hReal_cases {tag : FamilyTag} (hfam : IntervalNodeFamily C r tag)
    (hW : tag.baseW = 0) :
    (hReal C r = 0 ∧ ((600 : ℤ) : ℝ) * ddeg ≤ intTEff C r ∧ ZoneCert C r 0 0 0) ∨
    (hReal C r = 1 ∧ ((900 : ℤ) : ℝ) * ddeg ≤ intTEff C r ∧ ZoneCert C r (-300) 0 0) ∨
    (2 ≤ hReal C r ∧ ((1200 : ℤ) : ℝ) * ddeg ≤ intTEff C r ∧ ZoneCert C r (-600) 0 0) := by
  have key : ∀ h : ℕ, h ≤ hReal C r →
      ((600 + 300 * (h : ℤ) : ℤ) : ℝ) * ddeg ≤ intTEff C r := by
    intro h hh
    have h1 := family_intTEff_ge_hReal hfam hh
    rw [hW] at h1
    push_cast at h1 ⊢
    linarith
  have hcases : hReal C r = 0 ∨ hReal C r = 1 ∨ 2 ≤ hReal C r := by omega
  rcases hcases with h0 | h1 | h2
  · have hT : ((600 : ℤ) : ℝ) * ddeg ≤ intTEff C r := by
      have := key 0 (Nat.zero_le _)
      push_cast at this ⊢
      linarith
    exact Or.inl ⟨h0, hT, ZoneCert.of_intTEff_ge 600 (by norm_num) hT⟩
  · have hT : ((900 : ℤ) : ℝ) * ddeg ≤ intTEff C r := by
      have := key 1 (by omega)
      push_cast at this ⊢
      linarith
    exact Or.inr (Or.inl ⟨h1, hT, ZoneCert.of_intTEff_ge 900 (by norm_num) hT⟩)
  · have hT : ((1200 : ℤ) : ℝ) * ddeg ≤ intTEff C r := by
      have := key 2 h2
      push_cast at this ⊢
      linarith
    exact Or.inr (Or.inr ⟨h2, hT, s4_sink hT⟩)

/-! ### 2.5 The exhaustive structural case split -/

/-- **Exhaustive structural classification of an interval.** Every interval `r` is
1. an `M1` edge, or
2. `D = 1` triangular (`c1_h0`: `W = 600`, both anchors truthful), or
3. a clean strip (`D ≥ 2`, all interior vertices of degree `4`, all edges triangular), or
4. an interval with a single interior defect (one degree-5 vertex or one non-triangular edge;
   `defectSum = 1`, structural weight `0`), or
5. an interval with `≥ 2` defect units, hence `T_eff ≥ 120°` (`W = -600`: `S4` sink or
   `BIG_CW_sink`). -/
theorem structural_cases (C : OuterBoundary M.X) (r : Fin (numIntervals C)) :
    IsM1Edge C r ∨
    (IntervalNodeFamily C r .triD1 ∧ ZoneCert C r 600 0 0 ∧
      LeftAnchorOK C r ∧ RightAnchorOK C r) ∨
    IntervalNodeFamily C r .cleanStrip ∨
    (∃ tag : FamilyTag, IntervalNodeFamily C r tag ∧ tag.baseW = 0 ∧ tag ≠ .m1Edge ∧
      defectSum C r = 1 ∧ ZoneCert C r 0 0 0) ∨
    (2 ≤ defectSum C r ∧ ((1200 : ℤ) : ℝ) * ddeg ≤ intTEff C r ∧ ZoneCert C r (-600) 0 0) := by
  have single : ∀ {t : FamilyTag}, IntervalNodeFamily C r t → t.baseW = 0 → t ≠ .m1Edge →
      defectSum C r = 1 →
      IsM1Edge C r ∨
      (IntervalNodeFamily C r .triD1 ∧ ZoneCert C r 600 0 0 ∧
        LeftAnchorOK C r ∧ RightAnchorOK C r) ∨
      IntervalNodeFamily C r .cleanStrip ∨
      (∃ tag : FamilyTag, IntervalNodeFamily C r tag ∧ tag.baseW = 0 ∧ tag ≠ .m1Edge ∧
        defectSum C r = 1 ∧ ZoneCert C r 0 0 0) ∨
      (2 ≤ defectSum C r ∧ ((1200 : ℤ) : ℝ) * ddeg ≤ intTEff C r ∧
        ZoneCert C r (-600) 0 0) := by
    intro t hf hW hne hsum
    have hz : ZoneCert C r 0 0 0 := by
      have h := ZoneCert.of_family hf
      rwa [hW] at h
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t, hf, hW, hne, hsum, hz⟩)))
  have multi : 2 ≤ defectSum C r →
      IsM1Edge C r ∨
      (IntervalNodeFamily C r .triD1 ∧ ZoneCert C r 600 0 0 ∧
        LeftAnchorOK C r ∧ RightAnchorOK C r) ∨
      IntervalNodeFamily C r .cleanStrip ∨
      (∃ tag : FamilyTag, IntervalNodeFamily C r tag ∧ tag.baseW = 0 ∧ tag ≠ .m1Edge ∧
        defectSum C r = 1 ∧ ZoneCert C r 0 0 0) ∨
      (2 ≤ defectSum C r ∧ ((1200 : ℤ) : ℝ) * ddeg ≤ intTEff C r ∧
        ZoneCert C r (-600) 0 0) := by
    intro h2
    have hT := two_defects_intTEff_ge_120 h2
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, hT, s4_sink hT⟩)))
  obtain ⟨tag, hfam⟩ := classify_interval_family C r
  cases hfam with
  | triD1 hlen htri =>
    exact Or.inr (Or.inl ⟨.triD1 hlen htri, ZoneCert.of_turn_le (triD1_turn_le_600 C r),
      triD1_anchors (.triD1 hlen htri)⟩)
  | m1Edge hlen hnt => exact Or.inl ⟨hlen, hnt⟩
  | cleanStrip hlen hdeg4 htri => exact Or.inr (Or.inr (Or.inl (.cleanStrip hlen hdeg4 htri)))
  | E5_5 hlen c hc h5 htri =>
    exact single (.E5_5 hlen c hc h5 htri) rfl (by intro h; cases h)
      (defectSum_singleDeg5 h5 htri)
  | A5 hlen c hc h5 htri =>
    exact single (.A5 hlen c hc h5 htri) rfl (by intro h; cases h)
      (defectSum_singleDeg5 h5 htri)
  | m5e hlen c hc h5 htri =>
    exact single (.m5e hlen c hc h5 htri) rfl (by intro h; cases h)
      (defectSum_singleDeg5 h5 htri)
  | m5i hlen c hc0 hc1 h5 htri =>
    exact single (.m5i hlen c hc0 hc1 h5 htri) rfl (by intro h; cases h)
      (defectSum_singleDeg5 h5 htri)
  | Ent_5 hlen e he hdeg4 hnt =>
    exact single (.Ent_5 hlen e he hdeg4 hnt) rfl (by intro h; cases h)
      (defectSum_singleNonTri hdeg4 hnt)
  | E5_nt hlen e he hdeg4 hnt =>
    exact single (.E5_nt hlen e he hdeg4 hnt) rfl (by intro h; cases h)
      (defectSum_singleNonTri hdeg4 hnt)
  | Ant hlen e he hdeg4 hnt =>
    exact single (.Ant hlen e he hdeg4 hnt) rfl (by intro h; cases h)
      (defectSum_singleNonTri hdeg4 hnt)
  | mnte hlen e he hdeg4 hnt =>
    exact single (.mnte hlen e he hdeg4 hnt) rfl (by intro h; cases h)
      (defectSum_singleNonTri hdeg4 hnt)
  | mnti hlen e he0 he1 hdeg4 hnt =>
    exact single (.mnti hlen e he0 he1 hdeg4 hnt) rfl (by intro h; cases h)
      (defectSum_singleNonTri hdeg4 hnt)
  | doubleDefect hlen hsum => exact multi (by unfold defectSum; omega)
  | highDefect hlen hsum => exact multi (by unfold defectSum; omega)

/-- **Trichotomy below `150°` for non-`M1` intervals:** with `T_eff < 150°` and no `M1` edge,
the interval is `D = 1` triangular, a clean strip, a single-defect interval, or a multi-defect
interval in the `S4` band `[120°, 150°)`. -/
theorem nonM1_lt_150_cases (hm : ¬ IsM1Edge C r)
    (hT : intTEff C r < ((1500 : ℤ) : ℝ) * ddeg) :
    (IntervalNodeFamily C r .triD1 ∧ ZoneCert C r 600 0 0 ∧
      LeftAnchorOK C r ∧ RightAnchorOK C r) ∨
    IntervalNodeFamily C r .cleanStrip ∨
    (∃ tag : FamilyTag, IntervalNodeFamily C r tag ∧ tag.baseW = 0 ∧ tag ≠ .m1Edge ∧
      defectSum C r = 1 ∧ ZoneCert C r 0 0 0) ∨
    (2 ≤ defectSum C r ∧ ((1200 : ℤ) : ℝ) * ddeg ≤ intTEff C r ∧
      intTEff C r < ((1500 : ℤ) : ℝ) * ddeg ∧ ZoneCert C r (-600) 0 0) := by
  rcases structural_cases C r with h | h | h | h | ⟨h1, h2, h3⟩
  · exact absurd h hm
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, hT, h3⟩))

/-! ### 2.6 The `mid5` corner -/

/-- **A degree-5 vertex with two triangular edges has a fifth neighbor**: a unit neighbor other
than its two boundary neighbors and its two apexes. -/
theorem exists_mid5Corner {c : ℕ} (hc : 1 ≤ c)
    (hdeg5 : (unitNbs M.X (ivP C r c)).card = 5)
    (htriL : isTriEdge M.X C (intVert C r (c - 1))) (htriR : isTriEdge M.X C (intVert C r c)) :
    ∃ u5 : Plane, Mid5Corner C r c u5 := by
  classical
  obtain ⟨u, hu, hnot⟩ : ∃ u ∈ unitNbs M.X (ivP C r c),
      u ∉ ({ivP C r (c - 1), ivP C r (c + 1), ivQ C r (c - 1), ivQ C r c} : Finset Plane) := by
    by_contra hall
    have hsub : unitNbs M.X (ivP C r c) ⊆
        ({ivP C r (c - 1), ivP C r (c + 1), ivQ C r (c - 1), ivQ C r c} : Finset Plane) := by
      intro x hx
      by_contra hx'
      exact hall ⟨x, hx, hx'⟩
    have h2 := Finset.card_le_card hsub
    have h3 := Finset.card_le_four (a := ivP C r (c - 1)) (b := ivP C r (c + 1))
      (c := ivQ C r (c - 1)) (d := ivQ C r c)
    omega
  refine ⟨u, hc, htriL, htriR, hu, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; apply hnot; rw [h]; simp)

/-- **The corner of an `m5i` interval:** the degree-5 vertex `p_c` (`2 ≤ c ≤ D - 2`) with a
fifth neighbor; both end edges of the interval are triangular. -/
theorem m5i_exists_corner (hfam : IntervalNodeFamily C r .m5i) :
    ∃ (c : ℕ) (u5 : Plane), 2 ≤ c ∧ c + 2 ≤ intLen C r ∧ Mid5Corner C r c u5 ∧
      (unitNbs M.X (ivP C r c)).card = 5 ∧
      isTriEdge M.X C (deg3Idx C r) ∧
      isTriEdge M.X C (C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) r))) := by
  have hf := hfam.flags_of (m := false) (a := true) (c := true) rfl
  cases hfam with
  | m5i hlen c hc0 hc1 h5 htri =>
    have hcl := c.isLt
    obtain ⟨u5, hu5⟩ := exists_mid5Corner (C := C) (r := r) (c := c.val + 1) (by omega) h5.1
      (htri.tri (by omega)) (htri.tri (by omega))
    exact ⟨c.val + 1, u5, by omega, by omega, hu5, h5.1, hf.ht0.mp rfl, hf.htL.mp rfl⟩

/-- **Tautological flank split (`FLANK-SPLIT #1`):** a base certificate, a `hiT` excess `Δ ≥ 0`
and the half bins `[0, Δ/2]`, `[Δ/2, Δ]` give a deducted certificate at `W - Δ`. -/
theorem zoneCert_flankBin_halves {W Δ : ℤ} {slL slR : ℝ} (hz : ZoneCert C r W slL slR)
    (hΔ : 0 ≤ Δ) (hhi : ((600 - W + Δ : ℤ) : ℝ) * ddeg ≤ intTEff C r) :
    ∃ p ∈ [((0 : ℤ), Δ / 2), (Δ / 2, Δ)], FlankBinOK Δ p.1 p.2 slL ∧
      ZoneCert C r (W - Δ) (max 0 (slL - (p.2 : ℝ) * ddeg))
        (max 0 (slR - ((Δ - p.1 : ℤ) : ℝ) * ddeg)) :=
  hz.flankBin (realBinsCover_halves hΔ) hΔ hhi

/-- **`_T75` band of a `W = 0` node** (`T_eff ≥ 75°`, `W = -150`, bins `[0, 75]`, `[75, 150]`). -/
theorem m5i_T75_split {slL slR : ℝ} (hz : ZoneCert C r 0 slL slR)
    (hT : ((750 : ℤ) : ℝ) * ddeg ≤ intTEff C r) :
    ∃ p ∈ [((0 : ℤ), (75 : ℤ)), (75, 150)], FlankBinOK 150 p.1 p.2 slL ∧
      ZoneCert C r (-150) (max 0 (slL - (p.2 : ℝ) * ddeg))
        (max 0 (slR - ((150 - p.1 : ℤ) : ℝ) * ddeg)) := by
  have hcov : RealBinsCover 150 [((0 : ℤ), (75 : ℤ)), (75, 150)] :=
    realBinsCover_two (by norm_num) (by norm_num)
  obtain ⟨p, hp, hok, hz'⟩ := hz.flankBin hcov (by norm_num) (by simpa using hT)
  exact ⟨p, hp, hok, by simpa using hz'⟩

/-- **`_T90` band of a `W = 0` node** (`T_eff ≥ 90°`, `W = -300`, bins `[0, 150]`,
`[150, 300]`). -/
theorem m5i_T90_split {slL slR : ℝ} (hz : ZoneCert C r 0 slL slR)
    (hT : ((900 : ℤ) : ℝ) * ddeg ≤ intTEff C r) :
    ∃ p ∈ [((0 : ℤ), (150 : ℤ)), (150, 300)], FlankBinOK 300 p.1 p.2 slL ∧
      ZoneCert C r (-300) (max 0 (slL - (p.2 : ℝ) * ddeg))
        (max 0 (slR - ((300 - p.1 : ℤ) : ℝ) * ddeg)) := by
  have hcov : RealBinsCover 300 [((0 : ℤ), (150 : ℤ)), (150, 300)] :=
    realBinsCover_two (by norm_num) (by norm_num)
  obtain ⟨p, hp, hok, hz'⟩ := hz.flankBin hcov (by norm_num) (by simpa using hT)
  exact ⟨p, hp, hok, by simpa using hz'⟩

/-! ### 2.7 `midnt` only-`33` (`mnti`, `W = -259`) -/

/-- **`mnti` only-`33` node (`W = -259`):** an interior non-triangular edge whose two end
vertices carry concavity `≥ π/3 + 25.9°` (the certified only-`33` bound), routed through
`OuterM1Credits.midnt_only33_turn_le_neg259` with empty flank credits. -/
theorem mnti_only33_zoneCert {m : ℕ}
    (htri_L : isTriEdge M.X C (deg3Idx C r))
    (htri_R : isTriEdge M.X C (C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) r))))
    (hm : m + 2 ≤ intLen C r - 1)
    (hconc : Real.pi / 3 + (259 : ℝ) * ddeg ≤ intConc C r m + intConc C r (m + 1)) :
    ZoneCert C r (-259) 0 0 := by
  have h := midnt_only33_turn_le_neg259 htri_L htri_R hm (ConcCredit.empty (C := C) (r := r))
    (ConcCredit.empty (C := C) (r := r)) (Finset.disjoint_empty_left _) (by simp) (by simp) hconc
  exact ZoneCert.of_turn_le (by linarith)

end Part2

/-! ## Part 3: Abstract flanks, the class record and the master `OuterAssignment` builder -/

section Part3

/-- **Abstract flank tag** of one side of an interval (node-ID independent):
* `none`: no usable flank (no credit, `em`-neutral);
* `plain`: a flank extreme (`R_free` / `L_free` or a Law A flank) with its full slack exposed;
* `tau ρ`: a flank extreme with an inner half-credit (`1τ` / `12τ`) of which the node keeps the
  reserve `ρ` tenth-degrees. -/
inductive FlankTag
  | none
  | plain
  | tau (ρ : ℤ)

/-- **Junction credit** (tenth-degrees) of an unmerged junction with right flank tag `tR` (of
`r`) and left flank tag `tL` (of `cycNext r`): `-335` for two plain flanks, `ρ - 600` for a
plain flank against a `tau ρ` flank, `0` otherwise. -/
def juncW : FlankTag → FlankTag → ℤ
  | .plain, .plain => -335
  | .plain, .tau ρ => ρ - 600
  | .tau ρ, .plain => ρ - 600
  | _, _ => 0

theorem juncW_plain_plain : juncW .plain .plain = -335 := rfl
theorem juncW_plain_tau (ρ : ℤ) : juncW .plain (.tau ρ) = ρ - 600 := rfl
theorem juncW_tau_plain (ρ : ℤ) : juncW (.tau ρ) .plain = ρ - 600 := rfl
theorem juncW_tau_tau (ρ ρ' : ℤ) : juncW (.tau ρ) (.tau ρ') = 0 := rfl
theorem juncW_none_left (t : FlankTag) : juncW .none t = 0 := by cases t <;> rfl
theorem juncW_none_right (t : FlankTag) : juncW t .none = 0 := by cases t <;> rfl

/-- The certified `1τ` / `2τ` junction credits: `-265` (`ρ = 335`), `-264` (`ρ = 336`), `-277`
(`ρ = 323`). -/
theorem juncW_tau_values :
    juncW .plain (.tau 335) = -265 ∧ juncW (.tau 335) .plain = -265 ∧
    juncW .plain (.tau 336) = -264 ∧ juncW (.tau 336) .plain = -264 ∧
    juncW .plain (.tau 323) = -277 ∧ juncW (.tau 323) .plain = -277 := by
  simp only [juncW]
  norm_num

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X} {r : Fin (numIntervals C)}

/-- **Realization of a right flank tag** of `r` against the exposed right slack `s`, with
upper-neighbor set `U` of the last inner apex. -/
def RFlankOK (C : OuterBoundary M.X) (r : Fin (numIntervals C)) :
    FlankTag → ℝ → Finset Plane → Prop
  | .none, _, _ => True
  | .plain, s, U => ∃ (n : ℕ) (A : ℝ), RExtAt C r n A U ∧ A + intConc C r (n + 1) ≤ s
  | .tau ρ, s, U => ∃ (n : ℕ) (A inner : ℝ), RExtAt C r n A U ∧
      Real.pi / 6 ≤ inner + A / 2 ∧ inner + A + intConc C r (n + 1) - (ρ : ℝ) * ddeg ≤ s

/-- **Realization of a left flank tag** of `r` against the exposed left slack `s`, with
upper-neighbor set `V` of the first inner apex. -/
def LFlankOK (C : OuterBoundary M.X) (r : Fin (numIntervals C)) :
    FlankTag → ℝ → Finset Plane → Prop
  | .none, _, _ => True
  | .plain, s, V => ∃ B : ℝ, LExtAt C r B V ∧ intConc C r 0 + B ≤ s
  | .tau ρ, s, V => ∃ B inner : ℝ, LExtAt C r B V ∧
      Real.pi / 6 ≤ B / 2 + inner ∧ intConc C r 0 + B + inner - (ρ : ℝ) * ddeg ≤ s

theorem rFlankOK_none (s : ℝ) (U : Finset Plane) : RFlankOK C r .none s U := trivial

theorem lFlankOK_none (s : ℝ) (V : Finset Plane) : LFlankOK C r .none s V := trivial

/-- `R_free` realizes a plain right flank. -/
theorem rFlankOK_of_rFree {n : ℕ} {s : ℝ} (h : RFreeAt C r n)
    (hs : intConc C r n + intConc C r (n + 1) ≤ s) :
    RFlankOK C r .plain s (apexUpper C r n) :=
  ⟨n, intConc C r n, rFreeAt_rExt h, hs⟩

/-- A right Law A flank realizes a plain right flank. -/
theorem rFlankOK_of_lawA {n : ℕ} {u5 : Plane} {s : ℝ} (h : Mid5LawAR C r n u5)
    (hs : mid5GapR C r (n + 1) u5 + intConc C r (n + 1) ≤ s) :
    RFlankOK C r .plain s ((apexUpper C r n).erase u5) :=
  ⟨n, mid5GapR C r (n + 1) u5, h.rExt, hs⟩

/-- A right `12τ` flank (in particular `R_1tau`) realizes a `tau ρ` right flank. -/
theorem rFlankOK_of_twoTau {k : ℕ} {ρ : ℤ} {s : ℝ} (h : H3OneTwoTauR C r k)
    (hs : intConc C r k + intConc C r (k + 1) + intConc C r (k + 2) + intConc C r (k + 3) -
      (ρ : ℝ) * ddeg ≤ s) :
    RFlankOK C r (.tau ρ) s (apexUpper C r (k + 2)) := by
  refine ⟨k + 2, intConc C r (k + 2), intConc C r k + intConc C r (k + 1),
    rFreeAt_rExt h.1, h.inner_half, ?_⟩
  have e : intConc C r (k + 2 + 1) = intConc C r (k + 3) := rfl
  rw [e]
  linarith

/-- `R_1tau` realizes a `tau ρ` right flank. -/
theorem rFlankOK_of_oneTau {k : ℕ} {ρ : ℤ} {s : ℝ} (h : R1TauAt C r k)
    (hs : intConc C r k + intConc C r (k + 1) + intConc C r (k + 2) + intConc C r (k + 3) -
      (ρ : ℝ) * ddeg ≤ s) :
    RFlankOK C r (.tau ρ) s (apexUpper C r (k + 2)) :=
  rFlankOK_of_twoTau (R1TauAt.h3OneTwoTauR h) hs

/-- `L_free` realizes a plain left flank. -/
theorem lFlankOK_of_lFree {s : ℝ} (h : LFreeAt C r)
    (hs : intConc C r 0 + intConc C r 1 ≤ s) :
    LFlankOK C r .plain s (apexUpper C r 0) :=
  ⟨intConc C r 1, lFreeAt_lExt h, hs⟩

/-- A left Law A flank realizes a plain left flank. -/
theorem lFlankOK_of_lawA {u5 : Plane} {s : ℝ} (h : Mid5LawAL C r u5)
    (hs : intConc C r 0 + mid5GapL C r 2 u5 ≤ s) :
    LFlankOK C r .plain s ((apexUpper C r 0).erase u5) :=
  ⟨mid5GapL C r 2 u5, h.lExt, hs⟩

/-- A left `12τ` flank (in particular `L_1tau`) realizes a `tau ρ` left flank. -/
theorem lFlankOK_of_twoTau {ρ : ℤ} {s : ℝ} (h : H3OneTwoTauL C r)
    (hs : intConc C r 0 + intConc C r 1 + intConc C r 2 + intConc C r 3 -
      (ρ : ℝ) * ddeg ≤ s) :
    LFlankOK C r (.tau ρ) s (apexUpper C r 0) :=
  ⟨intConc C r 1, intConc C r 2 + intConc C r 3, lFreeAt_lExt h.1, h.inner_half, by linarith⟩

/-- `L_1tau` realizes a `tau ρ` left flank. -/
theorem lFlankOK_of_oneTau {ρ : ℤ} {s : ℝ} (h : L1TauAt C r)
    (hs : intConc C r 0 + intConc C r 1 + intConc C r 2 + intConc C r 3 -
      (ρ : ℝ) * ddeg ≤ s) :
    LFlankOK C r (.tau ρ) s (apexUpper C r 0) :=
  lFlankOK_of_twoTau (L1TauAt.h3OneTwoTauL h) hs

/-- **`mid5`, `L4 = R4 = 1` (`D = 4`): the Law A node with both flank realizations.** -/
theorem mid5_one_one_class {u5 : Plane} (hlen : intLen C r = 4)
    (hL : Mid5LawAL C r u5) (hR : Mid5LawAR C r 1 u5)
    (htriF : isTriEdge M.X C (deg3Idx C r))
    (htriLast : isTriEdge M.X C (C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) r)))) :
    ZoneCert C r 0 (intConc C r 0 + mid5GapL C r 2 u5) (mid5GapR C r 2 u5 + intConc C r 2) ∧
    LFlankOK C r .plain (intConc C r 0 + mid5GapL C r 2 u5) ((apexUpper C r 0).erase u5) ∧
    RFlankOK C r .plain (mid5GapR C r 2 u5 + intConc C r 2) ((apexUpper C r 1).erase u5) :=
  ⟨mid5_zoneCert_one_one hlen hL.corner htriF htriLast, lFlankOK_of_lawA hL (le_refl _),
    rFlankOK_of_lawA hR (le_refl _)⟩

/-- **The junction certificate of two realized flank tags.** If the two flanks are both usable
they must be unmerged (`Disjoint U V`); the credit is `juncW tR tL`. -/
theorem juncEdgeExt_of_flanks {tR tL : FlankTag} {sR sL : ℝ} {U V : Finset Plane}
    (hR : RFlankOK C r tR sR U) (hL : LFlankOK C (cycNext (numIntervals_pos C) r) tL sL V)
    (hd : tR ≠ .none → tL ≠ .none → Disjoint U V) (hR0 : 0 ≤ sR) (hL0 : 0 ≤ sL) :
    JuncEdgeExt C r (juncW tR tL) sR sL := by
  cases tR with
  | none =>
    rw [juncW_none_left]
    exact JuncEdgeExt.base (JuncEdge.zero hR0 hL0)
  | plain =>
    cases tL with
    | none => exact JuncEdgeExt.base (JuncEdge.zero hR0 hL0)
    | plain =>
      obtain ⟨n, A, hRe, hsR⟩ := hR
      obtain ⟨B, hLe, hsL⟩ := hL
      exact JuncEdgeExt.extExt hRe hLe (hd (by intro h; cases h) (by intro h; cases h)) hsR hsL
    | tau ρ =>
      obtain ⟨n, A, hRe, hsR⟩ := hR
      obtain ⟨B, inner, hLe, hin, hsL⟩ := hL
      refine JuncEdgeExt.extTau (ρ := (ρ : ℝ) * ddeg) hRe hLe
        (hd (by intro h; cases h) (by intro h; cases h)) hin hsR hsL ?_
      rw [juncW_plain_tau, pi_div_three_eq_ddeg]
      push_cast
      linarith
  | tau ρ =>
    cases tL with
    | none => exact JuncEdgeExt.base (JuncEdge.zero hR0 hL0)
    | plain =>
      obtain ⟨n, A, inner, hRe, hin, hsR⟩ := hR
      obtain ⟨B, hLe, hsL⟩ := hL
      refine JuncEdgeExt.tauExt (ρ := (ρ : ℝ) * ddeg) hRe hLe
        (hd (by intro h; cases h) (by intro h; cases h)) hin hsR hsL ?_
      rw [juncW_tau_plain, pi_div_three_eq_ddeg]
      push_cast
      linarith
    | tau ρ' => exact JuncEdgeExt.base (JuncEdge.zero hR0 hL0)

/-! ### 3.2 The class record -/

/-- **Structural class record of one interval**: the certificate node id, base weight `W_lo`,
`hiT` excess `Δ` with its real bins, the flank tags with exposed slacks and upper-neighbor sets,
the `M1` / sink bits, the anchor values and the node geometry. The node weight is
`W_lo - Δ`. -/
structure IntervalClass where
  nodeId : ℕ
  W_lo : ℤ
  Δ : ℤ
  bins : List (ℤ × ℤ)
  flL : FlankTag
  flR : FlankTag
  slL : ℝ
  slR : ℝ
  UL : Finset Plane
  UR : Finset Plane
  isM1 : Bool
  isSink : Bool
  leftAnc : ℕ
  rightAnc : ℕ
  geom : GeomBlockSpec

/-- Node weight of a class: `W_lo - Δ`. -/
def IntervalClass.W (cls : IntervalClass) : ℤ := cls.W_lo - cls.Δ

/-- **Soundness of a class record on interval `r`.** -/
structure ClassOK (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (cls : IntervalClass) :
    Prop where
  hzone : ZoneCert C r cls.W_lo cls.slL cls.slR
  hΔ : 0 ≤ cls.Δ
  hcov : RealBinsCover cls.Δ cls.bins
  hhiT : intervalTurn C r ≤ ((cls.W_lo - cls.Δ : ℤ) : ℝ) * ddeg
  hW_lo : -900 ≤ cls.W_lo - cls.Δ
  hW_hi : cls.W_lo - cls.Δ ≤ 600
  hm1 : cls.isM1 = true ↔ IsM1Edge C r
  hflL : LFlankOK C r cls.flL cls.slL cls.UL
  hflR : RFlankOK C r cls.flR cls.slR cls.UR
  hgeom : cls.isSink = false → IntervalNodeOK C cls.geom r
  hLA : cls.leftAnc = 1 → LeftAnchorOK C r
  hRA : cls.rightAnc = 1 → RightAnchorOK C r

/-- **Agreement of a class record with the certificate tables** (pure table lookups). -/
structure SpecAgrees (W_node : ℕ → ℤ) (rightAnc leftAnc : ℕ → ℕ)
    (nodeGeom : ℕ → GeomBlockSpec) (isSink : ℕ → Bool) (cls : IntervalClass) : Prop where
  hid : cls.nodeId < 1023
  hW : W_node cls.nodeId = cls.W_lo - cls.Δ
  hRA : rightAnc cls.nodeId = cls.rightAnc
  hLA : leftAnc cls.nodeId = cls.leftAnc
  hgeom : nodeGeom cls.nodeId = cls.geom
  hsink : isSink cls.nodeId = cls.isSink

/-! ### 3.3 The junction sequence `emSeq` and the base edge credits -/

open Classical in
/-- **Junction kind of `r → cycNext r`:** `2` if a side is `M1`; `1` (merged) if both flanks are
usable and their upper-neighbor sets overlap; `0` otherwise. -/
noncomputable def emSeqOf (C : OuterBoundary M.X) (classOf : Fin (numIntervals C) → IntervalClass)
    (r : Fin (numIntervals C)) : ℕ :=
  if (classOf r).isM1 = true ∨ (classOf (cycNext (numIntervals_pos C) r)).isM1 = true then 2
  else if (classOf r).flR ≠ .none ∧ (classOf (cycNext (numIntervals_pos C) r)).flL ≠ .none ∧
      ¬ Disjoint (classOf r).UR (classOf (cycNext (numIntervals_pos C) r)).UL then 1
  else 0

/-- The three cases of `emSeqOf`; for `emSeq = 0` the two usable flanks are automatically
unmerged. -/
theorem emSeqOf_spec (C : OuterBoundary M.X) (classOf : Fin (numIntervals C) → IntervalClass)
    (r : Fin (numIntervals C)) :
    (emSeqOf C classOf r = 2 ∧
      ((classOf r).isM1 = true ∨ (classOf (cycNext (numIntervals_pos C) r)).isM1 = true)) ∨
    (emSeqOf C classOf r = 1 ∧
      ¬ ((classOf r).isM1 = true ∨ (classOf (cycNext (numIntervals_pos C) r)).isM1 = true) ∧
      (classOf r).flR ≠ .none ∧ (classOf (cycNext (numIntervals_pos C) r)).flL ≠ .none ∧
      ¬ Disjoint (classOf r).UR (classOf (cycNext (numIntervals_pos C) r)).UL) ∨
    (emSeqOf C classOf r = 0 ∧
      ¬ ((classOf r).isM1 = true ∨ (classOf (cycNext (numIntervals_pos C) r)).isM1 = true) ∧
      ((classOf r).flR ≠ .none → (classOf (cycNext (numIntervals_pos C) r)).flL ≠ .none →
        Disjoint (classOf r).UR (classOf (cycNext (numIntervals_pos C) r)).UL)) := by
  unfold emSeqOf
  split_ifs with h1 h2
  · exact Or.inl ⟨rfl, h1⟩
  · exact Or.inr (Or.inl ⟨rfl, h1, h2⟩)
  · exact Or.inr (Or.inr ⟨rfl, h1, fun a b => not_not.mp fun c => h2 ⟨a, b, c⟩⟩)

theorem emSeqOf_le_two (C : OuterBoundary M.X) (classOf : Fin (numIntervals C) → IntervalClass)
    (r : Fin (numIntervals C)) : emSeqOf C classOf r ≤ 2 := by
  rcases emSeqOf_spec C classOf r with h | h | h <;> omega

theorem emSeqOf_lt_four (C : OuterBoundary M.X) (classOf : Fin (numIntervals C) → IntervalClass)
    (r : Fin (numIntervals C)) : emSeqOf C classOf r < 4 := by
  have := emSeqOf_le_two C classOf r
  omega

/-- `emSeq = 2` exactly at the junctions with an `M1` side. -/
theorem emSeqOf_eq_two_iff (C : OuterBoundary M.X)
    (classOf : Fin (numIntervals C) → IntervalClass) (r : Fin (numIntervals C)) :
    emSeqOf C classOf r = 2 ↔
      ((classOf r).isM1 = true ∨ (classOf (cycNext (numIntervals_pos C) r)).isM1 = true) := by
  rcases emSeqOf_spec C classOf r with h | h | h
  · exact ⟨fun _ => h.2, fun _ => h.1⟩
  · exact ⟨fun h' => by omega, fun h' => absurd h' h.2.1⟩
  · exact ⟨fun h' => by omega, fun h' => absurd h' h.2.1⟩

/-- **Base edge credit of the junction `r → cycNext r`:** the supplied `M1` credit `wM1 r` for
`emSeq = 2`, `0` for a merged junction, and `juncW` of the two flank tags for `emSeq = 0`. -/
noncomputable def wOrigOf (C : OuterBoundary M.X) (classOf : Fin (numIntervals C) → IntervalClass)
    (wM1 : Fin (numIntervals C) → ℤ) (r : Fin (numIntervals C)) : ℤ :=
  if emSeqOf C classOf r = 2 then wM1 r
  else if emSeqOf C classOf r = 1 then 0
  else juncW (classOf r).flR (classOf (cycNext (numIntervals_pos C) r)).flL

theorem wOrigOf_of_two {classOf : Fin (numIntervals C) → IntervalClass}
    {wM1 : Fin (numIntervals C) → ℤ} (h : emSeqOf C classOf r = 2) :
    wOrigOf C classOf wM1 r = wM1 r := by
  simp [wOrigOf, h]

theorem wOrigOf_of_one {classOf : Fin (numIntervals C) → IntervalClass}
    {wM1 : Fin (numIntervals C) → ℤ} (h : emSeqOf C classOf r = 1) :
    wOrigOf C classOf wM1 r = 0 := by
  simp [wOrigOf, h]

theorem wOrigOf_of_zero {classOf : Fin (numIntervals C) → IntervalClass}
    {wM1 : Fin (numIntervals C) → ℤ} (h : emSeqOf C classOf r = 0) :
    wOrigOf C classOf wM1 r =
      juncW (classOf r).flR (classOf (cycNext (numIntervals_pos C) r)).flL := by
  simp [wOrigOf, h]

/-- **Every junction of a soundly classified boundary carries its `JuncEdgeExt` certificate.**
Only the `M1` junctions (`emSeq = 2`) need an external certificate (`m1_lo_juncEdges_ext`,
`m1_hi_juncEdges_ext`, or the trivial zero credit `juncEdgeExt_zero_of_classOK`). -/
theorem juncEdgeExt_of_classOK (classOf : Fin (numIntervals C) → IntervalClass)
    (wM1 : Fin (numIntervals C) → ℤ) (hok : ∀ r, ClassOK C r (classOf r))
    (hM1 : ∀ r, emSeqOf C classOf r = 2 →
      JuncEdgeExt C r (wM1 r) (classOf r).slR (classOf (cycNext (numIntervals_pos C) r)).slL)
    (r : Fin (numIntervals C)) :
    JuncEdgeExt C r (wOrigOf C classOf wM1 r) (classOf r).slR
      (classOf (cycNext (numIntervals_pos C) r)).slL := by
  have hR0 := (hok r).hzone.hR0
  have hL0 := (hok (cycNext (numIntervals_pos C) r)).hzone.hL0
  rcases emSeqOf_spec C classOf r with h | h | h
  · rw [wOrigOf_of_two h.1]
    exact hM1 r h.1
  · rw [wOrigOf_of_one h.1]
    exact JuncEdgeExt.base (JuncEdge.zero hR0 hL0)
  · rw [wOrigOf_of_zero h.1]
    exact juncEdgeExt_of_flanks (hok r).hflR (hok (cycNext (numIntervals_pos C) r)).hflL
      h.2.2 hR0 hL0

/-- The zero credit is always a valid `M1` junction certificate. -/
theorem juncEdgeExt_zero_of_classOK (classOf : Fin (numIntervals C) → IntervalClass)
    (hok : ∀ r, ClassOK C r (classOf r)) (r : Fin (numIntervals C)) :
    JuncEdgeExt C r 0 (classOf r).slR (classOf (cycNext (numIntervals_pos C) r)).slL :=
  JuncEdgeExt.base (JuncEdge.zero (hok r).hzone.hR0
    (hok (cycNext (numIntervals_pos C) r)).hzone.hL0)

/-! ### 3.4 The master builder -/

/-- **Master `OuterAssignment` builder from a structural classification.** Given a class record
`classOf r` for every interval, sound on `r` (`ClassOK`) and agreeing with the certificate
tables (`SpecAgrees`), and `JuncEdgeExt` certificates of weight `wM1 r` at the `M1` junctions,
there is an `OuterAssignment` with
* `A.I r = (classOf r).nodeId`, `A.emSeq = emSeqOf C classOf`, the table anchors and weights,
* `A.w_e r = min 0 (w_e_orig r + (Δ r - bLo r) + bHi (cycNext r))` for realized flank bins
  `(bLo r, bHi r) ∈ bins r`,
* `IntervalNodeOK` on every non-sink interval, and truthful `tri4` anchors (`hRA`, `hLA`),
so that `OuterNodeSpec.ruleWindowGeom_of_occurrence` applies to `A` directly. -/
theorem exists_outerAssignment_of_structural_class (C : OuterBoundary M.X)
    (classOf : Fin (numIntervals C) → IntervalClass)
    (rightAnc leftAnc : ℕ → ℕ) (W_node : ℕ → ℤ) (nodeGeom : ℕ → GeomBlockSpec)
    (isSink : ℕ → Bool) (wM1 : Fin (numIntervals C) → ℤ)
    (hR_lt : ∀ n, rightAnc n < 4)
    (hok : ∀ r, ClassOK C r (classOf r))
    (hagree : ∀ r, SpecAgrees W_node rightAnc leftAnc nodeGeom isSink (classOf r))
    (hM1 : ∀ r, emSeqOf C classOf r = 2 →
      JuncEdgeExt C r (wM1 r) (classOf r).slR (classOf (cycNext (numIntervals_pos C) r)).slL) :
    ∃ (bLo bHi : Fin (numIntervals C) → ℤ) (A : OuterAssignment M C),
      (∀ r, (bLo r, bHi r) ∈ (classOf r).bins) ∧
      (∀ r, FlankBinOK (classOf r).Δ (bLo r) (bHi r) (classOf r).slL) ∧
      A.I = (fun r => (classOf r).nodeId) ∧ A.emSeq = emSeqOf C classOf ∧
      A.rightAnc = rightAnc ∧ A.leftAnc = leftAnc ∧ A.W_node = W_node ∧
      (∀ r, A.w_e r = min 0 (wOrigOf C classOf wM1 r + ((classOf r).Δ - bLo r) +
        bHi (cycNext (numIntervals_pos C) r))) ∧
      (∀ r, isSink (A.I r) = false → IntervalNodeOK C (nodeGeom (A.I r)) r) ∧
      (∀ r, A.rightAnc (A.I r) = 1 →
        isTriEdge M.X C (C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) r))) ∧
        (unitNbs M.X (C.poly.v (C.poly.prev
          (deg3Idx C (cycNext (numIntervals_pos C) r))))).card ≤ 4) ∧
      (∀ r, A.leftAnc (A.I r) = 1 →
        isTriEdge M.X C (deg3Idx C r) ∧
        (unitNbs M.X (C.poly.v (C.poly.next (deg3Idx C r)))).card ≤ 4) := by
  obtain ⟨bLo, bHi, A, hb, hfb, hI, hE, hRa, hLa, hW, hwe⟩ :=
    exists_outerAssignment_of_lawA C (fun r => (classOf r).nodeId) (emSeqOf C classOf)
      rightAnc leftAnc W_node (fun r => (classOf r).W_lo) (wOrigOf C classOf wM1)
      (fun r => (classOf r).Δ) (fun r => (classOf r).bins)
      (fun r => (classOf r).slL) (fun r => (classOf r).slR)
      (fun r => (hagree r).hid) (fun r => emSeqOf_lt_four C classOf r) hR_lt
      (fun r => by
        have h1 := (hok r).hW_lo
        have h2 := (hagree r).hW
        show -900 ≤ W_node (classOf r).nodeId
        omega)
      (fun r => by
        have h1 := (hok r).hW_hi
        have h2 := (hagree r).hW
        show W_node (classOf r).nodeId ≤ 600
        omega)
      (fun r => (hagree r).hW) (fun r => (hok r).hΔ) (fun r => (hok r).hcov)
      (fun r => (hok r).hzone) (fun r => (hok r).hhiT)
      (juncEdgeExt_of_classOK classOf wM1 hok hM1)
  have hIr : ∀ r, A.I r = (classOf r).nodeId := fun r => congrFun hI r
  refine ⟨bLo, bHi, A, hb, hfb, hI, hE, hRa, hLa, hW, hwe, ?_, ?_, ?_⟩
  · intro r hs
    rw [hIr r] at hs ⊢
    rw [(hagree r).hgeom]
    exact (hok r).hgeom (by rw [← (hagree r).hsink]; exact hs)
  · intro r h
    rw [hRa, hIr r, (hagree r).hRA] at h
    exact (hok r).hRA h
  · intro r h
    rw [hLa, hIr r, (hagree r).hLA] at h
    exact (hok r).hLA h

/-- **Rule windows of a structural classification:** every occurrence of a sink-free rule with
`la, ra ≤ 1` in the node sequence of a sound classification yields `RuleWindowGeom` and both
anchor degree bounds (`OuterNodeSpec.ruleWindowGeom_of_occurrence` with all hypotheses
discharged by `ClassOK` / `SpecAgrees`). -/
theorem ruleWindowGeom_of_structural_class (C : OuterBoundary M.X)
    (classOf : Fin (numIntervals C) → IntervalClass)
    (rightAnc leftAnc : ℕ → ℕ) (W_node : ℕ → ℤ) (nodeGeom : ℕ → GeomBlockSpec)
    (isSink : ℕ → Bool)
    (hok : ∀ r, ClassOK C r (classOf r))
    (hagree : ∀ r, SpecAgrees W_node rightAnc leftAnc nodeGeom isSink (classOf r))
    {rEnd : Fin (numIntervals C)} {rule : RuleSpec}
    (hocc : RuleOccursEndingAt (numIntervals_pos C) (fun r => (classOf r).nodeId)
      (emSeqOf C classOf) rightAnc leftAnc rEnd rule)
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
        rule.nodes.length))))).card ≤ 4) := by
  refine ruleWindowGeom_of_occurrence nodeGeom (fun r => (classOf r).nodeId) (emSeqOf C classOf)
    rightAnc leftAnc isSink (fun r hs => ?_) (fun r h => ?_) (fun r h => ?_) hocc hla hra hnosink
  · have hs' : isSink (classOf r).nodeId = false := hs
    show IntervalNodeOK C (nodeGeom (classOf r).nodeId) r
    rw [(hagree r).hgeom]
    exact (hok r).hgeom (by rw [← (hagree r).hsink]; exact hs')
  · have h' : rightAnc (classOf r).nodeId = 1 := h
    rw [(hagree r).hRA] at h'
    exact (hok r).hRA h'
  · have h' : leftAnc (classOf r).nodeId = 1 := h
    rw [(hagree r).hLA] at h'
    exact (hok r).hLA h'

/-! ### 3.5 Exhaustiveness: every interval has a sound (coarse) class -/

/-- The coarse class of a `T_eff` band: zero slacks, no flanks, no anchors, no `hiT` split. -/
noncomputable def coarseClass (n : ℕ) (W : ℤ) (isM1 isSink : Bool) (g : GeomBlockSpec) :
    IntervalClass where
  nodeId := n
  W_lo := W
  Δ := 0
  bins := [(0, 0)]
  flL := .none
  flR := .none
  slL := 0
  slR := 0
  UL := ∅
  UR := ∅
  isM1 := isM1
  isSink := isSink
  leftAnc := 0
  rightAnc := 0
  geom := g

/-- Soundness of a coarse class from a pure turn bound. -/
theorem coarseClass_ok {n : ℕ} {W : ℤ} {isM1 isSink : Bool} {g : GeomBlockSpec}
    (hturn : intervalTurn C r ≤ (W : ℝ) * ddeg) (hlo : -900 ≤ W) (hhi : W ≤ 600)
    (hm1 : isM1 = true ↔ IsM1Edge C r)
    (hg : isSink = false → IntervalNodeOK C g r) :
    ClassOK C r (coarseClass n W isM1 isSink g) where
  hzone := ZoneCert.of_turn_le hturn
  hΔ := le_refl 0
  hcov := realBinsCover_single (le_refl 0)
  hhiT := by
    show intervalTurn C r ≤ ((W - 0 : ℤ) : ℝ) * ddeg
    rw [sub_zero]
    exact hturn
  hW_lo := by show -900 ≤ W - 0; omega
  hW_hi := by show W - 0 ≤ 600; omega
  hm1 := hm1
  hflL := trivial
  hflR := trivial
  hgeom := hg
  hLA := fun h => by
    have h' : (0 : ℕ) = 1 := h
    omega
  hRA := fun h => by
    have h' : (0 : ℕ) = 1 := h
    omega

private lemma exists_classOK_band {m a c : Bool} (hf : IntervalFlags C r m a c) (n : ℕ)
    {W lo hi : ℤ} (hlo : (lo : ℝ) * ddeg ≤ intTEff C r) (hhi : intTEff C r < (hi : ℝ) * ddeg)
    (hcap : hi ≤ 1500) (hturn : intervalTurn C r ≤ (W : ℝ) * ddeg)
    (hWlo : -900 ≤ W) (hWhi : W ≤ 600) :
    ∃ cls : IntervalClass, ClassOK C r cls ∧ cls.nodeId = n ∧ cls.flL = .none ∧
      cls.flR = .none ∧ cls.Δ = 0 ∧
      (cls.isSink = true ↔ ((1500 : ℤ) : ℝ) * ddeg ≤ intTEff C r) := by
  have hd := ddeg_pos
  have hc : (hi : ℝ) ≤ 1500 := by exact_mod_cast hcap
  have hlt : intTEff C r < ((1500 : ℤ) : ℝ) * ddeg := by
    push_cast
    nlinarith
  refine ⟨coarseClass n W m false ⟨lo, hi, 1, m, a, c, false, false⟩,
    coarseClass_ok hturn hWlo hWhi hf.hm1 (fun _ => ?_), rfl, rfl, rfl, rfl, ?_⟩
  · exact intervalNodeOK_of_flags_cap _ hf rfl (le_refl 1) (intLen_pos C r) hlo hhi.le
      (fun _ => hcap)
  · exact ⟨fun h => absurd (show false = true from h) (by simp),
      fun h => absurd h (not_le.mpr hlt)⟩

private lemma exists_classOK_sink {m a c : Bool} (hf : IntervalFlags C r m a c) (n : ℕ)
    (hT : ((1500 : ℤ) : ℝ) * ddeg ≤ intTEff C r)
    (hturn : intervalTurn C r ≤ ((-900 : ℤ) : ℝ) * ddeg) :
    ∃ cls : IntervalClass, ClassOK C r cls ∧ cls.nodeId = n ∧ cls.flL = .none ∧
      cls.flR = .none ∧ cls.Δ = 0 ∧
      (cls.isSink = true ↔ ((1500 : ℤ) : ℝ) * ddeg ≤ intTEff C r) :=
  ⟨coarseClass n (-900) m true ⟨0, 0, 1, m, a, c, false, false⟩,
    coarseClass_ok hturn (by norm_num) (by norm_num) hf.hm1 (fun h => by cases h),
    rfl, rfl, rfl, rfl, ⟨fun _ => hT, fun _ => rfl⟩⟩

/-- **Zero gaps: every interval has a sound class record.** The coarse `T_eff`-band class (six
universal bands for non-`M1` intervals, the six `M1` bands otherwise; `BIG_CW_sink` for
`T_eff ≥ 150°`) with zero slacks and no flanks satisfies `ClassOK`; the finer classes of Parts 1
and 2 refine it. -/
theorem exists_classOK (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (n : ℕ) :
    ∃ cls : IntervalClass, ClassOK C r cls ∧ cls.nodeId = n ∧ cls.flL = .none ∧
      cls.flR = .none ∧ cls.Δ = 0 ∧
      (cls.isSink = true ↔ ((1500 : ℤ) : ℝ) * ddeg ≤ intTEff C r) := by
  obtain ⟨m, a, c, hf⟩ := exists_intervalFlags C r
  by_cases hm : IsM1Edge C r
  · rcases m1Edge_band_cases hm.1 hm.2 with h | h | h | h | h | h
    · exact exists_classOK_band hf n h.1 h.2.1 (by norm_num) h.2.2 (by norm_num) (by norm_num)
    · exact exists_classOK_band hf n h.1 h.2.1 (by norm_num) h.2.2 (by norm_num) (by norm_num)
    · exact exists_classOK_band hf n h.1 h.2.1 (by norm_num) h.2.2 (by norm_num) (by norm_num)
    · exact exists_classOK_band hf n h.1 h.2.1 (by norm_num) h.2.2 (by norm_num) (by norm_num)
    · exact exists_classOK_band hf n h.1 h.2.1 (by norm_num) h.2.2 (by norm_num) (by norm_num)
    · exact exists_classOK_sink hf n h.1 h.2
  · rcases universal_band_cases C r with h | h | h | h | h | h
    · exact exists_classOK_band hf n (lo := 0) (by simpa using h.1) h.2.1 (by norm_num) h.2.2
        (by norm_num) (by norm_num)
    · exact exists_classOK_band hf n h.1 h.2.1 (by norm_num) h.2.2 (by norm_num) (by norm_num)
    · exact exists_classOK_band hf n h.1 h.2.1 (by norm_num) h.2.2 (by norm_num) (by norm_num)
    · exact exists_classOK_band hf n h.1 h.2.1 (by norm_num) h.2.2 (by norm_num) (by norm_num)
    · exact exists_classOK_band hf n h.1 h.2.1 (by norm_num) h.2.2 (by norm_num) (by norm_num)
    · exact exists_classOK_sink hf n h.1 h.2

/-- **Zero-gap corollary: every outer boundary has a sound classification**, hence (with table
agreement) an `OuterAssignment` by `exists_outerAssignment_of_structural_class`. -/
theorem exists_classification (C : OuterBoundary M.X) (nodeOf : Fin (numIntervals C) → ℕ) :
    ∃ classOf : Fin (numIntervals C) → IntervalClass,
      (∀ r, ClassOK C r (classOf r)) ∧ (∀ r, (classOf r).nodeId = nodeOf r) := by
  choose classOf h1 h2 _ _ _ _ using fun r => exists_classOK C r (nodeOf r)
  exact ⟨classOf, h1, h2⟩

end Part3

/-! ## Axiom audit -/

#print axioms leftAnchorOK_iff_spec
#print axioms rightAnchorOK_iff_spec
#print axioms isM1Edge_of_m1Corner
#print axioms IsM1Edge.family
#print axioms IsM1Edge.flags
#print axioms isM1Edge_iff_flag
#print axioms IsM1Edge.not_leftAnchorOK
#print axioms IsM1Edge.not_rightAnchorOK
#print axioms IsM1Edge.intTEff_eq
#print axioms IsM1Edge.intervalTurn_eq
#print axioms IsM1Edge.m1Delta_nonneg
#print axioms exists_anchorBits
#print axioms IsM1Edge.anchorBits
#print axioms triD1_anchors
#print axioms bigCW_sink
#print axioms bigCW_sink_turn
#print axioms bigCW_sink_of_pi
#print axioms s4_sink
#print axioms s4_sink_turn
#print axioms s4_sink_classes
#print axioms s4_sink_four_cases
#print axioms M1Band.W_eq
#print axioms M1Band.W_eq_neg_dLo
#print axioms M1Band.Δ_nonneg
#print axioms M1Band.W_bounds
#print axioms M1Band.dLo_le
#print axioms M1Band.exists_in
#print axioms M1Band.In.unique
#print axioms M1Band.exists_unique
#print axioms m1_band_exhaustive
#print axioms m1_band_zoneCert
#print axioms m1_band_hiT
#print axioms m1_band_intTEff
#print axioms m1_band_s4_big
#print axioms m1_loT6_flankBin
#print axioms m1_lo_class
#print axioms m1_hi_class
#print axioms intTEff_ge_defectSum
#print axioms two_defects_intTEff_ge_120
#print axioms intDeg6Card_pos_of_deg6
#print axioms intDeg5Card_pos_of_deg5
#print axioms intNonTriCard_pos_of_nonTri
#print axioms deg6_intTEff_ge_120
#print axioms deg5_nonTri_intTEff_ge_120
#print axioms interior_deg_four_or_five
#print axioms family_low_of_lt_120
#print axioms concCredit_cleanSet
#print axioms cleanConc_nonneg
#print axioms concCredit_le_cleanConc
#print axioms flankAt_credit_le_cleanConc
#print axioms family_turn_le_cleanConc
#print axioms family_intTEff_ge_cleanConc
#print axioms le_hReal_iff
#print axioms hReal_mul_le
#print axioms cleanConc_lt_hReal_succ
#print axioms le_hReal_of_concCredit
#print axioms family_intTEff_ge_hReal
#print axioms family_zoneCert_hReal
#print axioms cleanStrip_cleanConc_eq
#print axioms cleanStrip_le_hReal_iff
#print axioms cleanStrip_hReal_cases
#print axioms singleDefect_hReal_cases
#print axioms structural_cases
#print axioms nonM1_lt_150_cases
#print axioms exists_mid5Corner
#print axioms m5i_exists_corner
#print axioms zoneCert_flankBin_halves
#print axioms m5i_T75_split
#print axioms m5i_T90_split
#print axioms mnti_only33_zoneCert
#print axioms juncW_plain_plain
#print axioms juncW_plain_tau
#print axioms juncW_tau_plain
#print axioms juncW_tau_tau
#print axioms juncW_none_left
#print axioms juncW_none_right
#print axioms juncW_tau_values
#print axioms rFlankOK_none
#print axioms lFlankOK_none
#print axioms rFlankOK_of_rFree
#print axioms rFlankOK_of_lawA
#print axioms rFlankOK_of_twoTau
#print axioms rFlankOK_of_oneTau
#print axioms lFlankOK_of_lFree
#print axioms lFlankOK_of_lawA
#print axioms lFlankOK_of_twoTau
#print axioms lFlankOK_of_oneTau
#print axioms mid5_one_one_class
#print axioms juncEdgeExt_of_flanks
#print axioms emSeqOf_spec
#print axioms emSeqOf_le_two
#print axioms emSeqOf_lt_four
#print axioms emSeqOf_eq_two_iff
#print axioms wOrigOf_of_two
#print axioms wOrigOf_of_one
#print axioms wOrigOf_of_zero
#print axioms juncEdgeExt_of_classOK
#print axioms juncEdgeExt_zero_of_classOK
#print axioms exists_outerAssignment_of_structural_class
#print axioms ruleWindowGeom_of_structural_class
#print axioms coarseClass_ok
#print axioms exists_classOK
#print axioms exists_classification

end Erdos1066.Lower19_72.OuterClassifyBase
