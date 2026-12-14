module

public import Erdos1066.Lower19_72_OuterClassifyBase

@[expose] public section

/-!
# Fine `v9` interval classification: exact edge modes, `M1` junctions, family certificates (`19 / 72`)

Fully proved (no placeholders, no compiled-evaluation shortcuts, no new axioms); every headline
theorem is audited at the end of the file. No upstream file is modified.

## Contents

* **Part 1 — the exact `v9` flank / edge-mode engine.** `FlankTagV9` (`none`, `plain`,
  `oneTau ρ`, `twoTau ρ`, `m1 brk t1`) with its junction table (`juncW_table`,
  `m1Cost_table`), the class record `ClassV9` / `ClassV9OK` / `SpecAgreesV9`, the exact edge
  modes `emV9` / `wV9`, and the master builders `exists_outerAssignment_of_v9_class` (through
  `OuterLawA.exists_outerAssignment_of_lawA`) and `exists_outerAssignment_of_v9_class_raw`
  (through `OuterV6Classes.exists_outerAssignment_of_flankBins`), with the rule-window corollary
  `ruleWindowGeom_of_v9_class`. The `M1` junction certificates are `m1_lo_v9_junctions`,
  `m1_hi_v9_junctions`, `m1_lo_hiT` (the `Δ = 60` twin) and `m1_zero_class`.
* **Part 3 — zone certificates and flank realizations for every `v9` family.** The generic
  engine `v9Cert_of_flanks` (exposed slacks `expo e ρ = max 0 (e - ρ * ddeg)`) and its named
  corollaries: `c1_h0` / `clean_h0`, the `clean_h1` classes, `ch2A` / `ch2B`, the `m5i`
  quadrants with Law A and the `T75` / `T90` splits, the single-defect families at `h = 2` and
  `h = 3`, the `S3_hi` variants, the exhaustiveness lemma `doubleEnd_of_not_anchors_lt_150`
  with the `[120°, 125°)` / `[125°, 150°)` bands, the `S4` / `BIG_CW` sinks, and the zero-gap
  statements `exists_classV9OK` / `exists_classificationV9`.
* **Part 2 — the `mnti` pentagon** (placed last because it reuses the Part 3 certificates).
  `midnt_exists_wA` / `midnt_exists_wB` construct the corner neighbors `w_a`, `w_b` of a
  non-triangular edge as the unique unit neighbors outside the boundary and the adjacent apex,
  with `deg ≤ 5`; `mnti_corner_exists` lifts this to every `mnti` interval. `mnti_lo_cert`
  gives `W_lo = 0`, `mnti_hi_cert` gives `W_lo = -259` with full disjoint flanks,
  `mnti_only33_routes` / `mnti_dichotomy` route an `only_33` corner to `T_eff ≥ 120°` or to the
  pentagon concavity, and `mnti_hiT_splits` records the `Δ = 150`, `Δ = 300`, `Δ = 41` twins.

## What is taken as a hypothesis (not derived here)

* The angle-level facts of an `only_33` corner are the fields of `MntiOnly33Geom`: they are
  exactly the hypotheses of the upstream lemmas `midnt_aw1_turn_le_neg600`,
  `midnt_zero_shared_turn_le_neg600`, `midnt_only33_conc_gt_259` (sector and packing facts of
  the outward neighbors of `w_a`, `w_b`). Neither the case split
  "`dist w_a w_b = 1` / no shared outward neighbor / shared outward neighbor" nor the
  `forbid_33` / `only_33` predicate of the DP is bound to the point set here.
* Membership of an interval in a fine class (the flank packages `LFlankV9` / `RFlankV9`, the
  interior credits `IntCreditV9`, the Law A packages) is supplied by the caller of each
  certificate; `exists_classV9OK` is unconditional but uses the coarse classes of
  `OuterClassifyBase`.
* Unbroken `M1` junction inequalities enter the master builders as `M1ExtSupply` (reserve
  `335`) or `M1RawSupply` (any reserve `≤ 336`); a `oneTau 336` flank next to an `M1` interval
  is covered only by the raw builder.
* The binding of the class records to the concrete node-ID table of the certificate is left to
  `OuterClassify.lean`.
-/

namespace Erdos1066.Lower19_72.OuterClassifyFine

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
open Erdos1066.Lower19_72.OuterClassifyBase

/-! ## Part 1: the exact `v9` flank and edge-mode engine -/

section Part1

/-! ### 1.1 Flank tags and the junction tables -/

/-- **`v9` flank tag** of one side of an interval:
* `none`: no usable flank (`em`-neutral, no credit);
* `plain`: `R_free` / `L_free` / Law A flank (`-335` against `plain`);
* `oneTau ρ`: `1τ` flank whose node keeps the reserve `ρ` (`ρ - 600` against `plain`; interacts
  with `M1`);
* `twoTau ρ`: `h = 3` `12τ` flank with reserve `ρ` (`ρ - 600` against `plain`; no `M1`
  interaction);
* `m1 brk t1`: `M1` corner with `m1_brk_cost = brk` and `m1_1tau_cost = t1`. -/
inductive FlankTagV9
  | none
  | plain
  | oneTau (ρ : ℤ)
  | twoTau (ρ : ℤ)
  | m1 (brk t1 : ℤ)

namespace FlankTagV9

/-- The underlying abstract flank tag of `OuterClassifyBase` (an `M1` side has no flank). -/
def toBase : FlankTagV9 → FlankTag
  | .none => FlankTag.none
  | .plain => FlankTag.plain
  | .oneTau ρ => FlankTag.tau ρ
  | .twoTau ρ => FlankTag.tau ρ
  | .m1 _ _ => FlankTag.none

/-- The side is an `M1` corner. -/
def isM1 : FlankTagV9 → Bool
  | .m1 _ _ => true
  | _ => false

/-- Pairs `(right flank of r, left flank of cycNext r)` whose columns can merge (`em = 1`):
`plain` against `plain`, `oneTau`, `twoTau`. -/
def mergeable : FlankTagV9 → FlankTagV9 → Bool
  | .plain, .plain => true
  | .plain, .oneTau _ => true
  | .plain, .twoTau _ => true
  | .oneTau _, .plain => true
  | .twoTau _, .plain => true
  | _, _ => false

/-- Credit of an unmerged non-`M1` junction: `-335` for `plain × plain`, `ρ - 600` for `plain`
against `oneTau ρ` / `twoTau ρ`, `0` otherwise. -/
def juncW (tR tL : FlankTagV9) : ℤ := OuterClassifyBase.juncW tR.toBase tL.toBase

/-- `M1` edge cost of the neighbor flank tag `t` against the `M1` tag `tm`: `m1_brk_cost` for a
`plain` neighbor, `m1_1tau_cost` for a `oneTau` neighbor, `0` otherwise. -/
def m1Cost : FlankTagV9 → FlankTagV9 → ℤ
  | .plain, .m1 brk _ => brk
  | .oneTau _, .m1 _ t1 => t1
  | _, _ => 0

/-- `M1_lo` / `M1_lo_hiT` tag: costs `(-290, -210)`. -/
def m1Lo : FlankTagV9 := .m1 (-290) (-210)

/-- `M1_hi` tag: costs `(-140, -60)`. -/
def m1Hi : FlankTagV9 := .m1 (-140) (-60)

/-- `M1_h3` / `S4_m1` / `BIG_CW` tag: costs `(0, 0)`. -/
def m1Zero : FlankTagV9 := .m1 0 0

theorem juncW_of_not_mergeable {tR tL : FlankTagV9} (h : mergeable tR tL = false) :
    juncW tR tL = 0 := by
  cases tR <;> cases tL <;> first | rfl | (simp [mergeable] at h)

/-- The unmerged junction credits of the `v9` table. -/
theorem juncW_table :
    juncW .plain .plain = -335 ∧
    juncW .plain (.oneTau 335) = -265 ∧ juncW (.oneTau 335) .plain = -265 ∧
    juncW .plain (.oneTau 336) = -264 ∧ juncW (.oneTau 336) .plain = -264 ∧
    juncW .plain (.twoTau 335) = -265 ∧ juncW (.twoTau 335) .plain = -265 ∧
    juncW .plain (.twoTau 300) = -300 ∧ juncW (.twoTau 300) .plain = -300 ∧
    juncW .plain (.twoTau 323) = -277 ∧ juncW (.twoTau 323) .plain = -277 := by
  simp only [juncW, toBase, OuterClassifyBase.juncW]
  norm_num

/-- `tau × tau`, `none × anything`, `anything × none` carry no credit. -/
theorem juncW_zero_table (ρ ρ' : ℤ) (t : FlankTagV9) :
    juncW (.oneTau ρ) (.oneTau ρ') = 0 ∧ juncW (.oneTau ρ) (.twoTau ρ') = 0 ∧
    juncW (.twoTau ρ) (.oneTau ρ') = 0 ∧ juncW (.twoTau ρ) (.twoTau ρ') = 0 ∧
    juncW .none t = 0 ∧ juncW t .none = 0 := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
  · exact juncW_none_left _
  · exact juncW_none_right _

/-- The `M1` edge costs of the `v9` table. -/
theorem m1Cost_table (ρ : ℤ) :
    m1Cost .plain m1Lo = -290 ∧ m1Cost (.oneTau ρ) m1Lo = -210 ∧
    m1Cost .plain m1Hi = -140 ∧ m1Cost (.oneTau ρ) m1Hi = -60 ∧
    m1Cost .plain m1Zero = 0 ∧ m1Cost (.oneTau ρ) m1Zero = 0 ∧
    m1Cost (.twoTau ρ) m1Lo = 0 ∧ m1Cost (.twoTau ρ) m1Hi = 0 ∧
    m1Cost .none m1Lo = 0 ∧ m1Cost .none m1Hi = 0 ∧
    m1Cost m1Lo m1Lo = 0 ∧ m1Cost m1Hi m1Lo = 0 ∧ m1Cost m1Lo m1Hi = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end FlankTagV9

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X} {r : Fin (numIntervals C)}

/-- Realization of a `v9` right flank tag against the exposed right slack `s`. -/
def RFlankOKV9 (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (t : FlankTagV9) (s : ℝ)
    (U : Finset Plane) : Prop :=
  RFlankOK C r t.toBase s U

/-- Realization of a `v9` left flank tag against the exposed left slack `s`. -/
def LFlankOKV9 (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (t : FlankTagV9) (s : ℝ)
    (V : Finset Plane) : Prop :=
  LFlankOK C r t.toBase s V

theorem rFlankOKV9_none (s : ℝ) (U : Finset Plane) : RFlankOKV9 C r .none s U := trivial

theorem lFlankOKV9_none (s : ℝ) (V : Finset Plane) : LFlankOKV9 C r .none s V := trivial

theorem rFlankOKV9_m1 (b t : ℤ) (s : ℝ) (U : Finset Plane) : RFlankOKV9 C r (.m1 b t) s U :=
  trivial

theorem lFlankOKV9_m1 (b t : ℤ) (s : ℝ) (V : Finset Plane) : LFlankOKV9 C r (.m1 b t) s V :=
  trivial

/-- `R_free` realizes `plain`. -/
theorem rFlankOKV9_free {n : ℕ} {s : ℝ} (h : RFreeAt C r n)
    (hs : intConc C r n + intConc C r (n + 1) ≤ s) :
    RFlankOKV9 C r .plain s (apexUpper C r n) :=
  rFlankOK_of_rFree h hs

/-- A right Law A flank realizes `plain`. -/
theorem rFlankOKV9_lawA {n : ℕ} {u5 : Plane} {s : ℝ} (h : Mid5LawAR C r n u5)
    (hs : mid5GapR C r (n + 1) u5 + intConc C r (n + 1) ≤ s) :
    RFlankOKV9 C r .plain s ((apexUpper C r n).erase u5) :=
  rFlankOK_of_lawA h hs

/-- `R_1tau` realizes `oneTau ρ`. -/
theorem rFlankOKV9_oneTau {k : ℕ} {ρ : ℤ} {s : ℝ} (h : R1TauAt C r k)
    (hs : intConc C r k + intConc C r (k + 1) + intConc C r (k + 2) + intConc C r (k + 3) -
      (ρ : ℝ) * ddeg ≤ s) :
    RFlankOKV9 C r (.oneTau ρ) s (apexUpper C r (k + 2)) :=
  rFlankOK_of_oneTau h hs

/-- A right `12τ` flank realizes `twoTau ρ`. -/
theorem rFlankOKV9_twoTau {k : ℕ} {ρ : ℤ} {s : ℝ} (h : H3OneTwoTauR C r k)
    (hs : intConc C r k + intConc C r (k + 1) + intConc C r (k + 2) + intConc C r (k + 3) -
      (ρ : ℝ) * ddeg ≤ s) :
    RFlankOKV9 C r (.twoTau ρ) s (apexUpper C r (k + 2)) :=
  rFlankOK_of_twoTau h hs

/-- `L_free` realizes `plain`. -/
theorem lFlankOKV9_free {s : ℝ} (h : LFreeAt C r) (hs : intConc C r 0 + intConc C r 1 ≤ s) :
    LFlankOKV9 C r .plain s (apexUpper C r 0) :=
  lFlankOK_of_lFree h hs

/-- A left Law A flank realizes `plain`. -/
theorem lFlankOKV9_lawA {u5 : Plane} {s : ℝ} (h : Mid5LawAL C r u5)
    (hs : intConc C r 0 + mid5GapL C r 2 u5 ≤ s) :
    LFlankOKV9 C r .plain s ((apexUpper C r 0).erase u5) :=
  lFlankOK_of_lawA h hs

/-- `L_1tau` realizes `oneTau ρ`. -/
theorem lFlankOKV9_oneTau {ρ : ℤ} {s : ℝ} (h : L1TauAt C r)
    (hs : intConc C r 0 + intConc C r 1 + intConc C r 2 + intConc C r 3 -
      (ρ : ℝ) * ddeg ≤ s) :
    LFlankOKV9 C r (.oneTau ρ) s (apexUpper C r 0) :=
  lFlankOK_of_oneTau h hs

/-- A left `12τ` flank realizes `twoTau ρ`. -/
theorem lFlankOKV9_twoTau {ρ : ℤ} {s : ℝ} (h : H3OneTwoTauL C r)
    (hs : intConc C r 0 + intConc C r 1 + intConc C r 2 + intConc C r 3 -
      (ρ : ℝ) * ddeg ≤ s) :
    LFlankOKV9 C r (.twoTau ρ) s (apexUpper C r 0) :=
  lFlankOK_of_twoTau h hs

/-- Larger exposed slacks keep a right flank realization. -/
theorem RFlankOKV9.mono {t : FlankTagV9} {s s' : ℝ} {U : Finset Plane}
    (h : RFlankOKV9 C r t s U) (hs : s ≤ s') : RFlankOKV9 C r t s' U := by
  cases t with
  | none => trivial
  | plain =>
    obtain ⟨n, A, h1, h2⟩ := h
    exact ⟨n, A, h1, le_trans h2 hs⟩
  | oneTau ρ =>
    obtain ⟨n, A, inner, h1, h2, h3⟩ := h
    exact ⟨n, A, inner, h1, h2, le_trans h3 hs⟩
  | twoTau ρ =>
    obtain ⟨n, A, inner, h1, h2, h3⟩ := h
    exact ⟨n, A, inner, h1, h2, le_trans h3 hs⟩
  | m1 b t => trivial

/-- Larger exposed slacks keep a left flank realization. -/
theorem LFlankOKV9.mono {t : FlankTagV9} {s s' : ℝ} {V : Finset Plane}
    (h : LFlankOKV9 C r t s V) (hs : s ≤ s') : LFlankOKV9 C r t s' V := by
  cases t with
  | none => trivial
  | plain =>
    obtain ⟨B, h1, h2⟩ := h
    exact ⟨B, h1, le_trans h2 hs⟩
  | oneTau ρ =>
    obtain ⟨B, inner, h1, h2, h3⟩ := h
    exact ⟨B, inner, h1, h2, le_trans h3 hs⟩
  | twoTau ρ =>
    obtain ⟨B, inner, h1, h2, h3⟩ := h
    exact ⟨B, inner, h1, h2, le_trans h3 hs⟩
  | m1 b t => trivial

/-! ### 1.2 The `v9` class record -/

/-- **`v9` class record of one interval**: node id, base weight `W_lo`, `hiT` excess `Δ` with its
real bins, the `v9` flank tags with exposed slacks and upper-neighbor sets, the two `M1`
"unbroken" bits (for an `M1` interval: the left / right `M1` side is realized), the sink bit, the
anchor values and the node geometry. The node weight is `W_lo - Δ`. -/
structure ClassV9 where
  nodeId : ℕ
  W_lo : ℤ
  Δ : ℤ
  bins : List (ℤ × ℤ)
  flL : FlankTagV9
  flR : FlankTagV9
  slL : ℝ
  slR : ℝ
  UL : Finset Plane
  UR : Finset Plane
  m1L : Bool
  m1R : Bool
  isSink : Bool
  leftAnc : ℕ
  rightAnc : ℕ
  geom : GeomBlockSpec

/-- **Soundness of a `v9` class record on interval `r`.** -/
structure ClassV9OK (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (cls : ClassV9) :
    Prop where
  hzone : ZoneCert C r cls.W_lo cls.slL cls.slR
  hΔ : 0 ≤ cls.Δ
  hcov : RealBinsCover cls.Δ cls.bins
  hhiT : intervalTurn C r ≤ ((cls.W_lo - cls.Δ : ℤ) : ℝ) * ddeg
  hW_lo : -900 ≤ cls.W_lo - cls.Δ
  hW_hi : cls.W_lo - cls.Δ ≤ 600
  hflL : LFlankOKV9 C r cls.flL cls.slL cls.UL
  hflR : RFlankOKV9 C r cls.flR cls.slR cls.UR
  hgeom : cls.isSink = false → IntervalNodeOK C cls.geom r
  hLA : cls.leftAnc = 1 → LeftAnchorOK C r
  hRA : cls.rightAnc = 1 → RightAnchorOK C r

/-- **Agreement of a `v9` class record with the certificate tables** (pure table lookups). -/
structure SpecAgreesV9 (W_node : ℕ → ℤ) (rightAnc leftAnc : ℕ → ℕ)
    (nodeGeom : ℕ → GeomBlockSpec) (isSink : ℕ → Bool) (cls : ClassV9) : Prop where
  hid : cls.nodeId < 1023
  hW : W_node cls.nodeId = cls.W_lo - cls.Δ
  hRA : rightAnc cls.nodeId = cls.rightAnc
  hLA : leftAnc cls.nodeId = cls.leftAnc
  hgeom : nodeGeom cls.nodeId = cls.geom
  hsink : isSink cls.nodeId = cls.isSink

/-! ### 1.3 The exact `v9` edge mode `em` and base edge credit `w` -/

open Classical in
/-- **`v9` edge mode** of the junction between class `a` (left interval) and class `b` (right
interval): for an `M1` side with a negative cost, `0` if the `M1` side is unbroken and `2` if
broken; for a mergeable non-`M1` pair, `1` if the upper-neighbor sets overlap; `0` otherwise. -/
noncomputable def emV9 (a b : ClassV9) : ℕ :=
  if b.flL.isM1 = true then
    (if FlankTagV9.m1Cost a.flR b.flL < 0 ∧ b.m1L = false then 2 else 0)
  else if a.flR.isM1 = true then
    (if FlankTagV9.m1Cost b.flL a.flR < 0 ∧ a.m1R = false then 2 else 0)
  else if FlankTagV9.mergeable a.flR b.flL = true ∧ ¬ Disjoint a.UR b.UL then 1
  else 0

open Classical in
/-- **`v9` base edge credit** of the junction between `a` and `b`: the `M1` cost at an unbroken
`M1` side, `juncW` at an unmerged non-`M1` junction, `0` otherwise. -/
noncomputable def wV9 (a b : ClassV9) : ℤ :=
  if b.flL.isM1 = true then
    (if FlankTagV9.m1Cost a.flR b.flL < 0 ∧ b.m1L = true then FlankTagV9.m1Cost a.flR b.flL
     else 0)
  else if a.flR.isM1 = true then
    (if FlankTagV9.m1Cost b.flL a.flR < 0 ∧ a.m1R = true then FlankTagV9.m1Cost b.flL a.flR
     else 0)
  else if FlankTagV9.mergeable a.flR b.flL = true ∧ ¬ Disjoint a.UR b.UL then 0
  else FlankTagV9.juncW a.flR b.flL

/-- Edge mode sequence of a classification. -/
noncomputable def emSeqV9 (C : OuterBoundary M.X) (classOf : Fin (numIntervals C) → ClassV9)
    (r : Fin (numIntervals C)) : ℕ :=
  emV9 (classOf r) (classOf (cycNext (numIntervals_pos C) r))

/-- Base edge credits of a classification. -/
noncomputable def wOrigV9 (C : OuterBoundary M.X) (classOf : Fin (numIntervals C) → ClassV9)
    (r : Fin (numIntervals C)) : ℤ :=
  wV9 (classOf r) (classOf (cycNext (numIntervals_pos C) r))

theorem emV9_le_two (a b : ClassV9) : emV9 a b ≤ 2 := by
  unfold emV9
  split_ifs <;> omega

theorem emSeqV9_lt_four (C : OuterBoundary M.X) (classOf : Fin (numIntervals C) → ClassV9)
    (r : Fin (numIntervals C)) : emSeqV9 C classOf r < 4 := by
  have := emV9_le_two (classOf r) (classOf (cycNext (numIntervals_pos C) r))
  unfold emSeqV9
  omega

/-- **Non-`M1` junctions:** a mergeable pair is `(em, w) = (0, juncW)` if unmerged and `(1, 0)`
if merged. -/
theorem v9_mergeable {a b : ClassV9} (hb : b.flL.isM1 = false) (ha : a.flR.isM1 = false)
    (hm : FlankTagV9.mergeable a.flR b.flL = true) :
    (Disjoint a.UR b.UL → emV9 a b = 0 ∧ wV9 a b = FlankTagV9.juncW a.flR b.flL) ∧
    (¬ Disjoint a.UR b.UL → emV9 a b = 1 ∧ wV9 a b = 0) := by
  refine ⟨fun hd => ?_, fun hd => ?_⟩ <;> simp [emV9, wV9, hb, ha, hm, hd]

/-- **Non-mergeable non-`M1` pairs** (`tau × tau`, `none × anything`): always `(0, 0)`. -/
theorem v9_not_mergeable {a b : ClassV9} (hb : b.flL.isM1 = false) (ha : a.flR.isM1 = false)
    (hm : FlankTagV9.mergeable a.flR b.flL = false) : emV9 a b = 0 ∧ wV9 a b = 0 := by
  have hj := FlankTagV9.juncW_of_not_mergeable hm
  constructor <;> simp [emV9, wV9, hb, ha, hm, hj]

/-- **`M1` corner on the right of the junction:** with a negative cost, `(0, cost)` if unbroken
and `(2, 0)` if broken; with a non-negative cost always `(0, 0)`. -/
theorem v9_m1_right {a b : ClassV9} (hb : b.flL.isM1 = true) :
    (FlankTagV9.m1Cost a.flR b.flL < 0 → b.m1L = true →
      emV9 a b = 0 ∧ wV9 a b = FlankTagV9.m1Cost a.flR b.flL) ∧
    (FlankTagV9.m1Cost a.flR b.flL < 0 → b.m1L = false → emV9 a b = 2 ∧ wV9 a b = 0) ∧
    (¬ FlankTagV9.m1Cost a.flR b.flL < 0 → emV9 a b = 0 ∧ wV9 a b = 0) := by
  refine ⟨fun hc hu => ?_, fun hc hu => ?_, fun hc => ?_⟩
  · constructor <;> simp [emV9, wV9, hb, hc, hu]
  · constructor <;> simp [emV9, wV9, hb, hc, hu]
  · constructor <;> simp [emV9, wV9, hb, hc]

/-- **`M1` corner on the left of the junction** (the right interval is not `M1`). -/
theorem v9_m1_left {a b : ClassV9} (hb : b.flL.isM1 = false) (ha : a.flR.isM1 = true) :
    (FlankTagV9.m1Cost b.flL a.flR < 0 → a.m1R = true →
      emV9 a b = 0 ∧ wV9 a b = FlankTagV9.m1Cost b.flL a.flR) ∧
    (FlankTagV9.m1Cost b.flL a.flR < 0 → a.m1R = false → emV9 a b = 2 ∧ wV9 a b = 0) ∧
    (¬ FlankTagV9.m1Cost b.flL a.flR < 0 → emV9 a b = 0 ∧ wV9 a b = 0) := by
  refine ⟨fun hc hu => ?_, fun hc hu => ?_, fun hc => ?_⟩
  · constructor <;> simp [emV9, wV9, hb, ha, hc, hu]
  · constructor <;> simp [emV9, wV9, hb, ha, hc, hu]
  · constructor <;> simp [emV9, wV9, hb, ha, hc]

/-- **`M1 × M1`: always `(0, 0)`.** -/
theorem v9_m1_m1 {a b : ClassV9} (hb : b.flL.isM1 = true) (ha : a.flR.isM1 = true) :
    emV9 a b = 0 ∧ wV9 a b = 0 := by
  have hc : FlankTagV9.m1Cost a.flR b.flL = 0 := by
    cases h1 : a.flR <;> cases h2 : b.flL <;> simp_all [FlankTagV9.isM1, FlankTagV9.m1Cost]
  constructor <;> simp [emV9, wV9, hb, hc]

/-! ### 1.4 Junction soundness -/

/-- **Junction case analysis of the `v9` table.** For any predicate `P` on junction certificates
containing every `JuncEdgeExt` certificate, `P` holds at the `v9` base credit provided it holds
at the unbroken `M1` junctions. -/
theorem junc_cases_v9 (classOf : Fin (numIntervals C) → ClassV9)
    (hok : ∀ r, ClassV9OK C r (classOf r)) (r : Fin (numIntervals C))
    (P : ℤ → Prop)
    (hext : ∀ w, JuncEdgeExt C r w (classOf r).slR
      (classOf (cycNext (numIntervals_pos C) r)).slL → P w)
    (hM1L : (classOf (cycNext (numIntervals_pos C) r)).flL.isM1 = true →
      FlankTagV9.m1Cost (classOf r).flR (classOf (cycNext (numIntervals_pos C) r)).flL < 0 →
      (classOf (cycNext (numIntervals_pos C) r)).m1L = true →
      P (FlankTagV9.m1Cost (classOf r).flR (classOf (cycNext (numIntervals_pos C) r)).flL))
    (hM1R : (classOf (cycNext (numIntervals_pos C) r)).flL.isM1 = false →
      (classOf r).flR.isM1 = true →
      FlankTagV9.m1Cost (classOf (cycNext (numIntervals_pos C) r)).flL (classOf r).flR < 0 →
      (classOf r).m1R = true →
      P (FlankTagV9.m1Cost (classOf (cycNext (numIntervals_pos C) r)).flL (classOf r).flR)) :
    P (wOrigV9 C classOf r) := by
  have hR0 := (hok r).hzone.hR0
  have hL0 := (hok (cycNext (numIntervals_pos C) r)).hzone.hL0
  have hz : P 0 := hext 0 (JuncEdgeExt.base (JuncEdge.zero hR0 hL0))
  unfold wOrigV9 wV9
  split_ifs with h1 h2 h3 h4 h5
  · exact hM1L h1 h2.1 h2.2
  · exact hz
  · exact hM1R (by simpa using h1) h3 h4.1 h4.2
  · exact hz
  · exact hz
  · by_cases hm : FlankTagV9.mergeable (classOf r).flR
        (classOf (cycNext (numIntervals_pos C) r)).flL = true
    · have hd : Disjoint (classOf r).UR (classOf (cycNext (numIntervals_pos C) r)).UL :=
        not_not.mp fun hnd => h5 ⟨hm, hnd⟩
      exact hext _ (juncEdgeExt_of_flanks (hok r).hflR
        (hok (cycNext (numIntervals_pos C) r)).hflL (fun _ _ => hd) hR0 hL0)
    · rw [FlankTagV9.juncW_of_not_mergeable (by simpa using hm)]
      exact hz

/-- **`JuncEdgeExt` certificate of every `v9` junction**, given the certificates of the unbroken
`M1` junctions (`m1_lo_v9_juncEdges`, `m1_hi_v9_juncEdges`). -/
theorem juncEdgeExt_of_classV9 (classOf : Fin (numIntervals C) → ClassV9)
    (hok : ∀ r, ClassV9OK C r (classOf r))
    (hM1L : ∀ r, (classOf (cycNext (numIntervals_pos C) r)).flL.isM1 = true →
      FlankTagV9.m1Cost (classOf r).flR (classOf (cycNext (numIntervals_pos C) r)).flL < 0 →
      (classOf (cycNext (numIntervals_pos C) r)).m1L = true →
      JuncEdgeExt C r
        (FlankTagV9.m1Cost (classOf r).flR (classOf (cycNext (numIntervals_pos C) r)).flL)
        (classOf r).slR (classOf (cycNext (numIntervals_pos C) r)).slL)
    (hM1R : ∀ r, (classOf (cycNext (numIntervals_pos C) r)).flL.isM1 = false →
      (classOf r).flR.isM1 = true →
      FlankTagV9.m1Cost (classOf (cycNext (numIntervals_pos C) r)).flL (classOf r).flR < 0 →
      (classOf r).m1R = true →
      JuncEdgeExt C r
        (FlankTagV9.m1Cost (classOf (cycNext (numIntervals_pos C) r)).flL (classOf r).flR)
        (classOf r).slR (classOf (cycNext (numIntervals_pos C) r)).slL)
    (r : Fin (numIntervals C)) :
    JuncEdgeExt C r (wOrigV9 C classOf r) (classOf r).slR
      (classOf (cycNext (numIntervals_pos C) r)).slL :=
  junc_cases_v9 classOf hok r
    (fun w => JuncEdgeExt C r w (classOf r).slR (classOf (cycNext (numIntervals_pos C) r)).slL)
    (fun _ h => h) (hM1L r) (hM1R r)

/-- **Raw `hedge0` inequality of every `v9` junction**, given the raw inequalities of the
unbroken `M1` junctions (`m1_lo_v9_raw`, `m1_hi_v9_raw`: any `1τ` reserve `≤ 336`). -/
theorem hedge0_of_classV9 (classOf : Fin (numIntervals C) → ClassV9)
    (hok : ∀ r, ClassV9OK C r (classOf r))
    (hM1L : ∀ r, (classOf (cycNext (numIntervals_pos C) r)).flL.isM1 = true →
      FlankTagV9.m1Cost (classOf r).flR (classOf (cycNext (numIntervals_pos C) r)).flL < 0 →
      (classOf (cycNext (numIntervals_pos C) r)).m1L = true →
      -((FlankTagV9.m1Cost (classOf r).flR
          (classOf (cycNext (numIntervals_pos C) r)).flL : ℤ) : ℝ) * ddeg ≤
        (classOf r).slR + (classOf (cycNext (numIntervals_pos C) r)).slL)
    (hM1R : ∀ r, (classOf (cycNext (numIntervals_pos C) r)).flL.isM1 = false →
      (classOf r).flR.isM1 = true →
      FlankTagV9.m1Cost (classOf (cycNext (numIntervals_pos C) r)).flL (classOf r).flR < 0 →
      (classOf r).m1R = true →
      -((FlankTagV9.m1Cost (classOf (cycNext (numIntervals_pos C) r)).flL
          (classOf r).flR : ℤ) : ℝ) * ddeg ≤
        (classOf r).slR + (classOf (cycNext (numIntervals_pos C) r)).slL)
    (r : Fin (numIntervals C)) :
    -((wOrigV9 C classOf r : ℤ) : ℝ) * ddeg ≤
      (classOf r).slR + (classOf (cycNext (numIntervals_pos C) r)).slL :=
  junc_cases_v9 classOf hok r
    (fun w => -((w : ℤ) : ℝ) * ddeg ≤
      (classOf r).slR + (classOf (cycNext (numIntervals_pos C) r)).slL)
    (fun _ h => h.hedge0) (hM1L r) (hM1R r)

/-! ### 1.5 The master builders -/

/-- **`M1` junction supply, `JuncEdgeExt` form:** every unbroken `M1` junction with a negative
cost carries a `JuncEdgeExt` certificate at that cost (`m1_lo_v9_junctions`,
`m1_hi_v9_junctions`, fields `extL` / `extR`). -/
def M1ExtSupply (C : OuterBoundary M.X) (classOf : Fin (numIntervals C) → ClassV9) : Prop :=
  (∀ r, (classOf (cycNext (numIntervals_pos C) r)).flL.isM1 = true →
    FlankTagV9.m1Cost (classOf r).flR (classOf (cycNext (numIntervals_pos C) r)).flL < 0 →
    (classOf (cycNext (numIntervals_pos C) r)).m1L = true →
    JuncEdgeExt C r
      (FlankTagV9.m1Cost (classOf r).flR (classOf (cycNext (numIntervals_pos C) r)).flL)
      (classOf r).slR (classOf (cycNext (numIntervals_pos C) r)).slL) ∧
  (∀ r, (classOf (cycNext (numIntervals_pos C) r)).flL.isM1 = false →
    (classOf r).flR.isM1 = true →
    FlankTagV9.m1Cost (classOf (cycNext (numIntervals_pos C) r)).flL (classOf r).flR < 0 →
    (classOf r).m1R = true →
    JuncEdgeExt C r
      (FlankTagV9.m1Cost (classOf (cycNext (numIntervals_pos C) r)).flL (classOf r).flR)
      (classOf r).slR (classOf (cycNext (numIntervals_pos C) r)).slL)

/-- **`M1` junction supply, raw form:** every unbroken `M1` junction with a negative cost
satisfies the raw edge inequality (`m1_lo_v9_junctions`, `m1_hi_v9_junctions`, fields `rawL` /
`rawR`: any `1τ` reserve `≤ 336`). -/
def M1RawSupply (C : OuterBoundary M.X) (classOf : Fin (numIntervals C) → ClassV9) : Prop :=
  (∀ r, (classOf (cycNext (numIntervals_pos C) r)).flL.isM1 = true →
    FlankTagV9.m1Cost (classOf r).flR (classOf (cycNext (numIntervals_pos C) r)).flL < 0 →
    (classOf (cycNext (numIntervals_pos C) r)).m1L = true →
    -((FlankTagV9.m1Cost (classOf r).flR
        (classOf (cycNext (numIntervals_pos C) r)).flL : ℤ) : ℝ) * ddeg ≤
      (classOf r).slR + (classOf (cycNext (numIntervals_pos C) r)).slL) ∧
  (∀ r, (classOf (cycNext (numIntervals_pos C) r)).flL.isM1 = false →
    (classOf r).flR.isM1 = true →
    FlankTagV9.m1Cost (classOf (cycNext (numIntervals_pos C) r)).flL (classOf r).flR < 0 →
    (classOf r).m1R = true →
    -((FlankTagV9.m1Cost (classOf (cycNext (numIntervals_pos C) r)).flL
        (classOf r).flR : ℤ) : ℝ) * ddeg ≤
      (classOf r).slR + (classOf (cycNext (numIntervals_pos C) r)).slL)

/-- The `JuncEdgeExt` supply implies the raw supply. -/
theorem M1ExtSupply.raw {classOf : Fin (numIntervals C) → ClassV9}
    (h : M1ExtSupply C classOf) : M1RawSupply C classOf :=
  ⟨fun r h1 h2 h3 => (h.1 r h1 h2 h3).hedge0, fun r h1 h2 h3 h4 => (h.2 r h1 h2 h3 h4).hedge0⟩

/-- A classification without `M1` tags of negative cost needs no `M1` supply. -/
theorem m1ExtSupply_of_no_m1 {classOf : Fin (numIntervals C) → ClassV9}
    (hL : ∀ r, (classOf r).flL.isM1 = false) (hR : ∀ r, (classOf r).flR.isM1 = false) :
    M1ExtSupply C classOf :=
  ⟨fun r h => absurd h (by rw [hL]; simp), fun r _ h => absurd h (by rw [hR]; simp)⟩

/-- Post-processing shared by both master builders: node geometry on non-sinks and truthful
anchors. -/
private theorem v9_post {classOf : Fin (numIntervals C) → ClassV9}
    {rightAnc leftAnc : ℕ → ℕ} {W_node : ℕ → ℤ} {nodeGeom : ℕ → GeomBlockSpec}
    {isSink : ℕ → Bool}
    (hok : ∀ r, ClassV9OK C r (classOf r))
    (hagree : ∀ r, SpecAgreesV9 W_node rightAnc leftAnc nodeGeom isSink (classOf r))
    (A : OuterAssignment M C) (hI : A.I = (fun r => (classOf r).nodeId))
    (hRa : A.rightAnc = rightAnc) (hLa : A.leftAnc = leftAnc) :
    (∀ r, isSink (A.I r) = false → IntervalNodeOK C (nodeGeom (A.I r)) r) ∧
    (∀ r, A.rightAnc (A.I r) = 1 → RightAnchorOK C r) ∧
    (∀ r, A.leftAnc (A.I r) = 1 → LeftAnchorOK C r) := by
  have hIr : ∀ r, A.I r = (classOf r).nodeId := fun r => congrFun hI r
  refine ⟨?_, ?_, ?_⟩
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

/-- **Master builder (`exists_outerAssignment_of_v9_class`).** A sound `v9` classification
(`ClassV9OK` on every interval), table agreement (`SpecAgreesV9`) and the `JuncEdgeExt`
certificates of the unbroken `M1` junctions give — by `OuterLawA.exists_outerAssignment_of_lawA`
— an `OuterAssignment` with
* `A.I r = (classOf r).nodeId`, `A.emSeq = emSeqV9 C classOf` (the exact `v9` edge modes), the
  table anchors and weights,
* `A.w_e r = min 0 (wOrigV9 C classOf r + (Δ r - bLo r) + bHi (cycNext r))` for realized flank
  bins `(bLo r, bHi r) ∈ bins r`,
* `IntervalNodeOK` on every non-sink interval and truthful `tri4` anchors,
so that `OuterNodeSpec.ruleWindowGeom_of_occurrence` applies to `A` directly. -/
theorem exists_outerAssignment_of_v9_class (C : OuterBoundary M.X)
    (classOf : Fin (numIntervals C) → ClassV9)
    (rightAnc leftAnc : ℕ → ℕ) (W_node : ℕ → ℤ) (nodeGeom : ℕ → GeomBlockSpec)
    (isSink : ℕ → Bool)
    (hR_lt : ∀ n, rightAnc n < 4)
    (hok : ∀ r, ClassV9OK C r (classOf r))
    (hagree : ∀ r, SpecAgreesV9 W_node rightAnc leftAnc nodeGeom isSink (classOf r))
    (hM1 : M1ExtSupply C classOf) :
    ∃ (bLo bHi : Fin (numIntervals C) → ℤ) (A : OuterAssignment M C),
      (∀ r, (bLo r, bHi r) ∈ (classOf r).bins) ∧
      (∀ r, FlankBinOK (classOf r).Δ (bLo r) (bHi r) (classOf r).slL) ∧
      A.I = (fun r => (classOf r).nodeId) ∧ A.emSeq = emSeqV9 C classOf ∧
      A.rightAnc = rightAnc ∧ A.leftAnc = leftAnc ∧ A.W_node = W_node ∧
      (∀ r, A.w_e r = min 0 (wOrigV9 C classOf r + ((classOf r).Δ - bLo r) +
        bHi (cycNext (numIntervals_pos C) r))) ∧
      (∀ r, isSink (A.I r) = false → IntervalNodeOK C (nodeGeom (A.I r)) r) ∧
      (∀ r, A.rightAnc (A.I r) = 1 → RightAnchorOK C r) ∧
      (∀ r, A.leftAnc (A.I r) = 1 → LeftAnchorOK C r) := by
  obtain ⟨bLo, bHi, A, hb, hfb, hI, hE, hRa, hLa, hW, hwe⟩ :=
    exists_outerAssignment_of_lawA C (fun r => (classOf r).nodeId) (emSeqV9 C classOf)
      rightAnc leftAnc W_node (fun r => (classOf r).W_lo) (wOrigV9 C classOf)
      (fun r => (classOf r).Δ) (fun r => (classOf r).bins)
      (fun r => (classOf r).slL) (fun r => (classOf r).slR)
      (fun r => (hagree r).hid) (fun r => emSeqV9_lt_four C classOf r) hR_lt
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
      (juncEdgeExt_of_classV9 classOf hok hM1.1 hM1.2)
  obtain ⟨p1, p2, p3⟩ := v9_post hok hagree A hI hRa hLa
  exact ⟨bLo, bHi, A, hb, hfb, hI, hE, hRa, hLa, hW, hwe, p1, p2, p3⟩

/-- **Master builder, raw `M1` supply (`exists_outerAssignment_of_v9_class_raw`).** Same
conclusion as `exists_outerAssignment_of_v9_class`, with the unbroken `M1` junctions supplied as
raw edge inequalities (needed for `1τ` reserves other than `335`, e.g. the `336` of the `ch2A`
`d2b` classes) — by `OuterV6Classes.exists_outerAssignment_of_flankBins`. -/
theorem exists_outerAssignment_of_v9_class_raw (C : OuterBoundary M.X)
    (classOf : Fin (numIntervals C) → ClassV9)
    (rightAnc leftAnc : ℕ → ℕ) (W_node : ℕ → ℤ) (nodeGeom : ℕ → GeomBlockSpec)
    (isSink : ℕ → Bool)
    (hR_lt : ∀ n, rightAnc n < 4)
    (hok : ∀ r, ClassV9OK C r (classOf r))
    (hagree : ∀ r, SpecAgreesV9 W_node rightAnc leftAnc nodeGeom isSink (classOf r))
    (hM1 : M1RawSupply C classOf) :
    ∃ (bLo bHi : Fin (numIntervals C) → ℤ) (A : OuterAssignment M C),
      (∀ r, (bLo r, bHi r) ∈ (classOf r).bins) ∧
      (∀ r, FlankBinOK (classOf r).Δ (bLo r) (bHi r) (classOf r).slL) ∧
      A.I = (fun r => (classOf r).nodeId) ∧ A.emSeq = emSeqV9 C classOf ∧
      A.rightAnc = rightAnc ∧ A.leftAnc = leftAnc ∧ A.W_node = W_node ∧
      (∀ r, A.w_e r = min 0 (wOrigV9 C classOf r + ((classOf r).Δ - bLo r) +
        bHi (cycNext (numIntervals_pos C) r))) ∧
      (∀ r, isSink (A.I r) = false → IntervalNodeOK C (nodeGeom (A.I r)) r) ∧
      (∀ r, A.rightAnc (A.I r) = 1 → RightAnchorOK C r) ∧
      (∀ r, A.leftAnc (A.I r) = 1 → LeftAnchorOK C r) := by
  obtain ⟨bLo, bHi, A, hb, hfb, hI, hE, hRa, hLa, hW, hwe⟩ :=
    exists_outerAssignment_of_flankBins C (fun r => (classOf r).nodeId) (emSeqV9 C classOf)
      rightAnc leftAnc W_node (fun r => (classOf r).W_lo) (wOrigV9 C classOf)
      (fun r => (classOf r).Δ) (fun r => (classOf r).bins)
      (fun r => (classOf r).slL) (fun r => (classOf r).slR)
      (fun r => (hagree r).hid) (fun r => emSeqV9_lt_four C classOf r) hR_lt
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
      (fun r => (hagree r).hW) (fun r => (hok r).hzone.hL0) (fun r => (hok r).hzone.hR0)
      (fun r => (hok r).hΔ) (fun r => (hok r).hcov)
      (fun r => (hok r).hzone.hzone) (fun r => (hok r).hhiT)
      (hedge0_of_classV9 classOf hok hM1.1 hM1.2)
  obtain ⟨p1, p2, p3⟩ := v9_post hok hagree A hI hRa hLa
  exact ⟨bLo, bHi, A, hb, hfb, hI, hE, hRa, hLa, hW, hwe, p1, p2, p3⟩

/-- **Rule windows of a `v9` classification:** every occurrence of a sink-free rule with
`la, ra ≤ 1` in the node sequence of a sound `v9` classification (with its exact `v9` edge
modes) yields `RuleWindowGeom` and both anchor degree bounds
(`OuterNodeSpec.ruleWindowGeom_of_occurrence` with all hypotheses discharged by `ClassV9OK` /
`SpecAgreesV9`). -/
theorem ruleWindowGeom_of_v9_class (C : OuterBoundary M.X)
    (classOf : Fin (numIntervals C) → ClassV9)
    (rightAnc leftAnc : ℕ → ℕ) (W_node : ℕ → ℤ) (nodeGeom : ℕ → GeomBlockSpec)
    (isSink : ℕ → Bool)
    (hok : ∀ r, ClassV9OK C r (classOf r))
    (hagree : ∀ r, SpecAgreesV9 W_node rightAnc leftAnc nodeGeom isSink (classOf r))
    {rEnd : Fin (numIntervals C)} {rule : RuleSpec}
    (hocc : RuleOccursEndingAt (numIntervals_pos C) (fun r => (classOf r).nodeId)
      (emSeqV9 C classOf) rightAnc leftAnc rEnd rule)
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
  refine ruleWindowGeom_of_occurrence nodeGeom (fun r => (classOf r).nodeId) (emSeqV9 C classOf)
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

/-! ### 1.6 The `M1` junction side certificates -/

/-- Side kind an `M1` corner sees for the flank tag of its neighbor: `free` for `plain` (`R_free`
/ `L_free` / Law A), `oneTau` for `oneTau ρ`, `none` otherwise. -/
def sideOf : FlankTagV9 → M1Side
  | .plain => M1Side.free
  | .oneTau _ => M1Side.oneTau
  | _ => M1Side.none

/-- Reserve kept by the neighbor node itself (`ρ` for `oneTau ρ`, `0` otherwise). -/
def reserveOf : FlankTagV9 → ℤ
  | .oneTau ρ => ρ
  | _ => 0

/-- Total left / right concavity (tenth-degrees) an `M1_lo` corner certifies on a side:
`290` for a free side, `546 = 210 + 336` for a `1τ` side. -/
def capLo : M1Side → ℤ
  | .none => 0
  | .free => 290
  | .oneTau => 546

/-- Total concavity an `M1_hi` corner certifies on a side: `140` (free), `396 = 60 + 336`
(`1τ`). -/
def capHi : M1Side → ℤ
  | .none => 0
  | .free => 140
  | .oneTau => 396

/-- **`M1_lo` split with the `336` caps:** `dm1 ≤ 17°`, any realized side kinds (classical or
Law A): slacks `slL, slR ≥ 0` with `ZoneCert C r 0 slL slR` (zero double counting) and
`capLo`-credits on both sides simultaneously. -/
theorem m1_lo_cap_credits {rL : Fin (numIntervals C)}
    (hr : cycNext (numIntervals_pos C) rL = r) (h : M1Corner C r)
    (hdm : m1Delta C r ≤ (170 : ℝ) * ddeg)
    {kL kR : M1Side} {eL eR : ℝ} (hsL : M1LeftSideExt C rL kL eL)
    (hsR : M1RightSideExt C r kR eR) :
    ∃ slL slR : ℝ, ZoneCert C r 0 slL slR ∧
      (capLo kL : ℝ) * ddeg ≤ eL + slL ∧ (capLo kR : ℝ) * ddeg ≤ slR + eR := by
  have hdd := ddeg_pos
  have hdm3 : m1Delta C r ≤ Real.pi / 3 := by rw [pi_div_three_eq_ddeg]; linarith
  have hdm6 : m1Delta C r ≤ Real.pi / 6 := by rw [pi_div_six_eq_ddeg]; linarith
  obtain ⟨hL0, hLa, hL5⟩ := hsL.sideBound hr h hdm3
  obtain ⟨hR0, hRa, hR5⟩ := hsR.sideBound h hdm3
  obtain ⟨slL, slR, h1, h2, h3, h4, h5⟩ := m1_split_core (cM := 0) (dmax := 170)
    (cL := capLo kL) (cR := capLo kR)
    (by push_cast; linarith [h.delta_nonneg]) (by push_cast; linarith) hL0 hR0 hLa hRa
    ((h.angle_dichotomy hdm6).imp hL5 hR5)
    (by cases kL <;> simp [capLo, M1Side.allD])
    (by cases kR <;> simp [capLo, M1Side.allD])
    (by cases kL <;> cases kR <;> simp [capLo, M1Side.allD, M1Side.d105])
  refine ⟨slL, slR, ⟨h1, h2, ?_⟩, h4, h5⟩
  rw [intervalTurn_eq_neg_m1Delta h.hlen]
  push_cast at h3 ⊢
  linarith

/-- **`M1_hi` split with the `336` caps:** `17° ≤ dm1 ≤ 30°`, `ZoneCert C r (-170) slL slR` and
`capHi`-credits on both sides simultaneously. -/
theorem m1_hi_cap_credits {rL : Fin (numIntervals C)}
    (hr : cycNext (numIntervals_pos C) rL = r) (h : M1Corner C r)
    (hdm_lo : (170 : ℝ) * ddeg ≤ m1Delta C r) (hdm_hi : m1Delta C r ≤ (300 : ℝ) * ddeg)
    {kL kR : M1Side} {eL eR : ℝ} (hsL : M1LeftSideExt C rL kL eL)
    (hsR : M1RightSideExt C r kR eR) :
    ∃ slL slR : ℝ, ZoneCert C r (-170) slL slR ∧
      (capHi kL : ℝ) * ddeg ≤ eL + slL ∧ (capHi kR : ℝ) * ddeg ≤ slR + eR := by
  have hdd := ddeg_pos
  have hdm3 : m1Delta C r ≤ Real.pi / 3 := by rw [pi_div_three_eq_ddeg]; linarith
  have hdm6 : m1Delta C r ≤ Real.pi / 6 := by rw [pi_div_six_eq_ddeg]; linarith
  obtain ⟨hL0, hLa, hL5⟩ := hsL.sideBound hr h hdm3
  obtain ⟨hR0, hRa, hR5⟩ := hsR.sideBound h hdm3
  obtain ⟨slL, slR, h1, h2, h3, h4, h5⟩ := m1_split_core (cM := 170) (dmax := 300)
    (cL := capHi kL) (cR := capHi kR)
    (by push_cast; linarith) (by push_cast; linarith) hL0 hR0 hLa hRa
    ((h.angle_dichotomy hdm6).imp hL5 hR5)
    (by cases kL <;> simp [capHi, M1Side.allD])
    (by cases kR <;> simp [capHi, M1Side.allD])
    (by cases kL <;> cases kR <;> simp [capHi, M1Side.allD, M1Side.d105])
  refine ⟨slL, slR, ⟨h1, h2, ?_⟩, h4, h5⟩
  rw [intervalTurn_eq_neg_m1Delta h.hlen]
  push_cast at h3 ⊢
  linarith

/-- **Both junction certificates of an `M1` corner `r`** (left neighbor `rL`) with tag `tag`,
realized side kinds `kL`, `kR` consuming `eL`, `eR`, and corner slacks `slL`, `slR`:
* `extL` / `extR`: `JuncEdgeExt` certificates at the exact `v9` cost `m1Cost t tag` for every
  neighbor tag `t` of the realized kind whose node exposes `e - reserve * ddeg` (reserve `335`
  for a `1τ` side);
* `rawL` / `rawR`: the raw edge inequality for ANY neighbor reserve `≤ 336`. -/
structure M1JuncV9 (C : OuterBoundary M.X) (rL r : Fin (numIntervals C)) (tag : FlankTagV9)
    (kL kR : M1Side) (eL eR slL slR : ℝ) : Prop where
  extL : ∀ (t : FlankTagV9) (sR : ℝ), sideOf t = kL → eL - (kL.reserve : ℝ) * ddeg ≤ sR →
    JuncEdgeExt C rL (FlankTagV9.m1Cost t tag) sR slL
  extR : ∀ (t : FlankTagV9) (sL : ℝ), sideOf t = kR → eR - (kR.reserve : ℝ) * ddeg ≤ sL →
    JuncEdgeExt C r (FlankTagV9.m1Cost t tag) slR sL
  rawL : ∀ (t : FlankTagV9) (sR : ℝ), sideOf t = kL → reserveOf t ≤ 336 →
    eL - (reserveOf t : ℝ) * ddeg ≤ sR →
    -((FlankTagV9.m1Cost t tag : ℤ) : ℝ) * ddeg ≤ sR + slL
  rawR : ∀ (t : FlankTagV9) (sL : ℝ), sideOf t = kR → reserveOf t ≤ 336 →
    eR - (reserveOf t : ℝ) * ddeg ≤ sL →
    -((FlankTagV9.m1Cost t tag : ℤ) : ℝ) * ddeg ≤ slR + sL

/-- Junction certificates from cap credits (shared by `M1_lo` and `M1_hi`). -/
theorem m1JuncV9_of_caps {rL : Fin (numIntervals C)}
    (hr : cycNext (numIntervals_pos C) rL = r) (h : M1Corner C r)
    {kL kR : M1Side} {eL eR slL slR : ℝ} {tag : FlankTagV9} {cred cap : M1Side → ℤ}
    (hsL : M1LeftSideExt C rL kL eL) (hsR : M1RightSideExt C r kR eR)
    (hcost : ∀ t, FlankTagV9.m1Cost t tag = -(cred (sideOf t)))
    (hcap : ∀ t, reserveOf t ≤ 336 → cred (sideOf t) + reserveOf t ≤ cap (sideOf t))
    (hcapk : ∀ k : M1Side, cred k + k.reserve ≤ cap k)
    (hL : (cap kL : ℝ) * ddeg ≤ eL + slL) (hR : (cap kR : ℝ) * ddeg ≤ slR + eR) :
    M1JuncV9 C rL r tag kL kR eL eR slL slR := by
  have hdd := ddeg_pos
  have cast_le : ∀ {a b : ℤ}, a ≤ b → (a : ℝ) * ddeg ≤ (b : ℝ) * ddeg := fun hab =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hab) hdd.le
  subst hr
  refine ⟨fun t sR ht hs => ?_, fun t sL ht hs => ?_, fun t sR ht hρ hs => ?_,
    fun t sL ht hρ hs => ?_⟩
  · rw [hcost t, ht]
    exact JuncEdgeExt.sideM1 h hsL (le_trans (cast_le (hcapk kL)) hL) hs
  · rw [hcost t, ht]
    exact JuncEdgeExt.m1Side h hsR (le_trans (cast_le (hcapk kR)) hR) hs
  · have h1 := cast_le (hcap t hρ)
    rw [ht] at h1
    rw [hcost t, ht]
    push_cast at h1 ⊢
    linarith
  · have h1 := cast_le (hcap t hρ)
    rw [ht] at h1
    rw [hcost t, ht]
    push_cast at h1 ⊢
    linarith

/-- **`M1_lo` / `M1_lo_hiT` corners (`dm1 ≤ 17°`, `W_lo = 0`):** for ANY realized side kinds
(against `plain` = `R_free` / `L_free` / Law A, against `oneTau`, or nothing) there are slacks
`slL, slR ≥ 0` with `ZoneCert C r 0 slL slR` and BOTH adjacent junction certificates at the exact
costs `-290` (plain) / `-210` (`1τ`) / `0`. -/
theorem m1_lo_v9_junctions {rL : Fin (numIntervals C)}
    (hr : cycNext (numIntervals_pos C) rL = r) (h : M1Corner C r)
    (hdm : m1Delta C r ≤ (170 : ℝ) * ddeg)
    {kL kR : M1Side} {eL eR : ℝ} (hsL : M1LeftSideExt C rL kL eL)
    (hsR : M1RightSideExt C r kR eR) :
    ∃ slL slR : ℝ, ZoneCert C r 0 slL slR ∧
      M1JuncV9 C rL r FlankTagV9.m1Lo kL kR eL eR slL slR := by
  obtain ⟨slL, slR, hz, hL, hR⟩ := m1_lo_cap_credits hr h hdm hsL hsR
  refine ⟨slL, slR, hz, m1JuncV9_of_caps hr h (cred := M1Side.creditLo) (cap := capLo) hsL hsR
    (fun t => ?_) (fun t hρ => ?_) (fun k => ?_) hL hR⟩
  · cases t <;> simp [FlankTagV9.m1Cost, FlankTagV9.m1Lo, sideOf, M1Side.creditLo]
  · cases t <;> simp [sideOf, reserveOf, M1Side.creditLo, capLo] at hρ ⊢
    omega
  · cases k <;> simp [M1Side.creditLo, M1Side.reserve, capLo]

/-- **`M1_hi` corners (`17° ≤ dm1 ≤ 30°`, `W_lo = -170`):** slacks with
`ZoneCert C r (-170) slL slR` and BOTH adjacent junction certificates at the exact costs `-140`
(plain) / `-60` (`1τ`) / `0`. -/
theorem m1_hi_v9_junctions {rL : Fin (numIntervals C)}
    (hr : cycNext (numIntervals_pos C) rL = r) (h : M1Corner C r)
    (hdm_lo : (170 : ℝ) * ddeg ≤ m1Delta C r) (hdm_hi : m1Delta C r ≤ (300 : ℝ) * ddeg)
    {kL kR : M1Side} {eL eR : ℝ} (hsL : M1LeftSideExt C rL kL eL)
    (hsR : M1RightSideExt C r kR eR) :
    ∃ slL slR : ℝ, ZoneCert C r (-170) slL slR ∧
      M1JuncV9 C rL r FlankTagV9.m1Hi kL kR eL eR slL slR := by
  obtain ⟨slL, slR, hz, hL, hR⟩ := m1_hi_cap_credits hr h hdm_lo hdm_hi hsL hsR
  refine ⟨slL, slR, hz, m1JuncV9_of_caps hr h (cred := M1Side.creditHi) (cap := capHi) hsL hsR
    (fun t => ?_) (fun t hρ => ?_) (fun k => ?_) hL hR⟩
  · cases t <;> simp [FlankTagV9.m1Cost, FlankTagV9.m1Hi, sideOf, M1Side.creditHi]
  · cases t <;> simp [sideOf, reserveOf, M1Side.creditHi, capHi] at hρ ⊢
    omega
  · cases k <;> simp [M1Side.creditHi, M1Side.reserve, capHi]

/-- Every side of an `M1` corner can be left unrealized (`none`, credit `0`: `em = 2` or no
flank). -/
theorem m1LeftSideExt_none (rL : Fin (numIntervals C)) : M1LeftSideExt C rL M1Side.none 0 :=
  M1LeftSideExt.base (show M1LeftSide C rL M1Side.none 0 from rfl)

theorem m1RightSideExt_none (r : Fin (numIntervals C)) : M1RightSideExt C r M1Side.none 0 :=
  M1RightSideExt.base (show M1RightSide C r M1Side.none 0 from rfl)

/-- **`M1_lo_h2_hiT` (`6° ≤ dm1 < 17°`, `W_lo = 0`, `Δ = 60`, `bins = [(0, 60)]`):** the pure
`hiT` bound `intervalTurn ≤ (0 - 60) * ddeg` and the single-bin cover. -/
theorem m1_lo_hiT (h : IsM1Edge C r) (hd : (60 : ℝ) * ddeg ≤ m1Delta C r) :
    intervalTurn C r ≤ ((0 - 60 : ℤ) : ℝ) * ddeg ∧ RealBinsCover 60 [(0, 60)] := by
  refine ⟨?_, realBinsCover_single (by norm_num)⟩
  rw [h.intervalTurn_eq]
  push_cast
  linarith

/-- **`M1_h3` / `S4_m1` / `BIG_CW` and every non-corner `M1` edge:** the band weight with zero
slacks; with tag `m1Zero` every `M1` cost vanishes, so both junctions are `(em, w) = (0, 0)`. -/
theorem m1_zero_class (h : IsM1Edge C r) {b : M1Band} (hb : b.In (m1Delta C r)) :
    ZoneCert C r b.W 0 0 ∧ intervalTurn C r ≤ ((b.Wlo - b.Δ : ℤ) : ℝ) * ddeg ∧
    ∀ t, FlankTagV9.m1Cost t FlankTagV9.m1Zero = 0 :=
  ⟨m1_band_zoneCert h hb, m1_band_hiT h hb, fun t => by cases t <;> rfl⟩

end Part1

/-! ## Part 3: zone certificates and flank realizations of the `v9` families -/

section Part3

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X} {r : Fin (numIntervals C)}

/-! ### 3.1 Certificates, exposed slacks and class records -/

/-- **Exposed slack** of a flank with consumed concavity `e` whose node keeps `ρ` tenth-degrees:
`max 0 (e - ρ * ddeg)`. -/
noncomputable def expo (e : ℝ) (ρ : ℤ) : ℝ := max 0 (e - (ρ : ℝ) * ddeg)

theorem expo_nonneg (e : ℝ) (ρ : ℤ) : 0 ≤ expo e ρ := le_max_left _ _

theorem le_expo (e : ℝ) (ρ : ℤ) : e - (ρ : ℝ) * ddeg ≤ expo e ρ := le_max_right _ _

theorem expo_zero {e : ℝ} (he : 0 ≤ e) : expo e 0 = e := by
  unfold expo
  push_cast
  rw [zero_mul, sub_zero]
  exact max_eq_right he

/-- **`v9` zone certificate with both flank realizations** — exactly the fields `hzone`, `hflL`,
`hflR` of `ClassV9OK`. -/
structure V9Cert (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (W : ℤ)
    (tL tR : FlankTagV9) (sL sR : ℝ) (V U : Finset Plane) : Prop where
  hzone : ZoneCert C r W sL sR
  hflL : LFlankOKV9 C r tL sL V
  hflR : RFlankOKV9 C r tR sR U

namespace V9Cert

variable {W : ℤ} {tL tR : FlankTagV9} {sL sR : ℝ} {V U : Finset Plane}

/-- Weights can be relaxed upwards. -/
theorem mono (h : V9Cert C r W tL tR sL sR V U) {W' : ℤ} (hW : W ≤ W') :
    V9Cert C r W' tL tR sL sR V U :=
  ⟨h.hzone.mono hW, h.hflL, h.hflR⟩

/-- Forget the left flank (`LF = False`). -/
theorem dropL (h : V9Cert C r W tL tR sL sR V U) : V9Cert C r W .none tR 0 sR ∅ U :=
  ⟨h.hzone.weaken (le_refl 0) h.hzone.hL0 h.hzone.hR0 (le_refl _), trivial, h.hflR⟩

/-- Forget the right flank (`RF = False`). -/
theorem dropR (h : V9Cert C r W tL tR sL sR V U) : V9Cert C r W tL .none sL 0 V ∅ :=
  ⟨h.hzone.weaken h.hzone.hL0 (le_refl _) (le_refl 0) h.hzone.hR0, h.hflL, trivial⟩

/-- A bare zone certificate (no flanks). -/
theorem of_zone (h : ZoneCert C r W sL sR) : V9Cert C r W .none .none sL sR ∅ ∅ :=
  ⟨h, trivial, trivial⟩

/-- A bare turn bound. -/
theorem of_turn_le (h : intervalTurn C r ≤ (W : ℝ) * ddeg) :
    V9Cert C r W .none .none 0 0 ∅ ∅ :=
  of_zone (ZoneCert.of_turn_le h)

/-- A tautological `T_eff` band: `a * ddeg ≤ intTEff C r` gives weight `600 - a`. -/
theorem of_intTEff_ge (a : ℤ) (hW : 600 - a ≤ W) (h : (a : ℝ) * ddeg ≤ intTEff C r) :
    V9Cert C r W .none .none 0 0 ∅ ∅ :=
  of_zone (ZoneCert.of_intTEff_ge a hW h)

end V9Cert

/-- The class record of a certificate. -/
noncomputable def mkClassV9 (n : ℕ) (W Δ : ℤ) (bins : List (ℤ × ℤ)) (tL tR : FlankTagV9)
    (sL sR : ℝ) (V U : Finset Plane) (m1L m1R sink : Bool) (la ra : ℕ) (g : GeomBlockSpec) :
    ClassV9 where
  nodeId := n
  W_lo := W
  Δ := Δ
  bins := bins
  flL := tL
  flR := tR
  slL := sL
  slR := sR
  UL := V
  UR := U
  m1L := m1L
  m1R := m1R
  isSink := sink
  leftAnc := la
  rightAnc := ra
  geom := g

/-- **The `hiT` split of a base weight:** the tautological band
`(600 - W + Δ) * ddeg ≤ intTEff C r` is the pure turn bound at `W - Δ` (all `_hiT`, `_T60`,
`_T75`, `_T90`, `_T120` twins). -/
theorem hiT_of_intTEff_ge {W Δ : ℤ} (hT : ((600 - W + Δ : ℤ) : ℝ) * ddeg ≤ intTEff C r) :
    intervalTurn C r ≤ ((W - Δ : ℤ) : ℝ) * ddeg := by
  have h0 := turn_le_of_intTEff_ge C r (600 - W + Δ) hT
  rwa [show (600 : ℤ) - (600 - W + Δ) = W - Δ by ring] at h0

/-- **`ClassV9OK` from a certificate and a `hiT` split:** base certificate at `W`, excess
`Δ ≥ 0` with a real bin cover, the band `(600 - W + Δ) * ddeg ≤ intTEff C r`, node geometry on
non-sinks and truthful anchors. -/
theorem V9Cert.classOK {W : ℤ} {tL tR : FlankTagV9} {sL sR : ℝ} {V U : Finset Plane}
    (h : V9Cert C r W tL tR sL sR V U) {n : ℕ} {Δ : ℤ} {bins : List (ℤ × ℤ)}
    {m1L m1R sink : Bool} {la ra : ℕ} {g : GeomBlockSpec}
    (hΔ : 0 ≤ Δ) (hcov : RealBinsCover Δ bins)
    (hT : ((600 - W + Δ : ℤ) : ℝ) * ddeg ≤ intTEff C r)
    (hlo : -900 ≤ W - Δ) (hhi : W - Δ ≤ 600)
    (hg : sink = false → IntervalNodeOK C g r)
    (hLA : la = 1 → LeftAnchorOK C r) (hRA : ra = 1 → RightAnchorOK C r) :
    ClassV9OK C r (mkClassV9 n W Δ bins tL tR sL sR V U m1L m1R sink la ra g) where
  hzone := h.hzone
  hΔ := hΔ
  hcov := hcov
  hhiT := hiT_of_intTEff_ge hT
  hW_lo := hlo
  hW_hi := hhi
  hflL := h.hflL
  hflR := h.hflR
  hgeom := hg
  hLA := hLA
  hRA := hRA

/-- **`ClassV9OK` of a base node (`Δ = 0`, `bins = [(0, 0)]`).** -/
theorem V9Cert.classOK_base {W : ℤ} {tL tR : FlankTagV9} {sL sR : ℝ} {V U : Finset Plane}
    (h : V9Cert C r W tL tR sL sR V U) {n : ℕ} {m1L m1R sink : Bool} {la ra : ℕ}
    {g : GeomBlockSpec} (hlo : -900 ≤ W) (hhi : W ≤ 600)
    (hg : sink = false → IntervalNodeOK C g r)
    (hLA : la = 1 → LeftAnchorOK C r) (hRA : ra = 1 → RightAnchorOK C r) :
    ClassV9OK C r (mkClassV9 n W 0 [(0, 0)] tL tR sL sR V U m1L m1R sink la ra g) :=
  h.classOK (le_refl 0) (realBinsCover_single (le_refl 0))
    (by rw [add_zero]; exact h.hzone.intTEff_ge) (by omega) (by omega) hg hLA hRA

/-! ### 3.2 Flank packages and interior credits -/

lemma win_zero (lo : ℕ) : win C r lo 0 = ∅ :=
  Finset.eq_empty_of_forall_notMem fun j hj => by
    have := mem_win.mp hj
    omega

/-- **Left `v9` flank package:** tag `t` realized on the first `len` interior vertices with
consumed concavity `e ≥ a ≥ 0`, of which the node keeps `ρ` tenth-degrees; the exposed slack is
`expo e ρ`. -/
structure LFlankV9 (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (t : FlankTagV9)
    (len : ℕ) (e a : ℝ) (ρ : ℤ) (V : Finset Plane) : Prop where
  hcred : ConcCredit C r (win C r 0 len) e
  ha0 : 0 ≤ a
  ha : a ≤ e
  hok : LFlankOKV9 C r t (expo e ρ) V

/-- **Right `v9` flank package:** tag `t` realized on the interior vertices `[lo, lo + len)`. -/
structure RFlankV9 (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (t : FlankTagV9)
    (lo len : ℕ) (e a : ℝ) (ρ : ℤ) (U : Finset Plane) : Prop where
  hcred : ConcCredit C r (win C r lo len) e
  ha0 : 0 ≤ a
  ha : a ≤ e
  hok : RFlankOKV9 C r t (expo e ρ) U

/-- No left flank. -/
theorem LFlankV9.none : LFlankV9 C r .none 0 0 0 0 ∅ :=
  ⟨by rw [win_zero]; exact ConcCredit.empty, le_refl 0, le_refl 0, trivial⟩

/-- `L_free` is a `plain` left flank on the first two interior vertices. -/
theorem LFlankV9.free (h : LFreeAt C r) :
    LFlankV9 C r .plain 2 (intConc C r 0 + intConc C r 1) 0 0 (apexUpper C r 0) :=
  ⟨h.concCredit, le_refl 0,
    add_nonneg (cleanAt_conc_nonneg h.1) (cleanAt_conc_nonneg h.2.1),
    lFlankOKV9_free h (le_trans (by push_cast; linarith) (le_expo _ _))⟩

/-- `L_1tau` is a `oneTau ρ` left flank on the first four interior vertices
(`e ≥ arccos (5/6)`). -/
theorem LFlankV9.oneTau (h : L1TauAt C r) (ρ : ℤ) :
    LFlankV9 C r (.oneTau ρ) 4
      (intConc C r 0 + intConc C r 1 + intConc C r 2 + intConc C r 3) (Real.arccos (5 / 6)) ρ
      (apexUpper C r 0) :=
  ⟨h.concCredit, Real.arccos_nonneg _, h.bounds.1, lFlankOKV9_oneTau h (le_expo _ _)⟩

/-- A left `12τ` flank is a `twoTau ρ` left flank on the first four interior vertices
(`e ≥ arccos (5/6)` for every witness: free pair or column `"3"`). -/
theorem LFlankV9.twoTau (h : H3OneTwoTauL C r) (ρ : ℤ) :
    LFlankV9 C r (.twoTau ρ) 4
      (intConc C r 0 + intConc C r 1 + intConc C r 2 + intConc C r 3) (Real.arccos (5 / 6)) ρ
      (apexUpper C r 0) := by
  refine ⟨h.concCredit, Real.arccos_nonneg _, ?_, lFlankOKV9_twoTau h (le_expo _ _)⟩
  have hlt : Real.arccos (5 / 6) < Real.pi / 3 := by
    have := Erdos1066.Lower19_72.IntervalKernel.arccos_five_sixths_lt_deg
    linarith [Real.pi_pos]
  obtain ⟨hF, hC2, hC3, hw⟩ := h
  have h0 : 0 ≤ intConc C r 0 := cleanAt_conc_nonneg hF.1
  have h1 : 0 ≤ intConc C r 1 := cleanAt_conc_nonneg hF.2.1
  have h2 : 0 ≤ intConc C r 2 := cleanAt_conc_nonneg hC2
  have h3 : 0 ≤ intConc C r 3 := cleanAt_conc_nonneg hC3
  rcases hw with ⟨hA, hB, hD, h2L, h2R, hdj⟩ | hc | hc
  · have hb : Real.arccos (5 / 6) ≤ intConc C r 1 + intConc C r 2 + intConc C r 3 :=
      (freePair_conc_ge hA hB hD h2L h2R hdj).1
    linarith
  · have hb : Real.pi / 3 ≤ intConc C r 1 + intConc C r 2 :=
      apexUpper_col3_conc_ge hc.1 hc.2.1 hc.2.2
    linarith
  · have hb : Real.pi / 3 ≤ intConc C r 2 + intConc C r 3 :=
      apexUpper_col3_conc_ge hc.1 hc.2.1 hc.2.2
    linarith

/-- No right flank. -/
theorem RFlankV9.none (lo : ℕ) : RFlankV9 C r .none lo 0 0 0 0 ∅ :=
  ⟨by rw [win_zero]; exact ConcCredit.empty, le_refl 0, le_refl 0, trivial⟩

/-- `R_free` is a `plain` right flank on the last two interior vertices. -/
theorem RFlankV9.free {n : ℕ} (h : RFreeAt C r n) :
    RFlankV9 C r .plain n 2 (intConc C r n + intConc C r (n + 1)) 0 0 (apexUpper C r n) :=
  ⟨h.concCredit, le_refl 0,
    add_nonneg (cleanAt_conc_nonneg h.2.1) (cleanAt_conc_nonneg h.2.2.1),
    rFlankOKV9_free h (le_trans (by push_cast; linarith) (le_expo _ _))⟩

/-- `R_1tau` is a `oneTau ρ` right flank on the last four interior vertices. -/
theorem RFlankV9.oneTau {k : ℕ} (h : R1TauAt C r k) (ρ : ℤ) :
    RFlankV9 C r (.oneTau ρ) k 4
      (intConc C r k + intConc C r (k + 1) + intConc C r (k + 2) + intConc C r (k + 3))
      (Real.arccos (5 / 6)) ρ (apexUpper C r (k + 2)) :=
  ⟨h.concCredit, Real.arccos_nonneg _, h.bounds.1, rFlankOKV9_oneTau h (le_expo _ _)⟩

/-- A right `12τ` flank is a `twoTau ρ` right flank on the last four interior vertices. -/
theorem RFlankV9.twoTau {k : ℕ} (h : H3OneTwoTauR C r k) (ρ : ℤ) :
    RFlankV9 C r (.twoTau ρ) k 4
      (intConc C r k + intConc C r (k + 1) + intConc C r (k + 2) + intConc C r (k + 3))
      (Real.arccos (5 / 6)) ρ (apexUpper C r (k + 2)) := by
  refine ⟨h.concCredit, Real.arccos_nonneg _, ?_, rFlankOKV9_twoTau h (le_expo _ _)⟩
  have hlt : Real.arccos (5 / 6) < Real.pi / 3 := by
    have := Erdos1066.Lower19_72.IntervalKernel.arccos_five_sixths_lt_deg
    linarith [Real.pi_pos]
  obtain ⟨hF, hC0, hC1, hw⟩ := h
  have h0 : 0 ≤ intConc C r k := cleanAt_conc_nonneg hC0
  have h1 : 0 ≤ intConc C r (k + 1) := cleanAt_conc_nonneg hC1
  have h2 : 0 ≤ intConc C r (k + 2) := cleanAt_conc_nonneg hF.2.1
  have h3 : 0 ≤ intConc C r (k + 3) := cleanAt_conc_nonneg hF.2.2.1
  rcases hw with ⟨hA, hB, hD, h2L, h2R, hdj⟩ | hc | hc
  · have hb : Real.arccos (5 / 6) ≤ intConc C r k + intConc C r (k + 1) + intConc C r (k + 2) :=
      (freePair_conc_ge hA hB hD h2L h2R hdj).1
    linarith
  · have hb : Real.pi / 3 ≤ intConc C r (k + 1) + intConc C r (k + 2) :=
      apexUpper_col3_conc_ge hc.1 hc.2.1 hc.2.2
    linarith
  · have hb : Real.pi / 3 ≤ intConc C r k + intConc C r (k + 1) :=
      apexUpper_col3_conc_ge hc.1 hc.2.1 hc.2.2
    linarith

/-- **Interior credit** `c` supported inside the window `[lo, lo + len)` of interior vertices. -/
def IntCreditV9 (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (lo len : ℕ) (c : ℝ) :
    Prop :=
  ∃ S : Finset (Fin (intLen C r - 1)), S ⊆ win C r lo len ∧ ConcCredit C r S c

namespace IntCreditV9

variable {lo len : ℕ} {c : ℝ}

/-- No interior credit. -/
theorem none (lo : ℕ) : IntCreditV9 C r lo 0 0 :=
  ⟨∅, Finset.empty_subset _, ConcCredit.empty⟩

/-- The tenth-degree credit of a realized flank kind (`chord300`, `chord600`, `col3`,
`freePair`, `oneTau`, `twoFree g`). -/
theorem ofFlankAt {k : FlankKind} {m : ℕ} (h : FlankAt C r k m)
    (hle : m + k.len ≤ intLen C r - 1) :
    IntCreditV9 C r m k.len ((k.credit : ℝ) * ddeg) :=
  h.exists_concCredit hle

/-- A free pair carries `arccos (5/6)`. -/
theorem freePair {m : ℕ} (h : FreePairAt C r m) (hle : m + 3 ≤ intLen C r - 1) :
    IntCreditV9 C r m 3 (Real.arccos (5 / 6)) :=
  ⟨_, Finset.Subset.refl _, concCredit_freePair_arccos hle h⟩

theorem mono (h : IntCreditV9 C r lo len c) {c' : ℝ} (hc : c' ≤ c) : IntCreditV9 C r lo len c' := by
  obtain ⟨S, hS, hc0⟩ := h
  exact ⟨S, hS, hc0.mono hc⟩

/-- Enlarge the window. -/
theorem widen (h : IntCreditV9 C r lo len c) {lo' len' : ℕ} (h1 : lo' ≤ lo)
    (h2 : lo + len ≤ lo' + len') : IntCreditV9 C r lo' len' c := by
  obtain ⟨S, hS, hc0⟩ := h
  exact ⟨S, hS.trans (win_subset h1 h2), hc0⟩

/-- Two interior credits on ordered windows add. -/
theorem append {lo₂ len₂ : ℕ} {c₂ : ℝ} (h₁ : IntCreditV9 C r lo len c)
    (h₂ : IntCreditV9 C r lo₂ len₂ c₂) (hd : lo + len ≤ lo₂) :
    IntCreditV9 C r lo (lo₂ + len₂ - lo) (c + c₂) := by
  obtain ⟨S₁, hS₁, hc₁⟩ := h₁
  obtain ⟨S₂, hS₂, hc₂⟩ := h₂
  refine ⟨S₁ ∪ S₂, Finset.union_subset (hS₁.trans (win_subset (le_refl _) (by omega)))
    (hS₂.trans (win_subset (by omega) (by omega))), hc₁.union hc₂ ?_⟩
  exact Finset.disjoint_of_subset_left hS₁ (Finset.disjoint_of_subset_right hS₂ (win_disjoint hd))

end IntCreditV9

private lemma exposed_le {e a : ℝ} (ρ : ℤ) (ha : a ≤ e) :
    ∃ x : ℝ, (x = (ρ : ℝ) * ddeg ∨ x = a) ∧ expo e ρ ≤ e - x := by
  rcases le_total ((ρ : ℝ) * ddeg) a with h | h
  · exact ⟨_, Or.inl rfl, max_le (by linarith) (le_refl _)⟩
  · exact ⟨_, Or.inr rfl, max_le (by linarith) (by linarith)⟩

/-- **The generic `v9` zone certificate (zero double counting).** On ANY structural family: a
left flank package on `[0, lenL)`, an interior credit inside `[mM, mM + lenM)`, a right flank
package on `[loR, loR + lenR)`, ordered windows, and the numeric check
`baseW * ddeg - cM - x - y ≤ W * ddeg` for `x ∈ {ρL * ddeg, aL}`, `y ∈ {ρR * ddeg, aR}` (the
node keeps the interior credit and, of each flank, its reserve or — when the flank is smaller
than the reserve — all of it) give the certificate at weight `W` with the exposed slacks
`expo eL ρL`, `expo eR ρR` and both flank realizations. -/
theorem v9Cert_of_flanks {tag : FamilyTag} (hfam : IntervalNodeFamily C r tag)
    {tL tR : FlankTagV9} {lenL loR lenR mM lenM : ℕ} {eL aL eR aR cM : ℝ} {ρL ρR : ℤ}
    {V U : Finset Plane}
    (hL : LFlankV9 C r tL lenL eL aL ρL V) (hR : RFlankV9 C r tR loR lenR eR aR ρR U)
    (hM : IntCreditV9 C r mM lenM cM) (hLM : lenL ≤ mM) (hMR : mM + lenM ≤ loR) {W : ℤ}
    (hW : ∀ x y : ℝ, (x = (ρL : ℝ) * ddeg ∨ x = aL) → (y = (ρR : ℝ) * ddeg ∨ y = aR) →
      (tag.baseW : ℝ) * ddeg - cM - x - y ≤ (W : ℝ) * ddeg) :
    V9Cert C r W tL tR (expo eL ρL) (expo eR ρR) V U := by
  obtain ⟨SM, hsub, hcM⟩ := hM
  have hLMd : Disjoint (win C r 0 lenL) SM :=
    Finset.disjoint_of_subset_right hsub (win_disjoint (by omega))
  have hLRd : Disjoint (win C r 0 lenL) (win C r loR lenR) := win_disjoint (by omega)
  have hMRd : Disjoint SM (win C r loR lenR) :=
    Finset.disjoint_of_subset_left hsub (win_disjoint hMR)
  have hz := family_turn_add_credits_le hfam hL.hcred hcM hR.hcred hLMd hLRd hMRd
  obtain ⟨x, hx, hxl⟩ := exposed_le ρL hL.ha
  obtain ⟨y, hy, hyl⟩ := exposed_le ρR hR.ha
  have h := hW x y hx hy
  exact ⟨⟨expo_nonneg _ _, expo_nonneg _ _, by linarith⟩, hL.hok, hR.hok⟩

/-! ### 3.3 Interior credits with literal constants -/

namespace IntCreditV9

/-- A chord `"1X"` vertex carries `300`. -/
theorem chord300 {m : ℕ} (h : FlankAt C r .chord300 m) (hle : m + 1 ≤ intLen C r - 1) :
    IntCreditV9 C r m 1 ((300 : ℝ) * ddeg) :=
  ⟨_, Finset.Subset.refl _, concCredit_chord300 hle h.1 h.2⟩

/-- A chord `"0"` vertex carries `600`. -/
theorem chord600 {m : ℕ} (h : FlankAt C r .chord600 m) (hle : m + 1 ≤ intLen C r - 1) :
    IntCreditV9 C r m 1 ((600 : ℝ) * ddeg) :=
  ⟨_, Finset.Subset.refl _, concCredit_chord600 hle h.1 h.2⟩

/-- A column `"3"` carries `600`. -/
theorem col3 {m : ℕ} (h : Col3At C r m) (hle : m + 2 ≤ intLen C r - 1) :
    IntCreditV9 C r m 2 ((600 : ℝ) * ddeg) :=
  ⟨_, Finset.Subset.refl _, concCredit_col3 hle h⟩

/-- An in-interval `1τ` (two free pairs two vertices apart) carries `600`. -/
theorem oneTau {m : ℕ} (h₁ : FreePairAt C r m) (h₂ : FreePairAt C r (m + 2))
    (hle : m + 5 ≤ intLen C r - 1) : IntCreditV9 C r m 5 ((600 : ℝ) * ddeg) :=
  ⟨_, Finset.Subset.refl _, concCredit_oneTau hle h₁ h₂⟩

/-- Two disjoint free pairs carry `2 * arccos (5/6) > 671 * ddeg`. -/
theorem twoFree {m m' : ℕ} (h₁ : FreePairAt C r m) (h₂ : FreePairAt C r m') (hd : m + 3 ≤ m')
    (hle : m' + 3 ≤ intLen C r - 1) :
    IntCreditV9 C r m (m' + 3 - m) (Real.arccos (5 / 6) + Real.arccos (5 / 6)) :=
  (freePair h₁ (by omega)).append (freePair h₂ hle) hd

/-- Three pairwise disjoint free pairs carry `3 * arccos (5/6) > 1005 * ddeg`. -/
theorem threeFree {m m' m'' : ℕ} (h₁ : FreePairAt C r m) (h₂ : FreePairAt C r m')
    (h₃ : FreePairAt C r m'') (hd : m + 3 ≤ m') (hd' : m' + 3 ≤ m'')
    (hle : m'' + 3 ≤ intLen C r - 1) :
    IntCreditV9 C r m (m'' + 3 - m)
      (Real.arccos (5 / 6) + Real.arccos (5 / 6) + Real.arccos (5 / 6)) :=
  ((twoFree h₁ h₂ hd (by omega)).append (freePair h₃ hle) (by omega)).widen (le_refl _) (by omega)

end IntCreditV9

/-- First edge of an interval with a free left flank. -/
theorem LFreeAt.triFirst (h : LFreeAt C r) : isTriEdge M.X C (deg3Idx C r) := by
  have := h.1.2.2
  rwa [intVert_zero] at this

/-- Last edge of an interval with a free right flank. -/
theorem RFreeAt.triLast {n : ℕ} (h : RFreeAt C r n) :
    isTriEdge M.X C (C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) r))) := by
  have hu : intVert C r (n + 3) = deg3Idx C (cycNext (numIntervals_pos C) r) := by
    rw [← h.1]; exact intVert_last C r
  rw [← hu, intVert_prev_succ]
  exact h.2.2.1.2.1

/-! ### 3.4 The family certificates -/

section Families

variable {tL tR : FlankTagV9} {lenL loR lenR : ℕ} {eL aL eR aR : ℝ} {V U : Finset Plane}

/-- **Zero-reserve classes (`plain` / `none` flanks on either side):** the node keeps only the
interior credit; `W = baseW - cM`. -/
theorem v9Cert_plain {tag : FamilyTag} (hfam : IntervalNodeFamily C r tag)
    (hL : LFlankV9 C r tL lenL eL aL 0 V) (hR : RFlankV9 C r tR loR lenR eR aR 0 U)
    {mM lenM : ℕ} {cM : ℝ} (hM : IntCreditV9 C r mM lenM cM) (hLM : lenL ≤ mM)
    (hMR : mM + lenM ≤ loR) {W : ℤ} (hW : (tag.baseW : ℝ) * ddeg - cM ≤ (W : ℝ) * ddeg) :
    V9Cert C r W tL tR (expo eL 0) (expo eR 0) V U := by
  refine v9Cert_of_flanks hfam hL hR hM hLM hMR ?_
  rintro x y (rfl | rfl) (rfl | rfl) <;> push_cast <;> linarith [hL.ha0, hR.ha0]

/-- **`c1_h0` (`D = 1`, triangular edge): `W_lo = 600`.** -/
theorem c1_h0_cert (hfam : IntervalNodeFamily C r .triD1) :
    V9Cert C r 600 .none .none 0 0 ∅ ∅ :=
  V9Cert.of_zone (ZoneCert.of_family hfam)

/-- **`clean_h0` / `clean_h0_v10`: `W_lo = 600`** with any zero-reserve flanks (`L_free`,
`R_free` on a clean strip with `D ≥ 5`). -/
theorem clean_h0_cert (hfam : IntervalNodeFamily C r .cleanStrip)
    (hL : LFlankV9 C r tL lenL eL aL 0 V) (hR : RFlankV9 C r tR loR lenR eR aR 0 U)
    (hLR : lenL ≤ loR) : V9Cert C r 600 tL tR (expo eL 0) (expo eR 0) V U :=
  v9Cert_plain hfam hL hR (IntCreditV9.none lenL) (le_refl _) (by omega)
    (by simp only [FamilyTag.baseW]; push_cast; linarith)

/-- **`clean_h1` `r0` / `mid_1x` / `L_02tau_1x` / `R_02tau_1x`: `W_lo = 300`** (a chord `"1X"`
vertex strictly between the flanks; `r0` is `none × none`). -/
theorem h1_1x_cert (hfam : IntervalNodeFamily C r .cleanStrip)
    (hL : LFlankV9 C r tL lenL eL aL 0 V) (hR : RFlankV9 C r tR loR lenR eR aR 0 U)
    {m : ℕ} (hM : FlankAt C r .chord300 m) (hle : m + 1 ≤ intLen C r - 1) (hLM : lenL ≤ m)
    (hMR : m + 1 ≤ loR) : V9Cert C r 300 tL tR (expo eL 0) (expo eR 0) V U :=
  v9Cert_plain hfam hL hR (IntCreditV9.chord300 hM hle) hLM hMR
    (by simp only [FamilyTag.baseW]; push_cast; linarith)

/-- **`clean_h1` `mid_bf` / `L_02tau_bf` / `R_02tau_bf`: `W_lo = 265`** (an interior free pair
strictly between the flanks). -/
theorem h1_bf_cert (hfam : IntervalNodeFamily C r .cleanStrip)
    (hL : LFlankV9 C r tL lenL eL aL 0 V) (hR : RFlankV9 C r tR loR lenR eR aR 0 U)
    {m : ℕ} (hM : FreePairAt C r m) (hle : m + 3 ≤ intLen C r - 1) (hLM : lenL ≤ m)
    (hMR : m + 3 ≤ loR) : V9Cert C r 265 tL tR (expo eL 0) (expo eR 0) V U :=
  v9Cert_plain hfam hL hR (IntCreditV9.freePair hM hle) hLM hMR
    (by simp only [FamilyTag.baseW]; push_cast; linarith [arccos_five_sixths_gt_335_ddeg])

/-- **`clean_h1` `L_1tau`: `W_lo = 265`, `oneTau 335 × tR`** (the node keeps `335` of its left
`1τ` flank). -/
theorem h1_L_1tau_cert (hfam : IntervalNodeFamily C r .cleanStrip) (hτ : L1TauAt C r)
    (hR : RFlankV9 C r tR loR lenR eR aR 0 U) (hLR : 4 ≤ loR) :
    V9Cert C r 265 (.oneTau 335) tR
      (expo (intConc C r 0 + intConc C r 1 + intConc C r 2 + intConc C r 3) 335) (expo eR 0)
      (apexUpper C r 0) U :=
  v9Cert_of_flanks hfam (LFlankV9.oneTau hτ 335) hR (IntCreditV9.none 4) (le_refl _)
    (by omega) (by
      rintro x y (rfl | rfl) (rfl | rfl) <;> simp only [FamilyTag.baseW] <;> push_cast <;>
        linarith [hR.ha0, arccos_five_sixths_gt_335_ddeg])

/-- **`clean_h1` `R_1tau`: `W_lo = 265`, `tL × oneTau 335`.** -/
theorem h1_R_1tau_cert (hfam : IntervalNodeFamily C r .cleanStrip)
    (hL : LFlankV9 C r tL lenL eL aL 0 V) {k : ℕ} (hτ : R1TauAt C r k) (hLR : lenL ≤ k) :
    V9Cert C r 265 tL (.oneTau 335) (expo eL 0)
      (expo (intConc C r k + intConc C r (k + 1) + intConc C r (k + 2) + intConc C r (k + 3))
        335) V (apexUpper C r (k + 2)) :=
  v9Cert_of_flanks hfam hL (RFlankV9.oneTau hτ 335) (IntCreditV9.none lenL) (le_refl _)
    (by omega) (by
      rintro x y (rfl | rfl) (rfl | rfl) <;> simp only [FamilyTag.baseW] <;> push_cast <;>
        linarith [hL.ha0, arccos_five_sixths_gt_335_ddeg])

/-- **`ch2A` `r01`: `W_lo = 0`** (a chord `"0"` vertex between the flanks). -/
theorem ch2A_r01_cert (hfam : IntervalNodeFamily C r .cleanStrip)
    (hL : LFlankV9 C r tL lenL eL aL 0 V) (hR : RFlankV9 C r tR loR lenR eR aR 0 U)
    {m : ℕ} (hM : FlankAt C r .chord600 m) (hle : m + 1 ≤ intLen C r - 1) (hLM : lenL ≤ m)
    (hMR : m + 1 ≤ loR) : V9Cert C r 0 tL tR (expo eL 0) (expo eR 0) V U :=
  v9Cert_plain hfam hL hR (IntCreditV9.chord600 hM hle) hLM hMR
    (by simp only [FamilyTag.baseW]; push_cast; linarith)

/-- **`ch2A` `ov1x` (all four `(LF, RF)` quadrants): `W_lo = 0`** (an in-interval `1τ` between
the flanks). -/
theorem ch2A_ov1x_cert (hfam : IntervalNodeFamily C r .cleanStrip)
    (hL : LFlankV9 C r tL lenL eL aL 0 V) (hR : RFlankV9 C r tR loR lenR eR aR 0 U)
    {m : ℕ} (h₁ : FreePairAt C r m) (h₂ : FreePairAt C r (m + 2))
    (hle : m + 5 ≤ intLen C r - 1) (hLM : lenL ≤ m) (hMR : m + 5 ≤ loR) :
    V9Cert C r 0 tL tR (expo eL 0) (expo eR 0) V U :=
  v9Cert_plain hfam hL hR (IntCreditV9.oneTau h₁ h₂ hle) hLM hMR
    (by simp only [FamilyTag.baseW]; push_cast; linarith)

/-- **`ch2A` `mid_d2b` / `L_d2b_02tau` / `R_d2b_02tau` / `LR_d2b_FF`: `W_lo = -71`** (two
disjoint interior free pairs, `2 * arccos (5/6) > 671 * ddeg`). -/
theorem ch2A_d2b_cert (hfam : IntervalNodeFamily C r .cleanStrip)
    (hL : LFlankV9 C r tL lenL eL aL 0 V) (hR : RFlankV9 C r tR loR lenR eR aR 0 U)
    {m m' : ℕ} (h₁ : FreePairAt C r m) (h₂ : FreePairAt C r m') (hd : m + 3 ≤ m')
    (hle : m' + 3 ≤ intLen C r - 1) (hLM : lenL ≤ m) (hMR : m' + 3 ≤ loR) :
    V9Cert C r (-71) tL tR (expo eL 0) (expo eR 0) V U :=
  v9Cert_plain hfam hL hR (IntCreditV9.twoFree h₁ h₂ hd hle) hLM (by omega)
    (by simp only [FamilyTag.baseW]; push_cast; linarith [two_arccos_five_sixths_gt_671_ddeg])

/-- **`ch2A` `L_d2b_1tau` / `LR_d2b_TF`: `W_lo = -71`, `oneTau 336 × tR`** (left `1τ` flank
with reserve `336`, one disjoint interior free pair). -/
theorem ch2A_L_d2b_1tau_cert (hfam : IntervalNodeFamily C r .cleanStrip) (hτ : L1TauAt C r)
    (hR : RFlankV9 C r tR loR lenR eR aR 0 U) {m : ℕ} (hM : FreePairAt C r m)
    (hle : m + 3 ≤ intLen C r - 1) (hLM : 4 ≤ m) (hMR : m + 3 ≤ loR) :
    V9Cert C r (-71) (.oneTau 336) tR
      (expo (intConc C r 0 + intConc C r 1 + intConc C r 2 + intConc C r 3) 336) (expo eR 0)
      (apexUpper C r 0) U :=
  v9Cert_of_flanks hfam (LFlankV9.oneTau hτ 336) hR (IntCreditV9.freePair hM hle) hLM hMR (by
    rintro x y (rfl | rfl) (rfl | rfl) <;> simp only [FamilyTag.baseW] <;> push_cast <;>
      linarith [hR.ha0, arccos_five_sixths_gt_335_ddeg, two_arccos_five_sixths_gt_671_ddeg])

/-- **`ch2A` `R_d2b_1tau` / `LR_d2b_FT`: `W_lo = -71`, `tL × oneTau 336`.** -/
theorem ch2A_R_d2b_1tau_cert (hfam : IntervalNodeFamily C r .cleanStrip)
    (hL : LFlankV9 C r tL lenL eL aL 0 V) {k : ℕ} (hτ : R1TauAt C r k) {m : ℕ}
    (hM : FreePairAt C r m) (hle : m + 3 ≤ intLen C r - 1) (hLM : lenL ≤ m)
    (hMR : m + 3 ≤ k) :
    V9Cert C r (-71) tL (.oneTau 336) (expo eL 0)
      (expo (intConc C r k + intConc C r (k + 1) + intConc C r (k + 2) + intConc C r (k + 3))
        336) V (apexUpper C r (k + 2)) :=
  v9Cert_of_flanks hfam hL (RFlankV9.oneTau hτ 336) (IntCreditV9.freePair hM hle) hLM hMR (by
    rintro x y (rfl | rfl) (rfl | rfl) <;> simp only [FamilyTag.baseW] <;> push_cast <;>
      linarith [hL.ha0, arccos_five_sixths_gt_335_ddeg, two_arccos_five_sixths_gt_671_ddeg])

/-- **`ch2A` `LR_d2b_TT`: `W_lo = -71`, `oneTau 336 × oneTau 336`** (two disjoint `1τ` flanks,
each with reserve `336`; no interior credit). -/
theorem ch2A_LR_d2b_1tau_cert (hfam : IntervalNodeFamily C r .cleanStrip) (hτL : L1TauAt C r)
    {k : ℕ} (hτR : R1TauAt C r k) (hLR : 4 ≤ k) :
    V9Cert C r (-71) (.oneTau 336) (.oneTau 336)
      (expo (intConc C r 0 + intConc C r 1 + intConc C r 2 + intConc C r 3) 336)
      (expo (intConc C r k + intConc C r (k + 1) + intConc C r (k + 2) + intConc C r (k + 3))
        336) (apexUpper C r 0) (apexUpper C r (k + 2)) :=
  v9Cert_of_flanks hfam (LFlankV9.oneTau hτL 336) (RFlankV9.oneTau hτR 336)
    (IntCreditV9.none 4) (le_refl _) (by omega) (by
      rintro x y (rfl | rfl) (rfl | rfl) <;> simp only [FamilyTag.baseW] <;> push_cast <;>
        linarith [ddeg_pos, arccos_five_sixths_gt_335_ddeg, two_arccos_five_sixths_gt_671_ddeg])

/-- **`ch2B` (all four `(LF, RF)` quadrants): `W_lo = 0`** (a column `"3"` between the
flanks). -/
theorem ch2B_cert (hfam : IntervalNodeFamily C r .cleanStrip)
    (hL : LFlankV9 C r tL lenL eL aL 0 V) (hR : RFlankV9 C r tR loR lenR eR aR 0 U)
    {m : ℕ} (hM : Col3At C r m) (hle : m + 2 ≤ intLen C r - 1) (hLM : lenL ≤ m)
    (hMR : m + 2 ≤ loR) : V9Cert C r 0 tL tR (expo eL 0) (expo eR 0) V U :=
  v9Cert_plain hfam hL hR (IntCreditV9.col3 hM hle) hLM hMR
    (by simp only [FamilyTag.baseW]; push_cast; linarith)

/-- **Single-defect `h = 2` classes: `W_lo = 0`** on any family with `baseW = 0` — `A5 / Ant`
(left defect end, `R_free`), `m5e / mnte` (right defect end, `L_free`), `m5i` with `L4, R4 ≥ 2`
(`L_free`, `R_free`), `mnti_lo` — with any zero-reserve flanks on clean windows. -/
theorem defect1_h2_cert {tag : FamilyTag} (hfam : IntervalNodeFamily C r tag)
    (h0 : tag.baseW = 0) (hL : LFlankV9 C r tL lenL eL aL 0 V)
    (hR : RFlankV9 C r tR loR lenR eR aR 0 U) (hLR : lenL ≤ loR) :
    V9Cert C r 0 tL tR (expo eL 0) (expo eR 0) V U :=
  v9Cert_plain hfam hL hR (IntCreditV9.none lenL) (le_refl _) (by omega)
    (by rw [h0]; push_cast; linarith)

/-- **Single-defect `h = 3` `Rr0 / Lr0 / Rfree_1x / Lfree_1x`: `W_lo = -300`** (a chord `"1X"`
vertex between the flanks; `r0` is `none × none`). -/
theorem defect1_h3_1x_cert {tag : FamilyTag} (hfam : IntervalNodeFamily C r tag)
    (h0 : tag.baseW = 0) (hL : LFlankV9 C r tL lenL eL aL 0 V)
    (hR : RFlankV9 C r tR loR lenR eR aR 0 U) {m : ℕ} (hM : FlankAt C r .chord300 m)
    (hle : m + 1 ≤ intLen C r - 1) (hLM : lenL ≤ m) (hMR : m + 1 ≤ loR) :
    V9Cert C r (-300) tL tR (expo eL 0) (expo eR 0) V U :=
  v9Cert_plain hfam hL hR (IntCreditV9.chord300 hM hle) hLM hMR
    (by rw [h0]; push_cast; linarith)

/-- **Single-defect `h = 3` `Rfree_bf / Lfree_bf`: `W_lo = -335`** (an interior free pair
between the flanks). -/
theorem defect1_h3_bf_cert {tag : FamilyTag} (hfam : IntervalNodeFamily C r tag)
    (h0 : tag.baseW = 0) (hL : LFlankV9 C r tL lenL eL aL 0 V)
    (hR : RFlankV9 C r tR loR lenR eR aR 0 U) {m : ℕ} (hM : FreePairAt C r m)
    (hle : m + 3 ≤ intLen C r - 1) (hLM : lenL ≤ m) (hMR : m + 3 ≤ loR) :
    V9Cert C r (-335) tL tR (expo eL 0) (expo eR 0) V U :=
  v9Cert_plain hfam hL hR (IntCreditV9.freePair hM hle) hLM hMR
    (by rw [h0]; push_cast; linarith [arccos_five_sixths_gt_335_ddeg])

/-- **Single-defect `h = 3` `R12tau_bf` (`ρ = 335`) / `R12tau_1x` (`ρ = 300`) / `ρ = 323`:
`W_lo = -ρ`, `tL × twoTau ρ`** for every reserve `ρ ≤ 335` (`e_R ≥ arccos (5/6) > 335 * ddeg`
for every `12τ` witness). -/
theorem defect1_h3_R12tau_cert {tag : FamilyTag} (hfam : IntervalNodeFamily C r tag)
    (h0 : tag.baseW = 0) (hL : LFlankV9 C r tL lenL eL aL 0 V) {k : ℕ}
    (hτ : H3OneTwoTauR C r k) {ρ : ℤ} (hρ : ρ ≤ 335) (hLR : lenL ≤ k) :
    V9Cert C r (-ρ) tL (.twoTau ρ) (expo eL 0)
      (expo (intConc C r k + intConc C r (k + 1) + intConc C r (k + 2) + intConc C r (k + 3))
        ρ) V (apexUpper C r (k + 2)) := by
  have hρ' : (ρ : ℝ) * ddeg ≤ (335 : ℝ) * ddeg :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hρ) ddeg_pos.le
  refine v9Cert_of_flanks hfam hL (RFlankV9.twoTau hτ ρ) (IntCreditV9.none lenL) (le_refl _)
    (by omega) ?_
  rintro x y (rfl | rfl) (rfl | rfl) <;> rw [h0] <;> push_cast <;>
    linarith [hL.ha0, arccos_five_sixths_gt_335_ddeg]

/-- **Single-defect `h = 3` `L12tau_bf` / `L12tau_1x`: `W_lo = -ρ`, `twoTau ρ × tR`**
(`ρ ≤ 335`). -/
theorem defect1_h3_L12tau_cert {tag : FamilyTag} (hfam : IntervalNodeFamily C r tag)
    (h0 : tag.baseW = 0) (hτ : H3OneTwoTauL C r) (hR : RFlankV9 C r tR loR lenR eR aR 0 U)
    {ρ : ℤ} (hρ : ρ ≤ 335) (hLR : 4 ≤ loR) :
    V9Cert C r (-ρ) (.twoTau ρ) tR
      (expo (intConc C r 0 + intConc C r 1 + intConc C r 2 + intConc C r 3) ρ) (expo eR 0)
      (apexUpper C r 0) U := by
  have hρ' : (ρ : ℝ) * ddeg ≤ (335 : ℝ) * ddeg :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hρ) ddeg_pos.le
  refine v9Cert_of_flanks hfam (LFlankV9.twoTau hτ ρ) hR (IntCreditV9.none 4) (le_refl _)
    (by omega) ?_
  rintro x y (rfl | rfl) (rfl | rfl) <;> rw [h0] <;> push_cast <;>
    linarith [hR.ha0, arccos_five_sixths_gt_335_ddeg]

/-- **`S3_hi_FT / TF / TT` (and `S3_hi_FF_r0`): `W_lo = -300`** on ANY family whose interior
credit (disjoint from the exposed flanks) pays `baseW + 300`: `≥ 900` on a clean strip, `≥ 300`
on a single-defect family, nothing on a two-defect family. -/
theorem s3_hi_cert {tag : FamilyTag} (hfam : IntervalNodeFamily C r tag)
    (hL : LFlankV9 C r tL lenL eL aL 0 V) (hR : RFlankV9 C r tR loR lenR eR aR 0 U)
    {mM lenM : ℕ} {cM : ℝ} (hM : IntCreditV9 C r mM lenM cM) (hLM : lenL ≤ mM)
    (hMR : mM + lenM ≤ loR) (hW : (tag.baseW : ℝ) * ddeg - cM ≤ -((300 : ℝ) * ddeg)) :
    V9Cert C r (-300) tL tR (expo eL 0) (expo eR 0) V U :=
  v9Cert_plain hfam hL hR hM hLM hMR (by push_cast; linarith)

/-- **`S3_hi_FF_L1tau`: `W_lo = -300`, `oneTau 335 × tR`** on ANY family whose interior credit
pays `baseW - 35` (two interior free pairs on a clean strip; nothing on a single-defect
family: corner `600` + flank `335`). -/
theorem s3_hi_L1tau_cert {tag : FamilyTag} (hfam : IntervalNodeFamily C r tag)
    (hτ : L1TauAt C r) (hR : RFlankV9 C r tR loR lenR eR aR 0 U)
    {mM lenM : ℕ} {cM : ℝ} (hM : IntCreditV9 C r mM lenM cM) (hLM : 4 ≤ mM)
    (hMR : mM + lenM ≤ loR) (hW : (tag.baseW : ℝ) * ddeg - cM ≤ (35 : ℝ) * ddeg) :
    V9Cert C r (-300) (.oneTau 335) tR
      (expo (intConc C r 0 + intConc C r 1 + intConc C r 2 + intConc C r 3) 335) (expo eR 0)
      (apexUpper C r 0) U :=
  v9Cert_of_flanks hfam (LFlankV9.oneTau hτ 335) hR hM hLM hMR (by
    rintro x y (rfl | rfl) (rfl | rfl) <;> push_cast <;>
      linarith [hR.ha0, arccos_five_sixths_gt_335_ddeg])

/-- **`S3_hi_FF_R1tau`: `W_lo = -300`, `tL × oneTau 335`.** -/
theorem s3_hi_R1tau_cert {tag : FamilyTag} (hfam : IntervalNodeFamily C r tag)
    (hL : LFlankV9 C r tL lenL eL aL 0 V) {k : ℕ} (hτ : R1TauAt C r k)
    {mM lenM : ℕ} {cM : ℝ} (hM : IntCreditV9 C r mM lenM cM) (hLM : lenL ≤ mM)
    (hMR : mM + lenM ≤ k) (hW : (tag.baseW : ℝ) * ddeg - cM ≤ (35 : ℝ) * ddeg) :
    V9Cert C r (-300) tL (.oneTau 335) (expo eL 0)
      (expo (intConc C r k + intConc C r (k + 1) + intConc C r (k + 2) + intConc C r (k + 3))
        335) V (apexUpper C r (k + 2)) :=
  v9Cert_of_flanks hfam hL (RFlankV9.oneTau hτ 335) hM hLM hMR (by
    rintro x y (rfl | rfl) (rfl | rfl) <;> push_cast <;>
      linarith [hL.ha0, arccos_five_sixths_gt_335_ddeg])

/-- **`S3_hi_FF_LR1tau`: `W_lo = -300`, `oneTau 335 × oneTau 335`** on ANY family whose
interior credit pays `baseW - 370` (one interior free pair on a clean strip: three pairwise
disjoint `FreePairAt` credits, `335` kept of each; nothing on a single-defect family). -/
theorem s3_hi_LR1tau_cert {tag : FamilyTag} (hfam : IntervalNodeFamily C r tag)
    (hτL : L1TauAt C r) {k : ℕ} (hτR : R1TauAt C r k)
    {mM lenM : ℕ} {cM : ℝ} (hM : IntCreditV9 C r mM lenM cM) (hLM : 4 ≤ mM)
    (hMR : mM + lenM ≤ k) (hW : (tag.baseW : ℝ) * ddeg - cM ≤ (370 : ℝ) * ddeg) :
    V9Cert C r (-300) (.oneTau 335) (.oneTau 335)
      (expo (intConc C r 0 + intConc C r 1 + intConc C r 2 + intConc C r 3) 335)
      (expo (intConc C r k + intConc C r (k + 1) + intConc C r (k + 2) + intConc C r (k + 3))
        335) (apexUpper C r 0) (apexUpper C r (k + 2)) :=
  v9Cert_of_flanks hfam (LFlankV9.oneTau hτL 335) (RFlankV9.oneTau hτR 335) hM hLM hMR (by
    rintro x y (rfl | rfl) (rfl | rfl) <;> push_cast <;>
      linarith [arccos_five_sixths_gt_335_ddeg])

/-- The numeric side conditions of the `S3_hi` classes on a clean strip (`baseW = 600`) and on
a single-defect family (`baseW = 0`): three free pairs pay `900` (`r0`), two pay `565`
(`L1tau` / `R1tau`), one pays `230` (`LR1tau`); a single defect pays everything. -/
theorem s3_hi_numeric :
    ((600 : ℝ) * ddeg - (Real.arccos (5 / 6) + Real.arccos (5 / 6) + Real.arccos (5 / 6)) ≤
      -((300 : ℝ) * ddeg)) ∧
    ((600 : ℝ) * ddeg - (Real.arccos (5 / 6) + Real.arccos (5 / 6)) ≤ (35 : ℝ) * ddeg) ∧
    ((600 : ℝ) * ddeg - Real.arccos (5 / 6) ≤ (370 : ℝ) * ddeg) ∧
    ((0 : ℝ) * ddeg - 0 ≤ (35 : ℝ) * ddeg) ∧ ((0 : ℝ) * ddeg - 0 ≤ (370 : ℝ) * ddeg) := by
  have h1 := arccos_five_sixths_gt_335_ddeg
  have hd := ddeg_pos
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

end Families

/-! ### 3.5 `m5i`: Law A quadrants -/

/-- **`m5i`, `L4 = R4 = 1` (`D = 4`): Law A on both sides, `W_lo = 0`.** -/
theorem m5i_one_one_cert {u5 : Plane} (hlen : intLen C r = 4)
    (hL : Mid5LawAL C r u5) (hR : Mid5LawAR C r 1 u5) :
    V9Cert C r 0 .plain .plain (intConc C r 0 + mid5GapL C r 2 u5)
      (mid5GapR C r 2 u5 + intConc C r 2) ((apexUpper C r 0).erase u5)
      ((apexUpper C r 1).erase u5) :=
  ⟨mid5_zoneCert_one_one hlen hL.corner hL.triFirst hR.triLast,
    lFlankOKV9_lawA hL (le_refl _), rFlankOKV9_lawA hR (le_refl _)⟩

/-- **`m5i`, `L4 = 1` (left Law A), `R4 ≥ 2` (`R_free`): `W_lo = 0`.** -/
theorem m5i_one_many_cert {n : ℕ} {u5 : Plane} (hn : 2 ≤ n)
    (hL : Mid5LawAL C r u5) (hR : RFreeAt C r n) :
    V9Cert C r 0 .plain .plain (intConc C r 0 + mid5GapL C r 2 u5)
      (intConc C r n + intConc C r (n + 1)) ((apexUpper C r 0).erase u5) (apexUpper C r n) :=
  ⟨mid5_zoneCert_one_many hR.1 hn hL.corner hL.triFirst (RFreeAt.triLast hR),
    lFlankOKV9_lawA hL (le_refl _), rFlankOKV9_free hR (le_refl _)⟩

/-- **`m5i`, `L4 ≥ 2` (`L_free`), `R4 = 1` (right Law A): `W_lo = 0`.** -/
theorem m5i_many_one_cert {n : ℕ} {u5 : Plane} (hn : 2 ≤ n)
    (hL : LFreeAt C r) (hR : Mid5LawAR C r n u5) :
    V9Cert C r 0 .plain .plain (intConc C r 0 + intConc C r 1)
      (mid5GapR C r (n + 1) u5 + intConc C r (n + 1)) (apexUpper C r 0)
      ((apexUpper C r n).erase u5) :=
  ⟨mid5_zoneCert_many_one hR.hlen hn hR.corner (LFreeAt.triFirst hL) hR.triLast,
    lFlankOKV9_free hL (le_refl _), rFlankOKV9_lawA hR (le_refl _)⟩

/-- **`m5i`, `L4, R4 ≥ 2` (`L_free`, `R_free`): `W_lo = 0`** with the exact flank
concavities. -/
theorem m5i_many_many_cert {n : ℕ} (hfam : IntervalNodeFamily C r .m5i) (hn : 2 ≤ n)
    (hL : LFreeAt C r) (hR : RFreeAt C r n) :
    V9Cert C r 0 .plain .plain (intConc C r 0 + intConc C r 1)
      (intConc C r n + intConc C r (n + 1)) (apexUpper C r 0) (apexUpper C r n) := by
  have h := defect1_h2_cert hfam rfl (LFlankV9.free hL) (RFlankV9.free hR) hn
  rw [expo_zero (add_nonneg (cleanAt_conc_nonneg hL.1) (cleanAt_conc_nonneg hL.2.1)),
    expo_zero (add_nonneg (cleanAt_conc_nonneg hR.2.1) (cleanAt_conc_nonneg hR.2.2.1))] at h
  exact h

/-- **`m5i` `_T75` (`Δ = 150`) and `_T90` (`Δ = 300`) twins, with the explicit `FLANK-SPLIT`
bins:** the pure `hiT` bounds at `W = -150`, `W = -300` and the bin covers `[(0, 150)]`,
`[(0, 300)]`, `[(0, 150), (150, 300)]` (`m5iTT_ge3_0_h2_T90`: `F0_150` / `F150_300`). -/
theorem m5i_hiT_splits :
    ((((750 : ℤ) : ℝ) * ddeg ≤ intTEff C r) → intervalTurn C r ≤ ((0 - 150 : ℤ) : ℝ) * ddeg) ∧
    ((((900 : ℤ) : ℝ) * ddeg ≤ intTEff C r) → intervalTurn C r ≤ ((0 - 300 : ℤ) : ℝ) * ddeg) ∧
    RealBinsCover 150 [(0, 150)] ∧ RealBinsCover 300 [(0, 300)] ∧
    RealBinsCover 300 [(0, 150), (150, 300)] :=
  ⟨fun h => hiT_of_intTEff_ge (by simpa using h), fun h => hiT_of_intTEff_ge (by simpa using h),
    realBinsCover_single (by norm_num), realBinsCover_single (by norm_num),
    realBinsCover_two (by norm_num) (by norm_num)⟩

/-! ### 3.6 Exhaustiveness of the double-end classes (`E5_5 / E5_nt / Ent_5 / Ent_nt`) -/

open Classical in
/-- Defect weight of the interior vertex `p_{j+1}`: `1` for degree `5`, `2` for degree `6`. -/
private noncomputable def vDef (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (j : Fin (intLen C r - 1)) : ℕ :=
  (if (unitNbs M.X (C.poly.v (intVert C r (j.val + 1)))).card = 5 then 1 else 0) +
    2 * (if (unitNbs M.X (C.poly.v (intVert C r (j.val + 1)))).card = 6 then 1 else 0)

open Classical in
/-- Defect weight of the edge `e`: `1` if it is not triangular. -/
private noncomputable def eDef (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (e : Fin (intLen C r)) : ℕ :=
  if ¬ isTriEdge M.X C (intVert C r e.val) then 1 else 0

open Classical in
private lemma defectSum_eq_sum (C : OuterBoundary M.X) (r : Fin (numIntervals C)) :
    defectSum C r = ∑ j, vDef C r j + ∑ e, eDef C r e := by
  have h5 : intDeg5Card C r = ∑ j : Fin (intLen C r - 1),
      if (unitNbs M.X (C.poly.v (intVert C r (j.val + 1)))).card = 5 then 1 else 0 := by
    unfold intDeg5Card
    exact Finset.card_filter _ _
  have h6 : intDeg6Card C r = ∑ j : Fin (intLen C r - 1),
      if (unitNbs M.X (C.poly.v (intVert C r (j.val + 1)))).card = 6 then 1 else 0 := by
    unfold intDeg6Card
    exact Finset.card_filter _ _
  have hn : intNonTriCard C r = ∑ e : Fin (intLen C r),
      if ¬ isTriEdge M.X C (intVert C r e.val) then 1 else 0 := by
    unfold intNonTriCard
    exact Finset.card_filter _ _
  unfold defectSum vDef eDef
  rw [h5, h6, hn, Finset.mul_sum, ← Finset.sum_add_distrib]

private lemma vDef_cases (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (j : Fin (intLen C r - 1)) :
    ((unitNbs M.X (C.poly.v (intVert C r (j.val + 1)))).card = 4 ∧ vDef C r j = 0) ∨
    ((unitNbs M.X (C.poly.v (intVert C r (j.val + 1)))).card = 5 ∧ vDef C r j = 1) ∨
    ((unitNbs M.X (C.poly.v (intVert C r (j.val + 1)))).card = 6 ∧ vDef C r j = 2) := by
  rcases intVert_deg_four_five_six C r j with h | h | h
  · exact Or.inl ⟨h, by simp [vDef, h]⟩
  · exact Or.inr (Or.inl ⟨h, by simp [vDef, h]⟩)
  · exact Or.inr (Or.inr ⟨h, by simp [vDef, h]⟩)

private lemma eDef_cases (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (e : Fin (intLen C r)) :
    (isTriEdge M.X C (intVert C r e.val) ∧ eDef C r e = 0) ∨
    (¬ isTriEdge M.X C (intVert C r e.val) ∧ eDef C r e = 1) := by
  by_cases h : isTriEdge M.X C (intVert C r e.val)
  · exact Or.inl ⟨h, by simp [eDef, h]⟩
  · exact Or.inr ⟨h, by simp [eDef, h]⟩

private lemma sum_two_le {n : ℕ} (f : Fin n → ℕ) {i j : Fin n} (hij : i ≠ j) :
    f i + f j ≤ ∑ x, f x := by
  rw [← Finset.sum_pair hij]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private lemma sum_three_le {n : ℕ} (f : Fin n → ℕ) {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : f i + f j + f k ≤ ∑ x, f x := by
  have h : ∑ x ∈ ({i, j, k} : Finset (Fin n)), f x = f i + f j + f k := by
    rw [Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk]
    ring
  rw [← h]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- **Double-end interval (`h = 4` ends, `T_eff ≥ 120°`):** `D ≥ 3`, every strictly interior
vertex `p_2, …, p_{D-2}` has degree `4`, every strictly interior edge `1, …, D - 2` is
triangular, and each end carries exactly one defect: a degree-5 end vertex behind a triangular
end edge (`E5`), or a non-triangular end edge with a degree-4 end vertex (`Ent`). -/
structure DoubleEnd (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : Prop where
  hlen : 3 ≤ intLen C r
  hT : ((1200 : ℤ) : ℝ) * ddeg ≤ intTEff C r
  hdeg : ∀ k, 2 ≤ k → k + 2 ≤ intLen C r →
    (unitNbs M.X (C.poly.v (intVert C r k))).card = 4
  htri : ∀ k, 1 ≤ k → k + 2 ≤ intLen C r → isTriEdge M.X C (intVert C r k)
  hleft : (isTriEdge M.X C (intVert C r 0) ∧
      (unitNbs M.X (C.poly.v (intVert C r 1))).card = 5) ∨
    (¬ isTriEdge M.X C (intVert C r 0) ∧ (unitNbs M.X (C.poly.v (intVert C r 1))).card = 4)
  hright : (isTriEdge M.X C (intVert C r (intLen C r - 1)) ∧
      (unitNbs M.X (C.poly.v (intVert C r (intLen C r - 1)))).card = 5) ∨
    (¬ isTriEdge M.X C (intVert C r (intLen C r - 1)) ∧
      (unitNbs M.X (C.poly.v (intVert C r (intLen C r - 1)))).card = 4)

/-- **Exhaustiveness lemma (`doubleEnd_of_not_anchors_lt_150`).** EVERY interval that is not an
`M1` edge, has neither truthful `tri4` anchor and has `T_eff < 150°` has length `D ≥ 2`, and
either `D = 2` (the single interior vertex / the two edges carry the defects: all four
`(t0, tL)` combinations) or it is a `DoubleEnd` interval. -/
theorem doubleEnd_of_not_anchors_lt_150 (hm : ¬ IsM1Edge C r) (hLA : ¬ LeftAnchorOK C r)
    (hRA : ¬ RightAnchorOK C r) (hT : intTEff C r < ((1500 : ℤ) : ℝ) * ddeg) :
    intLen C r = 2 ∨ DoubleEnd C r := by
  have hd := ddeg_pos
  have hD0 := intLen_pos C r
  have hD1 : intLen C r ≠ 1 := by
    intro h1
    by_cases htri : isTriEdge M.X C (deg3Idx C r)
    · exact hLA (triD1_anchors (IntervalNodeFamily.triD1 h1 htri)).1
    · exact hm ⟨h1, htri⟩
  have hSe := defectSum_eq_sum C r
  have hS : defectSum C r ≤ 2 := by
    by_contra hc
    have h3 : (3 : ℝ) ≤ ((defectSum C r : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 3 ≤ defectSum C r)
    have h1 := intTEff_ge_defectSum C r
    have hpi : (0 : ℝ) ≤ Real.pi / 3 := by positivity
    have h2 := mul_le_mul_of_nonneg_right h3 hpi
    have e := pi_div_three_eq_ddeg
    push_cast at hT
    linarith
  obtain ⟨j0, hj0⟩ : ∃ j : Fin (intLen C r - 1), j.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨j1, hj1⟩ : ∃ j : Fin (intLen C r - 1), j.val + 1 = intLen C r - 1 :=
    ⟨⟨intLen C r - 2, by omega⟩, by show intLen C r - 2 + 1 = intLen C r - 1; omega⟩
  obtain ⟨e0, he0⟩ : ∃ e : Fin (intLen C r), e.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨e1, he1⟩ : ∃ e : Fin (intLen C r), e.val = intLen C r - 1 :=
    ⟨⟨intLen C r - 1, by omega⟩, rfl⟩
  have hv0 := vDef_cases C r j0
  have hv1 := vDef_cases C r j1
  have hb0 := eDef_cases C r e0
  have hb1 := eDef_cases C r e1
  rw [hj0] at hv0
  rw [hj1] at hv1
  rw [he0] at hb0
  rw [he1] at hb1
  have hL : 1 ≤ vDef C r j0 + eDef C r e0 := by
    rcases hb0 with ⟨ht, -⟩ | ⟨-, he⟩
    · rcases hv0 with ⟨h4, -⟩ | ⟨-, hv⟩ | ⟨-, hv⟩
      · exact absurd (leftAnchorOK_iff_first.mpr ⟨ht, le_of_eq h4⟩) hLA
      · omega
      · omega
    · omega
  have hR : 1 ≤ vDef C r j1 + eDef C r e1 := by
    rcases hb1 with ⟨ht, -⟩ | ⟨-, he⟩
    · rcases hv1 with ⟨h4, -⟩ | ⟨-, hv⟩ | ⟨-, hv⟩
      · exact absurd (rightAnchorOK_iff_last.mpr ⟨ht, le_of_eq h4⟩) hRA
      · omega
      · omega
    · omega
  by_cases hD2 : intLen C r = 2
  · exact Or.inl hD2
  refine Or.inr ?_
  have hD3 : 3 ≤ intLen C r := by omega
  have hj01 : j0 ≠ j1 := fun h => by
    have := congrArg Fin.val h
    omega
  have he01 : e0 ≠ e1 := fun h => by
    have := congrArg Fin.val h
    omega
  have hvv := sum_two_le (vDef C r) hj01
  have hee := sum_two_le (eDef C r) he01
  refine ⟨hD3, two_defects_intTEff_ge_120 (by omega), fun k hk1 hk2 => ?_,
    fun k hk1 hk2 => ?_, ?_, ?_⟩
  · obtain ⟨j, hj⟩ : ∃ j : Fin (intLen C r - 1), j.val + 1 = k :=
      ⟨⟨k - 1, by omega⟩, by show k - 1 + 1 = k; omega⟩
    have hjj0 : j0 ≠ j := fun h => by
      have := congrArg Fin.val h
      omega
    have hjj1 : j ≠ j1 := fun h => by
      have := congrArg Fin.val h
      omega
    have h3 := sum_three_le (vDef C r) hjj0 hj01 hjj1
    have hvj := vDef_cases C r j
    rw [hj] at hvj
    rcases hvj with ⟨h4, -⟩ | ⟨-, hv⟩ | ⟨-, hv⟩
    · exact h4
    · omega
    · omega
  · obtain ⟨e, he⟩ : ∃ e : Fin (intLen C r), e.val = k := ⟨⟨k, by omega⟩, rfl⟩
    have hee0 : e0 ≠ e := fun h => by
      have := congrArg Fin.val h
      omega
    have hee1 : e ≠ e1 := fun h => by
      have := congrArg Fin.val h
      omega
    have h3 := sum_three_le (eDef C r) hee0 he01 hee1
    have hbe := eDef_cases C r e
    rw [he] at hbe
    rcases hbe with ⟨ht, -⟩ | ⟨-, hb⟩
    · exact ht
    · omega
  · rcases hb0 with ⟨ht, hb⟩ | ⟨ht, hb⟩
    · rcases hv0 with ⟨-, hv⟩ | ⟨h5, -⟩ | ⟨-, hv⟩
      · omega
      · exact Or.inl ⟨ht, h5⟩
      · omega
    · rcases hv0 with ⟨h4, -⟩ | ⟨-, hv⟩ | ⟨-, hv⟩
      · exact Or.inr ⟨ht, h4⟩
      · omega
      · omega
  · rcases hb1 with ⟨ht, hb⟩ | ⟨ht, hb⟩
    · rcases hv1 with ⟨-, hv⟩ | ⟨h5, -⟩ | ⟨-, hv⟩
      · omega
      · exact Or.inl ⟨ht, h5⟩
      · omega
    · rcases hv1 with ⟨h4, -⟩ | ⟨-, hv⟩ | ⟨-, hv⟩
      · exact Or.inr ⟨ht, h4⟩
      · omega
      · omega

/-- **The four double-end classes by the end-edge flags `(t0, tL)`:** `E5_5` (both end edges
triangular, both end vertices of degree `5`), `E5_nt`, `Ent_5`, `Ent_nt`. -/
theorem DoubleEnd.classes (h : DoubleEnd C r) :
    (isTriEdge M.X C (intVert C r 0) ∧ isTriEdge M.X C (intVert C r (intLen C r - 1)) ∧
      (unitNbs M.X (C.poly.v (intVert C r 1))).card = 5 ∧
      (unitNbs M.X (C.poly.v (intVert C r (intLen C r - 1)))).card = 5) ∨
    (isTriEdge M.X C (intVert C r 0) ∧ ¬ isTriEdge M.X C (intVert C r (intLen C r - 1)) ∧
      (unitNbs M.X (C.poly.v (intVert C r 1))).card = 5 ∧
      (unitNbs M.X (C.poly.v (intVert C r (intLen C r - 1)))).card = 4) ∨
    (¬ isTriEdge M.X C (intVert C r 0) ∧ isTriEdge M.X C (intVert C r (intLen C r - 1)) ∧
      (unitNbs M.X (C.poly.v (intVert C r 1))).card = 4 ∧
      (unitNbs M.X (C.poly.v (intVert C r (intLen C r - 1)))).card = 5) ∨
    (¬ isTriEdge M.X C (intVert C r 0) ∧ ¬ isTriEdge M.X C (intVert C r (intLen C r - 1)) ∧
      (unitNbs M.X (C.poly.v (intVert C r 1))).card = 4 ∧
      (unitNbs M.X (C.poly.v (intVert C r (intLen C r - 1)))).card = 4) := by
  rcases h.hleft with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h.hright with ⟨c, d⟩ | ⟨c, d⟩
  · exact Or.inl ⟨a, c, b, d⟩
  · exact Or.inr (Or.inl ⟨a, c, b, d⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨a, c, b, d⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a, c, b, d⟩))

/-! ### 3.7 The bands `[120°, 125°)`, `[125°, 150°)`, the sinks and the `M1` class records -/

/-- **`[120°, 150°)` (`E*`, `S4*`): `W = -600`** from the tautological band. -/
theorem band_120_cert (h : ((1200 : ℤ) : ℝ) * ddeg ≤ intTEff C r) :
    V9Cert C r (-600) .none .none 0 0 ∅ ∅ :=
  V9Cert.of_intTEff_ge 1200 (by norm_num) h

/-- **`[125°, 150°)`: `W_lo = -600`, `Δ = 50` (`W = -650`), `bins = [(0, 50)]`.** -/
theorem band_125_classOK (h : ((1250 : ℤ) : ℝ) * ddeg ≤ intTEff C r) {n : ℕ} {sink : Bool}
    {la ra : ℕ} {g : GeomBlockSpec} (hg : sink = false → IntervalNodeOK C g r)
    (hLA : la = 1 → LeftAnchorOK C r) (hRA : ra = 1 → RightAnchorOK C r) :
    ClassV9OK C r
      (mkClassV9 n (-600) 50 [(0, 50)] .none .none 0 0 ∅ ∅ false false sink la ra g) := by
  have hd := ddeg_pos
  have h12 : ((1200 : ℤ) : ℝ) * ddeg ≤ intTEff C r := by
    push_cast at h ⊢
    linarith
  exact (band_120_cert h12).classOK (by norm_num) (realBinsCover_single (by norm_num))
    (by simpa using h) (by norm_num) (by norm_num) hg hLA hRA

/-- **`BIG_CW_sink` (`T_eff ≥ 150°`): `W = -900`.** -/
theorem bigCW_cert (h : ((1500 : ℤ) : ℝ) * ddeg ≤ intTEff C r) :
    V9Cert C r (-900) .none .none 0 0 ∅ ∅ :=
  V9Cert.of_intTEff_ge 1500 (by norm_num) h

/-- **`S4` sinks (`S4_hi_FF_both_tri`, `S4_Ltri`, `S4_Rtri`, `S4_m1`; `LF = RF = False`,
`hiT_delta = 0`, `is_sink = True`) with truthful 2-bit `(LeftAnchorOK, RightAnchorOK)`
anchors.** -/
theorem s4_sink_classOK (h : ((1200 : ℤ) : ℝ) * ddeg ≤ intTEff C r) {n : ℕ} {la ra : ℕ}
    {g : GeomBlockSpec} (hLA : la = 1 → LeftAnchorOK C r) (hRA : ra = 1 → RightAnchorOK C r) :
    ClassV9OK C r
      (mkClassV9 n (-600) 0 [(0, 0)] .none .none 0 0 ∅ ∅ false false true la ra g) :=
  (band_120_cert h).classOK_base (by norm_num) (by norm_num)
    (fun hs => absurd hs (by simp)) hLA hRA

/-- **`BIG_CW_sink` class record.** -/
theorem bigCW_sink_classOK (h : ((1500 : ℤ) : ℝ) * ddeg ≤ intTEff C r) {n : ℕ} {la ra : ℕ}
    {g : GeomBlockSpec} (hLA : la = 1 → LeftAnchorOK C r) (hRA : ra = 1 → RightAnchorOK C r) :
    ClassV9OK C r
      (mkClassV9 n (-900) 0 [(0, 0)] .none .none 0 0 ∅ ∅ false false true la ra g) :=
  (bigCW_cert h).classOK_base (by norm_num) (by norm_num)
    (fun hs => absurd hs (by simp)) hLA hRA

/-- **Exhaustive `T_eff ≥ 120°` routing.** Every interval with `T_eff ≥ 120°` carries the `S4`
weight `-600`; it is `BIG_CW_sink` (`T_eff ≥ 150°`, `W = -900`), or `S4_m1` (an `M1` edge in the
band `[60°, 90°)` of `dm1`), or it has a truthful `tri4` anchor (`S4_hi_FF_both_tri` /
`S4_Ltri` / `S4_Rtri` by the two anchor bits), or — neither anchor — it has `D = 2` or is a
`DoubleEnd` interval (`E5_5 / E5_nt / Ent_5 / Ent_nt`). -/
theorem s4_routing (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (hT : ((1200 : ℤ) : ℝ) * ddeg ≤ intTEff C r) :
    V9Cert C r (-600) .none .none 0 0 ∅ ∅ ∧
    ((((1500 : ℤ) : ℝ) * ddeg ≤ intTEff C r ∧ V9Cert C r (-900) .none .none 0 0 ∅ ∅) ∨
     (IsM1Edge C r ∧ M1Band.s4.In (m1Delta C r)) ∨
     (¬ IsM1Edge C r ∧ intTEff C r < ((1500 : ℤ) : ℝ) * ddeg ∧
       (LeftAnchorOK C r ∨ RightAnchorOK C r)) ∨
     (¬ IsM1Edge C r ∧ ¬ LeftAnchorOK C r ∧ ¬ RightAnchorOK C r ∧
       (intLen C r = 2 ∨ DoubleEnd C r))) := by
  refine ⟨band_120_cert hT, ?_⟩
  by_cases hbig : ((1500 : ℤ) : ℝ) * ddeg ≤ intTEff C r
  · exact Or.inl ⟨hbig, bigCW_cert hbig⟩
  have hlt := not_le.mp hbig
  by_cases hm : IsM1Edge C r
  · exact Or.inr (Or.inl ⟨hm, (m1_band_s4_big hm).1.mpr ⟨hT, hlt⟩⟩)
  by_cases hLA : LeftAnchorOK C r
  · exact Or.inr (Or.inr (Or.inl ⟨hm, hlt, Or.inl hLA⟩))
  by_cases hRA : RightAnchorOK C r
  · exact Or.inr (Or.inr (Or.inl ⟨hm, hlt, Or.inr hRA⟩))
  exact Or.inr (Or.inr (Or.inr ⟨hm, hLA, hRA, doubleEnd_of_not_anchors_lt_150 hm hLA hRA hlt⟩))

/-- **`M1_lo` / `M1_lo_h2_hiT` class records with both junction certificates.** For an `M1`
corner with `dm1 ≤ 17°` and ANY realized side kinds there are slacks such that the base node
(`W_lo = 0`, `Δ = 0`) — and, when `dm1 ≥ 6°`, its `hiT` twin (`Δ = 60`, `W = -60`,
`bins = [(0, 60)]`) — satisfies `ClassV9OK` with tag `m1Lo` on both sides, together with the
`M1JuncV9` certificates of BOTH adjacent junctions for the same slacks. -/
theorem m1_lo_classV9 {rL : Fin (numIntervals C)}
    (hr : cycNext (numIntervals_pos C) rL = r) (h : M1Corner C r)
    (hdm : m1Delta C r ≤ (170 : ℝ) * ddeg)
    {kL kR : M1Side} {eL eR : ℝ} (hsL : M1LeftSideExt C rL kL eL)
    (hsR : M1RightSideExt C r kR eR) (n : ℕ) (bL bR : Bool) {g : GeomBlockSpec}
    (hg : IntervalNodeOK C g r) :
    ∃ slL slR : ℝ,
      ClassV9OK C r (mkClassV9 n 0 0 [(0, 0)] FlankTagV9.m1Lo FlankTagV9.m1Lo slL slR ∅ ∅
        bL bR false 0 0 g) ∧
      ((60 : ℝ) * ddeg ≤ m1Delta C r →
        ClassV9OK C r (mkClassV9 n 0 60 [(0, 60)] FlankTagV9.m1Lo FlankTagV9.m1Lo slL slR ∅ ∅
          bL bR false 0 0 g)) ∧
      M1JuncV9 C rL r FlankTagV9.m1Lo kL kR eL eR slL slR := by
  obtain ⟨slL, slR, hz, hj⟩ := m1_lo_v9_junctions hr h hdm hsL hsR
  have hc : V9Cert C r 0 FlankTagV9.m1Lo FlankTagV9.m1Lo slL slR ∅ ∅ :=
    ⟨hz, lFlankOKV9_m1 _ _ _ _, rFlankOKV9_m1 _ _ _ _⟩
  have hm := isM1Edge_of_m1Corner h
  refine ⟨slL, slR, hc.classOK_base (by norm_num) (by norm_num) (fun _ => hg)
    (fun h0 => absurd h0 (by norm_num)) (fun h0 => absurd h0 (by norm_num)), fun h60 => ?_, hj⟩
  refine hc.classOK (by norm_num) (realBinsCover_single (by norm_num)) ?_ (by norm_num)
    (by norm_num) (fun _ => hg) (fun h0 => absurd h0 (by norm_num))
    (fun h0 => absurd h0 (by norm_num))
  rw [hm.intTEff_eq, pi_div_three_eq_ddeg]
  push_cast
  linarith

/-- **`M1_hi` class record with both junction certificates** (`17° ≤ dm1 ≤ 30°`,
`W_lo = -170`, `Δ = 0`, tag `m1Hi`). -/
theorem m1_hi_classV9 {rL : Fin (numIntervals C)}
    (hr : cycNext (numIntervals_pos C) rL = r) (h : M1Corner C r)
    (hdm_lo : (170 : ℝ) * ddeg ≤ m1Delta C r) (hdm_hi : m1Delta C r ≤ (300 : ℝ) * ddeg)
    {kL kR : M1Side} {eL eR : ℝ} (hsL : M1LeftSideExt C rL kL eL)
    (hsR : M1RightSideExt C r kR eR) (n : ℕ) (bL bR : Bool) {g : GeomBlockSpec}
    (hg : IntervalNodeOK C g r) :
    ∃ slL slR : ℝ,
      ClassV9OK C r (mkClassV9 n (-170) 0 [(0, 0)] FlankTagV9.m1Hi FlankTagV9.m1Hi slL slR ∅ ∅
        bL bR false 0 0 g) ∧
      M1JuncV9 C rL r FlankTagV9.m1Hi kL kR eL eR slL slR := by
  obtain ⟨slL, slR, hz, hj⟩ := m1_hi_v9_junctions hr h hdm_lo hdm_hi hsL hsR
  have hc : V9Cert C r (-170) FlankTagV9.m1Hi FlankTagV9.m1Hi slL slR ∅ ∅ :=
    ⟨hz, lFlankOKV9_m1 _ _ _ _, rFlankOKV9_m1 _ _ _ _⟩
  exact ⟨slL, slR, hc.classOK_base (by norm_num) (by norm_num) (fun _ => hg)
    (fun h0 => absurd h0 (by norm_num)) (fun h0 => absurd h0 (by norm_num)), hj⟩

/-- **`M1_h3` / `S4_m1` / `BIG_CW` and every non-corner `M1` edge:** the band class with tag
`m1Zero` on both sides (all junction costs `0`), zero slacks. -/
theorem m1_zero_classV9 (h : IsM1Edge C r) {b : M1Band} (hb : b.In (m1Delta C r)) (n : ℕ)
    (sink : Bool) {g : GeomBlockSpec} (hg : sink = false → IntervalNodeOK C g r) :
    ClassV9OK C r (mkClassV9 n b.W 0 [(0, 0)] FlankTagV9.m1Zero FlankTagV9.m1Zero 0 0 ∅ ∅
      false false sink 0 0 g) := by
  have hc : V9Cert C r b.W FlankTagV9.m1Zero FlankTagV9.m1Zero 0 0 ∅ ∅ :=
    ⟨m1_band_zoneCert h hb, lFlankOKV9_m1 _ _ _ _, rFlankOKV9_m1 _ _ _ _⟩
  exact hc.classOK_base (M1Band.W_bounds b).1 (M1Band.W_bounds b).2 hg
    (fun h0 => absurd h0 (by norm_num)) (fun h0 => absurd h0 (by norm_num))

/-! ### 3.8 Zero gaps: every interval has a sound `v9` class -/

/-- The `v9` flank tag of a base flank tag. -/
def tagOfBase : FlankTag → FlankTagV9
  | .none => .none
  | .plain => .plain
  | .tau ρ => .twoTau ρ

theorem tagOfBase_toBase (t : FlankTag) : (tagOfBase t).toBase = t := by cases t <;> rfl

/-- The `v9` class record of a base class record of `OuterClassifyBase`. -/
noncomputable def classOfBase (cls : IntervalClass) : ClassV9 :=
  mkClassV9 cls.nodeId cls.W_lo cls.Δ cls.bins (tagOfBase cls.flL) (tagOfBase cls.flR)
    cls.slL cls.slR cls.UL cls.UR false false cls.isSink cls.leftAnc cls.rightAnc cls.geom

/-- Every sound base class is a sound `v9` class. -/
theorem classV9OK_ofBase {cls : IntervalClass} (h : ClassOK C r cls) :
    ClassV9OK C r (classOfBase cls) where
  hzone := h.hzone
  hΔ := h.hΔ
  hcov := h.hcov
  hhiT := h.hhiT
  hW_lo := h.hW_lo
  hW_hi := h.hW_hi
  hflL := by
    show LFlankOK C r (tagOfBase cls.flL).toBase cls.slL cls.UL
    rw [tagOfBase_toBase]
    exact h.hflL
  hflR := by
    show RFlankOK C r (tagOfBase cls.flR).toBase cls.slR cls.UR
    rw [tagOfBase_toBase]
    exact h.hflR
  hgeom := h.hgeom
  hLA := h.hLA
  hRA := h.hRA

/-- **Zero gaps:** every interval of every outer boundary has a sound `v9` class record with any
prescribed node id (the coarse `T_eff`-band class: no flanks, `Δ = 0`; a sink exactly for
`T_eff ≥ 150°`). The fine certificates of this file refine it. -/
theorem exists_classV9OK (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (n : ℕ) :
    ∃ cls : ClassV9, ClassV9OK C r cls ∧ cls.nodeId = n ∧ cls.flL = .none ∧
      cls.flR = .none ∧ cls.Δ = 0 ∧
      (cls.isSink = true ↔ ((1500 : ℤ) : ℝ) * ddeg ≤ intTEff C r) := by
  obtain ⟨cls, hok, hn, hL, hR, hΔ, hs⟩ := exists_classOK C r n
  refine ⟨classOfBase cls, classV9OK_ofBase hok, hn, ?_, ?_, hΔ, hs⟩
  · show tagOfBase cls.flL = .none
    rw [hL]
    rfl
  · show tagOfBase cls.flR = .none
    rw [hR]
    rfl

/-- **Zero-gap corollary:** every outer boundary has a sound `v9` classification without `M1`
tags, hence (with table agreement) an `OuterAssignment` by
`exists_outerAssignment_of_v9_class`. -/
theorem exists_classificationV9 (C : OuterBoundary M.X) (nodeOf : Fin (numIntervals C) → ℕ) :
    ∃ classOf : Fin (numIntervals C) → ClassV9,
      (∀ r, ClassV9OK C r (classOf r)) ∧ (∀ r, (classOf r).nodeId = nodeOf r) ∧
      M1ExtSupply C classOf := by
  choose classOf h1 h2 h3 h4 _ _ using fun r => exists_classV9OK C r (nodeOf r)
  refine ⟨classOf, h1, h2, m1ExtSupply_of_no_m1 (fun r => ?_) (fun r => ?_)⟩
  · rw [h3 r]
    rfl
  · rw [h4 r]
    rfl

end Part3

/-! ## Part 2: the `mnti` pentagon (`forbid_33` → `W = 0`, `only_33` → `W = -259` or `S4`) -/

section Part2

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X} {r : Fin (numIntervals C)}

/-! ### 2.1 The corner neighbors `w_a`, `w_b` of a non-triangular edge -/

private lemma finset_fourth {S : Finset Plane} {a b c : Plane} (hS : S.card = 4) (ha : a ∈ S)
    (hb : b ∈ S) (hc : c ∈ S) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ w, w ∈ S ∧ w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ ∀ x ∈ S, x = w ∨ x = a ∨ x = b ∨ x = c := by
  classical
  have hT : ({a, b, c} : Finset Plane) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hTc : ({a, b, c} : Finset Plane).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  have h1 : (S \ {a, b, c}).card = 1 := by
    have := Finset.card_sdiff_add_card_eq_card hT
    omega
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
  have hwm : w ∈ S \ {a, b, c} := by rw [hw]; exact Finset.mem_singleton_self w
  obtain ⟨hwS, hwT⟩ := Finset.mem_sdiff.mp hwm
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwT
  refine ⟨w, hwS, hwT.1, hwT.2.1, hwT.2.2, fun x hx => ?_⟩
  by_cases hxT : x ∈ ({a, b, c} : Finset Plane)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hxT
    exact Or.inr hxT
  · have hx' : x ∈ S \ {a, b, c} := Finset.mem_sdiff.mpr ⟨hx, hxT⟩
    rw [hw] at hx'
    exact Or.inl (Finset.mem_singleton.mp hx')

/-- **The corner neighbor `w_a` (left endpoint `p_a = v i` of a non-triangular edge `i`).** If
`p_a` has degree `4` and the edge before it is triangular, then besides `p_{a-1}`, the apex
`q_{a-1}` and `p_b` it has exactly ONE further unit neighbor `w_a`; its neighbor set is
`{w_a, p_{a-1}, q_{a-1}, p_b}` and `deg w_a ≤ 5`. -/
theorem midnt_exists_wA (i : Fin C.poly.verts.length)
    (hdeg : (unitNbs M.X (C.poly.v i)).card = 4)
    (htriL : isTriEdge M.X C (C.poly.prev i)) (hnt : ¬ isTriEdge M.X C i) :
    ∃ wa : Plane, wa ∈ unitNbs M.X (C.poly.v i) ∧
      wa ≠ C.poly.v (C.poly.prev i) ∧
      wa ≠ qInt (C.poly.v (C.poly.prev i)) (C.poly.v i) ∧
      wa ≠ C.poly.v (C.poly.next i) ∧
      unitNbs M.X (C.poly.v i) ⊆
        ({wa, C.poly.v (C.poly.prev i), qInt (C.poly.v (C.poly.prev i)) (C.poly.v i),
          C.poly.v (C.poly.next i)} : Finset Plane) ∧
      (unitNbs M.X wa).card ≤ 5 := by
  have heP : dist (C.poly.v (C.poly.prev i)) (C.poly.v i) = 1 := by
    have := C.edge_dist_one (C.poly.prev i)
    rwa [C.poly.next_prev] at this
  have hq := qInt_dists heP
  have hqX : qInt (C.poly.v (C.poly.prev i)) (C.poly.v i) ∈ M.X := by
    unfold isTriEdge at htriL
    rwa [C.poly.next_prev] at htriL
  have hP : C.poly.v (C.poly.prev i) ∈ unitNbs M.X (C.poly.v i) :=
    Finset.mem_filter.mpr ⟨C.mem_X _, by rw [dist_comm]; exact heP⟩
  have hQ : qInt (C.poly.v (C.poly.prev i)) (C.poly.v i) ∈ unitNbs M.X (C.poly.v i) :=
    Finset.mem_filter.mpr ⟨hqX, hq.2⟩
  have hN : C.poly.v (C.poly.next i) ∈ unitNbs M.X (C.poly.v i) :=
    Finset.mem_filter.mpr ⟨C.mem_X _, C.edge_dist_one i⟩
  have hPQ : C.poly.v (C.poly.prev i) ≠ qInt (C.poly.v (C.poly.prev i)) (C.poly.v i) :=
    fun h => by
      have h1 := hq.1
      rw [← h, dist_self] at h1
      norm_num at h1
  have hPN : C.poly.v (C.poly.prev i) ≠ C.poly.v (C.poly.next i) :=
    fun h => C.poly.prev_ne_next i (C.poly.v_inj h)
  have hQN : qInt (C.poly.v (C.poly.prev i)) (C.poly.v i) ≠ C.poly.v (C.poly.next i) :=
    fun h => hnt ((isTriEdge_iff_exists_common_nb C i).mpr
      ⟨C.poly.v (C.poly.prev i), C.mem_X _, by rw [dist_comm]; exact heP,
        by rw [← h, dist_comm]; exact hq.1⟩)
  obtain ⟨wa, hwS, hwP, hwQ, hwN, hall⟩ := finset_fourth hdeg hP hQ hN hPQ hPN hQN
  have hsub : unitNbs M.X (C.poly.v i) ⊆
      ({wa, C.poly.v (C.poly.prev i), qInt (C.poly.v (C.poly.prev i)) (C.poly.v i),
        C.poly.v (C.poly.next i)} : Finset Plane) := fun x hx => by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact hall x hx
  exact ⟨wa, hwS, hwP, hwQ, hwN, hsub, midnt_wA_deg_le_five i hwS hsub hnt⟩

/-- **The corner neighbor `w_b` (right endpoint `p_b = v (next i)` of a non-triangular edge
`i`).** If `p_b` has degree `4` and the edge after it is triangular, then besides `p_{b+1}`, the
apex `q_b` and `p_a` it has exactly ONE further unit neighbor `w_b`; its neighbor set is
`{w_b, p_{b+1}, q_b, p_a}` and `deg w_b ≤ 5`. -/
theorem midnt_exists_wB (i : Fin C.poly.verts.length)
    (hdeg : (unitNbs M.X (C.poly.v (C.poly.next i))).card = 4)
    (htriR : isTriEdge M.X C (C.poly.next i)) (hnt : ¬ isTriEdge M.X C i) :
    ∃ wb : Plane, wb ∈ unitNbs M.X (C.poly.v (C.poly.next i)) ∧
      wb ≠ C.poly.v (C.poly.next (C.poly.next i)) ∧
      wb ≠ qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i))) ∧
      wb ≠ C.poly.v i ∧
      unitNbs M.X (C.poly.v (C.poly.next i)) ⊆
        ({wb, C.poly.v (C.poly.next (C.poly.next i)),
          qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i))),
          C.poly.v i} : Finset Plane) ∧
      (unitNbs M.X wb).card ≤ 5 := by
  have heN : dist (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i))) = 1 :=
    C.edge_dist_one (C.poly.next i)
  have hq := qInt_dists heN
  have hqX : qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i))) ∈ M.X :=
    htriR
  have hNN : C.poly.v (C.poly.next (C.poly.next i)) ∈ unitNbs M.X (C.poly.v (C.poly.next i)) :=
    Finset.mem_filter.mpr ⟨C.mem_X _, heN⟩
  have hQ : qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i))) ∈
      unitNbs M.X (C.poly.v (C.poly.next i)) := Finset.mem_filter.mpr ⟨hqX, hq.1⟩
  have hI : C.poly.v i ∈ unitNbs M.X (C.poly.v (C.poly.next i)) :=
    Finset.mem_filter.mpr ⟨C.mem_X _, by rw [dist_comm]; exact C.edge_dist_one i⟩
  have hNQ : C.poly.v (C.poly.next (C.poly.next i)) ≠
      qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i))) := fun h => by
    have h1 := hq.2
    rw [← h, dist_self] at h1
    norm_num at h1
  have hNI : C.poly.v (C.poly.next (C.poly.next i)) ≠ C.poly.v i := fun h =>
    C.poly.prev_ne_next (C.poly.next i) (by rw [C.poly.prev_next]; exact (C.poly.v_inj h).symm)
  have hQI : qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i))) ≠
      C.poly.v i := fun h => by
    have h1 : dist (C.poly.v (C.poly.next (C.poly.next i))) (C.poly.v i) = 1 := by
      rw [← h]; exact hq.2
    exact hnt ((isTriEdge_iff_exists_common_nb C i).mpr
      ⟨C.poly.v (C.poly.next (C.poly.next i)), C.mem_X _, by rw [dist_comm]; exact h1, heN⟩)
  obtain ⟨wb, hwS, hwN, hwQ, hwI, hall⟩ := finset_fourth hdeg hNN hQ hI hNQ hNI hQI
  have hsub : unitNbs M.X (C.poly.v (C.poly.next i)) ⊆
      ({wb, C.poly.v (C.poly.next (C.poly.next i)),
        qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i))),
        C.poly.v i} : Finset Plane) := fun x hx => by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact hall x hx
  exact ⟨wb, hwS, hwN, hwQ, hwI, hsub, midnt_wB_deg_le_five i hwS hsub hnt⟩

/-- **The `mnti` corner on `C`.** Every `mnti` interval has its non-triangular edge at an
interior edge index `m + 1` (`m + 3 ≤ D`), both end edges triangular, and the two corner
neighbors `w_a` (at `p_{m+1}`), `w_b` (at `p_{m+2}`) — the unique unit neighbors outside the
boundary and the adjacent apex — both of degree `≤ 5`. -/
theorem mnti_corner_exists (hfam : IntervalNodeFamily C r .mnti) :
    ∃ (m : ℕ) (wa wb : Plane), m + 3 ≤ intLen C r ∧
      ¬ isTriEdge M.X C (intVert C r (m + 1)) ∧
      isTriEdge M.X C (deg3Idx C r) ∧
      isTriEdge M.X C (C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) r))) ∧
      wa ∈ unitNbs M.X (C.poly.v (intVert C r (m + 1))) ∧
      unitNbs M.X (C.poly.v (intVert C r (m + 1))) ⊆
        ({wa, C.poly.v (intVert C r m),
          qInt (C.poly.v (intVert C r m)) (C.poly.v (intVert C r (m + 1))),
          C.poly.v (intVert C r (m + 2))} : Finset Plane) ∧
      wb ∈ unitNbs M.X (C.poly.v (intVert C r (m + 2))) ∧
      unitNbs M.X (C.poly.v (intVert C r (m + 2))) ⊆
        ({wb, C.poly.v (intVert C r (m + 3)),
          qInt (C.poly.v (intVert C r (m + 2))) (C.poly.v (intVert C r (m + 3))),
          C.poly.v (intVert C r (m + 1))} : Finset Plane) ∧
      (unitNbs M.X wa).card ≤ 5 ∧ (unitNbs M.X wb).card ≤ 5 := by
  cases hfam with
  | mnti hlen e he0 he1 hdeg4 hnt =>
    obtain ⟨m, hm⟩ : ∃ m, m + 1 = e.val := ⟨e.val - 1, by omega⟩
    have hntE : ¬ isTriEdge M.X C (intVert C r (m + 1)) := by rw [hm]; exact hnt.1
    have htri : ∀ k, k < intLen C r → k ≠ m + 1 → isTriEdge M.X C (intVert C r k) :=
      fun k hk hne => hnt.2 ⟨k, hk⟩ (fun h => by
        have h' : k = e.val := congrArg Fin.val h
        omega)
    have hdegA : (unitNbs M.X (C.poly.v (intVert C r (m + 1)))).card = 4 :=
      hdeg4 ⟨m, by omega⟩
    have hdegB : (unitNbs M.X (C.poly.v (intVert C r (m + 2)))).card = 4 :=
      hdeg4 ⟨m + 1, by omega⟩
    have hfirst : isTriEdge M.X C (deg3Idx C r) := by
      have := htri 0 (by omega) (by omega)
      rwa [intVert_zero] at this
    have hlast : isTriEdge M.X C (C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) r))) := by
      rw [intLastEdge_eq]
      exact htri (intLen C r - 1) (by omega) (by omega)
    have hA := midnt_exists_wA (intVert C r (m + 1)) hdegA
      (by rw [intVert_prev_succ]; exact htri m (by omega) (by omega)) hntE
    rw [intVert_prev_succ, intVert_next] at hA
    have hB := midnt_exists_wB (intVert C r (m + 1))
      (by rw [intVert_next]; exact hdegB)
      (by rw [intVert_next]; exact htri (m + 2) (by omega) (by omega)) hntE
    rw [intVert_next, intVert_next] at hB
    obtain ⟨wa, ha1, -, -, -, ha2, ha3⟩ := hA
    obtain ⟨wb, hb1, -, -, -, hb2, hb3⟩ := hB
    exact ⟨m, wa, wb, by omega, hntE, hfirst, hlast, ha1, ha2, hb1, hb2, ha3, hb3⟩

/-! ### 2.2 The three `only_33` routes and the class certificates -/

/-- **Angle-level witness of an `only_33` corner** at the non-triangular edge `m + 1` of `r`
(`p_a = p_{m+1}`, `p_b = p_{m+2}`), one constructor per sub-case of the dichotomy:
* `aw1`: `dist w_a w_b = 1` — three outward neighbors pack on both sides
  (`OuterM1Credits.midnt_aw1_turn_le_neg600`);
* `zeroShared`: `w_a`, `w_b` share no outward neighbor — the arc packing of the outward
  neighbors (`OuterM1Credits.midnt_zero_shared_turn_le_neg600`);
* `shared`: `w_a`, `w_b` share an outward neighbor `s₁` — the pentagon `p_a, p_b, w_b, s₁, w_a`
  in the walk frame (`OuterM1Credits.midnt_only33_conc_gt_259`).
The fields are exactly the hypotheses of the cited upstream lemmas (sector / packing facts of
the outward neighbors of `w_a`, `w_b`). -/
inductive MntiOnly33Geom (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (m : ℕ) : Prop
  | aw1 {βa αa βb αb : ℝ}
      (hpa : 2 * (Real.pi / 3) ≤ (βa + αa) - Real.pi / 3)
      (hpb : 2 * (Real.pi / 3) ≤ (βb + αb) - Real.pi / 3)
      (hca : βa + αa - 2 * Real.pi / 3 ≤ intConc C r m)
      (hcb : βb + αb - 2 * Real.pi / 3 ≤ intConc C r (m + 1)) : MntiOnly33Geom C r m
  | zeroShared {τL τR span : ℝ} (hpack : 4 * (Real.pi / 3) ≤ span)
      (hspan : span ≤ Real.pi + τL + τR)
      (hτ : Real.pi / 3 + (τL + τR) ≤ intConc C r m + intConc C r (m + 1)) :
      MntiOnly33Geom C r m
  | shared {wa wb s₁ : Plane} {ba bb γa γb : ℝ}
      (hwa : wa = C.poly.v (intVert C r (m + 1)) +
        uVec (walkAngle C (deg3Idx C r) (m + 1) + ba))
      (hwb : wb = C.poly.v (intVert C r (m + 2)) +
        uVec (walkAngle C (deg3Idx C r) (m + 1) + Real.pi - bb))
      (hsa : s₁ = wa + uVec (walkAngle C (deg3Idx C r) (m + 1) + ba + Real.pi + γa))
      (hsb : s₁ = wb + uVec (walkAngle C (deg3Idx C r) (m + 1) - bb - γb))
      (hγa_lo : Real.pi / 3 ≤ γa) (hγa_hi : γa ≤ Real.pi)
      (hγb_lo : Real.pi / 3 ≤ γb) (hγb_hi : γb ≤ Real.pi)
      (hθ_lo : 0 ≤ 2 * Real.pi - ba - bb - (γa + γb) / 2)
      (hθ_hi : 2 * Real.pi - ba - bb - (γa + γb) / 2 ≤ Real.pi)
      (hga : ba - Real.pi / 3 + max 0 (γa - 2 * Real.pi / 3) ≤ intConc C r m)
      (hgb : bb - Real.pi / 3 + max 0 (γb - 2 * Real.pi / 3) ≤ intConc C r (m + 1)) :
      MntiOnly33Geom C r m

/-- **The `only_33` dichotomy:** an `only_33` corner forces `T_eff ≥ 120°` (`dist w_a w_b = 1`
or no shared outward neighbor: `S4`), or the pentagon concavity
`π/3 + 259 * ddeg ≤ intConc m + intConc (m + 1)` (shared outward neighbor: `mnti_hi`). -/
theorem mnti_only33_routes {m : ℕ}
    (htri_L : isTriEdge M.X C (deg3Idx C r))
    (htri_R : isTriEdge M.X C (C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) r))))
    (hm : m + 2 ≤ intLen C r - 1) (h : MntiOnly33Geom C r m) :
    ((1200 : ℤ) : ℝ) * ddeg ≤ intTEff C r ∨
    Real.pi / 3 + (259 : ℝ) * ddeg ≤ intConc C r m + intConc C r (m + 1) := by
  have hemp : ∀ j ∈ (∅ : Finset (Fin (intLen C r - 1))), j.val ≠ m ∧ j.val ≠ m + 1 :=
    fun j hj => absurd hj (Finset.notMem_empty j)
  cases h with
  | aw1 hpa hpb hca hcb =>
    have h1 := midnt_aw1_turn_le_neg600 htri_L htri_R hm ConcCredit.empty ConcCredit.empty
      (Finset.disjoint_empty_left _) hemp hemp hpa hpb hca hcb
    have h2 := intTEff_ge_of_turn_le C r (-600) (by linarith)
    left
    push_cast at h2 ⊢
    linarith
  | zeroShared hpack hspan hτ =>
    have h1 := midnt_zero_shared_turn_le_neg600 htri_L htri_R hm ConcCredit.empty
      ConcCredit.empty (Finset.disjoint_empty_left _) hemp hemp hpack hspan hτ
    have h2 := intTEff_ge_of_turn_le C r (-600) (by linarith)
    left
    push_cast at h2 ⊢
    linarith
  | shared hwa hwb hsa hsb hγa_lo hγa_hi hγb_lo hγb_hi hθ_lo hθ_hi hga hgb =>
    exact Or.inr (le_of_lt (midnt_only33_conc_gt_259 hwa hwb hsa hsb hγa_lo hγa_hi hγb_lo
      hγb_hi hθ_lo hθ_hi hga hgb))

section MntiCerts

variable {tL tR : FlankTagV9} {lenL loR lenR : ℕ} {eL aL eR aR : ℝ} {V U : Finset Plane}

/-- **`mnti_lo` (`forbid_33`, and every `mnti` interval): `W_lo = 0`** with any zero-reserve
flanks on clean windows. -/
theorem mnti_lo_cert (hfam : IntervalNodeFamily C r .mnti)
    (hL : LFlankV9 C r tL lenL eL aL 0 V) (hR : RFlankV9 C r tR loR lenR eR aR 0 U)
    (hLR : lenL ≤ loR) : V9Cert C r 0 tL tR (expo eL 0) (expo eR 0) V U :=
  defect1_h2_cert hfam rfl hL hR hLR

/-- **`mnti_hi` (`only_33`, shared outward neighbor): `W_lo = -259`** with the FULL exposed
flanks strictly left and right of the corner (zero double counting: the flank windows avoid the
corner vertices `m`, `m + 1`). The concavity hypothesis is the conclusion of
`mnti_only33_routes` / `OuterM1Credits.midnt_only33_conc_gt_259`. -/
theorem mnti_hi_cert {m : ℕ}
    (htri_L : isTriEdge M.X C (deg3Idx C r))
    (htri_R : isTriEdge M.X C (C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) r))))
    (hm : m + 2 ≤ intLen C r - 1)
    (hL : LFlankV9 C r tL lenL eL aL 0 V) (hR : RFlankV9 C r tR loR lenR eR aR 0 U)
    (hLm : lenL ≤ m) (hmR : m + 2 ≤ loR)
    (hconc : Real.pi / 3 + (259 : ℝ) * ddeg ≤ intConc C r m + intConc C r (m + 1)) :
    V9Cert C r (-259) tL tR (expo eL 0) (expo eR 0) V U := by
  have h := midnt_only33_turn_le_neg259 htri_L htri_R hm hL.hcred hR.hcred
    (win_disjoint (by omega))
    (fun j hj => by have := mem_win.mp hj; omega)
    (fun j hj => by have := mem_win.mp hj; omega) hconc
  have hxl : expo eL 0 ≤ eL := le_of_eq (expo_zero (le_trans hL.ha0 hL.ha))
  have hyl : expo eR 0 ≤ eR := le_of_eq (expo_zero (le_trans hR.ha0 hR.ha))
  exact ⟨⟨expo_nonneg _ _, expo_nonneg _ _, by linarith⟩, hL.hok, hR.hok⟩

end MntiCerts

/-- **Complete `mnti` routing.** Every `mnti` interval is `mnti_lo` (`W_lo = 0`); its corner
`(m, w_a, w_b)` exists on `C` with `deg w_a, deg w_b ≤ 5`; and an `only_33` corner routes to the
`S4` sink (`T_eff ≥ 120°`, `W = -600`) or to `mnti_hi` (`W_lo = -259`). -/
theorem mnti_dichotomy (hfam : IntervalNodeFamily C r .mnti) :
    V9Cert C r 0 .none .none 0 0 ∅ ∅ ∧
    ∃ (m : ℕ) (wa wb : Plane), m + 3 ≤ intLen C r ∧
      ¬ isTriEdge M.X C (intVert C r (m + 1)) ∧
      wa ∈ unitNbs M.X (C.poly.v (intVert C r (m + 1))) ∧
      wb ∈ unitNbs M.X (C.poly.v (intVert C r (m + 2))) ∧
      (unitNbs M.X wa).card ≤ 5 ∧ (unitNbs M.X wb).card ≤ 5 ∧
      (MntiOnly33Geom C r m →
        (((1200 : ℤ) : ℝ) * ddeg ≤ intTEff C r ∧ V9Cert C r (-600) .none .none 0 0 ∅ ∅) ∨
        (Real.pi / 3 + (259 : ℝ) * ddeg ≤ intConc C r m + intConc C r (m + 1) ∧
          V9Cert C r (-259) .none .none 0 0 ∅ ∅)) := by
  refine ⟨V9Cert.of_zone (ZoneCert.of_family hfam), ?_⟩
  obtain ⟨m, wa, wb, hm, hnt, hf, hl, ha1, -, hb1, -, ha3, hb3⟩ := mnti_corner_exists hfam
  refine ⟨m, wa, wb, hm, hnt, ha1, hb1, ha3, hb3, fun hg => ?_⟩
  rcases mnti_only33_routes hf hl (by omega) hg with h | h
  · exact Or.inl ⟨h, band_120_cert h⟩
  · have hc := mnti_hi_cert hf hl (by omega) LFlankV9.none (RFlankV9.none (m + 2))
      (Nat.zero_le m) (le_refl _) h
    rw [expo_zero (le_refl 0)] at hc
    exact Or.inr ⟨h, hc⟩

/-- **`mnti` `_T75` / `_T90` twins:** `mnti_lo` at `Δ = 150` (`W = -150`) and `Δ = 300`
(`W = -300`), `mnti_hi` at `Δ = 41` (`W = -259 - 41 = -300`), with their single-bin covers. -/
theorem mnti_hiT_splits :
    ((((750 : ℤ) : ℝ) * ddeg ≤ intTEff C r) → intervalTurn C r ≤ ((0 - 150 : ℤ) : ℝ) * ddeg) ∧
    ((((900 : ℤ) : ℝ) * ddeg ≤ intTEff C r) → intervalTurn C r ≤ ((0 - 300 : ℤ) : ℝ) * ddeg) ∧
    ((((900 : ℤ) : ℝ) * ddeg ≤ intTEff C r) →
      intervalTurn C r ≤ ((-259 - 41 : ℤ) : ℝ) * ddeg) ∧
    RealBinsCover 150 [(0, 150)] ∧ RealBinsCover 300 [(0, 300)] ∧
    RealBinsCover 41 [(0, 41)] :=
  ⟨fun h => hiT_of_intTEff_ge (by simpa using h), fun h => hiT_of_intTEff_ge (by simpa using h),
    fun h => hiT_of_intTEff_ge (by simpa using h),
    realBinsCover_single (by norm_num), realBinsCover_single (by norm_num),
    realBinsCover_single (by norm_num)⟩

end Part2

/-! ## Axiom audit -/

#print axioms FlankTagV9.juncW_of_not_mergeable
#print axioms FlankTagV9.juncW_table
#print axioms FlankTagV9.juncW_zero_table
#print axioms FlankTagV9.m1Cost_table
#print axioms rFlankOKV9_none
#print axioms lFlankOKV9_none
#print axioms rFlankOKV9_m1
#print axioms lFlankOKV9_m1
#print axioms rFlankOKV9_free
#print axioms rFlankOKV9_lawA
#print axioms rFlankOKV9_oneTau
#print axioms rFlankOKV9_twoTau
#print axioms lFlankOKV9_free
#print axioms lFlankOKV9_lawA
#print axioms lFlankOKV9_oneTau
#print axioms lFlankOKV9_twoTau
#print axioms RFlankOKV9.mono
#print axioms LFlankOKV9.mono
#print axioms emV9_le_two
#print axioms emSeqV9_lt_four
#print axioms v9_mergeable
#print axioms v9_not_mergeable
#print axioms v9_m1_right
#print axioms v9_m1_left
#print axioms v9_m1_m1
#print axioms junc_cases_v9
#print axioms juncEdgeExt_of_classV9
#print axioms hedge0_of_classV9
#print axioms M1ExtSupply.raw
#print axioms m1ExtSupply_of_no_m1
#print axioms exists_outerAssignment_of_v9_class
#print axioms exists_outerAssignment_of_v9_class_raw
#print axioms ruleWindowGeom_of_v9_class
#print axioms m1_lo_cap_credits
#print axioms m1_hi_cap_credits
#print axioms m1JuncV9_of_caps
#print axioms m1_lo_v9_junctions
#print axioms m1_hi_v9_junctions
#print axioms m1LeftSideExt_none
#print axioms m1RightSideExt_none
#print axioms m1_lo_hiT
#print axioms m1_zero_class
#print axioms expo_nonneg
#print axioms le_expo
#print axioms expo_zero
#print axioms V9Cert.mono
#print axioms V9Cert.dropL
#print axioms V9Cert.dropR
#print axioms V9Cert.of_zone
#print axioms V9Cert.of_turn_le
#print axioms V9Cert.of_intTEff_ge
#print axioms hiT_of_intTEff_ge
#print axioms V9Cert.classOK
#print axioms V9Cert.classOK_base
#print axioms LFlankV9.none
#print axioms LFlankV9.free
#print axioms LFlankV9.oneTau
#print axioms LFlankV9.twoTau
#print axioms RFlankV9.none
#print axioms RFlankV9.free
#print axioms RFlankV9.oneTau
#print axioms RFlankV9.twoTau
#print axioms IntCreditV9.none
#print axioms IntCreditV9.ofFlankAt
#print axioms IntCreditV9.freePair
#print axioms IntCreditV9.mono
#print axioms IntCreditV9.widen
#print axioms IntCreditV9.append
#print axioms v9Cert_of_flanks
#print axioms IntCreditV9.chord300
#print axioms IntCreditV9.chord600
#print axioms IntCreditV9.col3
#print axioms IntCreditV9.oneTau
#print axioms IntCreditV9.twoFree
#print axioms IntCreditV9.threeFree
#print axioms LFreeAt.triFirst
#print axioms RFreeAt.triLast
#print axioms v9Cert_plain
#print axioms c1_h0_cert
#print axioms clean_h0_cert
#print axioms h1_1x_cert
#print axioms h1_bf_cert
#print axioms h1_L_1tau_cert
#print axioms h1_R_1tau_cert
#print axioms ch2A_r01_cert
#print axioms ch2A_ov1x_cert
#print axioms ch2A_d2b_cert
#print axioms ch2A_L_d2b_1tau_cert
#print axioms ch2A_R_d2b_1tau_cert
#print axioms ch2A_LR_d2b_1tau_cert
#print axioms ch2B_cert
#print axioms defect1_h2_cert
#print axioms defect1_h3_1x_cert
#print axioms defect1_h3_bf_cert
#print axioms defect1_h3_R12tau_cert
#print axioms defect1_h3_L12tau_cert
#print axioms s3_hi_cert
#print axioms s3_hi_L1tau_cert
#print axioms s3_hi_R1tau_cert
#print axioms s3_hi_LR1tau_cert
#print axioms s3_hi_numeric
#print axioms m5i_one_one_cert
#print axioms m5i_one_many_cert
#print axioms m5i_many_one_cert
#print axioms m5i_many_many_cert
#print axioms m5i_hiT_splits
#print axioms doubleEnd_of_not_anchors_lt_150
#print axioms DoubleEnd.classes
#print axioms band_120_cert
#print axioms band_125_classOK
#print axioms bigCW_cert
#print axioms s4_sink_classOK
#print axioms bigCW_sink_classOK
#print axioms s4_routing
#print axioms m1_lo_classV9
#print axioms m1_hi_classV9
#print axioms m1_zero_classV9
#print axioms tagOfBase_toBase
#print axioms classV9OK_ofBase
#print axioms exists_classV9OK
#print axioms exists_classificationV9
#print axioms midnt_exists_wA
#print axioms midnt_exists_wB
#print axioms mnti_corner_exists
#print axioms mnti_only33_routes
#print axioms mnti_lo_cert
#print axioms mnti_hi_cert
#print axioms mnti_dichotomy
#print axioms mnti_hiT_splits

end Erdos1066.Lower19_72.OuterClassifyFine
