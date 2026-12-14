module

public import Erdos1066.Lower19_72_OuterStripClass
public import Erdos1066.Lower19_72_OuterGeomBridge
public import Erdos1066.Lower19_72_OuterWindowExec

@[expose] public section

/-!
# Parametric Interval Node Taxonomy, `hiT_delta` Band-Split Trees, & Geometry Classification (`19 / 72`)

Zero-`sorry`, zero-`native_decide` parametric node-specification layer sitting between the exhaustive
interval partition `OuterStripClass.classify_interval_topology`, the tenth-degree band calculus of
`OuterGeomBridge`, and the window coherence bundle `OuterWindowExec.RuleWindowGeom`:

1. **Section 1 (`BandSplitTree`):** pure-kernel recursive tautological `T_eff` band-split trees
   (`leaf nodeId W tLo tHi hiTDelta` / `split θ L R`), a `Bool` validity checker
   `BandSplitTree.valid`, the real-valued leaf selector `BandSplitTree.locate`, and the soundness
   theorem `BandSplitTree.classify`: the leaf reached by `intTEff C r` has the exact
   `IntervalMatchesGeom` angle band, `intervalTurn C r ≤ nodeW nodeId * ddeg`, and the
   `hiT`-deducted flank-slack budget of `OuterStripClass.taut_hiT_slack_deduct`.
2. **Section 2 (`FamilyTag`, `IntervalNodeFamily`):** exhaustive refinement of `IntervalTopology`
   into `triD1`, `m1Edge`, `cleanStrip`, `E5_5`, `A5`, `m5e`, `m5i`, `Ent_5`, `E5_nt`, `Ant`, `mnte`,
   `mnti`, `doubleDefect`, `highDefect`, with boundary-edge flags (`isM1`, `t0`, `tL`), minimal
   lengths, structural base weights, disjoint flank-slack bounds, and tautological band partitions.
3. **Section 3 (`IntervalNodeOK`, `RuleWindowGeom` builders):** universal `IntervalMatchesGeom`
   constructors from flags / families / band-split leaves, and the lifting theorems
   `ruleWindowGeom_of_window` and `ruleWindowGeom_of_occurrence`.
-/

namespace Erdos1066.Lower19_72.OuterNodeSpec

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.CertCheck
open Erdos1066.Lower19_72.OuterDecomp
open Erdos1066.Lower19_72.OuterInterval
open Erdos1066.Lower19_72.OuterTurnBridge
open Erdos1066.Lower19_72.OuterStripClass
open Erdos1066.Lower19_72.OuterWindowBridge
open Erdos1066.Lower19_72.OuterWindowSound
open Erdos1066.Lower19_72.OuterChordCert
open Erdos1066.Lower19_72.OuterChordWindow
open Erdos1066.Lower19_72.OuterGeomBridge
open Erdos1066.Lower19_72.OuterWindowExec

/-! ## Section 1: Pure-Kernel Recursive `hiT_delta` Band-Split Trees -/

/-- A leaf record of a band-split tree: node index, node weight `W` (tenth-degrees), `T_eff` band
`[tLo, tHi]` (tenth-degrees, `ddeg = π / 1800`), and accumulated `hiT_delta`. -/
structure BandLeaf where
  nodeId : Nat
  W : Int
  tLo : Nat
  tHi : Nat
  hiTDelta : Nat
  deriving DecidableEq, Repr

/-- Recursive tautological band-split tree of a base node: every `split θ L R` is the tautology
`T < θ ∨ θ ≤ T` on `T = intTEff C r` (in tenth-degrees). -/
inductive BandSplitTree where
  | leaf (nodeId : Nat) (W : Int) (tLoDdeg tHiDdeg : Nat) (hiTDelta : Nat)
  | split (threshDdeg : Nat) (left right : BandSplitTree)
  deriving DecidableEq, Repr

/-- `baseSpec` with its `T_eff` band narrowed to `[lo, hi]` (all boundary flags unchanged). -/
def narrowSpec (b : GeomBlockSpec) (lo hi : Nat) : GeomBlockSpec :=
  { b with teLo := (lo : Int), teHi := (hi : Int) }

namespace BandSplitTree

/-- All leaves of a band-split tree, left to right. -/
def leaves : BandSplitTree → List BandLeaf
  | leaf n W lo hi δ => [⟨n, W, lo, hi, δ⟩]
  | split _ L R => L.leaves ++ R.leaves

/-- Leaf check on the current band `[lo, hi]`:
* `nodeW nodeId = W`,
* `W ≤ baseW - hiTDelta` and `baseLo + hiTDelta ≤ tLo` (the `hiT` drop is covered by the band),
* the leaf band is exactly the current band,
* turn soundness: `600 ≤ W + tLo` (the band alone forces `intervalTurn ≤ W * ddeg`) or `W = baseW`
  (the leaf inherits the base turn bound),
* `nodeGeom nodeId` is `baseSpec` narrowed to `[tLo, tHi]`. -/
def leafOK (baseW : Int) (baseLo : Nat) (nodeGeom : Nat → GeomBlockSpec) (nodeW : Nat → Int)
    (baseSpec : GeomBlockSpec) (lo hi : Nat)
    (n : Nat) (W : Int) (tLo tHi δ : Nat) : Bool :=
  decide (nodeW n = W) && decide (W ≤ baseW - (δ : Int)) &&
  decide ((baseLo : Int) + (δ : Int) ≤ (tLo : Int)) &&
  decide (tLo = lo) && decide (tHi = hi) &&
  decide (600 ≤ W + (tLo : Int) ∨ W = baseW) &&
  decide (nodeGeom n = narrowSpec baseSpec tLo tHi)

/-- Recursive validity of a band-split tree covering the band `[lo, hi]`. -/
def validAux (baseW : Int) (baseLo : Nat) (nodeGeom : Nat → GeomBlockSpec) (nodeW : Nat → Int)
    (baseSpec : GeomBlockSpec) : Nat → Nat → BandSplitTree → Bool
  | lo, hi, leaf n W tLo tHi δ => leafOK baseW baseLo nodeGeom nodeW baseSpec lo hi n W tLo tHi δ
  | lo, hi, split θ L R =>
    decide (lo < θ) && decide (θ < hi) &&
    validAux baseW baseLo nodeGeom nodeW baseSpec lo θ L &&
    validAux baseW baseLo nodeGeom nodeW baseSpec θ hi R

/-- **Pure-kernel soundness predicate** of a band-split tree `t` for a base node with weight
`baseW`, `T_eff` band `[baseLo, baseHi]`, and geometry `baseSpec`. -/
def valid (baseW : Int) (baseLo baseHi : Nat) (nodeGeom : Nat → GeomBlockSpec) (nodeW : Nat → Int)
    (baseSpec : GeomBlockSpec) (t : BandSplitTree) : Bool :=
  validAux baseW baseLo nodeGeom nodeW baseSpec baseLo baseHi t

/-- The leaf of `t` selected by the real `T_eff` value `T` (`T < θ * ddeg` goes left). -/
noncomputable def locate (T : ℝ) : BandSplitTree → BandLeaf
  | leaf n W lo hi δ => ⟨n, W, lo, hi, δ⟩
  | split θ L R => if T < (θ : ℝ) * ddeg then L.locate T else R.locate T

/-- Real-independent facts certified by `valid` for the leaf `lf` selected at `T`. -/
structure LeafSound (baseW : Int) (baseLo : Nat) (nodeGeom : Nat → GeomBlockSpec)
    (nodeW : Nat → Int) (baseSpec : GeomBlockSpec) (T : ℝ) (lf : BandLeaf) : Prop where
  hW : nodeW lf.nodeId = lf.W
  hW_le : lf.W ≤ baseW - (lf.hiTDelta : Int)
  hlo_base : (baseLo : Int) + (lf.hiTDelta : Int) ≤ (lf.tLo : Int)
  hsound : 600 ≤ lf.W + (lf.tLo : Int) ∨ lf.W = baseW
  hgeom : nodeGeom lf.nodeId = narrowSpec baseSpec lf.tLo lf.tHi
  hT_lo : (lf.tLo : ℝ) * ddeg ≤ T
  hT_hi : T ≤ (lf.tHi : ℝ) * ddeg

/-- Core induction: on a valid tree covering `[lo, hi]`, the leaf located at any
`T ∈ [lo * ddeg, hi * ddeg]` is a genuine leaf, is `LeafSound`, and its band lies inside `[lo, hi]`. -/
theorem locate_sound (baseW : Int) (baseLo : Nat) (nodeGeom : Nat → GeomBlockSpec)
    (nodeW : Nat → Int) (baseSpec : GeomBlockSpec) (T : ℝ) (t : BandSplitTree) :
    ∀ (lo hi : Nat), validAux baseW baseLo nodeGeom nodeW baseSpec lo hi t = true →
      (lo : ℝ) * ddeg ≤ T → T ≤ (hi : ℝ) * ddeg →
      t.locate T ∈ t.leaves ∧
      LeafSound baseW baseLo nodeGeom nodeW baseSpec T (t.locate T) ∧
      lo ≤ (t.locate T).tLo ∧ (t.locate T).tHi ≤ hi := by
  induction t with
  | leaf n W tLo tHi δ =>
    intro lo hi hv hlo hhi
    simp only [validAux, leafOK, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hv
    subst h4; subst h5
    exact ⟨by simp [locate, leaves], ⟨h1, h2, h3, h6, h7, hlo, hhi⟩, le_rfl, le_rfl⟩
  | split θ L R ihL ihR =>
    intro lo hi hv hlo hhi
    simp only [validAux, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨⟨h1, h2⟩, hL⟩, hR⟩ := hv
    by_cases hT : T < (θ : ℝ) * ddeg
    · obtain ⟨hm, hs, hb1, hb2⟩ := ihL lo θ hL hlo hT.le
      simp only [locate, hT, ↓reduceIte, leaves, List.mem_append]
      exact ⟨Or.inl hm, hs, hb1, by omega⟩
    · obtain ⟨hm, hs, hb1, hb2⟩ := ihR θ hi hR (not_lt.mp hT) hhi
      simp only [locate, hT, ↓reduceIte, leaves, List.mem_append]
      exact ⟨Or.inr hm, hs, by omega, hb2⟩

/-- Full per-interval conclusion for the leaf `lf` reached by `r` in a valid band-split tree. -/
structure Classified {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (baseW : Int) (baseLo : Nat) (nodeGeom : Nat → GeomBlockSpec)
    (nodeW : Nat → Int) (baseSpec : GeomBlockSpec) (slL slR : ℝ) (lf : BandLeaf) : Prop where
  /-- The leaf's recorded weight is the table weight of its node. -/
  hW : nodeW lf.nodeId = lf.W
  /-- The leaf's geometry is `baseSpec` narrowed to the leaf band. -/
  hgeom : nodeGeom lf.nodeId = narrowSpec baseSpec lf.tLo lf.tHi
  /-- Exact `IntervalMatchesGeom` angle band. -/
  hband : (lf.tLo : ℝ) * ddeg ≤ intTEff C r ∧ intTEff C r ≤ (lf.tHi : ℝ) * ddeg
  /-- The band alone gives the extra `hiTDelta * ddeg` of effective turn. -/
  hextra : ((baseLo : ℝ) + (lf.hiTDelta : ℝ)) * ddeg ≤ intTEff C r
  /-- The realized weight drop `Δ = baseW - W` dominates the recorded `hiTDelta ≥ 0`. -/
  hδ_le : (lf.hiTDelta : Int) ≤ baseW - lf.W
  /-- Pure turn bound at the leaf node (`hhiT` of `mkOuterAssignment_of_hiT_local`). -/
  hturn : intervalTurn C r ≤ (nodeW lf.nodeId : ℝ) * ddeg
  /-- Turn bound with both flank slacks deducted by `Δ = baseW - W` (zero double counting). -/
  hslack : intervalTurn C r + max 0 (slL - ((baseW - lf.W : ℤ) : ℝ) * ddeg) +
      max 0 (slR - ((baseW - lf.W : ℤ) : ℝ) * ddeg) ≤ (nodeW lf.nodeId : ℝ) * ddeg
  /-- An undropped leaf (`W = baseW`) keeps the full base flank slacks. -/
  hsame : lf.W = baseW → intervalTurn C r + slL + slR ≤ (nodeW lf.nodeId : ℝ) * ddeg

/-- **Band-Split Classification Theorem (`BandSplitTree.classify`):**
for ANY interval `r` whose base turn satisfies `intervalTurn C r + slL + slR ≤ baseW * ddeg`
(`slL, slR ≥ 0`) and whose `intTEff C r` lies in the base band `[baseLo, baseHi] * ddeg`, a valid
tree `t` routes `r` to the genuine leaf `t.locate (intTEff C r)`, with the exact leaf angle band,
`intervalTurn C r ≤ nodeW nodeId * ddeg`, and the `hiT`-deducted slack budget. -/
theorem classify {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (baseW : Int) (baseLo baseHi : Nat)
    (nodeGeom : Nat → GeomBlockSpec) (nodeW : Nat → Int) (baseSpec : GeomBlockSpec)
    (t : BandSplitTree)
    (hvalid : t.valid baseW baseLo baseHi nodeGeom nodeW baseSpec = true)
    (slL slR : ℝ) (hL : 0 ≤ slL) (hR : 0 ≤ slR)
    (hbase : intervalTurn C r + slL + slR ≤ (baseW : ℝ) * ddeg)
    (hlo : (baseLo : ℝ) * ddeg ≤ intTEff C r) (hhi : intTEff C r ≤ (baseHi : ℝ) * ddeg) :
    t.locate (intTEff C r) ∈ t.leaves ∧
    Classified C r baseW baseLo nodeGeom nodeW baseSpec slL slR (t.locate (intTEff C r)) := by
  obtain ⟨hmem, hs, -, -⟩ :=
    locate_sound baseW baseLo nodeGeom nodeW baseSpec (intTEff C r) t baseLo baseHi hvalid hlo hhi
  set lf := t.locate (intTEff C r)
  have hδ_le : (lf.hiTDelta : Int) ≤ baseW - lf.W := by have := hs.hW_le; omega
  have hΔ : (0 : Int) ≤ baseW - lf.W := by omega
  have hturnW : intervalTurn C r ≤ (lf.W : ℝ) * ddeg := by
    rcases hs.hsound with h600 | hEq
    · refine (turn_le_ddeg_iff_intTEff_ge C r lf.W).mpr ?_
      have hc : ((600 - lf.W : ℤ) : ℝ) ≤ (lf.tLo : ℝ) := by
        exact_mod_cast (by omega : 600 - lf.W ≤ (lf.tLo : Int))
      exact le_trans (mul_le_mul_of_nonneg_right hc ddeg_pos.le) hs.hT_lo
    · rw [hEq]; linarith
  have hextra : ((baseLo : ℝ) + (lf.hiTDelta : ℝ)) * ddeg ≤ intTEff C r := by
    have hc : (baseLo : ℝ) + (lf.hiTDelta : ℝ) ≤ (lf.tLo : ℝ) := by
      exact_mod_cast hs.hlo_base
    exact le_trans (mul_le_mul_of_nonneg_right hc ddeg_pos.le) hs.hT_lo
  have hhiT : intervalTurn C r ≤ ((baseW - (baseW - lf.W) : ℤ) : ℝ) * ddeg := by
    rw [show baseW - (baseW - lf.W) = lf.W by ring]; exact hturnW
  have hsl : intervalTurn C r + max 0 (slL - ((baseW - lf.W : ℤ) : ℝ) * ddeg) +
      max 0 (slR - ((baseW - lf.W : ℤ) : ℝ) * ddeg) ≤
        ((baseW - (baseW - lf.W) : ℤ) : ℝ) * ddeg :=
    (taut_hiT_slack_deduct hL hR hΔ hbase hhiT).2.2.1
  rw [show baseW - (baseW - lf.W) = lf.W by ring] at hsl
  refine ⟨hmem, ⟨hs.hW, hs.hgeom, ⟨hs.hT_lo, hs.hT_hi⟩, hextra, hδ_le, ?_, ?_, ?_⟩⟩
  · rw [hs.hW]; exact hturnW
  · rw [hs.hW]; exact hsl
  · intro hEq; rw [hs.hW, hEq]; exact hbase

/-- Existential form of `BandSplitTree.classify`: some leaf of `t` is reached by `r`. -/
theorem classify_exists {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (baseW : Int) (baseLo baseHi : Nat)
    (nodeGeom : Nat → GeomBlockSpec) (nodeW : Nat → Int) (baseSpec : GeomBlockSpec)
    (t : BandSplitTree)
    (hvalid : t.valid baseW baseLo baseHi nodeGeom nodeW baseSpec = true)
    (slL slR : ℝ) (hL : 0 ≤ slL) (hR : 0 ≤ slR)
    (hbase : intervalTurn C r + slL + slR ≤ (baseW : ℝ) * ddeg)
    (hlo : (baseLo : ℝ) * ddeg ≤ intTEff C r) (hhi : intTEff C r ≤ (baseHi : ℝ) * ddeg) :
    ∃ lf ∈ t.leaves, Classified C r baseW baseLo nodeGeom nodeW baseSpec slL slR lf :=
  ⟨_, (classify C r baseW baseLo baseHi nodeGeom nodeW baseSpec t hvalid slL slR hL hR
    hbase hlo hhi).1,
   (classify C r baseW baseLo baseHi nodeGeom nodeW baseSpec t hvalid slL slR hL hR
    hbase hlo hhi).2⟩

end BandSplitTree

/-! ## Section 2: Exhaustive Structural Sub-Classification of `IntervalTopology C r` -/

section Families

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X} {r : Fin (numIntervals C)}

/-! ### 2.1 Boundary-edge flags -/

/-- The last boundary edge of interval `r` is edge number `intLen C r - 1` of `r`. -/
lemma intLastEdge_eq (C : OuterBoundary M.X) (r : Fin (numIntervals C)) :
    C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) r)) = intVert C r (intLen C r - 1) := by
  have h := intVert_next C r (intLen C r - 1)
  have hD := intLen_pos C r
  rw [show intLen C r - 1 + 1 = intLen C r by omega, intVert_last] at h
  rw [← h, C.poly.prev_next]

/-- Exact truth values of the three boundary flags (`isM1`, `t0`, `tL`) of interval `r`. -/
structure IntervalFlags (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (isM1 t0 tL : Bool) : Prop where
  hm1 : isM1 = true ↔ (intLen C r = 1 ∧ ¬ isTriEdge M.X C (deg3Idx C r))
  ht0 : t0 = true ↔ isTriEdge M.X C (deg3Idx C r)
  htL : tL = true ↔ isTriEdge M.X C (C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) r)))

/-- Every interval has (classically decided) boundary flags. -/
theorem exists_intervalFlags (C : OuterBoundary M.X) (r : Fin (numIntervals C)) :
    ∃ isM1 t0 tL, IntervalFlags C r isM1 t0 tL := by
  classical
  exact ⟨decide (intLen C r = 1 ∧ ¬ isTriEdge M.X C (deg3Idx C r)),
    decide (isTriEdge M.X C (deg3Idx C r)),
    decide (isTriEdge M.X C (C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) r)))),
    ⟨decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff⟩⟩

/-- An interval of length `≥ 2` is never `M1`. -/
theorem exists_intervalFlags_nonM1 (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (hlen : 2 ≤ intLen C r) : ∃ t0 tL, IntervalFlags C r false t0 tL := by
  obtain ⟨m, a, c, hf⟩ := exists_intervalFlags C r
  cases m with
  | false => exact ⟨a, c, hf⟩
  | true => have := (hf.hm1.mp rfl).1; omega

/-- `triD1`: `t0 = true`, `tL = true`, `isM1 = false`. -/
theorem triD1_flags (hlen : intLen C r = 1) (htri : isTriEdge M.X C (deg3Idx C r)) :
    IntervalFlags C r false true true := by
  refine ⟨⟨fun h => (by cases h), fun h => absurd htri h.2⟩, ⟨fun _ => htri, fun _ => rfl⟩,
    ⟨fun _ => ?_, fun _ => rfl⟩⟩
  rw [intLastEdge_eq, hlen, intVert_zero]; exact htri

/-- `m1Edge`: `isM1 = true`, `t0 = false`, `tL = false`. -/
theorem m1Edge_flags (hlen : intLen C r = 1) (hnt : ¬ isTriEdge M.X C (deg3Idx C r)) :
    IntervalFlags C r true false false := by
  refine ⟨⟨fun _ => ⟨hlen, hnt⟩, fun _ => rfl⟩, ⟨fun h => (by cases h), fun h => absurd h hnt⟩,
    ⟨fun h => (by cases h), fun h => ?_⟩⟩
  rw [intLastEdge_eq, hlen, intVert_zero] at h; exact absurd h hnt

/-! ### 2.2 Structural predicates and defect counts -/

/-- All strictly interior vertices of `r` have degree `4`. -/
def AllDeg4 (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : Prop :=
  ∀ j : Fin (intLen C r - 1), (unitNbs M.X (C.poly.v (intVert C r (j.val + 1)))).card = 4

/-- All edges of `r` are triangular. -/
def AllTri (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : Prop :=
  ∀ j : Fin (intLen C r), isTriEdge M.X C (intVert C r j.val)

/-- `c` is the unique degree-5 interior vertex of `r`; all other interior vertices have degree `4`. -/
def UniqueDeg5 (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (c : Fin (intLen C r - 1)) : Prop :=
  (unitNbs M.X (C.poly.v (intVert C r (c.val + 1)))).card = 5 ∧
  ∀ j : Fin (intLen C r - 1), j ≠ c → (unitNbs M.X (C.poly.v (intVert C r (j.val + 1)))).card = 4

/-- `e` is the unique non-triangular edge of `r`. -/
def UniqueNonTri (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (e : Fin (intLen C r)) : Prop :=
  ¬ isTriEdge M.X C (intVert C r e.val) ∧
  ∀ j : Fin (intLen C r), j ≠ e → isTriEdge M.X C (intVert C r j.val)

/-- Interior vertex `j` (boundary vertex `intVert C r (j + 1)`) is a degree-4 vertex with both
incident edges triangular: the admissible support of concavity credits. -/
def Deg4TriTri (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (j : Fin (intLen C r - 1)) : Prop :=
  (unitNbs M.X (C.poly.v (intVert C r (j.val + 1)))).card = 4 ∧
  isTriEdge M.X C (intVert C r (j.val + 1)) ∧ isTriEdge M.X C (intVert C r j.val)

lemma AllTri.tri (h : AllTri C r) {k : ℕ} (hk : k < intLen C r) :
    isTriEdge M.X C (intVert C r k) := h ⟨k, hk⟩

lemma UniqueNonTri.tri_of_ne {e : Fin (intLen C r)} (h : UniqueNonTri C r e) {k : ℕ}
    (hk : k < intLen C r) (hne : k ≠ e.val) : isTriEdge M.X C (intVert C r k) :=
  h.2 ⟨k, hk⟩ (fun heq => hne (congrArg Fin.val heq))

lemma deg4TriTri_of_clean (hdeg4 : AllDeg4 C r) (htri : AllTri C r) (j : Fin (intLen C r - 1)) :
    Deg4TriTri C r j :=
  ⟨hdeg4 j, htri.tri (by have := j.isLt; omega), htri.tri (by have := j.isLt; omega)⟩

lemma deg4TriTri_of_singleDeg5 {c : Fin (intLen C r - 1)} (h5 : UniqueDeg5 C r c)
    (htri : AllTri C r) {j : Fin (intLen C r - 1)} (hj : j ≠ c) : Deg4TriTri C r j :=
  ⟨h5.2 j hj, htri.tri (by have := j.isLt; omega), htri.tri (by have := j.isLt; omega)⟩

lemma deg4TriTri_of_singleNonTri {e : Fin (intLen C r)} (hdeg4 : AllDeg4 C r)
    (hnt : UniqueNonTri C r e) {j : Fin (intLen C r - 1)}
    (hj : j.val ≠ e.val) (hj1 : j.val + 1 ≠ e.val) : Deg4TriTri C r j :=
  ⟨hdeg4 j, hnt.tri_of_ne (by have := j.isLt; omega) hj1,
    hnt.tri_of_ne (by have := j.isLt; omega) hj⟩

/-- Clean strips have zero defect count. -/
lemma defectSum_cleanStrip (hdeg4 : AllDeg4 C r) (htri : AllTri C r) :
    intDeg5Card C r + 2 * intDeg6Card C r + intNonTriCard C r = 0 := by
  classical
  have h5 : intDeg5Card C r = 0 := by
    unfold intDeg5Card
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ h; have := hdeg4 j; omega
  have h6 : intDeg6Card C r = 0 := by
    unfold intDeg6Card
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ h; have := hdeg4 j; omega
  have hb : intNonTriCard C r = 0 := by
    unfold intNonTriCard
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ h; exact h (htri j)
  omega

/-- A unique degree-5 interior vertex on an all-triangular interval gives defect count `1`. -/
lemma defectSum_singleDeg5 {c : Fin (intLen C r - 1)} (h5 : UniqueDeg5 C r c)
    (htri : AllTri C r) :
    intDeg5Card C r + 2 * intDeg6Card C r + intNonTriCard C r = 1 := by
  classical
  have hd5 : intDeg5Card C r = 1 := by
    unfold intDeg5Card
    rw [Finset.card_eq_one]
    refine ⟨c, ?_⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      by_contra hne
      have := h5.2 j hne; omega
    · rintro rfl; exact h5.1
  have h6 : intDeg6Card C r = 0 := by
    unfold intDeg6Card
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ h
    by_cases hj : j = c
    · subst hj; have := h5.1; omega
    · have := h5.2 j hj; omega
  have hb : intNonTriCard C r = 0 := by
    unfold intNonTriCard
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ h; exact h (htri j)
  omega

/-- A unique non-triangular edge on an all-degree-4 interval gives defect count `1`. -/
lemma defectSum_singleNonTri {e : Fin (intLen C r)} (hdeg4 : AllDeg4 C r)
    (hnt : UniqueNonTri C r e) :
    intDeg5Card C r + 2 * intDeg6Card C r + intNonTriCard C r = 1 := by
  classical
  have h5 : intDeg5Card C r = 0 := by
    unfold intDeg5Card
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ h; have := hdeg4 j; omega
  have h6 : intDeg6Card C r = 0 := by
    unfold intDeg6Card
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ h; have := hdeg4 j; omega
  have hb : intNonTriCard C r = 1 := by
    unfold intNonTriCard
    rw [Finset.card_eq_one]
    refine ⟨e, ?_⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      by_contra hne
      exact h (hnt.2 j hne)
    · rintro rfl; exact hnt.1
  omega

/-! ### 2.3 Flags of the structural families -/

/-- All-triangular intervals of length `≥ 2` (`cleanStrip`, `E5_5`, `A5`, `m5e`, `m5i`):
`t0 = true`, `tL = true`, `isM1 = false`. -/
theorem allTri_flags (hlen : 2 ≤ intLen C r) (htri : AllTri C r) :
    IntervalFlags C r false true true := by
  refine ⟨⟨fun h => (by cases h), fun h => absurd h.1 (by omega)⟩, ⟨fun _ => ?_, fun _ => rfl⟩,
    ⟨fun _ => ?_, fun _ => rfl⟩⟩
  · have h := htri.tri (k := 0) (by omega)
    rwa [intVert_zero] at h
  · rw [intLastEdge_eq]; exact htri.tri (by omega)

/-- Unique non-triangular FIRST edge (`Ent_5`, `Ant`): `t0 = false`, `tL = true`. -/
theorem nonTriFirst_flags (hlen : 2 ≤ intLen C r) {e : Fin (intLen C r)} (he : e.val = 0)
    (hnt : UniqueNonTri C r e) : IntervalFlags C r false false true := by
  refine ⟨⟨fun h => (by cases h), fun h => absurd h.1 (by omega)⟩,
    ⟨fun h => (by cases h), fun h => ?_⟩, ⟨fun _ => ?_, fun _ => rfl⟩⟩
  · have h1 := hnt.1
    rw [he, intVert_zero] at h1
    exact absurd h h1
  · rw [intLastEdge_eq]; exact hnt.tri_of_ne (by omega) (by omega)

/-- Unique non-triangular LAST edge (`E5_nt`, `mnte`): `t0 = true`, `tL = false`. -/
theorem nonTriLast_flags (hlen : 2 ≤ intLen C r) {e : Fin (intLen C r)}
    (he : e.val = intLen C r - 1) (hnt : UniqueNonTri C r e) :
    IntervalFlags C r false true false := by
  refine ⟨⟨fun h => (by cases h), fun h => absurd h.1 (by omega)⟩,
    ⟨fun _ => ?_, fun _ => rfl⟩, ⟨fun h => (by cases h), fun h => ?_⟩⟩
  · have h := hnt.tri_of_ne (k := 0) (by omega) (by omega)
    rwa [intVert_zero] at h
  · have h1 := hnt.1
    rw [he, ← intLastEdge_eq] at h1
    exact absurd h h1

/-- Unique non-triangular strictly interior edge (`mnti`): `t0 = true`, `tL = true`. -/
theorem nonTriMid_flags (hlen : 2 ≤ intLen C r) {e : Fin (intLen C r)}
    (he0 : 1 ≤ e.val) (he1 : e.val + 2 ≤ intLen C r) (hnt : UniqueNonTri C r e) :
    IntervalFlags C r false true true := by
  refine ⟨⟨fun h => (by cases h), fun h => absurd h.1 (by omega)⟩,
    ⟨fun _ => ?_, fun _ => rfl⟩, ⟨fun _ => ?_, fun _ => rfl⟩⟩
  · have h := hnt.tri_of_ne (k := 0) (by omega) (by omega)
    rwa [intVert_zero] at h
  · rw [intLastEdge_eq]; exact hnt.tri_of_ne (by omega) (by omega)

/-! ### 2.4 Curvature bounds and disjoint flank-slack splits -/

/-- Universal duality corollary: `a * ddeg ≤ intTEff C r` gives `intervalTurn C r ≤ (600 - a) * ddeg`. -/
theorem turn_le_of_intTEff_ge (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (a : ℤ)
    (h : (a : ℝ) * ddeg ≤ intTEff C r) : intervalTurn C r ≤ ((600 - a : ℤ) : ℝ) * ddeg := by
  refine (turn_le_ddeg_iff_intTEff_ge C r (600 - a)).mpr ?_
  rw [show (600 : ℤ) - (600 - a) = a by ring]; exact h

/-- Universal duality corollary: `intervalTurn C r ≤ W * ddeg` gives `(600 - W) * ddeg ≤ intTEff C r`. -/
theorem intTEff_ge_of_turn_le (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (W : ℤ)
    (h : intervalTurn C r ≤ (W : ℝ) * ddeg) : ((600 - W : ℤ) : ℝ) * ddeg ≤ intTEff C r :=
  (turn_le_ddeg_iff_intTEff_ge C r W).mp h

/-- `intTEff C r ≥ 0` for EVERY interval. -/
theorem intTEff_nonneg (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : 0 ≤ intTEff C r := by
  have h := intTEff_ge_of_turn_le C r 600 (triD1_turn_le_600 C r)
  simpa using h

/-- **Parametric Disjoint Three-Zone Bound by Defect Count:** if the defect count of `r` is `n`,
then for pairwise-disjoint `Deg4TriTri` supports `SL, SM, SR` with concavity lower bounds
`slL, δM, slR`: `intervalTurn C r + slL + slR ≤ (600 - 600 * n) * ddeg - δM`. -/
theorem turn_add_flanks_le_of_defectSum (n : ℕ)
    (hsum : intDeg5Card C r + 2 * intDeg6Card C r + intNonTriCard C r = n)
    (SL SM SR : Finset (Fin (intLen C r - 1))) (slL δM slR : ℝ)
    (hLM : Disjoint SL SM) (hLR : Disjoint SL SR) (hMR : Disjoint SM SR)
    (hqL : ∀ j ∈ SL, Deg4TriTri C r j) (hqM : ∀ j ∈ SM, Deg4TriTri C r j)
    (hqR : ∀ j ∈ SR, Deg4TriTri C r j)
    (hconc_L : slL ≤ ∑ j ∈ SL, (C.poly.polyAngle (intVert C r (j.val + 1)) - Real.pi))
    (hconc_M : δM ≤ ∑ j ∈ SM, (C.poly.polyAngle (intVert C r (j.val + 1)) - Real.pi))
    (hconc_R : slR ≤ ∑ j ∈ SR, (C.poly.polyAngle (intVert C r (j.val + 1)) - Real.pi)) :
    intervalTurn C r + slL + slR ≤ ((600 - 600 * (n : ℤ) : ℤ) : ℝ) * ddeg - δM := by
  have h := intervalTurn_add_flanks_le_of_disjoint C r SL SM SR slL δM slR hLM hLR hMR
    hqL hqM hqR hconc_L hconc_M hconc_R
  rw [hsum] at h
  have hpi := pi_div_three_eq_ddeg
  push_cast
  nlinarith [h, hpi]

/-- Free-flank specialization (`SL = SR = ∅`): `intervalTurn C r ≤ (600 - 600 * n) * ddeg - δM`. -/
theorem turn_le_of_defectSum (n : ℕ)
    (hsum : intDeg5Card C r + 2 * intDeg6Card C r + intNonTriCard C r = n)
    (SM : Finset (Fin (intLen C r - 1))) (δM : ℝ)
    (hqM : ∀ j ∈ SM, Deg4TriTri C r j)
    (hconc_M : δM ≤ ∑ j ∈ SM, (C.poly.polyAngle (intVert C r (j.val + 1)) - Real.pi)) :
    intervalTurn C r ≤ ((600 - 600 * (n : ℤ) : ℤ) : ℝ) * ddeg - δM := by
  have h := turn_add_flanks_le_of_defectSum n hsum ∅ SM ∅ 0 δM 0
    (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) (Finset.disjoint_empty_right _)
    (fun j hj => absurd hj (Finset.notMem_empty j)) hqM
    (fun j hj => absurd hj (Finset.notMem_empty j)) (by simp) hconc_M (by simp)
  linarith

/-- Two-singleton flank specialization (`SL = {jL}`, `SR = {jR}`, `jL ≠ jR`): the two flank
vertices' concavities `polyAngle - π` are split off the interior credit `δM` with no double count. -/
theorem turn_add_singleton_flanks_le_of_defectSum (n : ℕ)
    (hsum : intDeg5Card C r + 2 * intDeg6Card C r + intNonTriCard C r = n)
    (jL jR : Fin (intLen C r - 1)) (hne : jL ≠ jR)
    (SM : Finset (Fin (intLen C r - 1))) (δM : ℝ)
    (hjL : jL ∉ SM) (hjR : jR ∉ SM)
    (hqL : Deg4TriTri C r jL) (hqR : Deg4TriTri C r jR)
    (hqM : ∀ j ∈ SM, Deg4TriTri C r j)
    (hconc_M : δM ≤ ∑ j ∈ SM, (C.poly.polyAngle (intVert C r (j.val + 1)) - Real.pi)) :
    intervalTurn C r + (C.poly.polyAngle (intVert C r (jL.val + 1)) - Real.pi) +
        (C.poly.polyAngle (intVert C r (jR.val + 1)) - Real.pi) ≤
      ((600 - 600 * (n : ℤ) : ℤ) : ℝ) * ddeg - δM := by
  refine turn_add_flanks_le_of_defectSum n hsum {jL} SM {jR} _ δM _
    (Finset.disjoint_singleton_left.mpr hjL) (Finset.disjoint_singleton.mpr hne)
    (Finset.disjoint_singleton_right.mpr hjR)
    (fun j hj => by rw [Finset.mem_singleton] at hj; subst hj; exact hqL) hqM
    (fun j hj => by rw [Finset.mem_singleton] at hj; subst hj; exact hqR)
    (by rw [Finset.sum_singleton]) hconc_M (by rw [Finset.sum_singleton])

/-- **`cleanStrip` disjoint flank-slack bound:** ANY pairwise-disjoint interior supports
`SL, SM, SR` give `intervalTurn C r + slL + slR ≤ 600 * ddeg - δM`. -/
theorem cleanStrip_turn_add_flanks_le (hdeg4 : AllDeg4 C r) (htri : AllTri C r)
    (SL SM SR : Finset (Fin (intLen C r - 1))) (slL δM slR : ℝ)
    (hLM : Disjoint SL SM) (hLR : Disjoint SL SR) (hMR : Disjoint SM SR)
    (hconc_L : slL ≤ ∑ j ∈ SL, (C.poly.polyAngle (intVert C r (j.val + 1)) - Real.pi))
    (hconc_M : δM ≤ ∑ j ∈ SM, (C.poly.polyAngle (intVert C r (j.val + 1)) - Real.pi))
    (hconc_R : slR ≤ ∑ j ∈ SR, (C.poly.polyAngle (intVert C r (j.val + 1)) - Real.pi)) :
    intervalTurn C r + slL + slR ≤ ((600 : Int) : ℝ) * ddeg - δM := by
  have h := turn_add_flanks_le_of_defectSum 0 (defectSum_cleanStrip hdeg4 htri) SL SM SR slL δM slR
    hLM hLR hMR (fun j _ => deg4TriTri_of_clean hdeg4 htri j)
    (fun j _ => deg4TriTri_of_clean hdeg4 htri j) (fun j _ => deg4TriTri_of_clean hdeg4 htri j)
    hconc_L hconc_M hconc_R
  simpa using h

/-- `cleanStrip` exact identity: `intTEff C r = ∑ (polyAngle - π)` over all interior vertices. -/
theorem cleanStrip_intTEff_eq (hlen : 2 ≤ intLen C r) (htri : AllTri C r) :
    intTEff C r = ∑ j : Fin (intLen C r - 1), (C.poly.polyAngle (intVert C r (j.val + 1)) - Real.pi) := by
  have hf := allTri_flags hlen htri
  have h := intervalTurn_both_tri_eq C r (hf.ht0.mp rfl) (hf.htL.mp rfl)
  unfold intTEff; linarith

/-- **`singleDeg5` disjoint flank-slack bound (`W = 0`):** pairwise-disjoint supports avoiding the
degree-5 vertex `c` give `intervalTurn C r + slL + slR ≤ 0 * ddeg - δM`. -/
theorem singleDeg5_turn_add_flanks_le {c : Fin (intLen C r - 1)} (h5 : UniqueDeg5 C r c)
    (htri : AllTri C r)
    (SL SM SR : Finset (Fin (intLen C r - 1))) (slL δM slR : ℝ)
    (hLM : Disjoint SL SM) (hLR : Disjoint SL SR) (hMR : Disjoint SM SR)
    (hcL : c ∉ SL) (hcM : c ∉ SM) (hcR : c ∉ SR)
    (hconc_L : slL ≤ ∑ j ∈ SL, (C.poly.polyAngle (intVert C r (j.val + 1)) - Real.pi))
    (hconc_M : δM ≤ ∑ j ∈ SM, (C.poly.polyAngle (intVert C r (j.val + 1)) - Real.pi))
    (hconc_R : slR ≤ ∑ j ∈ SR, (C.poly.polyAngle (intVert C r (j.val + 1)) - Real.pi)) :
    intervalTurn C r + slL + slR ≤ ((0 : Int) : ℝ) * ddeg - δM := by
  have hq : ∀ S : Finset (Fin (intLen C r - 1)), c ∉ S → ∀ j ∈ S, Deg4TriTri C r j :=
    fun S hc j hj => deg4TriTri_of_singleDeg5 h5 htri (fun heq => hc (heq ▸ hj))
  have h := turn_add_flanks_le_of_defectSum 1 (defectSum_singleDeg5 h5 htri) SL SM SR slL δM slR
    hLM hLR hMR (hq SL hcL) (hq SM hcM) (hq SR hcR) hconc_L hconc_M hconc_R
  simpa using h

/-- **`singleDeg5` left/right zone bound:** left supports strictly before `c` and right supports
strictly after `c` are automatically disjoint: `intervalTurn C r + slL + slR ≤ 0 * ddeg`.
(`A5`: `c = 0` forces `SL = ∅`; `m5e`: `c = D - 2` forces `SR = ∅`; `m5i`: both zones non-empty.) -/
theorem singleDeg5_turn_add_side_flanks_le {c : Fin (intLen C r - 1)} (h5 : UniqueDeg5 C r c)
    (htri : AllTri C r)
    (SL SR : Finset (Fin (intLen C r - 1))) (slL slR : ℝ)
    (hSL : ∀ j ∈ SL, j.val < c.val) (hSR : ∀ j ∈ SR, c.val < j.val)
    (hconc_L : slL ≤ ∑ j ∈ SL, (C.poly.polyAngle (intVert C r (j.val + 1)) - Real.pi))
    (hconc_R : slR ≤ ∑ j ∈ SR, (C.poly.polyAngle (intVert C r (j.val + 1)) - Real.pi)) :
    intervalTurn C r + slL + slR ≤ ((0 : Int) : ℝ) * ddeg := by
  have h := singleDeg5_turn_add_flanks_le h5 htri SL ∅ SR slL 0 slR
    (Finset.disjoint_empty_right _)
    (Finset.disjoint_left.mpr fun j hL hR => by have := hSL j hL; have := hSR j hR; omega)
    (Finset.disjoint_empty_left _)
    (fun hc => by have := hSL c hc; omega) (Finset.notMem_empty c)
    (fun hc => by have := hSR c hc; omega) hconc_L (by simp) hconc_R
  linarith

/-- **`singleNonTri` disjoint flank-slack bound (`W = 0`):** pairwise-disjoint supports whose
vertices are not incident to the non-triangular edge `e` give
`intervalTurn C r + slL + slR ≤ 0 * ddeg - δM`. -/
theorem singleNonTri_turn_add_flanks_le {e : Fin (intLen C r)} (hdeg4 : AllDeg4 C r)
    (hnt : UniqueNonTri C r e)
    (SL SM SR : Finset (Fin (intLen C r - 1))) (slL δM slR : ℝ)
    (hLM : Disjoint SL SM) (hLR : Disjoint SL SR) (hMR : Disjoint SM SR)
    (heL : ∀ j ∈ SL, j.val ≠ e.val ∧ j.val + 1 ≠ e.val)
    (heM : ∀ j ∈ SM, j.val ≠ e.val ∧ j.val + 1 ≠ e.val)
    (heR : ∀ j ∈ SR, j.val ≠ e.val ∧ j.val + 1 ≠ e.val)
    (hconc_L : slL ≤ ∑ j ∈ SL, (C.poly.polyAngle (intVert C r (j.val + 1)) - Real.pi))
    (hconc_M : δM ≤ ∑ j ∈ SM, (C.poly.polyAngle (intVert C r (j.val + 1)) - Real.pi))
    (hconc_R : slR ≤ ∑ j ∈ SR, (C.poly.polyAngle (intVert C r (j.val + 1)) - Real.pi)) :
    intervalTurn C r + slL + slR ≤ ((0 : Int) : ℝ) * ddeg - δM := by
  have h := turn_add_flanks_le_of_defectSum 1 (defectSum_singleNonTri hdeg4 hnt) SL SM SR slL δM slR
    hLM hLR hMR
    (fun j hj => deg4TriTri_of_singleNonTri hdeg4 hnt (heL j hj).1 (heL j hj).2)
    (fun j hj => deg4TriTri_of_singleNonTri hdeg4 hnt (heM j hj).1 (heM j hj).2)
    (fun j hj => deg4TriTri_of_singleNonTri hdeg4 hnt (heR j hj).1 (heR j hj).2)
    hconc_L hconc_M hconc_R
  simpa using h

/-- **`singleNonTri` left/right zone bound:** left supports strictly before edge `e`
(`j + 1 < e`) and right supports strictly after it (`e < j`) are automatically disjoint:
`intervalTurn C r + slL + slR ≤ 0 * ddeg`.
(`Ent_5`/`Ant`: `e = 0` forces `SL = ∅`; `E5_nt`/`mnte`: `e = D - 1` forces `SR = ∅`; `mnti`: both.) -/
theorem singleNonTri_turn_add_side_flanks_le {e : Fin (intLen C r)} (hdeg4 : AllDeg4 C r)
    (hnt : UniqueNonTri C r e)
    (SL SR : Finset (Fin (intLen C r - 1))) (slL slR : ℝ)
    (hSL : ∀ j ∈ SL, j.val + 1 < e.val) (hSR : ∀ j ∈ SR, e.val < j.val)
    (hconc_L : slL ≤ ∑ j ∈ SL, (C.poly.polyAngle (intVert C r (j.val + 1)) - Real.pi))
    (hconc_R : slR ≤ ∑ j ∈ SR, (C.poly.polyAngle (intVert C r (j.val + 1)) - Real.pi)) :
    intervalTurn C r + slL + slR ≤ ((0 : Int) : ℝ) * ddeg := by
  have h := singleNonTri_turn_add_flanks_le hdeg4 hnt SL ∅ SR slL 0 slR
    (Finset.disjoint_empty_right _)
    (Finset.disjoint_left.mpr fun j hL hR => by have := hSL j hL; have := hSR j hR; omega)
    (Finset.disjoint_empty_left _)
    (fun j hj => by have := hSL j hj; omega)
    (fun j hj => absurd hj (Finset.notMem_empty j))
    (fun j hj => by have := hSR j hj; omega) hconc_L (by simp) hconc_R
  linarith

/-! ### 2.5 The refined family taxonomy -/

/-- Kernel-level tag of the exhaustive structural sub-family of an interval. -/
inductive FamilyTag
  | triD1 | m1Edge | cleanStrip
  | E5_5 | A5 | m5e | m5i
  | Ent_5 | E5_nt | Ant | mnte | mnti
  | doubleDefect | highDefect
  deriving DecidableEq, Repr

namespace FamilyTag

/-- Structural base weight (tenth-degrees): `intervalTurn C r ≤ baseW * ddeg` on the whole family. -/
def baseW : FamilyTag → Int
  | triD1 => 600
  | m1Edge => 0
  | cleanStrip => 600
  | E5_5 => 0 | A5 => 0 | m5e => 0 | m5i => 0
  | Ent_5 => 0 | E5_nt => 0 | Ant => 0 | mnte => 0 | mnti => 0
  | doubleDefect => -600
  | highDefect => -1200

/-- Minimal interval length `D` on the family. -/
def dMin : FamilyTag → Nat
  | triD1 => 1
  | m1Edge => 1
  | cleanStrip => 2
  | E5_5 => 2 | A5 => 3 | m5e => 3 | m5i => 4
  | Ent_5 => 2 | E5_nt => 2 | Ant => 3 | mnte => 3 | mnti => 3
  | doubleDefect => 2
  | highDefect => 2

/-- Family-forced boundary flags `(isM1, t0, tL)` (`none` when the family does not pin them). -/
def flags : FamilyTag → Option (Bool × Bool × Bool)
  | triD1 => some (false, true, true)
  | m1Edge => some (true, false, false)
  | cleanStrip => some (false, true, true)
  | E5_5 => some (false, true, true)
  | A5 => some (false, true, true)
  | m5e => some (false, true, true)
  | m5i => some (false, true, true)
  | Ent_5 => some (false, false, true)
  | E5_nt => some (false, true, false)
  | Ant => some (false, false, true)
  | mnte => some (false, true, false)
  | mnti => some (false, true, true)
  | doubleDefect => none
  | highDefect => none

end FamilyTag

/-- **Refined exhaustive structural taxonomy** of an interval `r`, indexed by its `FamilyTag`:
* `singleDeg5` splits by the position `c` of the degree-5 vertex into `E5_5` (`D = 2`),
  `A5` (`D ≥ 3`, `c = 0`), `m5e` (`D ≥ 3`, `c = D - 2`, `L4 = D - 2 ≥ 1`), and
  `m5i` (`D ≥ 4`, `0 < c < D - 2`, `L4 = c ≥ 1`, `R4 = D - 2 - c ≥ 1`);
* `singleNonTri` splits by the position `e` of the non-triangular edge into `Ent_5` (`D = 2`,
  `e = 0`), `E5_nt` (`D = 2`, `e = 1`), `Ant` (`D ≥ 3`, `e = 0`), `mnte` (`D ≥ 3`, `e = D - 1`,
  `L4 = D - 2 ≥ 1`), and `mnti` (`D ≥ 3`, `0 < e < D - 1`, `L4 = e - 1`, `R4 = D - 2 - e`).

Naming caveat: the tags `E5_5`, `Ent_5`, `E5_nt` here are the `D = 2` SINGLE-defect positions
(structural weight `W ≤ 0`). The v6 node kinds `E5_5_set` / `E5_nt_set` / `Ent_5_set` /
`Ent_nt_set` (`h = 4`, `W = -600`) are TWO-defect end families; those intervals live in
`doubleDefect` and are served by `doubleDefect_flag_band_cases` and `intervalNodeOK_of_len_two`,
which only depend on the truthful end-edge flags `(t0, tL)`. -/
inductive IntervalNodeFamily (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : FamilyTag → Prop
  | triD1 (hlen : intLen C r = 1) (htri : isTriEdge M.X C (deg3Idx C r)) :
      IntervalNodeFamily C r .triD1
  | m1Edge (hlen : intLen C r = 1) (hnt : ¬ isTriEdge M.X C (deg3Idx C r)) :
      IntervalNodeFamily C r .m1Edge
  | cleanStrip (hlen : 2 ≤ intLen C r) (hdeg4 : AllDeg4 C r) (htri : AllTri C r) :
      IntervalNodeFamily C r .cleanStrip
  | E5_5 (hlen : intLen C r = 2) (c : Fin (intLen C r - 1)) (hc : c.val = 0)
      (h5 : UniqueDeg5 C r c) (htri : AllTri C r) : IntervalNodeFamily C r .E5_5
  | A5 (hlen : 3 ≤ intLen C r) (c : Fin (intLen C r - 1)) (hc : c.val = 0)
      (h5 : UniqueDeg5 C r c) (htri : AllTri C r) : IntervalNodeFamily C r .A5
  | m5e (hlen : 3 ≤ intLen C r) (c : Fin (intLen C r - 1)) (hc : c.val = intLen C r - 2)
      (h5 : UniqueDeg5 C r c) (htri : AllTri C r) : IntervalNodeFamily C r .m5e
  | m5i (hlen : 4 ≤ intLen C r) (c : Fin (intLen C r - 1)) (hc0 : 1 ≤ c.val)
      (hc1 : c.val + 3 ≤ intLen C r)
      (h5 : UniqueDeg5 C r c) (htri : AllTri C r) : IntervalNodeFamily C r .m5i
  | Ent_5 (hlen : intLen C r = 2) (e : Fin (intLen C r)) (he : e.val = 0)
      (hdeg4 : AllDeg4 C r) (hnt : UniqueNonTri C r e) : IntervalNodeFamily C r .Ent_5
  | E5_nt (hlen : intLen C r = 2) (e : Fin (intLen C r)) (he : e.val = 1)
      (hdeg4 : AllDeg4 C r) (hnt : UniqueNonTri C r e) : IntervalNodeFamily C r .E5_nt
  | Ant (hlen : 3 ≤ intLen C r) (e : Fin (intLen C r)) (he : e.val = 0)
      (hdeg4 : AllDeg4 C r) (hnt : UniqueNonTri C r e) : IntervalNodeFamily C r .Ant
  | mnte (hlen : 3 ≤ intLen C r) (e : Fin (intLen C r)) (he : e.val = intLen C r - 1)
      (hdeg4 : AllDeg4 C r) (hnt : UniqueNonTri C r e) : IntervalNodeFamily C r .mnte
  | mnti (hlen : 3 ≤ intLen C r) (e : Fin (intLen C r)) (he0 : 1 ≤ e.val)
      (he1 : e.val + 2 ≤ intLen C r)
      (hdeg4 : AllDeg4 C r) (hnt : UniqueNonTri C r e) : IntervalNodeFamily C r .mnti
  | doubleDefect (hlen : 2 ≤ intLen C r)
      (hsum : intDeg5Card C r + 2 * intDeg6Card C r + intNonTriCard C r = 2) :
      IntervalNodeFamily C r .doubleDefect
  | highDefect (hlen : 2 ≤ intLen C r)
      (hsum : 3 ≤ intDeg5Card C r + 2 * intDeg6Card C r + intNonTriCard C r) :
      IntervalNodeFamily C r .highDefect

/-- **Exhaustive Refined Classification (`classify_interval_family`):** every interval
`r : Fin (numIntervals C)` on ANY `C : OuterBoundary M.X` lies in some refined family. -/
theorem classify_interval_family (C : OuterBoundary M.X) (r : Fin (numIntervals C)) :
    ∃ tag, IntervalNodeFamily C r tag := by
  cases classify_interval_topology C r with
  | triD1 hlen htri => exact ⟨_, .triD1 hlen htri⟩
  | m1Edge hlen hnt => exact ⟨_, .m1Edge hlen hnt⟩
  | cleanStrip hlen hdeg4 htri => exact ⟨_, .cleanStrip hlen hdeg4 htri⟩
  | singleDeg5 hlen c hdeg5 hdeg4 htri =>
    have hc := c.isLt
    by_cases hD2 : intLen C r = 2
    · exact ⟨_, .E5_5 hD2 c (by omega) ⟨hdeg5, hdeg4⟩ htri⟩
    · by_cases hc0 : c.val = 0
      · exact ⟨_, .A5 (by omega) c hc0 ⟨hdeg5, hdeg4⟩ htri⟩
      · by_cases hcl : c.val = intLen C r - 2
        · exact ⟨_, .m5e (by omega) c hcl ⟨hdeg5, hdeg4⟩ htri⟩
        · exact ⟨_, .m5i (by omega) c (by omega) (by omega) ⟨hdeg5, hdeg4⟩ htri⟩
  | singleNonTri hlen e hdeg4 hnt htri =>
    have he := e.isLt
    by_cases hD2 : intLen C r = 2
    · by_cases he0 : e.val = 0
      · exact ⟨_, .Ent_5 hD2 e he0 hdeg4 ⟨hnt, htri⟩⟩
      · exact ⟨_, .E5_nt hD2 e (by omega) hdeg4 ⟨hnt, htri⟩⟩
    · by_cases he0 : e.val = 0
      · exact ⟨_, .Ant (by omega) e he0 hdeg4 ⟨hnt, htri⟩⟩
      · by_cases hel : e.val = intLen C r - 1
        · exact ⟨_, .mnte (by omega) e hel hdeg4 ⟨hnt, htri⟩⟩
        · exact ⟨_, .mnti (by omega) e (by omega) (by omega) hdeg4 ⟨hnt, htri⟩⟩
  | doubleDefect hlen hsum => exact ⟨_, .doubleDefect hlen hsum⟩
  | highDefect hlen hsum => exact ⟨_, .highDefect hlen hsum⟩

/-- Defect count `1` gives `intervalTurn C r ≤ 0 * ddeg`. -/
theorem turn_le_zero_of_defectSum_one
    (hsum : intDeg5Card C r + 2 * intDeg6Card C r + intNonTriCard C r = 1) :
    intervalTurn C r ≤ ((0 : Int) : ℝ) * ddeg := by
  have h := turn_le_of_defectSum 1 hsum ∅ 0
    (fun j hj => absurd hj (Finset.notMem_empty j)) (by simp)
  simpa using h

/-- Minimal-length bound of every family. -/
theorem IntervalNodeFamily.dMin_le {tag : FamilyTag} (h : IntervalNodeFamily C r tag) :
    tag.dMin ≤ intLen C r := by
  cases h <;> simp only [FamilyTag.dMin] <;> omega

/-- **Structural base weight of every family:** `intervalTurn C r ≤ tag.baseW * ddeg`. -/
theorem IntervalNodeFamily.turn_le {tag : FamilyTag} (h : IntervalNodeFamily C r tag) :
    intervalTurn C r ≤ (tag.baseW : ℝ) * ddeg := by
  cases h with
  | triD1 hlen htri => exact triD1_turn_le_600 C r
  | m1Edge hlen hnt =>
    have h0 := intervalTurn_m1_le_zero C r hlen hnt
    simpa [FamilyTag.baseW] using h0
  | cleanStrip hlen hdeg4 htri => exact triD1_turn_le_600 C r
  | E5_5 hlen c hc h5 htri => exact turn_le_zero_of_defectSum_one (defectSum_singleDeg5 h5 htri)
  | A5 hlen c hc h5 htri => exact turn_le_zero_of_defectSum_one (defectSum_singleDeg5 h5 htri)
  | m5e hlen c hc h5 htri => exact turn_le_zero_of_defectSum_one (defectSum_singleDeg5 h5 htri)
  | m5i hlen c hc0 hc1 h5 htri =>
    exact turn_le_zero_of_defectSum_one (defectSum_singleDeg5 h5 htri)
  | Ent_5 hlen e he hdeg4 hnt =>
    exact turn_le_zero_of_defectSum_one (defectSum_singleNonTri hdeg4 hnt)
  | E5_nt hlen e he hdeg4 hnt =>
    exact turn_le_zero_of_defectSum_one (defectSum_singleNonTri hdeg4 hnt)
  | Ant hlen e he hdeg4 hnt =>
    exact turn_le_zero_of_defectSum_one (defectSum_singleNonTri hdeg4 hnt)
  | mnte hlen e he hdeg4 hnt =>
    exact turn_le_zero_of_defectSum_one (defectSum_singleNonTri hdeg4 hnt)
  | mnti hlen e he0 he1 hdeg4 hnt =>
    exact turn_le_zero_of_defectSum_one (defectSum_singleNonTri hdeg4 hnt)
  | doubleDefect hlen hsum => exact doubleDefect_turn_le_neg600 C r hsum
  | highDefect hlen hsum => exact (highDefect_turn_le_neg1200 C r hsum).1

/-- Dual `T_eff` lower bound of every family: `(600 - tag.baseW) * ddeg ≤ intTEff C r`. -/
theorem IntervalNodeFamily.intTEff_ge {tag : FamilyTag} (h : IntervalNodeFamily C r tag) :
    ((600 - tag.baseW : ℤ) : ℝ) * ddeg ≤ intTEff C r :=
  intTEff_ge_of_turn_le C r tag.baseW h.turn_le

/-- **Flags of every flag-pinned family:** if `tag.flags = some (isM1, t0, tL)` then these are the
exact boundary flags of `r`. -/
theorem IntervalNodeFamily.flags_of {tag : FamilyTag} (h : IntervalNodeFamily C r tag)
    {m a c : Bool} (hfl : tag.flags = some (m, a, c)) : IntervalFlags C r m a c := by
  cases h with
  | triD1 hlen htri =>
    simp only [FamilyTag.flags] at hfl; cases hfl; exact triD1_flags hlen htri
  | m1Edge hlen hnt =>
    simp only [FamilyTag.flags] at hfl; cases hfl; exact m1Edge_flags hlen hnt
  | cleanStrip hlen hdeg4 htri =>
    simp only [FamilyTag.flags] at hfl; cases hfl; exact allTri_flags hlen htri
  | E5_5 hlen c' hc h5 htri =>
    simp only [FamilyTag.flags] at hfl; cases hfl; exact allTri_flags (by omega) htri
  | A5 hlen c' hc h5 htri =>
    simp only [FamilyTag.flags] at hfl; cases hfl; exact allTri_flags (by omega) htri
  | m5e hlen c' hc h5 htri =>
    simp only [FamilyTag.flags] at hfl; cases hfl; exact allTri_flags (by omega) htri
  | m5i hlen c' hc0 hc1 h5 htri =>
    simp only [FamilyTag.flags] at hfl; cases hfl; exact allTri_flags (by omega) htri
  | Ent_5 hlen e he hdeg4 hnt =>
    simp only [FamilyTag.flags] at hfl; cases hfl; exact nonTriFirst_flags (by omega) he hnt
  | E5_nt hlen e he hdeg4 hnt =>
    simp only [FamilyTag.flags] at hfl; cases hfl
    exact nonTriLast_flags (by omega) (by omega) hnt
  | Ant hlen e he hdeg4 hnt =>
    simp only [FamilyTag.flags] at hfl; cases hfl; exact nonTriFirst_flags (by omega) he hnt
  | mnte hlen e he hdeg4 hnt =>
    simp only [FamilyTag.flags] at hfl; cases hfl; exact nonTriLast_flags (by omega) he hnt
  | mnti hlen e he0 he1 hdeg4 hnt =>
    simp only [FamilyTag.flags] at hfl; cases hfl
    exact nonTriMid_flags (by omega) he0 he1 hnt
  | doubleDefect hlen hsum => exact absurd hfl (by simp [FamilyTag.flags])
  | highDefect hlen hsum => exact absurd hfl (by simp [FamilyTag.flags])

/-- The flag-free families (`doubleDefect`, `highDefect`) are non-`M1` with some flags `(t0, tL)`. -/
theorem IntervalNodeFamily.flags_exists {tag : FamilyTag} (h : IntervalNodeFamily C r tag) :
    ∃ m a c, IntervalFlags C r m a c ∧ (tag ≠ .m1Edge → m = false) := by
  by_cases hm : tag = .m1Edge
  · obtain ⟨m, a, c, hf⟩ := exists_intervalFlags C r
    exact ⟨m, a, c, hf, fun hne => absurd hm hne⟩
  · obtain ⟨m, a, c, hf⟩ := exists_intervalFlags C r
    refine ⟨m, a, c, hf, fun _ => ?_⟩
    cases m with
    | false => rfl
    | true =>
      obtain ⟨hlen1, hnt⟩ := hf.hm1.mp rfl
      have hd := h.dMin_le
      cases h with
      | triD1 hlen htri => exact absurd htri hnt
      | m1Edge hlen hnt' => exact absurd rfl hm
      | _ => simp only [FamilyTag.dMin] at hd; omega

/-! ### 2.6 Tautological band partitions with exact weights -/

/-- Generic tautological band step: above `a * ddeg`, either `T_eff < b * ddeg` (stay) or
`b * ddeg ≤ T_eff` with the improved weight `intervalTurn ≤ (600 - b) * ddeg`. -/
theorem band_step (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (b : ℤ) :
    intTEff C r < (b : ℝ) * ddeg ∨
    ((b : ℝ) * ddeg ≤ intTEff C r ∧ intervalTurn C r ≤ ((600 - b : ℤ) : ℝ) * ddeg) := by
  rcases lt_or_ge (intTEff C r) ((b : ℝ) * ddeg) with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, turn_le_of_intTEff_ge C r b h⟩

/-- **Universal six-band partition with weights** (valid for EVERY interval): `T_eff` in
`[0°, 30°)`, `[30°, 60°)`, `[60°, 90°)`, `[90°, 120°)`, `[120°, 150°)`, `[150°, ∞)` with
`intervalTurn ≤ 600, 300, 0, -300, -600` (`S4_hi`), `-900` (`BIG_CW_sink`) tenth-degrees. -/
theorem universal_band_cases (C : OuterBoundary M.X) (r : Fin (numIntervals C)) :
    (0 ≤ intTEff C r ∧ intTEff C r < ((300 : ℤ) : ℝ) * ddeg ∧
      intervalTurn C r ≤ ((600 : ℤ) : ℝ) * ddeg) ∨
    (((300 : ℤ) : ℝ) * ddeg ≤ intTEff C r ∧ intTEff C r < ((600 : ℤ) : ℝ) * ddeg ∧
      intervalTurn C r ≤ ((300 : ℤ) : ℝ) * ddeg) ∨
    (((600 : ℤ) : ℝ) * ddeg ≤ intTEff C r ∧ intTEff C r < ((900 : ℤ) : ℝ) * ddeg ∧
      intervalTurn C r ≤ ((0 : ℤ) : ℝ) * ddeg) ∨
    (((900 : ℤ) : ℝ) * ddeg ≤ intTEff C r ∧ intTEff C r < ((1200 : ℤ) : ℝ) * ddeg ∧
      intervalTurn C r ≤ ((-300 : ℤ) : ℝ) * ddeg) ∨
    (((1200 : ℤ) : ℝ) * ddeg ≤ intTEff C r ∧ intTEff C r < ((1500 : ℤ) : ℝ) * ddeg ∧
      intervalTurn C r ≤ ((-600 : ℤ) : ℝ) * ddeg) ∨
    (((1500 : ℤ) : ℝ) * ddeg ≤ intTEff C r ∧ intervalTurn C r ≤ ((-900 : ℤ) : ℝ) * ddeg) := by
  rcases band_step C r 300 with h1 | ⟨h1, w1⟩
  · exact Or.inl ⟨intTEff_nonneg C r, h1, triD1_turn_le_600 C r⟩
  rcases band_step C r 600 with h2 | ⟨h2, w2⟩
  · exact Or.inr (Or.inl ⟨h1, h2, w1⟩)
  rcases band_step C r 900 with h3 | ⟨h3, w3⟩
  · exact Or.inr (Or.inr (Or.inl ⟨h2, h3, w2⟩))
  rcases band_step C r 1200 with h4 | ⟨h4, w4⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, h4, w3⟩)))
  rcases band_step C r 1500 with h5 | ⟨h5, w5⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, h5, w4⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h5, w5⟩))))

/-- **`m1Edge` six-band partition with exact weights** (in `T_eff = 60° + dm1`):
`M1_lo_h2` (`dm1 < 6°`, `W ≤ 0`), `M1_lo_h2_hiT` (`6° ≤ dm1 < 17°`, `W ≤ -60`),
`M1_hi_h2` (`17° ≤ dm1 < 30°`, `W ≤ -170`), `M1_h3` (`30° ≤ dm1 < 60°`, `W ≤ -300`),
`S4_m1` (`60° ≤ dm1 < 90°`, `W ≤ -600`), `BIG_CW_sink` (`90° ≤ dm1`, `W ≤ -900`). -/
theorem m1Edge_band_cases (hlen : intLen C r = 1) (hnt : ¬ isTriEdge M.X C (deg3Idx C r)) :
    (((600 : ℤ) : ℝ) * ddeg ≤ intTEff C r ∧ intTEff C r < ((660 : ℤ) : ℝ) * ddeg ∧
      intervalTurn C r ≤ ((0 : ℤ) : ℝ) * ddeg) ∨
    (((660 : ℤ) : ℝ) * ddeg ≤ intTEff C r ∧ intTEff C r < ((770 : ℤ) : ℝ) * ddeg ∧
      intervalTurn C r ≤ ((-60 : ℤ) : ℝ) * ddeg) ∨
    (((770 : ℤ) : ℝ) * ddeg ≤ intTEff C r ∧ intTEff C r < ((900 : ℤ) : ℝ) * ddeg ∧
      intervalTurn C r ≤ ((-170 : ℤ) : ℝ) * ddeg) ∨
    (((900 : ℤ) : ℝ) * ddeg ≤ intTEff C r ∧ intTEff C r < ((1200 : ℤ) : ℝ) * ddeg ∧
      intervalTurn C r ≤ ((-300 : ℤ) : ℝ) * ddeg) ∨
    (((1200 : ℤ) : ℝ) * ddeg ≤ intTEff C r ∧ intTEff C r < ((1500 : ℤ) : ℝ) * ddeg ∧
      intervalTurn C r ≤ ((-600 : ℤ) : ℝ) * ddeg) ∨
    (((1500 : ℤ) : ℝ) * ddeg ≤ intTEff C r ∧ intervalTurn C r ≤ ((-900 : ℤ) : ℝ) * ddeg) := by
  have hfam : IntervalNodeFamily C r .m1Edge := .m1Edge hlen hnt
  have w0 : intervalTurn C r ≤ ((0 : ℤ) : ℝ) * ddeg := hfam.turn_le
  have h0 : ((600 : ℤ) : ℝ) * ddeg ≤ intTEff C r := hfam.intTEff_ge
  rcases band_step C r 660 with h1 | ⟨h1, w1⟩
  · exact Or.inl ⟨h0, h1, w0⟩
  rcases band_step C r 770 with h2 | ⟨h2, w2⟩
  · exact Or.inr (Or.inl ⟨h1, h2, w1⟩)
  rcases band_step C r 900 with h3 | ⟨h3, w3⟩
  · exact Or.inr (Or.inr (Or.inl ⟨h2, h3, w2⟩))
  rcases band_step C r 1200 with h4 | ⟨h4, w4⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, h4, w3⟩)))
  rcases band_step C r 1500 with h5 | ⟨h5, w5⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, h5, w4⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h5, w5⟩))))

/-- **Single-defect four-band partition** (`E5_5`, `A5`, `m5e`, `m5i`, `Ent_5`, `E5_nt`, `Ant`,
`mnte`, `mnti`, i.e. any interval with `intervalTurn ≤ 0`): `T_eff` in `[60°, 90°)` (`W ≤ 0`),
`[90°, 120°)` (`W ≤ -300`), `[120°, 150°)` (`W ≤ -600`), `[150°, ∞)` (`W ≤ -900`, `BIG_CW_sink`). -/
theorem singleDefect_band_cases (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (w0 : intervalTurn C r ≤ ((0 : ℤ) : ℝ) * ddeg) :
    (((600 : ℤ) : ℝ) * ddeg ≤ intTEff C r ∧ intTEff C r < ((900 : ℤ) : ℝ) * ddeg ∧
      intervalTurn C r ≤ ((0 : ℤ) : ℝ) * ddeg) ∨
    (((900 : ℤ) : ℝ) * ddeg ≤ intTEff C r ∧ intTEff C r < ((1200 : ℤ) : ℝ) * ddeg ∧
      intervalTurn C r ≤ ((-300 : ℤ) : ℝ) * ddeg) ∨
    (((1200 : ℤ) : ℝ) * ddeg ≤ intTEff C r ∧ intTEff C r < ((1500 : ℤ) : ℝ) * ddeg ∧
      intervalTurn C r ≤ ((-600 : ℤ) : ℝ) * ddeg) ∨
    (((1500 : ℤ) : ℝ) * ddeg ≤ intTEff C r ∧ intervalTurn C r ≤ ((-900 : ℤ) : ℝ) * ddeg) := by
  have h0 : ((600 : ℤ) : ℝ) * ddeg ≤ intTEff C r := intTEff_ge_of_turn_le C r 0 w0
  rcases band_step C r 900 with h3 | ⟨h3, w3⟩
  · exact Or.inl ⟨h0, h3, w0⟩
  rcases band_step C r 1200 with h4 | ⟨h4, w4⟩
  · exact Or.inr (Or.inl ⟨h3, h4, w3⟩)
  rcases band_step C r 1500 with h5 | ⟨h5, w5⟩
  · exact Or.inr (Or.inr (Or.inl ⟨h4, h5, w4⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h5, w5⟩))

/-- The exact `-335` (`π/3 + arccos(5/6)`) threshold in band form:
`935 * ddeg ≤ intTEff C r` gives `intervalTurn C r ≤ -335 * ddeg`. -/
theorem turn_le_neg335_of_intTEff_ge_935 (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (h : ((935 : ℤ) : ℝ) * ddeg ≤ intTEff C r) : intervalTurn C r ≤ ((-335 : ℤ) : ℝ) * ddeg :=
  turn_le_of_intTEff_ge C r 935 h

/-- **`doubleDefect` sink dichotomy:** `intervalTurn ≤ -600 * ddeg` ALWAYS, hence `T_eff ≥ 120°`,
landing in the `W = -600` band `[120°, 150°)` (`S4_hi_*` when both end edges are triangular, the
`E5_*`/`Ent_*` `h = 4` nodes otherwise) or in `BIG_CW_sink` (`T_eff ≥ 150°`, `W ≤ -900`). -/
theorem doubleDefect_sink_cases (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (hsum : intDeg5Card C r + 2 * intDeg6Card C r + intNonTriCard C r = 2) :
    (((1200 : ℤ) : ℝ) * ddeg ≤ intTEff C r ∧ intTEff C r < ((1500 : ℤ) : ℝ) * ddeg ∧
      intervalTurn C r ≤ ((-600 : ℤ) : ℝ) * ddeg) ∨
    (((1500 : ℤ) : ℝ) * ddeg ≤ intTEff C r ∧ intervalTurn C r ≤ ((-900 : ℤ) : ℝ) * ddeg) := by
  have w0 := doubleDefect_turn_le_neg600 C r hsum
  have h0 : ((1200 : ℤ) : ℝ) * ddeg ≤ intTEff C r := intTEff_ge_of_turn_le C r (-600) w0
  rcases band_step C r 1500 with h5 | ⟨h5, w5⟩
  · exact Or.inl ⟨h0, h5, w0⟩
  · exact Or.inr ⟨h5, w5⟩

/-- **`doubleDefect` flags + band dichotomy:** a `doubleDefect` interval is non-`M1` with SOME
truthful end-edge flags `(t0, tL)` (all four combinations `TT`/`TF`/`FT`/`FF` are possible:
`S4_hi_*` resp. the two-defect end kinds `E5_5`/`E5_nt`/`Ent_5`/`Ent_nt` of v6), and lies in the
`W = -600` band `[120°, 150°)` or in `BIG_CW_sink`. -/
theorem doubleDefect_flag_band_cases (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (hlen : 2 ≤ intLen C r)
    (hsum : intDeg5Card C r + 2 * intDeg6Card C r + intNonTriCard C r = 2) :
    ∃ t0 tL, IntervalFlags C r false t0 tL ∧
      ((((1200 : ℤ) : ℝ) * ddeg ≤ intTEff C r ∧ intTEff C r < ((1500 : ℤ) : ℝ) * ddeg ∧
        intervalTurn C r ≤ ((-600 : ℤ) : ℝ) * ddeg) ∨
      (((1500 : ℤ) : ℝ) * ddeg ≤ intTEff C r ∧ intervalTurn C r ≤ ((-900 : ℤ) : ℝ) * ddeg)) := by
  obtain ⟨a, c, hf⟩ := exists_intervalFlags_nonM1 C r hlen
  exact ⟨a, c, hf, doubleDefect_sink_cases C r hsum⟩

/-- **`highDefect` lands unconditionally in `BIG_CW_sink`:** `T_eff ≥ 180° ≥ 150°` and
`intervalTurn ≤ -1200 * ddeg ≤ -900 * ddeg`. -/
theorem highDefect_bigCW_sink (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (hsum : 3 ≤ intDeg5Card C r + 2 * intDeg6Card C r + intNonTriCard C r) :
    ((1500 : ℤ) : ℝ) * ddeg ≤ intTEff C r ∧ ((1800 : ℤ) : ℝ) * ddeg ≤ intTEff C r ∧
    intervalTurn C r ≤ ((-900 : ℤ) : ℝ) * ddeg := by
  obtain ⟨h1200, h900⟩ := highDefect_turn_le_neg1200 C r hsum
  exact ⟨intTEff_ge_of_turn_le C r (-900) h900, intTEff_ge_of_turn_le C r (-1200) h1200, h900⟩

/-! ### 2.7 `M1` two-sided pigeonhole slack allocations -/

/-- **`M1_lo` two-sided slack allocation** (`dm1 ≤ 17°`, `W = 0`, `m1_brk = -290`):
`OuterTurnBridge.m1_two_sided_credit_cover` (via `OuterStripClass.m1_lo_two_sided_ddeg_cover`)
yields non-negative flank slacks with `-dm1 + slL + slR ≤ 0` covering `290 * ddeg` on BOTH sides. -/
theorem m1_lo_slack_split_exists {ba bb dm1 eL eR : ℝ}
    (hdm0 : 0 ≤ dm1)
    (hba_bb : ba + bb = Real.pi + dm1)
    (hdm_hi : dm1 ≤ (170 : ℝ) * ddeg)
    (hL_all : Real.arccos (5 / 6) ≤ dm1 + eL)
    (hR_all : Real.arccos (5 / 6) ≤ dm1 + eR)
    (hL_105 : ba ≤ 7 * Real.pi / 12 → 7 * Real.pi / 30 ≤ dm1 + eL)
    (hR_105 : bb ≤ 7 * Real.pi / 12 → 7 * Real.pi / 30 ≤ dm1 + eR) :
    ∃ slL slR : ℝ, 0 ≤ slL ∧ 0 ≤ slR ∧ -dm1 + slL + slR ≤ 0 ∧
      (290 : ℝ) * ddeg ≤ eL + slL ∧ (290 : ℝ) * ddeg ≤ slR + eR := by
  have h335 := arccos_five_sixths_gt_335_ddeg
  have hd := ddeg_pos
  have hcov := m1_lo_two_sided_ddeg_cover hba_bb hdm_hi hL_all hR_all hL_105 hR_105
  obtain ⟨slL, slR, h1, h2, h3, h4, h5⟩ :=
    m1_slack_split_exists (dm1 := dm1) (eL := eL) (eR := eR) (cM := 0)
      (cL := 290 * ddeg) (cR := 290 * ddeg) hdm0 (by linarith) (by linarith) (by linarith)
  exact ⟨slL, slR, h1, h2, by linarith, h4, h5⟩

/-- **`M1_hi` two-sided slack allocation** (`17° ≤ dm1 < 30°`, `W = -170`, `m1_brk = -140`):
non-negative flank slacks with `-dm1 + slL + slR ≤ -170 * ddeg` covering `140 * ddeg` on BOTH sides. -/
theorem m1_hi_slack_split_exists {ba bb dm1 eL eR : ℝ}
    (hdm_lo : (170 : ℝ) * ddeg ≤ dm1)
    (hba_bb : ba + bb = Real.pi + dm1)
    (hdm_lt : dm1 < Real.pi / 6)
    (hL_all : Real.arccos (5 / 6) ≤ dm1 + eL)
    (hR_all : Real.arccos (5 / 6) ≤ dm1 + eR)
    (hL_105 : ba ≤ 7 * Real.pi / 12 → 7 * Real.pi / 30 ≤ dm1 + eL)
    (hR_105 : bb ≤ 7 * Real.pi / 12 → 7 * Real.pi / 30 ≤ dm1 + eR) :
    ∃ slL slR : ℝ, 0 ≤ slL ∧ 0 ≤ slR ∧ -dm1 + slL + slR ≤ -((170 : ℝ) * ddeg) ∧
      (140 : ℝ) * ddeg ≤ eL + slL ∧ (140 : ℝ) * ddeg ≤ slR + eR := by
  have h335 := arccos_five_sixths_gt_335_ddeg
  have hd := ddeg_pos
  have hcov := m1_hi_two_sided_ddeg_cover hba_bb hdm_lt hL_all hR_all hL_105 hR_105
  exact m1_slack_split_exists (dm1 := dm1) (eL := eL) (eR := eR) (cM := 170 * ddeg)
    (cL := 140 * ddeg) (cR := 140 * ddeg) hdm_lo (by linarith) (by linarith) (by linarith)

end Families

/-! ## Section 3: Universal `IntervalMatchesGeom` + `RuleWindowGeom` Builders -/

section Builders

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}

/-- Everything `RuleWindowGeom` asks of a single (non-sink) interval `r` carrying node geometry `b`:
the `IntervalMatchesGeom` match, the non-`M1` cap `intTEff ≤ 5π/6`, and the `M1` coherence
(`t0 = tL = false`, non-triangular edge). -/
structure IntervalNodeOK (C : OuterBoundary M.X) (b : GeomBlockSpec) (r : Fin (numIntervals C)) :
    Prop where
  hmatch : IntervalMatchesGeom C b r
  hT : b.isM1 = false → intTEff C r ≤ 5 * Real.pi / 6
  hm1 : b.isM1 = true → b.t0 = false ∧ b.tL = false ∧ ¬ isTriEdge M.X C (deg3Idx C r)

/-- **Universal `IntervalNodeOK` constructor from exact flags:** a node geometry `b` whose
`(isM1, t0, tL)` are the exact flags of `r`, with `1 ≤ dMin ≤ intLen C r`, `T_eff` band
`[teLo, teHi] * ddeg ∋ intTEff C r`, and (for non-`M1`) `intTEff C r ≤ 5π/6`. -/
theorem intervalNodeOK_of_flags (b : GeomBlockSpec) {r : Fin (numIntervals C)}
    (hf : IntervalFlags C r b.isM1 b.t0 b.tL)
    (hanc : b.isAnc = false) (hd1 : 1 ≤ b.dMin) (hd : b.dMin ≤ intLen C r)
    (hlo : (b.teLo : ℝ) * ddeg ≤ intTEff C r) (hhi : intTEff C r ≤ (b.teHi : ℝ) * ddeg)
    (hT : b.isM1 = false → intTEff C r ≤ 5 * Real.pi / 6) :
    IntervalNodeOK C b r := by
  refine ⟨intervalMatchesGeom_of_band C b r hanc hd1 hd (fun h => (hf.hm1.mp h).1) hlo hhi
    (fun h => hf.ht0.mp h) (fun h _ htri => ?_) (fun h => hf.htL.mp h) (fun h _ htri => ?_),
    hT, fun h => ?_⟩
  · have := hf.ht0.mpr htri; rw [h] at this; cases this
  · have := hf.htL.mpr htri; rw [h] at this; cases this
  · obtain ⟨hlen, hnt⟩ := hf.hm1.mp h
    refine ⟨?_, ?_, hnt⟩
    · rw [Bool.eq_false_iff]; exact fun ht => hnt (hf.ht0.mp ht)
    · rw [Bool.eq_false_iff]
      intro ht
      have hl := hf.htL.mp ht
      rw [intLastEdge_eq, hlen, intVert_zero] at hl
      exact hnt hl

/-- Variant of `intervalNodeOK_of_flags` with the non-`M1` cap read off the table (`teHi ≤ 1500`). -/
theorem intervalNodeOK_of_flags_cap (b : GeomBlockSpec) {r : Fin (numIntervals C)}
    (hf : IntervalFlags C r b.isM1 b.t0 b.tL)
    (hanc : b.isAnc = false) (hd1 : 1 ≤ b.dMin) (hd : b.dMin ≤ intLen C r)
    (hlo : (b.teLo : ℝ) * ddeg ≤ intTEff C r) (hhi : intTEff C r ≤ (b.teHi : ℝ) * ddeg)
    (hcap : b.isM1 = false → b.teHi ≤ 1500) :
    IntervalNodeOK C b r := by
  refine intervalNodeOK_of_flags b hf hanc hd1 hd hlo hhi (fun hm => ?_)
  have hc : (b.teHi : ℝ) ≤ 1500 := by exact_mod_cast hcap hm
  rw [five_pi_div_six_eq_ddeg]
  exact le_trans hhi (mul_le_mul_of_nonneg_right hc ddeg_pos.le)

/-- **Flag-driven classifier for intervals of length `≥ 2`** (covers `doubleDefect` /
`highDefect` and every other non-`M1` family uniformly): a non-`M1`, non-anchor node geometry `b`
with `1 ≤ dMin ≤ 2`, truthful end-edge flags `t0`, `tL`, band containing `intTEff C r`, and
`teHi ≤ 1500` satisfies `IntervalNodeOK`. -/
theorem intervalNodeOK_of_len_two (b : GeomBlockSpec) {r : Fin (numIntervals C)}
    (hlen : 2 ≤ intLen C r) (hm1 : b.isM1 = false)
    (ht0 : b.t0 = true ↔ isTriEdge M.X C (deg3Idx C r))
    (htL : b.tL = true ↔
      isTriEdge M.X C (C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) r))))
    (hanc : b.isAnc = false) (hd1 : 1 ≤ b.dMin) (hd : b.dMin ≤ 2)
    (hlo : (b.teLo : ℝ) * ddeg ≤ intTEff C r) (hhi : intTEff C r ≤ (b.teHi : ℝ) * ddeg)
    (hcap : b.teHi ≤ 1500) :
    IntervalNodeOK C b r := by
  refine intervalNodeOK_of_flags_cap b ⟨?_, ht0, htL⟩ hanc hd1 (le_trans hd hlen) hlo hhi
    (fun _ => hcap)
  rw [hm1]
  exact ⟨fun h => (by cases h), fun h => absurd h.1 (by omega)⟩

/-- Pure-kernel compatibility check between a family tag and a node geometry: the family pins
exactly the flags of `b`, `b` is not an anchor, `1 ≤ b.dMin ≤ tag.dMin`, and non-`M1` nodes are
capped at `150°`. -/
def specMatchesTag (tag : FamilyTag) (b : GeomBlockSpec) : Bool :=
  decide (tag.flags = some (b.isM1, b.t0, b.tL)) && !b.isAnc &&
  decide (1 ≤ b.dMin) && decide (b.dMin ≤ tag.dMin) && (b.isM1 || decide (b.teHi ≤ 1500))

/-- **Universal family-level geometry classifier (`intervalNodeOK_of_family`):** for EVERY
interval `r` of a flag-pinned family `tag` and EVERY node geometry `b` with
`specMatchesTag tag b = true` whose band contains `intTEff C r`:
`IntervalMatchesGeom C b r` (with `dMin`, `t0`, `tL`, `isM1`, band), the `5π/6` cap, and `hm1_nt`. -/
theorem intervalNodeOK_of_family {tag : FamilyTag} {r : Fin (numIntervals C)}
    (hfam : IntervalNodeFamily C r tag) (b : GeomBlockSpec)
    (hspec : specMatchesTag tag b = true)
    (hlo : (b.teLo : ℝ) * ddeg ≤ intTEff C r) (hhi : intTEff C r ≤ (b.teHi : ℝ) * ddeg) :
    IntervalNodeOK C b r := by
  simp only [specMatchesTag, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true'] at hspec
  obtain ⟨⟨⟨⟨hfl, hanc⟩, hd1⟩, hd⟩, hcap⟩ := hspec
  refine intervalNodeOK_of_flags_cap b (hfam.flags_of hfl) hanc hd1
    (le_trans hd hfam.dMin_le) hlo hhi (fun hm => ?_)
  rcases hcap with h | h
  · rw [hm] at h; cases h
  · exact h

/-- **Band-split leaf geometry classifier:** if the base geometry `baseSpec` carries the exact
flags of `r` (and `1 ≤ dMin ≤ intLen C r`, non-anchor, non-`M1` base band capped at `150°`), then
the leaf node reached by `r` in ANY valid band-split tree satisfies `IntervalNodeOK`. -/
theorem BandSplitTree.classify_nodeOK {r : Fin (numIntervals C)}
    (baseW : Int) (baseLo baseHi : Nat)
    (nodeGeom : Nat → GeomBlockSpec) (nodeW : Nat → Int) (baseSpec : GeomBlockSpec)
    (t : BandSplitTree)
    (hvalid : t.valid baseW baseLo baseHi nodeGeom nodeW baseSpec = true)
    (hf : IntervalFlags C r baseSpec.isM1 baseSpec.t0 baseSpec.tL)
    (hanc : baseSpec.isAnc = false) (hd1 : 1 ≤ baseSpec.dMin) (hd : baseSpec.dMin ≤ intLen C r)
    (hcap : baseSpec.isM1 = false → baseHi ≤ 1500)
    (hlo : (baseLo : ℝ) * ddeg ≤ intTEff C r) (hhi : intTEff C r ≤ (baseHi : ℝ) * ddeg) :
    IntervalNodeOK C (nodeGeom (t.locate (intTEff C r)).nodeId) r := by
  obtain ⟨-, hs, -, -⟩ := BandSplitTree.locate_sound baseW baseLo nodeGeom nodeW baseSpec
    (intTEff C r) t baseLo baseHi hvalid hlo hhi
  rw [hs.hgeom]
  refine intervalNodeOK_of_flags (narrowSpec baseSpec _ _) hf hanc hd1 hd ?_ ?_ (fun hm => ?_)
  · simpa [narrowSpec] using hs.hT_lo
  · simpa [narrowSpec] using hs.hT_hi
  · have hc : (baseHi : ℝ) ≤ 1500 := by exact_mod_cast hcap hm
    rw [five_pi_div_six_eq_ddeg]
    exact le_trans hhi (mul_le_mul_of_nonneg_right hc ddeg_pos.le)

/-- Family-level corollary of `BandSplitTree.classify_nodeOK`: a base node whose geometry matches
the family tag (`specMatchesTag`), split by ANY valid tree, classifies every interval of the family
whose `intTEff` lies in the base band. -/
theorem BandSplitTree.classify_nodeOK_of_family {tag : FamilyTag} {r : Fin (numIntervals C)}
    (hfam : IntervalNodeFamily C r tag)
    (baseW : Int) (baseLo baseHi : Nat)
    (nodeGeom : Nat → GeomBlockSpec) (nodeW : Nat → Int) (baseSpec : GeomBlockSpec)
    (t : BandSplitTree)
    (hvalid : t.valid baseW baseLo baseHi nodeGeom nodeW baseSpec = true)
    (hspec : specMatchesTag tag baseSpec = true)
    (hcap : baseSpec.isM1 = false → baseHi ≤ 1500)
    (hlo : (baseLo : ℝ) * ddeg ≤ intTEff C r) (hhi : intTEff C r ≤ (baseHi : ℝ) * ddeg) :
    IntervalNodeOK C (nodeGeom (t.locate (intTEff C r)).nodeId) r := by
  simp only [specMatchesTag, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true'] at hspec
  obtain ⟨⟨⟨⟨hfl, hanc⟩, hd1⟩, hd⟩, -⟩ := hspec
  exact BandSplitTree.classify_nodeOK baseW baseLo baseHi nodeGeom nodeW baseSpec t hvalid
    (hfam.flags_of hfl) hanc hd1 (le_trans hd hfam.dMin_le) hcap hlo hhi

/-- **Window lifting theorem (`ruleWindowGeom_of_window`):** for EVERY window of length
`k = rule.nodes.length ≥ 1` starting at `r0` whose intervals carry the rule's nodes and are
per-interval classified (`IntervalNodeOK`), with triangular anchor edges when `la = 1` / `ra = 1`:
`RuleWindowGeom C nodeGeom r0 rule`. -/
theorem ruleWindowGeom_of_window (nodeGeom : Nat → GeomBlockSpec)
    (I : Fin (numIntervals C) → Nat) (r0 : Fin (numIntervals C)) (rule : RuleSpec)
    (hpos : 1 ≤ rule.nodes.length) (hla : rule.la ≤ 1) (hra : rule.ra ≤ 1)
    (hI : ∀ t (ht : t < rule.nodes.length),
      I (cycShift (numIntervals_pos C) r0 t) = rule.nodes[t]'ht)
    (hok : ∀ t, t < rule.nodes.length →
      IntervalNodeOK C (nodeGeom (I (cycShift (numIntervals_pos C) r0 t)))
        (cycShift (numIntervals_pos C) r0 t))
    (hla_tri : rule.la = 1 → isTriEdge M.X C (C.poly.prev (deg3Idx C r0)))
    (hra_tri : rule.ra = 1 →
      isTriEdge M.X C (deg3Idx C (cycShift (numIntervals_pos C) r0 rule.nodes.length))) :
    RuleWindowGeom C nodeGeom r0 rule where
  hnodes_pos := hpos
  hla_le := hla
  hra_le := hra
  hmatch := fun t ht => by rw [← hI t ht]; exact (hok t ht).hmatch
  hla_tri := hla_tri
  hra_tri := hra_tri
  hT_bound := fun t ht hm => by rw [← hI t ht] at hm; exact (hok t ht).hT hm
  hm1_nt := fun t ht hm => by rw [← hI t ht] at hm ⊢; exact (hok t ht).hm1 hm

/-- **Rule-occurrence lifting theorem (`ruleWindowGeom_of_occurrence`):** given a global
assignment `I` such that every NON-SINK interval is classified (`IntervalNodeOK`) and whose
`tri4` anchors (`rightAnc = 1` / `leftAnc = 1`) are truthful (triangular flank edge at a vertex of
degree `≤ 4`), EVERY occurrence of a sink-free rule with `la, ra ≤ 1` yields `RuleWindowGeom`
together with both anchor degree bounds: exactly the geometric conjuncts of
`MainBridge.lower_19_72_of_certBundle_of_ruleGeomExec`'s hypothesis `hgeom`. -/
theorem ruleWindowGeom_of_occurrence (nodeGeom : Nat → GeomBlockSpec)
    (I emSeq : Fin (numIntervals C) → Nat) (rightAnc leftAnc : Nat → Nat)
    (isSink : Nat → Bool)
    (hok : ∀ r, isSink (I r) = false → IntervalNodeOK C (nodeGeom (I r)) r)
    (hRA : ∀ r, rightAnc (I r) = 1 →
      isTriEdge M.X C (C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) r))) ∧
      (unitNbs M.X (C.poly.v (C.poly.prev
        (deg3Idx C (cycNext (numIntervals_pos C) r))))).card ≤ 4)
    (hLA : ∀ r, leftAnc (I r) = 1 →
      isTriEdge M.X C (deg3Idx C r) ∧
      (unitNbs M.X (C.poly.v (C.poly.next (deg3Idx C r)))).card ≤ 4)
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
        rule.nodes.length))))).card ≤ 4) := by
  obtain ⟨hpos, -, hraocc, hlaocc, hnodes, -⟩ := hocc
  set r0 := Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd with hr0
  have hend : cycShift (numIntervals_pos C) r0 rule.nodes.length =
      cycNext (numIntervals_pos C) rEnd := cycShift_r0_next_end (numIntervals_pos C) rEnd hpos
  have hLanc : rule.la = 1 →
      isTriEdge M.X C (C.poly.prev (deg3Idx C r0)) ∧
      (unitNbs M.X (C.poly.v (C.poly.prev (deg3Idx C r0)))).card ≤ 4 := by
    intro h1
    have hra1 : rightAnc (I (cycPrev (numIntervals_pos C) r0)) = 1 := by
      rcases hlaocc with h0 | h
      · omega
      · rw [h, h1]
    have h := hRA (cycPrev (numIntervals_pos C) r0) hra1
    rwa [cycNext_cycPrev] at h
  have hRanc : rule.ra = 1 →
      isTriEdge M.X C (deg3Idx C (cycShift (numIntervals_pos C) r0 rule.nodes.length)) ∧
      (unitNbs M.X (C.poly.v (C.poly.next (deg3Idx C
        (cycShift (numIntervals_pos C) r0 rule.nodes.length))))).card ≤ 4 := by
    intro h1
    have hla1 : leftAnc (I (cycNext (numIntervals_pos C) rEnd)) = 1 := by
      rcases hraocc with h0 | h
      · omega
      · rw [h, h1]
    rw [hend]
    exact hLA (cycNext (numIntervals_pos C) rEnd) hla1
  refine ⟨ruleWindowGeom_of_window nodeGeom I r0 rule hpos hla hra hnodes (fun t ht => ?_)
    (fun h => (hLanc h).1) (fun h => (hRanc h).1), fun h => (hLanc h).2, fun h => (hRanc h).2⟩
  refine hok _ ?_
  rw [hnodes t ht]
  exact hnosink _ (List.getElem_mem ht)

/-- **`OuterAssignment` constructor from classified turn bounds:** given base weights `W_lo`
with disjoint-support flank slacks (`intervalTurn + slL₀ + slR₀ ≤ W_lo * ddeg`), base edge
credits `w_e_orig`, and node weights `W_node (I r) ≤ W_lo r` with the pure turn bound
`intervalTurn C r ≤ W_node (I r) * ddeg` (e.g. `BandSplitTree.Classified.hturn`), the realized
drops `Δ r := W_lo r - W_node (I r)` feed `mkOuterAssignment_of_hiT_local` directly. -/
noncomputable def mkOuterAssignment_of_classified (C : OuterBoundary M.X)
    (I emSeq : Fin (numIntervals C) → Nat)
    (rightAnc leftAnc : Nat → Nat)
    (W_node : Nat → ℤ)
    (W_lo w_e_orig : Fin (numIntervals C) → ℤ)
    (slL₀ slR₀ : Fin (numIntervals C) → ℝ)
    (hI_lt : ∀ r, I r < 1023)
    (hE_lt : ∀ r, emSeq r < 4)
    (hR_lt : ∀ n, rightAnc n < 4)
    (hW_lo : ∀ r, -900 ≤ W_node (I r))
    (hW_le : ∀ r, W_node (I r) ≤ W_lo r)
    (hW_lo600 : ∀ r, W_lo r ≤ 600)
    (hL0 : ∀ r, 0 ≤ slL₀ r)
    (hR0 : ∀ r, 0 ≤ slR₀ r)
    (hint0 : ∀ r, intervalTurn C r + slL₀ r + slR₀ r ≤ (W_lo r : ℝ) * ddeg)
    (hturn : ∀ r, intervalTurn C r ≤ (W_node (I r) : ℝ) * ddeg)
    (hedge0 : ∀ r, -(w_e_orig r : ℝ) * ddeg ≤ slR₀ r + slL₀ (cycNext (numIntervals_pos C) r)) :
    OuterAssignment M C :=
  mkOuterAssignment_of_hiT_local C I emSeq rightAnc leftAnc W_node W_lo w_e_orig
    (fun r => W_lo r - W_node (I r)) slL₀ slR₀ hI_lt hE_lt hR_lt hW_lo
    (fun r => le_trans (hW_le r) (hW_lo600 r))
    (fun r => by show W_node (I r) = W_lo r - (W_lo r - W_node (I r)); omega)
    hL0 hR0
    (fun r => by have := hW_le r; show 0 ≤ W_lo r - W_node (I r); omega)
    hint0
    (fun r => by
      show intervalTurn C r ≤ ((W_lo r - (W_lo r - W_node (I r)) : ℤ) : ℝ) * ddeg
      rw [show W_lo r - (W_lo r - W_node (I r)) = W_node (I r) by ring]
      exact hturn r)
    hedge0

end Builders

end Erdos1066.Lower19_72.OuterNodeSpec
