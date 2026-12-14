module

public import Erdos1066.Lower19_72_OuterM1Credits

@[expose] public section

/-!
# Flank-Budget Bins, Zone Certificates, and the v6 Class Table on `OuterBoundary C` (`19 / 72`)

Zero-`sorry`, zero-`native_decide` layer between the credit calculus of
`OuterPentagonCredits` / `OuterM1Credits` and the interval classifier (`OuterClassify`).

## Contents

* **Part 1 — Round-20 existential flank-budget bins.** `RealBinsCover`, the two bin-cover
  constructors (`FlankBinsCover` by integer unit steps with a kernel checker, `cutBins` by
  contiguous cut points), the bin-choice lemma `flankBin_exists_mem`, the deduction
  `taut_hiT_flankBin_deduct` (asymmetric `rhoL = bHi`, `rhoR = Δ - bLo`), the cyclic sum
  `cyclic_flankBin_edge_credit_sum_ge_3600`, and the constructors
  `mkOuterAssignment_of_flankBins` / `exists_outerAssignment_of_flankBins`.
* **Part 2 — zone certificates and the class table.** `ZoneCert C r W slL slR`
  (`intervalTurn C r + slL + slR ≤ W * ddeg`, `slL, slR ≥ 0`) and its calculus (`mono`,
  `weaken`, `of_credits`, `of_flankKinds`, `reserveL / reserveR`, `flankBin`); the table
  `V6Class` (`W`, `Lfree / Rfree`, `lCost / rCost`, `slackL / slackR`, `m1Cost`, faces, family,
  pinned end flags); and Boolean transcriptions `PyH1` / `PyCh2A` of the DP-key predicates of
  `probe_14_9_19_72_certified.py` (`propagate_clean_h1_sweep_v10`, `propagate_ch2A_sweep_v10`)
  with partition theorems (`pyH1_pred_iff`, `pyCh2A_pred_iff`) and cached-row agreement
  (`pyH1_row_bf`, `pyCh2A_row`).
* **Part 3 — geometric bridges.** `zoneCert_of_realization` (a structural family, three realized
  `FlankKind`s, and a numeric check) and its table instance `V6Class.zoneCert_canon`
  (`V6Class.canon_ok`), specialised to the Python keys by `h1_zoneCert` / `ch2A_zoneCert`;
  `flankFree_zoneCert`; the pentagon bridges `mnti_hi_zoneCert` / `mnti_hi_zdc_zoneCert`;
  `zoneCert_h3_12tau`; the exhaustive `M1` bridge `m1_corner_v6_cases`; the sinks
  `hiT_sink_cases`.
* **Part 4 — exhaustive interface.** `exists_v6Class` (EVERY interval has a class with its node
  inequality, truthful pinned flags and truthful faces) and `classify_v6_interval` (EVERY
  interval has a structural family, truthful flags and anchors, the base certificate
  `(tag.baseW, 335·lf, 335·rf)` for all admissible free flags, and for every tautological
  `T_eff` split a flank bin with the deducted certificate).

## Scope: what is derived and what stays a hypothesis

* Part 1 is pure real / integer arithmetic plus `OuterTurnBridge.cyclic_edge_credit_sum_ge_3600`.
* A free flank is modelled INSIDE one interval (`LFlankFree` / `RFlankFree`: a `FreePairAt` on
  the first / last three interior vertices), where it carries `335` on its own. The Python edge
  credit `-335` of an `(R_free, L_free)` junction is ONE joint credit of a free pair straddling
  the degree-3 vertex; that cross-junction law is NOT derived here. It enters only through the
  `hedge0` hypothesis of the assignment constructors.
* `V6Class.zoneCert_canon` is an interpretation: it exhibits ONE graph configuration realizing
  each class's `(W, slackL, slackR)`. The map from a Python DP end state to that configuration
  is not proved; `PyH1` / `PyCh2A` transcribe the Python predicates on the DP key only.
* `mnti_hi`, `M1_hi`, `M1_h3`, `S4_m1` and the sinks have no canonical realization
  (`V6Class.canonTag = none`); they are served by their own bridges in Part 3. The pentagon
  concavity hypothesis of `mnti_hi_zoneCert` is the conclusion of
  `OuterM1Credits.midnt_only33_conc_gt_259`.
* `exists_v6Class` returns the COARSEST class of the family (zero slacks); finer classes need a
  realization. The band parts (`hiT_sink_cases`, the `Δ`-split of `classify_v6_interval`) are
  tautological in `intTEff`.

## Table values that differ from the cached v10 Python nodes

* `h1`: Python pools `mid` / `L_02tau` / `R_02tau` / `LR` at `W = 277`. Here the Boolean `x`
  de-pools them (Round 15): `bf` (`x = false`, free-pair interior, realized weight `265 ≤ 277`,
  table value `277` as in `OuterM1Credits.V6Clean`) and `1x` (`x = true`, chord interior,
  `W = 300`; the pooled `277` is not realized by a chord). `pyH1_row_bf`, `pyH1_row_1x`.
* `mnti_hi`: the cache has `W = -264`; the pentagon law proves `-259`, which is the table value.
* `h = 3` free / `12τ`: table `-323` (cache); the realization gives `-335` resp. `-323`.
* `S3_hi`, `S4_hi`, `BIG_CW` are not v10 node names (v10: `S3_lo_set`, `S3_lo_nn_sink` at `-300`,
  `S3_hi_both_tri` at `-320`, `S4_Ltri / S4_Rtri / S4_m1` at `-600`, `S5` at `-900`). Here they
  are the `T_eff` bands `[90°, 120°)`, `[120°, 150°)`, `[150°, ∞)` with weights
  `-300 / -600 / -900`, parametrized by the end-edge flags, with NO pinned face.
* `tri1` is the `D = 1` node `c1_h0` of `clean_h0`; `sd2_*` are the `D = 2` single-defect ends
  (families `E5_5`, `Ent_5`, `E5_nt`); `E4 t0 tL` are the two-defect `h = 4` ends
  (`E5_5_set`, `E5_nt_set`, `Ent_5_set`, `Ent_nt_set`). Python's `def` face is `Face.none`.
-/

namespace Erdos1066.Lower19_72.OuterV6Classes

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
open Erdos1066.Lower19_72.OuterPentagonCredits
open Erdos1066.Lower19_72.OuterM1Credits

/-! ## Part 1: Round-20 Existential Flank-Budget Bins -/

/-! ### 1.1 Bin covers of `[0, Δ]` -/

/-- `L` is a family of integer bins `[bLo, bHi] ⊆ [0, Δ]` covering every real `x ∈ [0, Δ]`. -/
def RealBinsCover (Δ : ℤ) (L : List (ℤ × ℤ)) : Prop :=
  (∀ p ∈ L, 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ Δ) ∧
  ∀ x : ℝ, 0 ≤ x → x ≤ (Δ : ℝ) → ∃ p ∈ L, (p.1 : ℝ) ≤ x ∧ x ≤ (p.2 : ℝ)

/-- Integer form of a bin cover: valid bins, non-empty, and every unit step `[k, k + 1]` with
`0 ≤ k < Δ` inside one bin. -/
def FlankBinsCover (Δ : ℤ) (L : List (ℤ × ℤ)) : Prop :=
  L ≠ [] ∧ (∀ p ∈ L, 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ Δ) ∧
  ∀ k : ℤ, 0 ≤ k → k < Δ → ∃ p ∈ L, p.1 ≤ k ∧ k + 1 ≤ p.2

/-- Kernel checker for `FlankBinsCover`. -/
def flankBinsCoverB (Δ : ℤ) (L : List (ℤ × ℤ)) : Bool :=
  !L.isEmpty &&
  L.all (fun p => decide (0 ≤ p.1) && decide (p.1 ≤ p.2) && decide (p.2 ≤ Δ)) &&
  (List.range Δ.toNat).all (fun k =>
    L.any (fun p => decide (p.1 ≤ (k : ℤ)) && decide ((k : ℤ) + 1 ≤ p.2)))

theorem flankBinsCover_of_check {Δ : ℤ} {L : List (ℤ × ℤ)} (h : flankBinsCoverB Δ L = true) :
    FlankBinsCover Δ L := by
  simp only [flankBinsCoverB, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    List.any_eq_true, decide_eq_true_eq, List.mem_range] at h
  obtain ⟨⟨hne, hval⟩, hunit⟩ := h
  refine ⟨fun hnil => by simp [hnil] at hne, fun p hp => ?_, fun k hk0 hk => ?_⟩
  · obtain ⟨⟨h1, h2⟩, h3⟩ := hval p hp
    exact ⟨h1, h2, h3⟩
  · obtain ⟨p, hp, h1, h2⟩ := hunit k.toNat (by omega)
    have hk' : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk0
    rw [hk'] at h1 h2
    exact ⟨p, hp, h1, h2⟩

/-- **Floor bin-coverage helper:** an integer unit-step cover covers every real `x ∈ [0, Δ]`
(pick the bin of `⌊x⌋`, or of `Δ - 1` when `x = Δ`). -/
theorem FlankBinsCover.realCover {Δ : ℤ} {L : List (ℤ × ℤ)} (h : FlankBinsCover Δ L)
    (hΔ : 0 ≤ Δ) : RealBinsCover Δ L := by
  obtain ⟨hne, hval, hunit⟩ := h
  refine ⟨hval, fun x hx0 hx => ?_⟩
  have hfl0 : 0 ≤ ⌊x⌋ := Int.floor_nonneg.mpr hx0
  have hfl_le : ⌊x⌋ ≤ Δ := Int.floor_le_iff.mpr (by linarith)
  have hfl : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
  have hlt : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
  rcases lt_or_eq_of_le hfl_le with hk | hk
  · obtain ⟨p, hp, h1, h2⟩ := hunit ⌊x⌋ hfl0 hk
    have h1' : (p.1 : ℝ) ≤ (⌊x⌋ : ℝ) := by exact_mod_cast h1
    have h2' : (⌊x⌋ : ℝ) + 1 ≤ (p.2 : ℝ) := by exact_mod_cast h2
    exact ⟨p, hp, by linarith, by linarith⟩
  · have hxΔ : x = (Δ : ℝ) := by
      have : (Δ : ℝ) ≤ x := by rw [← hk]; exact hfl
      linarith
    rcases lt_or_eq_of_le hΔ with hpos | hzero
    · obtain ⟨p, hp, h1, h2⟩ := hunit (Δ - 1) (by omega) (by omega)
      have h1' : (p.1 : ℝ) ≤ (Δ : ℝ) - 1 := by exact_mod_cast h1
      have h2' : (Δ : ℝ) ≤ (p.2 : ℝ) := by
        have : Δ ≤ p.2 := by omega
        exact_mod_cast this
      exact ⟨p, hp, by linarith, by linarith⟩
    · obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil L hne
      obtain ⟨a1, a2, a3⟩ := hval p hp
      have e1 : p.1 = 0 := by omega
      have e2 : p.2 = 0 := by omega
      refine ⟨p, hp, ?_, ?_⟩
      · rw [e1, hxΔ, ← hzero]
      · rw [e2, hxΔ, ← hzero]

/-- Bins `[a, c₁], [c₁, c₂], …` of a list of cut points starting at `a`. -/
def cutBins : ℤ → List ℤ → List (ℤ × ℤ)
  | _, [] => []
  | a, b :: t => (a, b) :: cutBins b t

/-- The cut points are weakly increasing from `a`. -/
def cutsMono : ℤ → List ℤ → Prop
  | _, [] => True
  | a, b :: t => a ≤ b ∧ cutsMono b t

/-- Last cut point (`a` itself for the empty list). -/
def cutsLast : ℤ → List ℤ → ℤ
  | a, [] => a
  | _, b :: t => cutsLast b t

lemma cutsLast_ge : ∀ (cs : List ℤ) (a : ℤ), cutsMono a cs → a ≤ cutsLast a cs
  | [], _, _ => le_refl _
  | b :: t, _, h => le_trans h.1 (cutsLast_ge t b h.2)

lemma cutBins_valid : ∀ (cs : List ℤ) (a : ℤ), cutsMono a cs →
    ∀ p ∈ cutBins a cs, a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ cutsLast a cs
  | [], _, _ => fun p hp => by simp [cutBins] at hp
  | b :: t, a, h => fun p hp => by
    simp only [cutBins, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨le_refl _, h.1, cutsLast_ge t b h.2⟩
    · obtain ⟨h1, h2, h3⟩ := cutBins_valid t b h.2 p hp
      exact ⟨le_trans h.1 h1, h2, h3⟩

lemma cutBins_cover : ∀ (cs : List ℤ) (a : ℤ), cutsMono a cs → cs ≠ [] →
    ∀ x : ℝ, (a : ℝ) ≤ x → x ≤ (cutsLast a cs : ℝ) →
      ∃ p ∈ cutBins a cs, (p.1 : ℝ) ≤ x ∧ x ≤ (p.2 : ℝ)
  | [], _, _, hne => absurd rfl hne
  | b :: t, a, h, _ => fun x hx0 hx1 => by
    rcases le_total x (b : ℝ) with hxb | hxb
    · exact ⟨(a, b), by simp [cutBins], hx0, hxb⟩
    · cases t with
      | nil =>
        exact ⟨(a, b), by simp [cutBins], hx0, hx1⟩
      | cons c t' =>
        obtain ⟨p, hp, h1, h2⟩ := cutBins_cover (c :: t') b h.2 (by simp) x hxb hx1
        exact ⟨p, by simp only [cutBins, List.mem_cons] at hp ⊢; exact Or.inr hp, h1, h2⟩

/-- **Contiguous partition cover:** cut points `0 ≤ c₁ ≤ … ≤ c_K = Δ` give the bins
`[0, c₁], [c₁, c₂], …, [c_{K-1}, Δ]`, which cover `[0, Δ]`. -/
theorem realBinsCover_of_cuts {Δ : ℤ} {cs : List ℤ} (hmono : cutsMono 0 cs) (hne : cs ≠ [])
    (hlast : cutsLast 0 cs = Δ) : RealBinsCover Δ (cutBins 0 cs) := by
  refine ⟨fun p hp => ?_, fun x hx0 hx => ?_⟩
  · have h := cutBins_valid cs 0 hmono p hp
    rw [hlast] at h
    exact h
  · exact cutBins_cover cs 0 hmono hne x (by simpa using hx0) (by rw [hlast]; exact hx)

/-- The trivial one-bin cover `[0, Δ]` (recovers the symmetric deduction `rhoL = rhoR = Δ`). -/
theorem realBinsCover_single {Δ : ℤ} (hΔ : 0 ≤ Δ) : RealBinsCover Δ [(0, Δ)] := by
  have h := realBinsCover_of_cuts (Δ := Δ) (cs := [Δ]) ⟨hΔ, trivial⟩ (by simp) rfl
  simpa [cutBins] using h

/-- The two-bin cover `[0, h], [h, Δ]` for any integer cut `0 ≤ h ≤ Δ` (e.g. `h = Δ / 2`). -/
theorem realBinsCover_two {Δ h : ℤ} (h0 : 0 ≤ h) (hΔ : h ≤ Δ) :
    RealBinsCover Δ [(0, h), (h, Δ)] := by
  have hc := realBinsCover_of_cuts (Δ := Δ) (cs := [h, Δ]) ⟨h0, hΔ, trivial⟩ (by simp) rfl
  simpa [cutBins] using hc

/-- The `K = 2` half cover `[0, Δ / 2], [Δ / 2, Δ]`. -/
theorem realBinsCover_halves {Δ : ℤ} (hΔ : 0 ≤ Δ) :
    RealBinsCover Δ [(0, Δ / 2), (Δ / 2, Δ)] :=
  realBinsCover_two (by omega) (by omega)

/-! ### 1.2 The existential bin choice -/

/-- Left allocation of the shared `hiT` budget: `a_L = min (Δ * ddeg) slL`. -/
noncomputable def flankAlloc (Δ : ℤ) (slL : ℝ) : ℝ := min ((Δ : ℝ) * ddeg) slL

lemma flankAlloc_nonneg {Δ : ℤ} {slL : ℝ} (hΔ : 0 ≤ Δ) (hL : 0 ≤ slL) : 0 ≤ flankAlloc Δ slL :=
  le_min (mul_nonneg (by exact_mod_cast hΔ) ddeg_pos.le) hL

lemma flankAlloc_le_budget (Δ : ℤ) (slL : ℝ) : flankAlloc Δ slL ≤ (Δ : ℝ) * ddeg :=
  min_le_left _ _

lemma flankAlloc_le_slack (Δ : ℤ) (slL : ℝ) : flankAlloc Δ slL ≤ slL := min_le_right _ _

/-- The lower end `0` of the full bin `[0, Δ]` is below the allocation. -/
lemma zero_ddeg_le_alloc {Δ : ℤ} {slL : ℝ} (hΔ : 0 ≤ Δ) (hL : 0 ≤ slL) :
    ((0 : ℤ) : ℝ) * ddeg ≤ min ((Δ : ℝ) * ddeg) slL := by
  rw [Int.cast_zero, zero_mul]
  exact flankAlloc_nonneg hΔ hL

/-- **Existential bin-choice lemma (`flankBin_exists_mem`):** for ANY bin cover of `[0, Δ]` the
allocation `a_L = min (Δ * ddeg) slL` lies in some bin: `bLo * ddeg ≤ a_L ≤ bHi * ddeg`. -/
theorem flankBin_exists_mem {Δ : ℤ} {L : List (ℤ × ℤ)} (hcov : RealBinsCover Δ L)
    (hΔ : 0 ≤ Δ) {slL : ℝ} (hL : 0 ≤ slL) :
    ∃ p ∈ L, 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ Δ ∧
      (p.1 : ℝ) * ddeg ≤ min ((Δ : ℝ) * ddeg) slL ∧
      min ((Δ : ℝ) * ddeg) slL ≤ (p.2 : ℝ) * ddeg := by
  have hd := ddeg_pos
  have ha0 : 0 ≤ min ((Δ : ℝ) * ddeg) slL := flankAlloc_nonneg hΔ hL
  have ha1 : min ((Δ : ℝ) * ddeg) slL ≤ (Δ : ℝ) * ddeg := min_le_left _ _
  obtain ⟨p, hp, h1, h2⟩ := hcov.2 (min ((Δ : ℝ) * ddeg) slL / ddeg) (div_nonneg ha0 hd.le)
    (by rw [div_le_iff₀ hd]; exact ha1)
  obtain ⟨v1, v2, v3⟩ := hcov.1 p hp
  exact ⟨p, hp, v1, v2, v3, by rwa [le_div_iff₀ hd] at h1, by rwa [div_le_iff₀ hd] at h2⟩

/-- **`K = 2` bin choice by direct comparison:** for a cut `0 ≤ h ≤ Δ`, either `slL ≤ h * ddeg`
(bin `[0, h]`) or `h * ddeg < slL` (bin `[h, Δ]`). -/
theorem flankBin_two_cases {Δ h : ℤ} (h0 : 0 ≤ h) (hΔ : h ≤ Δ) {slL : ℝ} (hL : 0 ≤ slL) :
    (slL ≤ (h : ℝ) * ddeg ∧ ((0 : ℤ) : ℝ) * ddeg ≤ min ((Δ : ℝ) * ddeg) slL ∧
        min ((Δ : ℝ) * ddeg) slL ≤ (h : ℝ) * ddeg) ∨
    ((h : ℝ) * ddeg < slL ∧ (h : ℝ) * ddeg ≤ min ((Δ : ℝ) * ddeg) slL ∧
        min ((Δ : ℝ) * ddeg) slL ≤ (Δ : ℝ) * ddeg) := by
  have hd := ddeg_pos
  have hhΔ : (h : ℝ) * ddeg ≤ (Δ : ℝ) * ddeg :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hΔ) hd.le
  have hΔ0 : 0 ≤ (Δ : ℝ) * ddeg := mul_nonneg (by exact_mod_cast le_trans h0 hΔ) hd.le
  rcases le_or_gt slL ((h : ℝ) * ddeg) with hc | hc
  · exact Or.inl ⟨hc, by rw [Int.cast_zero, zero_mul]; exact le_min hΔ0 hL,
      le_trans (min_le_right _ _) hc⟩
  · exact Or.inr ⟨hc, le_min hhΔ hc.le, min_le_left _ _⟩

/-! ### 1.3 The asymmetric deduction -/

/-- **Flank-bin `hiT` deduction (`taut_hiT_flankBin_deduct`):** base slacks `slL, slR ≥ 0` with
`T + slL + slR ≤ baseW * ddeg`, the upper-band bound `T ≤ (baseW - Δ) * ddeg`, and a bin
`0 ≤ bLo ≤ bHi ≤ Δ` containing `a_L = min (Δ * ddeg) slL`. With `rhoL := bHi` and
`rhoR := Δ - bLo`, the deducted slacks `max 0 (slL - rhoL * ddeg)`, `max 0 (slR - rhoR * ddeg)`
are non-negative, dominate `sl - rho * ddeg`, and fit the upper-band weight; moreover
`rhoL, rhoR ≥ 0` and the allocation is non-negative. -/
theorem taut_hiT_flankBin_deduct {T slL slR : ℝ} {baseW Δ bLo bHi : ℤ}
    (hL0 : 0 ≤ slL) (hR0 : 0 ≤ slR) (hΔ : 0 ≤ Δ)
    (hbLo : 0 ≤ bLo) (hb : bLo ≤ bHi) (hbHi : bHi ≤ Δ)
    (hbase : T + slL + slR ≤ (baseW : ℝ) * ddeg)
    (hhi : T ≤ ((baseW - Δ : ℤ) : ℝ) * ddeg)
    (hbin : (bLo : ℝ) * ddeg ≤ min ((Δ : ℝ) * ddeg) slL ∧
      min ((Δ : ℝ) * ddeg) slL ≤ (bHi : ℝ) * ddeg) :
    0 ≤ max 0 (slL - (bHi : ℝ) * ddeg) ∧
    0 ≤ max 0 (slR - ((Δ - bLo : ℤ) : ℝ) * ddeg) ∧
    T + max 0 (slL - (bHi : ℝ) * ddeg) + max 0 (slR - ((Δ - bLo : ℤ) : ℝ) * ddeg) ≤
      ((baseW - Δ : ℤ) : ℝ) * ddeg ∧
    slL - (bHi : ℝ) * ddeg ≤ max 0 (slL - (bHi : ℝ) * ddeg) ∧
    slR - ((Δ - bLo : ℤ) : ℝ) * ddeg ≤ max 0 (slR - ((Δ - bLo : ℤ) : ℝ) * ddeg) ∧
    0 ≤ (bHi : ℝ) * ddeg ∧ 0 ≤ ((Δ - bLo : ℤ) : ℝ) * ddeg ∧
    0 ≤ min ((Δ : ℝ) * ddeg) slL := by
  have hd := ddeg_pos
  obtain ⟨hlo, hhiB⟩ := hbin
  have hcW : ((baseW - Δ : ℤ) : ℝ) * ddeg = (baseW : ℝ) * ddeg - (Δ : ℝ) * ddeg := by
    push_cast; ring
  have hcR : ((Δ - bLo : ℤ) : ℝ) * ddeg = (Δ : ℝ) * ddeg - (bLo : ℝ) * ddeg := by
    push_cast; ring
  have hbb : (bLo : ℝ) * ddeg ≤ (bHi : ℝ) * ddeg :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hb) hd.le
  have hbΔ : (bHi : ℝ) * ddeg ≤ (Δ : ℝ) * ddeg :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hbHi) hd.le
  have hlo_sl : (bLo : ℝ) * ddeg ≤ slL := le_trans hlo (min_le_right _ _)
  refine ⟨le_max_left _ _, le_max_left _ _, ?_, le_max_right _ _, le_max_right _ _,
    mul_nonneg (by exact_mod_cast le_trans hbLo hb) hd.le,
    mul_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ Δ - bLo)) hd.le,
    flankAlloc_nonneg hΔ hL0⟩
  rw [hcW] at hhi
  rw [hcR, hcW]
  rcases le_total 0 (slL - (bHi : ℝ) * ddeg) with h1 | h1 <;>
    rcases le_total 0 (slR - ((Δ : ℝ) * ddeg - (bLo : ℝ) * ddeg)) with h2 | h2
  · rw [max_eq_right h1, max_eq_right h2]; linarith
  · rw [max_eq_right h1, max_eq_left h2]
    -- `slL ≥ bHi * ddeg ≥ a_L` forces `a_L = Δ * ddeg` unless `slL = a_L ≤ bHi * ddeg`
    rcases le_total ((Δ : ℝ) * ddeg) slL with hm | hm
    · rw [min_eq_left hm] at hhiB; linarith
    · rw [min_eq_right hm] at hhiB; linarith
  · rw [max_eq_left h1, max_eq_right h2]; linarith
  · rw [max_eq_left h1, max_eq_left h2]; linarith

/-- The bin `[0, Δ]` recovers `OuterStripClass.taut_hiT_slack_deduct` (`rhoL = rhoR = Δ`). -/
theorem taut_hiT_slack_deduct_of_flankBin {T slL slR : ℝ} {baseW Δ : ℤ}
    (hL0 : 0 ≤ slL) (hR0 : 0 ≤ slR) (hΔ : 0 ≤ Δ)
    (hbase : T + slL + slR ≤ (baseW : ℝ) * ddeg)
    (hhi : T ≤ ((baseW - Δ : ℤ) : ℝ) * ddeg) :
    T + max 0 (slL - (Δ : ℝ) * ddeg) + max 0 (slR - (Δ : ℝ) * ddeg) ≤
      ((baseW - Δ : ℤ) : ℝ) * ddeg := by
  have h := (taut_hiT_flankBin_deduct (bLo := 0) (bHi := Δ) hL0 hR0 hΔ (le_refl _) hΔ (le_refl _)
    hbase hhi ⟨zero_ddeg_le_alloc hΔ hL0, min_le_left _ _⟩).2.2.1
  simpa using h

/-- **Bin choice + deduction in one step:** for ANY bin cover of `[0, Δ]` some bin
`(bLo, bHi)` of the cover makes the asymmetric deduction sound. -/
theorem exists_flankBin_deduct {T slL slR : ℝ} {baseW Δ : ℤ} {L : List (ℤ × ℤ)}
    (hcov : RealBinsCover Δ L) (hL0 : 0 ≤ slL) (hR0 : 0 ≤ slR) (hΔ : 0 ≤ Δ)
    (hbase : T + slL + slR ≤ (baseW : ℝ) * ddeg)
    (hhi : T ≤ ((baseW - Δ : ℤ) : ℝ) * ddeg) :
    ∃ p ∈ L, 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ Δ ∧
      (p.1 : ℝ) * ddeg ≤ min ((Δ : ℝ) * ddeg) slL ∧
      min ((Δ : ℝ) * ddeg) slL ≤ (p.2 : ℝ) * ddeg ∧
      T + max 0 (slL - (p.2 : ℝ) * ddeg) + max 0 (slR - ((Δ - p.1 : ℤ) : ℝ) * ddeg) ≤
        ((baseW - Δ : ℤ) : ℝ) * ddeg := by
  obtain ⟨p, hp, v1, v2, v3, h1, h2⟩ := flankBin_exists_mem hcov hΔ hL0
  exact ⟨p, hp, v1, v2, v3, h1, h2,
    (taut_hiT_flankBin_deduct hL0 hR0 hΔ v1 v2 v3 hbase hhi ⟨h1, h2⟩).2.2.1⟩

/-! ### 1.4 Cyclic sum and `OuterAssignment` constructors -/

/-- Per-interval flank-bin datum: a valid bin `0 ≤ bLo ≤ bHi ≤ Δ` containing the allocation
`min (Δ * ddeg) slL`. -/
def FlankBinOK (Δ bLo bHi : ℤ) (slL : ℝ) : Prop :=
  0 ≤ bLo ∧ bLo ≤ bHi ∧ bHi ≤ Δ ∧
  (bLo : ℝ) * ddeg ≤ min ((Δ : ℝ) * ddeg) slL ∧ min ((Δ : ℝ) * ddeg) slL ≤ (bHi : ℝ) * ddeg

/-- The bin `[0, Δ]` is always admissible. -/
theorem flankBinOK_full {Δ : ℤ} {slL : ℝ} (hΔ : 0 ≤ Δ) (hL : 0 ≤ slL) : FlankBinOK Δ 0 Δ slL :=
  ⟨le_refl _, hΔ, le_refl _, zero_ddeg_le_alloc hΔ hL, min_le_left _ _⟩

/-- Sound edge credit after the asymmetric deduction: the edge `(u, v)` loses `rhoR u = Δ u - bLo u`
on its left end and `rhoL v = bHi v` on its right end. -/
def flankBinEdge (w_e_orig Δ bLo bHi : ℤ → ℤ) : ℤ → ℤ → ℤ := fun u v =>
  min 0 (w_e_orig u + (Δ u - bLo u) + bHi v)

/-- **Master cyclic flank-bin theorem (`cyclic_flankBin_edge_credit_sum_ge_3600`):** base data
`(W_lo, w_e_orig, slL₀, slR₀)` with disjoint-support flank slacks, per-interval `hiT` excesses
`Δ r ≥ 0` and per-interval flank bins `(bLo r, bHi r)`. With
`W_hi r := W_lo r - Δ r` and
`w_e_sound r := min 0 (w_e_orig r + (Δ r - bLo r) + bHi (cycNext r))`
the turn sum is bounded and the Gauss–Bonnet sum `3600 ≤ ∑ (W_hi + w_e_sound)` holds. Every
interval pays its budget `Δ r` ONCE, split as `rhoR r + rhoL r = Δ r + (bHi r - bLo r)`. -/
theorem cyclic_flankBin_edge_credit_sum_ge_3600 {M : MinimalCounterexample19_72}
    (C : OuterBoundary M.X)
    (W_lo w_e_orig Δ bLo bHi : Fin (numIntervals C) → ℤ)
    (slL₀ slR₀ : Fin (numIntervals C) → ℝ)
    (hL0 : ∀ r, 0 ≤ slL₀ r) (hR0 : ∀ r, 0 ≤ slR₀ r) (hΔ : ∀ r, 0 ≤ Δ r)
    (hint0 : ∀ r, intervalTurn C r + slL₀ r + slR₀ r ≤ (W_lo r : ℝ) * ddeg)
    (hhiT : ∀ r, intervalTurn C r ≤ ((W_lo r - Δ r : ℤ) : ℝ) * ddeg)
    (hbin : ∀ r, FlankBinOK (Δ r) (bLo r) (bHi r) (slL₀ r))
    (hedge0 : ∀ r, -(w_e_orig r : ℝ) * ddeg ≤ slR₀ r + slL₀ (cycNext (numIntervals_pos C) r)) :
    (∑ r : Fin (numIntervals C), intervalTurn C r ≤
      ∑ r : Fin (numIntervals C),
        (((W_lo r - Δ r) + min 0 (w_e_orig r + (Δ r - bLo r) +
          bHi (cycNext (numIntervals_pos C) r)) : ℤ) : ℝ) * ddeg) ∧
    (3600 ≤ ∑ r : Fin (numIntervals C),
      ((W_lo r - Δ r) + min 0 (w_e_orig r + (Δ r - bLo r) +
        bHi (cycNext (numIntervals_pos C) r)))) := by
  have hded : ∀ r, 0 ≤ max 0 (slL₀ r - (bHi r : ℝ) * ddeg) ∧
      0 ≤ max 0 (slR₀ r - ((Δ r - bLo r : ℤ) : ℝ) * ddeg) ∧
      intervalTurn C r + max 0 (slL₀ r - (bHi r : ℝ) * ddeg) +
        max 0 (slR₀ r - ((Δ r - bLo r : ℤ) : ℝ) * ddeg) ≤ ((W_lo r - Δ r : ℤ) : ℝ) * ddeg ∧
      slL₀ r - (bHi r : ℝ) * ddeg ≤ max 0 (slL₀ r - (bHi r : ℝ) * ddeg) ∧
      slR₀ r - ((Δ r - bLo r : ℤ) : ℝ) * ddeg ≤
        max 0 (slR₀ r - ((Δ r - bLo r : ℤ) : ℝ) * ddeg) := fun r => by
    obtain ⟨b1, b2, b3, b4, b5⟩ := hbin r
    obtain ⟨d1, d2, d3, d4, d5, -⟩ :=
      taut_hiT_flankBin_deduct (hL0 r) (hR0 r) (hΔ r) b1 b2 b3 (hint0 r) (hhiT r) ⟨b4, b5⟩
    exact ⟨d1, d2, d3, d4, d5⟩
  apply cyclic_edge_credit_sum_ge_3600 C (fun r => W_lo r - Δ r)
    (fun r => min 0 (w_e_orig r + (Δ r - bLo r) + bHi (cycNext (numIntervals_pos C) r)))
    (fun r => max 0 (slL₀ r - (bHi r : ℝ) * ddeg))
    (fun r => max 0 (slR₀ r - ((Δ r - bLo r : ℤ) : ℝ) * ddeg))
  · intro r
    exact (hded r).2.2.1
  · intro r
    set r' := cycNext (numIntervals_pos C) r
    have h1 := hded r
    have h2 := hded r'
    rcases le_total 0 (w_e_orig r + (Δ r - bLo r) + bHi r') with hge | hle
    · rw [min_eq_left hge]
      simp only [Int.cast_zero, neg_zero, zero_mul]
      linarith [h1.2.1, h2.1]
    · rw [min_eq_right hle]
      have hcast : -((w_e_orig r + (Δ r - bLo r) + bHi r' : ℤ) : ℝ) * ddeg =
          -(w_e_orig r : ℝ) * ddeg - ((Δ r - bLo r : ℤ) : ℝ) * ddeg - (bHi r' : ℝ) * ddeg := by
        push_cast; ring
      rw [hcast]
      have he := hedge0 r
      linarith [h1.2.2.2.2, h2.2.2.2.1]

/-- An edge with no base credit keeps none: `w_e_orig = 0` gives `w_e_sound = 0`. -/
theorem flankBin_edge_zero {Δ bLo bHi' : ℤ} (h1 : bLo ≤ Δ) (h2 : 0 ≤ bHi') :
    min 0 ((0 : ℤ) + (Δ - bLo) + bHi') = 0 := by omega

/-- A negative base credit is never made more negative: `w_e_orig ≤ w_e_sound ≤ 0`. -/
theorem flankBin_edge_bounds {w Δ bLo bHi' : ℤ} (hw : w ≤ 0) (h1 : bLo ≤ Δ) (h2 : 0 ≤ bHi') :
    w ≤ min 0 (w + (Δ - bLo) + bHi') ∧ min 0 (w + (Δ - bLo) + bHi') ≤ 0 := by omega

/-- The asymmetric deduction is never worse than the symmetric one of
`OuterStripClass.cyclic_hiT_deduct_edge_credit_sum_ge_3600` (`rhoR u ≤ Δ u`, `rhoL v ≤ Δ v`). -/
theorem flankBin_edge_le_symmetric {w Δu Δv bLo bHi' : ℤ} (h0 : 0 ≤ bLo) (h2 : bHi' ≤ Δv) :
    min 0 (w + (Δu - bLo) + bHi') ≤ min 0 (w + Δu + Δv) := by omega

/-- **`OuterAssignment` from flank-bin deducted credits (`mkOuterAssignment_of_flankBins`):**
`W_node (I r) = W_lo r - Δ r` and
`w_e r = min 0 (w_e_orig r + (Δ r - bLo r) + bHi (cycNext r))`. -/
noncomputable def mkOuterAssignment_of_flankBins {M : MinimalCounterexample19_72}
    (C : OuterBoundary M.X)
    (I emSeq : Fin (numIntervals C) → Nat)
    (rightAnc leftAnc : Nat → Nat)
    (W_node : Nat → ℤ)
    (W_lo w_e_orig Δ bLo bHi : Fin (numIntervals C) → ℤ)
    (slL₀ slR₀ : Fin (numIntervals C) → ℝ)
    (hI_lt : ∀ r, I r < 1023)
    (hE_lt : ∀ r, emSeq r < 4)
    (hR_lt : ∀ n, rightAnc n < 4)
    (hW_lo : ∀ r, -900 ≤ W_node (I r))
    (hW_hi : ∀ r, W_node (I r) ≤ 600)
    (hW_eq : ∀ r, W_node (I r) = W_lo r - Δ r)
    (hL0 : ∀ r, 0 ≤ slL₀ r)
    (hR0 : ∀ r, 0 ≤ slR₀ r)
    (hΔ : ∀ r, 0 ≤ Δ r)
    (hint0 : ∀ r, intervalTurn C r + slL₀ r + slR₀ r ≤ (W_lo r : ℝ) * ddeg)
    (hhiT : ∀ r, intervalTurn C r ≤ ((W_lo r - Δ r : ℤ) : ℝ) * ddeg)
    (hbin : ∀ r, FlankBinOK (Δ r) (bLo r) (bHi r) (slL₀ r))
    (hedge0 : ∀ r, -(w_e_orig r : ℝ) * ddeg ≤ slR₀ r + slL₀ (cycNext (numIntervals_pos C) r)) :
    OuterAssignment M C where
  I := I
  emSeq := emSeq
  rightAnc := rightAnc
  leftAnc := leftAnc
  W_node := W_node
  w_e := fun r => min 0 (w_e_orig r + (Δ r - bLo r) + bHi (cycNext (numIntervals_pos C) r))
  hI_lt := hI_lt
  hE_lt := hE_lt
  hR_lt := hR_lt
  hW_lo := hW_lo
  hW_hi := hW_hi
  hwe_le := fun _ => min_le_left _ _
  hturn_sum := by
    have hsum := (cyclic_flankBin_edge_credit_sum_ge_3600 C W_lo w_e_orig Δ bLo bHi slL₀ slR₀
      hL0 hR0 hΔ hint0 hhiT hbin hedge0).1
    have heq : (∑ r : Fin (numIntervals C),
        ((W_node (I r) + min 0 (w_e_orig r + (Δ r - bLo r) +
          bHi (cycNext (numIntervals_pos C) r)) : ℤ) : ℝ) * ddeg) =
      ∑ r : Fin (numIntervals C),
        (((W_lo r - Δ r) + min 0 (w_e_orig r + (Δ r - bLo r) +
          bHi (cycNext (numIntervals_pos C) r)) : ℤ) : ℝ) * ddeg := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hW_eq r]
    rw [heq]
    exact hsum

/-- **Existential form (`exists_outerAssignment_of_flankBins`):** given per-interval bin covers
`bins r` of `[0, Δ r]`, there are bins `(bLo r, bHi r) ∈ bins r` and an `OuterAssignment` with the
given nodes whose edge credits are the flank-bin deducted ones. -/
theorem exists_outerAssignment_of_flankBins {M : MinimalCounterexample19_72}
    (C : OuterBoundary M.X)
    (I emSeq : Fin (numIntervals C) → Nat)
    (rightAnc leftAnc : Nat → Nat)
    (W_node : Nat → ℤ)
    (W_lo w_e_orig Δ : Fin (numIntervals C) → ℤ)
    (bins : Fin (numIntervals C) → List (ℤ × ℤ))
    (slL₀ slR₀ : Fin (numIntervals C) → ℝ)
    (hI_lt : ∀ r, I r < 1023)
    (hE_lt : ∀ r, emSeq r < 4)
    (hR_lt : ∀ n, rightAnc n < 4)
    (hW_lo : ∀ r, -900 ≤ W_node (I r))
    (hW_hi : ∀ r, W_node (I r) ≤ 600)
    (hW_eq : ∀ r, W_node (I r) = W_lo r - Δ r)
    (hL0 : ∀ r, 0 ≤ slL₀ r)
    (hR0 : ∀ r, 0 ≤ slR₀ r)
    (hΔ : ∀ r, 0 ≤ Δ r)
    (hcov : ∀ r, RealBinsCover (Δ r) (bins r))
    (hint0 : ∀ r, intervalTurn C r + slL₀ r + slR₀ r ≤ (W_lo r : ℝ) * ddeg)
    (hhiT : ∀ r, intervalTurn C r ≤ ((W_lo r - Δ r : ℤ) : ℝ) * ddeg)
    (hedge0 : ∀ r, -(w_e_orig r : ℝ) * ddeg ≤ slR₀ r + slL₀ (cycNext (numIntervals_pos C) r)) :
    ∃ (bLo bHi : Fin (numIntervals C) → ℤ) (A : OuterAssignment M C),
      (∀ r, (bLo r, bHi r) ∈ bins r) ∧
      (∀ r, FlankBinOK (Δ r) (bLo r) (bHi r) (slL₀ r)) ∧
      A.I = I ∧ A.emSeq = emSeq ∧ A.rightAnc = rightAnc ∧ A.leftAnc = leftAnc ∧
      A.W_node = W_node ∧
      ∀ r, A.w_e r =
        min 0 (w_e_orig r + (Δ r - bLo r) + bHi (cycNext (numIntervals_pos C) r)) := by
  have hex : ∀ r, ∃ p : ℤ × ℤ, p ∈ bins r ∧ FlankBinOK (Δ r) p.1 p.2 (slL₀ r) := fun r => by
    obtain ⟨p, hp, v1, v2, v3, h1, h2⟩ := flankBin_exists_mem (hcov r) (hΔ r) (hL0 r)
    exact ⟨p, hp, v1, v2, v3, h1, h2⟩
  choose p hp hok using hex
  exact ⟨fun r => (p r).1, fun r => (p r).2,
    mkOuterAssignment_of_flankBins C I emSeq rightAnc leftAnc W_node W_lo w_e_orig Δ
      (fun r => (p r).1) (fun r => (p r).2) slL₀ slR₀ hI_lt hE_lt hR_lt hW_lo hW_hi hW_eq
      hL0 hR0 hΔ hint0 hhiT hok hedge0,
    hp, hok, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

/-! ## Part 2: Zone Certificates and the v6 Class Table -/

section Classes

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X} {r : Fin (numIntervals C)}

/-! ### 2.1 Zone certificates -/

/-- `ZoneCert C r W slL slR`: the node inequality of interval `r` at weight `W` (tenth-degrees)
with non-negative exposed flank slacks, i.e. exactly the per-interval hypothesis `hint` of
`OuterTurnBridge.cyclic_edge_credit_sum_ge_3600` together with `0 ≤ slL`, `0 ≤ slR`. -/
structure ZoneCert (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (W : ℤ) (slL slR : ℝ) :
    Prop where
  hL0 : 0 ≤ slL
  hR0 : 0 ≤ slR
  hzone : intervalTurn C r + slL + slR ≤ (W : ℝ) * ddeg

namespace ZoneCert

variable {W : ℤ} {slL slR : ℝ}

/-- The node weight alone bounds the turn. -/
theorem turn_le (h : ZoneCert C r W slL slR) : intervalTurn C r ≤ (W : ℝ) * ddeg := by
  linarith [h.hL0, h.hR0, h.hzone]

/-- Dual `T_eff` lower bound of a certificate. -/
theorem intTEff_ge (h : ZoneCert C r W slL slR) : ((600 - W : ℤ) : ℝ) * ddeg ≤ intTEff C r :=
  intTEff_ge_of_turn_le C r W h.turn_le

/-- Weights can be relaxed upwards. -/
theorem mono (h : ZoneCert C r W slL slR) {W' : ℤ} (hW : W ≤ W') : ZoneCert C r W' slL slR := by
  have h1 : (W : ℝ) * ddeg ≤ (W' : ℝ) * ddeg :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hW) (le_of_lt ddeg_pos)
  exact ⟨h.hL0, h.hR0, le_trans h.hzone h1⟩

/-- Slacks can be shrunk. -/
theorem weaken (h : ZoneCert C r W slL slR) {sL' sR' : ℝ} (hL0 : 0 ≤ sL') (hL : sL' ≤ slL)
    (hR0 : 0 ≤ sR') (hR : sR' ≤ slR) : ZoneCert C r W sL' sR' :=
  ⟨hL0, hR0, by linarith [h.hzone]⟩

/-- Forget both slacks. -/
theorem drop (h : ZoneCert C r W slL slR) : ZoneCert C r W 0 0 :=
  h.weaken (le_refl 0) h.hL0 (le_refl 0) h.hR0

/-- A bare turn bound is a certificate with zero slacks. -/
theorem of_turn_le (h : intervalTurn C r ≤ (W : ℝ) * ddeg) : ZoneCert C r W 0 0 :=
  ⟨le_refl 0, le_refl 0, by linarith⟩

/-- Tautological band certificate: `a * ddeg ≤ intTEff C r` gives weight `600 - a`. -/
theorem of_intTEff_ge (a : ℤ) (hW : 600 - a ≤ W) (h : (a : ℝ) * ddeg ≤ intTEff C r) :
    ZoneCert C r W 0 0 :=
  (of_turn_le (turn_le_of_intTEff_ge C r a h)).mono hW

/-- The structural base weight of a family. -/
theorem of_family {tag : FamilyTag} (h : IntervalNodeFamily C r tag) :
    ZoneCert C r tag.baseW 0 0 :=
  of_turn_le h.turn_le

/-- Integer tenth-degree slacks. -/
theorem of_int_slacks {sL sR : ℤ} (hL : 0 ≤ sL) (hR : 0 ≤ sR)
    (h : intervalTurn C r + (sL : ℝ) * ddeg + (sR : ℝ) * ddeg ≤ (W : ℝ) * ddeg) :
    ZoneCert C r W ((sL : ℝ) * ddeg) ((sR : ℝ) * ddeg) :=
  ⟨mul_nonneg (by exact_mod_cast hL) (le_of_lt ddeg_pos),
    mul_nonneg (by exact_mod_cast hR) (le_of_lt ddeg_pos), h⟩

/-- **`ConcCredit` bridge:** three pairwise-disjoint concavity credits on ANY structural family;
the flank credits become the slacks and the interior credit pays the weight. -/
theorem of_credits {tag : FamilyTag} (hfam : IntervalNodeFamily C r tag)
    {SL SM SR : Finset (Fin (intLen C r - 1))} {cL cM cR : ℝ}
    (hL : ConcCredit C r SL cL) (hM : ConcCredit C r SM cM) (hR : ConcCredit C r SR cR)
    (hLM : Disjoint SL SM) (hLR : Disjoint SL SR) (hMR : Disjoint SM SR)
    (hL0 : 0 ≤ cL) (hR0 : 0 ≤ cR) (hW : (tag.baseW : ℝ) * ddeg - cM ≤ (W : ℝ) * ddeg) :
    ZoneCert C r W cL cR :=
  ⟨hL0, hR0, zone_le_of_credits hfam hL hM hR hLM hLR hMR hW⟩

/-- **`FlankKind` bridge:** three realized flank kinds at ordered positions. -/
theorem of_flankKinds {tag : FamilyTag} (hfam : IntervalNodeFamily C r tag)
    {kL kM kR : FlankKind} {mL mM mR : ℕ}
    (hL : FlankAt C r kL mL) (hM : FlankAt C r kM mM) (hR : FlankAt C r kR mR)
    (hLM : mL + kL.len ≤ mM) (hMR : mM + kM.len ≤ mR) (hRle : mR + kR.len ≤ intLen C r - 1)
    (hW : tag.baseW - kM.credit ≤ W) :
    ZoneCert C r W ((kL.credit : ℝ) * ddeg) ((kR.credit : ℝ) * ddeg) :=
  of_int_slacks kL.credit_nonneg kR.credit_nonneg
    (family_zone_le hfam hL hM hR hLM hMR hRle hW)

/-- Reserve `x` tenth-degrees of the LEFT slack for the node weight (zero double counting: the
reserved part is removed from the exposed slack). -/
theorem reserveL (h : ZoneCert C r W slL slR) {x : ℤ} (hx : (x : ℝ) * ddeg ≤ slL) :
    ZoneCert C r (W - x) (slL - (x : ℝ) * ddeg) slR := by
  have e : ((W - x : ℤ) : ℝ) * ddeg = (W : ℝ) * ddeg - (x : ℝ) * ddeg := by push_cast; ring
  exact ⟨by linarith, h.hR0, by rw [e]; linarith [h.hzone]⟩

/-- Reserve `x` tenth-degrees of the RIGHT slack for the node weight. -/
theorem reserveR (h : ZoneCert C r W slL slR) {x : ℤ} (hx : (x : ℝ) * ddeg ≤ slR) :
    ZoneCert C r (W - x) slL (slR - (x : ℝ) * ddeg) := by
  have e : ((W - x : ℤ) : ℝ) * ddeg = (W : ℝ) * ddeg - (x : ℝ) * ddeg := by push_cast; ring
  exact ⟨h.hL0, by linarith, by rw [e]; linarith [h.hzone]⟩

/-- **Round-20 flank-bin deduction of a certificate:** for ANY bin cover of `[0, Δ]` and the
tautological split `(600 - W + Δ) * ddeg ≤ intTEff C r`, some bin `p` of the cover contains the
left allocation and the deducted certificate holds at weight `W - Δ` with slacks
`max 0 (slL - p.2 * ddeg)` and `max 0 (slR - (Δ - p.1) * ddeg)`. -/
theorem flankBin (h : ZoneCert C r W slL slR) {Δ : ℤ} {L : List (ℤ × ℤ)}
    (hcov : RealBinsCover Δ L) (hΔ : 0 ≤ Δ)
    (hhi : ((600 - W + Δ : ℤ) : ℝ) * ddeg ≤ intTEff C r) :
    ∃ p ∈ L, FlankBinOK Δ p.1 p.2 slL ∧
      ZoneCert C r (W - Δ) (max 0 (slL - (p.2 : ℝ) * ddeg))
        (max 0 (slR - ((Δ - p.1 : ℤ) : ℝ) * ddeg)) := by
  have hT : intervalTurn C r ≤ ((W - Δ : ℤ) : ℝ) * ddeg := by
    have h0 := turn_le_of_intTEff_ge C r (600 - W + Δ) hhi
    rwa [show (600 : ℤ) - (600 - W + Δ) = W - Δ by ring] at h0
  obtain ⟨p, hp, h1, h2, h3, h4, h5, h6⟩ :=
    exists_flankBin_deduct hcov h.hL0 h.hR0 hΔ h.hzone hT
  exact ⟨p, hp, ⟨h1, h2, h3, h4, h5⟩, ⟨le_max_left _ _, le_max_left _ _, h6⟩⟩

end ZoneCert

/-! ### 2.2 The class table -/

/-- Face seen at an end of an interval (`none` is the Python `def` face). -/
inductive Face
  | none
  | tri4
  | m1
  deriving DecidableEq, Repr

/-- Sub-class of an `h = 3` single-defect corner node (`*_h3_{R,L}r0`, `*_h3_{R,L}12tau`,
`*_h3_{R,L}free`, `*_h3_set`). -/
inductive H3Sub
  | r0
  | tau12
  | free
  | set
  deriving DecidableEq, Repr

namespace H3Sub

/-- Node weight of the `h = 3` sub-class. -/
def W : H3Sub → ℤ
  | r0 => -300
  | tau12 => -323
  | free => -323
  | set => -300

/-- Canonical interior configuration of the `h = 3` sub-class. -/
def mid : H3Sub → FlankKind
  | r0 => .chord300
  | tau12 => .none
  | free => .freePair
  | set => .chord300

end H3Sub

/-- **The v6 node classes.** Boolean parameters: `lf rf` free-flank flags, `x` the `1x`
(`true`, chord interior) versus `bf` (`false`, free-pair interior) de-pooling of Round 15,
`l1 r1` selectable `1τ` flank, `nt` non-triangular (`Ant` / `mnte`) versus degree-5
(`A5` / `m5e`) corner, `t0 tL` end-edge flags. -/
inductive V6Class
  | tri1
  | h0 (lf rf : Bool)
  | h1_r0
  | h1_mid (x : Bool)
  | h1_L_1tau
  | h1_R_1tau
  | h1_L_02tau (x : Bool)
  | h1_R_02tau (x : Bool)
  | h1_LR (x : Bool)
  | ch2A_r01
  | ch2A_ov1x (lf rf : Bool)
  | ch2A_mid_d2b
  | ch2A_L_d2b (l1 : Bool)
  | ch2A_R_d2b (r1 : Bool)
  | ch2A_LR_d2b (l1 r1 : Bool)
  | ch2B (lf rf : Bool)
  | m5i (lf rf : Bool)
  | m5iTT_m2
  | mnti_lo (lf rf : Bool)
  | mnti_hi (lf rf : Bool)
  | A5 (rf : Bool)
  | Ant (rf : Bool)
  | m5e (lf : Bool)
  | mnte (lf : Bool)
  | h3_R (nt : Bool) (s : H3Sub)
  | h3_L (nt : Bool) (s : H3Sub)
  | sd2_E5_5
  | sd2_Ent_5
  | sd2_E5_nt
  | E4 (t0 tL : Bool)
  | M1_lo
  | M1_hi
  | M1_h3
  | S4_m1
  | S3_hi (t0 tL : Bool)
  | S4_hi (t0 tL : Bool)
  | BIG_CW
  deriving DecidableEq, Repr

namespace V6Class

/-- Node weight `W` (tenth-degrees). -/
def W : V6Class → ℤ
  | tri1 => 600
  | h0 _ _ => 600
  | h1_r0 => 300
  | h1_mid x => bif x then 300 else 277
  | h1_L_1tau => 265
  | h1_R_1tau => 265
  | h1_L_02tau x => bif x then 300 else 277
  | h1_R_02tau x => bif x then 300 else 277
  | h1_LR x => bif x then 300 else 277
  | ch2A_r01 => 0
  | ch2A_ov1x _ _ => 0
  | ch2A_mid_d2b => -71
  | ch2A_L_d2b _ => -71
  | ch2A_R_d2b _ => -71
  | ch2A_LR_d2b _ _ => -71
  | ch2B _ _ => 0
  | m5i _ _ => 0
  | m5iTT_m2 => 0
  | mnti_lo _ _ => 0
  | mnti_hi _ _ => -259
  | A5 _ => 0
  | Ant _ => 0
  | m5e _ => 0
  | mnte _ => 0
  | h3_R _ s => s.W
  | h3_L _ s => s.W
  | sd2_E5_5 => 0
  | sd2_Ent_5 => 0
  | sd2_E5_nt => 0
  | E4 _ _ => -600
  | M1_lo => 0
  | M1_hi => -170
  | M1_h3 => -300
  | S4_m1 => -600
  | S3_hi _ _ => -300
  | S4_hi _ _ => -600
  | BIG_CW => -900

/-- Free left flank flag (`L_free`). -/
def Lfree : V6Class → Bool
  | h0 lf _ => lf
  | h1_mid _ => true
  | h1_R_1tau => true
  | h1_R_02tau _ => true
  | ch2A_ov1x lf _ => lf
  | ch2A_mid_d2b => true
  | ch2A_R_d2b _ => true
  | ch2B lf _ => lf
  | m5i lf _ => lf
  | m5iTT_m2 => true
  | mnti_lo lf _ => lf
  | mnti_hi lf _ => lf
  | m5e lf => lf
  | mnte lf => lf
  | h3_L _ .free => true
  | _ => false

/-- Free right flank flag (`R_free`). -/
def Rfree : V6Class → Bool
  | h0 _ rf => rf
  | h1_mid _ => true
  | h1_L_1tau => true
  | h1_L_02tau _ => true
  | ch2A_ov1x _ rf => rf
  | ch2A_mid_d2b => true
  | ch2A_L_d2b _ => true
  | ch2B _ rf => rf
  | m5i _ rf => rf
  | m5iTT_m2 => true
  | mnti_lo _ rf => rf
  | mnti_hi _ rf => rf
  | A5 rf => rf
  | Ant rf => rf
  | h3_R _ .free => true
  | _ => false

/-- Selectable left flank cost (`-l1tau_cost`, resp. `-l2tau_tri_cost` on `h = 3`), `0` if none. -/
def lCost : V6Class → ℤ
  | h1_L_1tau => 265
  | ch2A_L_d2b true => 264
  | ch2A_LR_d2b true _ => 264
  | h3_L _ .tau12 => 277
  | _ => 0

/-- Selectable right flank cost (`-r1tau_cost`, resp. `-r2tau_tri_cost` on `h = 3`). -/
def rCost : V6Class → ℤ
  | h1_R_1tau => 265
  | ch2A_R_d2b true => 264
  | ch2A_LR_d2b _ true => 264
  | h3_R _ .tau12 => 277
  | _ => 0

/-- Certified left slack (tenth-degrees) exposed to the left edge. -/
def slackL (c : V6Class) : ℤ := bif c.Lfree then 335 else c.lCost

/-- Certified right slack (tenth-degrees) exposed to the right edge. -/
def slackR (c : V6Class) : ℤ := bif c.Rfree then 335 else c.rCost

/-- `M1` edge cost against a side kind (`m1_brk_cost`, `m1_1tau_cost`). -/
def m1Cost (c : V6Class) (k : M1Side) : ℤ :=
  match c with
  | M1_lo => k.creditLo
  | M1_hi => k.creditHi
  | _ => 0

/-- Left face. -/
def leftFace : V6Class → Face
  | A5 _ => Face.none
  | Ant _ => Face.none
  | h3_R _ _ => Face.none
  | sd2_E5_5 => Face.none
  | sd2_Ent_5 => Face.none
  | E4 _ _ => Face.none
  | S3_hi _ _ => Face.none
  | S4_hi _ _ => Face.none
  | BIG_CW => Face.none
  | M1_lo => Face.m1
  | M1_hi => Face.m1
  | M1_h3 => Face.m1
  | S4_m1 => Face.m1
  | _ => Face.tri4

/-- Right face. -/
def rightFace : V6Class → Face
  | m5e _ => Face.none
  | mnte _ => Face.none
  | h3_L _ _ => Face.none
  | sd2_E5_5 => Face.none
  | sd2_E5_nt => Face.none
  | E4 _ _ => Face.none
  | S3_hi _ _ => Face.none
  | S4_hi _ _ => Face.none
  | BIG_CW => Face.none
  | M1_lo => Face.m1
  | M1_hi => Face.m1
  | M1_h3 => Face.m1
  | S4_m1 => Face.m1
  | _ => Face.tri4

/-- Structural family of the class (`none` for the pure `T_eff`-band classes). -/
def family : V6Class → Option FamilyTag
  | tri1 => some FamilyTag.triD1
  | h0 _ _ | h1_r0 | h1_mid _ | h1_L_1tau | h1_R_1tau | h1_L_02tau _ | h1_R_02tau _ | h1_LR _
  | ch2A_r01 | ch2A_ov1x _ _ | ch2A_mid_d2b | ch2A_L_d2b _ | ch2A_R_d2b _ | ch2A_LR_d2b _ _
  | ch2B _ _ => some FamilyTag.cleanStrip
  | m5i _ _ | m5iTT_m2 => some FamilyTag.m5i
  | mnti_lo _ _ | mnti_hi _ _ => some FamilyTag.mnti
  | A5 _ => some FamilyTag.A5
  | Ant _ => some FamilyTag.Ant
  | m5e _ => some FamilyTag.m5e
  | mnte _ => some FamilyTag.mnte
  | h3_R nt _ => some (bif nt then FamilyTag.Ant else FamilyTag.A5)
  | h3_L nt _ => some (bif nt then FamilyTag.mnte else FamilyTag.m5e)
  | sd2_E5_5 => some FamilyTag.E5_5
  | sd2_Ent_5 => some FamilyTag.Ent_5
  | sd2_E5_nt => some FamilyTag.E5_nt
  | E4 _ _ => some FamilyTag.doubleDefect
  | M1_lo | M1_hi | M1_h3 | S4_m1 => some FamilyTag.m1Edge
  | S3_hi _ _ | S4_hi _ _ | BIG_CW => none

/-- Boundary flags `(isM1, t0, tL)` pinned by the class (`none`: not pinned). -/
def endFlags : V6Class → Option (Bool × Bool × Bool)
  | E4 a b => some (false, a, b)
  | S3_hi a b => some (false, a, b)
  | S4_hi a b => some (false, a, b)
  | BIG_CW => none
  | c => c.family.bind FamilyTag.flags

/-- Family of the canonical realization (`none`: the class has its own bridge in Part 3). -/
def canonTag : V6Class → Option FamilyTag
  | mnti_hi _ _ => none
  | M1_hi => none
  | M1_h3 => none
  | S4_m1 => none
  | c => c.family

/-- Canonical left flank kind: a free pair on a free flank, a `1τ` on a selectable flank. -/
def kL (c : V6Class) : FlankKind :=
  bif c.Lfree then FlankKind.freePair
  else if c.lCost = 0 then FlankKind.none else FlankKind.oneTau

/-- Canonical right flank kind. -/
def kR (c : V6Class) : FlankKind :=
  bif c.Rfree then FlankKind.freePair
  else if c.rCost = 0 then FlankKind.none else FlankKind.oneTau

/-- Canonical interior kind. -/
def kM : V6Class → FlankKind
  | h1_r0 => .chord300
  | h1_mid x => bif x then .chord300 else .freePair
  | h1_L_02tau x => bif x then .chord300 else .freePair
  | h1_R_02tau x => bif x then .chord300 else .freePair
  | h1_LR x => bif x then .chord300 else .freePair
  | ch2A_r01 => .chord600
  | ch2A_ov1x _ _ => .oneTau
  | ch2A_mid_d2b => .twoFree 0
  | ch2A_L_d2b l1 => bif l1 then .freePair else .twoFree 0
  | ch2A_R_d2b r1 => bif r1 then .freePair else .twoFree 0
  | ch2A_LR_d2b l1 r1 =>
    bif l1 && r1 then .none else bif l1 || r1 then .freePair else .twoFree 0
  | ch2B _ _ => .col3
  | h3_R _ s => s.mid
  | h3_L _ s => s.mid
  | _ => .none

/-- The Python row `(W_node, L_free, R_free, -l_cost, -r_cost)` of the class. -/
def row (c : V6Class) : ℤ × Bool × Bool × ℤ × ℤ := (c.W, c.Lfree, c.Rfree, c.lCost, c.rCost)

/-- Slacks are non-negative. -/
theorem slack_nonneg : ∀ c : V6Class, 0 ≤ c.slackL ∧ 0 ≤ c.slackR := by
  intro c; cases c <;> (repeat' (rename_i b; cases b)) <;> decide

/-- A free flank exposes `335` tenth-degrees. -/
theorem free_slack : ∀ c : V6Class,
    (c.Lfree = true → c.slackL = 335) ∧ (c.Rfree = true → c.slackR = 335) := by
  intro c; cases c <;> (repeat' (rename_i b; cases b)) <;> decide

/-- Every weight is in the `OuterAssignment` range `[-900, 600]`. -/
theorem W_bounds : ∀ c : V6Class, -900 ≤ c.W ∧ c.W ≤ 600 := by
  intro c; cases c <;> (repeat' (rename_i b; cases b)) <;> decide

/-- **Canonical numeric table check:** on the canonical family, the base weight minus the interior
credit minus the reserved (non-exposed) parts of both flank credits is at most the class weight. -/
theorem canon_ok : ∀ c : V6Class, ∀ tag ∈ c.canonTag,
    tag.baseW - c.kM.credit - (c.kL.credit - c.slackL) - (c.kR.credit - c.slackR) ≤ c.W := by
  intro c; cases c <;> (repeat' (rename_i b; cases b)) <;> decide

/-- The class flags are the family flags whenever the family pins them. -/
theorem flags_compat : ∀ c : V6Class, ∀ tag ∈ c.family, ∀ f ∈ tag.flags,
    c.endFlags = some f := by
  intro c; cases c <;> (repeat' (rename_i b; cases b)) <;> decide

/-- The class faces agree with the family anchor table. -/
theorem face_compat : ∀ c : V6Class, ∀ tag ∈ c.family,
    (c.leftFace = Face.tri4 → familyLeftAnc4 tag = some true) ∧
    (c.rightFace = Face.tri4 → familyRightAnc4 tag = some true) ∧
    (c.leftFace = Face.m1 → tag = FamilyTag.m1Edge) ∧
    (c.rightFace = Face.m1 → tag = FamilyTag.m1Edge) := by
  intro c; cases c <;> (repeat' (rename_i b; cases b)) <;> decide

/-- Band classes have no pinned face. -/
theorem face_none_of_family_none : ∀ c : V6Class, c.family = none →
    c.leftFace = Face.none ∧ c.rightFace = Face.none := by
  intro c; cases c <;> (repeat' (rename_i b; cases b)) <;> decide

/-- The `M1` edge-cost table (`m1_brk_cost`, `m1_1tau_cost`). -/
theorem m1Cost_table :
    M1_lo.m1Cost .none = 0 ∧ M1_lo.m1Cost .free = 290 ∧ M1_lo.m1Cost .oneTau = 210 ∧
    M1_hi.m1Cost .none = 0 ∧ M1_hi.m1Cost .free = 140 ∧ M1_hi.m1Cost .oneTau = 60 ∧
    M1_h3.m1Cost .free = 0 ∧ M1_h3.m1Cost .oneTau = 0 := by decide

end V6Class

/-! ### 2.3 The Python DP-key predicates -/

/-- The seven classes of `propagate_clean_h1_sweep_v10`. -/
inductive PyH1
  | r0 | mid | L_02tau | L_1tau | R_02tau | R_1tau | LR
  deriving DecidableEq, Repr

namespace PyH1

/-- Verbatim Python class predicate on `(rdef == 1, tL_busy, is_rf, is_l1t, is_r1t)`. -/
def pred : PyH1 → Bool → Bool → Bool → Bool → Bool → Bool
  | r0, rdef1, _, _, _, _ => !rdef1
  | mid, rdef1, tL, rf, _, _ => rdef1 && !tL && rf
  | L_02tau, rdef1, tL, rf, l1t, _ => rdef1 && tL && rf && !l1t
  | L_1tau, rdef1, tL, rf, l1t, _ => rdef1 && tL && rf && l1t
  | R_02tau, rdef1, tL, rf, _, r1t => rdef1 && !tL && !rf && !r1t
  | R_1tau, rdef1, tL, rf, _, r1t => rdef1 && !tL && !rf && r1t
  | LR, rdef1, tL, rf, _, _ => rdef1 && tL && !rf

/-- The class of the DP key. -/
def key : Bool → Bool → Bool → Bool → Bool → PyH1
  | false, _, _, _, _ => r0
  | true, false, true, _, _ => mid
  | true, true, true, false, _ => L_02tau
  | true, true, true, true, _ => L_1tau
  | true, false, false, _, false => R_02tau
  | true, false, false, _, true => R_1tau
  | true, true, false, _, _ => LR

/-- The v6 class of a Python class; `x` selects the `1x` (`true`) or `bf` (`false`) interior. -/
def cls : PyH1 → Bool → V6Class
  | r0, _ => .h1_r0
  | mid, x => .h1_mid x
  | L_02tau, x => .h1_L_02tau x
  | L_1tau, _ => .h1_L_1tau
  | R_02tau, x => .h1_R_02tau x
  | R_1tau, _ => .h1_R_1tau
  | LR, x => .h1_LR x

/-- Cached v10 row `(W_node, L_free, R_free, -l1tau_cost, -r1tau_cost)`. -/
def row : PyH1 → ℤ × Bool × Bool × ℤ × ℤ
  | r0 => (300, false, false, 0, 0)
  | mid => (277, true, true, 0, 0)
  | L_02tau => (277, false, true, 0, 0)
  | L_1tau => (265, false, true, 265, 0)
  | R_02tau => (277, true, false, 0, 0)
  | R_1tau => (265, true, false, 0, 265)
  | LR => (277, false, false, 0, 0)

end PyH1

/-- **The seven `h1` predicates partition the DP keys:** a predicate holds iff it is the class of
the key (exhaustive and pairwise disjoint). -/
theorem pyH1_pred_iff : ∀ (k : PyH1) (rdef1 tL rf l1t r1t : Bool),
    k.pred rdef1 tL rf l1t r1t = true ↔ PyH1.key rdef1 tL rf l1t r1t = k := by
  intro k; cases k <;> decide

theorem pyH1_exhaustive (rdef1 tL rf l1t r1t : Bool) :
    ∃ k : PyH1, k.pred rdef1 tL rf l1t r1t = true :=
  ⟨_, (pyH1_pred_iff _ rdef1 tL rf l1t r1t).mpr rfl⟩

theorem pyH1_disjoint {k k' : PyH1} {rdef1 tL rf l1t r1t : Bool}
    (h : k.pred rdef1 tL rf l1t r1t = true) (h' : k'.pred rdef1 tL rf l1t r1t = true) : k = k' :=
  ((pyH1_pred_iff k rdef1 tL rf l1t r1t).mp h).symm.trans
    ((pyH1_pred_iff k' rdef1 tL rf l1t r1t).mp h')

/-- The `bf` variant of every `h1` class is the cached v10 row. -/
theorem pyH1_row_bf : ∀ k : PyH1, (k.cls false).row = k.row := by
  intro k; cases k <;> decide

/-- De-pooling: the `1x` variant keeps flags and costs and has weight in `[row, 300]`. -/
theorem pyH1_row_1x : ∀ k : PyH1, k.row.1 ≤ (k.cls true).W ∧ (k.cls true).W ≤ 300 ∧
    (k.cls true).row.2 = k.row.2 := by
  intro k; cases k <;> decide

/-- On `rdef = 1` keys the free flags are `L_free = ¬ tL_busy`, `R_free = is_rf`. -/
theorem pyH1_free : ∀ tL rf l1t r1t x : Bool,
    ((PyH1.key true tL rf l1t r1t).cls x).Lfree = !tL ∧
    ((PyH1.key true tL rf l1t r1t).cls x).Rfree = rf := by decide

/-- Every `h1` class is canonically a clean strip. -/
theorem pyH1_canonTag : ∀ (k : PyH1) (x : Bool),
    (k.cls x).canonTag = some FamilyTag.cleanStrip := by
  intro k; cases k <;> decide

/-- The fourteen classes of `propagate_ch2A_sweep_v10`. -/
inductive PyCh2A
  | r01 | mid_ov1x | L_ov1x | R_ov1x | LR_ov1x | mid_d2b
  | LR_d2b_FF | LR_d2b_FT | LR_d2b_TF | LR_d2b_TT
  | L_d2b_02tau | L_d2b_1tau | R_d2b_02tau | R_d2b_1tau
  deriving DecidableEq, Repr

namespace PyCh2A

/-- Verbatim Python class predicate on `(rdef == 2, tL_busy, is_rf, ok, ok12, is_r1t)`. -/
def pred : PyCh2A → Bool → Bool → Bool → Bool → Bool → Bool → Bool
  | r01, rdef2, _, _, _, _, _ => !rdef2
  | mid_ov1x, rdef2, tL, rf, ok, _, _ => rdef2 && (tL == false) && ((!rf) == false) && !ok
  | L_ov1x, rdef2, tL, rf, ok, _, _ => rdef2 && (tL == true) && ((!rf) == false) && !ok
  | R_ov1x, rdef2, tL, rf, ok, _, _ => rdef2 && (tL == false) && ((!rf) == true) && !ok
  | LR_ov1x, rdef2, tL, rf, ok, _, _ => rdef2 && (tL == true) && ((!rf) == true) && !ok
  | mid_d2b, rdef2, tL, rf, ok, _, _ => rdef2 && !tL && rf && ok
  | LR_d2b_FF, rdef2, tL, rf, ok, ok12, r1t => rdef2 && tL && !rf && ok && !ok12 && !r1t
  | LR_d2b_FT, rdef2, tL, rf, ok, ok12, r1t => rdef2 && tL && !rf && ok && !ok12 && r1t
  | LR_d2b_TF, rdef2, tL, rf, ok, ok12, r1t => rdef2 && tL && !rf && ok && ok12 && !r1t
  | LR_d2b_TT, rdef2, tL, rf, ok, ok12, r1t => rdef2 && tL && !rf && ok && ok12 && r1t
  | L_d2b_02tau, rdef2, tL, rf, ok, ok12, _ => rdef2 && tL && rf && ok && !ok12
  | L_d2b_1tau, rdef2, tL, rf, ok, ok12, _ => rdef2 && tL && rf && ok && ok12
  | R_d2b_02tau, rdef2, tL, rf, ok, _, r1t => rdef2 && !tL && !rf && ok && !r1t
  | R_d2b_1tau, rdef2, tL, rf, ok, _, r1t => rdef2 && !tL && !rf && ok && r1t

/-- The class of the DP key. -/
def key : Bool → Bool → Bool → Bool → Bool → Bool → PyCh2A
  | false, _, _, _, _, _ => r01
  | true, false, true, false, _, _ => mid_ov1x
  | true, true, true, false, _, _ => L_ov1x
  | true, false, false, false, _, _ => R_ov1x
  | true, true, false, false, _, _ => LR_ov1x
  | true, false, true, true, _, _ => mid_d2b
  | true, true, false, true, false, false => LR_d2b_FF
  | true, true, false, true, false, true => LR_d2b_FT
  | true, true, false, true, true, false => LR_d2b_TF
  | true, true, false, true, true, true => LR_d2b_TT
  | true, true, true, true, false, _ => L_d2b_02tau
  | true, true, true, true, true, _ => L_d2b_1tau
  | true, false, false, true, _, false => R_d2b_02tau
  | true, false, false, true, _, true => R_d2b_1tau

/-- The v6 class of a Python class. -/
def cls : PyCh2A → V6Class
  | r01 => .ch2A_r01
  | mid_ov1x => .ch2A_ov1x true true
  | L_ov1x => .ch2A_ov1x false true
  | R_ov1x => .ch2A_ov1x true false
  | LR_ov1x => .ch2A_ov1x false false
  | mid_d2b => .ch2A_mid_d2b
  | LR_d2b_FF => .ch2A_LR_d2b false false
  | LR_d2b_FT => .ch2A_LR_d2b false true
  | LR_d2b_TF => .ch2A_LR_d2b true false
  | LR_d2b_TT => .ch2A_LR_d2b true true
  | L_d2b_02tau => .ch2A_L_d2b false
  | L_d2b_1tau => .ch2A_L_d2b true
  | R_d2b_02tau => .ch2A_R_d2b false
  | R_d2b_1tau => .ch2A_R_d2b true

/-- Cached v10 row `(W_node, L_free, R_free, -l1tau_cost, -r1tau_cost)`. -/
def row : PyCh2A → ℤ × Bool × Bool × ℤ × ℤ
  | r01 => (0, false, false, 0, 0)
  | mid_ov1x => (0, true, true, 0, 0)
  | L_ov1x => (0, false, true, 0, 0)
  | R_ov1x => (0, true, false, 0, 0)
  | LR_ov1x => (0, false, false, 0, 0)
  | mid_d2b => (-71, true, true, 0, 0)
  | LR_d2b_FF => (-71, false, false, 0, 0)
  | LR_d2b_FT => (-71, false, false, 0, 264)
  | LR_d2b_TF => (-71, false, false, 264, 0)
  | LR_d2b_TT => (-71, false, false, 264, 264)
  | L_d2b_02tau => (-71, false, true, 0, 0)
  | L_d2b_1tau => (-71, false, true, 264, 0)
  | R_d2b_02tau => (-71, true, false, 0, 0)
  | R_d2b_1tau => (-71, true, false, 0, 264)

end PyCh2A

/-- **The fourteen `ch2A` predicates partition the DP keys.** -/
theorem pyCh2A_pred_iff : ∀ (k : PyCh2A) (rdef2 tL rf ok ok12 r1t : Bool),
    k.pred rdef2 tL rf ok ok12 r1t = true ↔ PyCh2A.key rdef2 tL rf ok ok12 r1t = k := by
  intro k; cases k <;> decide

theorem pyCh2A_exhaustive (rdef2 tL rf ok ok12 r1t : Bool) :
    ∃ k : PyCh2A, k.pred rdef2 tL rf ok ok12 r1t = true :=
  ⟨_, (pyCh2A_pred_iff _ rdef2 tL rf ok ok12 r1t).mpr rfl⟩

theorem pyCh2A_disjoint {k k' : PyCh2A} {rdef2 tL rf ok ok12 r1t : Bool}
    (h : k.pred rdef2 tL rf ok ok12 r1t = true) (h' : k'.pred rdef2 tL rf ok ok12 r1t = true) :
    k = k' :=
  ((pyCh2A_pred_iff k rdef2 tL rf ok ok12 r1t).mp h).symm.trans
    ((pyCh2A_pred_iff k' rdef2 tL rf ok ok12 r1t).mp h')

/-- Every `ch2A` class is the cached v10 row. -/
theorem pyCh2A_row : ∀ k : PyCh2A, k.cls.row = k.row := by
  intro k; cases k <;> decide

/-- On `rdef = 2` keys the free flags are `L_free = ¬ tL_busy`, `R_free = is_rf`. -/
theorem pyCh2A_free : ∀ tL rf ok ok12 r1t : Bool,
    (PyCh2A.key true tL rf ok ok12 r1t).cls.Lfree = !tL ∧
    (PyCh2A.key true tL rf ok ok12 r1t).cls.Rfree = rf := by decide

/-- Every `ch2A` class is canonically a clean strip. -/
theorem pyCh2A_canonTag : ∀ k : PyCh2A, k.cls.canonTag = some FamilyTag.cleanStrip := by
  intro k; cases k <;> decide

/-- Python `is_rf = (age >= 2 and st_km1 == "2")`. -/
def pyRf (age : ℕ) (stKm1Two : Bool) : Bool := decide (2 ≤ age) && stKm1Two

/-- Python `is_r1t` of the `ch2A` sweep:
`age == 1 and st_km2 == "2" and st_km1 == "2" and t_km2_ex` (no `no_1x` conjunct). -/
def pyR1tCh2A (age : ℕ) (stKm2Two stKm1Two tKm2Ex : Bool) : Bool :=
  decide (age = 1) && stKm2Two && stKm1Two && tKm2Ex

/-- Python `is_r1t` of the `h1` sweep: the `ch2A` predicate AND `no_1x == 1`. -/
def pyR1tH1 (age : ℕ) (stKm2Two stKm1Two tKm2Ex no1x : Bool) : Bool :=
  pyR1tCh2A age stKm2Two stKm1Two tKm2Ex && no1x

/-- Python `is_l1t = (ok12 == 1 and no_1x == 1)` of the `h1` sweep. -/
def pyL1tH1 (ok12 no1x : Bool) : Bool := ok12 && no1x

/-- The `h1` right-`1τ` predicate is strictly stronger than the `ch2A` one. -/
theorem pyR1tH1_imp_ch2A {age : ℕ} {a b c d : Bool} (h : pyR1tH1 age a b c d = true) :
    pyR1tCh2A age a b c = true := by
  unfold pyR1tH1 at h
  exact (Bool.and_eq_true_iff.mp h).1

/-- A right `1τ` key (`age = 1`) is never right-free (`age ≥ 2`). -/
theorem pyR1tCh2A_not_rf {age : ℕ} {a b c : Bool} (h : pyR1tCh2A age a b c = true) :
    pyRf age b = false := by
  by_cases h1 : age = 1
  · subst h1; revert h; revert a b c; decide
  · simp [pyR1tCh2A, h1] at h

/-- The `m5i` class of the flank lengths `(L4, R4)`: free flags `L4 ≥ 2`, `R4 ≥ 2`; the `TT`
quadrant splits into `m5iTT_m2` (`min = 2`) and `m5iTT_ge3`. -/
def m5iClassOf (L4 R4 : ℕ) : V6Class :=
  if 2 ≤ L4 ∧ 2 ≤ R4 then (if 3 ≤ L4 ∧ 3 ≤ R4 then .m5i true true else .m5iTT_m2)
  else .m5i (decide (2 ≤ L4)) (decide (2 ≤ R4))

theorem m5iClassOf_table (L4 R4 : ℕ) : (m5iClassOf L4 R4).W = 0 ∧
    ((m5iClassOf L4 R4).Lfree = true ↔ 2 ≤ L4) ∧ ((m5iClassOf L4 R4).Rfree = true ↔ 2 ≤ R4) := by
  unfold m5iClassOf
  split_ifs with h1 h2
  · exact ⟨rfl, ⟨fun _ => h1.1, fun _ => rfl⟩, ⟨fun _ => h1.2, fun _ => rfl⟩⟩
  · exact ⟨rfl, ⟨fun _ => h1.1, fun _ => rfl⟩, ⟨fun _ => h1.2, fun _ => rfl⟩⟩
  · exact ⟨rfl, decide_eq_true_iff, decide_eq_true_iff⟩

/-- The `mnti` class: `only_33` (pentagon, `W = -259`) versus `forbid_33` (`W = 0`). -/
def mntiClassOf (only33 lf rf : Bool) : V6Class :=
  bif only33 then .mnti_hi lf rf else .mnti_lo lf rf

theorem mntiClassOf_table : ∀ only33 lf rf : Bool,
    (mntiClassOf only33 lf rf).W = (bif only33 then -259 else 0) ∧
    (mntiClassOf only33 lf rf).Lfree = lf ∧ (mntiClassOf only33 lf rf).Rfree = rf := by decide

/-! ## Part 3: Geometric Bridges -/

/-! ### 3.1 Realizations and the canonical table -/

/-- **Realization bridge:** a structural family, three realized flank kinds at ordered positions,
and the numeric check
`tag.baseW - kM.credit - (kL.credit - sL) - (kR.credit - sR) ≤ W`
(the node keeps the interior credit and the reserved parts `kL.credit - sL`, `kR.credit - sR` of
the flank credits; only `sL`, `sR` are exposed, so no concavity is counted twice) give the zone
certificate `ZoneCert C r W (sL * ddeg) (sR * ddeg)`. -/
theorem zoneCert_of_realization {tag : FamilyTag} (hfam : IntervalNodeFamily C r tag)
    {kL kM kR : FlankKind} {mL mM mR : ℕ}
    (hL : FlankAt C r kL mL) (hM : FlankAt C r kM mM) (hR : FlankAt C r kR mR)
    (hLM : mL + kL.len ≤ mM) (hMR : mM + kM.len ≤ mR) (hRle : mR + kR.len ≤ intLen C r - 1)
    {W sL sR : ℤ} (hsL : 0 ≤ sL) (hsR : 0 ≤ sR)
    (hW : tag.baseW - kM.credit - (kL.credit - sL) - (kR.credit - sR) ≤ W) :
    ZoneCert C r W ((sL : ℝ) * ddeg) ((sR : ℝ) * ddeg) := by
  have h1 := family_turn_add_flankKinds_le hfam hL hM hR hLM hMR hRle
  have h2 : ((tag.baseW - kM.credit - (kL.credit - sL) - (kR.credit - sR) : ℤ) : ℝ) * ddeg ≤
      (W : ℝ) * ddeg :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hW) (le_of_lt ddeg_pos)
  refine ZoneCert.of_int_slacks hsL hsR ?_
  push_cast at h1 h2
  linarith

/-- **Canonical class bridge:** on the canonical family of the class, the three canonical flank
kinds realized at ordered positions give the class certificate
`ZoneCert C r cls.W (cls.slackL * ddeg) (cls.slackR * ddeg)`. Covers `tri1`, `h0`, all `h1`
(`r0`, `mid_bf`, `mid_1x`, `L/R_1tau`, `L/R_02tau_bf`, `L/R_02tau_1x`, `LR`), all `ch2A`
(`r01`, the four `ov1x`, `mid_d2b`, `L/R_d2b`, the four `LR_d2b`), `ch2B`, `m5i` (all quadrants,
`m5iTT_m2`, `m5iTT_ge3`), `mnti_lo`, `A5 / Ant / m5e / mnte` and their `h = 3` sub-classes,
the `D = 2` single-defect ends, the two-defect `h = 4` ends, and `M1_lo`. -/
theorem V6Class.zoneCert_canon (cls : V6Class) {tag : FamilyTag} (ht : cls.canonTag = some tag)
    (hfam : IntervalNodeFamily C r tag) {mL mM mR : ℕ}
    (hL : FlankAt C r cls.kL mL) (hM : FlankAt C r cls.kM mM) (hR : FlankAt C r cls.kR mR)
    (hLM : mL + cls.kL.len ≤ mM) (hMR : mM + cls.kM.len ≤ mR)
    (hRle : mR + cls.kR.len ≤ intLen C r - 1) :
    ZoneCert C r cls.W ((cls.slackL : ℝ) * ddeg) ((cls.slackR : ℝ) * ddeg) :=
  zoneCert_of_realization hfam hL hM hR hLM hMR hRle (V6Class.slack_nonneg cls).1
    (V6Class.slack_nonneg cls).2 (V6Class.canon_ok cls tag (Option.mem_def.mpr ht))

/-- **`h1` bridge on the Python DP key:** the class of the key `(rdef == 1, tL_busy, is_rf,
is_l1t, is_r1t)` with interior variant `x`, on a clean strip with its canonical kinds. -/
theorem h1_zoneCert (rdef1 tL rf l1t r1t x : Bool) (hfam : IntervalNodeFamily C r .cleanStrip)
    {mL mM mR : ℕ}
    (hL : FlankAt C r ((PyH1.key rdef1 tL rf l1t r1t).cls x).kL mL)
    (hM : FlankAt C r ((PyH1.key rdef1 tL rf l1t r1t).cls x).kM mM)
    (hR : FlankAt C r ((PyH1.key rdef1 tL rf l1t r1t).cls x).kR mR)
    (hLM : mL + ((PyH1.key rdef1 tL rf l1t r1t).cls x).kL.len ≤ mM)
    (hMR : mM + ((PyH1.key rdef1 tL rf l1t r1t).cls x).kM.len ≤ mR)
    (hRle : mR + ((PyH1.key rdef1 tL rf l1t r1t).cls x).kR.len ≤ intLen C r - 1) :
    ZoneCert C r ((PyH1.key rdef1 tL rf l1t r1t).cls x).W
      ((((PyH1.key rdef1 tL rf l1t r1t).cls x).slackL : ℝ) * ddeg)
      ((((PyH1.key rdef1 tL rf l1t r1t).cls x).slackR : ℝ) * ddeg) :=
  V6Class.zoneCert_canon _ (pyH1_canonTag _ x) hfam hL hM hR hLM hMR hRle

/-- **`ch2A` bridge on the Python DP key** `(rdef == 2, tL_busy, is_rf, ok, ok12, is_r1t)`. -/
theorem ch2A_zoneCert (rdef2 tL rf ok ok12 r1t : Bool)
    (hfam : IntervalNodeFamily C r .cleanStrip) {mL mM mR : ℕ}
    (hL : FlankAt C r (PyCh2A.key rdef2 tL rf ok ok12 r1t).cls.kL mL)
    (hM : FlankAt C r (PyCh2A.key rdef2 tL rf ok ok12 r1t).cls.kM mM)
    (hR : FlankAt C r (PyCh2A.key rdef2 tL rf ok ok12 r1t).cls.kR mR)
    (hLM : mL + (PyCh2A.key rdef2 tL rf ok ok12 r1t).cls.kL.len ≤ mM)
    (hMR : mM + (PyCh2A.key rdef2 tL rf ok ok12 r1t).cls.kM.len ≤ mR)
    (hRle : mR + (PyCh2A.key rdef2 tL rf ok ok12 r1t).cls.kR.len ≤ intLen C r - 1) :
    ZoneCert C r (PyCh2A.key rdef2 tL rf ok ok12 r1t).cls.W
      (((PyCh2A.key rdef2 tL rf ok ok12 r1t).cls.slackL : ℝ) * ddeg)
      (((PyCh2A.key rdef2 tL rf ok ok12 r1t).cls.slackR : ℝ) * ddeg) :=
  V6Class.zoneCert_canon _ (pyCh2A_canonTag _) hfam hL hM hR hLM hMR hRle

/-! ### 3.2 Free flanks inside an interval -/

/-- Tenth-degree credit of a free-flank flag. -/
def freeCredit : Bool → ℤ
  | true => 335
  | false => 0

/-- Flank kind of a free-flank flag. -/
def freeKind : Bool → FlankKind
  | true => .freePair
  | false => .none

lemma freeCredit_nonneg (b : Bool) : 0 ≤ freeCredit b := by cases b <;> decide

lemma freeKind_credit (b : Bool) : (freeKind b).credit = freeCredit b := by cases b <;> rfl

/-- Free left flank: a free pair on the first three interior vertices. -/
def LFlankFree (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : Prop :=
  FreePairAt C r 0 ∧ 4 ≤ intLen C r

/-- Free right flank: a free pair on the last three interior vertices. -/
def RFlankFree (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : Prop :=
  FreePairAt C r (intLen C r - 4) ∧ 4 ≤ intLen C r

/-- Admissible free-flank flags: each set flag is realized, and two set flags use disjoint
windows (`intLen C r ≥ 7`). `(false, false)` is always admissible. -/
def FlankFreeLR (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (lf rf : Bool) : Prop :=
  (lf = true → LFlankFree C r) ∧ (rf = true → RFlankFree C r) ∧
  (lf = true → rf = true → 7 ≤ intLen C r)

theorem flankFreeLR_ff (C : OuterBoundary M.X) (r : Fin (numIntervals C)) :
    FlankFreeLR C r false false :=
  ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

/-- **Base certificate of ANY family with admissible free flags:** weight `tag.baseW`, slacks
`335` on each free flank. -/
theorem flankFree_zoneCert {tag : FamilyTag} (hfam : IntervalNodeFamily C r tag) {lf rf : Bool}
    (hff : FlankFreeLR C r lf rf) :
    ZoneCert C r tag.baseW ((freeCredit lf : ℝ) * ddeg) ((freeCredit rf : ℝ) * ddeg) := by
  have key : ∀ mL mR : ℕ, FlankAt C r (freeKind lf) mL → FlankAt C r (freeKind rf) mR →
      mL + (freeKind lf).len ≤ mR → mR + (freeKind rf).len ≤ intLen C r - 1 →
      ZoneCert C r tag.baseW ((freeCredit lf : ℝ) * ddeg) ((freeCredit rf : ℝ) * ddeg) := by
    intro mL mR hL hR h1 h2
    have h := family_side_zone_le hfam hL hR h1 h2
    rw [freeKind_credit, freeKind_credit] at h
    exact ZoneCert.of_int_slacks (freeCredit_nonneg lf) (freeCredit_nonneg rf) h
  obtain ⟨h1, h2, h3⟩ := hff
  cases lf <;> cases rf
  · exact key 0 0 trivial trivial (by show 0 + 0 ≤ 0; omega)
      (by show 0 + 0 ≤ intLen C r - 1; omega)
  · have hR := h2 rfl
    exact key 0 (intLen C r - 4) trivial hR.1 (by show 0 + 0 ≤ intLen C r - 4; omega)
      (by show intLen C r - 4 + 3 ≤ intLen C r - 1; have := hR.2; omega)
  · have hL := h1 rfl
    exact key 0 3 hL.1 trivial (by show 0 + 3 ≤ 3; omega)
      (by show 3 + 0 ≤ intLen C r - 1; have := hL.2; omega)
  · have hL := h1 rfl
    have hR := h2 rfl
    have h7 := h3 rfl rfl
    exact key 0 (intLen C r - 4) hL.1 hR.1 (by show 0 + 3 ≤ intLen C r - 4; omega)
      (by show intLen C r - 4 + 3 ≤ intLen C r - 1; omega)

/-! ### 3.3 The `mnti` pentagon (`only_33`, `W = -259`) -/

/-- **`mnti_hi` class bridge (all four quadrants `FF / FT / TF / TT`):** the pentagon concavity
bound `π/3 + 259 * ddeg ≤ intConc m + intConc (m + 1)` at the non-triangular edge, with the free
flanks realized strictly left and right of it, gives the class certificate at `W = -259` with the
FULL `335` on each free flank (zero double counting: the flank windows avoid `m`, `m + 1`). The
concavity hypothesis is the conclusion of `midnt_only33_conc_gt_259`. -/
theorem mnti_hi_zoneCert {m : ℕ} (lf rf : Bool)
    (htri_L : isTriEdge M.X C (deg3Idx C r))
    (htri_R : isTriEdge M.X C (C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) r))))
    {mL mR : ℕ} (hL : FlankAt C r (freeKind lf) mL) (hR : FlankAt C r (freeKind rf) mR)
    (hLm : mL + (freeKind lf).len ≤ m) (hmR : m + 2 ≤ mR)
    (hRle : mR + (freeKind rf).len ≤ intLen C r - 1)
    (hconc : Real.pi / 3 + (259 : ℝ) * ddeg ≤ intConc C r m + intConc C r (m + 1)) :
    ZoneCert C r (V6Class.mnti_hi lf rf).W (((V6Class.mnti_hi lf rf).slackL : ℝ) * ddeg)
      (((V6Class.mnti_hi lf rf).slackR : ℝ) * ddeg) := by
  have h := mnti_only33_zone htri_L htri_R hL hR hLm hmR hRle hconc
  rw [freeKind_credit, freeKind_credit] at h
  have e1 : (V6Class.mnti_hi lf rf).slackL = freeCredit lf := by cases lf <;> rfl
  have e2 : (V6Class.mnti_hi lf rf).slackR = freeCredit rf := by cases rf <;> rfl
  rw [e1, e2]
  exact ZoneCert.of_int_slacks (freeCredit_nonneg lf) (freeCredit_nonneg rf) h

/-- **`mnti_hi` zero-double-count certificates** (cert form of
`mnti_hi_flank_zero_double_count_on`): with a pentagon corner excess
`B_m ≥ π/3 - arccos (5/6)` and disjoint flank credits, a consumed free left flank gives
`W = -589`, two consumed free flanks give `W = -919`, a consumed `1τ` left flank gives
`W = -839`; the right credit stays exposed. -/
theorem mnti_hi_zdc_zoneCert {m : ℕ}
    (htri_L : isTriEdge M.X C (deg3Idx C r))
    (htri_R : isTriEdge M.X C (C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) r))))
    (hm : m + 2 ≤ intLen C r - 1)
    {SL SR : Finset (Fin (intLen C r - 1))} {cL cR : ℝ}
    (hL : ConcCredit C r SL cL) (hR : ConcCredit C r SR cR) (hd : Disjoint SL SR)
    (hLm : ∀ j ∈ SL, j.val ≠ m ∧ j.val ≠ m + 1) (hRm : ∀ j ∈ SR, j.val ≠ m ∧ j.val ≠ m + 1)
    {B_m : ℝ} (hBm : Real.pi / 3 - Real.arccos (5 / 6) ≤ B_m)
    (hconc : Real.pi / 3 + B_m ≤ intConc C r m + intConc C r (m + 1)) (hR0 : 0 ≤ cR) :
    (Real.arccos (5 / 6) ≤ cL → ZoneCert C r (-589) 0 cR) ∧
    (Real.arccos (5 / 6) ≤ cL → Real.arccos (5 / 6) ≤ cR → ZoneCert C r (-919) 0 0) ∧
    (Real.pi / 3 ≤ cL → ZoneCert C r (-839) 0 cR) := by
  obtain ⟨h1, h2, h3⟩ :=
    mnti_hi_flank_zero_double_count_on htri_L htri_R hm hL hR hd hLm hRm hBm hconc
  exact ⟨fun a => ⟨le_refl 0, hR0, by have := h1 a; linarith⟩,
    fun a b => ⟨le_refl 0, le_refl 0, by have := h2 a b; linarith⟩,
    fun a => ⟨le_refl 0, hR0, by have := h3 a; linarith⟩⟩

/-! ### 3.4 The `h = 3` `12τ` constant -/

/-- **`h = 3` `12τ` bridge (`W = -323`, selectable cost `277`):** on a single-defect family
(`baseW = 0`), two disjoint `π/3` (`1τ`) supports carry `1100 * ddeg`
(`concCredit_h3_12tau_free_gt_110`), which pays the node weight `-323` and exposes `777 ≥ 277`
on either side. -/
theorem zoneCert_h3_12tau {tag : FamilyTag} (hfam : IntervalNodeFamily C r tag)
    (h0 : tag.baseW = 0) {S₁ S₂ : Finset (Fin (intLen C r - 1))}
    (h₁ : ConcCredit C r S₁ (Real.pi / 3)) (h₂ : ConcCredit C r S₂ (Real.pi / 3))
    (hd : Disjoint S₁ S₂) :
    ZoneCert C r (-323) 0 (((777 : ℤ) : ℝ) * ddeg) ∧
    ZoneCert C r (-323) (((777 : ℤ) : ℝ) * ddeg) 0 := by
  have hc := concCredit_h3_12tau_free_gt_110 h₁ h₂ hd
  have h := family_turn_add_credits_le hfam ConcCredit.empty hc ConcCredit.empty
    (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) (Finset.disjoint_empty_right _)
  rw [h0] at h
  have h777 : (0 : ℝ) ≤ ((777 : ℤ) : ℝ) * ddeg :=
    mul_nonneg (by norm_num) (le_of_lt ddeg_pos)
  refine ⟨⟨le_refl 0, h777, ?_⟩, ⟨h777, le_refl 0, ?_⟩⟩ <;> push_cast at h ⊢ <;> linarith

/-- The `12τ` table entries served by `zoneCert_h3_12tau`. -/
theorem h3_tau12_table : ∀ nt : Bool,
    (V6Class.h3_R nt .tau12).W = -323 ∧ (V6Class.h3_R nt .tau12).slackR = 277 ∧
    (V6Class.h3_L nt .tau12).W = -323 ∧ (V6Class.h3_L nt .tau12).slackL = 277 := by decide

/-! ### 3.5 `M1` corners (`M1_lo`, `M1_hi`, `M1_h3`, `S4_m1`, `BIG_CW`) -/

/-- **Exhaustive `M1` corner bridge:** EVERY `M1` corner with ANY realized side kinds lies in
`M1_lo` (`dm1 ≤ 17°`, `W = 0`, costs `290 / 210`), `M1_hi` (`17° < dm1 ≤ 30°`, `W = -170`, costs
`140 / 60`) — both with slacks covering the edge cost plus the `335` reserved by a `1τ` flank
node — or in `M1_h3` (`W = -300`), `S4_m1` (`W = -600`), `BIG_CW` (`W = -900`). -/
theorem m1_corner_v6_cases {rL : Fin (numIntervals C)}
    (hr : cycNext (numIntervals_pos C) rL = r) (h : M1Corner C r)
    {kL kR : M1Side} {eL eR : ℝ} (hsL : M1LeftSide C rL kL eL) (hsR : M1RightSide C r kR eR) :
    (∃ slL slR : ℝ, ZoneCert C r V6Class.M1_lo.W slL slR ∧
      ((V6Class.M1_lo.m1Cost kL + kL.reserve : ℤ) : ℝ) * ddeg ≤ eL + slL ∧
      ((V6Class.M1_lo.m1Cost kR + kR.reserve : ℤ) : ℝ) * ddeg ≤ slR + eR) ∨
    (∃ slL slR : ℝ, ZoneCert C r V6Class.M1_hi.W slL slR ∧
      ((V6Class.M1_hi.m1Cost kL + kL.reserve : ℤ) : ℝ) * ddeg ≤ eL + slL ∧
      ((V6Class.M1_hi.m1Cost kR + kR.reserve : ℤ) : ℝ) * ddeg ≤ slR + eR) ∨
    ZoneCert C r V6Class.M1_h3.W 0 0 ∨ ZoneCert C r V6Class.S4_m1.W 0 0 ∨
    ZoneCert C r V6Class.BIG_CW.W 0 0 := by
  rcases le_or_gt (m1Delta C r) ((170 : ℝ) * ddeg) with h1 | h1
  · obtain ⟨slL, slR, a, b, c, d, e⟩ := m1_lo_edge_credits hr h h1 hsL hsR
    exact Or.inl ⟨slL, slR, ⟨a, b, c⟩, d, e⟩
  rcases le_or_gt (m1Delta C r) ((300 : ℝ) * ddeg) with h2 | h2
  · obtain ⟨slL, slR, a, b, c, d, e⟩ := m1_hi_edge_credits hr h (le_of_lt h1) h2 hsL hsR
    exact Or.inr (Or.inl ⟨slL, slR, ⟨a, b, c⟩, d, e⟩)
  have hT := intervalTurn_eq_neg_m1Delta h.hlen
  have hneg : ∀ W : ℤ, -(W : ℝ) * ddeg ≤ m1Delta C r → ZoneCert C r W 0 0 :=
    fun W hW => ZoneCert.of_turn_le (by rw [hT]; linarith)
  rcases le_or_gt (m1Delta C r) ((600 : ℝ) * ddeg) with h3 | h3
  · exact Or.inr (Or.inr (Or.inl (hneg (-300) (by push_cast; linarith))))
  rcases le_or_gt (m1Delta C r) ((900 : ℝ) * ddeg) with h4 | h4
  · exact Or.inr (Or.inr (Or.inr (Or.inl (hneg (-600) (by push_cast; linarith)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (hneg (-900) (by push_cast; linarith)))))

/-! ### 3.6 High-`T_eff` sinks (`S3_hi`, `S4_hi`, `BIG_CW`) -/

/-- **Universal sink bridge:** for EVERY interval and every pair of end-edge flags,
`T_eff < 90°`, or `S3_hi` (`W = -300`), or `S4_hi` (`W = -600`), or `BIG_CW` (`W = -900`). -/
theorem hiT_sink_cases (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (a b : Bool) :
    intTEff C r < ((900 : ℤ) : ℝ) * ddeg ∨
    (intTEff C r < ((1200 : ℤ) : ℝ) * ddeg ∧ ZoneCert C r (V6Class.S3_hi a b).W 0 0) ∨
    (intTEff C r < ((1500 : ℤ) : ℝ) * ddeg ∧ ZoneCert C r (V6Class.S4_hi a b).W 0 0) ∨
    ZoneCert C r V6Class.BIG_CW.W 0 0 := by
  rcases lt_or_ge (intTEff C r) (((900 : ℤ) : ℝ) * ddeg) with h1 | h1
  · exact Or.inl h1
  rcases lt_or_ge (intTEff C r) (((1200 : ℤ) : ℝ) * ddeg) with h2 | h2
  · exact Or.inr (Or.inl ⟨h2,
      ZoneCert.of_intTEff_ge 900 (by show (600 : ℤ) - 900 ≤ -300; decide) h1⟩)
  rcases lt_or_ge (intTEff C r) (((1500 : ℤ) : ℝ) * ddeg) with h3 | h3
  · exact Or.inr (Or.inr (Or.inl ⟨h3,
      ZoneCert.of_intTEff_ge 1200 (by show (600 : ℤ) - 1200 ≤ -600; decide) h2⟩))
  · exact Or.inr (Or.inr (Or.inr
      (ZoneCert.of_intTEff_ge 1500 (by show (600 : ℤ) - 1500 ≤ -900; decide) h3)))

/-! ## Part 4: Exhaustive Interface for `OuterClassify` -/

/-- Truthfulness of the two faces of a class on interval `r`. -/
def FaceSound (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (cls : V6Class) : Prop :=
  (cls.leftFace = Face.tri4 → LeftAnchorOK C r) ∧
  (cls.rightFace = Face.tri4 → RightAnchorOK C r) ∧
  (cls.leftFace = Face.m1 → intLen C r = 1 ∧ ¬ isTriEdge M.X C (deg3Idx C r)) ∧
  (cls.rightFace = Face.m1 → intLen C r = 1 ∧ ¬ isTriEdge M.X C (deg3Idx C r))

/-- **Faces are truthful on the family of the class.** -/
theorem V6Class.faceSound (cls : V6Class)
    (h : ∀ tag ∈ cls.family, IntervalNodeFamily C r tag) : FaceSound C r cls := by
  rcases hfm : cls.family with _ | tag
  · obtain ⟨h1, h2⟩ := V6Class.face_none_of_family_none cls hfm
    refine ⟨fun hl => ?_, fun hr => ?_, fun hl => ?_, fun hr => ?_⟩
    · rw [h1] at hl; cases hl
    · rw [h2] at hr; cases hr
    · rw [h1] at hl; cases hl
    · rw [h2] at hr; cases hr
  · have hmem : tag ∈ cls.family := Option.mem_def.mpr hfm
    have hfam := h tag hmem
    obtain ⟨t1, t2, t3, t4⟩ := V6Class.face_compat cls tag hmem
    refine ⟨fun hl => (family_leftAnchorOK_iff hfam (t1 hl)).mpr rfl,
      fun hr => (family_rightAnchorOK_iff hfam (t2 hr)).mpr rfl, fun hl => ?_, fun hr => ?_⟩
    · have ht := t3 hl
      subst ht
      cases hfam with
      | m1Edge hlen hnt => exact ⟨hlen, hnt⟩
    · have ht := t4 hr
      subst ht
      cases hfam with
      | m1Edge hlen hnt => exact ⟨hlen, hnt⟩

/-- **Flags are truthful on the family of the class** (whenever the family pins them). -/
theorem V6Class.flags_of_family (cls : V6Class) {tag : FamilyTag} (ht : cls.family = some tag)
    (hfam : IntervalNodeFamily C r tag) {f : Bool × Bool × Bool} (hf : tag.flags = some f) :
    cls.endFlags = some f ∧ IntervalFlags C r f.1 f.2.1 f.2.2 :=
  ⟨V6Class.flags_compat cls tag (Option.mem_def.mpr ht) f (Option.mem_def.mpr hf),
    hfam.flags_of hf⟩

/-- The coarsest class of a structural family (no free flank, no interior credit). -/
def baseClass : FamilyTag → V6Class
  | .triD1 => .tri1
  | .m1Edge => .M1_lo
  | .cleanStrip => .h0 false false
  | .E5_5 => .sd2_E5_5
  | .A5 => .A5 false
  | .m5e => .m5e false
  | .m5i => .m5i false false
  | .Ent_5 => .sd2_Ent_5
  | .E5_nt => .sd2_E5_nt
  | .Ant => .Ant false
  | .mnte => .mnte false
  | .mnti => .mnti_lo false false
  | .doubleDefect => .E4 false false
  | .highDefect => .BIG_CW

theorem baseClass_W : ∀ tag : FamilyTag, tag.baseW ≤ (baseClass tag).W := by
  intro tag; cases tag <;> decide

theorem baseClass_family : ∀ tag : FamilyTag,
    tag = FamilyTag.highDefect ∨ (baseClass tag).family = some tag := by
  intro tag; cases tag <;> decide

theorem baseClass_flags : ∀ tag : FamilyTag, ∀ f ∈ tag.flags,
    (baseClass tag).endFlags = some f := by
  intro tag; cases tag <;> decide

theorem baseClass_flags_none : ∀ tag : FamilyTag, tag.flags = none →
    tag = FamilyTag.doubleDefect ∨ (baseClass tag).endFlags = none := by
  intro tag; cases tag <;> decide

/-- **Exhaustive class-level interface:** EVERY boundary interval `r` of ANY `C` has a v6 class
`cls` with the node inequality at `cls.W`, truthful pinned flags `(isM1, t0, tL)`, truthful faces
`(left_face, right_face) ∈ {none, tri4, m1}`, and the structural family of the class. -/
theorem exists_v6Class (C : OuterBoundary M.X) (r : Fin (numIntervals C)) :
    ∃ cls : V6Class, ZoneCert C r cls.W 0 0 ∧
      (∀ m a c, cls.endFlags = some (m, a, c) → IntervalFlags C r m a c) ∧
      FaceSound C r cls ∧ (∀ tag ∈ cls.family, IntervalNodeFamily C r tag) := by
  obtain ⟨tag, hfam⟩ := classify_interval_family C r
  by_cases hd : tag = FamilyTag.doubleDefect
  · subst hd
    obtain ⟨m, a, c, hf, hm⟩ := hfam.flags_exists
    have hm' : m = false := hm (by decide)
    subst hm'
    have hall : ∀ t ∈ (V6Class.E4 a c).family, IntervalNodeFamily C r t := by
      intro t ht
      have h2 : (V6Class.E4 a c).family = some FamilyTag.doubleDefect := rfl
      rw [Option.mem_def, h2] at ht
      cases ht
      exact hfam
    refine ⟨V6Class.E4 a c,
      (ZoneCert.of_turn_le hfam.turn_le).mono
        (by show FamilyTag.baseW FamilyTag.doubleDefect ≤ -600; decide),
      ?_, V6Class.faceSound _ hall, hall⟩
    intro m' a' c' h
    have h2 : (V6Class.E4 a c).endFlags = some (false, a, c) := rfl
    rw [h2] at h
    cases h
    exact hf
  · have hall : ∀ t ∈ (baseClass tag).family, IntervalNodeFamily C r t := by
      intro t ht
      rcases baseClass_family tag with h | h
      · subst h
        have h2 : (baseClass FamilyTag.highDefect).family = none := rfl
        rw [Option.mem_def, h2] at ht
        cases ht
      · rw [Option.mem_def, h] at ht
        cases ht
        exact hfam
    refine ⟨baseClass tag, (ZoneCert.of_turn_le hfam.turn_le).mono (baseClass_W tag), ?_,
      V6Class.faceSound _ hall, hall⟩
    intro m a c hfl
    rcases hflt : tag.flags with _ | f
    · rcases baseClass_flags_none tag hflt with h | h
      · exact absurd h hd
      · rw [h] at hfl; cases hfl
    · have h := baseClass_flags tag f (Option.mem_def.mpr hflt)
      rw [h] at hfl
      cases hfl
      exact hfam.flags_of hflt

/-- **Exhaustive certified interface (`classify_v6_interval`):** EVERY boundary interval `r` of
ANY `C` has a structural family `tag` with
* truthful pinned flags and (classically decided) flags in general,
* truthful `tri4` anchors wherever the family table pins them,
* for ALL admissible free-flank flags `(lf, rf)` the base certificate
  `(W_base, slL, slR) = (tag.baseW, 335·lf, 335·rf)`, and
* for EVERY `hiT_delta = Δ ≥ 0`, every bin cover of `[0, Δ]`, and the tautological split
  `(600 - tag.baseW + Δ) * ddeg ≤ intTEff C r`: a bin `p` with the deducted certificate at
  `tag.baseW - Δ` and slacks `max 0 (slL - p.2)`, `max 0 (slR - (Δ - p.1))`. -/
theorem classify_v6_interval (C : OuterBoundary M.X) (r : Fin (numIntervals C)) :
    ∃ tag : FamilyTag, IntervalNodeFamily C r tag ∧
      (∀ m a c, tag.flags = some (m, a, c) → IntervalFlags C r m a c) ∧
      (∃ m a c, IntervalFlags C r m a c ∧ (tag ≠ FamilyTag.m1Edge → m = false)) ∧
      (∀ b, familyLeftAnc4 tag = some b → (LeftAnchorOK C r ↔ b = true)) ∧
      (∀ b, familyRightAnc4 tag = some b → (RightAnchorOK C r ↔ b = true)) ∧
      ∀ lf rf : Bool, FlankFreeLR C r lf rf →
        ZoneCert C r tag.baseW ((freeCredit lf : ℝ) * ddeg) ((freeCredit rf : ℝ) * ddeg) ∧
        ∀ (Δ : ℤ) (L : List (ℤ × ℤ)), 0 ≤ Δ → RealBinsCover Δ L →
          ((600 - tag.baseW + Δ : ℤ) : ℝ) * ddeg ≤ intTEff C r →
          ∃ p ∈ L, FlankBinOK Δ p.1 p.2 ((freeCredit lf : ℝ) * ddeg) ∧
            ZoneCert C r (tag.baseW - Δ)
              (max 0 ((freeCredit lf : ℝ) * ddeg - (p.2 : ℝ) * ddeg))
              (max 0 ((freeCredit rf : ℝ) * ddeg - ((Δ - p.1 : ℤ) : ℝ) * ddeg)) := by
  obtain ⟨tag, hfam⟩ := classify_interval_family C r
  refine ⟨tag, hfam, fun m a c h => hfam.flags_of h, hfam.flags_exists,
    fun b hb => family_leftAnchorOK_iff hfam hb, fun b hb => family_rightAnchorOK_iff hfam hb,
    fun lf rf hff => ?_⟩
  have hz := flankFree_zoneCert hfam hff
  exact ⟨hz, fun Δ L hΔ hcov hhi => hz.flankBin hcov hΔ hhi⟩

end Classes

end Erdos1066.Lower19_72.OuterV6Classes
