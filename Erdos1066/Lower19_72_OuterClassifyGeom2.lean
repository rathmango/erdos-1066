module

public import Erdos1066.Lower19_72_OuterClassifyGeom

@[expose] public section

/-!
# Certificate-independent geometric classification (Part 2)

Companion module to `Lower19_72_OuterClassifyGeom.lean` containing the remaining `(tri4, tri4)`
non-M1 family classifiers and the complete master assembly:

- Shared credit/sub-strip helpers (`IntCreditV9.union_disjoint`, `v10_raw_prefix_credit`,
  `subStrip_subConc_lt_of_disjoint_credit`, `subStrip_subConc_flank_credit`).
- Corner `(tri4, tri4)` classifiers: `classify_corner_s3Hi`, `classify_m5i`, `classify_mnti`
  (covering Law A at `L4 = 1`/`R4 = 1`, `mnti` `IsOnly33` via `mnti_hi_cert_unconditional`, and
  corner `S3_hi` including `R4 = 3` via `corner_s3_hi_r1tau_cert`).
- Clean-strip classifier `classify_cleanStrip`:
  - Case B (`∃ st3`): first `m₁`, adjacent `.st3` re-anchoring to `m_anc`, `r_disj`/`r_post`,
    disjoint `L1TauAt`/`R1TauAt`/`LR1tau` via `s3_hi_*1tau_cert` + `IntCreditV9.col3`, and `ch2B`.
  - Case A (no `.st3`): `2!!` + disjoint prefix/suffix defect banking, `clean_h0`, `clean_h1`
    (with `D = 7, LR` absorbed into `c7_h1_r0`), `ch2A` (`d2b` vs `ov1x`), and `S3_hi` Case A
    (including `V10S3Pipe2Triple` half-vertex `1tau` certs).
- Master assembly: `exists_nonM1_v10_record`, `exists_v10_two_pass_sem`,
  `exists_v10_classification`, and `exists_v10_outerAssignment` (preserving `NodeSemanticsV10`
  across all 510 lifted IDs, `emSeqV9_one_overlap`, and `emV9_two_reservation`).
-/

namespace Erdos1066.Lower19_72.OuterClassifyGeom

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.GeomBook
open Erdos1066.Lower19_72.CertCheck
open Erdos1066.Lower19_72.OuterCertFast
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.OuterWindowBridge
open Erdos1066.Lower19_72.OuterWindowExec
open Erdos1066.Lower19_72.OuterWindowSound
open Erdos1066.Lower19_72.OuterChordCert
open Erdos1066.Lower19_72.OuterNodeSpec
open Erdos1066.Lower19_72.OuterDecomp
open Erdos1066.Lower19_72.OuterInterval
open Erdos1066.Lower19_72.OuterTurnBridge
open Erdos1066.Lower19_72.OuterPentagonCredits
open Erdos1066.Lower19_72.OuterCrossJunc
open Erdos1066.Lower19_72.OuterClassifyBase
open Erdos1066.Lower19_72.OuterClassifyFine
open Erdos1066.Lower19_72.OuterV6Classes
open Erdos1066.Lower19_72.OuterGeomDischarge
open Erdos1066.Lower19_72.OuterCleanRun
open Erdos1066.Lower19_72.OuterMergedT
open Erdos1066.Lower19_72.OuterV10Geom
open Erdos1066.Lower19_72.OuterV10Exact
open Erdos1066.Lower19_72.OuterV10Traj
open Erdos1066.Lower19_72.OuterV10Exec
open Erdos1066.Lower19_72.OuterRunFix
open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPRun
open Erdos1066.Lower19_72.DPBridge
open Erdos1066.Lower19_72.OuterM1Credits
open Erdos1066.Lower19_72.OuterLawA
open Erdos1066.Lower19_72.OuterMntiM1Geom
open Erdos1066.Lower19_72.OuterMntiPack
open Erdos1066.Lower19_72.OuterClose
open Erdos1066.Lower19_72.OuterStripGeo
open Erdos1066.Lower19_72.OuterColGeo
open Erdos1066.Lower19_72.OuterChord
open Erdos1066.Lower19_72.OuterCornerGeo
open Erdos1066.Lower19_72.GeomPentagon
open Erdos1066.Lower19_72.OuterExactOffset
open Erdos1066.Lower19_72.OuterIntraSep

section Part2

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X} {r : Fin (numIntervals C)}

/-! ### Part 0: Shared credit, prefix, and sub-strip flank helpers -/

/-- Combine two disjoint-window `IntCreditV9` witnesses into a single additive credit. -/
theorem IntCreditV9.union_disjoint {lo1 len1 lo2 len2 : ℕ} {c1 c2 : ℝ}
    (h1 : IntCreditV9 C r lo1 len1 c1) (h2 : IntCreditV9 C r lo2 len2 c2)
    (hd : lo1 + len1 ≤ lo2) :
    IntCreditV9 C r lo1 (lo2 + len2 - lo1) (c1 + c2) := by
  classical
  obtain ⟨S1, hs1, hc1⟩ := h1
  obtain ⟨S2, hs2, hc2⟩ := h2
  have hdisj : Disjoint S1 S2 := Finset.disjoint_left.mpr fun x hx1 hx2 => by
    have h1' := mem_win.mp (hs1 hx1)
    have h2' := mem_win.mp (hs2 hx2)
    omega
  refine ⟨S1 ∪ S2, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · apply mem_win.mpr
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · have h1' := mem_win.mp (hs1 hx1); omega
    · have h2' := mem_win.mp (hs2 hx2); omega
  · rcases Finset.mem_union.mp hx with hx1 | hx2
    · exact hc1.1 x hx1
    · exact hc2.1 x hx2
  · rw [Finset.sum_union hdisj]; linarith [hc1.2, hc2.2]

/-- Strengthen/scale the real credit value of an `IntCreditV9` monotonically. -/
theorem IntCreditV9.mono_val {lo len : ℕ} {c c' : ℝ}
    (h : IntCreditV9 C r lo len c) (hle : c' ≤ c) : IntCreditV9 C r lo len c' := by
  obtain ⟨S, hs, hc⟩ := h
  exact ⟨S, hs, hc.1, le_trans hle hc.2⟩

/-- Prefix localization on a clean strip: for any prefix step `n` (`n + 3 ≤ D`), the raw defect
count `s.total` is realized on `[L, n + 2)` where `L = 2` if `s.leftBusy = false ∧ 2 ≤ n + 2`. -/
theorem v10_raw_prefix_credit (hS : CleanStrip C r) {n : ℕ} (hn : n + 3 ≤ intLen C r) :
    let s := v10RawState C r n
    let L := if s.leftBusy = false then 2 else 0
    IntCreditV9 C r L (n + 2 - L) ((s.total : ℝ) * (300 * ddeg)) := by
  dsimp only
  set s := v10RawState C r n
  by_cases hz : s.total = 0
  · rw [hz, Nat.cast_zero, zero_mul]
    exact (IntCreditV9.none _).widen le_rfl (by omega)
  · by_cases hnb : s.leftBusy = false
    · rcases v10_raw_leftFree_accounting hS n hn hnb with h0 | hA
      · exact absurd h0 hz
      · obtain ⟨S, hc, hs⟩ := hA.totalCredit_support hS (by omega)
        refine ⟨S, fun j hj => mem_win.mpr ?_, hc⟩
        rw [ite_eq_left hnb]
        have := hs j hj
        exact ⟨this.1, by omega⟩
    · obtain ⟨S, hc, hs⟩ := (v10_raw_path_accounting hS n hn).totalCredit_support hS (by omega)
      refine ⟨S, fun j hj => mem_win.mpr ?_, hc⟩
      rw [ite_eq_right hnb]
      have := hs j hj
      exact ⟨Nat.zero_le _, by omega⟩

/-- Uniqueness of the `t → t + 1` defect jump index on a clean strip. -/
private theorem v10RawState_jump_unique (hS : CleanStrip C r) {t a b : ℕ}
    (ha : a + 4 ≤ intLen C r) (hb : b + 4 ≤ intLen C r)
    (ha0 : (v10RawState C r a).total = t) (ha1 : (v10RawState C r (a + 1)).total = t + 1)
    (hb0 : (v10RawState C r b).total = t) (hb1 : (v10RawState C r (b + 1)).total = t + 1) :
    a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := v10RawState_total_mono hS (n₁ := a + 1) (n₂ := b) (by omega) (by omega); omega
  · have := v10RawState_total_mono hS (n₁ := b + 1) (n₂ := a) (by omega) (by omega); omega

/-- On a clean strip, any `.st3` column `m + 1` yields `Col3At C r m`. -/
theorem col3At_of_st3 (hS : CleanStrip C r) {m : ℕ} (hm : m + 3 ≤ intLen C r)
    (h3 : v10ColState C r (m + 1) = .st3) : Col3At C r m := by
  have hc := (v10ColState_st3_iff hS (by omega : 1 ≤ m + 1) (by omega)).mp h3
  rw [v10Upper_succ] at hc
  exact ⟨cleanAt_of_cleanStrip hS (by omega), cleanAt_of_cleanStrip hS (by omega), by omega⟩

/-- On a clean strip with `intTEff < 1200 * ddeg`, a `SubStripCtx` disjoint from a `600 * ddeg`
clean credit automatically has `subConc < 600 * ddeg`. -/
theorem subStrip_subConc_lt_of_disjoint_credit (hS : CleanStrip C r)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    {lo len off sz : ℕ} {ctx : SubStripCtx C r off sz}
    (hcred : IntCreditV9 C r lo len (600 * ddeg))
    (hdisj : lo + len ≤ off)
    (hτ : ∀ j : Fin (sz + 1), ctx.τ j = intConc C r (off + j.val)) :
    ctx.subConc 0 (sz + 1) < 600 * ddeg := by
  classical
  have hM := ctx.hM
  let f : Fin (sz + 1) → Fin (intLen C r - 1) := fun j => ⟨off + j.val, by omega⟩
  have hfinj : Function.Injective f := fun a b h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp only [f] at this; omega)
  have hsub_cred : IntCreditV9 C r off (sz + 1) (ctx.subConc 0 (sz + 1)) := by
    refine ⟨Finset.univ.image f, fun x hx => ?_, fun x hx => ?_, ?_⟩
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      exact mem_win.mpr ⟨by dsimp [f]; omega, by dsimp [f]; omega⟩
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      exact (deg4TriTri_iff_cleanAt _).mpr (cleanAt_of_cleanStrip hS (by dsimp [f]; omega))
    · rw [Finset.sum_image (fun a _ b _ h => hfinj h)]
      unfold SubStripCtx.subConc
      apply le_of_eq; apply Finset.sum_congr rfl; intro j _
      simp only [Nat.zero_add, Nat.zero_le, true_and, j.isLt, ite_true, hτ, f]; rfl
  have hunion := IntCreditV9.union_disjoint hcred hsub_cred hdisj
  have hle := concCredit_le_cleanConc hunion.choose_spec.2
  have hcl := cleanStrip_cleanConc_eq (cleanStrip_family hS (by omega))
  push_cast at hT; linarith

/-- Basic concavity lower bounds on any `SubStripCtx`: nonnegativity, free flank slices, and
disjoint `300 * ddeg` interior credit when `total = 1`. -/
theorem subStrip_subConc_nonneg {off sz : ℕ} (ctx : SubStripCtx C r off sz) :
    0 ≤ ctx.subConc 0 (sz + 1) := by
  unfold SubStripCtx.subConc
  exact Finset.sum_nonneg fun j _ => by split_ifs; exact ctx.hτ_nn j; exact le_rfl

theorem subStrip_subConc_ge_left_pair {off sz : ℕ} (ctx : SubStripCtx C r off sz) (hsz : 1 ≤ sz) :
    ctx.τ ⟨0, by omega⟩ + ctx.τ ⟨1, by omega⟩ ≤ ctx.subConc 0 (sz + 1) := by
  classical
  let j0 : Fin (sz + 1) := ⟨0, by omega⟩
  let j1 : Fin (sz + 1) := ⟨1, by omega⟩
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j : Fin (sz + 1) => ctx.τ j)
    (Finset.subset_univ {j0, j1}) (fun j _ _ => ctx.hτ_nn j)
  rw [Finset.sum_pair (by simp [Fin.ext_iff, j0, j1])] at hsub
  have huniv : ctx.subConc 0 (sz + 1) = ∑ j : Fin (sz + 1), ctx.τ j := by
    unfold SubStripCtx.subConc; apply Finset.sum_congr rfl; intro j _; simp [j.isLt]
  rw [huniv]; exact hsub

theorem subStrip_subConc_ge_right_pair {off sz : ℕ} (ctx : SubStripCtx C r off sz) (hsz : 1 ≤ sz) :
    ctx.τ ⟨sz - 1, by omega⟩ + ctx.τ ⟨sz, by omega⟩ ≤ ctx.subConc 0 (sz + 1) := by
  classical
  let j0 : Fin (sz + 1) := ⟨sz - 1, by omega⟩
  let j1 : Fin (sz + 1) := ⟨sz, by omega⟩
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j : Fin (sz + 1) => ctx.τ j)
    (Finset.subset_univ {j0, j1}) (fun j _ _ => ctx.hτ_nn j)
  rw [Finset.sum_pair (by simp [Fin.ext_iff, j0, j1]; omega)] at hsub
  have huniv : ctx.subConc 0 (sz + 1) = ∑ j : Fin (sz + 1), ctx.τ j := by
    unfold SubStripCtx.subConc; apply Finset.sum_congr rfl; intro j _; simp [j.isLt]
  rw [huniv]; exact hsub

theorem subStrip_subConc_ge_credit {off sz : ℕ} {ctx : SubStripCtx C r off sz}
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) (hsz : 1 ≤ sz)
    (htot : (ctx.subRawState (sz - 1)).total = 1) :
    (300 : ℝ) * ddeg ≤ ctx.subConc 0 (sz + 1) ∧
    ((ctx.subRawState (sz - 1)).leftFree sz = true →
      ctx.τ ⟨0, by omega⟩ + ctx.τ ⟨1, by omega⟩ + (300 : ℝ) * ddeg ≤ ctx.subConc 0 (sz + 1)) ∧
    ((ctx.subRawState (sz - 1)).rightFree sz = true →
      (300 : ℝ) * ddeg + (ctx.τ ⟨sz - 1, by omega⟩ + ctx.τ ⟨sz, by omega⟩) ≤
        ctx.subConc 0 (sz + 1)) := by
  classical
  obtain ⟨S, hc, hs⟩ := ctx.sub_raw_credit hsmall hsz htot
  have huniv : ctx.subConc 0 (sz + 1) = ∑ j : Fin (sz + 1), ctx.τ j := by
    unfold SubStripCtx.subConc; apply Finset.sum_congr rfl; intro j _; simp [j.isLt]
  refine ⟨?_, fun hlf => ?_, fun hrf => ?_⟩
  · rw [huniv]
    exact le_trans hc (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      fun j _ _ => ctx.hτ_nn j)
  · have h2 : 2 ≤ sz := by
      simp only [FrozenState.leftFree, Bool.and_eq_true, decide_eq_true_eq] at hlf; exact hlf.1
    let j0 : Fin (sz + 1) := ⟨0, by omega⟩
    let j1 : Fin (sz + 1) := ⟨1, by omega⟩
    have hd : Disjoint ({j0, j1} : Finset (Fin (sz + 1))) S := Finset.disjoint_left.mpr fun j hj hjS => by
      have hge := (hs j hjS).1 hlf
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> dsimp [j0, j1] at hge <;> omega
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j : Fin (sz + 1) => ctx.τ j)
      (Finset.subset_univ ({j0, j1} ∪ S)) (fun j _ _ => ctx.hτ_nn j)
    rw [Finset.sum_union hd, Finset.sum_pair (by simp [Fin.ext_iff, j0, j1])] at hsub
    rw [huniv]; linarith
  · have h2 : 2 ≤ sz := by
      simp only [FrozenState.rightFree, Bool.and_eq_true, decide_eq_true_eq] at hrf; exact hrf.1.1
    let j0 : Fin (sz + 1) := ⟨sz - 1, by omega⟩
    let j1 : Fin (sz + 1) := ⟨sz, by omega⟩
    have hd : Disjoint S ({j0, j1} : Finset (Fin (sz + 1))) := Finset.disjoint_right.mpr fun j hj hjS => by
      have hlt := (hs j hjS).2 hrf
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> dsimp [j0, j1] at hlt <;> omega
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j : Fin (sz + 1) => ctx.τ j)
      (Finset.subset_univ (S ∪ {j0, j1})) (fun j _ _ => ctx.hτ_nn j)
    rw [Finset.sum_union hd, Finset.sum_pair (by simp [Fin.ext_iff, j0, j1]; omega)] at hsub
    rw [huniv]; linarith

/-- Opaque constructor bundle for `m5i` sub-strips. -/
theorem exists_m5i_subStrips (hT : intTEff C r ≤ 5 * Real.pi / 6) {L4 R4 : ℕ} {u5 : Plane}
    (hL4 : 1 ≤ L4) (hR4 : 1 ≤ R4) (hD : intLen C r = L4 + R4 + 2)
    (htriF : isTriEdge M.X C (deg3Idx C r))
    (htriLast : isTriEdge M.X C (C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) r))))
    (d : OuterV10CornerCompose.M5CornerData C r L4 u5)
    (hcleanL : ∀ j, j < L4 → CleanAt C r j)
    (hcleanR : ∀ j, 1 ≤ j → j ≤ R4 → CleanAt C r (L4 + j)) :
    ∃ (ctxL : SubStripCtx C r 0 L4) (ctxR : SubStripCtx C r L4 R4),
      ctxL.subConc 0 (L4 + 1) + ctxR.subConc 0 (R4 + 1) + (600 : ℝ) * ddeg = intTEff C r ∧
      (∀ j : Fin (L4 + 1), ctxL.τ j = if j.val < L4 then intConc C r j.val else mid5GapL C r (L4 + 1) u5) ∧
      (∀ i : Fin L4, ctxL.U i = if i.val + 1 < L4 then v10Upper C r (i.val + 1) else (v10Upper C r (i.val + 1)).erase u5) ∧
      (∀ j : Fin (R4 + 1), ctxR.τ j = if j.val = 0 then mid5GapR C r (L4 + 1) u5 else intConc C r (L4 + j.val)) ∧
      (∀ i : Fin R4, ctxR.U i = if i.val = 0 then (v10Upper C r (L4 + 1)).erase u5 else v10Upper C r (L4 + i.val + 1)) :=
  ⟨SubStripCtx.ofMid5Left hT hL4 d hcleanL, SubStripCtx.ofMid5Right hT hR4 hD d hcleanR,
    m5i_subConc_sum_eq hT hL4 hR4 hD htriF htriLast d hcleanL hcleanR,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- Opaque constructor bundle for `mnti` sub-strips. -/
theorem exists_mnti_subStrips (hT : intTEff C r ≤ 5 * Real.pi / 6) {L4 R4 : ℕ} {wA wB : Plane}
    (hD : intLen C r = L4 + R4 + 3)
    (htriF : isTriEdge M.X C (deg3Idx C r))
    (htriLast : isTriEdge M.X C (C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) r))))
    (d : MntiCornerData C r L4 wA wB)
    (hcleanL : ∀ j, j < L4 → CleanAt C r j)
    (hcleanR : ∀ j, 1 ≤ j → j ≤ R4 → CleanAt C r (L4 + 1 + j)) :
    ∃ (cL cR : ℝ),
      cL + cR + (600 : ℝ) * ddeg ≤ intTEff C r ∧ 0 ≤ cL ∧ 0 ≤ cR ∧
      (1 ≤ L4 → ∃ ctxL : SubStripCtx C r 0 L4,
        ctxL.subConc 0 (L4 + 1) = cL ∧
        (∀ j : Fin (L4 + 1), ctxL.τ j = if j.val < L4 then intConc C r j.val else mid5GapL C r (L4 + 1) wA) ∧
        (∀ i : Fin L4, ctxL.U i = if i.val + 1 < L4 then v10Upper C r (i.val + 1) else (v10Upper C r (i.val + 1)).erase wA)) ∧
      (1 ≤ R4 → ∃ ctxR : SubStripCtx C r (L4 + 1) R4,
        ctxR.subConc 0 (R4 + 1) = cR ∧
        (∀ j : Fin (R4 + 1), ctxR.τ j = if j.val = 0 then mid5GapR C r (L4 + 2) wB else intConc C r (L4 + 1 + j.val)) ∧
        (∀ i : Fin R4, ctxR.U i = if i.val = 0 then (v10Upper C r (L4 + 2)).erase wB else v10Upper C r (L4 + 1 + i.val + 1))) := by
  refine ⟨if hL : 1 ≤ L4 then (SubStripCtx.ofMntiLeft hT hL d hcleanL).subConc 0 (L4 + 1) else 0,
    if hR : 1 ≤ R4 then (SubStripCtx.ofMntiRight hT hR hD d hcleanR).subConc 0 (R4 + 1) else 0,
    mnti_subConc_sum_le hT hD htriF htriLast d hcleanL hcleanR,
    by split_ifs; exact subStrip_subConc_nonneg _; exact le_rfl,
    by split_ifs; exact subStrip_subConc_nonneg _; exact le_rfl,
    fun hL => ⟨SubStripCtx.ofMntiLeft hT hL d hcleanL, by simp [hL], fun _ => rfl, fun _ => rfl⟩,
    fun hR => ⟨SubStripCtx.ofMntiRight hT hR hD d hcleanR, by simp [hR], fun _ => rfl, fun _ => rfl⟩⟩

/-! ### Part 1: Corner `(tri4, tri4)` classifiers (`S3_hi` corner, `m5i`, `mnti`) -/

/-- Shared `S3_hi` realization helper from an explicit `S3HiSem` body and `V9Cert`. -/
private theorem realize_s3Hi_plain {cid : ℕ} {flL flR : V10FlankMeta}
    (hmeta : V10CanonHasMeta cid (-300) flL flR 1 1 true true)
    (hdmin : (V10ExpectedMeta cid).dMin = 3)
    (hcid_mem : cid ∈ ([352, 353, 354, 355, 357, 359, 361] : List ℕ))
    {sL sR : ℝ} {V U : Finset Plane}
    (hcert : V9Cert C r (-300) flL.tag flR.tag sL sR V U)
    (hD : 3 ≤ intLen C r) (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hflags : IntervalFlags C r false true true)
    (hLA : LeftAnchorOK C r) (hRA : RightAnchorOK C r)
    (hsem : S3HiSem C r cid) :
    ∃ q : V10ClassRecord, V10RealizedRecord C r q ∧ NodeSemanticsV10 C r q.cls.nodeId :=
  realize_hasMeta_sem hmeta hcert hT hflags (by omega) (fun _ => hLA) (fun _ => hRA)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨hcid_mem, hsem⟩)))))))))))

/-- Shared corner `S3_hi` classifier (`m5i` and `mnti` when one clean side spends `300 * ddeg`). -/
private theorem classify_corner_s3Hi {tag : FamilyTag} (hfam : IntervalNodeFamily C r tag)
    (h0 : tag.baseW = 0)
    (hD3 : 3 ≤ intLen C r) (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hflags : IntervalFlags C r false true true)
    (hLA : LeftAnchorOK C r) (hRA : RightAnchorOK C r)
    {L4 R4 : ℕ} {cL cR : ℝ} (hsum : cL + cR + (600 : ℝ) * ddeg ≤ intTEff C r)
    (lf rf : Bool)
    (hLF : lf = true → 2 ≤ L4 ∧ LFreeAt C r)
    (hRF : rf = true → 2 ≤ R4 ∧ RFreeAt C r (intLen C r - 3))
    (hL_bound : (if lf then intConc C r 0 + intConc C r 1 else 0) +
      (if rf then intConc C r (intLen C r - 3) + intConc C r (intLen C r - 2) else 0) +
      (300 : ℝ) * ddeg ≤ cL + cR)
    (r1tCond : Prop)
    (hr1t_cert : r1tCond → ∃ sR : ℝ,
      V9Cert C r (-300) .none (.oneTau 335) 0 sR ∅ (apexUpper C r (intLen C r - 3)))
    (hsem : ∀ cid, cid ∈ ([352, 353, 354, 357, 359, 361] : List ℕ) →
      ((cid = 359 ∨ cid = 361) ↔ lf = true) →
      ((cid = 357 ∨ cid = 361) ↔ rf = true) →
      ((cid = 352 ∨ cid = 353 ∨ cid = 354) →
        lf = false ∧ rf = false ∧
        (cid = 353 ↔ 4 ≤ L4 ∧ L1TauAt C r) ∧
        (cid = 354 ↔ ¬ (4 ≤ L4 ∧ L1TauAt C r) ∧ r1tCond)) →
      S3HiSem C r cid) :
    ∃ q : V10ClassRecord, V10RealizedRecord C r q ∧ NodeSemanticsV10 C r q.cls.nodeId := by
  classical
  have hm := s3HiCanon_meta
  have hturn_eq : intervalTurn C r = (600 : ℝ) * ddeg - intTEff C r := by
    unfold intTEff; rw [pi_div_three_eq_ddeg]; ring
  cases lf with
  | true =>
    obtain ⟨_, hLF'⟩ := hLF rfl
    have hslL_nn : 0 ≤ intConc C r 0 + intConc C r 1 :=
      add_nonneg (cleanAt_conc_nonneg hLF'.1) (cleanAt_conc_nonneg hLF'.2.1)
    cases rf with
    | true =>
      obtain ⟨_, hRF'⟩ := hRF rfl
      have hslR_nn : 0 ≤ intConc C r (intLen C r - 3) + intConc C r (intLen C r - 2) :=
        add_nonneg (cleanAt_conc_nonneg hRF'.2.1)
          (cleanAt_conc_nonneg (by simpa only [show intLen C r - 3 + 1 = intLen C r - 2 by omega] using hRF'.2.2.1))
      have hcert : V9Cert C r (-300) .plain .plain (intConc C r 0 + intConc C r 1)
          (intConc C r (intLen C r - 3) + intConc C r (intLen C r - 2))
          (apexUpper C r 0) (apexUpper C r (intLen C r - 3)) :=
        ⟨⟨hslL_nn, hslR_nn, by simp only [ite_true] at hL_bound; push_cast; linarith⟩,
          lFlankOKV9_free hLF' le_rfl,
          by simpa only [show intLen C r - 3 + 1 = intLen C r - 2 by omega] using
            rFlankOKV9_free hRF' le_rfl⟩
      exact realize_s3Hi_plain hm.2.2.2.2.2.2.1 hm.2.2.2.2.2.2.2 (by decide) hcert hD3 hT hflags hLA hRA
        (hsem 361 (by decide) (by decide) (by decide) (fun h => absurd h (by decide)))
    | false =>
      have hcert : V9Cert C r (-300) .plain .none (intConc C r 0 + intConc C r 1) 0
          (apexUpper C r 0) ∅ :=
        ⟨⟨hslL_nn, le_rfl, by simp only [ite_true, Bool.false_eq_true, ite_false] at hL_bound; push_cast; linarith⟩,
          lFlankOKV9_free hLF' le_rfl, trivial⟩
      exact realize_s3Hi_plain hm.2.2.2.2.2.1.1 hm.2.2.2.2.2.1.2 (by decide) hcert hD3 hT hflags hLA hRA
        (hsem 359 (by decide) (by decide) (by decide) (fun h => absurd h (by decide)))
  | false =>
    cases rf with
    | true =>
      obtain ⟨_, hRF'⟩ := hRF rfl
      have hslR_nn : 0 ≤ intConc C r (intLen C r - 3) + intConc C r (intLen C r - 2) :=
        add_nonneg (cleanAt_conc_nonneg hRF'.2.1)
          (cleanAt_conc_nonneg (by simpa only [show intLen C r - 3 + 1 = intLen C r - 2 by omega] using hRF'.2.2.1))
      have hcert : V9Cert C r (-300) .none .plain 0
          (intConc C r (intLen C r - 3) + intConc C r (intLen C r - 2))
          ∅ (apexUpper C r (intLen C r - 3)) :=
        ⟨⟨le_rfl, hslR_nn, by simp only [Bool.false_eq_true, ite_false, ite_true] at hL_bound; push_cast; linarith⟩,
          trivial,
          by simpa only [show intLen C r - 3 + 1 = intLen C r - 2 by omega] using
            rFlankOKV9_free hRF' le_rfl⟩
      exact realize_s3Hi_plain hm.2.2.2.2.1.1 hm.2.2.2.2.1.2 (by decide) hcert hD3 hT hflags hLA hRA
        (hsem 357 (by decide) (by decide) (by decide) (fun h => absurd h (by decide)))
    | false =>
      by_cases hL1 : 4 ≤ L4 ∧ L1TauAt C r
      · have hcert := s3_hi_L1tau_cert hfam hL1.2 (RFlankV9.none 4) (IntCreditV9.none 4) le_rfl le_rfl
          (by rw [h0]; push_cast; linarith [ddeg_pos])
        exact realize_s3Hi_plain hm.2.1.1 hm.2.1.2 (by decide)
          (by simpa [V10FlankMeta.tag] using hcert) hD3 hT hflags hLA hRA
          (hsem 353 (by decide) (by decide) (by decide) (fun _ =>
            ⟨rfl, rfl, ⟨fun _ => hL1, fun _ => rfl⟩,
              ⟨fun h => absurd h (by decide), fun h => absurd hL1 h.1⟩⟩))
      · by_cases hR1 : r1tCond
        · obtain ⟨sR, hcert⟩ := hr1t_cert hR1
          exact realize_s3Hi_plain hm.2.2.1.1 hm.2.2.1.2 (by decide)
            (by simpa [V10FlankMeta.tag] using hcert) hD3 hT hflags hLA hRA
            (hsem 354 (by decide) (by decide) (by decide) (fun _ =>
              ⟨rfl, rfl, ⟨fun h => absurd h (by decide), fun h => absurd h hL1⟩,
                ⟨fun _ => ⟨hL1, hR1⟩, fun _ => rfl⟩⟩))
        · have hT9 : ((900 : ℤ) : ℝ) * ddeg ≤ intTEff C r := by
            simp only [Bool.false_eq_true, ite_false] at hL_bound; push_cast; linarith
          exact realize_s3Hi_plain hm.1.1 hm.1.2 (by decide)
            (V9Cert.of_intTEff_ge 900 (by norm_num) hT9) hD3 hT hflags hLA hRA
            (hsem 352 (by decide) (by decide) (by decide) (fun _ =>
              ⟨rfl, rfl, ⟨fun h => absurd h (by decide), fun h => absurd h hL1⟩,
                ⟨fun h => absurd h (by decide), fun h => absurd h.2 hR1⟩⟩))

/-- 3. Master classifier for `m5i` (`intTEff < 1200 * ddeg`), covering both `h = 2` (Law A at 1 +
clean flanks) and corner `S3_hi` (including `R4 = 3` via `corner_s3_hi_r1tau_cert`). -/
theorem classify_m5i (hfam : IntervalNodeFamily C r .m5i)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg) :
    (∃ q : V10ClassRecord, V10RealizedRecord C r q ∧ NodeSemanticsV10 C r q.cls.nodeId) ∨
      SingleIntervalRefuted C r := by
  classical
  have hT56 := intTEff_le_five_pi_div_six hT
  have hflags : IntervalFlags C r false true true := hfam.flags_of rfl
  have htriF : isTriEdge M.X C (deg3Idx C r) := hflags.ht0.mp rfl
  have htriLast : isTriEdge M.X C (C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) r))) :=
    hflags.htL.mp rfl
  cases hfam with
  | m5i hlen c hc0 hc1 h5 htri =>
    have hfam' : IntervalNodeFamily C r .m5i := .m5i hlen c hc0 hc1 h5 htri
    set L4 := c.val
    set R4 := intLen C r - 2 - L4
    have hL4 : 1 ≤ L4 := hc0
    have hR4 : 1 ≤ R4 := by omega
    have hD : intLen C r = L4 + R4 + 2 := by omega
    have hD3 : 3 ≤ intLen C r := by omega
    have hcleanL : ∀ j, j < L4 → CleanAt C r j := fun j hj =>
      ⟨h5.2 ⟨j, by omega⟩ (fun h => by have hv : j = c.val := congrArg Fin.val h; omega),
        htri.tri (by omega), htri.tri (by omega)⟩
    have hcleanR : ∀ j, 1 ≤ j → j ≤ R4 → CleanAt C r (L4 + j) := fun j hj1 hj2 =>
      ⟨h5.2 ⟨L4 + j, by omega⟩ (fun h => by have hv : L4 + j = c.val := congrArg Fin.val h; omega),
        htri.tri (by omega), htri.tri (by omega)⟩
    have hLA : LeftAnchorOK C r := by
      have h0 := hcleanL 0 (by omega)
      exact leftAnchorOK_iff_first.mpr ⟨h0.2.2, le_of_eq h0.1⟩
    have hRA : RightAnchorOK C r := by
      have h1 := hcleanR R4 (by omega) le_rfl
      refine rightAnchorOK_iff_last.mpr ⟨?_, le_of_eq ?_⟩
      · simpa only [show L4 + R4 + 1 = intLen C r - 1 by omega] using h1.2.1
      · simpa only [show L4 + R4 + 1 = intLen C r - 1 by omega] using h1.1
    obtain ⟨u5, d⟩ := OuterV10CornerCompose.m5_corner_data_exists (C := C) (r := r) (m := L4)
      (by omega) h5.1 (htri.tri (by omega)) (htri.tri (by omega))
    obtain ⟨ctxL, ctxR, hsum, hτL, hUL, hτR, hUR⟩ :=
      exists_m5i_subStrips hT56 hL4 hR4 hD htriF htriLast d hcleanL hcleanR
    have hcL_nn := subStrip_subConc_nonneg ctxL
    have hcR_nn := subStrip_subConc_nonneg ctxR
    have hsmallL : ctxL.subConc 0 (L4 + 1) < 600 * ddeg := by push_cast at hT; linarith
    have hsmallR : ctxR.subConc 0 (R4 + 1) < 600 * ddeg := by push_cast at hT; linarith
    set sL := ctxL.subRawState (L4 - 1)
    set sR := ctxR.subRawState (R4 - 1)
    have htotL_le : sL.total ≤ 1 := ctxL.sub_raw_total_le_one hsmallL (by omega : L4 - 1 < L4)
    have htotR_le : sR.total ≤ 1 := ctxR.sub_raw_total_le_one hsmallR (by omega : R4 - 1 < R4)
    have hLF_ge2 : 2 ≤ L4 → sL.leftFree L4 = true → LFreeAt C r := fun hL2 hlf => by
      have hnb : (ctxL.subRawState 0).leftBusy = false :=
        ctxL.subRawState_leftBusy_mono hsmallL (n₂ := L4 - 1) (Nat.zero_le _) (by omega)
          (by simp only [FrozenState.leftFree, Bool.and_eq_true, Bool.not_eq_true'] at hlf; exact hlf.2)
      have hst2 : ctxL.subColState 0 = .st2 := by simpa [SubStripCtx.subRawState, frozenInit] using hnb
      have hc2 := (ctxL.sub_colState_st2_iff hsmallL (by omega : 0 < L4)).mp hst2
      rw [hUL ⟨0, by omega⟩] at hc2; dsimp only at hc2
      rw [ite_eq_left (by omega : 1 < L4), v10Upper_succ] at hc2
      exact ⟨hcleanL 0 (by omega), hcleanL 1 (by omega), by omega⟩
    have hRF_ge2 : 2 ≤ R4 → sR.rightFree R4 = true → RFreeAt C r (intLen C r - 3) := fun hR2 hrf => by
      have hst2 : ctxR.subColState (R4 - 1) = .st2 := by
        simp only [FrozenState.rightFree, Bool.and_eq_true] at hrf
        exact (ctxR.subRawState_prev (R4 - 1)).symm.trans (of_decide_eq_true hrf.1.2)
      have hc2 := (ctxR.sub_colState_st2_iff hsmallR (by omega : R4 - 1 < R4)).mp hst2
      rw [hUR ⟨R4 - 1, by omega⟩] at hc2; dsimp only at hc2
      rw [ite_eq_right (by omega : ¬ R4 - 1 = 0),
        show L4 + (R4 - 1) + 1 = intLen C r - 3 + 1 by omega, v10Upper_succ] at hc2
      exact ⟨by omega,
        by simpa only [show L4 + (R4 - 1) = intLen C r - 3 by omega] using hcleanR (R4 - 1) (by omega) (by omega),
        by simpa only [show L4 + R4 = intLen C r - 3 + 1 by omega] using hcleanR R4 (by omega) le_rfl,
        by omega⟩
    have hnotBoth : ¬ (sL.total = 1 ∧ sR.total = 1) := by
      rintro ⟨h1L, h1R⟩
      have c1 := (subStrip_subConc_ge_credit hsmallL hL4 h1L).1
      have c2 := (subStrip_subConc_ge_credit hsmallR hR4 h1R).1
      push_cast at hT; linarith
    by_cases ht0 : sL.total = 0 ∧ sR.total = 0
    · -- `h = 2`: `m5iCanon` with Law A at `L4 = 1`/`R4 = 1`
      have hLawAL : L4 = 1 → ctxL.subColState 0 = .st2 → Mid5LawAL C r u5 := fun h1 hst => by
        have hc2 := (ctxL.sub_colState_st2_iff hsmallL (by omega : 0 < L4)).mp hst
        rw [hUL ⟨0, by omega⟩] at hc2; dsimp only at hc2
        rw [ite_eq_right (by omega : ¬ 1 < L4), v10Upper_succ] at hc2
        have hu5 : u5 ∈ unitNbs M.X (ivP C r 2) := by
          have := d.hnbs; rw [h1] at this; rw [this]; simp
        exact ⟨by omega, hcleanL 0 (by omega), by simpa [h1] using d.hdeg,
          by simpa [h1] using d.htriR, hu5,
          ⟨by simpa [h1] using d.hne.1, by simpa [h1] using d.hne.2.2.1,
           by simpa [h1] using d.hne.2.2.2.1, by simpa [h1] using d.hne.2.2.2.2⟩, by omega⟩
      have hLawAR : R4 = 1 → ctxR.subColState 0 = .st2 → Mid5LawAR C r L4 u5 := fun h1 hst => by
        have hc2 := (ctxR.sub_colState_st2_iff hsmallR (by omega : 0 < R4)).mp hst
        rw [hUR ⟨0, by omega⟩] at hc2; dsimp only at hc2
        rw [ite_eq_left rfl, v10Upper_succ] at hc2
        have hu5 : u5 ∈ unitNbs M.X (ivP C r (L4 + 1)) := by rw [d.hnbs]; simp
        exact ⟨by omega, hL4, hcleanR 1 le_rfl (by omega), d.hdeg, d.htriL, hu5,
          ⟨d.hne.1, d.hne.2.2.1, d.hne.2.2.2.1, d.hne.2.2.2.2⟩, by omega⟩
      let lf : Bool := if L4 = 1 then decide (ctxL.subColState 0 = .st2) else sL.leftFree L4
      let rf : Bool := if R4 = 1 then decide (ctxR.subColState 0 = .st2) else sR.rightFree R4
      have hsub : M5iH2Matches C r lf rf L4 R4 u5 :=
        ⟨ctxL, ctxR, ⟨hsum, hτL, hUL, hτR, hUR⟩, ht0.1, ht0.2, rfl, rfl⟩
      cases hcid : m5iCanon lf rf L4 R4 with
      | none => exact Or.inr (.m5i lf rf L4 R4 u5 hfam' hL4 hR4 hD hT d hsub hcid)
      | some cid =>
        obtain ⟨hmeta, hdmin⟩ := m5iCanon_meta hcid
        have hturn_eq : intervalTurn C r = (600 : ℝ) * ddeg - intTEff C r := by
          unfold intTEff; rw [pi_div_three_eq_ddeg]; ring
        have hLside : ∃ slL V, 0 ≤ slL ∧ slL ≤ ctxL.subConc 0 (L4 + 1) ∧
            LFlankOKV9 C r (if lf then .plain else .none) slL V ∧
            (lf = true → (L4 = 1 ∧ Mid5LawAL C r u5) ∨ (2 ≤ L4 ∧ LFreeAt C r)) := by
          by_cases hlf : lf = true
          · rw [ite_eq_left hlf]
            by_cases h1 : L4 = 1
            · have hst : ctxL.subColState 0 = .st2 := by
                have := hlf; simp only [lf, ite_eq_left h1, decide_eq_true_eq] at this; exact this
              have hlaw := hLawAL h1 hst
              have hle := subStrip_subConc_ge_left_pair ctxL hL4
              rw [hτL ⟨0, by omega⟩, hτL ⟨1, by omega⟩] at hle; dsimp only at hle
              rw [ite_eq_left (by omega : 0 < L4), ite_eq_right (by omega : ¬ 1 < L4)] at hle
              have hgap_nn := (m5_corner_gaps d).1
              have h0_nn := cleanAt_conc_nonneg hlaw.hclean
              refine ⟨intConc C r 0 + mid5GapL C r 2 u5, (apexUpper C r 0).erase u5,
                by rw [← show L4 + 1 = 2 by omega]; linarith,
                by rw [← show L4 + 1 = 2 by omega]; exact hle,
                lFlankOKV9_lawA hlaw le_rfl, fun _ => Or.inl ⟨h1, hlaw⟩⟩
            · have hL2 : 2 ≤ L4 := by omega
              have hlf' : sL.leftFree L4 = true := by
                have := hlf; simp only [lf, ite_eq_right h1] at this; exact this
              have hLF := hLF_ge2 hL2 hlf'
              have hle := subStrip_subConc_ge_left_pair ctxL hL4
              rw [hτL ⟨0, by omega⟩, hτL ⟨1, by omega⟩] at hle; dsimp only at hle
              rw [ite_eq_left (by omega : 0 < L4), ite_eq_left (by omega : 1 < L4)] at hle
              exact ⟨intConc C r 0 + intConc C r 1, apexUpper C r 0,
                add_nonneg (cleanAt_conc_nonneg hLF.1) (cleanAt_conc_nonneg hLF.2.1), hle,
                lFlankOKV9_free hLF le_rfl, fun _ => Or.inr ⟨hL2, hLF⟩⟩
          · rw [ite_eq_right hlf]
            exact ⟨0, ∅, le_rfl, hcL_nn, trivial, fun h => (hlf h).elim⟩
        have hRside : ∃ slR U, 0 ≤ slR ∧ slR ≤ ctxR.subConc 0 (R4 + 1) ∧
            RFlankOKV9 C r (if rf then .plain else .none) slR U ∧
            (rf = true → (R4 = 1 ∧ Mid5LawAR C r L4 u5) ∨ (2 ≤ R4 ∧ RFreeAt C r (intLen C r - 3))) := by
          by_cases hrf : rf = true
          · rw [ite_eq_left hrf]
            by_cases h1 : R4 = 1
            · have hst : ctxR.subColState 0 = .st2 := by
                have := hrf; simp only [rf, ite_eq_left h1, decide_eq_true_eq] at this; exact this
              have hlaw := hLawAR h1 hst
              have hle := subStrip_subConc_ge_right_pair ctxR hR4
              rw [hτR ⟨R4 - 1, by omega⟩, hτR ⟨R4, by omega⟩] at hle; dsimp only at hle
              rw [ite_eq_left (by omega : R4 - 1 = 0), ite_eq_right (by omega : ¬ R4 = 0),
                show L4 + R4 = L4 + 1 by omega] at hle
              have hgap_nn := (m5_corner_gaps d).2.1
              have h1_nn := cleanAt_conc_nonneg hlaw.hclean
              exact ⟨mid5GapR C r (L4 + 1) u5 + intConc C r (L4 + 1), (apexUpper C r L4).erase u5,
                add_nonneg hgap_nn h1_nn, hle, rFlankOKV9_lawA hlaw le_rfl,
                fun _ => Or.inl ⟨h1, hlaw⟩⟩
            · have hR2 : 2 ≤ R4 := by omega
              have hrf' : sR.rightFree R4 = true := by
                have := hrf; simp only [rf, ite_eq_right h1] at this; exact this
              have hRF := hRF_ge2 hR2 hrf'
              have hle := subStrip_subConc_ge_right_pair ctxR hR4
              rw [hτR ⟨R4 - 1, by omega⟩, hτR ⟨R4, by omega⟩] at hle; dsimp only at hle
              rw [ite_eq_right (by omega : ¬ R4 - 1 = 0), ite_eq_right (by omega : ¬ R4 = 0),
                show L4 + (R4 - 1) = intLen C r - 3 by omega,
                show L4 + R4 = intLen C r - 3 + 1 by omega] at hle
              exact ⟨intConc C r (intLen C r - 3) + intConc C r (intLen C r - 3 + 1),
                apexUpper C r (intLen C r - 3),
                add_nonneg (cleanAt_conc_nonneg hRF.2.1) (cleanAt_conc_nonneg hRF.2.2.1), hle,
                rFlankOKV9_free hRF le_rfl, fun _ => Or.inr ⟨hR2, hRF⟩⟩
          · rw [ite_eq_right hrf]
            exact ⟨0, ∅, le_rfl, hcR_nn, trivial, fun h => (hrf h).elim⟩
        obtain ⟨slL, V, hslL_nn, hslL_le, hLok, hLsem⟩ := hLside
        obtain ⟨slR, U, hslR_nn, hslR_le, hRok, hRsem⟩ := hRside
        have hcert : V9Cert C r 0 (if lf then V10FlankMeta.plain else .none).tag
            (if rf then V10FlankMeta.plain else .none).tag slL slR V U := by
          have htagL : (if lf then V10FlankMeta.plain else .none).tag = if lf then .plain else .none := by
            cases lf <;> rfl
          have htagR : (if rf then V10FlankMeta.plain else .none).tag = if rf then .plain else .none := by
            cases rf <;> rfl
          rw [htagL, htagR]
          exact ⟨⟨hslL_nn, hslR_nn, by push_cast; linarith⟩, hLok, hRok⟩
        exact Or.inl (realize_hasMeta_sem hmeta hcert hT hflags (by omega) (fun _ => hLA) (fun _ => hRA)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨lf, rf, L4, R4, u5, hcid, hfam', hL4, hR4, hD, hT, d, hsub, hLsem, hRsem⟩)))))))))))
    · -- `totL + totR = 1`: corner `S3_hi`
      let lf : Bool := decide (2 ≤ L4) && sL.leftFree L4
      let rf : Bool := decide (2 ≤ R4) && sR.rightFree R4
      have hlf_iff : lf = true ↔ 2 ≤ L4 ∧ sL.leftFree L4 = true := by
        simp [lf]
      have hrf_iff : rf = true ↔ 2 ≤ R4 ∧ sR.rightFree R4 = true := by
        simp [rf]
      have hL_bound : (if lf then intConc C r 0 + intConc C r 1 else 0) +
          (if rf then intConc C r (intLen C r - 3) + intConc C r (intLen C r - 2) else 0) +
          (300 : ℝ) * ddeg ≤ ctxL.subConc 0 (L4 + 1) + ctxR.subConc 0 (R4 + 1) := by
        have hLplain : (if lf then intConc C r 0 + intConc C r 1 else 0) ≤ ctxL.subConc 0 (L4 + 1) := by
          split_ifs with h
          · obtain ⟨hL2, _⟩ := hlf_iff.mp h
            have hle := subStrip_subConc_ge_left_pair ctxL hL4
            rw [hτL ⟨0, by omega⟩, hτL ⟨1, by omega⟩] at hle; dsimp only at hle
            rw [ite_eq_left (by omega : 0 < L4), ite_eq_left (by omega : 1 < L4)] at hle; exact hle
          · exact hcL_nn
        have hRplain : (if rf then intConc C r (intLen C r - 3) + intConc C r (intLen C r - 2) else 0) ≤
            ctxR.subConc 0 (R4 + 1) := by
          split_ifs with h
          · obtain ⟨hR2, _⟩ := hrf_iff.mp h
            have hle := subStrip_subConc_ge_right_pair ctxR hR4
            rw [hτR ⟨R4 - 1, by omega⟩, hτR ⟨R4, by omega⟩] at hle; dsimp only at hle
            rw [ite_eq_right (by omega : ¬ R4 - 1 = 0), ite_eq_right (by omega : ¬ R4 = 0),
              show L4 + (R4 - 1) = intLen C r - 3 by omega,
              show L4 + R4 = intLen C r - 2 by omega] at hle; exact hle
          · exact hcR_nn
        by_cases h1L : sL.total = 1
        · have hc := subStrip_subConc_ge_credit hsmallL hL4 h1L
          have hLc : (if lf then intConc C r 0 + intConc C r 1 else 0) + (300 : ℝ) * ddeg ≤
              ctxL.subConc 0 (L4 + 1) := by
            split_ifs with h
            · obtain ⟨hL2, hlf'⟩ := hlf_iff.mp h
              have hle := hc.2.1 hlf'
              rw [hτL ⟨0, by omega⟩, hτL ⟨1, by omega⟩] at hle; dsimp only at hle
              rw [ite_eq_left (by omega : 0 < L4), ite_eq_left (by omega : 1 < L4)] at hle; exact hle
            · linarith [hc.1]
          linarith
        · have h1R : sR.total = 1 := by omega
          have hc := subStrip_subConc_ge_credit hsmallR hR4 h1R
          have hRc : (if rf then intConc C r (intLen C r - 3) + intConc C r (intLen C r - 2) else 0) +
              (300 : ℝ) * ddeg ≤ ctxR.subConc 0 (R4 + 1) := by
            split_ifs with h
            · obtain ⟨hR2, hrf'⟩ := hrf_iff.mp h
              have hle := hc.2.2 hrf'
              rw [hτR ⟨R4 - 1, by omega⟩, hτR ⟨R4, by omega⟩] at hle; dsimp only at hle
              rw [ite_eq_right (by omega : ¬ R4 - 1 = 0), ite_eq_right (by omega : ¬ R4 = 0),
                show L4 + (R4 - 1) = intLen C r - 3 by omega,
                show L4 + R4 = intLen C r - 2 by omega] at hle; linarith
            · linarith [hc.1]
          linarith
      have htot1 : (ctxL.subRawState (L4 - 1)).total + (ctxR.subRawState (R4 - 1)).total = 1 := by
        change sL.total + sR.total = 1; omega
      have hLF_s : lf = true → 2 ≤ L4 ∧ LFreeAt C r := fun h =>
        let ⟨h2, h'⟩ := hlf_iff.mp h; ⟨h2, hLF_ge2 h2 h'⟩
      have hRF_s : rf = true → 2 ≤ R4 ∧ RFreeAt C r (intLen C r - 3) := fun h =>
        let ⟨h2, h'⟩ := hrf_iff.mp h; ⟨h2, hRF_ge2 h2 h'⟩
      exact Or.inl (classify_corner_s3Hi hfam' rfl hD3 hT hflags hLA hRA (le_of_eq hsum)
        lf rf hLF_s hRF_s hL_bound
        (3 ≤ R4 ∧ ctxR.SubIsPipe2Step (R4 - 3) ∧ RFreeAt C r (intLen C r - 3))
        (fun ⟨hR3, hp2, hRF'⟩ => corner_s3_hi_r1tau_cert hR3 hD hsmallR (by linarith)
          (by rw [hτR ⟨R4, by omega⟩]; dsimp only
              rw [ite_eq_right (by omega : ¬ R4 = 0), show L4 + R4 = intLen C r - 2 by omega])
          hp2 hRF')
        (fun cid hmem hlf_c hrf_c hff_c =>
          ⟨hT, hLA, hRA, Or.inr (Or.inr (Or.inl ⟨hfam', L4, R4, u5, ctxL, ctxR, lf, rf,
            hL4, hR4, hD, d, ⟨hsum, hτL, hUL, hτR, hUR⟩, htot1, rfl, rfl,
            by intro h355; subst h355; exact absurd hmem (by decide),
            hlf_c, hrf_c, hff_c, hLF_s, hRF_s⟩))⟩))

/-- 4. Master classifier for `mnti` (`intTEff < 1200 * ddeg`), covering both `h = 2` (`mnti_lo`
and `mnti_hi` via unconditional `mnti_hi_cert_unconditional`) and corner `S3_hi`. -/
theorem classify_mnti (hfam : IntervalNodeFamily C r .mnti)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg) :
    (∃ q : V10ClassRecord, V10RealizedRecord C r q ∧ NodeSemanticsV10 C r q.cls.nodeId) ∨
      SingleIntervalRefuted C r := by
  classical
  have hT56 := intTEff_le_five_pi_div_six hT
  have hflags : IntervalFlags C r false true true := hfam.flags_of rfl
  have htriF : isTriEdge M.X C (deg3Idx C r) := hflags.ht0.mp rfl
  have htriLast : isTriEdge M.X C (C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) r))) :=
    hflags.htL.mp rfl
  obtain ⟨L4, wA, wB, d⟩ := mnti_corner_data_exists hfam
  set R4 := intLen C r - 3 - L4
  have hD : intLen C r = L4 + R4 + 3 := by have := d.hlen; omega
  have hD3 : 3 ≤ intLen C r := by omega
  have hcleanL : ∀ j, j < L4 → CleanAt C r j := by
    cases hfam with
    | mnti hlen e he0 he1 hdeg4 hnt =>
      have he_eq : e.val = L4 + 1 := by
        by_contra hne
        exact d.hnt (hnt.2 ⟨L4 + 1, by omega⟩ (fun h => hne (congrArg Fin.val h).symm))
      intro j hj
      exact ⟨hdeg4 ⟨j, by omega⟩,
        hnt.2 ⟨j + 1, by omega⟩ (fun h => by have hv : j + 1 = e.val := congrArg Fin.val h; omega),
        hnt.2 ⟨j, by omega⟩ (fun h => by have hv : j = e.val := congrArg Fin.val h; omega)⟩
  have hcleanR : ∀ j, 1 ≤ j → j ≤ R4 → CleanAt C r (L4 + 1 + j) := by
    cases hfam with
    | mnti hlen e he0 he1 hdeg4 hnt =>
      have he_eq : e.val = L4 + 1 := by
        by_contra hne
        exact d.hnt (hnt.2 ⟨L4 + 1, by omega⟩ (fun h => hne (congrArg Fin.val h).symm))
      intro j hj1 hj2
      exact ⟨hdeg4 ⟨L4 + 1 + j, by omega⟩,
        hnt.2 ⟨L4 + 1 + j + 1, by omega⟩ (fun h => by have hv : L4 + 1 + j + 1 = e.val := congrArg Fin.val h; omega),
        hnt.2 ⟨L4 + 1 + j, by omega⟩ (fun h => by have hv : L4 + 1 + j = e.val := congrArg Fin.val h; omega)⟩
  have hLA : LeftAnchorOK C r := by
    cases hfam with
    | mnti hlen e he0 he1 hdeg4 hnt =>
      exact leftAnchorOK_iff_first.mpr ⟨by rw [intVert_zero]; exact htriF, le_of_eq (hdeg4 ⟨0, by omega⟩)⟩
  have hRA : RightAnchorOK C r := by
    cases hfam with
    | mnti hlen e he0 he1 hdeg4 hnt =>
      refine rightAnchorOK_iff_last.mpr ⟨by rw [← intLastEdge_eq]; exact htriLast, le_of_eq ?_⟩
      simpa only [show intLen C r - 2 + 1 = intLen C r - 1 by omega] using hdeg4 ⟨intLen C r - 2, by omega⟩
  obtain ⟨cL, cR, hsum, hcL_nn, hcR_nn, hctxL_ex, hctxR_ex⟩ :=
    exists_mnti_subStrips hT56 hD htriF htriLast d hcleanL hcleanR
  have hcL_lt : cL < 600 * ddeg := by push_cast at hT; linarith
  have hcR_lt : cR < 600 * ddeg := by push_cast at hT; linarith
  -- Summarize left and right sub-strips uniformly for `L4 = 0` / `L4 ≥ 1` and `R4 = 0` / `R4 ≥ 1`
  have hLsum : ∃ (totL : ℕ) (lf : Bool),
      totL ≤ 1 ∧ (totL = 1 → (300 : ℝ) * ddeg ≤ cL) ∧
      (lf = true → 2 ≤ L4 ∧ LFreeAt C r) ∧
      ((if lf then intConc C r 0 + intConc C r 1 else 0) +
        (if totL = 1 then (300 : ℝ) * ddeg else 0) ≤ cL) ∧
      (L4 = 0 → totL = 0 ∧ lf = false) ∧
      (1 ≤ L4 → ∃ ctxL : SubStripCtx C r 0 L4,
        ctxL.subConc 0 (L4 + 1) = cL ∧ MntiLeftCtx C r L4 wA ctxL ∧
        (ctxL.subRawState (L4 - 1)).total = totL ∧
        lf = (decide (2 ≤ L4) && (ctxL.subRawState (L4 - 1)).leftFree L4)) := by
    by_cases hL1 : 1 ≤ L4
    · obtain ⟨ctxL, hceq, hτL, hUL⟩ := hctxL_ex hL1
      have hsm : ctxL.subConc 0 (L4 + 1) < 600 * ddeg := by rw [hceq]; exact hcL_lt
      set sL := ctxL.subRawState (L4 - 1)
      have hle := ctxL.sub_raw_total_le_one hsm (by omega : L4 - 1 < L4)
      let lf : Bool := decide (2 ≤ L4) && sL.leftFree L4
      have hlf_iff : lf = true ↔ 2 ≤ L4 ∧ sL.leftFree L4 = true := by simp [lf]
      have hLF : lf = true → 2 ≤ L4 ∧ LFreeAt C r := fun h => by
        obtain ⟨h2, hlf'⟩ := hlf_iff.mp h
        have hnb : (ctxL.subRawState 0).leftBusy = false :=
          ctxL.subRawState_leftBusy_mono hsm (n₂ := L4 - 1) (Nat.zero_le _) (by omega)
            (by simp only [FrozenState.leftFree, Bool.and_eq_true, Bool.not_eq_true'] at hlf'; exact hlf'.2)
        have hst2 : ctxL.subColState 0 = .st2 := by simpa [SubStripCtx.subRawState, frozenInit] using hnb
        have hc2 := (ctxL.sub_colState_st2_iff hsm (by omega : 0 < L4)).mp hst2
        rw [hUL ⟨0, by omega⟩] at hc2; dsimp only at hc2
        rw [ite_eq_left (by omega : 1 < L4), v10Upper_succ] at hc2
        exact ⟨h2, hcleanL 0 (by omega), hcleanL 1 (by omega), by omega⟩
      refine ⟨sL.total, lf, hle, fun ht1 => ?_, hLF, ?_, fun h0 => by omega,
        fun _ => ⟨ctxL, hceq, ⟨hτL, hUL⟩, rfl, rfl⟩⟩
      · rw [← hceq]; exact (subStrip_subConc_ge_credit hsm hL1 ht1).1
      · rw [← hceq]
        by_cases ht1 : sL.total = 1
        · have hc := subStrip_subConc_ge_credit hsm hL1 ht1
          rw [ite_eq_left ht1]
          split_ifs with h
          · obtain ⟨h2, hlf'⟩ := hlf_iff.mp h
            have h' := hc.2.1 hlf'
            rw [hτL ⟨0, by omega⟩, hτL ⟨1, by omega⟩] at h'; dsimp only at h'
            rw [ite_eq_left (by omega : 0 < L4), ite_eq_left (by omega : 1 < L4)] at h'; exact h'
          · linarith [hc.1]
        · rw [ite_eq_right ht1, add_zero]
          split_ifs with h
          · obtain ⟨h2, _⟩ := hlf_iff.mp h
            have h' := subStrip_subConc_ge_left_pair ctxL hL1
            rw [hτL ⟨0, by omega⟩, hτL ⟨1, by omega⟩] at h'; dsimp only at h'
            rw [ite_eq_left (by omega : 0 < L4), ite_eq_left (by omega : 1 < L4)] at h'; exact h'
          · exact subStrip_subConc_nonneg ctxL
    · exact ⟨0, false, by omega, fun h => by omega, (fun h => by cases h), by simpa using hcL_nn,
        fun _ => ⟨rfl, rfl⟩, fun h => by omega⟩
  have hRsum : ∃ (totR : ℕ) (rf : Bool),
      totR ≤ 1 ∧ (totR = 1 → (300 : ℝ) * ddeg ≤ cR) ∧
      (rf = true → 2 ≤ R4 ∧ RFreeAt C r (intLen C r - 3)) ∧
      ((if rf then intConc C r (intLen C r - 3) + intConc C r (intLen C r - 2) else 0) +
        (if totR = 1 then (300 : ℝ) * ddeg else 0) ≤ cR) ∧
      (R4 = 0 → totR = 0 ∧ rf = false) ∧
      (1 ≤ R4 → ∃ ctxR : SubStripCtx C r (L4 + 1) R4,
        ctxR.subConc 0 (R4 + 1) = cR ∧ MntiRightCtx C r L4 R4 wB ctxR ∧
        (ctxR.subRawState (R4 - 1)).total = totR ∧
        rf = (decide (2 ≤ R4) && (ctxR.subRawState (R4 - 1)).rightFree R4)) := by
    by_cases hR1 : 1 ≤ R4
    · obtain ⟨ctxR, hceq, hτR, hUR⟩ := hctxR_ex hR1
      have hsm : ctxR.subConc 0 (R4 + 1) < 600 * ddeg := by rw [hceq]; exact hcR_lt
      set sR := ctxR.subRawState (R4 - 1)
      have hle := ctxR.sub_raw_total_le_one hsm (by omega : R4 - 1 < R4)
      let rf : Bool := decide (2 ≤ R4) && sR.rightFree R4
      have hrf_iff : rf = true ↔ 2 ≤ R4 ∧ sR.rightFree R4 = true := by simp [rf]
      have hRF : rf = true → 2 ≤ R4 ∧ RFreeAt C r (intLen C r - 3) := fun h => by
        obtain ⟨h2, hrf'⟩ := hrf_iff.mp h
        have hst2 : ctxR.subColState (R4 - 1) = .st2 := by
          simp only [FrozenState.rightFree, Bool.and_eq_true] at hrf'
          exact (ctxR.subRawState_prev (R4 - 1)).symm.trans (of_decide_eq_true hrf'.1.2)
        have hc2 := (ctxR.sub_colState_st2_iff hsm (by omega : R4 - 1 < R4)).mp hst2
        rw [hUR ⟨R4 - 1, by omega⟩] at hc2; dsimp only at hc2
        rw [ite_eq_right (by omega : ¬ R4 - 1 = 0),
          show L4 + 1 + (R4 - 1) + 1 = intLen C r - 3 + 1 by omega, v10Upper_succ] at hc2
        exact ⟨h2, by omega,
          by simpa only [show L4 + 1 + (R4 - 1) = intLen C r - 3 by omega] using hcleanR (R4 - 1) (by omega) (by omega),
          by simpa only [show L4 + 1 + R4 = intLen C r - 3 + 1 by omega] using hcleanR R4 (by omega) le_rfl,
          by omega⟩
      refine ⟨sR.total, rf, hle, fun ht1 => ?_, hRF, ?_, fun h0 => by omega,
        fun _ => ⟨ctxR, hceq, ⟨hτR, hUR⟩, rfl, rfl⟩⟩
      · rw [← hceq]; exact (subStrip_subConc_ge_credit hsm hR1 ht1).1
      · rw [← hceq]
        by_cases ht1 : sR.total = 1
        · have hc := subStrip_subConc_ge_credit hsm hR1 ht1
          rw [ite_eq_left ht1]
          split_ifs with h
          · obtain ⟨h2, hrf'⟩ := hrf_iff.mp h
            have h' := hc.2.2 hrf'
            rw [hτR ⟨R4 - 1, by omega⟩, hτR ⟨R4, by omega⟩] at h'; dsimp only at h'
            rw [ite_eq_right (by omega : ¬ R4 - 1 = 0), ite_eq_right (by omega : ¬ R4 = 0),
              show L4 + 1 + (R4 - 1) = intLen C r - 3 by omega,
              show L4 + 1 + R4 = intLen C r - 2 by omega] at h'; linarith
          · linarith [hc.1]
        · rw [ite_eq_right ht1, add_zero]
          split_ifs with h
          · obtain ⟨h2, _⟩ := hrf_iff.mp h
            have h' := subStrip_subConc_ge_right_pair ctxR hR1
            rw [hτR ⟨R4 - 1, by omega⟩, hτR ⟨R4, by omega⟩] at h'; dsimp only at h'
            rw [ite_eq_right (by omega : ¬ R4 - 1 = 0), ite_eq_right (by omega : ¬ R4 = 0),
              show L4 + 1 + (R4 - 1) = intLen C r - 3 by omega,
              show L4 + 1 + R4 = intLen C r - 2 by omega] at h'; exact h'
          · exact subStrip_subConc_nonneg ctxR
    · exact ⟨0, false, by omega, fun h => by omega, (fun h => by cases h), by simpa using hcR_nn,
        fun _ => ⟨rfl, rfl⟩, fun h => by omega⟩
  obtain ⟨totL, lf, hleL, hc1L, hLF, hLb, hL0, hLctx⟩ := hLsum
  obtain ⟨totR, rf, hleR, hc1R, hRF, hRb, hR0, hRctx⟩ := hRsum
  by_cases ht0 : totL = 0 ∧ totR = 0
  · let is33 : Bool := decide (IsOnly33 C r L4 wA wB)
    have h33_iff : is33 = true ↔ IsOnly33 C r L4 wA wB := by simp [is33]
    have hsub : MntiH2Matches C r lf rf L4 R4 wA wB :=
      ⟨fun h => (hL0 h).2,
        fun h => let ⟨ctxL, _, hM, htot, hlf⟩ := hLctx h; ⟨ctxL, hM, htot.trans ht0.1, hlf⟩,
        fun h => (hR0 h).2,
        fun h => let ⟨ctxR, _, hM, htot, hrf⟩ := hRctx h; ⟨ctxR, hM, htot.trans ht0.2, hrf⟩⟩
    cases hcid : mntiCanon is33 lf rf L4 R4 with
    | none => exact Or.inr (.mnti is33 lf rf L4 R4 wA wB hfam hD hT d h33_iff hsub hcid)
    | some cid =>
      obtain ⟨hmeta, hdmin⟩ := mntiCanon_meta hcid
      -- Build LFlankV9 and RFlankV9 avoiding corner `[L4, L4 + 2)`
      have hcert_ex : ∃ sL sR V U,
          V9Cert C r (if is33 then -259 else 0)
            (if lf then V10FlankMeta.plain else .none).tag
            (if rf then V10FlankMeta.plain else .none).tag sL sR V U := by
        have hmk : ∀ {tL tR lenL loR lenR eL aL eR aR V U},
            (hL : LFlankV9 C r tL lenL eL aL 0 V) → (hR : RFlankV9 C r tR loR lenR eR aR 0 U) →
            lenL ≤ L4 → L4 + 2 ≤ loR →
            V9Cert C r (if is33 then -259 else 0) tL tR (expo eL 0) (expo eR 0) V U := by
          intro tL tR lenL loR lenR eL aL eR aR V U hL hR hLm hmR
          cases h33b : is33 with
          | true => exact mnti_hi_cert_unconditional hfam d (h33_iff.mp h33b) hL hR hLm hmR
          | false => exact mnti_lo_cert hfam hL hR (by omega)
        cases hlf : lf with
        | true =>
          obtain ⟨hL2, hLF'⟩ := hLF hlf
          cases hrf : rf with
          | true =>
            obtain ⟨hR2, hRF'⟩ := hRF hrf
            exact ⟨_, _, _, _, hmk (LFlankV9.free hLF') (RFlankV9.free hRF') hL2 (by omega)⟩
          | false =>
            exact ⟨_, _, _, _, hmk (LFlankV9.free hLF') (RFlankV9.none (L4 + 2)) hL2 le_rfl⟩
        | false =>
          cases hrf : rf with
          | true =>
            obtain ⟨hR2, hRF'⟩ := hRF hrf
            exact ⟨_, _, _, _, hmk LFlankV9.none (RFlankV9.free hRF') (Nat.zero_le _) (by omega)⟩
          | false =>
            exact ⟨_, _, _, _, hmk LFlankV9.none (RFlankV9.none (L4 + 2)) (Nat.zero_le _) le_rfl⟩
      obtain ⟨sL, sR, V, U, hcert⟩ := hcert_ex
      exact Or.inl (realize_hasMeta_sem hmeta hcert hT hflags (by omega) (fun _ => hLA) (fun _ => hRA)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨is33, lf, rf, L4, R4, wA, wB, hcid, hfam, hD, hT, d, h33_iff, hsub, hLF, hRF⟩))))))))))))
  · -- `totL + totR = 1`: corner `S3_hi`
    have hnotBoth : ¬ (totL = 1 ∧ totR = 1) := by
      rintro ⟨h1L, h1R⟩
      have c1 := hc1L h1L
      have c2 := hc1R h1R
      push_cast at hT; linarith
    have htot1 : totL + totR = 1 := by omega
    have hL_bound : (if lf then intConc C r 0 + intConc C r 1 else 0) +
        (if rf then intConc C r (intLen C r - 3) + intConc C r (intLen C r - 2) else 0) +
        (300 : ℝ) * ddeg ≤ cL + cR := by
      have h1 : totL = 1 ∨ totR = 1 := by omega
      rcases h1 with hL1 | hR1
      · rw [ite_eq_left hL1] at hLb
        have hR0 : (if rf then intConc C r (intLen C r - 3) + intConc C r (intLen C r - 2) else 0) ≤ cR := by
          split_ifs at hRb ⊢ <;> linarith [ddeg_pos]
        linarith
      · rw [ite_eq_left hR1] at hRb
        have hL0 : (if lf then intConc C r 0 + intConc C r 1 else 0) ≤ cL := by
          split_ifs at hLb ⊢ <;> linarith [ddeg_pos]
        linarith
    exact Or.inl (classify_corner_s3Hi hfam rfl hD3 hT hflags hLA hRA hsum lf rf hLF hRF hL_bound
      (∃ ctxR : SubStripCtx C r (L4 + 1) R4, MntiRightCtx C r L4 R4 wB ctxR ∧
        3 ≤ R4 ∧ ctxR.SubIsPipe2Step (R4 - 3) ∧ RFreeAt C r (intLen C r - 3))
      (fun ⟨ctxR', hMntiR', hR3, hp2, hRF'⟩ => by
        obtain ⟨ctxR0, hcR0, hMntiR0, _, _⟩ := hRctx (by omega)
        have hsubEq : ctxR'.subConc 0 (R4 + 1) = cR := by
          rw [← hcR0]; unfold SubStripCtx.subConc
          apply Finset.sum_congr rfl; intro j _
          split_ifs <;> simp [hMntiR'.1 j, hMntiR0.1 j]
        exact corner_s3_hi_r1tau_cert hR3 (by omega) (by rw [hsubEq]; exact hcR_lt)
          (by rw [hsubEq]; linarith)
          (by rw [hMntiR'.1 ⟨R4, by omega⟩]; dsimp only
              rw [ite_eq_right (by omega : ¬ R4 = 0), show L4 + 1 + R4 = intLen C r - 2 by omega])
          hp2 hRF')
      (fun cid hmem hlf_c hrf_c hff_c =>
        ⟨hT, hLA, hRA, Or.inr (Or.inr (Or.inr ⟨hfam, L4, R4, wA, wB, totL, totR, lf, rf,
          hD, d, htot1, hL0,
          fun h => let ⟨ctxL, _, hM, htot, hlf⟩ := hLctx h; ⟨ctxL, hM, htot, hlf⟩,
          hR0,
          fun h => let ⟨ctxR, _, hM, htot, hrf⟩ := hRctx h; ⟨ctxR, hM, htot, hrf⟩,
          by intro h355; subst h355; exact absurd hmem (by decide),
          hlf_c, hrf_c, hff_c, hLF, hRF⟩))⟩))

/-! ### Part 2: Master clean-strip classifier (`classify_cleanStrip`) -/

/-- Emit an `S3_hi` clean-strip node (`361/359/357/352`) from an interior `900 * ddeg` credit
strictly disjoint from any exposed free flanks. -/
private theorem emit_clean_s3Hi_plain (hS : CleanStrip C r) (hD : 3 ≤ intLen C r)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hflags : IntervalFlags C r false true true)
    (hLA : LeftAnchorOK C r) (hRA : RightAnchorOK C r)
    (lf rf : Bool)
    (hLF : lf = true → LFreeAt C r)
    (hRF : rf = true → RFreeAt C r (intLen C r - 3))
    {lo len : ℕ} (hcred : IntCreditV9 C r lo len (900 * ddeg))
    (hL : lf = true → 2 ≤ lo) (hR : rf = true → lo + len ≤ intLen C r - 3)
    (hRle : lo + len ≤ intLen C r - 1)
    (hsem : ∀ cid, cid ∈ ([352, 357, 359, 361] : List ℕ) →
      ((cid = 359 ∨ cid = 361) ↔ lf = true) →
      ((cid = 357 ∨ cid = 361) ↔ rf = true) →
      S3HiSem C r cid) :
    ∃ q : V10ClassRecord, V10RealizedRecord C r q ∧ NodeSemanticsV10 C r q.cls.nodeId := by
  have hm := s3HiCanon_meta
  have hfam := cleanStrip_family hS (by omega)
  have hW : ((FamilyTag.cleanStrip.baseW : ℤ) : ℝ) * ddeg - (900 : ℝ) * ddeg ≤ -((300 : ℝ) * ddeg) := by
    simp only [FamilyTag.baseW]; push_cast; linarith
  cases lf with
  | true =>
    cases rf with
    | true =>
      have hcert := s3_hi_cert hfam (LFlankV9.free (hLF rfl)) (RFlankV9.free (hRF rfl))
        hcred (hL rfl) (hR rfl) hW
      exact realize_s3Hi_plain hm.2.2.2.2.2.2.1 hm.2.2.2.2.2.2.2 (by decide) hcert hD hT hflags hLA hRA
        (hsem 361 (by decide) (by decide) (by decide))
    | false =>
      have hcert := s3_hi_cert hfam (LFlankV9.free (hLF rfl)) (RFlankV9.none (intLen C r - 1))
        hcred (hL rfl) hRle hW
      exact realize_s3Hi_plain hm.2.2.2.2.2.1.1 hm.2.2.2.2.2.1.2 (by decide) hcert hD hT hflags hLA hRA
        (hsem 359 (by decide) (by decide) (by decide))
  | false =>
    cases rf with
    | true =>
      have hcert := s3_hi_cert hfam LFlankV9.none (RFlankV9.free (hRF rfl))
        hcred (Nat.zero_le _) (hR rfl) hW
      exact realize_s3Hi_plain hm.2.2.2.2.1.1 hm.2.2.2.2.1.2 (by decide) hcert hD hT hflags hLA hRA
        (hsem 357 (by decide) (by decide) (by decide))
    | false =>
      have hcert := s3_hi_cert hfam LFlankV9.none (RFlankV9.none (intLen C r - 1))
        hcred (Nat.zero_le _) hRle hW
      exact realize_s3Hi_plain hm.1.1 hm.1.2 (by decide) hcert hD hT hflags hLA hRA
        (hsem 352 (by decide) (by decide) (by decide))

/-- Helper for `S3_hi` Case B (`¬lf ∧ ¬rf`): routes disjoint `L1TauAt`/`R1TauAt`/`LR1tau`
via `s3_hi_*1tau_cert` + `IntCreditV9.col3` (`600 * ddeg`), else `352`. -/
private theorem emit_caseB_ff (hS : CleanStrip C r) (hD : 3 ≤ intLen C r)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hflags : IntervalFlags C r false true true)
    (hLA : LeftAnchorOK C r) (hRA : RightAnchorOK C r)
    {m_anc : ℕ} (hm_lt : m_anc < intLen C r - 2) (hcol3 : Col3At C r m_anc)
    (hT9 : ((900 : ℤ) : ℝ) * ddeg ≤ intTEff C r) :
    ∃ q : V10ClassRecord, V10RealizedRecord C r q ∧ NodeSemanticsV10 C r q.cls.nodeId := by
  classical
  have hm := s3HiCanon_meta
  have hfam := cleanStrip_family hS (by omega)
  have hc3 : IntCreditV9 C r m_anc 2 (600 * ddeg) := IntCreditV9.col3 hcol3 (by omega)
  by_cases hL1 : 4 ≤ m_anc ∧ L1TauAt C r
  · by_cases hR1 : m_anc + 2 ≤ intLen C r - 5 ∧ R1TauAt C r (intLen C r - 5)
    · have hcert := s3_hi_LR1tau_cert hfam hL1.2 hR1.2 hc3 hL1.1 hR1.1
        (by simp only [FamilyTag.baseW]; push_cast; linarith [ddeg_pos])
      exact realize_s3Hi_plain hm.2.2.2.1.1 hm.2.2.2.1.2 (by decide)
        (by simpa [V10FlankMeta.tag] using hcert) hD hT hflags hLA hRA
        ⟨hT, hLA, hRA, Or.inr (Or.inl ⟨hS, hD, m_anc, false, false, hm_lt, hcol3,
          by decide, by decide,
          fun _ => ⟨rfl, rfl, ⟨fun _ => hL1, fun _ => Or.inr rfl⟩, ⟨fun _ => hR1, fun _ => Or.inr rfl⟩⟩,
          fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun _ => hL1, fun _ => hR1⟩)⟩
    · have hcert := s3_hi_L1tau_cert hfam hL1.2 (RFlankV9.none (intLen C r - 1)) hc3 hL1.1
        (by omega) (by simp only [FamilyTag.baseW]; push_cast; linarith [ddeg_pos])
      exact realize_s3Hi_plain hm.2.1.1 hm.2.1.2 (by decide)
        (by simpa [V10FlankMeta.tag] using hcert) hD hT hflags hLA hRA
        ⟨hT, hLA, hRA, Or.inr (Or.inl ⟨hS, hD, m_anc, false, false, hm_lt, hcol3,
          by decide, by decide,
          fun _ => ⟨rfl, rfl, ⟨fun _ => hL1, fun _ => Or.inl rfl⟩,
            ⟨fun h => absurd h (by decide), fun h => absurd h hR1⟩⟩,
          fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun _ => hL1, fun h => absurd h (by decide)⟩)⟩
  · by_cases hR1 : m_anc + 2 ≤ intLen C r - 5 ∧ R1TauAt C r (intLen C r - 5)
    · have hcert := s3_hi_R1tau_cert hfam LFlankV9.none hR1.2 hc3 (Nat.zero_le _) hR1.1
        (by simp only [FamilyTag.baseW]; push_cast; linarith [ddeg_pos])
      exact realize_s3Hi_plain hm.2.2.1.1 hm.2.2.1.2 (by decide)
        (by simpa [V10FlankMeta.tag] using hcert) hD hT hflags hLA hRA
        ⟨hT, hLA, hRA, Or.inr (Or.inl ⟨hS, hD, m_anc, false, false, hm_lt, hcol3,
          by decide, by decide,
          fun _ => ⟨rfl, rfl, ⟨fun h => absurd h (by decide), fun h => absurd h hL1⟩,
            ⟨fun _ => hR1, fun _ => Or.inl rfl⟩⟩,
          fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun h => absurd h (by decide), fun _ => hR1⟩)⟩
    · exact realize_s3Hi_plain hm.1.1 hm.1.2 (by decide)
        (V9Cert.of_intTEff_ge 900 (by norm_num) hT9) hD hT hflags hLA hRA
        ⟨hT, hLA, hRA, Or.inr (Or.inl ⟨hS, hD, m_anc, false, false, hm_lt, hcol3,
          by decide, by decide,
          fun _ => ⟨rfl, rfl, ⟨fun h => absurd h (by decide), fun h => absurd h hL1⟩,
            ⟨fun h => absurd h (by decide), fun h => absurd h hR1⟩⟩,
          fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun h => absurd h (by decide), fun h => absurd h (by decide)⟩)⟩

/-- Refined single-interval refutation predicate attaching the `¬ ∃ k_b, IsTwoBangStep ...`
guard already established by `classify_cleanStrip_caseA` on every `ch2A` (`s.total = 2`) hole/tail. -/
def SingleIntervalRefutedStrict (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : Prop :=
  SingleIntervalRefuted C r ∧
    (CleanStrip C r → 3 ≤ intLen C r →
      (∀ m < intLen C r - 2, v10ColState C r (m + 1) ≠ .st3) →
      (v10RawState C r (intLen C r - 3)).total = 2 →
      ¬ ∃ k_b, IsTwoBangStep C r k_b ∧ 2 ≤ k_b ∧ 1 ≤ (v10RawState C r (k_b - 2)).total)

private lemma singleIntervalRefutedStrict_of_nonCh2A {h : SingleIntervalRefuted C r}
    (hnot : ¬ (CleanStrip C r ∧ 3 ≤ intLen C r ∧
      (∀ m < intLen C r - 2, v10ColState C r (m + 1) ≠ .st3) ∧
      (v10RawState C r (intLen C r - 3)).total = 2)) :
    SingleIntervalRefutedStrict C r :=
  ⟨h, fun hS hD hno3 htot => (hnot ⟨hS, hD, hno3, htot⟩).elim⟩

private lemma not_cleanStrip_of_refuted_family {tag : FamilyTag} (hfam : IntervalNodeFamily C r tag)
    (hne : tag = .A5 ∨ tag = .Ant ∨ tag = .m5e ∨ tag = .mnte ∨ tag = .m5i ∨ tag = .mnti) :
    ¬ CleanStrip C r := by
  intro hS
  cases hfam with
  | A5 hlen c _ h5 _ | m5e hlen c _ h5 _ | m5i hlen c _ _ h5 _ =>
    have h4 := hS.hdeg (c.val + 1) (by omega) (by omega)
    have h5' := h5.1
    change (unitNbs M.X (C.poly.v (intVert C r (c.val + 1)))).card = 5 at h5'
    change (unitNbs M.X (C.poly.v (intVert C r (c.val + 1)))).card = 4 at h4
    omega
  | Ant hlen e _ _ hnt | mnte hlen e _ _ hnt | mnti hlen e _ _ _ hnt =>
    exact hnt.1 (hS.htri e.val e.isLt)
  | _ => rcases hne with h | h | h | h | h | h <;> cases h

/-- Helper for `clean_h1` (`s.total = 1`): emits `cleanH1Canon cls D`, else falls back to
`ch2ACanon .r01 D` when `600 * ddeg ≤ intTEff`, else `SingleIntervalRefutedStrict`. -/
private theorem emit_clean_h1 (hS : CleanStrip C r) (hD : 3 ≤ intLen C r)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hno3 : ∀ m < intLen C r - 2, v10ColState C r (m + 1) ≠ .st3)
    (htot : (v10RawState C r (intLen C r - 3)).total = 1)
    (hflags : IntervalFlags C r false true true)
    (hLA : LeftAnchorOK C r) (hRA : RightAnchorOK C r)
    (cls : H1Cls) (hcls : H1ClsMatches C r cls) {sL sR : ℝ} {V U : Finset Plane}
    (hcert : V9Cert C r cls.W cls.flL.tag cls.flR.tag sL sR V U)
    (hLF : cls.flL = .plain → LFreeAt C r)
    (hRF : cls.flR = .plain → RFreeAt C r (intLen C r - 3))
    (hL1t : cls = .L_1tau → L1TauAt C r)
    (hR1t : cls = .R_1tau → 5 ≤ intLen C r ∧ R1TauAt C r (intLen C r - 5)) :
    (∃ q : V10ClassRecord, V10RealizedRecord C r q ∧ NodeSemanticsV10 C r q.cls.nodeId) ∨
      SingleIntervalRefutedStrict C r := by
  cases hcid : cleanH1Canon cls (intLen C r) with
  | some cid =>
    obtain ⟨hmeta, hdmin⟩ := cleanH1Canon_meta hcid
    exact Or.inl (realize_hasMeta_sem hmeta hcert hT hflags hdmin (fun _ => hLA) (fun _ => hRA)
      (Or.inr (Or.inr (Or.inl ⟨cls, hcid, hS, hD, hT, hno3, by omega, hcls, hLF, hRF, hL1t, hR1t⟩))))
  | none =>
    by_cases hT6 : ((600 : ℤ) : ℝ) * ddeg ≤ intTEff C r
    · cases hc2 : ch2ACanon .r01 (intLen C r) with
      | some cid =>
        obtain ⟨hmeta, hdmin⟩ := ch2ACanon_meta hc2
        exact Or.inl (realize_hasMeta_sem hmeta (V9Cert.of_intTEff_ge 600 (by decide) hT6)
          hT hflags hdmin (fun _ => hLA) (fun _ => hRA)
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨.r01, hc2, hS, hD, hT, hno3, by omega, ⟨htot, hT6⟩,
            fun h => absurd h (by decide), fun h => absurd h (by decide),
            fun h => absurd h (by decide), fun h => absurd h (by decide)⟩)))))
      | none => exact Or.inr (singleIntervalRefutedStrict_of_nonCh2A
          (h := .clean_h1 cls hS hD hT hno3 (by omega) hcls (Or.inr hc2) hcid)
          (fun h => by have := h.2.2.2; omega))
    · push Not at hT6
      exact Or.inr (singleIntervalRefutedStrict_of_nonCh2A
        (h := .clean_h1 cls hS hD hT hno3 (by omega) hcls (Or.inl hT6) hcid)
        (fun h => by have := h.2.2.2; omega))

/-- Helper for `ch2A` (`s.total ≤ 2`): emits `ch2ACanon cls D`, else `SingleIntervalRefutedStrict`. -/
private theorem emit_ch2A (hS : CleanStrip C r) (hD : 3 ≤ intLen C r)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hno3 : ∀ m < intLen C r - 2, v10ColState C r (m + 1) ≠ .st3)
    (htot : (v10RawState C r (intLen C r - 3)).total ≤ 2)
    (hno2b : ¬ ∃ k_b, IsTwoBangStep C r k_b ∧ 2 ≤ k_b ∧ 1 ≤ (v10RawState C r (k_b - 2)).total)
    (hflags : IntervalFlags C r false true true)
    (hLA : LeftAnchorOK C r) (hRA : RightAnchorOK C r)
    (cls : Ch2ACls) (hcls : Ch2AClsMatches C r cls) {sL sR : ℝ} {V U : Finset Plane}
    (hcert : V9Cert C r cls.W cls.flL.tag cls.flR.tag sL sR V U)
    (hLF : cls.flL = .plain → LFreeAt C r)
    (hRF : cls.flR = .plain → RFreeAt C r (intLen C r - 3))
    (hL1t : (cls = .L_d2b_1tau ∨ cls = .LR_d2b_TF ∨ cls = .LR_d2b_TT) → L1TauAt C r)
    (hR1t : (cls = .R_d2b_1tau ∨ cls = .LR_d2b_FT ∨ cls = .LR_d2b_TT) →
      5 ≤ intLen C r ∧ R1TauAt C r (intLen C r - 5)) :
    (∃ q : V10ClassRecord, V10RealizedRecord C r q ∧ NodeSemanticsV10 C r q.cls.nodeId) ∨
      SingleIntervalRefutedStrict C r := by
  cases hcid : ch2ACanon cls (intLen C r) with
  | some cid =>
    obtain ⟨hmeta, hdmin⟩ := ch2ACanon_meta hcid
    exact Or.inl (realize_hasMeta_sem hmeta hcert hT hflags hdmin (fun _ => hLA) (fun _ => hRA)
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨cls, hcid, hS, hD, hT, hno3, htot, hcls, hLF, hRF, hL1t, hR1t⟩)))))
  | none => exact Or.inr ⟨.ch2A cls hS hD hT hno3 htot hcls hcid, fun _ _ _ _ => hno2b⟩

/-- Clean-strip Case B (`∃ st3`): adjacent re-anchoring, `r_disj`, `r_post`, `s3_hi_*1tau_cert`, and `ch2B`. -/
private theorem classify_cleanStrip_caseB (hS : CleanStrip C r) (hD : 3 ≤ intLen C r)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hex3 : ∃ m, m < intLen C r - 2 ∧ v10ColState C r (m + 1) = .st3) :
    (∃ q : V10ClassRecord, V10RealizedRecord C r q ∧ NodeSemanticsV10 C r q.cls.nodeId) ∨
      SingleIntervalRefuted C r := by
  classical
  have hT56 := intTEff_le_five_pi_div_six hT
  have hfam := cleanStrip_family hS (by omega)
  have hflags : IntervalFlags C r false true true := hfam.flags_of rfl
  have hLA : LeftAnchorOK C r := by
    have h0 := cleanAt_of_cleanStrip hS (by omega : 0 + 2 ≤ intLen C r)
    exact leftAnchorOK_iff_first.mpr ⟨h0.2.2, le_of_eq h0.1⟩
  have hRA : RightAnchorOK C r := by
    have h1 := cleanAt_of_cleanStrip hS (by omega : intLen C r - 2 + 2 ≤ intLen C r)
    refine rightAnchorOK_iff_last.mpr ⟨?_, le_of_eq ?_⟩
    · simpa only [show intLen C r - 2 + 1 = intLen C r - 1 by omega] using h1.2.1
    · simpa only [show intLen C r - 2 + 1 = intLen C r - 1 by omega] using h1.1
  set s := v10RawState C r (intLen C r - 3)
  have hraw := v10_raw_interior_credit hS hD
  have htot_le3 : s.total ≤ 3 := by
    have hc := concCredit_le_cleanConc hraw.choose_spec.2
    have hcl := cleanStrip_cleanConc_eq hfam
    by_contra hgt
    have h4 : (4 : ℝ) ≤ (s.total : ℝ) := by exact_mod_cast (by omega : 4 ≤ s.total)
    have h4' : (4 : ℝ) * (300 * ddeg) ≤ (s.total : ℝ) * (300 * ddeg) :=
      mul_le_mul_of_nonneg_right h4 (by positivity)
    push_cast at hT; linarith
  · -- **Case B (`∃ st3`)**
    set m₁ := Nat.find hex3
    have hm1_spec : m₁ < intLen C r - 2 ∧ v10ColState C r (m₁ + 1) = .st3 := Nat.find_spec hex3
    have hm1_first : ∀ m < m₁, v10ColState C r (m + 1) ≠ .st3 := fun m hm h3 =>
      Nat.find_min hex3 hm ⟨by omega, h3⟩
    have hcol3_1 : Col3At C r m₁ := col3At_of_st3 hS (by omega) hm1_spec.2
    let r_lag : ℕ := if 2 ≤ m₁ then (v10RawState C r (m₁ - 2)).total else 0
    let r_prev : ℕ := if 1 ≤ m₁ then (v10RawState C r (m₁ - 1)).total else 0
    -- Anchor selection (`m_anc = m₁ + 1` on adjacent `.st3` re-anchor when `r_lag < r_prev`, else `m₁`)
    let reanc : Bool := decide (m₁ + 1 < intLen C r - 2 ∧ v10ColState C r (m₁ + 2) = .st3 ∧ r_lag < r_prev)
    let m_anc : ℕ := if reanc then m₁ + 1 else m₁
    have hm_anc_lt : m_anc < intLen C r - 2 := by
      dsimp only [m_anc, reanc]; split_ifs with h; exact (of_decide_eq_true h).1; exact hm1_spec.1
    have hcol3_anc : Col3At C r m_anc := by
      dsimp only [m_anc, reanc]; split_ifs with h
      · have hlt := (of_decide_eq_true h).1
        exact col3At_of_st3 hS (by omega) (of_decide_eq_true h).2.1
      · exact hcol3_1
    have hc3_anc : IntCreditV9 C r m_anc 2 (600 * ddeg) := IntCreditV9.col3 hcol3_anc (by omega)
    -- Disjoint prefix credit `r_disj`
    let r_disj : ℕ := if reanc then r_prev else r_lag
    -- Step 1: check `1 ≤ r_disj` (disjoint prefix defect before `m_anc`)
    by_cases hdisj : 1 ≤ r_disj
    · have hpre_ex : ∃ (n : ℕ), n + 2 = m_anc ∧ 1 ≤ (v10RawState C r n).total := by
        dsimp only [r_disj, m_anc] at hdisj ⊢
        split_ifs at hdisj ⊢ with h
        · have h1 : 1 ≤ m₁ := by
            by_contra h0; simp only [r_prev, h0, ite_false] at hdisj; omega
          exact ⟨m₁ - 1, by omega, by simpa only [r_prev, ite_eq_left h1] using hdisj⟩
        · have h2 : 2 ≤ m₁ := by
            by_contra h0; simp only [r_lag, h0, ite_false] at hdisj; omega
          exact ⟨m₁ - 2, by omega, by simpa only [r_lag, ite_eq_left h2] using hdisj⟩
      obtain ⟨n, hn_eq, hn_tot⟩ := hpre_ex
      have hpre := IntCreditV9.mono_val (v10_raw_prefix_credit hS (n := n) (by omega)) (c' := 300 * ddeg) (by
        have h1 : (1 : ℝ) ≤ ((v10RawState C r n).total : ℝ) := by exact_mod_cast hn_tot
        linarith [mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 300 * ddeg by positivity)])
      have htot_cred := IntCreditV9.union_disjoint hpre hc3_anc (by split_ifs <;> omega)
      have h900 : (300 : ℝ) * ddeg + (600 : ℝ) * ddeg = 900 * ddeg := by ring
      rw [h900] at htot_cred
      have hT9 : ((900 : ℤ) : ℝ) * ddeg ≤ intTEff C r := by
        have hc := concCredit_le_cleanConc htot_cred.choose_spec.2
        rw [cleanStrip_cleanConc_eq hfam] at hc; push_cast; linarith
      let lf : Bool := decide (2 ≤ m_anc) && !(v10RawState C r n).leftBusy
      let rf : Bool := decide (m_anc + 2 ≤ intLen C r - 3) && decide (v10ColState C r (intLen C r - 2) = .st2)
      have hLF : lf = true → 2 ≤ m_anc ∧ LFreeAt C r := fun h => by
        simp only [lf, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
        exact ⟨h.1, lFreeAt_of_st2 hS (by omega) (v10RawState_leftBusy_initial hS n (by omega) h.2)⟩
      have hRF : rf = true → m_anc + 2 ≤ intLen C r - 3 ∧ RFreeAt C r (intLen C r - 3) := fun h => by
        simp only [rf, Bool.and_eq_true, decide_eq_true_eq] at h
        exact ⟨h.1, rFreeAt_of_st2 hS (by omega)
          (by simpa only [show intLen C r - 3 + 1 = intLen C r - 2 by omega] using h.2)⟩
      by_cases hff : lf = false ∧ rf = false
      · exact Or.inl (emit_caseB_ff hS hD hT hflags hLA hRA hm_anc_lt hcol3_anc hT9)
      · exact Or.inl (emit_clean_s3Hi_plain hS hD hT hflags hLA hRA lf rf
          (fun h => (hLF h).2) (fun h => (hRF h).2) htot_cred
          (fun h => by
            simp only [lf, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
            rw [ite_eq_left h.2])
          (fun h => by
            have := (hRF h).1; split_ifs <;> omega)
          (by split_ifs <;> omega)
          (fun cid hmem hlf_c hrf_c =>
            have hnotff : ¬ (cid = 352 ∨ cid = 353 ∨ cid = 354 ∨ cid = 355) := fun h => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with rfl | rfl | rfl | rfl
              · exact hff ⟨Bool.eq_false_iff.mpr (mt hlf_c.mpr (by decide)),
                  Bool.eq_false_iff.mpr (mt hrf_c.mpr (by decide))⟩
              · omega
              · omega
              · omega
            ⟨hT, hLA, hRA, Or.inr (Or.inl ⟨hS, hD, m_anc, lf, rf, hm_anc_lt, hcol3_anc, hlf_c, hrf_c,
              fun h => (hnotff h).elim, hLF, hRF,
              fun h => (hnotff (by omega)).elim, fun h => (hnotff (by omega)).elim⟩)⟩))
    · -- Step 2: check `r_post = 1` on suffix `[m_anc + 2 .. D - 2]`
      by_cases hpost : ∃ (sz : ℕ) (ctxP : SubStripCtx C r (m_anc + 2) sz),
          1 ≤ sz ∧ m_anc + 2 + sz + 2 = intLen C r ∧
          (∀ j : Fin (sz + 1), ctxP.τ j = intConc C r (m_anc + 2 + j.val)) ∧
          (∀ i : Fin sz, ctxP.U i = v10Upper C r (m_anc + 2 + i.val + 1)) ∧
          (ctxP.subRawState (sz - 1)).total = 1
      · obtain ⟨sz, ctxP, hsz1, hszEq, hτP, hUP, ht1P⟩ := hpost
        have hclP : ∀ j, j ≤ sz → CleanAt C r ((m_anc + 2) + j) := fun j hj =>
          cleanAt_of_cleanStrip hS (by omega)
        have hsmallP := subStrip_subConc_lt_of_disjoint_credit hS hT hc3_anc le_rfl hτP
        have hcredP := subStrip_intCredit hclP hτP hsz1 hsmallP ht1P
        set sP := ctxP.subRawState (sz - 1)
        have htot_cred := IntCreditV9.union_disjoint hc3_anc hcredP (by split_ifs <;> omega)
        have h900 : (600 : ℝ) * ddeg + (300 : ℝ) * ddeg = 900 * ddeg := by ring
        rw [h900] at htot_cred
        have hT9 : ((900 : ℤ) : ℝ) * ddeg ≤ intTEff C r := by
          have hc := concCredit_le_cleanConc htot_cred.choose_spec.2
          rw [cleanStrip_cleanConc_eq hfam] at hc; push_cast; linarith
        let lf : Bool := decide (2 ≤ m_anc) && decide (v10ColState C r 1 = .st2)
        let rf : Bool := sP.rightFree sz
        have hLF : lf = true → 2 ≤ m_anc ∧ LFreeAt C r := fun h => by
          simp only [lf, Bool.and_eq_true, decide_eq_true_eq] at h
          exact ⟨h.1, lFreeAt_of_st2 hS (by omega) h.2⟩
        have hRF : rf = true → m_anc + 2 ≤ intLen C r - 3 ∧ RFreeAt C r (intLen C r - 3) := fun h => by
          have h2 : 2 ≤ sz := by
            simp only [rf, FrozenState.rightFree, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1
          have hst2 : ctxP.subColState (sz - 1) = .st2 := by
            simp only [rf, FrozenState.rightFree, Bool.and_eq_true] at h
            exact (ctxP.subRawState_prev (sz - 1)).symm.trans (of_decide_eq_true h.1.2)
          have hc2 := (ctxP.sub_colState_st2_iff hsmallP (by omega : sz - 1 < sz)).mp hst2
          rw [hUP ⟨sz - 1, by omega⟩] at hc2; dsimp only at hc2
          rw [show m_anc + 2 + (sz - 1) + 1 = intLen C r - 3 + 1 by omega, v10Upper_succ] at hc2
          exact ⟨by omega, by omega, cleanAt_of_cleanStrip hS (by omega),
            cleanAt_of_cleanStrip hS (by omega), by omega⟩
        by_cases hff : lf = false ∧ rf = false
        · exact Or.inl (emit_caseB_ff hS hD hT hflags hLA hRA hm_anc_lt hcol3_anc hT9)
        · have hlenP := IntCreditV9.length_pos hcredP (by positivity)
          exact Or.inl (emit_clean_s3Hi_plain hS hD hT hflags hLA hRA lf rf
            (fun h => (hLF h).2) (fun h => (hRF h).2) htot_cred
            (fun h => (hLF h).1)
            (fun h => by
              have hrf' : sP.rightFree sz = true := h
              split_ifs at hlenP ⊢ <;> omega)
            (by split_ifs at hlenP ⊢ <;> omega)
            (fun cid hmem hlf_c hrf_c =>
              have hnotff : ¬ (cid = 352 ∨ cid = 353 ∨ cid = 354 ∨ cid = 355) := fun h => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
                rcases hmem with rfl | rfl | rfl | rfl
                · exact hff ⟨Bool.eq_false_iff.mpr (mt hlf_c.mpr (by decide)),
                    Bool.eq_false_iff.mpr (mt hrf_c.mpr (by decide))⟩
                · omega
                · omega
                · omega
              ⟨hT, hLA, hRA, Or.inr (Or.inl ⟨hS, hD, m_anc, lf, rf, hm_anc_lt, hcol3_anc, hlf_c, hrf_c,
                fun h => (hnotff h).elim, hLF, hRF,
                fun h => (hnotff (by omega)).elim, fun h => (hnotff (by omega)).elim⟩)⟩))
      · -- Step 3: check `s.total = 3` (`S3_hi` Case B via `v10_raw_interior_credit`) vs `ch2B`
        by_cases ht3 : s.total = 3
        · have hraw3 : IntCreditV9 C r
              (if s.leftFree (intLen C r - 2) then 2 else 0)
              ((if s.rightFree (intLen C r - 2) then intLen C r - 3 else intLen C r - 1) -
                (if s.leftFree (intLen C r - 2) then 2 else 0)) (900 * ddeg) := by
            have h := hraw; dsimp only at h; rw [ht3] at h
            exact IntCreditV9.mono_val h (by push_cast; linarith)
          have hT9 : ((900 : ℤ) : ℝ) * ddeg ≤ intTEff C r := by
            have hc := concCredit_le_cleanConc hraw3.choose_spec.2
            rw [cleanStrip_cleanConc_eq hfam] at hc; push_cast; linarith
          let lf : Bool := decide (2 ≤ m_anc) && s.leftFree (intLen C r - 2)
          let rf : Bool := decide (m_anc + 2 ≤ intLen C r - 3) && s.rightFree (intLen C r - 2)
          have hLF : lf = true → 2 ≤ m_anc ∧ LFreeAt C r := fun h => by
            simp only [lf, Bool.and_eq_true, decide_eq_true_eq] at h
            exact ⟨h.1, (v10RawState_leftFree_flank hS (intLen C r - 3) (by omega) h.2).2⟩
          have hRF : rf = true → m_anc + 2 ≤ intLen C r - 3 ∧ RFreeAt C r (intLen C r - 3) := fun h => by
            simp only [rf, Bool.and_eq_true, decide_eq_true_eq] at h
            exact ⟨h.1, (v10RawState_rightFree_flank hS hD h.2).2⟩
          by_cases hff : lf = false ∧ rf = false
          · exact Or.inl (emit_caseB_ff hS hD hT hflags hLA hRA hm_anc_lt hcol3_anc hT9)
          · have hlen3 := IntCreditV9.length_pos hraw3 (by positivity)
            exact Or.inl (emit_clean_s3Hi_plain hS hD hT hflags hLA hRA lf rf
              (fun h => (hLF h).2) (fun h => (hRF h).2) hraw3
              (fun h => by
                simp only [lf, Bool.and_eq_true, decide_eq_true_eq] at h; rw [ite_eq_left h.2])
              (fun h => by
                simp only [rf, Bool.and_eq_true, decide_eq_true_eq] at h
                rw [ite_eq_left h.2] at hlen3 ⊢; omega)
              (by split_ifs at hlen3 ⊢ <;> omega)
              (fun cid hmem hlf_c hrf_c =>
                have hnotff : ¬ (cid = 352 ∨ cid = 353 ∨ cid = 354 ∨ cid = 355) := fun h => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
                  rcases hmem with rfl | rfl | rfl | rfl
                  · exact hff ⟨Bool.eq_false_iff.mpr (mt hlf_c.mpr (by decide)),
                      Bool.eq_false_iff.mpr (mt hrf_c.mpr (by decide))⟩
                  · omega
                  · omega
                  · omega
                ⟨hT, hLA, hRA, Or.inr (Or.inl ⟨hS, hD, m_anc, lf, rf, hm_anc_lt, hcol3_anc, hlf_c, hrf_c,
                  fun h => (hnotff h).elim, hLF, hRF,
                  fun h => (hnotff (by omega)).elim, fun h => (hnotff (by omega)).elim⟩)⟩))
        · -- **`ch2B`** (`Lm = m₁, Rm = D - 3 - m₁`)
          set Lm := m₁
          set Rm := intLen C r - 3 - m₁
          have hDm : intLen C r = Lm + Rm + 3 := by omega
          have hreanc_f : reanc = false := by
            by_contra hne
            have ht : reanc = true := Bool.eq_true_of_not_eq_false hne
            have hlt : r_lag < r_prev := (of_decide_eq_true ht).2.2
            have hr : r_disj = r_prev := by dsimp only [r_disj]; rw [ite_eq_left ht]
            omega
          have hm_anc_eq : m_anc = Lm := by
            dsimp only [m_anc, Lm]; rw [hreanc_f]; rfl
          have hdisj0 : 2 ≤ Lm → (v10RawState C r (Lm - 2)).total = 0 := fun h2 => by
            have hr : r_disj = r_lag := by dsimp only [r_disj]; rw [hreanc_f]; rfl
            have hlag : r_lag = (v10RawState C r (Lm - 2)).total := by
              dsimp only [r_lag, Lm]; rw [ite_eq_left h2]
            omega
          have hpost0 : ∀ (sz : ℕ) (ctxP : SubStripCtx C r (Lm + 2) sz),
              1 ≤ sz → Lm + 2 + sz + 2 = intLen C r →
              (∀ j : Fin (sz + 1), ctxP.τ j = intConc C r (Lm + 2 + j.val)) →
              (∀ i : Fin sz, ctxP.U i = v10Upper C r (Lm + 2 + i.val + 1)) →
              (ctxP.subRawState (sz - 1)).total = 0 := by
            intro sz ctxP hsz1 hszEq hτP hUP
            have hc3_Lm : IntCreditV9 C r Lm 2 (600 * ddeg) := IntCreditV9.col3 hcol3_1 (by omega)
            have hsmallP := subStrip_subConc_lt_of_disjoint_credit hS hT hc3_Lm le_rfl hτP
            have hle1 := ctxP.sub_raw_total_le_one hsmallP (by omega : sz - 1 < sz)
            have hne1 : (ctxP.subRawState (sz - 1)).total ≠ 1 := fun ht1 => by
              apply hpost
              rw [hm_anc_eq]
              exact ⟨sz, ctxP, hsz1, hszEq, hτP, hUP, ht1⟩
            omega
          have htot_le2 : (v10RawState C r (intLen C r - 3)).total ≤ 2 := by
            change s.total ≤ 2; omega
          let lf : Bool := decide (2 ≤ Lm) && !(v10RawState C r (Lm - 1)).leftBusy &&
            decide ((v10RawState C r (Lm - 1)).inOneX.val ≠ 1)
          let rf : Bool := decide (2 ≤ Rm) && decide (v10ColState C r (intLen C r - 2) = .st2)
          have hch2b : Ch2BMatches C r lf rf Lm Rm := ⟨hdisj0, hpost0, htot_le2, rfl, rfl⟩
          have hLF : lf = true → 2 ≤ Lm ∧ LFreeAt C r := fun h => by
            simp only [lf, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
            exact ⟨h.1.1, lFreeAt_of_st2 hS (by omega)
              (v10RawState_leftBusy_initial hS (Lm - 1) (by omega) h.1.2)⟩
          have hRF : rf = true → 2 ≤ Rm ∧ RFreeAt C r (intLen C r - 3) := fun h => by
            simp only [rf, Bool.and_eq_true, decide_eq_true_eq] at h
            exact ⟨h.1, rFreeAt_of_st2 hS (by omega)
              (by simpa only [show intLen C r - 3 + 1 = intLen C r - 2 by omega] using h.2)⟩
          cases hcid : ch2BCanon lf rf Lm Rm with
          | none => exact Or.inr (.ch2B lf rf Lm Rm hS hDm hT hcol3_1 hm1_first hch2b hcid)
          | some cid =>
            obtain ⟨hmeta, hdmin⟩ := ch2BCanon_meta hcid
            have hcert_ex : ∃ sL sR V U,
                V9Cert C r 0 (if lf then V10FlankMeta.plain else .none).tag
                  (if rf then V10FlankMeta.plain else .none).tag sL sR V U := by
              cases hlf : lf with
              | true =>
                obtain ⟨hL2, hLF'⟩ := hLF hlf
                cases hrf : rf with
                | true =>
                  obtain ⟨hR2, hRF'⟩ := hRF hrf
                  exact ⟨_, _, _, _, ch2B_cert hfam (LFlankV9.free hLF') (RFlankV9.free hRF')
                    hcol3_1 (by omega) hL2 (by omega)⟩
                | false =>
                  exact ⟨_, _, _, _, ch2B_cert hfam (LFlankV9.free hLF')
                    (RFlankV9.none (intLen C r - 1)) hcol3_1 (by omega) hL2 (by omega)⟩
              | false =>
                cases hrf : rf with
                | true =>
                  obtain ⟨hR2, hRF'⟩ := hRF hrf
                  exact ⟨_, _, _, _, ch2B_cert hfam LFlankV9.none (RFlankV9.free hRF')
                    hcol3_1 (by omega) (Nat.zero_le _) (by omega)⟩
                | false =>
                  exact ⟨_, _, _, _, ch2B_cert hfam LFlankV9.none
                    (RFlankV9.none (intLen C r - 1)) hcol3_1 (by omega) (Nat.zero_le _) (by omega)⟩
            obtain ⟨sL, sR, V, U, hcert⟩ := hcert_ex
            exact Or.inl (realize_hasMeta_sem hmeta hcert hT hflags (by omega) (fun _ => hLA) (fun _ => hRA)
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨lf, rf, Lm, Rm, hcid, hS, hDm, hT,
                hcol3_1, hm1_first, hch2b, hLF, hRF⟩))))))

/-- Clean-strip Case A (`no st3`): `2!!` disjoint banking, `clean_h0`, `clean_h1`, `ch2A`, and `S3_hi` Case A. -/
private theorem classify_cleanStrip_caseA (hS : CleanStrip C r) (hD : 3 ≤ intLen C r)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hno3 : ∀ m < intLen C r - 2, v10ColState C r (m + 1) ≠ .st3) :
    (∃ q : V10ClassRecord, V10RealizedRecord C r q ∧ NodeSemanticsV10 C r q.cls.nodeId) ∨
      SingleIntervalRefutedStrict C r := by
  classical
  have hT56 := intTEff_le_five_pi_div_six hT
  have hfam := cleanStrip_family hS (by omega)
  have hflags : IntervalFlags C r false true true := hfam.flags_of rfl
  have hLA : LeftAnchorOK C r := by
    have h0 := cleanAt_of_cleanStrip hS (by omega : 0 + 2 ≤ intLen C r)
    exact leftAnchorOK_iff_first.mpr ⟨h0.2.2, le_of_eq h0.1⟩
  have hRA : RightAnchorOK C r := by
    have h1 := cleanAt_of_cleanStrip hS (by omega : intLen C r - 2 + 2 ≤ intLen C r)
    refine rightAnchorOK_iff_last.mpr ⟨?_, le_of_eq ?_⟩
    · simpa only [show intLen C r - 2 + 1 = intLen C r - 1 by omega] using h1.2.1
    · simpa only [show intLen C r - 2 + 1 = intLen C r - 1 by omega] using h1.1
  set s := v10RawState C r (intLen C r - 3)
  have hraw := v10_raw_interior_credit hS hD
  have htot_le3 : s.total ≤ 3 := by
    have hc := concCredit_le_cleanConc hraw.choose_spec.2
    have hcl := cleanStrip_cleanConc_eq hfam
    by_contra hgt
    have h4 : (4 : ℝ) ≤ (s.total : ℝ) := by exact_mod_cast (by omega : 4 ≤ s.total)
    have h4' : (4 : ℝ) * (300 * ddeg) ≤ (s.total : ℝ) * (300 * ddeg) :=
      mul_le_mul_of_nonneg_right h4 (by positivity)
    push_cast at hT; linarith
  · -- **Case A (`∀ m < D - 2, v10ColState C r (m + 1) ≠ .st3`)**
    -- Step A0: Check `2!!` + strictly disjoint prefix/suffix `300 * ddeg` defect (`S3_hi` Case A)
    by_cases h2b_pre : ∃ k_b, IsTwoBangStep C r k_b ∧ 2 ≤ k_b ∧
        1 ≤ (v10RawState C r (k_b - 2)).total
    · obtain ⟨k_b, hkb, hk2, hpre_tot⟩ := h2b_pre
      have hk_end := hkb.1
      have hc2b := isTwoBangStep_intCredit hS hT56 hkb
      have hpre := IntCreditV9.mono_val (v10_raw_prefix_credit hS (n := k_b - 2) (by omega)) (c' := 300 * ddeg) (by
        have h1 : (1 : ℝ) ≤ ((v10RawState C r (k_b - 2)).total : ℝ) := by exact_mod_cast hpre_tot
        linarith [mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 300 * ddeg by positivity)])
      have htot_cred := IntCreditV9.union_disjoint hpre hc2b (by split_ifs <;> omega)
      have h900 : (300 : ℝ) * ddeg + (600 : ℝ) * ddeg = 900 * ddeg := by ring
      rw [h900] at htot_cred
      let lf : Bool := !(v10RawState C r (k_b - 2)).leftBusy
      let rf : Bool := decide (k_b + 3 ≤ intLen C r - 3) && decide (v10ColState C r (intLen C r - 2) = .st2)
      have hLF : lf = true → LFreeAt C r := fun h => by
        simp only [lf, Bool.not_eq_true'] at h
        exact lFreeAt_of_st2 hS (by omega) (v10RawState_leftBusy_initial hS (k_b - 2) (by omega) h)
      have hRF : rf = true → RFreeAt C r (intLen C r - 3) := fun h => by
        simp only [rf, Bool.and_eq_true, decide_eq_true_eq] at h
        exact rFreeAt_of_st2 hS (by omega)
          (by simpa only [show intLen C r - 3 + 1 = intLen C r - 2 by omega] using h.2)
      exact Or.inl (emit_clean_s3Hi_plain hS hD hT hflags hLA hRA lf rf hLF hRF htot_cred
        (fun h => by simp only [lf, Bool.not_eq_true'] at h; rw [ite_eq_left h])
        (fun h => by simp only [rf, Bool.and_eq_true, decide_eq_true_eq] at h; split_ifs <;> omega)
        (by split_ifs <;> omega)
        (fun cid hmem hlf_c hrf_c =>
          have hne : cid ≠ 353 ∧ cid ≠ 354 ∧ cid ≠ 355 := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | rfl | rfl | rfl <;> decide
          ⟨hT, hLA, hRA, Or.inl ⟨hS, hD, hno3, lf, rf, hlf_c, hrf_c,
            fun h => ⟨Bool.eq_false_iff.mpr (mt hlf_c.mpr (by omega)),
              Bool.eq_false_iff.mpr (mt hrf_c.mpr (by omega))⟩,
            hLF, hRF, fun h => by omega, fun h => by omega,
            Or.inr ⟨k_b, hkb, hne.1, hne.2.1, hne.2.2, Or.inl ⟨hk2, hpre_tot, rfl, rfl⟩⟩⟩⟩))
    · by_cases h2b_suf : ∃ (k_b : ℕ), IsTwoBangStep C r k_b ∧ ∃ (sz : ℕ)
          (ctxP : SubStripCtx C r (k_b + 3) sz),
          1 ≤ sz ∧ (∀ j : Fin (sz + 1), ctxP.τ j = intConc C r (k_b + 3 + j.val)) ∧
          (∀ i : Fin sz, ctxP.U i = v10Upper C r (k_b + 3 + i.val + 1)) ∧
          (ctxP.subRawState (sz - 1)).total = 1
      · obtain ⟨k_b, hkb, sz, ctxP, hsz1, hτP, hUP, ht1P⟩ := h2b_suf
        have hMP := ctxP.hM
        have hc2b := isTwoBangStep_intCredit hS hT56 hkb
        have hsmallP := subStrip_subConc_lt_of_disjoint_credit hS hT hc2b le_rfl hτP
        have hclP : ∀ j, j ≤ sz → CleanAt C r ((k_b + 3) + j) := fun j hj =>
          cleanAt_of_cleanStrip hS (by omega)
        have hcredP := subStrip_intCredit hclP hτP hsz1 hsmallP ht1P
        set sP := ctxP.subRawState (sz - 1)
        have htot_cred := IntCreditV9.union_disjoint hc2b hcredP (by split_ifs <;> omega)
        have h900 : (600 : ℝ) * ddeg + (300 : ℝ) * ddeg = 900 * ddeg := by ring
        rw [h900] at htot_cred
        have hlenP := IntCreditV9.length_pos hcredP (by positivity)
        let lf : Bool := decide (2 ≤ k_b) && decide (v10ColState C r 1 = .st2)
        let rf : Bool := decide (k_b + 3 + sz + 2 = intLen C r) && sP.rightFree sz
        have hLF : lf = true → LFreeAt C r := fun h => by
          simp only [lf, Bool.and_eq_true, decide_eq_true_eq] at h
          exact lFreeAt_of_st2 hS (by omega) h.2
        have hRF : rf = true → RFreeAt C r (intLen C r - 3) := fun h => by
          simp only [rf, Bool.and_eq_true, decide_eq_true_eq] at h
          have h2 : 2 ≤ sz := by
            have := h.2; simp only [FrozenState.rightFree, Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1.1
          have hst2 : ctxP.subColState (sz - 1) = .st2 := by
            have := h.2; simp only [FrozenState.rightFree, Bool.and_eq_true] at this
            exact (ctxP.subRawState_prev (sz - 1)).symm.trans (of_decide_eq_true this.1.2)
          have hc2 := (ctxP.sub_colState_st2_iff hsmallP (by omega : sz - 1 < sz)).mp hst2
          rw [hUP ⟨sz - 1, by omega⟩] at hc2; dsimp only at hc2
          rw [show k_b + 3 + (sz - 1) + 1 = intLen C r - 3 + 1 by omega, v10Upper_succ] at hc2
          exact ⟨by omega, cleanAt_of_cleanStrip hS (by omega),
            cleanAt_of_cleanStrip hS (by omega), by omega⟩
        exact Or.inl (emit_clean_s3Hi_plain hS hD hT hflags hLA hRA lf rf hLF hRF htot_cred
          (fun h => by simp only [lf, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1)
          (fun h => by
            simp only [rf, Bool.and_eq_true, decide_eq_true_eq] at h
            obtain ⟨hszEq, hrf'⟩ := h
            have hrf'' : (ctxP.subRawState (sz - 1)).rightFree sz = true := hrf'
            rw [ite_eq_left hrf''] at hlenP ⊢
            split_ifs at hlenP ⊢ <;> omega)
          (by split_ifs at hlenP ⊢ <;> omega)
          (fun cid hmem hlf_c hrf_c =>
            have hne : cid ≠ 353 ∧ cid ≠ 354 ∧ cid ≠ 355 := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with rfl | rfl | rfl | rfl <;> decide
            ⟨hT, hLA, hRA, Or.inl ⟨hS, hD, hno3, lf, rf, hlf_c, hrf_c,
              fun h => ⟨Bool.eq_false_iff.mpr (mt hlf_c.mpr (by omega)),
                Bool.eq_false_iff.mpr (mt hrf_c.mpr (by omega))⟩,
              hLF, hRF, fun h => by omega, fun h => by omega,
              Or.inr ⟨k_b, hkb, hne.1, hne.2.1, hne.2.2,
                Or.inr ⟨sz, ctxP, hsz1, hτP, hUP, ht1P, rfl, rfl⟩⟩⟩⟩))
      · -- Step A1: Dispatch on `s.total ∈ {0, 1, 2, 3}`
        let lf : Bool := s.leftFree (intLen C r - 2)
        let rf : Bool := s.rightFree (intLen C r - 2)
        have hLF_of : lf = true → LFreeAt C r := fun h =>
          (v10RawState_leftFree_flank hS (intLen C r - 3) (by omega) h).2
        have hRF_of : rf = true → RFreeAt C r (intLen C r - 3) := fun h =>
          (v10RawState_rightFree_flank hS hD h).2
        match htot_val : s.total with
        | 0 =>
          -- **`clean_h0`**
          have htot0 : (v10RawState C r (intLen C r - 3)).total ≤ 1 := by change s.total ≤ 1; omega
          by_cases hboth : lf = true ∧ rf = true
          · cases hcid : cleanH0Canon (intLen C r) with
            | some cid =>
              obtain ⟨hmeta, hdmin⟩ := cleanH0Canon_meta hcid
              have hD5 : 5 ≤ intLen C r := by
                unfold cleanH0Canon at hcid; split at hcid <;> first | omega | cases hcid
              have hcert := clean_h0_cert hfam (LFlankV9.free (hLF_of hboth.1))
                (RFlankV9.free (hRF_of hboth.2)) (by omega)
              exact Or.inl (realize_hasMeta_sem hmeta hcert hT hflags hdmin
                (fun _ => hLA) (fun _ => hRA)
                (Or.inr (Or.inl ⟨hcid, hS, hD, hT, hno3, htot_val,
                  hboth.1, hboth.2, hLF_of hboth.1, hRF_of hboth.2⟩)))
            | none => exact Or.inr (singleIntervalRefutedStrict_of_nonCh2A
                (h := .clean_h0 hS hD hT hno3 htot_val (Or.inl hcid))
                (fun h => by have := h.2.2.2; change s.total = 2 at this; omega))
          · by_cases hT3 : ((300 : ℤ) : ℝ) * ddeg ≤ intTEff C r
            · cases hc1 : cleanH1Canon .r0 (intLen C r) with
              | some cid =>
                obtain ⟨hmeta, hdmin⟩ := cleanH1Canon_meta hc1
                have hbrk : lf = false ∨ rf = false := by
                  cases hl : lf <;> cases hr : rf <;> simp_all
                exact Or.inl (realize_hasMeta_sem hmeta (V9Cert.of_intTEff_ge 300 (by decide) hT3)
                  hT hflags hdmin (fun _ => hLA) (fun _ => hRA)
                  (Or.inr (Or.inr (Or.inl ⟨.r0, hc1, hS, hD, hT, hno3, htot0,
                    Or.inl ⟨htot_val, hbrk, hT3⟩,
                    fun h => absurd h (by decide), fun h => absurd h (by decide),
                    fun h => absurd h (by decide), fun h => absurd h (by decide)⟩))))
              | none =>
                have h0none : cleanH0Canon (intLen C r) = none := by
                  have hne7 : intLen C r ≠ 7 := fun h => by rw [h] at hc1; exact absurd hc1 (by decide)
                  have hne8 : intLen C r ≠ 8 := fun h => by rw [h] at hc1; exact absurd hc1 (by decide)
                  have hne9 : intLen C r ≠ 9 := fun h => by rw [h] at hc1; exact absurd hc1 (by decide)
                  have hne15 : intLen C r ≠ 15 := fun h => by rw [h] at hc1; exact absurd hc1 (by decide)
                  unfold cleanH0Canon; split <;> first | contradiction | rfl
                exact Or.inr (singleIntervalRefutedStrict_of_nonCh2A
                  (h := .clean_h0 hS hD hT hno3 htot_val (Or.inl h0none))
                  (fun h => by have := h.2.2.2; change s.total = 2 at this; omega))
            · push Not at hT3
              have hbrk : lf = false ∨ rf = false := by
                cases hl : lf <;> cases hr : rf <;> simp_all
              exact Or.inr (singleIntervalRefutedStrict_of_nonCh2A
                (h := .clean_h0 hS hD hT hno3 htot_val (Or.inr ⟨hbrk, hT3⟩))
                (fun h => by have := h.2.2.2; change s.total = 2 at this; omega))
        | 1 =>
          -- **`clean_h1`** (`s.total = 1`, all 9 `H1Cls` subclasses, `D = 7, LR` absorbed into `.r0`)
          have htot1 : (v10RawState C r (intLen C r - 3)).total = 1 := htot_val
          have hraw1 : IntCreditV9 C r (if lf then 2 else 0)
              ((if rf then intLen C r - 3 else intLen C r - 1) - (if lf then 2 else 0))
              (300 * ddeg) := by
            have h := hraw; dsimp only at h; rw [htot_val] at h
            exact IntCreditV9.mono_val h (by push_cast; linarith)
          have hlen1 := IntCreditV9.length_pos hraw1 (by positivity)
          have h1x_cert : ∀ (cls : H1Cls), cls.W = 300 →
              cls.flL = (if lf then .plain else .none) →
              cls.flR = (if rf then .plain else .none) →
              ∃ sL sR V U, V9Cert C r cls.W cls.flL.tag cls.flR.tag sL sR V U := fun cls hW hL hR => by
            rw [hW, hL, hR]
            cases hlf : lf with
            | true =>
              cases hrf : rf with
              | true =>
                exact ⟨_, _, _, _, v9Cert_plain hfam (LFlankV9.free (hLF_of hlf))
                  (RFlankV9.free (hRF_of hrf)) hraw1 (by rw [ite_eq_left hlf])
                  (by simp only [hlf, hrf, ite_true] at hlen1 ⊢; omega)
                  (by simp only [FamilyTag.baseW]; push_cast; linarith)⟩
              | false =>
                exact ⟨_, _, _, _, v9Cert_plain hfam (LFlankV9.free (hLF_of hlf))
                  (RFlankV9.none (intLen C r - 1)) hraw1 (by rw [ite_eq_left hlf])
                  (by simp only [hlf, hrf, Bool.false_eq_true, ite_true, ite_false] at hlen1 ⊢; omega)
                  (by simp only [FamilyTag.baseW]; push_cast; linarith)⟩
            | false =>
              cases hrf : rf with
              | true =>
                exact ⟨_, _, _, _, v9Cert_plain hfam LFlankV9.none
                  (RFlankV9.free (hRF_of hrf)) hraw1 (Nat.zero_le _)
                  (by simp only [hlf, hrf, Bool.false_eq_true, ite_true, ite_false] at hlen1 ⊢; omega)
                  (by simp only [FamilyTag.baseW]; push_cast; linarith)⟩
              | false =>
                exact ⟨_, _, _, _, v9Cert_plain hfam LFlankV9.none
                  (RFlankV9.none (intLen C r - 1)) hraw1 (Nat.zero_le _)
                  (by simp only [hlf, hrf, Bool.false_eq_true, ite_false] at hlen1 ⊢; omega)
                  (by simp only [FamilyTag.baseW]; push_cast; linarith)⟩
          have hp2_bounds : ∀ {k₀}, V10H1Pipe2 C r k₀ →
              (lf = true → 2 ≤ k₀) ∧ (rf = true → k₀ + 3 ≤ intLen C r - 3) := fun {k₀} hp => by
            have hk0 := hp.1
            refine ⟨fun hlf => ?_, fun hrf => ?_⟩
            · have hnb : (v10RawState C r (k₀ + 1)).leftBusy = false :=
                v10RawState_leftBusy_mono hS (n₁ := k₀ + 1) (n₂ := intLen C r - 3) (by omega) (by omega)
                  (by simp only [lf, FrozenState.leftFree, Bool.and_eq_true, Bool.not_eq_true'] at hlf; exact hlf.2)
              exact (hp.2.2.2.age_zero hS hk0).2 hnb
            · have hage0 : (v10RawState C r (k₀ + 1)).age ≤ 0 :=
                le_of_eq (hp.2.2.2.age_zero hS hk0).1
              have hle := v10RawState_age_le_diff hS (n₁ := k₀ + 1) (n₂ := intLen C r - 3)
                (by omega) (by omega) hage0
              have hage2 : 2 ≤ s.age := by
                simp only [rf, FrozenState.rightFree, Bool.and_eq_true, Bool.or_eq_true,
                  decide_eq_true_eq, htot_val, one_ne_zero, false_or] at hrf; exact hrf.2
              change s.age ≤ _ at hle; omega
          cases hlf : lf with
          | true =>
            cases hrf : rf with
            | true =>
              by_cases hp : ∃ k₀, V10H1Pipe2 C r k₀
              · obtain ⟨k₀, hpk⟩ := hp
                have hk0 := hpk.1
                have hb := hp2_bounds hpk
                have hcert := h1_bf_cert hfam (LFlankV9.free (hLF_of hlf)) (RFlankV9.free (hRF_of hrf))
                  (hpk.2.2.2.freePairAt hS hk0) (by omega) (hb.1 hlf) (hb.2 hrf)
                exact emit_clean_h1 hS hD hT hno3 htot1 hflags hLA hRA .mid_bf
                  ⟨htot1, hlf, hrf, ⟨k₀, hpk⟩⟩ hcert
                  (fun _ => hLF_of hlf) (fun _ => hRF_of hrf)
                  (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
              · obtain ⟨sL, sR, V, U, hcert⟩ := h1x_cert .mid_1x rfl (by rw [hlf]; rfl) (by rw [hrf]; rfl)
                exact emit_clean_h1 hS hD hT hno3 htot1 hflags hLA hRA .mid_1x
                  ⟨htot1, hlf, hrf, hp⟩ hcert
                  (fun _ => hLF_of hlf) (fun _ => hRF_of hrf)
                  (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
            | false =>
              by_cases hR1 : 7 ≤ intLen C r ∧ R1TauAt C r (intLen C r - 5)
              · obtain ⟨hD7, hR1t⟩ := hR1
                have hcert := h1_R_1tau_cert hfam (LFlankV9.free (hLF_of hlf)) hR1t (by omega)
                exact emit_clean_h1 hS hD hT hno3 htot1 hflags hLA hRA .R_1tau
                  ⟨htot1, hlf, hrf, hD7, hR1t⟩
                  (by simpa [H1Cls.W, H1Cls.flL, H1Cls.flR, V10FlankMeta.tag] using hcert)
                  (fun _ => hLF_of hlf) (fun h => absurd h (by decide))
                  (fun h => absurd h (by decide)) (fun _ => ⟨by omega, hR1t⟩)
              · by_cases hp : ∃ k₀, V10H1Pipe2 C r k₀
                · obtain ⟨k₀, hpk⟩ := hp
                  have hk0 := hpk.1
                  have hb := hp2_bounds hpk
                  have hcert := h1_bf_cert hfam (LFlankV9.free (hLF_of hlf))
                    (RFlankV9.none (intLen C r - 1))
                    (hpk.2.2.2.freePairAt hS hk0) (by omega) (hb.1 hlf) (by omega)
                  exact emit_clean_h1 hS hD hT hno3 htot1 hflags hLA hRA .R_02tau_bf
                    ⟨htot1, hlf, hrf, hR1, ⟨k₀, hpk⟩⟩ hcert
                    (fun _ => hLF_of hlf) (fun h => absurd h (by decide))
                    (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
                · obtain ⟨sL, sR, V, U, hcert⟩ := h1x_cert .R_02tau_1x rfl (by rw [hlf]; rfl) (by rw [hrf]; rfl)
                  exact emit_clean_h1 hS hD hT hno3 htot1 hflags hLA hRA .R_02tau_1x
                    ⟨htot1, hlf, hrf, hR1, hp⟩ hcert
                    (fun _ => hLF_of hlf) (fun h => absurd h (by decide))
                    (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
          | false =>
            cases hrf : rf with
            | true =>
              by_cases hL1 : 7 ≤ intLen C r ∧ L1TauAt C r
              · obtain ⟨hD7, hL1t⟩ := hL1
                have hcert := h1_L_1tau_cert hfam hL1t (RFlankV9.free (hRF_of hrf)) (by omega)
                exact emit_clean_h1 hS hD hT hno3 htot1 hflags hLA hRA .L_1tau
                  ⟨htot1, hlf, hrf, hD7, hL1t⟩
                  (by simpa [H1Cls.W, H1Cls.flL, H1Cls.flR, V10FlankMeta.tag] using hcert)
                  (fun h => absurd h (by decide)) (fun _ => hRF_of hrf)
                  (fun _ => hL1t) (fun h => absurd h (by decide))
              · by_cases hp : ∃ k₀, V10H1Pipe2 C r k₀
                · obtain ⟨k₀, hpk⟩ := hp
                  have hk0 := hpk.1
                  have hb := hp2_bounds hpk
                  have hcert := h1_bf_cert hfam LFlankV9.none (RFlankV9.free (hRF_of hrf))
                    (hpk.2.2.2.freePairAt hS hk0) (by omega) (Nat.zero_le _) (hb.2 hrf)
                  exact emit_clean_h1 hS hD hT hno3 htot1 hflags hLA hRA .L_02tau_bf
                    ⟨htot1, hlf, hrf, hL1, ⟨k₀, hpk⟩⟩ hcert
                    (fun h => absurd h (by decide)) (fun _ => hRF_of hrf)
                    (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
                · obtain ⟨sL, sR, V, U, hcert⟩ := h1x_cert .L_02tau_1x rfl (by rw [hlf]; rfl) (by rw [hrf]; rfl)
                  exact emit_clean_h1 hS hD hT hno3 htot1 hflags hLA hRA .L_02tau_1x
                    ⟨htot1, hlf, hrf, hL1, hp⟩ hcert
                    (fun h => absurd h (by decide)) (fun _ => hRF_of hrf)
                    (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
            | false =>
              obtain ⟨sL, sR, V, U, hcert⟩ := h1x_cert .r0 rfl (by rw [hlf]; rfl) (by rw [hrf]; rfl)
              exact emit_clean_h1 hS hD hT hno3 htot1 hflags hLA hRA .r0
                (Or.inr ⟨htot1, hlf, hrf⟩) hcert
                (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
                (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
        | 2 =>
          -- **`ch2A`** (`s.total = 2`, `d2b` vs `ov1x` across all 14 `Ch2ACls` subclasses)
          have htot2 : (v10RawState C r (intLen C r - 3)).total ≤ 2 := by change s.total ≤ 2; omega
          have hraw2 : IntCreditV9 C r (if lf then 2 else 0)
              ((if rf then intLen C r - 3 else intLen C r - 1) - (if lf then 2 else 0))
              (600 * ddeg) := by
            have h := hraw; dsimp only at h; rw [htot_val] at h
            exact IntCreditV9.mono_val h (by push_cast; linarith)
          have hlen2 := IntCreditV9.length_pos hraw2 (by positivity)
          by_cases hd2b : ∃ k₁ k₂, V10Ch2AD2b C r k₁ k₂
          · obtain ⟨k₁, k₂, hd2b_w⟩ := hd2b
            have ⟨h12, hk2, _, _, _, _, hp1, hp2⟩ := hd2b_w
            have hfp1 := hp1.freePairAt hS (by omega)
            have hfp2 := hp2.freePairAt hS hk2
            have hk1_ge2 : lf = true → 2 ≤ k₁ := fun hlf =>
              (hp1.age_zero hS (by omega)).2 (v10RawState_leftBusy_mono hS (n₁ := k₁ + 1) (n₂ := intLen C r - 3)
                (by omega) (by omega)
                (by simp only [lf, FrozenState.leftFree, Bool.and_eq_true, Bool.not_eq_true'] at hlf; exact hlf.2))
            have hk2_le : rf = true → k₂ + 3 ≤ intLen C r - 3 := fun hrf => by
              have hage0 : (v10RawState C r (k₂ + 1)).age ≤ 0 := le_of_eq (hp2.age_zero hS hk2).1
              have hle := v10RawState_age_le_diff hS (n₁ := k₂ + 1) (n₂ := intLen C r - 3)
                (by omega) (by omega) hage0
              have hage2 : 2 ≤ s.age := by
                simp only [rf, FrozenState.rightFree, Bool.and_eq_true, Bool.or_eq_true,
                  decide_eq_true_eq, htot_val, OfNat.ofNat_ne_zero, false_or] at hrf; exact hrf.2
              change s.age ≤ _ at hle; omega
            cases hlf : lf with
            | true =>
              cases hrf : rf with
              | true =>
                have hcert := ch2A_d2b_cert hfam (LFlankV9.free (hLF_of hlf))
                  (RFlankV9.free (hRF_of hrf)) hfp1 hfp2 h12 (by omega) (hk1_ge2 hlf) (hk2_le hrf)
                exact emit_ch2A hS hD hT hno3 htot2 h2b_pre hflags hLA hRA .mid_d2b
                  ⟨htot_val, hlf, hrf, ⟨k₁, k₂, hd2b_w⟩⟩ hcert
                  (fun _ => hLF_of hlf) (fun _ => hRF_of hrf)
                  (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
              | false =>
                by_cases hR1 : 5 ≤ intLen C r ∧ k₂ = intLen C r - 5 ∧
                    v10ColState C r (intLen C r - 2) = .st2
                · obtain ⟨hD5, hk2_eq, hstR⟩ := hR1
                  have hR1t := (hk2_eq ▸ hp2).r1TauAt hS hD5 hstR
                  have hcert := ch2A_R_d2b_1tau_cert hfam (LFlankV9.free (hLF_of hlf)) hR1t hfp1
                    (by omega) (hk1_ge2 hlf) (by omega)
                  exact emit_ch2A hS hD hT hno3 htot2 h2b_pre hflags hLA hRA .R_d2b_1tau
                    ⟨htot_val, hlf, hrf, ⟨k₁, k₂, hd2b_w, hD5, hk2_eq, hstR⟩⟩
                    (by simpa [Ch2ACls.W, Ch2ACls.flL, Ch2ACls.flR, V10FlankMeta.tag] using hcert)
                    (fun _ => hLF_of hlf) (fun h => absurd h (by decide))
                    (fun h => absurd h (by decide)) (fun _ => ⟨hD5, hR1t⟩)
                · have hcert := ch2A_d2b_cert hfam (LFlankV9.free (hLF_of hlf))
                    (RFlankV9.none (intLen C r - 1)) hfp1 hfp2 h12 (by omega) (hk1_ge2 hlf) (by omega)
                  exact emit_ch2A hS hD hT hno3 htot2 h2b_pre hflags hLA hRA .R_d2b_02tau
                    ⟨htot_val, hlf, hrf, ⟨k₁, k₂, hd2b_w, hR1⟩⟩ hcert
                    (fun _ => hLF_of hlf) (fun h => absurd h (by decide))
                    (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
            | false =>
              cases hrf : rf with
              | true =>
                by_cases hL1 : k₁ = 1 ∧ v10ColState C r 1 = .st2
                · obtain ⟨hk1_eq, hst1⟩ := hL1
                  have hL1t := (hk1_eq ▸ hp1).l1TauAt hS (by omega) hst1
                  have hcert := ch2A_L_d2b_1tau_cert hfam hL1t (RFlankV9.free (hRF_of hrf)) hfp2
                    (by omega) (by omega) (hk2_le hrf)
                  exact emit_ch2A hS hD hT hno3 htot2 h2b_pre hflags hLA hRA .L_d2b_1tau
                    ⟨htot_val, hlf, hrf, ⟨k₁, k₂, hd2b_w, hk1_eq, hst1⟩⟩
                    (by simpa [Ch2ACls.W, Ch2ACls.flL, Ch2ACls.flR, V10FlankMeta.tag] using hcert)
                    (fun h => absurd h (by decide)) (fun _ => hRF_of hrf)
                    (fun _ => hL1t) (fun h => absurd h (by decide))
                · have hcert := ch2A_d2b_cert hfam LFlankV9.none (RFlankV9.free (hRF_of hrf))
                    hfp1 hfp2 h12 (by omega) (Nat.zero_le _) (hk2_le hrf)
                  exact emit_ch2A hS hD hT hno3 htot2 h2b_pre hflags hLA hRA .L_d2b_02tau
                    ⟨htot_val, hlf, hrf, ⟨k₁, k₂, hd2b_w, hL1⟩⟩ hcert
                    (fun h => absurd h (by decide)) (fun _ => hRF_of hrf)
                    (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
              | false =>
                by_cases hL1 : k₁ = 1 ∧ v10ColState C r 1 = .st2
                · obtain ⟨hk1_eq, hst1⟩ := hL1
                  have hL1t := (hk1_eq ▸ hp1).l1TauAt hS (by omega) hst1
                  by_cases hR1 : 5 ≤ intLen C r ∧ k₂ = intLen C r - 5 ∧
                      v10ColState C r (intLen C r - 2) = .st2
                  · obtain ⟨hD5, hk2_eq, hstR⟩ := hR1
                    have hR1t := (hk2_eq ▸ hp2).r1TauAt hS hD5 hstR
                    have hcert := ch2A_LR_d2b_1tau_cert hfam hL1t hR1t (by omega)
                    exact emit_ch2A hS hD hT hno3 htot2 h2b_pre hflags hLA hRA .LR_d2b_TT
                      ⟨htot_val, hlf, hrf, ⟨k₁, k₂, hd2b_w, ⟨hk1_eq, hst1⟩, hD5, hk2_eq, hstR⟩⟩
                      (by simpa [Ch2ACls.W, Ch2ACls.flL, Ch2ACls.flR, V10FlankMeta.tag] using hcert)
                      (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
                      (fun _ => hL1t) (fun _ => ⟨hD5, hR1t⟩)
                  · have hcert := ch2A_L_d2b_1tau_cert hfam hL1t (RFlankV9.none (intLen C r - 1))
                      hfp2 (by omega) (by omega) (by omega)
                    exact emit_ch2A hS hD hT hno3 htot2 h2b_pre hflags hLA hRA .LR_d2b_TF
                      ⟨htot_val, hlf, hrf, ⟨k₁, k₂, hd2b_w, ⟨hk1_eq, hst1⟩, hR1⟩⟩
                      (by simpa [Ch2ACls.W, Ch2ACls.flL, Ch2ACls.flR, V10FlankMeta.tag] using hcert)
                      (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
                      (fun _ => hL1t) (fun h => absurd h (by decide))
                · by_cases hR1 : 5 ≤ intLen C r ∧ k₂ = intLen C r - 5 ∧
                      v10ColState C r (intLen C r - 2) = .st2
                  · obtain ⟨hD5, hk2_eq, hstR⟩ := hR1
                    have hR1t := (hk2_eq ▸ hp2).r1TauAt hS hD5 hstR
                    have hcert := ch2A_R_d2b_1tau_cert hfam LFlankV9.none hR1t hfp1
                      (by omega) (Nat.zero_le _) (by omega)
                    exact emit_ch2A hS hD hT hno3 htot2 h2b_pre hflags hLA hRA .LR_d2b_FT
                      ⟨htot_val, hlf, hrf, ⟨k₁, k₂, hd2b_w, hL1, hD5, hk2_eq, hstR⟩⟩
                      (by simpa [Ch2ACls.W, Ch2ACls.flL, Ch2ACls.flR, V10FlankMeta.tag] using hcert)
                      (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
                      (fun h => absurd h (by decide)) (fun _ => ⟨hD5, hR1t⟩)
                  · have hcert := ch2A_d2b_cert hfam LFlankV9.none (RFlankV9.none (intLen C r - 1))
                      hfp1 hfp2 h12 (by omega) (Nat.zero_le _) (by omega)
                    exact emit_ch2A hS hD hT hno3 htot2 h2b_pre hflags hLA hRA .LR_d2b_FF
                      ⟨htot_val, hlf, hrf, ⟨k₁, k₂, hd2b_w, hL1, hR1⟩⟩ hcert
                      (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
                      (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
          · -- `ov1x` (`W = 0`) via `v9Cert_plain` + `v10_raw_interior_credit`
            cases hlf : lf with
            | true =>
              cases hrf : rf with
              | true =>
                have hcert := v9Cert_plain (W := 0) hfam (LFlankV9.free (hLF_of hlf))
                  (RFlankV9.free (hRF_of hrf)) hraw2 (by rw [ite_eq_left hlf])
                  (by simp only [hlf, hrf, ite_true] at hlen2 ⊢; omega)
                  (by simp only [FamilyTag.baseW]; push_cast; linarith)
                exact emit_ch2A hS hD hT hno3 htot2 h2b_pre hflags hLA hRA .mid_ov1x
                  ⟨htot_val, hlf, hrf, hd2b⟩ hcert
                  (fun _ => hLF_of hlf) (fun _ => hRF_of hrf)
                  (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
              | false =>
                have hcert := v9Cert_plain (W := 0) hfam (LFlankV9.free (hLF_of hlf))
                  (RFlankV9.none (intLen C r - 1)) hraw2 (by rw [ite_eq_left hlf])
                  (by simp only [hlf, hrf, Bool.false_eq_true, ite_true, ite_false] at hlen2 ⊢; omega)
                  (by simp only [FamilyTag.baseW]; push_cast; linarith)
                exact emit_ch2A hS hD hT hno3 htot2 h2b_pre hflags hLA hRA .R_ov1x
                  ⟨htot_val, hlf, hrf, hd2b⟩ hcert
                  (fun _ => hLF_of hlf) (fun h => absurd h (by decide))
                  (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
            | false =>
              cases hrf : rf with
              | true =>
                have hcert := v9Cert_plain (W := 0) hfam LFlankV9.none (RFlankV9.free (hRF_of hrf))
                  hraw2 (Nat.zero_le _)
                  (by simp only [hlf, hrf, Bool.false_eq_true, ite_true, ite_false] at hlen2 ⊢; omega)
                  (by simp only [FamilyTag.baseW]; push_cast; linarith)
                exact emit_ch2A hS hD hT hno3 htot2 h2b_pre hflags hLA hRA .L_ov1x
                  ⟨htot_val, hlf, hrf, hd2b⟩ hcert
                  (fun h => absurd h (by decide)) (fun _ => hRF_of hrf)
                  (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
              | false =>
                have hcert := v9Cert_plain (W := 0) hfam LFlankV9.none (RFlankV9.none (intLen C r - 1))
                  hraw2 (Nat.zero_le _)
                  (by simp only [hlf, hrf, Bool.false_eq_true, ite_false] at hlen2 ⊢; omega)
                  (by simp only [FamilyTag.baseW]; push_cast; linarith)
                exact emit_ch2A hS hD hT hno3 htot2 h2b_pre hflags hLA hRA .LR_ov1x
                  ⟨htot_val, hlf, hrf, hd2b⟩ hcert
                  (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
                  (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
        | 3 =>
          -- **`S3_hi` Case A** (`s.total = 3`)
          have hraw3 : IntCreditV9 C r (if lf then 2 else 0)
              ((if rf then intLen C r - 3 else intLen C r - 1) - (if lf then 2 else 0))
              (900 * ddeg) := by
            have h := hraw; dsimp only at h; rw [htot_val] at h
            exact IntCreditV9.mono_val h (by push_cast; linarith)
          have hlen3 := IntCreditV9.length_pos hraw3 (by positivity)
          have hT9 : ((900 : ℤ) : ℝ) * ddeg ≤ intTEff C r := by
            have hc := concCredit_le_cleanConc hraw3.choose_spec.2
            rw [cleanStrip_cleanConc_eq hfam] at hc; push_cast; linarith
          by_cases hff : lf = false ∧ rf = false
          · have hm := s3HiCanon_meta
            by_cases htr : ∃ k₁ k₂ k₃, V10S3Pipe2Triple C r k₁ k₂ k₃
            · obtain ⟨k₁, k₂, k₃, htr_w⟩ := htr
              have ⟨h12, h23, hk3, ht10, ht11, _, _, ht30, ht31, hp1, hp2, hp3⟩ := htr_w
              have hL1_iff :
                  (∃ a b c, V10S3Pipe2Triple C r a b c ∧ a = 1 ∧ v10ColState C r 1 = .st2) ↔
                  (k₁ = 1 ∧ v10ColState C r 1 = .st2) :=
                ⟨fun ⟨a, _, _, ht', ha, hst⟩ =>
                  have ha_eq := v10RawState_jump_unique hS (by have := ht'.1; have := ht'.2.1; have := ht'.2.2.1; omega)
                    (by omega) ht'.2.2.2.1 ht'.2.2.2.2.1 ht10 ht11
                  ⟨ha_eq ▸ ha, hst⟩,
                 fun h => ⟨k₁, k₂, k₃, htr_w, h.1, h.2⟩⟩
              have hR1_iff :
                  (∃ a b c, V10S3Pipe2Triple C r a b c ∧ 5 ≤ intLen C r ∧ c = intLen C r - 5 ∧
                    v10ColState C r (intLen C r - 2) = .st2) ↔
                  (5 ≤ intLen C r ∧ k₃ = intLen C r - 5 ∧ v10ColState C r (intLen C r - 2) = .st2) :=
                ⟨fun ⟨_, _, c, ht', h5, hc, hst⟩ =>
                  have hc_eq := v10RawState_jump_unique hS ht'.2.2.1 hk3
                    ht'.2.2.2.2.2.2.2.1 ht'.2.2.2.2.2.2.2.2.1 ht30 ht31
                  ⟨h5, hc_eq ▸ hc, hst⟩,
                 fun h => ⟨k₁, k₂, k₃, htr_w, h.1, h.2.1, h.2.2⟩⟩
              have hfp1 := hp1.freePairAt hS (by omega)
              have hfp2 := hp2.freePairAt hS (by omega)
              have hfp3 := hp3.freePairAt hS hk3
              by_cases hL1 : k₁ = 1 ∧ v10ColState C r 1 = .st2
              · obtain ⟨hk1_eq, hst1⟩ := hL1
                have hL1t := (hk1_eq ▸ hp1).l1TauAt hS (by omega) hst1
                by_cases hR1 : 5 ≤ intLen C r ∧ k₃ = intLen C r - 5 ∧
                    v10ColState C r (intLen C r - 2) = .st2
                · obtain ⟨hD5, hk3_eq, hstR⟩ := hR1
                  have hR1t := (hk3_eq ▸ hp3).r1TauAt hS hD5 hstR
                  obtain ⟨sL, sR, hcert⟩ := s3_hi_LR1tau_half_cert hS hD5 hL1t hfp2 hR1t
                    (by omega) (by omega)
                  exact Or.inl (realize_s3Hi_plain hm.2.2.2.1.1 hm.2.2.2.1.2 (by decide)
                    (by simpa [V10FlankMeta.tag] using hcert) hD hT hflags hLA hRA
                    ⟨hT, hLA, hRA, Or.inl ⟨hS, hD, hno3, lf, rf,
                      by simp [hff.1], by simp [hff.2], fun _ => hff, hLF_of, hRF_of,
                      fun _ => hL1t, fun _ => ⟨hD5, hR1t⟩,
                      Or.inl ⟨htot_val, rfl, rfl, fun _ =>
                        ⟨⟨fun _ => hL1_iff.mpr ⟨hk1_eq, hst1⟩, fun _ => Or.inr rfl⟩,
                         ⟨fun _ => hR1_iff.mpr ⟨hD5, hk3_eq, hstR⟩, fun _ => Or.inr rfl⟩⟩⟩⟩⟩)
                · obtain ⟨sL, hcert⟩ := s3_hi_L1tau_half_cert hS hD hL1t hfp2 hfp3
                    (by omega) h23 (by omega)
                  exact Or.inl (realize_s3Hi_plain hm.2.1.1 hm.2.1.2 (by decide)
                    (by simpa [V10FlankMeta.tag] using hcert) hD hT hflags hLA hRA
                    ⟨hT, hLA, hRA, Or.inl ⟨hS, hD, hno3, lf, rf,
                      by simp [hff.1], by simp [hff.2], fun _ => hff, hLF_of, hRF_of,
                      fun _ => hL1t, fun h => absurd h (by decide),
                      Or.inl ⟨htot_val, rfl, rfl, fun _ =>
                        ⟨⟨fun _ => hL1_iff.mpr ⟨hk1_eq, hst1⟩, fun _ => Or.inl rfl⟩,
                         ⟨fun h => absurd h (by decide), fun h => absurd (hR1_iff.mp h) hR1⟩⟩⟩⟩⟩)
              · by_cases hR1 : 5 ≤ intLen C r ∧ k₃ = intLen C r - 5 ∧
                    v10ColState C r (intLen C r - 2) = .st2
                · obtain ⟨hD5, hk3_eq, hstR⟩ := hR1
                  have hR1t := (hk3_eq ▸ hp3).r1TauAt hS hD5 hstR
                  obtain ⟨sR, hcert⟩ := s3_hi_R1tau_half_cert hS hD5 hfp1 hfp2 hR1t
                    h12 (by omega)
                  exact Or.inl (realize_s3Hi_plain hm.2.2.1.1 hm.2.2.1.2 (by decide)
                    (by simpa [V10FlankMeta.tag] using hcert) hD hT hflags hLA hRA
                    ⟨hT, hLA, hRA, Or.inl ⟨hS, hD, hno3, lf, rf,
                      by simp [hff.1], by simp [hff.2], fun _ => hff, hLF_of, hRF_of,
                      fun h => absurd h (by decide), fun _ => ⟨hD5, hR1t⟩,
                      Or.inl ⟨htot_val, rfl, rfl, fun _ =>
                        ⟨⟨fun h => absurd h (by decide), fun h => absurd (hL1_iff.mp h) hL1⟩,
                         ⟨fun _ => hR1_iff.mpr ⟨hD5, hk3_eq, hstR⟩, fun _ => Or.inl rfl⟩⟩⟩⟩⟩)
                · exact Or.inl (realize_s3Hi_plain hm.1.1 hm.1.2 (by decide)
                    (V9Cert.of_intTEff_ge 900 (by norm_num) hT9) hD hT hflags hLA hRA
                    ⟨hT, hLA, hRA, Or.inl ⟨hS, hD, hno3, lf, rf,
                      by simp [hff.1], by simp [hff.2], fun _ => hff, hLF_of, hRF_of,
                      fun h => absurd h (by decide), fun h => absurd h (by decide),
                      Or.inl ⟨htot_val, rfl, rfl, fun _ =>
                        ⟨⟨fun h => absurd h (by decide), fun h => absurd (hL1_iff.mp h) hL1⟩,
                         ⟨fun h => absurd h (by decide), fun h => absurd (hR1_iff.mp h) hR1⟩⟩⟩⟩⟩)
            · exact Or.inl (realize_s3Hi_plain hm.1.1 hm.1.2 (by decide)
                (V9Cert.of_intTEff_ge 900 (by norm_num) hT9) hD hT hflags hLA hRA
                ⟨hT, hLA, hRA, Or.inl ⟨hS, hD, hno3, lf, rf,
                  by simp [hff.1], by simp [hff.2], fun _ => hff, hLF_of, hRF_of,
                  fun h => absurd h (by decide), fun h => absurd h (by decide),
                  Or.inl ⟨htot_val, rfl, rfl, fun _ =>
                    ⟨⟨fun h => absurd h (by decide), fun ⟨a, b, c, ht', _⟩ => absurd ⟨a, b, c, ht'⟩ htr⟩,
                     ⟨fun h => absurd h (by decide), fun ⟨a, b, c, ht', _⟩ => absurd ⟨a, b, c, ht'⟩ htr⟩⟩⟩⟩⟩)
          · exact Or.inl (emit_clean_s3Hi_plain hS hD hT hflags hLA hRA lf rf hLF_of hRF_of hraw3
              (fun h => by rw [ite_eq_left h])
              (fun h => by rw [ite_eq_left h] at hlen3 ⊢; split_ifs at hlen3 ⊢ <;> omega)
              (by split_ifs at hlen3 ⊢ <;> omega)
              (fun cid hmem hlf_c hrf_c =>
                have hnotff : ¬ (cid = 352 ∨ cid = 353 ∨ cid = 354 ∨ cid = 355) := fun h => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
                  rcases hmem with rfl | rfl | rfl | rfl
                  · exact hff ⟨Bool.eq_false_iff.mpr (mt hlf_c.mpr (by decide)),
                      Bool.eq_false_iff.mpr (mt hrf_c.mpr (by decide))⟩
                  · omega
                  · omega
                  · omega
                ⟨hT, hLA, hRA, Or.inl ⟨hS, hD, hno3, lf, rf, hlf_c, hrf_c,
                  fun h => (hnotff h).elim, hLF_of, hRF_of,
                  fun h => (hnotff (by omega)).elim, fun h => (hnotff (by omega)).elim,
                  Or.inl ⟨htot_val, rfl, rfl, fun h => (hnotff h).elim⟩⟩⟩))
        | n + 4 => omega

/-- 5. Master classifier for `CleanStrip` (`D ≥ 3`, `intTEff < 1200 * ddeg`), implementing
both Case B (`∃ st3` with adjacent re-anchoring, disjoint `1tau`, and `ch2B`) and Case A
(`2!!` disjoint banking, `clean_h0`, `clean_h1`, `ch2A`, and `S3_hi` Case A). -/
theorem classify_cleanStrip (hS : CleanStrip C r) (hD : 3 ≤ intLen C r)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg) :
    (∃ q : V10ClassRecord, V10RealizedRecord C r q ∧ NodeSemanticsV10 C r q.cls.nodeId) ∨
      SingleIntervalRefutedStrict C r := by
  classical
  by_cases hex3 : ∃ m, m < intLen C r - 2 ∧ v10ColState C r (m + 1) = .st3
  · exact (classify_cleanStrip_caseB hS hD hT hex3).imp_right fun href =>
      singleIntervalRefutedStrict_of_nonCh2A (h := href) fun h =>
        let ⟨m, hm, h3⟩ := hex3; h.2.2.1 m hm h3
  · exact classify_cleanStrip_caseA hS hD hT fun m hm h3 => hex3 ⟨m, hm, h3⟩

/-! ### Part 3: Master First Pass, Two-Pass Semantic Lift, and Final `OuterAssignment` Assembly -/

/-- Complete non-M1 per-interval classification: every non-M1 interval is either realized by a
510-catalog v10 record satisfying `NodeSemanticsV10`, or exhibits an explicit
`SingleIntervalRefutedStrict` witness. -/
theorem exists_nonM1_v10_record (hm : ¬ IsM1Edge C r) :
    (∃ q : V10ClassRecord, V10RealizedRecord C r q ∧ NodeSemanticsV10 C r q.cls.nodeId) ∨
      SingleIntervalRefutedStrict C r := by
  by_cases hT15 : ((1500 : ℤ) : ℝ) * ddeg ≤ intTEff C r
  · obtain ⟨hrec, hid⟩ := realize_bigCW_sink hT15
    refine Or.inl ⟨v10SinkRecord 363, hrec, ?_⟩
    unfold NodeSemanticsV10; rw [hid]
    refine ⟨by decide, ?_⟩
    have hm1 : (V10ExpectedMeta 363).isM1 = false := by decide
    have hsk : (V10ExpectedMeta 363).isSink = true := by decide
    simp only [hm1, Bool.false_eq_true, ite_false, hsk, ite_true]
    exact hT15
  · push Not at hT15
    by_cases hT12 : ((1200 : ℤ) : ℝ) * ddeg ≤ intTEff C r
    · by_cases hLA : LeftAnchorOK C r
      · by_cases hRA : RightAnchorOK C r
        · obtain ⟨hrec, hid⟩ := realize_s4_both_tri_sink hT12 hLA hRA
          refine Or.inl ⟨v10SinkRecord 356, hrec, ?_⟩
          unfold NodeSemanticsV10; rw [hid]
          refine ⟨by decide, ?_⟩
          have hm1 : (V10ExpectedMeta 356).isM1 = false := by decide
          have hsk : (V10ExpectedMeta 356).isSink = true := by decide
          simp only [hm1, Bool.false_eq_true, ite_false, hsk, ite_true, show (356 : ℕ) ≠ 363 by decide]
          exact ⟨hT12, fun _ => hLA, fun _ => hRA⟩
        · obtain ⟨hrec, hid⟩ := realize_s4_Ltri_sink hT12 hLA
          refine Or.inl ⟨v10SinkRecord 249, hrec, ?_⟩
          unfold NodeSemanticsV10; rw [hid]
          refine ⟨by decide, ?_⟩
          have hm1 : (V10ExpectedMeta 249).isM1 = false := by decide
          have hsk : (V10ExpectedMeta 249).isSink = true := by decide
          have hra : (V10ExpectedMeta 249).rightAnc = 0 := by decide
          simp only [hm1, Bool.false_eq_true, ite_false, hsk, ite_true,
            show (249 : ℕ) ≠ 363 by decide, hra]
          exact ⟨hT12, fun _ => hLA, fun h => absurd h (by decide)⟩
      · by_cases hRA : RightAnchorOK C r
        · obtain ⟨hrec, hid⟩ := realize_s4_Rtri_sink hT12 hRA
          refine Or.inl ⟨v10SinkRecord 250, hrec, ?_⟩
          unfold NodeSemanticsV10; rw [hid]
          refine ⟨by decide, ?_⟩
          have hm1 : (V10ExpectedMeta 250).isM1 = false := by decide
          have hsk : (V10ExpectedMeta 250).isSink = true := by decide
          have hla : (V10ExpectedMeta 250).leftAnc = 0 := by decide
          simp only [hm1, Bool.false_eq_true, ite_false, hsk, ite_true,
            show (250 : ℕ) ≠ 363 by decide, hla]
          exact ⟨hT12, fun h => absurd h (by decide), fun _ => hRA⟩
        · exact (classify_doubleEnd hm hLA hRA hT15).imp_right fun href =>
            singleIntervalRefutedStrict_of_nonCh2A (h := href) fun ⟨hS, hD, _, _⟩ =>
              let h0 := cleanAt_of_cleanStrip hS (by omega : 0 + 2 ≤ intLen C r)
              hLA (leftAnchorOK_iff_first.mpr ⟨h0.2.2, le_of_eq h0.1⟩)
    · push Not at hT12
      rcases nonM1_lt_150_cases hm hT15 with ⟨hfam, _, _, _⟩ | hfam | ⟨tag, hfam, h0, hne, _, _⟩ | ⟨_, hge12, _, _⟩
      · cases hfam with
        | triD1 hlen htri =>
          obtain ⟨q, hq, hcid⟩ := realize_triD1 hlen htri
          have hns : (V10ExpectedMeta q.cls.nodeId).isSink = false := by
            by_contra hs
            have hW := ((v10_lift_flags ⟨q.cls.nodeId, hq.agrees.hid⟩).2 (Bool.eq_true_of_not_eq_false hs)).1
            dsimp only at hW
            have hge := hq.ok.hzone.intTEff_ge
            rw [hq.agrees.hW] at hge
            have h12 : ((1200 : ℤ) : ℝ) ≤ ((600 - (V10ExpectedMeta q.cls.nodeId).W_lo : ℤ) : ℝ) := by
              exact_mod_cast (by omega : (1200 : ℤ) ≤ 600 - (V10ExpectedMeta q.cls.nodeId).W_lo)
            nlinarith [ddeg_pos]
          exact Or.inl ⟨q, hq, nodeSem_of_realized_canon hq hcid (by decide) hns
            (Or.inl ⟨rfl, .triD1 hlen htri⟩)⟩
      · cases hfam with
        | cleanStrip hlen hdeg4 htri =>
          have hD3 : 3 ≤ intLen C r := by have := intLen_ne_two C r; omega
          have hS : CleanStrip C r := ⟨intTEff_le_five_pi_div_six hT12,
            fun j hj1 hj2 => by
              have h4 := hdeg4 ⟨j - 1, by omega⟩
              simpa only [show j - 1 + 1 = j by omega] using h4,
            fun j hj => htri.tri hj⟩
          exact classify_cleanStrip hS hD3 hT12
      · cases tag with
        | triD1 | cleanStrip | doubleDefect | highDefect => simp [FamilyTag.baseW] at h0
        | m1Edge => exact absurd rfl hne
        | E5_5 => cases hfam with | E5_5 hlen _ _ _ _ => exact absurd hlen (intLen_ne_two C r)
        | E5_nt => cases hfam with | E5_nt hlen _ _ _ _ => exact absurd hlen (intLen_ne_two C r)
        | Ent_5 => cases hfam with | Ent_5 hlen _ _ _ _ => exact absurd hlen (intLen_ne_two C r)
        | A5 => exact (classify_end .a5 hfam hT12).imp_right fun href =>
            singleIntervalRefutedStrict_of_nonCh2A (h := href) fun h =>
              not_cleanStrip_of_refuted_family hfam (Or.inl rfl) h.1
        | Ant => exact (classify_end .ant hfam hT12).imp_right fun href =>
            singleIntervalRefutedStrict_of_nonCh2A (h := href) fun h =>
              not_cleanStrip_of_refuted_family hfam (Or.inr (Or.inl rfl)) h.1
        | m5e => exact (classify_end .m5e hfam hT12).imp_right fun href =>
            singleIntervalRefutedStrict_of_nonCh2A (h := href) fun h =>
              not_cleanStrip_of_refuted_family hfam (Or.inr (Or.inr (Or.inl rfl))) h.1
        | mnte => exact (classify_end .mnte hfam hT12).imp_right fun href =>
            singleIntervalRefutedStrict_of_nonCh2A (h := href) fun h =>
              not_cleanStrip_of_refuted_family hfam (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) h.1
        | m5i => exact (classify_m5i hfam hT12).imp_right fun href =>
            singleIntervalRefutedStrict_of_nonCh2A (h := href) fun h =>
              not_cleanStrip_of_refuted_family hfam (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) h.1
        | mnti => exact (classify_mnti hfam hT12).imp_right fun href =>
            singleIntervalRefutedStrict_of_nonCh2A (h := href) fun h =>
              not_cleanStrip_of_refuted_family hfam (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) h.1
      · exact absurd hge12 (not_le.mpr hT12)

/-- Semantic lift for M1 band records produced by `exists_m1_class_record`. -/
theorem m1_record_nodeSemantics {q : V10ClassRecord} (hm : IsM1Edge C r)
    (hq : V10RealizedRecord C r q) {b : M1Band} (hid : q.cls.nodeId = m1BandId b) :
    NodeSemanticsV10 C r q.cls.nodeId := by
  unfold NodeSemanticsV10
  refine ⟨hq.agrees.hid, ?_⟩
  cases b with
  | lo | loT6 | hi | h3 | s4 =>
    have hm1 : (V10ExpectedMeta q.cls.nodeId).isM1 = true := by rw [hid]; decide
    have hns : (V10ExpectedMeta q.cls.nodeId).isSink = false := by rw [hid]; decide
    rw [ite_eq_left hm1]
    exact ⟨hm, hq.agrees.hgeom ▸ hq.ok.hgeom (hq.agrees.hsink.trans hns)⟩
  | big =>
    have h363 : q.cls.nodeId = 363 := by rw [hid]; rfl
    have hge := hq.ok.hzone.intTEff_ge
    have hW : (V10ExpectedMeta q.cls.nodeId).W_lo = -900 := by rw [h363]; decide
    rw [hq.agrees.hW, hW] at hge
    rw [h363]
    have hm1 : (V10ExpectedMeta 363).isM1 = false := by decide
    have hsk : (V10ExpectedMeta 363).isSink = true := by decide
    simp only [hm1, Bool.false_eq_true, ite_false, hsk, ite_true]
    norm_num at hge ⊢; exact hge

/-- Two-pass M1 + non-M1 realization preserving `NodeSemanticsV10` on EVERY interval. -/
theorem exists_v10_two_pass_sem
    (hbase : ∀ r, ¬ IsM1Edge C r →
      ∃ q : V10ClassRecord, V10RealizedRecord C r q ∧ NodeSemanticsV10 C r q.cls.nodeId) :
    ∃ recOf : Fin (numIntervals C) → V10ClassRecord,
      (∀ r, V10RealizedRecord C r (recOf r) ∧ NodeSemanticsV10 C r (recOf r).cls.nodeId) ∧
      M1RawSupply C (fun r => (recOf r).cls) ∧
      (∀ r, IsM1Edge C r → M1RecordSupply C (cycPrev (numIntervals_pos C) r) r
        (recOf (cycPrev (numIntervals_pos C) r)).cls
        (recOf (cycNext (numIntervals_pos C) r)).cls (recOf r)) := by
  classical
  let base (r : Fin (numIntervals C)) : V10ClassRecord :=
    if hn : ¬ IsM1Edge C r then Classical.choose (hbase r hn)
    else m1ClassRecord .lo 0 0 false false
  have hbaseOK (r : Fin (numIntervals C)) (hn : ¬ IsM1Edge C r) :
      V10RealizedRecord C r (base r) ∧ NodeSemanticsV10 C r (base r).cls.nodeId := by
    simpa only [base, dite_eq_left hn] using Classical.choose_spec (hbase r hn)
  have hchoices (r : Fin (numIntervals C)) :
      ∃ q : V10ClassRecord, V10RealizedRecord C r q ∧ NodeSemanticsV10 C r q.cls.nodeId ∧
        (¬ IsM1Edge C r → q = base r) ∧
        (IsM1Edge C r → M1RecordSupply C (cycPrev (numIntervals_pos C) r) r
          (base (cycPrev (numIntervals_pos C) r)).cls
          (base (cycNext (numIntervals_pos C) r)).cls q) := by
    by_cases hm : IsM1Edge C r
    · obtain ⟨hnL, hnR⟩ := m1_neighbors_nonM1 hm
      have hl := (hbaseOK _ hnL).1
      have hr := (hbaseOK _ hnR).1
      obtain ⟨q, hq, hs, b, _, hid⟩ := exists_m1_class_record (cycNext_cycPrev _ r) hm
        _ _ hl.ok hr.ok hl.reserves.2 hr.reserves.1
      exact ⟨q, hq, m1_record_nodeSemantics hm hq hid, fun hn => (hn hm).elim, fun _ => hs⟩
    · exact ⟨base r, (hbaseOK r hm).1, (hbaseOK r hm).2, fun _ => rfl, fun hh => (hm hh).elim⟩
  choose recOf hc hsem he hs using hchoices
  have hs' (r : Fin (numIntervals C)) (hm : IsM1Edge C r) :
      M1RecordSupply C (cycPrev (numIntervals_pos C) r) r
        (recOf (cycPrev (numIntervals_pos C) r)).cls
        (recOf (cycNext (numIntervals_pos C) r)).cls (recOf r) := by
    obtain ⟨hnL, hnR⟩ := m1_neighbors_nonM1 hm
    rw [he _ hnL, he _ hnR]
    exact hs r hm
  exact ⟨recOf, fun r => ⟨hc r, hsem r⟩, m1RawSupply_of_recordSupplies recOf hc hs', hs'⟩

/-- **Master V10 geometric classification theorem (certificate-independent):**
either some boundary interval falls into an explicit `SingleIntervalRefutedStrict` hole/tail, or
every interval on `C` receives a verified 510-catalog `V10ClassRecord` satisfying
`V10RealizedRecord`, `NodeSemanticsV10`, `M1RawSupply`, and `M1RecordSupply`. -/
theorem exists_v10_classification (C : OuterBoundary M.X) :
    (∃ r : Fin (numIntervals C), SingleIntervalRefutedStrict C r) ∨
    ∃ recOf : Fin (numIntervals C) → V10ClassRecord,
      (∀ r, V10RealizedRecord C r (recOf r) ∧ NodeSemanticsV10 C r (recOf r).cls.nodeId) ∧
      M1RawSupply C (fun r => (recOf r).cls) ∧
      (∀ r, IsM1Edge C r → M1RecordSupply C (cycPrev (numIntervals_pos C) r) r
        (recOf (cycPrev (numIntervals_pos C) r)).cls
        (recOf (cycNext (numIntervals_pos C) r)).cls (recOf r)) := by
  classical
  by_cases href : ∃ r : Fin (numIntervals C), SingleIntervalRefutedStrict C r
  · exact Or.inl href
  · refine Or.inr (exists_v10_two_pass_sem (C := C) fun r hm => ?_)
    rcases exists_nonM1_v10_record (C := C) (r := r) hm with hok | hbad
    · exact hok
    · exact absurd ⟨r, hbad⟩ href

/-- **Complete V10 `OuterAssignment` assembly theorem (certificate-independent):**
either some interval satisfies `SingleIntervalRefutedStrict`, or there exists a full `OuterAssignment`
`A` over any agreeing 510-row table with:
- `NodeSemanticsV10 C r (A.I r)` on every interval `r`,
- `emSeq = 1` genuine overlap (`emSeqV9_one_overlap`) and `emSeq = 2` M1 reservation
  (`emV9_two_reservation`),
- legal transitions in `legalOut` and `RuleWindowGeom` + truthful anchor caps on every non-sink
  rule window. -/
theorem exists_v10_outerAssignment (C : OuterBoundary M.X)
    (W_node : ℕ → ℤ) (rightAnc leftAnc : ℕ → ℕ)
    (nodeGeom : ℕ → GeomBlockSpec) (isSink : ℕ → Bool)
    (ht : V10TablesAgree W_node rightAnc leftAnc nodeGeom isSink)
    (hRlt : ∀ n, rightAnc n < 4)
    (legalOut : ℕ → List BaseEdge) (hcomplete : V10LegalOutComplete legalOut) :
    (∃ r : Fin (numIntervals C), SingleIntervalRefutedStrict C r) ∨
    ∃ recOf : Fin (numIntervals C) → V10ClassRecord,
      (∀ r, V10RealizedRecord C r (recOf r) ∧ NodeSemanticsV10 C r (recOf r).cls.nodeId) ∧
      M1RawSupply C (fun r => (recOf r).cls) ∧
      (∀ r, IsM1Edge C r → M1RecordSupply C (cycPrev (numIntervals_pos C) r) r
        (recOf (cycPrev (numIntervals_pos C) r)).cls
        (recOf (cycNext (numIntervals_pos C) r)).cls (recOf r)) ∧
    ∃ A : OuterAssignment M C,
      A.I = (fun r => (recOf r).cls.nodeId) ∧
      A.emSeq = emSeqV9 C (fun r => (recOf r).cls) ∧
      A.rightAnc = rightAnc ∧ A.leftAnc = leftAnc ∧ A.W_node = W_node ∧
      (∀ r, NodeSemanticsV10 C r (A.I r)) ∧
      (∀ r, A.emSeq r = 1 →
        ((recOf r).cls.UR ∩ (recOf (cycNext (numIntervals_pos C) r)).cls.UL).Nonempty) ∧
      (∀ r, A.emSeq r = 2 →
        (IsM1Edge C (cycNext (numIntervals_pos C) r) ∧
          ∃ sOpt : Option Plane,
            (∀ s, sOpt = some s → s ∈ (recOf r).cls.UR ∩
              cornerUpperL_gen C r (intLen C r - 3)) ∧
            (cornerUpperL_gen C r (intLen C r - 3) \
              (match sOpt with | none => ∅ | some s => {s})).card ≤ 1) ∨
        (IsM1Edge C r ∧
          ∃ sOpt : Option Plane,
            (∀ s, sOpt = some s → s ∈ (recOf (cycNext (numIntervals_pos C) r)).cls.UL ∩
              cornerUpperR_gen C r) ∧
            (cornerUpperR_gen C r \
              (match sOpt with | none => ∅ | some s => {s})).card ≤ 1)) ∧
      (∀ r, ∃ e ∈ legalOut (A.I r),
        e.j = A.I (cycNext (numIntervals_pos C) r) ∧ e.em = A.emSeq r ∧ e.we = A.w_e r) ∧
      (∀ (rEnd : Fin (numIntervals C)) (rule : RuleSpec),
        RuleOccursEndingAt (numIntervals_pos C) A.I A.emSeq rightAnc leftAnc rEnd rule →
        rule.la ≤ 1 → rule.ra ≤ 1 → (∀ n ∈ rule.nodes, isSink n = false) →
        RuleWindowGeom C nodeGeom
          (Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd) rule ∧
        (rule.la = 1 →
          (unitNbs M.X (C.poly.v (C.poly.prev (deg3Idx C
            (Nat.iterate (cycPrev (numIntervals_pos C))
              (rule.nodes.length - 1) rEnd))))).card ≤ 4) ∧
        (rule.ra = 1 →
          (unitNbs M.X (C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C)
            (Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd)
            rule.nodes.length))))).card ≤ 4)) := by
  rcases exists_v10_classification C with href | ⟨recOf, hcsem, hM1, hs⟩
  · exact Or.inl href
  · have hc : ∀ r, V10RealizedRecord C r (recOf r) := fun r => (hcsem r).1
    obtain ⟨A, hAI, hAem, hAr, hAl, hAW, hleg, hwin⟩ :=
      v10_assignment_of_classified_records recOf W_node rightAnc leftAnc nodeGeom isSink
        ht hRlt (fun r => (hc r).agrees) (fun r => (hc r).ok) (fun r => (hc r).bin) hM1
        (fun r hm => (hc r).isM1Edge hm) legalOut hcomplete
    refine Or.inr ⟨recOf, hcsem, hM1, hs, A, hAI, hAem, hAr, hAl, hAW,
      fun r => by rw [hAI]; exact (hcsem r).2,
      fun r he =>
        let ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp (emSeqV9_one_overlap recOf (hAem ▸ he))
        ⟨x, Finset.mem_inter.mpr ⟨hx1, hx2⟩⟩,
      fun r he => emV9_two_reservation recOf hc hs r (hAem ▸ he),
      hleg, hwin⟩

end Part2

#print axioms IntCreditV9.union_disjoint
#print axioms IntCreditV9.mono_val
#print axioms v10_raw_prefix_credit
#print axioms col3At_of_st3
#print axioms subStrip_subConc_lt_of_disjoint_credit
#print axioms subStrip_subConc_nonneg
#print axioms subStrip_subConc_ge_left_pair
#print axioms subStrip_subConc_ge_right_pair
#print axioms subStrip_subConc_ge_credit
#print axioms exists_m5i_subStrips
#print axioms exists_mnti_subStrips
#print axioms classify_m5i
#print axioms classify_mnti
#print axioms classify_cleanStrip
#print axioms exists_nonM1_v10_record
#print axioms m1_record_nodeSemantics
#print axioms exists_v10_two_pass_sem
#print axioms exists_v10_classification
#print axioms exists_v10_outerAssignment

/-! ### Part 4: `ch2B` `Rm = 2` Age-Guarded Semantic Alignment (`NodeSemanticsV10V2`) -/

section Part4

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X} {r : Fin (numIntervals C)}

/-- Exact geometric witness for `ch2B` matching `CertRuleCh2B.ch2B_rfOf`
(`rf` requires `3 ≤ Rm` or `2 ≤ (v10RawState C r (intLen C r - 3)).age`). -/
def Ch2BMatchesV2 (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (lf rf : Bool) (Lm Rm : ℕ) : Prop :=
  (2 ≤ Lm → (v10RawState C r (Lm - 2)).total = 0) ∧
  (∀ (sz : ℕ) (ctxP : SubStripCtx C r (Lm + 2) sz),
    1 ≤ sz → Lm + 2 + sz + 2 = intLen C r →
    (∀ j : Fin (sz + 1), ctxP.τ j = intConc C r (Lm + 2 + j.val)) →
    (∀ i : Fin sz, ctxP.U i = v10Upper C r (Lm + 2 + i.val + 1)) →
    (ctxP.subRawState (sz - 1)).total = 0) ∧
  (v10RawState C r (intLen C r - 3)).total ≤ 2 ∧
  lf = (decide (2 ≤ Lm) && !(v10RawState C r (Lm - 1)).leftBusy &&
    decide ((v10RawState C r (Lm - 1)).inOneX.val ≠ 1)) ∧
  rf = (decide (2 ≤ Rm) && decide (v10ColState C r (intLen C r - 2) = .st2) &&
    (decide (3 ≤ Rm) || decide (2 ≤ (v10RawState C r (intLen C r - 3)).age)))

/-- Exact `2!!` disjoint-defect exclusion established by `classify_cleanStrip_caseA`
before emitting any `ch2A` node (matching `CertRuleCh2A.ch2A_stepAllowed`). -/
def Ch2ANoTwoBangDisjoint (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : Prop :=
  (¬ ∃ k_b, IsTwoBangStep C r k_b ∧ 2 ≤ k_b ∧ 1 ≤ (v10RawState C r (k_b - 2)).total) ∧
  (¬ ∃ (k_b : ℕ), IsTwoBangStep C r k_b ∧ ∃ (sz : ℕ) (ctxP : SubStripCtx C r (k_b + 3) sz),
      1 ≤ sz ∧ (∀ j : Fin (sz + 1), ctxP.τ j = intConc C r (k_b + 3 + j.val)) ∧
      (∀ i : Fin sz, ctxP.U i = v10Upper C r (k_b + 3 + i.val + 1)) ∧
      (ctxP.subRawState (sz - 1)).total = 1)

/-- Single-interval `ch2B` `Rm = 2, col = .st2, age < 2` uncovered witness
(`ch2BCanon lf false Lm 2 = none`), refuted in `OuterRuleSound` via `ch2B_close_rm2_age_lt2`. -/
inductive Ch2BRm2AgeLt2Close (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : Prop where
  | mk (lf : Bool) (Lm : ℕ)
      (hS : CleanStrip C r)
      (hD : intLen C r = Lm + 5)
      (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
      (hcol3 : Col3At C r Lm)
      (hfirst : ∀ m < Lm, v10ColState C r (m + 1) ≠ .st3)
      (hch2b : Ch2BMatches C r lf true Lm 2)
      (hst2 : v10ColState C r (intLen C r - 2) = .st2)
      (hage : (v10RawState C r (intLen C r - 3)).age < 2)
      (hmiss : ch2BCanon lf false Lm 2 = none) :
      Ch2BRm2AgeLt2Close C r

/-- Canonical geometric semantics body aligned with `CertRuleCh2B.ch2B_rfOf`. -/
def V10CanonBodyV2 (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (cid : ℕ) : Prop :=
  (cid = 0 ∧ IntervalNodeFamily C r .triD1) ∨
  (cleanH0Canon (intLen C r) = some cid ∧ CleanStrip C r ∧ 3 ≤ intLen C r ∧
    intTEff C r < ((1200 : ℤ) : ℝ) * ddeg ∧
    (∀ m < intLen C r - 2, v10ColState C r (m + 1) ≠ .st3) ∧
    (v10RawState C r (intLen C r - 3)).total = 0 ∧
    (v10RawState C r (intLen C r - 3)).leftFree (intLen C r - 2) = true ∧
    (v10RawState C r (intLen C r - 3)).rightFree (intLen C r - 2) = true ∧
    LFreeAt C r ∧ RFreeAt C r (intLen C r - 3)) ∨
  (∃ cls : H1Cls, cleanH1Canon cls (intLen C r) = some cid ∧ CleanStrip C r ∧
    3 ≤ intLen C r ∧ intTEff C r < ((1200 : ℤ) : ℝ) * ddeg ∧
    (∀ m < intLen C r - 2, v10ColState C r (m + 1) ≠ .st3) ∧
    (v10RawState C r (intLen C r - 3)).total ≤ 1 ∧ H1ClsMatches C r cls ∧
    (cls.flL = .plain → LFreeAt C r) ∧
    (cls.flR = .plain → RFreeAt C r (intLen C r - 3)) ∧
    (cls = .L_1tau → L1TauAt C r) ∧
    (cls = .R_1tau → 5 ≤ intLen C r ∧ R1TauAt C r (intLen C r - 5))) ∨
  (∃ cls : Ch2ACls, ch2ACanon cls (intLen C r) = some cid ∧ CleanStrip C r ∧
    3 ≤ intLen C r ∧ intTEff C r < ((1200 : ℤ) : ℝ) * ddeg ∧
    (∀ m < intLen C r - 2, v10ColState C r (m + 1) ≠ .st3) ∧
    (v10RawState C r (intLen C r - 3)).total ≤ 2 ∧ Ch2AClsMatches C r cls ∧
    Ch2ANoTwoBangDisjoint C r ∧
    (cls.flL = .plain → LFreeAt C r) ∧
    (cls.flR = .plain → RFreeAt C r (intLen C r - 3)) ∧
    ((cls = .L_d2b_1tau ∨ cls = .LR_d2b_TF ∨ cls = .LR_d2b_TT) → L1TauAt C r) ∧
    ((cls = .R_d2b_1tau ∨ cls = .LR_d2b_FT ∨ cls = .LR_d2b_TT) →
      5 ≤ intLen C r ∧ R1TauAt C r (intLen C r - 5))) ∨
  (∃ lf rf Lm Rm, ch2BCanon lf rf Lm Rm = some cid ∧ CleanStrip C r ∧
    intLen C r = Lm + Rm + 3 ∧ intTEff C r < ((1200 : ℤ) : ℝ) * ddeg ∧
    Col3At C r Lm ∧ (∀ m < Lm, v10ColState C r (m + 1) ≠ .st3) ∧
    Ch2BMatchesV2 C r lf rf Lm Rm ∧
    (lf = true → 2 ≤ Lm ∧ LFreeAt C r) ∧
    (rf = true → 2 ≤ Rm ∧ RFreeAt C r (intLen C r - 3))) ∨
  (∃ k fl n, endH2Canon k fl n = some cid ∧ IntervalNodeFamily C r k.familyTag ∧
    intLen C r = k.lenOf n ∧ intTEff C r < ((900 : ℤ) : ℝ) * ddeg ∧
    EndH2Matches C r k fl n ∧
    (k.h2FlL fl = .plain → LFreeAt C r) ∧
    (k.h2FlR fl = .plain → RFreeAt C r (intLen C r - 3))) ∨
  (∃ k n, endH3SetCanon k n = some cid ∧ IntervalNodeFamily C r k.familyTag ∧
    intLen C r = k.lenOf n ∧
    ((900 : ℤ) : ℝ) * ddeg ≤ intTEff C r ∧ intTEff C r < ((1200 : ℤ) : ℝ) * ddeg ∧
    (4 ≤ intLen C r →
      ∃ ctx : SubStripCtx C r k.subOff (k.subSz n), EndSubCtx C r k n ctx ∧
        (ctx.subRawState (k.subSz n - 1)).total ≤ 1)) ∨
  (∃ k cls n, endH3ClsCanon k cls n = some cid ∧ IntervalNodeFamily C r k.familyTag ∧
    intLen C r = k.lenOf n ∧
    ((900 : ℤ) : ℝ) * ddeg ≤ intTEff C r ∧ intTEff C r < ((1200 : ℤ) : ℝ) * ddeg ∧
    (4 ≤ intLen C r →
      ∃ ctx : SubStripCtx C r k.subOff (k.subSz n), EndSubCtx C r k n ctx ∧
        EndH3ClsMatches C r k n ctx cls) ∧
    (k.h3FlL cls = .plain → LFreeAt C r) ∧
    (k.h3FlR cls = .plain → RFreeAt C r (intLen C r - 3)) ∧
    (k.h3FlL cls = .twoTau (-265) → H3OneTwoTauL C r) ∧
    (k.h3FlR cls = .twoTau (-265) → 5 ≤ intLen C r ∧ H3OneTwoTauR C r (intLen C r - 5))) ∨
  (∃ t0 tL k, doubleEndCanon t0 tL k = some cid ∧ DoubleEnd C r ∧
    intLen C r = k + 3 ∧ intTEff C r < ((1500 : ℤ) : ℝ) * ddeg ∧
    ¬ LeftAnchorOK C r ∧ ¬ RightAnchorOK C r ∧ IntervalFlags C r false t0 tL) ∨
  (∃ lf rf L4 R4 u5, m5iCanon lf rf L4 R4 = some cid ∧ IntervalNodeFamily C r .m5i ∧
    1 ≤ L4 ∧ 1 ≤ R4 ∧ intLen C r = L4 + R4 + 2 ∧ intTEff C r < ((1200 : ℤ) : ℝ) * ddeg ∧
    OuterV10CornerCompose.M5CornerData C r L4 u5 ∧ M5iH2Matches C r lf rf L4 R4 u5 ∧
    (lf = true → (L4 = 1 ∧ Mid5LawAL C r u5) ∨ (2 ≤ L4 ∧ LFreeAt C r)) ∧
    (rf = true → (R4 = 1 ∧ Mid5LawAR C r L4 u5) ∨ (2 ≤ R4 ∧ RFreeAt C r (intLen C r - 3)))) ∨
  (∃ is33 lf rf L4 R4 wA wB, mntiCanon is33 lf rf L4 R4 = some cid ∧
    IntervalNodeFamily C r .mnti ∧ intLen C r = L4 + R4 + 3 ∧
    intTEff C r < ((1200 : ℤ) : ℝ) * ddeg ∧ MntiCornerData C r L4 wA wB ∧
    (is33 = true ↔ IsOnly33 C r L4 wA wB) ∧ MntiH2Matches C r lf rf L4 R4 wA wB ∧
    (lf = true → 2 ≤ L4 ∧ LFreeAt C r) ∧
    (rf = true → 2 ≤ R4 ∧ RFreeAt C r (intLen C r - 3))) ∨
  (cid ∈ ([352, 353, 354, 355, 357, 359, 361] : List ℕ) ∧ S3HiSem C r cid)

/-- Per-node geometric semantics across all 510 lifted IDs (`0..509`) with `Ch2BMatchesV2`. -/
def NodeSemanticsV10V2 (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (nodeId : ℕ) : Prop :=
  let m := V10ExpectedMeta nodeId
  let cid := v10DPCanon nodeId
  nodeId < 510 ∧
  (if m.isM1 then
    IsM1Edge C r ∧ IntervalNodeOK C m.geom r
  else if m.isSink then
    (if nodeId = 363 then ((1500 : ℤ) : ℝ) * ddeg ≤ intTEff C r
     else ((1200 : ℤ) : ℝ) * ddeg ≤ intTEff C r ∧
       (m.leftAnc = 1 → LeftAnchorOK C r) ∧ (m.rightAnc = 1 → RightAnchorOK C r))
  else
    IntervalNodeOK C m.geom r ∧ V10CanonBodyV2 C r cid)

theorem nodeSemV2_of_realized_canon {q : V10ClassRecord} {cid : ℕ}
    (hq : V10RealizedRecord C r q) (hcid : v10DPCanon q.cls.nodeId = cid)
    (hspec : V10CanonSpec cid)
    (hns : (V10ExpectedMeta q.cls.nodeId).isSink = false)
    (hbody : V10CanonBodyV2 C r cid) :
    NodeSemanticsV10V2 C r q.cls.nodeId := by
  have hm1 : (V10ExpectedMeta q.cls.nodeId).isM1 = false :=
    (v10_lift_flags ⟨q.cls.nodeId, hq.agrees.hid⟩).1 (hcid ▸ hspec)
  have hgeom : IntervalNodeOK C (V10ExpectedMeta q.cls.nodeId).geom r :=
    hq.agrees.hgeom ▸ hq.ok.hgeom (hq.agrees.hsink.trans hns)
  refine ⟨hq.agrees.hid, ?_⟩
  simp only [hm1, hns, Bool.false_eq_true, ite_false, hcid]
  exact ⟨hgeom, hbody⟩

theorem realize_hasMeta_sem_v2 {cid : ℕ} {W : ℤ} {flL flR : V10FlankMeta} {la ra : ℕ} {t0 tL : Bool}
    (hm : V10CanonHasMeta cid W flL flR la ra t0 tL)
    {sL sR : ℝ} {V U : Finset Plane}
    (hcert : V9Cert C r W flL.tag flR.tag sL sR V U)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hflags : IntervalFlags C r false t0 tL)
    (hdmin : (V10ExpectedMeta cid).dMin ≤ intLen C r)
    (hLA : la = 1 → LeftAnchorOK C r) (hRA : ra = 1 → RightAnchorOK C r)
    (hbody : V10CanonBodyV2 C r cid) :
    ∃ q : V10ClassRecord, V10RealizedRecord C r q ∧ NodeSemanticsV10V2 C r q.cls.nodeId := by
  have hcap : intTEff C r < (((if la == 1 && ra == 1 then (1200 : ℤ) else (1500 : ℤ)) : ℤ) : ℝ) * ddeg := by
    split_ifs <;> (push_cast at hT ⊢; linarith [ddeg_pos])
  obtain ⟨q, hq, hcid⟩ := realize_of_hasMeta hm hcert hcap hflags hdmin hLA hRA
  have hns : (V10ExpectedMeta q.cls.nodeId).isSink = false := by
    by_contra hs
    have hW := ((v10_lift_flags ⟨q.cls.nodeId, hq.agrees.hid⟩).2 (Bool.eq_true_of_not_eq_false hs)).1
    dsimp only at hW
    have hge := hq.ok.hzone.intTEff_ge
    rw [hq.agrees.hW] at hge
    have h12 : ((1200 : ℤ) : ℝ) ≤ ((600 - (V10ExpectedMeta q.cls.nodeId).W_lo : ℤ) : ℝ) := by
      exact_mod_cast (by omega : (1200 : ℤ) ≤ 600 - (V10ExpectedMeta q.cls.nodeId).W_lo)
    nlinarith [ddeg_pos]
  exact ⟨q, hq, nodeSemV2_of_realized_canon hq hcid hm.1 hns hbody⟩

private theorem realize_s3Hi_plain_v2 {cid : ℕ} {flL flR : V10FlankMeta}
    (hmeta : V10CanonHasMeta cid (-300) flL flR 1 1 true true)
    (hdmin : (V10ExpectedMeta cid).dMin = 3)
    (hcid_mem : cid ∈ ([352, 353, 354, 355, 357, 359, 361] : List ℕ))
    {sL sR : ℝ} {V U : Finset Plane}
    (hcert : V9Cert C r (-300) flL.tag flR.tag sL sR V U)
    (hD : 3 ≤ intLen C r) (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hflags : IntervalFlags C r false true true)
    (hLA : LeftAnchorOK C r) (hRA : RightAnchorOK C r)
    (hsem : S3HiSem C r cid) :
    ∃ q : V10ClassRecord, V10RealizedRecord C r q ∧ NodeSemanticsV10V2 C r q.cls.nodeId :=
  realize_hasMeta_sem_v2 hmeta hcert hT hflags (by omega) (fun _ => hLA) (fun _ => hRA)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨hcid_mem, hsem⟩)))))))))))

private theorem emit_clean_s3Hi_plain_v2 (hS : CleanStrip C r) (hD : 3 ≤ intLen C r)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hflags : IntervalFlags C r false true true)
    (hLA : LeftAnchorOK C r) (hRA : RightAnchorOK C r)
    (lf rf : Bool)
    (hLF : lf = true → LFreeAt C r)
    (hRF : rf = true → RFreeAt C r (intLen C r - 3))
    {lo len : ℕ} (hcred : IntCreditV9 C r lo len (900 * ddeg))
    (hL : lf = true → 2 ≤ lo) (hR : rf = true → lo + len ≤ intLen C r - 3)
    (hRle : lo + len ≤ intLen C r - 1)
    (hsem : ∀ cid, cid ∈ ([352, 357, 359, 361] : List ℕ) →
      ((cid = 359 ∨ cid = 361) ↔ lf = true) →
      ((cid = 357 ∨ cid = 361) ↔ rf = true) →
      S3HiSem C r cid) :
    ∃ q : V10ClassRecord, V10RealizedRecord C r q ∧ NodeSemanticsV10V2 C r q.cls.nodeId := by
  have hm := s3HiCanon_meta
  have hfam := cleanStrip_family hS (by omega)
  have hW : ((FamilyTag.cleanStrip.baseW : ℤ) : ℝ) * ddeg - (900 : ℝ) * ddeg ≤ -((300 : ℝ) * ddeg) := by
    simp only [FamilyTag.baseW]; push_cast; linarith
  cases lf with
  | true =>
    cases rf with
    | true =>
      have hcert := s3_hi_cert hfam (LFlankV9.free (hLF rfl)) (RFlankV9.free (hRF rfl))
        hcred (hL rfl) (hR rfl) hW
      exact realize_s3Hi_plain_v2 hm.2.2.2.2.2.2.1 hm.2.2.2.2.2.2.2 (by decide) hcert hD hT hflags hLA hRA
        (hsem 361 (by decide) (by decide) (by decide))
    | false =>
      have hcert := s3_hi_cert hfam (LFlankV9.free (hLF rfl)) (RFlankV9.none (intLen C r - 1))
        hcred (hL rfl) hRle hW
      exact realize_s3Hi_plain_v2 hm.2.2.2.2.2.1.1 hm.2.2.2.2.2.1.2 (by decide) hcert hD hT hflags hLA hRA
        (hsem 359 (by decide) (by decide) (by decide))
  | false =>
    cases rf with
    | true =>
      have hcert := s3_hi_cert hfam LFlankV9.none (RFlankV9.free (hRF rfl))
        hcred (Nat.zero_le _) (hR rfl) hW
      exact realize_s3Hi_plain_v2 hm.2.2.2.2.1.1 hm.2.2.2.2.1.2 (by decide) hcert hD hT hflags hLA hRA
        (hsem 357 (by decide) (by decide) (by decide))
    | false =>
      have hcert := s3_hi_cert hfam LFlankV9.none (RFlankV9.none (intLen C r - 1))
        hcred (Nat.zero_le _) hRle hW
      exact realize_s3Hi_plain_v2 hm.1.1 hm.1.2 (by decide) hcert hD hT hflags hLA hRA
        (hsem 352 (by decide) (by decide) (by decide))

/-- Upgrade any realized v10 record from `NodeSemanticsV10` to `NodeSemanticsV10V2`, splitting out
the `ch2B` `Rm = 2, col = .st2, age < 2` case where `ch2BCanon lf false Lm 2 = none`. -/
theorem upgrade_nonM1_v10_record_v2 {q : V10ClassRecord}
    (h : V10RealizedRecord C r q ∧ NodeSemanticsV10 C r q.cls.nodeId) :
    (∃ q' : V10ClassRecord, V10RealizedRecord C r q' ∧ NodeSemanticsV10V2 C r q'.cls.nodeId) ∨
      Ch2BRm2AgeLt2Close C r := by
  obtain ⟨hq, hlt, hrest⟩ := h
  by_cases hm1 : (V10ExpectedMeta q.cls.nodeId).isM1 = true
  · refine Or.inl ⟨q, hq, hlt, ?_⟩
    simpa only [hm1, ↓reduceIte] using hrest
  · by_cases hsk : (V10ExpectedMeta q.cls.nodeId).isSink = true
    · refine Or.inl ⟨q, hq, hlt, ?_⟩
      simpa only [hm1, Bool.false_eq_true, ↓reduceIte, hsk] using hrest
    · simp only [hm1, hsk, Bool.false_eq_true, ↓reduceIte] at hrest
      obtain ⟨hgeom, hbody⟩ := hrest
      have hpass (hb2 : V10CanonBodyV2 C r (v10DPCanon q.cls.nodeId)) :
          (∃ q' : V10ClassRecord, V10RealizedRecord C r q' ∧ NodeSemanticsV10V2 C r q'.cls.nodeId) ∨
            Ch2BRm2AgeLt2Close C r := by
        refine Or.inl ⟨q, hq, hlt, ?_⟩
        simp only [hm1, hsk, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hgeom, hb2⟩
      rcases hbody with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12
      · exact hpass (Or.inl h1)
      · exact hpass (Or.inr (Or.inl h2))
      · exact hpass (Or.inr (Or.inr (Or.inl h3)))
      · obtain ⟨cls, hcid, hS, hD, hT, hno3, htot, hcls, hLF_c, hRF_c, hL1t, hR1t⟩ := h4
        have hT56 := intTEff_le_five_pi_div_six hT
        have hfam := cleanStrip_family hS (by omega)
        have hflags : IntervalFlags C r false true true := hfam.flags_of rfl
        have hLA : LeftAnchorOK C r := by
          have h0 := cleanAt_of_cleanStrip hS (by omega : 0 + 2 ≤ intLen C r)
          exact leftAnchorOK_iff_first.mpr ⟨h0.2.2, le_of_eq h0.1⟩
        have hRA : RightAnchorOK C r := by
          have h1 := cleanAt_of_cleanStrip hS (by omega : intLen C r - 2 + 2 ≤ intLen C r)
          refine rightAnchorOK_iff_last.mpr ⟨?_, le_of_eq ?_⟩
          · simpa only [show intLen C r - 2 + 1 = intLen C r - 1 by omega] using h1.2.1
          · simpa only [show intLen C r - 2 + 1 = intLen C r - 1 by omega] using h1.1
        by_cases h2b_pre : ∃ k_b, IsTwoBangStep C r k_b ∧ 2 ≤ k_b ∧
            1 ≤ (v10RawState C r (k_b - 2)).total
        · obtain ⟨k_b, hkb, hk2, hpre_tot⟩ := h2b_pre
          have hk_end := hkb.1
          have hc2b := isTwoBangStep_intCredit hS hT56 hkb
          have hpre := IntCreditV9.mono_val (v10_raw_prefix_credit hS (n := k_b - 2) (by omega))
            (c' := 300 * ddeg) (by
              have h1 : (1 : ℝ) ≤ ((v10RawState C r (k_b - 2)).total : ℝ) := by exact_mod_cast hpre_tot
              linarith [mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 300 * ddeg by positivity)])
          have htot_cred := IntCreditV9.union_disjoint hpre hc2b (by split_ifs <;> omega)
          have h900 : (300 : ℝ) * ddeg + (600 : ℝ) * ddeg = 900 * ddeg := by ring
          rw [h900] at htot_cred
          let lf : Bool := !(v10RawState C r (k_b - 2)).leftBusy
          let rf : Bool := decide (k_b + 3 ≤ intLen C r - 3) && decide (v10ColState C r (intLen C r - 2) = .st2)
          have hLF : lf = true → LFreeAt C r := fun h => by
            simp only [lf, Bool.not_eq_true'] at h
            exact lFreeAt_of_st2 hS (by omega) (v10RawState_leftBusy_initial hS (k_b - 2) (by omega) h)
          have hRF : rf = true → RFreeAt C r (intLen C r - 3) := fun h => by
            simp only [rf, Bool.and_eq_true, decide_eq_true_eq] at h
            exact rFreeAt_of_st2 hS (by omega)
              (by simpa only [show intLen C r - 3 + 1 = intLen C r - 2 by omega] using h.2)
          exact Or.inl (emit_clean_s3Hi_plain_v2 hS hD hT hflags hLA hRA lf rf hLF hRF htot_cred
            (fun h => by simp only [lf, Bool.not_eq_true'] at h; rw [ite_eq_left h])
            (fun h => by simp only [rf, Bool.and_eq_true, decide_eq_true_eq] at h; split_ifs <;> omega)
            (by split_ifs <;> omega)
            (fun cid hmem hlf_c hrf_c =>
              have hne : cid ≠ 353 ∧ cid ≠ 354 ∧ cid ≠ 355 := by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
                rcases hmem with rfl | rfl | rfl | rfl <;> decide
              ⟨hT, hLA, hRA, Or.inl ⟨hS, hD, hno3, lf, rf, hlf_c, hrf_c,
                fun h => ⟨Bool.eq_false_iff.mpr (mt hlf_c.mpr (by omega)),
                  Bool.eq_false_iff.mpr (mt hrf_c.mpr (by omega))⟩,
                hLF, hRF, fun h => by omega, fun h => by omega,
                Or.inr ⟨k_b, hkb, hne.1, hne.2.1, hne.2.2, Or.inl ⟨hk2, hpre_tot, rfl, rfl⟩⟩⟩⟩))
        · by_cases h2b_suf : ∃ (k_b : ℕ), IsTwoBangStep C r k_b ∧ ∃ (sz : ℕ)
              (ctxP : SubStripCtx C r (k_b + 3) sz),
              1 ≤ sz ∧ (∀ j : Fin (sz + 1), ctxP.τ j = intConc C r (k_b + 3 + j.val)) ∧
              (∀ i : Fin sz, ctxP.U i = v10Upper C r (k_b + 3 + i.val + 1)) ∧
              (ctxP.subRawState (sz - 1)).total = 1
          · obtain ⟨k_b, hkb, sz, ctxP, hsz1, hτP, hUP, ht1P⟩ := h2b_suf
            have hMP := ctxP.hM
            have hc2b := isTwoBangStep_intCredit hS hT56 hkb
            have hsmallP := subStrip_subConc_lt_of_disjoint_credit hS hT hc2b le_rfl hτP
            have hclP : ∀ j, j ≤ sz → CleanAt C r ((k_b + 3) + j) := fun j hj =>
              cleanAt_of_cleanStrip hS (by omega)
            have hcredP := subStrip_intCredit hclP hτP hsz1 hsmallP ht1P
            set sP := ctxP.subRawState (sz - 1)
            have htot_cred := IntCreditV9.union_disjoint hc2b hcredP (by split_ifs <;> omega)
            have h900 : (600 : ℝ) * ddeg + (300 : ℝ) * ddeg = 900 * ddeg := by ring
            rw [h900] at htot_cred
            have hlenP := IntCreditV9.length_pos hcredP (by positivity)
            let lf : Bool := decide (2 ≤ k_b) && decide (v10ColState C r 1 = .st2)
            let rf : Bool := decide (k_b + 3 + sz + 2 = intLen C r) && sP.rightFree sz
            have hLF : lf = true → LFreeAt C r := fun h => by
              simp only [lf, Bool.and_eq_true, decide_eq_true_eq] at h
              exact lFreeAt_of_st2 hS (by omega) h.2
            have hRF : rf = true → RFreeAt C r (intLen C r - 3) := fun h => by
              simp only [rf, Bool.and_eq_true, decide_eq_true_eq] at h
              have h2 : 2 ≤ sz := by
                have := h.2; simp only [FrozenState.rightFree, Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1.1
              have hst2 : ctxP.subColState (sz - 1) = .st2 := by
                have := h.2; simp only [FrozenState.rightFree, Bool.and_eq_true] at this
                exact (ctxP.subRawState_prev (sz - 1)).symm.trans (of_decide_eq_true this.1.2)
              have hc2 := (ctxP.sub_colState_st2_iff hsmallP (by omega : sz - 1 < sz)).mp hst2
              rw [hUP ⟨sz - 1, by omega⟩] at hc2; dsimp only at hc2
              rw [show k_b + 3 + (sz - 1) + 1 = intLen C r - 3 + 1 by omega, v10Upper_succ] at hc2
              exact ⟨by omega, cleanAt_of_cleanStrip hS (by omega),
                cleanAt_of_cleanStrip hS (by omega), by omega⟩
            exact Or.inl (emit_clean_s3Hi_plain_v2 hS hD hT hflags hLA hRA lf rf hLF hRF htot_cred
              (fun h => by simp only [lf, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1)
              (fun h => by
                simp only [rf, Bool.and_eq_true, decide_eq_true_eq] at h
                obtain ⟨hszEq, hrf'⟩ := h
                have hrf'' : (ctxP.subRawState (sz - 1)).rightFree sz = true := hrf'
                rw [ite_eq_left hrf''] at hlenP ⊢
                split_ifs at hlenP ⊢ <;> omega)
              (by split_ifs at hlenP ⊢ <;> omega)
              (fun cid hmem hlf_c hrf_c =>
                have hne : cid ≠ 353 ∧ cid ≠ 354 ∧ cid ≠ 355 := by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
                  rcases hmem with rfl | rfl | rfl | rfl <;> decide
                ⟨hT, hLA, hRA, Or.inl ⟨hS, hD, hno3, lf, rf, hlf_c, hrf_c,
                  fun h => ⟨Bool.eq_false_iff.mpr (mt hlf_c.mpr (by omega)),
                    Bool.eq_false_iff.mpr (mt hrf_c.mpr (by omega))⟩,
                  hLF, hRF, fun h => by omega, fun h => by omega,
                  Or.inr ⟨k_b, hkb, hne.1, hne.2.1, hne.2.2,
                    Or.inr ⟨sz, ctxP, hsz1, hτP, hUP, ht1P, rfl, rfl⟩⟩⟩⟩))
          · exact hpass (Or.inr (Or.inr (Or.inr (Or.inl ⟨cls, hcid, hS, hD, hT, hno3, htot, hcls,
              ⟨h2b_pre, h2b_suf⟩, hLF_c, hRF_c, hL1t, hR1t⟩))))
      · obtain ⟨lf, rf, Lm, Rm, hcid, hS, hDm, hT, hcol3, hfirst, hch2b, hLF, hRF⟩ := h5
        by_cases hspec : Rm = 2 ∧ v10ColState C r (intLen C r - 2) = .st2 ∧
            (v10RawState C r (intLen C r - 3)).age < 2
        · obtain ⟨rfl, hst2, hage⟩ := hspec
          have hrf_true : rf = true := by
            rw [hch2b.2.2.2.2]; simp [hst2]
          subst hrf_true
          have hch2b_v2 : Ch2BMatchesV2 C r lf false Lm 2 :=
            ⟨hch2b.1, hch2b.2.1, hch2b.2.2.1, hch2b.2.2.2.1, by simp [hst2, show ¬ (2 : ℤ) ≤ (v10RawState C r (intLen C r - 3)).age by omega]⟩
          cases hcid' : ch2BCanon lf false Lm 2 with
          | none =>
            exact Or.inr (.mk lf Lm hS (by omega) hT hcol3 hfirst hch2b hst2 hage hcid')
          | some cid' =>
            obtain ⟨hmeta', hdmin'⟩ := ch2BCanon_meta hcid'
            have hfam := cleanStrip_family hS (by omega)
            have hflags : IntervalFlags C r false true true := hfam.flags_of rfl
            have hLA : LeftAnchorOK C r := by
              have h0 := cleanAt_of_cleanStrip hS (by omega : 0 + 2 ≤ intLen C r)
              exact leftAnchorOK_iff_first.mpr ⟨h0.2.2, le_of_eq h0.1⟩
            have hRA : RightAnchorOK C r := by
              have h1 := cleanAt_of_cleanStrip hS (by omega : intLen C r - 2 + 2 ≤ intLen C r)
              refine rightAnchorOK_iff_last.mpr ⟨?_, le_of_eq ?_⟩
              · simpa only [show intLen C r - 2 + 1 = intLen C r - 1 by omega] using h1.2.1
              · simpa only [show intLen C r - 2 + 1 = intLen C r - 1 by omega] using h1.1
            have hcert_ex : ∃ sL sR V U,
                V9Cert C r 0 (if lf then V10FlankMeta.plain else .none).tag
                  (if false then V10FlankMeta.plain else .none).tag sL sR V U := by
              cases hlf : lf with
              | true =>
                obtain ⟨hL2, hLF'⟩ := hLF hlf
                exact ⟨_, _, _, _, ch2B_cert hfam (LFlankV9.free hLF')
                  (RFlankV9.none (intLen C r - 1)) hcol3 (by omega) hL2 (by omega)⟩
              | false =>
                exact ⟨_, _, _, _, ch2B_cert hfam LFlankV9.none
                  (RFlankV9.none (intLen C r - 1)) hcol3 (by omega) (Nat.zero_le _) (by omega)⟩
            obtain ⟨sL, sR, V, U, hcert'⟩ := hcert_ex
            exact Or.inl (realize_hasMeta_sem_v2 hmeta' hcert' hT hflags (by omega)
              (fun _ => hLA) (fun _ => hRA)
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨lf, false, Lm, 2, hcid', hS, hDm, hT,
                hcol3, hfirst, hch2b_v2, hLF, fun h => by cases h⟩))))))
        · have hrf_v2 : rf = (decide (2 ≤ Rm) && decide (v10ColState C r (intLen C r - 2) = .st2) &&
              (decide (3 ≤ Rm) || decide (2 ≤ (v10RawState C r (intLen C r - 3)).age))) := by
            rw [hch2b.2.2.2.2]
            by_cases hR2 : 2 ≤ Rm
            · by_cases hst2 : v10ColState C r (intLen C r - 2) = .st2
              · by_cases hR3 : 3 ≤ Rm
                · simp [hR2, hst2, hR3]
                · have hRe2 : Rm = 2 := by omega
                  have hage2 : 2 ≤ (v10RawState C r (intLen C r - 3)).age := by
                    by_contra hlt2
                    exact hspec ⟨hRe2, hst2, by omega⟩
                  simp [hR2, hst2, hage2]
              · simp [hR2, hst2]
            · simp [hR2]
          have hch2b_v2 : Ch2BMatchesV2 C r lf rf Lm Rm :=
            ⟨hch2b.1, hch2b.2.1, hch2b.2.2.1, hch2b.2.2.2.1, hrf_v2⟩
          exact hpass (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨lf, rf, Lm, Rm, hcid, hS, hDm, hT,
            hcol3, hfirst, hch2b_v2, hLF, hRF⟩)))))
      · exact hpass (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6))))))
      · exact hpass (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7)))))))
      · exact hpass (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8))))))))
      · exact hpass (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h9)))))))))
      · exact hpass (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h10))))))))))
      · exact hpass (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h11)))))))))))
      · exact hpass (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h12)))))))))))

/-- Semantic lift for M1 band records to `NodeSemanticsV10V2`. -/
theorem m1_record_nodeSemantics_v2 {q : V10ClassRecord} (hm : IsM1Edge C r)
    (hq : V10RealizedRecord C r q) {b : M1Band} (hid : q.cls.nodeId = m1BandId b) :
    NodeSemanticsV10V2 C r q.cls.nodeId := by
  have hsem := m1_record_nodeSemantics hm hq hid
  unfold NodeSemanticsV10 at hsem
  unfold NodeSemanticsV10V2
  cases b with
  | lo | loT6 | hi | h3 | s4 =>
    have hm1 : (V10ExpectedMeta q.cls.nodeId).isM1 = true := by rw [hid]; decide
    simpa only [hm1, ↓reduceIte] using hsem
  | big =>
    have h363 : q.cls.nodeId = 363 := by rw [hid]; rfl
    have hm1 : (V10ExpectedMeta q.cls.nodeId).isM1 = false := by rw [h363]; decide
    have hsk : (V10ExpectedMeta q.cls.nodeId).isSink = true := by rw [h363]; decide
    simpa only [hm1, Bool.false_eq_true, ↓reduceIte, hsk] using hsem

/-- Two-pass M1 + non-M1 realization preserving `NodeSemanticsV10V2` on EVERY interval. -/
theorem exists_v10_two_pass_sem_v2
    (hbase : ∀ r, ¬ IsM1Edge C r →
      ∃ q : V10ClassRecord, V10RealizedRecord C r q ∧ NodeSemanticsV10V2 C r q.cls.nodeId) :
    ∃ recOf : Fin (numIntervals C) → V10ClassRecord,
      (∀ r, V10RealizedRecord C r (recOf r) ∧ NodeSemanticsV10V2 C r (recOf r).cls.nodeId) ∧
      M1RawSupply C (fun r => (recOf r).cls) ∧
      (∀ r, IsM1Edge C r → M1RecordSupply C (cycPrev (numIntervals_pos C) r) r
        (recOf (cycPrev (numIntervals_pos C) r)).cls
        (recOf (cycNext (numIntervals_pos C) r)).cls (recOf r)) := by
  classical
  let base (r : Fin (numIntervals C)) : V10ClassRecord :=
    if hn : ¬ IsM1Edge C r then Classical.choose (hbase r hn)
    else m1ClassRecord .lo 0 0 false false
  have hbaseOK (r : Fin (numIntervals C)) (hn : ¬ IsM1Edge C r) :
      V10RealizedRecord C r (base r) ∧ NodeSemanticsV10V2 C r (base r).cls.nodeId := by
    simpa only [base, dite_eq_left hn] using Classical.choose_spec (hbase r hn)
  have hchoices (r : Fin (numIntervals C)) :
      ∃ q : V10ClassRecord, V10RealizedRecord C r q ∧ NodeSemanticsV10V2 C r q.cls.nodeId ∧
        (¬ IsM1Edge C r → q = base r) ∧
        (IsM1Edge C r → M1RecordSupply C (cycPrev (numIntervals_pos C) r) r
          (base (cycPrev (numIntervals_pos C) r)).cls
          (base (cycNext (numIntervals_pos C) r)).cls q) := by
    by_cases hm : IsM1Edge C r
    · obtain ⟨hnL, hnR⟩ := m1_neighbors_nonM1 hm
      have hl := (hbaseOK _ hnL).1
      have hr := (hbaseOK _ hnR).1
      obtain ⟨q, hq, hs, b, _, hid⟩ := exists_m1_class_record (cycNext_cycPrev _ r) hm
        _ _ hl.ok hr.ok hl.reserves.2 hr.reserves.1
      exact ⟨q, hq, m1_record_nodeSemantics_v2 hm hq hid, fun hn => (hn hm).elim, fun _ => hs⟩
    · exact ⟨base r, (hbaseOK r hm).1, (hbaseOK r hm).2, fun _ => rfl, fun hh => (hm hh).elim⟩
  choose recOf hc hsem he hs using hchoices
  have hs' (r : Fin (numIntervals C)) (hm : IsM1Edge C r) :
      M1RecordSupply C (cycPrev (numIntervals_pos C) r) r
        (recOf (cycPrev (numIntervals_pos C) r)).cls
        (recOf (cycNext (numIntervals_pos C) r)).cls (recOf r) := by
    obtain ⟨hnL, hnR⟩ := m1_neighbors_nonM1 hm
    rw [he _ hnL, he _ hnR]
    exact hs r hm
  exact ⟨recOf, fun r => ⟨hc r, hsem r⟩, m1RawSupply_of_recordSupplies recOf hc hs', hs'⟩

/-- Master V10 geometric classification theorem with `NodeSemanticsV10V2`. -/
theorem exists_v10_classification_v2 (C : OuterBoundary M.X) :
    (∃ r : Fin (numIntervals C), SingleIntervalRefutedStrict C r ∨ Ch2BRm2AgeLt2Close C r) ∨
    ∃ recOf : Fin (numIntervals C) → V10ClassRecord,
      (∀ r, V10RealizedRecord C r (recOf r) ∧ NodeSemanticsV10V2 C r (recOf r).cls.nodeId) ∧
      M1RawSupply C (fun r => (recOf r).cls) ∧
      (∀ r, IsM1Edge C r → M1RecordSupply C (cycPrev (numIntervals_pos C) r) r
        (recOf (cycPrev (numIntervals_pos C) r)).cls
        (recOf (cycNext (numIntervals_pos C) r)).cls (recOf r)) := by
  classical
  by_cases href : ∃ r : Fin (numIntervals C), SingleIntervalRefutedStrict C r ∨ Ch2BRm2AgeLt2Close C r
  · exact Or.inl href
  · refine Or.inr (exists_v10_two_pass_sem_v2 (C := C) fun r hm => ?_)
    rcases exists_nonM1_v10_record (C := C) (r := r) hm with ⟨q, hq⟩ | hbad
    · rcases upgrade_nonM1_v10_record_v2 (C := C) (r := r) hq with hok | hcl
      · exact hok
      · exact absurd ⟨r, Or.inr hcl⟩ href
    · exact absurd ⟨r, Or.inl hbad⟩ href

/-- Complete V10 `OuterAssignment` assembly theorem with `NodeSemanticsV10V2`
(`CertRuleCh2B.ch2B_rfOf`-aligned `ch2B` semantics). -/
theorem exists_v10_outerAssignment_v2 (C : OuterBoundary M.X)
    (W_node : ℕ → ℤ) (rightAnc leftAnc : ℕ → ℕ)
    (nodeGeom : ℕ → GeomBlockSpec) (isSink : ℕ → Bool)
    (ht : V10TablesAgree W_node rightAnc leftAnc nodeGeom isSink)
    (hRlt : ∀ n, rightAnc n < 4)
    (legalOut : ℕ → List BaseEdge) (hcomplete : V10LegalOutComplete legalOut) :
    (∃ r : Fin (numIntervals C), SingleIntervalRefutedStrict C r ∨ Ch2BRm2AgeLt2Close C r) ∨
    ∃ recOf : Fin (numIntervals C) → V10ClassRecord,
      (∀ r, V10RealizedRecord C r (recOf r) ∧ NodeSemanticsV10V2 C r (recOf r).cls.nodeId) ∧
      M1RawSupply C (fun r => (recOf r).cls) ∧
      (∀ r, IsM1Edge C r → M1RecordSupply C (cycPrev (numIntervals_pos C) r) r
        (recOf (cycPrev (numIntervals_pos C) r)).cls
        (recOf (cycNext (numIntervals_pos C) r)).cls (recOf r)) ∧
    ∃ A : OuterAssignment M C,
      A.I = (fun r => (recOf r).cls.nodeId) ∧
      A.emSeq = emSeqV9 C (fun r => (recOf r).cls) ∧
      A.rightAnc = rightAnc ∧ A.leftAnc = leftAnc ∧ A.W_node = W_node ∧
      (∀ r, NodeSemanticsV10V2 C r (A.I r)) ∧
      (∀ r, A.emSeq r = 1 →
        ((recOf r).cls.UR ∩ (recOf (cycNext (numIntervals_pos C) r)).cls.UL).Nonempty) ∧
      (∀ r, A.emSeq r = 2 →
        (IsM1Edge C (cycNext (numIntervals_pos C) r) ∧
          ∃ sOpt : Option Plane,
            (∀ s, sOpt = some s → s ∈ (recOf r).cls.UR ∩
              cornerUpperL_gen C r (intLen C r - 3)) ∧
            (cornerUpperL_gen C r (intLen C r - 3) \
              (match sOpt with | none => ∅ | some s => {s})).card ≤ 1) ∨
        (IsM1Edge C r ∧
          ∃ sOpt : Option Plane,
            (∀ s, sOpt = some s → s ∈ (recOf (cycNext (numIntervals_pos C) r)).cls.UL ∩
              cornerUpperR_gen C r) ∧
            (cornerUpperR_gen C r \
              (match sOpt with | none => ∅ | some s => {s})).card ≤ 1)) ∧
      (∀ r, ∃ e ∈ legalOut (A.I r),
        e.j = A.I (cycNext (numIntervals_pos C) r) ∧ e.em = A.emSeq r ∧ e.we = A.w_e r) ∧
      (∀ (rEnd : Fin (numIntervals C)) (rule : RuleSpec),
        RuleOccursEndingAt (numIntervals_pos C) A.I A.emSeq rightAnc leftAnc rEnd rule →
        rule.la ≤ 1 → rule.ra ≤ 1 → (∀ n ∈ rule.nodes, isSink n = false) →
        RuleWindowGeom C nodeGeom
          (Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd) rule ∧
        (rule.la = 1 →
          (unitNbs M.X (C.poly.v (C.poly.prev (deg3Idx C
            (Nat.iterate (cycPrev (numIntervals_pos C))
              (rule.nodes.length - 1) rEnd))))).card ≤ 4) ∧
        (rule.ra = 1 →
          (unitNbs M.X (C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C)
            (Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd)
            rule.nodes.length))))).card ≤ 4)) := by
  rcases exists_v10_classification_v2 C with href | ⟨recOf, hcsem, hM1, hs⟩
  · exact Or.inl href
  · have hc : ∀ r, V10RealizedRecord C r (recOf r) := fun r => (hcsem r).1
    obtain ⟨A, hAI, hAem, hAr, hAl, hAW, hleg, hwin⟩ :=
      v10_assignment_of_classified_records recOf W_node rightAnc leftAnc nodeGeom isSink
        ht hRlt (fun r => (hc r).agrees) (fun r => (hc r).ok) (fun r => (hc r).bin) hM1
        (fun r hm => (hc r).isM1Edge hm) legalOut hcomplete
    refine Or.inr ⟨recOf, hcsem, hM1, hs, A, hAI, hAem, hAr, hAl, hAW,
      fun r => by rw [hAI]; exact (hcsem r).2,
      fun r he =>
        let ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp (emSeqV9_one_overlap recOf (hAem ▸ he))
        ⟨x, Finset.mem_inter.mpr ⟨hx1, hx2⟩⟩,
      fun r he => emV9_two_reservation recOf hc hs r (hAem ▸ he),
      hleg, hwin⟩

end Part4

end Erdos1066.Lower19_72.OuterClassifyGeom
