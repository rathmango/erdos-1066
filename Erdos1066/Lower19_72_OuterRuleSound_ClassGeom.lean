module

public import Erdos1066.Lower19_72_OuterClassify
import all Erdos1066.Lower19_72_OuterClassifyGeom
import all Erdos1066.Lower19_72_OuterClassifyGeom2
import all Erdos1066.Lower19_72_OuterClassify

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Flank-geometric V10 classification (`RealG`)

The classification chain of `OuterClassifyGeom` / `OuterClassifyGeom2` hides the flank
upper-neighbour sets `UL`, `UR` of the realized records.  The path-refutation dispatch needs them
to be genuine apex upper-neighbour sets (shared flanks at `em = 1`, reservations at `em = 2`).
This module re-runs the record-producing top layer of the chain with the extra invariant
`FlankGeomOK` (`UL ⊆ apexUpper C r 0`, `UR ⊆ apexUpper C r (intLen C r - 3)`) on every non-`M1`
record, and re-assembles the `OuterAssignment`.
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

section FlankGeom

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X} {r : Fin (numIntervals C)}

/-- The flank sets of a record are genuine apex upper-neighbour sets. -/
def FlankGeomOK (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (q : V10ClassRecord) : Prop :=
  q.cls.UL ⊆ apexUpper C r 0 ∧ q.cls.UR ⊆ apexUpper C r (intLen C r - 3)

/-- A realized record with geometric flank sets. -/
structure RealG (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (q : V10ClassRecord) : Prop
    extends V10RealizedRecord C r q where
  fl : FlankGeomOK C r q

theorem realize_of_canonG {cid : ℕ} (hcid : V10CanonSpec cid)
    {sL sR : ℝ} {V U : Finset Plane}
    (hcert : V9Cert C r (V10ExpectedMeta cid).W_lo
      (V10ExpectedMeta cid).flL.tag (V10ExpectedMeta cid).flR.tag sL sR V U)
    (hcap : intTEff C r < ((v10CanonCap cid : ℤ) : ℝ) * ddeg)
    (hflags : IntervalFlags C r false (V10ExpectedMeta cid).t0 (V10ExpectedMeta cid).tL)
    (hdmin : (V10ExpectedMeta cid).dMin ≤ intLen C r)
    (hLA : (V10ExpectedMeta cid).leftAnc = 1 → LeftAnchorOK C r)
    (hRA : (V10ExpectedMeta cid).rightAnc = 1 → RightAnchorOK C r)
    (hV : V ⊆ apexUpper C r 0 := by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega)))
    (hU : U ⊆ apexUpper C r (intLen C r - 3) := by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega))) :
    ∃ q : V10ClassRecord, RealG C r q ∧ v10DPCanon q.cls.nodeId = cid := by
  have hlo0 : ((V10ExpectedMeta cid).teLo : ℝ) * ddeg ≤ intTEff C r := by
    rw [hcid.2.2.2.2]
    exact hcert.hzone.intTEff_ge
  obtain ⟨j, hjc, hjm1, hjsink, hjlo, hjhi⟩ := v10_exists_lift_row hcid hlo0 hcap
  have hrow := v10_lift_meta_ok j ⟨hjm1, hjsink⟩
  have hbd := v10ExpectedMeta_bounds ⟨j.val, by omega⟩
  set m := V10ExpectedMeta j
  have hW : m.W_lo = (V10ExpectedMeta cid).W_lo := by rw [← hjc]; exact hrow.2.1
  have hflL : m.flL = (V10ExpectedMeta cid).flL := by rw [← hjc]; exact hrow.2.2.1
  have hflR : m.flR = (V10ExpectedMeta cid).flR := by rw [← hjc]; exact hrow.2.2.2.1
  have hLAeq : m.leftAnc = (V10ExpectedMeta cid).leftAnc := by rw [← hjc]; exact hrow.2.2.2.2.1
  have hRAeq : m.rightAnc = (V10ExpectedMeta cid).rightAnc := by rw [← hjc]; exact hrow.2.2.2.2.2.1
  have hdMin_eq : m.dMin = (V10ExpectedMeta cid).dMin := by rw [← hjc]; exact hrow.2.2.2.2.2.2.1
  have ht0_eq : m.t0 = (V10ExpectedMeta cid).t0 := by rw [← hjc]; exact hrow.2.2.2.2.2.2.2.1
  have htL_eq : m.tL = (V10ExpectedMeta cid).tL := by rw [← hjc]; exact hrow.2.2.2.2.2.2.2.2.1
  have hcert' : V9Cert C r m.W_lo m.flL.tag m.flR.tag sL sR V U := by
    rwa [hW, hflL, hflR]
  have hΔ0 : 0 ≤ m.hiT_delta := hbd.2.2.2.1
  have hT_ge : ((600 - m.W_lo + m.hiT_delta : ℤ) : ℝ) * ddeg ≤ intTEff C r := by
    rwa [← hrow.2.2.2.2.2.2.2.2.2.2.2.1]
  have hgeom : IntervalNodeOK C m.geom r := by
    apply intervalNodeOK_of_flags_cap m.geom
    · change IntervalFlags C r m.isM1 m.t0 m.tL
      rwa [hjm1, ht0_eq, htL_eq]
    · rfl
    · exact hrow.2.2.2.2.2.2.2.2.2.2.1
    · change m.dMin ≤ intLen C r; rw [hdMin_eq]; exact hdmin
    · exact hjlo
    · exact hjhi
    · intro _; exact hrow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let cls : ClassV9 := mkClassV9 j.val m.W_lo m.hiT_delta [(0, m.hiT_delta)]
    m.flL.tag m.flR.tag sL sR V U false false false m.leftAnc m.rightAnc m.geom
  have hclsOK : ClassV9OK C r cls :=
    hcert'.classOK hΔ0 (realBinsCover_single hΔ0) hT_ge
      hbd.2.2.2.2.2.2.2.1 hbd.2.2.2.2.2.2.2.2 (fun _ => hgeom)
      (fun h => hLA (hLAeq ▸ h)) (fun h => hRA (hRAeq ▸ h))
  by_cases h505 : j.val = 505
  · have hsp := hrow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    simp only [h505, ↓reduceIte] at hsp
    have hΔ300 : cls.Δ = 300 := hsp.1
    refine ⟨flankSplitRecord cls, ⟨⟨flankSplitRecord_classOK hclsOK, ?_,
      flankSplitRecord_bin hΔ300 hcert'.hzone.hL0⟩,
      by unfold flankSplitRecord; split_ifs <;> exact ⟨hV, hU⟩⟩, ?_⟩
    · unfold flankSplitRecord
      have hm5 : m = V10ExpectedMeta 505 := by simp [m, h505]
      split_ifs with hsl
      · refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact congrArg V10NodeMeta.W_lo hm5
        · exact congrArg V10NodeMeta.hiT_delta hm5
        · exact hsp.2.1.symm.trans (congrArg V10NodeMeta.bLo hm5)
        · exact hsp.2.2.symm.trans (congrArg V10NodeMeta.bHi hm5)
        · exact congrArg (fun x => x.flL.tag) hm5
        · exact congrArg (fun x => x.flR.tag) hm5
        · exact congrArg V10NodeMeta.leftAnc hm5
        · exact congrArg V10NodeMeta.rightAnc hm5
        · exact (hjsink.symm.trans (congrArg V10NodeMeta.isSink hm5))
        · exact congrArg V10NodeMeta.geom hm5
      · have h59 := v10_505_509_meta
        refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact (congrArg V10NodeMeta.W_lo hm5).trans h59.2.1.symm
        · exact (congrArg V10NodeMeta.hiT_delta hm5).trans h59.2.2.1.symm
        · exact h59.2.2.2.2.2.2.2.2.2.2.1.symm
        · exact h59.2.2.2.2.2.2.2.2.2.2.2.symm
        · exact (congrArg (fun x => x.flL.tag) hm5).trans (congrArg V10FlankMeta.tag h59.2.2.2.1.symm)
        · exact (congrArg (fun x => x.flR.tag) hm5).trans (congrArg V10FlankMeta.tag h59.2.2.2.2.1.symm)
        · exact (congrArg V10NodeMeta.leftAnc hm5).trans h59.2.2.2.2.2.1.symm
        · exact (congrArg V10NodeMeta.rightAnc hm5).trans h59.2.2.2.2.2.2.1.symm
        · exact (hjsink.symm.trans (congrArg V10NodeMeta.isSink hm5)).trans h59.2.2.2.2.2.2.2.2.1.symm
        · exact (congrArg V10NodeMeta.geom hm5).trans h59.2.2.2.2.2.2.2.2.2.1.symm
    · unfold flankSplitRecord v10DPCanon
      have hc5 : (V10ExpectedMeta 505).canonId = cid :=
        (congrArg V10NodeMeta.canonId (show m = V10ExpectedMeta 505 by simp [m, h505])).symm.trans hjc
      split_ifs
      · exact hc5
      · exact v10_505_509_meta.1.trans hc5
  · have hsp := hrow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    simp only [h505, ↓reduceIte] at hsp
    refine ⟨⟨cls, 0, m.hiT_delta⟩, ⟨⟨hclsOK, ?_, flankBinOK_full hΔ0 hcert'.hzone.hL0⟩, ⟨hV, hU⟩⟩, hjc⟩
    exact ⟨by change j.val < 510; omega, rfl, rfl, hsp.1.symm, hsp.2.symm, rfl, rfl, rfl, rfl,
      hjsink.symm, rfl⟩

theorem realize_triD1G (hlen : intLen C r = 1) (htri : isTriEdge M.X C (deg3Idx C r)) :
    ∃ q : V10ClassRecord, RealG C r q ∧ v10DPCanon q.cls.nodeId = 0 := by
  have hfam : IntervalNodeFamily C r .triD1 := .triD1 hlen htri
  have hanc := triD1_anchors hfam
  have h0 := (OuterGeomBridge.triD1_intTEff_eq_zero C r hlen htri).2
  apply realize_of_canonG (cid := 0) (by decide) (c1_h0_cert hfam)
  · rw [h0]; change (0 : ℝ) < ((1200 : ℤ) : ℝ) * ddeg; positivity
  · exact triD1_flags hlen htri
  · change 1 ≤ intLen C r; omega
  · intro _; exact hanc.1
  · intro _; exact hanc.2

theorem realize_of_hasMetaG {cid : ℕ} {W : ℤ} {flL flR : V10FlankMeta} {la ra : ℕ} {t0 tL : Bool}
    (hm : V10CanonHasMeta cid W flL flR la ra t0 tL)
    {sL sR : ℝ} {V U : Finset Plane}
    (hcert : V9Cert C r W flL.tag flR.tag sL sR V U)
    (hcap : intTEff C r < (((if la == 1 && ra == 1 then (1200 : ℤ) else (1500 : ℤ)) : ℤ) : ℝ) * ddeg)
    (hflags : IntervalFlags C r false t0 tL)
    (hdmin : (V10ExpectedMeta cid).dMin ≤ intLen C r)
    (hLA : la = 1 → LeftAnchorOK C r)
    (hRA : ra = 1 → RightAnchorOK C r)
    (hV : V ⊆ apexUpper C r 0 := by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega)))
    (hU : U ⊆ apexUpper C r (intLen C r - 3) := by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega))) :
    ∃ q : V10ClassRecord, RealG C r q ∧ v10DPCanon q.cls.nodeId = cid := by
  obtain ⟨hspec, hW, hflL, hflR, hla, hra, ht0, htL⟩ := hm
  refine realize_of_canonG hspec (sL := sL) (sR := sR) (hV := hV) (hU := hU) ?_ ?_ ?_ ?_ ?_ ?_
  · rwa [hW, hflL, hflR]
  · simpa only [v10CanonCap, hla, hra] using hcap
  · rwa [ht0, htL]
  · exact hdmin
  · rw [hla]; exact hLA
  · rw [hra]; exact hRA

theorem realize_hasMeta_semG {cid : ℕ} {W : ℤ} {flL flR : V10FlankMeta} {la ra : ℕ} {t0 tL : Bool}
    (hm : V10CanonHasMeta cid W flL flR la ra t0 tL)
    {sL sR : ℝ} {V U : Finset Plane}
    (hcert : V9Cert C r W flL.tag flR.tag sL sR V U)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hflags : IntervalFlags C r false t0 tL)
    (hdmin : (V10ExpectedMeta cid).dMin ≤ intLen C r)
    (hLA : la = 1 → LeftAnchorOK C r) (hRA : ra = 1 → RightAnchorOK C r)
    (hbody : V10CanonBody C r cid)
    (hV : V ⊆ apexUpper C r 0 := by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega)))
    (hU : U ⊆ apexUpper C r (intLen C r - 3) := by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega))) :
    ∃ q : V10ClassRecord, RealG C r q ∧ NodeSemanticsV10 C r q.cls.nodeId := by
  have hcap : intTEff C r < (((if la == 1 && ra == 1 then (1200 : ℤ) else (1500 : ℤ)) : ℤ) : ℝ) * ddeg := by
    split_ifs <;> (push_cast at hT ⊢; linarith [ddeg_pos])
  obtain ⟨q, hq, hcid⟩ := realize_of_hasMetaG hm hcert hcap hflags hdmin hLA hRA
  have hns : (V10ExpectedMeta q.cls.nodeId).isSink = false := by
    by_contra hs
    have hW := ((v10_lift_flags ⟨q.cls.nodeId, hq.agrees.hid⟩).2 (Bool.eq_true_of_not_eq_false hs)).1
    dsimp only at hW
    have hge := hq.ok.hzone.intTEff_ge
    rw [hq.agrees.hW] at hge
    have h12 : ((1200 : ℤ) : ℝ) ≤ ((600 - (V10ExpectedMeta q.cls.nodeId).W_lo : ℤ) : ℝ) := by
      exact_mod_cast (by omega : (1200 : ℤ) ≤ 600 - (V10ExpectedMeta q.cls.nodeId).W_lo)
    nlinarith [ddeg_pos]
  exact ⟨q, hq, nodeSem_of_realized_canon hq.toV10RealizedRecord hcid hm.1 hns hbody⟩

theorem classify_doubleEndG (hm : ¬ IsM1Edge C r) (hLA : ¬ LeftAnchorOK C r)
    (hRA : ¬ RightAnchorOK C r) (hT : intTEff C r < ((1500 : ℤ) : ℝ) * ddeg) :
    (∃ q : V10ClassRecord, RealG C r q ∧ NodeSemanticsV10 C r q.cls.nodeId) ∨
      SingleIntervalRefuted C r := by
  rcases doubleEnd_of_not_anchors_lt_150 hm hLA hRA hT with h2 | hDE
  · exact absurd h2 (intLen_ne_two C r)
  obtain ⟨isM, t0, tL, hfl⟩ := exists_intervalFlags C r
  have hm0 : isM = false := by
    cases h : isM with
    | false => rfl
    | true => exact absurd (hfl.hm1.mp h) hm
  subst hm0
  set k := intLen C r - 3
  have hD : intLen C r = k + 3 := by have := hDE.hlen; omega
  cases hcid : doubleEndCanon t0 tL k with
  | none => exact Or.inr (.doubleEnd t0 tL k hDE hD hT hfl hcid)
  | some cid =>
    obtain ⟨hmeta, hdmin⟩ := doubleEndCanon_meta hcid
    obtain ⟨q, hq, hqc⟩ := realize_of_hasMetaG hmeta (band_120_cert hDE.hT)
      (by simpa using hT) hfl (by omega) (by intro h; cases h) (by intro h; cases h)
    have hns : (V10ExpectedMeta q.cls.nodeId).isSink = false := by
      by_contra hs
      have hmem := ((v10_lift_flags ⟨q.cls.nodeId, hq.agrees.hid⟩).2 (Bool.eq_true_of_not_eq_false hs)).2
      rw [hqc] at hmem
      exact doubleEndCanon_not_sink hcid hmem
    exact Or.inl ⟨q, hq, nodeSem_of_realized_canon hq.toV10RealizedRecord hqc hmeta.1 hns
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨t0, tL, k, hcid, hDE, hD, hT, hLA, hRA, hfl⟩)))))))))⟩

theorem classify_endG (k : EndKind) (hfam : IntervalNodeFamily C r k.familyTag)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg) :
    (∃ q : V10ClassRecord, RealG C r q ∧ NodeSemanticsV10 C r q.cls.nodeId) ∨
      SingleIntervalRefuted C r := by
  have hT56 := intTEff_le_five_pi_div_six hT
  have hbase0 : k.familyTag.baseW = 0 := by cases k <;> rfl
  have hclean_lt : cleanConc C r < 600 * ddeg := by
    have hge := family_intTEff_ge_cleanConc hfam
    rw [hbase0] at hge; push_cast at hge hT; linarith
  have hflags : IntervalFlags C r false k.t0 k.tL := by
    cases k <;> exact hfam.flags_of rfl
  have hbodyH2 : ∀ fl n cid, endH2Canon k fl n = some cid → intLen C r = k.lenOf n →
      intTEff C r < ((900 : ℤ) : ℝ) * ddeg → EndH2Matches C r k fl n →
      (k.h2FlL fl = .plain → LFreeAt C r) → (k.h2FlR fl = .plain → RFreeAt C r (intLen C r - 3)) →
      V10CanonBody C r cid := fun fl n cid hc hD hT9 hsub hL hR =>
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, fl, n, hc, hfam, hD, hT9, hsub, hL, hR⟩)))))
  have hbodySet : ∀ n cid, endH3SetCanon k n = some cid → intLen C r = k.lenOf n →
      ((900 : ℤ) : ℝ) * ddeg ≤ intTEff C r →
      (4 ≤ intLen C r → ∃ ctx : SubStripCtx C r k.subOff (k.subSz n), EndSubCtx C r k n ctx ∧
        (ctx.subRawState (k.subSz n - 1)).total ≤ 1) →
      V10CanonBody C r cid := fun n cid hc hD hT9 hsub =>
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, n, hc, hfam, hD, hT9, hT, hsub⟩))))))
  have hbodyCls : ∀ cls n cid, endH3ClsCanon k cls n = some cid → intLen C r = k.lenOf n →
      ((900 : ℤ) : ℝ) * ddeg ≤ intTEff C r →
      (4 ≤ intLen C r → ∃ ctx : SubStripCtx C r k.subOff (k.subSz n), EndSubCtx C r k n ctx ∧
        EndH3ClsMatches C r k n ctx cls) →
      (k.h3FlL cls = .plain → LFreeAt C r) → (k.h3FlR cls = .plain → RFreeAt C r (intLen C r - 3)) →
      (k.h3FlL cls = .twoTau (-265) → H3OneTwoTauL C r) →
      (k.h3FlR cls = .twoTau (-265) → 5 ≤ intLen C r ∧ H3OneTwoTauR C r (intLen C r - 5)) →
      V10CanonBody C r cid := fun cls n cid hc hD hT9 hsub hL hR hL2 hR2 =>
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨k, cls, n, hc, hfam, hD, hT9, hT, hsub, hL, hR, hL2, hR2⟩)))))))
  -- Split right-clean (`A5`, `Ant`) vs left-clean (`m5e`, `mnte`)
  have hRight : (k = .a5 ∨ k = .ant) →
      (∃ q : V10ClassRecord, RealG C r q ∧ NodeSemanticsV10 C r q.cls.nodeId) ∨
        SingleIntervalRefuted C r := by
    intro hk
    have hD3 : 3 ≤ intLen C r := by rcases hk with rfl | rfl <;> cases hfam <;> assumption
    have hcl : ∀ j, 1 ≤ j → j + 1 < intLen C r → CleanAt C r j := by
      rcases hk with rfl | rfl
      · cases hfam with
        | A5 _ c hc h5 htri =>
          intro j hj1 hj2
          refine ⟨h5.2 ⟨j, by omega⟩ (fun h => by have hv : j = c.val := congrArg Fin.val h; omega),
            htri.tri (by omega), htri.tri (by omega)⟩
      · cases hfam with
        | Ant _ e he hdeg4 hnt =>
          intro j hj1 hj2
          refine ⟨hdeg4 ⟨j, by omega⟩,
            hnt.2 ⟨j + 1, by omega⟩ (fun h => by have hv : j + 1 = e.val := congrArg Fin.val h; omega),
            hnt.2 ⟨j, by omega⟩ (fun h => by have hv : j = e.val := congrArg Fin.val h; omega)⟩
    have hRA : RightAnchorOK C r := by
      have h1 := hcl (intLen C r - 2) (by omega) (by omega)
      refine rightAnchorOK_iff_last.mpr ⟨?_, le_of_eq (by simpa [show intLen C r - 2 + 1 = intLen C r - 1 by omega] using h1.1)⟩
      simpa [show intLen C r - 2 + 1 = intLen C r - 1 by omega] using h1.2.1
    have hLA0 : k.la = 1 → LeftAnchorOK C r := by rcases hk with rfl | rfl <;> intro h <;> cases h
    have hlenOf : intLen C r = k.lenOf (intLen C r) := by rcases hk with rfl | rfl <;> rfl
    have hflL2 : ∀ fl, k.h2FlL fl = .none := by rcases hk with rfl | rfl <;> intro _ <;> rfl
    have hflL3 : ∀ cls, k.h3FlL cls = .none := by rcases hk with rfl | rfl <;> intro _ <;> rfl
    have hoff : k.subOff = 1 := by rcases hk with rfl | rfl <;> rfl
    have hsz_eq : k.subSz (intLen C r) = intLen C r - 3 := by rcases hk with rfl | rfl <;> rfl
    by_cases h3 : intLen C r = 3
    · by_cases hT9 : intTEff C r < ((900 : ℤ) : ℝ) * ddeg
      · have hsub2 : EndH2Matches C r k false (intLen C r) := ⟨fun _ => rfl, fun h4 => by omega⟩
        cases hc : endH2Canon k false (intLen C r) with
        | none => exact Or.inr (.endH2 k false (intLen C r) hfam hlenOf hT9 hflags hsub2 hc)
        | some cid =>
          obtain ⟨hm, hd⟩ := endH2Canon_meta hc
          have hflR : k.h2FlR false = .none := by rcases hk with rfl | rfl <;> rfl
          have hcert : V9Cert C r 0 (k.h2FlL false).tag (k.h2FlR false).tag 0 0 ∅ ∅ := by
            rw [hflL2, hflR]; dsimp only [V10FlankMeta.tag]
            simpa [expo_zero le_rfl] using defect1_h2_cert hfam hbase0 LFlankV9.none (RFlankV9.none 0) le_rfl
          exact Or.inl (realize_hasMeta_semG hm hcert hT hflags (hlenOf ▸ hd) hLA0 (fun _ => hRA)
            (hbodyH2 false _ cid hc hlenOf hT9 hsub2 (by rw [hflL2]; intro h; cases h) (by rw [hflR]; intro h; cases h)))
      · push Not at hT9
        cases hc : endH3SetCanon k (intLen C r) with
        | none =>
          exact Or.inr (.endH3 k .r0 (intLen C r) hfam hlenOf hT9 hT hflags (fun h4 => by omega)
            hc (by rcases hk with rfl | rfl <;> rw [h3] <;> decide))
        | some cid =>
          obtain ⟨hm, hd⟩ := endH3SetCanon_meta hc
          exact Or.inl (realize_hasMeta_semG hm (V9Cert.of_intTEff_ge 900 (by norm_num) hT9) hT hflags
            (hlenOf ▸ hd) hLA0 (fun _ => hRA) (hbodySet _ cid hc hlenOf hT9 (fun h4 => by omega)))
    · have hD4 : 4 ≤ intLen C r := by omega
      set sz := k.subSz (intLen C r)
      have hclW : ∀ j, j ≤ sz → CleanAt C r (k.subOff + j) := fun j hj => hcl (k.subOff + j) (by omega) (by omega)
      obtain ⟨ctx, hτ, hU⟩ := SubStripCtx.exists_ofCleanWin hT56 (off := k.subOff) (sz := sz) (by omega) hclW
      have hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg :=
        lt_of_le_of_lt (subStrip_subConc_le_cleanConc hclW hτ) hclean_lt
      have htot_le := ctx.sub_raw_total_le_one hsmall (by omega : sz - 1 < sz)
      set s := ctx.subRawState (sz - 1)
      have hRF_of : s.rightFree sz = true → RFreeAt C r (intLen C r - 3) := fun hrf => by
        have hst2 : ctx.subColState (sz - 1) = .st2 := by
          simp only [FrozenState.rightFree, Bool.and_eq_true] at hrf
          exact (ctx.subRawState_prev (sz - 1)).symm.trans (of_decide_eq_true hrf.1.2)
        have hc2 := (ctx.sub_colState_st2_iff hsmall (by omega : sz - 1 < sz)).mp hst2
        rw [hU ⟨sz - 1, by omega⟩] at hc2; dsimp only at hc2
        rw [show k.subOff + (sz - 1) + 1 = intLen C r - 3 + 1 by omega, v10Upper_succ] at hc2
        exact ⟨by omega, hcl (intLen C r - 3) (by omega) (by omega),
          by simpa only [show intLen C r - 3 + 1 = intLen C r - 2 by omega] using
            hcl (intLen C r - 2) (by omega) (by omega), by omega⟩
      by_cases ht0 : s.total = 0
      · by_cases hT9 : intTEff C r < ((900 : ℤ) : ℝ) * ddeg
        · by_cases hrf : s.rightFree sz = true
          · cases hc : endH2Canon k true (intLen C r) with
            | none =>
              exact Or.inr (.endH2 k true (intLen C r) hfam hlenOf hT9 hflags
                ⟨fun h3 => by omega, fun _ => ⟨ctx, ⟨hτ, hU⟩, ht0, by rcases hk with rfl | rfl <;> exact hrf.symm⟩⟩ hc)
            | some cid =>
              obtain ⟨hm, hd⟩ := endH2Canon_meta hc
              have hflR : k.h2FlR true = .plain := by rcases hk with rfl | rfl <;> rfl
              have hRF := hRF_of hrf
              have hcert : V9Cert C r 0 (k.h2FlL true).tag (k.h2FlR true).tag
                  (expo 0 0) (expo (intConc C r (intLen C r - 3) + intConc C r (intLen C r - 2)) 0)
                  ∅ (apexUpper C r (intLen C r - 3)) := by
                rw [hflL2, hflR]; dsimp only [V10FlankMeta.tag]
                simpa [show intLen C r - 3 + 1 = intLen C r - 2 by omega] using
                  defect1_h2_cert hfam hbase0 LFlankV9.none (RFlankV9.free hRF) (Nat.zero_le _)
              exact Or.inl (realize_hasMeta_semG hm hcert hT hflags (hlenOf ▸ hd) hLA0 (fun _ => hRA)
                (hbodyH2 true _ cid hc hlenOf hT9
                  ⟨fun h3 => by omega, fun _ => ⟨ctx, ⟨hτ, hU⟩, ht0, by rcases hk with rfl | rfl <;> exact hrf.symm⟩⟩
                  (by rw [hflL2]; intro h; cases h) (fun _ => hRF)))
          · exact Or.inr (.endH2 k false (intLen C r) hfam hlenOf hT9 hflags
              ⟨fun h3 => by omega, fun _ => ⟨ctx, ⟨hτ, hU⟩, ht0,
                by rcases hk with rfl | rfl <;> exact (Bool.eq_false_iff.mpr hrf).symm⟩⟩
              (by rcases hk with rfl | rfl <;> unfold endH2Canon endH2Table v10Lookup <;> simp [show 3 ≠ intLen C r by omega]))
        · push Not at hT9
          cases hcs : endH3SetCanon k (intLen C r) with
          | some cid =>
            obtain ⟨hm, hd⟩ := endH3SetCanon_meta hcs
            exact Or.inl (realize_hasMeta_semG hm (V9Cert.of_intTEff_ge 900 (by norm_num) hT9) hT hflags
              (hlenOf ▸ hd) hLA0 (fun _ => hRA)
              (hbodySet _ cid hcs hlenOf hT9 fun _ => ⟨ctx, ⟨hτ, hU⟩, htot_le⟩))
          | none =>
            cases hc : endH3ClsCanon k .r0 (intLen C r) with
            | none =>
              exact Or.inr (.endH3 k .r0 (intLen C r) hfam hlenOf hT9 hT hflags
                (fun _ => ⟨ctx, ⟨hτ, hU⟩, Or.inl ht0⟩) hcs hc)
            | some cid =>
              obtain ⟨hm, hd⟩ := endH3ClsCanon_meta hc
              have hflR : k.h3FlR .r0 = .none := by rcases hk with rfl | rfl <;> rfl
              have hcert : V9Cert C r (-300) (k.h3FlL .r0).tag (k.h3FlR .r0).tag 0 0 ∅ ∅ := by
                rw [hflL3, hflR]; dsimp only [V10FlankMeta.tag]
                exact V9Cert.of_intTEff_ge 900 (by norm_num) hT9
              exact Or.inl (realize_hasMeta_semG hm hcert hT hflags (hlenOf ▸ hd) hLA0 (fun _ => hRA)
                (hbodyCls .r0 _ cid hc hlenOf hT9 (fun _ => ⟨ctx, ⟨hτ, hU⟩, Or.inl ht0⟩)
                  (by rw [hflL3]; intro h; cases h) (by rw [hflR]; intro h; cases h)
                  (by rw [hflL3]; intro h; cases h) (by rw [hflR]; intro h; cases h)))
      · have ht1 : s.total = 1 := by omega
        have hcred : IntCreditV9 C r (if s.leftFree sz then k.subOff + 2 else k.subOff)
            ((if s.rightFree sz then k.subOff + sz - 1 else k.subOff + sz + 1) -
              (if s.leftFree sz then k.subOff + 2 else k.subOff)) (300 * ddeg) :=
          subStrip_intCredit hclW hτ (by omega) hsmall ht1
        have hT9 : ((900 : ℤ) : ℝ) * ddeg ≤ intTEff C r := by
          have hc1 := concCredit_le_cleanConc hcred.choose_spec.2
          have hge := family_intTEff_ge_cleanConc hfam
          rw [hbase0] at hge; push_cast at hge ⊢; linarith
        cases hcs : endH3SetCanon k (intLen C r) with
        | some cid =>
          obtain ⟨hm, hd⟩ := endH3SetCanon_meta hcs
          exact Or.inl (realize_hasMeta_semG hm (V9Cert.of_intTEff_ge 900 (by norm_num) hT9) hT hflags
            (hlenOf ▸ hd) hLA0 (fun _ => hRA)
            (hbodySet _ cid hcs hlenOf hT9 fun _ => ⟨ctx, ⟨hτ, hU⟩, htot_le⟩))
        | none =>
          by_cases hrf : s.rightFree sz = true
          · have hRF := hRF_of hrf
            by_cases hbf : ∃ k₀, k₀ + 1 < sz ∧ (ctx.subRawState k₀).total = 0 ∧
                (ctx.subRawState (k₀ + 1)).total = 1 ∧ ctx.SubIsPipe2Step k₀
            · cases hc : endH3ClsCanon k .free_bf (intLen C r) with
              | none =>
                exact Or.inr (.endH3 k .free_bf (intLen C r) hfam hlenOf hT9 hT hflags
                  (fun _ => ⟨ctx, ⟨hτ, hU⟩, ⟨ht1, by rcases hk with rfl | rfl <;> exact hrf, hbf⟩⟩) hcs hc)
              | some cid =>
                obtain ⟨k₀, hk₀, h0, h1, hp2⟩ := hbf
                obtain ⟨hm, hd⟩ := endH3ClsCanon_meta hc
                have hflR : k.h3FlR .free_bf = .plain := by rcases hk with rfl | rfl <;> rfl
                have hfp := subStrip_freePairAt hclW hU hsmall hp2
                have hage0 := (ctx.sub_pipe2_jump_age_eq hsmall (by omega) h0 hp2).2.1
                have hage_eq : s.age = min 3 (((sz - 1) - (k₀ + 1) : ℕ) : ℤ) :=
                  ctx.subRawState_age_from_zero hsmall (by omega) (by omega : sz - 1 < sz) h1 hage0
                have hage2 : 2 ≤ s.age := by
                  simp only [FrozenState.rightFree, Bool.and_eq_true, Bool.or_eq_true,
                    decide_eq_true_eq, ht1, one_ne_zero, false_or] at hrf; exact hrf.2
                have hcert : V9Cert C r (-335) (k.h3FlL .free_bf).tag (k.h3FlR .free_bf).tag
                    (expo 0 0) (expo (intConc C r (intLen C r - 3) + intConc C r (intLen C r - 2)) 0)
                    ∅ (apexUpper C r (intLen C r - 3)) := by
                  rw [hflL3, hflR]; dsimp only [V10FlankMeta.tag]
                  simpa [show intLen C r - 3 + 1 = intLen C r - 2 by omega] using
                    defect1_h3_bf_cert hfam hbase0 LFlankV9.none (RFlankV9.free hRF) hfp
                      (by omega) (Nat.zero_le _) (by omega)
                exact Or.inl (realize_hasMeta_semG hm hcert hT hflags (hlenOf ▸ hd) hLA0 (fun _ => hRA)
                  (hbodyCls .free_bf _ cid hc hlenOf hT9
                    (fun _ => ⟨ctx, ⟨hτ, hU⟩, ⟨ht1, by rcases hk with rfl | rfl <;> exact hrf, ⟨k₀, hk₀, h0, h1, hp2⟩⟩⟩)
                    (by rw [hflL3]; intro h; cases h) (fun _ => hRF)
                    (by rw [hflL3]; intro h; cases h) (by rw [hflR]; intro h; cases h)))
            · cases hc : endH3ClsCanon k .free_1x (intLen C r) with
              | none =>
                exact Or.inr (.endH3 k .free_1x (intLen C r) hfam hlenOf hT9 hT hflags
                  (fun _ => ⟨ctx, ⟨hτ, hU⟩, ⟨ht1, by rcases hk with rfl | rfl <;> exact hrf, hbf⟩⟩) hcs hc)
              | some cid =>
                obtain ⟨hm, hd⟩ := endH3ClsCanon_meta hc
                have hflR : k.h3FlR .free_1x = .plain := by rcases hk with rfl | rfl <;> rfl
                have hlen_pos := IntCreditV9.length_pos hcred (by positivity)
                have hhi_eq : (if s.rightFree sz then k.subOff + sz - 1 else k.subOff + sz + 1) = intLen C r - 3 := by
                  rw [ite_eq_left hrf]; omega
                have hcert : V9Cert C r (-300) (k.h3FlL .free_1x).tag (k.h3FlR .free_1x).tag
                    (expo 0 0) (expo (intConc C r (intLen C r - 3) + intConc C r (intLen C r - 2)) 0)
                    ∅ (apexUpper C r (intLen C r - 3)) := by
                  rw [hflL3, hflR]; dsimp only [V10FlankMeta.tag]
                  simpa [show intLen C r - 3 + 1 = intLen C r - 2 by omega] using
                    v9Cert_plain hfam LFlankV9.none (RFlankV9.free hRF) hcred (Nat.zero_le _)
                      (by rw [hhi_eq] at hlen_pos ⊢; omega) (by rw [hbase0]; push_cast; linarith)
                exact Or.inl (realize_hasMeta_semG hm hcert hT hflags (hlenOf ▸ hd) hLA0 (fun _ => hRA)
                  (hbodyCls .free_1x _ cid hc hlenOf hT9
                    (fun _ => ⟨ctx, ⟨hτ, hU⟩, ⟨ht1, by rcases hk with rfl | rfl <;> exact hrf, hbf⟩⟩)
                    (by rw [hflL3]; intro h; cases h) (fun _ => hRF)
                    (by rw [hflL3]; intro h; cases h) (by rw [hflR]; intro h; cases h)))
          · by_cases hr12 : ∃ k₀, k₀ + 1 < sz ∧ (ctx.subRawState k₀).total = 0 ∧
                (ctx.subRawState (k₀ + 1)).total = 1 ∧ ctx.SubIsPipe2Step k₀ ∧
                s.age = 1 ∧ 2 ≤ sz ∧ ctx.subColState (sz - 1) = .st2
            · cases hc : endH3ClsCanon k .tau_bf (intLen C r) with
              | none =>
                exact Or.inr (.endH3 k .tau_bf (intLen C r) hfam hlenOf hT9 hT hflags
                  (fun _ => ⟨ctx, ⟨hτ, hU⟩, ⟨ht1, by rcases hk with rfl | rfl <;> exact Bool.eq_false_iff.mpr hrf,
                    by rcases hk with rfl | rfl <;> exact hr12⟩⟩) hcs hc)
              | some cid =>
                obtain ⟨k₀, hk₀, h0, h1, hp2, hage1, hsz2, hst2⟩ := hr12
                obtain ⟨hm, hd⟩ := endH3ClsCanon_meta hc
                have hflR : k.h3FlR .tau_bf = .twoTau (-265) := by rcases hk with rfl | rfl <;> rfl
                have hage0 := (ctx.sub_pipe2_jump_age_eq hsmall (by omega) h0 hp2).2.1
                have hage_eq : s.age = min 3 (((sz - 1) - (k₀ + 1) : ℕ) : ℤ) :=
                  ctx.subRawState_age_from_zero hsmall (by omega) (by omega : sz - 1 < sz) h1 hage0
                have hk0_eq : k.subOff + k₀ = intLen C r - 5 := by omega
                have hfp : FreePairAt C r (intLen C r - 5) :=
                  hk0_eq ▸ subStrip_freePairAt hclW hU hsmall hp2
                have hRF : RFreeAt C r (intLen C r - 5 + 2) := by
                  have hc2 := (ctx.sub_colState_st2_iff hsmall (by omega : sz - 1 < sz)).mp hst2
                  rw [hU ⟨sz - 1, by omega⟩] at hc2; dsimp only at hc2
                  rw [show k.subOff + (sz - 1) + 1 = intLen C r - 5 + 2 + 1 by omega, v10Upper_succ] at hc2
                  exact ⟨by omega, hcl (intLen C r - 5 + 2) (by omega) (by omega),
                    by simpa only [show intLen C r - 5 + 2 + 1 = intLen C r - 5 + 3 by omega] using
                      hcl (intLen C r - 5 + 3) (by omega) (by omega), by omega⟩
                have htau : H3OneTwoTauR C r (intLen C r - 5) := R1TauAt.h3OneTwoTauR ⟨hfp, hRF⟩
                have hcert : V9Cert C r (-335) (k.h3FlL .tau_bf).tag (k.h3FlR .tau_bf).tag
                    (expo 0 0) (expo (intConc C r (intLen C r - 5) + intConc C r (intLen C r - 5 + 1) +
                      intConc C r (intLen C r - 5 + 2) + intConc C r (intLen C r - 5 + 3)) 335)
                    ∅ (apexUpper C r (intLen C r - 5 + 2)) := by
                  rw [hflL3, hflR]; norm_num [V10FlankMeta.tag]
                  exact defect1_h3_R12tau_cert hfam hbase0 LFlankV9.none htau le_rfl (Nat.zero_le _)
                exact Or.inl (realize_hasMeta_semG hm hcert hT hflags (hlenOf ▸ hd) hLA0 (fun _ => hRA)
                  (hbodyCls .tau_bf _ cid hc hlenOf hT9
                    (fun _ => ⟨ctx, ⟨hτ, hU⟩, ⟨ht1, by rcases hk with rfl | rfl <;> exact Bool.eq_false_iff.mpr hrf,
                      by rcases hk with rfl | rfl <;> exact ⟨k₀, hk₀, h0, h1, hp2, hage1, hsz2, hst2⟩⟩⟩)
                    (by rw [hflL3]; intro h; cases h) (by rw [hflR]; intro h; cases h)
                    (by rw [hflL3]; intro h; cases h) (fun _ => ⟨by omega, htau⟩)))
            · cases hc : endH3ClsCanon k .r0 (intLen C r) with
              | none =>
                exact Or.inr (.endH3 k .r0 (intLen C r) hfam hlenOf hT9 hT hflags
                  (fun _ => ⟨ctx, ⟨hτ, hU⟩, Or.inr ⟨ht1, by rcases hk with rfl | rfl <;> exact Bool.eq_false_iff.mpr hrf,
                    by rcases hk with rfl | rfl <;> exact hr12⟩⟩) hcs hc)
              | some cid =>
                obtain ⟨hm, hd⟩ := endH3ClsCanon_meta hc
                have hflR : k.h3FlR .r0 = .none := by rcases hk with rfl | rfl <;> rfl
                have hcert : V9Cert C r (-300) (k.h3FlL .r0).tag (k.h3FlR .r0).tag 0 0 ∅ ∅ := by
                  rw [hflL3, hflR]; dsimp only [V10FlankMeta.tag]
                  exact V9Cert.of_intTEff_ge 900 (by norm_num) hT9
                exact Or.inl (realize_hasMeta_semG hm hcert hT hflags (hlenOf ▸ hd) hLA0 (fun _ => hRA)
                  (hbodyCls .r0 _ cid hc hlenOf hT9
                    (fun _ => ⟨ctx, ⟨hτ, hU⟩, Or.inr ⟨ht1, by rcases hk with rfl | rfl <;> exact Bool.eq_false_iff.mpr hrf,
                      by rcases hk with rfl | rfl <;> exact hr12⟩⟩)
                    (by rw [hflL3]; intro h; cases h) (by rw [hflR]; intro h; cases h)
                    (by rw [hflL3]; intro h; cases h) (by rw [hflR]; intro h; cases h)))
  have hLeft : (k = .m5e ∨ k = .mnte) →
      (∃ q : V10ClassRecord, RealG C r q ∧ NodeSemanticsV10 C r q.cls.nodeId) ∨
        SingleIntervalRefuted C r := by
    intro hk
    have hD3 : 3 ≤ intLen C r := by rcases hk with rfl | rfl <;> cases hfam <;> assumption
    have hcl : ∀ j, j < intLen C r - 2 → CleanAt C r j := by
      rcases hk with rfl | rfl
      · cases hfam with
        | m5e _ c hc h5 htri =>
          intro j hj
          refine ⟨h5.2 ⟨j, by omega⟩ (fun h => by have hv : j = c.val := congrArg Fin.val h; omega),
            htri.tri (by omega), htri.tri (by omega)⟩
      · cases hfam with
        | mnte _ e he hdeg4 hnt =>
          intro j hj
          refine ⟨hdeg4 ⟨j, by omega⟩,
            hnt.2 ⟨j + 1, by omega⟩ (fun h => by have hv : j + 1 = e.val := congrArg Fin.val h; omega),
            hnt.2 ⟨j, by omega⟩ (fun h => by have hv : j = e.val := congrArg Fin.val h; omega)⟩
    have hLA : LeftAnchorOK C r := by
      have h0 := hcl 0 (by omega)
      exact leftAnchorOK_iff_first.mpr ⟨h0.2.2, le_of_eq h0.1⟩
    have hRA0 : k.ra = 1 → RightAnchorOK C r := by rcases hk with rfl | rfl <;> intro h <;> cases h
    set L4 := intLen C r - 2
    have hlenOf : intLen C r = k.lenOf L4 := by rcases hk with rfl | rfl <;> change _ = L4 + 2 <;> omega
    have hflR2 : ∀ fl, k.h2FlR fl = .none := by rcases hk with rfl | rfl <;> intro _ <;> rfl
    have hflR3 : ∀ cls, k.h3FlR cls = .none := by rcases hk with rfl | rfl <;> intro _ <;> rfl
    have hoff : k.subOff = 0 := by rcases hk with rfl | rfl <;> rfl
    have hsz_eq : k.subSz L4 = L4 - 1 := by rcases hk with rfl | rfl <;> rfl
    by_cases hL1 : L4 = 1
    · by_cases hT9 : intTEff C r < ((900 : ℤ) : ℝ) * ddeg
      · have hsub2 : EndH2Matches C r k false L4 := ⟨fun _ => rfl, fun h4 => by omega⟩
        cases hc : endH2Canon k false L4 with
        | none => exact Or.inr (.endH2 k false L4 hfam hlenOf hT9 hflags hsub2 hc)
        | some cid =>
          obtain ⟨hm, hd⟩ := endH2Canon_meta hc
          have hflL : k.h2FlL false = .none := by rcases hk with rfl | rfl <;> rfl
          have hcert : V9Cert C r 0 (k.h2FlL false).tag (k.h2FlR false).tag 0 0 ∅ ∅ := by
            rw [hflL, hflR2]; dsimp only [V10FlankMeta.tag]
            simpa [expo_zero le_rfl] using defect1_h2_cert hfam hbase0 LFlankV9.none (RFlankV9.none 0) le_rfl
          exact Or.inl (realize_hasMeta_semG hm hcert hT hflags (hlenOf ▸ hd) (fun _ => hLA) hRA0
            (hbodyH2 false _ cid hc hlenOf hT9 hsub2 (by rw [hflL]; intro h; cases h) (by rw [hflR2]; intro h; cases h)))
      · push Not at hT9
        cases hc : endH3SetCanon k L4 with
        | none =>
          exact Or.inr (.endH3 k .r0 L4 hfam hlenOf hT9 hT hflags (fun h4 => by omega)
            hc (by rcases hk with rfl | rfl <;> rw [hL1] <;> decide))
        | some cid =>
          obtain ⟨hm, hd⟩ := endH3SetCanon_meta hc
          exact Or.inl (realize_hasMeta_semG hm (V9Cert.of_intTEff_ge 900 (by norm_num) hT9) hT hflags
            (hlenOf ▸ hd) (fun _ => hLA) hRA0 (hbodySet _ cid hc hlenOf hT9 (fun h4 => by omega)))
    · have hL2 : 2 ≤ L4 := by omega
      set sz := k.subSz L4
      have hclW : ∀ j, j ≤ sz → CleanAt C r (k.subOff + j) := fun j hj => by
        rw [hoff, Nat.zero_add]; exact hcl j (by omega)
      obtain ⟨ctx, hτ, hU⟩ := SubStripCtx.exists_ofCleanWin hT56 (off := k.subOff) (sz := sz) (by omega) hclW
      have hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg :=
        lt_of_le_of_lt (subStrip_subConc_le_cleanConc hclW hτ) hclean_lt
      have htot_le := ctx.sub_raw_total_le_one hsmall (by omega : sz - 1 < sz)
      set s := ctx.subRawState (sz - 1)
      have hLF_of : s.leftFree sz = true → LFreeAt C r := fun hlf => by
        have hnb : (ctx.subRawState 0).leftBusy = false :=
          ctx.subRawState_leftBusy_mono hsmall (n₂ := sz - 1) (Nat.zero_le _) (by omega)
            (by simp only [FrozenState.leftFree, Bool.and_eq_true, Bool.not_eq_true'] at hlf; exact hlf.2)
        have hst2 : ctx.subColState 0 = .st2 := by simpa [SubStripCtx.subRawState, frozenInit] using hnb
        have hc2 := (ctx.sub_colState_st2_iff hsmall (by omega : 0 < sz)).mp hst2
        rw [hU ⟨0, by omega⟩] at hc2; dsimp only at hc2
        rw [hoff, Nat.zero_add, v10Upper_succ] at hc2
        exact ⟨hcl 0 (by omega), hcl 1 (by omega), by omega⟩
      by_cases ht0 : s.total = 0
      · by_cases hT9 : intTEff C r < ((900 : ℤ) : ℝ) * ddeg
        · by_cases hlf : s.leftFree sz = true
          · cases hc : endH2Canon k true L4 with
            | none =>
              exact Or.inr (.endH2 k true L4 hfam hlenOf hT9 hflags
                ⟨fun h3 => by omega, fun _ => ⟨ctx, ⟨hτ, hU⟩, ht0, by rcases hk with rfl | rfl <;> exact hlf.symm⟩⟩ hc)
            | some cid =>
              obtain ⟨hm, hd⟩ := endH2Canon_meta hc
              have hflL : k.h2FlL true = .plain := by rcases hk with rfl | rfl <;> rfl
              have hLF := hLF_of hlf
              have hcert : V9Cert C r 0 (k.h2FlL true).tag (k.h2FlR true).tag
                  (expo (intConc C r 0 + intConc C r 1) 0) (expo 0 0) (apexUpper C r 0) ∅ := by
                rw [hflL, hflR2]; dsimp only [V10FlankMeta.tag]
                exact defect1_h2_cert hfam hbase0 (LFlankV9.free hLF) (RFlankV9.none 2) le_rfl
              exact Or.inl (realize_hasMeta_semG hm hcert hT hflags (hlenOf ▸ hd) (fun _ => hLA) hRA0
                (hbodyH2 true _ cid hc hlenOf hT9
                  ⟨fun h3 => by omega, fun _ => ⟨ctx, ⟨hτ, hU⟩, ht0, by rcases hk with rfl | rfl <;> exact hlf.symm⟩⟩
                  (fun _ => hLF) (by rw [hflR2]; intro h; cases h)))
          · exact Or.inr (.endH2 k false L4 hfam hlenOf hT9 hflags
              ⟨fun h3 => by omega, fun _ => ⟨ctx, ⟨hτ, hU⟩, ht0,
                by rcases hk with rfl | rfl <;> exact (Bool.eq_false_iff.mpr hlf).symm⟩⟩
              (by rcases hk with rfl | rfl <;> unfold endH2Canon endH2Table v10Lookup <;> simp [show 1 ≠ L4 by omega]))
        · push Not at hT9
          cases hcs : endH3SetCanon k L4 with
          | some cid =>
            obtain ⟨hm, hd⟩ := endH3SetCanon_meta hcs
            exact Or.inl (realize_hasMeta_semG hm (V9Cert.of_intTEff_ge 900 (by norm_num) hT9) hT hflags
              (hlenOf ▸ hd) (fun _ => hLA) hRA0
              (hbodySet _ cid hcs hlenOf hT9 fun _ => ⟨ctx, ⟨hτ, hU⟩, htot_le⟩))
          | none =>
            cases hc : endH3ClsCanon k .r0 L4 with
            | none =>
              exact Or.inr (.endH3 k .r0 L4 hfam hlenOf hT9 hT hflags
                (fun _ => ⟨ctx, ⟨hτ, hU⟩, Or.inl ht0⟩) hcs hc)
            | some cid =>
              obtain ⟨hm, hd⟩ := endH3ClsCanon_meta hc
              have hflL : k.h3FlL .r0 = .none := by rcases hk with rfl | rfl <;> rfl
              have hcert : V9Cert C r (-300) (k.h3FlL .r0).tag (k.h3FlR .r0).tag 0 0 ∅ ∅ := by
                rw [hflL, hflR3]; dsimp only [V10FlankMeta.tag]
                exact V9Cert.of_intTEff_ge 900 (by norm_num) hT9
              exact Or.inl (realize_hasMeta_semG hm hcert hT hflags (hlenOf ▸ hd) (fun _ => hLA) hRA0
                (hbodyCls .r0 _ cid hc hlenOf hT9 (fun _ => ⟨ctx, ⟨hτ, hU⟩, Or.inl ht0⟩)
                  (by rw [hflL]; intro h; cases h) (by rw [hflR3]; intro h; cases h)
                  (by rw [hflL]; intro h; cases h) (by rw [hflR3]; intro h; cases h)))
      · have ht1 : s.total = 1 := by omega
        have hcred : IntCreditV9 C r (if s.leftFree sz then k.subOff + 2 else k.subOff)
            ((if s.rightFree sz then k.subOff + sz - 1 else k.subOff + sz + 1) -
              (if s.leftFree sz then k.subOff + 2 else k.subOff)) (300 * ddeg) :=
          subStrip_intCredit hclW hτ (by omega) hsmall ht1
        have hT9 : ((900 : ℤ) : ℝ) * ddeg ≤ intTEff C r := by
          have hc1 := concCredit_le_cleanConc hcred.choose_spec.2
          have hge := family_intTEff_ge_cleanConc hfam
          rw [hbase0] at hge; push_cast at hge ⊢; linarith
        cases hcs : endH3SetCanon k L4 with
        | some cid =>
          obtain ⟨hm, hd⟩ := endH3SetCanon_meta hcs
          exact Or.inl (realize_hasMeta_semG hm (V9Cert.of_intTEff_ge 900 (by norm_num) hT9) hT hflags
            (hlenOf ▸ hd) (fun _ => hLA) hRA0
            (hbodySet _ cid hcs hlenOf hT9 fun _ => ⟨ctx, ⟨hτ, hU⟩, htot_le⟩))
        | none =>
          by_cases hlf : s.leftFree sz = true
          · have hLF := hLF_of hlf
            by_cases hbf : ∃ k₀, k₀ + 1 < sz ∧ (ctx.subRawState k₀).total = 0 ∧
                (ctx.subRawState (k₀ + 1)).total = 1 ∧ ctx.SubIsPipe2Step k₀
            · cases hc : endH3ClsCanon k .free_bf L4 with
              | none =>
                exact Or.inr (.endH3 k .free_bf L4 hfam hlenOf hT9 hT hflags
                  (fun _ => ⟨ctx, ⟨hτ, hU⟩, ⟨ht1, by rcases hk with rfl | rfl <;> exact hlf, hbf⟩⟩) hcs hc)
              | some cid =>
                obtain ⟨k₀, hk₀, h0, h1, hp2⟩ := hbf
                obtain ⟨hm, hd⟩ := endH3ClsCanon_meta hc
                have hflL : k.h3FlL .free_bf = .plain := by rcases hk with rfl | rfl <;> rfl
                have hfp : FreePairAt C r k₀ := by
                  simpa only [hoff, Nat.zero_add] using subStrip_freePairAt hclW hU hsmall hp2
                have hnb : (ctx.subRawState (k₀ + 1)).leftBusy = false :=
                  ctx.subRawState_leftBusy_mono hsmall (n₂ := sz - 1) (by omega) (by omega)
                    (by simp only [FrozenState.leftFree, Bool.and_eq_true, Bool.not_eq_true'] at hlf; exact hlf.2)
                have hk0_ge2 : 2 ≤ k₀ := by
                  by_contra hlt
                  have hbr := ctx.subRawBranch_spec hsmall (by omega : k₀ + 1 < sz)
                  have hp2p : (ctx.subRawState k₀).prev = .st2 := (ctx.subRawState_prev k₀).trans hp2.2.1
                  have he0 := frozenEntry_two_zero (ctx.subRawState k₀) (k₀ + 2) (ctx.subRawState_oneXValid k₀) (Or.inl hp2p)
                  have hnm : (ctx.subRouteAt k₀).budget = .absent := by
                    simp only [SubStripCtx.subRouteAt, dite_eq_left (by omega : k₀ + 1 < sz), hp2.2.2.2, ite_false]
                  have hb := hbr.1; unfold frozenBranches at hb; dsimp only at hb
                  simp only [hp2p, hp2.2.2.1, and_self, reduceCtorEq, ite_false, ite_true, he0,
                    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
                  rcases hb with hEq | hEq | hEq
                  · have := congrArg V10Route.budget hbr.2.1; change (ctx.subRawBranch k₀).budget = _ at this; rw [hEq, hnm] at this; cases this
                  · change (ctx.subRawBranch k₀).busy = false at hnb
                    rw [hEq] at hnb; simp [show k₀ + 2 < 4 by omega] at hnb
                  · have := congrArg V10Route.budget hbr.2.1; change (ctx.subRawBranch k₀).budget = _ at this; rw [hEq, hnm] at this; cases this
                have hcert : V9Cert C r (-335) (k.h3FlL .free_bf).tag (k.h3FlR .free_bf).tag
                    (expo (intConc C r 0 + intConc C r 1) 0) (expo 0 0) (apexUpper C r 0) ∅ := by
                  rw [hflL, hflR3]; dsimp only [V10FlankMeta.tag]
                  exact defect1_h3_bf_cert hfam hbase0 (LFlankV9.free hLF) (RFlankV9.none (intLen C r - 1))
                    hfp (by omega) hk0_ge2 (by omega)
                exact Or.inl (realize_hasMeta_semG hm hcert hT hflags (hlenOf ▸ hd) (fun _ => hLA) hRA0
                  (hbodyCls .free_bf _ cid hc hlenOf hT9
                    (fun _ => ⟨ctx, ⟨hτ, hU⟩, ⟨ht1, by rcases hk with rfl | rfl <;> exact hlf, ⟨k₀, hk₀, h0, h1, hp2⟩⟩⟩)
                    (fun _ => hLF) (by rw [hflR3]; intro h; cases h)
                    (by rw [hflL]; intro h; cases h) (by rw [hflR3]; intro h; cases h)))
            · cases hc : endH3ClsCanon k .free_1x L4 with
              | none =>
                exact Or.inr (.endH3 k .free_1x L4 hfam hlenOf hT9 hT hflags
                  (fun _ => ⟨ctx, ⟨hτ, hU⟩, ⟨ht1, by rcases hk with rfl | rfl <;> exact hlf, hbf⟩⟩) hcs hc)
              | some cid =>
                obtain ⟨hm, hd⟩ := endH3ClsCanon_meta hc
                have hflL : k.h3FlL .free_1x = .plain := by rcases hk with rfl | rfl <;> rfl
                have hlen_pos := IntCreditV9.length_pos hcred (by positivity)
                have hlo_eq : (if s.leftFree sz then k.subOff + 2 else k.subOff) = 2 := by
                  rw [ite_eq_left hlf, hoff]
                have hcert : V9Cert C r (-300) (k.h3FlL .free_1x).tag (k.h3FlR .free_1x).tag
                    (expo (intConc C r 0 + intConc C r 1) 0) (expo 0 0) (apexUpper C r 0) ∅ := by
                  rw [hflL, hflR3]; dsimp only [V10FlankMeta.tag]
                  exact v9Cert_plain hfam (LFlankV9.free hLF) (RFlankV9.none (intLen C r - 1)) hcred
                    (by rw [hlo_eq]) (by rw [hlo_eq] at hlen_pos ⊢; split_ifs at hlen_pos ⊢ <;> omega)
                    (by rw [hbase0]; push_cast; linarith)
                exact Or.inl (realize_hasMeta_semG hm hcert hT hflags (hlenOf ▸ hd) (fun _ => hLA) hRA0
                  (hbodyCls .free_1x _ cid hc hlenOf hT9
                    (fun _ => ⟨ctx, ⟨hτ, hU⟩, ⟨ht1, by rcases hk with rfl | rfl <;> exact hlf, hbf⟩⟩)
                    (fun _ => hLF) (by rw [hflR3]; intro h; cases h)
                    (by rw [hflL]; intro h; cases h) (by rw [hflR3]; intro h; cases h)))
          · by_cases hl12 : ∃ k₀, k₀ + 1 < sz ∧ (ctx.subRawState k₀).total = 0 ∧
                (ctx.subRawState (k₀ + 1)).total = 1 ∧ ctx.SubIsPipe2Step k₀ ∧
                k₀ = 1 ∧ 3 ≤ sz ∧ ctx.subColState 0 = .st2
            · cases hc : endH3ClsCanon k .tau_bf L4 with
              | none =>
                exact Or.inr (.endH3 k .tau_bf L4 hfam hlenOf hT9 hT hflags
                  (fun _ => ⟨ctx, ⟨hτ, hU⟩, ⟨ht1, by rcases hk with rfl | rfl <;> exact Bool.eq_false_iff.mpr hlf,
                    by rcases hk with rfl | rfl <;> exact hl12⟩⟩) hcs hc)
              | some cid =>
                obtain ⟨k₀, hk₀, h0, h1, hp2, hk01, hsz3, hst2⟩ := hl12
                obtain ⟨hm, hd⟩ := endH3ClsCanon_meta hc
                have hflL : k.h3FlL .tau_bf = .twoTau (-265) := by rcases hk with rfl | rfl <;> rfl
                have hfp : FreePairAt C r 1 := by
                  simpa only [hoff, hk01, Nat.zero_add] using subStrip_freePairAt hclW hU hsmall hp2
                have hLF : LFreeAt C r := by
                  have hc2 := (ctx.sub_colState_st2_iff hsmall (by omega : 0 < sz)).mp hst2
                  rw [hU ⟨0, by omega⟩] at hc2; dsimp only at hc2
                  rw [hoff, Nat.zero_add, v10Upper_succ] at hc2
                  exact ⟨hcl 0 (by omega), hcl 1 (by omega), by omega⟩
                have htau : H3OneTwoTauL C r := L1TauAt.h3OneTwoTauL ⟨hLF, hfp⟩
                have hcert : V9Cert C r (-335) (k.h3FlL .tau_bf).tag (k.h3FlR .tau_bf).tag
                    (expo (intConc C r 0 + intConc C r 1 + intConc C r 2 + intConc C r 3) 335)
                    (expo 0 0) (apexUpper C r 0) ∅ := by
                  rw [hflL, hflR3]; norm_num [V10FlankMeta.tag]
                  exact defect1_h3_L12tau_cert hfam hbase0 htau (RFlankV9.none (intLen C r - 1)) le_rfl (by omega)
                exact Or.inl (realize_hasMeta_semG hm hcert hT hflags (hlenOf ▸ hd) (fun _ => hLA) hRA0
                  (hbodyCls .tau_bf _ cid hc hlenOf hT9
                    (fun _ => ⟨ctx, ⟨hτ, hU⟩, ⟨ht1, by rcases hk with rfl | rfl <;> exact Bool.eq_false_iff.mpr hlf,
                      by rcases hk with rfl | rfl <;> exact ⟨k₀, hk₀, h0, h1, hp2, hk01, hsz3, hst2⟩⟩⟩)
                    (by rw [hflL]; intro h; cases h) (by rw [hflR3]; intro h; cases h)
                    (fun _ => htau) (by rw [hflR3]; intro h; cases h)))
            · cases hc : endH3ClsCanon k .r0 L4 with
              | none =>
                exact Or.inr (.endH3 k .r0 L4 hfam hlenOf hT9 hT hflags
                  (fun _ => ⟨ctx, ⟨hτ, hU⟩, Or.inr ⟨ht1, by rcases hk with rfl | rfl <;> exact Bool.eq_false_iff.mpr hlf,
                    by rcases hk with rfl | rfl <;> exact hl12⟩⟩) hcs hc)
              | some cid =>
                obtain ⟨hm, hd⟩ := endH3ClsCanon_meta hc
                have hflL : k.h3FlL .r0 = .none := by rcases hk with rfl | rfl <;> rfl
                have hcert : V9Cert C r (-300) (k.h3FlL .r0).tag (k.h3FlR .r0).tag 0 0 ∅ ∅ := by
                  rw [hflL, hflR3]; dsimp only [V10FlankMeta.tag]
                  exact V9Cert.of_intTEff_ge 900 (by norm_num) hT9
                exact Or.inl (realize_hasMeta_semG hm hcert hT hflags (hlenOf ▸ hd) (fun _ => hLA) hRA0
                  (hbodyCls .r0 _ cid hc hlenOf hT9
                    (fun _ => ⟨ctx, ⟨hτ, hU⟩, Or.inr ⟨ht1, by rcases hk with rfl | rfl <;> exact Bool.eq_false_iff.mpr hlf,
                      by rcases hk with rfl | rfl <;> exact hl12⟩⟩)
                    (by rw [hflL]; intro h; cases h) (by rw [hflR3]; intro h; cases h)
                    (by rw [hflL]; intro h; cases h) (by rw [hflR3]; intro h; cases h)))
  cases k
  · exact hRight (Or.inl rfl)
  · exact hRight (Or.inr rfl)
  · exact hLeft (Or.inl rfl)
  · exact hLeft (Or.inr rfl)

theorem realize_s3Hi_plainG {cid : ℕ} {flL flR : V10FlankMeta}
    (hmeta : V10CanonHasMeta cid (-300) flL flR 1 1 true true)
    (hdmin : (V10ExpectedMeta cid).dMin = 3)
    (hcid_mem : cid ∈ ([352, 353, 354, 355, 357, 359, 361] : List ℕ))
    {sL sR : ℝ} {V U : Finset Plane}
    (hcert : V9Cert C r (-300) flL.tag flR.tag sL sR V U)
    (hD : 3 ≤ intLen C r) (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hflags : IntervalFlags C r false true true)
    (hLA : LeftAnchorOK C r) (hRA : RightAnchorOK C r)
    (hsem : S3HiSem C r cid)
    (hV : V ⊆ apexUpper C r 0 := by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega)))
    (hU : U ⊆ apexUpper C r (intLen C r - 3) := by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega))) :
    ∃ q : V10ClassRecord, RealG C r q ∧ NodeSemanticsV10 C r q.cls.nodeId :=
  realize_hasMeta_semG hmeta hcert hT hflags (by omega) (fun _ => hLA) (fun _ => hRA)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨hcid_mem, hsem⟩)))))))))))

theorem classify_corner_s3HiG {tag : FamilyTag} (hfam : IntervalNodeFamily C r tag)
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
    ∃ q : V10ClassRecord, RealG C r q ∧ NodeSemanticsV10 C r q.cls.nodeId := by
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
      exact realize_s3Hi_plainG hm.2.2.2.2.2.2.1 hm.2.2.2.2.2.2.2 (by decide) hcert hD3 hT hflags hLA hRA
        (hsem 361 (by decide) (by decide) (by decide) (fun h => absurd h (by decide)))
    | false =>
      have hcert : V9Cert C r (-300) .plain .none (intConc C r 0 + intConc C r 1) 0
          (apexUpper C r 0) ∅ :=
        ⟨⟨hslL_nn, le_rfl, by simp only [ite_true, Bool.false_eq_true, ite_false] at hL_bound; push_cast; linarith⟩,
          lFlankOKV9_free hLF' le_rfl, trivial⟩
      exact realize_s3Hi_plainG hm.2.2.2.2.2.1.1 hm.2.2.2.2.2.1.2 (by decide) hcert hD3 hT hflags hLA hRA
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
      exact realize_s3Hi_plainG hm.2.2.2.2.1.1 hm.2.2.2.2.1.2 (by decide) hcert hD3 hT hflags hLA hRA
        (hsem 357 (by decide) (by decide) (by decide) (fun h => absurd h (by decide)))
    | false =>
      by_cases hL1 : 4 ≤ L4 ∧ L1TauAt C r
      · have hcert := s3_hi_L1tau_cert hfam hL1.2 (RFlankV9.none 4) (IntCreditV9.none 4) le_rfl le_rfl
          (by rw [h0]; push_cast; linarith [ddeg_pos])
        exact realize_s3Hi_plainG hm.2.1.1 hm.2.1.2 (by decide)
          (by simpa [V10FlankMeta.tag] using hcert) hD3 hT hflags hLA hRA
          (hsem 353 (by decide) (by decide) (by decide) (fun _ =>
            ⟨rfl, rfl, ⟨fun _ => hL1, fun _ => rfl⟩,
              ⟨fun h => absurd h (by decide), fun h => absurd hL1 h.1⟩⟩))
      · by_cases hR1 : r1tCond
        · obtain ⟨sR, hcert⟩ := hr1t_cert hR1
          exact realize_s3Hi_plainG hm.2.2.1.1 hm.2.2.1.2 (by decide)
            (by simpa [V10FlankMeta.tag] using hcert) hD3 hT hflags hLA hRA
            (hsem 354 (by decide) (by decide) (by decide) (fun _ =>
              ⟨rfl, rfl, ⟨fun h => absurd h (by decide), fun h => absurd h hL1⟩,
                ⟨fun _ => ⟨hL1, hR1⟩, fun _ => rfl⟩⟩))
        · have hT9 : ((900 : ℤ) : ℝ) * ddeg ≤ intTEff C r := by
            simp only [Bool.false_eq_true, ite_false] at hL_bound; push_cast; linarith
          exact realize_s3Hi_plainG hm.1.1 hm.1.2 (by decide)
            (V9Cert.of_intTEff_ge 900 (by norm_num) hT9) hD3 hT hflags hLA hRA
            (hsem 352 (by decide) (by decide) (by decide) (fun _ =>
              ⟨rfl, rfl, ⟨fun h => absurd h (by decide), fun h => absurd h hL1⟩,
                ⟨fun h => absurd h (by decide), fun h => absurd h.2 hR1⟩⟩))

theorem classify_m5iG (hfam : IntervalNodeFamily C r .m5i)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg) :
    (∃ q : V10ClassRecord, RealG C r q ∧ NodeSemanticsV10 C r q.cls.nodeId) ∨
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
            (lf = true → (L4 = 1 ∧ Mid5LawAL C r u5) ∨ (2 ≤ L4 ∧ LFreeAt C r)) ∧ V ⊆ apexUpper C r 0 := by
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
                lFlankOKV9_lawA hlaw le_rfl, fun _ => Or.inl ⟨h1, hlaw⟩, by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega))⟩
            · have hL2 : 2 ≤ L4 := by omega
              have hlf' : sL.leftFree L4 = true := by
                have := hlf; simp only [lf, ite_eq_right h1] at this; exact this
              have hLF := hLF_ge2 hL2 hlf'
              have hle := subStrip_subConc_ge_left_pair ctxL hL4
              rw [hτL ⟨0, by omega⟩, hτL ⟨1, by omega⟩] at hle; dsimp only at hle
              rw [ite_eq_left (by omega : 0 < L4), ite_eq_left (by omega : 1 < L4)] at hle
              exact ⟨intConc C r 0 + intConc C r 1, apexUpper C r 0,
                add_nonneg (cleanAt_conc_nonneg hLF.1) (cleanAt_conc_nonneg hLF.2.1), hle,
                lFlankOKV9_free hLF le_rfl, fun _ => Or.inr ⟨hL2, hLF⟩, by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega))⟩
          · rw [ite_eq_right hlf]
            exact ⟨0, ∅, le_rfl, hcL_nn, trivial, fun h => (hlf h).elim, by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega))⟩
        have hRside : ∃ slR U, 0 ≤ slR ∧ slR ≤ ctxR.subConc 0 (R4 + 1) ∧
            RFlankOKV9 C r (if rf then .plain else .none) slR U ∧
            (rf = true → (R4 = 1 ∧ Mid5LawAR C r L4 u5) ∨ (2 ≤ R4 ∧ RFreeAt C r (intLen C r - 3))) ∧ U ⊆ apexUpper C r (intLen C r - 3) := by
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
                fun _ => Or.inl ⟨h1, hlaw⟩, by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega))⟩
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
                rFlankOKV9_free hRF le_rfl, fun _ => Or.inr ⟨hR2, hRF⟩, by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega))⟩
          · rw [ite_eq_right hrf]
            exact ⟨0, ∅, le_rfl, hcR_nn, trivial, fun h => (hrf h).elim, by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega))⟩
        obtain ⟨slL, V, hslL_nn, hslL_le, hLok, hLsem, hV⟩ := hLside
        obtain ⟨slR, U, hslR_nn, hslR_le, hRok, hRsem, hU⟩ := hRside
        have hcert : V9Cert C r 0 (if lf then V10FlankMeta.plain else .none).tag
            (if rf then V10FlankMeta.plain else .none).tag slL slR V U := by
          have htagL : (if lf then V10FlankMeta.plain else .none).tag = if lf then .plain else .none := by
            cases lf <;> rfl
          have htagR : (if rf then V10FlankMeta.plain else .none).tag = if rf then .plain else .none := by
            cases rf <;> rfl
          rw [htagL, htagR]
          exact ⟨⟨hslL_nn, hslR_nn, by push_cast; linarith⟩, hLok, hRok⟩
        exact Or.inl (realize_hasMeta_semG hmeta hcert hT hflags (by omega) (fun _ => hLA) (fun _ => hRA)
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
      exact Or.inl (classify_corner_s3HiG hfam' rfl hD3 hT hflags hLA hRA (le_of_eq hsum)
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

theorem classify_mntiG (hfam : IntervalNodeFamily C r .mnti)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg) :
    (∃ q : V10ClassRecord, RealG C r q ∧ NodeSemanticsV10 C r q.cls.nodeId) ∨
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
            (if rf then V10FlankMeta.plain else .none).tag sL sR V U ∧ V ⊆ apexUpper C r 0 ∧ U ⊆ apexUpper C r (intLen C r - 3) := by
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
            exact ⟨_, _, _, _, hmk (LFlankV9.free hLF') (RFlankV9.free hRF') hL2 (by omega), by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega)), by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega))⟩
          | false =>
            exact ⟨_, _, _, _, hmk (LFlankV9.free hLF') (RFlankV9.none (L4 + 2)) hL2 le_rfl, by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega)), by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega))⟩
        | false =>
          cases hrf : rf with
          | true =>
            obtain ⟨hR2, hRF'⟩ := hRF hrf
            exact ⟨_, _, _, _, hmk LFlankV9.none (RFlankV9.free hRF') (Nat.zero_le _) (by omega), by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega)), by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega))⟩
          | false =>
            exact ⟨_, _, _, _, hmk LFlankV9.none (RFlankV9.none (L4 + 2)) (Nat.zero_le _) le_rfl, by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega)), by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega))⟩
      obtain ⟨sL, sR, V, U, hcert, hV, hU⟩ := hcert_ex
      exact Or.inl (realize_hasMeta_semG hmeta hcert hT hflags (by omega) (fun _ => hLA) (fun _ => hRA)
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
    exact Or.inl (classify_corner_s3HiG hfam rfl hD3 hT hflags hLA hRA hsum lf rf hLF hRF hL_bound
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

theorem emit_clean_s3Hi_plainG (hS : CleanStrip C r) (hD : 3 ≤ intLen C r)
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
    ∃ q : V10ClassRecord, RealG C r q ∧ NodeSemanticsV10 C r q.cls.nodeId := by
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
      exact realize_s3Hi_plainG hm.2.2.2.2.2.2.1 hm.2.2.2.2.2.2.2 (by decide) hcert hD hT hflags hLA hRA
        (hsem 361 (by decide) (by decide) (by decide))
    | false =>
      have hcert := s3_hi_cert hfam (LFlankV9.free (hLF rfl)) (RFlankV9.none (intLen C r - 1))
        hcred (hL rfl) hRle hW
      exact realize_s3Hi_plainG hm.2.2.2.2.2.1.1 hm.2.2.2.2.2.1.2 (by decide) hcert hD hT hflags hLA hRA
        (hsem 359 (by decide) (by decide) (by decide))
  | false =>
    cases rf with
    | true =>
      have hcert := s3_hi_cert hfam LFlankV9.none (RFlankV9.free (hRF rfl))
        hcred (Nat.zero_le _) (hR rfl) hW
      exact realize_s3Hi_plainG hm.2.2.2.2.1.1 hm.2.2.2.2.1.2 (by decide) hcert hD hT hflags hLA hRA
        (hsem 357 (by decide) (by decide) (by decide))
    | false =>
      have hcert := s3_hi_cert hfam LFlankV9.none (RFlankV9.none (intLen C r - 1))
        hcred (Nat.zero_le _) hRle hW
      exact realize_s3Hi_plainG hm.1.1 hm.1.2 (by decide) hcert hD hT hflags hLA hRA
        (hsem 352 (by decide) (by decide) (by decide))

theorem emit_caseB_ffG (hS : CleanStrip C r) (hD : 3 ≤ intLen C r)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hflags : IntervalFlags C r false true true)
    (hLA : LeftAnchorOK C r) (hRA : RightAnchorOK C r)
    {m_anc : ℕ} (hm_lt : m_anc < intLen C r - 2) (hcol3 : Col3At C r m_anc)
    (hT9 : ((900 : ℤ) : ℝ) * ddeg ≤ intTEff C r) :
    ∃ q : V10ClassRecord, RealG C r q ∧ NodeSemanticsV10 C r q.cls.nodeId := by
  classical
  have hm := s3HiCanon_meta
  have hfam := cleanStrip_family hS (by omega)
  have hc3 : IntCreditV9 C r m_anc 2 (600 * ddeg) := IntCreditV9.col3 hcol3 (by omega)
  by_cases hL1 : 4 ≤ m_anc ∧ L1TauAt C r
  · by_cases hR1 : m_anc + 2 ≤ intLen C r - 5 ∧ R1TauAt C r (intLen C r - 5)
    · have hcert := s3_hi_LR1tau_cert hfam hL1.2 hR1.2 hc3 hL1.1 hR1.1
        (by simp only [FamilyTag.baseW]; push_cast; linarith [ddeg_pos])
      exact realize_s3Hi_plainG hm.2.2.2.1.1 hm.2.2.2.1.2 (by decide)
        (by simpa [V10FlankMeta.tag] using hcert) hD hT hflags hLA hRA
        ⟨hT, hLA, hRA, Or.inr (Or.inl ⟨hS, hD, m_anc, false, false, hm_lt, hcol3,
          by decide, by decide,
          fun _ => ⟨rfl, rfl, ⟨fun _ => hL1, fun _ => Or.inr rfl⟩, ⟨fun _ => hR1, fun _ => Or.inr rfl⟩⟩,
          fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun _ => hL1, fun _ => hR1⟩)⟩
    · have hcert := s3_hi_L1tau_cert hfam hL1.2 (RFlankV9.none (intLen C r - 1)) hc3 hL1.1
        (by omega) (by simp only [FamilyTag.baseW]; push_cast; linarith [ddeg_pos])
      exact realize_s3Hi_plainG hm.2.1.1 hm.2.1.2 (by decide)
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
      exact realize_s3Hi_plainG hm.2.2.1.1 hm.2.2.1.2 (by decide)
        (by simpa [V10FlankMeta.tag] using hcert) hD hT hflags hLA hRA
        ⟨hT, hLA, hRA, Or.inr (Or.inl ⟨hS, hD, m_anc, false, false, hm_lt, hcol3,
          by decide, by decide,
          fun _ => ⟨rfl, rfl, ⟨fun h => absurd h (by decide), fun h => absurd h hL1⟩,
            ⟨fun _ => hR1, fun _ => Or.inl rfl⟩⟩,
          fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun h => absurd h (by decide), fun _ => hR1⟩)⟩
    · exact realize_s3Hi_plainG hm.1.1 hm.1.2 (by decide)
        (V9Cert.of_intTEff_ge 900 (by norm_num) hT9) hD hT hflags hLA hRA
        ⟨hT, hLA, hRA, Or.inr (Or.inl ⟨hS, hD, m_anc, false, false, hm_lt, hcol3,
          by decide, by decide,
          fun _ => ⟨rfl, rfl, ⟨fun h => absurd h (by decide), fun h => absurd h hL1⟩,
            ⟨fun h => absurd h (by decide), fun h => absurd h hR1⟩⟩,
          fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun h => absurd h (by decide), fun h => absurd h (by decide)⟩)⟩

theorem emit_clean_h1G (hS : CleanStrip C r) (hD : 3 ≤ intLen C r)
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
    (hR1t : cls = .R_1tau → 5 ≤ intLen C r ∧ R1TauAt C r (intLen C r - 5))
    (hV : V ⊆ apexUpper C r 0 := by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega)))
    (hU : U ⊆ apexUpper C r (intLen C r - 3) := by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega))) :
    (∃ q : V10ClassRecord, RealG C r q ∧ NodeSemanticsV10 C r q.cls.nodeId) ∨
      SingleIntervalRefutedStrict C r := by
  cases hcid : cleanH1Canon cls (intLen C r) with
  | some cid =>
    obtain ⟨hmeta, hdmin⟩ := cleanH1Canon_meta hcid
    exact Or.inl (realize_hasMeta_semG hmeta hcert hT hflags hdmin (fun _ => hLA) (fun _ => hRA)
      (Or.inr (Or.inr (Or.inl ⟨cls, hcid, hS, hD, hT, hno3, by omega, hcls, hLF, hRF, hL1t, hR1t⟩))))
  | none =>
    by_cases hT6 : ((600 : ℤ) : ℝ) * ddeg ≤ intTEff C r
    · cases hc2 : ch2ACanon .r01 (intLen C r) with
      | some cid =>
        obtain ⟨hmeta, hdmin⟩ := ch2ACanon_meta hc2
        exact Or.inl (realize_hasMeta_semG hmeta (V9Cert.of_intTEff_ge 600 (by decide) hT6)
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

theorem emit_ch2AG (hS : CleanStrip C r) (hD : 3 ≤ intLen C r)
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
      5 ≤ intLen C r ∧ R1TauAt C r (intLen C r - 5))
    (hV : V ⊆ apexUpper C r 0 := by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega)))
    (hU : U ⊆ apexUpper C r (intLen C r - 3) := by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega))) :
    (∃ q : V10ClassRecord, RealG C r q ∧ NodeSemanticsV10 C r q.cls.nodeId) ∨
      SingleIntervalRefutedStrict C r := by
  cases hcid : ch2ACanon cls (intLen C r) with
  | some cid =>
    obtain ⟨hmeta, hdmin⟩ := ch2ACanon_meta hcid
    exact Or.inl (realize_hasMeta_semG hmeta hcert hT hflags hdmin (fun _ => hLA) (fun _ => hRA)
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨cls, hcid, hS, hD, hT, hno3, htot, hcls, hLF, hRF, hL1t, hR1t⟩)))))
  | none => exact Or.inr ⟨.ch2A cls hS hD hT hno3 htot hcls hcid, fun _ _ _ _ => hno2b⟩

theorem classify_cleanStrip_caseBG (hS : CleanStrip C r) (hD : 3 ≤ intLen C r)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hex3 : ∃ m, m < intLen C r - 2 ∧ v10ColState C r (m + 1) = .st3) :
    (∃ q : V10ClassRecord, RealG C r q ∧ NodeSemanticsV10 C r q.cls.nodeId) ∨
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
      · exact Or.inl (emit_caseB_ffG hS hD hT hflags hLA hRA hm_anc_lt hcol3_anc hT9)
      · exact Or.inl (emit_clean_s3Hi_plainG hS hD hT hflags hLA hRA lf rf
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
        · exact Or.inl (emit_caseB_ffG hS hD hT hflags hLA hRA hm_anc_lt hcol3_anc hT9)
        · have hlenP := IntCreditV9.length_pos hcredP (by positivity)
          exact Or.inl (emit_clean_s3Hi_plainG hS hD hT hflags hLA hRA lf rf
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
          · exact Or.inl (emit_caseB_ffG hS hD hT hflags hLA hRA hm_anc_lt hcol3_anc hT9)
          · have hlen3 := IntCreditV9.length_pos hraw3 (by positivity)
            exact Or.inl (emit_clean_s3Hi_plainG hS hD hT hflags hLA hRA lf rf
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
                  (if rf then V10FlankMeta.plain else .none).tag sL sR V U ∧ V ⊆ apexUpper C r 0 ∧ U ⊆ apexUpper C r (intLen C r - 3) := by
              cases hlf : lf with
              | true =>
                obtain ⟨hL2, hLF'⟩ := hLF hlf
                cases hrf : rf with
                | true =>
                  obtain ⟨hR2, hRF'⟩ := hRF hrf
                  exact ⟨_, _, _, _, ch2B_cert hfam (LFlankV9.free hLF') (RFlankV9.free hRF')
                    hcol3_1 (by omega) hL2 (by omega), by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega)), by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega))⟩
                | false =>
                  exact ⟨_, _, _, _, ch2B_cert hfam (LFlankV9.free hLF')
                    (RFlankV9.none (intLen C r - 1)) hcol3_1 (by omega) hL2 (by omega), by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega)), by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega))⟩
              | false =>
                cases hrf : rf with
                | true =>
                  obtain ⟨hR2, hRF'⟩ := hRF hrf
                  exact ⟨_, _, _, _, ch2B_cert hfam LFlankV9.none (RFlankV9.free hRF')
                    hcol3_1 (by omega) (Nat.zero_le _) (by omega), by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega)), by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega))⟩
                | false =>
                  exact ⟨_, _, _, _, ch2B_cert hfam LFlankV9.none
                    (RFlankV9.none (intLen C r - 1)) hcol3_1 (by omega) (Nat.zero_le _) (by omega), by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega)), by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega))⟩
            obtain ⟨sL, sR, V, U, hcert, hV, hU⟩ := hcert_ex
            exact Or.inl (realize_hasMeta_semG hmeta hcert hT hflags (by omega) (fun _ => hLA) (fun _ => hRA)
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨lf, rf, Lm, Rm, hcid, hS, hDm, hT,
                hcol3_1, hm1_first, hch2b, hLF, hRF⟩))))))

theorem classify_cleanStrip_caseAG (hS : CleanStrip C r) (hD : 3 ≤ intLen C r)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hno3 : ∀ m < intLen C r - 2, v10ColState C r (m + 1) ≠ .st3) :
    (∃ q : V10ClassRecord, RealG C r q ∧ NodeSemanticsV10 C r q.cls.nodeId) ∨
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
      exact Or.inl (emit_clean_s3Hi_plainG hS hD hT hflags hLA hRA lf rf hLF hRF htot_cred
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
        exact Or.inl (emit_clean_s3Hi_plainG hS hD hT hflags hLA hRA lf rf hLF hRF htot_cred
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
              exact Or.inl (realize_hasMeta_semG hmeta hcert hT hflags hdmin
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
                exact Or.inl (realize_hasMeta_semG hmeta (V9Cert.of_intTEff_ge 300 (by decide) hT3)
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
              ∃ sL sR V U, V9Cert C r cls.W cls.flL.tag cls.flR.tag sL sR V U ∧ V ⊆ apexUpper C r 0 ∧ U ⊆ apexUpper C r (intLen C r - 3) := fun cls hW hL hR => by
            rw [hW, hL, hR]
            cases hlf : lf with
            | true =>
              cases hrf : rf with
              | true =>
                exact ⟨_, _, _, _, v9Cert_plain hfam (LFlankV9.free (hLF_of hlf))
                  (RFlankV9.free (hRF_of hrf)) hraw1 (by rw [ite_eq_left hlf])
                  (by simp only [hlf, hrf, ite_true] at hlen1 ⊢; omega)
                  (by simp only [FamilyTag.baseW]; push_cast; linarith), by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega)), by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega))⟩
              | false =>
                exact ⟨_, _, _, _, v9Cert_plain hfam (LFlankV9.free (hLF_of hlf))
                  (RFlankV9.none (intLen C r - 1)) hraw1 (by rw [ite_eq_left hlf])
                  (by simp only [hlf, hrf, Bool.false_eq_true, ite_true, ite_false] at hlen1 ⊢; omega)
                  (by simp only [FamilyTag.baseW]; push_cast; linarith), by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega)), by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega))⟩
            | false =>
              cases hrf : rf with
              | true =>
                exact ⟨_, _, _, _, v9Cert_plain hfam LFlankV9.none
                  (RFlankV9.free (hRF_of hrf)) hraw1 (Nat.zero_le _)
                  (by simp only [hlf, hrf, Bool.false_eq_true, ite_true, ite_false] at hlen1 ⊢; omega)
                  (by simp only [FamilyTag.baseW]; push_cast; linarith), by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega)), by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega))⟩
              | false =>
                exact ⟨_, _, _, _, v9Cert_plain hfam LFlankV9.none
                  (RFlankV9.none (intLen C r - 1)) hraw1 (Nat.zero_le _)
                  (by simp only [hlf, hrf, Bool.false_eq_true, ite_false] at hlen1 ⊢; omega)
                  (by simp only [FamilyTag.baseW]; push_cast; linarith), by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega)), by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega))⟩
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
                exact emit_clean_h1G hS hD hT hno3 htot1 hflags hLA hRA .mid_bf
                  ⟨htot1, hlf, hrf, ⟨k₀, hpk⟩⟩ hcert
                  (fun _ => hLF_of hlf) (fun _ => hRF_of hrf)
                  (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
              · obtain ⟨sL, sR, V, U, hcert, hV, hU⟩ := h1x_cert .mid_1x rfl (by rw [hlf]; rfl) (by rw [hrf]; rfl)
                exact emit_clean_h1G hS hD hT hno3 htot1 hflags hLA hRA .mid_1x
                  ⟨htot1, hlf, hrf, hp⟩ hcert
                  (fun _ => hLF_of hlf) (fun _ => hRF_of hrf)
                  (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
            | false =>
              by_cases hR1 : 7 ≤ intLen C r ∧ R1TauAt C r (intLen C r - 5)
              · obtain ⟨hD7, hR1t⟩ := hR1
                have hcert := h1_R_1tau_cert hfam (LFlankV9.free (hLF_of hlf)) hR1t (by omega)
                exact emit_clean_h1G hS hD hT hno3 htot1 hflags hLA hRA .R_1tau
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
                  exact emit_clean_h1G hS hD hT hno3 htot1 hflags hLA hRA .R_02tau_bf
                    ⟨htot1, hlf, hrf, hR1, ⟨k₀, hpk⟩⟩ hcert
                    (fun _ => hLF_of hlf) (fun h => absurd h (by decide))
                    (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
                · obtain ⟨sL, sR, V, U, hcert, hV, hU⟩ := h1x_cert .R_02tau_1x rfl (by rw [hlf]; rfl) (by rw [hrf]; rfl)
                  exact emit_clean_h1G hS hD hT hno3 htot1 hflags hLA hRA .R_02tau_1x
                    ⟨htot1, hlf, hrf, hR1, hp⟩ hcert
                    (fun _ => hLF_of hlf) (fun h => absurd h (by decide))
                    (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
          | false =>
            cases hrf : rf with
            | true =>
              by_cases hL1 : 7 ≤ intLen C r ∧ L1TauAt C r
              · obtain ⟨hD7, hL1t⟩ := hL1
                have hcert := h1_L_1tau_cert hfam hL1t (RFlankV9.free (hRF_of hrf)) (by omega)
                exact emit_clean_h1G hS hD hT hno3 htot1 hflags hLA hRA .L_1tau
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
                  exact emit_clean_h1G hS hD hT hno3 htot1 hflags hLA hRA .L_02tau_bf
                    ⟨htot1, hlf, hrf, hL1, ⟨k₀, hpk⟩⟩ hcert
                    (fun h => absurd h (by decide)) (fun _ => hRF_of hrf)
                    (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
                · obtain ⟨sL, sR, V, U, hcert, hV, hU⟩ := h1x_cert .L_02tau_1x rfl (by rw [hlf]; rfl) (by rw [hrf]; rfl)
                  exact emit_clean_h1G hS hD hT hno3 htot1 hflags hLA hRA .L_02tau_1x
                    ⟨htot1, hlf, hrf, hL1, hp⟩ hcert
                    (fun h => absurd h (by decide)) (fun _ => hRF_of hrf)
                    (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
            | false =>
              obtain ⟨sL, sR, V, U, hcert, hV, hU⟩ := h1x_cert .r0 rfl (by rw [hlf]; rfl) (by rw [hrf]; rfl)
              exact emit_clean_h1G hS hD hT hno3 htot1 hflags hLA hRA .r0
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
                exact emit_ch2AG hS hD hT hno3 htot2 h2b_pre hflags hLA hRA .mid_d2b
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
                  exact emit_ch2AG hS hD hT hno3 htot2 h2b_pre hflags hLA hRA .R_d2b_1tau
                    ⟨htot_val, hlf, hrf, ⟨k₁, k₂, hd2b_w, hD5, hk2_eq, hstR⟩⟩
                    (by simpa [Ch2ACls.W, Ch2ACls.flL, Ch2ACls.flR, V10FlankMeta.tag] using hcert)
                    (fun _ => hLF_of hlf) (fun h => absurd h (by decide))
                    (fun h => absurd h (by decide)) (fun _ => ⟨hD5, hR1t⟩)
                · have hcert := ch2A_d2b_cert hfam (LFlankV9.free (hLF_of hlf))
                    (RFlankV9.none (intLen C r - 1)) hfp1 hfp2 h12 (by omega) (hk1_ge2 hlf) (by omega)
                  exact emit_ch2AG hS hD hT hno3 htot2 h2b_pre hflags hLA hRA .R_d2b_02tau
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
                  exact emit_ch2AG hS hD hT hno3 htot2 h2b_pre hflags hLA hRA .L_d2b_1tau
                    ⟨htot_val, hlf, hrf, ⟨k₁, k₂, hd2b_w, hk1_eq, hst1⟩⟩
                    (by simpa [Ch2ACls.W, Ch2ACls.flL, Ch2ACls.flR, V10FlankMeta.tag] using hcert)
                    (fun h => absurd h (by decide)) (fun _ => hRF_of hrf)
                    (fun _ => hL1t) (fun h => absurd h (by decide))
                · have hcert := ch2A_d2b_cert hfam LFlankV9.none (RFlankV9.free (hRF_of hrf))
                    hfp1 hfp2 h12 (by omega) (Nat.zero_le _) (hk2_le hrf)
                  exact emit_ch2AG hS hD hT hno3 htot2 h2b_pre hflags hLA hRA .L_d2b_02tau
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
                    exact emit_ch2AG hS hD hT hno3 htot2 h2b_pre hflags hLA hRA .LR_d2b_TT
                      ⟨htot_val, hlf, hrf, ⟨k₁, k₂, hd2b_w, ⟨hk1_eq, hst1⟩, hD5, hk2_eq, hstR⟩⟩
                      (by simpa [Ch2ACls.W, Ch2ACls.flL, Ch2ACls.flR, V10FlankMeta.tag] using hcert)
                      (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
                      (fun _ => hL1t) (fun _ => ⟨hD5, hR1t⟩)
                  · have hcert := ch2A_L_d2b_1tau_cert hfam hL1t (RFlankV9.none (intLen C r - 1))
                      hfp2 (by omega) (by omega) (by omega)
                    exact emit_ch2AG hS hD hT hno3 htot2 h2b_pre hflags hLA hRA .LR_d2b_TF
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
                    exact emit_ch2AG hS hD hT hno3 htot2 h2b_pre hflags hLA hRA .LR_d2b_FT
                      ⟨htot_val, hlf, hrf, ⟨k₁, k₂, hd2b_w, hL1, hD5, hk2_eq, hstR⟩⟩
                      (by simpa [Ch2ACls.W, Ch2ACls.flL, Ch2ACls.flR, V10FlankMeta.tag] using hcert)
                      (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
                      (fun h => absurd h (by decide)) (fun _ => ⟨hD5, hR1t⟩)
                  · have hcert := ch2A_d2b_cert hfam LFlankV9.none (RFlankV9.none (intLen C r - 1))
                      hfp1 hfp2 h12 (by omega) (Nat.zero_le _) (by omega)
                    exact emit_ch2AG hS hD hT hno3 htot2 h2b_pre hflags hLA hRA .LR_d2b_FF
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
                exact emit_ch2AG hS hD hT hno3 htot2 h2b_pre hflags hLA hRA .mid_ov1x
                  ⟨htot_val, hlf, hrf, hd2b⟩ hcert
                  (fun _ => hLF_of hlf) (fun _ => hRF_of hrf)
                  (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
              | false =>
                have hcert := v9Cert_plain (W := 0) hfam (LFlankV9.free (hLF_of hlf))
                  (RFlankV9.none (intLen C r - 1)) hraw2 (by rw [ite_eq_left hlf])
                  (by simp only [hlf, hrf, Bool.false_eq_true, ite_true, ite_false] at hlen2 ⊢; omega)
                  (by simp only [FamilyTag.baseW]; push_cast; linarith)
                exact emit_ch2AG hS hD hT hno3 htot2 h2b_pre hflags hLA hRA .R_ov1x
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
                exact emit_ch2AG hS hD hT hno3 htot2 h2b_pre hflags hLA hRA .L_ov1x
                  ⟨htot_val, hlf, hrf, hd2b⟩ hcert
                  (fun h => absurd h (by decide)) (fun _ => hRF_of hrf)
                  (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
              | false =>
                have hcert := v9Cert_plain (W := 0) hfam LFlankV9.none (RFlankV9.none (intLen C r - 1))
                  hraw2 (Nat.zero_le _)
                  (by simp only [hlf, hrf, Bool.false_eq_true, ite_false] at hlen2 ⊢; omega)
                  (by simp only [FamilyTag.baseW]; push_cast; linarith)
                exact emit_ch2AG hS hD hT hno3 htot2 h2b_pre hflags hLA hRA .LR_ov1x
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
                  exact Or.inl (realize_s3Hi_plainG hm.2.2.2.1.1 hm.2.2.2.1.2 (by decide)
                    (by simpa [V10FlankMeta.tag] using hcert) hD hT hflags hLA hRA
                    ⟨hT, hLA, hRA, Or.inl ⟨hS, hD, hno3, lf, rf,
                      by simp [hff.1], by simp [hff.2], fun _ => hff, hLF_of, hRF_of,
                      fun _ => hL1t, fun _ => ⟨hD5, hR1t⟩,
                      Or.inl ⟨htot_val, rfl, rfl, fun _ =>
                        ⟨⟨fun _ => hL1_iff.mpr ⟨hk1_eq, hst1⟩, fun _ => Or.inr rfl⟩,
                         ⟨fun _ => hR1_iff.mpr ⟨hD5, hk3_eq, hstR⟩, fun _ => Or.inr rfl⟩⟩⟩⟩⟩)
                · obtain ⟨sL, hcert⟩ := s3_hi_L1tau_half_cert hS hD hL1t hfp2 hfp3
                    (by omega) h23 (by omega)
                  exact Or.inl (realize_s3Hi_plainG hm.2.1.1 hm.2.1.2 (by decide)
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
                  exact Or.inl (realize_s3Hi_plainG hm.2.2.1.1 hm.2.2.1.2 (by decide)
                    (by simpa [V10FlankMeta.tag] using hcert) hD hT hflags hLA hRA
                    ⟨hT, hLA, hRA, Or.inl ⟨hS, hD, hno3, lf, rf,
                      by simp [hff.1], by simp [hff.2], fun _ => hff, hLF_of, hRF_of,
                      fun h => absurd h (by decide), fun _ => ⟨hD5, hR1t⟩,
                      Or.inl ⟨htot_val, rfl, rfl, fun _ =>
                        ⟨⟨fun h => absurd h (by decide), fun h => absurd (hL1_iff.mp h) hL1⟩,
                         ⟨fun _ => hR1_iff.mpr ⟨hD5, hk3_eq, hstR⟩, fun _ => Or.inl rfl⟩⟩⟩⟩⟩)
                · exact Or.inl (realize_s3Hi_plainG hm.1.1 hm.1.2 (by decide)
                    (V9Cert.of_intTEff_ge 900 (by norm_num) hT9) hD hT hflags hLA hRA
                    ⟨hT, hLA, hRA, Or.inl ⟨hS, hD, hno3, lf, rf,
                      by simp [hff.1], by simp [hff.2], fun _ => hff, hLF_of, hRF_of,
                      fun h => absurd h (by decide), fun h => absurd h (by decide),
                      Or.inl ⟨htot_val, rfl, rfl, fun _ =>
                        ⟨⟨fun h => absurd h (by decide), fun h => absurd (hL1_iff.mp h) hL1⟩,
                         ⟨fun h => absurd h (by decide), fun h => absurd (hR1_iff.mp h) hR1⟩⟩⟩⟩⟩)
            · exact Or.inl (realize_s3Hi_plainG hm.1.1 hm.1.2 (by decide)
                (V9Cert.of_intTEff_ge 900 (by norm_num) hT9) hD hT hflags hLA hRA
                ⟨hT, hLA, hRA, Or.inl ⟨hS, hD, hno3, lf, rf,
                  by simp [hff.1], by simp [hff.2], fun _ => hff, hLF_of, hRF_of,
                  fun h => absurd h (by decide), fun h => absurd h (by decide),
                  Or.inl ⟨htot_val, rfl, rfl, fun _ =>
                    ⟨⟨fun h => absurd h (by decide), fun ⟨a, b, c, ht', _⟩ => absurd ⟨a, b, c, ht'⟩ htr⟩,
                     ⟨fun h => absurd h (by decide), fun ⟨a, b, c, ht', _⟩ => absurd ⟨a, b, c, ht'⟩ htr⟩⟩⟩⟩⟩)
          · exact Or.inl (emit_clean_s3Hi_plainG hS hD hT hflags hLA hRA lf rf hLF_of hRF_of hraw3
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

theorem classify_cleanStripG (hS : CleanStrip C r) (hD : 3 ≤ intLen C r)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg) :
    (∃ q : V10ClassRecord, RealG C r q ∧ NodeSemanticsV10 C r q.cls.nodeId) ∨
      SingleIntervalRefutedStrict C r := by
  classical
  by_cases hex3 : ∃ m, m < intLen C r - 2 ∧ v10ColState C r (m + 1) = .st3
  · exact (classify_cleanStrip_caseBG hS hD hT hex3).imp_right fun href =>
      singleIntervalRefutedStrict_of_nonCh2A (h := href) fun h =>
        let ⟨m, hm, h3⟩ := hex3; h.2.2.1 m hm h3
  · exact classify_cleanStrip_caseAG hS hD hT fun m hm h3 => hex3 ⟨m, hm, h3⟩

theorem exists_nonM1_v10_recordG (hm : ¬ IsM1Edge C r) :
    (∃ q : V10ClassRecord, RealG C r q ∧ NodeSemanticsV10 C r q.cls.nodeId) ∨
      SingleIntervalRefutedStrict C r := by
  by_cases hT15 : ((1500 : ℤ) : ℝ) * ddeg ≤ intTEff C r
  · obtain ⟨hrec, hid⟩ := realize_bigCW_sink hT15
    refine Or.inl ⟨v10SinkRecord 363, ⟨hrec, Finset.empty_subset _, Finset.empty_subset _⟩, ?_⟩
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
          refine Or.inl ⟨v10SinkRecord 356, ⟨hrec, Finset.empty_subset _, Finset.empty_subset _⟩, ?_⟩
          unfold NodeSemanticsV10; rw [hid]
          refine ⟨by decide, ?_⟩
          have hm1 : (V10ExpectedMeta 356).isM1 = false := by decide
          have hsk : (V10ExpectedMeta 356).isSink = true := by decide
          simp only [hm1, Bool.false_eq_true, ite_false, hsk, ite_true, show (356 : ℕ) ≠ 363 by decide]
          exact ⟨hT12, fun _ => hLA, fun _ => hRA⟩
        · obtain ⟨hrec, hid⟩ := realize_s4_Ltri_sink hT12 hLA
          refine Or.inl ⟨v10SinkRecord 249, ⟨hrec, Finset.empty_subset _, Finset.empty_subset _⟩, ?_⟩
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
          refine Or.inl ⟨v10SinkRecord 250, ⟨hrec, Finset.empty_subset _, Finset.empty_subset _⟩, ?_⟩
          unfold NodeSemanticsV10; rw [hid]
          refine ⟨by decide, ?_⟩
          have hm1 : (V10ExpectedMeta 250).isM1 = false := by decide
          have hsk : (V10ExpectedMeta 250).isSink = true := by decide
          have hla : (V10ExpectedMeta 250).leftAnc = 0 := by decide
          simp only [hm1, Bool.false_eq_true, ite_false, hsk, ite_true,
            show (250 : ℕ) ≠ 363 by decide, hla]
          exact ⟨hT12, fun h => absurd h (by decide), fun _ => hRA⟩
        · exact (classify_doubleEndG hm hLA hRA hT15).imp_right fun href =>
            singleIntervalRefutedStrict_of_nonCh2A (h := href) fun ⟨hS, hD, _, _⟩ =>
              let h0 := cleanAt_of_cleanStrip hS (by omega : 0 + 2 ≤ intLen C r)
              hLA (leftAnchorOK_iff_first.mpr ⟨h0.2.2, le_of_eq h0.1⟩)
    · push Not at hT12
      rcases nonM1_lt_150_cases hm hT15 with ⟨hfam, _, _, _⟩ | hfam | ⟨tag, hfam, h0, hne, _, _⟩ | ⟨_, hge12, _, _⟩
      · cases hfam with
        | triD1 hlen htri =>
          obtain ⟨q, hq, hcid⟩ := realize_triD1G hlen htri
          have hns : (V10ExpectedMeta q.cls.nodeId).isSink = false := by
            by_contra hs
            have hW := ((v10_lift_flags ⟨q.cls.nodeId, hq.agrees.hid⟩).2 (Bool.eq_true_of_not_eq_false hs)).1
            dsimp only at hW
            have hge := hq.ok.hzone.intTEff_ge
            rw [hq.agrees.hW] at hge
            have h12 : ((1200 : ℤ) : ℝ) ≤ ((600 - (V10ExpectedMeta q.cls.nodeId).W_lo : ℤ) : ℝ) := by
              exact_mod_cast (by omega : (1200 : ℤ) ≤ 600 - (V10ExpectedMeta q.cls.nodeId).W_lo)
            nlinarith [ddeg_pos]
          exact Or.inl ⟨q, hq, nodeSem_of_realized_canon hq.toV10RealizedRecord hcid (by decide) hns
            (Or.inl ⟨rfl, .triD1 hlen htri⟩)⟩
      · cases hfam with
        | cleanStrip hlen hdeg4 htri =>
          have hD3 : 3 ≤ intLen C r := by have := intLen_ne_two C r; omega
          have hS : CleanStrip C r := ⟨intTEff_le_five_pi_div_six hT12,
            fun j hj1 hj2 => by
              have h4 := hdeg4 ⟨j - 1, by omega⟩
              simpa only [show j - 1 + 1 = j by omega] using h4,
            fun j hj => htri.tri hj⟩
          exact classify_cleanStripG hS hD3 hT12
      · cases tag with
        | triD1 | cleanStrip | doubleDefect | highDefect => simp [FamilyTag.baseW] at h0
        | m1Edge => exact absurd rfl hne
        | E5_5 => cases hfam with | E5_5 hlen _ _ _ _ => exact absurd hlen (intLen_ne_two C r)
        | E5_nt => cases hfam with | E5_nt hlen _ _ _ _ => exact absurd hlen (intLen_ne_two C r)
        | Ent_5 => cases hfam with | Ent_5 hlen _ _ _ _ => exact absurd hlen (intLen_ne_two C r)
        | A5 => exact (classify_endG .a5 hfam hT12).imp_right fun href =>
            singleIntervalRefutedStrict_of_nonCh2A (h := href) fun h =>
              not_cleanStrip_of_refuted_family hfam (Or.inl rfl) h.1
        | Ant => exact (classify_endG .ant hfam hT12).imp_right fun href =>
            singleIntervalRefutedStrict_of_nonCh2A (h := href) fun h =>
              not_cleanStrip_of_refuted_family hfam (Or.inr (Or.inl rfl)) h.1
        | m5e => exact (classify_endG .m5e hfam hT12).imp_right fun href =>
            singleIntervalRefutedStrict_of_nonCh2A (h := href) fun h =>
              not_cleanStrip_of_refuted_family hfam (Or.inr (Or.inr (Or.inl rfl))) h.1
        | mnte => exact (classify_endG .mnte hfam hT12).imp_right fun href =>
            singleIntervalRefutedStrict_of_nonCh2A (h := href) fun h =>
              not_cleanStrip_of_refuted_family hfam (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) h.1
        | m5i => exact (classify_m5iG hfam hT12).imp_right fun href =>
            singleIntervalRefutedStrict_of_nonCh2A (h := href) fun h =>
              not_cleanStrip_of_refuted_family hfam (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) h.1
        | mnti => exact (classify_mntiG hfam hT12).imp_right fun href =>
            singleIntervalRefutedStrict_of_nonCh2A (h := href) fun h =>
              not_cleanStrip_of_refuted_family hfam (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) h.1
      · exact absurd hge12 (not_le.mpr hT12)

theorem realize_hasMeta_sem_v2G {cid : ℕ} {W : ℤ} {flL flR : V10FlankMeta} {la ra : ℕ} {t0 tL : Bool}
    (hm : V10CanonHasMeta cid W flL flR la ra t0 tL)
    {sL sR : ℝ} {V U : Finset Plane}
    (hcert : V9Cert C r W flL.tag flR.tag sL sR V U)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hflags : IntervalFlags C r false t0 tL)
    (hdmin : (V10ExpectedMeta cid).dMin ≤ intLen C r)
    (hLA : la = 1 → LeftAnchorOK C r) (hRA : ra = 1 → RightAnchorOK C r)
    (hbody : V10CanonBodyV2 C r cid)
    (hV : V ⊆ apexUpper C r 0 := by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega)))
    (hU : U ⊆ apexUpper C r (intLen C r - 3) := by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega))) :
    ∃ q : V10ClassRecord, RealG C r q ∧ NodeSemanticsV10V2 C r q.cls.nodeId := by
  have hcap : intTEff C r < (((if la == 1 && ra == 1 then (1200 : ℤ) else (1500 : ℤ)) : ℤ) : ℝ) * ddeg := by
    split_ifs <;> (push_cast at hT ⊢; linarith [ddeg_pos])
  obtain ⟨q, hq, hcid⟩ := realize_of_hasMetaG hm hcert hcap hflags hdmin hLA hRA
  have hns : (V10ExpectedMeta q.cls.nodeId).isSink = false := by
    by_contra hs
    have hW := ((v10_lift_flags ⟨q.cls.nodeId, hq.agrees.hid⟩).2 (Bool.eq_true_of_not_eq_false hs)).1
    dsimp only at hW
    have hge := hq.ok.hzone.intTEff_ge
    rw [hq.agrees.hW] at hge
    have h12 : ((1200 : ℤ) : ℝ) ≤ ((600 - (V10ExpectedMeta q.cls.nodeId).W_lo : ℤ) : ℝ) := by
      exact_mod_cast (by omega : (1200 : ℤ) ≤ 600 - (V10ExpectedMeta q.cls.nodeId).W_lo)
    nlinarith [ddeg_pos]
  exact ⟨q, hq, nodeSemV2_of_realized_canon hq.toV10RealizedRecord hcid hm.1 hns hbody⟩

theorem realize_s3Hi_plain_v2G {cid : ℕ} {flL flR : V10FlankMeta}
    (hmeta : V10CanonHasMeta cid (-300) flL flR 1 1 true true)
    (hdmin : (V10ExpectedMeta cid).dMin = 3)
    (hcid_mem : cid ∈ ([352, 353, 354, 355, 357, 359, 361] : List ℕ))
    {sL sR : ℝ} {V U : Finset Plane}
    (hcert : V9Cert C r (-300) flL.tag flR.tag sL sR V U)
    (hD : 3 ≤ intLen C r) (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hflags : IntervalFlags C r false true true)
    (hLA : LeftAnchorOK C r) (hRA : RightAnchorOK C r)
    (hsem : S3HiSem C r cid)
    (hV : V ⊆ apexUpper C r 0 := by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega)))
    (hU : U ⊆ apexUpper C r (intLen C r - 3) := by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega))) :
    ∃ q : V10ClassRecord, RealG C r q ∧ NodeSemanticsV10V2 C r q.cls.nodeId :=
  realize_hasMeta_sem_v2G hmeta hcert hT hflags (by omega) (fun _ => hLA) (fun _ => hRA)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨hcid_mem, hsem⟩)))))))))))

theorem emit_clean_s3Hi_plain_v2G (hS : CleanStrip C r) (hD : 3 ≤ intLen C r)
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
    ∃ q : V10ClassRecord, RealG C r q ∧ NodeSemanticsV10V2 C r q.cls.nodeId := by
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
      exact realize_s3Hi_plain_v2G hm.2.2.2.2.2.2.1 hm.2.2.2.2.2.2.2 (by decide) hcert hD hT hflags hLA hRA
        (hsem 361 (by decide) (by decide) (by decide))
    | false =>
      have hcert := s3_hi_cert hfam (LFlankV9.free (hLF rfl)) (RFlankV9.none (intLen C r - 1))
        hcred (hL rfl) hRle hW
      exact realize_s3Hi_plain_v2G hm.2.2.2.2.2.1.1 hm.2.2.2.2.2.1.2 (by decide) hcert hD hT hflags hLA hRA
        (hsem 359 (by decide) (by decide) (by decide))
  | false =>
    cases rf with
    | true =>
      have hcert := s3_hi_cert hfam LFlankV9.none (RFlankV9.free (hRF rfl))
        hcred (Nat.zero_le _) (hR rfl) hW
      exact realize_s3Hi_plain_v2G hm.2.2.2.2.1.1 hm.2.2.2.2.1.2 (by decide) hcert hD hT hflags hLA hRA
        (hsem 357 (by decide) (by decide) (by decide))
    | false =>
      have hcert := s3_hi_cert hfam LFlankV9.none (RFlankV9.none (intLen C r - 1))
        hcred (Nat.zero_le _) hRle hW
      exact realize_s3Hi_plain_v2G hm.1.1 hm.1.2 (by decide) hcert hD hT hflags hLA hRA
        (hsem 352 (by decide) (by decide) (by decide))

theorem upgrade_nonM1_v10_record_v2G {q : V10ClassRecord}
    (h : RealG C r q ∧ NodeSemanticsV10 C r q.cls.nodeId) :
    (∃ q' : V10ClassRecord, RealG C r q' ∧ NodeSemanticsV10V2 C r q'.cls.nodeId) ∨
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
          (∃ q' : V10ClassRecord, RealG C r q' ∧ NodeSemanticsV10V2 C r q'.cls.nodeId) ∨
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
          exact Or.inl (emit_clean_s3Hi_plain_v2G hS hD hT hflags hLA hRA lf rf hLF hRF htot_cred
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
            exact Or.inl (emit_clean_s3Hi_plain_v2G hS hD hT hflags hLA hRA lf rf hLF hRF htot_cred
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
                  (if false then V10FlankMeta.plain else .none).tag sL sR V U ∧ V ⊆ apexUpper C r 0 ∧ U ⊆ apexUpper C r (intLen C r - 3) := by
              cases hlf : lf with
              | true =>
                obtain ⟨hL2, hLF'⟩ := hLF hlf
                exact ⟨_, _, _, _, ch2B_cert hfam (LFlankV9.free hLF')
                  (RFlankV9.none (intLen C r - 1)) hcol3 (by omega) hL2 (by omega), by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega)), by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega))⟩
              | false =>
                exact ⟨_, _, _, _, ch2B_cert hfam LFlankV9.none
                  (RFlankV9.none (intLen C r - 1)) hcol3 (by omega) (Nat.zero_le _) (by omega), by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega)), by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega))⟩
            obtain ⟨sL, sR, V, U, hcert', hV, hU⟩ := hcert_ex
            exact Or.inl (realize_hasMeta_sem_v2G hmeta' hcert' hT hflags (by omega)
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


/-- Two-pass M1 + non-M1 realization preserving `NodeSemanticsV10V2` on every interval and
`FlankGeomOK` on every non-`M1` interval. -/
theorem exists_v10_two_pass_sem_v2G
    (hbase : ∀ r, ¬ IsM1Edge C r →
      ∃ q : V10ClassRecord, RealG C r q ∧ NodeSemanticsV10V2 C r q.cls.nodeId) :
    ∃ recOf : Fin (numIntervals C) → V10ClassRecord,
      (∀ r, V10RealizedRecord C r (recOf r) ∧ NodeSemanticsV10V2 C r (recOf r).cls.nodeId) ∧
      (∀ r, ¬ IsM1Edge C r → FlankGeomOK C r (recOf r)) ∧
      (∀ r, IsM1Edge C r → ∃ b : M1Band, b.In (m1Delta C r) ∧ (recOf r).cls.nodeId = m1BandId b) ∧
      M1RawSupply C (fun r => (recOf r).cls) ∧
      (∀ r, IsM1Edge C r → M1RecordSupply C (cycPrev (numIntervals_pos C) r) r
        (recOf (cycPrev (numIntervals_pos C) r)).cls
        (recOf (cycNext (numIntervals_pos C) r)).cls (recOf r)) := by
  classical
  let base (r : Fin (numIntervals C)) : V10ClassRecord :=
    if hn : ¬ IsM1Edge C r then Classical.choose (hbase r hn)
    else m1ClassRecord .lo 0 0 false false
  have hbaseOK (r : Fin (numIntervals C)) (hn : ¬ IsM1Edge C r) :
      RealG C r (base r) ∧ NodeSemanticsV10V2 C r (base r).cls.nodeId := by
    simpa only [base, dite_eq_left hn] using Classical.choose_spec (hbase r hn)
  have hchoices (r : Fin (numIntervals C)) :
      ∃ q : V10ClassRecord, V10RealizedRecord C r q ∧ NodeSemanticsV10V2 C r q.cls.nodeId ∧
        (¬ IsM1Edge C r → q = base r) ∧
        (IsM1Edge C r → ∃ b : M1Band, b.In (m1Delta C r) ∧ q.cls.nodeId = m1BandId b) ∧
        (IsM1Edge C r → M1RecordSupply C (cycPrev (numIntervals_pos C) r) r
          (base (cycPrev (numIntervals_pos C) r)).cls
          (base (cycNext (numIntervals_pos C) r)).cls q) := by
    by_cases hm : IsM1Edge C r
    · obtain ⟨hnL, hnR⟩ := m1_neighbors_nonM1 hm
      have hl := (hbaseOK _ hnL).1.toV10RealizedRecord
      have hr := (hbaseOK _ hnR).1.toV10RealizedRecord
      obtain ⟨q, hq, hs, b, hbIn, hid⟩ := exists_m1_class_record (cycNext_cycPrev _ r) hm
        _ _ hl.ok hr.ok hl.reserves.2 hr.reserves.1
      exact ⟨q, hq, m1_record_nodeSemantics_v2 hm hq hid, fun hn => (hn hm).elim,
        fun _ => ⟨b, hbIn, hid⟩, fun _ => hs⟩
    · exact ⟨base r, (hbaseOK r hm).1.toV10RealizedRecord, (hbaseOK r hm).2, fun _ => rfl,
        fun hh => (hm hh).elim, fun hh => (hm hh).elim⟩
  choose recOf hc hsem he hband hs using hchoices
  have hs' (r : Fin (numIntervals C)) (hm : IsM1Edge C r) :
      M1RecordSupply C (cycPrev (numIntervals_pos C) r) r
        (recOf (cycPrev (numIntervals_pos C) r)).cls
        (recOf (cycNext (numIntervals_pos C) r)).cls (recOf r) := by
    obtain ⟨hnL, hnR⟩ := m1_neighbors_nonM1 hm
    rw [he _ hnL, he _ hnR]
    exact hs r hm
  exact ⟨recOf, fun r => ⟨hc r, hsem r⟩, fun r hn => by rw [he r hn]; exact (hbaseOK r hn).1.fl,
    hband, m1RawSupply_of_recordSupplies recOf hc hs', hs'⟩

/-- **Unconditional V2 `OuterAssignment` with geometric flank sets.**  Same as
`OuterClassify.exists_v10_outerAssignment_v2_unconditional`, with the extra conjunct that every
non-`M1` record has `UL ⊆ apexUpper C r 0` and `UR ⊆ apexUpper C r (intLen C r - 3)`. -/
theorem exists_v10_outerAssignment_v2_geom (C : OuterBoundary M.X)
    (W_node : ℕ → ℤ) (rightAnc leftAnc : ℕ → ℕ)
    (nodeGeom : ℕ → GeomBlockSpec) (isSink : ℕ → Bool)
    (ht : V10TablesAgree W_node rightAnc leftAnc nodeGeom isSink)
    (hRlt : ∀ n, rightAnc n < 4)
    (legalOut : ℕ → List BaseEdge) (hcomplete : V10LegalOutComplete legalOut) :
    (∃ r : Fin (numIntervals C), Ch2BRm2AgeLt2Close C r) ∨
    ∃ recOf : Fin (numIntervals C) → V10ClassRecord,
      (∀ r, V10RealizedRecord C r (recOf r) ∧ NodeSemanticsV10V2 C r (recOf r).cls.nodeId) ∧
      (∀ r, ¬ IsM1Edge C r → FlankGeomOK C r (recOf r)) ∧
      (∀ r, IsM1Edge C r → ∃ b : M1Band, b.In (m1Delta C r) ∧ (recOf r).cls.nodeId = m1BandId b) ∧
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
  classical
  by_cases href : ∃ r : Fin (numIntervals C),
      SingleIntervalRefutedStrict C r ∨ Ch2BRm2AgeLt2Close C r
  · obtain ⟨r, hbad | hcl⟩ := href
    · exact absurd hbad (OuterClassify.not_singleIntervalRefutedStrict C r)
    · exact Or.inl ⟨r, hcl⟩
  · obtain ⟨recOf, hcsem, hfl, hband, hM1, hs⟩ := exists_v10_two_pass_sem_v2G (C := C) fun r hm => by
      rcases exists_nonM1_v10_recordG (C := C) (r := r) hm with ⟨q, hq⟩ | hbad
      · rcases upgrade_nonM1_v10_record_v2G (C := C) (r := r) hq with hok | hcl
        · exact hok
        · exact absurd ⟨r, Or.inr hcl⟩ href
      · exact absurd ⟨r, Or.inl hbad⟩ href
    have hc : ∀ r, V10RealizedRecord C r (recOf r) := fun r => (hcsem r).1
    obtain ⟨A, hAI, hAem, hAr, hAl, hAW, hleg, hwin⟩ :=
      v10_assignment_of_classified_records recOf W_node rightAnc leftAnc nodeGeom isSink
        ht hRlt (fun r => (hc r).agrees) (fun r => (hc r).ok) (fun r => (hc r).bin) hM1
        (fun r hm => (hc r).isM1Edge hm) legalOut hcomplete
    refine Or.inr ⟨recOf, hcsem, hfl, hband, hM1, hs, A, hAI, hAem, hAr, hAl, hAW,
      fun r => by rw [hAI]; exact (hcsem r).2,
      fun r he =>
        let ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp (emSeqV9_one_overlap recOf (hAem ▸ he))
        ⟨x, Finset.mem_inter.mpr ⟨hx1, hx2⟩⟩,
      fun r he => emV9_two_reservation recOf hc hs r (hAem ▸ he),
      hleg, hwin⟩

/-! ## Assignment junction facts -/

/-- Junction facts of a V10 assignment used by the path-refutation dispatch. -/
structure AsgFacts (C : OuterBoundary M.X) (I em : Fin (numIntervals C) → ℕ) : Prop where
  sem : ∀ r, NodeSemanticsV10V2 C r (I r)
  em_le : ∀ r, em r ≤ 2
  em1 : ∀ r, em r = 1 →
    3 ≤ intLen C r ∧ ¬ IsM1Edge C r ∧ ¬ IsM1Edge C (cycNext (numIntervals_pos C) r) ∧
    TriJunction C r ∧ CleanAt C r (intLen C r - 2) ∧
    CleanAt C (cycNext (numIntervals_pos C) r) 0 ∧
    (∃ w, w ∈ apexUpper C r (intLen C r - 3) ∩
      apexUpper C (cycNext (numIntervals_pos C) r) 0) ∧
    FlankTagV9.mergeable (V10ExpectedMeta (I r)).flR.tag
      (V10ExpectedMeta (I (cycNext (numIntervals_pos C) r))).flL.tag = true
  em2 : ∀ r, em r = 2 →
    (IsM1Edge C (cycNext (numIntervals_pos C) r) ∧ ¬ IsM1Edge C r ∧
      m1Delta C (cycNext (numIntervals_pos C) r) ≤ Real.pi / 3 ∧
      ∃ sOpt : Option Plane,
        (∀ s, sOpt = some s → s ∈ apexUpper C r (intLen C r - 3) ∩
          cornerUpperL_gen C r (intLen C r - 3)) ∧
        (cornerUpperL_gen C r (intLen C r - 3) \
          (match sOpt with | none => ∅ | some s => {s})).card ≤ 1) ∨
    (IsM1Edge C r ∧ ¬ IsM1Edge C (cycNext (numIntervals_pos C) r) ∧
      m1Delta C r ≤ Real.pi / 3 ∧
      ∃ sOpt : Option Plane,
        (∀ s, sOpt = some s → s ∈ apexUpper C (cycNext (numIntervals_pos C) r) 0 ∩
          cornerUpperR_gen C r) ∧
        (cornerUpperR_gen C r \
          (match sOpt with | none => ∅ | some s => {s})).card ≤ 1)

theorem mergeable_cases {tR tL : FlankTagV9} (h : FlankTagV9.mergeable tR tL = true) :
    (tR = .plain ∨ ∃ ρ, tR = .oneTau ρ ∨ tR = .twoTau ρ) ∧
    (tL = .plain ∨ ∃ ρ, tL = .oneTau ρ ∨ tL = .twoTau ρ) := by
  cases tR <;> cases tL <;> simp_all [FlankTagV9.mergeable]

theorem rExt_of_flankV9 {t : FlankTagV9} {sl : ℝ} {U : Finset Plane}
    (ht : t = .plain ∨ ∃ ρ, t = .oneTau ρ ∨ t = .twoTau ρ) (h : RFlankOKV9 C r t sl U) :
    ∃ n A, RExtAt C r n A U := by
  rcases ht with rfl | ⟨ρ, rfl | rfl⟩
  · obtain ⟨n, A, hR, _⟩ := h; exact ⟨n, A, hR⟩
  · obtain ⟨n, A, inner, hR, _⟩ := h; exact ⟨n, A, hR⟩
  · obtain ⟨n, A, inner, hR, _⟩ := h; exact ⟨n, A, hR⟩

theorem lExt_of_flankV9 {t : FlankTagV9} {sl : ℝ} {V : Finset Plane}
    (ht : t = .plain ∨ ∃ ρ, t = .oneTau ρ ∨ t = .twoTau ρ) (h : LFlankOKV9 C r t sl V) :
    ∃ B, LExtAt C r B V := by
  rcases ht with rfl | ⟨ρ, rfl | rfl⟩
  · obtain ⟨B, hL, _⟩ := h; exact ⟨B, hL⟩
  · obtain ⟨B, inner, hL, _⟩ := h; exact ⟨B, hL⟩
  · obtain ⟨B, inner, hL, _⟩ := h; exact ⟨B, hL⟩

theorem m1Delta_le_of_band_cost {b : M1Band} {d : ℝ} (hb : b.In d) {t : FlankTagV9}
    (hc : FlankTagV9.m1Cost t (m1BandTag b) < 0) : d ≤ Real.pi / 3 := by
  rw [pi_div_three_eq_ddeg]
  cases b with
  | lo => simp only [M1Band.In] at hb; linarith [ddeg_pos]
  | loT6 => simp only [M1Band.In] at hb; linarith [ddeg_pos]
  | hi => simp only [M1Band.In] at hb; linarith [ddeg_pos]
  | h3 => simp only [M1Band.In] at hb; linarith [ddeg_pos]
  | s4 => exfalso; cases t <;> simp [FlankTagV9.m1Cost, m1BandTag, FlankTagV9.m1Zero] at hc
  | big => exfalso; cases t <;> simp [FlankTagV9.m1Cost, m1BandTag] at hc

/-- **Unconditional V2 `OuterAssignment` with junction facts.** -/
theorem exists_v10_assignment_facts (C : OuterBoundary M.X)
    (W_node : ℕ → ℤ) (rightAnc leftAnc : ℕ → ℕ)
    (nodeGeom : ℕ → GeomBlockSpec) (isSink : ℕ → Bool)
    (ht : V10TablesAgree W_node rightAnc leftAnc nodeGeom isSink)
    (hRlt : ∀ n, rightAnc n < 4)
    (legalOut : ℕ → List BaseEdge) (hcomplete : V10LegalOutComplete legalOut) :
    (∃ r : Fin (numIntervals C), Ch2BRm2AgeLt2Close C r) ∨
    ∃ A : OuterAssignment M C,
      A.rightAnc = rightAnc ∧ A.leftAnc = leftAnc ∧ A.W_node = W_node ∧
      AsgFacts C A.I A.emSeq ∧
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
  classical
  rcases exists_v10_outerAssignment_v2_geom C W_node rightAnc leftAnc nodeGeom isSink ht hRlt
    legalOut hcomplete with hbad | ⟨recOf, hcsem, hfl, hband, hM1, hs, A, hAI, hAem, hAr, hAl, hAW,
      hsemA, _, _, hleg, hwin⟩
  · exact Or.inl hbad
  refine Or.inr ⟨A, hAr, hAl, hAW, ⟨hsemA, ?_, ?_, ?_⟩, hleg, hwin⟩
  · intro r; rw [hAem]; exact emV9_le_two (recOf r).cls (recOf (cycNext (numIntervals_pos C) r)).cls
  · intro r he
    have hc : ∀ r, V10RealizedRecord C r (recOf r) := fun r => (hcsem r).1
    have he' : emV9 (recOf r).cls (recOf (cycNext (numIntervals_pos C) r)).cls = 1 := by
      rw [hAem] at he; exact he
    obtain ⟨hA, hB, hmg, hnd⟩ := emV9_one_overlap he'
    obtain ⟨hcR, hcL⟩ := mergeable_cases hmg
    obtain ⟨n, Aσ, hRE⟩ := rExt_of_flankV9 hcR (hc r).ok.hflR
    obtain ⟨B, hLE⟩ := lExt_of_flankV9 hcL (hc (cycNext (numIntervals_pos C) r)).ok.hflL
    have hlen : intLen C r = n + 3 := hRE.1
    have hJ := triJunction_of_ext hRE hLE
    have hnm : ¬ IsM1Edge C r := fun h => by have := h.1; omega
    have hnm' : ¬ IsM1Edge C (cycNext (numIntervals_pos C) r) := fun h =>
      h.2 (by have := hLE.1.2.2; rwa [intVert_zero] at this)
    obtain ⟨w, hw1, hw2⟩ := Finset.not_disjoint_iff.mp hnd
    refine ⟨by omega, hnm, hnm', hJ, by rw [show intLen C r - 2 = n + 1 by omega]; exact hRE.2.1,
      hLE.1, ⟨w, Finset.mem_inter.mpr ⟨(hfl r hnm).2 hw1, (hfl _ hnm').1 hw2⟩⟩, ?_⟩
    rw [hAI]; dsimp only
    rw [← (hc r).agrees.hflR, ← (hc (cycNext (numIntervals_pos C) r)).agrees.hflL]; exact hmg
  · intro r he
    have hc : ∀ r, V10RealizedRecord C r (recOf r) := fun r => (hcsem r).1
    have he' : emV9 (recOf r).cls (recOf (cycNext (numIntervals_pos C) r)).cls = 2 := by
      rw [hAem] at he; exact he
    by_cases hB : (recOf (cycNext (numIntervals_pos C) r)).cls.flL.isM1 = true
    · have hcost : FlankTagV9.m1Cost (recOf r).cls.flR
          (recOf (cycNext (numIntervals_pos C) r)).cls.flL < 0 ∧
          (recOf (cycNext (numIntervals_pos C) r)).cls.m1L = false := by
        by_contra hn
        simp only [emV9, ite_eq_left hB, ite_eq_right hn] at he'
        omega
      have hm := (hc _).flank_m1.1 hB
      have hp := hs _ hm
      rw [cycPrev_cycNext] at hp
      obtain ⟨sOpt, hs1, hs2⟩ := m1BrokenAt_ext_le_one (hp.brokenL hcost.2 hcost.1)
      have hnm : ¬ IsM1Edge C r := by
        have := (m1_neighbors_nonM1 hm).1; rwa [cycPrev_cycNext] at this
      obtain ⟨bnd, hbIn, hbid⟩ := hband _ hm
      have htag : (recOf (cycNext (numIntervals_pos C) r)).cls.flL = m1BandTag bnd := by
        rw [(hc _).agrees.hflL, hbid]
        exact ((m1ClassRecord_agrees bnd 0 0 false false).hflL).symm
      refine Or.inl ⟨hm, hnm, m1Delta_le_of_band_cost hbIn (htag ▸ hcost.1), sOpt, fun s h => ?_, hs2⟩
      have := hs1 s h
      exact Finset.mem_inter.mpr ⟨(hfl r hnm).2 (Finset.mem_inter.mp this).1,
        (Finset.mem_inter.mp this).2⟩
    · by_cases hA : (recOf r).cls.flR.isM1 = true
      · have hcost : FlankTagV9.m1Cost (recOf (cycNext (numIntervals_pos C) r)).cls.flL
            (recOf r).cls.flR < 0 ∧ (recOf r).cls.m1R = false := by
          by_contra hn
          simp only [emV9, ite_eq_right hB, ite_eq_left hA, ite_eq_right hn] at he'
          omega
        have hm := (hc _).flank_m1.2 hA
        have hp := hs _ hm
        obtain ⟨sOpt, hs1, hs2⟩ := m1BrokenAt_ext_le_one (hp.brokenR hcost.2 hcost.1)
        have hnm' : ¬ IsM1Edge C (cycNext (numIntervals_pos C) r) := (m1_neighbors_nonM1 hm).2
        obtain ⟨bnd, hbIn, hbid⟩ := hband _ hm
        have htag : (recOf r).cls.flR = m1BandTag bnd := by
          rw [(hc _).agrees.hflR, hbid]
          exact ((m1ClassRecord_agrees bnd 0 0 false false).hflR).symm
        refine Or.inr ⟨hm, hnm', m1Delta_le_of_band_cost hbIn (htag ▸ hcost.1), sOpt,
          fun s h => ?_, hs2⟩
        have := hs1 s h
        exact Finset.mem_inter.mpr ⟨(hfl _ hnm').1 (Finset.mem_inter.mp this).1,
          (Finset.mem_inter.mp this).2⟩
      · exfalso
        simp only [emV9, ite_eq_right hB, ite_eq_right hA] at he'
        split_ifs at he' <;> omega

end FlankGeom

end Erdos1066.Lower19_72.OuterClassifyGeom

