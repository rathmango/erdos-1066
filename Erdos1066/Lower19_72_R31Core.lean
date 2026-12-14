module

public import Erdos1066.Lower19_72_R30A
public import Erdos1066.Lower19_72_R31Bridge
public import Erdos1066.Lower19_72_OuterRuleSound_Ch2B

@[expose] public section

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
open Erdos1066.Lower19_72.OuterClassifyGeom

open Erdos1066.Lower19_72
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
open G3b OuterRuleSound
namespace R31
variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X} {r : Fin (numIntervals C)}

def Result (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : Prop :=
  ∃ q : V10ClassRecord, RealG C r q ∧ FullSem C r q.cls.nodeId

theorem label {cid : ℕ} (hm : cid ∈ R30.S) {lf rf : Bool}
    {P Q : Prop} [Decidable P] [Decidable Q]
    (hl : (cid = 359 ∨ cid = 361) ↔ lf = true)
    (hr : (cid = 357 ∨ cid = 361) ↔ rf = true)
    (ht : (cid = 352 ∨ cid = 353 ∨ cid = 354 ∨ cid = 355) →
      ((cid = 353 ∨ cid = 355) ↔ P) ∧ ((cid = 354 ∨ cid = 355) ↔ Q)) :
    cid = s3Cid lf rf (decide P) (decide Q) := by
  have h : ∀ l r x y : Bool,
      ((cid = 359 ∨ cid = 361) ↔ l = true) →
      ((cid = 357 ∨ cid = 361) ↔ r = true) →
      ((cid = 352 ∨ cid = 353 ∨ cid = 354 ∨ cid = 355) →
        ((cid = 353 ∨ cid = 355) ↔ x = true) ∧ ((cid = 354 ∨ cid = 355) ↔ y = true)) →
      cid = s3Cid l r x y := by
    simp only [R30.S, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  exact h _ _ _ _ hl hr (by simpa only [decide_eq_true_eq] using ht)

theorem selectA {cid : ℕ} (hm : cid ∈ R30.S)
    (h : 
  intTEff C r < ((1200 : ℤ) : ℝ) * ddeg ∧
  LeftAnchorOK C r ∧ RightAnchorOK C r ∧
  -- Branch 1A: Clean strip, no `.st3`
  (CleanStrip C r ∧ 3 ≤ intLen C r ∧ (∀ m < intLen C r - 2, v10ColState C r (m + 1) ≠ .st3) ∧
    ∃ lf rf : Bool,
      ((cid = 359 ∨ cid = 361) ↔ lf = true) ∧
      ((cid = 357 ∨ cid = 361) ↔ rf = true) ∧
      ((cid = 352 ∨ cid = 353 ∨ cid = 354 ∨ cid = 355) → lf = false ∧ rf = false) ∧
      (lf = true → LFreeAt C r) ∧
      (rf = true → RFreeAt C r (intLen C r - 3)) ∧
      ((cid = 353 ∨ cid = 355) → L1TauAt C r) ∧
      ((cid = 354 ∨ cid = 355) → 5 ≤ intLen C r ∧ R1TauAt C r (intLen C r - 5)) ∧
      ((v10RawState C r (intLen C r - 3)).total = 3 ∧
        lf = (v10RawState C r (intLen C r - 3)).leftFree (intLen C r - 2) ∧
        rf = (v10RawState C r (intLen C r - 3)).rightFree (intLen C r - 2) ∧
        ((cid = 352 ∨ cid = 353 ∨ cid = 354 ∨ cid = 355) →
          ((cid = 353 ∨ cid = 355) ↔
            ∃ k₁ k₂ k₃, V10S3Pipe2Triple C r k₁ k₂ k₃ ∧ k₁ = 1 ∧ v10ColState C r 1 = .st2) ∧
          ((cid = 354 ∨ cid = 355) ↔
            ∃ k₁ k₂ k₃, V10S3Pipe2Triple C r k₁ k₂ k₃ ∧ 5 ≤ intLen C r ∧
              k₃ = intLen C r - 5 ∧ v10ColState C r (intLen C r - 2) = .st2))) )) :
    CornerSem C r cid ∧ S3Canon C r cid := by
  classical
  obtain ⟨ht, hla, hra, hs, hd, hn, lf, rf, hl, hr, hf, hlf, hrf, hlt, hrt, ht3, el, er, he⟩ := h
  refine ⟨⟨ht, hla, hra, Or.inl ⟨hs, hd, hn, lf, rf, hl, hr, hf, hlf, hrf, hlt, hrt,
    Or.inl ⟨ht3, el, er, he⟩⟩⟩, fun _ => ⟨fun _ _ => ?_, ?_⟩⟩
  · unfold cid1A
    dsimp only
    rw [← el, ← er]
    exact label hm hl hr he
  · rintro ⟨m, hlm, h3⟩
    exact (hn m hlm h3).elim

theorem selectB {cid m_anc : ℕ} {lf rf : Bool}
    (hex : ∃ m, m < intLen C r - 2 ∧ v10ColState C r (m + 1) = .st3)
    (ha : m_anc = bAnc C r) (hf : BStarFlanks C r lf rf) (hm : cid ∈ R30.S)
    (h :
  intTEff C r < ((1200 : ℤ) : ℝ) * ddeg ∧
  LeftAnchorOK C r ∧ RightAnchorOK C r ∧
    CleanStrip C r ∧ 3 ≤ intLen C r ∧ m_anc < intLen C r - 2 ∧ Col3At C r m_anc ∧
      ((cid = 359 ∨ cid = 361) ↔ lf = true) ∧
      ((cid = 357 ∨ cid = 361) ↔ rf = true) ∧
      ((cid = 352 ∨ cid = 353 ∨ cid = 354 ∨ cid = 355) →
        lf = false ∧ rf = false ∧
        ((cid = 353 ∨ cid = 355) ↔ 4 ≤ m_anc ∧ L1TauAt C r) ∧
        ((cid = 354 ∨ cid = 355) ↔ m_anc + 2 ≤ intLen C r - 5 ∧ R1TauAt C r (intLen C r - 5))) ∧
      (lf = true → 2 ≤ m_anc ∧ LFreeAt C r) ∧
      (rf = true → m_anc + 2 ≤ intLen C r - 3 ∧ RFreeAt C r (intLen C r - 3)) ∧
      ((cid = 353 ∨ cid = 355) → 4 ≤ m_anc ∧ L1TauAt C r) ∧
      ((cid = 354 ∨ cid = 355) → m_anc + 2 ≤ intLen C r - 5 ∧ R1TauAt C r (intLen C r - 5))) :
    CornerSem C r cid ∧ S3Canon C r cid := by
  classical
  obtain ⟨ht, hla, hra, hs, hd, hm', hc, hl, hr, htau, rest⟩ := h
  refine ⟨⟨ht, hla, hra, Or.inr (Or.inl ⟨hs, hd, m_anc, lf, rf, hm', hc, hl, hr, htau, rest⟩)⟩,
    fun _ => ⟨?_, fun _ => ⟨lf, rf, hf, ?_⟩⟩⟩
  · obtain ⟨m, hlt, h3⟩ := hex
    exact fun hn => (hn m hlt h3).elim
  · subst m_anc
    exact label hm hl hr (fun h => (htau h).2.2)

theorem realizeFull {cid : ℕ} {W : ℤ} {flL flR : V10FlankMeta} {la ra : ℕ} {t0 tL : Bool}
    (hm : V10CanonHasMeta cid W flL flR la ra t0 tL)
    {sL sR : ℝ} {V U : Finset Plane}
    (hcert : V9Cert C r W flL.tag flR.tag sL sR V U)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hflags : IntervalFlags C r false t0 tL)
    (hdmin : (V10ExpectedMeta cid).dMin ≤ intLen C r)
    (hLA : la = 1 → LeftAnchorOK C r) (hRA : ra = 1 → RightAnchorOK C r)
    (hbody : BodyB C r cid)
    (hsel : cid ∈ R30.S → CornerSem C r cid ∧ S3Canon C r cid)
    (hV : V ⊆ apexUpper C r 0 := by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega)))
    (hU : U ⊆ apexUpper C r (intLen C r - 3) := by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega))) :
    Result C r := by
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
  refine ⟨q, hq, semB_of_realized hq.toV10RealizedRecord hcid hm.1 hns hbody, ?_⟩
  intro _
  rw [hcid]
  exact hsel

theorem realize3 {cid : ℕ} {flL flR : V10FlankMeta}
    (hmeta : V10CanonHasMeta cid (-300) flL flR 1 1 true true)
    (hdmin : (V10ExpectedMeta cid).dMin = 3)
    (hcid_mem : cid ∈ ([352, 353, 354, 355, 357, 359, 361] : List ℕ))
    {sL sR : ℝ} {V U : Finset Plane}
    (hcert : V9Cert C r (-300) flL.tag flR.tag sL sR V U)
    (hD : 3 ≤ intLen C r) (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hflags : IntervalFlags C r false true true)
    (hLA : LeftAnchorOK C r) (hRA : RightAnchorOK C r)
    (hsem : CornerSem C r cid ∧ S3Canon C r cid)
    (hV : V ⊆ apexUpper C r 0 := by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega)))
    (hU : U ⊆ apexUpper C r (intLen C r - 3) := by first | exact Finset.empty_subset _ | exact Finset.Subset.refl _ | exact Finset.erase_subset _ _ | assumption | exact subset_of_eq (by congr 1; omega) | exact (Finset.erase_subset _ _).trans (subset_of_eq (by congr 1; omega))) :
    Result C r :=
  realizeFull hmeta hcert hT hflags (by omega) (fun _ => hLA) (fun _ => hRA)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨hcid_mem, hsem.1⟩))))))))))) (fun _ => hsem) hV hU

theorem emit3 (hS : CleanStrip C r) (hD : 3 ≤ intLen C r)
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
      CornerSem C r cid ∧ S3Canon C r cid) :
    Result C r := by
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
      exact realize3 hm.2.2.2.2.2.2.1 hm.2.2.2.2.2.2.2 (by decide) hcert hD hT hflags hLA hRA
        (hsem 361 (by decide) (by decide) (by decide))
    | false =>
      have hcert := s3_hi_cert hfam (LFlankV9.free (hLF rfl)) (RFlankV9.none (intLen C r - 1))
        hcred (hL rfl) hRle hW
      exact realize3 hm.2.2.2.2.2.1.1 hm.2.2.2.2.2.1.2 (by decide) hcert hD hT hflags hLA hRA
        (hsem 359 (by decide) (by decide) (by decide))
  | false =>
    cases rf with
    | true =>
      have hcert := s3_hi_cert hfam LFlankV9.none (RFlankV9.free (hRF rfl))
        hcred (Nat.zero_le _) (hR rfl) hW
      exact realize3 hm.2.2.2.2.1.1 hm.2.2.2.2.1.2 (by decide) hcert hD hT hflags hLA hRA
        (hsem 357 (by decide) (by decide) (by decide))
    | false =>
      have hcert := s3_hi_cert hfam LFlankV9.none (RFlankV9.none (intLen C r - 1))
        hcred (Nat.zero_le _) hRle hW
      exact realize3 hm.1.1 hm.1.2 (by decide) hcert hD hT hflags hLA hRA
        (hsem 352 (by decide) (by decide) (by decide))


end R31
