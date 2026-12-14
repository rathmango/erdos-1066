module

public import Erdos1066.Lower19_72_R31A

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

theorem ch2New {lf rf : Bool} {Lm Rm : ℕ}
    (hS : CleanStrip C r) (hDm : intLen C r = Lm + Rm + 3)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hcol3 : Col3At C r Lm) (hst : v10ColState C r (Lm + 1) = .st3)
    (hfirst : ∀ m < Lm, v10ColState C r (m + 1) ≠ .st3)
    (hch2b : Ch2BMatches C r lf rf Lm Rm)
    (hRF : rf = true → 2 ≤ Rm ∧ RFreeAt C r (intLen C r - 3)) :
    ∃ rf' cid, ch2BCanon lf rf' Lm Rm = some cid ∧ Ch2BMatchesV2 C r lf rf' Lm Rm ∧
      (rf' = true → 2 ≤ Rm ∧ RFreeAt C r (intLen C r - 3)) := by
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
      exact (OuterClassify.not_ch2BRm2AgeLt2Close C r
        (.mk lf Lm hS (by omega) hT hcol3 hfirst hch2b hst2 hage hcid')).elim
    | some cid' => exact ⟨false, cid', hcid', hch2b_v2, fun h => by cases h⟩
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
    cases hcid : ch2BCanon lf rf Lm Rm with
    | some cid => exact ⟨rf, cid, hcid, hch2b_v2, hRF⟩
    | none =>
      exact (OuterClassify.not_singleIntervalRefutedStrict C r
        ⟨.ch2B lf rf Lm Rm hS hDm hT hcol3 hfirst hch2b hcid,
          fun _ _ hno _ => (hno Lm (by omega) hst).elim⟩).elim

theorem emitCh2 {lf rf : Bool} {Lm Rm cid : ℕ}
    (hS : CleanStrip C r) (hDm : intLen C r = Lm + Rm + 3)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hflags : IntervalFlags C r false true true)
    (hLA : LeftAnchorOK C r) (hRA : RightAnchorOK C r)
    (hcol3_1 : Col3At C r Lm)
    (hm1_first : ∀ m < Lm, v10ColState C r (m + 1) ≠ .st3)
    (hcid : ch2BCanon lf rf Lm Rm = some cid)
    (hch2b : Ch2BMatchesV2 C r lf rf Lm Rm)
    (hLF : lf = true → 2 ≤ Lm ∧ LFreeAt C r)
    (hRF : rf = true → 2 ≤ Rm ∧ RFreeAt C r (intLen C r - 3)) : Result C r := by
  have hfam := cleanStrip_family hS (by omega)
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
          hcol3_1 (by omega) hL2 (by omega), Finset.Subset.refl _, Finset.Subset.refl _⟩
      | false =>
        exact ⟨_, _, _, _, ch2B_cert hfam (LFlankV9.free hLF')
          (RFlankV9.none (intLen C r - 1)) hcol3_1 (by omega) hL2 (by omega), Finset.Subset.refl _, Finset.empty_subset _⟩
    | false =>
      cases hrf : rf with
      | true =>
        obtain ⟨hR2, hRF'⟩ := hRF hrf
        exact ⟨_, _, _, _, ch2B_cert hfam LFlankV9.none (RFlankV9.free hRF')
          hcol3_1 (by omega) (Nat.zero_le _) (by omega), Finset.empty_subset _, Finset.Subset.refl _⟩
      | false =>
        exact ⟨_, _, _, _, ch2B_cert hfam LFlankV9.none
          (RFlankV9.none (intLen C r - 1)) hcol3_1 (by omega) (Nat.zero_le _) (by omega), Finset.empty_subset _, Finset.empty_subset _⟩
  obtain ⟨sL, sR, V, U, hcert, hV, hU⟩ := hcert_ex
  exact realizeFull hmeta hcert hT hflags (by omega) (fun _ => hLA) (fun _ => hRA)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨lf, rf, Lm, Rm, hcid, hS, hDm, hT,
      hcol3_1, hm1_first, hch2b, hLF, hRF⟩)))))
    (fun hs => ((v10Lookup_spec (P := fun i => i ∉ R30.S) (Q := fun _ _ => True)
      hcid (by cases lf <;> cases rf <;> decide)).1 hs).elim) hV hU

theorem emitFF (hS : CleanStrip C r) (hD : 3 ≤ intLen C r)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hflags : IntervalFlags C r false true true)
    (hLA : LeftAnchorOK C r) (hRA : RightAnchorOK C r)
    {m_anc : ℕ} (hm_lt : m_anc < intLen C r - 2) (hcol3 : Col3At C r m_anc)
    (hex : ∃ m, m < intLen C r - 2 ∧ v10ColState C r (m + 1) = .st3)
    (ha : m_anc = bAnc C r) (hf : BStarFlanks C r false false)
    (hT9 : ((900 : ℤ) : ℝ) * ddeg ≤ intTEff C r) :
    Result C r := by
  classical
  have hm := s3HiCanon_meta
  have hfam := cleanStrip_family hS (by omega)
  have hc3 : IntCreditV9 C r m_anc 2 (600 * ddeg) := IntCreditV9.col3 hcol3 (by omega)
  by_cases hL1 : 4 ≤ m_anc ∧ L1TauAt C r
  · by_cases hR1 : m_anc + 2 ≤ intLen C r - 5 ∧ R1TauAt C r (intLen C r - 5)
    · have hcert := s3_hi_LR1tau_cert hfam hL1.2 hR1.2 hc3 hL1.1 hR1.1
        (by simp only [FamilyTag.baseW]; push_cast; linarith [ddeg_pos])
      exact realize3 hm.2.2.2.1.1 hm.2.2.2.1.2 (by decide)
        (by simpa [V10FlankMeta.tag] using hcert) hD hT hflags hLA hRA
        (selectB hex ha hf (by decide) ⟨hT, hLA, hRA, hS, hD, hm_lt, hcol3,
          by decide, by decide,
          fun _ => ⟨rfl, rfl, ⟨fun _ => hL1, fun _ => Or.inr rfl⟩, ⟨fun _ => hR1, fun _ => Or.inr rfl⟩⟩,
          fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun _ => hL1, fun _ => hR1⟩)
    · have hcert := s3_hi_L1tau_cert hfam hL1.2 (RFlankV9.none (intLen C r - 1)) hc3 hL1.1
        (by omega) (by simp only [FamilyTag.baseW]; push_cast; linarith [ddeg_pos])
      exact realize3 hm.2.1.1 hm.2.1.2 (by decide)
        (by simpa [V10FlankMeta.tag] using hcert) hD hT hflags hLA hRA
        (selectB hex ha hf (by decide) ⟨hT, hLA, hRA, hS, hD, hm_lt, hcol3,
          by decide, by decide,
          fun _ => ⟨rfl, rfl, ⟨fun _ => hL1, fun _ => Or.inl rfl⟩,
            ⟨fun h => absurd h (by decide), fun h => absurd h hR1⟩⟩,
          fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun _ => hL1, fun h => absurd h (by decide)⟩)
  · by_cases hR1 : m_anc + 2 ≤ intLen C r - 5 ∧ R1TauAt C r (intLen C r - 5)
    · have hcert := s3_hi_R1tau_cert hfam LFlankV9.none hR1.2 hc3 (Nat.zero_le _) hR1.1
        (by simp only [FamilyTag.baseW]; push_cast; linarith [ddeg_pos])
      exact realize3 hm.2.2.1.1 hm.2.2.1.2 (by decide)
        (by simpa [V10FlankMeta.tag] using hcert) hD hT hflags hLA hRA
        (selectB hex ha hf (by decide) ⟨hT, hLA, hRA, hS, hD, hm_lt, hcol3,
          by decide, by decide,
          fun _ => ⟨rfl, rfl, ⟨fun h => absurd h (by decide), fun h => absurd h hL1⟩,
            ⟨fun _ => hR1, fun _ => Or.inl rfl⟩⟩,
          fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun h => absurd h (by decide), fun _ => hR1⟩)
    · exact realize3 hm.1.1 hm.1.2 (by decide)
        (V9Cert.of_intTEff_ge 900 (by norm_num) hT9) hD hT hflags hLA hRA
        (selectB hex ha hf (by decide) ⟨hT, hLA, hRA, hS, hD, hm_lt, hcol3,
          by decide, by decide,
          fun _ => ⟨rfl, rfl, ⟨fun h => absurd h (by decide), fun h => absurd h hL1⟩,
            ⟨fun h => absurd h (by decide), fun h => absurd h hR1⟩⟩,
          fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun h => absurd h (by decide), fun h => absurd h (by decide)⟩)


end R31
