module

public import Erdos1066.Lower19_72_R31Core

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

theorem plain_mem {cid : ℕ} (h : cid ∈ ([352,357,359,361] : List ℕ)) : cid ∈ R30.S := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide

theorem totalThree (hS : CleanStrip C r) (hD : 3 ≤ intLen C r)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hno3 : ∀ m < intLen C r - 2, v10ColState C r (m + 1) ≠ .st3) 
    (htot_val : (v10RawState C r (intLen C r - 3)).total = 3) : Result C r := by
  classical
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
  change s.total = 3 at htot_val
  let lf : Bool := s.leftFree (intLen C r - 2)
  let rf : Bool := s.rightFree (intLen C r - 2)
  have hLF_of : lf = true → LFreeAt C r := fun h =>
    (v10RawState_leftFree_flank hS (intLen C r - 3) (by omega) h).2
  have hRF_of : rf = true → RFreeAt C r (intLen C r - 3) := fun h =>
    (v10RawState_rightFree_flank hS hD h).2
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
          have ha_eq := r31_jump_unique hS (by have := ht'.1; have := ht'.2.1; have := ht'.2.2.1; omega)
            (by omega) ht'.2.2.2.1 ht'.2.2.2.2.1 ht10 ht11
          ⟨ha_eq ▸ ha, hst⟩,
         fun h => ⟨k₁, k₂, k₃, htr_w, h.1, h.2⟩⟩
      have hR1_iff :
          (∃ a b c, V10S3Pipe2Triple C r a b c ∧ 5 ≤ intLen C r ∧ c = intLen C r - 5 ∧
            v10ColState C r (intLen C r - 2) = .st2) ↔
          (5 ≤ intLen C r ∧ k₃ = intLen C r - 5 ∧ v10ColState C r (intLen C r - 2) = .st2) :=
        ⟨fun ⟨_, _, c, ht', h5, hc, hst⟩ =>
          have hc_eq := r31_jump_unique hS ht'.2.2.1 hk3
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
          exact realize3 hm.2.2.2.1.1 hm.2.2.2.1.2 (by decide)
            (by simpa [V10FlankMeta.tag] using hcert) hD hT hflags hLA hRA
            (selectA (by decide) ⟨hT, hLA, hRA, hS, hD, hno3, lf, rf,
              by simp [hff.1], by simp [hff.2], fun _ => hff, hLF_of, hRF_of,
              fun _ => hL1t, fun _ => ⟨hD5, hR1t⟩,
              ⟨htot_val, rfl, rfl, fun _ =>
                ⟨⟨fun _ => hL1_iff.mpr ⟨hk1_eq, hst1⟩, fun _ => Or.inr rfl⟩,
                 ⟨fun _ => hR1_iff.mpr ⟨hD5, hk3_eq, hstR⟩, fun _ => Or.inr rfl⟩⟩⟩⟩)
        · obtain ⟨sL, hcert⟩ := s3_hi_L1tau_half_cert hS hD hL1t hfp2 hfp3
            (by omega) h23 (by omega)
          exact realize3 hm.2.1.1 hm.2.1.2 (by decide)
            (by simpa [V10FlankMeta.tag] using hcert) hD hT hflags hLA hRA
            (selectA (by decide) ⟨hT, hLA, hRA, hS, hD, hno3, lf, rf,
              by simp [hff.1], by simp [hff.2], fun _ => hff, hLF_of, hRF_of,
              fun _ => hL1t, fun h => absurd h (by decide),
              ⟨htot_val, rfl, rfl, fun _ =>
                ⟨⟨fun _ => hL1_iff.mpr ⟨hk1_eq, hst1⟩, fun _ => Or.inl rfl⟩,
                 ⟨fun h => absurd h (by decide), fun h => absurd (hR1_iff.mp h) hR1⟩⟩⟩⟩)
      · by_cases hR1 : 5 ≤ intLen C r ∧ k₃ = intLen C r - 5 ∧
            v10ColState C r (intLen C r - 2) = .st2
        · obtain ⟨hD5, hk3_eq, hstR⟩ := hR1
          have hR1t := (hk3_eq ▸ hp3).r1TauAt hS hD5 hstR
          obtain ⟨sR, hcert⟩ := s3_hi_R1tau_half_cert hS hD5 hfp1 hfp2 hR1t
            h12 (by omega)
          exact realize3 hm.2.2.1.1 hm.2.2.1.2 (by decide)
            (by simpa [V10FlankMeta.tag] using hcert) hD hT hflags hLA hRA
            (selectA (by decide) ⟨hT, hLA, hRA, hS, hD, hno3, lf, rf,
              by simp [hff.1], by simp [hff.2], fun _ => hff, hLF_of, hRF_of,
              fun h => absurd h (by decide), fun _ => ⟨hD5, hR1t⟩,
              ⟨htot_val, rfl, rfl, fun _ =>
                ⟨⟨fun h => absurd h (by decide), fun h => absurd (hL1_iff.mp h) hL1⟩,
                 ⟨fun _ => hR1_iff.mpr ⟨hD5, hk3_eq, hstR⟩, fun _ => Or.inl rfl⟩⟩⟩⟩)
        · exact realize3 hm.1.1 hm.1.2 (by decide)
            (V9Cert.of_intTEff_ge 900 (by norm_num) hT9) hD hT hflags hLA hRA
            (selectA (by decide) ⟨hT, hLA, hRA, hS, hD, hno3, lf, rf,
              by simp [hff.1], by simp [hff.2], fun _ => hff, hLF_of, hRF_of,
              fun h => absurd h (by decide), fun h => absurd h (by decide),
              ⟨htot_val, rfl, rfl, fun _ =>
                ⟨⟨fun h => absurd h (by decide), fun h => absurd (hL1_iff.mp h) hL1⟩,
                 ⟨fun h => absurd h (by decide), fun h => absurd (hR1_iff.mp h) hR1⟩⟩⟩⟩)
    · exact realize3 hm.1.1 hm.1.2 (by decide)
        (V9Cert.of_intTEff_ge 900 (by norm_num) hT9) hD hT hflags hLA hRA
        (selectA (by decide) ⟨hT, hLA, hRA, hS, hD, hno3, lf, rf,
          by simp [hff.1], by simp [hff.2], fun _ => hff, hLF_of, hRF_of,
          fun h => absurd h (by decide), fun h => absurd h (by decide),
          ⟨htot_val, rfl, rfl, fun _ =>
            ⟨⟨fun h => absurd h (by decide), fun ⟨a, b, c, ht', _⟩ => absurd ⟨a, b, c, ht'⟩ htr⟩,
             ⟨fun h => absurd h (by decide), fun ⟨a, b, c, ht', _⟩ => absurd ⟨a, b, c, ht'⟩ htr⟩⟩⟩⟩)
  · exact emit3 hS hD hT hflags hLA hRA lf rf hLF_of hRF_of hraw3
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
        selectA (plain_mem hmem) ⟨hT, hLA, hRA, hS, hD, hno3, lf, rf, hlf_c, hrf_c,
          fun h => (hnotff h).elim, hLF_of, hRF_of,
          fun h => (hnotff (by omega)).elim, fun h => (hnotff (by omega)).elim,
          ⟨htot_val, rfl, rfl, fun h => (hnotff h).elim⟩⟩)

end R31
