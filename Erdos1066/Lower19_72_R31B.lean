module

public import Erdos1066.Lower19_72_R31BEmit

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
theorem anchored (hS : CleanStrip C r) (hD : 3 ≤ intLen C r)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hex3 : ∃ m, m < intLen C r - 2 ∧ v10ColState C r (m + 1) = .st3) :
    Result C r := by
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
    have hanc : m_anc = bAnc C r := by
      unfold bAnc bReanc bPrev bLag bM1
      rw [dite_eq_left hex3]
    have hdis : r_disj = bDisj C r := by
      unfold bDisj bReanc bPrev bLag bM1
      rw [dite_eq_left hex3]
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
      let rf : Bool := decide (m_anc + 2 ≤ intLen C r - 3) && decide (v10ColState C r (intLen C r - 2) = .st2) &&
        !decide (v10ColState C r (intLen C r - 3) = .st3)
      have hLF : lf = true → 2 ≤ m_anc ∧ LFreeAt C r := fun h => by
        simp only [lf, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
        exact ⟨h.1, lFreeAt_of_st2 hS (by omega) (v10RawState_leftBusy_initial hS n (by omega) h.2)⟩
      have hRF : rf = true → m_anc + 2 ≤ intLen C r - 3 ∧ RFreeAt C r (intLen C r - 3) := fun h => by
        simp only [rf, Bool.and_eq_true, decide_eq_true_eq] at h
        exact ⟨h.1.1, rFreeAt_of_st2 hS (by omega)
          (by simpa only [show intLen C r - 3 + 1 = intLen C r - 2 by omega] using h.1.2)⟩
      have hstar : BStarFlanks C r lf rf := by
        refine Or.inl ?_
        rw [← hanc, ← hdis, show m_anc - 2 = n by omega]
        exact ⟨hdisj, rfl, rfl⟩
      by_cases hff : lf = false ∧ rf = false
      · exact emitFF hS hD hT hflags hLA hRA hm_anc_lt hcol3_anc hex3 hanc (by simpa only [hff.1, hff.2] using hstar) hT9
      · exact emit3 hS hD hT hflags hLA hRA lf rf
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
            selectB hex3 hanc hstar (plain_mem hmem) ⟨hT, hLA, hRA, hS, hD, hm_anc_lt, hcol3_anc, hlf_c, hrf_c,
              fun h => (hnotff h).elim, hLF, hRF,
              fun h => (hnotff (by omega)).elim, fun h => (hnotff (by omega)).elim⟩)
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
        have hstar : BStarFlanks C r lf rf := by
          refine Or.inr (Or.inl ?_)
          unfold BPost
          rw [← hanc, ← hdis]
          exact ⟨by omega, sz, ctxP, ⟨hsz1, hszEq, hτP, hUP, ht1P⟩, rfl, rfl⟩
        by_cases hff : lf = false ∧ rf = false
        · exact emitFF hS hD hT hflags hLA hRA hm_anc_lt hcol3_anc hex3 hanc (by simpa only [hff.1, hff.2] using hstar) hT9
        · have hlenP := IntCreditV9.length_pos hcredP (by positivity)
          exact emit3 hS hD hT hflags hLA hRA lf rf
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
              selectB hex3 hanc hstar (plain_mem hmem) ⟨hT, hLA, hRA, hS, hD, hm_anc_lt, hcol3_anc, hlf_c, hrf_c,
                fun h => (hnotff h).elim, hLF, hRF,
                fun h => (hnotff (by omega)).elim, fun h => (hnotff (by omega)).elim⟩)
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
          have hstar : BStarFlanks C r lf rf := by
            refine Or.inr (Or.inr ?_)
            unfold BPost
            rw [← hanc, ← hdis]
            exact ⟨by omega, hpost, ht3, rfl, rfl⟩
          by_cases hff : lf = false ∧ rf = false
          · exact emitFF hS hD hT hflags hLA hRA hm_anc_lt hcol3_anc hex3 hanc (by simpa only [hff.1, hff.2] using hstar) hT9
          · have hlen3 := IntCreditV9.length_pos hraw3 (by positivity)
            exact emit3 hS hD hT hflags hLA hRA lf rf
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
                selectB hex3 hanc hstar (plain_mem hmem) ⟨hT, hLA, hRA, hS, hD, hm_anc_lt, hcol3_anc, hlf_c, hrf_c,
                  fun h => (hnotff h).elim, hLF, hRF,
                  fun h => (hnotff (by omega)).elim, fun h => (hnotff (by omega)).elim⟩)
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
          obtain ⟨rf', cid, hcid, hmatch, hRF'⟩ :=
            ch2New hS hDm hT hcol3_1 hm1_spec.2 hm1_first hch2b hRF
          exact emitCh2 hS hDm hT hflags hLA hRA hcol3_1 hm1_first hcid hmatch hLF hRF'

end R31
