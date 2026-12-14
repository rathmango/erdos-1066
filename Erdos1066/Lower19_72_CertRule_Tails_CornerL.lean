module

public import Erdos1066.Lower19_72_CertRule_Tails_CornerL_Chk0
public import Erdos1066.Lower19_72_CertRule_Tails_CornerL_Chk1
public import Erdos1066.Lower19_72_CertRule_Tails_CornerL_Chk2
public import Erdos1066.Lower19_72_CertRule_Tails_CornerL_Chk3

@[expose] public section

/-!
# Pure-Kernel Shared Left `cap = 0` Corner Sub-Strip Certificate (`CornerL`)
-/

namespace Erdos1066.Lower19_72.CertRuleTails

open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPRun (DP10 State10)
open Erdos1066.Lower19_72.DPCorner
open Erdos1066.Lower19_72.DPRuleCheck hiding poolCloseS13
open Erdos1066.Lower19_72.DPEval
open Erdos1066.Lower19_72.OuterCertRunner
open Erdos1066.Lower19_72.OuterWindowTrans
open Erdos1066.Lower19_72.OuterRunFix
open Erdos1066.Lower19_72.OuterMergedT
open Erdos1066.Lower19_72.OuterV10Geom
open Erdos1066.Lower19_72.OuterV10Exec
open Erdos1066.Lower19_72.CertRuleNat

set_option linter.unreachableTactic false
set_option maxRecDepth 200000

theorem cornerL_closedOK : cornerL_table.closedOK = true := by
  apply mkFixTableAdj_closedOK_of_nodes
  intro c1 hc1
  by_cases h0 : c1 < 277
  · exact checkAdjChunk_sound cornerL_chk_0 c1 (by omega) h0 hc1
  by_cases h1 : c1 < 366
  · exact checkAdjChunk_sound cornerL_chk_1 c1 (by omega) h1 hc1
  by_cases h2 : c1 < 420
  · exact checkAdjChunk_sound cornerL_chk_2 c1 (by omega) h2 hc1
  by_cases h3 : c1 < 467
  · exact checkAdjChunk_sound cornerL_chk_3 c1 (by omega) h3 hc1
  by_cases h4 : c1 < 508
  · exact checkAdjChunk_sound cornerL_chk_4 c1 (by omega) h4 hc1
  by_cases h5 : c1 < 548
  · exact checkAdjChunk_sound cornerL_chk_5 c1 (by omega) h5 hc1
  by_cases h6 : c1 < 586
  · exact checkAdjChunk_sound cornerL_chk_6 c1 (by omega) h6 hc1
  by_cases h7 : c1 < 620
  · exact checkAdjChunk_sound cornerL_chk_7 c1 (by omega) h7 hc1
  by_cases h8 : c1 < 642
  · exact checkAdjChunk_sound cornerL_chk_8 c1 (by omega) h8 hc1
  by_cases h9 : c1 < 675
  · exact checkAdjChunk_sound cornerL_chk_9 c1 (by omega) h9 hc1
  by_cases h10 : c1 < 703
  · exact checkAdjChunk_sound cornerL_chk_10 c1 (by omega) h10 hc1
  by_cases h11 : c1 < 727
  · exact checkAdjChunk_sound cornerL_chk_11 c1 (by omega) h11 hc1
  by_cases h12 : c1 < 759
  · exact checkAdjChunk_sound cornerL_chk_12 c1 (by omega) h12 hc1
  by_cases h13 : c1 < 773
  · exact checkAdjChunk_sound cornerL_chk_13 c1 (by omega) h13 hc1
  by_cases h14 : c1 < 805
  · exact checkAdjChunk_sound cornerL_chk_14 c1 (by omega) h14 hc1
  by_cases h15 : c1 < 817
  · exact checkAdjChunk_sound cornerL_chk_15 c1 (by omega) h15 hc1
  by_cases h16 : c1 < 849
  · exact checkAdjChunk_sound cornerL_chk_16 c1 (by omega) h16 hc1
  by_cases h17 : c1 < 859
  · exact checkAdjChunk_sound cornerL_chk_17 c1 (by omega) h17 hc1
  by_cases h18 : c1 < 880
  · exact checkAdjChunk_sound cornerL_chk_18 c1 (by omega) h18 hc1
  by_cases h19 : c1 < 900
  · exact checkAdjChunk_sound cornerL_chk_19 c1 (by omega) h19 hc1
  by_cases h20 : c1 < 919
  · exact checkAdjChunk_sound cornerL_chk_20 c1 (by omega) h20 hc1
  by_cases h21 : c1 < 941
  · exact checkAdjChunk_sound cornerL_chk_21 c1 (by omega) h21 hc1
  by_cases h22 : c1 < 956
  · exact checkAdjChunk_sound cornerL_chk_22 c1 (by omega) h22 hc1
  exact checkAdjChunk_sound cornerL_chk_23 c1 (by omega) hc1 hc1

private theorem cornerL_meta_of_lt {cid : Nat} (hc : cid < cornerL_N) : cornerL_checkNodeMeta cid = true := by
  by_cases h0 : cid < 40
  · exact checkRangeAll_sound cornerL_meta_chk_0 (by omega) h0
  by_cases h1 : cid < 80
  · exact checkRangeAll_sound cornerL_meta_chk_1 (by omega) h1
  by_cases h2 : cid < 120
  · exact checkRangeAll_sound cornerL_meta_chk_2 (by omega) h2
  by_cases h3 : cid < 160
  · exact checkRangeAll_sound cornerL_meta_chk_3 (by omega) h3
  by_cases h4 : cid < 200
  · exact checkRangeAll_sound cornerL_meta_chk_4 (by omega) h4
  by_cases h5 : cid < 240
  · exact checkRangeAll_sound cornerL_meta_chk_5 (by omega) h5
  by_cases h6 : cid < 280
  · exact checkRangeAll_sound cornerL_meta_chk_6 (by omega) h6
  by_cases h7 : cid < 320
  · exact checkRangeAll_sound cornerL_meta_chk_7 (by omega) h7
  by_cases h8 : cid < 360
  · exact checkRangeAll_sound cornerL_meta_chk_8 (by omega) h8
  by_cases h9 : cid < 400
  · exact checkRangeAll_sound cornerL_meta_chk_9 (by omega) h9
  by_cases h10 : cid < 440
  · exact checkRangeAll_sound cornerL_meta_chk_10 (by omega) h10
  by_cases h11 : cid < 480
  · exact checkRangeAll_sound cornerL_meta_chk_11 (by omega) h11
  by_cases h12 : cid < 520
  · exact checkRangeAll_sound cornerL_meta_chk_12 (by omega) h12
  by_cases h13 : cid < 560
  · exact checkRangeAll_sound cornerL_meta_chk_13 (by omega) h13
  by_cases h14 : cid < 600
  · exact checkRangeAll_sound cornerL_meta_chk_14 (by omega) h14
  by_cases h15 : cid < 640
  · exact checkRangeAll_sound cornerL_meta_chk_15 (by omega) h15
  by_cases h16 : cid < 680
  · exact checkRangeAll_sound cornerL_meta_chk_16 (by omega) h16
  by_cases h17 : cid < 720
  · exact checkRangeAll_sound cornerL_meta_chk_17 (by omega) h17
  by_cases h18 : cid < 760
  · exact checkRangeAll_sound cornerL_meta_chk_18 (by omega) h18
  by_cases h19 : cid < 800
  · exact checkRangeAll_sound cornerL_meta_chk_19 (by omega) h19
  by_cases h20 : cid < 840
  · exact checkRangeAll_sound cornerL_meta_chk_20 (by omega) h20
  by_cases h21 : cid < 880
  · exact checkRangeAll_sound cornerL_meta_chk_21 (by omega) h21
  by_cases h22 : cid < 920
  · exact checkRangeAll_sound cornerL_meta_chk_22 (by omega) h22
  exact checkRangeAll_sound cornerL_meta_chk_23 (by omega) hc

private lemma cornerL_rawCode_inj {l1 l2 : Nat} {s1 s2 : FrozenState}
    (h31 : s1.prevPrev ≠ .st3 ∧ s1.prev ≠ .st3) (h32 : s2.prevPrev ≠ .st3 ∧ s2.prev ≠ .st3)
    (hz1 : s1.rClosed = 0 ∧ s1.rTele = 0 ∧ s1.has60 = false ∧ s1.age = 0 ∧ s1.atR.val = 0)
    (hz2 : s2.rClosed = 0 ∧ s2.rTele = 0 ∧ s2.has60 = false ∧ s2.age = 0 ∧ s2.atR.val = 0)
    (heq : cornerL_rawCode l1 s1 = cornerL_rawCode l2 s2) : l1 = l2 ∧ s1 = s2 := by
  unfold cornerL_rawCode at heq
  have h1 := colIdx5_lt h31.1; have h2 := colIdx5_lt h32.1
  have h3 := colIdx5_lt h31.2; have h4 := colIdx5_lt h32.2
  have hox1 := s1.inOneX.isLt; have hox2 := s2.inOneX.isLt
  set bm1 : Nat := if s1.merged then 1 else 0; have hbm1 : bm1 < 2 := by dsimp [bm1]; cases s1.merged <;> decide
  set bm2 : Nat := if s2.merged then 1 else 0; have hbm2 : bm2 < 2 := by dsimp [bm2]; cases s2.merged <;> decide
  set br1 : Nat := if s1.reqNext then 1 else 0; have hbr1 : br1 < 2 := by dsimp [br1]; cases s1.reqNext <;> decide
  set br2 : Nat := if s2.reqNext then 1 else 0; have hbr2 : br2 < 2 := by dsimp [br2]; cases s2.reqNext <;> decide
  set bl1 : Nat := if s1.leftBusy then 1 else 0; have hbl1 : bl1 < 2 := by dsimp [bl1]; cases s1.leftBusy <;> decide
  set bl2 : Nat := if s2.leftBusy then 1 else 0; have hbl2 : bl2 < 2 := by dsimp [bl2]; cases s2.leftBusy <;> decide
  have hl : l1 = l2 := by omega
  have hpp_eq := colIdx5_inj h31.1 h32.1 (show colIdx5 s1.prevPrev = colIdx5 s2.prevPrev by omega)
  have hp_eq := colIdx5_inj h31.2 h32.2 (show colIdx5 s1.prev = colIdx5 s2.prev by omega)
  have hbm : bm1 = bm2 := by omega
  have hbr : br1 = br2 := by omega
  have hbl : bl1 = bl2 := by omega
  have hox : s1.inOneX = s2.inOneX := Fin.ext (by omega)
  have hm : s1.merged = s2.merged := by cases hm1 : s1.merged <;> cases hm2 : s2.merged <;> simp_all [bm1, bm2]
  have hrn : s1.reqNext = s2.reqNext := by cases hr1 : s1.reqNext <;> cases hr2 : s2.reqNext <;> simp_all [br1, br2]
  have hlb : s1.leftBusy = s2.leftBusy := by cases hl1' : s1.leftBusy <;> cases hl2' : s2.leftBusy <;> simp_all [bl1, bl2]
  have hrc : s1.rClosed = s2.rClosed := by omega
  have hrt : s1.rTele = s2.rTele := by omega
  have hh6 : s1.has60 = s2.has60 := by rw [hz1.2.2.1, hz2.2.2.1]
  have hag : s1.age = s2.age := by omega
  have har : s1.atR = s2.atR := Fin.ext (by omega)
  rcases s1 with ⟨a1,b1,c1,d1,e1,f1,g1,h1',i1,j1,k1⟩
  rcases s2 with ⟨a2,b2,c2,d2,e2,f2,g2,h2',i2,j2,k2⟩
  dsimp only at hpp_eq hp_eq hm hrn hrc hrt hh6 hlb hox hag har
  subst hl hpp_eq hp_eq hm hrn hrc hrt hh6 hlb hox hag har
  exact ⟨rfl, rfl⟩

private lemma cornerL_decode {l4 : Nat} {s : FrozenState}
    (hlt : cornerL_ctrl l4 s < cornerL_N)
    (hz : s.rClosed = 0 ∧ s.rTele = 0 ∧ s.has60 = false ∧ s.age = 0 ∧ s.atR.val = 0) :
    let cid := cornerL_ctrl l4 s
    min l4 24 = cornerL_l4Of.get cid ∧ cornerL_normState l4 s = cornerL_fsOf.get cid := by
  set cid := cornerL_ctrl l4 s
  have hinv : cornerL_codeOf.get cid = cornerL_code l4 s := bsearchT16_sound hlt
  have hmeta := cornerL_meta_of_lt hlt
  unfold cornerL_checkNodeMeta at hmeta; simp only [Bool.and_eq_true, decide_eq_true_eq] at hmeta
  obtain ⟨⟨⟨⟨⟨hl4', h3'⟩, hz'⟩, hceq'⟩, _⟩, _⟩ := hmeta
  have hno3 : ¬ (s.prevPrev = .st3 ∨ s.prev = .st3) := by
    intro h3; unfold cornerL_code at hinv; simp only [h3, ↓reduceIte] at hinv
    have hraw := Nat.eq_of_beq_eq_true hceq'; rw [hinv] at hraw
    unfold cornerL_rawCode at hraw
    have := colIdx5_lt h3'.1; have := colIdx5_lt h3'.2; have := (cornerL_fsOf.get cid).inOneX.isLt
    split_ifs at hraw <;> omega
  have h3s : s.prevPrev ≠ .st3 ∧ s.prev ≠ .st3 := ⟨fun h => hno3 (Or.inl h), fun h => hno3 (Or.inr h)⟩
  have hcd_eq : cornerL_rawCode (min l4 24) (cornerL_normState l4 s) = cornerL_rawCode (cornerL_l4Of.get cid) (cornerL_fsOf.get cid) := by
    rw [Nat.eq_of_beq_eq_true hceq', hinv]; unfold cornerL_code cornerL_normL4; simp [hno3]
  have hsn3 : (cornerL_normState l4 s).prevPrev ≠ .st3 ∧ (cornerL_normState l4 s).prev ≠ .st3 := by
    unfold cornerL_normState; split_ifs <;> exact h3s
  have hsnz : (cornerL_normState l4 s).rClosed = 0 ∧ (cornerL_normState l4 s).rTele = 0 ∧ (cornerL_normState l4 s).has60 = false ∧ (cornerL_normState l4 s).age = 0 ∧ (cornerL_normState l4 s).atR.val = 0 := by
    unfold cornerL_normState; split_ifs <;> simp [stripLB, capAge, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2]
  exact cornerL_rawCode_inj hsn3 h3' hsnz hz' hcd_eq

theorem cornerL_open6_L0_dom :
    poolLeBool DP6.leBool (cornerL_open6.get (cornerL_open6Slot 0 false false))
      (poolFrontierToOpen6L0 true (poolPrepNonM1 false true true 0 (initStartPool 0 true).1)) = true :=
  poolLeBool_dp6_of_wits (wits := [0]) (Eq.refl true)

theorem cornerL_init_dom (c1 : V10ColState) (h1 : c1 ≠ .st1L) (h3 : c1 ≠ .st3) :
    cornerL_ctrl 1 (frozenInit c1) < cornerL_N ∧
    ((frozenInit c1).rClosed = 0 ∧ (frozenInit c1).rTele = 0 ∧ (frozenInit c1).has60 = false ∧ (frozenInit c1).age = 0 ∧ (frozenInit c1).atR.val = 0) ∧
    poolLeBool DP10.leBool (cornerL_table.poolAt (cornerL_ctrl 1 (frozenInit c1)))
      (poolInitRunFromFrontier false false c1.hasL c1.qExt
        (poolPrepNonM1 false true true 0 (initStartPool 0 true).1)) = true := by
  cases c1 with
  | st1L => exact absurd rfl h1
  | st3 => exact absurd rfl h3
  | st2 =>
    refine ⟨by decide, by decide, ?_⟩; rw [cornerL_table, mkFixTableAdj_poolAt (by decide)]
    exact poolLeBool_dp10_of_wits (wits := [0]) (Eq.refl true)
  | st1R =>
    refine ⟨by decide, by decide, ?_⟩; rw [cornerL_table, mkFixTableAdj_poolAt (by decide)]
    exact poolLeBool_dp10_of_wits (wits := [0]) (Eq.refl true)
  | st1X =>
    refine ⟨by decide, by decide, ?_⟩; rw [cornerL_table, mkFixTableAdj_poolAt (by decide)]
    exact poolLeBool_dp10_of_wits (wits := [0]) (Eq.refl true)
  | st0 =>
    refine ⟨by decide, by decide, ?_⟩; rw [cornerL_table, mkFixTableAdj_poolAt (by decide)]
    exact poolLeBool_dp10_of_wits (wits := [0]) (Eq.refl true)

lemma frozenTransitions0_inv {s s' : FrozenState} {k : Nat} {c : V10ColState} {b : FrozenBranch}
    (hz : s.rClosed = 0 ∧ s.rTele = 0 ∧ s.has60 = false ∧ s.age = 0 ∧ s.atR.val = 0)
    (htr : (b, s') ∈ frozenTransitions 0 s k c) :
    s'.rClosed = 0 ∧ s'.rTele = 0 ∧ s'.has60 = false ∧ s'.age = 0 ∧ s'.atR.val = 0 := by
  have htot' := frozenTransition_budget htr
  have htot0 : s'.total = 0 := by omega
  unfold FrozenState.total runDefect at htot0
  have hrc : s'.rClosed = 0 := by omega
  have hrt : s'.rTele = 0 := by omega
  have hh6 : s'.has60 = false := by cases hh : s'.has60 <;> simp_all
  unfold frozenTransitions at htr; split_ifs at htr
  · simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at htr
    obtain ⟨b1, ⟨hb1, hfilt⟩, hp1⟩ := htr
    have hs' := (Prod.mk.inj hp1).2; subst hs'
    have htot_s : s.total = 0 := by unfold FrozenState.total runDefect; simp [hz.1, hz.2.1, hz.2.2.1]
    have hage_zero : (frozenEntry s k c).add = 0 → (frozenEntry s k c).age = 0 := by
      intro hadd; unfold frozenEntry at hadd ⊢; dsimp only at hadd ⊢
      split_ifs at hadd ⊢ <;> (try simp_all [FrozenState.ageStep])
    have hnorm_age : ∀ a : FrozenState, (frozenNormalize 0 a).age = a.age := by
      intro a; unfold frozenNormalize; dsimp only; split_ifs <;> rfl
    have hnorm_atR : ∀ a : FrozenState, (frozenNormalize 0 a).atR = a.atR := by
      intro a; unfold frozenNormalize; dsimp only; split_ifs <;> rfl
    refine ⟨hrc, hrt, hh6, ?_, ?_⟩
    · rw [hnorm_age]; unfold frozenAdvance; dsimp only
      have htotA : (frozenAdvance s k c b1).total = 0 := by omega
      unfold FrozenState.total runDefect frozenAdvance at htotA; dsimp only at htotA
      unfold frozenBranches at hb1; dsimp only at hb1
      split_ifs at hb1 <;> simp at hb1
      all_goals
        rcases hb1 with rfl | rfl | rfl
        all_goals
          (try simp_all)
          (try (unfold frozenEntry frozenMulti FrozenState.ageStep; simp [htot_s]))
    · rw [hnorm_atR]; unfold frozenAdvance; dsimp only
      have htotA : (frozenAdvance s k c b1).total = 0 := by omega
      unfold FrozenState.total runDefect frozenAdvance at htotA; dsimp only at htotA
      unfold frozenBranches at hb1; dsimp only at hb1
      split_ifs at hb1 <;> simp at hb1
      all_goals
        rcases hb1 with rfl | rfl | rfl
        all_goals (try simp_all)
  · simp at htr

theorem cornerL_step_mem {l4 : Nat} {s s' : FrozenState} {c : V10ColState} {b : FrozenBranch}
    (hlt : cornerL_ctrl l4 s < cornerL_N) (hl4 : 1 ≤ l4) (hc : c ≠ .st3)
    (hz : s.rClosed = 0 ∧ s.rTele = 0 ∧ s.has60 = false ∧ s.age = 0 ∧ s.atR.val = 0)
    (htr : (b, s') ∈ frozenTransitions 0 s (l4 + 1) c) :
    cornerL_ctrl (l4 + 1) s' < cornerL_N ∧
    (s'.rClosed = 0 ∧ s'.rTele = 0 ∧ s'.has60 = false ∧ s'.age = 0 ∧ s'.atR.val = 0) ∧
    (cornerL_ctrl l4 s, cornerL_ctrl (l4 + 1) s', b.params s c) ∈ cornerL_table.edges := by
  obtain ⟨hl4_eq, hs_eq⟩ := cornerL_decode hlt hz
  set cid := cornerL_ctrl l4 s
  have hmeta := cornerL_meta_of_lt hlt
  unfold cornerL_checkNodeMeta at hmeta; simp only [Bool.and_eq_true] at hmeta
  have hsteps := hmeta.1.2
  have hz' := frozenTransitions0_inv hz htr
  by_cases h24 : l4 < 24
  · have hl : cornerL_l4Of.get cid = l4 := by omega
    have hsn : capAge s = cornerL_fsOf.get cid := by rw [← hs_eq]; unfold cornerL_normState; simp [show ¬ 24 ≤ l4 by omega]
    obtain ⟨b', s'', htr_ca, hpar_eq, _, hca_eq⟩ := frozenTransitions_capAge_lift htr
    have htr' : (b', s'') ∈ frozenTransitions 0 (cornerL_fsOf.get cid) (cornerL_l4Of.get cid + 1) c := by rw [hl, ← hsn]; exact htr_ca
    have h1 := List.all_eq_true.mp hsteps c (mem_allCols5 hc)
    have h2 := List.all_eq_true.mp h1 (b', s'') htr'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    have hctrl_eq : cornerL_ctrl (l4 + 1) s' = cornerL_ctrl (cornerL_l4Of.get cid + 1) s'' := by
      rw [hl]; unfold cornerL_ctrl cornerL_code cornerL_normL4 cornerL_normState
      have hpp3 : (s'.prevPrev = .st3 ∨ s'.prev = .st3) ↔ (s''.prevPrev = .st3 ∨ s''.prev = .st3) := by
        have h1' : s''.prevPrev = s'.prevPrev := by simpa [capAge] using congrArg FrozenState.prevPrev hca_eq
        have h2' : s''.prev = s'.prev := by simpa [capAge] using congrArg FrozenState.prev hca_eq
        rw [h1', h2']
      by_cases h3 : s'.prevPrev = .st3 ∨ s'.prev = .st3
      · simp [h3, hpp3.mp h3]
      · simp only [h3, hpp3.not.mp h3, ↓reduceIte]; congr 1; split_ifs
        · rcases s' with ⟨a1,b1,c1,d1,e1,f1,g1,h1',ox1,ag1,ar1⟩
          rcases s'' with ⟨a2,b2,c2,d2,e2,f2,g2,h2',ox2,ag2,ar2⟩
          unfold capAge at hca_eq; injection hca_eq with e1' e2' e3' e4' e5' e6' e7' e8' e9' e10' e11'
          subst e1' e2' e3' e4' e5' e6' e7' e8' e9' e11'; unfold stripLB; simp [e10']
        · rw [hca_eq]
    refine ⟨hctrl_eq ▸ h2.1, hz', ?_⟩
    rw [hctrl_eq]; exact mkFixTableAdj_mem_edges hlt (by simpa [← hsn, hpar_eq] using h2.2)
  · have hl : cornerL_l4Of.get cid = 24 := by omega
    have hsn : stripLB s = cornerL_fsOf.get cid := by rw [← hs_eq]; unfold cornerL_normState; simp [show 24 ≤ l4 by omega]
    obtain ⟨b', s'', htr_sl, hpar_eq, _, hsl_eq⟩ := frozenTransitions_stripLB_lift htr
    have htr' : (b', s'') ∈ frozenTransitions 0 (cornerL_fsOf.get cid) (cornerL_l4Of.get cid + 1) c := by
      rw [hl, ← hsn]
      rw [frozenTransitions_ge5 0 (stripLB s) (l4 + 1) (by omega) c] at htr_sl
      rw [frozenTransitions_ge5 0 (stripLB s) 25 (by omega) c]; exact htr_sl
    have h1 := List.all_eq_true.mp hsteps c (mem_allCols5 hc)
    have h2 := List.all_eq_true.mp h1 (b', s'') htr'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    have hctrl_eq : cornerL_ctrl (l4 + 1) s' = cornerL_ctrl (cornerL_l4Of.get cid + 1) s'' := by
      rw [hl]; unfold cornerL_ctrl cornerL_code cornerL_normL4 cornerL_normState
      have hpp3 : (s'.prevPrev = .st3 ∨ s'.prev = .st3) ↔ (s''.prevPrev = .st3 ∨ s''.prev = .st3) := by
        have h1' : s''.prevPrev = s'.prevPrev := by simpa [stripLB] using congrArg FrozenState.prevPrev hsl_eq
        have h2' : s''.prev = s'.prev := by simpa [stripLB] using congrArg FrozenState.prev hsl_eq
        rw [h1', h2']
      by_cases h3 : s'.prevPrev = .st3 ∨ s'.prev = .st3
      · simp [h3, hpp3.mp h3]
      · simp only [h3, hpp3.not.mp h3, ↓reduceIte, show min (l4 + 1) 24 = 24 by omega, show min (24 + 1) 24 = 24 by decide, show 24 ≤ l4 + 1 by omega, show (24 : Nat) ≤ 25 by omega, hsl_eq]
    refine ⟨hctrl_eq ▸ h2.1, hz', ?_⟩
    rw [hctrl_eq]; exact mkFixTableAdj_mem_edges hlt (by simpa [← hsn, hpar_eq] using h2.2)

theorem cornerL_extract_open6 {l4 : Nat} {s : FrozenState}
    (hlt : cornerL_ctrl l4 s < cornerL_N) (hl4 : 1 ≤ l4)
    (hz : s.rClosed = 0 ∧ s.rTele = 0 ∧ s.has60 = false ∧ s.age = 0 ∧ s.atR.val = 0) :
    let l4e := min l4 24
    let lf := if 24 ≤ l4 then false else !s.leftBusy
    poolLeBool DP6.leBool (cornerL_open6.get (cornerL_open6Slot l4e lf s.prev.hasR))
      (poolExtractRunToOpen6 (decide (2 ≤ l4)) s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged
        (cornerL_table.poolAt (cornerL_ctrl l4 s))) = true := by
  obtain ⟨hl4_eq, hs_eq⟩ := cornerL_decode hlt hz
  set cid := cornerL_ctrl l4 s
  have hmeta := cornerL_meta_of_lt hlt
  unfold cornerL_checkNodeMeta at hmeta; simp only [Bool.and_eq_true] at hmeta
  have hex := hmeta.2
  rw [cornerL_table, mkFixTableAdj_poolAt hlt]
  have h2 : decide (2 ≤ cornerL_l4Of.get cid) = decide (2 ≤ l4) := decide_eq_decide.mpr (by omega)
  have hpp : (cornerL_fsOf.get cid).prevPrev.hasR = s.prevPrev.hasR := by rw [← hs_eq]; unfold cornerL_normState; split_ifs <;> rfl
  have hpR : (cornerL_fsOf.get cid).prev.hasR = s.prev.hasR := by rw [← hs_eq]; unfold cornerL_normState; split_ifs <;> rfl
  have hpL : (cornerL_fsOf.get cid).prev.hasL = s.prev.hasL := by rw [← hs_eq]; unfold cornerL_normState; split_ifs <;> rfl
  have hm : (cornerL_fsOf.get cid).merged = s.merged := by rw [← hs_eq]; unfold cornerL_normState; split_ifs <;> rfl
  have hlf : (if 24 ≤ cornerL_l4Of.get cid then false else !(cornerL_fsOf.get cid).leftBusy) = (if 24 ≤ l4 then false else !s.leftBusy) := by
    rw [← hl4_eq, ← hs_eq]; unfold cornerL_normState; split_ifs <;> simp_all [capAge] <;> omega
  rw [h2, hpp, hpR, hpL, hm, hlf, ← hl4_eq] at hex
  exact poolLeBool_extractOpen6_of_wits hex

#print axioms cornerL_closedOK
#print axioms cornerL_open6_L0_dom
#print axioms cornerL_init_dom
#print axioms cornerL_step_mem
#print axioms cornerL_extract_open6

end Erdos1066.Lower19_72.CertRuleTails
