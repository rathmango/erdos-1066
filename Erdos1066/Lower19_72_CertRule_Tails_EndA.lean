module

public import Erdos1066.Lower19_72_CertRule_Tails_EndA5_Chk0
public import Erdos1066.Lower19_72_CertRule_Tails_EndA5_Chk1
public import Erdos1066.Lower19_72_CertRule_Tails_EndAnt_Chk0
public import Erdos1066.Lower19_72_CertRule_Tails_EndAnt_Chk1

@[expose] public section

/-!
# Pure-Kernel Single-Interval Tail Certificate: `EndA` (`A5`, `Ant`, `doubleEnd`)

Zero-`sorry`, zero-`native_decide`, standard-axiom-only pure-kernel certificate covering:
1. `SingleIntervalRefuted.endH2` for `A5` & `Ant` (all holes + infinite tail `n ≥ 28`).
2. `SingleIntervalRefuted.endH3` for `A5` & `Ant` (all holes + infinite tail `n ≥ 28`).
3. `SingleIntervalRefuted.doubleEnd` for all 4 `(t0, tL)` pairs (`k = 1` direct + all holes + tail `k ≥ 26`).
-/

namespace Erdos1066.Lower19_72.CertRuleTails

open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPRun (DP10 State10)
open Erdos1066.Lower19_72.DPBridge
open Erdos1066.Lower19_72.DPRuleCheck hiding poolCloseS13
open Erdos1066.Lower19_72.DPEval
open Erdos1066.Lower19_72.OuterCertRunner
open Erdos1066.Lower19_72.OuterWindowTrans
open Erdos1066.Lower19_72.OuterRunFix
open Erdos1066.Lower19_72.OuterMergedT
open Erdos1066.Lower19_72.OuterV10Geom
open Erdos1066.Lower19_72.OuterV10Exec
open Erdos1066.Lower19_72.OuterClassifyGeom
open Erdos1066.Lower19_72.CertRuleNat

set_option linter.unreachableTactic false
set_option maxRecDepth 200000

/-! ## Section 1: Direct Short-Length Closures (`A5`/`Ant` `n = 4`, `doubleEnd` `k = 1`) -/

theorem a5_D4_close (c1 : V10ColState) (h1 : c1 ≠ .st1L) (h3 : c1 ≠ .st3) :
    let c1L := effectiveLast c1
    closeJuncPoolNonNeg (.std (poolExtractRunToFrontier false false c1L.hasR c1L.hasL false c1L.is3 false 0
      (poolInitRunFromFrontier true false c1L.hasL c1L.qExt
        (DPEval.poolStepPlain13 1 true false false (initStartPool 0 true).1)))) true 0 = true := by
  cases c1 <;> first | exact absurd rfl h1 | exact absurd rfl h3 | exact Eq.refl true

theorem ant_D4_close (c1 : V10ColState) (h1 : c1 ≠ .st1L) (h3 : c1 ≠ .st3) :
    let c1L := effectiveLast c1
    closeJuncPoolNonNeg (.std (poolExtractRunToFrontier false false c1L.hasR c1L.hasL false c1L.is3 false 0
      (poolInitRunFromFrontier false false c1L.hasL c1L.qExt
        (DPEval.poolStepPlain13 1 false false false (initStartPool 0 false).1)))) true 0 = true := by
  cases c1 <;> first | exact absurd rfl h1 | exact absurd rfl h3 | exact Eq.refl true

theorem doubleEnd_k1_close (t0 tL : Bool) :
    closeJuncPoolNonNeg (.std (DPEval.poolStepPlain13 0 tL t0 false
      (DPEval.poolStepPlain13 1 t0 false false (initStartPool 0 t0).1))) tL 0 = true := by
  cases t0 <;> cases tL <;> exact Eq.refl true

/-! ## Section: `endA5` (`a5`) `closedOK`, `init_dom`, `step_mem`, and 1-Witness Closures -/

theorem endA5_closedOK : endA5_table.closedOK = true := by
  apply mkFixTableAdj_closedOK_of_nodes
  intro c1 hc1
  by_cases h0 : c1 < 302
  · exact checkAdjChunk_sound endA5_chk_0 c1 (by omega) h0 hc1
  by_cases h1 : c1 < 441
  · exact checkAdjChunk_sound endA5_chk_1 c1 (by omega) h1 hc1
  by_cases h2 : c1 < 530
  · exact checkAdjChunk_sound endA5_chk_2 c1 (by omega) h2 hc1
  by_cases h3 : c1 < 601
  · exact checkAdjChunk_sound endA5_chk_3 c1 (by omega) h3 hc1
  by_cases h4 : c1 < 648
  · exact checkAdjChunk_sound endA5_chk_4 c1 (by omega) h4 hc1
  by_cases h5 : c1 < 701
  · exact checkAdjChunk_sound endA5_chk_5 c1 (by omega) h5 hc1
  by_cases h6 : c1 < 744
  · exact checkAdjChunk_sound endA5_chk_6 c1 (by omega) h6 hc1
  by_cases h7 : c1 < 794
  · exact checkAdjChunk_sound endA5_chk_7 c1 (by omega) h7 hc1
  by_cases h8 : c1 < 830
  · exact checkAdjChunk_sound endA5_chk_8 c1 (by omega) h8 hc1
  by_cases h9 : c1 < 872
  · exact checkAdjChunk_sound endA5_chk_9 c1 (by omega) h9 hc1
  by_cases h10 : c1 < 899
  · exact checkAdjChunk_sound endA5_chk_10 c1 (by omega) h10 hc1
  by_cases h11 : c1 < 932
  · exact checkAdjChunk_sound endA5_chk_11 c1 (by omega) h11 hc1
  by_cases h12 : c1 < 969
  · exact checkAdjChunk_sound endA5_chk_12 c1 (by omega) h12 hc1
  by_cases h13 : c1 < 998
  · exact checkAdjChunk_sound endA5_chk_13 c1 (by omega) h13 hc1
  by_cases h14 : c1 < 1026
  · exact checkAdjChunk_sound endA5_chk_14 c1 (by omega) h14 hc1
  by_cases h15 : c1 < 1066
  · exact checkAdjChunk_sound endA5_chk_15 c1 (by omega) h15 hc1
  by_cases h16 : c1 < 1095
  · exact checkAdjChunk_sound endA5_chk_16 c1 (by omega) h16 hc1
  by_cases h17 : c1 < 1102
  · exact checkAdjChunk_sound endA5_chk_17 c1 (by omega) h17 hc1
  by_cases h18 : c1 < 1136
  · exact checkAdjChunk_sound endA5_chk_18 c1 (by omega) h18 hc1
  by_cases h19 : c1 < 1170
  · exact checkAdjChunk_sound endA5_chk_19 c1 (by omega) h19 hc1
  by_cases h20 : c1 < 1196
  · exact checkAdjChunk_sound endA5_chk_20 c1 (by omega) h20 hc1
  by_cases h21 : c1 < 1212
  · exact checkAdjChunk_sound endA5_chk_21 c1 (by omega) h21 hc1
  by_cases h22 : c1 < 1242
  · exact checkAdjChunk_sound endA5_chk_22 c1 (by omega) h22 hc1
  by_cases h23 : c1 < 1272
  · exact checkAdjChunk_sound endA5_chk_23 c1 (by omega) h23 hc1
  by_cases h24 : c1 < 1295
  · exact checkAdjChunk_sound endA5_chk_24 c1 (by omega) h24 hc1
  by_cases h25 : c1 < 1304
  · exact checkAdjChunk_sound endA5_chk_25 c1 (by omega) h25 hc1
  by_cases h26 : c1 < 1337
  · exact checkAdjChunk_sound endA5_chk_26 c1 (by omega) h26 hc1
  by_cases h27 : c1 < 1364
  · exact checkAdjChunk_sound endA5_chk_27 c1 (by omega) h27 hc1
  by_cases h28 : c1 < 1372
  · exact checkAdjChunk_sound endA5_chk_28 c1 (by omega) h28 hc1
  by_cases h29 : c1 < 1400
  · exact checkAdjChunk_sound endA5_chk_29 c1 (by omega) h29 hc1
  by_cases h30 : c1 < 1427
  · exact checkAdjChunk_sound endA5_chk_30 c1 (by omega) h30 hc1
  by_cases h31 : c1 < 1441
  · exact checkAdjChunk_sound endA5_chk_31 c1 (by omega) h31 hc1
  by_cases h32 : c1 < 1458
  · exact checkAdjChunk_sound endA5_chk_32 c1 (by omega) h32 hc1
  by_cases h33 : c1 < 1483
  · exact checkAdjChunk_sound endA5_chk_33 c1 (by omega) h33 hc1
  by_cases h34 : c1 < 1505
  · exact checkAdjChunk_sound endA5_chk_34 c1 (by omega) h34 hc1
  by_cases h35 : c1 < 1515
  · exact checkAdjChunk_sound endA5_chk_35 c1 (by omega) h35 hc1
  by_cases h36 : c1 < 1539
  · exact checkAdjChunk_sound endA5_chk_36 c1 (by omega) h36 hc1
  by_cases h37 : c1 < 1565
  · exact checkAdjChunk_sound endA5_chk_37 c1 (by omega) h37 hc1
  by_cases h38 : c1 < 1584
  · exact checkAdjChunk_sound endA5_chk_38 c1 (by omega) h38 hc1
  by_cases h39 : c1 < 1591
  · exact checkAdjChunk_sound endA5_chk_39 c1 (by omega) h39 hc1
  by_cases h40 : c1 < 1617
  · exact checkAdjChunk_sound endA5_chk_40 c1 (by omega) h40 hc1
  by_cases h41 : c1 < 1638
  · exact checkAdjChunk_sound endA5_chk_41 c1 (by omega) h41 hc1
  by_cases h42 : c1 < 1656
  · exact checkAdjChunk_sound endA5_chk_42 c1 (by omega) h42 hc1
  by_cases h43 : c1 < 1660
  · exact checkAdjChunk_sound endA5_chk_43 c1 (by omega) h43 hc1
  by_cases h44 : c1 < 1683
  · exact checkAdjChunk_sound endA5_chk_44 c1 (by omega) h44 hc1
  by_cases h45 : c1 < 1707
  · exact checkAdjChunk_sound endA5_chk_45 c1 (by omega) h45 hc1
  by_cases h46 : c1 < 1724
  · exact checkAdjChunk_sound endA5_chk_46 c1 (by omega) h46 hc1
  by_cases h47 : c1 < 1732
  · exact checkAdjChunk_sound endA5_chk_47 c1 (by omega) h47 hc1
  by_cases h48 : c1 < 1754
  · exact checkAdjChunk_sound endA5_chk_48 c1 (by omega) h48 hc1
  by_cases h49 : c1 < 1772
  · exact checkAdjChunk_sound endA5_chk_49 c1 (by omega) h49 hc1
  by_cases h50 : c1 < 1791
  · exact checkAdjChunk_sound endA5_chk_50 c1 (by omega) h50 hc1
  by_cases h51 : c1 < 1801
  · exact checkAdjChunk_sound endA5_chk_51 c1 (by omega) h51 hc1
  by_cases h52 : c1 < 1808
  · exact checkAdjChunk_sound endA5_chk_52 c1 (by omega) h52 hc1
  by_cases h53 : c1 < 1835
  · exact checkAdjChunk_sound endA5_chk_53 c1 (by omega) h53 hc1
  by_cases h54 : c1 < 1859
  · exact checkAdjChunk_sound endA5_chk_54 c1 (by omega) h54 hc1
  by_cases h55 : c1 < 1873
  · exact checkAdjChunk_sound endA5_chk_55 c1 (by omega) h55 hc1
  by_cases h56 : c1 < 1885
  · exact checkAdjChunk_sound endA5_chk_56 c1 (by omega) h56 hc1
  by_cases h57 : c1 < 1907
  · exact checkAdjChunk_sound endA5_chk_57 c1 (by omega) h57 hc1
  by_cases h58 : c1 < 1931
  · exact checkAdjChunk_sound endA5_chk_58 c1 (by omega) h58 hc1
  by_cases h59 : c1 < 1945
  · exact checkAdjChunk_sound endA5_chk_59 c1 (by omega) h59 hc1
  exact checkAdjChunk_sound endA5_chk_60 c1 (by omega) hc1 hc1

private lemma endA5_meta_of_lt {cid : Nat} (hc : cid < endA5_N) : endA5_checkNodeMeta cid = true := by
  by_cases h0 : cid < 75
  · exact checkRangeAll_sound endA5_meta_chk_0 (by omega) h0
  by_cases h1 : cid < 150
  · exact checkRangeAll_sound endA5_meta_chk_1 (by omega) h1
  by_cases h2 : cid < 225
  · exact checkRangeAll_sound endA5_meta_chk_2 (by omega) h2
  by_cases h3 : cid < 300
  · exact checkRangeAll_sound endA5_meta_chk_3 (by omega) h3
  by_cases h4 : cid < 375
  · exact checkRangeAll_sound endA5_meta_chk_4 (by omega) h4
  by_cases h5 : cid < 450
  · exact checkRangeAll_sound endA5_meta_chk_5 (by omega) h5
  by_cases h6 : cid < 525
  · exact checkRangeAll_sound endA5_meta_chk_6 (by omega) h6
  by_cases h7 : cid < 600
  · exact checkRangeAll_sound endA5_meta_chk_7 (by omega) h7
  by_cases h8 : cid < 675
  · exact checkRangeAll_sound endA5_meta_chk_8 (by omega) h8
  by_cases h9 : cid < 750
  · exact checkRangeAll_sound endA5_meta_chk_9 (by omega) h9
  by_cases h10 : cid < 825
  · exact checkRangeAll_sound endA5_meta_chk_10 (by omega) h10
  by_cases h11 : cid < 900
  · exact checkRangeAll_sound endA5_meta_chk_11 (by omega) h11
  by_cases h12 : cid < 975
  · exact checkRangeAll_sound endA5_meta_chk_12 (by omega) h12
  by_cases h13 : cid < 1050
  · exact checkRangeAll_sound endA5_meta_chk_13 (by omega) h13
  by_cases h14 : cid < 1125
  · exact checkRangeAll_sound endA5_meta_chk_14 (by omega) h14
  by_cases h15 : cid < 1200
  · exact checkRangeAll_sound endA5_meta_chk_15 (by omega) h15
  by_cases h16 : cid < 1275
  · exact checkRangeAll_sound endA5_meta_chk_16 (by omega) h16
  by_cases h17 : cid < 1350
  · exact checkRangeAll_sound endA5_meta_chk_17 (by omega) h17
  by_cases h18 : cid < 1425
  · exact checkRangeAll_sound endA5_meta_chk_18 (by omega) h18
  by_cases h19 : cid < 1500
  · exact checkRangeAll_sound endA5_meta_chk_19 (by omega) h19
  by_cases h20 : cid < 1575
  · exact checkRangeAll_sound endA5_meta_chk_20 (by omega) h20
  by_cases h21 : cid < 1650
  · exact checkRangeAll_sound endA5_meta_chk_21 (by omega) h21
  by_cases h22 : cid < 1725
  · exact checkRangeAll_sound endA5_meta_chk_22 (by omega) h22
  by_cases h23 : cid < 1800
  · exact checkRangeAll_sound endA5_meta_chk_23 (by omega) h23
  by_cases h24 : cid < 1875
  · exact checkRangeAll_sound endA5_meta_chk_24 (by omega) h24
  exact checkRangeAll_sound endA5_meta_chk_25 (by omega) hc

private lemma endA5_code_lt (k : Nat) (s : FrozenState) (p2 : Bool)
    (hp : s.prevPrev ≠ .st3) (hq : s.prev ≠ .st3) (hrc : s.rClosed ≤ 1)
    (hag : -1 ≤ s.age) :
    endA5_code k s p2 < 240000 := by
  unfold endA5_code
  have h1 := colIdx6_lt5 hp; have h2 := colIdx6_lt5 hq
  have h3 := s.atR.isLt
  have hag' : (min s.age 2 + 1).toNat < 4 := by omega
  set bm : Nat := if s.merged then 1 else 0; have hbm : bm < 2 := by dsimp [bm]; cases s.merged <;> decide
  set br : Nat := if s.reqNext then 1 else 0; have hbr : br < 2 := by dsimp [br]; cases s.reqNext <;> decide
  set box : Nat := if s.inOneX.val = 0 then 0 else 1; have hbox : box < 2 := by dsimp [box]; split_ifs <;> decide
  set bp2 : Nat := if min k 24 < 16 ∧ s.rClosed = 1 then (if p2 then 1 else 0) else 0
  have hbp2 : bp2 < 2 := by dsimp [bp2]; split_ifs <;> cases p2 <;> decide
  dsimp only; omega

private lemma endA5_code_inj {k1 k2 : Nat} {s1 s2 : FrozenState} {p1 p2 : Bool}
    (hk1 : k1 ≤ 24) (hk2 : k2 ≤ 24)
    (hpp1 : s1.prevPrev ≠ .st3) (hpp2 : s2.prevPrev ≠ .st3)
    (hp1 : s1.prev ≠ .st3) (hp2 : s2.prev ≠ .st3)
    (hrc1 : s1.rClosed ≤ 1) (hrc2 : s2.rClosed ≤ 1)
    (hrt1 : s1.rTele = 0) (hrt2 : s2.rTele = 0)
    (hh61 : s1.has60 = false) (hh62 : s2.has60 = false)
    (hlb1 : s1.leftBusy = false) (hlb2 : s2.leftBusy = false)
    (hox1 : s1.inOneX.val = 0 ∨ s1.inOneX.val = 2) (hox2 : s2.inOneX.val = 0 ∨ s2.inOneX.val = 2)
    (hag1 : -1 ≤ s1.age ∧ s1.age ≤ 2) (hag2 : -1 ≤ s2.age ∧ s2.age ≤ 2)
    (hp1_ok : p1 = true → k1 < 16 ∧ s1.rClosed = 1) (hp2_ok : p2 = true → k2 < 16 ∧ s2.rClosed = 1)
    (heq : endA5_code k1 s1 p1 = endA5_code k2 s2 p2) : k1 = k2 ∧ s1 = s2 ∧ p1 = p2 := by
  rcases s1 with ⟨pp1, q1, m1, rn1, rc1, rt1, h61, lb1, ox1, ag1, ar1⟩
  rcases s2 with ⟨pp2, q2, m2, rn2, rc2, rt2, h62, lb2, ox2, ag2, ar2⟩
  dsimp only at hpp1 hpp2 hp1 hp2 hrc1 hrc2 hrt1 hrt2 hh61 hh62 hlb1 hlb2 hox1 hox2 hag1 hag2 hp1_ok hp2_ok
  subst hrt1 hrt2 hh61 hh62 hlb1 hlb2
  have h1 := colIdx6_lt5 hpp1; have h2 := colIdx6_lt5 hpp2
  have h3 := colIdx6_lt5 hp1; have h4 := colIdx6_lt5 hp2
  have har1 := ar1.isLt; have har2 := ar2.isLt
  unfold endA5_code at heq
  rw [Nat.min_eq_left hk1, Nat.min_eq_left hk2] at heq
  dsimp only at heq
  set bm1 : Nat := if m1 then 1 else 0; have hbm1 : bm1 < 2 := by dsimp [bm1]; cases m1 <;> decide
  set bm2 : Nat := if m2 then 1 else 0; have hbm2 : bm2 < 2 := by dsimp [bm2]; cases m2 <;> decide
  set br1 : Nat := if rn1 then 1 else 0; have hbr1 : br1 < 2 := by dsimp [br1]; cases rn1 <;> decide
  set br2 : Nat := if rn2 then 1 else 0; have hbr2 : br2 < 2 := by dsimp [br2]; cases rn2 <;> decide
  set bx1 : Nat := if ox1.val = 0 then 0 else 1; have hbx1 : bx1 < 2 := by dsimp [bx1]; split_ifs <;> decide
  set bx2 : Nat := if ox2.val = 0 then 0 else 1; have hbx2 : bx2 < 2 := by dsimp [bx2]; split_ifs <;> decide
  set ba1 : Nat := (min ag1 2 + 1).toNat; have hba1 : ba1 < 4 := by omega
  set ba2 : Nat := (min ag2 2 + 1).toNat; have hba2 : ba2 < 4 := by omega
  set bp1 : Nat := if k1 < 16 ∧ rc1 = 1 then (if p1 then 1 else 0) else 0
  set bp2 : Nat := if k2 < 16 ∧ rc2 = 1 then (if p2 then 1 else 0) else 0
  have hbp1 : bp1 < 2 := by dsimp [bp1]; split_ifs <;> cases p1 <;> decide
  have hbp2 : bp2 < 2 := by dsimp [bp2]; split_ifs <;> cases p2 <;> decide
  have hk : k1 = k2 := by omega
  have hpp_i : colIdx6 pp1 = colIdx6 pp2 := by omega
  have hp_i : colIdx6 q1 = colIdx6 q2 := by omega
  have hbm : bm1 = bm2 := by omega
  have hbr : br1 = br2 := by omega
  have hrc : rc1 = rc2 := by omega
  have hbx : bx1 = bx2 := by omega
  have hba : ba1 = ba2 := by omega
  have har : ar1.val = ar2.val := by omega
  have hbp : bp1 = bp2 := by omega
  have hpp_eq := colIdx6_inj hpp_i; have hp_eq := colIdx6_inj hp_i
  have hm_eq : m1 = m2 := by cases m1 <;> cases m2 <;> simp_all [bm1, bm2]
  have hrn_eq : rn1 = rn2 := by cases rn1 <;> cases rn2 <;> simp_all [br1, br2]
  have hox_eq : ox1 = ox2 := Fin.ext (by rcases hox1 with h | h <;> rcases hox2 with h' | h' <;> simp_all [bx1, bx2])
  have hag_eq : ag1 = ag2 := by omega
  have har_eq : ar1 = ar2 := Fin.ext har
  have hp2_eq : p1 = p2 := by
    cases p1 <;> cases p2
    · rfl
    · have ⟨hka, hrb⟩ := hp2_ok rfl; subst hk; subst hrc; simp [bp1, bp2, hka, hrb] at hbp
    · have ⟨hka, hrb⟩ := hp1_ok rfl; subst hk; subst hrc; simp [bp1, bp2, hka, hrb] at hbp
    · rfl
  subst hk hpp_eq hp_eq hm_eq hrn_eq hrc hox_eq hag_eq har_eq hp2_eq
  exact ⟨rfl, rfl, rfl⟩

private lemma endA5_decode_state {k : Nat} {s : FrozenState} {p2 : Bool}
    (hlt : endA5_ctrl k (stripLB s) p2 < endA5_N)
    (hrc : s.rClosed ≤ 1) (hrt : s.rTele = 0) (hh6 : s.has60 = false) (hag : -1 ≤ s.age) :
    let cid := endA5_ctrl k (stripLB s) p2
    min k 24 = endA5_keffOf.get cid ∧ stripLB s = endA5_fsOf.get cid ∧
    (decide (min k 24 < 16) && decide (s.rClosed = 1) && p2) = endA5_p2Of.get cid := by
  unfold endA5_ctrl at hlt
  by_cases h3 : (stripLB s).prevPrev = .st3 ∨ (stripLB s).prev = .st3
  · simp [h3] at hlt
  · simp only [h3, ↓reduceIte] at hlt
    have hpp : (stripLB s).prevPrev ≠ .st3 := fun h => h3 (Or.inl h)
    have hq : (stripLB s).prev ≠ .st3 := fun h => h3 (Or.inr h)
    set cid := endA5_ctrlTree.get (endA5_code k (stripLB s) p2)
    have hcid_eq : endA5_ctrl k (stripLB s) p2 = cid := by unfold endA5_ctrl; simp [h3, cid]
    dsimp only; rw [hcid_eq]
    have hcd_lt := endA5_code_lt k (stripLB s) p2 hpp hq hrc (by unfold stripLB; dsimp; omega)
    have hinv := checkT16Inv_sound endA5_inv_ok hcd_lt hlt
    have hmeta := endA5_meta_of_lt hlt
    unfold endA5_checkNodeMeta at hmeta
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hmeta
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk_le, hpp'⟩, hp'⟩, hrc'⟩, hrt'⟩, hh6'⟩, hlb'⟩, hox'⟩, haglo'⟩, haghi'⟩, hp2'⟩, hceq'⟩, _⟩, _⟩, _⟩, _⟩ := hmeta
    set p2_eff : Bool := decide (min k 24 < 16) && decide (s.rClosed = 1) && p2
    have hcd_eq : endA5_code (min k 24) (stripLB s) p2_eff = endA5_code (endA5_keffOf.get cid) (endA5_fsOf.get cid) (endA5_p2Of.get cid) := by
      have hc1 : endA5_code (endA5_keffOf.get cid) (endA5_fsOf.get cid) (endA5_p2Of.get cid) = endA5_codeOf.get cid :=
        Nat.eq_of_beq_eq_true hceq'
      rw [hc1, hinv]; unfold endA5_code; simp only [Nat.min_eq_left (Nat.min_le_right k 24), p2_eff]
      dsimp only [stripLB]; by_cases h16 : k < 16 ∧ s.rClosed = 1 <;> simp [h16]
    exact endA5_code_inj (Nat.min_le_right _ _) hk_le hpp hpp' hq hp' hrc hrc' hrt hrt' hh6 hh6' rfl hlb'
      (by unfold stripLB; dsimp; split_ifs <;> simp) hox'
      (by unfold stripLB; dsimp; omega) ⟨haglo', haghi'⟩
      (fun h => by simp only [p2_eff, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1)
      (fun h => by rcases hp2' with hc | hok; exact absurd h (by simp [hc]); exact hok) hcd_eq

theorem endA5_init_dom (c1 : V10ColState) (h1 : c1 ≠ .st1L) (h3 : c1 ≠ .st3) :
    endA5_ctrl 0 (stripLB (frozenInit c1)) false < endA5_N ∧
    poolLeBool DP10.leBool (endA5_table.poolAt (endA5_ctrl 0 (stripLB (frozenInit c1)) false))
      (poolInitRunFromFrontier true false c1.hasL c1.qExt
        (DPEval.poolStepPlain13 1 true false false (initStartPool 0 true).1)) = true := by
  cases c1 with
  | st1L => exact absurd rfl h1
  | st3 => exact absurd rfl h3
  | st2 =>
    refine ⟨by decide, ?_⟩; rw [endA5_table, mkFixTableAdj_poolAt (by decide)]
    exact poolLeBool_dp10_of_wits (wits := [0]) (Eq.refl true)
  | st1R =>
    refine ⟨by decide, ?_⟩; rw [endA5_table, mkFixTableAdj_poolAt (by decide)]
    exact poolLeBool_dp10_of_wits (wits := [0]) (Eq.refl true)
  | st1X =>
    refine ⟨by decide, ?_⟩; rw [endA5_table, mkFixTableAdj_poolAt (by decide)]
    exact poolLeBool_dp10_of_wits (wits := [0]) (Eq.refl true)
  | st0 =>
    refine ⟨by decide, ?_⟩; rw [endA5_table, mkFixTableAdj_poolAt (by decide)]
    exact poolLeBool_dp10_of_wits (wits := [0]) (Eq.refl true)

theorem endA5_step_mem {k : Nat} {s s' : FrozenState} {c : V10ColState} {b : FrozenBranch} {p2 : Bool}
    (hlt : endA5_ctrl k (stripLB s) p2 < endA5_N) (hc : c ≠ .st3)
    (hrc : s.rClosed ≤ 1) (hrt : s.rTele = 0) (hh6 : s.has60 = false) (hag : -1 ≤ s.age)
    (htr : (b, s') ∈ frozenTransitions 1 s (k + 2) c) :
    let p2' := endA5_nextP2 s s' c b p2
    endA5_ctrl (k + 1) (stripLB s') p2' < endA5_N ∧
    (s'.rClosed ≤ 1 ∧ s'.rTele = 0 ∧ s'.has60 = false ∧ -1 ≤ s'.age) ∧
    (endA5_ctrl k (stripLB s) p2, endA5_ctrl (k + 1) (stripLB s') p2', b.params s c) ∈ endA5_table.edges := by
  obtain ⟨hk_eq, hs_eq, hp2_eq⟩ := endA5_decode_state hlt hrc hrt hh6 hag
  set cid := endA5_ctrl k (stripLB s) p2
  have hmeta := endA5_meta_of_lt hlt
  unfold endA5_checkNodeMeta at hmeta
  simp only [Bool.and_eq_true] at hmeta
  have hsteps := hmeta.1.1.1.2
  obtain ⟨b', s'', htr_sl, hpar_eq, hbud_eq, hsl_eq⟩ := frozenTransitions_stripLB_lift htr
  have htr' : (b', s'') ∈ frozenTransitions 1 (endA5_fsOf.get cid) (endA5_keffOf.get cid + 2) c := by
    rw [← hs_eq]
    by_cases hk24 : k < 24
    · rw [show endA5_keffOf.get cid = k by omega]; exact htr_sl
    · rw [show endA5_keffOf.get cid = 24 by omega]
      rw [frozenTransitions_ge5 1 (stripLB s) (k + 2) (by omega) c] at htr_sl
      rw [frozenTransitions_ge5 1 (stripLB s) 26 (by omega) c]
      exact htr_sl
  have h1 := List.all_eq_true.mp hsteps c (mem_allCols5 hc)
  have h2 := List.all_eq_true.mp h1 (b', s'') htr'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  have htot' := frozenTransition_budget htr
  have htot'' : s''.total = s'.total := by
    have := congrArg FrozenState.total hsl_eq; simpa only [stripLB_total] using this
  have hp2_ctrl : ∀ p_a p_b, (min (k + 1) 24 < 16 → p_a = p_b) →
      endA5_ctrl (k + 1) (stripLB s') p_a = endA5_ctrl (endA5_keffOf.get cid + 1) (stripLB s'') p_b := by
    intro pa pb hpab
    rw [hsl_eq]; unfold endA5_ctrl endA5_code
    have hmin : min (k + 1) 24 = min (endA5_keffOf.get cid + 1) 24 := by omega
    rw [hmin]; by_cases h16 : min (k + 1) 24 < 16
    · rw [← hmin, hpab h16]
    · simp [h16, ← hmin]
  have hinv' : s'.rClosed ≤ 1 ∧ s'.rTele = 0 ∧ s'.has60 = false ∧ -1 ≤ s'.age := by
    have hage' := frozenTransitions_age_ge_neg1 hag htr
    unfold frozenTransitions at htr; split_ifs at htr
    · simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at htr
      obtain ⟨b0, ⟨_, hbud0⟩, hpair⟩ := htr
      have hs' : s' = frozenNormalize 1 (frozenAdvance s (k + 2) c b0) := (Prod.mk.inj hpair).2.symm
      have hc1 := frozenNormalize_cap1_counters hbud0
      rw [hs']; exact ⟨hc1.2.2, hc1.1, hc1.2.1, hs' ▸ hage'⟩
    · simp at htr
  have hctrl_eq : endA5_ctrl (k + 1) (stripLB s') (endA5_nextP2 s s' c b p2) =
      endA5_ctrl (endA5_keffOf.get cid + 1) (stripLB s'') (endA5_nextP2 (endA5_fsOf.get cid) s'' c b' (endA5_p2Of.get cid)) := by
    apply hp2_ctrl; intro h16
    have hk16 : min k 24 < 16 := by omega
    unfold endA5_nextP2; rw [← hs_eq, htot'', hbud_eq, stripLB_total]
    have hox0 : ((stripLB s).inOneX.val = 0) ↔ (s.inOneX.val = 0) := by
      unfold stripLB; dsimp; split_ifs with hz <;> simp [hz]
    by_cases ht0 : s'.total = 0
    · simp [ht0]
    · by_cases ht01 : s.total = 0 ∧ s'.total = 1
      · simp only [ht01, hox0]; rfl
      · simp only [ht0, ht01, ↓reduceIte]
        have ht1' : s'.total = 1 := by
          obtain ⟨hrc', hrt', hh6', _⟩ := hinv'
          unfold FrozenState.total runDefect at ht0 ⊢; simp [hrt', hh6'] at ht0 ⊢; omega
        have hs_tot : s.total ≠ 0 := fun h0 => ht01 ⟨h0, ht1'⟩
        have hrc1 : s.rClosed = 1 := by
          unfold FrozenState.total runDefect at hs_tot; simp [hrt, hh6] at hs_tot; omega
        rw [← hp2_eq]; simp [hk16, hrc1]
  have hlt2 := hctrl_eq ▸ h2.1
  refine ⟨hlt2, hinv', ?_⟩
  rw [hctrl_eq]
  exact mkFixTableAdj_mem_edges hlt (by simpa only [← hs_eq, hpar_eq] using h2.2)

theorem endA5_close_h2 {k : Nat} {s : FrozenState} {fl : Bool} {p2 : Bool}
    (hlt : endA5_ctrl k (stripLB s) p2 < endA5_N) (hk : 1 ≤ k)
    (hrc : s.rClosed = 0) (hrt : s.rTele = 0) (hh6 : s.has60 = false) (hag : -1 ≤ s.age)
    (hfl : fl = s.rightFree (k + 1)) (hmiss : endH2Canon .a5 fl (k + 4) = none) :
    closeJuncPoolNonNeg (.std (poolExtractRunToFrontier true s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged s.prev.is3 false 0
      (endA5_table.poolAt (endA5_ctrl k (stripLB s) p2)))) true 0 = true := by
  obtain ⟨hk_eq, hs_eq, _⟩ := endA5_decode_state hlt (by omega) hrt hh6 hag
  set cid := endA5_ctrl k (stripLB s) p2
  have hmeta := endA5_meta_of_lt hlt
  unfold endA5_checkNodeMeta at hmeta; simp only [Bool.and_eq_true] at hmeta
  have hcl := hmeta.1.1.2
  have htot0 : s.total = 0 := by unfold FrozenState.total runDefect; simp [hrc, hrt, hh6]
  have hrf_eq : (decide ((stripLB s).prev = .st2) && (decide ((stripLB s).total = 0) || decide (2 ≤ (stripLB s).age))) = fl := by
    rw [hfl]; unfold FrozenState.rightFree; rw [decide_eq_true (show 2 ≤ k + 1 by omega), Bool.true_and, stripLB_total, htot0]; simp [stripLB]
  have hcond : (1 ≤ endA5_keffOf.get cid ∧ (endA5_fsOf.get cid).total = 0 ∧ (endA5_keffOf.get cid = 24 ∨
      endH2Canon .a5 (decide ((endA5_fsOf.get cid).prev = .st2) && (decide ((endA5_fsOf.get cid).total = 0) || decide (2 ≤ (endA5_fsOf.get cid).age))) (endA5_keffOf.get cid + 4) = none)) ∨
      (1 ≤ endA5_keffOf.get cid ∧ (endA5_keffOf.get cid = 24 ∨ (endH3SetCanon .a5 (endA5_keffOf.get cid + 4) = none ∧ endH3ClsCanon .a5 (endA5_clsOf (endA5_fsOf.get cid) (endA5_p2Of.get cid)) (endA5_keffOf.get cid + 4) = none))) := by
    left; refine ⟨by omega, by rw [← hs_eq, stripLB_total]; exact htot0, ?_⟩
    by_cases hk24 : 24 ≤ k
    · left; omega
    · right; rw [show endA5_keffOf.get cid = k by omega, ← hs_eq, hrf_eq]; exact hmiss
  split_ifs at hcl
  rw [endA5_table, mkFixTableAdj_poolAt hlt]
  have hpp : s.prevPrev.hasR = (endA5_fsOf.get cid).prevPrev.hasR := by rw [← hs_eq]; rfl
  have hpR : s.prev.hasR = (endA5_fsOf.get cid).prev.hasR := by rw [← hs_eq]; rfl
  have hpL : s.prev.hasL = (endA5_fsOf.get cid).prev.hasL := by rw [← hs_eq]; rfl
  have hm : s.merged = (endA5_fsOf.get cid).merged := by rw [← hs_eq]; rfl
  have h3 : s.prev.is3 = (endA5_fsOf.get cid).prev.is3 := by rw [← hs_eq]; rfl
  rw [hpp, hpR, hpL, hm, h3]
  exact closeJuncPoolNonNeg_extractFrontier_of_wits hcl

theorem endA5_close_h3 {k : Nat} {s : FrozenState} {cls : H3Cls} {p2 : Bool}
    (hlt : endA5_ctrl k (stripLB s) p2 < endA5_N) (hk : 1 ≤ k)
    (hrc : s.rClosed ≤ 1) (hrt : s.rTele = 0) (hh6 : s.has60 = false) (hag : -1 ≤ s.age)
    (hcls : cls = endA5_clsOf s p2)
    (hmissSet : endH3SetCanon .a5 (k + 4) = none) (hmissCls : endH3ClsCanon .a5 cls (k + 4) = none) :
    closeJuncPoolNonNeg (.std (poolExtractRunToFrontier true s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged s.prev.is3 false 0
      (endA5_table.poolAt (endA5_ctrl k (stripLB s) p2)))) true 0 = true := by
  obtain ⟨hk_eq, hs_eq, hp2_eq⟩ := endA5_decode_state hlt hrc hrt hh6 hag
  set cid := endA5_ctrl k (stripLB s) p2
  have hmeta := endA5_meta_of_lt hlt
  unfold endA5_checkNodeMeta at hmeta; simp only [Bool.and_eq_true] at hmeta
  have hcl := hmeta.1.1.2
  have hcond : (1 ≤ endA5_keffOf.get cid ∧ (endA5_fsOf.get cid).total = 0 ∧ (endA5_keffOf.get cid = 24 ∨
      endH2Canon .a5 (decide ((endA5_fsOf.get cid).prev = .st2) && (decide ((endA5_fsOf.get cid).total = 0) || decide (2 ≤ (endA5_fsOf.get cid).age))) (endA5_keffOf.get cid + 4) = none)) ∨
      (1 ≤ endA5_keffOf.get cid ∧ (endA5_keffOf.get cid = 24 ∨ (endH3SetCanon .a5 (endA5_keffOf.get cid + 4) = none ∧ endH3ClsCanon .a5 (endA5_clsOf (endA5_fsOf.get cid) (endA5_p2Of.get cid)) (endA5_keffOf.get cid + 4) = none))) := by
    right; refine ⟨by omega, ?_⟩
    by_cases hk24 : 24 ≤ k
    · left; omega
    · right
      have hkk : endA5_keffOf.get cid = k := by omega
      rw [hkk]; refine ⟨hmissSet, ?_⟩
      have hk16 : k < 16 := by
        by_contra hge
        have hcases : k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [endH3SetCanon, endH3SetTable, v10Lookup] at hmissSet
      have hcls_eq : endA5_clsOf (endA5_fsOf.get cid) (endA5_p2Of.get cid) = cls := by
        rw [hcls, ← hs_eq, ← hp2_eq]; unfold endA5_clsOf
        have htot_eq : (stripLB s).total = s.total := stripLB_total s
        have hage2 : (2 ≤ (stripLB s).age) ↔ (2 ≤ s.age) := by unfold stripLB; dsimp; omega
        have hage1 : ((stripLB s).age = 1) ↔ (s.age = 1) := by unfold stripLB; dsimp; omega
        have htot_rc : s.total = s.rClosed := by unfold FrozenState.total runDefect; simp [hrt, hh6]
        by_cases hrc0 : s.rClosed = 0
        · simp [htot_eq, htot_rc, hrc0]
        · have hrc1 : s.rClosed = 1 := by omega
          have hmin16 : min k 24 < 16 := by omega
          have hd2 : decide (2 ≤ (stripLB s).age) = decide (2 ≤ s.age) := decide_eq_decide.mpr hage2
          have hd1 : decide ((stripLB s).age = 1) = decide (s.age = 1) := decide_eq_decide.mpr hage1
          rw [htot_eq, htot_rc, hd2, hd1]; simp [hrc1, hmin16, stripLB]
      rw [hcls_eq]; exact hmissCls
  split_ifs at hcl
  rw [endA5_table, mkFixTableAdj_poolAt hlt]
  have hpp : s.prevPrev.hasR = (endA5_fsOf.get cid).prevPrev.hasR := by rw [← hs_eq]; rfl
  have hpR : s.prev.hasR = (endA5_fsOf.get cid).prev.hasR := by rw [← hs_eq]; rfl
  have hpL : s.prev.hasL = (endA5_fsOf.get cid).prev.hasL := by rw [← hs_eq]; rfl
  have hm : s.merged = (endA5_fsOf.get cid).merged := by rw [← hs_eq]; rfl
  have h3 : s.prev.is3 = (endA5_fsOf.get cid).prev.is3 := by rw [← hs_eq]; rfl
  rw [hpp, hpR, hpL, hm, h3]
  exact closeJuncPoolNonNeg_extractFrontier_of_wits hcl

theorem endA5_close_de5 {k : Nat} {s : FrozenState} {p2 : Bool}
    (hlt : endA5_ctrl k (stripLB s) p2 < endA5_N) (hk : 1 ≤ k)
    (hrc : s.rClosed = 0) (hrt : s.rTele = 0) (hh6 : s.has60 = false) (hag : -1 ≤ s.age)
    (hmiss : doubleEndCanon true true (k + 2) = none) :
    closeJuncPoolNonNeg (.std (DPEval.poolStepPlain13 0 true true false
      (poolExtractRunToFrontier true s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged s.prev.is3 false 1
        (endA5_table.poolAt (endA5_ctrl k (stripLB s) p2))))) true 0 = true := by
  obtain ⟨hk_eq, hs_eq, _⟩ := endA5_decode_state hlt (by omega) hrt hh6 hag
  set cid := endA5_ctrl k (stripLB s) p2
  have hmeta := endA5_meta_of_lt hlt
  unfold endA5_checkNodeMeta at hmeta; simp only [Bool.and_eq_true] at hmeta
  have hcl := hmeta.1.2
  have htot0 : s.total = 0 := by unfold FrozenState.total runDefect; simp [hrc, hrt, hh6]
  have hcond : 1 ≤ endA5_keffOf.get cid ∧ (endA5_fsOf.get cid).total = 0 ∧ (endA5_keffOf.get cid = 24 ∨
      doubleEndCanon true true (endA5_keffOf.get cid + 2) = none) := by
    refine ⟨by omega, by rw [← hs_eq, stripLB_total]; exact htot0, ?_⟩
    by_cases hk24 : 24 ≤ k
    · left; omega
    · right; rw [show endA5_keffOf.get cid = k by omega]; exact hmiss
  split_ifs at hcl
  rw [endA5_table, mkFixTableAdj_poolAt hlt]
  have hpp : s.prevPrev.hasR = (endA5_fsOf.get cid).prevPrev.hasR := by rw [← hs_eq]; rfl
  have hpR : s.prev.hasR = (endA5_fsOf.get cid).prev.hasR := by rw [← hs_eq]; rfl
  have hpL : s.prev.hasL = (endA5_fsOf.get cid).prev.hasL := by rw [← hs_eq]; rfl
  have hm : s.merged = (endA5_fsOf.get cid).merged := by rw [← hs_eq]; rfl
  have h3 : s.prev.is3 = (endA5_fsOf.get cid).prev.is3 := by rw [← hs_eq]; rfl
  rw [hpp, hpR, hpL, hm, h3]
  exact closeJuncPoolNonNeg_stepPlain_extractFrontier_of_wits hcl

theorem endA5_close_dent {k : Nat} {s : FrozenState} {p2 : Bool}
    (hlt : endA5_ctrl k (stripLB s) p2 < endA5_N) (hk : 1 ≤ k)
    (hrc : s.rClosed = 0) (hrt : s.rTele = 0) (hh6 : s.has60 = false) (hag : -1 ≤ s.age)
    (hmiss : doubleEndCanon true false (k + 2) = none) :
    closeJuncPoolNonNeg (.std (DPEval.poolStepPlain13 0 false true false
      (poolExtractRunToFrontier true s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged s.prev.is3 false 1
        (endA5_table.poolAt (endA5_ctrl k (stripLB s) p2))))) false 0 = true := by
  obtain ⟨hk_eq, hs_eq, _⟩ := endA5_decode_state hlt (by omega) hrt hh6 hag
  set cid := endA5_ctrl k (stripLB s) p2
  have hmeta := endA5_meta_of_lt hlt
  unfold endA5_checkNodeMeta at hmeta; simp only [Bool.and_eq_true] at hmeta
  have hcl := hmeta.2
  have htot0 : s.total = 0 := by unfold FrozenState.total runDefect; simp [hrc, hrt, hh6]
  have hcond : 1 ≤ endA5_keffOf.get cid ∧ (endA5_fsOf.get cid).total = 0 ∧ (endA5_keffOf.get cid = 24 ∨
      doubleEndCanon true false (endA5_keffOf.get cid + 2) = none) := by
    refine ⟨by omega, by rw [← hs_eq, stripLB_total]; exact htot0, ?_⟩
    by_cases hk24 : 24 ≤ k
    · left; omega
    · right; rw [show endA5_keffOf.get cid = k by omega]; exact hmiss
  split_ifs at hcl
  rw [endA5_table, mkFixTableAdj_poolAt hlt]
  have hpp : s.prevPrev.hasR = (endA5_fsOf.get cid).prevPrev.hasR := by rw [← hs_eq]; rfl
  have hpR : s.prev.hasR = (endA5_fsOf.get cid).prev.hasR := by rw [← hs_eq]; rfl
  have hpL : s.prev.hasL = (endA5_fsOf.get cid).prev.hasL := by rw [← hs_eq]; rfl
  have hm : s.merged = (endA5_fsOf.get cid).merged := by rw [← hs_eq]; rfl
  have h3 : s.prev.is3 = (endA5_fsOf.get cid).prev.is3 := by rw [← hs_eq]; rfl
  rw [hpp, hpR, hpL, hm, h3]
  exact closeJuncPoolNonNeg_stepPlain_extractFrontier_of_wits hcl

/-! ## Section: `endAnt` (`ant`) `closedOK`, `init_dom`, `step_mem`, and 1-Witness Closures -/

theorem endAnt_closedOK : endAnt_table.closedOK = true := by
  apply mkFixTableAdj_closedOK_of_nodes
  intro c1 hc1
  by_cases h0 : c1 < 302
  · exact checkAdjChunk_sound endAnt_chk_0 c1 (by omega) h0 hc1
  by_cases h1 : c1 < 441
  · exact checkAdjChunk_sound endAnt_chk_1 c1 (by omega) h1 hc1
  by_cases h2 : c1 < 530
  · exact checkAdjChunk_sound endAnt_chk_2 c1 (by omega) h2 hc1
  by_cases h3 : c1 < 601
  · exact checkAdjChunk_sound endAnt_chk_3 c1 (by omega) h3 hc1
  by_cases h4 : c1 < 648
  · exact checkAdjChunk_sound endAnt_chk_4 c1 (by omega) h4 hc1
  by_cases h5 : c1 < 701
  · exact checkAdjChunk_sound endAnt_chk_5 c1 (by omega) h5 hc1
  by_cases h6 : c1 < 744
  · exact checkAdjChunk_sound endAnt_chk_6 c1 (by omega) h6 hc1
  by_cases h7 : c1 < 794
  · exact checkAdjChunk_sound endAnt_chk_7 c1 (by omega) h7 hc1
  by_cases h8 : c1 < 830
  · exact checkAdjChunk_sound endAnt_chk_8 c1 (by omega) h8 hc1
  by_cases h9 : c1 < 872
  · exact checkAdjChunk_sound endAnt_chk_9 c1 (by omega) h9 hc1
  by_cases h10 : c1 < 899
  · exact checkAdjChunk_sound endAnt_chk_10 c1 (by omega) h10 hc1
  by_cases h11 : c1 < 932
  · exact checkAdjChunk_sound endAnt_chk_11 c1 (by omega) h11 hc1
  by_cases h12 : c1 < 969
  · exact checkAdjChunk_sound endAnt_chk_12 c1 (by omega) h12 hc1
  by_cases h13 : c1 < 998
  · exact checkAdjChunk_sound endAnt_chk_13 c1 (by omega) h13 hc1
  by_cases h14 : c1 < 1026
  · exact checkAdjChunk_sound endAnt_chk_14 c1 (by omega) h14 hc1
  by_cases h15 : c1 < 1066
  · exact checkAdjChunk_sound endAnt_chk_15 c1 (by omega) h15 hc1
  by_cases h16 : c1 < 1095
  · exact checkAdjChunk_sound endAnt_chk_16 c1 (by omega) h16 hc1
  by_cases h17 : c1 < 1102
  · exact checkAdjChunk_sound endAnt_chk_17 c1 (by omega) h17 hc1
  by_cases h18 : c1 < 1136
  · exact checkAdjChunk_sound endAnt_chk_18 c1 (by omega) h18 hc1
  by_cases h19 : c1 < 1170
  · exact checkAdjChunk_sound endAnt_chk_19 c1 (by omega) h19 hc1
  by_cases h20 : c1 < 1196
  · exact checkAdjChunk_sound endAnt_chk_20 c1 (by omega) h20 hc1
  by_cases h21 : c1 < 1212
  · exact checkAdjChunk_sound endAnt_chk_21 c1 (by omega) h21 hc1
  by_cases h22 : c1 < 1242
  · exact checkAdjChunk_sound endAnt_chk_22 c1 (by omega) h22 hc1
  by_cases h23 : c1 < 1272
  · exact checkAdjChunk_sound endAnt_chk_23 c1 (by omega) h23 hc1
  by_cases h24 : c1 < 1295
  · exact checkAdjChunk_sound endAnt_chk_24 c1 (by omega) h24 hc1
  by_cases h25 : c1 < 1304
  · exact checkAdjChunk_sound endAnt_chk_25 c1 (by omega) h25 hc1
  by_cases h26 : c1 < 1337
  · exact checkAdjChunk_sound endAnt_chk_26 c1 (by omega) h26 hc1
  by_cases h27 : c1 < 1364
  · exact checkAdjChunk_sound endAnt_chk_27 c1 (by omega) h27 hc1
  by_cases h28 : c1 < 1372
  · exact checkAdjChunk_sound endAnt_chk_28 c1 (by omega) h28 hc1
  by_cases h29 : c1 < 1400
  · exact checkAdjChunk_sound endAnt_chk_29 c1 (by omega) h29 hc1
  by_cases h30 : c1 < 1427
  · exact checkAdjChunk_sound endAnt_chk_30 c1 (by omega) h30 hc1
  by_cases h31 : c1 < 1441
  · exact checkAdjChunk_sound endAnt_chk_31 c1 (by omega) h31 hc1
  by_cases h32 : c1 < 1458
  · exact checkAdjChunk_sound endAnt_chk_32 c1 (by omega) h32 hc1
  by_cases h33 : c1 < 1483
  · exact checkAdjChunk_sound endAnt_chk_33 c1 (by omega) h33 hc1
  by_cases h34 : c1 < 1505
  · exact checkAdjChunk_sound endAnt_chk_34 c1 (by omega) h34 hc1
  by_cases h35 : c1 < 1515
  · exact checkAdjChunk_sound endAnt_chk_35 c1 (by omega) h35 hc1
  by_cases h36 : c1 < 1539
  · exact checkAdjChunk_sound endAnt_chk_36 c1 (by omega) h36 hc1
  by_cases h37 : c1 < 1565
  · exact checkAdjChunk_sound endAnt_chk_37 c1 (by omega) h37 hc1
  by_cases h38 : c1 < 1584
  · exact checkAdjChunk_sound endAnt_chk_38 c1 (by omega) h38 hc1
  by_cases h39 : c1 < 1591
  · exact checkAdjChunk_sound endAnt_chk_39 c1 (by omega) h39 hc1
  by_cases h40 : c1 < 1617
  · exact checkAdjChunk_sound endAnt_chk_40 c1 (by omega) h40 hc1
  by_cases h41 : c1 < 1638
  · exact checkAdjChunk_sound endAnt_chk_41 c1 (by omega) h41 hc1
  by_cases h42 : c1 < 1656
  · exact checkAdjChunk_sound endAnt_chk_42 c1 (by omega) h42 hc1
  by_cases h43 : c1 < 1660
  · exact checkAdjChunk_sound endAnt_chk_43 c1 (by omega) h43 hc1
  by_cases h44 : c1 < 1683
  · exact checkAdjChunk_sound endAnt_chk_44 c1 (by omega) h44 hc1
  by_cases h45 : c1 < 1707
  · exact checkAdjChunk_sound endAnt_chk_45 c1 (by omega) h45 hc1
  by_cases h46 : c1 < 1724
  · exact checkAdjChunk_sound endAnt_chk_46 c1 (by omega) h46 hc1
  by_cases h47 : c1 < 1732
  · exact checkAdjChunk_sound endAnt_chk_47 c1 (by omega) h47 hc1
  by_cases h48 : c1 < 1754
  · exact checkAdjChunk_sound endAnt_chk_48 c1 (by omega) h48 hc1
  by_cases h49 : c1 < 1772
  · exact checkAdjChunk_sound endAnt_chk_49 c1 (by omega) h49 hc1
  by_cases h50 : c1 < 1791
  · exact checkAdjChunk_sound endAnt_chk_50 c1 (by omega) h50 hc1
  by_cases h51 : c1 < 1801
  · exact checkAdjChunk_sound endAnt_chk_51 c1 (by omega) h51 hc1
  by_cases h52 : c1 < 1808
  · exact checkAdjChunk_sound endAnt_chk_52 c1 (by omega) h52 hc1
  by_cases h53 : c1 < 1835
  · exact checkAdjChunk_sound endAnt_chk_53 c1 (by omega) h53 hc1
  by_cases h54 : c1 < 1859
  · exact checkAdjChunk_sound endAnt_chk_54 c1 (by omega) h54 hc1
  by_cases h55 : c1 < 1873
  · exact checkAdjChunk_sound endAnt_chk_55 c1 (by omega) h55 hc1
  by_cases h56 : c1 < 1885
  · exact checkAdjChunk_sound endAnt_chk_56 c1 (by omega) h56 hc1
  by_cases h57 : c1 < 1907
  · exact checkAdjChunk_sound endAnt_chk_57 c1 (by omega) h57 hc1
  by_cases h58 : c1 < 1931
  · exact checkAdjChunk_sound endAnt_chk_58 c1 (by omega) h58 hc1
  by_cases h59 : c1 < 1945
  · exact checkAdjChunk_sound endAnt_chk_59 c1 (by omega) h59 hc1
  exact checkAdjChunk_sound endAnt_chk_60 c1 (by omega) hc1 hc1

private lemma endAnt_meta_of_lt {cid : Nat} (hc : cid < endAnt_N) : endAnt_checkNodeMeta cid = true := by
  by_cases h0 : cid < 75
  · exact checkRangeAll_sound endAnt_meta_chk_0 (by omega) h0
  by_cases h1 : cid < 150
  · exact checkRangeAll_sound endAnt_meta_chk_1 (by omega) h1
  by_cases h2 : cid < 225
  · exact checkRangeAll_sound endAnt_meta_chk_2 (by omega) h2
  by_cases h3 : cid < 300
  · exact checkRangeAll_sound endAnt_meta_chk_3 (by omega) h3
  by_cases h4 : cid < 375
  · exact checkRangeAll_sound endAnt_meta_chk_4 (by omega) h4
  by_cases h5 : cid < 450
  · exact checkRangeAll_sound endAnt_meta_chk_5 (by omega) h5
  by_cases h6 : cid < 525
  · exact checkRangeAll_sound endAnt_meta_chk_6 (by omega) h6
  by_cases h7 : cid < 600
  · exact checkRangeAll_sound endAnt_meta_chk_7 (by omega) h7
  by_cases h8 : cid < 675
  · exact checkRangeAll_sound endAnt_meta_chk_8 (by omega) h8
  by_cases h9 : cid < 750
  · exact checkRangeAll_sound endAnt_meta_chk_9 (by omega) h9
  by_cases h10 : cid < 825
  · exact checkRangeAll_sound endAnt_meta_chk_10 (by omega) h10
  by_cases h11 : cid < 900
  · exact checkRangeAll_sound endAnt_meta_chk_11 (by omega) h11
  by_cases h12 : cid < 975
  · exact checkRangeAll_sound endAnt_meta_chk_12 (by omega) h12
  by_cases h13 : cid < 1050
  · exact checkRangeAll_sound endAnt_meta_chk_13 (by omega) h13
  by_cases h14 : cid < 1125
  · exact checkRangeAll_sound endAnt_meta_chk_14 (by omega) h14
  by_cases h15 : cid < 1200
  · exact checkRangeAll_sound endAnt_meta_chk_15 (by omega) h15
  by_cases h16 : cid < 1275
  · exact checkRangeAll_sound endAnt_meta_chk_16 (by omega) h16
  by_cases h17 : cid < 1350
  · exact checkRangeAll_sound endAnt_meta_chk_17 (by omega) h17
  by_cases h18 : cid < 1425
  · exact checkRangeAll_sound endAnt_meta_chk_18 (by omega) h18
  by_cases h19 : cid < 1500
  · exact checkRangeAll_sound endAnt_meta_chk_19 (by omega) h19
  by_cases h20 : cid < 1575
  · exact checkRangeAll_sound endAnt_meta_chk_20 (by omega) h20
  by_cases h21 : cid < 1650
  · exact checkRangeAll_sound endAnt_meta_chk_21 (by omega) h21
  by_cases h22 : cid < 1725
  · exact checkRangeAll_sound endAnt_meta_chk_22 (by omega) h22
  by_cases h23 : cid < 1800
  · exact checkRangeAll_sound endAnt_meta_chk_23 (by omega) h23
  by_cases h24 : cid < 1875
  · exact checkRangeAll_sound endAnt_meta_chk_24 (by omega) h24
  exact checkRangeAll_sound endAnt_meta_chk_25 (by omega) hc

private lemma endAnt_code_lt (k : Nat) (s : FrozenState) (p2 : Bool)
    (hp : s.prevPrev ≠ .st3) (hq : s.prev ≠ .st3) (hrc : s.rClosed ≤ 1)
    (hag : -1 ≤ s.age) :
    endAnt_code k s p2 < 240000 := by
  unfold endAnt_code
  have h1 := colIdx6_lt5 hp; have h2 := colIdx6_lt5 hq
  have h3 := s.atR.isLt
  have hag' : (min s.age 2 + 1).toNat < 4 := by omega
  set bm : Nat := if s.merged then 1 else 0; have hbm : bm < 2 := by dsimp [bm]; cases s.merged <;> decide
  set br : Nat := if s.reqNext then 1 else 0; have hbr : br < 2 := by dsimp [br]; cases s.reqNext <;> decide
  set box : Nat := if s.inOneX.val = 0 then 0 else 1; have hbox : box < 2 := by dsimp [box]; split_ifs <;> decide
  set bp2 : Nat := if min k 24 < 16 ∧ s.rClosed = 1 then (if p2 then 1 else 0) else 0
  have hbp2 : bp2 < 2 := by dsimp [bp2]; split_ifs <;> cases p2 <;> decide
  dsimp only; omega

private lemma endAnt_code_inj {k1 k2 : Nat} {s1 s2 : FrozenState} {p1 p2 : Bool}
    (hk1 : k1 ≤ 24) (hk2 : k2 ≤ 24)
    (hpp1 : s1.prevPrev ≠ .st3) (hpp2 : s2.prevPrev ≠ .st3)
    (hp1 : s1.prev ≠ .st3) (hp2 : s2.prev ≠ .st3)
    (hrc1 : s1.rClosed ≤ 1) (hrc2 : s2.rClosed ≤ 1)
    (hrt1 : s1.rTele = 0) (hrt2 : s2.rTele = 0)
    (hh61 : s1.has60 = false) (hh62 : s2.has60 = false)
    (hlb1 : s1.leftBusy = false) (hlb2 : s2.leftBusy = false)
    (hox1 : s1.inOneX.val = 0 ∨ s1.inOneX.val = 2) (hox2 : s2.inOneX.val = 0 ∨ s2.inOneX.val = 2)
    (hag1 : -1 ≤ s1.age ∧ s1.age ≤ 2) (hag2 : -1 ≤ s2.age ∧ s2.age ≤ 2)
    (hp1_ok : p1 = true → k1 < 16 ∧ s1.rClosed = 1) (hp2_ok : p2 = true → k2 < 16 ∧ s2.rClosed = 1)
    (heq : endAnt_code k1 s1 p1 = endAnt_code k2 s2 p2) : k1 = k2 ∧ s1 = s2 ∧ p1 = p2 := by
  rcases s1 with ⟨pp1, q1, m1, rn1, rc1, rt1, h61, lb1, ox1, ag1, ar1⟩
  rcases s2 with ⟨pp2, q2, m2, rn2, rc2, rt2, h62, lb2, ox2, ag2, ar2⟩
  dsimp only at hpp1 hpp2 hp1 hp2 hrc1 hrc2 hrt1 hrt2 hh61 hh62 hlb1 hlb2 hox1 hox2 hag1 hag2 hp1_ok hp2_ok
  subst hrt1 hrt2 hh61 hh62 hlb1 hlb2
  have h1 := colIdx6_lt5 hpp1; have h2 := colIdx6_lt5 hpp2
  have h3 := colIdx6_lt5 hp1; have h4 := colIdx6_lt5 hp2
  have har1 := ar1.isLt; have har2 := ar2.isLt
  unfold endAnt_code at heq
  rw [Nat.min_eq_left hk1, Nat.min_eq_left hk2] at heq
  dsimp only at heq
  set bm1 : Nat := if m1 then 1 else 0; have hbm1 : bm1 < 2 := by dsimp [bm1]; cases m1 <;> decide
  set bm2 : Nat := if m2 then 1 else 0; have hbm2 : bm2 < 2 := by dsimp [bm2]; cases m2 <;> decide
  set br1 : Nat := if rn1 then 1 else 0; have hbr1 : br1 < 2 := by dsimp [br1]; cases rn1 <;> decide
  set br2 : Nat := if rn2 then 1 else 0; have hbr2 : br2 < 2 := by dsimp [br2]; cases rn2 <;> decide
  set bx1 : Nat := if ox1.val = 0 then 0 else 1; have hbx1 : bx1 < 2 := by dsimp [bx1]; split_ifs <;> decide
  set bx2 : Nat := if ox2.val = 0 then 0 else 1; have hbx2 : bx2 < 2 := by dsimp [bx2]; split_ifs <;> decide
  set ba1 : Nat := (min ag1 2 + 1).toNat; have hba1 : ba1 < 4 := by omega
  set ba2 : Nat := (min ag2 2 + 1).toNat; have hba2 : ba2 < 4 := by omega
  set bp1 : Nat := if k1 < 16 ∧ rc1 = 1 then (if p1 then 1 else 0) else 0
  set bp2 : Nat := if k2 < 16 ∧ rc2 = 1 then (if p2 then 1 else 0) else 0
  have hbp1 : bp1 < 2 := by dsimp [bp1]; split_ifs <;> cases p1 <;> decide
  have hbp2 : bp2 < 2 := by dsimp [bp2]; split_ifs <;> cases p2 <;> decide
  have hk : k1 = k2 := by omega
  have hpp_i : colIdx6 pp1 = colIdx6 pp2 := by omega
  have hp_i : colIdx6 q1 = colIdx6 q2 := by omega
  have hbm : bm1 = bm2 := by omega
  have hbr : br1 = br2 := by omega
  have hrc : rc1 = rc2 := by omega
  have hbx : bx1 = bx2 := by omega
  have hba : ba1 = ba2 := by omega
  have har : ar1.val = ar2.val := by omega
  have hbp : bp1 = bp2 := by omega
  have hpp_eq := colIdx6_inj hpp_i; have hp_eq := colIdx6_inj hp_i
  have hm_eq : m1 = m2 := by cases m1 <;> cases m2 <;> simp_all [bm1, bm2]
  have hrn_eq : rn1 = rn2 := by cases rn1 <;> cases rn2 <;> simp_all [br1, br2]
  have hox_eq : ox1 = ox2 := Fin.ext (by rcases hox1 with h | h <;> rcases hox2 with h' | h' <;> simp_all [bx1, bx2])
  have hag_eq : ag1 = ag2 := by omega
  have har_eq : ar1 = ar2 := Fin.ext har
  have hp2_eq : p1 = p2 := by
    cases p1 <;> cases p2
    · rfl
    · have ⟨hka, hrb⟩ := hp2_ok rfl; subst hk; subst hrc; simp [bp1, bp2, hka, hrb] at hbp
    · have ⟨hka, hrb⟩ := hp1_ok rfl; subst hk; subst hrc; simp [bp1, bp2, hka, hrb] at hbp
    · rfl
  subst hk hpp_eq hp_eq hm_eq hrn_eq hrc hox_eq hag_eq har_eq hp2_eq
  exact ⟨rfl, rfl, rfl⟩

private lemma endAnt_decode_state {k : Nat} {s : FrozenState} {p2 : Bool}
    (hlt : endAnt_ctrl k (stripLB s) p2 < endAnt_N)
    (hrc : s.rClosed ≤ 1) (hrt : s.rTele = 0) (hh6 : s.has60 = false) (hag : -1 ≤ s.age) :
    let cid := endAnt_ctrl k (stripLB s) p2
    min k 24 = endAnt_keffOf.get cid ∧ stripLB s = endAnt_fsOf.get cid ∧
    (decide (min k 24 < 16) && decide (s.rClosed = 1) && p2) = endAnt_p2Of.get cid := by
  unfold endAnt_ctrl at hlt
  by_cases h3 : (stripLB s).prevPrev = .st3 ∨ (stripLB s).prev = .st3
  · simp [h3] at hlt
  · simp only [h3, ↓reduceIte] at hlt
    have hpp : (stripLB s).prevPrev ≠ .st3 := fun h => h3 (Or.inl h)
    have hq : (stripLB s).prev ≠ .st3 := fun h => h3 (Or.inr h)
    set cid := endAnt_ctrlTree.get (endAnt_code k (stripLB s) p2)
    have hcid_eq : endAnt_ctrl k (stripLB s) p2 = cid := by unfold endAnt_ctrl; simp [h3, cid]
    dsimp only; rw [hcid_eq]
    have hcd_lt := endAnt_code_lt k (stripLB s) p2 hpp hq hrc (by unfold stripLB; dsimp; omega)
    have hinv := checkT16Inv_sound endAnt_inv_ok hcd_lt hlt
    have hmeta := endAnt_meta_of_lt hlt
    unfold endAnt_checkNodeMeta at hmeta
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hmeta
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk_le, hpp'⟩, hp'⟩, hrc'⟩, hrt'⟩, hh6'⟩, hlb'⟩, hox'⟩, haglo'⟩, haghi'⟩, hp2'⟩, hceq'⟩, _⟩, _⟩, _⟩, _⟩ := hmeta
    set p2_eff : Bool := decide (min k 24 < 16) && decide (s.rClosed = 1) && p2
    have hcd_eq : endAnt_code (min k 24) (stripLB s) p2_eff = endAnt_code (endAnt_keffOf.get cid) (endAnt_fsOf.get cid) (endAnt_p2Of.get cid) := by
      have hc1 : endAnt_code (endAnt_keffOf.get cid) (endAnt_fsOf.get cid) (endAnt_p2Of.get cid) = endAnt_codeOf.get cid :=
        Nat.eq_of_beq_eq_true hceq'
      rw [hc1, hinv]; unfold endAnt_code; simp only [Nat.min_eq_left (Nat.min_le_right k 24), p2_eff]
      dsimp only [stripLB]; by_cases h16 : k < 16 ∧ s.rClosed = 1 <;> simp [h16]
    exact endAnt_code_inj (Nat.min_le_right _ _) hk_le hpp hpp' hq hp' hrc hrc' hrt hrt' hh6 hh6' rfl hlb'
      (by unfold stripLB; dsimp; split_ifs <;> simp) hox'
      (by unfold stripLB; dsimp; omega) ⟨haglo', haghi'⟩
      (fun h => by simp only [p2_eff, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1)
      (fun h => by rcases hp2' with hc | hok; exact absurd h (by simp [hc]); exact hok) hcd_eq

theorem endAnt_init_dom (c1 : V10ColState) (h1 : c1 ≠ .st1L) (h3 : c1 ≠ .st3) :
    endAnt_ctrl 0 (stripLB (frozenInit c1)) false < endAnt_N ∧
    poolLeBool DP10.leBool (endAnt_table.poolAt (endAnt_ctrl 0 (stripLB (frozenInit c1)) false))
      (poolInitRunFromFrontier false false c1.hasL c1.qExt
        (DPEval.poolStepPlain13 1 false false false (initStartPool 0 false).1)) = true := by
  cases c1 with
  | st1L => exact absurd rfl h1
  | st3 => exact absurd rfl h3
  | st2 =>
    refine ⟨by decide, ?_⟩; rw [endAnt_table, mkFixTableAdj_poolAt (by decide)]
    exact poolLeBool_dp10_of_wits (wits := [0]) (Eq.refl true)
  | st1R =>
    refine ⟨by decide, ?_⟩; rw [endAnt_table, mkFixTableAdj_poolAt (by decide)]
    exact poolLeBool_dp10_of_wits (wits := [0]) (Eq.refl true)
  | st1X =>
    refine ⟨by decide, ?_⟩; rw [endAnt_table, mkFixTableAdj_poolAt (by decide)]
    exact poolLeBool_dp10_of_wits (wits := [0]) (Eq.refl true)
  | st0 =>
    refine ⟨by decide, ?_⟩; rw [endAnt_table, mkFixTableAdj_poolAt (by decide)]
    exact poolLeBool_dp10_of_wits (wits := [0]) (Eq.refl true)

theorem endAnt_step_mem {k : Nat} {s s' : FrozenState} {c : V10ColState} {b : FrozenBranch} {p2 : Bool}
    (hlt : endAnt_ctrl k (stripLB s) p2 < endAnt_N) (hc : c ≠ .st3)
    (hrc : s.rClosed ≤ 1) (hrt : s.rTele = 0) (hh6 : s.has60 = false) (hag : -1 ≤ s.age)
    (htr : (b, s') ∈ frozenTransitions 1 s (k + 2) c) :
    let p2' := endAnt_nextP2 s s' c b p2
    endAnt_ctrl (k + 1) (stripLB s') p2' < endAnt_N ∧
    (s'.rClosed ≤ 1 ∧ s'.rTele = 0 ∧ s'.has60 = false ∧ -1 ≤ s'.age) ∧
    (endAnt_ctrl k (stripLB s) p2, endAnt_ctrl (k + 1) (stripLB s') p2', b.params s c) ∈ endAnt_table.edges := by
  obtain ⟨hk_eq, hs_eq, hp2_eq⟩ := endAnt_decode_state hlt hrc hrt hh6 hag
  set cid := endAnt_ctrl k (stripLB s) p2
  have hmeta := endAnt_meta_of_lt hlt
  unfold endAnt_checkNodeMeta at hmeta
  simp only [Bool.and_eq_true] at hmeta
  have hsteps := hmeta.1.1.1.2
  obtain ⟨b', s'', htr_sl, hpar_eq, hbud_eq, hsl_eq⟩ := frozenTransitions_stripLB_lift htr
  have htr' : (b', s'') ∈ frozenTransitions 1 (endAnt_fsOf.get cid) (endAnt_keffOf.get cid + 2) c := by
    rw [← hs_eq]
    by_cases hk24 : k < 24
    · rw [show endAnt_keffOf.get cid = k by omega]; exact htr_sl
    · rw [show endAnt_keffOf.get cid = 24 by omega]
      rw [frozenTransitions_ge5 1 (stripLB s) (k + 2) (by omega) c] at htr_sl
      rw [frozenTransitions_ge5 1 (stripLB s) 26 (by omega) c]
      exact htr_sl
  have h1 := List.all_eq_true.mp hsteps c (mem_allCols5 hc)
  have h2 := List.all_eq_true.mp h1 (b', s'') htr'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  have htot' := frozenTransition_budget htr
  have htot'' : s''.total = s'.total := by
    have := congrArg FrozenState.total hsl_eq; simpa only [stripLB_total] using this
  have hp2_ctrl : ∀ p_a p_b, (min (k + 1) 24 < 16 → p_a = p_b) →
      endAnt_ctrl (k + 1) (stripLB s') p_a = endAnt_ctrl (endAnt_keffOf.get cid + 1) (stripLB s'') p_b := by
    intro pa pb hpab
    rw [hsl_eq]; unfold endAnt_ctrl endAnt_code
    have hmin : min (k + 1) 24 = min (endAnt_keffOf.get cid + 1) 24 := by omega
    rw [hmin]; by_cases h16 : min (k + 1) 24 < 16
    · rw [← hmin, hpab h16]
    · simp [h16, ← hmin]
  have hinv' : s'.rClosed ≤ 1 ∧ s'.rTele = 0 ∧ s'.has60 = false ∧ -1 ≤ s'.age := by
    have hage' := frozenTransitions_age_ge_neg1 hag htr
    unfold frozenTransitions at htr; split_ifs at htr
    · simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at htr
      obtain ⟨b0, ⟨_, hbud0⟩, hpair⟩ := htr
      have hs' : s' = frozenNormalize 1 (frozenAdvance s (k + 2) c b0) := (Prod.mk.inj hpair).2.symm
      have hc1 := frozenNormalize_cap1_counters hbud0
      rw [hs']; exact ⟨hc1.2.2, hc1.1, hc1.2.1, hs' ▸ hage'⟩
    · simp at htr
  have hctrl_eq : endAnt_ctrl (k + 1) (stripLB s') (endAnt_nextP2 s s' c b p2) =
      endAnt_ctrl (endAnt_keffOf.get cid + 1) (stripLB s'') (endAnt_nextP2 (endAnt_fsOf.get cid) s'' c b' (endAnt_p2Of.get cid)) := by
    apply hp2_ctrl; intro h16
    have hk16 : min k 24 < 16 := by omega
    unfold endAnt_nextP2; rw [← hs_eq, htot'', hbud_eq, stripLB_total]
    have hox0 : ((stripLB s).inOneX.val = 0) ↔ (s.inOneX.val = 0) := by
      unfold stripLB; dsimp; split_ifs with hz <;> simp [hz]
    by_cases ht0 : s'.total = 0
    · simp [ht0]
    · by_cases ht01 : s.total = 0 ∧ s'.total = 1
      · simp only [ht01, hox0]; rfl
      · simp only [ht0, ht01, ↓reduceIte]
        have ht1' : s'.total = 1 := by
          obtain ⟨hrc', hrt', hh6', _⟩ := hinv'
          unfold FrozenState.total runDefect at ht0 ⊢; simp [hrt', hh6'] at ht0 ⊢; omega
        have hs_tot : s.total ≠ 0 := fun h0 => ht01 ⟨h0, ht1'⟩
        have hrc1 : s.rClosed = 1 := by
          unfold FrozenState.total runDefect at hs_tot; simp [hrt, hh6] at hs_tot; omega
        rw [← hp2_eq]; simp [hk16, hrc1]
  have hlt2 := hctrl_eq ▸ h2.1
  refine ⟨hlt2, hinv', ?_⟩
  rw [hctrl_eq]
  exact mkFixTableAdj_mem_edges hlt (by simpa only [← hs_eq, hpar_eq] using h2.2)

theorem endAnt_close_h2 {k : Nat} {s : FrozenState} {fl : Bool} {p2 : Bool}
    (hlt : endAnt_ctrl k (stripLB s) p2 < endAnt_N) (hk : 1 ≤ k)
    (hrc : s.rClosed = 0) (hrt : s.rTele = 0) (hh6 : s.has60 = false) (hag : -1 ≤ s.age)
    (hfl : fl = s.rightFree (k + 1)) (hmiss : endH2Canon .ant fl (k + 4) = none) :
    closeJuncPoolNonNeg (.std (poolExtractRunToFrontier true s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged s.prev.is3 false 0
      (endAnt_table.poolAt (endAnt_ctrl k (stripLB s) p2)))) true 0 = true := by
  obtain ⟨hk_eq, hs_eq, _⟩ := endAnt_decode_state hlt (by omega) hrt hh6 hag
  set cid := endAnt_ctrl k (stripLB s) p2
  have hmeta := endAnt_meta_of_lt hlt
  unfold endAnt_checkNodeMeta at hmeta; simp only [Bool.and_eq_true] at hmeta
  have hcl := hmeta.1.1.2
  have htot0 : s.total = 0 := by unfold FrozenState.total runDefect; simp [hrc, hrt, hh6]
  have hrf_eq : (decide ((stripLB s).prev = .st2) && (decide ((stripLB s).total = 0) || decide (2 ≤ (stripLB s).age))) = fl := by
    rw [hfl]; unfold FrozenState.rightFree; rw [decide_eq_true (show 2 ≤ k + 1 by omega), Bool.true_and, stripLB_total, htot0]; simp [stripLB]
  have hcond : (1 ≤ endAnt_keffOf.get cid ∧ (endAnt_fsOf.get cid).total = 0 ∧ (endAnt_keffOf.get cid = 24 ∨
      endH2Canon .ant (decide ((endAnt_fsOf.get cid).prev = .st2) && (decide ((endAnt_fsOf.get cid).total = 0) || decide (2 ≤ (endAnt_fsOf.get cid).age))) (endAnt_keffOf.get cid + 4) = none)) ∨
      (1 ≤ endAnt_keffOf.get cid ∧ (endAnt_keffOf.get cid = 24 ∨ (endH3SetCanon .ant (endAnt_keffOf.get cid + 4) = none ∧ endH3ClsCanon .ant (endAnt_clsOf (endAnt_fsOf.get cid) (endAnt_p2Of.get cid)) (endAnt_keffOf.get cid + 4) = none))) := by
    left; refine ⟨by omega, by rw [← hs_eq, stripLB_total]; exact htot0, ?_⟩
    by_cases hk24 : 24 ≤ k
    · left; omega
    · right; rw [show endAnt_keffOf.get cid = k by omega, ← hs_eq, hrf_eq]; exact hmiss
  split_ifs at hcl
  rw [endAnt_table, mkFixTableAdj_poolAt hlt]
  have hpp : s.prevPrev.hasR = (endAnt_fsOf.get cid).prevPrev.hasR := by rw [← hs_eq]; rfl
  have hpR : s.prev.hasR = (endAnt_fsOf.get cid).prev.hasR := by rw [← hs_eq]; rfl
  have hpL : s.prev.hasL = (endAnt_fsOf.get cid).prev.hasL := by rw [← hs_eq]; rfl
  have hm : s.merged = (endAnt_fsOf.get cid).merged := by rw [← hs_eq]; rfl
  have h3 : s.prev.is3 = (endAnt_fsOf.get cid).prev.is3 := by rw [← hs_eq]; rfl
  rw [hpp, hpR, hpL, hm, h3]
  exact closeJuncPoolNonNeg_extractFrontier_of_wits hcl

theorem endAnt_close_h3 {k : Nat} {s : FrozenState} {cls : H3Cls} {p2 : Bool}
    (hlt : endAnt_ctrl k (stripLB s) p2 < endAnt_N) (hk : 1 ≤ k)
    (hrc : s.rClosed ≤ 1) (hrt : s.rTele = 0) (hh6 : s.has60 = false) (hag : -1 ≤ s.age)
    (hcls : cls = endAnt_clsOf s p2)
    (hmissSet : endH3SetCanon .ant (k + 4) = none) (hmissCls : endH3ClsCanon .ant cls (k + 4) = none) :
    closeJuncPoolNonNeg (.std (poolExtractRunToFrontier true s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged s.prev.is3 false 0
      (endAnt_table.poolAt (endAnt_ctrl k (stripLB s) p2)))) true 0 = true := by
  obtain ⟨hk_eq, hs_eq, hp2_eq⟩ := endAnt_decode_state hlt hrc hrt hh6 hag
  set cid := endAnt_ctrl k (stripLB s) p2
  have hmeta := endAnt_meta_of_lt hlt
  unfold endAnt_checkNodeMeta at hmeta; simp only [Bool.and_eq_true] at hmeta
  have hcl := hmeta.1.1.2
  have hcond : (1 ≤ endAnt_keffOf.get cid ∧ (endAnt_fsOf.get cid).total = 0 ∧ (endAnt_keffOf.get cid = 24 ∨
      endH2Canon .ant (decide ((endAnt_fsOf.get cid).prev = .st2) && (decide ((endAnt_fsOf.get cid).total = 0) || decide (2 ≤ (endAnt_fsOf.get cid).age))) (endAnt_keffOf.get cid + 4) = none)) ∨
      (1 ≤ endAnt_keffOf.get cid ∧ (endAnt_keffOf.get cid = 24 ∨ (endH3SetCanon .ant (endAnt_keffOf.get cid + 4) = none ∧ endH3ClsCanon .ant (endAnt_clsOf (endAnt_fsOf.get cid) (endAnt_p2Of.get cid)) (endAnt_keffOf.get cid + 4) = none))) := by
    right; refine ⟨by omega, ?_⟩
    by_cases hk24 : 24 ≤ k
    · left; omega
    · right
      have hkk : endAnt_keffOf.get cid = k := by omega
      rw [hkk]; refine ⟨hmissSet, ?_⟩
      have hk16 : k < 16 := by
        by_contra hge
        have hcases : k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [endH3SetCanon, endH3SetTable, v10Lookup] at hmissSet
      have hcls_eq : endAnt_clsOf (endAnt_fsOf.get cid) (endAnt_p2Of.get cid) = cls := by
        rw [hcls, ← hs_eq, ← hp2_eq]; unfold endAnt_clsOf
        have htot_eq : (stripLB s).total = s.total := stripLB_total s
        have hage2 : (2 ≤ (stripLB s).age) ↔ (2 ≤ s.age) := by unfold stripLB; dsimp; omega
        have hage1 : ((stripLB s).age = 1) ↔ (s.age = 1) := by unfold stripLB; dsimp; omega
        have htot_rc : s.total = s.rClosed := by unfold FrozenState.total runDefect; simp [hrt, hh6]
        by_cases hrc0 : s.rClosed = 0
        · simp [htot_eq, htot_rc, hrc0]
        · have hrc1 : s.rClosed = 1 := by omega
          have hmin16 : min k 24 < 16 := by omega
          have hd2 : decide (2 ≤ (stripLB s).age) = decide (2 ≤ s.age) := decide_eq_decide.mpr hage2
          have hd1 : decide ((stripLB s).age = 1) = decide (s.age = 1) := decide_eq_decide.mpr hage1
          rw [htot_eq, htot_rc, hd2, hd1]; simp [hrc1, hmin16, stripLB]
      rw [hcls_eq]; exact hmissCls
  split_ifs at hcl
  rw [endAnt_table, mkFixTableAdj_poolAt hlt]
  have hpp : s.prevPrev.hasR = (endAnt_fsOf.get cid).prevPrev.hasR := by rw [← hs_eq]; rfl
  have hpR : s.prev.hasR = (endAnt_fsOf.get cid).prev.hasR := by rw [← hs_eq]; rfl
  have hpL : s.prev.hasL = (endAnt_fsOf.get cid).prev.hasL := by rw [← hs_eq]; rfl
  have hm : s.merged = (endAnt_fsOf.get cid).merged := by rw [← hs_eq]; rfl
  have h3 : s.prev.is3 = (endAnt_fsOf.get cid).prev.is3 := by rw [← hs_eq]; rfl
  rw [hpp, hpR, hpL, hm, h3]
  exact closeJuncPoolNonNeg_extractFrontier_of_wits hcl

theorem endAnt_close_de5 {k : Nat} {s : FrozenState} {p2 : Bool}
    (hlt : endAnt_ctrl k (stripLB s) p2 < endAnt_N) (hk : 1 ≤ k)
    (hrc : s.rClosed = 0) (hrt : s.rTele = 0) (hh6 : s.has60 = false) (hag : -1 ≤ s.age)
    (hmiss : doubleEndCanon false true (k + 2) = none) :
    closeJuncPoolNonNeg (.std (DPEval.poolStepPlain13 0 true true false
      (poolExtractRunToFrontier true s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged s.prev.is3 false 1
        (endAnt_table.poolAt (endAnt_ctrl k (stripLB s) p2))))) true 0 = true := by
  obtain ⟨hk_eq, hs_eq, _⟩ := endAnt_decode_state hlt (by omega) hrt hh6 hag
  set cid := endAnt_ctrl k (stripLB s) p2
  have hmeta := endAnt_meta_of_lt hlt
  unfold endAnt_checkNodeMeta at hmeta; simp only [Bool.and_eq_true] at hmeta
  have hcl := hmeta.1.2
  have htot0 : s.total = 0 := by unfold FrozenState.total runDefect; simp [hrc, hrt, hh6]
  have hcond : 1 ≤ endAnt_keffOf.get cid ∧ (endAnt_fsOf.get cid).total = 0 ∧ (endAnt_keffOf.get cid = 24 ∨
      doubleEndCanon false true (endAnt_keffOf.get cid + 2) = none) := by
    refine ⟨by omega, by rw [← hs_eq, stripLB_total]; exact htot0, ?_⟩
    by_cases hk24 : 24 ≤ k
    · left; omega
    · right; rw [show endAnt_keffOf.get cid = k by omega]; exact hmiss
  split_ifs at hcl
  rw [endAnt_table, mkFixTableAdj_poolAt hlt]
  have hpp : s.prevPrev.hasR = (endAnt_fsOf.get cid).prevPrev.hasR := by rw [← hs_eq]; rfl
  have hpR : s.prev.hasR = (endAnt_fsOf.get cid).prev.hasR := by rw [← hs_eq]; rfl
  have hpL : s.prev.hasL = (endAnt_fsOf.get cid).prev.hasL := by rw [← hs_eq]; rfl
  have hm : s.merged = (endAnt_fsOf.get cid).merged := by rw [← hs_eq]; rfl
  have h3 : s.prev.is3 = (endAnt_fsOf.get cid).prev.is3 := by rw [← hs_eq]; rfl
  rw [hpp, hpR, hpL, hm, h3]
  exact closeJuncPoolNonNeg_stepPlain_extractFrontier_of_wits hcl

theorem endAnt_close_dent {k : Nat} {s : FrozenState} {p2 : Bool}
    (hlt : endAnt_ctrl k (stripLB s) p2 < endAnt_N) (hk : 1 ≤ k)
    (hrc : s.rClosed = 0) (hrt : s.rTele = 0) (hh6 : s.has60 = false) (hag : -1 ≤ s.age)
    (hmiss : doubleEndCanon false false (k + 2) = none) :
    closeJuncPoolNonNeg (.std (DPEval.poolStepPlain13 0 false true false
      (poolExtractRunToFrontier true s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged s.prev.is3 false 1
        (endAnt_table.poolAt (endAnt_ctrl k (stripLB s) p2))))) false 0 = true := by
  obtain ⟨hk_eq, hs_eq, _⟩ := endAnt_decode_state hlt (by omega) hrt hh6 hag
  set cid := endAnt_ctrl k (stripLB s) p2
  have hmeta := endAnt_meta_of_lt hlt
  unfold endAnt_checkNodeMeta at hmeta; simp only [Bool.and_eq_true] at hmeta
  have hcl := hmeta.2
  have htot0 : s.total = 0 := by unfold FrozenState.total runDefect; simp [hrc, hrt, hh6]
  have hcond : 1 ≤ endAnt_keffOf.get cid ∧ (endAnt_fsOf.get cid).total = 0 ∧ (endAnt_keffOf.get cid = 24 ∨
      doubleEndCanon false false (endAnt_keffOf.get cid + 2) = none) := by
    refine ⟨by omega, by rw [← hs_eq, stripLB_total]; exact htot0, ?_⟩
    by_cases hk24 : 24 ≤ k
    · left; omega
    · right; rw [show endAnt_keffOf.get cid = k by omega]; exact hmiss
  split_ifs at hcl
  rw [endAnt_table, mkFixTableAdj_poolAt hlt]
  have hpp : s.prevPrev.hasR = (endAnt_fsOf.get cid).prevPrev.hasR := by rw [← hs_eq]; rfl
  have hpR : s.prev.hasR = (endAnt_fsOf.get cid).prev.hasR := by rw [← hs_eq]; rfl
  have hpL : s.prev.hasL = (endAnt_fsOf.get cid).prev.hasL := by rw [← hs_eq]; rfl
  have hm : s.merged = (endAnt_fsOf.get cid).merged := by rw [← hs_eq]; rfl
  have h3 : s.prev.is3 = (endAnt_fsOf.get cid).prev.is3 := by rw [← hs_eq]; rfl
  rw [hpp, hpR, hpL, hm, h3]
  exact closeJuncPoolNonNeg_stepPlain_extractFrontier_of_wits hcl

#print axioms a5_D4_close
#print axioms ant_D4_close
#print axioms doubleEnd_k1_close
#print axioms endA5_closedOK
#print axioms endA5_init_dom
#print axioms endA5_step_mem
#print axioms endA5_close_h2
#print axioms endA5_close_h3
#print axioms endA5_close_de5
#print axioms endA5_close_dent
#print axioms endAnt_closedOK
#print axioms endAnt_init_dom
#print axioms endAnt_step_mem
#print axioms endAnt_close_h2
#print axioms endAnt_close_h3
#print axioms endAnt_close_de5
#print axioms endAnt_close_dent

end Erdos1066.Lower19_72.CertRuleTails
