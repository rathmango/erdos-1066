module

public import Erdos1066.Lower19_72_CertRule_Ch2B
import all Erdos1066.Lower19_72_CertRule_Ch2B

@[expose] public section

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxRecDepth 200000

/-!
# Step 5 helper: extended fix tables and the `ch2B` `2!!`-before-`.st3` bridge

* `extTable1` / `extTable2`: a closed `FixPoolTable` extended by one / two fresh mid nodes
  along a chain of extra edges.
* `ch2B_brNodeOK` + kernel checks: on the `CertRuleCh2B` tables every total-`0` pre node
  dominates the composite `2!!` step followed by the first `.st3` step (the pre phase of the
  tables stops at `total ≤ 1`).
* `ch2B_bridge_step`: the resulting table-level bridge.
-/

namespace Erdos1066.Lower19_72.CertRuleFastV2

open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPRun (DP10 State10)
open Erdos1066.Lower19_72.DPEval
open Erdos1066.Lower19_72.DPPeriodicity
open Erdos1066.Lower19_72.OuterRunFix
open Erdos1066.Lower19_72.OuterMergedT
open Erdos1066.Lower19_72.CertRuleNat
open Erdos1066.Lower19_72.CertRuleFast

/-- `T` extended by one fresh mid node (index `T.pools.length`) and the chain
`g → mid → g2`. -/
def extTable1 (T : FixPoolTable) (Pm : List DP10) (g g2 : Nat) (r1 r2 : RunColParams) :
    FixPoolTable :=
  { pools := T.pools ++ [Pm]
    edges := (g, T.pools.length, r1) :: (T.pools.length, g2, r2) :: T.edges }

theorem extTable1_poolAt_lt {T : FixPoolTable} {Pm : List DP10} {g g2 k : Nat}
    {r1 r2 : RunColParams} (hk : k < T.pools.length) :
    (extTable1 T Pm g g2 r1 r2).poolAt k = T.poolAt k := by
  unfold FixPoolTable.poolAt extTable1
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

theorem extTable1_poolAt_mid (T : FixPoolTable) (Pm : List DP10) (g g2 : Nat)
    (r1 r2 : RunColParams) :
    (extTable1 T Pm g g2 r1 r2).poolAt T.pools.length = Pm := by
  unfold FixPoolTable.poolAt extTable1
  simp [List.getD_eq_getElem?_getD]

private lemma poolAt_ge_nil {T : FixPoolTable} {v : Nat} (hv : T.pools.length ≤ v) :
    T.poolAt v = [] := by
  unfold FixPoolTable.poolAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hv]; rfl

theorem extTable1_closedOK {T : FixPoolTable} {Pm : List DP10} {g g2 : Nat}
    {r1 r2 : RunColParams} (hT : T.closedOK = true)
    (hsrc : ∀ u v p, (u, v, p) ∈ T.edges → u < T.pools.length)
    (hg : g < T.pools.length) (hg2 : g2 < T.pools.length)
    (h1 : (T.poolAt g).all (fun d => Pm.any fun w => DP10.leShiftBool 0 w (stepColP r1 d)) = true)
    (h2 : Pm.all (fun d => (T.poolAt g2).any fun w => DP10.leShiftBool 0 w (stepColP r2 d)) = true) :
    (extTable1 T Pm g g2 r1 r2).closedOK = true := by
  unfold FixPoolTable.closedOK
  rw [List.all_eq_true]
  intro e he
  rcases List.mem_cons.mp he with rfl | he'
  · unfold checkFixEdge
    rw [extTable1_poolAt_lt hg, extTable1_poolAt_mid]; exact h1
  rcases List.mem_cons.mp he' with rfl | he''
  · unfold checkFixEdge
    rw [extTable1_poolAt_mid, extTable1_poolAt_lt hg2]; exact h2
  · rcases e with ⟨u, v, p⟩
    have hu := hsrc u v p he''
    have hold := FixPoolTable.edge_sound hT he''
    unfold checkFixEdge at hold ⊢
    rw [extTable1_poolAt_lt hu]
    by_cases hv : v < T.pools.length
    · rw [extTable1_poolAt_lt hv]; exact hold
    · rw [poolAt_ge_nil (v := v) (by omega)] at hold
      cases hpu : T.poolAt u with
      | nil => rfl
      | cons d ds => simp [hpu] at hold

theorem extTable1_edges_old {T : FixPoolTable} {Pm : List DP10} {g g2 : Nat}
    {r1 r2 : RunColParams} {e : Nat × Nat × RunColParams} (he : e ∈ T.edges) :
    e ∈ (extTable1 T Pm g g2 r1 r2).edges :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)

theorem extTable1_edge1 (T : FixPoolTable) (Pm : List DP10) (g g2 : Nat) (r1 r2 : RunColParams) :
    (g, T.pools.length, r1) ∈ (extTable1 T Pm g g2 r1 r2).edges := List.mem_cons_self

theorem extTable1_edge2 (T : FixPoolTable) (Pm : List DP10) (g g2 : Nat) (r1 r2 : RunColParams) :
    (T.pools.length, g2, r2) ∈ (extTable1 T Pm g g2 r1 r2).edges :=
  List.mem_cons_of_mem _ List.mem_cons_self

/-- `T` extended by two fresh mid nodes and the chain `g → mid₁ → mid₂ → g3`. -/
def extTable2 (T : FixPoolTable) (Pm1 Pm2 : List DP10) (g g3 : Nat) (r1 r2 r3 : RunColParams) :
    FixPoolTable :=
  { pools := T.pools ++ [Pm1, Pm2]
    edges := (g, T.pools.length, r1) :: (T.pools.length, T.pools.length + 1, r2) ::
      (T.pools.length + 1, g3, r3) :: T.edges }

theorem extTable2_poolAt_lt {T : FixPoolTable} {Pm1 Pm2 : List DP10} {g g3 k : Nat}
    {r1 r2 r3 : RunColParams} (hk : k < T.pools.length) :
    (extTable2 T Pm1 Pm2 g g3 r1 r2 r3).poolAt k = T.poolAt k := by
  unfold FixPoolTable.poolAt extTable2
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

theorem extTable2_poolAt_mid1 (T : FixPoolTable) (Pm1 Pm2 : List DP10) (g g3 : Nat)
    (r1 r2 r3 : RunColParams) :
    (extTable2 T Pm1 Pm2 g g3 r1 r2 r3).poolAt T.pools.length = Pm1 := by
  unfold FixPoolTable.poolAt extTable2
  simp [List.getD_eq_getElem?_getD]

theorem extTable2_poolAt_mid2 (T : FixPoolTable) (Pm1 Pm2 : List DP10) (g g3 : Nat)
    (r1 r2 r3 : RunColParams) :
    (extTable2 T Pm1 Pm2 g g3 r1 r2 r3).poolAt (T.pools.length + 1) = Pm2 := by
  unfold FixPoolTable.poolAt extTable2
  simp [List.getD_eq_getElem?_getD]

theorem extTable2_closedOK {T : FixPoolTable} {Pm1 Pm2 : List DP10} {g g3 : Nat}
    {r1 r2 r3 : RunColParams} (hT : T.closedOK = true)
    (hsrc : ∀ u v p, (u, v, p) ∈ T.edges → u < T.pools.length)
    (hg : g < T.pools.length) (hg3 : g3 < T.pools.length)
    (h1 : (T.poolAt g).all (fun d => Pm1.any fun w => DP10.leShiftBool 0 w (stepColP r1 d)) = true)
    (h2 : Pm1.all (fun d => Pm2.any fun w => DP10.leShiftBool 0 w (stepColP r2 d)) = true)
    (h3 : Pm2.all (fun d => (T.poolAt g3).any fun w => DP10.leShiftBool 0 w (stepColP r3 d)) = true) :
    (extTable2 T Pm1 Pm2 g g3 r1 r2 r3).closedOK = true := by
  unfold FixPoolTable.closedOK
  rw [List.all_eq_true]
  intro e he
  rcases List.mem_cons.mp he with rfl | he'
  · unfold checkFixEdge
    rw [extTable2_poolAt_lt hg, extTable2_poolAt_mid1]; exact h1
  rcases List.mem_cons.mp he' with rfl | he''
  · unfold checkFixEdge
    rw [extTable2_poolAt_mid1, extTable2_poolAt_mid2]; exact h2
  rcases List.mem_cons.mp he'' with rfl | he3
  · unfold checkFixEdge
    rw [extTable2_poolAt_mid2, extTable2_poolAt_lt hg3]; exact h3
  · rcases e with ⟨u, v, p⟩
    have hu := hsrc u v p he3
    have hold := FixPoolTable.edge_sound hT he3
    unfold checkFixEdge at hold ⊢
    rw [extTable2_poolAt_lt hu]
    by_cases hv : v < T.pools.length
    · rw [extTable2_poolAt_lt hv]; exact hold
    · rw [poolAt_ge_nil (v := v) (by omega)] at hold
      cases hpu : T.poolAt u with
      | nil => rfl
      | cons d ds => simp [hpu] at hold

theorem extTable2_edges_old {T : FixPoolTable} {Pm1 Pm2 : List DP10} {g g3 : Nat}
    {r1 r2 r3 : RunColParams} {e : Nat × Nat × RunColParams} (he : e ∈ T.edges) :
    e ∈ (extTable2 T Pm1 Pm2 g g3 r1 r2 r3).edges :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))

theorem mkFixTableV2_pools_length (N : Nat) (stMap : T16 State10) (vecs : T16 VecI)
    (pools : T16 (List Nat)) (nodePool : Nat → Nat) (rcpTable : T16 RunColParams)
    (adj : T16 (List (Nat × Nat))) :
    (mkFixTableV2 N stMap vecs pools nodePool rcpTable adj).pools.length = N := by
  unfold mkFixTableV2; exact List.length_ofFn

theorem mkFixTableV2_edges_src_lt {N : Nat} {stMap : T16 State10} {vecs : T16 VecI}
    {pools : T16 (List Nat)} {nodePool : Nat → Nat} {rcpTable : T16 RunColParams}
    {adj : T16 (List (Nat × Nat))} {u v : Nat} {p : RunColParams}
    (he : (u, v, p) ∈ (mkFixTableV2 N stMap vecs pools nodePool rcpTable adj).edges) : u < N := by
  unfold mkFixTableV2 at he
  simp only [List.mem_flatMap, List.mem_range, List.mem_map] at he
  obtain ⟨c1, hc1, _, _, hp⟩ := he
  exact (Prod.mk.inj hp).1 ▸ hc1

/-- Image of a `VecI` pool under one table-driven step, decoded. -/
def stepPoolI (vecs : T16 VecI) (N_s : Nat)
    (tbl : T16 (List (Nat × Nat))) (p : List Nat) : List VecI :=
  p.map fun svid => stepVecI N_s tbl (vecs.get svid) .e

/-- First hop of a bridge: every source vector's image dominates itself. -/
theorem bridge_hop_first {stMap : T16 State10} {rcpTable : T16 RunColParams}
    {stepTbl : T16 (T16 (List (Nat × Nat)))} {N_s rid : Nat} {vecs : T16 VecI} {p : List Nat}
    (hrow : checkStepTblRow stMap rcpTable stepTbl N_s rid = true)
    (hrefl : p.all (fun svid =>
      vecILeBool (stepVecI N_s (stepTbl.get rid) (vecs.get svid) .e)
        (stepVecI N_s (stepTbl.get rid) (vecs.get svid) .e)) = true) :
    (decodePoolI stMap vecs p).all (fun d =>
      ((stepPoolI vecs N_s (stepTbl.get rid) p).map (decodeVecI stMap)).any fun w =>
        DP10.leShiftBool 0 w (stepColP (rcpTable.get rid) d)) = true := by
  rw [List.all_eq_true]; intro d hd
  unfold decodePoolI at hd
  obtain ⟨svid, hsv, rfl⟩ := List.mem_map.mp hd
  rw [List.any_eq_true]
  refine ⟨decodeVecI stMap (stepVecI N_s (stepTbl.get rid) (vecs.get svid) .e), ?_, ?_⟩
  · unfold stepPoolI
    exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨svid, hsv, rfl⟩, rfl⟩
  · exact vecILeBool_stepVecI_sound hrow (List.all_eq_true.mp hrefl svid hsv)

/-- Middle hop of a bridge between two image pools. -/
theorem bridge_hop_mid {stMap : T16 State10} {rcpTable : T16 RunColParams}
    {stepTbl : T16 (T16 (List (Nat × Nat)))} {N_s rid : Nat} {Q : List VecI}
    (hrow : checkStepTblRow stMap rcpTable stepTbl N_s rid = true)
    (hrefl : Q.all (fun u =>
      vecILeBool (stepVecI N_s (stepTbl.get rid) u .e) (stepVecI N_s (stepTbl.get rid) u .e)) = true) :
    (Q.map (decodeVecI stMap)).all (fun d =>
      ((Q.map fun u => stepVecI N_s (stepTbl.get rid) u .e).map (decodeVecI stMap)).any fun w =>
        DP10.leShiftBool 0 w (stepColP (rcpTable.get rid) d)) = true := by
  rw [List.all_eq_true]; intro d hd
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hd
  rw [List.any_eq_true]
  refine ⟨decodeVecI stMap (stepVecI N_s (stepTbl.get rid) u .e), ?_, ?_⟩
  · exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨u, hu, rfl⟩, rfl⟩
  · exact vecILeBool_stepVecI_sound hrow (List.all_eq_true.mp hrefl u hu)

/-- Last hop of a bridge: the image pool is dominated by a table pool. -/
theorem bridge_hop_last {stMap : T16 State10} {rcpTable : T16 RunColParams}
    {stepTbl : T16 (T16 (List (Nat × Nat)))} {N_s rid : Nat} {vecs : T16 VecI}
    {Q : List VecI} {p2 : List Nat}
    (hrow : checkStepTblRow stMap rcpTable stepTbl N_s rid = true)
    (hdom : Q.all (fun u => p2.any fun dvid =>
      vecILeBool (vecs.get dvid) (stepVecI N_s (stepTbl.get rid) u .e)) = true) :
    (Q.map (decodeVecI stMap)).all (fun d =>
      (decodePoolI stMap vecs p2).any fun w =>
        DP10.leShiftBool 0 w (stepColP (rcpTable.get rid) d)) = true := by
  rw [List.all_eq_true]; intro d hd
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hd
  obtain ⟨dvid, hdv, hle⟩ := List.any_eq_true.mp (List.all_eq_true.mp hdom u hu)
  rw [List.any_eq_true]
  exact ⟨decodeVecI stMap (vecs.get dvid), List.mem_map.mpr ⟨dvid, hdv, rfl⟩,
    vecILeBool_stepVecI_sound hrow hle⟩

end Erdos1066.Lower19_72.CertRuleFastV2

namespace Erdos1066.Lower19_72.CertRuleCh2B

open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPM1 (DP14)
open Erdos1066.Lower19_72.DPRun (DP10 State10)
open Erdos1066.Lower19_72.DPBridge
open Erdos1066.Lower19_72.DPRuleCheck hiding poolCloseS13 poolChargeXp13 poolStepPlain13
open Erdos1066.Lower19_72.DPEval
open Erdos1066.Lower19_72.DPPeriodicity
open Erdos1066.Lower19_72.OuterCertRunner
open Erdos1066.Lower19_72.OuterWindowTrans
open Erdos1066.Lower19_72.OuterRunFix
open Erdos1066.Lower19_72.OuterMergedT
open Erdos1066.Lower19_72.OuterV10Exec
open Erdos1066.Lower19_72.OuterClassifyGeom
open Erdos1066.Lower19_72.CertRule
open Erdos1066.Lower19_72.CertRuleNat
open Erdos1066.Lower19_72.CertRuleTails
open Erdos1066.Lower19_72.CertRuleFast
open Erdos1066.Lower19_72.CertRuleFastV2

/-- Index of a column-parameter record in `ch2B_rcps`. -/
def ch2B_findRcp (p : RunColParams) : Option Nat :=
  (List.range ch2B_Nrcp).find? fun r => ch2B_rcps.get r == p

theorem ch2B_findRcp_some {p : RunColParams} {rid : Nat} (h : ch2B_findRcp p = some rid) :
    rid < ch2B_Nrcp ∧ ch2B_rcps.get rid = p := by
  unfold ch2B_findRcp at h
  have h1 := List.find?_some h
  have h2 := List.mem_of_find?_eq_some h
  exact ⟨List.mem_range.mp h2, by simpa using h1⟩

/-- One cluster of the `2!!`-then-`.st3` composite: every source vector's first image
dominates itself, and its second image is dominated by the target pool. -/
def ch2B_brClusterOK (g g2 rid1 rid2 ci : Nat) : Bool :=
  (ch2B_pools.get ((ch2B_clusterPools.get ci).get g)).all fun svid =>
    vecILeBool (stepVecI ch2B_Ns (ch2B_stepTbl.get rid1) (ch2B_vecs.get svid) .e)
        (stepVecI ch2B_Ns (ch2B_stepTbl.get rid1) (ch2B_vecs.get svid) .e) &&
      (ch2B_pools.get ((ch2B_clusterPools.get ci).get g2)).any fun dvid =>
        vecILeBool (ch2B_vecs.get dvid)
          (stepVecI ch2B_Ns (ch2B_stepTbl.get rid2)
            (stepVecI ch2B_Ns (ch2B_stepTbl.get rid1) (ch2B_vecs.get svid) .e) .e)

/-- Per-node bridge check: from a total-`0` pre node, every `2!!` step (`total > 1`)
followed by the `.st3` step lands in a post node dominating the composite image. -/
def ch2B_brNodeOK (g : Nat) : Bool :=
  if ch2B_gPh.get g != 0 then true else
  if (ch2B_gFS.get g).total != 0 then true else
  allCols5.all fun c =>
    (frozenTransitions 2 (ch2B_gFS.get g) (ch2B_gLm.get g + 1) c).all fun bs1 =>
      if bs1.2.total ≤ 1 then true else
      (frozenTransitions 2 (capAge bs1.2) (ch2B_gLm.get g + 2) .st3).all fun bs2 =>
        if ch2B_rmLimP1 (ch2B_gLm.get g + 1)
            (decide (2 ≤ ch2B_gLm.get g + 1) && !bs1.2.leftBusy && decide (bs1.2.inOneX.val ≠ 1)) == 0
        then true else
        decide (ch2B_gidPost (ch2B_gLm.get g + 1) 0
            (decide (2 ≤ ch2B_gLm.get g + 1) && !bs1.2.leftBusy && decide (bs1.2.inOneX.val ≠ 1))
            false bs2.2 < ch2B_NG) &&
        match ch2B_findRcp (bs1.1.params (ch2B_gFS.get g) c),
            ch2B_findRcp (bs2.1.params (capAge bs1.2) .st3) with
        | some rid1, some rid2 =>
          (List.range ch2B_K).all fun ci =>
            ch2B_brClusterOK g
              (ch2B_gidPost (ch2B_gLm.get g + 1) 0
                (decide (2 ≤ ch2B_gLm.get g + 1) && !bs1.2.leftBusy && decide (bs1.2.inOneX.val ≠ 1))
                false bs2.2) rid1 rid2 ci
        | _, _ => false

theorem ch2B_br_chk_0 : checkRangeFast ch2B_brNodeOK 0 33 = true := Eq.refl true
theorem ch2B_br_chk_1 : checkRangeFast ch2B_brNodeOK 33 33 = true := Eq.refl true
theorem ch2B_br_chk_2 : checkRangeFast ch2B_brNodeOK 66 33 = true := Eq.refl true
theorem ch2B_br_chk_3 : checkRangeFast ch2B_brNodeOK 99 33 = true := Eq.refl true
theorem ch2B_br_chk_4 : checkRangeFast ch2B_brNodeOK 132 33 = true := Eq.refl true
theorem ch2B_br_chk_5 : checkRangeFast ch2B_brNodeOK 165 33 = true := Eq.refl true
theorem ch2B_br_chk_6 : checkRangeFast ch2B_brNodeOK 198 33 = true := Eq.refl true
theorem ch2B_br_chk_7 : checkRangeFast ch2B_brNodeOK 231 33 = true := Eq.refl true
theorem ch2B_br_chk_8 : checkRangeFast ch2B_brNodeOK 264 33 = true := Eq.refl true
theorem ch2B_br_chk_9 : checkRangeFast ch2B_brNodeOK 297 33 = true := Eq.refl true
theorem ch2B_br_chk_10 : checkRangeFast ch2B_brNodeOK 330 33 = true := Eq.refl true
theorem ch2B_br_chk_11 : checkRangeFast ch2B_brNodeOK 363 33 = true := Eq.refl true
theorem ch2B_br_chk_12 : checkRangeFast ch2B_brNodeOK 396 33 = true := Eq.refl true
theorem ch2B_br_chk_13 : checkRangeFast ch2B_brNodeOK 429 33 = true := Eq.refl true
theorem ch2B_br_chk_14 : checkRangeFast ch2B_brNodeOK 462 33 = true := Eq.refl true
theorem ch2B_br_chk_15 : checkRangeFast ch2B_brNodeOK 495 33 = true := Eq.refl true
theorem ch2B_br_chk_16 : checkRangeFast ch2B_brNodeOK 528 33 = true := Eq.refl true
theorem ch2B_br_chk_17 : checkRangeFast ch2B_brNodeOK 561 33 = true := Eq.refl true
theorem ch2B_br_chk_18 : checkRangeFast ch2B_brNodeOK 594 33 = true := Eq.refl true
theorem ch2B_br_chk_19 : checkRangeFast ch2B_brNodeOK 627 33 = true := Eq.refl true
theorem ch2B_br_chk_20 : checkRangeFast ch2B_brNodeOK 660 33 = true := Eq.refl true
theorem ch2B_br_chk_21 : checkRangeFast ch2B_brNodeOK 693 33 = true := Eq.refl true
theorem ch2B_br_chk_22 : checkRangeFast ch2B_brNodeOK 726 33 = true := Eq.refl true
theorem ch2B_br_chk_23 : checkRangeFast ch2B_brNodeOK 759 33 = true := Eq.refl true
theorem ch2B_br_chk_24 : checkRangeFast ch2B_brNodeOK 792 33 = true := Eq.refl true
theorem ch2B_br_chk_25 : checkRangeFast ch2B_brNodeOK 825 33 = true := Eq.refl true
theorem ch2B_br_chk_26 : checkRangeFast ch2B_brNodeOK 858 33 = true := Eq.refl true
theorem ch2B_br_chk_27 : checkRangeFast ch2B_brNodeOK 891 830 = true := Eq.refl true
theorem ch2B_br_chk_28 : checkRangeFast ch2B_brNodeOK 1721 830 = true := Eq.refl true
theorem ch2B_br_chk_29 : checkRangeFast ch2B_brNodeOK 2551 830 = true := Eq.refl true
theorem ch2B_br_chk_30 : checkRangeFast ch2B_brNodeOK 3381 830 = true := Eq.refl true
theorem ch2B_br_chk_31 : checkRangeFast ch2B_brNodeOK 4211 830 = true := Eq.refl true
theorem ch2B_br_chk_32 : checkRangeFast ch2B_brNodeOK 5041 830 = true := Eq.refl true
theorem ch2B_br_chk_33 : checkRangeFast ch2B_brNodeOK 5871 830 = true := Eq.refl true
theorem ch2B_br_chk_34 : checkRangeFast ch2B_brNodeOK 6701 830 = true := Eq.refl true
theorem ch2B_br_chk_35 : checkRangeFast ch2B_brNodeOK 7531 830 = true := Eq.refl true
theorem ch2B_br_chk_36 : checkRangeFast ch2B_brNodeOK 8361 830 = true := Eq.refl true
theorem ch2B_br_chk_37 : checkRangeFast ch2B_brNodeOK 9191 830 = true := Eq.refl true
theorem ch2B_br_chk_38 : checkRangeFast ch2B_brNodeOK 10021 830 = true := Eq.refl true
theorem ch2B_br_chk_39 : checkRangeFast ch2B_brNodeOK 10851 830 = true := Eq.refl true
theorem ch2B_br_chk_40 : checkRangeFast ch2B_brNodeOK 11681 830 = true := Eq.refl true
theorem ch2B_br_chk_41 : checkRangeFast ch2B_brNodeOK 12511 830 = true := Eq.refl true
theorem ch2B_br_chk_42 : checkRangeFast ch2B_brNodeOK 13341 830 = true := Eq.refl true
theorem ch2B_br_chk_43 : checkRangeFast ch2B_brNodeOK 14171 830 = true := Eq.refl true
theorem ch2B_br_chk_44 : checkRangeFast ch2B_brNodeOK 15001 830 = true := Eq.refl true
theorem ch2B_br_chk_45 : checkRangeFast ch2B_brNodeOK 15831 830 = true := Eq.refl true
theorem ch2B_br_chk_46 : checkRangeFast ch2B_brNodeOK 16661 827 = true := Eq.refl true

theorem ch2B_br_all : ∀ i < 17488, ch2B_brNodeOK i = true := fun i hi =>
  if h : i < 759 then
    if h : i < 363 then
      if h : i < 165 then
        if h : i < 66 then
          if h : i < 33 then
            checkRangeFast_sound ch2B_br_chk_0 (by omega) (by omega)
          else
            checkRangeFast_sound ch2B_br_chk_1 (by omega) (by omega)
        else
          if h : i < 99 then
            checkRangeFast_sound ch2B_br_chk_2 (by omega) (by omega)
          else
            if h : i < 132 then
              checkRangeFast_sound ch2B_br_chk_3 (by omega) (by omega)
            else
              checkRangeFast_sound ch2B_br_chk_4 (by omega) (by omega)
      else
        if h : i < 264 then
          if h : i < 198 then
            checkRangeFast_sound ch2B_br_chk_5 (by omega) (by omega)
          else
            if h : i < 231 then
              checkRangeFast_sound ch2B_br_chk_6 (by omega) (by omega)
            else
              checkRangeFast_sound ch2B_br_chk_7 (by omega) (by omega)
        else
          if h : i < 297 then
            checkRangeFast_sound ch2B_br_chk_8 (by omega) (by omega)
          else
            if h : i < 330 then
              checkRangeFast_sound ch2B_br_chk_9 (by omega) (by omega)
            else
              checkRangeFast_sound ch2B_br_chk_10 (by omega) (by omega)
    else
      if h : i < 561 then
        if h : i < 462 then
          if h : i < 396 then
            checkRangeFast_sound ch2B_br_chk_11 (by omega) (by omega)
          else
            if h : i < 429 then
              checkRangeFast_sound ch2B_br_chk_12 (by omega) (by omega)
            else
              checkRangeFast_sound ch2B_br_chk_13 (by omega) (by omega)
        else
          if h : i < 495 then
            checkRangeFast_sound ch2B_br_chk_14 (by omega) (by omega)
          else
            if h : i < 528 then
              checkRangeFast_sound ch2B_br_chk_15 (by omega) (by omega)
            else
              checkRangeFast_sound ch2B_br_chk_16 (by omega) (by omega)
      else
        if h : i < 660 then
          if h : i < 594 then
            checkRangeFast_sound ch2B_br_chk_17 (by omega) (by omega)
          else
            if h : i < 627 then
              checkRangeFast_sound ch2B_br_chk_18 (by omega) (by omega)
            else
              checkRangeFast_sound ch2B_br_chk_19 (by omega) (by omega)
        else
          if h : i < 693 then
            checkRangeFast_sound ch2B_br_chk_20 (by omega) (by omega)
          else
            if h : i < 726 then
              checkRangeFast_sound ch2B_br_chk_21 (by omega) (by omega)
            else
              checkRangeFast_sound ch2B_br_chk_22 (by omega) (by omega)
  else
    if h : i < 7531 then
      if h : i < 2551 then
        if h : i < 858 then
          if h : i < 792 then
            checkRangeFast_sound ch2B_br_chk_23 (by omega) (by omega)
          else
            if h : i < 825 then
              checkRangeFast_sound ch2B_br_chk_24 (by omega) (by omega)
            else
              checkRangeFast_sound ch2B_br_chk_25 (by omega) (by omega)
        else
          if h : i < 891 then
            checkRangeFast_sound ch2B_br_chk_26 (by omega) (by omega)
          else
            if h : i < 1721 then
              checkRangeFast_sound ch2B_br_chk_27 (by omega) (by omega)
            else
              checkRangeFast_sound ch2B_br_chk_28 (by omega) (by omega)
      else
        if h : i < 5041 then
          if h : i < 3381 then
            checkRangeFast_sound ch2B_br_chk_29 (by omega) (by omega)
          else
            if h : i < 4211 then
              checkRangeFast_sound ch2B_br_chk_30 (by omega) (by omega)
            else
              checkRangeFast_sound ch2B_br_chk_31 (by omega) (by omega)
        else
          if h : i < 5871 then
            checkRangeFast_sound ch2B_br_chk_32 (by omega) (by omega)
          else
            if h : i < 6701 then
              checkRangeFast_sound ch2B_br_chk_33 (by omega) (by omega)
            else
              checkRangeFast_sound ch2B_br_chk_34 (by omega) (by omega)
    else
      if h : i < 12511 then
        if h : i < 10021 then
          if h : i < 8361 then
            checkRangeFast_sound ch2B_br_chk_35 (by omega) (by omega)
          else
            if h : i < 9191 then
              checkRangeFast_sound ch2B_br_chk_36 (by omega) (by omega)
            else
              checkRangeFast_sound ch2B_br_chk_37 (by omega) (by omega)
        else
          if h : i < 10851 then
            checkRangeFast_sound ch2B_br_chk_38 (by omega) (by omega)
          else
            if h : i < 11681 then
              checkRangeFast_sound ch2B_br_chk_39 (by omega) (by omega)
            else
              checkRangeFast_sound ch2B_br_chk_40 (by omega) (by omega)
      else
        if h : i < 15001 then
          if h : i < 13341 then
            checkRangeFast_sound ch2B_br_chk_41 (by omega) (by omega)
          else
            if h : i < 14171 then
              checkRangeFast_sound ch2B_br_chk_42 (by omega) (by omega)
            else
              checkRangeFast_sound ch2B_br_chk_43 (by omega) (by omega)
        else
          if h : i < 15831 then
            checkRangeFast_sound ch2B_br_chk_44 (by omega) (by omega)
          else
            if h : i < 16661 then
              checkRangeFast_sound ch2B_br_chk_45 (by omega) (by omega)
            else
              checkRangeFast_sound ch2B_br_chk_46 (by omega) (by omega)

private lemma stripLB_capAge (x : FrozenState) : stripLB (capAge x) = stripLB x := by
  unfold stripLB capAge
  have h : min (min x.age 2) 2 = min x.age 2 := by omega
  simp only [h]

theorem ch2B_gidPost_capAge_congr {lm rm : Nat} {lf p1x : Bool} {a b : FrozenState}
    (h : capAge a = capAge b) : ch2B_gidPost lm rm lf p1x a = ch2B_gidPost lm rm lf p1x b := by
  unfold ch2B_gidPost
  rw [← stripLB_capAge a, ← stripLB_capAge b, h]

theorem ch2B_table_pools_length (iid : Nat) : (ch2B_table iid).pools.length = ch2B_NG :=
  mkFixTableV2_pools_length _ _ _ _ _ _ _

theorem ch2B_table_edges_src_lt {iid u v : Nat} {p : RunColParams}
    (he : (u, v, p) ∈ (ch2B_table iid).edges) : u < ch2B_NG :=
  mkFixTableV2_edges_src_lt he

/-- **`2!!`-before-`.st3` bridge on the `CertRuleCh2B` tables.** From a total-`0` pre node,
a `2!!` step (`total > 1`, outside the pre phase of the table) followed by the first `.st3`
step is realised by a closed one-node extension of `ch2B_table iid`. -/
theorem ch2B_bridge_step {iid lm : Nat} {s s1 s2 : FrozenState} {c : V10ColState}
    {b1 b2 : FrozenBranch}
    (hlt : ch2B_gidPre lm s < ch2B_NG) (hlm : lm < 19) (hc : c ≠ .st3)
    (hcnt : Cap2CntInv s) (hag : -1 ≤ s.age) (ht0 : s.total = 0)
    (htr1 : (b1, s1) ∈ frozenTransitions 2 s (lm + 1) c) (hgt1 : 1 < s1.total)
    (htr2 : (b2, s2) ∈ frozenTransitions 2 s1 (lm + 2) .st3)
    (hreach : ch2B_rmLimP1 (lm + 1)
      (decide (2 ≤ lm + 1) && !s1.leftBusy && decide (s1.inOneX.val ≠ 1)) ≠ 0) :
    ch2B_gidPost (lm + 1) 0 (decide (2 ≤ lm + 1) && !s1.leftBusy && decide (s1.inOneX.val ≠ 1))
        false s2 < ch2B_NG ∧
    (Cap2CntInv s2 ∧ -1 ≤ s2.age) ∧
    ∃ T' : FixPoolTable, T'.closedOK = true ∧
      (∀ k < ch2B_NG, T'.poolAt k = (ch2B_table iid).poolAt k) ∧
      (∀ e ∈ (ch2B_table iid).edges, e ∈ T'.edges) ∧
      (ch2B_gidPre lm s, ch2B_NG, b1.params s c) ∈ T'.edges ∧
      (ch2B_NG, ch2B_gidPost (lm + 1) 0
        (decide (2 ≤ lm + 1) && !s1.leftBusy && decide (s1.inOneX.val ≠ 1)) false s2,
        b2.params s1 .st3) ∈ T'.edges := by
  obtain ⟨hph, hlm_eq, hfs⟩ := ch2B_decode_pre hlt (by omega) hcnt hag
  have hchk := ch2B_br_all (ch2B_gidPre lm s) hlt
  unfold ch2B_brNodeOK at hchk
  simp only [hph, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ← hfs, capAge_total, ht0,
    hlm_eq] at hchk
  obtain ⟨b1', s1', htr1', hpar1, _, hca1⟩ := frozenTransitions_capAge_lift htr1
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hchk c (mem_allCols5 hc)) (b1', s1') htr1'
  have htot1' : s1'.total = s1.total := by
    have := congrArg FrozenState.total hca1; simpa only [capAge_total] using this
  have hlb1 : s1'.leftBusy = s1.leftBusy := by
    simpa [capAge] using congrArg FrozenState.leftBusy hca1
  have hox1 : s1'.inOneX = s1.inOneX := by
    simpa [capAge] using congrArg FrozenState.inOneX hca1
  simp only [show ¬ s1'.total ≤ 1 by omega, ↓reduceIte, hca1, hlb1, hox1] at h1
  obtain ⟨b2', s2', htr2', hpar2, _, hca2⟩ := frozenTransitions_capAge_lift htr2
  have h2 := List.all_eq_true.mp h1 (b2', s2') htr2'
  have hreach' : (ch2B_rmLimP1 (lm + 1)
      (decide (2 ≤ lm + 1) && !s1.leftBusy && decide (s1.inOneX.val ≠ 1)) == 0) = false := by
    simpa using hreach
  simp only [hreach', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
    hpar1, hpar2, ch2B_gidPost_capAge_congr hca2] at h2
  obtain ⟨hg2_lt, hm⟩ := h2
  have hcnt2 := (cap2CntInv_of_frozenTransitions2 htr2).1
  have hage1 := frozenTransitions_age_ge_neg1 hag htr1
  have hage2 := frozenTransitions_age_ge_neg1 hage1 htr2
  refine ⟨hg2_lt, ⟨hcnt2, hage2⟩, ?_⟩
  cases hf1 : ch2B_findRcp (b1.params s c) with
  | none => rw [hf1] at hm; simp at hm
  | some rid1 =>
    cases hf2 : ch2B_findRcp (b2.params s1 .st3) with
    | none => rw [hf1, hf2] at hm; simp at hm
    | some rid2 =>
      rw [hf1, hf2] at hm; dsimp only at hm
      obtain ⟨hrid1, hrcp1⟩ := ch2B_findRcp_some hf1
      obtain ⟨hrid2, hrcp2⟩ := ch2B_findRcp_some hf2
      have hci := List.all_eq_true.mp hm (ch2B_clusterOf iid)
        (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
      unfold ch2B_brClusterOK at hci
      set g := ch2B_gidPre lm s
      set g2 := ch2B_gidPost (lm + 1) 0
        (decide (2 ≤ lm + 1) && !s1.leftBusy && decide (s1.inOneX.val ≠ 1)) false s2
      have hlen := ch2B_table_pools_length iid
      have hrefl : (ch2B_pools.get (ch2B_nodePool iid g)).all (fun svid =>
          vecILeBool (stepVecI ch2B_Ns (ch2B_stepTbl.get rid1) (ch2B_vecs.get svid) .e)
            (stepVecI ch2B_Ns (ch2B_stepTbl.get rid1) (ch2B_vecs.get svid) .e)) = true := by
        rw [List.all_eq_true]; intro svid hsv
        have := List.all_eq_true.mp hci svid hsv
        rw [Bool.and_eq_true] at this; exact this.1
      have hdom : (stepPoolI ch2B_vecs ch2B_Ns (ch2B_stepTbl.get rid1)
            (ch2B_pools.get (ch2B_nodePool iid g))).all (fun u =>
          (ch2B_pools.get (ch2B_nodePool iid g2)).any fun dvid =>
            vecILeBool (ch2B_vecs.get dvid) (stepVecI ch2B_Ns (ch2B_stepTbl.get rid2) u .e)) = true := by
        unfold stepPoolI
        rw [List.all_map, List.all_eq_true]; intro svid hsv
        have := List.all_eq_true.mp hci svid hsv
        rw [Bool.and_eq_true] at this; exact this.2
      have he1 : ((ch2B_table iid).poolAt g).all (fun d =>
          ((stepPoolI ch2B_vecs ch2B_Ns (ch2B_stepTbl.get rid1)
            (ch2B_pools.get (ch2B_nodePool iid g))).map (decodeVecI ch2B_stMap)).any fun w =>
            DP10.leShiftBool 0 w (stepColP (ch2B_rcps.get rid1) d)) = true := by
        rw [ch2B_table, mkFixTableV2_poolAt hlt]
        exact bridge_hop_first (ch2B_stbl_all rid1 hrid1) hrefl
      have he2 : ((stepPoolI ch2B_vecs ch2B_Ns (ch2B_stepTbl.get rid1)
            (ch2B_pools.get (ch2B_nodePool iid g))).map (decodeVecI ch2B_stMap)).all (fun d =>
          ((ch2B_table iid).poolAt g2).any fun w =>
            DP10.leShiftBool 0 w (stepColP (ch2B_rcps.get rid2) d)) = true := by
        rw [ch2B_table, mkFixTableV2_poolAt hg2_lt]
        exact bridge_hop_last (ch2B_stbl_all rid2 hrid2) hdom
      refine ⟨extTable1 (ch2B_table iid) _ g g2 (ch2B_rcps.get rid1) (ch2B_rcps.get rid2),
        extTable1_closedOK (ch2B_closedOK iid)
          (fun u v p he => by rw [hlen]; exact ch2B_table_edges_src_lt he)
          (by rw [hlen]; exact hlt) (by rw [hlen]; exact hg2_lt) he1 he2,
        fun k hk => extTable1_poolAt_lt (by rw [hlen]; exact hk),
        fun e he => extTable1_edges_old he, ?_, ?_⟩
      · rw [← hrcp1]
        have := extTable1_edge1 (ch2B_table iid)
          ((stepPoolI ch2B_vecs ch2B_Ns (ch2B_stepTbl.get rid1)
            (ch2B_pools.get (ch2B_nodePool iid g))).map (decodeVecI ch2B_stMap))
          g g2 (ch2B_rcps.get rid1) (ch2B_rcps.get rid2)
        rwa [hlen] at this
      · rw [← hrcp2]
        have := extTable1_edge2 (ch2B_table iid)
          ((stepPoolI ch2B_vecs ch2B_Ns (ch2B_stepTbl.get rid1)
            (ch2B_pools.get (ch2B_nodePool iid g))).map (decodeVecI ch2B_stMap))
          g g2 (ch2B_rcps.get rid1) (ch2B_rcps.get rid2)
        rwa [hlen] at this

end Erdos1066.Lower19_72.CertRuleCh2B
