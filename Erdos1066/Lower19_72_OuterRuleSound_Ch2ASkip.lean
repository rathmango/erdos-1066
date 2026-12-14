module

public import Erdos1066.Lower19_72_OuterRuleSound_Ch2BBridge
public import Erdos1066.Lower19_72_CertRule_Ch2A
import all Erdos1066.Lower19_72_CertRule_Ch2A

@[expose] public section

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

/-!
# Step 5 helper: the `ch2A` skipped-`2!!` bridges

On the `CertRuleCh2A` tables a second consecutive `2!!` at a saturated cap-2 state is not a
table transition. `ch2A_skNodeOK` + kernel checks show that from every pre-node of such a
double `2!!`

* the composite of the two `2!!` steps and any allowed third step is dominated by the table node
  of the third state (`ch2A_skip_cont`), and
* when the second `2!!` is the finish step of a realised class, the composite of the two steps
  is dominated by the target node with `atR := 1` (`ch2A_skip_last`).
-/

namespace Erdos1066.Lower19_72.CertRuleCh2A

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

/-- Index of a column-parameter record in `ch2A_rcps`. -/
def ch2A_findRcp (p : RunColParams) : Option Nat :=
  (List.range ch2A_Nrcp).find? fun r => ch2A_rcps.get r == p

theorem ch2A_findRcp_some {p : RunColParams} {rid : Nat} (h : ch2A_findRcp p = some rid) :
    rid < ch2A_Nrcp ∧ ch2A_rcps.get rid = p := by
  unfold ch2A_findRcp at h
  have h1 := List.find?_some h
  have h2 := List.mem_of_find?_eq_some h
  exact ⟨List.mem_range.mp h2, by simpa using h1⟩

/-- One cluster of a two-hop composite `g → · → g2`. -/
def ch2A_sk2ClusterOK (g g2 rid1 rid2 ci : Nat) : Bool :=
  (ch2A_pools.get ((ch2A_clusterPools.get ci).get g)).all fun svid =>
    vecILeBool (stepVecI ch2A_Ns (ch2A_stepTbl.get rid1) (ch2A_vecs.get svid) .e)
        (stepVecI ch2A_Ns (ch2A_stepTbl.get rid1) (ch2A_vecs.get svid) .e) &&
      (ch2A_pools.get ((ch2A_clusterPools.get ci).get g2)).any fun dvid =>
        vecILeBool (ch2A_vecs.get dvid)
          (stepVecI ch2A_Ns (ch2A_stepTbl.get rid2)
            (stepVecI ch2A_Ns (ch2A_stepTbl.get rid1) (ch2A_vecs.get svid) .e) .e)

/-- One cluster of a three-hop composite `g → · → · → g3`. -/
def ch2A_sk3ClusterOK (g g3 rid1 rid2 rid3 ci : Nat) : Bool :=
  (ch2A_pools.get ((ch2A_clusterPools.get ci).get g)).all fun svid =>
    vecILeBool (stepVecI ch2A_Ns (ch2A_stepTbl.get rid1) (ch2A_vecs.get svid) .e)
        (stepVecI ch2A_Ns (ch2A_stepTbl.get rid1) (ch2A_vecs.get svid) .e) &&
      vecILeBool
        (stepVecI ch2A_Ns (ch2A_stepTbl.get rid2)
          (stepVecI ch2A_Ns (ch2A_stepTbl.get rid1) (ch2A_vecs.get svid) .e) .e)
        (stepVecI ch2A_Ns (ch2A_stepTbl.get rid2)
          (stepVecI ch2A_Ns (ch2A_stepTbl.get rid1) (ch2A_vecs.get svid) .e) .e) &&
      (ch2A_pools.get ((ch2A_clusterPools.get ci).get g3)).any fun dvid =>
        vecILeBool (ch2A_vecs.get dvid)
          (stepVecI ch2A_Ns (ch2A_stepTbl.get rid3)
            (stepVecI ch2A_Ns (ch2A_stepTbl.get rid2)
              (stepVecI ch2A_Ns (ch2A_stepTbl.get rid1) (ch2A_vecs.get svid) .e) .e) .e)

/-- Shape of the pre-node of a skipped `2!!` (one fresh telescoping unit, nothing else). -/
def ch2A_skShape (g : Nat) : Bool :=
  (ch2A_gFS.get g).rClosed == 0 && (ch2A_gFS.get g).rTele == 1 && !(ch2A_gFS.get g).has60 &&
    (ch2A_gFS.get g).prev == .st2 && (ch2A_gFS.get g).atR.val == 0 && !(ch2A_gFS.get g).merged &&
    ch2A_gFA.get g == 1 && ch2A_gBA.get g == 0

/-- Continuation part: the double `2!!` followed by any allowed third step lands in the table
node of the third state, with cluster-wise domination of the composite image. -/
def ch2A_skContOK (g rid1 rid2 k : Nat) (s2 : FrozenState) (aux2 ba2 fa2 : Nat) (ox2 : Bool) : Bool :=
  allCols5.all fun c =>
    (frozenTransitions 2 s2 (k + 4) c).all fun bs3 =>
      if !ch2A_stepAllowed s2 c bs3.1 ba2 fa2 ox2 then true
      else if (23 ≤ k + 3 && bs3.2.leftBusy) ||
          (37 ≤ k + 3 && bs3.2.total == 2 && ch2A_nextAux (k + 2) s2 bs3.2 c bs3.1 aux2 == 0) then true
      else
        decide (ch2A_gidOf (k + 3) bs3.2 (ch2A_nextAux (k + 2) s2 bs3.2 c bs3.1 aux2)
            (ch2A_nextBAge bs3.2 c bs3.1 ba2) (ch2A_nextFAge bs3.2 c bs3.1 fa2)
            (ch2A_nextOx3 s2 bs3.2 c ba2 ox2) < ch2A_NG) &&
        decide (-1 ≤ bs3.2.age) &&
        match ch2A_findRcp (bs3.1.params s2 c) with
        | some rid3 =>
          (List.range ch2A_K).all fun ci =>
            ch2A_sk3ClusterOK g
              (ch2A_gidOf (k + 3) bs3.2 (ch2A_nextAux (k + 2) s2 bs3.2 c bs3.1 aux2)
                (ch2A_nextBAge bs3.2 c bs3.1 ba2) (ch2A_nextFAge bs3.2 c bs3.1 fa2)
                (ch2A_nextOx3 s2 bs3.2 c ba2 ox2)) rid1 rid2 rid3 ci
        | none => false

/-- Last-step part: when the second `2!!` is the finish step of a realised class, the composite
image is dominated by the target node with `atR := 1`. -/
def ch2A_skLastOK (g rid1 rid2 k : Nat) (s2 : FrozenState) (aux2 ba2 fa2 : Nat) (ox2 : Bool) : Bool :=
  match ch2A_clsOf (capAge s2) aux2 with
  | none => true
  | some cls =>
    match ch2ACanon cls (k + 5) with
    | none => true
    | some cid =>
      decide (ch2A_gidOf (k + 2) { s2 with atR := 1 } aux2 ba2 fa2 ox2 < ch2A_NG) &&
      (ch2A_tgtNodes.get (cid - 269)).contains
        (ch2A_gidOf (k + 2) { s2 with atR := 1 } aux2 ba2 fa2 ox2) &&
      ((ch2A_gFS.get (ch2A_gidOf (k + 2) { s2 with atR := 1 } aux2 ba2 fa2 ox2)).prevPrev.hasR ==
        s2.prevPrev.hasR) &&
      ((ch2A_gFS.get (ch2A_gidOf (k + 2) { s2 with atR := 1 } aux2 ba2 fa2 ox2)).prev.hasR ==
        s2.prev.hasR) &&
      ((ch2A_gFS.get (ch2A_gidOf (k + 2) { s2 with atR := 1 } aux2 ba2 fa2 ox2)).prev.hasL ==
        s2.prev.hasL) &&
      ((ch2A_gFS.get (ch2A_gidOf (k + 2) { s2 with atR := 1 } aux2 ba2 fa2 ox2)).merged ==
        s2.merged) &&
      (List.range ch2A_K).all fun ci =>
        ch2A_sk2ClusterOK g (ch2A_gidOf (k + 2) { s2 with atR := 1 } aux2 ba2 fa2 ox2) rid1 rid2 ci

/-- State after the first `2!!` of a skip. -/
def ch2A_skS1 (k : Nat) (s : FrozenState) (b1 : FrozenBranch) : FrozenState :=
  frozenNormalize 2 (frozenAdvance s (k + 2) .st2 b1)

/-- State after the second (skipped) `2!!`. -/
def ch2A_skS2 (k : Nat) (s : FrozenState) (b1 b2 : FrozenBranch) : FrozenState :=
  frozenNormalize 2 (frozenAdvance (ch2A_skS1 k s b1) (k + 3) .st2 b2)

def ch2A_skAux2 (k : Nat) (s : FrozenState) (b1 b2 : FrozenBranch) (aux : Nat) : Nat :=
  ch2A_nextAux (k + 1) (ch2A_skS1 k s b1) (ch2A_skS2 k s b1 b2) .st2 b2
    (ch2A_nextAux k s (ch2A_skS1 k s b1) .st2 b1 aux)

def ch2A_skBa2 (k : Nat) (s : FrozenState) (b1 b2 : FrozenBranch) (ba : Nat) : Nat :=
  ch2A_nextBAge (ch2A_skS2 k s b1 b2) .st2 b2 (ch2A_nextBAge (ch2A_skS1 k s b1) .st2 b1 ba)

def ch2A_skFa2 (k : Nat) (s : FrozenState) (b1 b2 : FrozenBranch) (fa : Nat) : Nat :=
  ch2A_nextFAge (ch2A_skS2 k s b1 b2) .st2 b2 (ch2A_nextFAge (ch2A_skS1 k s b1) .st2 b1 fa)

def ch2A_skOx2 (k : Nat) (s : FrozenState) (b1 b2 : FrozenBranch) (ba : Nat) (ox3 : Bool) : Bool :=
  ch2A_nextOx3 (ch2A_skS1 k s b1) (ch2A_skS2 k s b1 b2) .st2
    (ch2A_nextBAge (ch2A_skS1 k s b1) .st2 b1 ba) (ch2A_nextOx3 s (ch2A_skS1 k s b1) .st2 ba ox3)

/-- Per-node skipped-`2!!` check. -/
def ch2A_skNodeOK (g : Nat) : Bool :=
  if !ch2A_skShape g then true else
  (frozenBranches (ch2A_gFS.get g) (ch2A_gK.get g + 2) .st2).all fun b1 =>
    if !b1.set60 then true else
    (frozenBranches (ch2A_skS1 (ch2A_gK.get g) (ch2A_gFS.get g) b1) (ch2A_gK.get g + 3) .st2).all fun b2 =>
      if !b2.set60 then true else
      match ch2A_findRcp (b1.params (ch2A_gFS.get g) .st2),
          ch2A_findRcp (b2.params (ch2A_skS1 (ch2A_gK.get g) (ch2A_gFS.get g) b1) .st2) with
      | some rid1, some rid2 =>
        ch2A_skContOK g rid1 rid2 (ch2A_gK.get g)
          (ch2A_skS2 (ch2A_gK.get g) (ch2A_gFS.get g) b1 b2)
          (ch2A_skAux2 (ch2A_gK.get g) (ch2A_gFS.get g) b1 b2 (ch2A_gAux.get g))
          (ch2A_skBa2 (ch2A_gK.get g) (ch2A_gFS.get g) b1 b2 (ch2A_gBA.get g))
          (ch2A_skFa2 (ch2A_gK.get g) (ch2A_gFS.get g) b1 b2 (ch2A_gFA.get g))
          (ch2A_skOx2 (ch2A_gK.get g) (ch2A_gFS.get g) b1 b2 (ch2A_gBA.get g) (ch2A_gOx3.get g)) &&
        ch2A_skLastOK g rid1 rid2 (ch2A_gK.get g)
          (ch2A_skS2 (ch2A_gK.get g) (ch2A_gFS.get g) b1 b2)
          (ch2A_skAux2 (ch2A_gK.get g) (ch2A_gFS.get g) b1 b2 (ch2A_gAux.get g))
          (ch2A_skBa2 (ch2A_gK.get g) (ch2A_gFS.get g) b1 b2 (ch2A_gBA.get g))
          (ch2A_skFa2 (ch2A_gK.get g) (ch2A_gFS.get g) b1 b2 (ch2A_gFA.get g))
          (ch2A_skOx2 (ch2A_gK.get g) (ch2A_gFS.get g) b1 b2 (ch2A_gBA.get g) (ch2A_gOx3.get g))
      | _, _ => false

theorem ch2A_sk_chk_0 : checkRangeFast ch2A_skNodeOK 0 23 = true := Eq.refl true
theorem ch2A_sk_chk_1 : checkRangeFast ch2A_skNodeOK 23 32 = true := Eq.refl true
theorem ch2A_sk_chk_2 : checkRangeFast ch2A_skNodeOK 55 28 = true := Eq.refl true
theorem ch2A_sk_chk_3 : checkRangeFast ch2A_skNodeOK 83 76 = true := Eq.refl true
theorem ch2A_sk_chk_4 : checkRangeFast ch2A_skNodeOK 159 60 = true := Eq.refl true
theorem ch2A_sk_chk_5 : checkRangeFast ch2A_skNodeOK 219 135 = true := Eq.refl true
theorem ch2A_sk_chk_6 : checkRangeFast ch2A_skNodeOK 354 65 = true := Eq.refl true
theorem ch2A_sk_chk_7 : checkRangeFast ch2A_skNodeOK 419 73 = true := Eq.refl true
theorem ch2A_sk_chk_8 : checkRangeFast ch2A_skNodeOK 492 204 = true := Eq.refl true
theorem ch2A_sk_chk_9 : checkRangeFast ch2A_skNodeOK 696 107 = true := Eq.refl true
theorem ch2A_sk_chk_10 : checkRangeFast ch2A_skNodeOK 803 115 = true := Eq.refl true
theorem ch2A_sk_chk_11 : checkRangeFast ch2A_skNodeOK 918 260 = true := Eq.refl true
theorem ch2A_sk_chk_12 : checkRangeFast ch2A_skNodeOK 1178 148 = true := Eq.refl true
theorem ch2A_sk_chk_13 : checkRangeFast ch2A_skNodeOK 1326 153 = true := Eq.refl true
theorem ch2A_sk_chk_14 : checkRangeFast ch2A_skNodeOK 1479 292 = true := Eq.refl true
theorem ch2A_sk_chk_15 : checkRangeFast ch2A_skNodeOK 1771 180 = true := Eq.refl true
theorem ch2A_sk_chk_16 : checkRangeFast ch2A_skNodeOK 1951 184 = true := Eq.refl true
theorem ch2A_sk_chk_17 : checkRangeFast ch2A_skNodeOK 2135 298 = true := Eq.refl true
theorem ch2A_sk_chk_18 : checkRangeFast ch2A_skNodeOK 2433 189 = true := Eq.refl true
theorem ch2A_sk_chk_19 : checkRangeFast ch2A_skNodeOK 2622 194 = true := Eq.refl true
theorem ch2A_sk_chk_20 : checkRangeFast ch2A_skNodeOK 2816 298 = true := Eq.refl true
theorem ch2A_sk_chk_21 : checkRangeFast ch2A_skNodeOK 3114 189 = true := Eq.refl true
theorem ch2A_sk_chk_22 : checkRangeFast ch2A_skNodeOK 3303 196 = true := Eq.refl true
theorem ch2A_sk_chk_23 : checkRangeFast ch2A_skNodeOK 3499 298 = true := Eq.refl true
theorem ch2A_sk_chk_24 : checkRangeFast ch2A_skNodeOK 3797 189 = true := Eq.refl true
theorem ch2A_sk_chk_25 : checkRangeFast ch2A_skNodeOK 3986 196 = true := Eq.refl true
theorem ch2A_sk_chk_26 : checkRangeFast ch2A_skNodeOK 4182 298 = true := Eq.refl true
theorem ch2A_sk_chk_27 : checkRangeFast ch2A_skNodeOK 4480 189 = true := Eq.refl true
theorem ch2A_sk_chk_28 : checkRangeFast ch2A_skNodeOK 4669 196 = true := Eq.refl true
theorem ch2A_sk_chk_29 : checkRangeFast ch2A_skNodeOK 4865 298 = true := Eq.refl true
theorem ch2A_sk_chk_30 : checkRangeFast ch2A_skNodeOK 5163 189 = true := Eq.refl true
theorem ch2A_sk_chk_31 : checkRangeFast ch2A_skNodeOK 5352 196 = true := Eq.refl true
theorem ch2A_sk_chk_32 : checkRangeFast ch2A_skNodeOK 5548 298 = true := Eq.refl true
theorem ch2A_sk_chk_33 : checkRangeFast ch2A_skNodeOK 5846 189 = true := Eq.refl true
theorem ch2A_sk_chk_34 : checkRangeFast ch2A_skNodeOK 6035 196 = true := Eq.refl true
theorem ch2A_sk_chk_35 : checkRangeFast ch2A_skNodeOK 6231 298 = true := Eq.refl true
theorem ch2A_sk_chk_36 : checkRangeFast ch2A_skNodeOK 6529 189 = true := Eq.refl true
theorem ch2A_sk_chk_37 : checkRangeFast ch2A_skNodeOK 6718 196 = true := Eq.refl true
theorem ch2A_sk_chk_38 : checkRangeFast ch2A_skNodeOK 6914 298 = true := Eq.refl true
theorem ch2A_sk_chk_39 : checkRangeFast ch2A_skNodeOK 7212 189 = true := Eq.refl true
theorem ch2A_sk_chk_40 : checkRangeFast ch2A_skNodeOK 7401 196 = true := Eq.refl true
theorem ch2A_sk_chk_41 : checkRangeFast ch2A_skNodeOK 7597 298 = true := Eq.refl true
theorem ch2A_sk_chk_42 : checkRangeFast ch2A_skNodeOK 7895 189 = true := Eq.refl true
theorem ch2A_sk_chk_43 : checkRangeFast ch2A_skNodeOK 8084 196 = true := Eq.refl true
theorem ch2A_sk_chk_44 : checkRangeFast ch2A_skNodeOK 8280 298 = true := Eq.refl true
theorem ch2A_sk_chk_45 : checkRangeFast ch2A_skNodeOK 8578 189 = true := Eq.refl true
theorem ch2A_sk_chk_46 : checkRangeFast ch2A_skNodeOK 8767 196 = true := Eq.refl true
theorem ch2A_sk_chk_47 : checkRangeFast ch2A_skNodeOK 8963 298 = true := Eq.refl true
theorem ch2A_sk_chk_48 : checkRangeFast ch2A_skNodeOK 9261 189 = true := Eq.refl true
theorem ch2A_sk_chk_49 : checkRangeFast ch2A_skNodeOK 9450 196 = true := Eq.refl true
theorem ch2A_sk_chk_50 : checkRangeFast ch2A_skNodeOK 9646 298 = true := Eq.refl true
theorem ch2A_sk_chk_51 : checkRangeFast ch2A_skNodeOK 9944 189 = true := Eq.refl true
theorem ch2A_sk_chk_52 : checkRangeFast ch2A_skNodeOK 10133 196 = true := Eq.refl true
theorem ch2A_sk_chk_53 : checkRangeFast ch2A_skNodeOK 10329 298 = true := Eq.refl true
theorem ch2A_sk_chk_54 : checkRangeFast ch2A_skNodeOK 10627 189 = true := Eq.refl true
theorem ch2A_sk_chk_55 : checkRangeFast ch2A_skNodeOK 10816 196 = true := Eq.refl true
theorem ch2A_sk_chk_56 : checkRangeFast ch2A_skNodeOK 11012 298 = true := Eq.refl true
theorem ch2A_sk_chk_57 : checkRangeFast ch2A_skNodeOK 11310 189 = true := Eq.refl true
theorem ch2A_sk_chk_58 : checkRangeFast ch2A_skNodeOK 11499 196 = true := Eq.refl true
theorem ch2A_sk_chk_59 : checkRangeFast ch2A_skNodeOK 11695 298 = true := Eq.refl true
theorem ch2A_sk_chk_60 : checkRangeFast ch2A_skNodeOK 11993 189 = true := Eq.refl true
theorem ch2A_sk_chk_61 : checkRangeFast ch2A_skNodeOK 12182 196 = true := Eq.refl true
theorem ch2A_sk_chk_62 : checkRangeFast ch2A_skNodeOK 12378 223 = true := Eq.refl true
theorem ch2A_sk_chk_63 : checkRangeFast ch2A_skNodeOK 12601 223 = true := Eq.refl true
theorem ch2A_sk_chk_64 : checkRangeFast ch2A_skNodeOK 12824 172 = true := Eq.refl true
theorem ch2A_sk_chk_65 : checkRangeFast ch2A_skNodeOK 12996 223 = true := Eq.refl true
theorem ch2A_sk_chk_66 : checkRangeFast ch2A_skNodeOK 13219 223 = true := Eq.refl true
theorem ch2A_sk_chk_67 : checkRangeFast ch2A_skNodeOK 13442 172 = true := Eq.refl true
theorem ch2A_sk_chk_68 : checkRangeFast ch2A_skNodeOK 13614 223 = true := Eq.refl true
theorem ch2A_sk_chk_69 : checkRangeFast ch2A_skNodeOK 13837 223 = true := Eq.refl true
theorem ch2A_sk_chk_70 : checkRangeFast ch2A_skNodeOK 14060 172 = true := Eq.refl true
theorem ch2A_sk_chk_71 : checkRangeFast ch2A_skNodeOK 14232 223 = true := Eq.refl true
theorem ch2A_sk_chk_72 : checkRangeFast ch2A_skNodeOK 14455 223 = true := Eq.refl true
theorem ch2A_sk_chk_73 : checkRangeFast ch2A_skNodeOK 14678 172 = true := Eq.refl true
theorem ch2A_sk_chk_74 : checkRangeFast ch2A_skNodeOK 14850 223 = true := Eq.refl true
theorem ch2A_sk_chk_75 : checkRangeFast ch2A_skNodeOK 15073 223 = true := Eq.refl true
theorem ch2A_sk_chk_76 : checkRangeFast ch2A_skNodeOK 15296 172 = true := Eq.refl true
theorem ch2A_sk_chk_77 : checkRangeFast ch2A_skNodeOK 15468 223 = true := Eq.refl true
theorem ch2A_sk_chk_78 : checkRangeFast ch2A_skNodeOK 15691 223 = true := Eq.refl true
theorem ch2A_sk_chk_79 : checkRangeFast ch2A_skNodeOK 15914 172 = true := Eq.refl true
theorem ch2A_sk_chk_80 : checkRangeFast ch2A_skNodeOK 16086 223 = true := Eq.refl true
theorem ch2A_sk_chk_81 : checkRangeFast ch2A_skNodeOK 16309 223 = true := Eq.refl true
theorem ch2A_sk_chk_82 : checkRangeFast ch2A_skNodeOK 16532 172 = true := Eq.refl true
theorem ch2A_sk_chk_83 : checkRangeFast ch2A_skNodeOK 16704 129 = true := Eq.refl true
theorem ch2A_sk_chk_84 : checkRangeFast ch2A_skNodeOK 16833 133 = true := Eq.refl true
theorem ch2A_sk_chk_85 : checkRangeFast ch2A_skNodeOK 16966 108 = true := Eq.refl true
theorem ch2A_sk_chk_86 : checkRangeFast ch2A_skNodeOK 17074 129 = true := Eq.refl true
theorem ch2A_sk_chk_87 : checkRangeFast ch2A_skNodeOK 17203 55 = true := Eq.refl true

theorem ch2A_sk_all : ∀ i < 17258, ch2A_skNodeOK i = true := fun i hi =>
  if h : i < 8280 then
    if h : i < 3303 then
      if h : i < 918 then
        if h : i < 219 then
          if h : i < 55 then
            if h : i < 23 then
              checkRangeFast_sound ch2A_sk_chk_0 (by omega) (by omega)
            else
              checkRangeFast_sound ch2A_sk_chk_1 (by omega) (by omega)
          else
            if h : i < 83 then
              checkRangeFast_sound ch2A_sk_chk_2 (by omega) (by omega)
            else
              if h : i < 159 then
                checkRangeFast_sound ch2A_sk_chk_3 (by omega) (by omega)
              else
                checkRangeFast_sound ch2A_sk_chk_4 (by omega) (by omega)
        else
          if h : i < 492 then
            if h : i < 354 then
              checkRangeFast_sound ch2A_sk_chk_5 (by omega) (by omega)
            else
              if h : i < 419 then
                checkRangeFast_sound ch2A_sk_chk_6 (by omega) (by omega)
              else
                checkRangeFast_sound ch2A_sk_chk_7 (by omega) (by omega)
          else
            if h : i < 696 then
              checkRangeFast_sound ch2A_sk_chk_8 (by omega) (by omega)
            else
              if h : i < 803 then
                checkRangeFast_sound ch2A_sk_chk_9 (by omega) (by omega)
              else
                checkRangeFast_sound ch2A_sk_chk_10 (by omega) (by omega)
      else
        if h : i < 1951 then
          if h : i < 1326 then
            if h : i < 1178 then
              checkRangeFast_sound ch2A_sk_chk_11 (by omega) (by omega)
            else
              checkRangeFast_sound ch2A_sk_chk_12 (by omega) (by omega)
          else
            if h : i < 1479 then
              checkRangeFast_sound ch2A_sk_chk_13 (by omega) (by omega)
            else
              if h : i < 1771 then
                checkRangeFast_sound ch2A_sk_chk_14 (by omega) (by omega)
              else
                checkRangeFast_sound ch2A_sk_chk_15 (by omega) (by omega)
        else
          if h : i < 2622 then
            if h : i < 2135 then
              checkRangeFast_sound ch2A_sk_chk_16 (by omega) (by omega)
            else
              if h : i < 2433 then
                checkRangeFast_sound ch2A_sk_chk_17 (by omega) (by omega)
              else
                checkRangeFast_sound ch2A_sk_chk_18 (by omega) (by omega)
          else
            if h : i < 2816 then
              checkRangeFast_sound ch2A_sk_chk_19 (by omega) (by omega)
            else
              if h : i < 3114 then
                checkRangeFast_sound ch2A_sk_chk_20 (by omega) (by omega)
              else
                checkRangeFast_sound ch2A_sk_chk_21 (by omega) (by omega)
    else
      if h : i < 5846 then
        if h : i < 4480 then
          if h : i < 3797 then
            if h : i < 3499 then
              checkRangeFast_sound ch2A_sk_chk_22 (by omega) (by omega)
            else
              checkRangeFast_sound ch2A_sk_chk_23 (by omega) (by omega)
          else
            if h : i < 3986 then
              checkRangeFast_sound ch2A_sk_chk_24 (by omega) (by omega)
            else
              if h : i < 4182 then
                checkRangeFast_sound ch2A_sk_chk_25 (by omega) (by omega)
              else
                checkRangeFast_sound ch2A_sk_chk_26 (by omega) (by omega)
        else
          if h : i < 5163 then
            if h : i < 4669 then
              checkRangeFast_sound ch2A_sk_chk_27 (by omega) (by omega)
            else
              if h : i < 4865 then
                checkRangeFast_sound ch2A_sk_chk_28 (by omega) (by omega)
              else
                checkRangeFast_sound ch2A_sk_chk_29 (by omega) (by omega)
          else
            if h : i < 5352 then
              checkRangeFast_sound ch2A_sk_chk_30 (by omega) (by omega)
            else
              if h : i < 5548 then
                checkRangeFast_sound ch2A_sk_chk_31 (by omega) (by omega)
              else
                checkRangeFast_sound ch2A_sk_chk_32 (by omega) (by omega)
      else
        if h : i < 6914 then
          if h : i < 6231 then
            if h : i < 6035 then
              checkRangeFast_sound ch2A_sk_chk_33 (by omega) (by omega)
            else
              checkRangeFast_sound ch2A_sk_chk_34 (by omega) (by omega)
          else
            if h : i < 6529 then
              checkRangeFast_sound ch2A_sk_chk_35 (by omega) (by omega)
            else
              if h : i < 6718 then
                checkRangeFast_sound ch2A_sk_chk_36 (by omega) (by omega)
              else
                checkRangeFast_sound ch2A_sk_chk_37 (by omega) (by omega)
        else
          if h : i < 7597 then
            if h : i < 7212 then
              checkRangeFast_sound ch2A_sk_chk_38 (by omega) (by omega)
            else
              if h : i < 7401 then
                checkRangeFast_sound ch2A_sk_chk_39 (by omega) (by omega)
              else
                checkRangeFast_sound ch2A_sk_chk_40 (by omega) (by omega)
          else
            if h : i < 7895 then
              checkRangeFast_sound ch2A_sk_chk_41 (by omega) (by omega)
            else
              if h : i < 8084 then
                checkRangeFast_sound ch2A_sk_chk_42 (by omega) (by omega)
              else
                checkRangeFast_sound ch2A_sk_chk_43 (by omega) (by omega)
  else
    if h : i < 13219 then
      if h : i < 10816 then
        if h : i < 9450 then
          if h : i < 8767 then
            if h : i < 8578 then
              checkRangeFast_sound ch2A_sk_chk_44 (by omega) (by omega)
            else
              checkRangeFast_sound ch2A_sk_chk_45 (by omega) (by omega)
          else
            if h : i < 8963 then
              checkRangeFast_sound ch2A_sk_chk_46 (by omega) (by omega)
            else
              if h : i < 9261 then
                checkRangeFast_sound ch2A_sk_chk_47 (by omega) (by omega)
              else
                checkRangeFast_sound ch2A_sk_chk_48 (by omega) (by omega)
        else
          if h : i < 10133 then
            if h : i < 9646 then
              checkRangeFast_sound ch2A_sk_chk_49 (by omega) (by omega)
            else
              if h : i < 9944 then
                checkRangeFast_sound ch2A_sk_chk_50 (by omega) (by omega)
              else
                checkRangeFast_sound ch2A_sk_chk_51 (by omega) (by omega)
          else
            if h : i < 10329 then
              checkRangeFast_sound ch2A_sk_chk_52 (by omega) (by omega)
            else
              if h : i < 10627 then
                checkRangeFast_sound ch2A_sk_chk_53 (by omega) (by omega)
              else
                checkRangeFast_sound ch2A_sk_chk_54 (by omega) (by omega)
      else
        if h : i < 11993 then
          if h : i < 11310 then
            if h : i < 11012 then
              checkRangeFast_sound ch2A_sk_chk_55 (by omega) (by omega)
            else
              checkRangeFast_sound ch2A_sk_chk_56 (by omega) (by omega)
          else
            if h : i < 11499 then
              checkRangeFast_sound ch2A_sk_chk_57 (by omega) (by omega)
            else
              if h : i < 11695 then
                checkRangeFast_sound ch2A_sk_chk_58 (by omega) (by omega)
              else
                checkRangeFast_sound ch2A_sk_chk_59 (by omega) (by omega)
        else
          if h : i < 12601 then
            if h : i < 12182 then
              checkRangeFast_sound ch2A_sk_chk_60 (by omega) (by omega)
            else
              if h : i < 12378 then
                checkRangeFast_sound ch2A_sk_chk_61 (by omega) (by omega)
              else
                checkRangeFast_sound ch2A_sk_chk_62 (by omega) (by omega)
          else
            if h : i < 12824 then
              checkRangeFast_sound ch2A_sk_chk_63 (by omega) (by omega)
            else
              if h : i < 12996 then
                checkRangeFast_sound ch2A_sk_chk_64 (by omega) (by omega)
              else
                checkRangeFast_sound ch2A_sk_chk_65 (by omega) (by omega)
    else
      if h : i < 15468 then
        if h : i < 14232 then
          if h : i < 13614 then
            if h : i < 13442 then
              checkRangeFast_sound ch2A_sk_chk_66 (by omega) (by omega)
            else
              checkRangeFast_sound ch2A_sk_chk_67 (by omega) (by omega)
          else
            if h : i < 13837 then
              checkRangeFast_sound ch2A_sk_chk_68 (by omega) (by omega)
            else
              if h : i < 14060 then
                checkRangeFast_sound ch2A_sk_chk_69 (by omega) (by omega)
              else
                checkRangeFast_sound ch2A_sk_chk_70 (by omega) (by omega)
        else
          if h : i < 14850 then
            if h : i < 14455 then
              checkRangeFast_sound ch2A_sk_chk_71 (by omega) (by omega)
            else
              if h : i < 14678 then
                checkRangeFast_sound ch2A_sk_chk_72 (by omega) (by omega)
              else
                checkRangeFast_sound ch2A_sk_chk_73 (by omega) (by omega)
          else
            if h : i < 15073 then
              checkRangeFast_sound ch2A_sk_chk_74 (by omega) (by omega)
            else
              if h : i < 15296 then
                checkRangeFast_sound ch2A_sk_chk_75 (by omega) (by omega)
              else
                checkRangeFast_sound ch2A_sk_chk_76 (by omega) (by omega)
      else
        if h : i < 16532 then
          if h : i < 15914 then
            if h : i < 15691 then
              checkRangeFast_sound ch2A_sk_chk_77 (by omega) (by omega)
            else
              checkRangeFast_sound ch2A_sk_chk_78 (by omega) (by omega)
          else
            if h : i < 16086 then
              checkRangeFast_sound ch2A_sk_chk_79 (by omega) (by omega)
            else
              if h : i < 16309 then
                checkRangeFast_sound ch2A_sk_chk_80 (by omega) (by omega)
              else
                checkRangeFast_sound ch2A_sk_chk_81 (by omega) (by omega)
        else
          if h : i < 16966 then
            if h : i < 16704 then
              checkRangeFast_sound ch2A_sk_chk_82 (by omega) (by omega)
            else
              if h : i < 16833 then
                checkRangeFast_sound ch2A_sk_chk_83 (by omega) (by omega)
              else
                checkRangeFast_sound ch2A_sk_chk_84 (by omega) (by omega)
          else
            if h : i < 17074 then
              checkRangeFast_sound ch2A_sk_chk_85 (by omega) (by omega)
            else
              if h : i < 17203 then
                checkRangeFast_sound ch2A_sk_chk_86 (by omega) (by omega)
              else
                checkRangeFast_sound ch2A_sk_chk_87 (by omega) (by omega)


theorem ch2A_table_pools_length (iid : Nat) : (ch2A_table iid).pools.length = ch2A_NG :=
  mkFixTableV2_pools_length _ _ _ _ _ _ _

theorem ch2A_table_edges_src_lt {iid u v : Nat} {p : RunColParams}
    (he : (u, v, p) ∈ (ch2A_table iid).edges) : u < ch2A_NG :=
  mkFixTableV2_edges_src_lt he

lemma frozenAdvance_capAge (s : FrozenState) (k : Nat) (c : V10ColState) (b : FrozenBranch) :
    frozenAdvance (capAge s) k c b = frozenAdvance s k c b := rfl

lemma ch2A_skS1_capAge (k : Nat) (s : FrozenState) (b1 : FrozenBranch) :
    ch2A_skS1 k (capAge s) b1 = ch2A_skS1 k s b1 := rfl

lemma ch2A_skS2_capAge (k : Nat) (s : FrozenState) (b1 b2 : FrozenBranch) :
    ch2A_skS2 k (capAge s) b1 b2 = ch2A_skS2 k s b1 b2 := rfl

lemma ch2A_nextAux_capAge (k : Nat) (s s' : FrozenState) (c : V10ColState) (b : FrozenBranch)
    (aux : Nat) : ch2A_nextAux k (capAge s) s' c b aux = ch2A_nextAux k s s' c b aux := by
  unfold ch2A_nextAux; dsimp only
  have hage2 : decide (2 ≤ (capAge s).age) = decide (2 ≤ s.age) :=
    decide_eq_decide.mpr (by unfold capAge; dsimp; omega)
  rw [capAge_total, hage2]; rfl

lemma ch2A_skAux2_capAge (k : Nat) (s : FrozenState) (b1 b2 : FrozenBranch) (aux : Nat) :
    ch2A_skAux2 k (capAge s) b1 b2 aux = ch2A_skAux2 k s b1 b2 aux := by
  unfold ch2A_skAux2; rw [ch2A_skS1_capAge, ch2A_skS2_capAge, ch2A_nextAux_capAge]

lemma ch2A_skBa2_capAge (k : Nat) (s : FrozenState) (b1 b2 : FrozenBranch) (ba : Nat) :
    ch2A_skBa2 k (capAge s) b1 b2 ba = ch2A_skBa2 k s b1 b2 ba := rfl

lemma ch2A_skFa2_capAge (k : Nat) (s : FrozenState) (b1 b2 : FrozenBranch) (fa : Nat) :
    ch2A_skFa2 k (capAge s) b1 b2 fa = ch2A_skFa2 k s b1 b2 fa := rfl

lemma ch2A_skOx2_capAge (k : Nat) (s : FrozenState) (b1 b2 : FrozenBranch) (ba : Nat) (ox3 : Bool) :
    ch2A_skOx2 k (capAge s) b1 b2 ba ox3 = ch2A_skOx2 k s b1 b2 ba ox3 := rfl

/-- The `2!!` branch does not depend on the capped age. -/
lemma frozenBranches_set60_capAge {s : FrozenState} {k : Nat} {b : FrozenBranch}
    (hp : s.prev = .st2) (hb : b ∈ frozenBranches s k .st2) (h6 : b.set60 = true) :
    b ∈ frozenBranches (capAge s) k .st2 := by
  obtain ⟨hadd, hbusy, _⟩ := ch2A_capAge_entry_rel s k .st2
  have hp' : (capAge s).prev = .st2 := hp
  have har : (capAge s).atR = s.atR := rfl
  unfold frozenBranches at hb ⊢; dsimp only at hb ⊢
  simp only [hp, hp', reduceCtorEq, and_self, ↓reduceIte, hadd, hbusy, har] at hb ⊢
  by_cases he0 : (frozenEntry s k .st2).add = 0
  · simp only [he0, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
    rcases hb with rfl | rfl | rfl
    · simp at h6
    · simp at h6
    · right; right; rfl
  · simp only [he0, ↓reduceIte, List.append_nil, List.mem_singleton] at hb
    rw [hb] at h6; simp at h6

/-- Common front part of both skip bridges: the per-node check instantiated at the two `2!!`
branches. -/
private lemma ch2A_sk_front {k : Nat} {s : FrozenState} {b1 b2 : FrozenBranch}
    {aux ba fa : Nat} {ox3 : Bool}
    (hlt : ch2A_gidOf k s aux ba fa ox3 < ch2A_NG)
    (hcnt : Cap2CntInv s) (hag : -1 ≤ s.age) (haux : aux < 3) (hba : ba = 0) (hfa : fa = 1)
    (hrc : s.rClosed = 0) (hrt : s.rTele = 1) (hh6 : s.has60 = false) (hp : s.prev = .st2)
    (har : s.atR.val = 0) (hmg : s.merged = false)
    (hb1 : b1 ∈ frozenBranches s (k + 2) .st2) (h61 : b1.set60 = true)
    (hb2 : b2 ∈ frozenBranches (ch2A_skS1 k s b1) (k + 3) .st2) (h62 : b2.set60 = true) :
    ∃ rid1 rid2, rid1 < ch2A_Nrcp ∧ ch2A_rcps.get rid1 = b1.params s .st2 ∧
      rid2 < ch2A_Nrcp ∧ ch2A_rcps.get rid2 = b2.params (ch2A_skS1 k s b1) .st2 ∧
      ch2A_skContOK (ch2A_gidOf k s aux ba fa ox3) rid1 rid2 k (ch2A_skS2 k s b1 b2)
        (ch2A_skAux2 k s b1 b2 aux) (ch2A_skBa2 k s b1 b2 ba) (ch2A_skFa2 k s b1 b2 fa)
        (ch2A_skOx2 k s b1 b2 ba ox3) = true ∧
      ch2A_skLastOK (ch2A_gidOf k s aux ba fa ox3) rid1 rid2 k (ch2A_skS2 k s b1 b2)
        (ch2A_skAux2 k s b1 b2 aux) (ch2A_skBa2 k s b1 b2 ba) (ch2A_skFa2 k s b1 b2 fa)
        (ch2A_skOx2 k s b1 b2 ba ox3) = true := by
  obtain ⟨hk_eq, hs_eq, haux_eq, hba_eq, hfa_eq, hox_eq⟩ :=
    ch2A_decode_state hlt hcnt hag haux (by omega) (by omega)
  have hchk := ch2A_sk_all _ hlt
  set g := ch2A_gidOf k s aux ba fa ox3
  have hsh : ch2A_skShape g = true := by
    unfold ch2A_skShape
    rw [← hs_eq, ← hfa_eq, ← hba_eq]
    simp [capAge, hrc, hrt, hh6, hp, har, hmg, hba, hfa]
  unfold ch2A_skNodeOK at hchk
  simp only [hsh, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  rw [← hs_eq, ← hk_eq, ← haux_eq, ← hba_eq, ← hfa_eq, ← hox_eq] at hchk
  have h1 := List.all_eq_true.mp hchk b1 (frozenBranches_set60_capAge hp hb1 h61)
  simp only [h61, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ch2A_skS1_capAge,
    ch2A_skS2_capAge, ch2A_skAux2_capAge, ch2A_skBa2_capAge, ch2A_skFa2_capAge,
    ch2A_skOx2_capAge] at h1
  have h2 := List.all_eq_true.mp h1 b2 hb2
  simp only [h62, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2
  have hpar1 : b1.params (capAge s) .st2 = b1.params s .st2 := rfl
  rw [hpar1] at h2
  cases hf1 : ch2A_findRcp (b1.params s .st2) with
  | none => rw [hf1] at h2; simp at h2
  | some rid1 =>
    cases hf2 : ch2A_findRcp (b2.params (ch2A_skS1 k s b1) .st2) with
    | none => rw [hf1, hf2] at h2; simp at h2
    | some rid2 =>
      rw [hf1, hf2] at h2; dsimp only at h2
      rw [Bool.and_eq_true] at h2
      obtain ⟨hrid1, hrcp1⟩ := ch2A_findRcp_some hf1
      obtain ⟨hrid2, hrcp2⟩ := ch2A_findRcp_some hf2
      exact ⟨rid1, rid2, hrid1, hrcp1, hrid2, hrcp2, h2.1, h2.2⟩

/-- **Skipped-`2!!` bridge, continuation.** -/
theorem ch2A_skip_cont {iid k : Nat} {s s3 : FrozenState} {c : V10ColState}
    {b1 b2 b3 : FrozenBranch} {aux ba fa : Nat} {ox3 : Bool}
    (hlt : ch2A_gidOf k s aux ba fa ox3 < ch2A_NG)
    (hcnt : Cap2CntInv s) (hag : -1 ≤ s.age) (haux : aux < 3) (hba : ba = 0) (hfa : fa = 1)
    (hrc : s.rClosed = 0) (hrt : s.rTele = 1) (hh6 : s.has60 = false) (hp : s.prev = .st2)
    (har : s.atR.val = 0) (hmg : s.merged = false)
    (hb1 : b1 ∈ frozenBranches s (k + 2) .st2) (h61 : b1.set60 = true)
    (hb2 : b2 ∈ frozenBranches (ch2A_skS1 k s b1) (k + 3) .st2) (h62 : b2.set60 = true)
    (hc : c ≠ .st3)
    (htr3 : (b3, s3) ∈ frozenTransitions 2 (ch2A_skS2 k s b1 b2) (k + 4) c)
    (hallow : ch2A_stepAllowed (ch2A_skS2 k s b1 b2) c b3 (ch2A_skBa2 k s b1 b2 ba)
      (ch2A_skFa2 k s b1 b2 fa) (ch2A_skOx2 k s b1 b2 ba ox3) = true)
    (hkeep : ((23 ≤ k + 3 && s3.leftBusy) || (37 ≤ k + 3 && s3.total == 2 &&
      ch2A_nextAux (k + 2) (ch2A_skS2 k s b1 b2) s3 c b3 (ch2A_skAux2 k s b1 b2 aux) == 0)) = false) :
    ch2A_gidOf (k + 3) s3 (ch2A_nextAux (k + 2) (ch2A_skS2 k s b1 b2) s3 c b3 (ch2A_skAux2 k s b1 b2 aux))
        (ch2A_nextBAge s3 c b3 (ch2A_skBa2 k s b1 b2 ba))
        (ch2A_nextFAge s3 c b3 (ch2A_skFa2 k s b1 b2 fa))
        (ch2A_nextOx3 (ch2A_skS2 k s b1 b2) s3 c (ch2A_skBa2 k s b1 b2 ba)
          (ch2A_skOx2 k s b1 b2 ba ox3)) < ch2A_NG ∧
    -1 ≤ s3.age ∧
    ∃ T' : FixPoolTable, T'.closedOK = true ∧
      (∀ j < ch2A_NG, T'.poolAt j = (ch2A_table iid).poolAt j) ∧
      (∀ e ∈ (ch2A_table iid).edges, e ∈ T'.edges) ∧
      (ch2A_gidOf k s aux ba fa ox3, ch2A_NG, b1.params s .st2) ∈ T'.edges ∧
      (ch2A_NG, ch2A_NG + 1, b2.params (ch2A_skS1 k s b1) .st2) ∈ T'.edges ∧
      (ch2A_NG + 1,
        ch2A_gidOf (k + 3) s3 (ch2A_nextAux (k + 2) (ch2A_skS2 k s b1 b2) s3 c b3 (ch2A_skAux2 k s b1 b2 aux))
          (ch2A_nextBAge s3 c b3 (ch2A_skBa2 k s b1 b2 ba))
          (ch2A_nextFAge s3 c b3 (ch2A_skFa2 k s b1 b2 fa))
          (ch2A_nextOx3 (ch2A_skS2 k s b1 b2) s3 c (ch2A_skBa2 k s b1 b2 ba)
            (ch2A_skOx2 k s b1 b2 ba ox3)),
        b3.params (ch2A_skS2 k s b1 b2) c) ∈ T'.edges := by
  obtain ⟨rid1, rid2, hrid1, hrcp1, hrid2, hrcp2, hcont, _⟩ :=
    ch2A_sk_front hlt hcnt hag haux hba hfa hrc hrt hh6 hp har hmg hb1 h61 hb2 h62
  unfold ch2A_skContOK at hcont
  have h3 := List.all_eq_true.mp (List.all_eq_true.mp hcont c (mem_allCols5 hc)) (b3, s3) htr3
  simp only [hallow, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hkeep, Bool.and_eq_true,
    decide_eq_true_eq] at h3
  obtain ⟨⟨hg3, hage3⟩, hm⟩ := h3
  refine ⟨hg3, hage3, ?_⟩
  cases hf3 : ch2A_findRcp (b3.params (ch2A_skS2 k s b1 b2) c) with
  | none => rw [hf3] at hm; simp at hm
  | some rid3 =>
    rw [hf3] at hm; dsimp only at hm
    obtain ⟨hrid3, hrcp3⟩ := ch2A_findRcp_some hf3
    have hci := List.all_eq_true.mp hm (ch2A_clusterOf iid)
      (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    unfold ch2A_sk3ClusterOK at hci
    set g := ch2A_gidOf k s aux ba fa ox3
    set g3 := ch2A_gidOf (k + 3) s3
      (ch2A_nextAux (k + 2) (ch2A_skS2 k s b1 b2) s3 c b3 (ch2A_skAux2 k s b1 b2 aux))
      (ch2A_nextBAge s3 c b3 (ch2A_skBa2 k s b1 b2 ba))
      (ch2A_nextFAge s3 c b3 (ch2A_skFa2 k s b1 b2 fa))
      (ch2A_nextOx3 (ch2A_skS2 k s b1 b2) s3 c (ch2A_skBa2 k s b1 b2 ba)
        (ch2A_skOx2 k s b1 b2 ba ox3))
    have hlen := ch2A_table_pools_length iid
    set Q1 := stepPoolI ch2A_vecs ch2A_Ns (ch2A_stepTbl.get rid1)
      (ch2A_pools.get (ch2A_nodePool iid g)) with hQ1
    set Q2 := Q1.map (fun u => stepVecI ch2A_Ns (ch2A_stepTbl.get rid2) u .e) with hQ2
    have hrefl1 : (ch2A_pools.get (ch2A_nodePool iid g)).all (fun svid =>
        vecILeBool (stepVecI ch2A_Ns (ch2A_stepTbl.get rid1) (ch2A_vecs.get svid) .e)
          (stepVecI ch2A_Ns (ch2A_stepTbl.get rid1) (ch2A_vecs.get svid) .e)) = true := by
      rw [List.all_eq_true]; intro svid hsv
      have := List.all_eq_true.mp hci svid hsv
      simp only [Bool.and_eq_true] at this; exact this.1.1
    have hrefl2 : Q1.all (fun u =>
        vecILeBool (stepVecI ch2A_Ns (ch2A_stepTbl.get rid2) u .e)
          (stepVecI ch2A_Ns (ch2A_stepTbl.get rid2) u .e)) = true := by
      rw [hQ1]; unfold stepPoolI
      rw [List.all_map, List.all_eq_true]; intro svid hsv
      have := List.all_eq_true.mp hci svid hsv
      simp only [Bool.and_eq_true] at this; exact this.1.2
    have hdom : Q2.all (fun u =>
        (ch2A_pools.get (ch2A_nodePool iid g3)).any fun dvid =>
          vecILeBool (ch2A_vecs.get dvid) (stepVecI ch2A_Ns (ch2A_stepTbl.get rid3) u .e)) = true := by
      rw [hQ2, hQ1]; unfold stepPoolI
      rw [List.all_map, List.all_map, List.all_eq_true]; intro svid hsv
      have := List.all_eq_true.mp hci svid hsv
      simp only [Bool.and_eq_true] at this; exact this.2
    have he1 : ((ch2A_table iid).poolAt g).all (fun d =>
        (Q1.map (decodeVecI ch2A_stMap)).any fun w =>
          DP10.leShiftBool 0 w (stepColP (ch2A_rcps.get rid1) d)) = true := by
      rw [ch2A_table, mkFixTableV2_poolAt hlt]
      exact bridge_hop_first (ch2A_stbl_all rid1 hrid1) hrefl1
    have he2 : (Q1.map (decodeVecI ch2A_stMap)).all (fun d =>
        (Q2.map (decodeVecI ch2A_stMap)).any fun w =>
          DP10.leShiftBool 0 w (stepColP (ch2A_rcps.get rid2) d)) = true :=
      bridge_hop_mid (ch2A_stbl_all rid2 hrid2) hrefl2
    have he3 : (Q2.map (decodeVecI ch2A_stMap)).all (fun d =>
        ((ch2A_table iid).poolAt g3).any fun w =>
          DP10.leShiftBool 0 w (stepColP (ch2A_rcps.get rid3) d)) = true := by
      rw [ch2A_table, mkFixTableV2_poolAt hg3]
      exact bridge_hop_last (ch2A_stbl_all rid3 hrid3) hdom
    refine ⟨extTable2 (ch2A_table iid) (Q1.map (decodeVecI ch2A_stMap))
        (Q2.map (decodeVecI ch2A_stMap)) g g3 (ch2A_rcps.get rid1) (ch2A_rcps.get rid2)
        (ch2A_rcps.get rid3),
      extTable2_closedOK (ch2A_closedOK iid)
        (fun u v p he => by rw [hlen]; exact ch2A_table_edges_src_lt he)
        (by rw [hlen]; exact hlt) (by rw [hlen]; exact hg3) he1 he2 he3,
      fun j hj => extTable2_poolAt_lt (by rw [hlen]; exact hj),
      fun e he => extTable2_edges_old he, ?_, ?_, ?_⟩
    · rw [← hrcp1, ← hlen]; unfold extTable2; simp
    · rw [← hrcp2, ← hlen]; unfold extTable2; simp
    · rw [← hrcp3, ← hlen]; unfold extTable2; simp

/-- **Skipped-`2!!` bridge, last step.** -/
theorem ch2A_skip_last {iid k cid : Nat} {s : FrozenState} {b1 b2 : FrozenBranch}
    {aux ba fa : Nat} {ox3 : Bool} {cls : Ch2ACls}
    (hlt : ch2A_gidOf k s aux ba fa ox3 < ch2A_NG)
    (hcnt : Cap2CntInv s) (hag : -1 ≤ s.age) (haux : aux < 3) (hba : ba = 0) (hfa : fa = 1)
    (hrc : s.rClosed = 0) (hrt : s.rTele = 1) (hh6 : s.has60 = false) (hp : s.prev = .st2)
    (har : s.atR.val = 0) (hmg : s.merged = false)
    (hb1 : b1 ∈ frozenBranches s (k + 2) .st2) (h61 : b1.set60 = true)
    (hb2 : b2 ∈ frozenBranches (ch2A_skS1 k s b1) (k + 3) .st2) (h62 : b2.set60 = true)
    (hcls : ch2A_clsOf (capAge (ch2A_skS2 k s b1 b2)) (ch2A_skAux2 k s b1 b2 aux) = some cls)
    (hcid : ch2ACanon cls (k + 5) = some cid) :
    ∃ gS, gS < ch2A_NG ∧ gS ∈ ch2A_tgtNodes.get (cid - 269) ∧
      (ch2A_gFS.get gS).prevPrev.hasR = (ch2A_skS2 k s b1 b2).prevPrev.hasR ∧
      (ch2A_gFS.get gS).prev.hasR = (ch2A_skS2 k s b1 b2).prev.hasR ∧
      (ch2A_gFS.get gS).prev.hasL = (ch2A_skS2 k s b1 b2).prev.hasL ∧
      (ch2A_gFS.get gS).merged = (ch2A_skS2 k s b1 b2).merged ∧
      ∃ T' : FixPoolTable, T'.closedOK = true ∧
        (∀ j < ch2A_NG, T'.poolAt j = (ch2A_table iid).poolAt j) ∧
        (∀ e ∈ (ch2A_table iid).edges, e ∈ T'.edges) ∧
        (ch2A_gidOf k s aux ba fa ox3, ch2A_NG, b1.params s .st2) ∈ T'.edges ∧
        (ch2A_NG, gS, b2.params (ch2A_skS1 k s b1) .st2) ∈ T'.edges := by
  obtain ⟨rid1, rid2, hrid1, hrcp1, hrid2, hrcp2, _, hlast⟩ :=
    ch2A_sk_front hlt hcnt hag haux hba hfa hrc hrt hh6 hp har hmg hb1 h61 hb2 h62
  unfold ch2A_skLastOK at hlast
  rw [hcls] at hlast; dsimp only at hlast
  rw [hcid] at hlast; dsimp only at hlast
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hlast
  obtain ⟨⟨⟨⟨⟨⟨hgS, htgt⟩, hf1⟩, hf2⟩, hf3⟩, hf4⟩, hm⟩ := hlast
  set g := ch2A_gidOf k s aux ba fa ox3
  set gS := ch2A_gidOf (k + 2) { ch2A_skS2 k s b1 b2 with atR := 1 } (ch2A_skAux2 k s b1 b2 aux)
    (ch2A_skBa2 k s b1 b2 ba) (ch2A_skFa2 k s b1 b2 fa) (ch2A_skOx2 k s b1 b2 ba ox3)
  refine ⟨gS, hgS, List.contains_iff_mem.mp htgt, hf1, hf2, hf3, hf4, ?_⟩
  have hci := List.all_eq_true.mp hm (ch2A_clusterOf iid)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  unfold ch2A_sk2ClusterOK at hci
  have hlen := ch2A_table_pools_length iid
  have hrefl : (ch2A_pools.get (ch2A_nodePool iid g)).all (fun svid =>
      vecILeBool (stepVecI ch2A_Ns (ch2A_stepTbl.get rid1) (ch2A_vecs.get svid) .e)
        (stepVecI ch2A_Ns (ch2A_stepTbl.get rid1) (ch2A_vecs.get svid) .e)) = true := by
    rw [List.all_eq_true]; intro svid hsv
    have := List.all_eq_true.mp hci svid hsv
    rw [Bool.and_eq_true] at this; exact this.1
  have hdom : (stepPoolI ch2A_vecs ch2A_Ns (ch2A_stepTbl.get rid1)
        (ch2A_pools.get (ch2A_nodePool iid g))).all (fun u =>
      (ch2A_pools.get (ch2A_nodePool iid gS)).any fun dvid =>
        vecILeBool (ch2A_vecs.get dvid) (stepVecI ch2A_Ns (ch2A_stepTbl.get rid2) u .e)) = true := by
    unfold stepPoolI
    rw [List.all_map, List.all_eq_true]; intro svid hsv
    have := List.all_eq_true.mp hci svid hsv
    rw [Bool.and_eq_true] at this; exact this.2
  have he1 : ((ch2A_table iid).poolAt g).all (fun d =>
      ((stepPoolI ch2A_vecs ch2A_Ns (ch2A_stepTbl.get rid1)
        (ch2A_pools.get (ch2A_nodePool iid g))).map (decodeVecI ch2A_stMap)).any fun w =>
        DP10.leShiftBool 0 w (stepColP (ch2A_rcps.get rid1) d)) = true := by
    rw [ch2A_table, mkFixTableV2_poolAt hlt]
    exact bridge_hop_first (ch2A_stbl_all rid1 hrid1) hrefl
  have he2 : ((stepPoolI ch2A_vecs ch2A_Ns (ch2A_stepTbl.get rid1)
        (ch2A_pools.get (ch2A_nodePool iid g))).map (decodeVecI ch2A_stMap)).all (fun d =>
      ((ch2A_table iid).poolAt gS).any fun w =>
        DP10.leShiftBool 0 w (stepColP (ch2A_rcps.get rid2) d)) = true := by
    rw [ch2A_table, mkFixTableV2_poolAt hgS]
    exact bridge_hop_last (ch2A_stbl_all rid2 hrid2) hdom
  refine ⟨extTable1 (ch2A_table iid) _ g gS (ch2A_rcps.get rid1) (ch2A_rcps.get rid2),
    extTable1_closedOK (ch2A_closedOK iid)
      (fun u v p he => by rw [hlen]; exact ch2A_table_edges_src_lt he)
      (by rw [hlen]; exact hlt) (by rw [hlen]; exact hgS) he1 he2,
    fun j hj => extTable1_poolAt_lt (by rw [hlen]; exact hj),
    fun e he => extTable1_edges_old he, ?_, ?_⟩
  · rw [← hrcp1]
    have := extTable1_edge1 (ch2A_table iid)
      ((stepPoolI ch2A_vecs ch2A_Ns (ch2A_stepTbl.get rid1)
        (ch2A_pools.get (ch2A_nodePool iid g))).map (decodeVecI ch2A_stMap))
      g gS (ch2A_rcps.get rid1) (ch2A_rcps.get rid2)
    rwa [hlen] at this
  · rw [← hrcp2]
    have := extTable1_edge2 (ch2A_table iid)
      ((stepPoolI ch2A_vecs ch2A_Ns (ch2A_stepTbl.get rid1)
        (ch2A_pools.get (ch2A_nodePool iid g))).map (decodeVecI ch2A_stMap))
      g gS (ch2A_rcps.get rid1) (ch2A_rcps.get rid2)
    rwa [hlen] at this

end Erdos1066.Lower19_72.CertRuleCh2A
