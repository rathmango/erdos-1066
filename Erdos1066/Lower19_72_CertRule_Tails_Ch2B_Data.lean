module

public import Erdos1066.Lower19_72_CertRule_Tails_Ch2B_D0
public import Erdos1066.Lower19_72_CertRule_Tails_Ch2B_D1
public import Erdos1066.Lower19_72_CertRule_Tails_Ch2B_D2
public import Erdos1066.Lower19_72_CertRule_Tails_Ch2B_D3
public import Erdos1066.Lower19_72_CertRule_Tails_Ch2B_D4
public import Erdos1066.Lower19_72_CertRule_Tails_Ch2B_D5
public import Erdos1066.Lower19_72_CertRule_Tails_Ch2B_D6
public import Erdos1066.Lower19_72_CertRule_Tails_Ch2B_D7

@[expose] public section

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

set_option maxRecDepth 200000

def ch2B_vecs : T16 Vec := .n ch2B_vecs_0 ch2B_vecs_1 ch2B_vecs_2 ch2B_vecs_3 ch2B_vecs_4 ch2B_vecs_5 ch2B_vecs_6 ch2B_vecs_7 ch2B_vecs_8 ch2B_vecs_9 ch2B_vecs_10 ch2B_vecs_11 ch2B_vecs_12 ch2B_vecs_13 ch2B_vecs_14 ch2B_vecs_15
def ch2B_nodes : T16 PoolRef := .n ch2B_nodes_0 ch2B_nodes_1 ch2B_nodes_2 ch2B_nodes_3 ch2B_nodes_4 ch2B_nodes_5 ch2B_nodes_6 ch2B_nodes_7 ch2B_nodes_8 ch2B_nodes_9 ch2B_nodes_10 ch2B_nodes_11 ch2B_nodes_12 ch2B_nodes_13 ch2B_nodes_14 ch2B_nodes_15
def ch2B_adj : T16 (List (Nat × RunColParams)) := .n ch2B_adj_0 ch2B_adj_1 ch2B_adj_2 ch2B_adj_3 ch2B_adj_4 ch2B_adj_5 ch2B_adj_6 ch2B_adj_7 ch2B_adj_8 ch2B_adj_9 ch2B_adj_10 ch2B_adj_11 ch2B_adj_12 ch2B_adj_13 ch2B_adj_14 ch2B_adj_15
def ch2B_wits : T16 AdjWits := .n ch2B_wits_0 ch2B_wits_1 ch2B_wits_2 ch2B_wits_3 ch2B_wits_4 ch2B_wits_5 ch2B_wits_6 ch2B_wits_7 ch2B_wits_8 ch2B_wits_9 ch2B_wits_10 ch2B_wits_11 ch2B_wits_12 ch2B_wits_13 ch2B_wits_14 ch2B_wits_15
def ch2B_codeOf : T16 Nat := .n ch2B_codeOf_0 ch2B_codeOf_1 ch2B_codeOf_2 ch2B_codeOf_3 ch2B_codeOf_4 ch2B_codeOf_5 ch2B_codeOf_6 ch2B_codeOf_7 ch2B_codeOf_8 ch2B_codeOf_9 ch2B_codeOf_10 ch2B_codeOf_11 ch2B_codeOf_12 ch2B_codeOf_13 ch2B_codeOf_14 ch2B_codeOf_15
def ch2B_phOf : T16 Nat := .n ch2B_phOf_0 ch2B_phOf_1 ch2B_phOf_2 ch2B_phOf_3 ch2B_phOf_4 ch2B_phOf_5 ch2B_phOf_6 ch2B_phOf_7 ch2B_phOf_8 ch2B_phOf_9 ch2B_phOf_10 ch2B_phOf_11 ch2B_phOf_12 ch2B_phOf_13 ch2B_phOf_14 ch2B_phOf_15
def ch2B_lmOf : T16 Nat := .n ch2B_lmOf_0 ch2B_lmOf_1 ch2B_lmOf_2 ch2B_lmOf_3 ch2B_lmOf_4 ch2B_lmOf_5 ch2B_lmOf_6 ch2B_lmOf_7 ch2B_lmOf_8 ch2B_lmOf_9 ch2B_lmOf_10 ch2B_lmOf_11 ch2B_lmOf_12 ch2B_lmOf_13 ch2B_lmOf_14 ch2B_lmOf_15
def ch2B_rmOf : T16 Nat := .n ch2B_rmOf_0 ch2B_rmOf_1 ch2B_rmOf_2 ch2B_rmOf_3 ch2B_rmOf_4 ch2B_rmOf_5 ch2B_rmOf_6 ch2B_rmOf_7 ch2B_rmOf_8 ch2B_rmOf_9 ch2B_rmOf_10 ch2B_rmOf_11 ch2B_rmOf_12 ch2B_rmOf_13 ch2B_rmOf_14 ch2B_rmOf_15
def ch2B_lfOf : T16 Bool := .n ch2B_lfOf_0 ch2B_lfOf_1 ch2B_lfOf_2 ch2B_lfOf_3 ch2B_lfOf_4 ch2B_lfOf_5 ch2B_lfOf_6 ch2B_lfOf_7 ch2B_lfOf_8 ch2B_lfOf_9 ch2B_lfOf_10 ch2B_lfOf_11 ch2B_lfOf_12 ch2B_lfOf_13 ch2B_lfOf_14 ch2B_lfOf_15
def ch2B_p1xOf : T16 Bool := .n ch2B_p1xOf_0 ch2B_p1xOf_1 ch2B_p1xOf_2 ch2B_p1xOf_3 ch2B_p1xOf_4 ch2B_p1xOf_5 ch2B_p1xOf_6 ch2B_p1xOf_7 ch2B_p1xOf_8 ch2B_p1xOf_9 ch2B_p1xOf_10 ch2B_p1xOf_11 ch2B_p1xOf_12 ch2B_p1xOf_13 ch2B_p1xOf_14 ch2B_p1xOf_15
def ch2B_fsOf : T16 FrozenState := .n ch2B_fsOf_0 ch2B_fsOf_1 ch2B_fsOf_2 ch2B_fsOf_3 ch2B_fsOf_4 ch2B_fsOf_5 ch2B_fsOf_6 ch2B_fsOf_7 ch2B_fsOf_8 ch2B_fsOf_9 ch2B_fsOf_10 ch2B_fsOf_11 ch2B_fsOf_12 ch2B_fsOf_13 ch2B_fsOf_14 ch2B_fsOf_15
def ch2B_wClose : T16 (List (Nat × Nat)) := .n ch2B_wClose_0 ch2B_wClose_1 ch2B_wClose_2 ch2B_wClose_3 ch2B_wClose_4 ch2B_wClose_5 ch2B_wClose_6 ch2B_wClose_7 ch2B_wClose_8 ch2B_wClose_9 ch2B_wClose_10 ch2B_wClose_11 ch2B_wClose_12 ch2B_wClose_13 ch2B_wClose_14 ch2B_wClose_15
def ch2B_table : FixPoolTable := mkFixTableAdj ch2B_N ch2B_vecs ch2B_nodes ch2B_adj

def ch2B_ctrlPre (lm : Nat) (s : FrozenState) : Nat :=
  bsearchT16 ch2B_codeOf ch2B_N (ch2B_preCode lm s)

def ch2B_ctrlPost (lm rm : Nat) (lf p1x : Bool) (s : FrozenState) : Nat :=
  bsearchT16 ch2B_codeOf ch2B_N (ch2B_postCode lm rm lf p1x s)

def ch2B_checkNodeMeta (cid : Nat) : Bool :=
  let ph := ch2B_phOf.get cid
  let lm := ch2B_lmOf.get cid
  let rm := ch2B_rmOf.get cid
  let lf := ch2B_lfOf.get cid
  let p1x := ch2B_p1xOf.get cid
  let s := ch2B_fsOf.get cid
  let metaOK := decide (ph < 2) && decide (lm ≤ 20) && decide (rm < 20) &&
    cap2CntInvBool s && decide (-1 ≤ s.age) && decide (s.age ≤ 2) &&
    Nat.beq (ch2B_rawCode ph lm rm lf p1x s) (ch2B_codeOf.get cid)
  let preOK :=
    if ph = 0 then
      let st3OK := (frozenTransitions 2 s (lm + 1) .st3).all fun bs =>
        let lf_raw := decide (2 ≤ lm) && !s.leftBusy && decide (s.inOneX.val ≠ 1)
        let cid2 := ch2B_ctrlPost lm 0 lf_raw false bs.2
        decide (cid2 < ch2B_N) && (ch2B_adj.get cid).any (fun e => e.1 == cid2 && e.2 == bs.1.params s .st3)
      let contOK :=
        if s.total = 0 then
          allCols5.all fun c =>
            (frozenTransitions 2 s (lm + 1) c).all fun bs =>
              if bs.2.total ≤ 1 then
                let cid2 := ch2B_ctrlPre (lm + 1) bs.2
                decide (cid2 < ch2B_N) && (ch2B_adj.get cid).any (fun e => e.1 == cid2 && e.2 == bs.1.params s c)
              else true
        else true
      decide (1 ≤ lm) && st3OK && contOK
    else true
  let postOK :=
    if ph = 1 then
      let cols := if rm = 0 then allCols6 else allCols5
      let stepsOK := cols.all fun c =>
        (frozenTransitions 2 s (lm + rm + 2) c).all fun bs =>
          if ch2B_postAllowed rm p1x s c bs.1 then
            let np1x := ch2B_nextP1x rm p1x s c
            let cid2 := ch2B_ctrlPost lm (rm + 1) lf np1x bs.2
            decide (cid2 < ch2B_N) && (ch2B_adj.get cid).any (fun e => e.1 == cid2 && e.2 == bs.1.params s c)
          else true
      let rf := decide (2 ≤ rm) && decide (s.prev = .st2)
      let needClose := ¬ (lm = 0 ∧ rm = 0) ∧ (lm = 20 ∨ ch2BCanon lf rf lm rm = none)
      let closeOK :=
        if needClose then
          checkPoolExtractClose0 ch2B_vecs true s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged s.prev.is3
            (ch2B_nodes.get cid) (ch2B_wClose.get cid)
        else true
      stepsOK && closeOK
    else true
  metaOK && preOK && postOK

end Erdos1066.Lower19_72.CertRuleTails
