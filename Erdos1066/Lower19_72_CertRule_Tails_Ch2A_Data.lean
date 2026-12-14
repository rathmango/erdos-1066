module

public import Erdos1066.Lower19_72_CertRule_Tails_Ch2A_D0
public import Erdos1066.Lower19_72_CertRule_Tails_Ch2A_D1
public import Erdos1066.Lower19_72_CertRule_Tails_Ch2A_D2
public import Erdos1066.Lower19_72_CertRule_Tails_Ch2A_D3
public import Erdos1066.Lower19_72_CertRule_Tails_Ch2A_D4
public import Erdos1066.Lower19_72_CertRule_Tails_Ch2A_D5
public import Erdos1066.Lower19_72_CertRule_Tails_Ch2A_D6
public import Erdos1066.Lower19_72_CertRule_Tails_Ch2A_D7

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

def ch2A_vecs : T16 Vec := .n ch2A_vecs_0 ch2A_vecs_1 ch2A_vecs_2 ch2A_vecs_3 ch2A_vecs_4 ch2A_vecs_5 ch2A_vecs_6 ch2A_vecs_7 ch2A_vecs_8 ch2A_vecs_9 ch2A_vecs_10 ch2A_vecs_11 ch2A_vecs_12 ch2A_vecs_13 ch2A_vecs_14 ch2A_vecs_15
def ch2A_nodes : T16 PoolRef := .n ch2A_nodes_0 ch2A_nodes_1 ch2A_nodes_2 ch2A_nodes_3 ch2A_nodes_4 ch2A_nodes_5 ch2A_nodes_6 ch2A_nodes_7 ch2A_nodes_8 ch2A_nodes_9 ch2A_nodes_10 ch2A_nodes_11 ch2A_nodes_12 ch2A_nodes_13 ch2A_nodes_14 ch2A_nodes_15
def ch2A_adj : T16 (List (Nat × RunColParams)) := .n ch2A_adj_0 ch2A_adj_1 ch2A_adj_2 ch2A_adj_3 ch2A_adj_4 ch2A_adj_5 ch2A_adj_6 ch2A_adj_7 ch2A_adj_8 ch2A_adj_9 ch2A_adj_10 ch2A_adj_11 ch2A_adj_12 ch2A_adj_13 ch2A_adj_14 ch2A_adj_15
def ch2A_wits : T16 AdjWits := .n ch2A_wits_0 ch2A_wits_1 ch2A_wits_2 ch2A_wits_3 ch2A_wits_4 ch2A_wits_5 ch2A_wits_6 ch2A_wits_7 ch2A_wits_8 ch2A_wits_9 ch2A_wits_10 ch2A_wits_11 ch2A_wits_12 ch2A_wits_13 ch2A_wits_14 ch2A_wits_15
def ch2A_codeOf : T16 Nat := .n ch2A_codeOf_0 ch2A_codeOf_1 ch2A_codeOf_2 ch2A_codeOf_3 ch2A_codeOf_4 ch2A_codeOf_5 ch2A_codeOf_6 ch2A_codeOf_7 ch2A_codeOf_8 ch2A_codeOf_9 ch2A_codeOf_10 ch2A_codeOf_11 ch2A_codeOf_12 ch2A_codeOf_13 ch2A_codeOf_14 ch2A_codeOf_15
def ch2A_keffOf : T16 Nat := .n ch2A_keffOf_0 ch2A_keffOf_1 ch2A_keffOf_2 ch2A_keffOf_3 ch2A_keffOf_4 ch2A_keffOf_5 ch2A_keffOf_6 ch2A_keffOf_7 ch2A_keffOf_8 ch2A_keffOf_9 ch2A_keffOf_10 ch2A_keffOf_11 ch2A_keffOf_12 ch2A_keffOf_13 ch2A_keffOf_14 ch2A_keffOf_15
def ch2A_auxOf : T16 Nat := .n ch2A_auxOf_0 ch2A_auxOf_1 ch2A_auxOf_2 ch2A_auxOf_3 ch2A_auxOf_4 ch2A_auxOf_5 ch2A_auxOf_6 ch2A_auxOf_7 ch2A_auxOf_8 ch2A_auxOf_9 ch2A_auxOf_10 ch2A_auxOf_11 ch2A_auxOf_12 ch2A_auxOf_13 ch2A_auxOf_14 ch2A_auxOf_15
def ch2A_fsOf : T16 FrozenState := .n ch2A_fsOf_0 ch2A_fsOf_1 ch2A_fsOf_2 ch2A_fsOf_3 ch2A_fsOf_4 ch2A_fsOf_5 ch2A_fsOf_6 ch2A_fsOf_7 ch2A_fsOf_8 ch2A_fsOf_9 ch2A_fsOf_10 ch2A_fsOf_11 ch2A_fsOf_12 ch2A_fsOf_13 ch2A_fsOf_14 ch2A_fsOf_15
def ch2A_wClose : T16 (List (Nat × Nat)) := .n ch2A_wClose_0 ch2A_wClose_1 ch2A_wClose_2 ch2A_wClose_3 ch2A_wClose_4 ch2A_wClose_5 ch2A_wClose_6 ch2A_wClose_7 ch2A_wClose_8 ch2A_wClose_9 ch2A_wClose_10 ch2A_wClose_11 ch2A_wClose_12 ch2A_wClose_13 ch2A_wClose_14 ch2A_wClose_15
def ch2A_table : FixPoolTable := mkFixTableAdj ch2A_N ch2A_vecs ch2A_nodes ch2A_adj

def ch2A_ctrl (step : Nat) (s : FrozenState) (aux : Nat) : Nat :=
  if s.prevPrev = .st3 ∨ s.prev = .st3 then ch2A_N
  else bsearchT16 ch2A_codeOf ch2A_N (ch2A_code step s aux)

def ch2A_nextAux (step : Nat) (s s' : FrozenState) (c : V10ColState) (b : FrozenBranch) (aux : Nat) : Nat :=
  let isP2 : Bool := decide (s.prev = .st2) && decide (c = .st2) && decide (b.budget = .absent) && decide (s.inOneX.val = 0)
  if s'.total = 0 then 0
  else if s'.total = 1 then
    if s.total = 0 then (if isP2 then (if step = 1 ∧ !s.leftBusy then 2 else 1) else 0) else aux
  else
    if s.total = 1 then (if 1 ≤ aux ∧ isP2 ∧ 2 ≤ s.age then (if aux = 2 then 2 else 1) else 0)
    else if s.total = 2 then aux
    else 0

def ch2A_clsOf (k : Nat) (s : FrozenState) (aux : Nat) : Ch2ACls :=
  let lf := !s.leftBusy
  let rf := decide (s.prev = .st2) && (decide (s.total = 0) || decide (2 ≤ s.age))
  let isL1 := decide (aux = 2)
  let isR1 := decide (2 ≤ k) && decide (s.age = 1) && decide (s.prev = .st2)
  if s.total = 1 then .r01
  else if aux = 0 then
    if lf && rf then .mid_ov1x else if lf then .R_ov1x else if rf then .L_ov1x else .LR_ov1x
  else
    if lf && rf then .mid_d2b
    else if lf then (if isR1 then .R_d2b_1tau else .R_d2b_02tau)
    else if rf then (if isL1 then .L_d2b_1tau else .L_d2b_02tau)
    else if isL1 && isR1 then .LR_d2b_TT
    else if isL1 then .LR_d2b_TF
    else if isR1 then .LR_d2b_FT
    else .LR_d2b_FF

def ch2A_checkNodeMeta (cid : Nat) : Bool :=
  let ke := ch2A_keffOf.get cid
  let s := ch2A_fsOf.get cid
  let ax := ch2A_auxOf.get cid
  let metaOK := decide (ke ≤ 40) && decide (s.prevPrev ≠ .st3) && decide (s.prev ≠ .st3) &&
    cap2CntInvBool s && decide (-1 ≤ s.age) && decide (s.age ≤ 2) && decide (ax < 3) &&
    (decide (ke < 40) || (!s.leftBusy && (decide (s.inOneX.val = 0) || decide (s.inOneX.val = 2)) && decide (ax = 0))) &&
    (decide (ke = 40) || (!(decide (23 ≤ ke) && s.leftBusy) && !(decide (37 ≤ ke) && decide (s.total = 2) && decide (ax = 0)))) &&
    (decide (s.total ≠ 0) || decide (ax = 0)) &&
    (decide (ke < 23) || decide (ax ≠ 2)) &&
    Nat.beq (ch2A_rawCode ke s ax) (ch2A_codeOf.get cid)
  let stepsOK := allCols5.all fun c =>
    (frozenTransitions 2 s (ke + 2) c).all fun bs =>
      let ax' := ch2A_nextAux ke s bs.2 c bs.1 ax
      let cid2 := ch2A_ctrl (ke + 1) bs.2 ax'
      decide (cid2 < ch2A_N) &&
      (ch2A_adj.get cid).any (fun e => e.1 == cid2 && e.2 == bs.1.params s c)
  let needClose := 1 ≤ ke ∧ s.total ≠ 0 ∧ (ke = 40 ∨ ch2ACanon (ch2A_clsOf ke s ax) (ke + 3) = none)
  let closeOK :=
    if needClose then
      checkPoolExtractClose0 ch2A_vecs true s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged s.prev.is3
        (ch2A_nodes.get cid) (ch2A_wClose.get cid)
    else true
  metaOK && stepsOK && closeOK

end Erdos1066.Lower19_72.CertRuleTails
