module

public import Erdos1066.Lower19_72_CertRule_Tails_Clean1_D0
public import Erdos1066.Lower19_72_CertRule_Tails_Clean1_D1a
public import Erdos1066.Lower19_72_CertRule_Tails_Clean1_D1b
public import Erdos1066.Lower19_72_CertRule_Tails_Clean1_D2
public import Erdos1066.Lower19_72_CertRule_Tails_Clean1_D3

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

def clean1_vecs : T16 Vec := .n clean1_vecs_0 clean1_vecs_1 clean1_vecs_2 clean1_vecs_3 clean1_vecs_4 clean1_vecs_5 clean1_vecs_6 clean1_vecs_7 clean1_vecs_8 clean1_vecs_9 clean1_vecs_10 clean1_vecs_11 clean1_vecs_12 clean1_vecs_13 clean1_vecs_14 clean1_vecs_15
def clean1_nodes : T16 PoolRef := .n clean1_nodes_0 clean1_nodes_1 clean1_nodes_2 clean1_nodes_3 clean1_nodes_4 clean1_nodes_5 clean1_nodes_6 clean1_nodes_7 clean1_nodes_8 clean1_nodes_9 clean1_nodes_10 clean1_nodes_11 clean1_nodes_12 clean1_nodes_13 clean1_nodes_14 clean1_nodes_15
def clean1_adj : T16 (List (Nat × RunColParams)) := .n clean1_adj_0 clean1_adj_1 clean1_adj_2 clean1_adj_3 clean1_adj_4 clean1_adj_5 clean1_adj_6 clean1_adj_7 clean1_adj_8 clean1_adj_9 clean1_adj_10 clean1_adj_11 clean1_adj_12 clean1_adj_13 clean1_adj_14 clean1_adj_15
def clean1_wits : T16 AdjWits := .n clean1_wits_0 clean1_wits_1 clean1_wits_2 clean1_wits_3 clean1_wits_4 clean1_wits_5 clean1_wits_6 clean1_wits_7 clean1_wits_8 clean1_wits_9 clean1_wits_10 clean1_wits_11 clean1_wits_12 clean1_wits_13 clean1_wits_14 clean1_wits_15
def clean1_ctrlTree : T16 Nat := .n clean1_ctrlTree_0 clean1_ctrlTree_1 clean1_ctrlTree_2 clean1_ctrlTree_3 clean1_ctrlTree_4 clean1_ctrlTree_5 clean1_ctrlTree_6 clean1_ctrlTree_7 clean1_ctrlTree_8 clean1_ctrlTree_9 clean1_ctrlTree_10 clean1_ctrlTree_11 clean1_ctrlTree_12 clean1_ctrlTree_13 clean1_ctrlTree_14 clean1_ctrlTree_15
def clean1_codeOf : T16 Nat := .n clean1_codeOf_0 clean1_codeOf_1 clean1_codeOf_2 clean1_codeOf_3 clean1_codeOf_4 clean1_codeOf_5 clean1_codeOf_6 clean1_codeOf_7 clean1_codeOf_8 clean1_codeOf_9 clean1_codeOf_10 clean1_codeOf_11 clean1_codeOf_12 clean1_codeOf_13 clean1_codeOf_14 clean1_codeOf_15
def clean1_keffOf : T16 Nat := .n clean1_keffOf_0 clean1_keffOf_1 clean1_keffOf_2 clean1_keffOf_3 clean1_keffOf_4 clean1_keffOf_5 clean1_keffOf_6 clean1_keffOf_7 clean1_keffOf_8 clean1_keffOf_9 clean1_keffOf_10 clean1_keffOf_11 clean1_keffOf_12 clean1_keffOf_13 clean1_keffOf_14 clean1_keffOf_15
def clean1_p2Of : T16 Bool := .n clean1_p2Of_0 clean1_p2Of_1 clean1_p2Of_2 clean1_p2Of_3 clean1_p2Of_4 clean1_p2Of_5 clean1_p2Of_6 clean1_p2Of_7 clean1_p2Of_8 clean1_p2Of_9 clean1_p2Of_10 clean1_p2Of_11 clean1_p2Of_12 clean1_p2Of_13 clean1_p2Of_14 clean1_p2Of_15
def clean1_ok12Of : T16 Bool := .n clean1_ok12Of_0 clean1_ok12Of_1 clean1_ok12Of_2 clean1_ok12Of_3 clean1_ok12Of_4 clean1_ok12Of_5 clean1_ok12Of_6 clean1_ok12Of_7 clean1_ok12Of_8 clean1_ok12Of_9 clean1_ok12Of_10 clean1_ok12Of_11 clean1_ok12Of_12 clean1_ok12Of_13 clean1_ok12Of_14 clean1_ok12Of_15
def clean1_fsOf : T16 FrozenState := .n clean1_fsOf_0 clean1_fsOf_1 clean1_fsOf_2 clean1_fsOf_3 clean1_fsOf_4 clean1_fsOf_5 clean1_fsOf_6 clean1_fsOf_7 clean1_fsOf_8 clean1_fsOf_9 clean1_fsOf_10 clean1_fsOf_11 clean1_fsOf_12 clean1_fsOf_13 clean1_fsOf_14 clean1_fsOf_15
def clean1_wCloseH1 : T16 (List (Nat × Nat)) := .n clean1_wCloseH1_0 clean1_wCloseH1_1 clean1_wCloseH1_2 clean1_wCloseH1_3 clean1_wCloseH1_4 clean1_wCloseH1_5 clean1_wCloseH1_6 clean1_wCloseH1_7 clean1_wCloseH1_8 clean1_wCloseH1_9 clean1_wCloseH1_10 clean1_wCloseH1_11 clean1_wCloseH1_12 clean1_wCloseH1_13 clean1_wCloseH1_14 clean1_wCloseH1_15
def clean1_wCloseM5e : T16 (List (Nat × Nat)) := .n clean1_wCloseM5e_0 clean1_wCloseM5e_1 clean1_wCloseM5e_2 clean1_wCloseM5e_3 clean1_wCloseM5e_4 clean1_wCloseM5e_5 clean1_wCloseM5e_6 clean1_wCloseM5e_7 clean1_wCloseM5e_8 clean1_wCloseM5e_9 clean1_wCloseM5e_10 clean1_wCloseM5e_11 clean1_wCloseM5e_12 clean1_wCloseM5e_13 clean1_wCloseM5e_14 clean1_wCloseM5e_15
def clean1_wCloseMnte : T16 (List (Nat × Nat)) := .n clean1_wCloseMnte_0 clean1_wCloseMnte_1 clean1_wCloseMnte_2 clean1_wCloseMnte_3 clean1_wCloseMnte_4 clean1_wCloseMnte_5 clean1_wCloseMnte_6 clean1_wCloseMnte_7 clean1_wCloseMnte_8 clean1_wCloseMnte_9 clean1_wCloseMnte_10 clean1_wCloseMnte_11 clean1_wCloseMnte_12 clean1_wCloseMnte_13 clean1_wCloseMnte_14 clean1_wCloseMnte_15
def clean1_table : FixPoolTable := mkFixTableAdj clean1_N clean1_vecs clean1_nodes clean1_adj


def clean1_ctrl (step : Nat) (s : FrozenState) (p2 ok12 : Bool) : Nat :=
  if s.prevPrev = .st3 ∨ s.prev = .st3 then clean1_N
  else clean1_ctrlTree.get (clean1_code step s p2 ok12)

def clean1_nextP2 (s s' : FrozenState) (c : V10ColState) (b : FrozenBranch) (p2 : Bool) : Bool :=
  if s'.total = 0 then false
  else if s.total = 0 ∧ s'.total = 1 then
    decide (s.prev = .st2) && decide (c = .st2) && decide (b.budget = .absent) && decide (s.inOneX.val = 0)
  else p2

def clean1_nextOk12 (step : Nat) (s s' : FrozenState) (c : V10ColState) (b : FrozenBranch) (ok12 : Bool) : Bool :=
  if s'.total = 0 then false
  else if s.total = 0 ∧ s'.total = 1 then
    decide (step = 1) && !s.leftBusy && decide (s.prev = .st2) && decide (c = .st2) &&
    decide (b.budget = .absent) && decide (s.inOneX.val = 0)
  else ok12

def clean1_h1ClsOf (k : Nat) (s : FrozenState) (p2 ok12 : Bool) : H1Cls :=
  let lf := !s.leftBusy
  let rf := decide (s.prev = .st2) && (decide (s.total = 0) || decide (2 ≤ s.age))
  let isL1 := decide (4 ≤ k) && ok12 && p2
  let isR1 := decide (4 ≤ k) && decide (s.age = 1) && decide (s.prevPrev = .st2) && decide (s.prev = .st2) && s.merged && p2
  if s.total = 0 then .r0
  else if lf && rf then (if p2 then .mid_bf else .mid_1x)
  else if lf && !rf then (if isR1 then .R_1tau else if p2 then .R_02tau_bf else .R_02tau_1x)
  else if !lf && rf then (if isL1 then .L_1tau else if p2 then .L_02tau_bf else .L_02tau_1x)
  else .r0

def clean1_endH3ClsOf (s : FrozenState) (p2 ok12 : Bool) : H3Cls :=
  if s.total = 0 then .r0
  else if !s.leftBusy then (if p2 then .free_bf else .free_1x)
  else if p2 && ok12 then .tau_bf
  else .r0

def clean1_checkNodeMeta (cid : Nat) : Bool :=
  let keff := clean1_keffOf.get cid
  let s := clean1_fsOf.get cid
  let p2 := clean1_p2Of.get cid
  let ok12 := clean1_ok12Of.get cid
  let metaOK := decide (keff ≤ 24) && decide (s.prevPrev ≠ .st3) && decide (s.prev ≠ .st3) &&
    decide (s.rClosed ≤ 1) && decide (s.rTele = 0) && !s.has60 &&
    (decide (keff < 24) || (!s.leftBusy && (decide (s.inOneX.val = 0) || decide (s.inOneX.val = 2)))) &&
    decide (-1 ≤ s.age) && decide (s.age ≤ 2) &&
    (!p2 || (decide (keff < 23) && decide (s.rClosed = 1))) &&
    (!ok12 || (decide (keff < 13) && p2 && decide (s.rClosed = 1))) &&
    Nat.beq (clean1_code keff s p2 ok12) (clean1_codeOf.get cid)
  let stepsOK := allCols5.all fun c =>
    (frozenTransitions 1 s (keff + 2) c).all fun bs =>
      let p2' := clean1_nextP2 s bs.2 c bs.1 p2
      let ok12' := clean1_nextOk12 keff s bs.2 c bs.1 ok12
      let cid2 := clean1_ctrl (keff + 1) bs.2 p2' ok12'
      decide (cid2 < clean1_N) &&
      (clean1_adj.get cid).any (fun e => e.1 == cid2 && e.2 == bs.1.params s c)
  let needH1 := 1 ≤ keff ∧ (23 ≤ keff ∨ cleanH1Canon (clean1_h1ClsOf keff s p2 ok12) (keff + 3) = none)
  let closeH1OK :=
    if needH1 then
      checkPoolExtractClose0 clean1_vecs true s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged s.prev.is3
        (clean1_nodes.get cid) (clean1_wCloseH1.get cid)
    else true
  let needM5e := 1 ≤ keff ∧ (keff = 24 ∨ (endH3SetCanon .m5e (keff + 2) = none ∧ endH3ClsCanon .m5e (clean1_endH3ClsOf s p2 ok12) (keff + 2) = none))
  let closeM5eOK :=
    if needM5e then
      checkPoolExtractPlainClose0 clean1_vecs true s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged s.prev.is3 true
        (clean1_nodes.get cid) (clean1_wCloseM5e.get cid)
    else true
  let needMnte := 1 ≤ keff ∧ (keff = 24 ∨ (endH3SetCanon .mnte (keff + 2) = none ∧ endH3ClsCanon .mnte (clean1_endH3ClsOf s p2 ok12) (keff + 2) = none))
  let closeMnteOK :=
    if needMnte then
      checkPoolExtractPlainClose0 clean1_vecs true s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged s.prev.is3 false
        (clean1_nodes.get cid) (clean1_wCloseMnte.get cid)
    else true
  metaOK && stepsOK && closeH1OK && closeM5eOK && closeMnteOK

end Erdos1066.Lower19_72.CertRuleTails
