module

public import Erdos1066.Lower19_72_CertRule_Tails_Mnti_D0
public import Erdos1066.Lower19_72_CertRule_Tails_Mnti_D1
public import Erdos1066.Lower19_72_CertRule_Tails_Mnti_D2
public import Erdos1066.Lower19_72_CertRule_Tails_Mnti_D3
public import Erdos1066.Lower19_72_CertRule_Tails_Mnti_D4
public import Erdos1066.Lower19_72_CertRule_Tails_Mnti_D5
public import Erdos1066.Lower19_72_CertRule_Tails_Mnti_D6
public import Erdos1066.Lower19_72_CertRule_Tails_Mnti_D7

@[expose] public section

namespace Erdos1066.Lower19_72.CertRuleTails
open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPRun (DP10 State10)
open Erdos1066.Lower19_72.DPCorner
open Erdos1066.Lower19_72.OuterRunFix
open Erdos1066.Lower19_72.OuterMergedT
open Erdos1066.Lower19_72.OuterV10Geom
open Erdos1066.Lower19_72.OuterV10Exec
open Erdos1066.Lower19_72.OuterClassifyGeom
open Erdos1066.Lower19_72.CertRuleNat

def mntiR_vecs : T16 Vec := .n mntiR_vecs_0 mntiR_vecs_1 mntiR_vecs_2 mntiR_vecs_3 mntiR_vecs_4 mntiR_vecs_5 mntiR_vecs_6 mntiR_vecs_7 mntiR_vecs_8 mntiR_vecs_9 mntiR_vecs_10 mntiR_vecs_11 mntiR_vecs_12 mntiR_vecs_13 mntiR_vecs_14 mntiR_vecs_15
def mntiR_nodes : T16 PoolRef := .n mntiR_nodes_0 mntiR_nodes_1 mntiR_nodes_2 mntiR_nodes_3 mntiR_nodes_4 mntiR_nodes_5 mntiR_nodes_6 mntiR_nodes_7 mntiR_nodes_8 mntiR_nodes_9 mntiR_nodes_10 mntiR_nodes_11 mntiR_nodes_12 mntiR_nodes_13 mntiR_nodes_14 mntiR_nodes_15
def mntiR_adj : T16 (List (Nat × RunColParams)) := .n mntiR_adj_0 mntiR_adj_1 mntiR_adj_2 mntiR_adj_3 mntiR_adj_4 mntiR_adj_5 mntiR_adj_6 mntiR_adj_7 mntiR_adj_8 mntiR_adj_9 mntiR_adj_10 mntiR_adj_11 mntiR_adj_12 mntiR_adj_13 mntiR_adj_14 mntiR_adj_15
def mntiR_wits : T16 AdjWits := .n mntiR_wits_0 mntiR_wits_1 mntiR_wits_2 mntiR_wits_3 mntiR_wits_4 mntiR_wits_5 mntiR_wits_6 mntiR_wits_7 mntiR_wits_8 mntiR_wits_9 mntiR_wits_10 mntiR_wits_11 mntiR_wits_12 mntiR_wits_13 mntiR_wits_14 mntiR_wits_15
def mntiR_codeOf : T16 Nat := .n mntiR_codeOf_0 mntiR_codeOf_1 mntiR_codeOf_2 mntiR_codeOf_3 mntiR_codeOf_4 mntiR_codeOf_5 mntiR_codeOf_6 mntiR_codeOf_7 mntiR_codeOf_8 mntiR_codeOf_9 mntiR_codeOf_10 mntiR_codeOf_11 mntiR_codeOf_12 mntiR_codeOf_13 mntiR_codeOf_14 mntiR_codeOf_15
def mntiR_lIdxOf : T16 Nat := .n mntiR_lIdxOf_0 mntiR_lIdxOf_1 mntiR_lIdxOf_2 mntiR_lIdxOf_3 mntiR_lIdxOf_4 mntiR_lIdxOf_5 mntiR_lIdxOf_6 mntiR_lIdxOf_7 mntiR_lIdxOf_8 mntiR_lIdxOf_9 mntiR_lIdxOf_10 mntiR_lIdxOf_11 mntiR_lIdxOf_12 mntiR_lIdxOf_13 mntiR_lIdxOf_14 mntiR_lIdxOf_15
def mntiR_r4Of : T16 Nat := .n mntiR_r4Of_0 mntiR_r4Of_1 mntiR_r4Of_2 mntiR_r4Of_3 mntiR_r4Of_4 mntiR_r4Of_5 mntiR_r4Of_6 mntiR_r4Of_7 mntiR_r4Of_8 mntiR_r4Of_9 mntiR_r4Of_10 mntiR_r4Of_11 mntiR_r4Of_12 mntiR_r4Of_13 mntiR_r4Of_14 mntiR_r4Of_15
def mntiR_fsOf : T16 FrozenState := .n mntiR_fsOf_0 mntiR_fsOf_1 mntiR_fsOf_2 mntiR_fsOf_3 mntiR_fsOf_4 mntiR_fsOf_5 mntiR_fsOf_6 mntiR_fsOf_7 mntiR_fsOf_8 mntiR_fsOf_9 mntiR_fsOf_10 mntiR_fsOf_11 mntiR_fsOf_12 mntiR_fsOf_13 mntiR_fsOf_14 mntiR_fsOf_15
def mntiR_wClose : T16 (List (Nat × Nat)) := .n mntiR_wClose_0 mntiR_wClose_1 mntiR_wClose_2 mntiR_wClose_3 mntiR_wClose_4 mntiR_wClose_5 mntiR_wClose_6 mntiR_wClose_7 mntiR_wClose_8 mntiR_wClose_9 mntiR_wClose_10 mntiR_wClose_11 mntiR_wClose_12 mntiR_wClose_13 mntiR_wClose_14 mntiR_wClose_15
def mntiR_paCfg : T16 (Nat × Bool × Bool × Bool × Bool × Bool × Bool × Nat × Nat) := .n mntiR_paCfg_0 mntiR_paCfg_1 mntiR_paCfg_2 mntiR_paCfg_3 mntiR_paCfg_4 mntiR_paCfg_5 mntiR_paCfg_6 mntiR_paCfg_7 mntiR_paCfg_8 mntiR_paCfg_9 mntiR_paCfg_10 mntiR_paCfg_11 mntiR_paCfg_12 mntiR_paCfg_13 mntiR_paCfg_14 mntiR_paCfg_15
def mntiR_paWits : T16 (List (Nat × List (Nat × Nat))) := .n mntiR_paWits_0 mntiR_paWits_1 mntiR_paWits_2 mntiR_paWits_3 mntiR_paWits_4 mntiR_paWits_5 mntiR_paWits_6 mntiR_paWits_7 mntiR_paWits_8 mntiR_paWits_9 mntiR_paWits_10 mntiR_paWits_11 mntiR_paWits_12 mntiR_paWits_13 mntiR_paWits_14 mntiR_paWits_15
def mntiR_paIdxMap : T16 Nat := .n mntiR_paIdxMap_0 mntiR_paIdxMap_1 mntiR_paIdxMap_2 mntiR_paIdxMap_3 mntiR_paIdxMap_4 mntiR_paIdxMap_5 mntiR_paIdxMap_6 mntiR_paIdxMap_7 mntiR_paIdxMap_8 mntiR_paIdxMap_9 mntiR_paIdxMap_10 mntiR_paIdxMap_11 mntiR_paIdxMap_12 mntiR_paIdxMap_13 mntiR_paIdxMap_14 mntiR_paIdxMap_15
def mntiR_r0Cfg : T16 (Nat × Bool × Bool × Bool × Bool × Nat × Nat) := .n mntiR_r0Cfg_0 mntiR_r0Cfg_1 mntiR_r0Cfg_2 mntiR_r0Cfg_3 mntiR_r0Cfg_4 mntiR_r0Cfg_5 mntiR_r0Cfg_6 mntiR_r0Cfg_7 mntiR_r0Cfg_8 mntiR_r0Cfg_9 mntiR_r0Cfg_10 mntiR_r0Cfg_11 mntiR_r0Cfg_12 mntiR_r0Cfg_13 mntiR_r0Cfg_14 mntiR_r0Cfg_15
def mntiR_r0Wits : T16 (List (Nat × Nat)) := (.n (.n (.l [(2,0)]) (.l [(3,0)]) (.l [(3,0),(3,0),(4,1),(5,1),(5,1)]) (.l [(2,0),(3,0),(4,0),(5,1)]) (.l [(2,0),(3,0),(3,0),(3,0),(5,1),(4,0),(5,1)]) (.l [(3,0),(3,0),(3,0),(3,0),(3,0),(4,0),(1,0)]) (.l [(2,0),(2,0),(3,0),(3,0),(2,0),(3,0),(3,0),(3,0),(3,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(1,0)]) (.l [(4,1)]) (.l [(2,0),(4,0),(4,0),(4,1),(4,1),(5,0),(5,1),(5,0),(5,1),(5,1),(5,0)]) (.l [(1,0),(2,0),(1,0),(4,0),(4,0),(1,0),(4,0),(5,0),(5,1),(1,0),(5,0),(1,0),(1,0),(2,0),(5,1),(5,1),(1,0),(1,0),(5,0),(1,0),(1,0)]) (.l []) (.l []) (.l []) (.l []) (.l []) (.l [])) (.n (.l [(0,5)]) (.l [(0,5)]) (.l [(0,5),(0,5),(0,5),(0,5)]) (.l [(0,5),(0,5),(0,5),(0,5)]) (.l [(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5)]) (.l [(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5)]) (.l [(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5)]) (.l [(2,0),(4,1),(5,1),(5,1)]) (.l [(2,0),(4,0),(4,0),(4,1),(4,1),(5,0),(5,1),(5,0),(5,1),(5,1),(5,0)]) (.l [(1,0),(2,0),(1,0),(4,0),(4,0),(1,0),(4,0)]) (.l []) (.l []) (.l []) (.l []) (.l []) (.l [])) (.n (.l [(2,0)]) (.l [(3,0)]) (.l [(3,0),(3,0),(4,1),(5,1),(5,1)]) (.l [(2,0),(3,0),(4,0),(5,1)]) (.l [(2,0),(3,0),(3,0),(3,0),(5,1),(4,0),(5,1)]) (.l [(3,0),(3,0),(3,0),(3,0),(3,0),(4,0),(1,0)]) (.l [(2,0),(2,0),(3,0),(3,0),(2,0),(3,0),(3,0),(3,0),(3,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(1,0)]) (.l [(2,0),(4,1),(5,1),(5,1)]) (.l [(2,0),(4,0),(4,0),(4,1),(4,1)]) (.l [(4,0),(2,0),(1,0),(2,0),(1,0),(2,0),(2,0),(1,0),(2,0),(1,0),(1,0),(1,0),(2,0),(5,0),(5,0),(5,0),(2,0)]) (.l []) (.l []) (.l []) (.l []) (.l []) (.l [])) (.n (.l [(0,5)]) (.l [(0,5)]) (.l [(0,5),(0,5),(0,5),(0,5)]) (.l [(0,5),(0,5),(0,5),(0,5)]) (.l [(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5)]) (.l [(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5)]) (.l [(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5)]) (.l [(2,0),(4,1)]) (.l [(2,0),(2,0),(4,1),(2,0),(1,0),(2,0),(4,0),(2,0),(1,0),(5,1),(5,1),(1,0),(2,0),(5,1),(5,1),(1,0)]) (.l [(4,0),(2,0),(1,0),(2,0),(1,0),(2,0),(2,0),(1,0),(2,0),(1,0),(1,0),(1,0),(2,0),(5,0),(5,0),(5,0),(2,0)]) (.l []) (.l []) (.l []) (.l []) (.l []) (.l [])) (.n (.l [(2,2)]) (.l [(3,2)]) (.l [(3,2),(3,2),(4,1),(5,1),(5,1)]) (.l [(2,0),(4,1),(5,1),(5,1)]) (.l [(2,0),(4,1),(3,2),(4,1),(5,1),(5,1),(5,1)]) (.l [(3,2),(3,2),(3,2),(3,2),(3,2),(4,2),(1,0)]) (.l [(2,0),(2,0),(3,2),(3,2),(2,0),(3,2),(3,2),(4,0),(4,0),(4,2),(4,2),(4,2),(4,2),(4,2),(4,2),(5,1),(5,1),(5,0),(1,0)]) (.l [(2,0),(4,1),(4,1),(4,1),(5,1),(5,1),(5,1)]) (.l [(2,0),(2,0),(4,1),(2,0),(1,0),(2,0),(4,0),(2,0),(1,0),(5,1),(5,1),(1,0),(2,0),(5,1),(5,1),(1,0)]) (.l [(4,0),(2,0),(1,0),(2,0),(1,0),(2,0),(2,0),(1,0)]) (.l []) (.l []) (.l []) (.l []) (.l []) (.l [])) (.n (.l [(3,5)]) (.l [(4,1)]) (.l [(4,5),(4,1),(4,1),(5,1)]) (.l [(2,0),(4,1),(5,1),(5,1)]) (.l [(2,0),(4,1),(4,1),(4,1),(5,1),(5,1),(5,1)]) (.l [(4,5),(4,5),(4,1),(4,1),(4,1),(4,2),(1,0)]) (.l [(2,0),(2,0),(4,1),(4,0),(2,0),(4,1),(4,1),(4,0),(4,0),(4,2),(4,2),(4,2),(4,2),(4,2),(4,2),(5,1),(5,1),(5,0),(1,0)]) (.l [(2,0),(4,1),(4,1),(4,1),(5,1),(5,1),(5,1)]) (.l [(2,0),(2,0),(4,1),(2,0),(1,0),(2,0),(4,0)]) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []) (.l [])) (.n (.l [(2,2)]) (.l [(3,2)]) (.l [(3,2),(3,2),(4,1),(5,1),(5,1)]) (.l [(2,0),(4,1),(5,1),(5,1)]) (.l [(2,0),(4,1),(3,2),(4,1),(5,1),(5,1),(5,1)]) (.l [(3,2),(3,2),(3,2),(3,2),(3,2),(4,2),(1,0)]) (.l [(2,0),(2,0),(3,2),(3,2),(2,0),(3,2),(3,2),(4,0),(4,0),(4,2),(4,2),(4,2),(4,2),(4,2),(4,2),(5,1),(5,1),(5,0),(1,0)]) (.l [(2,0),(4,1),(4,1),(4,1)]) (.l [(2,0),(1,0),(2,0),(1,0),(1,0),(4,0),(4,0),(5,1),(1,0),(5,1),(5,1),(1,0),(5,0)]) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []) (.l [])) (.n (.l [(3,5)]) (.l [(4,1)]) (.l [(4,5),(4,1),(4,1),(5,1)]) (.l [(2,0),(4,1),(5,1),(5,1)]) (.l [(2,0),(4,1),(4,1),(4,1),(5,1),(5,1),(5,1)]) (.l [(4,5),(4,5),(4,1),(4,1),(4,1),(4,2),(1,0)]) (.l [(2,0),(2,0),(4,1),(4,0),(2,0),(4,1),(4,1),(4,0),(4,0),(4,2),(4,2),(4,2),(4,2),(4,2),(4,2),(5,1),(5,1),(5,0),(1,0)]) (.l [(2,0),(4,1),(4,1),(4,1),(4,1),(5,1),(5,1),(5,1),(5,1)]) (.l [(2,0),(1,0),(2,0),(1,0),(1,0),(4,0),(4,0),(5,1),(1,0),(5,1),(5,1),(1,0),(5,0)]) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []) (.l [])) (.n (.l [(3,0),(5,1)]) (.l [(3,0)]) (.l [(3,0),(3,0),(5,1)]) (.l [(3,0),(3,0),(3,0),(4,0),(4,0)]) (.l [(2,0),(3,0),(4,1),(3,0),(4,1),(4,0),(5,1),(5,1),(5,1)]) (.l [(2,0),(3,0),(3,0),(3,0),(4,0),(4,0),(4,0),(5,1),(5,1)]) (.l [(4,1),(5,1)]) (.l [(2,0),(4,1),(4,1),(4,1),(4,1),(5,1),(5,1),(5,1),(5,1)]) (.l [(2,0),(1,0),(2,0),(1,0),(1,0),(4,0),(4,0)]) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []) (.l [])) (.n (.l [(0,5),(0,5)]) (.l [(0,5)]) (.l [(0,5),(0,5),(0,5)]) (.l [(0,5),(0,5),(0,5),(0,5),(0,5)]) (.l [(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5)]) (.l [(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5)]) (.l [(4,1),(5,1)]) (.l [(2,0),(4,1),(4,1),(4,1),(4,1)]) (.l [(2,0),(2,0),(4,1),(4,1),(1,0),(4,0),(4,0),(1,0),(1,0),(5,1),(5,1),(1,0),(1,0),(1,0)]) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []) (.l [])) (.n (.l [(3,0),(5,1)]) (.l [(3,0)]) (.l [(3,0),(3,0),(5,1)]) (.l [(3,0),(3,0),(3,0),(4,0),(4,0)]) (.l [(2,0),(3,0),(4,1),(3,0),(4,1),(4,0),(5,1),(5,1),(5,1)]) (.l [(2,0),(3,0),(3,0),(3,0),(4,0),(4,0),(4,0),(5,1),(5,1)]) (.l [(4,1)]) (.l [(2,0),(4,1),(4,1),(4,1),(5,1),(5,1),(5,1),(5,1),(5,1)]) (.l [(2,0),(2,0),(4,1),(4,1),(1,0),(4,0),(4,0),(1,0),(1,0),(5,1),(5,1),(1,0),(1,0),(1,0)]) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []) (.l [])) (.n (.l [(0,5),(0,5)]) (.l [(0,5)]) (.l [(0,5),(0,5),(0,5)]) (.l [(0,5),(0,5),(0,5),(0,5),(0,5)]) (.l [(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5)]) (.l [(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5)]) (.l [(4,1)]) (.l [(2,0),(4,1),(4,1),(4,1),(5,1),(5,1),(5,1),(5,1),(5,1)]) (.l [(2,0),(2,0),(4,1),(4,1),(1,0),(4,0),(4,0),(1,0)]) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []) (.l [])) (.n (.l [(3,2),(5,1)]) (.l [(4,1)]) (.l [(3,2),(3,2),(5,1)]) (.l [(3,2),(3,2),(4,0),(5,1),(4,2)]) (.l [(2,0),(3,2),(4,1),(3,2),(4,1),(5,1),(5,1),(5,1),(5,1)]) (.l [(2,0),(3,2),(3,2),(3,2),(4,2),(4,2),(4,2),(5,1),(5,1)]) (.l [(4,1)]) (.l [(2,0),(4,1),(4,1),(4,1)]) (.l [(2,0),(1,0),(1,0),(2,0),(4,0),(4,1),(4,1),(1,0),(5,1),(5,1),(5,1),(1,0),(2,0),(1,0)]) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []) (.l [])) (.n (.l [(4,1),(5,1)]) (.l [(4,1)]) (.l [(4,5),(4,1),(5,1)]) (.l [(4,5),(4,1),(4,0),(5,1),(4,2)]) (.l [(2,0),(4,1),(4,1),(4,1),(4,1),(5,1),(5,1),(5,1),(5,1)]) (.l [(2,0),(4,1),(4,1),(4,1),(4,2),(4,2),(4,2),(5,1),(5,1)]) (.l [(4,1)]) (.l [(2,0),(2,0),(4,1),(4,0),(5,1),(5,1),(5,1),(5,1),(5,1),(5,1),(5,0)]) (.l [(2,0),(1,0),(1,0),(2,0),(4,0),(4,1),(4,1),(1,0),(5,1),(5,1),(5,1),(1,0),(2,0),(1,0)]) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []) (.l [])) (.n (.l [(3,2),(5,1)]) (.l [(4,1)]) (.l [(3,2),(3,2),(5,1)]) (.l [(3,2),(3,2),(4,0),(5,1),(4,2)]) (.l [(2,0),(3,2),(4,1),(3,2),(4,1),(5,1),(5,1),(5,1),(5,1)]) (.l [(2,0),(3,2),(3,2),(3,2),(4,2),(4,2),(4,2),(5,1),(5,1)]) (.l [(4,1)]) (.l [(2,0),(2,0),(4,1),(4,0),(5,1),(5,1),(5,1),(5,1),(5,1),(5,1),(5,0)]) (.l [(2,0),(1,0),(1,0),(2,0),(4,0),(4,1),(4,1),(1,0)]) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []) (.l [])) (.n (.l [(4,1),(5,1)]) (.l [(4,1)]) (.l [(4,5),(4,1),(5,1)]) (.l [(4,5),(4,1),(4,0),(5,1),(4,2)]) (.l [(2,0),(4,1),(4,1),(4,1),(4,1),(5,1),(5,1),(5,1),(5,1)]) (.l [(2,0),(4,1),(4,1),(4,1),(4,2),(4,2),(4,2),(5,1),(5,1)]) (.l [(4,1)]) (.l [(2,0),(2,0),(4,1),(4,0)]) (.l [(1,0),(2,0),(1,0),(4,0),(4,0),(1,0),(4,0),(5,0),(5,1),(1,0),(5,0),(1,0),(1,0),(2,0),(5,1),(5,1),(1,0),(1,0),(5,0),(1,0),(1,0)]) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []) (.l [])))
def mntiR_r0IdxMap : T16 Nat := .n mntiR_r0IdxMap_0 mntiR_r0IdxMap_1 mntiR_r0IdxMap_2 mntiR_r0IdxMap_3 mntiR_r0IdxMap_4 mntiR_r0IdxMap_5 mntiR_r0IdxMap_6 mntiR_r0IdxMap_7 mntiR_r0IdxMap_8 mntiR_r0IdxMap_9 mntiR_r0IdxMap_10 mntiR_r0IdxMap_11 mntiR_r0IdxMap_12 mntiR_r0IdxMap_13 mntiR_r0IdxMap_14 mntiR_r0IdxMap_15
def mntiR_pbCfg : T16 (Nat × V10ColState × Bool × Bool × Bool × Bool × Bool × Nat × Nat × Nat) := .n mntiR_pbCfg_0 mntiR_pbCfg_1 mntiR_pbCfg_2 mntiR_pbCfg_3 mntiR_pbCfg_4 mntiR_pbCfg_5 mntiR_pbCfg_6 mntiR_pbCfg_7 mntiR_pbCfg_8 mntiR_pbCfg_9 mntiR_pbCfg_10 mntiR_pbCfg_11 mntiR_pbCfg_12 mntiR_pbCfg_13 mntiR_pbCfg_14 mntiR_pbCfg_15
def mntiR_pbWits : T16 (List (Nat × List (Nat × Nat))) := .n mntiR_pbWits_0 mntiR_pbWits_1 mntiR_pbWits_2 mntiR_pbWits_3 mntiR_pbWits_4 mntiR_pbWits_5 mntiR_pbWits_6 mntiR_pbWits_7 mntiR_pbWits_8 mntiR_pbWits_9 mntiR_pbWits_10 mntiR_pbWits_11 mntiR_pbWits_12 mntiR_pbWits_13 mntiR_pbWits_14 mntiR_pbWits_15
def mntiR_pbIdxMap : T16 Nat := .n mntiR_pbIdxMap_0 mntiR_pbIdxMap_1 mntiR_pbIdxMap_2 mntiR_pbIdxMap_3 mntiR_pbIdxMap_4 mntiR_pbIdxMap_5 mntiR_pbIdxMap_6 mntiR_pbIdxMap_7 mntiR_pbIdxMap_8 mntiR_pbIdxMap_9 mntiR_pbIdxMap_10 mntiR_pbIdxMap_11 mntiR_pbIdxMap_12 mntiR_pbIdxMap_13 mntiR_pbIdxMap_14 mntiR_pbIdxMap_15
def mntiR_midNt_0 : T16 (List DPMidNt) := (.n (.l mntiR_mid_0) (.l mntiR_mid_16) (.l mntiR_mid_32) (.l mntiR_mid_48) (.l mntiR_mid_64) (.l mntiR_mid_80) (.l mntiR_mid_96) (.l mntiR_mid_112) (.l mntiR_mid_128) (.l mntiR_mid_144) (.l mntiR_mid_160) (.l []) (.l []) (.l []) (.l []) (.l []))
def mntiR_midNt_1 : T16 (List DPMidNt) := (.n (.l mntiR_mid_1) (.l mntiR_mid_17) (.l mntiR_mid_33) (.l mntiR_mid_49) (.l mntiR_mid_65) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []))
def mntiR_midNt_2 : T16 (List DPMidNt) := (.n (.l mntiR_mid_2) (.l mntiR_mid_18) (.l mntiR_mid_34) (.l mntiR_mid_50) (.l mntiR_mid_66) (.l mntiR_mid_82) (.l mntiR_mid_98) (.l mntiR_mid_114) (.l mntiR_mid_130) (.l mntiR_mid_146) (.l mntiR_mid_162) (.l []) (.l []) (.l []) (.l []) (.l []))
def mntiR_midNt_3 : T16 (List DPMidNt) := (.n (.l mntiR_mid_3) (.l mntiR_mid_19) (.l mntiR_mid_35) (.l mntiR_mid_51) (.l mntiR_mid_67) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []))
def mntiR_midNt_4 : T16 (List DPMidNt) := (.n (.l mntiR_mid_4) (.l mntiR_mid_20) (.l mntiR_mid_36) (.l mntiR_mid_52) (.l mntiR_mid_68) (.l mntiR_mid_84) (.l mntiR_mid_100) (.l mntiR_mid_116) (.l mntiR_mid_132) (.l mntiR_mid_148) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []))
def mntiR_midNt_5 : T16 (List DPMidNt) := (.n (.l mntiR_mid_5) (.l mntiR_mid_21) (.l mntiR_mid_37) (.l mntiR_mid_53) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []))
def mntiR_midNt_6 : T16 (List DPMidNt) := (.n (.l mntiR_mid_6) (.l mntiR_mid_22) (.l mntiR_mid_38) (.l mntiR_mid_54) (.l mntiR_mid_70) (.l mntiR_mid_86) (.l mntiR_mid_102) (.l mntiR_mid_118) (.l mntiR_mid_134) (.l mntiR_mid_150) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []))
def mntiR_midNt_7 : T16 (List DPMidNt) := (.n (.l mntiR_mid_7) (.l mntiR_mid_23) (.l mntiR_mid_39) (.l mntiR_mid_55) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []))
def mntiR_midNt_8 : T16 (List DPMidNt) := (.n (.l mntiR_mid_8) (.l mntiR_mid_24) (.l mntiR_mid_40) (.l mntiR_mid_56) (.l mntiR_mid_72) (.l mntiR_mid_88) (.l mntiR_mid_104) (.l mntiR_mid_120) (.l mntiR_mid_136) (.l mntiR_mid_152) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []))
def mntiR_midNt_9 : T16 (List DPMidNt) := (.n (.l mntiR_mid_9) (.l mntiR_mid_25) (.l mntiR_mid_41) (.l mntiR_mid_57) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []))
def mntiR_midNt_10 : T16 (List DPMidNt) := (.n (.l mntiR_mid_10) (.l mntiR_mid_26) (.l mntiR_mid_42) (.l mntiR_mid_58) (.l mntiR_mid_74) (.l mntiR_mid_90) (.l mntiR_mid_106) (.l mntiR_mid_122) (.l mntiR_mid_138) (.l mntiR_mid_154) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []))
def mntiR_midNt_11 : T16 (List DPMidNt) := (.n (.l mntiR_mid_11) (.l mntiR_mid_27) (.l mntiR_mid_43) (.l mntiR_mid_59) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []))
def mntiR_midNt_12 : T16 (List DPMidNt) := (.n (.l mntiR_mid_12) (.l mntiR_mid_28) (.l mntiR_mid_44) (.l mntiR_mid_60) (.l mntiR_mid_76) (.l mntiR_mid_92) (.l mntiR_mid_108) (.l mntiR_mid_124) (.l mntiR_mid_140) (.l mntiR_mid_156) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []))
def mntiR_midNt_13 : T16 (List DPMidNt) := (.n (.l mntiR_mid_13) (.l mntiR_mid_29) (.l mntiR_mid_45) (.l mntiR_mid_61) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []))
def mntiR_midNt_14 : T16 (List DPMidNt) := (.n (.l mntiR_mid_14) (.l mntiR_mid_30) (.l mntiR_mid_46) (.l mntiR_mid_62) (.l mntiR_mid_78) (.l mntiR_mid_94) (.l mntiR_mid_110) (.l mntiR_mid_126) (.l mntiR_mid_142) (.l mntiR_mid_158) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []))
def mntiR_midNt_15 : T16 (List DPMidNt) := (.n (.l mntiR_mid_15) (.l mntiR_mid_31) (.l mntiR_mid_47) (.l mntiR_mid_63) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []) (.l []))
def mntiR_midNt : T16 (List DPMidNt) := .n mntiR_midNt_0 mntiR_midNt_1 mntiR_midNt_2 mntiR_midNt_3 mntiR_midNt_4 mntiR_midNt_5 mntiR_midNt_6 mntiR_midNt_7 mntiR_midNt_8 mntiR_midNt_9 mntiR_midNt_10 mntiR_midNt_11 mntiR_midNt_12 mntiR_midNt_13 mntiR_midNt_14 mntiR_midNt_15

def mntiR_open6Of (lIdx : Nat) (has_sL : Bool) : List DP6 :=
  if lIdx = 0 ∨ lIdx = 17 then
    if has_sL then [] else cornerL_open6.get (cornerL_open6Slot 0 false false)
  else if lIdx = 1 ∨ lIdx = 18 then
    if has_sL then mntiR_o6_L1_T else mntiR_o6_L1_F
  else if lIdx = 16 then
    if has_sL then mntiR_o6_tailF_T else mntiR_o6_tailF_F
  else if lIdx = 40 then
    if has_sL then mntiR_o6_tailT_T else mntiR_o6_tailT_F
  else if lIdx < 17 then
    cornerL_open6.get (cornerL_open6Slot lIdx true has_sL)
  else
    cornerL_open6.get (cornerL_open6Slot (lIdx - 17) true has_sL)

def mntiR_ctrl (lIdx r4 : Nat) (s : FrozenState) : Nat := bsearchT16 mntiR_codeOf mntiR_N (mntiR_code lIdx r4 s)
def mntiR_table : FixPoolTable := mkFixTableAdj mntiR_N mntiR_vecs mntiR_nodes mntiR_adj

def mntiR_checkNodeMeta (cid : Nat) : Bool :=
  let lIdx := mntiR_lIdxOf.get cid
  let r4 := mntiR_r4Of.get cid
  let s := mntiR_fsOf.get cid
  let rLim := mntiR_rLim lIdx
  let is33 := mntiR_is33Of lIdx
  let l4 := mntiR_l4OfIdx lIdx
  let lf := mntiR_lfOfIdx lIdx
  let rf := decide (2 ≤ r4) && decide (s.prev = .st2)
  decide (lIdx ≤ 40 ∧ 1 ≤ r4 ∧ r4 ≤ rLim) &&
  decide (s.prevPrev ≠ .st3 ∧ s.prev ≠ .st3) &&
  decide (s.rClosed = 0 ∧ s.rTele = 0 ∧ s.has60 = false ∧ s.leftBusy = false ∧ s.age = 0 ∧ s.atR.val = 0) &&
  Nat.beq (mntiR_rawCode lIdx r4 s) (mntiR_codeOf.get cid) &&
  (allCols5.all fun c =>
    (frozenTransitions 0 s (r4 + 1) c).all fun p =>
      let c2 := mntiR_ctrl lIdx (r4 + 1) p.2
      decide (c2 < mntiR_N) && (mntiR_adj.get cid).contains (c2, p.1.params s c)) &&
  (if mntiR_isTail lIdx ∨ r4 = rLim ∨ mntiCanon is33 lf rf l4 r4 = none then
     checkPoolExtractClose0 mntiR_vecs (decide (2 ≤ r4)) s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged false
       (mntiR_nodes.get cid) (mntiR_wClose.get cid)
   else true)

def mntiR_checkPhaseA (idx : Nat) : Bool :=
  let (lIdx, l4z, has_sL, aqL, sa, aw, lowA, extWa, sl) := mntiR_paCfg.get idx
  Nat.beq sl (mntiR_midSlot lIdx aw lowA) &&
  checkPoolBridgeMidNtStepA l4z has_sL aqL sa extWa (mntiR_midNt.get sl) (mntiR_open6Of lIdx has_sL) (mntiR_paWits.get idx)

def mntiR_checkR0 (idx : Nat) : Bool :=
  let (lIdx, aw, aqR, lowA, _lowB, extWb, sl) := mntiR_r0Cfg.get idx
  Nat.beq sl (mntiR_midSlot lIdx aw lowA) &&
  checkPoolBridgeMidNtToR0Close0 aw aqR extWb (mntiR_midNt.get sl) (mntiR_r0Wits.get idx)

def mntiR_checkPhaseB (bidx : Nat) : Bool :=
  let (lIdx, st1, aw, aqR, ra, lowA, _lowB, extWb, sl, cid1) := mntiR_pbCfg.get bidx
  let cidChk := mntiR_ctrl lIdx 1 (frozenInit st1)
  decide (cid1 < mntiR_N) && Nat.beq cid1 cidChk && Nat.beq sl (mntiR_midSlot lIdx aw lowA) &&
  checkPoolBridgeMidNtToRun mntiR_vecs st1.hasL aw aqR ra extWb st1.qExt
    (mntiR_nodes.get cid1) (mntiR_midNt.get sl) (mntiR_pbWits.get bidx)

end Erdos1066.Lower19_72.CertRuleTails
