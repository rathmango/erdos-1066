module

public import Erdos1066.Lower19_72_CertRule_Tails_Base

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

abbrev clean1_P0 : RunColParams := ⟨false,false,false,false,false,false,false,false,true,false,0,0⟩
abbrev clean1_P1 : RunColParams := ⟨false,false,false,false,false,false,false,false,false,false,0,0⟩
abbrev clean1_P2 : RunColParams := ⟨false,false,false,false,false,false,false,false,false,false,0,1⟩
abbrev clean1_P3 : RunColParams := ⟨false,false,true,false,false,false,false,false,false,false,3,0⟩
abbrev clean1_P4 : RunColParams := ⟨false,false,true,false,false,false,false,true,false,false,2,0⟩
abbrev clean1_P5 : RunColParams := ⟨false,false,false,false,false,false,true,true,true,false,0,0⟩
abbrev clean1_P6 : RunColParams := ⟨false,false,true,false,true,false,false,true,false,false,2,0⟩
abbrev clean1_P7 : RunColParams := ⟨false,false,true,false,false,false,false,true,false,false,3,0⟩
abbrev clean1_P8 : RunColParams := ⟨false,false,false,false,false,false,true,true,false,false,0,0⟩
abbrev clean1_P9 : RunColParams := ⟨false,false,false,false,false,false,true,true,false,false,0,1⟩
abbrev clean1_P10 : RunColParams := ⟨false,true,false,false,false,false,false,false,true,false,0,0⟩
abbrev clean1_P11 : RunColParams := ⟨false,true,false,false,false,false,false,false,false,false,0,0⟩
abbrev clean1_P12 : RunColParams := ⟨false,true,false,false,false,false,false,false,false,false,0,1⟩
abbrev clean1_P13 : RunColParams := ⟨false,true,true,false,false,false,false,false,false,false,2,0⟩
abbrev clean1_P14 : RunColParams := ⟨false,true,false,false,false,false,true,false,true,false,0,0⟩
abbrev clean1_P15 : RunColParams := ⟨false,true,true,false,true,false,false,false,false,false,2,0⟩
abbrev clean1_P16 : RunColParams := ⟨false,true,true,false,false,false,false,false,false,false,3,0⟩
abbrev clean1_P17 : RunColParams := ⟨false,true,false,false,false,false,true,false,false,false,0,0⟩
abbrev clean1_P18 : RunColParams := ⟨false,true,false,false,false,false,true,false,false,false,0,1⟩
abbrev clean1_P19 : RunColParams := ⟨false,false,false,false,false,true,false,false,true,false,0,0⟩
abbrev clean1_P20 : RunColParams := ⟨false,false,false,false,false,true,false,false,false,false,0,0⟩
abbrev clean1_P21 : RunColParams := ⟨false,false,false,false,false,true,false,false,false,false,0,1⟩
abbrev clean1_P22 : RunColParams := ⟨false,false,true,true,false,true,false,false,false,false,2,0⟩
abbrev clean1_P23 : RunColParams := ⟨false,false,true,false,false,true,false,false,false,false,3,0⟩
abbrev clean1_P24 : RunColParams := ⟨false,false,true,false,false,true,false,true,false,false,2,0⟩
abbrev clean1_P25 : RunColParams := ⟨false,false,true,false,true,true,false,true,false,false,2,0⟩
abbrev clean1_P26 : RunColParams := ⟨false,false,true,false,false,true,false,true,false,false,3,0⟩
abbrev clean1_P27 : RunColParams := ⟨false,false,false,false,false,true,true,true,false,false,0,0⟩
abbrev clean1_P28 : RunColParams := ⟨false,false,false,false,false,true,true,true,false,false,0,1⟩
abbrev clean1_N : Nat := 4279

def clean1_normState (step : Nat) (s : FrozenState) : FrozenState :=
  if 24 ≤ step then stripLB s else capAge s

def clean1_aux (k rtot : Nat) (p2 ok12 : Bool) : Nat :=
  if rtot = 0 then 0
  else if 23 ≤ k then 1
  else if !p2 then 1
  else if k < 13 ∧ ok12 then 3
  else 2

def clean1_code (step : Nat) (s : FrozenState) (p2 ok12 : Bool) : Nat :=
  let k := min step 24
  let sn := clean1_normState k s
  let lb := if sn.leftBusy then 1 else 0
  let ag := (min sn.age 2 + 1).toNat
  let ax := clean1_aux k sn.rClosed p2 ok12
  ((((((((k * 5 + colIdx6 sn.prevPrev) * 5 + colIdx6 sn.prev) * 2 +
    (if sn.merged then 1 else 0)) * 2 + (if sn.reqNext then 1 else 0)) * 2 + lb) * 3 + sn.inOneX.val) * 4 + ag) * 3 + sn.atR.val) * 4 + ax

end Erdos1066.Lower19_72.CertRuleTails
