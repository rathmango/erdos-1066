module

public import Erdos1066.Lower19_72_CertRule_Tails_Cap2Base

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

abbrev ch2A_P0 : RunColParams := ⟨false,false,true,false,false,false,false,true,false,false,2,0⟩
abbrev ch2A_P1 : RunColParams := ⟨false,false,false,false,false,false,true,true,true,false,0,0⟩
abbrev ch2A_P2 : RunColParams := ⟨false,false,true,false,false,false,false,true,false,false,3,0⟩
abbrev ch2A_P3 : RunColParams := ⟨false,false,true,false,true,false,false,true,false,false,2,0⟩
abbrev ch2A_P4 : RunColParams := ⟨false,false,false,false,false,false,true,true,false,false,0,0⟩
abbrev ch2A_P5 : RunColParams := ⟨false,false,false,false,false,false,true,true,false,false,0,1⟩
abbrev ch2A_P6 : RunColParams := ⟨false,false,true,false,false,false,false,false,false,false,3,0⟩
abbrev ch2A_P7 : RunColParams := ⟨false,false,false,false,false,false,false,false,true,false,0,0⟩
abbrev ch2A_P8 : RunColParams := ⟨false,false,false,false,false,false,false,false,false,false,0,0⟩
abbrev ch2A_P9 : RunColParams := ⟨false,false,false,false,false,false,false,false,false,false,0,1⟩
abbrev ch2A_P10 : RunColParams := ⟨false,false,true,false,false,true,false,true,false,false,2,0⟩
abbrev ch2A_P11 : RunColParams := ⟨false,false,false,false,false,true,true,true,true,false,0,0⟩
abbrev ch2A_P12 : RunColParams := ⟨false,false,true,false,false,true,false,true,false,false,3,0⟩
abbrev ch2A_P13 : RunColParams := ⟨false,false,true,false,true,true,false,true,false,false,2,0⟩
abbrev ch2A_P14 : RunColParams := ⟨false,false,false,false,false,true,true,true,false,false,0,0⟩
abbrev ch2A_P15 : RunColParams := ⟨false,false,false,false,false,true,true,true,false,false,0,1⟩
abbrev ch2A_P16 : RunColParams := ⟨false,true,true,false,false,false,false,false,false,false,2,0⟩
abbrev ch2A_P17 : RunColParams := ⟨false,true,false,false,false,false,true,false,true,false,0,0⟩
abbrev ch2A_P18 : RunColParams := ⟨false,true,true,false,false,false,false,false,false,false,3,0⟩
abbrev ch2A_P19 : RunColParams := ⟨false,true,true,false,true,false,false,false,false,false,2,0⟩
abbrev ch2A_P20 : RunColParams := ⟨false,true,false,false,false,false,true,false,false,false,0,0⟩
abbrev ch2A_P21 : RunColParams := ⟨false,true,false,false,false,false,true,false,false,false,0,1⟩
abbrev ch2A_P22 : RunColParams := ⟨false,true,false,false,false,false,false,false,true,false,0,0⟩
abbrev ch2A_P23 : RunColParams := ⟨false,true,false,false,false,false,false,false,false,false,0,0⟩
abbrev ch2A_P24 : RunColParams := ⟨false,true,false,false,false,false,false,false,false,false,0,1⟩
abbrev ch2A_P25 : RunColParams := ⟨false,false,true,true,false,true,false,false,false,false,2,0⟩
abbrev ch2A_P26 : RunColParams := ⟨false,false,true,false,false,true,false,false,false,false,3,0⟩
abbrev ch2A_P27 : RunColParams := ⟨false,false,false,false,false,true,false,false,true,false,0,0⟩
abbrev ch2A_P28 : RunColParams := ⟨false,false,false,false,false,true,false,false,false,false,0,0⟩
abbrev ch2A_P29 : RunColParams := ⟨false,false,false,false,false,true,false,false,false,false,0,1⟩
abbrev ch2A_N : Nat := 13500

def ch2A_goCyc (step : Nat) (s : FrozenState) (aux : Nat) : Bool :=
  decide (40 ≤ step) || (decide (23 ≤ step) && s.leftBusy) || (decide (37 ≤ step) && decide (s.total = 2) && decide (aux = 0))

def ch2A_normKe (step : Nat) (s : FrozenState) (aux : Nat) : Nat :=
  if ch2A_goCyc step s aux then 40 else step

def ch2A_normState (step : Nat) (s : FrozenState) (aux : Nat) : FrozenState :=
  if ch2A_goCyc step s aux then stripLB s else capAge s

def ch2A_normAux (step : Nat) (s : FrozenState) (aux : Nat) : Nat :=
  if ch2A_goCyc step s aux then 0
  else if s.total = 0 then 0
  else if 23 ≤ step ∧ aux = 2 then 1
  else aux

def ch2A_rawCode (ke : Nat) (sn : FrozenState) (ax : Nat) : Nat :=
  let lb := if sn.leftBusy then 1 else 0
  let ag := (min sn.age 2 + 1).toNat
  (((((((((ke * 5 + colIdx6 sn.prevPrev) * 5 + colIdx6 sn.prev) * 2 +
    (if sn.merged then 1 else 0)) * 2 + (if sn.reqNext then 1 else 0)) * 6 + cap2CntIdx sn) * 2 +
    lb) * 3 + sn.inOneX.val) * 4 + ag) * 3 + sn.atR.val) * 3 + ax

def ch2A_code (step : Nat) (s : FrozenState) (aux : Nat) : Nat :=
  ch2A_rawCode (ch2A_normKe step s aux) (ch2A_normState step s aux) (ch2A_normAux step s aux)

end Erdos1066.Lower19_72.CertRuleTails
