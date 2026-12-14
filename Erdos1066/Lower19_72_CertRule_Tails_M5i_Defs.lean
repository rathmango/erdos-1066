module

public import Erdos1066.Lower19_72_CertRule_Tails_CornerL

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

abbrev m5iR_N : Nat := 12242
abbrev m5iR_NB : Nat := 2208

def m5iR_lIdx (l4 : Nat) (lf : Bool) : Nat :=
  if 24 ≤ l4 ∨ (!lf && decide (3 ≤ l4)) = true then 25
  else if !lf then l4 - 1 else l4 + 1

def m5iR_rLim (lIdx : Nat) : Nat := if lIdx = 25 then 4 else 24

def m5iR_l4OfIdx (lIdx : Nat) : Nat := if lIdx = 25 then 24 else if lIdx ≤ 1 then lIdx + 1 else lIdx - 1
def m5iR_lfOfIdx (lIdx : Nat) : Bool := decide (2 ≤ lIdx ∧ lIdx ≤ 24)

def m5iR_rawCode (lIdx r4 : Nat) (s : FrozenState) : Nat :=
  (((((lIdx * 25 + r4) * 5 + colIdx5 s.prevPrev) * 5 + colIdx5 s.prev) * 2 + if s.merged then 1 else 0) * 2
    + if s.reqNext then 1 else 0) * 3 + s.inOneX.val

def m5iR_code (lIdx r4 : Nat) (s : FrozenState) : Nat :=
  if s.prevPrev = .st3 ∨ s.prev = .st3 then 1000000000
  else m5iR_rawCode lIdx (min r4 (m5iR_rLim lIdx)) (stripLB s)

def m5iR_bKey (lIdx : Nat) (has_sL : Bool) (st1 : V10ColState) (adjL adjR sAdj rAdj deg6 : Bool) : Nat :=
  ((((((lIdx * 2 + if has_sL then 1 else 0) * 5 + colIdx5 st1) * 2 + if adjL then 1 else 0) * 2
    + if adjR then 1 else 0) * 2 + if sAdj then 1 else 0) * 2 + if rAdj then 1 else 0) * 2 + if deg6 then 1 else 0

abbrev m5iR_P0 : RunColParams := ⟨false,false,true,false,false,false,false,true,false,false,2,0⟩
abbrev m5iR_P1 : RunColParams := ⟨false,false,true,false,true,false,false,true,false,false,2,0⟩
abbrev m5iR_P2 : RunColParams := ⟨false,false,true,false,false,false,false,true,false,false,3,0⟩
abbrev m5iR_P3 : RunColParams := ⟨false,false,false,false,false,false,true,true,false,false,0,0⟩
abbrev m5iR_P4 : RunColParams := ⟨false,false,false,false,false,false,true,true,false,false,0,1⟩
abbrev m5iR_P5 : RunColParams := ⟨false,false,false,false,false,false,false,true,true,false,0,0⟩
abbrev m5iR_P6 : RunColParams := ⟨false,false,false,false,false,false,false,true,false,false,0,0⟩
abbrev m5iR_P7 : RunColParams := ⟨false,false,false,false,false,false,false,true,false,false,0,1⟩
abbrev m5iR_P8 : RunColParams := ⟨false,false,true,false,false,false,false,false,false,false,3,0⟩
abbrev m5iR_P9 : RunColParams := ⟨false,false,false,false,false,false,false,false,true,false,0,0⟩
abbrev m5iR_P10 : RunColParams := ⟨false,false,false,false,false,false,false,false,false,false,0,0⟩
abbrev m5iR_P11 : RunColParams := ⟨false,false,false,false,false,false,false,false,false,false,0,1⟩
abbrev m5iR_P12 : RunColParams := ⟨false,true,true,false,false,false,false,false,false,false,2,0⟩
abbrev m5iR_P13 : RunColParams := ⟨false,true,true,false,true,false,false,false,false,false,2,0⟩
abbrev m5iR_P14 : RunColParams := ⟨false,true,true,false,false,false,false,false,false,false,3,0⟩
abbrev m5iR_P15 : RunColParams := ⟨false,true,false,false,false,false,true,false,false,false,0,0⟩
abbrev m5iR_P16 : RunColParams := ⟨false,true,false,false,false,false,true,false,false,false,0,1⟩
abbrev m5iR_P17 : RunColParams := ⟨false,true,false,false,false,false,false,false,false,false,0,0⟩
abbrev m5iR_P18 : RunColParams := ⟨false,true,false,false,false,false,false,false,false,false,0,1⟩
abbrev m5iR_P19 : RunColParams := ⟨false,true,false,false,false,false,false,false,true,false,0,0⟩
abbrev m5iR_P20 : RunColParams := ⟨false,false,true,true,false,true,false,false,false,false,2,0⟩
abbrev m5iR_P21 : RunColParams := ⟨false,false,true,false,false,true,false,false,false,false,3,0⟩
abbrev m5iR_P22 : RunColParams := ⟨false,false,false,false,false,true,false,false,false,false,0,0⟩
abbrev m5iR_P23 : RunColParams := ⟨false,false,false,false,false,true,false,false,false,false,0,1⟩
abbrev m5iR_P24 : RunColParams := ⟨false,false,false,false,false,true,false,false,true,false,0,0⟩

end Erdos1066.Lower19_72.CertRuleTails
