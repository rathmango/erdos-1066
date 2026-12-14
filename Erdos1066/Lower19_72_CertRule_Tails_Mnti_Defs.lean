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

abbrev mntiR_N : Nat := 11903
abbrev mntiR_NBA : Nat := 602
abbrev mntiR_NBR0 : Nat := 149
abbrev mntiR_NBB : Nat := 1456

def mntiR_lIdx (is33 : Bool) (l4 : Nat) (lf : Bool) : Nat :=
  if !is33 then
    if l4 = 0 then 0 else if l4 = 1 then 1 else if 16 ≤ l4 ∨ !lf = true then 16 else l4
  else
    if l4 = 0 then 17 else if l4 = 1 then 18 else if 23 ≤ l4 ∨ !lf = true then 40 else 17 + l4

def mntiR_is33Of (lIdx : Nat) : Bool := decide (17 ≤ lIdx)
def mntiR_isTail (lIdx : Nat) : Bool := decide (lIdx = 16 ∨ lIdx = 40)
def mntiR_l4IsZero (lIdx : Nat) : Bool := decide (lIdx = 0 ∨ lIdx = 17)
def mntiR_l4OfIdx (lIdx : Nat) : Nat :=
  if lIdx = 16 then 16 else if lIdx = 40 then 23 else if lIdx < 17 then lIdx else lIdx - 17
def mntiR_lfOfIdx (lIdx : Nat) : Bool := decide ((2 ≤ lIdx ∧ lIdx ≤ 15) ∨ (19 ≤ lIdx ∧ lIdx ≤ 39))

def mntiR_rLim : Nat → Nat
  | 0 => 13
  | 1 => 13
  | 2 => 4
  | 3 => 10
  | 4 => 10
  | 5 => 16
  | 6 => 16
  | 7 => 13
  | 8 => 13
  | 9 => 13
  | 10 => 4
  | 11 => 10
  | 12 => 10
  | 13 => 7
  | 14 => 7
  | 15 => 7
  | 16 => 4
  | 17 => 15
  | 18 => 20
  | 19 => 19
  | 20 => 20
  | 21 => 20
  | 22 => 20
  | 23 => 23
  | 24 => 20
  | 25 => 19
  | 26 => 20
  | 27 => 19
  | 28 => 20
  | 29 => 23
  | 30 => 20
  | 31 => 19
  | 32 => 20
  | 33 => 19
  | 34 => 20
  | 35 => 20
  | 36 => 20
  | 37 => 4
  | 38 => 13
  | 39 => 13
  | 40 => 4
  | _ => 4

def mntiR_midSlot (lIdx : Nat) (aw lowA : Bool) : Nat :=
  (lIdx * 2 + if aw then 1 else 0) * 2 + if lowA then 1 else 0

def mntiR_rawCode (lIdx r4 : Nat) (s : FrozenState) : Nat :=
  (((((lIdx * 24 + r4) * 5 + colIdx5 s.prevPrev) * 5 + colIdx5 s.prev) * 2 + if s.merged then 1 else 0) * 2
    + if s.reqNext then 1 else 0) * 3 + s.inOneX.val

def mntiR_code (lIdx r4 : Nat) (s : FrozenState) : Nat :=
  if s.prevPrev = .st3 ∨ s.prev = .st3 then 1000000000
  else mntiR_rawCode lIdx (min r4 (mntiR_rLim lIdx)) (stripLB s)

def mntiR_paKey (lIdx : Nat) (has_sL aqL sa aw lowA : Bool) : Nat :=
  (((((lIdx * 2 + if has_sL then 1 else 0) * 2 + if aqL then 1 else 0) * 2
    + if sa then 1 else 0) * 2 + if aw then 1 else 0) * 2 + if lowA then 1 else 0)

def mntiR_r0Key (lIdx : Nat) (aw aqR lowA lowB : Bool) : Nat :=
  (((lIdx * 2 + if aw then 1 else 0) * 2 + if aqR then 1 else 0) * 2
    + if lowA then 1 else 0) * 2 + if lowB then 1 else 0

def mntiR_pbKey (lIdx : Nat) (st1 : V10ColState) (aw aqR ra lowA lowB : Bool) : Nat :=
  ((((((lIdx * 5 + colIdx5 st1) * 2 + if aw then 1 else 0) * 2 + if aqR then 1 else 0) * 2
    + if ra then 1 else 0) * 2 + if lowA then 1 else 0) * 2 + if lowB then 1 else 0)

abbrev mntiR_P0 : RunColParams := ⟨false,false,true,false,false,false,false,true,false,false,2,0⟩
abbrev mntiR_P1 : RunColParams := ⟨false,false,true,false,true,false,false,true,false,false,2,0⟩
abbrev mntiR_P2 : RunColParams := ⟨false,false,true,false,false,false,false,true,false,false,3,0⟩
abbrev mntiR_P3 : RunColParams := ⟨false,false,false,false,false,false,true,true,false,false,0,0⟩
abbrev mntiR_P4 : RunColParams := ⟨false,false,false,false,false,false,true,true,false,false,0,1⟩
abbrev mntiR_P5 : RunColParams := ⟨false,false,false,false,false,false,false,true,true,false,0,0⟩
abbrev mntiR_P6 : RunColParams := ⟨false,false,false,false,false,false,false,true,false,false,0,0⟩
abbrev mntiR_P7 : RunColParams := ⟨false,false,false,false,false,false,false,true,false,false,0,1⟩
abbrev mntiR_P8 : RunColParams := ⟨false,false,true,false,false,false,false,false,false,false,3,0⟩
abbrev mntiR_P9 : RunColParams := ⟨false,false,false,false,false,false,false,false,true,false,0,0⟩
abbrev mntiR_P10 : RunColParams := ⟨false,false,false,false,false,false,false,false,false,false,0,0⟩
abbrev mntiR_P11 : RunColParams := ⟨false,false,false,false,false,false,false,false,false,false,0,1⟩
abbrev mntiR_P12 : RunColParams := ⟨false,true,true,false,false,false,false,false,false,false,2,0⟩
abbrev mntiR_P13 : RunColParams := ⟨false,true,true,false,true,false,false,false,false,false,2,0⟩
abbrev mntiR_P14 : RunColParams := ⟨false,true,true,false,false,false,false,false,false,false,3,0⟩
abbrev mntiR_P15 : RunColParams := ⟨false,true,false,false,false,false,true,false,false,false,0,0⟩
abbrev mntiR_P16 : RunColParams := ⟨false,true,false,false,false,false,true,false,false,false,0,1⟩
abbrev mntiR_P17 : RunColParams := ⟨false,true,false,false,false,false,false,false,false,false,0,0⟩
abbrev mntiR_P18 : RunColParams := ⟨false,true,false,false,false,false,false,false,false,false,0,1⟩
abbrev mntiR_P19 : RunColParams := ⟨false,true,false,false,false,false,false,false,true,false,0,0⟩
abbrev mntiR_P20 : RunColParams := ⟨false,false,true,true,false,true,false,false,false,false,2,0⟩
abbrev mntiR_P21 : RunColParams := ⟨false,false,true,false,false,true,false,false,false,false,3,0⟩
abbrev mntiR_P22 : RunColParams := ⟨false,false,false,false,false,true,false,false,false,false,0,0⟩
abbrev mntiR_P23 : RunColParams := ⟨false,false,false,false,false,true,false,false,false,false,0,1⟩
abbrev mntiR_P24 : RunColParams := ⟨false,false,false,false,false,true,false,false,true,false,0,0⟩

end Erdos1066.Lower19_72.CertRuleTails
