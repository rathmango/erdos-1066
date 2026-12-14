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

abbrev ch2B_P0 : RunColParams := ⟨false,false,true,false,false,false,false,true,false,true,3,1⟩
abbrev ch2B_P1 : RunColParams := ⟨false,false,false,false,false,false,true,true,true,false,0,1⟩
abbrev ch2B_P2 : RunColParams := ⟨false,false,true,false,false,false,false,true,false,false,2,0⟩
abbrev ch2B_P3 : RunColParams := ⟨false,false,false,false,false,false,true,true,true,false,0,0⟩
abbrev ch2B_P4 : RunColParams := ⟨false,false,true,false,true,false,false,true,false,false,2,0⟩
abbrev ch2B_P5 : RunColParams := ⟨false,false,true,false,false,false,false,true,false,false,3,0⟩
abbrev ch2B_P6 : RunColParams := ⟨false,false,false,false,false,false,true,true,false,false,0,0⟩
abbrev ch2B_P7 : RunColParams := ⟨false,false,false,false,false,false,true,true,false,false,0,1⟩
abbrev ch2B_P8 : RunColParams := ⟨false,false,true,false,false,false,false,false,false,true,3,1⟩
abbrev ch2B_P9 : RunColParams := ⟨false,false,false,false,false,false,true,false,true,false,0,1⟩
abbrev ch2B_P10 : RunColParams := ⟨false,false,true,false,false,false,false,false,false,false,3,0⟩
abbrev ch2B_P11 : RunColParams := ⟨false,false,false,false,false,false,false,false,true,false,0,1⟩
abbrev ch2B_P12 : RunColParams := ⟨false,false,false,false,false,false,false,false,true,false,0,0⟩
abbrev ch2B_P13 : RunColParams := ⟨false,false,false,false,false,false,false,false,false,false,0,0⟩
abbrev ch2B_P14 : RunColParams := ⟨false,false,false,false,false,false,false,false,false,false,0,1⟩
abbrev ch2B_P15 : RunColParams := ⟨false,false,true,false,false,true,false,true,false,true,3,1⟩
abbrev ch2B_P16 : RunColParams := ⟨false,true,true,false,false,false,false,false,false,true,3,1⟩
abbrev ch2B_P17 : RunColParams := ⟨false,true,false,false,false,false,true,false,true,false,0,1⟩
abbrev ch2B_P18 : RunColParams := ⟨false,true,true,false,false,false,false,false,false,false,2,0⟩
abbrev ch2B_P19 : RunColParams := ⟨false,true,false,false,false,false,true,false,true,false,0,0⟩
abbrev ch2B_P20 : RunColParams := ⟨false,true,true,false,true,false,false,false,false,false,2,0⟩
abbrev ch2B_P21 : RunColParams := ⟨false,true,true,false,false,false,false,false,false,false,3,0⟩
abbrev ch2B_P22 : RunColParams := ⟨false,true,false,false,false,false,true,false,false,false,0,0⟩
abbrev ch2B_P23 : RunColParams := ⟨false,true,false,false,false,false,true,false,false,false,0,1⟩
abbrev ch2B_P24 : RunColParams := ⟨false,true,false,false,false,false,false,false,true,false,0,1⟩
abbrev ch2B_P25 : RunColParams := ⟨false,true,false,false,false,false,false,false,true,false,0,0⟩
abbrev ch2B_P26 : RunColParams := ⟨false,true,false,false,false,false,false,false,false,false,0,0⟩
abbrev ch2B_P27 : RunColParams := ⟨false,true,false,false,false,false,false,false,false,false,0,1⟩
abbrev ch2B_P28 : RunColParams := ⟨false,false,true,false,false,true,false,false,false,true,3,1⟩
abbrev ch2B_P29 : RunColParams := ⟨false,false,false,false,false,true,true,false,true,false,0,1⟩
abbrev ch2B_P30 : RunColParams := ⟨false,false,true,true,false,true,false,false,false,false,2,0⟩
abbrev ch2B_P31 : RunColParams := ⟨false,false,true,false,false,true,false,false,false,false,3,0⟩
abbrev ch2B_P32 : RunColParams := ⟨false,false,false,false,false,true,false,false,true,false,0,1⟩
abbrev ch2B_P33 : RunColParams := ⟨false,false,false,false,false,true,false,false,true,false,0,0⟩
abbrev ch2B_P34 : RunColParams := ⟨false,false,false,false,false,true,false,false,false,false,0,0⟩
abbrev ch2B_P35 : RunColParams := ⟨false,false,false,false,false,true,false,false,false,false,0,1⟩
abbrev ch2B_P36 : RunColParams := ⟨true,false,true,false,false,false,false,true,false,true,3,1⟩
abbrev ch2B_P37 : RunColParams := ⟨true,false,true,false,false,false,false,true,false,false,3,0⟩
abbrev ch2B_P38 : RunColParams := ⟨true,false,false,false,false,false,true,true,true,false,0,0⟩
abbrev ch2B_P39 : RunColParams := ⟨true,false,false,false,false,false,true,true,false,false,0,0⟩
abbrev ch2B_P40 : RunColParams := ⟨true,false,false,false,false,false,true,true,false,false,0,1⟩
abbrev ch2B_P41 : RunColParams := ⟨false,false,true,false,false,true,false,true,false,false,2,0⟩
abbrev ch2B_P42 : RunColParams := ⟨false,false,true,false,true,true,false,true,false,false,2,0⟩
abbrev ch2B_P43 : RunColParams := ⟨false,false,true,false,false,true,false,true,false,false,3,0⟩
abbrev ch2B_P44 : RunColParams := ⟨false,false,false,false,false,true,true,true,false,false,0,0⟩
abbrev ch2B_P45 : RunColParams := ⟨false,false,false,false,false,true,true,true,false,false,0,1⟩
abbrev ch2B_P46 : RunColParams := ⟨false,false,false,false,false,true,false,true,true,false,0,0⟩
abbrev ch2B_P47 : RunColParams := ⟨false,false,false,false,false,true,false,true,false,false,0,0⟩
abbrev ch2B_P48 : RunColParams := ⟨false,false,false,false,false,true,false,true,false,false,0,1⟩
abbrev ch2B_P49 : RunColParams := ⟨true,true,true,false,false,false,false,false,false,false,3,0⟩
abbrev ch2B_P50 : RunColParams := ⟨true,true,false,false,false,false,true,false,false,false,0,0⟩
abbrev ch2B_P51 : RunColParams := ⟨true,true,false,false,false,false,true,false,false,false,0,1⟩
abbrev ch2B_P52 : RunColParams := ⟨true,false,true,false,false,true,false,true,false,false,3,0⟩
abbrev ch2B_P53 : RunColParams := ⟨true,false,false,false,false,true,true,true,false,false,0,0⟩
abbrev ch2B_P54 : RunColParams := ⟨true,false,false,false,false,true,true,true,false,false,0,1⟩
abbrev ch2B_P55 : RunColParams := ⟨true,true,true,false,false,false,false,false,false,true,3,1⟩
abbrev ch2B_P56 : RunColParams := ⟨true,true,false,false,false,false,true,false,true,false,0,0⟩
abbrev ch2B_N : Nat := 19499

def ch2B_normPreState (lm : Nat) (s : FrozenState) : FrozenState :=
  if 20 ≤ lm then stripLB s else capAge s

def ch2B_postTail (lm rm : Nat) (lf : Bool) : Bool :=
  decide (20 ≤ lm) || (!lf && decide (4 ≤ lm)) || decide (20 ≤ rm)

def ch2B_normPostLm (lm rm : Nat) (lf : Bool) : Nat :=
  if ch2B_postTail lm rm lf then 20 else lm

def ch2B_normPostRm (lm rm : Nat) (lf : Bool) : Nat :=
  if 20 ≤ lm ∨ (!lf && decide (4 ≤ lm)) = true then min rm 3
  else if 20 ≤ rm then 3
  else rm

def ch2B_normPostLf (lm rm : Nat) (lf : Bool) : Bool :=
  if ch2B_postTail lm rm lf then false else lf

def ch2B_rawCode (ph lm rm : Nat) (lf p1x : Bool) (sn : FrozenState) : Nat :=
  let lb := if sn.leftBusy then 1 else 0
  let ag := (min sn.age 2 + 1).toNat
  (((((((((((((ph * 21 + lm) * 20 + rm) * 2 + (if lf then 1 else 0)) * 2 + (if p1x then 1 else 0)) * 6 +
    colIdx6 sn.prevPrev) * 6 + colIdx6 sn.prev) * 2 + (if sn.merged then 1 else 0)) * 2 +
    (if sn.reqNext then 1 else 0)) * 6 + cap2CntIdx sn) * 2 + lb) * 3 + sn.inOneX.val) * 4 + ag) * 3 + sn.atR.val)

def ch2B_preCode (lm : Nat) (s : FrozenState) : Nat :=
  ch2B_rawCode 0 (min lm 20) 0 false false (ch2B_normPreState (min lm 20) s)

def ch2B_postCode (lm rm : Nat) (lf p1x : Bool) (s : FrozenState) : Nat :=
  ch2B_rawCode 1 (ch2B_normPostLm lm rm lf) (ch2B_normPostRm lm rm lf) (ch2B_normPostLf lm rm lf) p1x (stripLB s)

def ch2B_postAllowed (rm : Nat) (p1x : Bool) (s : FrozenState) (c : V10ColState) (b : FrozenBranch) : Bool :=
  if rm < 2 then true
  else
    decide (c ≠ .st3) &&
    !(p1x && decide (c = .st2)) &&
    !(decide (3 ≤ rm) && !s.reqNext && decide (s.prevPrev = .st2) && decide (s.prev = .st1L) && decide (c = .st2)) &&
    !(decide (s.prev = .st2) && decide (c = .st2) && !(decide (b.budget = .two) && !b.set60)) &&
    !(decide (3 ≤ rm) && decide (s.prevPrev = .st2) && decide (s.prev = .st1R) && decide (c = .st2) && !(decide (b.budget = .two) && b.uS))

def ch2B_nextP1x (rm : Nat) (p1x : Bool) (s : FrozenState) (c : V10ColState) : Bool :=
  if rm ≤ 1 then false
  else if c = .st1X then (decide (s.prev = .st2) || p1x)
  else false

end Erdos1066.Lower19_72.CertRuleTails
