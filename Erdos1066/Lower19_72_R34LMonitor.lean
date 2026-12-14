module

public import Erdos1066.Lower19_72_R34LData

@[expose] public section

open G3bRoute Erdos1066.Lower19_72
set_option autoImplicit false
open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.GeomBook
open Erdos1066.Lower19_72.ConeChord
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.CertCheck
open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPRun (DP10 State10 RunFrontier SoundDP10 RunColStep insOpt insOpt_subset notMem_insOpt)
open Erdos1066.Lower19_72.DPM1
open Erdos1066.Lower19_72.DPBridge
open Erdos1066.Lower19_72.DPCorner
open Erdos1066.Lower19_72.DPEval
open Erdos1066.Lower19_72.DPRuleCheck hiding poolCloseS13
open Erdos1066.Lower19_72.CertRuleBase
open Erdos1066.Lower19_72.OuterDecomp
open Erdos1066.Lower19_72.OuterPentagonCredits
open Erdos1066.Lower19_72.OuterChord
open Erdos1066.Lower19_72.OuterInterval
open Erdos1066.Lower19_72.OuterStripGeo
open Erdos1066.Lower19_72.OuterColGeo
open Erdos1066.Lower19_72.OuterClose
open Erdos1066.Lower19_72.OuterChordBridge
open Erdos1066.Lower19_72.OuterExactOffset
open Erdos1066.Lower19_72.OuterWindowBridge
open Erdos1066.Lower19_72.OuterWindowSound
open Erdos1066.Lower19_72.OuterWindowChord
open Erdos1066.Lower19_72.OuterStepBridge
open Erdos1066.Lower19_72.OuterRunBridge
open Erdos1066.Lower19_72.OuterCertRunner
open Erdos1066.Lower19_72.OuterIntervalDP
open Erdos1066.Lower19_72.OuterPreSwap
open Erdos1066.Lower19_72.OuterPrefixDAG
open Erdos1066.Lower19_72.OuterCertVerifier
open Erdos1066.Lower19_72.OuterChordCert
open Erdos1066.Lower19_72.OuterChordWindow
open Erdos1066.Lower19_72.OuterChordApply
open Erdos1066.Lower19_72.OuterRunFix
open Erdos1066.Lower19_72.OuterWindowRefute
open Erdos1066.Lower19_72.OuterWindowExec
open Erdos1066.Lower19_72.OuterWindowSteps
open Erdos1066.Lower19_72.OuterWindowTrans
open Erdos1066.Lower19_72.OuterStripExec
open Erdos1066.Lower19_72.OuterStripRun
open Erdos1066.Lower19_72.OuterCleanRun
open Erdos1066.Lower19_72.OuterMergedT
open Erdos1066.Lower19_72.OuterTurnBridge
open Erdos1066.Lower19_72.OuterCrossJunc
open Erdos1066.Lower19_72.OuterLawA
open Erdos1066.Lower19_72.OuterM1Credits
open Erdos1066.Lower19_72.OuterClassifyBase
open Erdos1066.Lower19_72.OuterClassifyFine
open Erdos1066.Lower19_72.OuterDispatch
open Erdos1066.Lower19_72.OuterCleanV10
open Erdos1066.Lower19_72.OuterGeomDischarge
open Erdos1066.Lower19_72.OuterIntraSep
open Erdos1066.Lower19_72.OuterV10Geom
open Erdos1066.Lower19_72.OuterV10Exact
open Erdos1066.Lower19_72.OuterV10Traj
open Erdos1066.Lower19_72.OuterV10Exec
open Erdos1066.Lower19_72.OuterV10ExecRun
open Erdos1066.Lower19_72.OuterV10Corners
open Erdos1066.Lower19_72.OuterV10CornerCompose
open Erdos1066.Lower19_72.OuterWinInv3
open Erdos1066.Lower19_72.OuterV10ExecWin
open Erdos1066.Lower19_72.OuterV10SubExec
open Erdos1066.Lower19_72.OuterV10SubExec2
open Erdos1066.Lower19_72.OuterClassifyGeom hiding effectiveFirst effectiveLast EndKind
open Erdos1066.Lower19_72.OuterMidCorner
open Erdos1066.Lower19_72.OuterMntiExec
open Erdos1066.Lower19_72.OuterS3Exec
open Erdos1066.Lower19_72.CertData
open Erdos1066.Lower19_72.CertRule
open Erdos1066.Lower19_72.OuterNodeSpec
open Erdos1066.Lower19_72.CertRuleTails
open Erdos1066.Lower19_72.OuterRuleSound
open G3b R30 Erdos1066.Lower19_72.OuterClassify
open Erdos1066.Lower19_72.CertRuleS3
open Erdos1066.Lower19_72.CertRuleFast
open Erdos1066.Lower19_72.OuterMntiM1Geom
open Erdos1066.Lower19_72.OuterCornerGeo
open Erdos1066.Lower19_72.OuterMergedTExec
open Erdos1066.Lower19_72.DPPeriodicity
namespace Steps
variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
  {I em : Fin (numIntervals C) → ℕ}
  {r0 r : Fin (numIntervals C)} {rule : RuleSpec}
  {t eid pid_in pid_out em_in em_out : ℕ} {is_first : Bool}
namespace Clean34
open R33

structure Left where
  bang : ℕ
  first : ℕ
  l : ℕ
  pipe : Bool
  two : Bool
  full : Bool
  busy : Bool
  age : ℤ
  total : ℕ
  deriving DecidableEq, Repr

def left (x : AState) : Left :=
  ⟨x.ba,x.fa,x.l1,x.nc == 1,x.c1,x.s.rClosed == 3,x.s.leftBusy,x.s.age,x.s.total⟩

def Left.idx (x : Left) (s : FrozenState) :=
  index (!x.busy) (s.prev == .st2 && decide (2 ≤ x.age)) (x.pipe && x.l == 3)
    (x.pipe && s.prev == .st2 && decide (x.age = 1) && s.prevPrev == .st2 && s.merged)

def nextL (k : ℕ) (x : Left) (s : FrozenState) (c : V10ColState)
    (b : FrozenBranch) (y : FrozenState) : Option Left := Id.run do
  let pair := s.prev == .st2 && c == .st2
  let free := pair && !b.budget.exists
  let pl := pair && b.budget.value == 2
  let inc := b.set60 || b.addTele > 0
  if x.full && inc then return none
  let l := if x.l == 3 then 3 else if k == 0 && pl && x.l == 1 then 2
    else if k == 1 && free && x.l == 2 then 3 else 0
  let age := if x.total > 0 then min 2 (x.age+1) else 0
  let ba := if x.bang == 0 then 0 else min (if x.bang ≤ 3 then 3 else 6) (x.bang+1)
  let fa := if x.first == 0 then 0 else min 4 (x.first+1)
  let late := (ba == 3 || ba == 6) && inc
  let force := late || (b.set60 && fa >= 3 && x.total >= 1)
  let busy := if late then !(ba == 6 && x.two) else x.busy || y.leftBusy && !x.full
  let full := force || x.full || y.rClosed == 3
  let total := if full then 3 else y.total
  let pipe := x.pipe && !force && c != .st0 && (!inc || (free && (x.total == 0 || age >= 2)))
  let tick := if inc then b.age else age
  let a := if total == 3 then tick else if pipe && !free then age else 0
  let bn := if total == 3 then 0 else if ba == 0 && b.set60 then (if k ≥ 2 then 4 else 1) else ba
  let fn := if total == 3 then 0 else if fa == 0 && inc then 1 else fa
  return some ⟨bn,fn,l,pipe,x.two,full,busy,a,total⟩

structure Right where
  ph : ℕ
  dis : ℕ
  lag : ℕ
  prior : ℕ
  l : ℕ
  r : ℕ
  busy : Bool
  age : ℤ
  post : ℕ
  one : Bool
  star : ℕ
  deriving DecidableEq, Repr

def right (x : BState) : Right :=
  ⟨x.ph,x.dis,x.lag,x.prev,x.l1,x.r1,x.s.leftBusy,x.s.age,
    if x.ph == 0 then 0 else x.s.total,x.ph != 0 && x.s.inOneX.val > 0,
    if x.ph == 0 then 0 else x.s.atR.val⟩

def Right.idx (x : Right) (s : FrozenState) :=
  index (!x.busy) (s.prev == .st2 && (decide (2 ≤ x.age) ||
    (x.ph == 3 && s.prevPrev != .st3 && decide (1 ≤ x.age)))) (x.l == 4) (x.r == 2)

def nextR (k : ℕ) (x : Right) (s : FrozenState) (c : V10ColState)
    (b : FrozenBranch) (y : FrozenState) : Option Right := Id.run do
  let pair := s.prev == .st2 && c == .st2
  let free := pair && !b.budget.exists
  let pl := pair && b.budget.value == 2
  let age := min 2 (x.age+1)
  let back := s.prevPrev == .st2 && s.prev == .st1R && c == .st2 && b.budget.value == 3
  if c == .st3 then
    let busy := x.busy || k == 0
    if x.ph == 0 && x.lag ≤ 1 then
      return some ⟨1,x.lag,0,min 2 s.total,if x.l == 4 then 4 else 0,0,busy,0,0,false,0⟩
    if x.ph == 1 && x.prior ≤ 1 then
      return some ⟨if x.dis < x.prior then 10 else 2,max x.dis x.prior,0,0,x.l,0,busy,0,0,false,0⟩
    return none
  if x.ph == 0 then
    let l := if x.l == 4 || (x.l == 3 && k == 2) then 4 else if k == 0 && pl && x.l == 1 then 2
      else if k == 1 && free && x.l == 2 then 3 else 0
    return some ⟨0,0,min 2 s.total,0,l,0,y.leftBusy,min 2 y.age,0,false,0⟩
  if x.ph == 1 || x.ph == 10 || x.ph == 2 then
    let fresh := (s.prev == .st3 && c.hasL && !b.budget.exists) || free || b.set60
    return some ⟨if x.ph == 2 then 3 else 2,x.dis,0,0,x.l,0,x.busy,
      if back then -1 else if fresh then 0 else age,0,false,0⟩
  if b.set60 then return none
  let long := x.ph != 3
  let starL := s.prevPrev == .st2 && s.prev == .st1L && c == .st2 && !s.reqNext && x.star != 2 && long
  let one := x.one && c == .st2
  let post := x.post + (if free || one || (back && long) || starL then 1 else 0)
  if x.dis + post > 1 then return none
  let r := if free then 1 else if long && pl && x.r == 1 then 2 else 0
  let a := if starL || back then -1 else if free || one then 0 else age
  let u := c == .st1X && (s.prev == .st2 || x.one)
  let star := if back && long then 1 else if c == .st1L && !b.uR && x.star == 1 then 2 else 0
  return some ⟨if long then 5 else 4,x.dis,0,0,x.l,r,x.busy,a,post,u,star⟩

def mark (g : ℕ) : Left ⊕ Right :=
  if g < s3_NA then .inl (left (da g)) else .inr (right (db g))
def advanceMark (k : ℕ) (s : FrozenState) (c : V10ColState) (b : FrozenBranch)
    (y : FrozenState) : Left ⊕ Right → Option (Left ⊕ Right)
  | .inl x => (nextL k x s c b y).map Sum.inl
  | .inr x => (nextR k x s c b y).map Sum.inr

def arcOK (g : ℕ) (s : FrozenState) (c : V10ColState) (b : FrozenBranch) (y : FrozenState) :=
  let k := s3_gKc.get g
  let h := hop g c (par s b c false)
  let z := advanceMark k s c b y (mark g)
  decide (z = h.map mark) &&
    h.all (fun j => j < s3_OFFL && s3_gKc.get j == min 4 (k+1) &&
      (table.get j).any fun u => decide (u = y))
def check (g : ℕ) :=
  (table.get g).all fun s =>
    (if g < s3_NA then decide ((da g).idx = (left (da g)).idx s)
     else decide ((db g).idx = (right (db g)).idx s)) &&
    cols.all fun c => (g < s3_NA && c == .st3) ||
      (frozenTransitions 3 s (s3_gKc.get g + 2) c).all fun p => arcOK g s c p.1 p.2
