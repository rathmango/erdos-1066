module

public import Erdos1066.Lower19_72_R35APrefix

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
namespace A35
open Clean34 R33
open Erdos1066.Lower19_72.CertRuleNat
structure Aux where
  first : Bool
  pl : Bool
  bang : Bool
  m : ℕ
  deriving DecidableEq
def zeroA : Aux := ⟨false,false,false,0⟩
def free2 (s : FrozenState) (c : V10ColState) (b : FrozenBranch) :=
  s.prev == .st2 && c == .st2 && b.budget == .absent

def ticket (k : ℕ) (f : Bool) (m : ℕ) (t u : ℕ) (h p : Bool) :=
  if k == 1 && f && t == 0 && (h || (p && u == 1)) then (if h then 1 else 4)
  else if (m == 1 || m == 4) && k == 4 && p && (m == 1 || (t == 1 && u == 2)) then (if m == 1 then 2 else 5)
  else if m == 2 || m == 3 || m == 5 || m == 6 then (if m == 3 then 8 else m+1)
  else if (m == 8 || m == 7) && p && (m == 8 || (t == 2 && u == 3)) then 9 else m

def go (n k : ℕ) (s : FrozenState) (x : Aux) (c : V10ColState) (b : FrozenBranch) (y : FrozenState) : Aux :=
  let p := free2 s c b
  ⟨(n != 357 && n != 354) && (if k == 0 then s.prev == .st2 else x.first),
   (n == 353 || n == 355) && (x.pl || (k == 1 && x.first && p)),
   (n == 352 || n ≥ 357) && (x.bang || (b.set60 && (n != 357 || k < 2 || s.leftBusy))),
   if n == 352 then ticket k x.first x.m s.total y.total b.set60 p else 0⟩

def endOK (n : ℕ) (s : FrozenState) (x : Aux) : Bool :=
  let l := n == 359 || n == 361
  let r := n == 357 || n == 361
  (s.total == 3 && (!s.leftBusy == l) && (s.rightFree 2 == r) &&
    (n != 352 || x.m != 9) && (!(n == 353 || n == 355) || x.pl) &&
    (!(n == 354 || n == 355) || (s.prev == .st2 && s.prevPrev == .st2 && s.age == 1))) ||
  (s.total == 2 && (n == 352 || n ≥ 357) && x.bang && (!l || x.first) && (!r || s.prev == .st2))

structure Flags where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  deriving DecidableEq
def fl (s : FrozenState) : Flags := ⟨s.prevPrev.hasR,s.prev.hasR,s.prev.hasL,s.merged⟩
structure Row where
  k : ℕ
  s : FrozenState
  x : Aux
  deriving DecidableEq
structure Entry where
  row : Row
  g : ℕ
  ids : List ℕ
structure Node where
  term : Option Flags
  moves : List (RunColParams × ℕ)
structure Book where
  n : ℕ
  count : ℕ
  size : ℕ
  rows : T16 Entry
  graph : T16 Node

def initialCols : List V10ColState := [.st2,.st1R,.st1X,.st0]
def headId (c : V10ColState) := if c == .st2 then 0 else s3_colIdx6 c - 1
def colList : List V10ColState := [.st2,.st1L,.st1R,.st1X,.st0]
abbrev Arc := V10ColState × FrozenBranch × FrozenState
def arcs (r : Row) := colList.flatMap fun c =>
  (frozenTransitions 3 r.s (r.k+2) c).map (fun z => (c,z))
def next (n : ℕ) (r : Row) (a : Arc) : Row :=
  ⟨min 4 (r.k+1),a.2.2,go n r.k r.s r.x a.1 a.2.1 a.2.2⟩
def move (B : Book) (e : Entry) (a : Arc) (j : ℕ) : Bool :=
  let d := B.rows.get j
  j < B.count && decide (d.row = next B.n e.row a) &&
    (d.g == 0 || (B.graph.get e.g).moves.any fun z =>
      z.2 == d.g && decide (z.1 = a.2.1.params e.row.s a.1))
def together (B : Book) (e : Entry) : List Arc → List ℕ → Bool
  | [],_ => true
  | a::l,j::js => move B e a j && together B e l js
  | _::_,[] => false
def rowCheck (B : Book) (i : ℕ) : Bool :=
  let e := B.rows.get i
  e.g < B.size &&
    (!endOK B.n e.row.s e.row.x ||
      (e.row.s.prev.is3 == false && decide ((B.graph.get e.g).term = some (fl e.row.s)))) &&
    together B e (arcs e.row) e.ids
def headCheck (B : Book) := initialCols.all fun c =>
  headId c < B.count && decide ((B.rows.get (headId c)).row = ⟨0,frozenInit c,zeroA⟩)
def Complete (B : Book) := headCheck B = true ∧ ∀ i < B.count, rowCheck B i = true

structure Lower where
  vecs : T16 Vec
  pools : T16 (List ℕ)
def Lower.dec (L : Lower) (g : ℕ) := decodePoolList L.vecs (L.pools.get g)
def score (B : Book) (L : Lower) (o b g : ℕ) : Bool :=
  let nd := B.graph.get g
  let P := L.pools.get g
  (nd.moves.all fun z => checkPoolStepFast L.vecs z.1 P (L.pools.get z.2)) &&
  nd.term.all (fun f => checkPoolExtractFrontierFast L.vecs true f.a f.b f.c f.d false (b==1) 0 (poolGetStd13 o) P)
def entry (B : Book) (L : Lower) (p : ℕ) (f : Bool) (a : ℕ) :=
  initialCols.all fun c => poolLeBool DP10.leBool (L.dec (B.rows.get (headId c)).g)
    (start p (if f then 0 else 1) a c)
def Sound (B : Book) (L : Lower) (o b : ℕ) :=
  L.dec 0 = [[]] ∧ ∀ i < B.size, score B L o b i = true
def Certified (B : Book) (p a b : ℕ) (f : Bool) (o : ℕ) :=
  ∃ L, entry B L p f a = true ∧ Sound B L o b
