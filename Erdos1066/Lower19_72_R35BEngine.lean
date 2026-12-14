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
namespace B35
open Clean34 R33
open Erdos1066.Lower19_72.CertRuleNat
structure Aux where
  ph : ℕ
  lag : ℕ
  first : Bool
  l : Bool
  tail : ℕ
  lb : Bool
  deriving DecidableEq
def free (s : FrozenState) (c : V10ColState) (b : FrozenBranch) :=
  s.prev == .st2 && c == .st2 && b.budget == .absent
def tick (t : ℕ) := if t == 0 then 0 else min 3 (t+1)
def go (k : ℕ) (s : FrozenState) (x : Aux) (c : V10ColState) (b : FrozenBranch) (a : Bool) : Aux :=
  let p := free s c b
  if a then ⟨1,x.lag,x.first,x.l && k ≥ 3,0,if x.lag == 0 then decide (k ≥ 1) else x.lb⟩
  else if x.ph == 0 then ⟨0,min 2 s.total,x.first,x.l || (k == 1 && p),0,!s.leftBusy⟩
  else ⟨min 4 (x.ph+1),x.lag,x.first,x.l,if x.ph ≥ 3 && p then 1 else tick x.tail,x.lb⟩
def allow (s : FrozenState) (x : Aux) (c : V10ColState) (b : FrozenBranch) (a : Bool) : Bool :=
  if a then x.ph == 0 && c == .st3 && x.lag ≤ 1
  else !(x.ph ≥ 2 && c == .st3) && !(x.ph ≥ 3 && b.set60) &&
    !(x.ph ≥ 3 && free s c b && x.lag != 0)
def tag (s : FrozenState) (x : Aux) (l r : Bool) :=
  s3Cid l r (x.first && x.l) (s.prev == .st2 && x.tail == 2)
def labels (s : FrozenState) (x : Aux) : List ℕ :=
  if x.ph == 0 then []
  else if x.lag != 0 then [tag s x x.lb (x.ph ≥ 3 && s.prevPrev != .st3 && s.prev == .st2)]
  else if x.tail != 0 then [tag s x (x.first && x.lb) (s.prev == .st2 && x.tail == 3)]
  else (if s.total == 3 then [tag s x (x.lb && !s.leftBusy) (x.ph ≥ 3 && s.rightFree 2)] else []) ++
    (if x.ph ≥ 4 then [tag s x (x.first && x.lb) false] ++
      (if s.prev == .st2 then [tag s x (x.first && x.lb) true] else []) else [])
structure Flags where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  e : Bool
  deriving DecidableEq
def fl (s : FrozenState) : Flags := ⟨s.prevPrev.hasR,s.prev.hasR,s.prev.hasL,s.merged,s.prev.is3⟩
structure Row where
  k : ℕ
  s : FrozenState
  x : Aux
  deriving DecidableEq
structure Entry where
  row : Row
  g : ℕ
  ids : List ℕ
structure Joint where
  ends : List ℕ
  flags : Flags
  moves : List (RunColParams × ℕ)
structure Atlas where
  count : ℕ
  size : ℕ
  rows : T16 Entry
  graph : T16 Joint
def initialCols : List (V10ColState × Bool) :=
  [(.st2,false),(.st1R,false),(.st1X,false),(.st0,false),(.st3,false),(.st3,true)]
def headId (c : V10ColState × Bool) := if c.2 then 5 else if c.1 == .st2 then 0 else s3_colIdx6 c.1 - 1
def initAux (c : V10ColState × Bool) : Aux := ⟨if c.2 then 1 else 0,0,c.1 == .st2,false,0,false⟩
def colList : List V10ColState := [.st2,.st1L,.st1R,.st1X,.st0,.st3]
abbrev Arc := V10ColState × FrozenBranch × FrozenState × Bool
def arcs (r : Row) := colList.flatMap fun c =>
  (frozenTransitions 3 r.s (r.k+2) c).flatMap fun z =>
    ([false,true].filter fun a => allow r.s r.x c z.1 a).map fun a => (c,z.1,z.2,a)
def next (r : Row) (a : Arc) : Row :=
  ⟨min 4 (r.k+1),a.2.2.1,go r.k r.s r.x a.1 a.2.1 a.2.2.2⟩
def move (B : Atlas) (e : Entry) (a : Arc) (j : ℕ) : Bool :=
  let d := B.rows.get j
  j < B.count && decide (d.row = next e.row a) &&
    (d.g == 0 || (B.graph.get e.g).moves.any fun z =>
      z.2 == d.g && decide (z.1 = a.2.1.params e.row.s a.1))
def together (B : Atlas) (e : Entry) : List Arc → List ℕ → Bool
  | [],_ => true
  | a::l,j::js => move B e a j && together B e l js
  | _::_,[] => false
def rowCheck (B : Atlas) (i : ℕ) : Bool :=
  let e := B.rows.get i
  let g := B.graph.get e.g
  e.g < B.size && (labels e.row.s e.row.x).all (fun n =>
    g.ends.contains n && decide (g.flags = fl e.row.s)) &&
    together B e (arcs e.row) e.ids
def headCheck (B : Atlas) := initialCols.all fun c =>
  headId c < B.count && decide ((B.rows.get (headId c)).row = ⟨0,frozenInit c.1,initAux c⟩)
def Full (B : Atlas) := headCheck B = true ∧ ∀ i < B.count, rowCheck B i = true
structure Node where
  term : Option Flags
  moves : List (RunColParams × ℕ)
structure Book where
  atlas : Atlas
  n : ℕ
  size : ℕ
  proj : T16 ℕ
  graph : T16 Node
def checkProj (B : Book) (i : ℕ) :=
  let g := B.atlas.graph.get i
  let j := B.proj.get i
  j < B.size &&
    (!g.ends.contains B.n || decide ((B.graph.get j).term = some g.flags)) &&
    g.moves.all fun z =>
      B.proj.get z.2 == 0 || (B.graph.get j).moves.any fun w =>
        w.2 == B.proj.get z.2 && decide (w.1 = z.1)
def Complete (B : Book) := Full B.atlas ∧ B.proj.get 0 = 0 ∧ ∀ i < B.atlas.size, checkProj B i = true
structure Lower where
  vecs : T16 Vec
  pools : T16 (List ℕ)
def Lower.dec (L : Lower) (g : ℕ) := decodePoolList L.vecs (L.pools.get g)
def score (B : Book) (L : Lower) (o b g : ℕ) : Bool :=
  let nd := B.graph.get g
  let P := L.pools.get g
  (nd.moves.all fun z => checkPoolStepFast L.vecs z.1 P (L.pools.get z.2)) &&
  nd.term.all (fun f => checkPoolExtractFrontierFast L.vecs true f.a f.b f.c f.d f.e (b==1) 0 (poolGetStd13 o) P)
def entry (B : Book) (L : Lower) (p : ℕ) (f : Bool) (a : ℕ) :=
  initialCols.all fun c => poolLeBool DP10.leBool (L.dec (B.proj.get (B.atlas.rows.get (headId c)).g))
    (start p (if f then 0 else 1) a c.1)
def Sound (B : Book) (L : Lower) (o b : ℕ) :=
  L.dec 0 = [[]] ∧ ∀ i < B.size, score B L o b i = true
def Certified (B : Book) (p a b : ℕ) (f : Bool) (o : ℕ) :=
  ∃ L, entry B L p f a = true ∧ Sound B L o b
