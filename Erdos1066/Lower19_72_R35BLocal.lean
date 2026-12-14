module

public import Erdos1066.Lower19_72_R35AElist
public import Erdos1066.Lower19_72_R35AExamples
public import Erdos1066.Lower19_72_R35BEngine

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
open A35 Corner.Repair
def ex1 := twos [3,2,0,0]
def ex2 := (V10ColState.st3,3)::ex1
def can (e : ℕ) (c : V10ColState) (w : Word) :=
  (edgeSpec e).any fun (p,_,a,b,f,o) =>
    let t := if f then 0 else 1
    !(input p t a).isEmpty && !(start p t a c).isEmpty && !(poolGetStd13 o).isEmpty &&
    replay (frozenInit c) 0 (start p t a c) o b w
def checkLocal (c : V10ColState) (w : Word) :=
  (A35.choices.filter (fun e => [352,354,357].any fun n => validE n e)).map fun e =>
    (e,can e c w,(localRun true c w.dropLast).any fun (s,g) => g.any fun i =>
      !(fast (s3_edgeIid.get e) i).isEmpty && (edgeSpec e).any fun (_,_,_,b,_,o) =>
        replay s w.dropLast.length (fast (s3_edgeIid.get e) i) o b (twos [0]))
def localEdges := [233,235,311,312,524,695,696,1008,1062]
def live (e : ℕ) :=
  (edgeSpec e).any fun (p,_,a,_,f,o) =>
    let t := if f then 0 else 1
    !(input p t a).isEmpty && !(start p t a .st2).isEmpty && !(start p t a .st3).isEmpty &&
    !(poolGetStd13 o).isEmpty && !(fast (s3_edgeIid.get e) 2183).isEmpty &&
    !(fast (s3_edgeIid.get e) 3317).isEmpty

def trailing (z : V10ColState) (w : Word) :=
  (record (frozenInit z) 0 w).any fun l =>
    (l[l.length-2]?).any fun a =>
      (l[l.length-1]?).any fun b =>
        free a.raw .st2 a.choice && free b.raw .st2 b.choice &&
          b.norm.prev == .st2 && b.norm.total == 3 && !b.norm.rightFree (l.length+1)

theorem localScreen :
    trailing .st3 ex1 = true ∧ trailing .st2 ex2 = true ∧
    (localRun true .st3 ex1.dropLast).any (fun z => z.2 == some 2183) = true ∧
    (localRun true .st2 ex2.dropLast).any (fun z => z.2 == some 3317) = true ∧
    (record (frozenInit .st2) 0 ex2).any (fun l => l[1]?.any fun a =>
      let p := a.choice.params a.raw .st2
      let q := par a.raw a.choice .st2 false
      p.tEx && p.tKm2Ex && !q.tKm2Ex && decide (real q = p)) = true := by decide +kernel

theorem localReplay :
    localEdges.all live = true ∧
    (localEdges.filter fun i => !can i .st3 ex1) = [233] ∧
    (localEdges.filter fun i => !can i .st2 ex2) = [233] := by decide +kernel

theorem localPrior :
    checkLocal .st3 ex1 =
      [(233,false,false),(235,true,false),(311,true,true),(312,true,true),(524,true,true),
       (695,true,true),(696,true,true),(1008,true,true),(1062,true,true)] ∧
    checkLocal .st2 ex2 =
      [(233,false,false),(235,true,false),(311,true,false),(312,true,true),(524,true,false),
       (695,true,false),(696,true,true),(1008,true,false),(1062,true,false)] := by decide +kernel

def showB (z : V10ColState) (w : Word) :=
 (record (frozenInit z) 0 w).map fun l => l.map fun h =>
   let r := h.raw
   let y := h.norm
   let b := h.choice
   (r.rClosed,r.rTele,r.has60,r.total,r.age,r.leftBusy,r.atR.val,b.budget.value,b.addTele,b.set60,
     y.rClosed,y.rTele,y.has60,y.total,y.age,y.leftBusy,y.atR.val)
