module

public import Erdos1066.Lower19_72_R35AEngine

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
open Corner.Repair
structure Hist where
  raw : FrozenState
  choice : FrozenBranch
  norm : FrozenState
  deriving Repr

def record (s : FrozenState) (k : ℕ) : Word → Option (List Hist)
 | [] => some []
 | (c,v)::xs => do
    let b ← (frozenBranches s (k+2) c).find? (fun z => z.budget.value == v)
    let u := frozenNormalize 3 s
    let d := if xs.isEmpty then effectiveLast c else c
    let a := if xs.isEmpty then frozenFinishBranch u b else b
    let y := frozenAdvance s (k+2) c b
    let z := frozenNormalize 3 y
    if frozenCompatible s c && y.total ≤ 3 && d == c && a == b &&
        decide ((a,z) ∈ frozenTransitions 3 u (k+2) d) &&
        decide (a.params u d = b.params s c) then
      let t ← record y (k+1) xs
      return ⟨s,b,z⟩ :: t
    else none
def histories (w : Word) := record (frozenInit .st2) 0 w
def jumps (l : List Hist) (i t : ℕ) :=
  l[i]?.any fun a => a.raw.total == t && a.norm.total == t+1 &&
    a.raw.prev == .st2 && a.norm.prev == .st2 && a.choice.budget == .absent && a.raw.inOneX == 0
def endsOf (l : List Hist) :=
  let idx := List.range l.length
  idx.flatMap fun i => idx.flatMap fun j => idx.filterMap fun k =>
   if i+2 ≤ j && j+2 ≤ k && jumps l i 0 && jumps l j 1 && jumps l k 2 then some (i,k) else none
def labels (l : List Hist) : List ℕ :=
  let N := l.length
  let s := (l.getLast?.map Hist.norm).getD (frozenInit .st2)
  if s.total == 3 then
    let ps := endsOf l
    [s3Cid (s.leftFree (N+1)) (s.rightFree (N+1)) (ps.any fun (i,_) => i==1)
      (ps.any fun (_,k) => k+2 == N && s.prev == .st2)]
  else (List.range N).flatMap fun j =>
    if l[j]?.any fun a => a.choice.set60 then
      let pre := (l[j-2]?.filter fun h => j ≥ 2 && h.raw.total ≥ 1).toList.map fun h =>
        s3Cid (!h.raw.leftBusy) (j+3 ≤ N && s.prev == .st2) false false
      pre ++ if j+4 ≤ N then [352,357,359,361] else []
    else []
def localCheck (w : Word) (n : ℕ) :=
  (histories w).any fun l => labels l ≠ [] && (labels l).all (· == n)

theorem screen : localCheck w1 352 = true ∧ localCheck w2 352 = true ∧
    localCheck w3 352 = true ∧ localCheck w4 353 = true := by decide +kernel

def wrong (e g : ℕ) :=
  (edgeSpec e).any fun (_,_,_,b,_,o) => !finish (da g).s o b (fast (s3_edgeIid.get e) g)
theorem missedOutputs :
    (localRun false .st2 w3).any (fun x => x.2 == some 408) = true ∧
    (localRun false .st2 w4).any (fun x => x.2 == some 553) = true ∧
    e352.all (fun e => wrong e 408) = true ∧
    (e353.filter fun e => wrong e 553) = [2611,2786] := by decide +kernel

def lastFrom (g e : ℕ) (p : Word) (v : ℕ) :=
  (localRun false .st2 p).any fun (s,h) => h == some g &&
    (edgeSpec e).any fun (_,_,_,b,_,o) =>
      replay s p.length (fast (s3_edgeIid.get e) g) o b [(.st2,v)]
theorem lastRepair :
    e352.all (fun e => lastFrom 103 e (w1.take 3) 0 && lastFrom 343 e (w2.take 4) 3 &&
      lastFrom 1545 e (w3.take 4) 3) = true ∧
    e353.all (fun e => lastFrom 1241 e (w4.take 6) 0) = true := by decide +kernel

def separatedBad := twos [2,3,3,2,0,2,2,0,2]
def tripleBad := twos [2,0,2,2,0,2,2,0,2]
theorem relaxedFailure :
    localCheck separatedBad 352 = true ∧ replayE 352 311 separatedBad = false ∧
    localCheck tripleBad 355 = true ∧ replayE 352 311 tripleBad = false ∧
    replayE 355 234 tripleBad = true := by decide +kernel

def showLocal (w : Word) :=
 (histories w).map fun l =>
  (labels l,endsOf l,l.map fun h =>
   let r := h.raw
   let y := h.norm
   let b := h.choice
   (r.rClosed,r.rTele,r.has60,r.total,r.age,r.leftBusy,r.atR.val,b.budget.value,b.addTele,b.set60,
     y.rClosed,y.rTele,y.has60,y.total,y.age,y.leftBusy,y.atR.val))
