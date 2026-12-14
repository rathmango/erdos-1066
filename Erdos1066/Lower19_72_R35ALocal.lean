module

public import Erdos1066.Lower19_72_R34LFinal
public import Erdos1066.Lower19_72_R34LEdges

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
open Corner.Repair
abbrev Word := List (V10ColState × ℕ)
def w1 := twos [0,2,3,0]
def w2 := twos [0,2,2,3,3]
def w3 : Word := [(.st1L,3),(.st2,0),(.st2,3),(.st1R,0),(.st2,3)]
def w4 := twos [2,0] ++ [(.st0,0),(.st2,0)] ++ twos [0,2,0]
def finish (s : FrozenState) (o b : ℕ) (P : List DP10) :=
  poolLeBool DP13.leBool (poolGetStd13 o)
    (poolExtractRunToFrontier true s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged s.prev.is3 (b==1) 0 P)
def replay (s : FrozenState) (k : ℕ) (P : List DP10) (o b : ℕ) : Word → Bool
 | [] => finish s o b P
 | (c,v)::xs =>
   ((frozenTransitions 3 s (k+2) c).find? (fun z => z.1.budget.value == v)).any fun (a,y) =>
      replay y (k+1) (P.map (advance (a.params s c))) o b xs
def replayE (n e : ℕ) (w : Word) :=
  (edgeSpec e).any fun (p,m,a,b,f,o) =>
    m == n && replay (frozenInit .st2) 0 (start p (if f then 0 else 1) a .st2) o b w
def e352 := [311,524,695,1008,1062]
def e353 := [977,1285,1348,1572,2611,2786,3929,4167,4325]

def validE (n e : ℕ) := (edgeSpec e).any fun (_,m,_,_,_,_) => n == m
def exactEdges (e : ℕ) :=
  match edgeSpec e with
  | some (_,n,_,_,_,_) => (n != 352 || e352.contains e) && (n != 353 || e353.contains e)
  | _ => true
theorem local352 :
    e352.all (fun e => replayE 352 e w1 && replayE 352 e w2 && replayE 352 e w3) = true := by
  decide +kernel
theorem local353 : e353.all (fun e => replayE 353 e w4) = true := by decide +kernel
private theorem part0 : checkRangeFast exactEdges 0 141 = true := by decide +kernel
private theorem part141 : checkRangeFast exactEdges 141 142 = true := by decide +kernel
private theorem part283 : checkRangeFast exactEdges 283 141 = true := by decide +kernel
private theorem part424 : checkRangeFast exactEdges 424 142 = true := by decide +kernel
private theorem part566 : checkRangeFast exactEdges 566 141 = true := by decide +kernel
private theorem part707 : checkRangeFast exactEdges 707 142 = true := by decide +kernel
private theorem part849 : checkRangeFast exactEdges 849 142 = true := by decide +kernel
private theorem part991 : checkRangeFast exactEdges 991 142 = true := by decide +kernel
private theorem part1133 : checkRangeFast exactEdges 1133 141 = true := by decide +kernel
private theorem part1274 : checkRangeFast exactEdges 1274 142 = true := by decide +kernel
private theorem part1416 : checkRangeFast exactEdges 1416 142 = true := by decide +kernel
private theorem part1558 : checkRangeFast exactEdges 1558 142 = true := by decide +kernel
private theorem part1700 : checkRangeFast exactEdges 1700 141 = true := by decide +kernel
private theorem part1841 : checkRangeFast exactEdges 1841 142 = true := by decide +kernel
private theorem part1983 : checkRangeFast exactEdges 1983 142 = true := by decide +kernel
private theorem part2125 : checkRangeFast exactEdges 2125 142 = true := by decide +kernel
private theorem part2267 : checkRangeFast exactEdges 2267 141 = true := by decide +kernel
private theorem part2408 : checkRangeFast exactEdges 2408 142 = true := by decide +kernel
private theorem part2550 : checkRangeFast exactEdges 2550 141 = true := by decide +kernel
private theorem part2691 : checkRangeFast exactEdges 2691 142 = true := by decide +kernel
private theorem part2833 : checkRangeFast exactEdges 2833 141 = true := by decide +kernel
private theorem part2974 : checkRangeFast exactEdges 2974 142 = true := by decide +kernel
private theorem part3116 : checkRangeFast exactEdges 3116 142 = true := by decide +kernel
private theorem part3258 : checkRangeFast exactEdges 3258 142 = true := by decide +kernel
private theorem part3400 : checkRangeFast exactEdges 3400 141 = true := by decide +kernel
private theorem part3541 : checkRangeFast exactEdges 3541 142 = true := by decide +kernel
private theorem part3683 : checkRangeFast exactEdges 3683 142 = true := by decide +kernel
private theorem part3825 : checkRangeFast exactEdges 3825 142 = true := by decide +kernel
private theorem part3967 : checkRangeFast exactEdges 3967 141 = true := by decide +kernel
private theorem part4108 : checkRangeFast exactEdges 4108 142 = true := by decide +kernel
private theorem part4250 : checkRangeFast exactEdges 4250 142 = true := by decide +kernel
private theorem part4392 : checkRangeFast exactEdges 4392 142 = true := by decide +kernel

theorem checked35 (e : ℕ) (he : e < s3_Nedges) : exactEdges e = true :=
  (if h : e < 2267 then (if h : e < 1133 then (if h : e < 566 then (if h : e < 283 then (if h : e < 141 then checkRangeFast_sound part0 (by omega) (by omega) else checkRangeFast_sound part141 (by omega) (by omega)) else (if h : e < 424 then checkRangeFast_sound part283 (by omega) (by omega) else checkRangeFast_sound part424 (by omega) (by omega))) else (if h : e < 849 then (if h : e < 707 then checkRangeFast_sound part566 (by omega) (by omega) else checkRangeFast_sound part707 (by omega) (by omega)) else (if h : e < 991 then checkRangeFast_sound part849 (by omega) (by omega) else checkRangeFast_sound part991 (by omega) (by omega)))) else (if h : e < 1700 then (if h : e < 1416 then (if h : e < 1274 then checkRangeFast_sound part1133 (by omega) (by omega) else checkRangeFast_sound part1274 (by omega) (by omega)) else (if h : e < 1558 then checkRangeFast_sound part1416 (by omega) (by omega) else checkRangeFast_sound part1558 (by omega) (by omega))) else (if h : e < 1983 then (if h : e < 1841 then checkRangeFast_sound part1700 (by omega) (by omega) else checkRangeFast_sound part1841 (by omega) (by omega)) else (if h : e < 2125 then checkRangeFast_sound part1983 (by omega) (by omega) else checkRangeFast_sound part2125 (by omega) (by omega))))) else (if h : e < 3400 then (if h : e < 2833 then (if h : e < 2550 then (if h : e < 2408 then checkRangeFast_sound part2267 (by omega) (by omega) else checkRangeFast_sound part2408 (by omega) (by omega)) else (if h : e < 2691 then checkRangeFast_sound part2550 (by omega) (by omega) else checkRangeFast_sound part2691 (by omega) (by omega))) else (if h : e < 3116 then (if h : e < 2974 then checkRangeFast_sound part2833 (by omega) (by omega) else checkRangeFast_sound part2974 (by omega) (by omega)) else (if h : e < 3258 then checkRangeFast_sound part3116 (by omega) (by omega) else checkRangeFast_sound part3258 (by omega) (by omega)))) else (if h : e < 3967 then (if h : e < 3683 then (if h : e < 3541 then checkRangeFast_sound part3400 (by omega) (by omega) else checkRangeFast_sound part3541 (by omega) (by omega)) else (if h : e < 3825 then checkRangeFast_sound part3683 (by omega) (by omega) else checkRangeFast_sound part3825 (by omega) (by omega))) else (if h : e < 4250 then (if h : e < 4108 then checkRangeFast_sound part3967 (by omega) (by omega) else checkRangeFast_sound part4108 (by omega) (by omega)) else (if h : e < 4392 then checkRangeFast_sound part4250 (by omega) (by omega) else checkRangeFast_sound part4392 (by omega) (by omega))))))
