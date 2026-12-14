module

public import Erdos1066.Lower19_72_R33Results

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
noncomputable section
variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
  {I em : Fin (numIntervals C) → ℕ}
  {r0 r : Fin (numIntervals C)} {rule : RuleSpec}
  {t eid pid_in pid_out em_in em_out : ℕ} {is_first : Bool}
namespace Corner
variable {off N k a : ℕ}

namespace Repair
namespace End34
def cols : List V10ColState := [.st2,.st1L,.st1R,.st1X,.st0]
def bits := [false,true]
def pick (i : ℕ) := if i==4 then 582 else if i==7 then 561 else if i==8 || i==9 then 326 else if i==13 || i==14 then 1085 else 2004
def high (n : ℕ) := if n == 357 then 2266 else 2360
def matchEdge (e : ℕ) := match edgeSpec e with
  | some (_,n,_,b,_,o) =>
    let i := s3_edgeIid.get e
    if n == 353 then b == 0 && o == pick i
    else if n == 357 || n == 361 then i == 0 && b == 1 && o == high n
    else true
  | _ => true
private theorem part0 : checkRangeFast matchEdge 0 141 = true := by decide +kernel
private theorem part141 : checkRangeFast matchEdge 141 142 = true := by decide +kernel
private theorem part283 : checkRangeFast matchEdge 283 141 = true := by decide +kernel
private theorem part424 : checkRangeFast matchEdge 424 142 = true := by decide +kernel
private theorem part566 : checkRangeFast matchEdge 566 141 = true := by decide +kernel
private theorem part707 : checkRangeFast matchEdge 707 142 = true := by decide +kernel
private theorem part849 : checkRangeFast matchEdge 849 142 = true := by decide +kernel
private theorem part991 : checkRangeFast matchEdge 991 142 = true := by decide +kernel
private theorem part1133 : checkRangeFast matchEdge 1133 141 = true := by decide +kernel
private theorem part1274 : checkRangeFast matchEdge 1274 142 = true := by decide +kernel
private theorem part1416 : checkRangeFast matchEdge 1416 142 = true := by decide +kernel
private theorem part1558 : checkRangeFast matchEdge 1558 142 = true := by decide +kernel
private theorem part1700 : checkRangeFast matchEdge 1700 141 = true := by decide +kernel
private theorem part1841 : checkRangeFast matchEdge 1841 142 = true := by decide +kernel
private theorem part1983 : checkRangeFast matchEdge 1983 142 = true := by decide +kernel
private theorem part2125 : checkRangeFast matchEdge 2125 142 = true := by decide +kernel
private theorem part2267 : checkRangeFast matchEdge 2267 141 = true := by decide +kernel
private theorem part2408 : checkRangeFast matchEdge 2408 142 = true := by decide +kernel
private theorem part2550 : checkRangeFast matchEdge 2550 141 = true := by decide +kernel
private theorem part2691 : checkRangeFast matchEdge 2691 142 = true := by decide +kernel
private theorem part2833 : checkRangeFast matchEdge 2833 141 = true := by decide +kernel
private theorem part2974 : checkRangeFast matchEdge 2974 142 = true := by decide +kernel
private theorem part3116 : checkRangeFast matchEdge 3116 142 = true := by decide +kernel
private theorem part3258 : checkRangeFast matchEdge 3258 142 = true := by decide +kernel
private theorem part3400 : checkRangeFast matchEdge 3400 141 = true := by decide +kernel
private theorem part3541 : checkRangeFast matchEdge 3541 142 = true := by decide +kernel
private theorem part3683 : checkRangeFast matchEdge 3683 142 = true := by decide +kernel
private theorem part3825 : checkRangeFast matchEdge 3825 142 = true := by decide +kernel
private theorem part3967 : checkRangeFast matchEdge 3967 141 = true := by decide +kernel
private theorem part4108 : checkRangeFast matchEdge 4108 142 = true := by decide +kernel
private theorem part4250 : checkRangeFast matchEdge 4250 142 = true := by decide +kernel
private theorem part4392 : checkRangeFast matchEdge 4392 142 = true := by decide +kernel

theorem checked34 (e : ℕ) (he : e < s3_Nedges) : matchEdge e = true :=
  (if h : e < 2267 then (if h : e < 1133 then (if h : e < 566 then (if h : e < 283 then (if h : e < 141 then checkRangeFast_sound part0 (by omega) (by omega) else checkRangeFast_sound part141 (by omega) (by omega)) else (if h : e < 424 then checkRangeFast_sound part283 (by omega) (by omega) else checkRangeFast_sound part424 (by omega) (by omega))) else (if h : e < 849 then (if h : e < 707 then checkRangeFast_sound part566 (by omega) (by omega) else checkRangeFast_sound part707 (by omega) (by omega)) else (if h : e < 991 then checkRangeFast_sound part849 (by omega) (by omega) else checkRangeFast_sound part991 (by omega) (by omega)))) else (if h : e < 1700 then (if h : e < 1416 then (if h : e < 1274 then checkRangeFast_sound part1133 (by omega) (by omega) else checkRangeFast_sound part1274 (by omega) (by omega)) else (if h : e < 1558 then checkRangeFast_sound part1416 (by omega) (by omega) else checkRangeFast_sound part1558 (by omega) (by omega))) else (if h : e < 1983 then (if h : e < 1841 then checkRangeFast_sound part1700 (by omega) (by omega) else checkRangeFast_sound part1841 (by omega) (by omega)) else (if h : e < 2125 then checkRangeFast_sound part1983 (by omega) (by omega) else checkRangeFast_sound part2125 (by omega) (by omega))))) else (if h : e < 3400 then (if h : e < 2833 then (if h : e < 2550 then (if h : e < 2408 then checkRangeFast_sound part2267 (by omega) (by omega) else checkRangeFast_sound part2408 (by omega) (by omega)) else (if h : e < 2691 then checkRangeFast_sound part2550 (by omega) (by omega) else checkRangeFast_sound part2691 (by omega) (by omega))) else (if h : e < 3116 then (if h : e < 2974 then checkRangeFast_sound part2833 (by omega) (by omega) else checkRangeFast_sound part2974 (by omega) (by omega)) else (if h : e < 3258 then checkRangeFast_sound part3116 (by omega) (by omega) else checkRangeFast_sound part3258 (by omega) (by omega)))) else (if h : e < 3967 then (if h : e < 3683 then (if h : e < 3541 then checkRangeFast_sound part3400 (by omega) (by omega) else checkRangeFast_sound part3541 (by omega) (by omega)) else (if h : e < 3825 then checkRangeFast_sound part3683 (by omega) (by omega) else checkRangeFast_sound part3825 (by omega) (by omega))) else (if h : e < 4250 then (if h : e < 4108 then checkRangeFast_sound part3967 (by omega) (by omega) else checkRangeFast_sound part4108 (by omega) (by omega)) else (if h : e < 4392 then checkRangeFast_sound part4250 (by omega) (by omega) else checkRangeFast_sound part4392 (by omega) (by omega))))))
theorem fields {e p n a b o : ℕ} {f : Bool} (he : e < s3_Nedges)
    (hz : edgeSpec e = some (p,n,a,b,f,o)) :
    (n = 353 → b = 0 ∧ o = pick (s3_edgeIid.get e)) ∧
    (n = 357 ∨ n = 361 → s3_edgeIid.get e = 0 ∧ b = 1 ∧ o = high n) := by
  have h := checked34 e he
  rw [matchEdge,hz] at h
  constructor
  · rintro rfl
    simpa using h
  · rintro (rfl|rfl) <;> simpa [and_assoc] using h
def fin (o : ℕ) (e : Bool) (long : Bool) (s : FrozenState) (P : List DP10) :=
  poolLeBool DP13.leBool (poolGetStd13 o)
    (poolExtractRunToFrontier long s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged false e 0 P)
def ex (a b c : Bool) := 4 - (if a then 1 else 0) - (if b then 1 else 0) - (if c then 1 else 0)
def nt (s : Bool) (P : List DP6) (aw al sl : Bool) := poolBridgeMidNtStepA false s al sl (ex al sl aw) P
def nt0 (o : ℕ) (s : Bool) (P : List DP6) := bits.all fun w => bits.all fun l => bits.all fun a =>
  (!a || s) == false || bits.all fun r => poolLeBool DP13.leBool (poolGetStd13 o)
    (poolBridgeMidNtToR0 w r (ex w r false) (nt s P w l a))
def ntmid (i : ℕ) (s : Bool) (P : List DP6) := bits.all fun w => bits.all fun l => bits.all fun a =>
  (a && !s) || poolLeBool DPMidNt.leBool (s3_midNt i 1 2 w) (nt s P w l a)
def five (s : Bool) (P : List DP6) (test : V10ColState → List DP10 → Bool) :=
  cols.all fun c => bits.all fun l => bits.all fun r => bits.all fun a => bits.all fun b =>
    (a && !s) || (b && !c.hasL) ||
    (test c (poolBridgeMid5ToRun s c.hasL l r a b (ex l r a - (if b then 1 else 0)) c.qExt P) &&
    (!(l && r && a && b) || test c (poolBridgeMid5ToRun s c.hasL l r a b 1 c.qExt P)))
def init (i : ℕ) (c : V10ColState) (P : List DP10) :=
  poolLeBool DP10.leBool (fast i (initialR 1 2 c)) P
def one (i : ℕ) (c : V10ColState) := fin (pick i) false false (rstate 1 c)
def trial (i : ℕ) (s : Bool) (P : List DP6) :=
  (nt0 (pick i) s P,ntmid i s P, five s P (one i),five s P (init i))
def op (g : ℕ) (P : List DP10) :=
  let s := s3_gFS.get g
  poolExtractRunToOpen6 true s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged P
def prepare (i g : ℕ) := op g (fast i g)
def cover (i g : ℕ) :=
  let s := (s3_gFS.get g).prev.hasR
  let P := prepare i g
  ntmid i s P && five s P (init i)
theorem tryGate : cover 4 4160 = true := by decide +kernel
