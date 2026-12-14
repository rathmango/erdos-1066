module

public import Erdos1066.Lower19_72_R34CResults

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

def cols : List V10ColState := [.st0,.st1L,.st1R,.st1X,.st2,.st3]

def da (g : ℕ) : AState :=
  let m := s3_gMeta.get g
  ⟨s3_gKc.get g, s3_gFS.get g, m/2/2/4/5, m/2/2/4%5, m/2/2%4, m/2%2, m%2 == 1⟩
def db (g : ℕ) : BState :=
  let m := s3_gMeta.get g
  ⟨s3_gKc.get g, s3_gFS.get g, s3_phBOfIdx (m/3/5/3/3/2), m/3/5/3/3%2,
    m/3/5/3%3, m/3/5%3, m/3%5, m%3⟩

def la (x : AState) := s3A_step x.k x.s x.ba x.fa x.l1 x.nc x.c1
def lb (x : BState) := s3B_step x.k x.s x.ph x.dis x.lag x.prev x.l1 x.r1
def links (g : ℕ) := if g < s3_NA then la (da g) else lb (db g)
def det (l : List (ℕ × RunColParams)) : Bool :=
  l.all fun a => l.all fun b => decide (a.2 ≠ b.2 ∨ a.1 = b.1)
def test (g : ℕ) := cols.all fun c => det (links g c)

def initG (B : Bool) (c : V10ColState) :=
  if B then (initB c).g else (initA c).g

def par (s : FrozenState) (b : FrozenBranch) (c : V10ColState) (e : Bool) :=
  let p := if e then (frozenFinishBranch s b).params s (effectiveLast c) else b.params s c
  if s.prev = .st3 ∧ s.merged = true then reset p true true else p

def hop (g : ℕ) (c : V10ColState) (p : RunColParams) :=
  ((links g c).find? fun a => decide (a.2 = p)).map Prod.fst

theorem allCols (c : V10ColState) : c ∈ cols := by cases c <;> decide

def valid (g : ℕ) :=
  let a := da g
  let b := db g
  if g < s3_NA then
    a.g == g && s3_fsBound a.s && decide (a.k ≤ 4 ∧ a.ba ≤ 6 ∧ a.fa ≤ 4 ∧ a.l1 ≤ 3 ∧ a.nc ≤ 1)
  else
    b.g == g && s3_fsBound b.s && decide (b.k ≤ 4 ∧
      (b.ph = 0 ∨ b.ph = 1 ∨ b.ph = 10 ∨ b.ph = 2 ∨ b.ph = 3 ∨ b.ph = 4 ∨ b.ph = 5) ∧
      b.dis ≤ 1 ∧ b.lag ≤ 2 ∧ b.prev ≤ 2 ∧ b.l1 ≤ 4 ∧ b.r1 ≤ 2)

def certified (g : ℕ) := valid g && test g
