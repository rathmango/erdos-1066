module

public import Erdos1066.Lower19_72_R33History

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

def nearR (g : ℕ) := [4281,4283,4319,4368,4370,4415].contains g
def rgCheck (g : ℕ) :=
  (s3_gAdj.get g).all fun e =>
    (e.1 != 4371 || nearR g) &&
    (if nearR e.1 then (s3_gAdj.get e.1).all fun f =>
      f.1 != 4371 || (Edge.ids 354).all (pairOK g e.2 f.2)
     else true)
private theorem rcheck4178 : checkRangeFast rgCheck 4178 21 = true := by decide +kernel
private theorem rcheck4199 : checkRangeFast rgCheck 4199 21 = true := by decide +kernel
private theorem rcheck4220 : checkRangeFast rgCheck 4220 21 = true := by decide +kernel
private theorem rcheck4241 : checkRangeFast rgCheck 4241 22 = true := by decide +kernel
private theorem rcheck4263 : checkRangeFast rgCheck 4263 21 = true := by decide +kernel
private theorem rcheck4284 : checkRangeFast rgCheck 4284 21 = true := by decide +kernel
private theorem rcheck4305 : checkRangeFast rgCheck 4305 21 = true := by decide +kernel
private theorem rcheck4326 : checkRangeFast rgCheck 4326 22 = true := by decide +kernel
private theorem rcheck4348 : checkRangeFast rgCheck 4348 21 = true := by decide +kernel
private theorem rcheck4369 : checkRangeFast rgCheck 4369 21 = true := by decide +kernel
private theorem rcheck4390 : checkRangeFast rgCheck 4390 21 = true := by decide +kernel
private theorem rcheck4411 : checkRangeFast rgCheck 4411 22 = true := by decide +kernel
private theorem rcheck4433 : checkRangeFast rgCheck 4433 21 = true := by decide +kernel
private theorem rcheck4454 : checkRangeFast rgCheck 4454 21 = true := by decide +kernel
private theorem rcheck4475 : checkRangeFast rgCheck 4475 21 = true := by decide +kernel
private theorem rcheck4496 : checkRangeFast rgCheck 4496 22 = true := by decide +kernel
private theorem rcheck4518 : checkRangeFast rgCheck 4518 21 = true := by decide +kernel
private theorem rcheck4539 : checkRangeFast rgCheck 4539 21 = true := by decide +kernel
private theorem rcheck4560 : checkRangeFast rgCheck 4560 21 = true := by decide +kernel
private theorem rcheck4581 : checkRangeFast rgCheck 4581 22 = true := by decide +kernel
private theorem rcheck4603 : checkRangeFast rgCheck 4603 21 = true := by decide +kernel
private theorem rcheck4624 : checkRangeFast rgCheck 4624 21 = true := by decide +kernel
private theorem rcheck4645 : checkRangeFast rgCheck 4645 21 = true := by decide +kernel
private theorem rcheck4666 : checkRangeFast rgCheck 4666 22 = true := by decide +kernel
private theorem rcheck4688 : checkRangeFast rgCheck 4688 21 = true := by decide +kernel
private theorem rcheck4709 : checkRangeFast rgCheck 4709 21 = true := by decide +kernel
private theorem rcheck4730 : checkRangeFast rgCheck 4730 21 = true := by decide +kernel
private theorem rcheck4751 : checkRangeFast rgCheck 4751 22 = true := by decide +kernel
private theorem rcheck4773 : checkRangeFast rgCheck 4773 21 = true := by decide +kernel
private theorem rcheck4794 : checkRangeFast rgCheck 4794 21 = true := by decide +kernel
private theorem rcheck4815 : checkRangeFast rgCheck 4815 21 = true := by decide +kernel
private theorem rcheck4836 : checkRangeFast rgCheck 4836 22 = true := by decide +kernel
theorem rgCheckAll {g : ℕ} (hl : 4178 ≤ g) (hu : g < 4858) : rgCheck g = true :=
  (if h : g < 4518 then (if h : g < 4348 then (if h : g < 4263 then (if h : g < 4220 then (if h : g < 4199 then checkRangeFast_sound rcheck4178 (by omega) (by omega) else checkRangeFast_sound rcheck4199 (by omega) (by omega)) else (if h : g < 4241 then checkRangeFast_sound rcheck4220 (by omega) (by omega) else checkRangeFast_sound rcheck4241 (by omega) (by omega))) else (if h : g < 4305 then (if h : g < 4284 then checkRangeFast_sound rcheck4263 (by omega) (by omega) else checkRangeFast_sound rcheck4284 (by omega) (by omega)) else (if h : g < 4326 then checkRangeFast_sound rcheck4305 (by omega) (by omega) else checkRangeFast_sound rcheck4326 (by omega) (by omega)))) else (if h : g < 4433 then (if h : g < 4390 then (if h : g < 4369 then checkRangeFast_sound rcheck4348 (by omega) (by omega) else checkRangeFast_sound rcheck4369 (by omega) (by omega)) else (if h : g < 4411 then checkRangeFast_sound rcheck4390 (by omega) (by omega) else checkRangeFast_sound rcheck4411 (by omega) (by omega))) else (if h : g < 4475 then (if h : g < 4454 then checkRangeFast_sound rcheck4433 (by omega) (by omega) else checkRangeFast_sound rcheck4454 (by omega) (by omega)) else (if h : g < 4496 then checkRangeFast_sound rcheck4475 (by omega) (by omega) else checkRangeFast_sound rcheck4496 (by omega) (by omega))))) else (if h : g < 4688 then (if h : g < 4603 then (if h : g < 4560 then (if h : g < 4539 then checkRangeFast_sound rcheck4518 (by omega) (by omega) else checkRangeFast_sound rcheck4539 (by omega) (by omega)) else (if h : g < 4581 then checkRangeFast_sound rcheck4560 (by omega) (by omega) else checkRangeFast_sound rcheck4581 (by omega) (by omega))) else (if h : g < 4645 then (if h : g < 4624 then checkRangeFast_sound rcheck4603 (by omega) (by omega) else checkRangeFast_sound rcheck4624 (by omega) (by omega)) else (if h : g < 4666 then checkRangeFast_sound rcheck4645 (by omega) (by omega) else checkRangeFast_sound rcheck4666 (by omega) (by omega)))) else (if h : g < 4773 then (if h : g < 4730 then (if h : g < 4709 then checkRangeFast_sound rcheck4688 (by omega) (by omega) else checkRangeFast_sound rcheck4709 (by omega) (by omega)) else (if h : g < 4751 then checkRangeFast_sound rcheck4730 (by omega) (by omega) else checkRangeFast_sound rcheck4751 (by omega) (by omega))) else (if h : g < 4815 then (if h : g < 4794 then checkRangeFast_sound rcheck4773 (by omega) (by omega) else checkRangeFast_sound rcheck4794 (by omega) (by omega)) else (if h : g < 4836 then checkRangeFast_sound rcheck4815 (by omega) (by omega) else checkRangeFast_sound rcheck4836 (by omega) (by omega))))))
