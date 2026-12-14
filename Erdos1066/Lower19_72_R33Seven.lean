module

public import Erdos1066.Lower19_72_R33Tree
public import Erdos1066.Lower19_72_R33Witness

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
def sevenBad (i : ℕ) := [7,13,14,16].contains i

def sevenRow (i : ℕ) := tree i 4 3815 (fast i 3815) == !sevenBad i
private theorem row4 : sevenRow 4 = true := by decide +kernel
private theorem row7 : sevenRow 7 = true := by decide +kernel
private theorem row8 : sevenRow 8 = true := by decide +kernel
private theorem row9 : sevenRow 9 = true := by decide +kernel
private theorem row13 : sevenRow 13 = true := by decide +kernel
private theorem row14 : sevenRow 14 = true := by decide +kernel
private theorem row15 : sevenRow 15 = true := by decide +kernel
private theorem row16 : sevenRow 16 = true := by decide +kernel
private theorem row17 : sevenRow 17 = true := by decide +kernel
theorem sevenMask {i : ℕ} (hi : i ∈ Edge.ids 353) : tree i 4 3815 (fast i 3815) = !sevenBad i := by
  apply beq_iff_eq.mp
  change sevenRow i = true
  simp only [Edge.ids,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row4
  · exact row7
  · exact row8
  · exact row9
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
def rawSeven (p : ℕ) := path (start p 1 1 .st2) [8,18,26,14,13,10]
theorem seven :
    hop (initialL .st2) 3765 8 = true ∧ hop 3765 3815 18 = true ∧ hop 3815 3923 26 = true ∧
    hop 3923 4164 14 = true ∧ hop 4164 4148 13 = true ∧ hop 4148 4160 10 = true ∧
    edgeSpec 1285 = some (46,353,1,0,false,561) ∧ s3_edgeIid.get 1285 = 7 ∧
    edgeSpec 2611 = some (980,353,1,0,false,1085) ∧ s3_edgeIid.get 2611 = 13 ∧
    edgeSpec 2786 = some (1114,353,1,0,false,1085) ∧ s3_edgeIid.get 2786 = 14 ∧
    edgeSpec 4167 = some (2144,353,1,0,false,2004) ∧ s3_edgeIid.get 4167 = 16 ∧
    fine 4160 7 (rawSeven 46) = false ∧ fine 4160 13 (rawSeven 980) = false ∧
    fine 4160 14 (rawSeven 1114) = false ∧ fine 4160 16 (rawSeven 2144) = false := by
  repeat' apply And.intro
  all_goals decide +kernel
