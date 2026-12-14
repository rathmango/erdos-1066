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

def choices : List ℕ := [233,234,235,236,311,312,524,695,696,977,978,979,1008,1062,1285,1286,1348,1349,1572,1573,1574,1951,1981,2012,2611,2612,2613,2786,2787,2788,3929,4167,4325]
def guard (i : ℕ) := (edgeSpec i).all fun (_,n,_,_,_,_) =>
  !isS3Cid n || choices.contains i
private theorem edB0 : checkRangeFast (guard) 0 135 = true := by decide +kernel
private theorem edB135 : checkRangeFast (guard) 135 135 = true := by decide +kernel
private theorem edB270 : checkRangeFast (guard) 270 135 = true := by decide +kernel
private theorem edB405 : checkRangeFast (guard) 405 135 = true := by decide +kernel
private theorem edB540 : checkRangeFast (guard) 540 135 = true := by decide +kernel
private theorem edB675 : checkRangeFast (guard) 675 135 = true := by decide +kernel
private theorem edB810 : checkRangeFast (guard) 810 135 = true := by decide +kernel
private theorem edB945 : checkRangeFast (guard) 945 135 = true := by decide +kernel
private theorem edB1080 : checkRangeFast (guard) 1080 135 = true := by decide +kernel
private theorem edB1215 : checkRangeFast (guard) 1215 135 = true := by decide +kernel
private theorem edB1350 : checkRangeFast (guard) 1350 135 = true := by decide +kernel
private theorem edB1485 : checkRangeFast (guard) 1485 135 = true := by decide +kernel
private theorem edB1620 : checkRangeFast (guard) 1620 135 = true := by decide +kernel
private theorem edB1755 : checkRangeFast (guard) 1755 135 = true := by decide +kernel
private theorem edB1890 : checkRangeFast (guard) 1890 135 = true := by decide +kernel
private theorem edB2025 : checkRangeFast (guard) 2025 135 = true := by decide +kernel
private theorem edB2160 : checkRangeFast (guard) 2160 135 = true := by decide +kernel
private theorem edB2295 : checkRangeFast (guard) 2295 135 = true := by decide +kernel
private theorem edB2430 : checkRangeFast (guard) 2430 135 = true := by decide +kernel
private theorem edB2565 : checkRangeFast (guard) 2565 135 = true := by decide +kernel
private theorem edB2700 : checkRangeFast (guard) 2700 135 = true := by decide +kernel
private theorem edB2835 : checkRangeFast (guard) 2835 135 = true := by decide +kernel
private theorem edB2970 : checkRangeFast (guard) 2970 135 = true := by decide +kernel
private theorem edB3105 : checkRangeFast (guard) 3105 135 = true := by decide +kernel
private theorem edB3240 : checkRangeFast (guard) 3240 135 = true := by decide +kernel
private theorem edB3375 : checkRangeFast (guard) 3375 135 = true := by decide +kernel
private theorem edB3510 : checkRangeFast (guard) 3510 135 = true := by decide +kernel
private theorem edB3645 : checkRangeFast (guard) 3645 135 = true := by decide +kernel
private theorem edB3780 : checkRangeFast (guard) 3780 135 = true := by decide +kernel
private theorem edB3915 : checkRangeFast (guard) 3915 135 = true := by decide +kernel
private theorem edB4050 : checkRangeFast (guard) 4050 135 = true := by decide +kernel
private theorem edB4185 : checkRangeFast (guard) 4185 135 = true := by decide +kernel
private theorem edB4320 : checkRangeFast (guard) 4320 135 = true := by decide +kernel
private theorem edB4455 : checkRangeFast (guard) 4455 79 = true := by decide +kernel
theorem edgeOK (i : ℕ) (hi : i < s3_Nedges) : guard i = true := by
  change i < 4534 at hi
  exact (if h : i < 2295 then (if h : i < 1080 then (if h : i < 540 then (if h : i < 270 then (if h : i < 135 then checkRangeFast_sound edB0 (by omega) (by omega) else checkRangeFast_sound edB135 (by omega) (by omega)) else (if h : i < 405 then checkRangeFast_sound edB270 (by omega) (by omega) else checkRangeFast_sound edB405 (by omega) (by omega))) else (if h : i < 810 then (if h : i < 675 then checkRangeFast_sound edB540 (by omega) (by omega) else checkRangeFast_sound edB675 (by omega) (by omega)) else (if h : i < 945 then checkRangeFast_sound edB810 (by omega) (by omega) else checkRangeFast_sound edB945 (by omega) (by omega)))) else (if h : i < 1620 then (if h : i < 1350 then (if h : i < 1215 then checkRangeFast_sound edB1080 (by omega) (by omega) else checkRangeFast_sound edB1215 (by omega) (by omega)) else (if h : i < 1485 then checkRangeFast_sound edB1350 (by omega) (by omega) else checkRangeFast_sound edB1485 (by omega) (by omega))) else (if h : i < 1890 then (if h : i < 1755 then checkRangeFast_sound edB1620 (by omega) (by omega) else checkRangeFast_sound edB1755 (by omega) (by omega)) else (if h : i < 2025 then checkRangeFast_sound edB1890 (by omega) (by omega) else (if h : i < 2160 then checkRangeFast_sound edB2025 (by omega) (by omega) else checkRangeFast_sound edB2160 (by omega) (by omega)))))) else (if h : i < 3375 then (if h : i < 2835 then (if h : i < 2565 then (if h : i < 2430 then checkRangeFast_sound edB2295 (by omega) (by omega) else checkRangeFast_sound edB2430 (by omega) (by omega)) else (if h : i < 2700 then checkRangeFast_sound edB2565 (by omega) (by omega) else checkRangeFast_sound edB2700 (by omega) (by omega))) else (if h : i < 3105 then (if h : i < 2970 then checkRangeFast_sound edB2835 (by omega) (by omega) else checkRangeFast_sound edB2970 (by omega) (by omega)) else (if h : i < 3240 then checkRangeFast_sound edB3105 (by omega) (by omega) else checkRangeFast_sound edB3240 (by omega) (by omega)))) else (if h : i < 3915 then (if h : i < 3645 then (if h : i < 3510 then checkRangeFast_sound edB3375 (by omega) (by omega) else checkRangeFast_sound edB3510 (by omega) (by omega)) else (if h : i < 3780 then checkRangeFast_sound edB3645 (by omega) (by omega) else checkRangeFast_sound edB3780 (by omega) (by omega))) else (if h : i < 4185 then (if h : i < 4050 then checkRangeFast_sound edB3915 (by omega) (by omega) else checkRangeFast_sound edB4050 (by omega) (by omega)) else (if h : i < 4320 then checkRangeFast_sound edB4185 (by omega) (by omega) else (if h : i < 4455 then checkRangeFast_sound edB4320 (by omega) (by omega) else checkRangeFast_sound edB4455 (by omega) (by omega)))))))
theorem memChoices {i p n a b o : ℕ} {f : Bool} (hi : i < s3_Nedges)
    (he : edgeSpec i = some (p,n,a,b,f,o)) (hs : n ∈ S) : i ∈ choices := by
  have h := edgeOK i hi
  simpa only [guard,he,Option.all_some,isS hs,Bool.not_true,Bool.false_or,List.contains_iff_mem] using h
theorem fields233 : edgeSpec 233 = some (0,354,0,1,true,2359) := by decide +kernel
theorem fields234 : edgeSpec 234 = some (0,355,0,1,true,2359) := by decide +kernel
theorem fields235 : edgeSpec 235 = some (0,357,0,1,true,2266) := by decide +kernel
theorem fields236 : edgeSpec 236 = some (0,361,0,1,true,2360) := by decide +kernel
theorem fields311 : edgeSpec 311 = some (1,352,0,0,false,20) := by decide +kernel
theorem fields312 : edgeSpec 312 = some (1,354,0,0,false,327) := by decide +kernel
theorem fields524 : edgeSpec 524 = some (4,352,0,0,false,13) := by decide +kernel
theorem fields695 : edgeSpec 695 = some (7,352,0,0,false,20) := by decide +kernel
theorem fields696 : edgeSpec 696 = some (7,354,0,0,false,327) := by decide +kernel
theorem fields977 : edgeSpec 977 = some (14,353,1,0,false,582) := by decide +kernel
theorem fields978 : edgeSpec 978 = some (14,355,1,0,false,583) := by decide +kernel
theorem fields979 : edgeSpec 979 = some (14,359,1,0,false,584) := by decide +kernel
theorem fields1008 : edgeSpec 1008 = some (15,352,0,0,false,472) := by decide +kernel
theorem fields1062 : edgeSpec 1062 = some (21,352,0,0,false,472) := by decide +kernel
theorem fields1285 : edgeSpec 1285 = some (46,353,1,0,false,561) := by decide +kernel
theorem fields1286 : edgeSpec 1286 = some (46,359,1,0,false,476) := by decide +kernel
theorem fields1348 : edgeSpec 1348 = some (50,353,1,0,false,326) := by decide +kernel
theorem fields1349 : edgeSpec 1349 = some (50,359,1,0,false,51) := by decide +kernel
theorem fields1572 : edgeSpec 1572 = some (98,353,1,0,false,326) := by decide +kernel
theorem fields1573 : edgeSpec 1573 = some (98,355,1,0,false,328) := by decide +kernel
theorem fields1574 : edgeSpec 1574 = some (98,359,1,0,false,51) := by decide +kernel
theorem fields1951 : edgeSpec 1951 = some (463,359,1,0,false,476) := by decide +kernel
theorem fields1981 : edgeSpec 1981 = some (495,359,1,0,false,476) := by decide +kernel
theorem fields2012 : edgeSpec 2012 = some (509,359,1,0,false,476) := by decide +kernel
theorem fields2611 : edgeSpec 2611 = some (980,353,1,0,false,1085) := by decide +kernel
theorem fields2612 : edgeSpec 2612 = some (980,355,1,0,false,1086) := by decide +kernel
theorem fields2613 : edgeSpec 2613 = some (980,359,1,0,false,1087) := by decide +kernel
theorem fields2786 : edgeSpec 2786 = some (1114,353,1,0,false,1085) := by decide +kernel
theorem fields2787 : edgeSpec 2787 = some (1114,355,1,0,false,1086) := by decide +kernel
theorem fields2788 : edgeSpec 2788 = some (1114,359,1,0,false,1087) := by decide +kernel
theorem fields3929 : edgeSpec 3929 = some (1970,353,1,0,false,2004) := by decide +kernel
theorem fields4167 : edgeSpec 4167 = some (2144,353,1,0,false,2004) := by decide +kernel
theorem fields4325 : edgeSpec 4325 = some (2249,353,1,0,false,2004) := by decide +kernel
