module

public import Erdos1066.Lower19_72_R33Route
public import Erdos1066.Lower19_72_R33DecodeB
public import Erdos1066.Lower19_72_R33Focus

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
namespace R33
open Corner.Repair

def real (p : RunColParams) : RunColParams :=
  {p with tKm2Ex := true,sKm2Op := false,rKm1Op := false}
def tr (g h j i : ℕ) :=
  poolLeBool DP10.leBool (fast i h) ((fast i g).map (advance (real (s3_rcps.get j))))
def touched (g : ℕ) :=
  let s := s3_gFS.get g
  s.prev == .st3 && s.prevPrev.hasR
def cleanCheck (g : ℕ) :=
  if touched g then (s3_gAdj.get g).all fun e =>
    !(s3_rcps.get e.2).tEx || (List.range s3_Ninp).all (tr g e.1 e.2)
  else true
private theorem chk1788 : checkRangeFast cleanCheck 1788 24 = true := by decide +kernel
private theorem chk1812 : checkRangeFast cleanCheck 1812 10 = true := by decide +kernel
private theorem chk1822 : checkRangeFast cleanCheck 1822 62 = true := by decide +kernel
private theorem chk1884 : checkRangeFast cleanCheck 1884 1 = true := by decide +kernel
private theorem chk1885 : checkRangeFast cleanCheck 1885 3 = true := by decide +kernel
private theorem chk1888 : checkRangeFast cleanCheck 1888 1 = true := by decide +kernel
private theorem chk1889 : checkRangeFast cleanCheck 1889 5 = true := by decide +kernel
private theorem chk1894 : checkRangeFast cleanCheck 1894 1 = true := by decide +kernel
private theorem chk1895 : checkRangeFast cleanCheck 1895 8 = true := by decide +kernel
private theorem chk1903 : checkRangeFast cleanCheck 1903 7 = true := by decide +kernel
private theorem chk1910 : checkRangeFast cleanCheck 1910 122 = true := by decide +kernel
private theorem chk2032 : checkRangeFast cleanCheck 2032 47 = true := by decide +kernel
private theorem chk2079 : checkRangeFast cleanCheck 2079 3 = true := by decide +kernel
private theorem chk2082 : checkRangeFast cleanCheck 2082 1 = true := by decide +kernel
private theorem chk2083 : checkRangeFast cleanCheck 2083 5 = true := by decide +kernel
private theorem chk2088 : checkRangeFast cleanCheck 2088 1 = true := by decide +kernel
private theorem chk2089 : checkRangeFast cleanCheck 2089 1 = true := by decide +kernel
private theorem chk2090 : checkRangeFast cleanCheck 2090 2 = true := by decide +kernel
private theorem chk2092 : checkRangeFast cleanCheck 2092 3 = true := by decide +kernel
private theorem chk2095 : checkRangeFast cleanCheck 2095 1 = true := by decide +kernel
private theorem chk2096 : checkRangeFast cleanCheck 2096 15 = true := by decide +kernel
private theorem chk2111 : checkRangeFast cleanCheck 2111 1 = true := by decide +kernel
private theorem chk2112 : checkRangeFast cleanCheck 2112 42 = true := by decide +kernel
private theorem chk2154 : checkRangeFast cleanCheck 2154 123 = true := by decide +kernel
private theorem chk2277 : checkRangeFast cleanCheck 2277 122 = true := by decide +kernel
private theorem chk2399 : checkRangeFast cleanCheck 2399 122 = true := by decide +kernel
private theorem chk2521 : checkRangeFast cleanCheck 2521 122 = true := by decide +kernel
private theorem chk2643 : checkRangeFast cleanCheck 2643 123 = true := by decide +kernel
private theorem chk2766 : checkRangeFast cleanCheck 2766 122 = true := by decide +kernel
private theorem chk2888 : checkRangeFast cleanCheck 2888 98 = true := by decide +kernel
private theorem chk2986 : checkRangeFast cleanCheck 2986 3 = true := by decide +kernel
private theorem chk2989 : checkRangeFast cleanCheck 2989 1 = true := by decide +kernel
private theorem chk2990 : checkRangeFast cleanCheck 2990 5 = true := by decide +kernel
private theorem chk2995 : checkRangeFast cleanCheck 2995 1 = true := by decide +kernel
private theorem chk2996 : checkRangeFast cleanCheck 2996 1 = true := by decide +kernel
private theorem chk2997 : checkRangeFast cleanCheck 2997 1 = true := by decide +kernel
private theorem chk2998 : checkRangeFast cleanCheck 2998 1 = true := by decide +kernel
private theorem chk2999 : checkRangeFast cleanCheck 2999 1 = true := by decide +kernel
private theorem chk3000 : checkRangeFast cleanCheck 3000 3 = true := by decide +kernel
private theorem chk3003 : checkRangeFast cleanCheck 3003 1 = true := by decide +kernel
private theorem chk3004 : checkRangeFast cleanCheck 3004 5 = true := by decide +kernel
private theorem chk3009 : checkRangeFast cleanCheck 3009 1 = true := by decide +kernel
private theorem chk3010 : checkRangeFast cleanCheck 3010 4 = true := by decide +kernel
private theorem chk3014 : checkRangeFast cleanCheck 3014 1 = true := by decide +kernel
private theorem chk3015 : checkRangeFast cleanCheck 3015 1 = true := by decide +kernel
private theorem chk3016 : checkRangeFast cleanCheck 3016 1 = true := by decide +kernel
private theorem chk3017 : checkRangeFast cleanCheck 3017 1 = true := by decide +kernel
private theorem chk3018 : checkRangeFast cleanCheck 3018 15 = true := by decide +kernel
private theorem chk3033 : checkRangeFast cleanCheck 3033 1 = true := by decide +kernel
private theorem chk3034 : checkRangeFast cleanCheck 3034 15 = true := by decide +kernel
private theorem chk3049 : checkRangeFast cleanCheck 3049 1 = true := by decide +kernel
private theorem chk3050 : checkRangeFast cleanCheck 3050 8 = true := by decide +kernel
private theorem chk3058 : checkRangeFast cleanCheck 3058 74 = true := by decide +kernel
private theorem chk3132 : checkRangeFast cleanCheck 3132 123 = true := by decide +kernel
private theorem chk3255 : checkRangeFast cleanCheck 3255 122 = true := by decide +kernel
private theorem chk3377 : checkRangeFast cleanCheck 3377 123 = true := by decide +kernel
private theorem chk3500 : checkRangeFast cleanCheck 3500 122 = true := by decide +kernel
private theorem chk3622 : checkRangeFast cleanCheck 3622 123 = true := by decide +kernel

theorem cleanCheckAll {g : ℕ} (hl : s3_OFFB ≤ g) (hu : g < s3_OFFL) : cleanCheck g = true :=
  (if h : g < 2766 then (if h : g < 2277 then (if h : g < 2032 then (if h : g < 1910 then (if h : g < 1888 then (if h : g < 1822 then (if h : g < 1812 then checkRangeFast_sound chk1788 (by omega) (by omega) else checkRangeFast_sound chk1812 (by omega) (by omega)) else (if h : g < 1884 then checkRangeFast_sound chk1822 (by omega) (by omega) else (if h : g < 1885 then checkRangeFast_sound chk1884 (by omega) (by omega) else checkRangeFast_sound chk1885 (by omega) (by omega)))) else (if h : g < 1894 then (if h : g < 1889 then checkRangeFast_sound chk1888 (by omega) (by omega) else checkRangeFast_sound chk1889 (by omega) (by omega)) else (if h : g < 1895 then checkRangeFast_sound chk1894 (by omega) (by omega) else (if h : g < 1903 then checkRangeFast_sound chk1895 (by omega) (by omega) else checkRangeFast_sound chk1903 (by omega) (by omega))))) else checkRangeFast_sound chk1910 (by omega) (by omega)) else (if h : g < 2154 then (if h : g < 2090 then (if h : g < 2083 then (if h : g < 2079 then checkRangeFast_sound chk2032 (by omega) (by omega) else (if h : g < 2082 then checkRangeFast_sound chk2079 (by omega) (by omega) else checkRangeFast_sound chk2082 (by omega) (by omega))) else (if h : g < 2088 then checkRangeFast_sound chk2083 (by omega) (by omega) else (if h : g < 2089 then checkRangeFast_sound chk2088 (by omega) (by omega) else checkRangeFast_sound chk2089 (by omega) (by omega)))) else (if h : g < 2096 then (if h : g < 2092 then checkRangeFast_sound chk2090 (by omega) (by omega) else (if h : g < 2095 then checkRangeFast_sound chk2092 (by omega) (by omega) else checkRangeFast_sound chk2095 (by omega) (by omega))) else (if h : g < 2111 then checkRangeFast_sound chk2096 (by omega) (by omega) else (if h : g < 2112 then checkRangeFast_sound chk2111 (by omega) (by omega) else checkRangeFast_sound chk2112 (by omega) (by omega))))) else checkRangeFast_sound chk2154 (by omega) (by omega))) else (if h : g < 2521 then (if h : g < 2399 then checkRangeFast_sound chk2277 (by omega) (by omega) else checkRangeFast_sound chk2399 (by omega) (by omega)) else (if h : g < 2643 then checkRangeFast_sound chk2521 (by omega) (by omega) else checkRangeFast_sound chk2643 (by omega) (by omega)))) else (if h : g < 3255 then (if h : g < 3010 then (if h : g < 2888 then checkRangeFast_sound chk2766 (by omega) (by omega) else (if h : g < 2997 then (if h : g < 2990 then (if h : g < 2986 then checkRangeFast_sound chk2888 (by omega) (by omega) else (if h : g < 2989 then checkRangeFast_sound chk2986 (by omega) (by omega) else checkRangeFast_sound chk2989 (by omega) (by omega))) else (if h : g < 2995 then checkRangeFast_sound chk2990 (by omega) (by omega) else (if h : g < 2996 then checkRangeFast_sound chk2995 (by omega) (by omega) else checkRangeFast_sound chk2996 (by omega) (by omega)))) else (if h : g < 3000 then (if h : g < 2998 then checkRangeFast_sound chk2997 (by omega) (by omega) else (if h : g < 2999 then checkRangeFast_sound chk2998 (by omega) (by omega) else checkRangeFast_sound chk2999 (by omega) (by omega))) else (if h : g < 3004 then (if h : g < 3003 then checkRangeFast_sound chk3000 (by omega) (by omega) else checkRangeFast_sound chk3003 (by omega) (by omega)) else (if h : g < 3009 then checkRangeFast_sound chk3004 (by omega) (by omega) else checkRangeFast_sound chk3009 (by omega) (by omega)))))) else (if h : g < 3132 then (if h : g < 3018 then (if h : g < 3015 then (if h : g < 3014 then checkRangeFast_sound chk3010 (by omega) (by omega) else checkRangeFast_sound chk3014 (by omega) (by omega)) else (if h : g < 3016 then checkRangeFast_sound chk3015 (by omega) (by omega) else (if h : g < 3017 then checkRangeFast_sound chk3016 (by omega) (by omega) else checkRangeFast_sound chk3017 (by omega) (by omega)))) else (if h : g < 3049 then (if h : g < 3033 then checkRangeFast_sound chk3018 (by omega) (by omega) else (if h : g < 3034 then checkRangeFast_sound chk3033 (by omega) (by omega) else checkRangeFast_sound chk3034 (by omega) (by omega))) else (if h : g < 3050 then checkRangeFast_sound chk3049 (by omega) (by omega) else (if h : g < 3058 then checkRangeFast_sound chk3050 (by omega) (by omega) else checkRangeFast_sound chk3058 (by omega) (by omega))))) else checkRangeFast_sound chk3132 (by omega) (by omega))) else (if h : g < 3500 then (if h : g < 3377 then checkRangeFast_sound chk3255 (by omega) (by omega) else checkRangeFast_sound chk3377 (by omega) (by omega)) else (if h : g < 3622 then checkRangeFast_sound chk3500 (by omega) (by omega) else checkRangeFast_sound chk3622 (by omega) (by omega)))))
