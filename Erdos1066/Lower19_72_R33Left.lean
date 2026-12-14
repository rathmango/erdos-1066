module

public import Erdos1066.Lower19_72_R33Walk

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
def tree (i : ℕ) : ℕ → ℕ → List DP10 → Bool
  | 0,g,P => !holes g i || fine g i P
  | d+1,g,P => (s3_gAdj.get g).all fun e => tree i d e.1 (P.map (advance (s3_rcps.get e.2)))
def cut (P : List DP10) (i g : ℕ) :=
  let s := s3_gFS.get g
  poolLeBool DP6.leBool (s3_open6 i 1 2 s.prev.hasR)
    (poolExtractRunToOpen6 true s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged P) = true
theorem treeSound {P : Path} {i : ℕ} {g : ℕ → ℕ} {d j : ℕ} {Q : List DP10}
    (h : tree i d (g j) Q = true) (hl : poolLeBool DP10.leBool Q (P.run j) = true)
    (he : ∀ k < j+d, (g k,g (k+1),P.param k) ∈ (s3_table i).edges)
    (hh : holes (g (j+d)) i = true) : cut (P.run (j+d)) i (g (j+d)) := by
  induction d generalizing j Q with
  | zero =>
    rw [Nat.add_zero] at hh ⊢
    rw [tree,hh,Bool.not_true,Bool.false_or] at h
    exact liftLower (fun e => openMono e) hl h
  | succ d ih =>
    obtain ⟨a,ha,ha'⟩ := adjOf (he j (by omega))
    rw [tree] at h
    have ht := List.all_eq_true.mp h _ ha
    change tree i d (g (j+1)) (Q.map (advance (s3_rcps.get a))) = true at ht
    rw [← ha'] at ht
    rw [show j+(d+1) = j+1+d by omega] at he hh ⊢
    exact ih ht (by rw [Path.run]; exact mapLower hl _) he hh

def second (g : ℕ) :=
  s3_gPh.get g != 2 || s3_gKc.get g != 2 || s3_gMeta.get g / 2 != 3 || g == 3815
private theorem rcheck3745 : checkRangeFast second 3745 54 = true := by decide +kernel
private theorem rcheck3799 : checkRangeFast second 3799 54 = true := by decide +kernel
private theorem rcheck3853 : checkRangeFast second 3853 54 = true := by decide +kernel
private theorem rcheck3907 : checkRangeFast second 3907 54 = true := by decide +kernel
private theorem rcheck3961 : checkRangeFast second 3961 54 = true := by decide +kernel
private theorem rcheck4015 : checkRangeFast second 4015 54 = true := by decide +kernel
private theorem rcheck4069 : checkRangeFast second 4069 54 = true := by decide +kernel
private theorem rcheck4123 : checkRangeFast second 4123 55 = true := by decide +kernel
theorem secondAll {g : ℕ} (hl : 3745 ≤ g) (hu : g < 4178) : second g = true :=
  (if h : g < 3961 then (if h : g < 3853 then (if h : g < 3799 then checkRangeFast_sound rcheck3745 (by omega) (by omega) else checkRangeFast_sound rcheck3799 (by omega) (by omega)) else (if h : g < 3907 then checkRangeFast_sound rcheck3853 (by omega) (by omega) else checkRangeFast_sound rcheck3907 (by omega) (by omega))) else (if h : g < 4069 then (if h : g < 4015 then checkRangeFast_sound rcheck3961 (by omega) (by omega) else checkRangeFast_sound rcheck4015 (by omega) (by omega)) else (if h : g < 4123 then checkRangeFast_sound rcheck4069 (by omega) (by omega) else checkRangeFast_sound rcheck4123 (by omega) (by omega))))
