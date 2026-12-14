module

public import Erdos1066.Lower19_72_R32Holes
public import Erdos1066.Lower19_72_R32Numerical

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
attribute [local irreducible] s3L_gidOf s3R_gidOf s3_gFS s3_gMeta s3_table s3_open6
variable {off N k a : ℕ}

def Miss5 : Family := fun C r n => Arm5 C r n ∧ ¬Good5 C r n ∧ Shape5 C r n
def MissNt : Family := fun C r n => ArmNt C r n ∧ ¬GoodNt C r n ∧ ShapeNt C r n

def CornerLeft := Covers Miss5 ∧ Covers MissNt

theorem all5 : Covers (fun C r n => Arm5 C r n ∧ ¬Shape5 C r n) := by
  intro M C I em r rule t id a b c d f X hs h
  apply good5 C I em r rule t id a b c d f X hs
  by_contra hg
  exact h.2 (focus5 (selected X hs).1.1 h.1 hg)

theorem allNt : Covers (fun C r n => ArmNt C r n ∧ ¬ShapeNt C r n) := by
  intro M C I em r rule t id a b c d f X hs h
  apply goodNt C I em r rule t id a b c d f X hs
  by_contra hg
  exact h.2 (focusNt (selected X hs).1.1 h.1 hg)

theorem labels5 : Covers (fun C r n => Arm5 C r n ∧
    ((n ≠ 353 ∧ n ≠ 354) ∨ intLen C r ≤ 6 ∨ (n = 354 ∧ intLen C r ≤ 7))) := by
  intro M C I em r rule t id a b c d f X hs h
  apply all5 C I em r rule t id a b c d f X hs
  refine ⟨h.1,fun e => ?_⟩
  have := lengths5 e
  have := h.2
  omega

theorem labelsNt : Covers (fun C r n => ArmNt C r n ∧
    ((n ≠ 353 ∧ n ≠ 354 ∧ n ≠ 357 ∧ n ≠ 361) ∨ intLen C r ≤ 6 ∨
     (n = 354 ∧ intLen C r ≤ 7) ∨ (n = 361 ∧ intLen C r ≤ 8))) := by
  intro M C I em r rule t id a b c d f X hs h
  apply allNt C I em r rule t id a b c d f X hs
  refine ⟨h.1,fun e => ?_⟩
  have := lengthsNt e
  have := h.2
  omega

theorem cornerIff : Covers Arm5 ∧ Covers ArmNt ↔ CornerLeft := by
  constructor
  · rintro ⟨h5,hn⟩
    exact ⟨fun C I em r rule t id a b c d f X hs h => h5 C I em r rule t id a b c d f X hs h.1,
      fun C I em r rule t id a b c d f X hs h => hn C I em r rule t id a b c d f X hs h.1⟩
  · rintro ⟨h5,hn⟩
    constructor <;> intro M C I em r rule t id a b c d f X hs h
    · by_cases hg : Good5 C (cycShift (numIntervals_pos C) r t) (v10DPCanon (rule.nodes[t]'X.ht))
      · exact good5 C I em r rule t id a b c d f X hs hg
      exact h5 C I em r rule t id a b c d f X hs ⟨h,hg,focus5 (selected X hs).1.1 h hg⟩
    · by_cases hg : GoodNt C (cycShift (numIntervals_pos C) r t) (v10DPCanon (rule.nodes[t]'X.ht))
      · exact goodNt C I em r rule t id a b c d f X hs hg
      exact hn C I em r rule t id a b c d f X hs ⟨h,hg,focusNt (selected X hs).1.1 h hg⟩

theorem reduced : R30.OnS ↔ R32.CleanLeft ∧ CornerLeft := by
  rw [R32.reduced,cornerIff]

theorem combined (h : R32.CleanLeft) (h5 : Covers Miss5) (hn : Covers MissNt) :
    R30.OnS ∧ G3bRoute.AllSteps ∧ G3bRoute.ExactGeom := by
  have hs : R30.OnS := reduced.mpr ⟨h,h5,hn⟩
  exact ⟨hs,R30.residual.mpr hs,R31.exactGeom hs⟩

theorem combinedChecks (h : R32.CleanChecks) (h5 : Covers Miss5) (hn : Covers MissNt) :
    R30.OnS ∧ G3bRoute.AllSteps ∧ G3bRoute.ExactGeom :=
  combined (R32.toSteps h) h5 hn
