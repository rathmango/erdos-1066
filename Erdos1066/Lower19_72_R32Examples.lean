module

public import Erdos1066.Lower19_72_R32Five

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
attribute [local irreducible] s3B_gidOf s3_gFS s3_gMeta


namespace LocalTriple

def merged : FrozenBranch :=
  {budget := .three, closeNow := true, addTele := 1, age := 0, busy := true, set60 := true}
def free3 : FrozenBranch :=
  {budget := .absent, addTele := 2, age := 0, busy := true, set60 := true}
def free2 : FrozenBranch :=
  {budget := .absent, addTele := 1, age := 0, busy := true}

def y : BState := after3 (initB .st2)
def z : BState := after3 y
def good1 := firstP .st2 .st3 free3
def good2 := lastP .st2 .st3 .st3 free3 merged
def bad1 := firstP .st3 .st3 merged
def bad2 := lastP .st3 .st3 .st2 merged free2

def RawPair (a c : V10ColState) (q u : FrozenBranch) : Prop :=
  let s := raw1 a .st3 q
  let f := frozenAdvance s 3 c u
  (q,frozenNormalize 3 s) ∈ frozenTransitions 3 (frozenInit a) 2 .st3 ∧
  (u,frozenNormalize 3 f) ∈ frozenTransitions 3 (frozenNormalize 3 s) 3 c ∧
  f.total = 3

theorem ending (d : DP10) (l : Bool) :
    RawPair .st2 .st3 free3 merged ∧
    BLink (initB .st2) y good1 .st3 ∧ BLink y z good2 .st3 ∧
    y.ok ∧ z.ok ∧ 1 ≤ z.k ∧ z.active ∧ s3CidIdx 352 = z.idx ∧
    z.s.merged = false ∧ good2.tEx = true ∧ Closed3 good2 ∧
    extractRunToFrontier true true true true false true l 0 (advance good2 (advance good1 d)) =
    extractRunToFrontier true true true true true true l 0 (advance good2 (advance good1 d)) := by
  have hy : y.ok := after3_ok _ (initOK _) rfl
  have hg : BGate y := ⟨Or.inr rfl,rfl⟩
  have hc : Closed3 good2 := ⟨rfl,rfl,rfl,rfl⟩
  refine ⟨?_,firstTripleEdge .st2,tripleEdge y hg true (by intro; rfl),hy,after3_ok y hy hg.2,
    by exact (by decide : 1 ≤ (2:ℕ)),Or.inr (Or.inr (Or.inl rfl)),rfl,rfl,rfl,hc,?_⟩
  · unfold RawPair; dsimp only; decide
  · exact clearVector _ _ _ _ _ _ _ (fun _ _ h _ => clearAdvance hc h)

theorem internal :
    RawPair .st3 .st2 merged free2 ∧
    BLink (initB .st3) (after3 (initB .st3)) bad1 .st3 ∧
    (after3 (initB .st3)).s.merged = false ∧ bad2.tKm2Ex = true ∧
    (∀ g : ℕ, (g,bad2) ∉ s3B_step (after3 (initB .st3)).k (after3 (initB .st3)).s
      (after3 (initB .st3)).ph (after3 (initB .st3)).dis (after3 (initB .st3)).lag
      (after3 (initB .st3)).prev (after3 (initB .st3)).l1 (after3 (initB .st3)).r1 .st2) := by
  refine ⟨?_,tripleEdge _ (initGate .st3) true (by intro; rfl),rfl,rfl,?_⟩
  · unfold RawPair; dsimp only; decide
  · intro g h
    change (g,bad2) ∈ [(_,s3_rcpOf .st3 .st3 .st2 false true false false 3 0 false),
                         (_,s3_rcpOf .st3 .st3 .st2 false false false false 0 0 false)] at h
    rcases List.mem_cons.mp h with he|h
    · exact (by decide : true ≠ false) (congrArg RunColParams.tKm2Ex (Prod.mk.inj he).2)
    · have he := List.mem_singleton.mp h
      exact (by decide : true ≠ false) (congrArg RunColParams.tKm2Ex (Prod.mk.inj he).2)

end LocalTriple
