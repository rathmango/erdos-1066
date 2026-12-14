module

public import Erdos1066.Lower19_72_R32Sharp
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
def reset (p : RunColParams) (a b : Bool) : RunColParams :=
  {p with tKm2Ex := false, sKm2Op := a, rKm1Op := b}

def entry (p : RunColParams) :=
  DPRun.DP10.stepColEntry p.stKm1Is3 p.tKm2Ex p.tEx p.uS p.uR
    p.sKm2Op p.sKm1Op p.rKm1Op p.rKOp p.closeTNow p.te p.qExtK

theorem zeroEntry {p : RunColParams} {s : State10} (a b : Bool) (hs : Cleared s)
    (hp : p.stKm1Is3 = true) (v : ℤ) (ch : Bool × Bool × Bool) (hz : ch.2.2 = false) :
    entry (reset p a b) s v ch = entry p s v ch := by
  obtain ⟨_,ht,hc,hr,_⟩ := hs
  simp [entry,reset,DPRun.DP10.stepColEntry,ht,hc,hr,hp,hz]

theorem zeroAdvance {p : RunColParams} {d : DP10} (a b : Bool)
    (hd : ∀ s v, (s,v) ∈ d → Cleared s)
    (hp : p.stKm1Is3 = true) (hz : p.tEx = false) :
    advance (reset p a b) d = advance p d := by
  have he (s : State10) (v : ℤ) (h : Cleared s) :
      entry (reset p a b) s v (false,false,false) = entry p s v (false,false,false) ∧
      entry (reset p a b) s v (true,false,false) = entry p s v (true,false,false) ∧
      entry (reset p a b) s v (false,true,false) = entry p s v (false,true,false) :=
    ⟨zeroEntry a b h hp v _ rfl,zeroEntry a b h hp v _ rfl,zeroEntry a b h hp v _ rfl⟩
  unfold advance
  suffices stepColP (reset p a b) d = stepColP p d by rw [this]
  unfold stepColP DPRun.DP10.stepCol
  generalize ([] : DP10) = acc
  induction d generalizing acc with
  | nil => rfl
  | cons kv ds ih =>
    obtain ⟨s,v⟩ := kv
    obtain ⟨h0,h1,h2⟩ := he s v (hd s v (by simp))
    unfold entry at h0 h1 h2
    have hq : (reset p a b).tEx = false := hz
    simp only [List.foldl_cons,DPRun.DP10.colChoices,hq,hz,Bool.false_eq_true,↓reduceIte,
      List.foldl_nil] at ih h0 h1 h2 ⊢
    simp only [h0,h1,h2]
    exact ih (fun x y h => hd x y (List.mem_cons_of_mem _ h)) _

def charge (u : Option (State10 × ℤ)) :=
  u.map fun kv => (kv.1,kv.2 + W_N)
theorem apexEntry {p : RunColParams} {s : State10} (a b : Bool) (hs : Cleared s)
    (hp : p.stKm1Is3 = true) (hm : p.tKm2Ex = true) (hu : p.uS = false)
    (v : ℤ) (ch : Bool × Bool × Bool) (hz : ch.2.2 = true) :
    entry p s v ch = charge (entry (reset p a b) s v ch) := by
  obtain ⟨hx,ht,hc,hr,_⟩ := hs
  simp only [entry,reset,DPRun.DP10.stepColEntry,hx,ht,hc,hr,hp,hz,hm,hu,
    Bool.false_and,Bool.and_false,Bool.true_and,Bool.and_true,Bool.false_or,
    Bool.not_true,Bool.not_false, Bool.or_true,Bool.false_eq_true,↓reduceIte,
    charge,add_zero]
  split_ifs <;> rfl

open LocalTriple
def emptyKey : State10 := ⟨false,false,false,false,false,false,false,false,false,false⟩
def into3 := firstP .st2 .st3 merged
def again := lastP .st2 .st3 .st3 merged merged
def out2 := lastP .st2 .st3 .st2 merged merged
def againB := reset again true true
def tiny : DP10 := [(emptyKey,0)]
def live := advance into3 tiny
theorem repeatFailure :
    (emptyKey,0) ∈ live ∧ Closed3 into3 ∧ again.tEx = true ∧
    entry again emptyKey 0 (false,false,true) ≠ none ∧
    DP10.leBool (advance againB live) (advance again live) = false := by
  refine ⟨?_,⟨rfl,rfl,rfl,rfl⟩,rfl,?_,?_⟩ <;> decide +kernel
