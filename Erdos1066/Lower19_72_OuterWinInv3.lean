module

public import Erdos1066.Lower19_72_OuterDispatch
public import Erdos1066.Lower19_72_OuterCrossJunc
public import Erdos1066.Lower19_72_OuterV10Exec

@[expose] public section

/-!
Shared-flank rigidity, the geometric shared-entry payload, an `em`-threaded
junction invariant, and disjoint `S3_hi` case-B budgets.

The shared-flank statements use actual boundary geometry and no additional
geometric hypotheses. The master lower-bound theorem remains conditional on
its explicit certificate, assignment, and `RuleExecSound3` inputs. Its path
induction starts with `sCur = none` and preserves the strengthened invariant.
-/

namespace Erdos1066.Lower19_72.OuterWinInv3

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
open Erdos1066.Lower19_72.DPRun (DP10 RunFrontier SoundDP10 RunColStep insOpt)
open Erdos1066.Lower19_72.DPM1
open Erdos1066.Lower19_72.DPBridge
open Erdos1066.Lower19_72.DPCorner
open Erdos1066.Lower19_72.DPRuleCheck hiding poolCloseS13
open Erdos1066.Lower19_72.DPEval
open Erdos1066.Lower19_72.OuterDecomp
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
open Erdos1066.Lower19_72.OuterCertFast
open Erdos1066.Lower19_72.OuterGeomBridge
open Erdos1066.Lower19_72.OuterWindowRefute
open Erdos1066.Lower19_72.OuterWindowExec
open Erdos1066.Lower19_72.OuterWindowSteps
open Erdos1066.Lower19_72.OuterWindowTrans
open Erdos1066.Lower19_72.OuterStripExec
open Erdos1066.Lower19_72.OuterStripRun
open Erdos1066.Lower19_72.MainBridge
open Erdos1066.Lower19_72.GeomPentagon
open Erdos1066.Lower19_72.OuterCleanRun
open Erdos1066.Lower19_72.OuterMergedT
open Erdos1066.Lower19_72.OuterV10Geom
open Erdos1066.Lower19_72.OuterV10Exact
open Erdos1066.Lower19_72.OuterPentagonCredits
open Erdos1066.Lower19_72.OuterGeomDischarge
open Erdos1066.Lower19_72.OuterTurnBridge
open Erdos1066.Lower19_72.OuterClassifyBase
open Erdos1066.Lower19_72.DPRun (DP10 State10 RunFrontier SoundDP10 RunColStep insOpt)
open Erdos1066.Lower19_72.DPPeriodicity
open Erdos1066.Lower19_72.OuterColSteps
open Erdos1066.Lower19_72.OuterIntraSep
open Erdos1066.Lower19_72.OuterDispatch
open Erdos1066.Lower19_72.OuterMidCorner
open Erdos1066.Lower19_72.OuterCleanV10
open Erdos1066.Lower19_72.OuterCrossJunc
open Classical in
open Erdos1066.Lower19_72.OuterCornerGeo
open Erdos1066.Lower19_72.DPRun
open Erdos1066.Lower19_72.OuterV10Exec
open Erdos1066.Lower19_72.OuterV10Exact
open Erdos1066.Lower19_72.OuterV10Geom
open Erdos1066.Lower19_72.OuterPentagonCredits
open Erdos1066.Lower19_72.OuterClassifyBase

/-- Exact shared-upper entry contract used by the clean-run executor. -/
def SharedEntryPayload {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (F : Frontier M) : Prop :=
  ∀ u, F.sCur = some u → v10ColState C r 1 = .st2 ∧
    u = v10LeftPoint C r 1 ∧ dist (ivQ C r 2) u ≠ 1

/-- The standard frontier carries the geometric shared-entry payload.
Both M1 frontier constructors have no standard shared-entry obligation. -/
structure WinInv3 {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (nodeGeom : Nat → GeomBlockSpec) (r0 : Fin (numIntervals C))
    (rule : RuleSpec) (em_in t : Nat) (F : JuncFrontier M) : Prop where
  h2 : WinInv2 C nodeGeom r0 rule em_in t F
  hs_shared : t < rule.nodes.length →
    match F with
    | .std Fs => SharedEntryPayload C (cycShift (numIntervals_pos C) r0 t) Fs
    | .m1 _ => True
    | .m1In _ => True

theorem sharedEntryPayload_of_none {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {F : Frontier M} (hs : F.sCur = none) :
    SharedEntryPayload C r F := by
  intro u hu
  rw [hs] at hu
  contradiction

theorem winInv3_of_std_none {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    {em t : ℕ} {F : Frontier M} (h : WinInv2 C nodeGeom r0 rule em t (.std F))
    (hs : F.sCur = none) : WinInv3 C nodeGeom r0 rule em t (.std F) :=
  ⟨h, fun _ => sharedEntryPayload_of_none hs⟩

theorem winInv3_init {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {nodeT0 : Nat → Bool}
    {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    (hnodeT0 : ∀ n, nodeT0 n = (nodeGeom n).t0)
    (hla_deg : rule.la = 1 → (unitNbs M.X (C.poly.v (C.poly.prev (deg3Idx C r0)))).card ≤ 4) :
    let n0 := rule.nodes.getD 0 0
    let init := initStartPool rule.la (nodeT0 n0)
    ∃ F0 : JuncFrontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 0)) init.2 F0 ∧
      SoundJuncPool F0 (.std init.1) ∧
      WinInv3 C nodeGeom r0 rule 0 0 F0 := by
  obtain ⟨F, hc, hp, hi⟩ := winInv2_init hg hcf hnodeT0 hla_deg
  refine ⟨F, hc, hp, hi, ?_⟩
  intro _
  cases F with
  | std Fs => exact sharedEntryPayload_of_none (hi.hs_first rfl Fs rfl)
  | m1 Fm => trivial
  | m1In Fm => trivial

theorem winInv3_close {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    (hra_deg : rule.ra = 1 →
      (unitNbs M.X (C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 rule.nodes.length))))).card ≤ 4)
    {Fk : JuncFrontier M} {P_end : JuncPool} {tL_end : Bool} {em : Nat}
    (hclose : closeJuncPoolNonNeg P_end tL_end rule.ra = true)
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 rule.nodes.length)) tL_end Fk)
    (hP : SoundJuncPool Fk P_end)
    (hinv : WinInv3 C nodeGeom r0 rule em rule.nodes.length Fk) :
    False :=
  winInv_close hg hcf hra_deg hclose hcov hP hinv.h2.hinv

theorem winInv3_finish_nonM1_std_shared {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {tL_out : Bool} (htL_eq : tL_out = (nodeGeom (rule.nodes[t]'ht)).tL)
    {F1 : Frontier M} {P_out : List DP13} {em_out : Nat}
    (hem2 : em_out ≠ 2) (hs1 : em_out ≠ 1 → F1.sCur = none)
    (hown1 : OwnedBefore C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes)
      (blockOf rule.la (t + 1)) F1.proc)
    (hFcov1 : FrontierCov C F1 (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))))
    (hq_eq : F1.qCur.isSome = tL_out)
    (hs_wit : ∀ u, F1.sCur = some u → ∃ q ∈ F1.proc, q ≠ F1.pCur ∧ dist q u = 1)
    (hpre_sub : F1.preSet ⊆ unitNbs M.X F1.pCur \ (F1.charged ∪ F1.deferred))
    (hpre_disj : Disjoint F1.preSet
      (futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1))))
    (hshared : t + 1 < rule.nodes.length →
      SharedEntryPayload C (cycShift (numIntervals_pos C) r0 (t + 1)) F1)
    (hP1 : DPRuleCheck.SoundPool13 F1 P_out) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) tL_out (.std F') ∧
      SoundJuncPool (.std F') (.std P_out) ∧
      WinInv3 C nodeGeom r0 rule em_out (t + 1) (.std F') := by
  obtain ⟨F', hs, hc, hp, hi⟩ := winInv_finish_nonM1_std_sCur
    hg hcf ht hnm1 htL_eq hown1 hFcov1 hq_eq hs_wit hpre_sub hpre_disj hP1
  have h2 : WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') := by
    refine ⟨hi, ?_, ⟨(fun h => absurd h hem2), (fun ⟨_, h⟩ => by cases h)⟩, ?_⟩
    · intro hne Fs he
      cases he
      exact hs.trans (hs1 hne)
    · intro h
      omega
  refine ⟨F', hc, hp, h2, ?_⟩
  intro ht1 u hu
  exact hshared ht1 u (hs.symm.trans hu)

theorem winInv3_finish_nonM1_std_none {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {tL_out : Bool} (htL_eq : tL_out = (nodeGeom (rule.nodes[t]'ht)).tL)
    {F1 : Frontier M} {P_out : List DP13} {em_out : Nat}
    (hem2 : em_out ≠ 2) (hs1 : F1.sCur = none)
    (hown1 : OwnedBefore C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes)
      (blockOf rule.la (t + 1)) F1.proc)
    (hFcov1 : FrontierCov C F1 (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))))
    (hq_eq : F1.qCur.isSome = tL_out)
    (hs_wit : ∀ u, F1.sCur = some u → ∃ q ∈ F1.proc, q ≠ F1.pCur ∧ dist q u = 1)
    (hpre_sub : F1.preSet ⊆ unitNbs M.X F1.pCur \ (F1.charged ∪ F1.deferred))
    (hpre_disj : Disjoint F1.preSet
      (futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1))))
    (hP1 : DPRuleCheck.SoundPool13 F1 P_out) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) tL_out (.std F') ∧
      SoundJuncPool (.std F') (.std P_out) ∧
      WinInv3 C nodeGeom r0 rule em_out (t + 1) (.std F') := by
  exact winInv3_finish_nonM1_std_shared hg hcf ht hnm1 htL_eq hem2 (fun _ => hs1)
    hown1 hFcov1 hq_eq hs_wit hpre_sub hpre_disj
    (fun _ => sharedEntryPayload_of_none hs1) hP1

theorem winInv3_finish_nonM1_m1In {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    {t : Nat} (ht : t < rule.nodes.length)
    (ht1 : t + 1 < rule.nodes.length)
    (hm1_next : (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true)
    (htL_true : (nodeGeom (rule.nodes[t]'ht)).tL = true)
    {Fmi : M1InFrontier M} {P_out : List DP13}
    (hown1 : OwnedBefore C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes)
      (blockOf rule.la (t + 1)) Fmi.proc)
    (hmcov1 : M1InCov C Fmi (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))))
    (hP1 : SoundPoolM1In Fmi P_out) :
    ∃ Fmi' : M1InFrontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In Fmi') ∧
      SoundJuncPool (.m1In Fmi') (.std P_out) ∧
      WinInv3 C nodeGeom r0 rule 2 (t + 1) (.m1In Fmi') := by
  obtain ⟨F', hc, hp, hi⟩ := winInv2_finish_nonM1_m1In ht ht1 hm1_next htL_true hown1 hmcov1 hP1
  exact ⟨F', hc, hp, hi, fun _ => trivial⟩

theorem winInv3_step_triD1 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hl1 : intLen C (cycShift (numIntervals_pos C) r0 t) = 1)
    (htri : isTriEdge M.X C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)))
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = true)
    (htL : (nodeGeom (rule.nodes[t]'ht)).tL = true)
    {F : JuncFrontier M} {P : JuncPool} {tL_in is_first : Bool} {em_in : Nat}
    (hfirst : is_first = (t == 0))
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in F)
    (hP : SoundJuncPool F P)
    (hinv : WinInv3 C nodeGeom r0 rule em_in t F) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F') ∧
      SoundJuncPool (.std F') (.std (poolStepTriD1Junc tL_in is_first em_in P)) ∧
      WinInv3 C nodeGeom r0 rule 0 (t + 1) (.std F') := by
  obtain ⟨F', hc, hp, hi⟩ := winInv2_step_triD1 hg hcf ht hl1 htri hnm1 ht0 htL hfirst hcov hP hinv.h2
  exact ⟨F', hc, hp, winInv3_of_std_none hi (hi.hs_of_ne1 (by decide) F' rfl)⟩

theorem winInv3_step_M1 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = true)
    {F : JuncFrontier M} {P : JuncPool} {tL_in is_first : Bool} {em_in : Nat}
    (hfirst : is_first = (t == 0))
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in F)
    (hP : SoundJuncPool F P)
    (hinv : WinInv3 C nodeGeom r0 rule em_in t F) :
    ∃ F' : M1OutFrontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) false (.m1 F') ∧
      SoundJuncPool (.m1 F') (.m1 (poolStepM1Junc tL_in is_first em_in P)) ∧
      WinInv3 C nodeGeom r0 rule 0 (t + 1) (.m1 F') := by
  obtain ⟨F', hc, hp, hi⟩ := winInv2_step_M1 hg hcf ht hm1 hfirst hcov hP hinv.h2
  exact ⟨F', hc, hp, ⟨hi, fun _ => trivial⟩⟩

def RuleExecSound3 {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (nodeGeom : Nat → GeomBlockSpec)
    (I emSeq : Fin (numIntervals C) → Nat)
    (poolGet : Nat → JuncPool × Bool)
    (edgeOK : Nat → Nat → Nat → Nat → Bool → Nat → Bool)
    (r0 : Fin (numIntervals C)) (rule : RuleSpec) : Prop :=
  WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) →
  ∀ (t : Nat) (ht : t < rule.nodes.length) (pid_in pid_out : Nat)
    (em_in em_out : Nat) (is_first : Bool) (F : JuncFrontier M),
    edgeOK pid_in (rule.nodes[t]'ht) em_in em_out is_first pid_out = true →
    is_first = (t == 0) →
    (t = 0 → em_in = 0) →
    (0 < t → em_in = emSeq (cycShift (numIntervals_pos C) r0 (t - 1))) →
    (t + 1 < rule.nodes.length → em_out = emSeq (cycShift (numIntervals_pos C) r0 t)) →
    (t + 1 = rule.nodes.length → em_out = 0) →
    I (cycShift (numIntervals_pos C) r0 t) = rule.nodes[t]'ht →
    JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) (poolGet pid_in).2 F →
    SoundJuncPool F (poolGet pid_in).1 →
    WinInv3 C nodeGeom r0 rule em_in t F →
    ∃ F' : JuncFrontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) (poolGet pid_out).2 F' ∧
      SoundJuncPool F' (poolGet pid_out).1 ∧
      WinInv3 C nodeGeom r0 rule em_out (t + 1) F'

/-- **Rule-Occurrence Refutation on `WinInv3` (`ruleOccurrence_refuted3`):**
the `WinInv3` / `RuleExecSound3` counterpart of `MainBridge.ruleOccurrence_refuted`. Entry is
`winInv3_init`, closure is `winInv3_close`, and the path walk threads
`emAt t = if t = 0 then 0 else rule.ems[t - 1]` through `WinInv3`. -/
theorem ruleOccurrence_refuted3 {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (nodeGeom : Nat → GeomBlockSpec)
    (I emSeq : Fin (numIntervals C) → Nat) (rightAnc leftAnc : Nat → Nat)
    (nodeT0 : Nat → Bool)
    (poolGet : Nat → JuncPool × Bool)
    (edgeOK : Nat → Nat → Nat → Nat → Bool → Nat → Bool)
    {rEnd : Fin (numIntervals C)} {rule : RuleSpec}
    (hocc : RuleOccursEndingAt (numIntervals_pos C) I emSeq rightAnc leftAnc rEnd rule)
    (certs : List PairCert) (pids : List Nat)
    (hchord_chk : checkRuleChordCert nodeGeom rule certs = true)
    (hpath_chk : checkRulePathDirect nodeT0 poolGet edgeOK rule pids = true)
    (hnodeT0 : ∀ n, nodeT0 n = (nodeGeom n).t0)
    (hg : RuleWindowGeom C nodeGeom
      (Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd) rule)
    (hla_deg : rule.la = 1 →
      (unitNbs M.X (C.poly.v (C.poly.prev (deg3Idx C
        (Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd))))).card ≤ 4)
    (hra_deg : rule.ra = 1 →
      (unitNbs M.X (C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C)
        (Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd)
        rule.nodes.length))))).card ≤ 4)
    (hexec : RuleExecSound3 C nodeGeom I emSeq poolGet edgeOK
      (Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd) rule) :
    False := by
  have hcf : WindowChordFree C
      (winBaseIdx C (Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd) rule.la)
      (winOffExt C (Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd)
        rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) :=
    fun {_ _} hij hj {_ _ _ _} hx hy hnm =>
      windowChordFree_of_ruleChordCert C nodeGeom
        (Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd)
        rule certs hocc.1 hchord_chk hg.hmatch hg.hla_tri hg.hra_tri hij hj hx hy hnm
  have hinit' := winInv3_init hg hcf hnodeT0 hla_deg
  have hstep' := hexec hcf
  have hclose' : ∀ (Fk : JuncFrontier M) (P_end : JuncPool) (tL_end : Bool) (em : Nat),
      closeJuncPoolNonNeg P_end tL_end rule.ra = true →
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C)
        (Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd)
        rule.nodes.length)) tL_end Fk →
      SoundJuncPool Fk P_end →
      WinInv3 C nodeGeom (Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd)
        rule em rule.nodes.length Fk → False :=
    fun _ _ _ _ hcl hcov hP hinv => winInv3_close hg hcf hra_deg hcl hcov hP hinv
  clear hcf hexec hg hla_deg hra_deg hchord_chk
  rcases rule with ⟨la, rnodes, rems, ra⟩
  dsimp only at hocc hpath_chk hinit' hstep' hclose'
  rcases rnodes with _ | ⟨n0, nrest⟩
  · have := hocc.1; simp at this
  · rcases pids with _ | ⟨p0, prest⟩
    · simp [checkRulePathDirect] at hpath_chk
    · simp only [checkRulePathDirect, Bool.and_eq_true, decide_eq_true_eq] at hpath_chk
      obtain ⟨⟨_hla_le, _hra_le⟩, ⟨⟨⟨hle0, htL0⟩, hpath⟩, hclose_chk⟩⟩ := hpath_chk
      obtain ⟨_h1, _he, hplen, hsteps⟩ :=
        checkPoolPathAux_sound edgeOK (n0 :: nrest) rems (p0 :: prest) 0 true hpath
      have hems_len : rems.length + 1 = (n0 :: nrest).length := by
        have := hocc.2.1; dsimp only at this; exact this
      set k := (n0 :: nrest).length
      set r0 := Nat.iterate (cycPrev (numIntervals_pos C)) (k - 1) rEnd
      let pidAt : Nat → Nat := fun t => (p0 :: prest).getD t 0
      let emAt : Nat → Nat := fun t => if t = 0 then 0 else rems.getD (t - 1) 0
      have hreach : ∀ t ≤ k, ∃ F : JuncFrontier M,
          JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) (poolGet (pidAt t)).2 F ∧
          SoundJuncPool F (poolGet (pidAt t)).1 ∧
          WinInv3 C nodeGeom r0 ⟨la, n0 :: nrest, rems, ra⟩ (emAt t) t F := by
        intro t
        induction t with
        | zero =>
          intro _
          obtain ⟨F0, hcov0, hP0, hI0⟩ := hinit'
          refine ⟨F0, ?_, ?_, hI0⟩
          · change JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 0)) (poolGet p0).2 F0
            rw [htL0]; simpa [r0, k] using hcov0
          · change SoundJuncPool F0 (poolGet p0).1
            exact SoundJuncPool.of_juncPoolLeBool hle0 (by simpa using hP0)
        | succ t' ih =>
          intro hle
          have ht' : t' < k := by omega
          obtain ⟨F, hcovF, hPF, hIF⟩ := ih (by omega)
          have hstep_t := hsteps t' ht'
          have hnode_eq : (n0 :: nrest).getD t' 0 = (n0 :: nrest)[t']'ht' := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht', Option.getD_some]
          rw [hnode_eq] at hstep_t
          have hI_t : I (cycShift (numIntervals_pos C) r0 t') = (n0 :: nrest)[t']'ht' :=
            hocc.2.2.2.2.1 t' ht'
          have hem_out_eq : (if t' + 1 < k then rems.getD t' 0 else 0) = emAt (t' + 1) := by
            change _ = if t' + 1 = 0 then 0 else rems.getD (t' + 1 - 1) 0
            simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            split_ifs with hlt
            · rfl
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
          have hfirst_eq : (decide (t' = 0) && true) = (t' == 0) := by
            cases t' <;> rfl
          have hedge : edgeOK (pidAt t') ((n0 :: nrest)[t']'ht') (emAt t') (emAt (t' + 1))
              (t' == 0) (pidAt (t' + 1)) = true := by
            rw [← hem_out_eq, ← hfirst_eq]; exact hstep_t
          have hem_in_pos : 0 < t' → emAt t' = emSeq (cycShift (numIntervals_pos C) r0 (t' - 1)) := by
            intro hpos
            have ht0 : t' ≠ 0 := by omega
            change (if t' = 0 then 0 else rems.getD (t' - 1) 0) = _
            simp only [ht0, ↓reduceIte]
            have hlt_em : t' - 1 < rems.length := by omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_em, Option.getD_some]
            exact (hocc.2.2.2.2.2 (t' - 1) hlt_em).symm
          have hem_out_lt : t' + 1 < k → emAt (t' + 1) = emSeq (cycShift (numIntervals_pos C) r0 t') := by
            intro hlt
            rw [← hem_out_eq]
            simp only [hlt, ↓reduceIte]
            have hlt_em : t' < rems.length := by omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_em, Option.getD_some]
            exact (hocc.2.2.2.2.2 t' hlt_em).symm
          have hem_out_last : t' + 1 = k → emAt (t' + 1) = 0 := by
            intro heq
            rw [← hem_out_eq]; simp [heq]
          exact hstep' t' ht' (pidAt t') (pidAt (t' + 1)) (emAt t') (emAt (t' + 1)) (t' == 0) F
            hedge rfl (fun h => by subst h; rfl) hem_in_pos hem_out_lt hem_out_last
            hI_t hcovF hPF hIF
      obtain ⟨Fk, hcovk, hPk, hIk⟩ := hreach k le_rfl
      have hlast_eq : pidAt k = (p0 :: prest).getLast (by simp) := by
        dsimp only [pidAt]
        have hlen_p : (p0 :: prest).length = k + 1 := by simpa [k] using hplen
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k < (p0 :: prest).length),
            Option.getD_some, List.getLast_eq_getElem]
        congr 1; omega
      rw [hlast_eq] at hcovk hPk
      exact hclose' Fk (poolGet ((p0 :: prest).getLast (by simp))).1
        (poolGet ((p0 :: prest).getLast (by simp))).2 (emAt k) hclose_chk hcovk hPk hIk

/-- **CONDITIONAL Master Closure on `WinInv3` (`lower_19_72_of_certBundle_of_ruleGeomExec3`):**
`MainBridge.lower_19_72_of_certBundle_of_ruleGeomExec` with the executor obligation stated on the
strengthened invariant (`RuleExecSound3`). The geometric hypothesis `hgeom` is still NOT discharged
in this repository. -/
theorem lower_19_72_of_certBundle_of_ruleGeomExec3
    (V N : ℕ) (hV : 0 < V)
    (rightAnc leftAnc startState stateNode stateLen stateHist : Nat → Nat)
    (W_node phi : Nat → ℤ)
    (ruleGet : Nat → Option RuleSpec)
    (legalOut : Nat → List BaseEdge)
    (overrides : Nat → List (Nat × Nat × Nat × Nat))
    (hR_lt : ∀ n, rightAnc n < 4)
    (hstart_lt : ∀ i, i < 1023 → startState i < V)
    (hstart_inv : ∀ i, i < 1023 →
      stateNode (startState i) = i ∧ stateLen (startState i) = 0 ∧ stateHist (startState i) = 0)
    (hbase_all : ∀ i < N,
      checkBaseList V rightAnc leftAnc stateNode stateLen stateHist W_node phi ruleGet i (legalOut i) = true)
    (hstate_all : ∀ u < V,
      stateNode u < N ∧
      checkStateSorted V rightAnc leftAnc stateNode stateLen stateHist W_node phi ruleGet
        u (overrides u) (legalOut (stateNode u)) = true)
    (nodeGeom : Nat → GeomBlockSpec) (nodeT0 : Nat → Bool)
    (poolGet : Nat → JuncPool × Bool)
    (edgeOK : Nat → Nat → Nat → Nat → Bool → Nat → Bool)
    (ruleCerts : Nat → List PairCert) (rulePids : Nat → List Nat)
    (hnodeT0 : ∀ n, nodeT0 n = (nodeGeom n).t0)
    (hrule_chk : ∀ rid rule, ruleGet rid = some rule →
      checkRuleChordCert nodeGeom rule (ruleCerts rid) = true ∧
      checkRulePathDirect nodeT0 poolGet edgeOK rule (rulePids rid) = true)
    (hgeom : ∀ (M : MinimalCounterexample19_72) (C : OuterBoundary M.X),
      ∃ (A : OuterAssignment M C),
        A.rightAnc = rightAnc ∧ A.leftAnc = leftAnc ∧ A.W_node = W_node ∧
        (∀ r : Fin (numIntervals C),
          ∃ e ∈ legalOut (A.I r),
            e.j = A.I (cycNext (numIntervals_pos C) r) ∧ e.em = A.emSeq r ∧ e.we = A.w_e r) ∧
        (∀ rid rule, ruleGet rid = some rule →
          ∀ rEnd, RuleOccursEndingAt (numIntervals_pos C) A.I A.emSeq rightAnc leftAnc rEnd rule →
            RuleWindowGeom C nodeGeom
              (Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd) rule ∧
            (rule.la = 1 →
              (unitNbs M.X (C.poly.v (C.poly.prev (deg3Idx C
                (Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd))))).card ≤ 4) ∧
            (rule.ra = 1 →
              (unitNbs M.X (C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C)
                (Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd)
                rule.nodes.length))))).card ≤ 4) ∧
            RuleExecSound3 C nodeGeom A.I A.emSeq poolGet edgeOK
              (Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd) rule)) :
    (∀ n : ℕ, (19 * n + 71) / 72 ≤ g n) ∧
    (∀ n : ℕ, 19 * n ≤ 72 * g n) ∧
    (∀ n : ℕ, (19 : ℝ) * (n : ℝ) / 72 ≤ (g n : ℝ)) := by
  apply selfCert_lower_19_72_of_fastCert V N hV rightAnc leftAnc startState stateNode stateLen
    stateHist W_node phi ruleGet legalOut overrides hR_lt hstart_lt hstart_inv hbase_all hstate_all
  intro M C
  obtain ⟨A, hrA, hlA, hWA, hlegal, hrules⟩ := hgeom M C
  refine ⟨A, hrA, hlA, hWA, hlegal, ?_⟩
  intro rid rule hget rEnd hocc
  obtain ⟨hg, hla_deg, hra_deg, hexec⟩ := hrules rid rule hget rEnd hocc
  obtain ⟨hchord, hpath⟩ := hrule_chk rid rule hget
  exact ruleOccurrence_refuted3 C nodeGeom A.I A.emSeq rightAnc leftAnc nodeT0 poolGet edgeOK
    hocc (ruleCerts rid) (rulePids rid) hchord hpath hnodeT0 hg hla_deg hra_deg hexec


/-! Disjoint budgets around the first triple-upper column. -/

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
  {r : Fin (numIntervals C)}

noncomputable def v10FirstSt3
    (hex3 : ∃ k, 1 ≤ k ∧ k + 2 ≤ intLen C r ∧ v10ColState C r k = .st3) : ℕ :=
  Nat.find hex3

theorem v10FirstSt3_spec
    (hex3 : ∃ k, 1 ≤ k ∧ k + 2 ≤ intLen C r ∧ v10ColState C r k = .st3) :
    1 ≤ v10FirstSt3 hex3 ∧ v10FirstSt3 hex3 + 2 ≤ intLen C r ∧
    v10ColState C r (v10FirstSt3 hex3) = .st3 ∧
    ∀ j, 1 ≤ j → j < v10FirstSt3 hex3 → v10ColState C r j ≠ .st3 := by
  unfold v10FirstSt3
  obtain ⟨h1, h2, h3⟩ := Nat.find_spec hex3
  refine ⟨h1, h2, h3, ?_⟩
  intro j hj hjm hst
  exact Nat.find_min hex3 hjm ⟨hj, by omega, hst⟩

theorem v10_s3_caseB_disjoint_budget (hS : CleanStrip C r) (hh3 : hReal C r ≤ 3)
    {m1 : ℕ} (hm : 1 ≤ m1) (hend : m1 + 2 ≤ intLen C r)
    (hst : v10ColState C r m1 = .st3)
    {SL SR : Finset (Fin (intLen C r - 1))} {rL rR : ℕ}
    (hdL : Disjoint SL (win C r (m1 - 1) 2))
    (hdR : Disjoint SR (win C r (m1 - 1) 2)) (hdLR : Disjoint SL SR)
    (hL : ConcCredit C r SL ((rL : ℝ) * (300 * ddeg)))
    (hR : ConcCredit C r SR ((rR : ℝ) * (300 * ddeg))) : rL + rR ≤ 1 := by
  have hd : Disjoint (SL ∪ SR) (win C r (m1 - 1) 2) :=
    Finset.disjoint_union_left.mpr ⟨hdL, hdR⟩
  have hc := concCredit_le_cleanConc ((hL.union hR hdLR).union (v10_col3_credit hS hm hend hst) hd)
  have hb : rL + rR + 2 ≤ hReal C r := by
    apply (le_hReal_iff _).mpr
    push_cast
    nlinarith
  omega

theorem v10_s3_caseB_no_second_st3 (hS : CleanStrip C r) (hh3 : hReal C r ≤ 3)
    {m1 : ℕ} (hm : 1 ≤ m1) (hend : m1 + 2 ≤ intLen C r)
    (hst : v10ColState C r m1 = .st3)
    {k : ℕ} (hk : m1 + 2 ≤ k) (hkend : k + 2 ≤ intLen C r) :
    v10ColState C r k ≠ .st3 := by
  intro hst'
  have h := concCredit_le_cleanConc ((v10_col3_credit hS hm hend hst).union
    (v10_col3_credit hS (by omega) hkend hst') (win_disjoint (by omega)))
  have hh : 4 ≤ hReal C r := (le_hReal_iff 4).mpr (by norm_num; linarith)
  omega

theorem v10_s3_caseB_no_post_two_bang (hS : CleanStrip C r) (hh3 : hReal C r ≤ 3)
    {m1 : ℕ} (hm : 1 ≤ m1) (hend : m1 + 2 ≤ intLen C r)
    (hst : v10ColState C r m1 = .st3)
    {k : ℕ} (hk : m1 + 3 ≤ k) (hkend : k + 3 ≤ intLen C r)
    (ht : MergedAt C r k) (hL : v10ColState C r k = .st2)
    (hR : v10ColState C r (k + 1) = .st2) (he : (mergedExternal C r k).card = 3) : False := by
  have h := concCredit_le_cleanConc ((v10_col3_credit hS hm hend hst).union
    (v10_two_bang_credit hS (by omega) hkend ht hL hR he) (win_disjoint (by omega)))
  have hh : 4 ≤ hReal C r := (le_hReal_iff 4).mpr (by norm_num; linarith)
  omega

theorem v10_s3_caseB_prefix_support (hS : CleanStrip C r)
    {m1 : ℕ} (hm : 3 ≤ m1) (hend : m1 + 2 ≤ intLen C r) :
    ∃ SL, ConcCredit C r SL (((v10RawState C r (m1 - 3)).total : ℝ) * (300 * ddeg)) ∧
      SL ⊆ win C r 0 (m1 - 1) := by
  obtain ⟨SL, hc, hs⟩ := (v10_raw_path_accounting hS (m1 - 3) (by omega)).totalCredit_support hS (by omega)
  exact ⟨SL, hc, fun j hj => mem_win.mpr ⟨Nat.zero_le _, by have := hs j hj; omega⟩⟩

theorem v10_s3_caseB_prefix_raw_le_one (hS : CleanStrip C r) (hh3 : hReal C r ≤ 3)
    {m1 : ℕ} (hm : 3 ≤ m1) (hend : m1 + 2 ≤ intLen C r)
    (hst : v10ColState C r m1 = .st3) :
    (v10RawState C r (m1 - 3)).total ≤ 1 ∧
    ∃ SL, ConcCredit C r SL (((v10RawState C r (m1 - 3)).total : ℝ) * (300 * ddeg)) ∧
      SL ⊆ win C r 0 (m1 - 1) := by
  obtain ⟨SL, hc, hs⟩ := v10_s3_caseB_prefix_support hS hm hend
  refine ⟨?_, SL, hc, hs⟩
  have h := v10_s3_caseB_disjoint_budget hS hh3 (by omega) hend hst
    (Finset.disjoint_of_subset_left hs (win_disjoint (by omega)))
    (SR := ∅) (by simp) (by simp) hc
    (rR := 0) (by simpa using (ConcCredit.empty (C := C) (r := r)))
  simpa using h

theorem v10_s3_caseB_disjoint_prefix_suffix_budget (hS : CleanStrip C r)
    (hh3 : hReal C r ≤ 3) {m1 : ℕ} (hm : 3 ≤ m1) (hend : m1 + 2 ≤ intLen C r)
    (hst : v10ColState C r m1 = .st3)
    {SR : Finset (Fin (intLen C r - 1))} {rR : ℕ}
    (hsR : SR ⊆ win C r (m1 + 1) (intLen C r - 1 - (m1 + 1)))
    (hR : ConcCredit C r SR ((rR : ℝ) * (300 * ddeg))) :
    (v10RawState C r (m1 - 3)).total + rR ≤ 1 := by
  obtain ⟨SL, hc, hs⟩ := v10_s3_caseB_prefix_support hS hm hend
  exact v10_s3_caseB_disjoint_budget hS hh3 (by omega) hend hst
    (Finset.disjoint_of_subset_left hs (win_disjoint (by omega)))
    (Finset.disjoint_of_subset_left hsR (win_disjoint (by omega)).symm)
    (Finset.disjoint_of_subset_left hs (Finset.disjoint_of_subset_right hsR (win_disjoint (by omega)))) hc hR


/-! Shared-flank rigidity in a frame centered at the junction apex. -/

private noncomputable def frame (p : Plane) (θ : ℝ) (v : Plane) : Plane :=
  rotBack (uVec θ) (v - p)

private lemma frame_dist (p : Plane) (θ : ℝ) (v w : Plane) :
    dist (frame p θ v) (frame p θ w) = dist v w := by
  rw [frame, frame, rotBack_dist]
  · exact dist_sub_right v w p
  · change Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1
    nlinarith [Real.sin_sq_add_cos_sq θ]

private lemma frame_self (p : Plane) (θ : ℝ) : frame p θ p = 0 := by
  ext i
  fin_cases i <;> simp [frame, rotBack, uVec]

private lemma frame_add_vec (p v : Plane) (θ a : ℝ) :
    frame p θ (v + uVec (θ + a)) = frame p θ v + uVec a := by
  ext i
  fin_cases i <;> simp [frame, rotBack, uVec, Real.cos_add, Real.sin_add]
  · linear_combination Real.cos a * Real.sin_sq_add_cos_sq θ
  · linear_combination Real.sin a * Real.sin_sq_add_cos_sq θ

private lemma frame_sub_vec (p v : Plane) (θ : ℝ) :
    frame p θ (v - uVec θ) = frame p θ v - uVec 0 := by
  ext i
  fin_cases i <;> simp [frame, rotBack, uVec]
  all_goals nlinarith [Real.sin_sq_add_cos_sq θ]

private lemma cos_near_zero {t : ℝ} (ht : |t| ≤ Real.pi / 3) : 1 / 2 ≤ Real.cos t := by
  have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg t)
    (by linarith [Real.pi_pos] : Real.pi / 3 ≤ Real.pi) ht
  simpa only [Real.cos_abs, Real.cos_pi_div_three] using h

private lemma left_center_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 2 * Real.pi / 3) :
    Real.cos (2 * Real.pi / 3 + t) ≤ -(1 / 2 : ℝ) ∧
    Real.sin (2 * Real.pi / 3 + t) ≤ Real.sqrt 3 / 2 := by
  have hcos := cos_near_zero (t := t - Real.pi / 3) (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 3 - t)
    (by linarith [Real.pi_pos] : Real.pi / 3 ≤ Real.pi / 2)
    (by linarith : Real.pi / 3 - t ≤ Real.pi / 3)
  constructor
  · rw [show 2 * Real.pi / 3 + t = (t - Real.pi / 3) + Real.pi by ring, Real.cos_add_pi]
    linarith
  · rw [show 2 * Real.pi / 3 + t = Real.pi - (Real.pi / 3 - t) by ring, Real.sin_pi_sub]
    simpa only [Real.sin_pi_div_three] using hsin

private lemma right_center_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 2 * Real.pi / 3) :
    -(1 / 2 : ℝ) ≤ Real.cos (2 * Real.pi / 3 - t) ∧
    1 ≤ (1 + Real.cos (2 * Real.pi / 3 - t)) / 2 +
      Real.sqrt 3 / 2 * Real.sin (2 * Real.pi / 3 - t) := by
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi
    (by linarith : 0 ≤ 2 * Real.pi / 3 - t)
    (by linarith [Real.pi_pos] : 2 * Real.pi / 3 ≤ Real.pi)
    (by linarith : 2 * Real.pi / 3 - t ≤ 2 * Real.pi / 3)
  have he : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  refine ⟨by simpa only [he] using hcos, ?_⟩
  have hc := cos_near_zero (t := Real.pi / 3 - t) (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hid : Real.cos (Real.pi / 3 - t) =
      Real.cos (2 * Real.pi / 3 - t) / 2 + Real.sqrt 3 / 2 * Real.sin (2 * Real.pi / 3 - t) := by
    rw [show Real.pi / 3 - t = (2 * Real.pi / 3 - t) - Real.pi / 3 by ring,
      Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
    ring
  linarith

private lemma two_disks_rigidity {a b x y z w s : ℝ}
    (hs : s ^ 2 = 3) (hs0 : 0 < s)
    (ha : a ≤ -1) (hb : b ≤ 0) (hz : 1 / 2 ≤ z) (hzw : 1 ≤ z / 2 + s / 2 * w)
    (hL : (x - a) ^ 2 + (y - b) ^ 2 = 1)
    (hR : (x - z) ^ 2 + (y - w) ^ 2 = 1)
    (hu : 1 ≤ x ^ 2 + y ^ 2) :
    a = -1 ∧ b = 0 ∧ z = 1 / 2 ∧ w = s / 2 ∧ x = -(1 / 2) ∧ y = s / 2 := by
  have hxa : x ≤ a + 1 := by nlinarith [sq_nonneg (y - b)]
  have hxz : z - 1 ≤ x := by nlinarith [sq_nonneg (y - w)]
  have hd : (x / 2 + s / 2 * y - (z / 2 + s / 2 * w)) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (s * (x - z) - (y - w)),
      sq_nonneg (x - z), sq_nonneg (y - w)]
  have hproj : 0 ≤ x / 2 + s / 2 * y := by nlinarith
  have hy : 0 ≤ y := by nlinarith
  have hprod : 0 ≤ (x - a - (x + 1)) * (x - a + (x + 1)) :=
    mul_nonneg (by linarith) (by linarith)
  have hyprod : 0 ≤ (-b) * (2 * y - b) := mul_nonneg (by linarith) (by linarith)
  have hx : x = -(1 / 2 : ℝ) := by nlinarith only [hu, hL, hprod, hyprod, hxz, hz]
  have hu1 : x ^ 2 + y ^ 2 = 1 := by nlinarith only [hu, hL, hprod, hyprod, hx]
  have hy' : y = s / 2 := by nlinarith only [hu1, hx, hs, hs0, hy]
  have hz' : z = 1 / 2 := by nlinarith only [hR, hx, hz, sq_nonneg (y - w)]
  have hw' : w = s / 2 := by rw [hx, hz', hy'] at hR; nlinarith only [hR, sq_nonneg (s / 2 - w)]
  have ha' : a = -1 := by rw [hx, hy'] at hL; nlinarith only [hL, ha, hb, hs, hs0, mul_nonneg (neg_nonneg.mpr hb) hs0.le]
  have hb' : b = 0 := by rw [hx, hy', ha'] at hL; nlinarith only [hL, hb, hs, hs0]
  exact ⟨ha', hb', hz', hw', hx, hy'⟩


set_option maxHeartbeats 800000 in
private lemma shared_frame_rigidity {p qL qR q0 u : Plane} {θ tL tR : ℝ}
    (hL0 : 0 ≤ tL) (hL1 : tL ≤ 2 * Real.pi / 3)
    (hR0 : 0 ≤ tR) (hR1 : tR ≤ 2 * Real.pi / 3)
    (hq0 : q0 = p + uVec (θ + 2 * Real.pi / 3))
    (hqL : qL = p - uVec θ + uVec (θ + (2 * Real.pi / 3 + tL)))
    (hqR : qR = p + uVec (θ + Real.pi / 3) + uVec (θ + (2 * Real.pi / 3 - tR)))
    (huL : dist u qL = 1) (huR : dist u qR = 1) (hu0 : 1 ≤ dist u q0) :
    dist qL q0 = 1 ∧ dist qR q0 = 1 ∧
      u = qL + uVec (θ + Real.pi / 3) ∧ u = qR + uVec (θ + Real.pi) := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hc120 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hs120 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hp : frame q0 θ p = -uVec (2 * Real.pi / 3) := by
    have hh := frame_add_vec q0 p θ (2 * Real.pi / 3)
    rw [← hq0, frame_self] at hh
    exact eq_neg_of_add_eq_zero_left hh.symm
  have hlf : frame q0 θ qL = -uVec (2 * Real.pi / 3) - uVec 0 + uVec (2 * Real.pi / 3 + tL) := by
    rw [hqL, frame_add_vec, frame_sub_vec, hp]
  have hrf : frame q0 θ qR = -uVec (2 * Real.pi / 3) + uVec (Real.pi / 3) + uVec (2 * Real.pi / 3 - tR) := by
    rw [hqR, frame_add_vec, frame_add_vec, hp]
  have hLsq := congrArg (fun x : ℝ => x ^ 2) huL
  have hRsq := congrArg (fun x : ℝ => x ^ 2) huR
  have husq : 1 ≤ dist u q0 ^ 2 := by nlinarith only [hu0]
  rw [← frame_dist q0 θ, plane_dist_sq] at hLsq hRsq
  rw [← frame_dist q0 θ, frame_self, plane_dist_sq] at husq
  simp only [PiLp.zero_apply, sub_zero] at husq
  norm_num only [one_pow] at hLsq hRsq
  obtain ⟨hlx, hly⟩ := left_center_bounds hL0 hL1
  obtain ⟨hrx, hry⟩ := right_center_bounds hR0 hR1
  have hl0 : (frame q0 θ qL) 0 ≤ -1 := by
    rw [hlf]; change -Real.cos (2 * Real.pi / 3) - Real.cos 0 + Real.cos (2 * Real.pi / 3 + tL) ≤ -1
    rw [hc120, Real.cos_zero]; linarith
  have hl1 : (frame q0 θ qL) 1 ≤ 0 := by
    rw [hlf]; change -Real.sin (2 * Real.pi / 3) - Real.sin 0 + Real.sin (2 * Real.pi / 3 + tL) ≤ 0
    rw [hs120, Real.sin_zero]; linarith
  have hr0 : 1 / 2 ≤ (frame q0 θ qR) 0 := by
    rw [hrf]; change 1 / 2 ≤ -Real.cos (2 * Real.pi / 3) + Real.cos (Real.pi / 3) + Real.cos (2 * Real.pi / 3 - tR)
    rw [hc120, Real.cos_pi_div_three]; linarith
  have hr1 : 1 ≤ (frame q0 θ qR) 0 / 2 + Real.sqrt 3 / 2 * (frame q0 θ qR) 1 := by
    rw [hrf]
    change 1 ≤ (-Real.cos (2 * Real.pi / 3) + Real.cos (Real.pi / 3) + Real.cos (2 * Real.pi / 3 - tR)) / 2 +
      Real.sqrt 3 / 2 * (-Real.sin (2 * Real.pi / 3) + Real.sin (Real.pi / 3) + Real.sin (2 * Real.pi / 3 - tR))
    rw [hc120, hs120, Real.cos_pi_div_three, Real.sin_pi_div_three]
    nlinarith only [hry]
  obtain ⟨ha, hb, hz, hw, hx, hy⟩ := two_disks_rigidity hs hs0 hl0 hl1 hr0 hr1 hLsq hRsq husq
  have hqLsq : dist qL q0 ^ 2 = 1 := by
    rw [← frame_dist q0 θ, frame_self, plane_dist_sq]
    simp only [PiLp.zero_apply, sub_zero, ha, hb]
    norm_num
  have hqRsq : dist qR q0 ^ 2 = 1 := by
    rw [← frame_dist q0 θ, frame_self, plane_dist_sq]
    simp only [PiLp.zero_apply, sub_zero, hz, hw]
    nlinarith only [hs]
  have hinj : Function.Injective (frame q0 θ) := by
    intro v w he
    apply dist_eq_zero.mp
    rw [← frame_dist q0 θ, he, dist_self]
  refine ⟨by nlinarith only [hqLsq, dist_nonneg (x := qL) (y := q0)],
    by nlinarith only [hqRsq, dist_nonneg (x := qR) (y := q0)], ?_, ?_⟩
  · apply hinj
    rw [frame_add_vec]
    ext i
    fin_cases i
    · change (frame q0 θ u) 0 = (frame q0 θ qL) 0 + Real.cos (Real.pi / 3)
      rw [hx, ha, Real.cos_pi_div_three]; norm_num
    · change (frame q0 θ u) 1 = (frame q0 θ qL) 1 + Real.sin (Real.pi / 3)
      rw [hy, hb, Real.sin_pi_div_three]; ring
  · apply hinj
    rw [frame_add_vec]
    ext i
    fin_cases i
    · change (frame q0 θ u) 0 = (frame q0 θ qR) 0 + Real.cos Real.pi
      rw [hx, hz, Real.cos_pi]; norm_num
    · change (frame q0 θ u) 1 = (frame q0 θ qR) 1 + Real.sin Real.pi
      rw [hy, hw, Real.sin_pi]; ring


private lemma shared_flank_geometry {n : ℕ} (hlen : intLen C r = n + 3)
    (hJ : TriJunction C r) (hRB : CleanAt C r (n + 1))
    (hLA : CleanAt C (cycNext (numIntervals_pos C) r) 0)
    {u : Plane} (huL : u ∈ apexUpper C r n)
    (huR : u ∈ apexUpper C (cycNext (numIntervals_pos C) r) 0) :
    intConc C r (n + 1) = 0 ∧ intConc C (cycNext (numIntervals_pos C) r) 0 = 0 ∧
    u = intApex C r (n + 1) + uVec (walkAngle C (deg3Idx C r) (n + 1) + Real.pi / 3) ∧
    u = intApex C (cycNext (numIntervals_pos C) r) 1 +
      uVec (walkAngle C (deg3Idx C (cycNext (numIntervals_pos C) r)) 1 + 2 * Real.pi / 3) := by
  let θ := walkAngle C (deg3Idx C r) (n + 2)
  let p := C.poly.v (intVert C r (n + 3))
  have hLA' : CleanAt C r (n + 3) := by
    have hh := (cleanAt_add_intLen C r 0).mpr hLA
    simpa only [hlen, Nat.add_zero] using hh
  obtain ⟨hqq, hqq', hqX, _, hturn, _⟩ := triJunction_frame (k := n + 2) hlen hJ
  have hq0 : intApex C r (n + 2) = p + uVec (θ + 2 * Real.pi / 3) :=
    qInt_eq_add_uVec_right (edge_uVec_eq C (deg3Idx C r) (n + 2))
  have hwa : walkAngle C (deg3Idx C r) (n + 1) = θ + intConc C r (n + 1) := by
    have hh := intConc_eq_walkAngle_sub C r (n + 1)
    dsimp only [θ]; linarith only [hh]
  have hwb : walkAngle C (deg3Idx C r) (n + 4) = θ + Real.pi / 3 - intConc C r (n + 3) := by
    have hh := intConc_eq_walkAngle_sub C r (n + 3)
    dsimp only [θ]; linarith only [hh, hturn]
  have hpL : C.poly.v (intVert C r (n + 2)) = p - uVec θ := by
    have hh := edge_uVec_eq C (deg3Idx C r) (n + 2)
    change p - C.poly.v (intVert C r (n + 2)) = uVec θ at hh
    rw [← hh]; abel
  have hpR : C.poly.v (intVert C r (n + 4)) = p + uVec (θ + Real.pi / 3) := by
    have hh := edge_uVec_eq C (deg3Idx C r) (n + 3)
    rw [hturn] at hh
    change C.poly.v (intVert C r (n + 4)) - p = uVec (θ + Real.pi / 3) at hh
    rw [← hh]; abel
  have hqL : intApex C r (n + 1) = p - uVec θ +
      uVec (θ + (2 * Real.pi / 3 + intConc C r (n + 1))) := by
    have hh : intApex C r (n + 1) = C.poly.v (intVert C r (n + 2)) +
        uVec (walkAngle C (deg3Idx C r) (n + 1) + 2 * Real.pi / 3) :=
      qInt_eq_add_uVec_right (edge_uVec_eq C (deg3Idx C r) (n + 1))
    rw [hh, hpL, hwa]
    congr 2; ring
  have hqR : intApex C r (n + 4) = p + uVec (θ + Real.pi / 3) +
      uVec (θ + (2 * Real.pi / 3 - intConc C r (n + 3))) := by
    have hh : intApex C r (n + 4) = C.poly.v (intVert C r (n + 4)) +
        uVec (walkAngle C (deg3Idx C r) (n + 4) + Real.pi / 3) :=
      qInt_eq_add_uVec_left (edge_uVec_eq C (deg3Idx C r) (n + 4))
    rw [hh, hpR, hwb]
    congr 2; ring
  have hqR' : intApex C r (n + 4) = intApex C (cycNext (numIntervals_pos C) r) 1 := by
    have hh := intApex_add_intLen C r 1
    simpa only [hlen, Nat.add_assoc] using hh
  have hq0' := hqq.trans hqq'
  have hdL : dist u (intApex C r (n + 1)) = 1 := by
    rw [dist_comm]; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp huL).1).2
  have hdR : dist u (intApex C r (n + 4)) = 1 := by
    rw [hqR', dist_comm]; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp huR).1).2
  have hne : u ≠ intApex C r (n + 2) := by
    intro he
    apply (Finset.mem_sdiff.mp huR).2
    simp [he, hq0']
  have hd0 : 1 ≤ dist u (intApex C r (n + 2)) := M.hX (apexUpper_mem_X huR) hqX hne
  obtain ⟨hdqL, hdqR, huLrep, huRrep⟩ := shared_frame_rigidity
    (cleanAt_conc_nonneg hRB) (intConc_le_two_pi_div_three C r (n + 1))
    (cleanAt_conc_nonneg hLA') (intConc_le_two_pi_div_three C r (n + 3)) hq0 hqL hqR hdL hdR hd0
  have hzL : intConc C r (n + 1) = 0 := (cleanAt_apex_chord hRB).2.2.mp hdqL
  have hzR : intConc C (cycNext (numIntervals_pos C) r) 0 = 0 := by
    apply (cleanAt_apex_chord hLA).2.2.mp
    simpa only [hqR', hq0', dist_comm] using hdqR
  have hzR' : intConc C r (n + 3) = 0 := by
    have hh := intConc_add_intLen C r 0
    simpa only [hlen, Nat.add_zero, hzR] using hh
  refine ⟨hzL, hzR, ?_, ?_⟩
  · simpa only [hwa, hzL, add_zero] using huLrep
  · have hv := Erdos1066.Lower19_72.OuterLawA.uVec_walkAngle_add_intLen C r 1 (2 * Real.pi / 3)
    rw [hlen] at hv
    have hw : walkAngle C (deg3Idx C r) (n + 3 + 1) = θ + Real.pi / 3 := by
      simpa only [hzR', sub_zero] using hwb
    rw [hw, show θ + Real.pi / 3 + 2 * Real.pi / 3 = θ + Real.pi by ring] at hv
    simpa only [hqR', hv] using huRrep

/-- A shared upper flank across a triangular junction forces both adjacent
clean concavities to vanish. -/
theorem triJunction_shared_flank_zero_conc {n : ℕ} (hlen : intLen C r = n + 3)
    (hJ : TriJunction C r) (_hRA : CleanAt C r n) (hRB : CleanAt C r (n + 1))
    (hLA : CleanAt C (cycNext (numIntervals_pos C) r) 0)
    (_hLB : CleanAt C (cycNext (numIntervals_pos C) r) 1)
    {u : Plane} (huL : u ∈ apexUpper C r n)
    (huR : u ∈ apexUpper C (cycNext (numIntervals_pos C) r) 0) :
    intConc C r (n + 1) = 0 ∧ intConc C (cycNext (numIntervals_pos C) r) 0 = 0 := by
  obtain ⟨hL, hR, _⟩ := shared_flank_geometry hlen hJ hRB hLA huL huR
  exact ⟨hL, hR⟩


/-- The shared flank is the canonical leftmost upper point of the next interval,
and cannot meet the next apex. -/
theorem triJunction_shared_flank_eq_leftPoint {n : ℕ} (hlen : intLen C r = n + 3)
    (hJ : TriJunction C r) (_hRA : CleanAt C r n) (hRB : CleanAt C r (n + 1))
    (hLA : CleanAt C (cycNext (numIntervals_pos C) r) 0)
    (hLB : CleanAt C (cycNext (numIntervals_pos C) r) 1)
    {u : Plane} (huL : u ∈ apexUpper C r n)
    (huR : u ∈ apexUpper C (cycNext (numIntervals_pos C) r) 0)
    (hS : CleanStrip C (cycNext (numIntervals_pos C) r))
    (h3 : 3 ≤ intLen C (cycNext (numIntervals_pos C) r))
    (hpos : (v10Upper C (cycNext (numIntervals_pos C) r) 1).Nonempty) :
    u = v10LeftPoint C (cycNext (numIntervals_pos C) r) 1 ∧
      dist (ivQ C (cycNext (numIntervals_pos C) r) 2) u ≠ 1 := by
  obtain ⟨_, hz, _, hu⟩ := shared_flank_geometry hlen hJ hRB hLA huL huR
  obtain ⟨A, hA⟩ := v10ChosenSpan_exists hS (by decide : 1 ≤ 1) h3 hpos
  have hb := A.bounds hS h3 huR
    (a := 2 * Real.pi / 3) ⟨by positivity, by linarith [Real.pi_pos]⟩ hu
  have he : A.aL = 2 * Real.pi / 3 := by
    have hh := A.hL_hi
    change A.aL ≤ 2 * Real.pi / 3 + intConc C (cycNext (numIntervals_pos C) r) 0 at hh
    rw [hz] at hh
    linarith only [hb.2, hh]
  refine ⟨?_, ?_⟩
  · simp only [v10LeftPoint, hA, Option.map_some, Option.getD_some]
    rw [A.hl_rep, he]
    exact hu
  · intro hadj
    let r' := cycNext (numIntervals_pos C) r
    have hq : ivQ C r' 1 = ivP C r' 2 +
        uVec (walkAngle C (deg3Idx C r') 1 + 2 * Real.pi / 3) :=
      qInt_eq_add_uVec_right (edge_uVec_eq C (deg3Idx C r') 1)
    have hmid : u + ivP C r' 2 - ivQ C r' 1 = ivQ C r' 1 := by
      change u = ivQ C r' 1 + uVec (walkAngle C (deg3Idx C r') 1 + 2 * Real.pi / 3) at hu
      rw [hu, hq]; abel
    have huq : dist u (ivQ C r' 1) = 1 := by
      rw [dist_comm]; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp huR).1).2
    have hne : u ≠ ivP C r' 2 := by
      intro heq
      exact (Finset.mem_sdiff.mp huR).2 (by simp [heq, r', ivP])
    have hchoices := Erdos1066.Lower19_72.OuterGeomDischarge.unit_common_nb_eq_or_rhombus
      huq (ivQ_dists C r' 1).2 (by simpa only [dist_comm] using hadj)
      (ivQ_dists C r' 2).1 hne
    have heq : ivQ C r' 2 = ivQ C r' 1 := by
      rcases hchoices with h | h
      · exact h
      · exact h.trans hmid
    exact (cleanAt_apex_chord hLB).1 heq.symm

/-- A state-two specialization uses the classifier's exact upper-set cardinality. -/
theorem triJunction_shared_flank_eq_leftPoint_st2 {n : ℕ} (hlen : intLen C r = n + 3)
    (hJ : TriJunction C r) (hRA : CleanAt C r n) (hRB : CleanAt C r (n + 1))
    (hLA : CleanAt C (cycNext (numIntervals_pos C) r) 0)
    (hLB : CleanAt C (cycNext (numIntervals_pos C) r) 1)
    {u : Plane} (huL : u ∈ apexUpper C r n)
    (huR : u ∈ apexUpper C (cycNext (numIntervals_pos C) r) 0)
    (hS : CleanStrip C (cycNext (numIntervals_pos C) r))
    (h3 : 3 ≤ intLen C (cycNext (numIntervals_pos C) r))
    (hst2 : v10ColState C (cycNext (numIntervals_pos C) r) 1 = .st2) :
    u = v10LeftPoint C (cycNext (numIntervals_pos C) r) 1 ∧
      dist (ivQ C (cycNext (numIntervals_pos C) r) 2) u ≠ 1 := by
  apply triJunction_shared_flank_eq_leftPoint hlen hJ hRA hRB hLA hLB huL huR hS h3
  apply Finset.card_pos.mp
  rw [(v10ColState_st2_iff 1).mp hst2]
  decide

/-- The same shared point is the canonical rightmost upper point on the left. -/
theorem triJunction_shared_flank_eq_rightPoint {n : ℕ} (hlen : intLen C r = n + 3)
    (hJ : TriJunction C r) (_hRA : CleanAt C r n) (hRB : CleanAt C r (n + 1))
    (hLA : CleanAt C (cycNext (numIntervals_pos C) r) 0)
    (_hLB : CleanAt C (cycNext (numIntervals_pos C) r) 1)
    {u : Plane} (huL : u ∈ apexUpper C r n)
    (huR : u ∈ apexUpper C (cycNext (numIntervals_pos C) r) 0)
    (hS : CleanStrip C r) (hpos : (v10Upper C r (n + 1)).Nonempty) :
    u = v10RightPoint C r (n + 1) := by
  obtain ⟨hz, _, hu, _⟩ := shared_flank_geometry hlen hJ hRB hLA huL huR
  obtain ⟨A, hA⟩ := v10ChosenSpan_exists hS (by omega : 1 ≤ n + 1) (by omega) hpos
  have hn : n + 1 - 1 = n := by omega
  have hb := A.bounds hS (by omega) (by simpa only [hn] using huL)
    (a := Real.pi / 3) ⟨by positivity, by linarith [Real.pi_pos]⟩ (by simpa only [hn] using hu)
  have he : A.aR = Real.pi / 3 := by
    have hh : Real.pi / 3 ≤ A.aR := by simpa only [hn, hz, sub_zero] using A.hR_lo
    linarith only [hb.1, hh]
  simp only [v10RightPoint, hA, Option.map_some, Option.getD_some]
  rw [A.hs_rep, he]
  simpa only [hn] using hu

/-- A realized shared flank supplies the executor payload without any geometric oracle. -/
theorem triJunction_shared_flank_payload {n : ℕ} (hlen : intLen C r = n + 3)
    (hJ : TriJunction C r) (hRA : CleanAt C r n) (hRB : CleanAt C r (n + 1))
    (hLA : CleanAt C (cycNext (numIntervals_pos C) r) 0)
    (hLB : CleanAt C (cycNext (numIntervals_pos C) r) 1)
    {u : Plane} (hu : u ∈ apexUpper C r n ∩ apexUpper C (cycNext (numIntervals_pos C) r) 0)
    (hS : CleanStrip C (cycNext (numIntervals_pos C) r))
    (h3 : 3 ≤ intLen C (cycNext (numIntervals_pos C) r))
    (hst2 : v10ColState C (cycNext (numIntervals_pos C) r) 1 = .st2)
    {F : Frontier M} (hs : F.sCur = some u) :
    SharedEntryPayload C (cycNext (numIntervals_pos C) r) F := by
  intro v hv
  have he : v = u := Option.some.inj (hv.symm.trans hs)
  subst v
  exact ⟨hst2, triJunction_shared_flank_eq_leftPoint_st2 hlen hJ hRA hRB hLA hLB
    (Finset.mem_inter.mp hu).1 (Finset.mem_inter.mp hu).2 hS h3 hst2⟩


/-- Choose the first triple-upper column and expose the disjoint prefix/suffix
budget used by case B of the clean `S3_hi` executor. -/
theorem v10_s3_caseB_split (hS : CleanStrip C r) (hh3 : hReal C r ≤ 3)
    (hex3 : ∃ k, 1 ≤ k ∧ k + 2 ≤ intLen C r ∧ v10ColState C r k = .st3) :
    ∃ m1 : ℕ, m1 = v10FirstSt3 hex3 ∧
      1 ≤ m1 ∧ m1 + 2 ≤ intLen C r ∧ v10ColState C r m1 = .st3 ∧
      (∀ j, 1 ≤ j → j < m1 → v10ColState C r j ≠ .st3) ∧
      (∀ k, m1 + 2 ≤ k → k + 2 ≤ intLen C r → v10ColState C r k ≠ .st3) ∧
      (∀ k, m1 + 3 ≤ k → k + 3 ≤ intLen C r → MergedAt C r k →
        v10ColState C r k = .st2 → v10ColState C r (k + 1) = .st2 →
        (mergedExternal C r k).card = 3 → False) ∧
      (∀ (SL SR : Finset (Fin (intLen C r - 1))) (rL rR : ℕ),
        Disjoint SL (win C r (m1 - 1) 2) → Disjoint SR (win C r (m1 - 1) 2) →
        Disjoint SL SR → ConcCredit C r SL ((rL : ℝ) * (300 * ddeg)) →
        ConcCredit C r SR ((rR : ℝ) * (300 * ddeg)) → rL + rR ≤ 1) ∧
      (3 ≤ m1 → (v10RawState C r (m1 - 3)).total ≤ 1 ∧
        ∃ SL, ConcCredit C r SL (((v10RawState C r (m1 - 3)).total : ℝ) * (300 * ddeg)) ∧
          SL ⊆ win C r 0 (m1 - 1)) ∧
      (∀ (SR : Finset (Fin (intLen C r - 1))) (rR : ℕ), 3 ≤ m1 →
        SR ⊆ win C r (m1 + 1) (intLen C r - 1 - (m1 + 1)) →
        ConcCredit C r SR ((rR : ℝ) * (300 * ddeg)) →
        (v10RawState C r (m1 - 3)).total + rR ≤ 1) := by
  obtain ⟨hm, hend, hst, hfirst⟩ := v10FirstSt3_spec hex3
  refine ⟨v10FirstSt3 hex3, rfl, hm, hend, hst, hfirst, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun _ hk he => v10_s3_caseB_no_second_st3 hS hh3 hm hend hst hk he
  · exact fun _ hk he ht hL hR hx => v10_s3_caseB_no_post_two_bang hS hh3 hm hend hst hk he ht hL hR hx
  · exact fun _ _ _ _ hdL hdR hdLR hL hR => v10_s3_caseB_disjoint_budget hS hh3 hm hend hst hdL hdR hdLR hL hR
  · exact fun h3 => v10_s3_caseB_prefix_raw_le_one hS hh3 h3 hend hst
  · exact fun _ _ h3 hs hc => v10_s3_caseB_disjoint_prefix_suffix_budget hS hh3 h3 hend hst hs hc

#print axioms sharedEntryPayload_of_none
#print axioms winInv3_of_std_none
#print axioms winInv3_init
#print axioms winInv3_close
#print axioms winInv3_finish_nonM1_std_shared
#print axioms winInv3_finish_nonM1_std_none
#print axioms winInv3_finish_nonM1_m1In
#print axioms winInv3_step_triD1
#print axioms winInv3_step_M1
#print axioms ruleOccurrence_refuted3
#print axioms lower_19_72_of_certBundle_of_ruleGeomExec3
#print axioms v10FirstSt3_spec
#print axioms v10_s3_caseB_disjoint_budget
#print axioms v10_s3_caseB_no_second_st3
#print axioms v10_s3_caseB_no_post_two_bang
#print axioms v10_s3_caseB_prefix_support
#print axioms v10_s3_caseB_prefix_raw_le_one
#print axioms v10_s3_caseB_disjoint_prefix_suffix_budget
#print axioms triJunction_shared_flank_zero_conc
#print axioms triJunction_shared_flank_eq_leftPoint
#print axioms triJunction_shared_flank_eq_leftPoint_st2
#print axioms triJunction_shared_flank_eq_rightPoint
#print axioms triJunction_shared_flank_payload
#print axioms v10_s3_caseB_split

end Erdos1066.Lower19_72.OuterWinInv3
