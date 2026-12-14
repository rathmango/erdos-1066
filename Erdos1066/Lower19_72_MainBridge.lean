module

public import Erdos1066.Lower19_72_OuterStripRun

@[expose] public section

/-!
# CONDITIONAL End-to-End Closure Wiring for `19 / 72` (`MainBridge`)

Zero-`sorry`, zero-`native_decide` assembly of the existing certificate + window machinery:

* `OuterWindowRefute.selfCert_lower_19_72_of_fastCert` (fast sorted-prefix automaton certificate),
* `OuterWindowRefute.ruleDirectWitness_refutes` (chord certificate + prefix-DAG path certificate),
* `OuterWindowSteps.winInv_init` and `OuterWindowSteps.winInv_close` (window entry / right-anchor
  closure on `WinInv`).

**STATUS: CONDITIONAL.** `lower_19_72_of_certBundle_of_ruleGeomExec` proves the three `19 / 72`
statements from the pure-kernel Bool checks PLUS one explicit geometric hypothesis `hgeom`, which
is NOT discharged anywhere in this repository yet. For every minimal counterexample `(M, C)` it
asks for an `OuterAssignment` with legal edges such that every occurring forbidden rule window has

1. `RuleWindowGeom` (interval/node geometry match, `T_eff ≤ 5π/6`, `hm1_nt`) and the two anchor
   degree bounds — the interval classifier obligation (`OuterClassify`, open), and
2. `RuleExecSound` — every `edgeOK`-certified interval step preserves
   `(JuncCov, SoundJuncPool, WinInv)` — the per-family executor obligation (`OuterStripRun` /
   `OuterDefectExec`, open; only `winInv_step_triD1` and `winInv_step_M1` exist so far).

Rules are handled through `checkRulePathDirect`, i.e. only rule anchors `la, ra ∈ {0, 1}`.
This file does NOT define or prove an unconditional `lower_19_72`.
-/

namespace Erdos1066.Lower19_72.MainBridge

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.CertCheck
open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPRuleCheck hiding poolCloseS13
open Erdos1066.Lower19_72.DPEval
open Erdos1066.Lower19_72.OuterDecomp
open Erdos1066.Lower19_72.OuterChord
open Erdos1066.Lower19_72.OuterWindowBridge
open Erdos1066.Lower19_72.OuterWindowSound
open Erdos1066.Lower19_72.OuterCertRunner
open Erdos1066.Lower19_72.OuterPrefixDAG
open Erdos1066.Lower19_72.OuterCertVerifier
open Erdos1066.Lower19_72.OuterChordCert
open Erdos1066.Lower19_72.OuterChordWindow
open Erdos1066.Lower19_72.OuterChordApply
open Erdos1066.Lower19_72.OuterRunFix
open Erdos1066.Lower19_72.OuterCertFast
open Erdos1066.Lower19_72.OuterWindowRefute
open Erdos1066.Lower19_72.OuterWindowExec
open Erdos1066.Lower19_72.OuterWindowSteps

/-- **Per-Window Executor Obligation (`RuleExecSound`):** under `WindowChordFree`, every
`edgeOK`-certified interval step `t → t + 1` of the rule window starting at `r0` advances
`(JuncCov, SoundJuncPool, WinInv)`. This is exactly the `hstep` hypothesis of
`ruleDirectWitness_refutes` with `Inv := WinInv C nodeGeom r0 rule`. -/
def RuleExecSound {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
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
    (is_first = true → t = 0) →
    (is_first = false → em_in = emSeq (cycShift (numIntervals_pos C) r0 (t - 1))) →
    (t + 1 < rule.nodes.length → em_out = emSeq (cycShift (numIntervals_pos C) r0 t)) →
    (t + 1 = rule.nodes.length → em_out = 0) →
    I (cycShift (numIntervals_pos C) r0 t) = rule.nodes[t]'ht →
    JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) (poolGet pid_in).2 F →
    SoundJuncPool F (poolGet pid_in).1 →
    WinInv C nodeGeom r0 rule t F →
    ∃ F' : JuncFrontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) (poolGet pid_out).2 F' ∧
      SoundJuncPool F' (poolGet pid_out).1 ∧
      WinInv C nodeGeom r0 rule (t + 1) F'

/-- **Rule-Occurrence Refutation on `WinInv` (`ruleOccurrence_refuted`):**
Any occurrence of a rule with verified chord certificate and verified direct prefix-DAG path
certificate is contradictory, given `RuleWindowGeom`, the two anchor degree bounds, and the
executor obligation `RuleExecSound`. Entry is `winInv_init`, closure is `winInv_close`. -/
theorem ruleOccurrence_refuted {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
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
    (hexec : RuleExecSound C nodeGeom I emSeq poolGet edgeOK
      (Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd) rule) :
    False := by
  refine ruleDirectWitness_refutes C nodeGeom I emSeq rightAnc leftAnc nodeT0 poolGet edgeOK
    hocc certs pids hchord_chk hpath_chk hg.hmatch hg.hla_tri hg.hra_tri
    (fun t F => WinInv C nodeGeom
      (Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd) rule t F)
    ?_ ?_ ?_
  · dsimp only
    intro hcf
    exact winInv_init hg hcf hnodeT0 hla_deg
  · dsimp only
    intro hcf
    exact hexec hcf
  · dsimp only
    intro hcf Fk P_end tL_end hcl hcov hP hinv
    exact winInv_close hg hcf hra_deg hcl hcov hP hinv

/-- **CONDITIONAL Master Closure (`lower_19_72_of_certBundle_of_ruleGeomExec`):**
From the pure-kernel certificate bundle

* fast sorted-prefix automaton certificate (`checkBaseList`, `checkStateSorted`),
* per-rule chord certificate (`checkRuleChordCert`) and direct prefix-DAG path certificate
  (`checkRulePathDirect`, anchors `la, ra ∈ {0, 1}`),

AND the explicit, still-open geometric hypothesis `hgeom` (classifier with `RuleWindowGeom` +
anchor degree bounds + per-window executor soundness `RuleExecSound`), the three `19 / 72`
statements follow. -/
theorem lower_19_72_of_certBundle_of_ruleGeomExec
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
            RuleExecSound C nodeGeom A.I A.emSeq poolGet edgeOK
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
  exact ruleOccurrence_refuted C nodeGeom A.I A.emSeq rightAnc leftAnc nodeT0 poolGet edgeOK
    hocc (ruleCerts rid) (rulePids rid) hchord hpath hnodeT0 hg hla_deg hra_deg hexec

end Erdos1066.Lower19_72.MainBridge
