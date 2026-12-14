module

public import Erdos1066.Lower19_72_OuterRuleSound_DirectClean
public import Erdos1066.Lower19_72_OuterRuleSound_ExitsG
public import Erdos1066.Lower19_72_OuterRuleSound_Ch2BBridge
import all Erdos1066.Lower19_72_OuterClassify

@[expose] public section

set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

/-!
# Step 5 (family 5): `Ch2B` step soundness and the `Rm = 2, age < 2` closure

* `step_clean_ctrl`: generic clean-strip step from a control-table run (all three `em_out` exits,
  `D = 3` handled through the `G`-variant executors).
* `c2SF` / `c2St` / `c2Col` / `c2Br`: the unified cap-2 frozen trajectory (finish step included).
* `ch2B_run`: the cap-2 trajectory of a `ch2B` strip is a path in (a closed one-node extension of)
  `CertRuleCh2B.ch2B_table iid`.
* `step_ch2B`: family 5 step soundness.
* `not_ch2BRm2AgeLt2Close`: the residual single-interval `ch2B` witness is impossible.
-/

namespace Erdos1066.Lower19_72.OuterClassify
open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.GeomBook
open Erdos1066.Lower19_72.CertCheck
open Erdos1066.Lower19_72.OuterCertFast
open Erdos1066.Lower19_72.OuterCertRunner
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.OuterWindowBridge
open Erdos1066.Lower19_72.OuterWindowTrans
open Erdos1066.Lower19_72.OuterWindowExec
open Erdos1066.Lower19_72.OuterWindowSound
open Erdos1066.Lower19_72.OuterChordCert
open Erdos1066.Lower19_72.OuterChordWindow
open Erdos1066.Lower19_72.OuterNodeSpec
open Erdos1066.Lower19_72.OuterDecomp
open Erdos1066.Lower19_72.OuterInterval
open Erdos1066.Lower19_72.OuterTurnBridge
open Erdos1066.Lower19_72.OuterPentagonCredits
open Erdos1066.Lower19_72.OuterCrossJunc
open Erdos1066.Lower19_72.OuterClassifyBase
open Erdos1066.Lower19_72.OuterClassifyFine
open Erdos1066.Lower19_72.OuterV6Classes
open Erdos1066.Lower19_72.OuterGeomDischarge
open Erdos1066.Lower19_72.OuterCleanRun
open Erdos1066.Lower19_72.OuterMergedT
open Erdos1066.Lower19_72.OuterV10Geom
open Erdos1066.Lower19_72.OuterV10Exact
open Erdos1066.Lower19_72.OuterV10Traj
open Erdos1066.Lower19_72.OuterV10Exec
open Erdos1066.Lower19_72.OuterV10ExecRun
open Erdos1066.Lower19_72.OuterRunFix
open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPRun (DP10 State10)
open Erdos1066.Lower19_72.DPBridge
open Erdos1066.Lower19_72.DPCorner
open Erdos1066.Lower19_72.DPRuleCheck hiding poolCloseS13
open Erdos1066.Lower19_72.DPEval
open Erdos1066.Lower19_72.OuterM1Credits
open Erdos1066.Lower19_72.OuterLawA
open Erdos1066.Lower19_72.OuterMntiM1Geom
open Erdos1066.Lower19_72.OuterMntiPack
open Erdos1066.Lower19_72.OuterClose
open Erdos1066.Lower19_72.OuterStripGeo
open Erdos1066.Lower19_72.OuterColGeo
open Erdos1066.Lower19_72.OuterChord
open Erdos1066.Lower19_72.OuterCornerGeo
open Erdos1066.Lower19_72.OuterExactOffset
open Erdos1066.Lower19_72.OuterIntraSep
open Erdos1066.Lower19_72.OuterV10CornerCompose
open Erdos1066.Lower19_72.OuterV10Corners
open Erdos1066.Lower19_72.OuterV10ExecWin
open Erdos1066.Lower19_72.OuterV10SubExec
open Erdos1066.Lower19_72.OuterV10SubExec2
open Erdos1066.Lower19_72.OuterClassifyGeom hiding effectiveFirst effectiveLast effectiveLast_compatible effectiveLast_transition effectiveLast_branches
open Erdos1066.Lower19_72.CertRuleNat
open Erdos1066.Lower19_72.CertRuleFast
open Erdos1066.Lower19_72.CertRuleTails
open Erdos1066.Lower19_72.CertRuleClean01
open Erdos1066.Lower19_72.CertRule
open Erdos1066.Lower19_72.OuterRuleSound


section CleanCtrlStep

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
  {nodeGeom : ℕ → GeomBlockSpec} {I em : Fin (numIntervals C) → ℕ}
  {r0 : Fin (numIntervals C)} {rule : RuleSpec}
  {t eid pid_in pid_out em_in em_out : ℕ} {is_first : Bool}

/-- Generic clean-strip step: a control-table run of the frozen trajectory with dominated
initial pools and dominating exit extraction gives the per-edge V2 step goal. -/
theorem step_clean_ctrl
    (X : StepCtx C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
    {r : Fin (numIntervals C)} (hr : r = cycShift (numIntervals_pos C) r0 t)
    (hS : CleanStrip C r) (hD3 : 3 ≤ intLen C r)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hcid0 : v10DPCanon (rule.nodes[t]'X.ht) ≠ 0)
    (hlf : em_in = 1 → LFreeAt C r ∧ v10ColState C r 1 = .st2)
    {cap : ℕ} (T : FixPoolTable) (hTok : T.closedOK = true) (ctrl : ℕ → ℕ)
    (hstep : ∀ k < intLen C r - 4, (ctrl k, ctrl (k + 1),
      (v10RawBranch C r k).params (v10EffectiveRawState C r k) (v10ColState C r (k + 2))) ∈ T.edges)
    (hfin : 4 ≤ intLen C r → (ctrl (intLen C r - 4), ctrl (intLen C r - 4 + 1),
      (frozenFinishBranch (v10EffectiveState C r cap (intLen C r - 4))
        (v10RawBranch C r (intLen C r - 4))).params (v10EffectiveState C r cap (intLen C r - 4))
        (effectiveLast (v10ColState C r (intLen C r - 4 + 2)))) ∈ T.edges)
    {A : List DP13} (hpo : poolGet pid_out = (.std A, true))
    (hinit_std : ∀ P13 : List DP13, (poolGet pid_in).1 = .std P13 →
      (intLen C r = 3 → ∃ G0 : List DP10,
        poolLeBool DP10.leBool G0 (poolInitRunFromFrontier (poolGet pid_in).2 (poolGet pid_in).2
          (effectiveLast (effectiveFirst (v10ColState C r 1))).hasL
          (effectiveLast (effectiveFirst (v10ColState C r 1))).qExt
          (poolPrepNonM1 (poolGet pid_in).2 true (t == 0) em_in P13)) = true ∧
        (em_out = 0 → poolLeBool DP13.leBool A (poolExtractRunToFrontier false false
          (effectiveLast (effectiveFirst (v10ColState C r 1))).hasR
          (effectiveLast (effectiveFirst (v10ColState C r 1))).hasL false
          (effectiveLast (effectiveFirst (v10ColState C r 1))).is3 false 0 G0) = true) ∧
        (em_out = 1 → poolLeBool DP13.leBool A (poolExtractRunToFrontier false false
          (effectiveLast (effectiveFirst (v10ColState C r 1))).hasR
          (effectiveLast (effectiveFirst (v10ColState C r 1))).hasL false
          (effectiveLast (effectiveFirst (v10ColState C r 1))).is3 true 0 G0) = true) ∧
        (em_out = 2 → poolLeBool DP13.leBool A (poolExtractRunToM1In false false
          (effectiveLast (effectiveFirst (v10ColState C r 1))).hasR
          (effectiveLast (effectiveFirst (v10ColState C r 1))).hasL false
          (effectiveLast (effectiveFirst (v10ColState C r 1))).is3 G0) = true)) ∧
      (4 ≤ intLen C r → poolLeBool DP10.leBool (T.poolAt (ctrl 0))
        (poolInitRunFromFrontier (poolGet pid_in).2 (poolGet pid_in).2
          (effectiveFirst (v10ColState C r 1)).hasL (effectiveFirst (v10ColState C r 1)).qExt
          (poolPrepNonM1 (poolGet pid_in).2 true (t == 0) em_in P13)) = true))
    (hinit_m1 : ∀ P14 : List DPM1.DP14, (poolGet pid_in).1 = .m1 P14 →
      (intLen C r = 3 → ∃ G0 : List DP10,
        poolLeBool DP10.leBool G0 (poolInitRunFromM1 (decide (em_in = 2))
          (effectiveLast (effectiveFirst (v10ColState C r 1))).hasL
          (decide (v10ColState C r 1 = .st2))
          (effectiveLast (effectiveFirst (v10ColState C r 1))).qExt
          (if v10ColState C r 1 = .st2 then 1 else 2) P14) = true ∧
        (em_out = 0 → poolLeBool DP13.leBool A (poolExtractRunToFrontier false false
          (effectiveLast (effectiveFirst (v10ColState C r 1))).hasR
          (effectiveLast (effectiveFirst (v10ColState C r 1))).hasL false
          (effectiveLast (effectiveFirst (v10ColState C r 1))).is3 false 0 G0) = true) ∧
        (em_out = 1 → poolLeBool DP13.leBool A (poolExtractRunToFrontier false false
          (effectiveLast (effectiveFirst (v10ColState C r 1))).hasR
          (effectiveLast (effectiveFirst (v10ColState C r 1))).hasL false
          (effectiveLast (effectiveFirst (v10ColState C r 1))).is3 true 0 G0) = true) ∧
        (em_out = 2 → poolLeBool DP13.leBool A (poolExtractRunToM1In false false
          (effectiveLast (effectiveFirst (v10ColState C r 1))).hasR
          (effectiveLast (effectiveFirst (v10ColState C r 1))).hasL false
          (effectiveLast (effectiveFirst (v10ColState C r 1))).is3 G0) = true)) ∧
      (4 ≤ intLen C r → poolLeBool DP10.leBool (T.poolAt (ctrl 0))
        (poolInitRunFromM1 (decide (em_in = 2))
          (effectiveFirst (v10ColState C r 1)).hasL (decide (v10ColState C r 1 = .st2))
          (effectiveFirst (v10ColState C r 1)).qExt
          (if v10ColState C r 1 = .st2 then 1 else 2) P14) = true))
    (hexit : 4 ≤ intLen C r →
      let fS := frozenNormalize cap (frozenAdvance (v10EffectiveState C r cap (intLen C r - 4))
        (intLen C r - 4 + 2) (effectiveLast (v10ColState C r (intLen C r - 4 + 2)))
        (frozenFinishBranch (v10EffectiveState C r cap (intLen C r - 4))
          (v10RawBranch C r (intLen C r - 4))))
      (em_out = 0 → poolLeBool DP13.leBool A (poolExtractRunToFrontier true fS.prevPrev.hasR
        fS.prev.hasR fS.prev.hasL fS.merged fS.prev.is3 false 0
        (T.poolAt (ctrl (intLen C r - 4 + 1)))) = true) ∧
      (em_out = 1 → poolLeBool DP13.leBool A (poolExtractRunToFrontier true fS.prevPrev.hasR
        fS.prev.hasR fS.prev.hasL fS.merged fS.prev.is3 true 0
        (T.poolAt (ctrl (intLen C r - 4 + 1)))) = true) ∧
      (em_out = 2 → poolLeBool DP13.leBool A (poolExtractRunToM1In true fS.prevPrev.hasR
        fS.prev.hasR fS.prev.hasL fS.merged fS.prev.is3
        (T.poolAt (ctrl (intLen C r - 4 + 1)))) = true)) :
    StepGoal C nodeGeom r0 rule t pid_in pid_out em_in em_out := by
  subst hr
  intro F hcov hP hinv
  have htri0 : isTriEdge M.X C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) := by
    have := hS.htri 0 (by omega); rwa [intVert_zero] at this
  have hnm1 : (nodeGeom (rule.nodes[t]'X.ht)).isM1 = false := by
    by_contra h
    exact (X.hg.hm1_nt t X.ht (by simpa using h)).2.2 htri0
  have hhasT := X.hasT_of hcid0 hnm1
  have hnmE : ¬ IsM1Edge C (cycShift (numIntervals_pos C) r0 t) := fun h => by
    have := h.1; omega
  have hpo1 : (poolGet pid_out).1 = .std A := by rw [hpo]
  have hpo2 : (poolGet pid_out).2 = true := by rw [hpo]
  have hnot_m1In := X.not_m1In hnm1 hinv
  have hlfree : em_in = 1 → 0 < t →
      LFreeAt C (cycShift (numIntervals_pos C) r0 t) ∧
      v10ColState C (cycShift (numIntervals_pos C) r0 t) 1 = .st2 := fun h1 _ => hlf h1
  have hreal := hReal_le_three_of_lt_1200 hS (by omega) hT
  have hsel_info : ∀ Fm P14, F = JuncFrontier.m1 Fm → (poolGet pid_in).1 = JuncPool.m1 P14 →
      decide (em_in = 2) = true →
      em_in = 2 ∧ (CertRule.poolGet pid_in).1 = .m1 P14 ∧
      IsM1Edge C (cycShift (numIntervals_pos C) r0 (t - 1)) ∧
      OuterM1Credits.m1Delta C (cycShift (numIntervals_pos C) r0 (t - 1)) ≤ Real.pi / 3 ∧
      ∃ sOpt : Option Plane,
        (∀ s, sOpt = some s → s ∈ v10Upper C (cycShift (numIntervals_pos C) r0 t) 1) ∧
        (cornerUpperR_gen C (cycShift (numIntervals_pos C) r0 (t - 1)) \
          (match sOpt with | none => ∅ | some s => {s})).card ≤ 1 := by
    intro Fm P14 _ hJp hsel
    have he2 : em_in = 2 := of_decide_eq_true hsel
    obtain ⟨_, hm, hd, sOpt, hs1, hs2⟩ := X.em2_in he2 hnmE
    refine ⟨he2, hJp, hm, hd, sOpt, fun s hs => ?_, hs2⟩
    rw [v10Upper_succ]; exact (Finset.mem_inter.mp (hs1 s hs)).1
  have hem_le := X.em_out_le
  obtain rfl | rfl | rfl : em_out = 0 ∨ em_out = 1 ∨ em_out = 2 := by omega
  · -- `em_out = 0`
    obtain ⟨F', h1, h2, h3⟩ := clean_v10_exec_ctrl_std_v2G X.hg X.hcf X.ht hnm1 hhasT hcov hP hinv
      hnot_m1In hlfree hS hD3 hreal (cap := cap) (decide (em_in = 2))
      (fun Fm P14 hF hJp hsel => hsel_info Fm P14 hF hJp hsel)
      T hTok ctrl hstep hfin A
      (em_out := 0) (pid_out := pid_out) (by decide) false (fun _ => rfl)
      (fun h => absurd h (by decide))
      (fun Fs P13 _ hJp => ⟨fun h3 => by
          obtain ⟨G0, hG, hE⟩ := (hinit_std P13 hJp).1 h3
          exact ⟨G0, hG, hE.1 rfl⟩, (hinit_std P13 hJp).2⟩)
      (fun Fm P14 _ hJp => ⟨fun h3 => by
          obtain ⟨G0, hG, hE⟩ := (hinit_m1 P14 hJp).1 h3
          exact ⟨G0, hG, hE.1 rfl⟩, (hinit_m1 P14 hJp).2⟩)
      (fun h4 => (hexit h4).1 rfl)
    exact ⟨.std F', by rw [hpo2]; exact h1, by rw [hpo1]; exact h2, h3⟩
  · -- `em_out = 1`
    have hj := X.em1_out rfl
    obtain ⟨F', h1, h2, h3⟩ := clean_v10_exec_ctrl_std_v2G X.hg X.hcf X.ht hnm1 hhasT hcov hP hinv
      hnot_m1In hlfree hS hD3 hreal (cap := cap) (decide (em_in = 2))
      (fun Fm P14 hF hJp hsel => hsel_info Fm P14 hF hJp hsel)
      T hTok ctrl hstep hfin A
      (em_out := 1) (pid_out := pid_out) (by decide) true (fun h => absurd rfl h)
      (fun _ _ u _ => ⟨hj.2.2.2.1, hj.2.2.2.2.2.2.1, hj.2.2.2.2.2.1⟩)
      (fun Fs P13 _ hJp => ⟨fun h3 => by
          obtain ⟨G0, hG, hE⟩ := (hinit_std P13 hJp).1 h3
          exact ⟨G0, hG, hE.2.1 rfl⟩, (hinit_std P13 hJp).2⟩)
      (fun Fm P14 _ hJp => ⟨fun h3 => by
          obtain ⟨G0, hG, hE⟩ := (hinit_m1 P14 hJp).1 h3
          exact ⟨G0, hG, hE.2.1 rfl⟩, (hinit_m1 P14 hJp).2⟩)
      (fun h4 => (hexit h4).2.1 rfl)
    exact ⟨.std F', by rw [hpo2]; exact h1, by rw [hpo1]; exact h2, h3⟩
  · -- `em_out = 2`
    obtain ⟨ht1, hm1n, hdn, sOpt, hs1, hs2⟩ := X.em2_out rfl hnmE
    obtain ⟨F', h1, h2, h3⟩ := clean_v10_exec_ctrl_m1In_v2G X.hg X.hcf X.ht hnm1 hhasT ht1 hm1n hdn
      hcov hP hinv hnot_m1In hlfree hS hD3 hreal (cap := cap) (decide (em_in = 2))
      (fun Fm P14 hF hJp hsel => hsel_info Fm P14 hF hJp hsel)
      T hTok ctrl hstep hfin A
      (pid_out := pid_out) (corner_qB_of_em2 hS (by omega) sOpt hs2 hs1)
      (fun Fs P13 _ hJp => ⟨fun h3 => by
          obtain ⟨G0, hG, hE⟩ := (hinit_std P13 hJp).1 h3
          exact ⟨G0, hG, hE.2.2 rfl⟩, (hinit_std P13 hJp).2⟩)
      (fun Fm P14 _ hJp => ⟨fun h3 => by
          obtain ⟨G0, hG, hE⟩ := (hinit_m1 P14 hJp).1 h3
          exact ⟨G0, hG, hE.2.2 rfl⟩, (hinit_m1 P14 hJp).2⟩)
      (fun h4 => (hexit h4).2.2 rfl)
    exact ⟨.m1In F', by rw [hpo2]; exact h1, by rw [hpo1]; exact h2, h3⟩

end CleanCtrlStep

section Cap2Traj

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X} {r : Fin (numIntervals C)}

/-- Final cap-2 frozen state of a clean strip (after `effectiveLast` and the finish branch). -/
noncomputable def c2SF (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : FrozenState :=
  frozenNormalize 2 (frozenAdvance (v10EffectiveState C r 2 (intLen C r - 4)) (intLen C r - 4 + 2)
    (effectiveLast (v10ColState C r (intLen C r - 4 + 2)))
    (frozenFinishBranch (v10EffectiveState C r 2 (intLen C r - 4)) (v10RawBranch C r (intLen C r - 4))))

/-- Unified cap-2 state trajectory (effective states, then the finish state). -/
noncomputable def c2St (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (k : ℕ) : FrozenState :=
  if k ≤ intLen C r - 4 then v10EffectiveState C r 2 k else c2SF C r

/-- Unified column trajectory (`effectiveLast` on the finish step). -/
noncomputable def c2Col (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (k : ℕ) : V10ColState :=
  if k < intLen C r - 4 then v10ColState C r (k + 2) else effectiveLast (v10ColState C r (k + 2))

/-- Unified branch trajectory (finish branch on the finish step). -/
noncomputable def c2Br (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (k : ℕ) : FrozenBranch :=
  if k < intLen C r - 4 then v10RawBranch C r k
  else frozenFinishBranch (v10EffectiveState C r 2 k) (v10RawBranch C r k)

lemma c2St_le {k : ℕ} (hk : k ≤ intLen C r - 4) : c2St C r k = v10EffectiveState C r 2 k := by
  simp only [c2St, hk, ↓reduceIte]

lemma c2St_gt {k : ℕ} (hk : intLen C r - 4 < k) : c2St C r k = c2SF C r := by
  simp only [c2St, show ¬ k ≤ intLen C r - 4 by omega, ↓reduceIte]

lemma c2Col_lt {k : ℕ} (hk : k < intLen C r - 4) : c2Col C r k = v10ColState C r (k + 2) := by
  simp only [c2Col, hk, ↓reduceIte]

lemma c2Col_last : c2Col C r (intLen C r - 4) =
    effectiveLast (v10ColState C r (intLen C r - 4 + 2)) := by
  simp only [c2Col, lt_irrefl, ↓reduceIte]

lemma c2Br_lt {k : ℕ} (hk : k < intLen C r - 4) : c2Br C r k = v10RawBranch C r k := by
  simp only [c2Br, hk, ↓reduceIte]

lemma c2Br_last : c2Br C r (intLen C r - 4) =
    frozenFinishBranch (v10EffectiveState C r 2 (intLen C r - 4)) (v10RawBranch C r (intLen C r - 4)) := by
  simp only [c2Br, lt_irrefl, ↓reduceIte]

/-- Unified cap-2 transitions (finish step included) and the final-state facts. -/
theorem c2_traj (hD4 : 4 ≤ intLen C r)
    (htr_all : ∀ k < intLen C r - 3,
      (v10RawBranch C r k, v10EffectiveState C r 2 (k + 1)) ∈
        frozenTransitions 2 (v10EffectiveState C r 2 k) (k + 2) (v10ColState C r (k + 2))) :
    (∀ k ≤ intLen C r - 4, (c2Br C r k, c2St C r (k + 1)) ∈
        frozenTransitions 2 (c2St C r k) (k + 2) (c2Col C r k)) ∧
    (c2SF C r).total = (v10EffectiveState C r 2 (intLen C r - 3)).total ∧
    (c2SF C r).leftBusy = (v10EffectiveState C r 2 (intLen C r - 3)).leftBusy ∧
    (c2SF C r).age = (v10EffectiveState C r 2 (intLen C r - 3)).age ∧
    ((c2SF C r).prev = .st2 ↔ (v10EffectiveState C r 2 (intLen C r - 3)).prev = .st2) ∧
    ((c2SF C r).prevPrev = (v10EffectiveState C r 2 (intLen C r - 3)).prevPrev) ∧
    ((c2SF C r).prev = .st2 →
      (c2SF C r).merged = (v10EffectiveState C r 2 (intLen C r - 3)).merged) := by
  have hfin_eq : v10EffectiveState C r 2 (intLen C r - 3) =
      frozenNormalize 2 (frozenAdvance (v10EffectiveState C r 2 (intLen C r - 4)) (intLen C r - 4 + 2)
        (v10ColState C r (intLen C r - 4 + 2)) (v10RawBranch C r (intLen C r - 4))) := by
    have htr_n := htr_all (intLen C r - 4) (by omega)
    unfold frozenTransitions at htr_n; split_ifs at htr_n
    · simp only [List.mem_map, List.mem_filter] at htr_n
      obtain ⟨b0, _, hp⟩ := htr_n; obtain ⟨rfl, hs⟩ := Prod.mk.inj hp
      rw [show intLen C r - 3 = intLen C r - 4 + 1 by omega]; exact hs.symm
    · simp at htr_n
  have hfin_raw : (v10RawBranch C r (intLen C r - 4),
      frozenNormalize 2 (frozenAdvance (v10EffectiveState C r 2 (intLen C r - 4)) (intLen C r - 4 + 2)
        (v10ColState C r (intLen C r - 4 + 2)) (v10RawBranch C r (intLen C r - 4)))) ∈
      frozenTransitions 2 (v10EffectiveState C r 2 (intLen C r - 4)) (intLen C r - 4 + 2)
        (v10ColState C r (intLen C r - 4 + 2)) := by
    rw [← hfin_eq, show intLen C r - 3 = intLen C r - 4 + 1 by omega]
    exact htr_all (intLen C r - 4) (by omega)
  have h := finish_last_state_props hfin_raw
  rw [hfin_eq]
  refine ⟨fun k hk => ?_, h.2⟩
  rcases Nat.lt_or_eq_of_le hk with hlt | heq
  · rw [c2Br_lt hlt, c2St_le (k := k + 1) (by omega), c2St_le hk, c2Col_lt hlt]; exact htr_all k (by omega)
  · rw [heq, c2Br_last, c2St_gt (k := intLen C r - 4 + 1) (by omega), c2St_le (k := intLen C r - 4) le_rfl, c2Col_last]; exact h.1

/-- Counter invariants along the unified cap-2 trajectory. -/
theorem c2_inv (hD4 : 4 ≤ intLen C r) (h0 : (v10RawState C r 0).total ≤ 2)
    (htr : ∀ k ≤ intLen C r - 4, (c2Br C r k, c2St C r (k + 1)) ∈
        frozenTransitions 2 (c2St C r k) (k + 2) (c2Col C r k)) :
    ∀ k ≤ intLen C r - 3, Cap2CntInv (c2St C r k) ∧ -1 ≤ (c2St C r k).age := by
  intro k hk
  induction k with
  | zero =>
    rw [c2St_le (Nat.zero_le _), v10_effective_init_eq h0]
    constructor
    · cases effectiveFirst (v10ColState C r 1) <;> simp [frozenInit, V10ColState.is3, Cap2CntInv]
    · cases effectiveFirst (v10ColState C r 1) <;> simp [frozenInit]
  | succ j ih =>
    obtain ⟨hc, ha⟩ := ih (by omega)
    have ht := htr j (by omega)
    exact ⟨(cap2CntInv_of_frozenTransitions2 ht).1, frozenTransitions_age_ge_neg1 ha ht⟩

end Cap2Traj

section Ch2BRun

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X} {r : Fin (numIntervals C)}

/-- Table bounds of every realised `ch2B` pair. -/
theorem ch2BCanon_bounds {lf rf : Bool} {Lm Rm cid : ℕ} (h : ch2BCanon lf rf Lm Rm = some cid) :
    CertRuleCh2B.ch2B_isCid cid = true ∧ Lm ≤ 19 ∧ Rm ≤ 19 ∧ Rm < CertRuleCh2B.ch2B_rmLimP1 Lm lf :=
  v10Lookup_spec (P := fun c => CertRuleCh2B.ch2B_isCid c = true)
    (Q := fun _ p => p.1 ≤ 19 ∧ p.2 ≤ 19 ∧ p.2 < CertRuleCh2B.ch2B_rmLimP1 p.1 lf) h
    (by cases lf <;> cases rf <;> decide)

lemma ch2B_postAllowed_tails_eq (rm : ℕ) (p1x : Bool) (s : FrozenState) (c : V10ColState)
    (b : FrozenBranch) :
    CertRuleCh2B.ch2B_postAllowed rm p1x s c b = CertRuleTails.ch2B_postAllowed rm p1x s c b := rfl

/-- **Ch2B table run.** The cap-2 trajectory of a `ch2B` strip (`D ≥ 4`) is a path in a closed
table agreeing with `CertRuleCh2B.ch2B_table iid` on all graph nodes, ending in the decodable
post node `(Lm, Rm)`. -/
theorem ch2B_run {lf rf : Bool} {Lm Rm : ℕ} (hS : CleanStrip C r)
    (hD : intLen C r = Lm + Rm + 3) (hD4 : 4 ≤ intLen C r)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hcol3 : Col3At C r Lm) (hfirst : ∀ m < Lm, v10ColState C r (m + 1) ≠ .st3)
    (hch2b : Ch2BMatches C r lf rf Lm Rm)
    (hLm : Lm ≤ 19) (hRm19 : Rm ≤ 19) (hRm : Rm < CertRuleCh2B.ch2B_rmLimP1 Lm lf)
    (iid : ℕ)
    (hg0 : (if effectiveFirst (v10ColState C r 1) = .st3
        then CertRuleCh2B.ch2B_gidPost 0 0 false false (frozenInit .st3)
        else CertRuleCh2B.ch2B_gidPre 1 (frozenInit (effectiveFirst (v10ColState C r 1)))) <
      CertRuleCh2B.ch2B_NG) :
    ∃ (T : FixPoolTable) (ctrl : ℕ → ℕ) (p1x : Bool),
      T.closedOK = true ∧
      (∀ k < CertRuleCh2B.ch2B_NG, T.poolAt k = (CertRuleCh2B.ch2B_table iid).poolAt k) ∧
      ctrl 0 = (if effectiveFirst (v10ColState C r 1) = .st3
        then CertRuleCh2B.ch2B_gidPost 0 0 false false (frozenInit .st3)
        else CertRuleCh2B.ch2B_gidPre 1 (frozenInit (effectiveFirst (v10ColState C r 1)))) ∧
      (∀ k < intLen C r - 4, (ctrl k, ctrl (k + 1),
        (v10RawBranch C r k).params (v10EffectiveRawState C r k) (v10ColState C r (k + 2))) ∈ T.edges) ∧
      (ctrl (intLen C r - 4), ctrl (intLen C r - 4 + 1),
        (frozenFinishBranch (v10EffectiveState C r 2 (intLen C r - 4))
          (v10RawBranch C r (intLen C r - 4))).params (v10EffectiveState C r 2 (intLen C r - 4))
          (effectiveLast (v10ColState C r (intLen C r - 4 + 2)))) ∈ T.edges ∧
      ctrl (intLen C r - 4 + 1) = CertRuleCh2B.ch2B_gidPost Lm Rm lf p1x (c2SF C r) ∧
      CertRuleCh2B.ch2B_gidPost Lm Rm lf p1x (c2SF C r) < CertRuleCh2B.ch2B_NG ∧
      Cap2CntInv (c2SF C r) ∧ -1 ≤ (c2SF C r).age ∧
      ((c2SF C r).prev = .st2 ↔ v10ColState C r (intLen C r - 2) = .st2) ∧
      (c2SF C r).age = (v10RawState C r (intLen C r - 3)).age := by
  classical
  have hst3_Lm : v10ColState C r (Lm + 1) = .st3 :=
    (v10ColState_st3_iff hS (by omega : 1 ≤ Lm + 1) (by omega)).mpr (by
      have hle := v10Upper_card_le_three hS (by omega : 1 ≤ Lm + 1) (by omega)
      have hge := hcol3.2.2; rw [v10Upper_succ] at hle ⊢; omega)
  have htot_all : ∀ k ≤ intLen C r - 3, (v10RawState C r k).total ≤ 2 := fun k hk =>
    (v10RawState_total_mono hS hk (by omega)).trans hch2b.2.2.1
  have hpost : 2 ≤ Rm → Ch2BPostSync C r Lm Rm := fun hRm2 =>
    Classical.choice (ch2B_post_sync_build hS hD hT hcol3 hch2b hRm2)
  have hguard_all := ch2B_guard_all hS hD hT hcol3 hch2b hpost
  have htr_raw : ∀ k < intLen C r - 3,
      (v10RawBranch C r k, v10EffectiveState C r 2 (k + 1)) ∈
        frozenTransitions 2 (v10EffectiveState C r 2 k) (k + 2) (v10ColState C r (k + 2)) :=
    fun k hk => v10_effective_transition_of_total hS (by omega)
      (htot_all k (by omega)) (htot_all (k + 1) (by omega)) (hguard_all k (by omega))
  obtain ⟨htr, _, _, hfAge, hfPrev, _, _⟩ := c2_traj hD4 htr_raw
  have hinv := c2_inv hD4 (htot_all 0 (by omega)) htr
  obtain ⟨n, hn⟩ : ∃ n, intLen C r = n + 4 := ⟨intLen C r - 4, by omega⟩
  have hn4 : intLen C r - 4 = n := by omega
  have hn3 : intLen C r - 3 = n + 1 := by omega
  have hn2 : intLen C r - 2 = n + 2 := by omega
  rw [hn4, hn3, hn2]
  rw [hn4] at htr
  rw [hn3] at hinv hfAge hfPrev htot_all
  have hStE : ∀ k ≤ n, c2St C r k = v10EffectiveState C r 2 k := fun k hk => c2St_le (by omega)
  have hStF : c2St C r (n + 1) = c2SF C r := c2St_gt (by omega)
  have hColE : ∀ k < n, c2Col C r k = v10ColState C r (k + 2) := fun k hk => c2Col_lt (by omega)
  have hColF : c2Col C r n = effectiveLast (v10ColState C r (n + 2)) := by
    rw [← hn4]; exact c2Col_last
  have hBrE : ∀ k < n, c2Br C r k = v10RawBranch C r k := fun k hk => c2Br_lt (by omega)
  have hBrF : c2Br C r n = frozenFinishBranch (v10EffectiveState C r 2 n) (v10RawBranch C r n) := by
    rw [← hn4]; exact c2Br_last
  have hColAny : ∀ k ≤ n, v10ColState C r (k + 2) = .st3 → c2Col C r k = .st3 := by
    intro k hk h3
    rcases Nat.lt_or_eq_of_le hk with h | h
    · rw [hColE k h, h3]
    · rw [h, hColF, ← h, h3]; rfl
  have hColNe : ∀ k ≤ n, v10ColState C r (k + 2) ≠ .st3 → c2Col C r k ≠ .st3 := by
    intro k hk h3
    rcases Nat.lt_or_eq_of_le hk with h | h
    · rw [hColE k h]; exact h3
    · rw [h, hColF, ← h]; exact effectiveLast_ne_st3 h3
  have htotE : ∀ k ≤ n, (c2St C r k).total = (v10RawState C r k).total := fun k hk => by
    rw [hStE k hk]; exact v10_effective_state_total (htot_all k (by omega))
  have htot_pre : ∀ k, k + 2 ≤ Lm → (c2St C r k).total = 0 := by
    intro k hk
    rw [htotE k (by omega)]
    have h0 := hch2b.1 (by omega)
    have hmon := v10RawState_total_mono hS (show k ≤ Lm - 2 by omega) (by omega)
    omega
  have hSt0 : c2St C r 0 = frozenInit (effectiveFirst (v10ColState C r 1)) := by
    rw [hStE 0 (Nat.zero_le _)]; exact v10_effective_init_eq (htot_all 0 (by omega))
  have hlf_eq : ∀ i, Lm = i + 1 →
      (decide (2 ≤ i + 1) && !(c2St C r i).leftBusy && decide ((c2St C r i).inOneX.val ≠ 1)) = lf := by
    intro i hi
    subst hi
    rw [hch2b.2.2.2.1, hStE i (by omega), Nat.add_sub_cancel]
    have hf := v10_effective_state_fields (C := C) (r := r) 2 i
    rw [hf.1, hf.2.1]
  -- pre phase (up to and including the first `.st3` step)
  have hpre : ∃ (T : FixPoolTable) (cp : ℕ → ℕ), T.closedOK = true ∧
      (∀ k < CertRuleCh2B.ch2B_NG, T.poolAt k = (CertRuleCh2B.ch2B_table iid).poolAt k) ∧
      (∀ e ∈ (CertRuleCh2B.ch2B_table iid).edges, e ∈ T.edges) ∧
      cp 0 = (if effectiveFirst (v10ColState C r 1) = .st3
        then CertRuleCh2B.ch2B_gidPost 0 0 false false (frozenInit .st3)
        else CertRuleCh2B.ch2B_gidPre 1 (frozenInit (effectiveFirst (v10ColState C r 1)))) ∧
      (∀ k < Lm, (cp k, cp (k + 1), (c2Br C r k).params (c2St C r k) (c2Col C r k)) ∈ T.edges) ∧
      cp Lm = CertRuleCh2B.ch2B_gidPost Lm 0 lf false (c2St C r Lm) ∧
      CertRuleCh2B.ch2B_gidPost Lm 0 lf false (c2St C r Lm) < CertRuleCh2B.ch2B_NG := by
    rcases Nat.eq_zero_or_pos Lm with hLm0 | hLm1
    · have hc1 : effectiveFirst (v10ColState C r 1) = .st3 := by
        have h := hst3_Lm; rw [hLm0] at h; rw [h]; rfl
      have hlf : lf = false := by
        have h := hch2b.2.2.2.1; simpa [hLm0] using h
      simp only [hc1, ↓reduceIte] at hg0 ⊢
      refine ⟨CertRuleCh2B.ch2B_table iid,
        fun _ => CertRuleCh2B.ch2B_gidPost 0 0 false false (frozenInit .st3),
        CertRuleCh2B.ch2B_closedOK iid, fun _ _ => rfl, fun _ h => h, rfl,
        fun k hk => absurd hk (by omega), ?_, ?_⟩
      · rw [hLm0, hlf, hSt0, hc1]
      · rw [hLm0, hlf, hSt0, hc1]; exact hg0
    · have hc1 : effectiveFirst (v10ColState C r 1) ≠ .st3 := effectiveFirst_ne_st3 (hfirst 0 hLm1)
      simp only [hc1, ↓reduceIte] at hg0 ⊢
      have hbase : CertRuleCh2B.ch2B_gidPre 1 (c2St C r 0) < CertRuleCh2B.ch2B_NG := by
        rw [hSt0]; exact hg0
      have hpre_edge : ∀ k, k + 2 ≤ Lm →
          CertRuleCh2B.ch2B_gidPre (k + 1) (c2St C r k) < CertRuleCh2B.ch2B_NG →
          (c2St C r (k + 1)).total ≤ 1 →
          CertRuleCh2B.ch2B_gidPre (k + 1 + 1) (c2St C r (k + 1)) < CertRuleCh2B.ch2B_NG ∧
          (CertRuleCh2B.ch2B_gidPre (k + 1) (c2St C r k),
            CertRuleCh2B.ch2B_gidPre (k + 1 + 1) (c2St C r (k + 1)),
            (c2Br C r k).params (c2St C r k) (c2Col C r k)) ∈ (CertRuleCh2B.ch2B_table iid).edges := by
        intro k hk hlt h1
        have hst := CertRuleCh2B.ch2B_step_pre_cont (iid := iid) hlt (by omega)
          (hColNe k (by omega) (hfirst (k + 1) (by omega))) (hinv k (by omega)).1
          (hinv k (by omega)).2 (htot_pre k hk) (htr k (by omega)) h1
        exact ⟨hst.1, hst.2.2⟩
      have hpre_lt : ∀ k, k + 2 ≤ Lm →
          CertRuleCh2B.ch2B_gidPre (k + 1) (c2St C r k) < CertRuleCh2B.ch2B_NG := by
        intro k hk
        induction k with
        | zero => exact hbase
        | succ j ih =>
          exact (hpre_edge j (by omega) (ih (by omega)) (by rw [htot_pre (j + 1) hk]; omega)).1
      by_cases hbr : 2 ≤ Lm ∧ 1 < (v10RawState C r (Lm - 1)).total
      · obtain ⟨hLm2, hgt⟩ := hbr
        obtain ⟨j, hj⟩ : ∃ j, Lm = j + 2 := ⟨Lm - 2, by omega⟩
        subst hj
        have hlt_j := hpre_lt j (by omega)
        have hgt1 : 1 < (c2St C r (j + 1)).total := by
          rw [htotE (j + 1) (by omega)]; exact hgt
        have hc3 : c2Col C r (j + 1) = .st3 := hColAny (j + 1) (by omega) hst3_Lm
        have htr1 := htr j (by omega)
        have htr2 := htr (j + 1) (by omega)
        rw [hc3] at htr2
        have hlfj := hlf_eq (j + 1) rfl
        have hRm' : Rm < CertRuleCh2B.ch2B_rmLimP1 (j + 1 + 1) lf := hRm
        have hbs := CertRuleCh2B.ch2B_bridge_step (iid := iid) hlt_j (by omega)
          (hColNe j (by omega) (hfirst (j + 1) (by omega))) (hinv j (by omega)).1
          (hinv j (by omega)).2 (htot_pre j (by omega)) htr1 hgt1 htr2
          (by rw [hlfj]; omega)
        rw [hlfj] at hbs
        obtain ⟨hltP, _, T', hT'ok, hT'pool, hT'edges, he1, he2⟩ := hbs
        refine ⟨T', fun k => if k ≤ j then CertRuleCh2B.ch2B_gidPre (k + 1) (c2St C r k)
            else if k = j + 1 then CertRuleCh2B.ch2B_NG
            else CertRuleCh2B.ch2B_gidPost (j + 2) 0 lf false (c2St C r (j + 2)),
          hT'ok, hT'pool, hT'edges, ?_, ?_, ?_, hltP⟩
        · simp only [Nat.zero_le, ↓reduceIte, Nat.zero_add]; rw [hSt0]
        · intro k hk
          by_cases hk1 : k < j
          · have he := (hpre_edge k (by omega) (hpre_lt k (by omega))
              (by rw [htot_pre (k + 1) (by omega)]; omega)).2
            simp only [show k ≤ j by omega, show k + 1 ≤ j by omega, ↓reduceIte]
            exact hT'edges _ he
          · by_cases hk2 : k = j
            · rw [hk2]
              simp only [le_refl, show ¬ j + 1 ≤ j by omega, ↓reduceIte]
              exact he1
            · have hk3 : k = j + 1 := by omega
              rw [hk3]
              simp only [show ¬ j + 1 ≤ j by omega, show ¬ j + 1 + 1 ≤ j by omega,
                show ¬ j + 1 + 1 = j + 1 by omega, ↓reduceIte]
              rw [hc3]; exact he2
        · simp only [show ¬ j + 2 ≤ j by omega, show ¬ j + 2 = j + 1 by omega, ↓reduceIte]
      · obtain ⟨i, hi⟩ : ∃ i, Lm = i + 1 := ⟨Lm - 1, by omega⟩
        have hle1 : ∀ k, k + 2 ≤ Lm → (c2St C r (k + 1)).total ≤ 1 := by
          intro k hk
          by_cases hk' : k + 3 ≤ Lm
          · rw [htot_pre (k + 1) hk']; omega
          · rw [htotE (k + 1) (by omega)]
            have hnb : ¬ 1 < (v10RawState C r (Lm - 1)).total := fun h => hbr ⟨by omega, h⟩
            rw [show Lm - 1 = k + 1 by omega] at hnb; omega
        subst hi
        have hlt_i : CertRuleCh2B.ch2B_gidPre (i + 1) (c2St C r i) < CertRuleCh2B.ch2B_NG := by
          rcases Nat.eq_zero_or_pos i with h0 | hpos
          · rw [h0]; exact hbase
          · have h := hpre_edge (i - 1) (by omega) (hpre_lt (i - 1) (by omega)) (hle1 (i - 1) (by omega))
            rw [show i - 1 + 1 = i by omega] at h
            exact h.1
        have hc3 : c2Col C r i = .st3 := hColAny i (by omega) hst3_Lm
        have htri := htr i (by omega)
        rw [hc3] at htri
        have hst : _ ∧ _ ∧ _ := CertRuleCh2B.ch2B_step_pre_to_post (iid := iid) hlt_i hLm
          (hinv i (by omega)).1 (hinv i (by omega)).2 htri (by rw [hlf_eq i rfl]; omega)
        rw [hlf_eq i rfl] at hst
        refine ⟨CertRuleCh2B.ch2B_table iid,
          fun k => if k < i + 1 then CertRuleCh2B.ch2B_gidPre (k + 1) (c2St C r k)
            else CertRuleCh2B.ch2B_gidPost (i + 1) 0 lf false (c2St C r (i + 1)),
          CertRuleCh2B.ch2B_closedOK iid, fun _ _ => rfl, fun _ h => h, ?_, ?_, ?_, hst.1⟩
        · simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.zero_add]; rw [hSt0]
        · intro k hk
          by_cases hk1 : k < i
          · simp only [show k < i + 1 by omega, show k + 1 < i + 1 by omega, ↓reduceIte]
            exact (hpre_edge k (by omega) (hpre_lt k (by omega)) (hle1 k (by omega))).2
          · have hki : k = i := by omega
            rw [hki]
            simp only [show i < i + 1 by omega, show ¬ i + 1 < i + 1 by omega, ↓reduceIte]
            rw [hc3]; exact hst.2.2
        · simp only [lt_irrefl, ↓reduceIte]
  obtain ⟨T, cp, hTok, hTpool, hTedges, hcp0, hcpE, hcpLm, hltLm⟩ := hpre
  -- post phase
  obtain ⟨p1xSeq, hp1x0, hp1xS⟩ : ∃ p1xSeq : ℕ → Bool, p1xSeq 0 = false ∧
      ∀ rm, p1xSeq (rm + 1) = CertRuleCh2B.ch2B_nextP1x rm (p1xSeq rm) (c2St C r (Lm + rm))
        (c2Col C r (Lm + rm)) :=
    ⟨Nat.rec false fun rm acc => CertRuleCh2B.ch2B_nextP1x rm acc (c2St C r (Lm + rm))
      (c2Col C r (Lm + rm)), rfl, fun _ => rfl⟩
  have hp1x_sync : ∀ (hRm2 : 2 ≤ Rm) (rm : ℕ), 2 ≤ rm → rm < Rm →
      (p1xSeq rm = true ↔ 0 < ((hpost hRm2).ctxP.subRawState (rm - 2)).inOneX.val) := by
    intro hRm2 rm hrm2 hrmR
    induction hrm2 with
    | refl =>
      rw [hp1xS 1]; unfold CertRuleCh2B.ch2B_nextP1x
      simp only [show (1 : ℕ) ≤ 1 by omega, ↓reduceIte, Bool.false_eq_true]
      simp [SubStripCtx.subRawState, frozenInit]
    | @step m hle ih =>
      have hm_lo : 2 ≤ m := hle
      have hm_lt : m < Rm := by omega
      have hih := ih hm_lt
      set hps := hpost hRm2
      have hkn : Lm + m < n := by omega
      rw [hp1xS m, hStE _ (by omega), hColE _ hkn]; unfold CertRuleCh2B.ch2B_nextP1x
      simp only [show ¬ m ≤ 1 by omega, ↓reduceIte]
      have hprev_eq : ((v10EffectiveState C r 2 (Lm + m)).prev = .st2) ↔
          (hps.ctxP.subRawState (m - 2)).prev = .st2 := by
        rw [(v10_effective_state_fields (C := C) (r := r) 2 (Lm + m)).2.2.2.2.2, v10RawState_prev,
          hps.ctxP.subRawState_prev (m - 2), hps.hcol_st2 (m - 2) (by omega),
          show Lm + 2 + (m - 2) + 1 = Lm + m + 1 by omega]
      have hc_eq : v10ColState C r (Lm + m + 2) = hps.ctxP.subColState (m - 1) := by
        have h1 : Lm + 2 + (m - 1) + 1 = Lm + m + 2 := by omega
        rw [← h1, hps.hcol_eq (m - 1) (by omega) (by omega)]
      have hstep_ox : ((hps.ctxP.subRawState (m + 1 - 2)).inOneX.val) =
          (frozenNextOneX (hps.ctxP.subRawState (m - 2)) (m - 2 + 2) (hps.ctxP.subColState (m - 1))).val := by
        rw [show m + 1 - 2 = (m - 2) + 1 by omega]
        change (frozenAdvance (hps.ctxP.subRawState (m - 2)) (m - 2 + 2)
          (hps.ctxP.subColState (m - 2 + 1)) (hps.ctxP.subRawBranch (m - 2))).inOneX.val = _
        unfold frozenAdvance; dsimp only; rw [show m - 2 + 1 = m - 1 by omega]
      change _ ↔ 0 < (hps.ctxP.subRawState (m + 1 - 2)).inOneX.val
      rw [hstep_ox, hc_eq]
      unfold frozenNextOneX
      by_cases h1x : hps.ctxP.subColState (m - 1) = .st1X
      · have hfm : frozenMulti (hps.ctxP.subRawState (m - 2)).prev = true ↔
            (hps.ctxP.subRawState (m - 2)).prev = .st2 := by
          have hne3 : (hps.ctxP.subRawState (m - 2)).prev ≠ .st3 := by
            rw [hps.ctxP.subRawState_prev]; exact hps.ctxP.sub_colState_ne_st3 hps.hsmallP (m - 2)
          cases hp : (hps.ctxP.subRawState (m - 2)).prev <;> simp_all [frozenMulti]
        simp only [h1x, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq, hprev_eq, hih]
        by_cases hfm' : frozenMulti (hps.ctxP.subRawState (m - 2)).prev = true
        · simp only [hfm', ↓reduceIte]
          have hst2 := hfm.mp hfm'
          constructor
          · intro _; split_ifs <;> decide
          · intro _; exact Or.inl hst2
        · simp only [hfm']
          have hnst2 : (hps.ctxP.subRawState (m - 2)).prev ≠ .st2 := mt hfm.mpr hfm'
          simp [hnst2]
      · simp [h1x]
  have hallow : ∀ rm < Rm, CertRuleCh2B.ch2B_postAllowed rm (p1xSeq rm) (c2St C r (Lm + rm))
      (c2Col C r (Lm + rm)) (c2Br C r (Lm + rm)) = true := by
    intro rm hrm
    by_cases hm2 : rm < 2
    · unfold CertRuleCh2B.ch2B_postAllowed; simp [hm2]
    · have hRm2 : 2 ≤ Rm := by omega
      have h := (hpost hRm2).hpost_allowed rm (by omega) hrm (p1xSeq rm)
        (hp1x_sync hRm2 rm (by omega) hrm)
      rw [ch2B_postAllowed_tails_eq, hStE _ (by omega)]
      exact h
  have hne3 : ∀ rm < Rm, rm = 0 ∨ c2Col C r (Lm + rm) ≠ .st3 := by
    intro rm hrm
    rcases Nat.eq_zero_or_pos rm with h0 | hpos
    · exact Or.inl h0
    · right
      have hRm2 : 2 ≤ Rm := by omega
      exact hColNe (Lm + rm) (by omega) ((hpost hRm2).hno3_post rm hpos hrm)
  have hpost_step : ∀ rm < Rm,
      CertRuleCh2B.ch2B_gidPost Lm rm lf (p1xSeq rm) (c2St C r (Lm + rm)) < CertRuleCh2B.ch2B_NG →
      CertRuleCh2B.ch2B_gidPost Lm (rm + 1) lf (p1xSeq (rm + 1)) (c2St C r (Lm + (rm + 1))) <
        CertRuleCh2B.ch2B_NG ∧
      (CertRuleCh2B.ch2B_gidPost Lm rm lf (p1xSeq rm) (c2St C r (Lm + rm)),
        CertRuleCh2B.ch2B_gidPost Lm (rm + 1) lf (p1xSeq (rm + 1)) (c2St C r (Lm + (rm + 1))),
        (c2Br C r (Lm + rm)).params (c2St C r (Lm + rm)) (c2Col C r (Lm + rm))) ∈
          (CertRuleCh2B.ch2B_table iid).edges := by
    intro rm hrm hlt
    have hst : _ ∧ _ ∧ _ := CertRuleCh2B.ch2B_step_post (iid := iid) hlt hLm (by omega) (by omega)
      (hinv (Lm + rm) (by omega)).1 (hinv (Lm + rm) (by omega)).2 (hne3 rm hrm)
      (htr (Lm + rm) (by omega)) (hallow rm hrm)
    rw [← hp1xS rm, Nat.add_assoc Lm rm 1] at hst
    exact ⟨hst.1, hst.2.2⟩
  have hpost_lt : ∀ rm ≤ Rm,
      CertRuleCh2B.ch2B_gidPost Lm rm lf (p1xSeq rm) (c2St C r (Lm + rm)) < CertRuleCh2B.ch2B_NG := by
    intro rm hrm
    induction rm with
    | zero => rw [hp1x0]; exact hltLm
    | succ m ih => exact (hpost_step m (by omega) (ih (by omega))).1
  -- assembly
  obtain ⟨ctrl, hctrl⟩ : ∃ ctrl : ℕ → ℕ, ∀ k, ctrl k = if k < Lm then cp k
      else CertRuleCh2B.ch2B_gidPost Lm (k - Lm) lf (p1xSeq (k - Lm)) (c2St C r k) :=
    ⟨_, fun _ => rfl⟩
  have hctrl_lt : ∀ k < Lm, ctrl k = cp k := fun k hk => by rw [hctrl]; simp only [hk, ↓reduceIte]
  have hctrl_ge : ∀ rm, ctrl (Lm + rm) =
      CertRuleCh2B.ch2B_gidPost Lm rm lf (p1xSeq rm) (c2St C r (Lm + rm)) := fun rm => by
    rw [hctrl]; simp only [show ¬ Lm + rm < Lm by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  have hctrl_Lm : ctrl Lm = cp Lm := by
    have h := hctrl_ge 0; rw [Nat.add_zero, hp1x0] at h; rw [h, hcpLm]
  have hedge : ∀ k ≤ n, (ctrl k, ctrl (k + 1),
      (c2Br C r k).params (c2St C r k) (c2Col C r k)) ∈ T.edges := by
    intro k hk
    by_cases hkL : k < Lm
    · have h := hcpE k hkL
      have e1 : ctrl (k + 1) = cp (k + 1) := by
        by_cases hk1 : k + 1 < Lm
        · exact hctrl_lt (k + 1) hk1
        · have e : k + 1 = Lm := by omega
          rw [e]; exact hctrl_Lm
      rw [hctrl_lt k hkL, e1]; exact h
    · obtain ⟨rm, rfl⟩ : ∃ rm, k = Lm + rm := ⟨k - Lm, by omega⟩
      rw [hctrl_ge rm, Nat.add_assoc Lm rm 1, hctrl_ge (rm + 1)]
      exact hTedges _ (hpost_step rm (by omega) (hpost_lt rm (by omega))).2
  have eL : n + 1 = Lm + Rm := by omega
  have hcF : ctrl (n + 1) = CertRuleCh2B.ch2B_gidPost Lm Rm lf (p1xSeq Rm) (c2SF C r) := by
    have h := hctrl_ge Rm; rw [← eL, hStF] at h; exact h
  have hltF : CertRuleCh2B.ch2B_gidPost Lm Rm lf (p1xSeq Rm) (c2SF C r) < CertRuleCh2B.ch2B_NG := by
    have h := hpost_lt Rm le_rfl; rw [← eL, hStF] at h; exact h
  have hinvF := hinv (n + 1) le_rfl
  rw [hStF] at hinvF
  refine ⟨T, ctrl, p1xSeq Rm, hTok, hTpool, ?_, ?_, ?_, hcF, hltF, hinvF.1, hinvF.2, ?_, ?_⟩
  · have h0 : ctrl 0 = cp 0 := by
      rcases Nat.eq_zero_or_pos Lm with h | h
      · have h' := hctrl_Lm; rw [h] at h'; exact h'
      · exact hctrl_lt 0 h
    rw [h0, hcp0]
  · intro k hk
    have h := hedge k (by omega)
    rw [hBrE k hk, hStE k (by omega), hColE k hk] at h
    have hp_eq : (v10RawBranch C r k).params (v10EffectiveState C r 2 k) (v10ColState C r (k + 2)) =
        (v10RawBranch C r k).params (v10EffectiveRawState C r k) (v10ColState C r (k + 2)) :=
      frozenNormalize_params 2 _ _ _
    rw [hp_eq] at h; exact h
  · have h := hedge n le_rfl
    rw [hBrF, hStE n le_rfl, hColF] at h; exact h
  · rw [hfPrev, (v10_effective_state_fields (C := C) (r := r) 2 (n + 1)).2.2.2.2.2,
      v10RawState_prev (n + 1)]
  · rw [hfAge, (v10_effective_state_fields (C := C) (r := r) 2 (n + 1)).2.2.1]

end Ch2BRun

section Ch2BStep

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}

/-- Canon ids of the `ch2B` classes with no left flank. -/
def ch2BNoneLCids : List ℕ := [254, 255, 256, 257, 258, 259]

def metaChkCh2BNoneL (m : V10NodeMeta) : Bool :=
  !(ch2BNoneLCids.contains m.canonId) || m.flL == .none

theorem metaChkCh2BNoneL_all : v10ExpectedRows.all metaChkCh2BNoneL = true := by decide

lemma ch2BCanon_noneL {rf : Bool} {Lm Rm cid : ℕ} (h : ch2BCanon false rf Lm Rm = some cid) :
    ch2BNoneLCids.contains cid = true :=
  (v10Lookup_spec (P := fun c => ch2BNoneLCids.contains c = true) (Q := fun _ _ => True) h
    (by cases rf <;> decide)).1

/-- A mergeable incoming junction forces the left-free `ch2B` classes. -/
lemma ch2B_lf_of_mergeable {tR : FlankTagV9} {n : ℕ} (hn : n < 510) {lf rf : Bool} {Lm Rm : ℕ}
    (hc : ch2BCanon lf rf Lm Rm = some (v10DPCanon n))
    (hmg : FlankTagV9.mergeable tR (V10ExpectedMeta n).flL.tag = true) : lf = true := by
  by_contra hlf
  have hlf' : lf = false := by simpa using hlf
  subst hlf'
  have hcon : ch2BNoneLCids.contains (V10ExpectedMeta n).canonId = true := ch2BCanon_noneL hc
  have hrow := meta_all_of_rows metaChkCh2BNoneL_all hn
  unfold metaChkCh2BNoneL at hrow
  rw [hcon] at hrow
  simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at hrow
  rw [hrow] at hmg
  cases tR <;> simp [V10FlankMeta.tag, FlankTagV9.mergeable] at hmg

lemma ch2B_col_st3 {r : Fin (numIntervals C)} {Lm : ℕ} (hS : CleanStrip C r)
    (hD : Lm + 3 ≤ intLen C r) (hcol3 : Col3At C r Lm) : v10ColState C r (Lm + 1) = .st3 :=
  (v10ColState_st3_iff hS (by omega : 1 ≤ Lm + 1) (by omega)).mpr (by
    have hle := v10Upper_card_le_three hS (by omega : 1 ≤ Lm + 1) (by omega)
    have hge := hcol3.2.2; rw [v10Upper_succ] at hle ⊢; omega)

/-- The final post node is a certificate target of its canonical id. -/
lemma ch2B_tgt_mem {lf rf : Bool} {Lm Rm cid : ℕ} {p1x : Bool} {s : FrozenState}
    (hlt : CertRuleCh2B.ch2B_gidPost Lm Rm lf p1x s < CertRuleCh2B.ch2B_NG)
    (hLm : Lm ≤ 19) (hRm : Rm ≤ 19) (hcnt : Cap2CntInv s) (hag : -1 ≤ s.age)
    (hrf : rf = (decide (2 ≤ Rm) && decide (s.prev = .st2) &&
      (decide (3 ≤ Rm) || decide (2 ≤ s.age))))
    (hcid : ch2BCanon lf rf Lm Rm = some cid) :
    CertRuleCh2B.ch2B_gidPost Lm Rm lf p1x s ∈ CertRuleCh2B.ch2B_tgtNodes.get (cid - 254) := by
  obtain ⟨hph, hlmE, hrmE, hlfE, _, hsE⟩ := CertRuleCh2B.ch2B_decode_post hlt hLm hRm hcnt hag
  have htc := CertRuleCh2B.ch2B_tgt_complete hlt
  unfold CertRuleCh2B.ch2B_checkTgtOne at htc
  simp only [hph, hlmE, hrmE, hlfE, ← hsE, beq_self_eq_true, ↓reduceIte] at htc
  have hrf' : CertRuleCh2B.ch2B_rfOf Rm (stripLB s) = rf := by
    rw [hrf]; unfold CertRuleCh2B.ch2B_rfOf stripLB
    have hiff : (2 ≤ min s.age 2) ↔ (2 ≤ s.age) := by omega
    simp only [decide_eq_decide.mpr hiff]
  rw [hrf', hcid] at htc
  simp only [Bool.and_eq_true] at htc
  simpa using htc.1

/-- The `Rm = 2`, last column `.st2`, `age < 2`, uncovered-`rf = false` post node is a close node. -/
lemma ch2B_close_mem {lf : Bool} {Lm : ℕ} {p1x : Bool} {s : FrozenState}
    (hlt : CertRuleCh2B.ch2B_gidPost Lm 2 lf p1x s < CertRuleCh2B.ch2B_NG)
    (hLm : Lm ≤ 19) (hcnt : Cap2CntInv s) (hag : -1 ≤ s.age)
    (hprev : s.prev = .st2) (hage : s.age < 2) (hmiss : ch2BCanon lf false Lm 2 = none) :
    CertRuleCh2B.ch2B_gidPost Lm 2 lf p1x s ∈ CertRuleCh2B.ch2B_closeNodes := by
  obtain ⟨hph, hlmE, hrmE, hlfE, _, hsE⟩ :=
    CertRuleCh2B.ch2B_decode_post hlt hLm (by omega) hcnt hag
  have htc := CertRuleCh2B.ch2B_tgt_complete hlt
  unfold CertRuleCh2B.ch2B_checkTgtOne at htc
  simp only [hph, hlmE, hrmE, hlfE, ← hsE, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at htc
  have h2 := htc.2
  have hp : (stripLB s).prev = .st2 := hprev
  have ha : (stripLB s).age < 2 := by
    change min s.age 2 < 2; omega
  rw [hmiss] at h2
  simp only [hp, beq_self_eq_true, decide_eq_true ha, Option.isNone_none] at h2
  simpa using h2

variable {nodeGeom : ℕ → GeomBlockSpec} {I em : Fin (numIntervals C) → ℕ}
  {r0 : Fin (numIntervals C)} {rule : RuleSpec}
  {t eid pid_in pid_out em_in em_out : ℕ} {is_first : Bool}

/-- **Family 5 (`Ch2B`).** -/
theorem step_ch2B
    (X : StepCtx C nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
    {r : Fin (numIntervals C)} (hr : r = cycShift (numIntervals_pos C) r0 t)
    {lf rf : Bool} {Lm Rm : ℕ}
    (hcid : ch2BCanon lf rf Lm Rm = some (v10DPCanon (rule.nodes[t]'X.ht)))
    (hS : CleanStrip C r) (hD : intLen C r = Lm + Rm + 3)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hcol3 : Col3At C r Lm) (hfirst : ∀ m < Lm, v10ColState C r (m + 1) ≠ .st3)
    (hch2b : Ch2BMatchesV2 C r lf rf Lm Rm)
    (hlfF : lf = true → 2 ≤ Lm ∧ LFreeAt C r) :
    StepGoal C nodeGeom r0 rule t pid_in pid_out em_in em_out := by
  obtain ⟨hisCid, hLm19, hRm19, hRmLim⟩ := ch2BCanon_bounds hcid
  have hcid0 : v10DPCanon (rule.nodes[t]'X.ht) ≠ 0 := by
    intro h0; rw [h0] at hisCid; exact absurd hisCid (by decide)
  have hlf : em_in = 1 → LFreeAt C r ∧ v10ColState C r 1 = .st2 := by
    intro h1
    have hj := (X.em1_in h1).2
    have hlft := ch2B_lf_of_mergeable X.node_lt hcid hj.2.2.2.2.2.2.2
    obtain ⟨hLm2, hLF⟩ := hlfF hlft
    refine ⟨hLF, c01_col_st2_of_card ?_ (hfirst 0 (by omega))⟩
    rw [v10Upper_succ]; exact hLF.2.2
  obtain ⟨hiid, hpin, hem, hfirstE, A, hpo, hall⟩ :=
    CertRuleCh2B.ch2B_edge_sound X.heid X.hspec hisCid
  have hc1 := effectiveFirst_ne_st1L (v10ColState C r 1)
  have hg0 : (if effectiveFirst (v10ColState C r 1) = .st3
        then CertRuleCh2B.ch2B_gidPost 0 0 false false (frozenInit .st3)
        else CertRuleCh2B.ch2B_gidPre 1 (frozenInit (effectiveFirst (v10ColState C r 1)))) <
      CertRuleCh2B.ch2B_NG := by
    rcases hJ : poolGet pid_in with ⟨Jp, tl⟩
    cases Jp with
    | std P13 => exact (CertRuleCh2B.ch2B_init_std hiid (hpin.symm ▸ hJ) _ hc1).1
    | m1 P14 => exact (CertRuleCh2B.ch2B_init_m1 hiid (hpin.symm ▸ hJ) _ hc1).1
  have hinitS : ∀ P13 : List DP13, (poolGet pid_in).1 = .std P13 →
      poolLeBool DP10.leBool ((CertRuleCh2B.ch2B_table (CertRuleCh2B.ch2B_edgeIid.get eid)).poolAt
          (if effectiveFirst (v10ColState C r 1) = .st3
            then CertRuleCh2B.ch2B_gidPost 0 0 false false (frozenInit .st3)
            else CertRuleCh2B.ch2B_gidPre 1 (frozenInit (effectiveFirst (v10ColState C r 1)))))
        (poolInitRunFromFrontier (poolGet pid_in).2 (poolGet pid_in).2
          (effectiveFirst (v10ColState C r 1)).hasL (effectiveFirst (v10ColState C r 1)).qExt
          (poolPrepNonM1 (poolGet pid_in).2 true (t == 0) em_in P13)) = true := by
    intro P13 hJp
    have hpin' : poolGet (CertRuleCh2B.ch2B_inpPin.get (CertRuleCh2B.ch2B_edgeIid.get eid)) =
        (.std P13, (poolGet pid_in).2) := by rw [hpin, ← hJp]
    have h := (CertRuleCh2B.ch2B_init_std hiid hpin' _ hc1).2
    rw [hem, hfirstE, X.hfirst] at h
    exact h
  have hinitM : ∀ P14, (poolGet pid_in).1 = JuncPool.m1 P14 →
      poolLeBool DP10.leBool ((CertRuleCh2B.ch2B_table (CertRuleCh2B.ch2B_edgeIid.get eid)).poolAt
          (if effectiveFirst (v10ColState C r 1) = .st3
            then CertRuleCh2B.ch2B_gidPost 0 0 false false (frozenInit .st3)
            else CertRuleCh2B.ch2B_gidPre 1 (frozenInit (effectiveFirst (v10ColState C r 1)))))
        (poolInitRunFromM1 (decide (em_in = 2))
          (effectiveFirst (v10ColState C r 1)).hasL (decide (v10ColState C r 1 = .st2))
          (effectiveFirst (v10ColState C r 1)).qExt
          (if v10ColState C r 1 = .st2 then 1 else 2) P14) = true := by
    intro P14 hJp
    have hpin' : poolGet (CertRuleCh2B.ch2B_inpPin.get (CertRuleCh2B.ch2B_edgeIid.get eid)) =
        (.m1 P14, (poolGet pid_in).2) := by rw [hpin, ← hJp]
    have h := (CertRuleCh2B.ch2B_init_m1 hiid hpin' _ hc1).2
    rw [hem] at h
    simp only [effectiveFirst_st2_iff] at h
    exact h
  by_cases hD4 : 4 ≤ intLen C r
  · have hch2b' : Ch2BMatches C r lf
        (decide (2 ≤ Rm) && decide (v10ColState C r (intLen C r - 2) = .st2)) Lm Rm :=
      ⟨hch2b.1, hch2b.2.1, hch2b.2.2.1, hch2b.2.2.2.1, rfl⟩
    obtain ⟨T, ctrl, p1x, hTok, hTpool, hc0, hstep, hfin, hcL, hltL, hcntF, hagF, hprevF, hageF⟩ :=
      ch2B_run hS hD hD4 hT hcol3 hfirst hch2b' hLm19 hRm19 hRmLim
        (CertRuleCh2B.ch2B_edgeIid.get eid) hg0
    have hmem := ch2B_tgt_mem hltL hLm19 hRm19 hcntF hagF
      (by rw [decide_eq_decide.mpr hprevF, hageF]; exact hch2b.2.2.2.2) hcid
    have hex := hall _ hmem
    obtain ⟨_, hlmE, hrmE, _, _, hsE⟩ :=
      CertRuleCh2B.ch2B_decode_post hltL hLm19 hRm19 hcntF hagF
    simp only [hlmE, hrmE, ← hsE] at hex
    have hex := hex hltL
    have hm2 : decide (1 ≤ Lm + Rm) = true := decide_eq_true (by omega)
    rw [hm2] at hex
    refine step_clean_ctrl X hr hS (by omega) hT hcid0 hlf (cap := 2) T hTok ctrl hstep
      (fun _ => hfin) hpo
      (fun P13 hJp => ⟨fun h3 => absurd h3 (by omega), fun _ => by
        rw [hc0, hTpool _ hg0]; exact hinitS P13 hJp⟩)
      (fun P14 hJp => ⟨fun h3 => absurd h3 (by omega), fun _ => by
        rw [hc0, hTpool _ hg0]; exact hinitM P14 hJp⟩)
      (fun _ => ?_)
    rw [hcL, hTpool _ hltL]
    exact hex
  · have hLm0 : Lm = 0 := by omega
    have hRm0 : Rm = 0 := by omega
    subst hLm0; subst hRm0
    have hcol1 : v10ColState C r 1 = .st3 := ch2B_col_st3 hS (by omega) hcol3
    have hlfv : lf = false := by have h := hch2b.2.2.2.1; simpa using h
    have hrfv : rf = false := by have h := hch2b.2.2.2.2; simpa using h
    subst hlfv; subst hrfv
    have hc1e : effectiveFirst (v10ColState C r 1) = .st3 := by rw [hcol1]; rfl
    simp only [hc1e, ↓reduceIte] at hg0 hinitS hinitM
    have hcnt0 : Cap2CntInv (frozenInit .st3) := by simp [frozenInit, V10ColState.is3, Cap2CntInv]
    have hag0 : -1 ≤ (frozenInit V10ColState.st3).age := by simp [frozenInit]
    have hmem := ch2B_tgt_mem hg0 (by omega) (by omega) hcnt0 hag0 (by simp) hcid
    have hex := hall _ hmem
    obtain ⟨_, hlmE, hrmE, _, _, hsE⟩ :=
      CertRuleCh2B.ch2B_decode_post hg0 (by omega) (by omega) hcnt0 hag0
    simp only [hlmE, hrmE, ← hsE] at hex
    have hex := hex hg0
    refine step_clean_ctrl X hr hS (by omega) hT hcid0 hlf (cap := 2)
      (CertRuleCh2B.ch2B_table (CertRuleCh2B.ch2B_edgeIid.get eid)) (CertRuleCh2B.ch2B_closedOK _)
      (fun _ => 0) (fun k hk => absurd hk (by omega)) (fun h4 => absurd h4 (by omega)) hpo
      (fun P13 hJp => ⟨fun _ => ⟨(CertRuleCh2B.ch2B_table (CertRuleCh2B.ch2B_edgeIid.get eid)).poolAt
          (CertRuleCh2B.ch2B_gidPost 0 0 false false (frozenInit .st3)), ?_, ?_⟩,
        fun h4 => absurd h4 (by omega)⟩)
      (fun P14 hJp => ⟨fun _ => ⟨(CertRuleCh2B.ch2B_table (CertRuleCh2B.ch2B_edgeIid.get eid)).poolAt
          (CertRuleCh2B.ch2B_gidPost 0 0 false false (frozenInit .st3)), ?_, ?_⟩,
        fun h4 => absurd h4 (by omega)⟩)
      (fun h4 => absurd h4 (by omega))
    · rw [hc1e]; exact hinitS P13 hJp
    · rw [hc1e]; exact hex
    · rw [hc1e]; exact hinitM P14 hJp
    · rw [hc1e]; exact hex

/-- **The residual single-interval `ch2B` witness (`Rm = 2`, `age < 2`) is impossible.** -/
theorem not_ch2BRm2AgeLt2Close (C : OuterBoundary M.X) (r : Fin (numIntervals C)) :
    ¬ Ch2BRm2AgeLt2Close C r := by
  rintro ⟨lf, Lm, hS, hD, hT, hcol3, hfirst, hch2b, hst2, hage, hmiss⟩
  have hD' : intLen C r = Lm + 2 + 3 := by omega
  have hst3 := ch2B_col_st3 hS (by omega) hcol3
  cases hcan : ch2BCanon lf true Lm 2 with
  | none =>
    exact not_singleIntervalRefutedStrict C r
      ⟨SingleIntervalRefuted.ch2B lf true Lm 2 hS hD' hT hcol3 hfirst hch2b hcan,
        fun _ _ hno3 _ => absurd hst3 (hno3 Lm (by omega))⟩
  | some cid =>
    obtain ⟨_, hLm19, _, hRmLim⟩ := ch2BCanon_bounds hcan
    have hD4 : 4 ≤ intLen C r := by omega
    have hc1 := effectiveFirst_ne_st1L (v10ColState C r 1)
    have hpin0 : poolGet (CertRuleCh2B.ch2B_inpPin.get 0) = (.std [DP13.initP0 1], false) := by
      have h0 : CertRuleCh2B.ch2B_inpPin.get 0 = 0 := by decide
      rw [h0]; rfl
    obtain ⟨hg0, hinit⟩ := CertRuleCh2B.ch2B_init_std (iid := 0) (by decide) hpin0 _ hc1
    have hf0 : CertRuleCh2B.ch2B_inpFirst.get 0 = true := by decide
    have he0 : CertRuleCh2B.ch2B_inpEm.get 0 = 0 := by decide
    rw [hf0, he0] at hinit
    obtain ⟨T, ctrl, p1x, hTok, hTpool, hc0, hstep, hfin, hcL, hltL, hcntF, hagF, hprevF, hageF⟩ :=
      ch2B_run hS hD' hD4 hT hcol3 hfirst hch2b hLm19 (by omega) hRmLim 0 hg0
    have hcm := ch2B_close_mem hltL hLm19 hcntF hagF (hprevF.mpr hst2)
      (by rw [hageF]; exact hage) hmiss
    have hcl := CertRuleCh2B.ch2B_close_rm2_age_lt2 hltL hcm
    obtain ⟨_, hlmE, hrmE, _, _, hsE⟩ :=
      CertRuleCh2B.ch2B_decode_post hltL hLm19 (by omega) hcntF hagF
    simp only [hlmE, hrmE, ← hsE] at hcl
    have hm2 : decide (1 ≤ Lm + 2) = true := decide_eq_true (by omega)
    rw [hm2] at hcl
    have hg := single_ruleWindowGeom (C := C) (r := r) (by omega)
      (cleanStrip_intTEff_nonneg hS (by omega))
      (by have hd := ddeg_pos; push_cast at hT ⊢; linarith)
      (cleanStrip_intervalFlags hS (by omega))
    exact clean_v10_refute_single_ctrl hg (single_windowChordFree true true) rfl (fun _ => rfl)
      (fun h => by simp [singleRule] at h) (fun h => by simp [singleRule] at h)
      rfl rfl (by simpa [cycShift_zero_eq] using hS) (by simp only [cycShift_zero_eq]; omega)
      (by simpa [cycShift_zero_eq] using hReal_le_three_of_lt_1200 hS (by omega) hT)
      (cap := 2) T hTok ctrl
      (fun k hk => by
        simp only [cycShift_zero_eq] at hk ⊢
        exact hstep k hk)
      (fun _ => by
        simp only [cycShift_zero_eq]
        exact hfin)
      CertRuleCh2B.ch2B_close0Pool CertRuleCh2B.ch2B_close0Pool_ok
      ⟨fun h3 => by simp only [cycShift_zero_eq] at h3; omega,
       fun _ => by
        simp only [cycShift_zero_eq, singleRule, List.getD_eq_getElem?_getD]
        rw [hc0, hTpool _ hg0]; exact hinit⟩
      (fun _ => by
        simp only [cycShift_zero_eq]
        show poolLeBool DP13.leBool CertRuleCh2B.ch2B_close0Pool (poolExtractRunToFrontier true
          (c2SF C r).prevPrev.hasR (c2SF C r).prev.hasR (c2SF C r).prev.hasL (c2SF C r).merged
          (c2SF C r).prev.is3 false 0 (T.poolAt (ctrl (intLen C r - 4 + 1)))) = true
        rw [hcL, hTpool _ hltL]; exact hcl)

end Ch2BStep

end Erdos1066.Lower19_72.OuterClassify
