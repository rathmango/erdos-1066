module

public import Erdos1066.Lower19_72_OuterIntraSep
public import Erdos1066.Lower19_72_OuterDispatch

@[expose] public section

/-!
# Defect Corner & Endpoint Step Bridges with Complement Coverage (`19 / 72`)

Fully proved bridge layer (no placeholders, no compiled-evaluation shortcuts, no new axioms) on top
of `OuterIntraSep` and `OuterDispatch` for the non-clean ("defect") parts of a non-`M1` interval.

1. **Section 1 (complement coverage of corner frontiers):** `Open6Compl`, `MidNtCompl` (mirroring
   `OuterStripRun.RunCompl`), their one-line neighbor-coverage discharges, and the two `L4 = 0`
   `Open6` entries `open6Compl_of_frontier_L0` / `open6Compl_of_m1_L0` after zero-cost complement
   charging.
2. **Section 2 (`mid5` / `midnt` corners):** `mid5_corner_compl`, `midnt_stepA_compl`,
   `midnt_toRun_compl`, `midnt_toR0_finish`: the `OuterColSteps` / `OuterRunBridge` corner bridges
   with the `hclose_cov` obligations reduced to the reserved / processed neighbors only, and with
   complement coverage and ownership (`OwnedBefore … (blockOf la (t + 1))`) propagated.
3. **Section 3 (plain defect steps):** the `PlainW` reserved set / `PlainMid` invariant,
   `left_defect_step0_std`, `plain_step_mid`, `right_defect_stepLast_finish`, their composition
   `plain_chain` / `plain_defect_exec` (any length `D ≥ 2`) with the junction-level wrappers
   `plain_defect_exec_std` / `plain_defect_exec_m1`, the stand-alone `M1`-entry step
   `left_defect_step0_m1`, and the canonical reserved set `plainW_of_future`.

Remaining explicit inputs of Section 3: the static degree-type bounds `hext` (in `plainK` form),
the adjacent-apex distinctness `hapex`, and a reserved set `W` with `PlainW` (reduced by
`plainW_of_future` to the 2-hop separation of the extra reserved vertices) containing every
future-selectable neighbor of `p_D` (`hW_fut`).
-/

namespace Erdos1066.Lower19_72.OuterMidCorner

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
open Erdos1066.Lower19_72.DPRun (DP10 RunFrontier SoundDP10 RunColStep insOpt insOpt_subset notMem_insOpt)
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
open Erdos1066.Lower19_72.OuterGeomBridge
open Erdos1066.Lower19_72.OuterWindowExec
open Erdos1066.Lower19_72.OuterWindowSteps
open Erdos1066.Lower19_72.OuterWindowTrans
open Erdos1066.Lower19_72.OuterColSteps
open Erdos1066.Lower19_72.OuterStripExec
open Erdos1066.Lower19_72.OuterStripRun
open Erdos1066.Lower19_72.OuterIntraSep
open Erdos1066.Lower19_72.OuterDispatch

private lemma mem_insOpt_iff {o : Option Plane} {s : Finset Plane} {x : Plane} :
    x ∈ insOpt o s ↔ o = some x ∨ x ∈ s := by
  classical
  cases o with
  | none => simp [insOpt]
  | some v => simp [insOpt, eq_comm]

private lemma mem_deferred_iff {M : MinimalCounterexample19_72} (F : Frontier M) (x : Plane) :
    x ∈ F.deferred ↔ x = F.pCur ∨ F.qCur = some x ∨ F.sCur = some x := by
  classical
  unfold Frontier.deferred
  cases hq : F.qCur <;> cases hs : F.sCur <;> simp [eq_comm, or_comm, or_left_comm]

private lemma mem_runDeferred_iff {M : MinimalCounterexample19_72} (F : RunFrontier M) (x : Plane) :
    x ∈ runDeferred F ↔
      x = F.pPrev ∨ x = F.qPrev ∨ F.tPrev = some x ∨ F.sPrev = some x ∨ F.rCur = some x ∨ F.rNext = some x := by
  classical
  simp [runDeferred, mem_insOpt_iff]

private lemma mem_open6Deferred_iff {M : MinimalCounterexample19_72} {L4_is_zero : Bool}
    (F : Open6Frontier M L4_is_zero) (x : Plane) :
    x ∈ open6Deferred F ↔ x = F.pM ∨ F.qM = some x ∨ F.sM = some x := by
  classical
  simp [open6Deferred, mem_insOpt_iff]

/-! ## Section 1: Complement Coverage of `Open6Frontier` / `MidNtFrontier` & `L4 = 0` Entries -/

/-- Complement coverage of an `Open6Frontier` outside the reserved (still unprocessed) set `W`:
every vertex of `M.X` that is neither reserved, processed, nor deferred is charged. -/
def Open6Compl {M : MinimalCounterexample19_72} {L4_is_zero : Bool}
    (F : Open6Frontier M L4_is_zero) (W : Finset Plane) : Prop :=
  ∀ v ∈ M.X, v ∉ W → v ∉ F.proc → v ∉ open6Deferred F → v ∈ F.charged

/-- Complement coverage of a `MidNtFrontier` outside the reserved set `W`. -/
def MidNtCompl {M : MinimalCounterexample19_72} (F : MidNtFrontier M) (W : Finset Plane) : Prop :=
  ∀ v ∈ M.X, v ∉ W → v ∉ F.proc → v ≠ F.pA → v ≠ F.wA → v ∈ F.charged

/-- `Open6Compl` is monotone in the reserved set. -/
theorem Open6Compl.mono {M : MinimalCounterexample19_72} {L4_is_zero : Bool}
    {F : Open6Frontier M L4_is_zero} {W W' : Finset Plane}
    (h : Open6Compl F W) (hsub : W ⊆ W') : Open6Compl F W' :=
  fun v hvX hvW hvP hvD => h v hvX (fun hw => hvW (hsub hw)) hvP hvD

/-- `MidNtCompl` is monotone in the reserved set. -/
theorem MidNtCompl.mono {M : MinimalCounterexample19_72} {F : MidNtFrontier M} {W W' : Finset Plane}
    (h : MidNtCompl F W) (hsub : W ⊆ W') : MidNtCompl F W' :=
  fun v hvX hvW hvP hvA hvw => h v hvX (fun hw => hvW (hsub hw)) hvP hvA hvw

/-- **Coverage Discharge from `Open6Compl`:** to cover all unit neighbors of `x` by a target `U`
containing `F.charged` and `open6Deferred F`, only the reserved / processed neighbors matter. -/
theorem unitNbs_subset_of_open6Compl {M : MinimalCounterexample19_72} {L4_is_zero : Bool}
    {F : Open6Frontier M L4_is_zero} {W : Finset Plane} (hcompl : Open6Compl F W)
    {x : Plane} {U : Finset Plane}
    (hch : F.charged ⊆ U) (hdef : open6Deferred F ⊆ U)
    (hknown : ∀ v ∈ unitNbs M.X x, v ∈ W ∨ v ∈ F.proc → v ∈ U) :
    unitNbs M.X x ⊆ U := by
  intro v hv
  by_cases h : v ∈ W ∨ v ∈ F.proc
  · exact hknown v hv h
  · by_cases hd : v ∈ open6Deferred F
    · exact hdef hd
    · exact hch (hcompl v (Finset.mem_filter.mp hv).1 (fun hw => h (Or.inl hw))
        (fun hp => h (Or.inr hp)) hd)

/-- **Coverage Discharge from `MidNtCompl`:** only the reserved / processed neighbors matter. -/
theorem unitNbs_subset_of_midNtCompl {M : MinimalCounterexample19_72}
    {F : MidNtFrontier M} {W : Finset Plane} (hcompl : MidNtCompl F W)
    {x : Plane} {U : Finset Plane}
    (hch : F.charged ⊆ U)
    (hknown : ∀ v ∈ unitNbs M.X x, v ∈ W ∨ v ∈ F.proc → v ∈ U) :
    unitNbs M.X x ⊆ U := by
  intro v hv
  by_cases h : v ∈ W ∨ v ∈ F.proc
  · exact hknown v hv h
  · have hvP : v ∉ F.proc := fun hp => h (Or.inr hp)
    exact hch (hcompl v (Finset.mem_filter.mp hv).1 (fun hw => h (Or.inl hw)) hvP
      (fun he => hvP (he ▸ F.hpA_mem)) (fun he => hvP (he ▸ F.hwA_mem)))

/-- Block index of interval `t` is a valid index of `ruleBlocks`. -/
lemma blockOf_lt_length (nodeGeom : Nat → GeomBlockSpec) {rule : RuleSpec} {t : Nat}
    (ht : t < rule.nodes.length) :
    blockOf rule.la t < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length := by
  rw [ruleBlocks_length]; by_cases h1 : rule.la = 1 <;> simp [blockOf, h1] <;> omega

/-- `blockOf la (t + 1) = blockOf la t + 1`. -/
lemma blockOf_succ (la t : Nat) : blockOf la (t + 1) = blockOf la t + 1 := by
  by_cases h1 : la = 1 <;> simp [blockOf, h1]

/-- **Neighbor Cover of the Pre-Body Junction Vertex:** in a `PreBodyStd` frontier the neighbors of
`F.pCur = p_0` are `p_1`, the outgoing apex `q_0` (iff `t0 = true`), or already charged/deferred. -/
theorem preBodyStd_pCur_nbs {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : Nat} (ht : t < rule.nodes.length)
    {F0 : Frontier M} (hpre : PreBodyStd C nodeGeom r0 rule t F0) :
    let iCur := deg3Idx C (cycShift (numIntervals_pos C) r0 t)
    ∀ v ∈ unitNbs M.X F0.pCur,
      v = C.poly.v (C.poly.next iCur) ∨
      ((nodeGeom (rule.nodes[t]'ht)).t0 = true ∧
        v = qInt (C.poly.v iCur) (C.poly.v (C.poly.next iCur))) ∨
      v ∈ F0.charged ∪ F0.deferred := by
  intro iCur v hv
  cases ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 with
  | false =>
    rcases Finset.mem_insert.mp (hpre.hpCur_cov ht ht0 hv) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  | true =>
    have htri : isTriEdge M.X C iCur := (hg.hmatch t ht).2.2.2.2.2.1 ht0
    have hnbs := (deg3_unitNbs_of_tri_out C iCur (deg3Idx_deg C _) htri).2.2.2.2
    rw [hpre.hcov.hpCur, hnbs] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Finset.mem_union_left _ hpre.hcov.hpPrev_ch))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)

/-- The `Open6Frontier M true` produced by `frontierToOpen6L0` (same literal as
`DPCorner.SoundDP6.frontierToOpen6L0`, with `charged` exposed). -/
noncomputable def open6OfFrontierL0 {M : MinimalCounterexample19_72} (F : Frontier M) :
    Open6Frontier M true := by
  classical
  exact
    { proc := F.proc
      hproc_sub := F.hproc_sub
      charged := match F.sCur with | some u => insert u F.charged | none => F.charged
      hcharged_sub := by
        cases hs : F.sCur with
        | none => exact F.hcharged_sub
        | some u => exact Finset.insert_subset (F.hs_sub u hs).1 F.hcharged_sub
      pM := F.pCur
      hpM_mem := F.hp_mem
      hpM_not_ch := by
        cases hs : F.sCur with
        | none => exact F.hp_not_ch
        | some u => rw [Finset.mem_insert]; push Not; exact ⟨fun h => (F.hs_sub u hs).2.1 (h ▸ F.hp_mem), F.hp_not_ch⟩
      qM := F.qCur
      hqM_spec := fun q hq => by
        refine ⟨(F.hq_sub q hq).1, ?_, fun h => (F.hq_sub q hq).2.1 (h ▸ F.hp_mem), (F.hq_sub q hq).2.1⟩
        cases hs : F.sCur with
        | none => exact (F.hq_sub q hq).2.2
        | some u => rw [Finset.mem_insert]; push Not; exact ⟨F.hqs_ne q u hq hs, (F.hq_sub q hq).2.2⟩
      sM := none
      hsM_spec := fun _ h => by cases h }

lemma mem_open6OfFrontierL0_charged {M : MinimalCounterexample19_72} (F : Frontier M) (v : Plane) :
    v ∈ (open6OfFrontierL0 F).charged ↔ v ∈ F.charged ∨ F.sCur = some v := by
  classical
  change v ∈ (match F.sCur with | some u => insert u F.charged | none => F.charged) ↔ _
  cases hs : F.sCur with
  | none => simp
  | some u => simp [eq_comm, or_comm]

/-- **`L4 = 0` `Open6` Entry from a Standard Pre-Body Frontier (`open6Compl_of_frontier_L0`):**
complement-charges `M.X \ W` at zero cost (`outer_complCharge13`) and converts the frontier into
`Open6Frontier M true` (`frontierToOpen6L0`), for BOTH `t0 = false` and `t0 = true`. The reserved
set `W` only has to contain `p_1` and (iff `t0 = true`) the outgoing apex `q_0`. -/
theorem open6Compl_of_frontier_L0 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : Nat} (ht : t < rule.nodes.length)
    {F0 : Frontier M} {P : List DP13}
    (hpre : PreBodyStd C nodeGeom r0 rule t F0) (hP : SoundPool13 F0 P)
    (qa_in : Bool) (hqa : F0.qCur.isSome = qa_in)
    (W : Finset Plane)
    (hpN_W : C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 t))) ∈ W)
    (hqN_W : (nodeGeom (rule.nodes[t]'ht)).t0 = true →
      qInt (C.poly.v (deg3Idx C (cycShift (numIntervals_pos C) r0 t)))
        (C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 t)))) ∈ W) :
    ∃ F' : Open6Frontier M true,
      F'.proc = F0.proc ∧ F'.pM = F0.pCur ∧ F'.qM = F0.qCur ∧ F'.sM = none ∧
      F0.charged ⊆ F'.charged ∧
      (∀ v ∈ F'.charged, v ∈ F0.charged ∨ F0.sCur = some v ∨
        (v ∈ M.X ∧ v ∉ W ∧ v ∉ F0.proc ∧ v ∉ F0.deferred)) ∧
      Open6Cov C F' (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) ∧
      Open6Compl F' W ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t) F'.proc ∧
      SoundPool6 F' (poolFrontierToOpen6L0 qa_in P) := by
  classical
  have hpCur : unitNbs M.X F0.pCur ⊆ W ∪ F0.charged ∪ F0.deferred := by
    intro v hv
    rcases preBodyStd_pCur_nbs hg ht hpre v hv with rfl | ⟨ht0, rfl⟩ | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hpN_W)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hqN_W ht0))
    · rcases Finset.mem_union.mp h with hc | hd
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hc)
      · exact Finset.mem_union_right _ hd
  obtain ⟨F1, h1p, h1ch, h1pc, h1q, h1s, h1pre, hcov1, hP1, hcompl1⟩ :=
    outer_complCharge13 C hpre.hcov hP hpre.hpre_empty W hpCur
  have hqa1 : F1.qCur.isSome = qa_in := by rw [h1q]; exact hqa
  refine ⟨open6OfFrontierL0 F1, h1p, h1pc, h1q, rfl, ?_, ?_, ⟨hcov1.hpCur, ?_, ?_⟩, ?_, ?_,
    SoundPool6.paretoMap_from13 (fun d hd => SoundDP6.frontierToOpen6L0 qa_in hqa1 hd) hP1⟩
  · intro v hv
    exact (mem_open6OfFrontierL0_charged F1 v).mpr (Or.inl (by rw [h1ch]; exact Finset.mem_union_left _ hv))
  · intro v hv
    rcases (mem_open6OfFrontierL0_charged F1 v).mp hv with hc | hs
    · rw [h1ch] at hc
      rcases Finset.mem_union.mp hc with hc0 | hE
      · exact Or.inl hc0
      · obtain ⟨hvX, hn⟩ := Finset.mem_sdiff.mp hE
        simp only [Finset.mem_union, not_or] at hn
        exact Or.inr (Or.inr ⟨hvX, hn.1.1.1, hn.1.1.2, hn.2⟩)
    · exact Or.inr (Or.inl (h1s ▸ hs))
  · exact (mem_open6OfFrontierL0_charged F1 _).mpr (Or.inl hcov1.hpPrev_ch)
  · intro x hx hxp _ v hv
    rcases Finset.mem_union.mp (hcov1.hcov_inner x hx hxp hv) with hcd | hpre'
    · rcases Finset.mem_union.mp hcd with hc | hd
      · exact Finset.mem_union_left _ ((mem_open6OfFrontierL0_charged F1 v).mpr (Or.inl hc))
      · rcases (mem_deferred_iff F1 v).mp hd with rfl | hq | hs
        · exact Finset.mem_union_right _ ((mem_open6Deferred_iff _ _).mpr (Or.inl rfl))
        · exact Finset.mem_union_right _ ((mem_open6Deferred_iff _ _).mpr (Or.inr (Or.inl hq)))
        · exact Finset.mem_union_left _ ((mem_open6OfFrontierL0_charged F1 v).mpr (Or.inr hs))
    · rw [h1pre] at hpre'; cases hpre'
  · intro v hvX hvW hvP hvD
    rcases Finset.mem_union.mp (hcompl1 v hvX hvW hvP) with hc | hd
    · exact (mem_open6OfFrontierL0_charged F1 v).mpr (Or.inl hc)
    · rcases (mem_deferred_iff F1 v).mp hd with rfl | hq | hs
      · exact absurd ((mem_open6Deferred_iff _ _).mpr (Or.inl rfl)) hvD
      · exact absurd ((mem_open6Deferred_iff _ _).mpr (Or.inr (Or.inl hq))) hvD
      · exact (mem_open6OfFrontierL0_charged F1 v).mpr (Or.inr hs)
  · change OwnedBefore C _ _ _ _ F1.proc
    rw [h1p]; exact hpre.hown

/-- **`L4 = 0` `Open6` Entry from an `M1` Output Frontier (`open6Compl_of_m1_L0`):**
at a `t0 = true` junction reached through an `M1` edge, complement-charges `M.X \ W` at zero cost
(`outer_complChargeM1Out`) and converts into `Open6Frontier M true` (`m1OutToOpen6L0`) with
`qM = q_0`. All freshness side conditions are discharged from `WinInv2`. -/
theorem open6Compl_of_m1_L0 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = true)
    {Fm : M1OutFrontier M} {P : List DP14} {em_in : Nat}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.m1 Fm))
    (W : Finset Plane)
    (hpN_W : C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 t))) ∈ W) :
    ∃ F' : Open6Frontier M true,
      F'.proc = Fm.proc ∧ F'.pM = Fm.pCur ∧
      F'.qM = some (qInt (C.poly.v (deg3Idx C (cycShift (numIntervals_pos C) r0 t)))
        (C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 t))))) ∧
      F'.sM = none ∧
      (∀ v ∈ F'.charged, v ∈ Fm.charged ∨ Fm.qLeft = some v ∨
        (v ∈ M.X ∧ v ∉ W ∧ v ∉ Fm.proc ∧ v ∉ unitNbs M.X Fm.pCur)) ∧
      Open6Cov C F' (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) ∧
      Open6Compl F' W ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t) F'.proc ∧
      SoundPool6 F' (poolM1OutToOpen6L0 P) := by
  classical
  let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
  let i₀ := winBaseIdx C r0 rule.la
  let off := winOffExt C r0 rule.la rule.nodes.length
  let b := blockOf rule.la t
  let r := cycShift (numIntervals_pos C) r0 t
  let iCur := deg3Idx C r
  let pN := C.poly.v (C.poly.next iCur)
  let qB := qInt (C.poly.v iCur) pN
  have hb_lt : b < blocks.length := blockOf_lt_length nodeGeom ht
  have hget_b : blocks[b]'hb_lt = nodeGeom (rule.nodes[t]'ht) :=
    ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht
  have hsh_b : shiftVert C i₀ (off b) = iCur := shiftVert_winOffExt_blockOf C r0 (by omega)
  have hsh_n : shiftVert C i₀ (off b + 1) = C.poly.next iCur := by rw [← shiftVert_next, hsh_b]
  have hpos_b : off b + 1 ≤ off (b + 1) := ruleWindowGeom_block_len_pos hg hb_lt
  have htri : isTriEdge M.X C iCur := (hg.hmatch t ht).2.2.2.2.2.1 ht0
  have hnot_m1In : ∀ Fmi, JuncFrontier.m1 Fm ≠ .m1In Fmi := fun _ h => by cases h
  have hqB_fut : qB ∈ futureSelSet C i₀ off blocks b :=
    (mem_futureSelSet_iff ..).mpr ⟨htri, b, hb_lt, .q0, le_rfl,
      by dsimp only [qB, pN]; rw [← hsh_n, ← hsh_b]
         exact RightEndpoint.q0 hpos_b (Or.inl (by rw [hget_b]; exact ht0))⟩
  have hch_d : Disjoint Fm.charged (futureSelSet C i₀ off blocks b) := hinv.hinv.hch_disj hnot_m1In
  have hpN_fr := winInv_pNext_fresh hg hcf (by omega) hb_lt hcov hinv.hinv.hown
    (fun Fs hF => (hinv.hinv.hstd Fs hF).2.1)
    (fun Fm' hF => let hm := hinv.hinv.hm1 Fm' hF; ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.2.1⟩)
    (fun Fmi hF => absurd hF (hnot_m1In Fmi))
  have hqN_fr := winInv_qNext_fresh hg hcf (by omega) hb_lt (Or.inl (by rw [hget_b]; exact ht0)) hcov
    hinv.hinv.hown
    (fun Fs hF => (hinv.hinv.hstd Fs hF).2.1)
    (fun Fs hF => (hinv.hinv.hstd Fs hF).2.2.2.2.2)
    (fun Fm' hF => let hm := hinv.hinv.hm1 Fm' hF;
      ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1⟩)
    hnot_m1In
  obtain ⟨F1, h1p, h1ch, h1pc, h1q, _, hcov1, hP1, hcompl1⟩ := outer_complChargeM1Out C hcov.1 hP W
  have hnbs : unitNbs M.X (C.poly.v iCur) = {C.poly.v (C.poly.prev iCur), pN, qB} :=
    (deg3_unitNbs_of_tri_out C iCur (deg3Idx_deg C r) htri).2.2.2.2
  have hqB_nb : qB ∈ unitNbs M.X Fm.pCur := by rw [hcov.1.hpCur, hnbs]; simp
  have hqB_not_proc : qB ∉ F1.proc := by rw [h1p]; exact hqN_fr.1
  have hqB_not_ch : qB ∉ F1.charged := by
    rw [h1ch, Finset.mem_union]; push Not
    exact ⟨Finset.disjoint_right.mp hch_d hqB_fut,
      fun hE => (Finset.mem_sdiff.mp hE).2 (Finset.mem_union_right _ hqB_nb)⟩
  have hqB_ne_qL : ∀ q, F1.qLeft = some q → q ≠ qB :=
    fun q hq => hqN_fr.2.1 Fm rfl q (h1q.symm.trans hq)
  have hqB_only : ∀ x ∈ F1.proc, dist x qB = 1 → x = F1.pCur ∨ F1.qLeft = some x := by
    intro x hx hd
    rw [h1p] at hx
    rcases hqN_fr.2.2 rfl x hx hd with hcur | ⟨Fm', hEq, hqL⟩
    · exact Or.inl (by rw [h1pc, hcov.1.hpCur]; exact hcur)
    · cases hEq; exact Or.inr (by rw [h1q]; exact hqL)
  have hpN_only : ∀ x ∈ F1.proc, dist x pN = 1 → x = F1.pCur := fun x hx hd => by
    rw [h1p] at hx
    rw [h1pc, hcov.1.hpCur]; exact hpN_fr.2.2 x hx hd
  let F' : Open6Frontier M true :=
    { proc := F1.proc
      hproc_sub := F1.hproc_sub
      charged := insOpt F1.qLeft F1.charged
      hcharged_sub := insOpt_subset F1.hcharged_sub (fun q hq => (F1.hq_sub q hq).1)
      pM := F1.pCur
      hpM_mem := F1.hp_mem
      hpM_not_ch := notMem_insOpt F1.hp_not_ch (fun q hq => (F1.hq_sub q hq).2.2)
      qM := some qB
      hqM_spec := fun q hq => by
        cases hq
        exact ⟨htri, notMem_insOpt hqB_not_ch hqB_ne_qL,
          fun h => hqB_not_proc (h ▸ F1.hp_mem), hqB_not_proc⟩
      sM := none
      hsM_spec := fun _ h => by cases h }
  have hF'ch : ∀ v, v ∈ F'.charged ↔ F1.qLeft = some v ∨ v ∈ F1.charged := fun v => mem_insOpt_iff
  have hpP_ch : C.poly.v (C.poly.prev iCur) ∈ F'.charged := (hF'ch _).mpr (Or.inr hcov1.hpPrev_ch)
  refine ⟨F', h1p, h1pc, rfl, rfl, ?_, ⟨hcov1.hpCur, hpP_ch, ?_⟩, ?_, ?_, ?_⟩
  · intro v hv
    rcases (hF'ch v).mp hv with hq | hc
    · exact Or.inr (Or.inl (h1q.symm.trans hq))
    · rw [h1ch] at hc
      rcases Finset.mem_union.mp hc with hc0 | hE
      · exact Or.inl hc0
      · obtain ⟨hvX, hn⟩ := Finset.mem_sdiff.mp hE
        simp only [Finset.mem_union, not_or] at hn
        exact Or.inr (Or.inr ⟨hvX, hn.1.1.1, hn.1.1.2, hn.2⟩)
  · intro x hx hxp _ v hv
    rcases Finset.mem_union.mp (hcov1.hcov_inner x hx hxp hv) with hL | hR
    · rcases Finset.mem_insert.mp hL with rfl | hch
      · exact Finset.mem_union_right _ ((mem_open6Deferred_iff F' _).mpr (Or.inl rfl))
      · exact Finset.mem_union_left _ hch
    · rw [hcov1.hpCur, hnbs] at hR; simp only [Finset.mem_insert, Finset.mem_singleton] at hR
      rcases hR with rfl | rfl | rfl
      · exact Finset.mem_union_left _ hpP_ch
      · exact absurd (hpN_only x hx (Finset.mem_filter.mp hv).2) hxp
      · exact Finset.mem_union_right _ ((mem_open6Deferred_iff F' _).mpr (Or.inr (Or.inl rfl)))
  · intro v hvX hvW hvP hvD
    rcases Finset.mem_union.mp (hcompl1 v hvX hvW hvP) with hL | hR
    · rcases Finset.mem_insert.mp hL with rfl | hch
      · exact absurd ((mem_open6Deferred_iff F' _).mpr (Or.inl rfl)) hvD
      · exact hch
    · rw [hcov1.hpCur, hnbs] at hR; simp only [Finset.mem_insert, Finset.mem_singleton] at hR
      rcases hR with rfl | rfl | rfl
      · exact hpP_ch
      · exact absurd hpN_W hvW
      · exact absurd ((mem_open6Deferred_iff F' _).mpr (Or.inr (Or.inl rfl))) hvD
  · change OwnedBefore C _ _ _ _ F1.proc
    rw [h1p]; exact hinv.hinv.hown
  · exact SoundPool6.paretoMap_from14
      (fun d hd => SoundDP6.m1OutToOpen6L0 qB htri hqB_not_proc hqB_not_ch hqB_ne_qL hqB_only hd) hP1

/-! ## Section 2: `mid5` / `midnt` Corner Bridges with Complement Coverage -/

/-- Ownership transfer: a `LeftEndpoint` of the block of interval `t` may be added to a set owned
before the block of interval `t + 1`. -/
lemma ownedBefore_succ_insert {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    {t : Nat} (ht : t < rule.nodes.length) {S : Finset Plane} {x : Plane} {kL : EndKind}
    (hx : LeftEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'(blockOf_lt_length nodeGeom ht))
      kL x)
    (hS : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) S) :
    OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) (insert x S) := by
  classical
  intro y hy
  rcases Finset.mem_insert.mp hy with rfl | hy
  · exact Or.inr ⟨blockOf rule.la t, by rw [blockOf_succ]; omega, blockOf_lt_length nodeGeom ht, kL, hx⟩
  · exact hS y hy

/-- Ownership transfer: the right junction vertex `p_D` of interval `t` may be added to a set owned
before the block of interval `t + 1`. -/
lemma ownedBefore_succ_insert_junc {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    {t : Nat} (ht : t < rule.nodes.length) {S : Finset Plane}
    (hS : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) S) :
    OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1))
      (insert (C.poly.v (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)))) S) := by
  classical
  intro y hy
  rcases Finset.mem_insert.mp hy with rfl | hy
  · exact Or.inl (congrArg C.poly.v
      (shiftVert_winOffExt_blockOf C r0 (la := rule.la) (k := rule.nodes.length) (by omega)).symm)
  · exact hS y hy

/-- Ownership shift: everything owned before the block of a non-`M1` interval `t` is owned before
the block of interval `t + 1` (the left junction `p_0` becomes a left endpoint of block `t`). -/
lemma ownedBefore_succ {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false) {S : Finset Plane}
    (hS : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t) S) :
    OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) S := by
  classical
  have hb_lt := blockOf_lt_length nodeGeom ht
  have hstep := winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) ht
  have hpos := intLen_pos C (cycShift (numIntervals_pos C) r0 t)
  have hget : (ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'hb_lt =
      nodeGeom (rule.nodes[t]'ht) := ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht
  intro y hy
  rcases hS y hy with rfl | ⟨i, hi, hbl, kL, hL⟩
  · by_cases hD : intLen C (cycShift (numIntervals_pos C) r0 t) = 1
    · refine Or.inr ⟨blockOf rule.la t, by rw [blockOf_succ]; omega, hb_lt, .p1, ?_⟩
      have h := LeftEndpoint.p1 (C := C) (i₀ := winBaseIdx C r0 rule.la)
        (aLo := winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
        (aHi := winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
        (b := (ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'hb_lt) (by omega)
      rwa [show winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1) - 1 =
        winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) by omega] at h
    · exact Or.inr ⟨blockOf rule.la t, by rw [blockOf_succ]; omega, hb_lt, .deep,
        LeftEndpoint.pDeep _ le_rfl (by omega) (by rw [hget]; exact (hg.hmatch t ht).1)
          (by rw [hget]; exact hnm1)⟩
  · exact Or.inr ⟨i, by rw [blockOf_succ]; omega, hbl, kL, hL⟩

/-- **Left ownership of the right `mid-nt` corner apex `w_B`:** the interior neighbor `w_B` of the
right corner `p_{e+1}` of a non-triangular edge `e` flanked by triangular edges is a `.deep`
`LeftEndpoint` of its block (companion of `interval_midnt_wB_rightDeep`). -/
lemma interval_midnt_wB_leftDeep {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {e : Nat} (he1 : 1 ≤ e) (heD : e + 1 < intLen C (cycShift (numIntervals_pos C) r0 t))
    (hnt : ¬ isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) e))
    (htriL : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (e - 1)))
    (htriR : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (e + 1)))
    {wB : Plane} (hwB_int : wB ∈ bdIntNbs M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (e + 1)))
    (hwB_ne_qR : wB ≠ qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (e + 1)))
      (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (e + 2)))) :
    LeftEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'(blockOf_lt_length nodeGeom ht))
      .deep wB := by
  let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
  let b := blockOf rule.la t
  have hb : b < blocks.length := blockOf_lt_length nodeGeom ht
  let i₀ := winBaseIdx C r0 rule.la
  let off := winOffExt C r0 rule.la rule.nodes.length
  let m := off b + (e - 1)
  have hm1 : m + 1 = off b + e := by omega
  have hm2 : m + 2 = off b + (e + 1) := by omega
  have hm3 : m + 3 = off b + (e + 2) := by omega
  have hstep : off (b + 1) = off b + intLen C (cycShift (numIntervals_pos C) r0 t) :=
    winOffExt_blockOf_succ C r0 ht
  have hget : blocks[b]'hb = nodeGeom (rule.nodes[t]'ht) :=
    ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht
  have hsh_m : shiftVert C i₀ m = intVert C (cycShift (numIntervals_pos C) r0 t) (e - 1) :=
    (intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) (le_of_lt ht) (e - 1)).symm
  have hsh_m1 : shiftVert C i₀ (m + 1) = intVert C (cycShift (numIntervals_pos C) r0 t) e := by
    rw [hm1]; exact (intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) (le_of_lt ht) e).symm
  have hsh_m2 : shiftVert C i₀ (m + 2) = intVert C (cycShift (numIntervals_pos C) r0 t) (e + 1) := by
    rw [hm2]; exact (intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) (le_of_lt ht) (e + 1)).symm
  have hsh_m3 : shiftVert C i₀ (m + 3) = intVert C (cycShift (numIntervals_pos C) r0 t) (e + 2) := by
    rw [hm3]; exact (intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) (le_of_lt ht) (e + 2)).symm
  have hdegA : 4 ≤ (unitNbs M.X (C.poly.v (shiftVert C i₀ (m + 1)))).card := by
    rw [hsh_m1]; exact intVert_interior_deg_ge_four C _ (by omega) (by omega)
  have hdegB : 4 ≤ (unitNbs M.X (C.poly.v (shiftVert C i₀ (m + 2)))).card := by
    rw [hsh_m2]; exact intVert_interior_deg_ge_four C _ (by omega) (by omega)
  have hoff0 : off b = winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) := rfl
  have hoff1 : off (b + 1) = winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1) := rfl
  have hwB_int' : wB ∈ bdIntNbs M.X C (shiftVert C i₀ (m + 2)) := by rwa [hsh_m2]
  have hwB_nb : wB ∈ unitNbs M.X (C.poly.v (shiftVert C i₀ (m + 2))) := bdIntNbs_subset C _ hwB_int'
  have hdu : dist (C.poly.v (shiftVert C i₀ (m + 2))) wB = 1 := (Finset.mem_filter.mp hwB_nb).2
  have hnext : C.poly.next (shiftVert C i₀ (m + 2)) = shiftVert C i₀ (m + 3) := shiftVert_next C i₀ (m + 2)
  have hrep := bdNb_eq_add_uVec C i₀ (m + 2) hdu
  dsimp only at hrep; rw [← hnext] at hrep
  have hhi_eL := midnt_wB_angle_le C i₀ m (by rwa [hsh_m1]) hdegA (by omega) hwB_int'
  have hlo_eR : walkAngle C i₀ (m + 2) + 2 * Real.pi / 3 ≤
      walkAngle C i₀ (m + 2) + ccwAngle (dirVec (C.poly.v (shiftVert C i₀ (m + 2)))
        (C.poly.v (C.poly.next (shiftVert C i₀ (m + 2))))) (dirVec (C.poly.v (shiftVert C i₀ (m + 2))) wB) := by
    set iB := shiftVert C i₀ (m + 2)
    set p := C.poly.v iB
    set pN := C.poly.v (C.poly.next iB)
    set qR := qInt p pN
    have hdn : dist p pN = 1 := C.edge_dist_one iB
    have hqRd := qInt_dists hdn
    have hqRX : qR ∈ M.X := by unfold isTriEdge at htriR; rwa [← hsh_m2] at htriR
    have heN : (dirVec p pN) 0 ^ 2 + (dirVec p pN) 1 ^ 2 = 1 := dirVec_unit (C.poly.v_ne_next iB)
    have hew : (dirVec p wB) 0 ^ 2 + (dirVec p wB) 1 ^ 2 = 1 :=
      dirVec_unit (dist_ne_zero.mp (by rw [hdu]; norm_num))
    have heqR : (dirVec p qR) 0 ^ 2 + (dirVec p qR) 1 ^ 2 = 1 :=
      dirVec_unit (dist_ne_zero.mp (by rw [hqRd.1]; norm_num))
    have hqR_ang : ccwAngle (dirVec p pN) (dirVec p qR) = Real.pi / 3 := ccwAngle_qInt_left hdn
    have hw_ne_pN : wB ≠ pN := (Finset.mem_erase.mp (Finset.mem_erase.mp hwB_int').2).1
    have hα_ge_pi3 : Real.pi / 3 ≤ ccwAngle (dirVec p pN) (dirVec p wB) :=
      (ccwAngle_unit_nb_bounds hdn hdu (M.hX (C.mem_X _) (Finset.mem_filter.mp hwB_nb).1 hw_ne_pN.symm)).1
    have hsep_R := ccwAngle_unit_nb_bounds hqRd.1 hdu
      (M.hX hqRX (Finset.mem_filter.mp hwB_nb).1 (by
        intro h; apply hwB_ne_qR; rw [← h]; dsimp only [qR, p, pN]; rw [hnext, hsh_m2, hsh_m3]))
    have hadd_R := ccwAngle_add heN heqR hew (by rw [hqR_ang]; exact hα_ge_pi3)
    linarith [hsep_R.1]
  exact LeftEndpoint.intNbTri (m + 2) m _ wB (by omega) (by omega) (by omega) (by omega)
    (by rw [hget]; exact (hg.hmatch t ht).1) (by rw [hget]; exact hnm1)
    (by rwa [hsh_m]) (by rwa [hsh_m2]) hrep hlo_eR hhi_eL

/-- The retired corner vertices of a `mid5` corner step are charged in the target `RunFrontier`. -/
theorem mid5_next_charged_mem {M : MinimalCounterexample19_72} {F : Open6Frontier M false}
    {has_sL has_rR adj_L adj_R s_adj r_adj : Bool} {ext_u5 qR1_ext : Nat}
    (S : Mid5CornerStep F has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext) :
    S.u5 ∈ S.nextFrontier.charged ∧ F.pM ∈ S.nextFrontier.charged ∧
      S.qM_val ∈ S.nextFrontier.charged := by
  classical
  have hr : ∀ x, x ∈ insert S.pC (insert S.qC (insert S.u5 F.proc)) → x ∉ insOpt S.r1 ∅ := by
    intro x hx hmem
    rcases mem_insOpt_iff.mp hmem with h | h
    · exact (S.hr1_spec x h).2.1 hx
    · exact (Finset.notMem_empty _ h).elim
  have hqM : S.qM_val ∈ F.proc := (F.hqM_spec S.qM_val S.hqM_eq).2.2.2
  exact ⟨Finset.mem_sdiff.mpr ⟨by simp, hr _ (by simp)⟩,
    Finset.mem_sdiff.mpr ⟨by simp, hr _ (by simp [F.hpM_mem])⟩,
    Finset.mem_sdiff.mpr ⟨by simp, hr _ (by simp [hqM])⟩⟩

/-- `RunCompl` after a `mid5` corner step from an `Open6Compl` frontier. -/
theorem runCompl_mid5 {M : MinimalCounterexample19_72} {F : Open6Frontier M false}
    {has_sL has_rR adj_L adj_R s_adj r_adj : Bool} {ext_u5 qR1_ext : Nat}
    (S : Mid5CornerStep F has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext)
    {W : Finset Plane} (hcompl : Open6Compl F W) :
    RunCompl S.nextFrontier W := by
  classical
  intro v hvX hvW hvP
  have hvP0 : v ∉ F.proc := fun h =>
    hvP (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))
  have hbig : v ∈ insert S.u5 (insert F.pM (insert S.qM_val (insOpt F.sM F.charged))) := by
    simp only [Finset.mem_insert, mem_insOpt_iff]
    by_cases hd : v ∈ open6Deferred F
    · rcases (mem_open6Deferred_iff F v).mp hd with h | hq | hs
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl (Option.some.inj (hq.symm.trans S.hqM_eq))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hs)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (hcompl v hvX hvW hvP0 hd))))
  by_cases hr : v ∈ insOpt S.r1 ∅
  · rcases mem_insOpt_iff.mp hr with h | h
    · exact Finset.mem_union_right _ ((mem_runDeferred_iff S.nextFrontier v).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact (Finset.notMem_empty _ h).elim
  · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hbig, hr⟩)

/-- `MidNtCompl` after Phase A of a `mid-nt` corner from an `Open6Compl` frontier. -/
theorem midNtCompl_stepA {M : MinimalCounterexample19_72} {L4_is_zero : Bool}
    {F : Open6Frontier M L4_is_zero} {has_sL aqL sa : Bool} {ext_wa : Nat}
    (S : MidNtStepA F has_sL aqL sa ext_wa)
    {W : Finset Plane} (hcompl : Open6Compl F W) :
    MidNtCompl S.nextFrontier W := by
  classical
  intro v hvX hvW hvP _ _
  have hvP0 : v ∉ F.proc := fun h => hvP (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  change v ∈ insert F.pM (insOpt F.qM (insOpt F.sM F.charged))
  simp only [Finset.mem_insert, mem_insOpt_iff]
  by_cases hd : v ∈ open6Deferred F
  · rcases (mem_open6Deferred_iff F v).mp hd with h | hq | hs
    · exact Or.inl h
    · exact Or.inr (Or.inl hq)
    · exact Or.inr (Or.inr (Or.inl hs))
  · exact Or.inr (Or.inr (Or.inr (hcompl v hvX hvW hvP0 hd)))

/-- The retired corner vertices of a `mid-nt` → run step are charged in the target `RunFrontier`. -/
theorem midNtToRun_next_charged_mem {M : MinimalCounterexample19_72} {F : MidNtFrontier M}
    {has_rR aw aqR ra : Bool} {ext_wb qR1_ext : Nat}
    (S : MidNtToRunStep F has_rR aw aqR ra ext_wb qR1_ext) :
    S.wB ∈ S.nextFrontier.charged ∧ F.pA ∈ S.nextFrontier.charged ∧
      F.wA ∈ S.nextFrontier.charged := by
  classical
  have hr : ∀ x, x ∈ insert S.pB (insert S.qB (insert S.wB F.proc)) → x ∉ insOpt S.r1 ∅ := by
    intro x hx hmem
    rcases mem_insOpt_iff.mp hmem with h | h
    · exact (S.hr1_spec x h).2.1 hx
    · exact (Finset.notMem_empty _ h).elim
  exact ⟨Finset.mem_sdiff.mpr ⟨by simp, hr _ (by simp)⟩,
    Finset.mem_sdiff.mpr ⟨by simp, hr _ (by simp [F.hpA_mem])⟩,
    Finset.mem_sdiff.mpr ⟨by simp, hr _ (by simp [F.hwA_mem])⟩⟩

/-- `RunCompl` after a `mid-nt` → run step from a `MidNtCompl` frontier. -/
theorem runCompl_midNtToRun {M : MinimalCounterexample19_72} {F : MidNtFrontier M}
    {has_rR aw aqR ra : Bool} {ext_wb qR1_ext : Nat}
    (S : MidNtToRunStep F has_rR aw aqR ra ext_wb qR1_ext)
    {W : Finset Plane} (hcompl : MidNtCompl F W) :
    RunCompl S.nextFrontier W := by
  classical
  intro v hvX hvW hvP
  have hvP0 : v ∉ F.proc := fun h =>
    hvP (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))
  have hbig : v ∈ insert S.wB (insert F.pA (insert F.wA F.charged)) :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (hcompl v hvX hvW hvP0 (fun h => hvP0 (h ▸ F.hpA_mem)) (fun h => hvP0 (h ▸ F.hwA_mem)))))
  by_cases hr : v ∈ insOpt S.r1 ∅
  · rcases mem_insOpt_iff.mp hr with h | h
    · exact Finset.mem_union_right _ ((mem_runDeferred_iff S.nextFrontier v).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact (Finset.notMem_empty _ h).elim
  · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hbig, hr⟩)

/-- Complement coverage of the standard frontier after a `mid-nt` → `R0` (junction) step. -/
theorem frontCompl_midNtToR0 {M : MinimalCounterexample19_72} {F : MidNtFrontier M}
    {aw aqR : Bool} {ext_wb : Nat} (S : MidNtToR0Step F aw aqR ext_wb)
    {W : Finset Plane} (hcompl : MidNtCompl F W) :
    ∀ v ∈ M.X, v ∉ W → v ∉ S.nextFrontier.proc → v ∈ S.nextFrontier.charged := by
  classical
  intro v hvX hvW hvP
  have hvP0 : v ∉ F.proc := fun h =>
    hvP (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem
      (hcompl v hvX hvW hvP0 (fun h => hvP0 (h ▸ F.hpA_mem)) (fun h => hvP0 (h ▸ F.hwA_mem))))))

/-- **`mid5` Corner with Complement Coverage (`mid5_corner_compl`):**
wraps `OuterColSteps.outer_bridgeMid5_deg5_cov` at the degree-`5` tri-tri corner
`p_{c+1} = C.poly.v i1` (`i = intVert C r c`, `i1 = next i`, `i2 = next i1`, `c + 3 ≤ D`).
The `hclose_cov` obligation is discharged from `Open6Compl F W` up to the reserved/processed
neighbors (`hknown`), and the target `RunFrontier` carries `RunFrontierCov`, `RunCompl`,
ownership before the next block, `u_5 ∈ charged` and the full neighbor cover of the corner. -/
theorem mid5_corner_compl {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {c : Nat} (hcD : c + 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    {i i1 i2 : Fin C.poly.verts.length}
    (hi : i = intVert C (cycShift (numIntervals_pos C) r0 t) c)
    (h1 : C.poly.next i = i1) (h2 : C.poly.next i1 = i2)
    {F : Open6Frontier M false} {P : List DP6}
    {has_sL has_rR adj_L adj_R s_adj r_adj : Bool} {qR1_ext : Nat} {W : Finset Plane}
    (hcov : Open6Cov C F i) (hcompl : Open6Compl F W)
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F.proc)
    (hP : SoundPool6 F P)
    (hqM_eq : F.qM = some (qInt (C.poly.v i) (C.poly.v i1)))
    (hsL_eq : F.sM.isSome = has_sL)
    (hdeg_c : (unitNbs M.X (C.poly.v i1)).card = 5)
    (htriL : isTriEdge M.X C i) (htriR : isTriEdge M.X C i1)
    (u5 : Plane)
    (hu5_nbs : unitNbs M.X (C.poly.v i1) =
      {C.poly.v i, C.poly.v i2, qInt (C.poly.v i) (C.poly.v i1),
       qInt (C.poly.v i1) (C.poly.v i2), u5})
    (hu5_ne : u5 ≠ C.poly.v i ∧ u5 ≠ C.poly.v i1 ∧ u5 ≠ C.poly.v i2 ∧
      u5 ≠ qInt (C.poly.v i) (C.poly.v i1) ∧ u5 ≠ qInt (C.poly.v i1) (C.poly.v i2))
    (hu5_not_pL : dist u5 (C.poly.v i) ≠ 1) (hu5_not_pR : dist u5 (C.poly.v i2) ≠ 1)
    (r1 : Option Plane) (hr1_eq : r1.isSome = has_rR)
    (hpC_fresh : C.poly.v i1 ∉ F.proc ∧ C.poly.v i1 ∉ F.charged ∧
      (∀ u, F.sM = some u → u ≠ C.poly.v i1))
    (hpNext_fresh : C.poly.v i2 ∉ F.proc ∧ C.poly.v i2 ∉ F.charged)
    (hu5_fresh : u5 ∉ F.proc ∧ u5 ∉ F.charged ∧ (∀ u, F.sM = some u → u ≠ u5))
    (hqC_fresh : qInt (C.poly.v i1) (C.poly.v i2) ∉ F.proc ∧
      qInt (C.poly.v i1) (C.poly.v i2) ∉ F.charged ∧
      (∀ u, F.sM = some u → u ≠ qInt (C.poly.v i1) (C.poly.v i2)))
    (hpC_no_sM : ∀ u, F.sM = some u → dist (C.poly.v i1) u ≠ 1)
    (hu5_only_proc : ∀ x ∈ F.proc, dist x u5 = 1 →
      adj_L = true ∧ x = qInt (C.poly.v i) (C.poly.v i1))
    (hu5_adjL : dist u5 (qInt (C.poly.v i) (C.poly.v i1)) = 1 ↔ adj_L = true)
    (hu5_adjR : dist u5 (qInt (C.poly.v i1) (C.poly.v i2)) = 1 ↔ adj_R = true)
    (hu5_sM_iff : ∀ u, F.sM = some u → dist u5 u = 1 → s_adj = true)
    (hu5_sM_rev : s_adj = true → ∃ s, F.sM = some s ∧ dist u5 s = 1)
    (hu5_r1_rev : r_adj = true → ∃ r, r1 = some r ∧ dist u5 r = 1)
    (hqC_no_proc : ∀ x ∈ F.proc, dist x (qInt (C.poly.v i1) (C.poly.v i2)) ≠ 1)
    (hqC_ext : (unitNbs M.X (qInt (C.poly.v i1) (C.poly.v i2)) ∩
      (F.charged \ insOpt r1 ∅)).card ≤ qR1_ext)
    (hqC_no_sM : ∀ u, F.sM = some u → dist (qInt (C.poly.v i1) (C.poly.v i2)) u ≠ 1)
    (hr1_spec : ∀ r, r1 = some r →
      r ∈ M.X ∧
      r ∉ insert (C.poly.v i1) (insert (qInt (C.poly.v i1) (C.poly.v i2)) (insert u5 F.proc)) ∧
      (∀ x ∈ insert (C.poly.v i1) (insert (qInt (C.poly.v i1) (C.poly.v i2)) F.proc),
        dist x r = 1 → x = qInt (C.poly.v i1) (C.poly.v i2) ∨ (x ∈ F.proc ∧ r ∈ F.charged)) ∧
      (dist u5 r = 1 → r_adj = true))
    (hr1_ne_sM : ∀ s r, F.sM = some s → r1 = some r → s ≠ r)
    (hknown : ∀ x, (x = F.pM ∨ x = qInt (C.poly.v i) (C.poly.v i1) ∨ x = u5) →
      ∀ v ∈ unitNbs M.X x, v ∈ W ∨ v ∈ F.proc →
        v ∈ insert u5 (insert F.pM (insert (qInt (C.poly.v i) (C.poly.v i1))
              (insOpt F.sM F.charged))) ∪
            insert (C.poly.v i1) (insert (qInt (C.poly.v i1) (C.poly.v i2)) (insOpt r1 ∅))) :
    let ext_u5 := (if adj_L && adj_R then 5 else 4) -
      (if adj_L then 1 else 0) - (if adj_R then 1 else 0) -
      (if s_adj then 1 else 0) - (if r_adj then 1 else 0)
    ∃ S : Mid5CornerStep F has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext,
      S.pC = C.poly.v i1 ∧ S.qC = qInt (C.poly.v i1) (C.poly.v i2) ∧ S.u5 = u5 ∧
      RunFrontierCov C S.nextFrontier i1 ∧
      RunCompl S.nextFrontier W ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1))
        S.nextFrontier.proc ∧
      u5 ∈ S.nextFrontier.charged ∧
      unitNbs M.X (C.poly.v i1) ⊆
        insert (C.poly.v i2) (insert (qInt (C.poly.v i1) (C.poly.v i2)) S.nextFrontier.charged) ∧
      SoundPool10 S.nextFrontier
        (poolBridgeMid5ToRun has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext P) := by
  classical
  intro ext_u5
  subst hi; subst h1; subst h2
  have e1 : C.poly.next (intVert C (cycShift (numIntervals_pos C) r0 t) c) =
      intVert C (cycShift (numIntervals_pos C) r0 t) (c + 1) := intVert_next C _ c
  have e2 : C.poly.next (C.poly.next (intVert C (cycShift (numIntervals_pos C) r0 t) c)) =
      intVert C (cycShift (numIntervals_pos C) r0 t) (c + 1 + 1) := by
    rw [e1]; exact intVert_next C _ (c + 1)
  have hsub : c + 1 - 1 = c := by omega
  have hu5_nb : u5 ∈ unitNbs M.X
      (C.poly.v (C.poly.next (intVert C (cycShift (numIntervals_pos C) r0 t) c))) := by
    rw [hu5_nbs]; simp
  have hL_pC : LeftEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'(blockOf_lt_length nodeGeom ht))
      .deep (C.poly.v (C.poly.next (intVert C (cycShift (numIntervals_pos C) r0 t) c))) := by
    rw [e1]; exact interval_p_leftDeep hg ht hnm1 (by omega)
  have hL_qC : LeftEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'(blockOf_lt_length nodeGeom ht))
      .deep (qInt (C.poly.v (C.poly.next (intVert C (cycShift (numIntervals_pos C) r0 t) c)))
        (C.poly.v (C.poly.next (C.poly.next (intVert C (cycShift (numIntervals_pos C) r0 t) c))))) := by
    rw [e2, e1]
    exact interval_q_leftDeep hg ht hnm1 (j := c + 1) (by omega) (by rw [← e1]; exact htriR)
  have hL_u5 : LeftEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'(blockOf_lt_length nodeGeom ht))
      .deep u5 :=
    (interval_u5_endpoints hg ht hnm1 (c := c + 1) (by omega) (by omega)
      (by rw [hsub]; exact htriL) (by rw [← e1]; exact htriR)
      (u := u5) (by rw [← e1]; exact hu5_nb)
      (by rw [hsub]; exact hu5_ne.1)
      (by rw [← e2]; exact hu5_ne.2.2.1)
      (by rw [hsub, ← e1]; exact hu5_ne.2.2.2.1)
      (by rw [← e2, ← e1]; exact hu5_ne.2.2.2.2)).1
  have hclose : ∀ x, (x = F.pM ∨
      x = qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) c))
        (C.poly.v (C.poly.next (intVert C (cycShift (numIntervals_pos C) r0 t) c))) ∨ x = u5) →
      unitNbs M.X x ⊆ _ := fun x hx =>
    unitNbs_subset_of_open6Compl hcompl
      (fun v hv => Finset.mem_union_left _ (by
        simp only [Finset.mem_insert, mem_insOpt_iff]; exact Or.inr (Or.inr (Or.inr (Or.inr hv)))))
      (fun v hv => Finset.mem_union_left _ (by
        simp only [Finset.mem_insert, mem_insOpt_iff]
        rcases (mem_open6Deferred_iff F v).mp hv with h | hq | hs
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl (Option.some.inj (hq.symm.trans hqM_eq))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hs)))))
      (hknown x hx)
  obtain ⟨S, hSpC, hSqC, hSu5, hRcov, hSP⟩ :=
    outer_bridgeMid5_deg5_cov C hcov hP _ hqM_eq rfl hsL_eq hdeg_c htriL htriR u5 hu5_nbs
      (Finset.mem_filter.mp hu5_nb).1 hu5_ne hu5_not_pL hu5_not_pR r1 hr1_eq
      hpC_fresh hpNext_fresh hu5_fresh hqC_fresh hpC_no_sM hu5_only_proc
      hu5_adjL.mp hu5_adjR.mp hu5_sM_iff hu5_adjL.mpr hu5_adjR.mpr hu5_sM_rev hu5_r1_rev
      hqC_no_proc hqC_ext hqC_no_sM hr1_spec hqC_fresh.2.2 hr1_ne_sM hclose
  obtain ⟨hm_u5, hm_pM, hm_qM⟩ := mid5_next_charged_mem S
  have hqMv : S.qM_val = qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) c))
      (C.poly.v (C.poly.next (intVert C (cycShift (numIntervals_pos C) r0 t) c))) :=
    Option.some.inj (S.hqM_eq.symm.trans hqM_eq)
  refine ⟨S, hSpC, hSqC, hSu5, hRcov, runCompl_mid5 S hcompl, ?_, hSu5 ▸ hm_u5, ?_, hSP⟩
  · change OwnedBefore _ _ _ _ _ (insert S.pC (insert S.qC (insert S.u5 F.proc)))
    rw [hSpC, hSqC, hSu5]
    exact ownedBefore_succ_insert ht hL_pC
      (ownedBefore_succ_insert ht hL_qC (ownedBefore_succ_insert ht hL_u5 hown))
  · intro v hv
    rw [hu5_nbs] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by rw [← hcov.hpM]; exact hm_pM))
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hqMv ▸ hm_qM))
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hSu5 ▸ hm_u5))

/-- **`mid-nt` Left Corner with Complement Coverage (`midnt_stepA_compl`):**
wraps `OuterColSteps.outer_bridgeMidNtStepA_deg4_cov` at the degree-`4` left corner
`p_e = C.poly.v i1` of a non-triangular edge `e = c + 1` (`i = intVert C r c`, `tri (e - 1)`,
`¬ tri e`, `tri (e + 1)`, `c + 3 ≤ D`). `hclose_cov` is discharged from `Open6Compl F W` up to
the reserved/processed neighbors (`hknown`); the target carries `MidNtCov`, `MidNtCompl` and
ownership before the next block. -/
theorem midnt_stepA_compl {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {c : Nat} (hcD : c + 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    {i i1 i2 : Fin C.poly.verts.length}
    (hi : i = intVert C (cycShift (numIntervals_pos C) r0 t) c)
    (h1 : C.poly.next i = i1) (h2 : C.poly.next i1 = i2)
    {L4_is_zero : Bool} {F : Open6Frontier M L4_is_zero} {P : List DP6}
    {has_sL aqL sa : Bool} {ext_wa : Nat} {W : Finset Plane}
    (hcov : Open6Cov C F i) (hcompl : Open6Compl F W)
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F.proc)
    (hP : SoundPool6 F P)
    (hsL_eq : F.sM.isSome = has_sL)
    (hdeg_a : (unitNbs M.X (C.poly.v i1)).card = 4)
    (htriL : isTriEdge M.X C i) (hnot_triR : ¬ isTriEdge M.X C i1)
    (htriR2 : isTriEdge M.X C i2)
    (hqM_eq : F.qM = some (qInt (C.poly.v i) (C.poly.v i1)))
    (wA : Plane)
    (hwA_nbs : unitNbs M.X (C.poly.v i1) =
      {C.poly.v i, C.poly.v i2, qInt (C.poly.v i) (C.poly.v i1), wA})
    (hwA_ne : wA ≠ C.poly.v i ∧ wA ≠ C.poly.v i1 ∧ wA ≠ C.poly.v i2 ∧
      wA ≠ qInt (C.poly.v i) (C.poly.v i1))
    (hpA_fresh : C.poly.v i1 ∉ F.proc ∧ C.poly.v i1 ∉ F.charged ∧
      (∀ u, F.sM = some u → u ≠ C.poly.v i1))
    (hpB_fresh : C.poly.v i2 ∉ F.proc ∧ C.poly.v i2 ∉ F.charged)
    (hwA_fresh : wA ∉ F.proc ∧ wA ∉ F.charged ∧
      (∀ q, F.qM = some q → q ≠ wA) ∧ (∀ u, F.sM = some u → u ≠ wA))
    (hpA_no_sM : ∀ u, F.sM = some u → dist (C.poly.v i1) u ≠ 1)
    (hwA_only_proc : ∀ x ∈ F.proc, dist x wA = 1 → aqL = true ∧ F.qM = some x)
    (hwA_qM : ∀ q, F.qM = some q → dist wA q = 1 → aqL = true)
    (hwA_ext : (unitNbs M.X wA ∩ F.charged).card ≤ ext_wa)
    (hwA_sM : ∀ u, F.sM = some u → dist wA u = 1 → sa = true)
    (hknown : ∀ x, (x = F.pM ∨ F.qM = some x) →
      ∀ v ∈ unitNbs M.X x, v ∈ W ∨ v ∈ F.proc →
        v ∈ insert (C.poly.v i1) (insert wA (insert F.pM (insOpt F.qM (insOpt F.sM F.charged))))) :
    ∃ S : MidNtStepA F has_sL aqL sa ext_wa,
      S.pA = C.poly.v i1 ∧ S.wA = wA ∧
      MidNtCov C S.nextFrontier i1 ∧
      MidNtCompl S.nextFrontier W ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1))
        S.nextFrontier.proc ∧
      SoundPoolMidNt S.nextFrontier (poolBridgeMidNtStepA L4_is_zero has_sL aqL sa ext_wa P) := by
  classical
  subst hi; subst h1; subst h2
  have e1 : C.poly.next (intVert C (cycShift (numIntervals_pos C) r0 t) c) = intVert C (cycShift (numIntervals_pos C) r0 t) (c + 1) := intVert_next C _ c
  have e2 : C.poly.next (C.poly.next (intVert C (cycShift (numIntervals_pos C) r0 t) c)) = intVert C (cycShift (numIntervals_pos C) r0 t) (c + 1 + 1) := by
    rw [e1]; exact intVert_next C _ (c + 1)
  have hsub : c + 1 - 1 = c := by omega
  have hwA_nb : wA ∈ unitNbs M.X (C.poly.v (C.poly.next (intVert C (cycShift (numIntervals_pos C) r0 t) c))) := by rw [hwA_nbs]; simp
  have hwA_int : wA ∈ bdIntNbs M.X C (C.poly.next (intVert C (cycShift (numIntervals_pos C) r0 t) c)) := by
    unfold bdIntNbs
    rw [C.poly.prev_next]
    exact Finset.mem_erase.mpr ⟨hwA_ne.1, Finset.mem_erase.mpr ⟨hwA_ne.2.2.1, hwA_nb⟩⟩
  have hL_pA : LeftEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'(blockOf_lt_length nodeGeom ht))
      .deep (C.poly.v (C.poly.next (intVert C (cycShift (numIntervals_pos C) r0 t) c))) := by
    rw [e1]; exact interval_p_leftDeep hg ht hnm1 (by omega)
  have hL_wA : LeftEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'(blockOf_lt_length nodeGeom ht))
      .deep wA :=
    interval_midnt_wA_leftDeep hg ht hnm1 (e := c + 1) (by omega) (by omega)
      (by rw [← e1]; exact hnot_triR) (by rw [hsub]; exact htriL) (by rw [← e2]; exact htriR2)
      (by rw [← e1]; exact hwA_int) (by rw [hsub, ← e1]; exact hwA_ne.2.2.2)
  have hclose : ∀ x, (x = F.pM ∨ F.qM = some x) → unitNbs M.X x ⊆ _ := fun x hx =>
    unitNbs_subset_of_open6Compl hcompl
      (fun v hv => by
        simp only [Finset.mem_insert, mem_insOpt_iff]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hv)))))
      (fun v hv => by
        simp only [Finset.mem_insert, mem_insOpt_iff]
        rcases (mem_open6Deferred_iff F v).mp hv with h | hq | hs
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hq)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hs)))))
      (hknown x hx)
  obtain ⟨S, hSpA, hSwA, hMcov, hSP⟩ :=
    outer_bridgeMidNtStepA_deg4_cov C hcov hP hsL_eq hdeg_a htriL hnot_triR hqM_eq wA hwA_nbs
      (Finset.mem_filter.mp hwA_nb).1 hwA_ne.2.1 hpA_fresh hpB_fresh hwA_fresh hpA_no_sM
      hwA_only_proc hwA_qM hwA_ext hwA_sM hclose
  refine ⟨S, hSpA, hSwA, hMcov, midNtCompl_stepA S hcompl, ?_, hSP⟩
  change OwnedBefore _ _ _ _ _ (insert S.pA (insert S.wA F.proc))
  rw [hSpA, hSwA]
  exact ownedBefore_succ_insert ht hL_pA (ownedBefore_succ_insert ht hL_wA hown)

/-- **`mid-nt` Right Corner into a Clean Run (`midnt_toRun_compl`):**
wraps `OuterColSteps.outer_bridgeMidNtToRun_deg4_cov` at the degree-`4` right corner
`p_{e+1} = C.poly.v i1` of the non-triangular edge `e = c` (`i = intVert C r c`, `tri (e - 1)`,
`¬ tri e`, `tri (e + 1)`, `e + 3 ≤ D`). `hclose_cov` is discharged from `MidNtCompl F W` up to
the reserved/processed neighbors (`hknown`); the target `RunFrontier` carries `RunFrontierCov`,
`RunCompl`, ownership before the next block and the full neighbor cover of the corner. -/
theorem midnt_toRun_compl {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {c : Nat} (hc1 : 1 ≤ c) (hcD : c + 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    {i i1 i2 : Fin C.poly.verts.length}
    (hi : i = intVert C (cycShift (numIntervals_pos C) r0 t) c)
    (h1 : C.poly.next i = i1) (h2 : C.poly.next i1 = i2)
    {F : MidNtFrontier M} {P : List DPMidNt}
    {has_rR aw aqR ra : Bool} {ext_wb qR1_ext : Nat} {W : Finset Plane}
    (hcov : MidNtCov C F i) (hcompl : MidNtCompl F W)
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F.proc)
    (hP : SoundPoolMidNt F P)
    (hnt : ¬ isTriEdge M.X C i)
    (htriL0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (c - 1)))
    (htriR : isTriEdge M.X C i1)
    (wB : Plane)
    (hwB_nbs : unitNbs M.X (C.poly.v i1) =
      {C.poly.v i, C.poly.v i2, qInt (C.poly.v i1) (C.poly.v i2), wB})
    (hwB_ne : wB ≠ C.poly.v i ∧ wB ≠ C.poly.v i1 ∧ wB ≠ C.poly.v i2 ∧
      wB ≠ qInt (C.poly.v i1) (C.poly.v i2))
    (r1 : Option Plane) (hr1_eq : r1.isSome = has_rR)
    (hpB_fresh : C.poly.v i1 ∉ F.proc ∧ C.poly.v i1 ∉ F.charged)
    (hpNext_fresh : C.poly.v i2 ∉ F.proc ∧ C.poly.v i2 ∉ F.charged)
    (hwB_fresh : wB ∉ F.proc ∧ wB ∉ F.charged)
    (hqB_fresh : qInt (C.poly.v i1) (C.poly.v i2) ∉ F.proc ∧
      qInt (C.poly.v i1) (C.poly.v i2) ∉ F.charged)
    (hwB_only_wA : ∀ x ∈ F.proc, dist x wB = 1 → aw = true ∧ x = F.wA)
    (hwB_ext : (unitNbs M.X wB ∩ (F.charged \ insOpt r1 ∅)).card ≤ ext_wb)
    (hqB_no_proc : ∀ x ∈ F.proc, dist x (qInt (C.poly.v i1) (C.poly.v i2)) ≠ 1)
    (hqB_ext : (unitNbs M.X (qInt (C.poly.v i1) (C.poly.v i2)) ∩
      (F.charged \ insOpt r1 ∅)).card ≤ qR1_ext)
    (hwB_qB : dist wB (qInt (C.poly.v i1) (C.poly.v i2)) = 1 → aqR = true)
    (hr1_spec : ∀ r, r1 = some r →
      r ∈ M.X ∧
      r ∉ insert (C.poly.v i1) (insert (qInt (C.poly.v i1) (C.poly.v i2)) (insert wB F.proc)) ∧
      (∀ x ∈ insert (C.poly.v i1) (insert (qInt (C.poly.v i1) (C.poly.v i2)) F.proc),
        dist x r = 1 → x = qInt (C.poly.v i1) (C.poly.v i2) ∨ (x ∈ F.proc ∧ r ∈ F.charged)) ∧
      (dist wB r = 1 → ra = true))
    (hknown : ∀ x, (x = F.pA ∨ x = F.wA ∨ x = wB) →
      ∀ v ∈ unitNbs M.X x, v ∈ W ∨ v ∈ F.proc →
        v ∈ insert wB (insert F.pA (insert F.wA F.charged)) ∪
            insert (C.poly.v i1) (insert (qInt (C.poly.v i1) (C.poly.v i2)) (insOpt r1 ∅))) :
    ∃ S : MidNtToRunStep F has_rR aw aqR ra ext_wb qR1_ext,
      S.pB = C.poly.v i1 ∧ S.wB = wB ∧ S.qB = qInt (C.poly.v i1) (C.poly.v i2) ∧
      RunFrontierCov C S.nextFrontier i1 ∧
      RunCompl S.nextFrontier W ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1))
        S.nextFrontier.proc ∧
      unitNbs M.X (C.poly.v i1) ⊆
        insert (C.poly.v i2) (insert (qInt (C.poly.v i1) (C.poly.v i2)) S.nextFrontier.charged) ∧
      SoundPool10 S.nextFrontier (poolBridgeMidNtToRun has_rR aw aqR ra ext_wb qR1_ext P) := by
  classical
  subst hi; subst h1; subst h2
  have e1 : C.poly.next (intVert C (cycShift (numIntervals_pos C) r0 t) c) = intVert C (cycShift (numIntervals_pos C) r0 t) (c + 1) := intVert_next C _ c
  have e2 : C.poly.next (C.poly.next (intVert C (cycShift (numIntervals_pos C) r0 t) c)) = intVert C (cycShift (numIntervals_pos C) r0 t) (c + 2) := by
    rw [e1]; exact intVert_next C _ (c + 1)
  have hwB_nb : wB ∈ unitNbs M.X (C.poly.v (C.poly.next (intVert C (cycShift (numIntervals_pos C) r0 t) c))) := by rw [hwB_nbs]; simp
  have hwB_int : wB ∈ bdIntNbs M.X C (C.poly.next (intVert C (cycShift (numIntervals_pos C) r0 t) c)) := by
    unfold bdIntNbs
    rw [C.poly.prev_next]
    exact Finset.mem_erase.mpr ⟨hwB_ne.1, Finset.mem_erase.mpr ⟨hwB_ne.2.2.1, hwB_nb⟩⟩
  have hL_pB : LeftEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'(blockOf_lt_length nodeGeom ht))
      .deep (C.poly.v (C.poly.next (intVert C (cycShift (numIntervals_pos C) r0 t) c))) := by
    rw [e1]; exact interval_p_leftDeep hg ht hnm1 (by omega)
  have hL_qB : LeftEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'(blockOf_lt_length nodeGeom ht))
      .deep (qInt (C.poly.v (C.poly.next (intVert C (cycShift (numIntervals_pos C) r0 t) c)))
        (C.poly.v (C.poly.next (C.poly.next (intVert C (cycShift (numIntervals_pos C) r0 t) c))))) := by
    rw [e2, e1]
    exact interval_q_leftDeep hg ht hnm1 (j := c + 1) (by omega) (by rw [← e1]; exact htriR)
  have hL_wB : LeftEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'(blockOf_lt_length nodeGeom ht))
      .deep wB :=
    interval_midnt_wB_leftDeep hg ht hnm1 (e := c) hc1 (by omega) hnt htriL0
      (by rw [← e1]; exact htriR) (by rw [← e1]; exact hwB_int)
      (by rw [← e2, ← e1]; exact hwB_ne.2.2.2)
  have hclose : ∀ x, (x = F.pA ∨ x = F.wA ∨ x = wB) → unitNbs M.X x ⊆ _ := fun x hx =>
    unitNbs_subset_of_midNtCompl hcompl
      (fun v hv => Finset.mem_union_left _ (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv))))
      (hknown x hx)
  obtain ⟨S, hSpB, hSwB, hSqB, hRcov, hSP⟩ :=
    outer_bridgeMidNtToRun_deg4_cov C hcov hP htriR wB hwB_nbs (Finset.mem_filter.mp hwB_nb).1
      ⟨hwB_ne.2.1, hwB_ne.2.2.2⟩ r1 hr1_eq hpB_fresh hpNext_fresh hwB_fresh hqB_fresh
      hwB_only_wA hwB_ext hqB_no_proc hqB_ext hwB_qB hr1_spec hclose
  obtain ⟨hm_wB, hm_pA, _⟩ := midNtToRun_next_charged_mem S
  refine ⟨S, hSpB, hSwB, hSqB, hRcov, runCompl_midNtToRun S hcompl, ?_, ?_, hSP⟩
  · change OwnedBefore _ _ _ _ _ (insert S.pB (insert S.qB (insert S.wB F.proc)))
    rw [hSpB, hSqB, hSwB]
    exact ownedBefore_succ_insert ht hL_pB
      (ownedBefore_succ_insert ht hL_qB (ownedBefore_succ_insert ht hL_wB hown))
  · intro v hv
    rw [hwB_nbs] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by rw [← hcov.hpA]; exact hm_pA))
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hSwB ▸ hm_wB))

/-- **`mid-nt` Right Corner into the Junction (`midnt_toR0_finish`):**
when the non-triangular edge `e = c` is the penultimate edge (`e + 2 = D`, `tri (D - 1)`), wraps
`OuterRunBridge.outer_bridgeMidNtToR0_cov` and closes the interval with
`winInv2_finish_nonM1_std`: `WinInv2 … 0 (t + 1) (.std F')` with the `poolBridgeMidNtToR0` pool.
`hclose_cov` is discharged from `MidNtCompl F W` up to the reserved/processed neighbors. -/
theorem midnt_toR0_finish {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (htL : (nodeGeom (rule.nodes[t]'ht)).tL = true)
    {c : Nat} (hc1 : 1 ≤ c) (hcD : c + 2 = intLen C (cycShift (numIntervals_pos C) r0 t))
    {i i1 i2 : Fin C.poly.verts.length}
    (hi : i = intVert C (cycShift (numIntervals_pos C) r0 t) c)
    (h1 : C.poly.next i = i1) (h2 : C.poly.next i1 = i2)
    {F : MidNtFrontier M} {P : List DPMidNt} {aw aqR : Bool} {ext_wb : Nat} {W : Finset Plane}
    (hcov : MidNtCov C F i) (hcompl : MidNtCompl F W)
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F.proc)
    (hP : SoundPoolMidNt F P)
    (hnt : ¬ isTriEdge M.X C i)
    (htriL0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (c - 1)))
    (htri_end : isTriEdge M.X C i1)
    (S : MidNtToR0Step F aw aqR ext_wb)
    (hpB_eq : S.pB = C.poly.v i1) (hpD_eq : S.pD = C.poly.v i2)
    (hqB_eq : S.qB = qInt (C.poly.v i1) (C.poly.v i2))
    (hwB_nb : dist (C.poly.v i1) S.wB = 1)
    (hknown : ∀ x, (x = F.pA ∨ x = F.wA ∨ x = S.pB ∨ x = S.wB) →
      ∀ v ∈ unitNbs M.X x, v ∈ W ∨ v ∈ F.proc →
        v ∈ S.nextFrontier.charged ∪ S.nextFrontier.deferred) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F') ∧
      SoundJuncPool (.std F') (.std (poolBridgeMidNtToR0 aw aqR ext_wb P)) ∧
      WinInv2 C nodeGeom r0 rule 0 (t + 1) (.std F') := by
  classical
  subst hi; subst h1; subst h2
  have e1 : C.poly.next (intVert C (cycShift (numIntervals_pos C) r0 t) c) = intVert C (cycShift (numIntervals_pos C) r0 t) (c + 1) := intVert_next C _ c
  have e2 : C.poly.next (C.poly.next (intVert C (cycShift (numIntervals_pos C) r0 t) c)) = intVert C (cycShift (numIntervals_pos C) r0 t) (c + 2) := by
    rw [e1]; exact intVert_next C _ (c + 1)
  have hjunc : C.poly.next (C.poly.next (intVert C (cycShift (numIntervals_pos C) r0 t) c)) =
      deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)) := by
    rw [e2, hcD, intVert_last, cycNext_eq_cycShift_one, cycShift_add]
  have hwB_nbX : S.wB ∈ unitNbs M.X (C.poly.v (C.poly.next (intVert C (cycShift (numIntervals_pos C) r0 t) c))) :=
    Finset.mem_filter.mpr ⟨S.hwB_X, hwB_nb⟩
  have hwB_int : S.wB ∈ bdIntNbs M.X C (C.poly.next (intVert C (cycShift (numIntervals_pos C) r0 t) c)) := by
    unfold bdIntNbs
    rw [C.poly.prev_next]
    exact Finset.mem_erase.mpr ⟨fun h => S.hwB_fresh.1 (by rw [h, ← hcov.hpA]; exact F.hpA_mem),
      Finset.mem_erase.mpr ⟨by rw [← hpD_eq]; exact S.hwB_fresh.2.2.1, hwB_nbX⟩⟩
  have hL_pB : LeftEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'(blockOf_lt_length nodeGeom ht))
      .p1 (C.poly.v (C.poly.next (intVert C (cycShift (numIntervals_pos C) r0 t) c))) := by
    rw [e1, show c + 1 = intLen C (cycShift (numIntervals_pos C) r0 t) - 1 by omega]
    exact interval_p_leftP1 ht
  have hL_wB : LeftEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'(blockOf_lt_length nodeGeom ht))
      .deep S.wB :=
    interval_midnt_wB_leftDeep hg ht hnm1 (e := c) hc1 (by omega) hnt htriL0
      (by rw [← e1]; exact htri_end) (by rw [← e1]; exact hwB_int)
      (by rw [← e2, ← e1, ← hqB_eq]; exact S.hwB_fresh.2.2.2)
  have hclose : ∀ x, (x = F.pA ∨ x = F.wA ∨ x = S.pB ∨ x = S.wB) →
      unitNbs M.X x ⊆ S.nextFrontier.charged ∪ S.nextFrontier.deferred := fun x hx =>
    unitNbs_subset_of_midNtCompl hcompl
      (fun v hv => Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv)))))
      (hknown x hx)
  obtain ⟨hFcov, hP13⟩ :=
    outer_bridgeMidNtToR0_cov C hcov hP S hpB_eq hpD_eq htri_end hqB_eq hclose
  have hown1 : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1))
      S.nextFrontier.proc := by
    change OwnedBefore _ _ _ _ _ (insert S.pD (insert S.pB (insert S.wB F.proc)))
    rw [hpD_eq, hpB_eq, hjunc]
    exact ownedBefore_succ_insert_junc ht
      (ownedBefore_succ_insert ht hL_pB (ownedBefore_succ_insert ht hL_wB hown))
  exact winInv2_finish_nonM1_std hg hcf ht hnm1 (tL_out := true) htL.symm (em_out := 0)
    (by decide) (fun _ => rfl) hown1 (by rw [← hjunc]; exact hFcov) rfl
    (fun u hu => by cases hu)
    (fun v hv => (Finset.notMem_empty _ hv).elim)
    (Finset.disjoint_left.mpr (fun v hv => (Finset.notMem_empty _ hv).elim)) hP13

/-! ## Section 3: Plain Defect Steps (`left_defect_step0_*`, `plain_step_mid`,
`right_defect_stepLast_finish`) and their Composition -/

/-- **Reserved set of a plain defect interval.** `W` contains the still-unprocessed boundary
vertices `p_1 … p_D` and triangular apexes `q_j` of interval `t`, and every reserved vertex adjacent
to an interior boundary vertex `p_{k+1}` is one of its four modeled neighbors. -/
structure PlainW {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r0 : Fin (numIntervals C)) (t : Nat) (W : Finset Plane) : Prop where
  hp : ∀ j, 1 ≤ j → j ≤ intLen C (cycShift (numIntervals_pos C) r0 t) → (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (j))) ∈ W
  hq : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (j)) → (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (j))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (j + 1)))) ∈ W
  hadj : ∀ v ∈ W, ∀ k, k + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) → dist (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) v = 1 →
    v = (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2))) ∨ v = (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k))) ∨
    (isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1)) ∧ v = (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2))))) ∨
    (isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (k)) ∧ v = (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1)))))

/-- **Mid-interval invariant of plain stepping.** `F` is the standard frontier at `p_j`
(`1 ≤ j`) of interval `t`, obtained from the pre-body frontier `F0` (at `p_0`) by zero-cost
complement charging of `M.X \ W` and `j` plain steps with empty `preSet`. -/
structure PlainMid {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r0 : Fin (numIntervals C)) (t : Nat) (W : Finset Plane) (F0 : Frontier M)
    (j : Nat) (F : Frontier M) : Prop where
  hcov : FrontierCov C F (intVert C (cycShift (numIntervals_pos C) r0 t) (j))
  hs : F.sCur = none
  hpre : F.preSet = ∅
  hq_some : ∀ k, j = k + 1 → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (k)) → F.qCur = some (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))))
  hproc : ∀ x ∈ F.proc, x ∈ F0.proc ∨ ∃ i, 1 ≤ i ∧ i ≤ j ∧ x = (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (i)))
  hch : ∀ v ∈ F.charged, v ∈ F0.charged ∨
    (F0.qCur = some v ∧ ¬ isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (0))) ∨
    (v ∈ M.X ∧ v ∉ W) ∨ (∃ i, i < j ∧ v = (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (i)))) ∨
    (∃ i, i + 1 < j ∧ v = (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (i))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (i + 1)))))
  hcompl : ∀ v ∈ M.X, v ∉ W → v ∉ F.proc → v ∈ F.charged ∪ F.deferred

/-- **Freshness of a reserved `.deep` right endpoint in a `PlainMid` frontier.** -/
theorem plainMid_deep_fresh {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : Nat} (ht : t < rule.nodes.length)
    {F0 : Frontier M} (hpre : PreBodyStd C nodeGeom r0 rule t F0)
    {W : Finset Plane} {j : Nat} {F : Frontier M} (hmid : PlainMid C r0 t W F0 j F)
    {y : Plane} (hyX : y ∈ M.X)
    (hyR : RightEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'(blockOf_lt_length nodeGeom ht))
      .deep y)
    (hyW : y ∈ W)
    (hp : ∀ i, 1 ≤ i → i ≤ j → y ≠ (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (i))))
    (hq : ∀ i, i + 1 < j → y ≠ (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (i))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (i + 1))))) :
    y ∉ F.proc ∧ y ∉ F.charged ∧
      (∀ x ∈ F.proc, dist x y = 1 → ∃ i, 1 ≤ i ∧ i ≤ j ∧ x = (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (i)))) := by
  classical
  have hb := blockOf_lt_length nodeGeom ht
  have hget : (ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'hb =
      nodeGeom (rule.nodes[t]'ht) := ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht
  obtain ⟨hy_ch0, hy_far⟩ := hpre.hdeep hb hyX hyR
  have hp0_proc : (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (0))) ∈ F0.proc := by
    rw [intVert_zero, ← hpre.hcov.hpCur]; exact F0.hp_mem
  refine ⟨?_, ?_, ?_⟩
  · intro hmem
    rcases hmid.hproc y hmem with h0 | ⟨i, hi1, hij, hyi⟩
    · exact (hy_far y h0).2.2 rfl
    · exact hp i hi1 hij hyi
  · intro hmem
    rcases hmid.hch y hmem with h0 | ⟨hq0, hnt⟩ | ⟨_, hnW⟩ | ⟨i, hij, hyi⟩ | ⟨i, hij, hyi⟩
    · exact hy_ch0 h0
    · have ht0f : ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'hb).t0 = false := by
        rw [hget]
        cases h : (nodeGeom (rule.nodes[t]'ht)).t0 with
        | false => rfl
        | true => exact absurd (by rw [intVert_zero]; exact (hg.hmatch t ht).2.2.2.2.2.1 h) hnt
      exact (hpre.hq_deep hb ht0f y hq0 hyR).2.2 rfl
    · exact hnW hyW
    · by_cases hi0 : i = 0
      · subst hi0; exact (hy_far _ hp0_proc).2.2 hyi.symm
      · exact hp i (by omega) (by omega) hyi
    · exact hq i hij hyi
  · intro x hx hd
    rcases hmid.hproc x hx with h0 | h
    · exact absurd hd (hy_far x h0).2.1
    · exact h

/-- **Side conditions of the plain step `p_{k+1} → p_{k+2}`** from a `PlainMid` frontier:
freshness and separation of `p_{k+2}` and (for a triangular edge) `q_{k+1}`, identification of
the live apex `F.qCur`, and the full neighbor cover of the retiring vertex `p_{k+1}`. -/
theorem plain_step_core {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : Nat} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {F0 : Frontier M} (hpre : PreBodyStd C nodeGeom r0 rule t F0)
    {W : Finset Plane} (hW : PlainW C r0 t W)
    {k : Nat} (hkD : k + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    {F : Frontier M} (hmid : PlainMid C r0 t W F0 (k + 1) F)
    (hapex : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (k)) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1)) → (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1)))) ≠ (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2))))) :
    (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2))) ∉ F.proc ∧ (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2))) ∉ F.charged ∧
    (∀ x ∈ F.proc, dist x (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2))) = 1 → x = F.pCur) ∧
    (∀ q, F.qCur = some q → q = (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1)))) ∧ isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (k))) ∧
    (∀ q, F.qCur = some q → q ≠ (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2))) ∧ dist (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2))) q ≠ 1) ∧
    (isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1)) →
      (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2)))) ∉ F.proc ∧ (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2)))) ∉ F.charged ∧
      (∀ q, F.qCur = some q → (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2)))) ≠ q) ∧
      (∀ x ∈ F.proc, dist x (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2)))) = 1 → x = F.pCur)) ∧
    (∀ v ∈ unitNbs M.X (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))), v = (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2))) ∨
      (isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1)) ∧ v = (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2))))) ∨ v ∈ F.charged ∪ F.deferred) := by
  classical
  have hT := hg.hT_bound t ht hnm1
  have hb := blockOf_lt_length nodeGeom ht
  have hprev : C.poly.prev (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1)) = (intVert C (cycShift (numIntervals_pos C) r0 t) (k)) := by
    rw [← intVert_next C _ k, C.poly.prev_next]
  have hpc : F.pCur = (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) := hmid.hcov.hpCur
  have hpk_ch : (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k))) ∈ F.charged := by
    have := hmid.hcov.hpPrev_ch; rwa [hprev] at this
  have hd12 : dist (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2))) = 1 := by
    have := C.edge_dist_one (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1)); rwa [intVert_next] at this
  have hqid : ∀ q, F.qCur = some q → q = (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1)))) ∧ isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (k)) := by
    intro q hq
    obtain ⟨htri, hqe⟩ := hmid.hcov.hq_tri q hq
    rw [hprev] at htri hqe
    exact ⟨hqe, htri⟩
  obtain ⟨hpN_np, hpN_nc, hpN_adj⟩ := plainMid_deep_fresh hg ht hpre hmid (C.mem_X (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2)))
    (interval_p_rightDeep hg ht hnm1 (by omega) hkD) (hW.hp (k + 2) (by omega) hkD)
    (fun i hi1 hij h => by
      by_cases hik : i ≤ k
      · exact (interval_p_p_dist_gt_one C _ (j₁ := i) (j₂ := k + 2) (by omega) hkD).2.2 h.symm
      · obtain rfl : i = k + 1 := by omega
        rw [h, dist_self] at hd12; norm_num at hd12)
    (fun i hij h =>
      (interval_p_q_dist_gt_one_left C _ hT (j₁ := i) (j₂ := k + 2) (by omega) hkD).2.2 h.symm)
  have hlq := interval_p_q_dist_gt_one_left C _ hT (j₁ := k) (j₂ := k + 2) (by omega) hkD
  refine ⟨hpN_np, hpN_nc, ?_, hqid, ?_, ?_, ?_⟩
  · intro x hx hd
    obtain ⟨i, hi1, hij, rfl⟩ := hpN_adj x hx hd
    by_cases hik : i ≤ k
    · exact absurd hd (interval_p_p_dist_gt_one C _ (j₁ := i) (j₂ := k + 2) (by omega) hkD).2.1
    · obtain rfl : i = k + 1 := by omega
      exact hpc.symm
  · intro q hq
    obtain ⟨rfl, _⟩ := hqid q hq
    exact ⟨hlq.2.2, by rw [dist_comm]; exact hlq.2.1⟩
  · intro htri
    have hqX : (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2)))) ∈ M.X := by
      have h := htri; unfold isTriEdge at h; rwa [intVert_next] at h
    have hqd := qInt_dists hd12
    obtain ⟨hqN_np, hqN_nc, hqN_adj⟩ := plainMid_deep_fresh hg ht hpre hmid hqX
      (interval_q_rightDeep hg ht hnm1 (j := k + 1) (by omega) (by omega) htri)
      (hW.hq (k + 1) (by omega) htri)
      (fun i hi1 hij h => by
        by_cases hik : i ≤ k
        · exact (interval_p_q_dist_gt_one_right C _ hT (j₁ := i) (j₂ := k + 1) (by omega) (by omega)).2.2 h.symm
        · obtain rfl : i = k + 1 := by omega
          have h1 := hqd.1; rw [h, dist_self] at h1; norm_num at h1)
      (fun i hij h =>
        (interval_q_q_dist_gt_one C _ hT (j₁ := i) (j₂ := k + 1) (by omega) (by omega)).2.2 h.symm)
    refine ⟨hqN_np, hqN_nc, ?_, ?_⟩
    · intro q hq
      obtain ⟨rfl, htk⟩ := hqid q hq
      exact (hapex htk htri).symm
    · intro x hx hd
      obtain ⟨i, hi1, hij, rfl⟩ := hqN_adj x hx hd
      by_cases hik : i ≤ k
      · exact absurd hd (interval_p_q_dist_gt_one_right C _ hT (j₁ := i) (j₂ := k + 1) (by omega) (by omega)).2.1
      · obtain rfl : i = k + 1 := by omega
        exact hpc.symm
  · intro v hv
    have hdv : dist (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) v = 1 := (Finset.mem_filter.mp hv).2
    by_cases hvW : v ∈ W
    · rcases hW.hadj v hvW k hkD hdv with rfl | rfl | ⟨htr, rfl⟩ | ⟨htr, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Finset.mem_union_left _ hpk_ch))
      · exact Or.inr (Or.inl ⟨htr, rfl⟩)
      · exact Or.inr (Or.inr (Finset.mem_union_right _
          ((mem_deferred_iff F _).mpr (Or.inr (Or.inl (hmid.hq_some k rfl htr))))))
    · by_cases hvP : v ∈ F.proc
      · rcases hmid.hproc v hvP with h0 | ⟨i, hi1, hij, rfl⟩
        · by_cases hk0 : k = 0
          · subst hk0
            have key : ∀ x ∈ F0.proc,
                dist x (C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 t)))) = 1 → x = F0.pCur :=
              hpre.hpNext_fr.2.2
            rw [← intVert_zero, intVert_next] at key
            have hv0 := key v h0 (by rw [dist_comm]; exact hdv)
            refine Or.inr (Or.inr (Finset.mem_union_left _ ?_))
            rw [hv0, hpre.hcov.hpCur, ← intVert_zero]; exact hpk_ch
          · have hfar := (hpre.hdeep hb (C.mem_X _)
              (interval_p_rightDeep hg ht hnm1 (j := k + 1) (by omega) (by omega))).2 v h0
            exact absurd (by rw [dist_comm]; exact hdv) hfar.2.1
        · exact absurd (hW.hp i hi1 (by omega)) hvW
      · exact Or.inr (Or.inr (hmid.hcompl v (Finset.mem_filter.mp hv).1 hvW hvP))

/-- Modeled neighbors `K_{k+1} = {p_k, p_{k+2}, q_k?, q_{k+1}?}` of the boundary vertex `p_{k+1}`
of interval `t` (`e j` is the triangle flag of edge `j`). -/
noncomputable def plainK {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r0 : Fin (numIntervals C)) (t : Nat) (e : ℕ → Bool) (k : ℕ) : Finset Plane :=
  insert (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k))) (insert (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2)))
    (insOpt (if e k then some (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1)))) else none)
      (insOpt (if e (k + 1) then some (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2)))) else none) ∅)))

lemma mem_plainK {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r0 : Fin (numIntervals C)} {t : Nat} {e : ℕ → Bool} {k : ℕ} {v : Plane} :
    v ∈ plainK C r0 t e k ↔ v = (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k))) ∨ v = (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2))) ∨
      (e k = true ∧ v = (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))))) ∨ (e (k + 1) = true ∧ v = (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2))))) := by
  classical
  unfold plainK
  cases e k <;> cases e (k + 1) <;> simp [mem_insOpt_iff, eq_comm]

private lemma mem_stepCharged {pc : Plane} {ch : Finset Plane} {qc : Option Plane} {m : Bool}
    {v : Plane} :
    v ∈ insert pc (if m = true then ch \ ∅
        else match qc with
          | some q => insert q (ch \ ∅)
          | none => ch \ ∅) ↔
      v = pc ∨ (m = false ∧ qc = some v) ∨ v ∈ ch := by
  classical
  cases m <;> cases qc <;> simp [eq_comm]

/-- The triangle flag of edge `0` of a non-`M1` interval is its `t0` flag. -/
lemma triFlag_zero_eq_t0 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : Nat} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {e : ℕ → Bool} (he : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) → (e j = true ↔ isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (j)))) :
    e 0 = (nodeGeom (rule.nodes[t]'ht)).t0 := by
  have hpos := intLen_pos C (cycShift (numIntervals_pos C) r0 t)
  cases h : (nodeGeom (rule.nodes[t]'ht)).t0 with
  | true =>
    exact (he 0 hpos).mpr (by rw [intVert_zero]; exact (hg.hmatch t ht).2.2.2.2.2.1 h)
  | false =>
    have hnt : ¬ isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (0)) := by
      rw [intVert_zero]; exact (hg.hmatch t ht).2.2.2.2.2.2.1 h hnm1
    cases h0 : e 0 with
    | false => rfl
    | true => exact absurd ((he 0 hpos).mp h0) hnt

/-- **Left Defect Step `0` from a Standard Pre-Body Frontier (`left_defect_step0_std`):**
for an interval of length `D ≥ 2`, complement-charges `M.X \ W` at zero cost and steps the first
edge `p_0 → p_1` via `outer_stepPlain_preSet_cov` with an EMPTY swap set
(`edge_is_tri = e 0 = t0`, `merge_q = qa_in && e 0`). All freshness side conditions are discharged
from `PreBodyStd`; the only local input is the static degree-type bound
`|N(p_1) \ {p_0, p_2, q_0?, q_1?}| ≤ ext_next`. The result is the `PlainMid … 1` invariant
(`FrontierCov C F1 (intVert C r 1)`, `F1.sCur = none`, `F1.preSet = ∅`, …) with ownership before
the next block. -/
theorem left_defect_step0_std {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : Nat} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hD : 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    {F0 : Frontier M} {P : List DP13}
    (hpre : PreBodyStd C nodeGeom r0 rule t F0) (hP : SoundPool13 F0 P)
    (hs0 : F0.sCur = none)
    (qa_in : Bool) (hqa : F0.qCur.isSome = qa_in)
    {W : Finset Plane} (hW : PlainW C r0 t W)
    {e : ℕ → Bool} (he : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) → (e j = true ↔ isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (j))))
    (ext_next : Nat)
    (hext : (unitNbs M.X (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (1))) \ plainK C r0 t e 0).card ≤ ext_next) :
    ∃ F1 : Frontier M,
      PlainMid C r0 t W F0 1 F1 ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F1.proc ∧
      SoundPool13 F1 (DPEval.poolStepPlain13 ext_next (e 0) qa_in (qa_in && e 0) P) := by
  classical
  have hb := blockOf_lt_length nodeGeom ht
  have he0 := triFlag_zero_eq_t0 hg ht hnm1 he
  rw [he0]
  have hp0 : (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (0))) = C.poly.v (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) := by rw [intVert_zero]
  have hp1 : (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (1))) = C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 t))) := by
    rw [← intVert_zero C (cycShift (numIntervals_pos C) r0 t), intVert_next]
  have ht0tri : (nodeGeom (rule.nodes[t]'ht)).t0 = true → isTriEdge M.X C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) :=
    (hg.hmatch t ht).2.2.2.2.2.1
  have ht0nt : (nodeGeom (rule.nodes[t]'ht)).t0 = false → ¬ isTriEdge M.X C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) :=
    fun h => (hg.hmatch t ht).2.2.2.2.2.2.1 h hnm1
  have hP1W : C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 t))) ∈ W := by
    rw [← hp1]; exact hW.hp 1 le_rfl (by omega)
  have hQ0W : (nodeGeom (rule.nodes[t]'ht)).t0 = true →
      qInt (C.poly.v (deg3Idx C (cycShift (numIntervals_pos C) r0 t))) (C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 t)))) ∈ W := by
    intro h
    rw [← hp1, ← hp0]
    exact hW.hq 0 (by omega) (by rw [intVert_zero]; exact ht0tri h)
  have hpCurW : unitNbs M.X F0.pCur ⊆ W ∪ F0.charged ∪ F0.deferred := by
    intro v hv
    rcases preBodyStd_pCur_nbs hg ht hpre v hv with rfl | ⟨ht0, rfl⟩ | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hP1W)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hQ0W ht0))
    · rcases Finset.mem_union.mp h with hc | hd
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hc)
      · exact Finset.mem_union_right _ hd
  obtain ⟨Fc, hcp, hcch, hcpc, hcq, hcs, hcpre, hcovc, hPc, hcomplc⟩ :=
    outer_complCharge13 C hpre.hcov hP hpre.hpre_empty W hpCurW
  have hc_of : ∀ v, v ∈ W → v ∉ F0.charged → v ∉ Fc.charged := by
    intro v hvW hv0 hvc
    rw [hcch] at hvc
    rcases Finset.mem_union.mp hvc with h | h
    · exact hv0 h
    · exact (Finset.mem_sdiff.mp h).2
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hvW)))
  have hc_sub : F0.charged ⊆ Fc.charged := by
    intro v hv; rw [hcch]; exact Finset.mem_union_left _ hv
  have hc_split : ∀ v ∈ Fc.charged, v ∈ F0.charged ∨ (v ∈ M.X ∧ v ∉ W) := by
    intro v hv
    rw [hcch] at hv
    rcases Finset.mem_union.mp hv with h | h
    · exact Or.inl h
    · obtain ⟨hvX, hn⟩ := Finset.mem_sdiff.mp h
      exact Or.inr ⟨hvX, fun hw => hn
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hw)))⟩
  have hdefc : ∀ v, v ∈ Fc.deferred ↔ v ∈ F0.deferred := by
    intro v; rw [mem_deferred_iff, mem_deferred_iff, hcpc, hcq, hcs]
  have hqa_some : ∀ q, F0.qCur = some q → qa_in = true := by
    intro q hq; rw [← hqa, hq]; rfl
  have hqa_none : qa_in = false → F0.qCur = none := by
    intro h
    cases hq : F0.qCur with
    | none => rfl
    | some q => rw [hqa_some q hq] at h; cases h
  -- the incoming apex is the shared apex `q_0` whenever both junction edges are triangular
  have hq_shared : (nodeGeom (rule.nodes[t]'ht)).t0 = true → ∀ q, F0.qCur = some q →
      q = qInt (C.poly.v (deg3Idx C (cycShift (numIntervals_pos C) r0 t))) (C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 t)))) := by
    intro ht0 q hq
    obtain ⟨htri_in, hqe⟩ := hpre.hcov.hq_tri q hq
    rw [hqe]
    exact (tri_deg3_shared_apex M.hX C _ (deg3Idx_deg C _) htri_in (ht0tri ht0)).1
  have hKdisj : ∀ v ∈ plainK C r0 t e 0, v ∉ Fc.charged := by
    intro v hv
    rcases mem_plainK.mp hv with rfl | rfl | ⟨he0T, rfl⟩ | ⟨he1T, rfl⟩
    · rw [hp0, ← hpre.hcov.hpCur, ← hcpc]; exact Fc.hp_not_ch
    · exact hc_of _ (hW.hp 2 (by omega) hD)
        (hpre.hdeep hb (C.mem_X _) (interval_p_rightDeep hg ht hnm1 (j := 2) le_rfl hD)).1
    · have ht0T : (nodeGeom (rule.nodes[t]'ht)).t0 = true := he0 ▸ he0T
      refine hc_of _ (hW.hq 0 (by omega) ((he 0 (by omega)).mp he0T)) ?_
      rw [hp0, hp1]
      cases hq : F0.qCur with
      | none => exact ((hpre.hqNext_fr ht ht0T).2 hq).1
      | some q => rw [← hq_shared ht0T q hq]; exact (F0.hq_sub q hq).2.2
    · have htri1 := (he 1 (by omega)).mp he1T
      have hqX : (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (1))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (2)))) ∈ M.X := by
        have h := htri1; unfold isTriEdge at h; rwa [intVert_next] at h
      exact hc_of _ (hW.hq 1 (by omega) htri1)
        (hpre.hdeep hb hqX (interval_q_rightDeep hg ht hnm1 (j := 1) le_rfl (by omega) htri1)).1
  have hpN_ext : (unitNbs M.X (C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 t)))) ∩
      (Fc.charged \ ∅)).card ≤ ext_next := by
    rw [Finset.sdiff_empty, ← hp1]
    exact (inter_charged_card_le_sdiff hKdisj).trans hext
  obtain ⟨F1, h1p, h1ch, h1pc, h1q, h1s, h1pre, hcov1, hP1⟩ :=
    outer_stepPlain_preSet_cov C hcovc (hcs.trans hs0) hPc ∅ (Finset.empty_subset _)
      (Finset.empty_subset _) ext_next (nodeGeom (rule.nodes[t]'ht)).t0 qa_in
      (qa_in && (nodeGeom (rule.nodes[t]'ht)).t0)
      (by rw [hcq]; exact hqa) ht0tri
      (fun hm => by
        obtain ⟨hqaT, ht0T⟩ : qa_in = true ∧ (nodeGeom (rule.nodes[t]'ht)).t0 = true := by
          simpa using hm
        obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (hqa.trans hqaT)
        obtain ⟨htri_in, hqe⟩ := hpre.hcov.hq_tri q hq
        exact ⟨ht0T, htri_in, deg3Idx_deg C _, by rw [hcq, hq, hqe]⟩)
      (by rw [hcp]; exact hpre.hpNext_fr.1)
      (hc_of _ hP1W hpre.hpNext_fr.2.1)
      (fun x hx hd => by rw [hcp] at hx; rw [hcpc]; exact hpre.hpNext_fr.2.2 x hx hd)
      hpN_ext
      (fun q hq heq => by
        rw [hcq] at hq
        have hqe := (hpre.hcov.hq_tri q hq).2
        rw [heq] at hqe
        have hd := (qInt_dists (C.edge_dist_one (C.poly.prev (deg3Idx C (cycShift (numIntervals_pos C) r0 t))))).1
        rw [C.poly.next_prev, ← hqe] at hd
        exact dist_prev_next_ne_one C _ hd)
      (fun hm q hq hd => by
        rw [hcq] at hq
        have ht0F : (nodeGeom (rule.nodes[t]'ht)).t0 = false := by
          have := hqa_some q hq; simpa [this] using hm
        have hqe := (hpre.hcov.hq_tri q hq).2
        have hd0 := (qInt_dists (C.edge_dist_one (C.poly.prev (deg3Idx C (cycShift (numIntervals_pos C) r0 t))))).2
        rw [C.poly.next_prev, ← hqe] at hd0
        exact ht0nt ht0F ((isTriEdge_iff_exists_common_nb C _).mpr ⟨q, (F0.hq_sub q hq).1, hd0, hd⟩))
      (fun ht0T => by
        have hto := deg3_unitNbs_of_tri_out C _ (deg3Idx_deg C (cycShift (numIntervals_pos C) r0 t)) (ht0tri ht0T)
        have hfr := hpre.hqNext_fr ht ht0T
        refine ⟨by rw [hcp]; exact hfr.1, hto.2.2.1,
          by rw [hcpc, hpre.hcov.hpCur]; exact hto.2.1, fun hm => ?_⟩
        have hqn : F0.qCur = none := hqa_none (by simpa [ht0T] using hm)
        exact ⟨hc_of _ (hQ0W ht0T) (hfr.2 hqn).1,
          fun q hq => (by rw [hcq, hqn] at hq; cases hq),
          fun x hx hd => (by rw [hcp] at hx; rw [hcpc]; exact (hfr.2 hqn).2 x hx hd)⟩)
      (by
        intro v hv
        rw [hcpc] at hv
        rcases preBodyStd_pCur_nbs hg ht hpre v hv with rfl | ⟨ht0T, rfl⟩ | h
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (mem_insOpt_iff.mpr (Or.inl (by simp only [ht0T, ↓reduceIte])))
        · refine Finset.mem_insert_of_mem (mem_insOpt_iff.mpr (Or.inr (Finset.mem_insert_of_mem ?_)))
          rcases Finset.mem_union.mp h with hc | hd
          · exact Finset.mem_union_left _ (hc_sub hc)
          · exact Finset.mem_union_right _ ((hdefc v).mpr hd))
  have hF1ch : ∀ v, v ∈ F1.charged ↔ v = Fc.pCur ∨
      ((qa_in && (nodeGeom (rule.nodes[t]'ht)).t0) = false ∧ Fc.qCur = some v) ∨ v ∈ Fc.charged := by
    intro v; rw [h1ch]; exact mem_stepCharged
  have hcpc0 : Fc.pCur = (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (0))) := by rw [hcpc, hpre.hcov.hpCur, hp0]
  have hF1q : ∀ k, 1 = k + 1 → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (k)) → F1.qCur = some (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1)))) := by
    intro k hk htr
    obtain rfl : k = 0 := by omega
    have ht0T : (nodeGeom (rule.nodes[t]'ht)).t0 = true := he0 ▸ (he 0 (by omega)).mpr htr
    rw [h1q, hp0, hp1]; simp only [ht0T, ↓reduceIte]
  refine ⟨F1, ⟨?_, h1s, h1pre, hF1q, ?_, ?_, ?_⟩, ?_, hP1⟩
  · have hnx : C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) = (intVert C (cycShift (numIntervals_pos C) r0 t) (1)) := by
      rw [← intVert_zero C (cycShift (numIntervals_pos C) r0 t), intVert_next]
    rw [← hnx]; exact hcov1
  · intro x hx
    rw [h1p] at hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Or.inr ⟨1, le_rfl, le_rfl, hp1.symm⟩
    · rw [hcp] at hx; exact Or.inl hx
  · intro v hv
    rcases (hF1ch v).mp hv with rfl | ⟨hm, hq⟩ | hc
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0, by omega, hcpc0⟩)))
    · rw [hcq] at hq
      have ht0F : (nodeGeom (rule.nodes[t]'ht)).t0 = false := by
        have := hqa_some v hq; simpa [this] using hm
      exact Or.inr (Or.inl ⟨hq, by rw [intVert_zero]; exact ht0nt ht0F⟩)
    · rcases hc_split v hc with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
  · intro v hvX hvW hvP
    have hvPc : v ∉ Fc.proc := fun h => hvP (by rw [h1p]; exact Finset.mem_insert_of_mem h)
    rcases Finset.mem_union.mp (hcomplc v hvX hvW hvPc) with hc | hd
    · exact Finset.mem_union_left _ ((hF1ch v).mpr (Or.inr (Or.inr hc)))
    · rcases (mem_deferred_iff Fc v).mp hd with rfl | hq | hs
      · exact Finset.mem_union_left _ ((hF1ch _).mpr (Or.inl rfl))
      · by_cases hm : (qa_in && (nodeGeom (rule.nodes[t]'ht)).t0) = true
        · obtain ⟨_, ht0T⟩ : qa_in = true ∧ (nodeGeom (rule.nodes[t]'ht)).t0 = true := by
            simpa using hm
          refine Finset.mem_union_right _ ((mem_deferred_iff F1 v).mpr (Or.inr (Or.inl ?_)))
          rw [h1q, hq_shared ht0T v (hcq ▸ hq)]; simp only [ht0T, ↓reduceIte]
        · exact Finset.mem_union_left _
            ((hF1ch v).mpr (Or.inr (Or.inl ⟨Bool.eq_false_iff.mpr hm, hq⟩)))
      · rw [hcs, hs0] at hs; cases hs
  · rw [h1p, hcp]
    have hown0 := ownedBefore_succ hg ht hnm1 hpre.hown
    by_cases hD2 : intLen C (cycShift (numIntervals_pos C) r0 t) = 2
    · have hL := interval_p_leftP1 (C := C) (nodeGeom := nodeGeom) (r0 := r0) (rule := rule) ht
      rw [hD2] at hL
      rw [← hp1]
      exact ownedBefore_succ_insert ht hL hown0
    · rw [← hp1]
      exact ownedBefore_succ_insert ht (interval_p_leftDeep hg ht hnm1 (j := 1) (by omega)) hown0

private lemma mem_stepChargedSw {pc : Plane} {ch Sw : Finset Plane} {qc : Option Plane}
    {v : Plane} :
    v ∈ insert pc (if false = true then ch \ Sw
        else match qc with
          | some q => insert q (ch \ Sw)
          | none => ch \ Sw) ↔
      v = pc ∨ qc = some v ∨ (v ∈ ch ∧ v ∉ Sw) := by
  classical
  cases qc <;> simp [eq_comm]

/-- **Generic plain step `p_{k+1} → p_{k+2}` from a `PlainMid` frontier (`plain_step_apply`):**
applies `outer_stepPlain_preSet_cov` (`edge_is_tri = e (k+1)`, `prev_q_alive = e k`,
`merge_q = false`) with an arbitrary swap set `Sw ⊆ N(p_{k+2}) ∩ F.charged`; every freshness and
separation side condition is discharged by `plain_step_core`. -/
theorem plain_step_apply {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : Nat} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {F0 : Frontier M} (hpre : PreBodyStd C nodeGeom r0 rule t F0)
    {W : Finset Plane} (hW : PlainW C r0 t W)
    {k : Nat} (hkD : k + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    {F : Frontier M} {P : List DP13} (hmid : PlainMid C r0 t W F0 (k + 1) F)
    (hP : SoundPool13 F P)
    {e : ℕ → Bool} (he : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) → (e j = true ↔ isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (j))))
    (hapex : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (k)) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1)) → (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1)))) ≠ (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2)))))
    (Sw : Finset Plane) (hSw_sub : Sw ⊆ F.charged) (hSw_nb : Sw ⊆ unitNbs M.X (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2))))
    (ext_next : Nat)
    (hext : (unitNbs M.X (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2))) ∩ (F.charged \ Sw)).card ≤ ext_next) :
    ∃ F' : Frontier M,
      F'.proc = insert (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2))) F.proc ∧
      (∀ v, v ∈ F'.charged ↔ v = (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) ∨ F.qCur = some v ∨ (v ∈ F.charged ∧ v ∉ Sw)) ∧
      F'.pCur = (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2))) ∧
      F'.qCur = (if e (k + 1) then some (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2)))) else none) ∧
      F'.sCur = none ∧ F'.preSet = Sw ∧
      FrontierCov C F' (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2)) ∧
      SoundPool13 F' (DPEval.poolStepPlain13 ext_next (e (k + 1)) (e k) false P) := by
  classical
  obtain ⟨hpN_np, hpN_nc, hpN_only, hqid, hqold, hqN, hnbs⟩ :=
    plain_step_core hg ht hnm1 hpre hW hkD hmid hapex
  have e2 : C.poly.next (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1)) = (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2)) := intVert_next C _ (k + 1)
  have hpc : F.pCur = (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) := hmid.hcov.hpCur
  have hprevq : F.qCur.isSome = e k := by
    cases hek : e k with
    | true => rw [hmid.hq_some k rfl ((he k (by omega)).mp hek)]; rfl
    | false =>
      cases hq : F.qCur with
      | none => rfl
      | some q =>
        have h := (he k (by omega)).mpr (hqid q hq).2
        rw [hek] at h; cases h
  have hd12 : dist (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2))) = 1 := by
    have := C.edge_dist_one (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1)); rwa [intVert_next] at this
  have hqd := qInt_dists hd12
  have hqN_free : e (k + 1) = true →
      (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2)))) ∉ F.proc ∧ (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2)))) ≠ (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2))) ∧ (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2)))) ≠ F.pCur ∧
      (false = false → (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2)))) ∉ F.charged ∧ (∀ q, F.qCur = some q → (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2)))) ≠ q) ∧
        (∀ x ∈ F.proc, dist x (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2)))) = 1 → x = F.pCur)) := by
    intro heT
    obtain ⟨a, b, c, d⟩ := hqN ((he (k + 1) (by omega)).mp heT)
    refine ⟨a, ?_, ?_, fun _ => ⟨b, c, d⟩⟩
    · intro h; have h2 := hqd.2; rw [h, dist_self] at h2; norm_num at h2
    · rw [hpc]; intro h; have h1 := hqd.1; rw [h, dist_self] at h1; norm_num at h1
  have hpCur_cov : unitNbs M.X F.pCur ⊆
      insert (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2)))
        (insOpt (if e (k + 1) then some (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2)))) else none)
          (insert F.pCur (F.charged ∪ F.deferred))) := by
    intro v hv
    rw [hpc] at hv
    rcases hnbs v hv with rfl | ⟨htr, rfl⟩ | h
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (mem_insOpt_iff.mpr (Or.inl (by
        simp only [(he (k + 1) (by omega)).mpr htr, ↓reduceIte])))
    · exact Finset.mem_insert_of_mem (mem_insOpt_iff.mpr (Or.inr (Finset.mem_insert_of_mem h)))
  obtain ⟨F', h1p, h1ch, h1pc, h1q, h1s, h1pre, hcov1, hP1⟩ :=
    outer_stepPlain_preSet_cov C hmid.hcov hmid.hs hP Sw hSw_sub
      (by rw [e2]; exact hSw_nb) ext_next (e (k + 1)) (e k) false
      hprevq (fun h => (he (k + 1) (by omega)).mp h) (fun hm => by cases hm)
      (by rw [e2]; exact hpN_np) (by rw [e2]; exact hpN_nc) (by rw [e2]; exact hpN_only)
      (by rw [e2]; exact hext)
      (fun q hq => by rw [e2]; exact (hqold q hq).1)
      (fun _ q hq => by rw [e2]; exact (hqold q hq).2)
      (by rw [e2]; exact hqN_free) (by rw [e2]; exact hpCur_cov)
  rw [e2] at h1p h1pc h1q hcov1
  refine ⟨F', h1p, ?_, h1pc, h1q, h1s, h1pre, hcov1, hP1⟩
  intro v
  rw [h1ch, ← hpc]
  exact mem_stepChargedSw

/-- **Interior Plain Step (`plain_step_mid`):** steps `p_{k+1} → p_{k+2}` (`k + 3 ≤ D`) with an
EMPTY swap set, preserving the `PlainMid` invariant and ownership before the next block. The only
local input besides the adjacent-apex distinctness is the static degree-type bound
`|N(p_{k+2}) \ {p_{k+1}, p_{k+3}, q_{k+1}?, q_{k+2}?}| ≤ ext_next`. -/
theorem plain_step_mid {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : Nat} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {F0 : Frontier M} (hpre : PreBodyStd C nodeGeom r0 rule t F0)
    {W : Finset Plane} (hW : PlainW C r0 t W)
    {k : Nat} (hkD : k + 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    {F : Frontier M} {P : List DP13} (hmid : PlainMid C r0 t W F0 (k + 1) F)
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F.proc) (hP : SoundPool13 F P)
    {e : ℕ → Bool} (he : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) → (e j = true ↔ isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (j))))
    (hapex : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (k)) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1)) → (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1)))) ≠ (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2)))))
    (ext_next : Nat)
    (hext : (unitNbs M.X (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2))) \ plainK C r0 t e (k + 1)).card ≤ ext_next) :
    ∃ F' : Frontier M,
      PlainMid C r0 t W F0 (k + 2) F' ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F'.proc ∧
      SoundPool13 F' (DPEval.poolStepPlain13 ext_next (e (k + 1)) (e k) false P) := by
  classical
  have hT := hg.hT_bound t ht hnm1
  obtain ⟨_, _, _, hqid, _, hqN, _⟩ :=
    plain_step_core hg ht hnm1 hpre hW (by omega) hmid hapex
  have hpc : F.pCur = (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) := hmid.hcov.hpCur
  have hK : ∀ v ∈ plainK C r0 t e (k + 1), v = (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) ∨ v = (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 3))) ∨
      (e (k + 1) = true ∧ v = (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2))))) ∨ (e (k + 2) = true ∧ v = (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 3))))) :=
    fun v hv => mem_plainK.mp hv
  have hKdisj : ∀ v ∈ plainK C r0 t e (k + 1), v ∉ F.charged := by
    intro v hv
    rcases hK v hv with rfl | rfl | ⟨he1T, rfl⟩ | ⟨he2T, rfl⟩
    · rw [← hpc]; exact F.hp_not_ch
    · exact (plainMid_deep_fresh hg ht hpre hmid (C.mem_X _)
        (interval_p_rightDeep hg ht hnm1 (j := k + 3) (by omega) hkD) (hW.hp (k + 3) (by omega) hkD)
        (fun i hi1 hij h =>
          (interval_p_p_dist_gt_one C _ (j₁ := i) (j₂ := k + 3) (by omega) hkD).2.2 h.symm)
        (fun i hij h =>
          (interval_p_q_dist_gt_one_left C _ hT (j₁ := i) (j₂ := k + 3) (by omega) hkD).2.2 h.symm)).2.1
    · exact (hqN ((he (k + 1) (by omega)).mp he1T)).2.1
    · have htri2 := (he (k + 2) (by omega)).mp he2T
      have hqX : (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 3)))) ∈ M.X := by
        have h := htri2; unfold isTriEdge at h; rwa [intVert_next] at h
      exact (plainMid_deep_fresh hg ht hpre hmid hqX
        (interval_q_rightDeep hg ht hnm1 (j := k + 2) (by omega) (by omega) htri2)
        (hW.hq (k + 2) (by omega) htri2)
        (fun i hi1 hij h =>
          (interval_p_q_dist_gt_one_right C _ hT (j₁ := i) (j₂ := k + 2) (by omega) (by omega)).2.2 h.symm)
        (fun i hij h =>
          (interval_q_q_dist_gt_one C _ hT (j₁ := i) (j₂ := k + 2) (by omega) (by omega)).2.2 h.symm)).2.1
  obtain ⟨F', h1p, h1ch, h1pc, h1q, h1s, h1pre, hcov1, hP1⟩ :=
    plain_step_apply hg ht hnm1 hpre hW (by omega) hmid hP he hapex ∅ (Finset.empty_subset _)
      (Finset.empty_subset _) ext_next
      (by rw [Finset.sdiff_empty]; exact (inter_charged_card_le_sdiff hKdisj).trans hext)
  refine ⟨F', ⟨hcov1, h1s, h1pre, ?_, ?_, ?_, ?_⟩, ?_, hP1⟩
  · intro k' hk' htr
    obtain rfl : k' = k + 1 := by omega
    change F'.qCur = some (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2))))
    rw [h1q]; simp only [(he (k + 1) (by omega)).mpr htr, ↓reduceIte]
  · intro x hx
    rw [h1p] at hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Or.inr ⟨k + 2, by omega, le_rfl, rfl⟩
    · rcases hmid.hproc x hx with h0 | ⟨i, hi1, hij, hxi⟩
      · exact Or.inl h0
      · exact Or.inr ⟨i, hi1, by omega, hxi⟩
  · intro v hv
    rcases (h1ch v).mp hv with rfl | hq | ⟨hc, _⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k + 1, by omega, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, by omega, (hqid v hq).1⟩)))
    · rcases hmid.hch v hc with h0 | h1 | h2 | ⟨i, hij, hvi⟩ | ⟨i, hij, hvi⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, by omega, hvi⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i, by omega, hvi⟩)))
  · intro v hvX hvW hvP
    have hvPF : v ∉ F.proc := fun h => hvP (by rw [h1p]; exact Finset.mem_insert_of_mem h)
    rcases Finset.mem_union.mp (hmid.hcompl v hvX hvW hvPF) with hc | hd
    · exact Finset.mem_union_left _
        ((h1ch v).mpr (Or.inr (Or.inr ⟨hc, Finset.notMem_empty _⟩)))
    · rcases (mem_deferred_iff F v).mp hd with rfl | hq | hs
      · exact Finset.mem_union_left _ ((h1ch _).mpr (Or.inl hpc))
      · exact Finset.mem_union_left _ ((h1ch v).mpr (Or.inr (Or.inl hq)))
      · rw [hmid.hs] at hs; cases hs
  · rw [h1p]
    by_cases hD4 : k + 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t)
    · exact ownedBefore_succ_insert ht (interval_p_leftDeep hg ht hnm1 (j := k + 2) (by omega)) hown
    · have hL := interval_p_leftP1 (C := C) (nodeGeom := nodeGeom) (r0 := r0) (rule := rule) ht
      have hidx : intLen C (cycShift (numIntervals_pos C) r0 t) - 1 = k + 2 := by omega
      rw [hidx] at hL
      exact ownedBefore_succ_insert ht hL hown

/-- **Right Defect Final Step into the Junction (`right_defect_stepLast_finish`):**
from the `PlainMid` frontier at `p_{D-1}` (`sCur = none`, empty `preSet`), executes the final edge
`p_{D-1} → p_D` via `outer_stepPlain_preSet_cov` with `ext_next = 0`
(`Sw = N(p_D) ∩ F.charged`), `edge_is_tri = e (D-1) = tL`, `merge_q = false`, and closes the
interval with `winInv2_finish_nonM1_std`. The swap set avoids the future-selectable set because
every future-selectable neighbor of `p_D` is reserved (`hW_fut`). -/
theorem right_defect_stepLast_finish {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {F0 : Frontier M} (hpre : PreBodyStd C nodeGeom r0 rule t F0)
    {W : Finset Plane} (hW : PlainW C r0 t W)
    (hW_fut : ∀ v ∈ (futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1))),
      dist (C.poly.v (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)))) v = 1 → v ∈ W)
    {k : Nat} (hkD : k + 2 = intLen C (cycShift (numIntervals_pos C) r0 t))
    {F : Frontier M} {P : List DP13} (hmid : PlainMid C r0 t W F0 (k + 1) F)
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F.proc) (hP : SoundPool13 F P)
    {e : ℕ → Bool} (he : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) → (e j = true ↔ isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (j))))
    (hapex : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (k)) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1)) → (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1)))) ≠ (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2))))) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) (e (k + 1)) (.std F') ∧
      SoundJuncPool (.std F') (.std (DPEval.poolStepPlain13 0 (e (k + 1)) (e k) false P)) ∧
      WinInv2 C nodeGeom r0 rule 0 (t + 1) (.std F') := by
  classical
  have hT := hg.hT_bound t ht hnm1
  have hb := blockOf_lt_length nodeGeom ht
  obtain ⟨_, hpN_nc, _, _, _, hqN, _⟩ :=
    plain_step_core hg ht hnm1 hpre hW (by omega) hmid hapex
  have e2 : C.poly.next (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1)) = (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2)) := intVert_next C _ (k + 1)
  have hjunc : (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2)) = deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)) := by
    rw [hkD, intVert_last, cycNext_eq_cycShift_one, cycShift_add]
  have hpc : F.pCur = (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) := hmid.hcov.hpCur
  have hprevD : C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) (cycShift (numIntervals_pos C) r0 t))) = (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1)) := by
    rw [← intVert_last C (cycShift (numIntervals_pos C) r0 t), ← hkD, ← e2, C.poly.prev_next]
  have htL_eq : e (k + 1) = (nodeGeom (rule.nodes[t]'ht)).tL := by
    cases h : (nodeGeom (rule.nodes[t]'ht)).tL with
    | true =>
      exact (he (k + 1) (by omega)).mpr (by
        have := (hg.hmatch t ht).2.2.2.2.2.2.2.1 h; rwa [hprevD] at this)
    | false =>
      have hnt : ¬ isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1)) := by
        have := (hg.hmatch t ht).2.2.2.2.2.2.2.2 h hnm1; rwa [hprevD] at this
      cases h1 : e (k + 1) with
      | false => rfl
      | true => exact absurd ((he (k + 1) (by omega)).mp h1) hnt
  obtain ⟨F1, h1p, h1ch, h1pc, h1q, h1s, h1pre, hcov1, hP1⟩ :=
    plain_step_apply hg ht hnm1 hpre hW (by omega) hmid hP he hapex
      (unitNbs M.X (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2))) ∩ F.charged) Finset.inter_subset_right Finset.inter_subset_left 0
      (by
        rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro v hv; obtain ⟨hnb, hsd⟩ := Finset.mem_inter.mp hv
        exact (Finset.mem_sdiff.mp hsd).2 (Finset.mem_inter.mpr ⟨hnb, (Finset.mem_sdiff.mp hsd).1⟩))
  have hown1 : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F1.proc := by
    rw [h1p, hjunc]
    exact ownedBefore_succ_insert_junc ht hown
  have hq_eq : F1.qCur.isSome = e (k + 1) := by
    rw [h1q]; cases e (k + 1) <;> rfl
  have hpre_sub : F1.preSet ⊆ unitNbs M.X F1.pCur \ (F1.charged ∪ F1.deferred) := by
    intro v hv
    rw [h1pre] at hv
    obtain ⟨hnb, hch⟩ := Finset.mem_inter.mp hv
    refine Finset.mem_sdiff.mpr ⟨by rw [h1pc]; exact hnb, ?_⟩
    rw [Finset.mem_union]; push Not
    refine ⟨fun hc1 => ?_, fun hd1 => ?_⟩
    · rcases (h1ch v).mp hc1 with rfl | hq | ⟨_, hn⟩
      · exact F.hp_not_ch (hpc ▸ hch)
      · exact (F.hq_sub v hq).2.2 hch
      · exact hn hv
    · rcases (mem_deferred_iff F1 v).mp hd1 with rfl | hq | hs
      · exact hpN_nc (h1pc ▸ hch)
      · rw [h1q] at hq
        cases he1 : e (k + 1) with
        | false => rw [he1] at hq; simp at hq
        | true =>
          rw [he1] at hq
          simp only [↓reduceIte, Option.some.injEq] at hq
          exact (hqN ((he (k + 1) (by omega)).mp he1)).2.1 (hq ▸ hch)
      · rw [h1s] at hs; cases hs
  have hpre_disj : Disjoint F1.preSet (futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1))) := by
    rw [h1pre]
    refine Finset.disjoint_left.mpr (fun v hv hfut => ?_)
    obtain ⟨hnb, hch⟩ := Finset.mem_inter.mp hv
    have hdv : dist (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2))) v = 1 := (Finset.mem_filter.mp hnb).2
    rcases hmid.hch v hch with h0 | ⟨hq0, hnt⟩ | ⟨_, hnW⟩ | ⟨i, hij, rfl⟩ | ⟨i, hij, rfl⟩
    · exact Finset.disjoint_left.mp hpre.hdisj h0
        (futureSelSet_anti C _ _ _ (by rw [blockOf_succ]; omega) hfut)
    · have hget : (ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'hb =
          nodeGeom (rule.nodes[t]'ht) := ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht
      have ht0f : ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'hb).t0 = false := by
        rw [hget]
        cases h : (nodeGeom (rule.nodes[t]'ht)).t0 with
        | false => rfl
        | true => exact absurd (by rw [intVert_zero]; exact (hg.hmatch t ht).2.2.2.2.2.1 h) hnt
      exact (hpre.hq_deep hb ht0f v hq0
        (interval_p_rightDeep hg ht hnm1 (j := k + 2) (by omega) (by omega))).2.1
        (by rw [dist_comm]; exact hdv)
    · exact hnW (hW_fut v hfut (by rw [← hjunc]; exact hdv))
    · exact (interval_p_p_dist_gt_one C (cycShift (numIntervals_pos C) r0 t) (j₁ := i) (j₂ := k + 2)
        (by omega) (le_of_eq hkD)).2.1 (by rw [dist_comm]; exact hdv)
    · exact (interval_p_q_dist_gt_one_left C _ hT (j₁ := i) (j₂ := k + 2) (by omega) (by omega)).2.1
        (by rw [dist_comm]; exact hdv)
  exact winInv2_finish_nonM1_std hg hcf ht hnm1 htL_eq (em_out := 0) (by decide) (fun _ => h1s)
    hown1 (by rw [← hjunc]; exact hcov1) hq_eq (fun u hu => by rw [h1s] at hu; cases hu)
    hpre_sub hpre_disj hP1

/-- **Left Defect Step `0` from an `M1` Output Frontier (`left_defect_step0_m1`):**
at a `t0 = true` junction of an interval of length `D ≥ 2` reached through an `M1` edge, steps the
first edge `p_0 → p_1` via `outer_stepA5FromM1_preSet_cov`. All freshness side conditions are
discharged from `WinInv2`; the result is a standard frontier at `intVert C r 1` with `sCur = none`,
live apex `q_0`, ownership before the next block and the `poolStepA5FromM1` pool. (Its `preSet` is
the swap set `N(p_1) ∩ Fm.charged`, so this frontier is NOT a `PlainMid` frontier.) -/
theorem left_defect_step0_m1 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = true)
    (hD : 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    {Fm : M1OutFrontier M} {P : List DP14} {em_in : Nat}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.m1 Fm)) :
    ∃ F1 : Frontier M,
      F1.proc = insert (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (1))) Fm.proc ∧ F1.pCur = (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (1))) ∧ F1.qCur = some (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (0))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (1)))) ∧
      F1.sCur = none ∧
      F1.preSet ⊆ unitNbs M.X (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (1))) \ (F1.charged ∪ F1.deferred) ∧ F1.preSet ⊆ Fm.charged ∧
      FrontierCov C F1 (intVert C (cycShift (numIntervals_pos C) r0 t) (1)) ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F1.proc ∧
      SoundPool13 F1 (DPEval.poolStepA5FromM1 P) := by
  classical
  let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
  let i₀ := winBaseIdx C r0 rule.la
  let off := winOffExt C r0 rule.la rule.nodes.length
  let b := blockOf rule.la t
  let r := cycShift (numIntervals_pos C) r0 t
  let iCur := deg3Idx C r
  let pN := C.poly.v (C.poly.next iCur)
  let qB := qInt (C.poly.v iCur) pN
  have hb_lt : b < blocks.length := blockOf_lt_length nodeGeom ht
  have hget_b : blocks[b]'hb_lt = nodeGeom (rule.nodes[t]'ht) :=
    ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht
  have hsh_b : shiftVert C i₀ (off b) = iCur := shiftVert_winOffExt_blockOf C r0 (by omega)
  have hsh_n : shiftVert C i₀ (off b + 1) = C.poly.next iCur := by rw [← shiftVert_next, hsh_b]
  have hpos_b : off b + 1 ≤ off (b + 1) := ruleWindowGeom_block_len_pos hg hb_lt
  have htri : isTriEdge M.X C iCur := (hg.hmatch t ht).2.2.2.2.2.1 ht0
  have hnot_m1In : ∀ Fmi, JuncFrontier.m1 Fm ≠ .m1In Fmi := fun _ h => by cases h
  have hqB_fut : qB ∈ futureSelSet C i₀ off blocks b :=
    (mem_futureSelSet_iff ..).mpr ⟨htri, b, hb_lt, .q0, le_rfl,
      by dsimp only [qB, pN]; rw [← hsh_n, ← hsh_b]
         exact RightEndpoint.q0 hpos_b (Or.inl (by rw [hget_b]; exact ht0))⟩
  have hpN_fut : pN ∈ futureSelSet C i₀ off blocks b :=
    (mem_futureSelSet_iff ..).mpr ⟨C.mem_X _, b, hb_lt, .p1, le_rfl,
      by dsimp only [pN]; rw [← hsh_n]; exact RightEndpoint.p1 hpos_b⟩
  have hch_d : Disjoint Fm.charged (futureSelSet C i₀ off blocks b) := hinv.hinv.hch_disj hnot_m1In
  have hpN_fr := winInv_pNext_fresh hg hcf (by omega) hb_lt hcov hinv.hinv.hown
    (fun Fs hF => (hinv.hinv.hstd Fs hF).2.1)
    (fun Fm' hF => let hm := hinv.hinv.hm1 Fm' hF; ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.2.1⟩)
    (fun Fmi hF => absurd hF (hnot_m1In Fmi))
  have hqN_fr := winInv_qNext_fresh hg hcf (by omega) hb_lt (Or.inl (by rw [hget_b]; exact ht0)) hcov
    hinv.hinv.hown
    (fun Fs hF => (hinv.hinv.hstd Fs hF).2.1)
    (fun Fs hF => (hinv.hinv.hstd Fs hF).2.2.2.2.2)
    (fun Fm' hF => let hm := hinv.hinv.hm1 Fm' hF;
      ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1⟩)
    hnot_m1In
  obtain ⟨F1, h1p, h1pc, h1q, h1s, h1pre_sub, h1pre_ch, hFcov1, hP1⟩ :=
    outer_stepA5FromM1_preSet_cov C r htri hcov.1 hP
      hpN_fr.1
      (Finset.disjoint_right.mp hch_d hpN_fut)
      (fun q hq => (hpN_fr.2.1 Fm rfl q hq).1)
      (fun x hx hd => by rw [hcov.1.hpCur]; exact hpN_fr.2.2 x hx hd)
      hqN_fr.1
      (Finset.disjoint_right.mp hch_d hqB_fut)
      (fun q hq => hqN_fr.2.1 Fm rfl q hq)
      (fun x hx hd => by
        rcases hqN_fr.2.2 rfl x hx hd with hcur | ⟨Fm', hEq, hqL⟩
        · exact Or.inl (by rw [hcov.1.hpCur]; exact hcur)
        · cases hEq; exact Or.inr hqL)
  have hnx : C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) = (intVert C (cycShift (numIntervals_pos C) r0 t) (1)) := by
    rw [← intVert_zero C (cycShift (numIntervals_pos C) r0 t), intVert_next]
  have h1p' : F1.proc = insert (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (1))) Fm.proc := by rw [← hnx]; exact h1p
  have hown0 : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) Fm.proc := ownedBefore_succ hg ht hnm1 hinv.hinv.hown
  refine ⟨F1, h1p', by rw [← hnx]; exact h1pc, by rw [intVert_zero, ← hnx]; exact h1q, h1s,
    by rw [← hnx]; exact h1pre_sub, h1pre_ch, by rw [← hnx]; exact hFcov1, ?_, hP1⟩
  rw [h1p']
  by_cases hD2 : intLen C (cycShift (numIntervals_pos C) r0 t) = 2
  · have hL := interval_p_leftP1 (C := C) (nodeGeom := nodeGeom) (r0 := r0) (rule := rule) ht
    rw [hD2] at hL
    exact ownedBefore_succ_insert ht hL hown0
  · exact ownedBefore_succ_insert ht (interval_p_leftDeep hg ht hnm1 (j := 1) (by omega)) hown0

/-- **Pool of a plain defect chain.** `plainChainPool ext e qa_in P j` is the pool after the first
`j` plain steps of a defect interval: step `0` is `poolStepPlain13 (ext 1) (e 0) qa_in (qa_in && e 0)`
and step `j + 1` is `poolStepPlain13 (ext (j + 2)) (e (j + 1)) (e j) false`. -/
def plainChainPool (ext : ℕ → ℕ) (e : ℕ → Bool) (qa_in : Bool) (P : List DP13) : ℕ → List DP13
  | 0 => P
  | 1 => DPEval.poolStepPlain13 (ext 1) (e 0) qa_in (qa_in && e 0) P
  | (j + 2) =>
    DPEval.poolStepPlain13 (ext (j + 2)) (e (j + 1)) (e j) false (plainChainPool ext e qa_in P (j + 1))

/-- **Plain Defect Chain (`plain_chain`):** composes `left_defect_step0_std` with `k` interior
steps `plain_step_mid`, reaching the `PlainMid` frontier at `p_{k+1}` (`k + 2 ≤ D`). -/
theorem plain_chain {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : Nat} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {F0 : Frontier M} {P : List DP13}
    (hpre : PreBodyStd C nodeGeom r0 rule t F0) (hP : SoundPool13 F0 P)
    (hs0 : F0.sCur = none)
    (qa_in : Bool) (hqa : F0.qCur.isSome = qa_in)
    {W : Finset Plane} (hW : PlainW C r0 t W)
    {e : ℕ → Bool} (he : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) → (e j = true ↔ isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (j))))
    (hapex : ∀ k, k + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (k)) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1)) → (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1)))) ≠ (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2)))))
    (ext : ℕ → ℕ)
    (hext : ∀ k, k + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) → (unitNbs M.X (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) \ plainK C r0 t e k).card ≤ ext (k + 1)) :
    ∀ k, k + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) → ∃ F : Frontier M,
      PlainMid C r0 t W F0 (k + 1) F ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F.proc ∧
      SoundPool13 F (plainChainPool ext e qa_in P (k + 1)) := by
  intro k
  induction k with
  | zero =>
    intro hk
    exact left_defect_step0_std hg ht hnm1 hk hpre hP hs0 qa_in hqa hW he (ext 1) (hext 0 hk)
  | succ k ih =>
    intro hk
    obtain ⟨F, hmid, hown, hPF⟩ := ih (by omega)
    exact plain_step_mid hg ht hnm1 hpre hW hk hmid hown hPF he (hapex k (by omega)) (ext (k + 2))
      (hext (k + 1) (by omega))

/-- **End-to-End Plain Defect Executor from a Pre-Body Frontier (`plain_defect_exec`):**
for a non-`M1` interval of length `D = k + 2 ≥ 2` entered through a standard pre-body frontier with
`sCur = none`, executes all `D` edges by plain steps (`left_defect_step0_std`, `k` interior
`plain_step_mid` steps, `right_defect_stepLast_finish`) and restores
`WinInv2 … 0 (t + 1) (.std F')`. This covers the short defect kinds `A5`/`Ant` (`D = 3`),
`E5_*`/`Ent_*` (`D = 3, 4`) and `m5e`/`mnte` with `L4 = 1` whenever the static degree-type bounds
`hext` hold with the chosen `ext`. -/
theorem plain_defect_exec {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {F0 : Frontier M} {P : List DP13}
    (hpre : PreBodyStd C nodeGeom r0 rule t F0) (hP : SoundPool13 F0 P)
    (hs0 : F0.sCur = none)
    (qa_in : Bool) (hqa : F0.qCur.isSome = qa_in)
    {W : Finset Plane} (hW : PlainW C r0 t W)
    (hW_fut : ∀ v ∈ (futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1))),
      dist (C.poly.v (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)))) v = 1 → v ∈ W)
    {e : ℕ → Bool} (he : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) → (e j = true ↔ isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (j))))
    (hapex : ∀ k, k + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (k)) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1)) → (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1)))) ≠ (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2)))))
    (ext : ℕ → ℕ)
    (hext : ∀ k, k + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) → (unitNbs M.X (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) \ plainK C r0 t e k).card ≤ ext (k + 1))
    {k : Nat} (hkD : k + 2 = intLen C (cycShift (numIntervals_pos C) r0 t)) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) (e (k + 1)) (.std F') ∧
      SoundJuncPool (.std F') (.std (DPEval.poolStepPlain13 0 (e (k + 1)) (e k) false
        (plainChainPool ext e qa_in P (k + 1)))) ∧
      WinInv2 C nodeGeom r0 rule 0 (t + 1) (.std F') := by
  obtain ⟨F, hmid, hown, hPF⟩ :=
    plain_chain hg ht hnm1 hpre hP hs0 qa_in hqa hW he hapex ext hext k (le_of_eq hkD)
  exact right_defect_stepLast_finish hg hcf ht hnm1 hpre hW hW_fut hkD hmid hown hPF he
    (hapex k (le_of_eq hkD))

/-- **Plain Defect Executor from a Standard Junction (`plain_defect_exec_std`):**
`WinInv2 … em_in t (.std Fs)` → `WinInv2 … 0 (t + 1) (.std F')` for a plain defect interval of
length `D = k + 2`, composing `winInv2_prep_nonM1_std` (`poolPrepNonM1`) with `plain_defect_exec`.
The incoming `sCur` must be closed by the preparation (`em_in ≠ 1` or `t = 0`). -/
theorem plain_defect_exec_std {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {Fs : Frontier M} {P : List DP13} {tL_in : Bool} {em_in : Nat}
    (hem : em_in ≠ 1 ∨ t = 0)
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in (.std Fs))
    (hP : SoundPool13 Fs P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.std Fs))
    {W : Finset Plane} (hW : PlainW C r0 t W)
    (hW_fut : ∀ v ∈ (futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1))),
      dist (C.poly.v (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)))) v = 1 → v ∈ W)
    {e : ℕ → Bool} (he : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) → (e j = true ↔ isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (j))))
    (hapex : ∀ k, k + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (k)) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1)) → (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1)))) ≠ (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2)))))
    (ext : ℕ → ℕ)
    (hext : ∀ k, k + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) → (unitNbs M.X (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) \ plainK C r0 t e k).card ≤ ext (k + 1))
    {k : Nat} (hkD : k + 2 = intLen C (cycShift (numIntervals_pos C) r0 t)) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) (e (k + 1)) (.std F') ∧
      SoundJuncPool (.std F') (.std (DPEval.poolStepPlain13 0 (e (k + 1)) (e k) false
        (plainChainPool ext e tL_in (poolPrepNonM1 tL_in (e 0) (t == 0) em_in P) (k + 1)))) ∧
      WinInv2 C nodeGeom r0 rule 0 (t + 1) (.std F') := by
  obtain ⟨F0, _, _, _, hs_em, hs_first, hqa, hP0, hpre⟩ :=
    winInv2_prep_nonM1_std hg hcf ht hnm1 (triFlag_zero_eq_t0 hg ht hnm1 he) rfl hcov hP hinv
  have hs0 : F0.sCur = none := hem.elim hs_em hs_first
  exact plain_defect_exec hg hcf ht hnm1 hpre hP0 hs0 tL_in hqa hW hW_fut he hapex ext hext hkD

/-- **Plain Defect Executor from an `M1` Junction with `t0 = false` (`plain_defect_exec_m1`):**
`WinInv2 … em_in t (.m1 Fm)` → `WinInv2 … 0 (t + 1) (.std F')` for a plain defect interval of
length `D = k + 2` whose first edge is not triangular, composing `winInv2_prep_nonM1_m1` with
`plain_defect_exec` (`qa_in = false`). -/
theorem plain_defect_exec_m1 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht0f : (nodeGeom (rule.nodes[t]'ht)).t0 = false)
    {Fm : M1OutFrontier M} {P : List DP14} {em_in : Nat}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.m1 Fm))
    {W : Finset Plane} (hW : PlainW C r0 t W)
    (hW_fut : ∀ v ∈ (futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1))),
      dist (C.poly.v (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)))) v = 1 → v ∈ W)
    {e : ℕ → Bool} (he : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) → (e j = true ↔ isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (j))))
    (hapex : ∀ k, k + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (k)) → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1)) → (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1)))) ≠ (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2)))))
    (ext : ℕ → ℕ)
    (hext : ∀ k, k + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) → (unitNbs M.X (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) \ plainK C r0 t e k).card ≤ ext (k + 1))
    {k : Nat} (hkD : k + 2 = intLen C (cycShift (numIntervals_pos C) r0 t)) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) (e (k + 1)) (.std F') ∧
      SoundJuncPool (.std F') (.std (DPEval.poolStepPlain13 0 (e (k + 1)) (e k) false
        (plainChainPool ext e false
          (paretoMap DP13.leBool (fun d => (closeM1NonTri d).chargeXp 1) P) (k + 1)))) ∧
      WinInv2 C nodeGeom r0 rule 0 (t + 1) (.std F') := by
  obtain ⟨F0, _, _, hq0, hs0, hP0, hpre⟩ :=
    winInv2_prep_nonM1_m1 hg hcf ht hnm1 ht0f hcov hP hinv
  exact plain_defect_exec hg hcf ht hnm1 hpre hP0 hs0 false (by rw [hq0]; rfl) hW hW_fut he hapex
    ext hext hkD

/-- **Interior reserved set of interval `t`:** the boundary vertices `p_0 … p_D` and the triangular
apexes `q_j` (`j < D`). -/
noncomputable def plainWint {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r0 : Fin (numIntervals C)) (t : Nat) : Finset Plane := by
  classical
  exact ((Finset.range (intLen C (cycShift (numIntervals_pos C) r0 t) + 1)).image (fun j => (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (j))))) ∪
    (((Finset.range (intLen C (cycShift (numIntervals_pos C) r0 t))).filter (fun j => isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (j)))).image (fun j => (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (j))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (j + 1))))))

lemma mem_plainWint {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r0 : Fin (numIntervals C)} {t : Nat} {v : Plane} :
    v ∈ plainWint C r0 t ↔ (∃ j, j ≤ intLen C (cycShift (numIntervals_pos C) r0 t) ∧ v = (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (j)))) ∨
      (∃ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) ∧ isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (j)) ∧ v = (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (j))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (j + 1))))) := by
  classical
  unfold plainWint
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_filter]
  constructor
  · rintro (⟨j, hj, rfl⟩ | ⟨j, ⟨hj, htr⟩, rfl⟩)
    · exact Or.inl ⟨j, by omega, rfl⟩
    · exact Or.inr ⟨j, hj, htr, rfl⟩
  · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, htr, rfl⟩)
    · exact Or.inl ⟨j, by omega, rfl⟩
    · exact Or.inr ⟨j, ⟨hj, htr⟩, rfl⟩

/-- **Canonical reserved set (`plainW_of_future`):** `plainWint C r0 t ∪ Wf` is a `PlainW` set as
soon as the extra reserved vertices `Wf` (e.g. the future-selectable neighbors of `p_D`) satisfy
the adjacency clause; the clause for the interior part follows from intra-interval separation. -/
theorem plainW_of_future {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : Nat} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (Wf : Finset Plane)
    (hWf : ∀ v ∈ Wf, ∀ k, k + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) → dist (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) v = 1 →
      v = (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2))) ∨ v = (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k))) ∨ (isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1)) ∧ v = (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2))))) ∨
      (isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (k)) ∧ v = (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 1)))))) :
    PlainW C r0 t (plainWint C r0 t ∪ Wf) := by
  classical
  have hT := hg.hT_bound t ht hnm1
  refine ⟨fun j _ hj => Finset.mem_union_left _ (mem_plainWint.mpr (Or.inl ⟨j, hj, rfl⟩)),
    fun j hj htr => Finset.mem_union_left _ (mem_plainWint.mpr (Or.inr ⟨j, hj, htr, rfl⟩)), ?_⟩
  intro v hv k hk hd
  rcases Finset.mem_union.mp hv with hv | hv
  · rcases mem_plainWint.mp hv with ⟨j, hj, rfl⟩ | ⟨j, hj, htr, rfl⟩
    · by_cases h1 : j = k + 2
      · subst h1; exact Or.inl rfl
      · by_cases h2 : j = k
        · subst h2; exact Or.inr (Or.inl rfl)
        · exfalso
          by_cases h3 : j = k + 1
          · subst h3; rw [dist_self] at hd; norm_num at hd
          · by_cases h4 : j < k
            · exact (interval_p_p_dist_gt_one C (cycShift (numIntervals_pos C) r0 t) (j₁ := j) (j₂ := k + 1) (by omega)
                (by omega)).2.1 (by rw [dist_comm]; exact hd)
            · exact (interval_p_p_dist_gt_one C (cycShift (numIntervals_pos C) r0 t) (j₁ := k + 1) (j₂ := j) (by omega) hj).2.1 hd
    · by_cases h1 : j = k + 1
      · subst h1; exact Or.inr (Or.inr (Or.inl ⟨htr, rfl⟩))
      · by_cases h2 : j = k
        · subst h2; exact Or.inr (Or.inr (Or.inr ⟨htr, rfl⟩))
        · exfalso
          by_cases h4 : j < k
          · exact (interval_p_q_dist_gt_one_left C (cycShift (numIntervals_pos C) r0 t) hT (j₁ := j) (j₂ := k + 1) (by omega)
              (by omega)).2.1 (by rw [dist_comm]; exact hd)
          · exact (interval_p_q_dist_gt_one_right C (cycShift (numIntervals_pos C) r0 t) hT (j₁ := k + 1) (j₂ := j) (by omega)
              hj).2.1 hd
  · exact hWf v hv k hk hd

end Erdos1066.Lower19_72.OuterMidCorner
