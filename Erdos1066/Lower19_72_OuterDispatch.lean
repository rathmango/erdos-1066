module

public import Erdos1066.Lower19_72_OuterStripRun
public import Erdos1066.Lower19_72_MainBridge

@[expose] public section

/-!
# Strengthened Junction Invariant `WinInv2`, `triD1` / `M1` Dispatchers, & `em`-Threaded Rule Bridge (`19 / 72`)

Fully proved dispatch layer (no placeholders, no compiled-evaluation shortcuts, no new axioms) on
top of `OuterWindowTrans`, `OuterStripExec`, `OuterStripRun`, and `MainBridge`.

1. **Section 0 (`sCur`-exposing variants):** the upstream theorems `winInv_init`,
   `winInv_finish_nonM1_std`, and `winInv_step_triD1` return an existentially quantified frontier
   whose `sCur` is NOT visible in their statements. `winInv_init_std`,
   `winInv_finish_nonM1_std_sCur`, and `winInv_step_triD1_sCur` restate them with the extra
   conclusion (`F0 = .std Fs0 ∧ Fs0.sCur = none`, `F'.sCur = F1.sCur`, `F'.sCur = none`); their
   proofs are the upstream proofs with that one extra component.
2. **Section 1 (`WinInv2`):** `WinInv` indexed by the incoming edge mode `em_in`, recording
   `em_in ≠ 1 → sCur = none`, `em_in = 2 ↔ F = .m1In _`, and `t = 0 → sCur = none`, with
   `winInv2_init`, `winInv2_close`, `winInv2_prep_nonM1_std`, `winInv2_prep_nonM1_m1`,
   `winInv2_finish_nonM1_std`, `winInv2_finish_nonM1_m1In`, `winInv2_step_triD1`, `winInv2_step_M1`.
3. **Section 2:** standalone `outer_extractRunToM1In_cov` (run exit into `M1InCov`, without the
   fused `M1` step) and `runFix_refute_open6` (arbitrary-length fixed point into `Open6Cov`).
4. **Section 3:** `RuleExecSound2` (the `em`-threaded per-node executor obligation on `WinInv2`),
   `ruleOccurrence_refuted2`, and the conditional master closure
   `lower_19_72_of_certBundle_of_ruleGeomExec2`.

`MainBridge.RuleExecSound` itself is NOT derivable from a `WinInv2` step theorem: it quantifies
over frontiers that only satisfy `WinInv`, and its `em_in` is unconstrained when
`is_first = true`. Section 3 therefore re-runs the prefix-DAG path walk of
`OuterWindowRefute.ruleDirectWitness_refutes` with the invariant `WinInv2 … (emAt t) t`.
-/

namespace Erdos1066.Lower19_72.OuterDispatch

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

private lemma poly_prev_ne_self {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (i : Fin C.poly.verts.length) : C.poly.v (C.poly.prev i) ≠ C.poly.v i := by
  intro h; have hd := C.edge_dist_one (C.poly.prev i); rw [C.poly.next_prev, h, dist_self] at hd; norm_num at hd

/-! ## Section 0a: Pure-Kernel Pool Facts (`paretoMap` on a singleton, `closeS` inside `stepPlain`) -/

/-- `paretoMap` over a one-element pool is the one-element image pool. -/
lemma paretoMap_singleton {α β : Type} (leB : β → β → Bool) (f : α → β) (d : α) :
    paretoMap leB f [d] = [f d] := by
  simp [paretoMap, paretoAdd]

/-- Applying `closeS` twice changes an entry only when both versions are `≤ NEG` (dead). -/
lemma closeS_closeS_get (d : DP13) (s : State13) :
    (d.closeS.closeS).get s = (d.closeS).get s ∨
      ((d.closeS.closeS).get s ≤ NEG ∧ (d.closeS).get s ≤ NEG) := by
  have key : ∀ g : Int, max g NEG = g ∨ (max g NEG ≤ NEG ∧ g ≤ NEG) := fun g => by
    rcases le_total g NEG with h | h
    · exact Or.inr ⟨by rw [max_eq_right h], h⟩
    · exact Or.inl (max_eq_left h)
  cases s with
  | empty => exact Or.inl rfl
  | off cp cq cs =>
    cases cs with
    | true => left; cases cp <;> cases cq <;> rfl
    | false =>
      simp only [DP13.closeS, DP13.get_ofFn, gt_iff_lt, lt_self_iff_false, ↓reduceIte]
      exact key _
  | on cq cs =>
    cases cs with
    | true => left; cases cq <;> rfl
    | false =>
      simp only [DP13.closeS, DP13.get_ofFn, gt_iff_lt, lt_self_iff_false, ↓reduceIte]
      exact key _

/-- `DP13.stepPlain` starts with `closeS`, so a preceding `closeS` does not change its result. -/
lemma stepPlain_closeS (d : DP13) (ext_next : Nat) (edge_is_tri prev_q_alive merge_q : Bool) :
    d.closeS.stepPlain ext_next edge_is_tri prev_q_alive merge_q =
      d.stepPlain ext_next edge_is_tri prev_q_alive merge_q := by
  have hE : ∀ (s : State13) (b : Bool),
      DP13.stepPlainEdge s ((d.closeS.closeS).get s) ext_next edge_is_tri prev_q_alive merge_q b =
        DP13.stepPlainEdge s ((d.closeS).get s) ext_next edge_is_tri prev_q_alive merge_q b := by
    intro s b
    rcases closeS_closeS_get d s with h | ⟨h1, h2⟩
    · rw [h]
    · unfold DP13.stepPlainEdge
      simp [h1, h2]
  unfold DP13.stepPlain
  simp only [hE]

/-! ## Section 0b: `sCur`-Exposing Variants of `winInv_init`, `winInv_finish_nonM1_std`, `winInv_step_triD1` -/

/-- **`winInv_init` with exposed `sCur` (`winInv_init_std`):** the initial junction frontier is
`.std Fs0` with `Fs0.sCur = none`. Proof: `OuterWindowSteps.winInv_init` plus that component. -/
theorem winInv_init_std {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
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
      WinInv C nodeGeom r0 rule 0 F0 ∧
      ∃ Fs0 : Frontier M, F0 = .std Fs0 ∧ Fs0.sCur = none := by
  classical
  dsimp only
  let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
  let i₀ := winBaseIdx C r0 rule.la
  let off := winOffExt C r0 rule.la rule.nodes.length
  let i0 := deg3Idx C r0
  let p0 := C.poly.v i0
  let pPrev := C.poly.v (C.poly.prev i0)
  let p1 := C.poly.v (C.poly.next i0)
  have h0_lt : 0 < rule.nodes.length := hg.hnodes_pos
  have hn0_eq : rule.nodes.getD 0 0 = rule.nodes[0]'h0_lt := list_getD_eq_getElem' ..
  have ht0_eq : nodeT0 (rule.nodes.getD 0 0) = (nodeGeom (rule.nodes[0]'h0_lt)).t0 := by
    rw [hn0_eq, hnodeT0]
  have hpP_not_fut : pPrev ∉ futureSelSet C i₀ off blocks (blockOf rule.la 0) := by
    simpa [pPrev, i0, cycShift_zero] using winInv_pPrev_notMem_futureSel hg hcf (Nat.zero_le _)
  have hla := hg.hla_le
  by_cases h1 : rule.la = 1
  · have htri_prev : isTriEdge M.X C (C.poly.prev i0) := hg.hla_tri h1
    let qPrev := qInt pPrev p0
    let charged0 : Finset Plane := unitNbs M.X pPrev \ {p0, qPrev}
    have hch0_sub : charged0 ⊆ M.X := fun v hv => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).1
    have hpP_not : pPrev ∉ charged0 := fun h => by
      have hd := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2; rw [dist_self] at hd; norm_num at hd
    have hp0_not : p0 ∉ charged0 := fun h => (Finset.mem_sdiff.mp h).2 (by simp)
    have hqP_not : qPrev ∉ charged0 := fun h => (Finset.mem_sdiff.mp h).2 (by simp)
    have hp1_not : p1 ∉ charged0 := fun h =>
      dist_prev_next_ne_one C i0 (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2
    obtain ⟨F0, hproc0, _, hq0, hs0, hpre0, hFcov0, hP0⟩ :=
      outer_initStart_tri4_cov C r0 charged0 hch0_sub htri_prev (hla_deg h1)
        hpP_not hp0_not hp1_not hqP_not Finset.Subset.rfl (nodeT0 (rule.nodes.getD 0 0))
    have hb0_eq : blockOf rule.la 0 = 1 := by simp [blockOf, h1]
    have h0_bl : 0 < blocks.length := by rw [ruleBlocks_length]; simp [h1]
    have hoff0 : off 0 = 0 := by simp [off, winOffExt, h1]
    have hoff1 : off 1 = 1 := by simp [off, winOffExt, h1, winOff]
    have hsh0 : shiftVert C i₀ 0 = C.poly.prev i0 := by simp [i₀, winBaseIdx, h1, shiftVert_zero, i0]
    have hsh1 : shiftVert C i₀ 1 = i0 := by
      have h := shiftVert_winOffExt_blockOf C r0 (la := rule.la) (k := rule.nodes.length) (t := 0) (Nat.zero_le _)
      simpa [hb0_eq, hoff1, cycShift_zero, i₀, i0, off] using h
    have hown0 : OwnedBefore C i₀ off blocks (blockOf rule.la 0) F0.proc := by
      intro x hx
      rw [hproc0, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · left; rw [shiftVert_winOffExt_blockOf C r0 (Nat.zero_le _), cycShift_zero]
      · right; refine ⟨0, by omega, h0_bl, .p1, ?_⟩
        rw [hoff0, hoff1]
        have hp1_ep := LeftEndpoint.p1 (C := C) (i₀ := i₀) (aLo := 0) (aHi := 1) (b := blocks[0]'h0_bl) (by omega)
        simpa [hsh0] using hp1_ep
    have hq0_le : LeftEndpoint C i₀ (off 0) (off 1) (blocks[0]'h0_bl) .q0 qPrev := by
      have hanc0 : (blocks[0]'h0_bl).isAnc = true := by
        rw [ruleBlocks_getElem_la1' nodeGeom rule.nodes h1 rfl h0_bl]; rfl
      rw [hoff0, hoff1]
      have hq_ep := LeftEndpoint.q0 (C := C) (i₀ := i₀) (aLo := 0) (aHi := 1) (b := blocks[0]'h0_bl) (by omega) (Or.inr hanc0)
      simpa [qPrev, pPrev, p0, hsh0, hsh1] using hq_ep
    have hcov0_j : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 0)) true (.std F0) := by
      rw [cycShift_zero]; exact ⟨hFcov0, by simp [hq0]⟩
    have hno_nb : ∀ v ∈ futureSelSet C i₀ off blocks (blockOf rule.la 0),
        ∀ x ∈ F0.proc, x ≠ F0.pCur → dist x v = 1 → v ∈ F0.deferred ∨ v ∈ F0.preSet := by
      intro v hv x hx hne hdx
      left
      exact winInv_proc_no_future_adj hg hcf (Nat.zero_le _) hcov0_j hown0
        (fun Fs hF hqn => by cases hF; rw [hq0] at hqn; cases hqn)
        (fun _ _ _ hbl => by
          have hge : blocks[blockOf rule.la 0 - 1]'hbl = blocks[0]'h0_bl := by congr 1; omega
          rw [hge, ruleBlocks_getElem_la1' nodeGeom rule.nodes h1 rfl h0_bl]; rfl)
        (fun _ h => by cases h) (fun _ h => by cases h) hv hx (by rwa [cycShift_zero, ← hFcov0.hpCur]) hdx
    obtain ⟨hp', hpc', hq', hs', hpre', hdisj', hFcov', hP'⟩ :=
      frontierCov_erase_futureSel C hFcov0 hP0 (futureSelSet C i₀ off blocks (blockOf rule.la 0)) hpP_not_fut hno_nb
    let F' := eraseChargedFrontier F0 (futureSelSet C i₀ off blocks (blockOf rule.la 0))
    have hinit_eq : initStartPool rule.la (nodeT0 (rule.nodes.getD 0 0)) =
        initStartPool 1 (nodeT0 (rule.nodes.getD 0 0)) := by rw [h1]
    have hinit2 : (initStartPool rule.la (nodeT0 (rule.nodes.getD 0 0))).2 = true := by
      rw [hinit_eq]; simp [initStartPool]
    refine ⟨.std F', by rw [cycShift_zero, hinit2]; exact ⟨hFcov', by rw [hq', hq0]; rfl⟩,
      by rw [hinit_eq]; exact hP', ?_, ⟨F', rfl, hs'.trans hs0⟩⟩
    refine ⟨(by change OwnedBefore C i₀ off blocks (blockOf rule.la 0) F'.proc; rwa [hp']),
      (fun _ => hdisj'), ?_, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    intro Fs hEq; cases hEq
    refine ⟨(fun q hq => ?_), (fun hqn => by rw [hq', hq0] at hqn; cases hqn),
      (fun u hu => by rw [hs', hs0] at hu; cases hu),
      (by rw [hpre', hpre0]; exact Finset.empty_subset _), ?_, ?_⟩
    · rw [hq', hq0, Option.some.injEq] at hq; subst hq
      rw [hb0_eq]; exact ⟨Nat.zero_lt_one, h0_bl, hq0_le⟩
    · intro _ _ v hv
      have hto := deg3_unitNbs_of_tri_in C i0 (deg3Idx_deg C r0) htri_prev
      rw [hFcov'.hpCur, hto.2.2.2.2] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hFcov'.hpPrev_ch)
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
          (by unfold Frontier.deferred; dsimp only [F']; rw [hq', hq0]; cases F'.sCur <;> simp [i0]))
    · intro _ hbl
      have hge : blocks[blockOf rule.la 0 - 1]'hbl = blocks[0]'h0_bl := by congr 1; omega
      rw [hge, ruleBlocks_getElem_la1' nodeGeom rule.nodes h1 rfl h0_bl]; rfl
  · have hla0 : rule.la = 0 := by omega
    have hb0_eq : blockOf rule.la 0 = 0 := by simp [blockOf, hla0]
    let charged0 : Finset Plane :=
      if nodeT0 (rule.nodes.getD 0 0) then {pPrev} else unitNbs M.X p0 \ {p1}
    have hch0_sub : charged0 ⊆ M.X := by
      dsimp only [charged0]; split_ifs
      · exact Finset.singleton_subset_iff.mpr (C.mem_X _)
      · exact fun v hv => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).1
    have hp0_not : p0 ∉ charged0 := by
      dsimp only [charged0]; split_ifs
      · rw [Finset.mem_singleton]; exact (poly_prev_ne_self C i0).symm
      · intro h; have hd := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2; rw [dist_self] at hd; norm_num at hd
    have hp1_not : p1 ∉ charged0 := by
      dsimp only [charged0]; split_ifs
      · rw [Finset.mem_singleton]; exact fun h => (C.poly.prev_ne_next i0) (C.poly.v_inj h).symm
      · intro h; exact (Finset.mem_sdiff.mp h).2 (Finset.mem_singleton_self _)
    have hpP_mem : pPrev ∈ charged0 := by
      dsimp only [charged0]; split_ifs
      · exact Finset.mem_singleton_self _
      · refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨C.mem_X _, ?_⟩, ?_⟩
        · rw [dist_comm]; have := C.edge_dist_one (C.poly.prev i0); rwa [C.poly.next_prev] at this
        · rw [Finset.mem_singleton]; exact fun h => (C.poly.prev_ne_next i0) (C.poly.v_inj h)
    have htri0 : nodeT0 (rule.nodes.getD 0 0) = true → isTriEdge M.X C i0 ∧ qInt p0 p1 ∉ charged0 := by
      intro ht0T
      have ht0_g : (nodeGeom (rule.nodes[0]'h0_lt)).t0 = true := by rwa [← ht0_eq]
      have htr : isTriEdge M.X C i0 := by
        simpa [i0, cycShift_zero] using (hg.hmatch 0 h0_lt).2.2.2.2.2.1 ht0_g
      refine ⟨htr, ?_⟩
      simp only [charged0, ht0T, ↓reduceIte, Finset.mem_singleton]
      exact (deg3_unitNbs_of_tri_out C i0 (deg3Idx_deg C r0) htr).1
    obtain ⟨F0, hproc0, hch0, hq0, hs0, hpre0, hFcov0, hP0⟩ :=
      outer_initStart_none_cov C r0 charged0 hch0_sub hp0_not hp1_not hpP_mem (nodeT0 (rule.nodes.getD 0 0)) htri0
    have hdisj0 : Disjoint F0.charged (futureSelSet C i₀ off blocks (blockOf rule.la 0)) := by
      rw [hch0]; dsimp only [charged0]
      split_ifs with ht0T
      · exact Finset.disjoint_singleton_left.mpr hpP_not_fut
      · have ht0F : (nodeGeom (rule.nodes[0]'h0_lt)).t0 = false := by
          rw [← ht0_eq]; exact Bool.eq_false_iff.mpr ht0T
        have hnt0 : ¬ isTriEdge M.X C i0 := by
          by_cases hm1 : (nodeGeom (rule.nodes[0]'h0_lt)).isM1 = true
          · simpa [i0, cycShift_zero] using (hg.hm1_nt 0 h0_lt hm1).2.2
          · simpa [i0, cycShift_zero] using (hg.hmatch 0 h0_lt).2.2.2.2.2.2.1 ht0F (Bool.eq_false_iff.mpr hm1)
        refine Finset.disjoint_left.mpr fun v hv => ?_
        obtain ⟨hnb, hne1⟩ := Finset.mem_sdiff.mp hv
        rw [Finset.mem_singleton] at hne1
        exact winInv_w0_notMem_futureSel hg hcf h0_lt (by simpa [i0, cycShift_zero] using hnt0)
          (by simpa [i0, p0, cycShift_zero] using hnb) (by simpa [i0, p1, cycShift_zero] using hne1)
    have hinit_eq : initStartPool rule.la (nodeT0 (rule.nodes.getD 0 0)) =
        initStartPool 0 (nodeT0 (rule.nodes.getD 0 0)) := by rw [hla0]
    have hinit2 : (initStartPool rule.la (nodeT0 (rule.nodes.getD 0 0))).2 = false := by
      rw [hinit_eq]; simp [initStartPool]
    refine ⟨.std F0, by rw [cycShift_zero, hinit2]; exact ⟨hFcov0, by rw [hq0]; rfl⟩,
      by rw [hinit_eq]; exact hP0, ?_, ⟨F0, rfl, hs0⟩⟩
    refine ⟨?_, (fun _ => hdisj0), ?_, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    · intro x hx; dsimp only [juncProc] at hx; rw [hproc0, Finset.mem_singleton] at hx; subst hx
      left; rw [shiftVert_winOffExt_blockOf C r0 (Nat.zero_le _), cycShift_zero]
    · intro Fs hEq; cases hEq
      refine ⟨(fun _ hq => by rw [hq0] at hq; cases hq), (fun _ => Or.inl hb0_eq),
        (fun _ hs => by rw [hs0] at hs; cases hs),
        (by rw [hpre0]; exact Finset.empty_subset _), ?_, (fun hpos => by omega)⟩
      intro _ hnt0 v hv
      rw [hFcov0.hpCur] at hv
      by_cases hv1 : v = p1
      · exact hv1 ▸ Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_union_left _ ?_)
        rw [hch0]; dsimp only [charged0]
        have ht0F : nodeT0 (rule.nodes.getD 0 0) = false := by
          by_contra hT; exact hnt0 (htri0 (Bool.eq_true_of_not_eq_false hT)).1
        simp only [ht0F, Bool.false_eq_true, ↓reduceIte]
        exact Finset.mem_sdiff.mpr ⟨hv, Finset.notMem_singleton.mpr hv1⟩

/-- **`winInv_finish_nonM1_std` with exposed `sCur` (`winInv_finish_nonM1_std_sCur`):** the finished
frontier keeps `F'.sCur = F1.sCur`. Proof: `OuterStripExec.winInv_finish_nonM1_std` plus that component. -/
theorem winInv_finish_nonM1_std_sCur {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {tL_out : Bool} (htL_eq : tL_out = (nodeGeom (rule.nodes[t]'ht)).tL)
    {F1 : Frontier M} {P_out : List DP13}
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
    (hP1 : SoundPool13 F1 P_out) :
    ∃ F' : Frontier M,
      F'.sCur = F1.sCur ∧
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) tL_out (.std F') ∧
      SoundJuncPool (.std F') (.std P_out) ∧
      WinInv C nodeGeom r0 rule (t + 1) (.std F') := by
  classical
  let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
  let i₀ := winBaseIdx C r0 rule.la
  let off := winOffExt C r0 rule.la rule.nodes.length
  let b := blockOf rule.la t
  let b1 := blockOf rule.la (t + 1)
  let r := cycShift (numIntervals_pos C) r0 t
  let iNext := deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))
  have hb_lt : b < blocks.length := by
    dsimp only [blocks]; rw [ruleBlocks_length]
    by_cases h1 : rule.la = 1 <;> simp [b, blockOf, h1] <;> omega
  have hb1_eq : b1 = b + 1 := by
    by_cases h1 : rule.la = 1 <;> simp [b, b1, blockOf, h1]
  have hget_b : blocks[b]'hb_lt = nodeGeom (rule.nodes[t]'ht) :=
    ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht
  have hcov1_j : JuncCov C iNext tL_out (.std F1) := ⟨hFcov1, hq_eq⟩
  have hq_none_cond : F1.qCur = none →
      b1 = 0 ∨ ∃ hbl : b1 - 1 < blocks.length, (blocks[b1 - 1]'hbl).isAnc = false ∧ (blocks[b1 - 1]'hbl).tL = false := by
    intro hqn
    right
    have hbl : b1 - 1 < blocks.length := by omega
    have hge : blocks[b1 - 1]'hbl = blocks[b]'hb_lt := by congr 1; omega
    refine ⟨hbl, by rw [hge, hget_b]; exact (hg.hmatch t ht).1, ?_⟩
    rw [hge, hget_b, ← htL_eq, ← hq_eq, hqn]; rfl
  have hnot_m1_prev : 0 < b1 → ∀ hbl : b1 - 1 < blocks.length, (blocks[b1 - 1]'hbl).isM1 = false := by
    intro _ hbl
    have hge : blocks[b1 - 1]'hbl = blocks[b]'hb_lt := by congr 1; omega
    rw [hge, hget_b]; exact hnm1
  have hpP_not_fut : C.poly.v (C.poly.prev iNext) ∉ futureSelSet C i₀ off blocks b1 :=
    winInv_pPrev_notMem_futureSel hg hcf (by omega)
  have hno_nb1 : ∀ v ∈ futureSelSet C i₀ off blocks b1,
      ∀ x ∈ F1.proc, x ≠ F1.pCur → dist x v = 1 → v ∈ F1.deferred ∨ v ∈ F1.preSet := by
    intro v hv x hx hne hdx
    left
    exact winInv_proc_no_future_adj hg hcf (by omega) hcov1_j hown1
      (fun Fs' hF hqn => by cases hF; exact hq_none_cond hqn)
      (fun Fs' hF hpos hbl => by cases hF; exact hnot_m1_prev hpos hbl)
      (fun _ h => nomatch h) (fun _ h => nomatch h) hv hx (by rwa [← hFcov1.hpCur]) hdx
  -- Automatic 2-hop-free proof that `F1.sCur = some u → u ∉ futureSelSet ... b1`!
  have hs_not_fut : ∀ u, F1.sCur = some u → u ∉ futureSelSet C i₀ off blocks b1 := by
    intro u hu hv
    obtain ⟨q, hq_proc, hq_ne, hdqu⟩ := hs_wit u hu
    rw [mem_futureSelSet_iff] at hv
    obtain ⟨_, j0, hj0, kR0, hbj0, hy0⟩ := hv
    obtain ⟨j, hj, kR, hbj, _, hy, hmin⟩ := rightEndpoint_min_rep hg hbj0 hj0 hy0
    have hsh_b1 : shiftVert C i₀ (off b1) = iNext := shiftVert_winOffExt_blockOf C r0 (by omega)
    by_cases hjb : j = b1
    · subst hjb
      cases hkR : kR with
      | p1 =>
        rw [hkR] at hy
        have hup : u = C.poly.v (C.poly.next iNext) := by
          cases hy; rw [← shiftVert_next, hsh_b1]
        have hEq := (winInv_pNext_fresh hg hcf (by omega) hj hcov1_j hown1
          (fun Fs' hF hqn => by cases hF; exact hq_none_cond hqn)
          (fun _ h => nomatch h) (fun _ h => nomatch h)).2.2 q hq_proc (hup ▸ hdqu)
        exact hq_ne (hEq.trans hFcov1.hpCur.symm)
      | q0 =>
        rw [hkR] at hy
        have hq0_info : u = qInt (C.poly.v (shiftVert C i₀ (off b1))) (C.poly.v (shiftVert C i₀ (off b1 + 1))) ∧
            ((blocks[b1]'hj).t0 = true ∨ (blocks[b1]'hj).isAnc = true) := by
          cases hy with | q0 _ htr => exact ⟨rfl, htr⟩
        obtain ⟨huq, htr⟩ := hq0_info
        have hsh_n : shiftVert C i₀ (off b1 + 1) = C.poly.next iNext := by rw [← shiftVert_next, hsh_b1]
        rw [hsh_b1, hsh_n] at huq
        have htri_out : isTriEdge M.X C iNext := by
          have := ruleWindowGeom_tri_of_t0 hg hj htr; rwa [hsh_b1] at this
        by_cases htL : tL_out = true
        · obtain ⟨q0, hq0⟩ := Option.isSome_iff_exists.mp (hq_eq.trans htL)
          obtain ⟨htri_in, hq0e⟩ := hFcov1.hq_tri q0 hq0
          have hsh_ap := (tri_deg3_shared_apex M.hX C iNext (deg3Idx_deg C _) htri_in htri_out).1
          have hEq : q0 = u := hq0e.trans (hsh_ap.trans huq.symm)
          exact F1.hqs_ne q0 u hq0 hu hEq
        · have htLf : tL_out = false := Bool.eq_false_iff.mpr htL
          rcases (winInv_qNext_fresh hg hcf (by omega) hj htr hcov1_j hown1
            (fun Fs' hF hqn => by cases hF; exact hq_none_cond hqn)
            (fun Fs' hF hpos hbl => by cases hF; exact hnot_m1_prev hpos hbl)
            (fun _ h => nomatch h) (fun _ h => nomatch h)).2.2 htLf q hq_proc (huq ▸ hdqu) with hEq | ⟨_, hEq, _⟩
          · exact hq_ne (hEq.trans hFcov1.hpCur.symm)
          · cases hEq
      | deep =>
        rw [hkR] at hy
        rcases hown1 q hq_proc with hcur | ⟨i0, hi0, _, kL0, hx0⟩
        · exact hq_ne (by rw [hcur, hsh_b1, hFcov1.hpCur])
        · obtain ⟨i, hi, kL, _, hib, hxL, hmax⟩ := leftEndpoint_max_rep hg hi0 (le_of_lt hj) hx0
          have hmRf : (blocks[b1]'hj).isM1 = false := (RightEndpoint.not_anc_m1_of_deep hy).2
          have hnm : NonModeledPair blocks i b1 kL .deep := by
            apply nonModeledPair_deep_right hib hj hmRf
            · intro hadj; dsimp only; intro _ hkq
              subst hkq
              have hieq : i = b1 - 1 := by omega
              have hxL' : LeftEndpoint C i₀ (off (b1 - 1)) (off b1) (blocks[b1 - 1]'(hieq ▸ hi)) .q0 q := by
                subst hieq; rwa [show b1 - 1 + 1 = b1 by omega] at hxL
              exact winInv_not_qPrev_mem_proc hg (by omega) hcov1_j
                (fun Fs' hF hqn => by cases hF; exact hq_none_cond hqn)
                (fun _ h => nomatch h) (fun _ h => nomatch h) (by omega) (hieq ▸ hi) hq_proc hxL'
            · exact fun hge hq => hmax (by omega) hq
            · exact fun hadj hm1i => leftEndpoint_of_m1_eq_p1 hg hi hm1i hxL
          have hgt := (hcf hib hj hxL hy hnm).1; linarith
    · rcases hown1 q hq_proc with hcur | ⟨i0, hi0, _, kL0, hx0⟩
      · exact hq_ne (by rw [hcur, hsh_b1, hFcov1.hpCur])
      · obtain ⟨i, hi, kL, _, hib, hxL, hmax⟩ := leftEndpoint_max_rep hg hi0 (by omega) hx0
        have hij : i < j := by omega
        have hne_adj : j ≠ i + 1 := by omega
        have hnm : NonModeledPair blocks i j kL kR := by
          unfold NonModeledPair
          simp only [hne_adj, ↓reduceIte]
          split_ifs with h3
          · rintro ⟨hkLq, _⟩
            subst hkLq
            have hieq : i = b1 - 1 := by omega
            have hxL' : LeftEndpoint C i₀ (off (b1 - 1)) (off b1) (blocks[b1 - 1]'(hieq ▸ hi)) .q0 q := by
              subst hieq; rwa [show b1 - 1 + 1 = b1 by omega] at hxL
            exact winInv_not_qPrev_mem_proc hg (by omega) hcov1_j
              (fun Fs' hF hqn => by cases hF; exact hq_none_cond hqn)
              (fun _ h => nomatch h) (fun _ h => nomatch h) (by omega) (hieq ▸ hi) hq_proc hxL'
          · exact ⟨fun hq => by
              by_cases hib1 : i + 1 = b1
              · exfalso
                subst hq
                have hieq : i = b1 - 1 := by omega
                have hxL' : LeftEndpoint C i₀ (off (b1 - 1)) (off b1) (blocks[b1 - 1]'(hieq ▸ hi)) .q0 q := by
                  subst hieq; rwa [show b1 - 1 + 1 = b1 by omega] at hxL
                exact winInv_not_qPrev_mem_proc hg (by omega) hcov1_j
                  (fun Fs' hF hqn => by cases hF; exact hq_none_cond hqn)
                  (fun _ h => nomatch h) (fun _ h => nomatch h) (by omega) (hieq ▸ hi) hq_proc hxL'
              · exact hmax (by omega) hq,
              fun hq => hmin (by omega) hq⟩
        have hgt := (hcf hij hj hxL hy hnm).1; linarith
  obtain ⟨h2p, h2pc, h2q, h2s, h2pre, hdisj2, hFcov2, hP2⟩ :=
    frontierCov_erase_futureSel C hFcov1 hP1 (futureSelSet C i₀ off blocks b1) hpP_not_fut hno_nb1
  let F2 := eraseChargedFrontier F1 (futureSelSet C i₀ off blocks b1)
  refine ⟨F2, h2s, ⟨hFcov2, by rw [h2q]; exact hq_eq⟩, hP2,
    ⟨(by change OwnedBefore C i₀ off blocks b1 F2.proc; rwa [h2p]),
     (fun _ => hdisj2), ?_, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩⟩
  intro Fs' hEq; cases hEq
  refine ⟨(fun q hq => ?_), (fun hqn => hq_none_cond (h2q.symm.trans hqn)),
    (fun u hu => hs_not_fut u (h2s.symm.trans hu)), ?_, (fun ht0 => by omega), hnot_m1_prev⟩
  · have hq1 : F1.qCur = some q := h2q.symm.trans hq
    obtain ⟨_, hqe⟩ := hFcov1.hq_tri q hq1
    have htL_true : (nodeGeom (rule.nodes[t]'ht)).tL = true := by
      rw [← htL_eq, ← hq_eq, hq1]; rfl
    have hbl : b1 - 1 < blocks.length := by omega
    refine ⟨by omega, hbl, ?_⟩
    have hge : blocks[b1 - 1]'hbl = blocks[b]'hb_lt := by congr 1; omega
    have hsh_b1 : shiftVert C i₀ (off b1) = iNext := shiftVert_winOffExt_blockOf C r0 (by omega)
    have hstep : off b1 = off b + intLen C r := by
      rw [hb1_eq]; exact winOffExt_blockOf_succ C r0 ht
    have hstep' : off (b + 1) = off b + intLen C r := winOffExt_blockOf_succ C r0 ht
    have hpos := intLen_pos C r
    have hprev_eq : C.poly.prev iNext = shiftVert C i₀ (off b1 - 1) := by
      have h1 := shiftVert_next C i₀ (off b1 - 1)
      rw [show off b1 - 1 + 1 = off b1 by omega, hsh_b1] at h1; rw [← h1, C.poly.prev_next]
    change LeftEndpoint C i₀ (off (b1 - 1)) (off b1) (blocks[b1 - 1]'hbl) .q0 q
    rw [hge, hqe]; change LeftEndpoint C i₀ (off (b1 - 1)) (off b1) (blocks[b]'hb_lt) .q0
      (qInt (C.poly.v (C.poly.prev iNext)) (C.poly.v iNext))
    rw [hprev_eq, ← hsh_b1, show b1 - 1 = b by omega, hb1_eq]
    exact LeftEndpoint.q0 (by omega) (Or.inl (by rw [hget_b]; exact htL_true))
  · intro v hv
    rw [h2pre] at hv
    obtain ⟨hnb, hnu⟩ := Finset.mem_sdiff.mp (hpre_sub hv)
    rw [Finset.mem_union] at hnu; push Not at hnu
    refine Finset.mem_sdiff.mpr ⟨by rwa [h2pc], ?_⟩
    rw [Finset.mem_union, Finset.mem_union]; push Not
    refine ⟨⟨fun hc2 => hnu.1 (Finset.mem_sdiff.mp hc2).1, fun hd2 => hnu.2 ?_⟩,
      Finset.disjoint_left.mp hpre_disj hv⟩
    rcases (mem_deferred_iff F2 v).mp hd2 with rfl | hq2 | hs2
    · exact (mem_deferred_iff F1 _).mpr (Or.inl h2pc)
    · exact (mem_deferred_iff F1 _).mpr (Or.inr (Or.inl (h2q.symm.trans hq2)))
    · exact (mem_deferred_iff F1 _).mpr (Or.inr (Or.inr (h2s.symm.trans hs2)))

/-- **`winInv_step_triD1` with exposed `sCur` (`winInv_step_triD1_sCur`):** the output frontier has
`F'.sCur = none`. Proof: `OuterWindowTrans.winInv_step_triD1` plus that component. -/
theorem winInv_step_triD1_sCur {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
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
    {F : JuncFrontier M} {P : JuncPool} {tL_in : Bool}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in F)
    (hP : SoundJuncPool F P)
    (hinv : WinInv C nodeGeom r0 rule t F)
    (hsNone : ∀ Fs, F = .std Fs → Fs.sCur = none)
    (hnot_m1In : ∀ Fmi, F ≠ .m1In Fmi) :
    ∃ F' : Frontier M,
      F'.sCur = none ∧
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F') ∧
      SoundJuncPool (.std F') (.std (poolStepTriD1 tL_in P)) ∧
      WinInv C nodeGeom r0 rule (t + 1) (.std F') := by
  classical
  let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
  let i₀ := winBaseIdx C r0 rule.la
  let off := winOffExt C r0 rule.la rule.nodes.length
  let b := blockOf rule.la t
  let r := cycShift (numIntervals_pos C) r0 t
  let iCur := deg3Idx C r
  let iNext := deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))
  let pNext := C.poly.v iNext
  let qNext := qInt (C.poly.v iCur) pNext
  have hb_lt : b < blocks.length := by
    dsimp only [blocks]; rw [ruleBlocks_length]
    by_cases h1 : rule.la = 1 <;> simp [b, blockOf, h1] <;> omega
  have hb1_eq : blockOf rule.la (t + 1) = b + 1 := by
    by_cases h1 : rule.la = 1 <;> simp [b, blockOf, h1]
  have hsh_b : shiftVert C i₀ (off b) = iCur := shiftVert_winOffExt_blockOf C r0 (by omega)
  have hstep_b : off (b + 1) = off b + 1 := by
    have := winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) ht
    rwa [hl1] at this
  have hnext_eq : C.poly.next iCur = iNext := by
    have h1 := intLen_eq_one_next_eq C r hl1
    rwa [cycShift_add] at h1
  have hpN_eq : C.poly.v (C.poly.next iCur) = pNext := congrArg C.poly.v hnext_eq
  have hqN_eq : qInt (C.poly.v iCur) (C.poly.v (C.poly.next iCur)) = qNext := by
    dsimp only [qNext]; rw [hpN_eq]
  have hsh_b1 : shiftVert C i₀ (off (b + 1)) = iNext := by
    rw [hstep_b, ← shiftVert_next, hsh_b, hnext_eq]
  have hget_b : blocks[b]'hb_lt = nodeGeom (rule.nodes[t]'ht) :=
    ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht
  have hpN_fut : pNext ∈ futureSelSet C i₀ off blocks b :=
    (mem_futureSelSet_iff ..).mpr ⟨C.mem_X _, b, hb_lt, .p1, le_rfl,
      by dsimp only [pNext]; rw [← hsh_b1, hstep_b]; exact RightEndpoint.p1 (by omega)⟩
  have hqN_fut : qNext ∈ futureSelSet C i₀ off blocks b :=
    (mem_futureSelSet_iff ..).mpr ⟨by rw [← hqN_eq]; exact htri, b, hb_lt, .q0, le_rfl,
      by dsimp only [qNext, pNext]; rw [← hsh_b1, hstep_b, ← hsh_b]; exact RightEndpoint.q0 (by omega) (Or.inl (by rw [hget_b]; exact ht0))⟩
  have hch_d : Disjoint (juncCharged F) (futureSelSet C i₀ off blocks b) := hinv.hch_disj hnot_m1In
  have hpN_fr := winInv_pNext_fresh hg hcf (by omega) hb_lt hcov hinv.hown
    (fun Fs hF => (hinv.hstd Fs hF).2.1)
    (fun Fm hF => let hm := hinv.hm1 Fm hF; ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.2.1⟩)
    (fun Fmi hF => absurd hF (hnot_m1In Fmi))
  have hqN_fr := winInv_qNext_fresh hg hcf (by omega) hb_lt (Or.inl (by rw [hget_b]; exact ht0)) hcov hinv.hown
    (fun Fs hF => (hinv.hstd Fs hF).2.1)
    (fun Fs hF => (hinv.hstd Fs hF).2.2.2.2.2)
    (fun Fm hF => let hm := hinv.hm1 Fm hF; ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1⟩)
    hnot_m1In
  have hfinish_tri : ∀ (F1 : Frontier M) (P_out : List DP13),
      F1.proc = insert pNext (juncProc F) →
      F1.pCur = pNext →
      F1.qCur = some qNext →
      F1.sCur = none →
      F1.preSet ⊆ unitNbs M.X pNext \ (F1.charged ∪ F1.deferred) →
      Disjoint F1.preSet (futureSelSet C i₀ off blocks (b + 1)) →
      FrontierCov C F1 iNext →
      SoundPool13 F1 P_out →
      ∃ F' : Frontier M,
        F'.sCur = none ∧
        JuncCov C iNext true (.std F') ∧
        SoundJuncPool (.std F') (.std P_out) ∧
        WinInv C nodeGeom r0 rule (t + 1) (.std F') := by
    intro F1 P_out h1p h1pc h1q h1s h1pre_sub h1pre_disj hFcov1 hP1
    have hown1 : OwnedBefore C i₀ off blocks (blockOf rule.la (t + 1)) F1.proc := by
      rw [hb1_eq, h1p]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx_old
      · left; exact congrArg C.poly.v hsh_b1.symm
      · rcases hinv.hown x hx_old with rfl | ⟨i0, hi0, hbl0, kL0, hx0⟩
        · right; refine ⟨b, by omega, hb_lt, .p1, ?_⟩
          change LeftEndpoint C i₀ (off b) (off (b + 1)) (blocks[b]'hb_lt) .p1 (C.poly.v (shiftVert C i₀ (off b)))
          rw [← show off (b + 1) - 1 = off b by omega]
          exact LeftEndpoint.p1 (by omega)
        · right; exact ⟨i0, by omega, hbl0, kL0, hx0⟩
    have hcov1_j : JuncCov C iNext true (.std F1) := ⟨hFcov1, by rw [h1q]; rfl⟩
    have hpP1_not_fut : C.poly.v (C.poly.prev iNext) ∉ futureSelSet C i₀ off blocks (blockOf rule.la (t + 1)) :=
      winInv_pPrev_notMem_futureSel hg hcf (by omega)
    have hno_nb1 : ∀ v ∈ futureSelSet C i₀ off blocks (blockOf rule.la (t + 1)),
        ∀ x ∈ F1.proc, x ≠ F1.pCur → dist x v = 1 → v ∈ F1.deferred ∨ v ∈ F1.preSet := by
      intro v hv x hx hne hdx
      left
      exact winInv_proc_no_future_adj hg hcf (by omega) hcov1_j hown1
        (fun Fs' hF hqn => by cases hF; rw [h1q] at hqn; cases hqn)
        (fun Fs' hF _ hbl => by
          have hge : blocks[blockOf rule.la (t + 1) - 1]'hbl = blocks[b]'hb_lt := by congr 1; omega
          rw [hge, hget_b]; exact hnm1)
        (fun _ h => nomatch h) (fun _ h => nomatch h) hv hx (by change x ≠ pNext; rwa [← h1pc]) hdx
    obtain ⟨h2p, h2pc, h2q, h2s, h2pre, hdisj2, hFcov2, hP2⟩ :=
      frontierCov_erase_futureSel C hFcov1 hP1 (futureSelSet C i₀ off blocks (blockOf rule.la (t + 1))) hpP1_not_fut hno_nb1
    let F2 := eraseChargedFrontier F1 (futureSelSet C i₀ off blocks (blockOf rule.la (t + 1)))
    refine ⟨F2, h2s.trans h1s, ⟨hFcov2, by rw [h2q, h1q]; rfl⟩, hP2,
      ⟨(by change OwnedBefore C i₀ off blocks (blockOf rule.la (t + 1)) F2.proc; rwa [h2p]),
       (fun _ => hdisj2), ?_, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩⟩
    intro Fs' hEq; cases hEq
    refine ⟨(fun q hq => ?_), (fun hqn => by rw [h2q, h1q] at hqn; cases hqn),
      (fun u hu => by rw [h2s, h1s] at hu; cases hu), ?_, (fun ht0 => by omega), ?_⟩
    · rw [h2q, h1q, Option.some.injEq] at hq; subst hq
      have hbm_lt : blockOf rule.la (t + 1) - 1 < blocks.length := by omega
      refine ⟨by omega, hbm_lt, ?_⟩
      have hge : blocks[blockOf rule.la (t + 1) - 1]'hbm_lt = blocks[b]'hb_lt := by congr 1; omega
      change LeftEndpoint C i₀ (off (blockOf rule.la (t + 1) - 1)) (off (blockOf rule.la (t + 1)))
        (blocks[blockOf rule.la (t + 1) - 1]'hbm_lt) .q0 qNext
      rw [hge, show blockOf rule.la (t + 1) - 1 = b by omega, hb1_eq]
      dsimp only [qNext, pNext]
      rw [← hsh_b1, ← hsh_b, ← show off (b + 1) - 1 = off b by omega]
      exact LeftEndpoint.q0 (by omega) (Or.inl (by rw [hget_b]; exact htL))
    · intro v hv
      rw [h2pre] at hv
      have hs := h1pre_sub hv
      obtain ⟨hnb, hnu⟩ := Finset.mem_sdiff.mp hs
      rw [Finset.mem_union] at hnu; push Not at hnu
      refine Finset.mem_sdiff.mpr ⟨by rwa [h2pc, h1pc], ?_⟩
      rw [Finset.mem_union, Finset.mem_union]; push Not
      refine ⟨⟨fun hc2 => hnu.1 (Finset.mem_sdiff.mp hc2).1, fun hd2 => hnu.2 ?_⟩, ?_⟩
      · rcases (mem_deferred_iff F2 v).mp hd2 with rfl | hq2 | hs2
        · exact (mem_deferred_iff F1 _).mpr (Or.inl h2pc)
        · exact (mem_deferred_iff F1 _).mpr (Or.inr (Or.inl (h2q.symm.trans hq2)))
        · exact (mem_deferred_iff F1 _).mpr (Or.inr (Or.inr (h2s.symm.trans hs2)))
      · change v ∉ futureSelSet C i₀ off blocks (blockOf rule.la (t + 1))
        rw [hb1_eq]; exact Finset.disjoint_left.mp h1pre_disj hv
    · intro _ hbl
      have hge : blocks[blockOf rule.la (t + 1) - 1]'hbl = blocks[b]'hb_lt := by congr 1; omega
      rw [hge, hget_b]; exact hnm1
  cases F with
  | m1In Fmi => exact absurd rfl (hnot_m1In Fmi)
  | std Fs =>
    cases P with
    | m1 _ => exact False.elim hP
    | std P13 =>
      let Sw := unitNbs M.X pNext ∩ Fs.charged
      have hSw_sub : Sw ⊆ Fs.charged := Finset.inter_subset_right
      have hSw_nb : Sw ⊆ unitNbs M.X (C.poly.v (C.poly.next iCur)) := by
        rw [hnext_eq]; exact Finset.inter_subset_left
      have hpN_ext : (unitNbs M.X (C.poly.v (C.poly.next iCur)) ∩ (Fs.charged \ Sw)).card ≤ 0 := by
        rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro v hv; obtain ⟨hnb, hsd⟩ := Finset.mem_inter.mp hv
        exact (Finset.mem_sdiff.mp hsd).2 (Finset.mem_inter.mpr ⟨by rwa [← hpN_eq], (Finset.mem_sdiff.mp hsd).1⟩)
      have hqOld_ne : ∀ q, Fs.qCur = some q → q ≠ C.poly.v (C.poly.next iCur) := by
        intro q hq heq
        have hqe := (hcov.1.hq_tri q hq).2
        rw [heq] at hqe
        have hd := (qInt_dists (C.edge_dist_one (C.poly.prev iCur))).1
        rw [C.poly.next_prev, ← hqe] at hd
        exact dist_prev_next_ne_one C iCur hd
      have hqOld_dist : tL_in = false → ∀ q, Fs.qCur = some q → dist (C.poly.v (C.poly.next iCur)) q ≠ 1 := by
        intro htLf q hq
        have hqn : Fs.qCur = none := Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp (hcov.2.trans htLf))
        rw [hqn] at hq; cases hq
      have hmerge_spec : tL_in = true →
          true = true ∧ isTriEdge M.X C (C.poly.prev iCur) ∧ (unitNbs M.X (C.poly.v iCur)).card = 3 ∧
          Fs.qCur = some (qInt (C.poly.v (C.poly.prev iCur)) (C.poly.v iCur)) := by
        intro htLT
        obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (hcov.2.trans htLT)
        obtain ⟨htri_in, hqe⟩ := hcov.1.hq_tri q hq
        exact ⟨rfl, htri_in, deg3Idx_deg C r, by rw [hq, hqe]⟩
      have hqN_free : true = true →
          let qN := qInt (C.poly.v iCur) (C.poly.v (C.poly.next iCur))
          qN ∉ Fs.proc ∧ qN ≠ C.poly.v (C.poly.next iCur) ∧ qN ≠ Fs.pCur ∧
          (tL_in = false → qN ∉ Fs.charged ∧ (∀ q, Fs.qCur = some q → qN ≠ q) ∧
            (∀ x ∈ Fs.proc, dist x qN = 1 → x = Fs.pCur)) := by
        intro _
        have hto := deg3_unitNbs_of_tri_out C iCur (deg3Idx_deg C r) htri
        refine ⟨hqN_fr.1, hto.2.2.1, by rw [hcov.1.hpCur]; exact hto.2.1, fun htLf => ?_⟩
        have hqn : Fs.qCur = none := Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp (hcov.2.trans htLf))
        refine ⟨Finset.disjoint_right.mp hch_d (by simpa [qNext, pNext, ← hnext_eq] using hqN_fut),
          (fun _ hq => by rw [hqn] at hq; cases hq),
          (fun x hx hd => by
            rcases hqN_fr.2.2 htLf x hx hd with hcur | ⟨_, hEq, _⟩
            · rw [hcov.1.hpCur]; exact hcur
            · cases hEq)⟩
      have hpCur_cov : unitNbs M.X Fs.pCur ⊆
          insert (C.poly.v (C.poly.next iCur))
            (insOpt (if true then some (qInt (C.poly.v iCur) (C.poly.v (C.poly.next iCur))) else none)
              (insert Fs.pCur (Fs.charged ∪ Fs.deferred))) := by
        intro v hv
        rw [hcov.1.hpCur, (deg3_unitNbs_of_tri_out C iCur (deg3Idx_deg C r) htri).2.2.2.2] at hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hcov.1.hpPrev_ch)))
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      obtain ⟨F1, h1p, h1ch, h1pc, h1q, h1s, h1pre, hFcov1, hP1⟩ :=
        outer_stepPlain_preSet_cov C hcov.1 (hsNone Fs rfl) hP Sw hSw_sub hSw_nb 0 true tL_in tL_in
          hcov.2 (fun _ => htri) hmerge_spec
          hpN_fr.1
          (Finset.disjoint_right.mp hch_d (by rw [hpN_eq]; exact hpN_fut))
          (fun x hx hd => by rw [hcov.1.hpCur]; exact hpN_fr.2.2 x hx hd)
          hpN_ext hqOld_ne hqOld_dist hqN_free hpCur_cov
      have hSw_sdiff : F1.preSet ⊆ unitNbs M.X pNext \ (F1.charged ∪ F1.deferred) := by
        intro v hv
        rw [h1pre] at hv
        obtain ⟨hnb, hch⟩ := Finset.mem_inter.mp hv
        refine Finset.mem_sdiff.mpr ⟨hnb, ?_⟩
        rw [Finset.mem_union]; push Not
        refine ⟨?_, ?_⟩
        · rw [h1ch, Finset.mem_insert]; push Not
          refine ⟨fun h => Fs.hp_not_ch (h ▸ hch), ?_⟩
          cases htL_c : tL_in with
          | true =>
            simp only [↓reduceIte]
            intro hsd; exact (Finset.mem_sdiff.mp hsd).2 hv
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases hq : Fs.qCur with
            | none => intro hsd; exact (Finset.mem_sdiff.mp hsd).2 hv
            | some q =>
              rw [Finset.mem_insert]; push Not
              exact ⟨fun h => (Fs.hq_sub q hq).2.2 (h ▸ hch), fun hsd => (Finset.mem_sdiff.mp hsd).2 hv⟩
        · rw [mem_deferred_iff]; push Not
          refine ⟨(fun h => Finset.disjoint_right.mp hch_d hpN_fut (by rw [← hpN_eq, ← h1pc, ← h]; exact hch)),
            (fun hq => by
              simp only [↓reduceIte] at h1q
              rw [h1q, Option.some.injEq] at hq
              have hqN_not : qNext ∉ Fs.charged := Finset.disjoint_right.mp hch_d hqN_fut
              exact hqN_not (by rw [← hqN_eq, hq]; exact hch)),
            (fun hs => by rw [h1s] at hs; cases hs)⟩
      have hSw_disj : Disjoint F1.preSet (futureSelSet C i₀ off blocks (b + 1)) := by
        rw [h1pre]
        exact Disjoint.mono hSw_sub (futureSelSet_anti C i₀ off blocks (Nat.le_succ b)) hch_d
      exact hfinish_tri F1 (poolStepTriD1 tL_in (.std P13))
        (by dsimp only [juncProc]; rw [h1p, hpN_eq]) (by rw [h1pc, hpN_eq])
        (by simp only [↓reduceIte] at h1q; rw [h1q, hqN_eq]) h1s hSw_sdiff hSw_disj
        (by rw [← hnext_eq]; exact hFcov1) hP1
  | m1 Fm =>
    cases P with
    | std _ => exact False.elim hP
    | m1 P14 =>
      have htLf : tL_in = false := hcov.2
      obtain ⟨F1, h1p, h1pc, h1q, h1s, h1pre_sub, h1pre_ch, hFcov1, hP1⟩ :=
        outer_stepA5FromM1_preSet_cov C r htri hcov.1 hP
          hpN_fr.1
          (Finset.disjoint_right.mp hch_d (by rw [hpN_eq]; exact hpN_fut))
          (fun q hq => (hpN_fr.2.1 Fm rfl q hq).1)
          (fun x hx hd => by rw [hcov.1.hpCur]; exact hpN_fr.2.2 x hx hd)
          hqN_fr.1
          (Finset.disjoint_right.mp hch_d (by rw [hqN_eq]; exact hqN_fut))
          (fun q hq => hqN_fr.2.1 Fm rfl q hq)
          (fun x hx hd => by
            rcases hqN_fr.2.2 htLf x hx hd with hcur | ⟨Fm', hEq, hqL⟩
            · exact Or.inl (by rw [hcov.1.hpCur]; exact hcur)
            · cases hEq; exact Or.inr hqL)
      have h1pre_disj : Disjoint F1.preSet (futureSelSet C i₀ off blocks (b + 1)) :=
        Disjoint.mono h1pre_ch (futureSelSet_anti C i₀ off blocks (Nat.le_succ b)) hch_d
      exact hfinish_tri F1 (poolStepTriD1 tL_in (.m1 P14))
        (by dsimp only [juncProc]; rw [h1p, hpN_eq]) (by rw [h1pc, hpN_eq])
        (by rw [h1q, hqN_eq]) h1s
        (by rw [← hpN_eq]; exact h1pre_sub) h1pre_disj
        (by rw [← hnext_eq]; exact hFcov1) hP1

/-- **`PreBodyStd` from a prepared standard frontier (`preBodyStd_of_winInv_prepared`):** the
frontier-independent tail of `OuterStripExec.preBodyStd_of_winInv_std`: `WinInv … t (.std F')`,
`JuncCov`, `F'.preSet = ∅`, and the `t0 = false` neighbor cover of `pCur` give `PreBodyStd`. -/
theorem preBodyStd_of_winInv_prepared {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {F' : Frontier M} {tL_in : Bool}
    (hcov' : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in (.std F'))
    (hinv' : WinInv C nodeGeom r0 rule t (.std F'))
    (h1pre : F'.preSet = ∅)
    (h1pCur_cov : (nodeGeom (rule.nodes[t]'ht)).t0 = false →
      unitNbs M.X F'.pCur ⊆
        insert (C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 t))))
          (F'.charged ∪ F'.deferred)) :
    PreBodyStd C nodeGeom r0 rule t F' := by
  classical
  let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
  let i₀ := winBaseIdx C r0 rule.la
  let off := winOffExt C r0 rule.la rule.nodes.length
  let b := blockOf rule.la t
  let r := cycShift (numIntervals_pos C) r0 t
  let iCur := deg3Idx C r
  have hb_lt : b < blocks.length := by
    dsimp only [blocks]; rw [ruleBlocks_length]
    by_cases h1 : rule.la = 1 <;> simp [b, blockOf, h1] <;> omega
  have hsh_b : shiftVert C i₀ (off b) = iCur := shiftVert_winOffExt_blockOf C r0 (by omega)
  have hsh_n : shiftVert C i₀ (off b + 1) = C.poly.next iCur := by rw [← shiftVert_next, hsh_b]
  have hpos_b : off b + 1 ≤ off (b + 1) := ruleWindowGeom_block_len_pos hg hb_lt
  have hget_b : blocks[b]'hb_lt = nodeGeom (rule.nodes[t]'ht) :=
    ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht
  have hdisj' : Disjoint F'.charged (futureSelSet C i₀ off blocks b) := hinv'.hch_disj (fun _ h => by cases h)
  obtain ⟨hq_std, hqn_std, hs_std, _, _, hnm1_std⟩ := hinv'.hstd F' rfl
  have hpN_fut : C.poly.v (C.poly.next iCur) ∈ futureSelSet C i₀ off blocks b :=
    (mem_futureSelSet_iff ..).mpr ⟨C.mem_X _, b, hb_lt, .p1, le_rfl,
      by rw [← hsh_n]; exact RightEndpoint.p1 hpos_b⟩
  have hpN_fr := winInv_pNext_fresh hg hcf (by omega) hb_lt hcov' hinv'.hown
    (fun Fs' hF => by cases hF; exact hqn_std) (fun _ h => nomatch h) (fun _ h => nomatch h)
  refine ⟨hinv'.hown, hdisj', hcov'.1, h1pre, hs_std,
    (fun _ ht0f => h1pCur_cov ht0f), ?_, ?_, ?_, ?_⟩
  · intro hb y hyX hy
    exact winInv_deep_dist_gt_one hg hcf ht hnm1 hcov' hinv' (fun _ h => nomatch h) hyX hy
  · exact ⟨hpN_fr.1, Finset.disjoint_right.mp hdisj' hpN_fut,
      fun x hx hd => by rw [hcov'.1.hpCur]; exact hpN_fr.2.2 x hx hd⟩
  · intro _ ht0T
    have htr_b : (blocks[b]'hb_lt).t0 = true ∨ (blocks[b]'hb_lt).isAnc = true :=
      Or.inl (by rw [hget_b]; exact ht0T)
    have htr_e : isTriEdge M.X C iCur := (hg.hmatch t ht).2.2.2.2.2.1 ht0T
    have hqN_fut : qInt (C.poly.v iCur) (C.poly.v (C.poly.next iCur)) ∈ futureSelSet C i₀ off blocks b :=
      (mem_futureSelSet_iff ..).mpr ⟨htr_e, b, hb_lt, .q0, le_rfl,
        by rw [← hsh_n, ← hsh_b]; exact RightEndpoint.q0 hpos_b htr_b⟩
    have hqN_fr := winInv_qNext_fresh hg hcf (by omega) hb_lt htr_b hcov' hinv'.hown
      (fun Fs' hF => by cases hF; exact hqn_std)
      (fun Fs' hF => by cases hF; exact hnm1_std)
      (fun _ h => nomatch h) (fun _ h => nomatch h)
    refine ⟨hqN_fr.1, fun hqn => ⟨Finset.disjoint_right.mp hdisj' hqN_fut, fun x hx hd => ?_⟩⟩
    have htLf : tL_in = false := by rw [← hcov'.2, hqn]; rfl
    rcases hqN_fr.2.2 htLf x hx hd with hEq | ⟨_, hEq, _⟩
    · rw [hcov'.1.hpCur]; exact hEq
    · cases hEq
  · intro hb ht0f q hq y hy
    obtain ⟨hb_pos, hbl, hxL⟩ := hq_std q hq
    have hmL : (blocks[b - 1]'hbl).isM1 = false := hnm1_std hb_pos hbl
    have hgetL : blocks.getD (b - 1) defaultBlockSpec = blocks[b - 1]'hbl := list_getD_eq_getElem' ..
    have hgetR : blocks.getD b defaultBlockSpec = blocks[b]'hb := list_getD_eq_getElem' ..
    have hnaR : (blocks[b]'hb).isAnc = false := by rw [hget_b]; exact (hg.hmatch t ht).1
    have hmR : (blocks[b]'hb).isM1 = false := by rw [hget_b]; exact hnm1
    have hnm : NonModeledPair blocks (b - 1) b .q0 .deep := by
      apply nonModeledPair_deep_right (by omega) hb hmR
      · intro _; dsimp only; rw [hgetR]; intro h
        rcases h with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, _, _, h⟩
        · exact absurd (ht0f.symm.trans h) Bool.false_ne_true
        · exact absurd (hnaR.symm.trans h) Bool.false_ne_true
        · exact absurd (ht0f.symm.trans h) Bool.false_ne_true
      · intro h; omega
      · intro _ hm; exact absurd (hmL.symm.trans hm) Bool.false_ne_true
    have hxL' : LeftEndpoint C i₀ (off (b - 1)) (off (b - 1 + 1)) (blocks[b - 1]'hbl) .q0 q := by
      rwa [show b - 1 + 1 = b by omega]
    exact hcf (by omega) hb hxL' hy hnm

/-- **First-interval prepared facts (`winInv_first_prepared`):** at `t = 0` a `WinInv` standard
frontier already has `preSet = ∅` and (when `t0 = false`) a full neighbor cover of `pCur`; this is
the `is_first` branch of `OuterWindowTrans.winInv_prep_nonM1`, where the frontier is unchanged. -/
theorem winInv_first_prepared {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : Nat} (ht : t < rule.nodes.length) (ht0' : t = 0)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {Fs : Frontier M} {tL_in : Bool}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in (.std Fs))
    (hinv : WinInv C nodeGeom r0 rule t (.std Fs)) :
    Fs.preSet = ∅ ∧
    ((nodeGeom (rule.nodes[t]'ht)).t0 = false →
      unitNbs M.X Fs.pCur ⊆
        insert (C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 t))))
          (Fs.charged ∪ Fs.deferred)) := by
  classical
  let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
  let i₀ := winBaseIdx C r0 rule.la
  let off := winOffExt C r0 rule.la rule.nodes.length
  let b := blockOf rule.la t
  let r := cycShift (numIntervals_pos C) r0 t
  let iCur := deg3Idx C r
  have hb_lt : b < blocks.length := by
    dsimp only [blocks]; rw [ruleBlocks_length]
    by_cases h1 : rule.la = 1 <;> simp [b, blockOf, h1] <;> omega
  have hsh_b : shiftVert C i₀ (off b) = iCur := shiftVert_winOffExt_blockOf C r0 (by omega)
  have hsh_n : shiftVert C i₀ (off b + 1) = C.poly.next iCur := by rw [← shiftVert_next, hsh_b]
  have hpos_b : off b + 1 ≤ off (b + 1) := ruleWindowGeom_block_len_pos hg hb_lt
  have hpN_fut : C.poly.v (C.poly.next iCur) ∈ futureSelSet C i₀ off blocks b :=
    (mem_futureSelSet_iff ..).mpr ⟨C.mem_X _, b, hb_lt, .p1, le_rfl,
      by rw [← hsh_n]; exact RightEndpoint.p1 hpos_b⟩
  obtain ⟨hq_std, hqn_std, hs_std, hpre_std, hfirst_std, hnm1_std⟩ := hinv.hstd Fs rfl
  have hget_b : blocks[b]'hb_lt = nodeGeom (rule.nodes[t]'ht) :=
    ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht
  constructor
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    have hvs := hpre_std hv
    obtain ⟨hnb, hnot_u⟩ := Finset.mem_sdiff.mp hvs
    rw [Finset.mem_union, Finset.mem_union] at hnot_u; push Not at hnot_u
    obtain ⟨⟨hv_nch, hv_ndef⟩, hv_nfut⟩ := hnot_u
    by_cases htr : isTriEdge M.X C iCur
    · have hto := deg3_unitNbs_of_tri_out C iCur (deg3Idx_deg C r) htr
      rw [hcov.1.hpCur, hto.2.2.2.2] at hnb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
      rcases hnb with rfl | rfl | rfl
      · exact hv_nch hcov.1.hpPrev_ch
      · exact hv_nfut hpN_fut
      · have ht0T : (nodeGeom (rule.nodes[t]'ht)).t0 = true := by
          by_contra hF
          exact ((hg.hmatch t ht).2.2.2.2.2.2.1 (Bool.eq_false_iff.mpr hF) hnm1) htr
        have hqN_fut : qInt (C.poly.v iCur) (C.poly.v (C.poly.next iCur)) ∈ futureSelSet C i₀ off blocks b :=
          (mem_futureSelSet_iff ..).mpr ⟨htr, b, hb_lt, .q0, le_rfl,
            by rw [← hsh_n, ← hsh_b]; exact RightEndpoint.q0 hpos_b (Or.inl (by rw [hget_b]; exact ht0T))⟩
        exact hv_nfut hqN_fut
    · have hnt0 : ¬ isTriEdge M.X C (deg3Idx C r0) := by simpa [iCur, r, ht0', cycShift_zero] using htr
      have hmem := hfirst_std ht0' hnt0 hnb
      rw [Finset.mem_insert, Finset.mem_union] at hmem
      rcases hmem with rfl | hch | hdef
      · exact hv_nfut (by simpa [b, iCur, r, ht0', cycShift_zero] using hpN_fut)
      · exact hv_nch hch
      · exact hv_ndef hdef
  · intro ht0f
    have hnt : ¬ isTriEdge M.X C (deg3Idx C r0) := by
      have h := (hg.hmatch t ht).2.2.2.2.2.2.1 ht0f hnm1
      simpa [ht0', cycShift_zero] using h
    simpa [ht0', cycShift_zero] using hfirst_std ht0' hnt

/-! ## Section 1: Strengthened Junction Invariant `WinInv2` -/

/-- `WinInv` indexed by the incoming edge mode `em_in` (`0 = closed`, `1 = keep_s`, `2 = m1_sel`):
* `em_in ≠ 1` forces a closed `sCur` on a standard frontier,
* `em_in = 2` holds exactly on `.m1In` frontiers,
* the initial frontier (`t = 0`) has a closed `sCur`. -/
structure WinInv2 {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (nodeGeom : Nat → GeomBlockSpec) (r0 : Fin (numIntervals C))
    (rule : RuleSpec) (em_in t : Nat) (F : JuncFrontier M) : Prop where
  hinv : WinInv C nodeGeom r0 rule t F
  hs_of_ne1 : em_in ≠ 1 → ∀ Fs, F = .std Fs → Fs.sCur = none
  hm1In_iff : em_in = 2 ↔ ∃ Fmi, F = .m1In Fmi
  hs_first : t = 0 → ∀ Fs, F = .std Fs → Fs.sCur = none

/-- A standard frontier with closed `sCur` satisfies `WinInv2` at every `em ≠ 2`. -/
lemma winInv2_std_of_sNone {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    {em t : Nat} {F' : Frontier M} (hem2 : em ≠ 2) (hs : F'.sCur = none)
    (hinv : WinInv C nodeGeom r0 rule t (.std F')) :
    WinInv2 C nodeGeom r0 rule em t (.std F') :=
  ⟨hinv, (fun _ Fs h => by cases h; exact hs),
    ⟨(fun h => absurd h hem2), (fun ⟨_, h⟩ => by cases h)⟩,
    (fun _ Fs h => by cases h; exact hs)⟩

/-- A `WinInv2` frontier at a non-`M1` node is never `.m1In`. -/
lemma WinInv2.not_m1In_of_nonM1 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    {em t : Nat} {F : JuncFrontier M} (hinv : WinInv2 C nodeGeom r0 rule em t F)
    (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false) :
    (∀ Fmi, F ≠ .m1In Fmi) ∧ em ≠ 2 := by
  have hnot : ∀ Fmi, F ≠ .m1In Fmi := fun Fmi hEq => by
    obtain ⟨⟨_, hm⟩, _⟩ := hinv.hinv.hm1In Fmi hEq
    exact absurd (hnm1.symm.trans hm) Bool.false_ne_true
  exact ⟨hnot, fun h => by obtain ⟨Fmi, hF⟩ := hinv.hm1In_iff.mp h; exact hnot Fmi hF⟩

/-- **`WinInv2` Initialization (`winInv2_init`):** `winInv_init` with `em_in = 0` at `t = 0`. -/
theorem winInv2_init {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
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
      WinInv2 C nodeGeom r0 rule 0 0 F0 := by
  dsimp only
  have h := winInv_init_std hg hcf hnodeT0 hla_deg
  dsimp only at h
  obtain ⟨F0, hcov, hP, hinv, Fs0, hEq, hs⟩ := h
  subst hEq
  exact ⟨.std Fs0, hcov, hP, winInv2_std_of_sNone (by decide) hs hinv⟩

/-- **`WinInv2` Right-Anchor Closure (`winInv2_close`):** `winInv_close` on the `WinInv` component. -/
theorem winInv2_close {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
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
    (hinv : WinInv2 C nodeGeom r0 rule em rule.nodes.length Fk) :
    False :=
  winInv_close hg hcf hra_deg hclose hcov hP hinv.hinv

/-- **Standard Pre-Body Preparation on `WinInv2` (`winInv2_prep_nonM1_std`):**
`preBodyStd_of_winInv_std` with `F'.sCur = none` whenever `em_in ≠ 1`, for `t = 0`
(`WinInv2.hs_first`, the pool is unchanged) AND `t > 0` (`poolCloseS13`). -/
theorem winInv2_prep_nonM1_std {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {Fs : Frontier M} {P : List DP13} {tL_in t0_cur is_first : Bool} {em_in : Nat}
    (ht0_eq : t0_cur = (nodeGeom (rule.nodes[t]'ht)).t0)
    (hfirst : is_first = (t == 0))
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in (.std Fs))
    (hP : SoundPool13 Fs P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.std Fs)) :
    ∃ F' : Frontier M,
      F'.proc = Fs.proc ∧ F'.pCur = Fs.pCur ∧ F'.qCur = Fs.qCur ∧
      (em_in ≠ 1 → F'.sCur = none) ∧
      (t = 0 → F'.sCur = none) ∧
      F'.qCur.isSome = tL_in ∧
      SoundPool13 F' (poolPrepNonM1 tL_in t0_cur is_first em_in P) ∧
      PreBodyStd C nodeGeom r0 rule t F' := by
  by_cases ht0' : t = 0
  · have hf : is_first = true := by rw [hfirst, ht0']; rfl
    have hs : Fs.sCur = none := hinv.hs_first ht0' Fs rfl
    obtain ⟨hpre, hpc⟩ := winInv_first_prepared hg ht ht0' hnm1 hcov hinv.hinv
    refine ⟨Fs, rfl, rfl, rfl, fun _ => hs, fun _ => hs, hcov.2, ?_,
      preBodyStd_of_winInv_prepared hg hcf ht hnm1 hcov hinv.hinv hpre hpc⟩
    simpa [poolPrepNonM1, hf] using hP
  · have hf : is_first = false := by rw [hfirst]; simpa using ht0'
    obtain ⟨F', h1, h2, h3, h4, h5, h6, h7⟩ :=
      preBodyStd_of_winInv_std hg hcf ht hnm1 ht0_eq hfirst hcov hP hinv.hinv
    exact ⟨F', h1, h2, h3, fun hem => h4 (by simp [hf, hem]), fun h => absurd h ht0', h5, h6, h7⟩

/-- **`fromM1` Pre-Body Preparation on `WinInv2` (`winInv2_prep_nonM1_m1`):**
`preBodyStd_of_winInv_m1` on the `WinInv` component (`F'.qCur = none`, `F'.sCur = none`). -/
theorem winInv2_prep_nonM1_m1 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht0f : (nodeGeom (rule.nodes[t]'ht)).t0 = false)
    {Fm : M1OutFrontier M} {P : List DP14} {em_in : Nat}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.m1 Fm)) :
    ∃ F' : Frontier M,
      F'.proc = Fm.proc ∧ F'.pCur = Fm.pCur ∧ F'.qCur = none ∧ F'.sCur = none ∧
      SoundPool13 F' (paretoMap DP13.leBool (fun d => (closeM1NonTri d).chargeXp 1) P) ∧
      PreBodyStd C nodeGeom r0 rule t F' :=
  preBodyStd_of_winInv_m1 hg hcf ht hnm1 ht0f hcov hP hinv.hinv

/-- **`.std` Finisher on `WinInv2` (`winInv2_finish_nonM1_std`):** for `em_out ∈ {0, 1}`
(`em_out ≠ 2`), restores `WinInv2 … em_out (t + 1) (.std F')` whenever `em_out ≠ 1 → F1.sCur = none`. -/
theorem winInv2_finish_nonM1_std {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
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
    (hP1 : SoundPool13 F1 P_out) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) tL_out (.std F') ∧
      SoundJuncPool (.std F') (.std P_out) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') := by
  obtain ⟨F', hs, hcov, hP, hinv⟩ :=
    winInv_finish_nonM1_std_sCur hg hcf ht hnm1 htL_eq hown1 hFcov1 hq_eq hs_wit hpre_sub hpre_disj hP1
  refine ⟨F', hcov, hP, hinv, ?_, ⟨(fun h => absurd h hem2), (fun ⟨_, h⟩ => by cases h)⟩, ?_⟩
  · intro hne Fs h
    cases h
    exact hs.trans (hs1 hne)
  · intro h; omega

/-- **`.m1In` (`em_out = 2`) Finisher on `WinInv2` (`winInv2_finish_nonM1_m1In`).** -/
theorem winInv2_finish_nonM1_m1In {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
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
      WinInv2 C nodeGeom r0 rule 2 (t + 1) (.m1In Fmi') := by
  obtain ⟨Fmi', hcov, hP, hinv⟩ :=
    winInv_finish_nonM1_m1In ht ht1 hm1_next htL_true hown1 hmcov1 hP1
  exact ⟨Fmi', hcov, hP, hinv, (fun _ _ h => by cases h), ⟨(fun _ => ⟨Fmi', rfl⟩), (fun _ => rfl)⟩,
    (fun _ _ h => by cases h)⟩

/-- Exact pure-kernel DP pool transition of a `clean_h0` (`triD1`) node
(`v6_post_pipeline.py`: `_prep_non_m1` with `nd["t0"] = True`, then the `clean_h0` body). -/
def poolStepTriD1Junc (tL_in is_first : Bool) (em_in : Nat) : JuncPool → List DP13
  | .std P13 => DPEval.poolStepPlain13 0 true tL_in tL_in (poolPrepNonM1 tL_in true is_first em_in P13)
  | .m1 P14 => poolStepA5FromM1 P14

/-- **Unconditional `triD1` Dispatcher (`winInv2_step_triD1`):**
advances `WinInv2 … em_in t F → WinInv2 … 0 (t + 1) (.std F')` across a single triangular edge
from `.std Fs` for EVERY `em_in` and from `.m1 Fm`; `.m1In` is excluded by `WinInv.hm1In`.

For `.std Fs`, `t > 0`, `em_in = 1` the Python pool is `stepPlain` WITHOUT `closeS`
(`_prep_non_m1` only closes when `em_in ≠ 1`). `sCur` is then closed geometrically on a sound
singleton `[d]`, and `stepPlain_closeS` shows the pool is unaffected. -/
theorem winInv2_step_triD1 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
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
    (hinv : WinInv2 C nodeGeom r0 rule em_in t F) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F') ∧
      SoundJuncPool (.std F') (.std (poolStepTriD1Junc tL_in is_first em_in P)) ∧
      WinInv2 C nodeGeom r0 rule 0 (t + 1) (.std F') := by
  have hnot_m1In : ∀ Fmi, F ≠ .m1In Fmi := (hinv.not_m1In_of_nonM1 ht hnm1).1
  cases F with
  | m1In Fmi => exact absurd rfl (hnot_m1In Fmi)
  | m1 Fm =>
    cases P with
    | std _ => exact False.elim hP
    | m1 P14 =>
      obtain ⟨F', hs, hc, hp, hi⟩ :=
        winInv_step_triD1_sCur hg hcf ht hl1 htri hnm1 ht0 htL hcov hP hinv.hinv
          (fun _ h => nomatch h) hnot_m1In
      exact ⟨F', hc, hp, winInv2_std_of_sNone (by decide) hs hi⟩
  | std Fs =>
    cases P with
    | m1 _ => exact False.elim hP
    | std P13 =>
      have hP' : SoundPool13 Fs P13 := hP
      by_cases ht0' : t = 0
      · -- First interval: `_prep_non_m1` is the identity and `sCur = none` by `hs_first`.
        have hf : is_first = true := by rw [hfirst, ht0']; rfl
        have hpool : poolPrepNonM1 tL_in true is_first em_in P13 = P13 := by
          simp [poolPrepNonM1, hf]
        obtain ⟨F', hs, hc, hp, hi⟩ :=
          winInv_step_triD1_sCur hg hcf ht hl1 htri hnm1 ht0 htL hcov hP hinv.hinv
            (fun Fs' h => by cases h; exact hinv.hs_first ht0' _ rfl) hnot_m1In
        refine ⟨F', hc, ?_, winInv2_std_of_sNone (by decide) hs hi⟩
        change SoundPool13 F'
          (DPEval.poolStepPlain13 0 true tL_in tL_in (poolPrepNonM1 tL_in true is_first em_in P13))
        rw [hpool]; exact hp
      · have hf : is_first = false := by rw [hfirst]; simpa using ht0'
        by_cases hem : em_in = 1
        · -- `keep_s`: the Python pool is `stepPlain` without `closeS`.
          obtain ⟨d, hd_mem, hd_snd⟩ := hP'
          have hP1 : SoundPool13 Fs [d] := ⟨d, List.mem_singleton_self d, hd_snd⟩
          obtain ⟨F1, _, _, _, h1s, _, _, hcov1, hP1', hinv1⟩ :=
            winInv_prep_nonM1 hg hcf ht hnm1 (t0_cur := true) (is_first := false) (em_in := 0)
              ht0.symm (hf.symm.trans hfirst) hcov hP1 hinv.hinv
          have hs1 : F1.sCur = none := h1s (by decide)
          obtain ⟨F', hs, hc, hp, hi⟩ :=
            winInv_step_triD1_sCur hg hcf ht hl1 htri hnm1 ht0 htL hcov1
              (P := .std (poolPrepNonM1 tL_in true false 0 [d])) hP1' hinv1
              (fun Fs' h => by cases h; exact hs1) (fun _ h => nomatch h)
          have hpool : DPEval.poolStepPlain13 0 true tL_in tL_in (poolPrepNonM1 tL_in true false 0 [d]) =
              [d.stepPlain 0 true tL_in tL_in] := by
            have h1 : poolPrepNonM1 tL_in true false 0 [d] = [d.closeS] := by
              simp [poolPrepNonM1, DPEval.poolCloseS13, paretoMap_singleton]
            rw [h1]; unfold DPEval.poolStepPlain13; rw [paretoMap_singleton, stepPlain_closeS]
          have hd' : SoundDP13 F' (d.stepPlain 0 true tL_in tL_in) := by
            have hp' : SoundPool13 F'
                (DPEval.poolStepPlain13 0 true tL_in tL_in (poolPrepNonM1 tL_in true false 0 [d])) := hp
            rw [hpool] at hp'
            obtain ⟨y, hy, hys⟩ := hp'
            rw [List.mem_singleton] at hy
            exact hy ▸ hys
          have hprep : poolPrepNonM1 tL_in true is_first em_in P13 = P13 := by
            simp [poolPrepNonM1, hf, hem]
          refine ⟨F', hc, ?_, winInv2_std_of_sNone (by decide) hs hi⟩
          change SoundPool13 F'
            (DPEval.poolStepPlain13 0 true tL_in tL_in (poolPrepNonM1 tL_in true is_first em_in P13))
          rw [hprep]
          exact soundPool_paretoMap (leB := DP13.leBool) (SA := fun x => x = d)
            (SB := SoundDP13 F') (fun _ _ hle hsd => SoundDP13.mono_leBool hle hsd)
            (fun x hx => by have hx' : x = d := hx; rw [hx']; exact hd') ⟨d, hd_mem, rfl⟩
        · -- `em_in ≠ 1`: `_prep_non_m1` closes `sCur` on the whole pool.
          obtain ⟨F1, _, _, _, h1s, _, _, hcov1, hP1', hinv1⟩ :=
            winInv_prep_nonM1 hg hcf ht hnm1 (t0_cur := true) (em_in := em_in)
              ht0.symm hfirst hcov hP' hinv.hinv
          have hs1 : F1.sCur = none := h1s (by simp [hf, hem])
          obtain ⟨F', hs, hc, hp, hi⟩ :=
            winInv_step_triD1_sCur hg hcf ht hl1 htri hnm1 ht0 htL hcov1
              (P := .std (poolPrepNonM1 tL_in true is_first em_in P13)) hP1' hinv1
              (fun Fs' h => by cases h; exact hs1) (fun _ h => nomatch h)
          exact ⟨F', hc, hp, winInv2_std_of_sNone (by decide) hs hi⟩

/-- **Unconditional `M1` Dispatcher (`winInv2_step_M1`):**
advances `WinInv2 … em_in t F → WinInv2 … 0 (t + 1) (.m1 F')` across a `merged1` node from ALL
THREE junction frontier constructors; `WinInv2.hm1In_iff` discharges the `em_in = 2` side condition
of `OuterWindowTrans.winInv_step_M1`. -/
theorem winInv2_step_M1 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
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
    (hinv : WinInv2 C nodeGeom r0 rule em_in t F) :
    ∃ F' : M1OutFrontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) false (.m1 F') ∧
      SoundJuncPool (.m1 F') (.m1 (poolStepM1Junc tL_in is_first em_in P)) ∧
      WinInv2 C nodeGeom r0 rule 0 (t + 1) (.m1 F') := by
  obtain ⟨F', hc, hp, hi⟩ :=
    winInv_step_M1 hg hcf ht hm1 hfirst hinv.hm1In_iff hcov hP hinv.hinv
  exact ⟨F', hc, hp, hi, (fun _ _ h => by cases h),
    ⟨(fun h => absurd h (by decide)), (fun ⟨_, h⟩ => by cases h)⟩, (fun _ _ h => by cases h)⟩

/-! ## Section 2: Standalone `extractRunToM1In` Coverage & `open6` Fixed-Point Exit -/

/-- **Standalone Run Exit into `M1InCov` (`outer_extractRunToM1In_cov`):**
the `extractRunToM1In` half of `OuterColSteps.outer_extractRunToM1Out_wB_cov`, WITHOUT the fused
`merged1` step: from `RunFrontierCov C F i` and a `RunExtractPbStep` it produces the `M1InFrontier`
at `p_E = v (deg3Idx C rM1)` with `M1InCov` and `SoundPoolM1In` on `poolExtractRunToM1In … P`. -/
theorem outer_extractRunToM1In_cov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    {F : RunFrontier M} {i : Fin C.poly.verts.length} {P : List DP10}
    (rM1 : Fin (numIntervals C))
    (hrM1_idx : deg3Idx C rM1 = C.poly.next (C.poly.next i))
    {M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 : Bool}
    (hcov : RunFrontierCov C F i) (hP : SoundPool10 F P)
    (S : RunExtractPbStep F M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 false)
    (hpB_eq : S.pB = C.poly.v (C.poly.next i))
    (htri_end : isTriEdge M.X C (C.poly.next i))
    (hqB_eq : S.qB = qInt (C.poly.v (C.poly.next i)) (C.poly.v (deg3Idx C rM1)))
    (hpE_not_proc : C.poly.v (deg3Idx C rM1) ∉ S.nextFrontier.proc)
    (hpE_not_ch : C.poly.v (deg3Idx C rM1) ∉ S.nextFrontier.charged)
    (hpE_ne_qB : C.poly.v (deg3Idx C rM1) ≠ S.qB)
    (hpE_only_pB : ∀ x ∈ S.nextFrontier.proc, dist x (C.poly.v (deg3Idx C rM1)) = 1 → x = S.pB)
    (hpE_ext : unitNbs M.X (C.poly.v (deg3Idx C rM1)) ∩ S.nextFrontier.charged = ∅)
    (hqB_only_qM : ∀ x ∈ F.proc, dist x S.qB = 1 → x = F.qPrev)
    (hqB_no_closed :
      (∀ s, F.sPrev = some s → dist S.qB s ≠ 1) ∧
      (∀ r, F.rCur = some r → dist S.qB r ≠ 1) ∧
      (∀ t, F.tPrev = some t → dist S.qB t ≠ 1))
    (hqB_sM_adj : st_M_is_3 = false → ∀ sm, S.sM = some sm → dist S.qB sm = 1)
    (hqB_ext_sM : st_M_is_3 = false → (unitNbs M.X S.qB ∩ insOpt S.sM F.charged).card ≤ 2)
    (hrNext_drop : ∀ u, F.rNext = some u → ∀ x ∈ F.proc, ¬ runIsActive F x → dist x u ≠ 1)
    (hact_cov : ∀ x, (runIsActive F x ∨ x = S.pB ∨ x = S.qB) →
      unitNbs M.X x ⊆
        insert (C.poly.v (deg3Idx C rM1)) (insert S.qB (insert S.pB S.nextFrontier.charged)) ∪
          unitNbs M.X (C.poly.v (deg3Idx C rM1))) :
    ∃ FM : M1InFrontier M,
      FM.proc = insert S.qB (insert (C.poly.v (deg3Idx C rM1)) S.nextFrontier.proc) ∧
      FM.charged = insert S.pB S.nextFrontier.charged ∧
      FM.pCur = C.poly.v (deg3Idx C rM1) ∧
      FM.qSel = S.qB ∧
      M1InCov C FM (deg3Idx C rM1) ∧
      SoundPoolM1In FM
        (poolExtractRunToM1In M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 P) := by
  classical
  have hprev_E : C.poly.prev (deg3Idx C rM1) = C.poly.next i := by
    rw [hrM1_idx, C.poly.prev_next]
  have hd_pBpE : dist (C.poly.v (C.poly.next i)) (C.poly.v (deg3Idx C rM1)) = 1 := by
    have := C.edge_dist_one (C.poly.next i); rwa [← hrM1_idx] at this
  have hqB_dist_pE : dist S.qB (C.poly.v (deg3Idx C rM1)) = 1 := by
    rw [hqB_eq, dist_comm]; exact (qInt_dists hd_pBpE).2
  let FM : M1InFrontier M :=
    { proc := insert S.qB (insert (C.poly.v (deg3Idx C rM1)) S.nextFrontier.proc)
      hproc_sub := Finset.insert_subset S.hqB_X
        (Finset.insert_subset (C.mem_X (deg3Idx C rM1)) S.nextFrontier.hproc_sub)
      charged := insert S.pB S.nextFrontier.charged
      hcharged_sub := Finset.insert_subset S.hpB_X S.nextFrontier.hcharged_sub
      pCur := C.poly.v (deg3Idx C rM1)
      qSel := S.qB
      hp_mem := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      hq_mem := Finset.mem_insert_self _ _
      hp_not_ch := by
        rw [Finset.mem_insert]; push Not
        exact ⟨fun h => hpE_not_proc (h ▸ S.nextFrontier.hp_mem), hpE_not_ch⟩
      hq_not_ch := by
        rw [Finset.mem_insert]; push Not
        exact ⟨fun h => S.hqB_fresh.1 (h.symm ▸ S.nextFrontier.hp_mem), S.hqB_fresh.2⟩
      hqp_ne := hpE_ne_qB.symm }
  have hPM : SoundPoolM1In FM
      (poolExtractRunToM1In M_ge_2 has_R_Mm1 has_R_M has_L_M t_Mm1_ex st_M_is_3 P) :=
    soundPool_paretoMap (leB := DP13.leBool)
      (fun _ _ hle hs => SoundM1In.mono_leBool hle hs)
      (fun d hd => SoundM1In.extractRunToM1In S (C.poly.v (deg3Idx C rM1)) (C.mem_X (deg3Idx C rM1))
        hpE_not_proc hpE_not_ch hpE_ne_qB hpE_only_pB hpE_ext hqB_only_qM hqB_dist_pE
        hqB_no_closed hqB_sM_adj hqB_ext_sM hd) hP
  have hch_old : ∀ w, w ∈ insert F.pPrev (insert F.qPrev
      (insOpt F.tPrev (insOpt F.sPrev (insOpt F.rCur F.charged)))) → w ∈ FM.charged := by
    intro w hw
    refine Finset.mem_insert_of_mem ?_
    change w ∈ extractPbCharged F S.sM false
    unfold extractPbCharged
    simp only [Finset.mem_insert, mem_insOpt_iff, Bool.not_false, ↓reduceIte] at hw ⊢
    rcases hw with rfl | rfl | ht | hs | hr | hc
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl ht))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hs)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hc)))))
  have hchg : ∀ w, w ∈ FM.charged →
      w ∈ insert FM.pCur (insert FM.qSel FM.charged) ∪ unitNbs M.X FM.pCur :=
    fun w hw => Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))
  refine ⟨FM, rfl, rfl, rfl, rfl, ⟨rfl, ?_, ⟨?_, ?_⟩, ?_⟩, hPM⟩
  · rw [hprev_E, ← hpB_eq]; exact Finset.mem_insert_self _ _
  · rw [hprev_E]; exact htri_end
  · rw [hprev_E]; exact hqB_eq
  · intro x hx hne v hv
    have hx1 : x = S.qB ∨ x = S.pB ∨ x ∈ F.proc := by
      have hm : x ∈ insert S.qB (insert (C.poly.v (deg3Idx C rM1)) (insert S.pB F.proc)) := hx
      simp only [Finset.mem_insert] at hm
      rcases hm with h | h | h
      · exact Or.inl h
      · exact absurd h hne
      · exact Or.inr h
    rcases hx1 with rfl | rfl | hx_old
    · exact hact_cov S.qB (Or.inr (Or.inr rfl)) hv
    · exact hact_cov S.pB (Or.inr (Or.inl rfl)) hv
    · by_cases hact : runIsActive F x
      · exact hact_cov x (Or.inl hact) hv
      · rcases Finset.mem_union.mp (hcov.hcov_inner x hx_old hact hv) with hc | hd
        · exact hchg v (hch_old v (by simp [mem_insOpt_iff, hc]))
        · rcases (mem_runDeferred_iff F v).mp hd with rfl | rfl | ht | hs | hr | hrn
          · exact hchg _ (hch_old _ (by simp [mem_insOpt_iff]))
          · exact hchg _ (hch_old _ (by simp [mem_insOpt_iff]))
          · exact hchg _ (hch_old _ (by simp [mem_insOpt_iff, ht]))
          · exact hchg _ (hch_old _ (by simp [mem_insOpt_iff, hs]))
          · exact hchg _ (hch_old _ (by simp [mem_insOpt_iff, hr]))
          · exact absurd (Finset.mem_filter.mp hv).2 (hrNext_drop v hrn x hx_old hact)

/-- **Arbitrary-Length Fixed-Point Exit into `Open6Cov` (`runFix_refute_open6`):**
the `open6` counterpart of `OuterStripRun.runFix_refute_frontier`. For EVERY run length `L`, a
verified fixed-point control trajectory (`checkFixEdge`) and a verified exit domination into
`P_exit : List DP6` give an `Open6Frontier` at `shiftVert C i0 L` with `Open6Cov` and `SoundPool6`
(`outer_runFix_cov` composed with `outer_extractRunToOpen6_cov`). -/
theorem runFix_refute_open6 {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (i0 : Fin C.poly.verts.length)
    (poolAt : Nat → List DP10) (L : Nat)
    (F : Nat → RunFrontier M) (ctrl : Nat → Nat) (p : Nat → RunColParams)
    (P_exit : List DP6)
    {L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex : Bool}
    (hcov0 : RunFrontierCov C (F 0) (shiftVert C i0 0))
    (hP0 : SoundPool10 (F 0) (poolAt (ctrl 0)))
    (hstep : ∀ t < L,
      ∃ S : RunColStep (F t) (p t).stKm1Is3 (p t).tKm2Ex (p t).tEx (p t).uS (p t).uR
        (p t).sKm2Op (p t).sKm1Op (p t).rKm1Op (p t).rKOp (p t).closeTNow (p t).te (p t).qExtK,
        S.nextFrontier = F (t + 1) ∧
        (RunFrontierCov C (F t) (shiftVert C i0 t) →
          RunFrontierCov C (F (t + 1)) (shiftVert C i0 (t + 1))))
    (hchk : ∀ t < L, checkFixEdge poolAt (ctrl t) (ctrl (t + 1)) (p t) = true)
    (hexit_chk : (poolAt (ctrl L)).all (fun d =>
      P_exit.any (fun w =>
        DP6.leBool w (extractRunToOpen6 L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex d))) = true)
    (sM : Option Plane)
    (hs_eq : (F L).sPrev.isSome = (L4_ge_2 && has_R_km2 && !t_km2_ex))
    (hr_eq : (F L).rCur.isSome = (has_L_km1 && !t_km2_ex))
    (ht_eq : (F L).tPrev.isSome = t_km2_ex)
    (hsM_eq : sM.isSome = has_R_km1)
    (hsM_spec : ∀ u, sM = some u →
      u ∈ M.X ∧ u ∉ (F L).proc ∧
      (∀ x ∈ (F L).proc, dist x u = 1 →
        x = (F L).qPrev ∨ (F L).tPrev = some x ∨ u ∈ (F L).charged))
    (hrNext_drop : ∀ u, (F L).rNext = some u →
      ∀ x ∈ (F L).proc, ¬ runIsActive (F L) x → dist x u ≠ 1)
    (htPrev_cov : ∀ t, (F L).tPrev = some t →
      unitNbs M.X t ⊆ insert (F L).pPrev (insert (F L).qPrev
        (insOpt sM (insOpt (F L).tPrev (insOpt (F L).sPrev (insOpt (F L).rCur (F L).charged)))))) :
    ∃ F_open : Open6Frontier M false,
      F_open.proc = (F L).proc ∧ F_open.pM = (F L).pPrev ∧
      F_open.qM = some (F L).qPrev ∧ F_open.sM = sM ∧
      Open6Cov C F_open (shiftVert C i0 L) ∧ SoundPool6 F_open P_exit := by
  obtain ⟨hcovL, d, hd_mem, hd_snd⟩ :=
    outer_runFix_cov C i0 poolAt L F ctrl p hcov0 hP0 hstep hchk
  obtain ⟨F', h1, h2, h3, h4, hcov', hP'⟩ :=
    outer_extractRunToOpen6_cov C (P := [d]) (L4_ge_2 := L4_ge_2) (has_R_km2 := has_R_km2)
      (has_R_km1 := has_R_km1) (has_L_km1 := has_L_km1) (t_km2_ex := t_km2_ex)
      hcovL ⟨d, List.mem_singleton_self d, hd_snd⟩ sM hs_eq hr_eq ht_eq hsM_eq hsM_spec
      hrNext_drop htPrev_cov
  have hd' : SoundDP6 F' (extractRunToOpen6 L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex d) := by
    obtain ⟨y, hy, hys⟩ := hP'
    rw [poolExtractRunToOpen6, paretoMap_singleton, List.mem_singleton] at hy
    exact hy ▸ hys
  obtain ⟨w, hw_mem, hle⟩ := List.any_eq_true.mp (List.all_eq_true.mp hexit_chk d hd_mem)
  exact ⟨F', h1, h2, h3, h4, hcov', w, hw_mem, SoundDP6.mono_leBool hle hd'⟩

/-! ## Section 3: `em`-Threaded Executor Obligation `RuleExecSound2` & Rule Refutation -/

/-- **`em`-Threaded Per-Window Executor Obligation (`RuleExecSound2`):** under `WindowChordFree`,
every `edgeOK`-certified interval step `t → t + 1` advances
`(JuncCov, SoundJuncPool, WinInv2 … em_in t)` to `(JuncCov, SoundJuncPool, WinInv2 … em_out (t + 1))`.
Compared with `MainBridge.RuleExecSound` the step additionally knows `is_first = (t == 0)` and
`t = 0 → em_in = 0`, exactly as supplied by `checkRulePathDirect`. -/
def RuleExecSound2 {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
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
    WinInv2 C nodeGeom r0 rule em_in t F →
    ∃ F' : JuncFrontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) (poolGet pid_out).2 F' ∧
      SoundJuncPool F' (poolGet pid_out).1 ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) F'

/-- **Rule-Occurrence Refutation on `WinInv2` (`ruleOccurrence_refuted2`):**
the `WinInv2` / `RuleExecSound2` counterpart of `MainBridge.ruleOccurrence_refuted`. Entry is
`winInv2_init`, closure is `winInv2_close`, and the path walk threads
`emAt t = if t = 0 then 0 else rule.ems[t - 1]` through `WinInv2`. -/
theorem ruleOccurrence_refuted2 {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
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
    (hexec : RuleExecSound2 C nodeGeom I emSeq poolGet edgeOK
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
  have hinit' := winInv2_init hg hcf hnodeT0 hla_deg
  have hstep' := hexec hcf
  have hclose' : ∀ (Fk : JuncFrontier M) (P_end : JuncPool) (tL_end : Bool) (em : Nat),
      closeJuncPoolNonNeg P_end tL_end rule.ra = true →
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C)
        (Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd)
        rule.nodes.length)) tL_end Fk →
      SoundJuncPool Fk P_end →
      WinInv2 C nodeGeom (Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd)
        rule em rule.nodes.length Fk → False :=
    fun _ _ _ _ hcl hcov hP hinv => winInv2_close hg hcf hra_deg hcl hcov hP hinv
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
          WinInv2 C nodeGeom r0 ⟨la, n0 :: nrest, rems, ra⟩ (emAt t) t F := by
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

/-- **CONDITIONAL Master Closure on `WinInv2` (`lower_19_72_of_certBundle_of_ruleGeomExec2`):**
`MainBridge.lower_19_72_of_certBundle_of_ruleGeomExec` with the executor obligation stated on the
strengthened invariant (`RuleExecSound2`). The geometric hypothesis `hgeom` is still NOT discharged
in this repository. -/
theorem lower_19_72_of_certBundle_of_ruleGeomExec2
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
            RuleExecSound2 C nodeGeom A.I A.emSeq poolGet edgeOK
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
  exact ruleOccurrence_refuted2 C nodeGeom A.I A.emSeq rightAnc leftAnc nodeT0 poolGet edgeOK
    hocc (ruleCerts rid) (rulePids rid) hchord hpath hnodeT0 hg hla_deg hra_deg hexec

end Erdos1066.Lower19_72.OuterDispatch
