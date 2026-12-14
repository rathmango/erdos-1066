module

public import Erdos1066.Lower19_72_OuterV10Exact
public import Erdos1066.Lower19_72_OuterV10Traj
public import Erdos1066.Lower19_72_OuterMntiPack

@[expose] public section

/-!
# Corner geometry, reserved extraction, and charged-count bridges

This module discharges the incoming-M1 final-vertex separation and non-triangular
end-junction third-neighbor separation used by the plain defect executors. It
also proves the degree-six m5i hexagon flanks, the exact degree-based external
count, and processed-neighbor separation for the existing monotone m5i shape.
The four m5i junction executors below therefore have no `hu5_far` premise.

Reserved Open6 extraction preserves complement coverage and ownership for
arbitrary merged frontiers. The mnti count lemmas use the actual degree-five
budgets and the reserved-neighbor correction, including the minimum in the
forbid-33 branch; the only-33 flag bounds are geometric consequences.

Single-column entry and immediate right extraction support the short clean sides.
The exact corner kernels, reserved extraction, and endpoint extraction retain
arbitrary sound clean-run pools. A5 entry from M1 pays its external-neighbor
budget in the transition itself, with complement charging before that transition.

Scope: the four existing complete m5i interval executors use conservative
corner pools. The generalized hexagon theorem includes one clean vertex on
either side, but the exact corner kernels are not yet composed into complete
merged-run m5i/mnti executors. A5 entries from standard and M1 frontiers now
produce the full merged-run invariant with actual reserved flanks; the shortest
A5/M1 interval closes directly into WinInv2. A5 and Ant, from standard or M1
entry, compose with an abstract certified clean-run transformation to a standard
WinInv2 exit. The shortest endpoint patterns close by exact plain pools.
The mnti sector and separation results include zero and one clean vertices;
R0 completion derives its step record and closure, retaining explicit frontier
freshness. Its prepaid-marker realization proves the additional `preSet`
condition with the unchanged pool and removes the empty charged-neighbor
premise at the outgoing endpoint, including terminal windows.
The endpoint-defect suffix bridge closes both triangular and non-triangular
exits into WinInv2 with the exact extraction and final-step pool. Future prepaid
markers are trimmed using window separation, without changing that pool.
No identification with all complete v9 family pools is asserted here.
-/

namespace Erdos1066.Lower19_72.OuterV10Corners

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
open Erdos1066.Lower19_72.OuterCleanRun
open Erdos1066.Lower19_72.OuterCleanV10
open Erdos1066.Lower19_72.OuterMidCorner
open Erdos1066.Lower19_72.OuterS3Bridge
open Erdos1066.Lower19_72.OuterS3Exec
open Erdos1066.Lower19_72.OuterCertFast
open Erdos1066.Lower19_72.OuterWindowRefute
open Erdos1066.Lower19_72.OuterCornerBridge

open Erdos1066.Lower19_72.OuterMntiExec
open Erdos1066.Lower19_72.OuterGeomDischarge
open Erdos1066.Lower19_72.OuterMergedT
open Erdos1066.Lower19_72.OuterMergedTExec
open Erdos1066.Lower19_72.OuterV10Exact
open Erdos1066.Lower19_72.OuterLawA
open Erdos1066.Lower19_72.OuterMntiM1Geom
open Erdos1066.Lower19_72.OuterMntiPack
open Erdos1066.Lower19_72.OuterTurnBridge
open Erdos1066.Lower19_72.OuterPentagonCredits
open Erdos1066.Lower19_72.OuterClassifyFine
open Erdos1066.Lower19_72.OuterNodeSpec
open Erdos1066.Lower19_72.OuterV6Classes

private lemma leftEndpoint_p1_eq {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {i₀ : Fin C.poly.verts.length} {aLo aHi : Nat} {b : GeomBlockSpec} {x : Plane}
    (hx : LeftEndpoint C i₀ aLo aHi b .p1 x) :
    x = C.poly.v (shiftVert C i₀ (aHi - 1)) := by
  cases hx; rfl

private lemma leftEndpoint_q0_eq {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {i₀ : Fin C.poly.verts.length} {aLo aHi : Nat} {b : GeomBlockSpec} {x : Plane}
    (hx : LeftEndpoint C i₀ aLo aHi b .q0 x) :
    x = qInt (C.poly.v (shiftVert C i₀ (aHi - 1))) (C.poly.v (shiftVert C i₀ aHi)) ∧
    (b.tL = true ∨ b.isAnc = true) := by
  cases hx with | q0 _ htr => exact ⟨rfl, htr⟩


/-- The left apex `qLeft` of an `M1`-out junction frontier (a `.q0` `LeftEndpoint` of block
`b - 2`) is separated from EVERY non-`q0` right endpoint of the current and all later blocks. -/
private lemma mx_qLeft_sep_right {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t ≤ rule.nodes.length) (ht_pos : 0 < t)
    (hl1 : intLen C (cycShift (numIntervals_pos C) r0 (t - 1)) = 1)
    (hnt : ¬ isTriEdge M.X C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t - 1))))
    {q : Plane} (hb2 : 1 < blockOf rule.la t)
    (hbl2 : blockOf rule.la t - 2 < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length)
    (hxL : LeftEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t - 2))
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t - 1))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t - 2]'hbl2) .q0 q)
    {j : Nat} (hj : j < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length)
    (hbj : blockOf rule.la t ≤ j) {kR : EndKind} (hkR : kR ≠ .q0) {y : Plane}
    (hy : RightEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length j)
      (winOffExt C r0 rule.la rule.nodes.length (j + 1))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[j]'hj) kR y) :
    1 < dist q y ∧ dist q y ≠ 1 ∧ q ≠ y := by
  let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
  let i₀ := winBaseIdx C r0 rule.la
  let off := winOffExt C r0 rule.la rule.nodes.length
  let b := blockOf rule.la t
  let r := cycShift (numIntervals_pos C) r0 t
  let iCur := deg3Idx C r
  have hbj' : b ≤ j := hbj
  have hb2' : 1 < b := hb2
  have hj' : j < blocks.length := hj
  have hsh_b : shiftVert C i₀ (off b) = iCur := shiftVert_winOffExt_blockOf C r0 ht
  have hlt2 : b - 2 < b := by omega
  have hxL_idx : LeftEndpoint C i₀ (off (b - 2)) (off (b - 2 + 1)) (blocks[b - 2]'hbl2) .q0 q := by
    rwa [show b - 2 + 1 = b - 1 by omega]
  obtain ⟨i', hi', kL', _, hib', hxL', hmax'⟩ := leftEndpoint_max_rep hg hlt2 (by omega) hxL_idx
  have hi'_ne : i' ≠ b - 1 := by
    intro heq
    have hbm1_lt : b - 1 < blocks.length := by omega
    have hbm1_eq : blockOf rule.la (t - 1) = b - 1 := by
      by_cases h1 : rule.la = 1 <;> simp [b, blockOf, h1]; omega
    have hstep1 : off b = off (b - 1) + 1 := by
      have h1 := winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length)
        (t := t - 1) (by omega)
      rwa [hbm1_eq, show b - 1 + 1 = b by omega, hl1] at h1
    have hxL'' : LeftEndpoint C i₀ (off (b - 1)) (off b) (blocks[b - 1]'hbm1_lt) kL' q := by
      subst heq; rwa [show b - 1 + 1 = b by omega] at hxL'
    cases hk' : kL' with
    | p1 =>
      rw [hk'] at hxL''
      have heq1 := leftEndpoint_p1_eq hxL''
      obtain ⟨heq2, _⟩ := leftEndpoint_q0_eq hxL
      have hpos2 : off (b - 2) + 1 ≤ off (b - 1) := by
        have := ruleWindowGeom_block_len_pos hg hbl2; rwa [show b - 2 + 1 = b - 1 by omega] at this
      have hd1 := (qInt_dists (C.edge_dist_one (shiftVert C i₀ (off (b - 1) - 1)))).2
      rw [shiftVert_next, show off (b - 1) - 1 + 1 = off (b - 1) by omega, ← heq2] at hd1
      rw [show off b - 1 = off (b - 1) by omega] at heq1
      rw [heq1, dist_self] at hd1; norm_num at hd1
    | q0 =>
      rw [hk'] at hxL''
      obtain ⟨_, htr⟩ := leftEndpoint_q0_eq hxL''
      have htr_in := ruleWindowGeom_tri_of_tL hg hbm1_lt htr
      dsimp only at htr_in
      rw [show b - 1 + 1 = b by omega, hsh_b] at htr_in
      have hprev_eq : C.poly.prev iCur = deg3Idx C (cycShift (numIntervals_pos C) r0 (t - 1)) := by
        dsimp only [iCur, r]
        have h1 := intLen_eq_one_next_eq C (cycShift (numIntervals_pos C) r0 (t - 1)) hl1
        rw [cycShift_add, show t - 1 + 1 = t by omega] at h1; rw [← h1, C.poly.prev_next]
      rw [hprev_eq] at htr_in; exact hnt htr_in
    | deep =>
      rw [hk'] at hxL''
      cases hxL'' with
      | pDeep _ h1 h2 _ _ => omega
      | qDeep _ h1 h2 _ _ _ => omega
      | tApex _ _ h1 h2 _ _ _ _ _ => omega
      | intNbTri _ _ _ _ h1 h2 _ _ _ _ _ _ _ _ _ => omega
      | intNbMidNt _ _ _ _ _ h1 h2 _ _ _ _ _ _ _ _ _ _ _ _ => omega
  have hnm : NonModeledPair blocks i' j kL' kR := by
    unfold NonModeledPair
    have hne_adj : j ≠ i' + 1 := by omega
    simp only [hne_adj, ↓reduceIte]
    split_ifs with h3
    · intro h; exact hkR h.2
    · exact ⟨fun hq => hmax' (by omega) hq, fun hq => absurd hq hkR⟩
  exact hcf (by omega) hj hxL' hy hnm


/-- The left apex of an incoming `M1` is separated from the final boundary
vertex of every subsequent non-`M1` interval of length at least two. -/
theorem m1_qLeft_junc_sep {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hD : 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    {Fm : M1OutFrontier M} {em_in : Nat}
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.m1 Fm))
    {q : Plane} (hq : Fm.qLeft = some q) :
    1 < dist (C.poly.v (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)))) q := by
  have hm := hinv.hinv.hm1 Fm rfl
  obtain ⟨hb2, hbl2, hxL⟩ := hm.2.2.2.2.1 q hq
  have h := (mx_qLeft_sep_right hg hcf ht.le hm.1 hm.2.1 hm.2.2.1
    hb2 hbl2 hxL (blockOf_lt_length nodeGeom (rule := rule) ht) le_rfl
    (by decide : EndKind.deep ≠ .q0) (interval_p_rightDeep hg ht hnm1 hD le_rfl)).1
  rw [intVert_last, cycNext_eq_cycShift_one, cycShift_add, dist_comm] at h
  exact h

/-- Normalizing a future endpoint removes the non-modeled-pair side condition
for a deep left endpoint of an interval whose final edge is not triangular. -/
theorem juncThirdSep_of_lastNt {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (htL : (nodeGeom (rule.nodes[t]'ht)).tL = false) :
    JuncThirdSep C nodeGeom r0 rule t := by
  intro d hd v hvfut hdD _ _ k hk
  obtain ⟨hvX, j, hj, kR, hjb, hR⟩ := (mem_futureSelSet_iff C _ _ _ _).mp hvfut
  have hsucc : blockOf rule.la (t + 1) = blockOf rule.la t + 1 := by
    unfold blockOf; split_ifs <;> omega
  rw [hsucc] at hjb
  by_cases hk3 : k + 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t)
  · obtain ⟨j', hj', kR', hjb', _, hR', hmin⟩ := rightEndpoint_min_rep hg hjb hj hR
    let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
    let b := blockOf rule.la t
    have hb : b < blocks.length := blockOf_lt_length nodeGeom (rule := rule) ht
    have hget : blocks.getD b defaultBlockSpec = nodeGeom (rule.nodes[t]'ht) := by
      rw [list_getD_eq_getElem' blocks b defaultBlockSpec hb]
      exact ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht
    have hnmod : NonModeledPair blocks b j' .deep kR' := by
      by_cases hadj : j' = b + 1
      · have hgetR : blocks.getD j' defaultBlockSpec = blocks[j']'hj' :=
          list_getD_eq_getElem' ..
        cases hmR : (blocks[j']'hj').isM1 with
        | false =>
          subst j'
          exact nonModeledPair_deep_succ blocks b kR'
            (by rw [hget]; exact hnm1) (by rw [hgetR]; exact hmR)
            (by rw [hget]; exact (hg.hmatch t ht).1) (by rw [hget]; exact htL)
        | true =>
          have hkR' := rightEndpoint_of_m1_eq_p1 hg hj' hmR hR'
          unfold NonModeledPair
          simp only [hadj, ↓reduceIte]
          rw [← hadj, hget, hgetR]
          simp [hnm1, hmR, hkR']
      · unfold NonModeledPair
        simp only [hadj, ↓reduceIte]
        split_ifs
        · simp
        · exact ⟨by simp, fun hq => hmin (by dsimp [b] at *; omega) hq⟩
    exact (hcf (i := b) (j := j') (by dsimp [b] at *; omega) hj'
      (interval_p_leftDeep hg ht hnm1 (j := k + 1) hk3) hR' hnmod).2.1
  · have hkd : k + 1 = d := by omega
    have hjunc : intVert C (cycShift (numIntervals_pos C) r0 t) (d + 1) =
        deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)) := by
      rw [hd, intVert_last, cycNext_eq_cycShift_one, cycShift_add]
    have hv : v ∈ unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (d + 1)) := by
      refine Finset.mem_filter.mpr ⟨hvX, ?_⟩
      change dist (C.poly.v (intVert C _ (d + 1))) v = 1
      rw [hjunc]; exact hdD
    intro hdv
    rw [hkd] at hdv
    have hnt := (hg.hmatch t ht).2.2.2.2.2.2.2.2 htL hnm1
    rw [← intVert_last C (cycShift (numIntervals_pos C) r0 t), ← hd,
      prev_intVert_succ] at hnt
    exact hnt (juncThird_adj_last_tri C _ hv hdv)


/-- Plain-pool executor with the window separation obligations discharged. -/
theorem plainShape_std_exec_geom {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {Fs : Frontier M} {P : List DP13} {tL_in : Bool} {em_in em_out : Nat}
    (hem : em_in ≠ 1 ∨ t = 0) (hem2 : em_out ≠ 2)
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in (.std Fs))
    (hP : SoundPool13 Fs P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.std Fs))
    {es : List Bool} {degs : List ℕ}
    (hsh : PlainShape C (cycShift (numIntervals_pos C) r0 t) es degs) (hD : 2 ≤ es.length) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)))
        (flagFn es (es.length - 1)) (.std F') ∧
      SoundJuncPool (.std F')
        (.std (poolPlainShape es degs tL_in
          (poolPrepNonM1 tL_in (flagFn es 0) (t == 0) em_in P))) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') := by
  exact OuterS3Exec.plainShape_std_exec hg hcf ht hnm1 hem hem2 hcov hP hinv hsh hD
    (juncThirdSep_of_lastNt hg hcf ht hnm1)

/-- Plain-pool executor with the window separation obligations discharged. -/
theorem plainShape_m1_all_exec_geom {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {Fm : M1OutFrontier M} {P : List DP14} {em_in em_out : Nat} (hem2 : em_out ≠ 2)
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.m1 Fm))
    {es : List Bool} {degs : List ℕ}
    (hsh : PlainShape C (cycShift (numIntervals_pos C) r0 t) es degs) (hD : 2 ≤ es.length) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)))
        (flagFn es (es.length - 1)) (.std F') ∧
      SoundJuncPool (.std F')
        (.std (poolPlainShapeM1 (nodeGeom (rule.nodes[t]'ht)).t0 es degs P)) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') := by
  exact OuterMntiExec.plainShape_m1_all_exec hg hcf ht hnm1 hem2 hcov hP hinv hsh hD
    (juncThirdSep_of_lastNt hg hcf ht hnm1)
    (fun _ _ _ hq _ => ne_of_gt (m1_qLeft_junc_sep hg hcf ht hnm1
      (by rw [hsh.hlen]; exact hD) hinv hq))

/-- Plain-pool executor with the window separation obligations discharged. -/
theorem defectKind_std_exec_geom {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {Fs : Frontier M} {P : List DP13} {tL_in : Bool} {em_in em_out : Nat}
    (hem : em_in ≠ 1 ∨ t = 0) (hem2 : em_out ≠ 2)
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in (.std Fs))
    (hP : SoundPool13 Fs P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.std Fs))
    (K : DefectKind) (n : ℕ)
    (hsh : PlainShape C (cycShift (numIntervals_pos C) r0 t) (K.flags n) (K.degs n)) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)))
        (flagFn (K.flags n) ((K.flags n).length - 1)) (.std F') ∧
      SoundJuncPool (.std F')
        (.std (poolPlainShape (K.flags n) (K.degs n) tL_in
          (poolPrepNonM1 tL_in (flagFn (K.flags n) 0) (t == 0) em_in P))) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') := by
  exact plainShape_std_exec_geom hg hcf ht hnm1 hem hem2 hcov hP hinv hsh
    (by rw [DefectKind.flags_length]; omega)

/-- Plain-pool executor with the window separation obligations discharged. -/
theorem defectKind_m1_all_exec_geom {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {Fm : M1OutFrontier M} {P : List DP14} {em_in em_out : Nat} (hem2 : em_out ≠ 2)
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.m1 Fm))
    (K : DefectKind) (n : ℕ)
    (hsh : PlainShape C (cycShift (numIntervals_pos C) r0 t) (K.flags n) (K.degs n)) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)))
        (flagFn (K.flags n) ((K.flags n).length - 1)) (.std F') ∧
      SoundJuncPool (.std F')
        (.std (poolPlainShapeM1 (nodeGeom (rule.nodes[t]'ht)).t0 (K.flags n) (K.degs n) P)) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') := by
  exact plainShape_m1_all_exec_geom hg hcf ht hnm1 hem2 hcov hP hinv hsh
    (by rw [DefectKind.flags_length]; omega)

/-- Degree six forces two distinct upper neighbors at an interior
fifth-neighbor corner. This includes membership in the exact `v10Upper` sets. -/
theorem m5i_u5_deg6_flanks {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {k : ℕ} {u5 : Plane} {adj_L adj_R : Bool}
    (hT : intTEff C r ≤ 5 * Real.pi / 6)
    (hs : M5iCornerShape C r k u5 adj_L adj_R)
    (hdeg6 : (unitNbs M.X u5).card = 6) :
    dist u5 (ivQ C r (k + 2)) = 1 ∧ dist u5 (ivQ C r (k + 3)) = 1 ∧
    ∃ sL rR wTop : Plane,
      sL ∈ v10Upper C r (k + 2) ∧ rR ∈ v10Upper C r (k + 3) ∧
      sL ≠ rR ∧ dist u5 sL = 1 ∧ dist u5 rR = 1 ∧
      unitNbs M.X u5 = {ivP C r (k + 3), ivQ C r (k + 2),
        ivQ C r (k + 3), sL, rR, wTop} := by
  classical
  have hD := hs.hkD
  have hx := m5i_deg_u5_six_hex_forcing (C := C) (r := r) (c := k + 3) (u5 := u5)
    (by omega) (by omega) hT
    (by simpa using hs.htri (k + 2) (by omega)) (hs.htri (k + 3) (by omega))
    (by simpa using hs.hu5_nbs)
    (by simpa using (And.intro hs.hu5_ne.1
      ⟨hs.hu5_ne.2.2.1, hs.hu5_ne.2.2.2.1, hs.hu5_ne.2.2.2.2⟩)) hdeg6
  simp only [show k + 3 - 1 = k + 2 by omega] at hx
  obtain ⟨ha, _, sL, rR, wTop, hdist, hsL, hrR, _, hnbs, hsLa, hrRa, _⟩ := hx
  have hsN : sL ∈ unitNbs M.X u5 := by rw [hnbs]; simp
  have hrN : rR ∈ unitNbs M.X u5 := by rw [hnbs]; simp
  obtain ⟨hsX, hsu⟩ := Finset.mem_filter.mp hsN
  obtain ⟨hrX, hru⟩ := Finset.mem_filter.mp hrN
  refine ⟨ha.1, ha.2, sL, rR, wTop, ?_, ?_, hdist.1, hsu, hru, hnbs⟩
  · rw [v10Upper_eq (by omega)]
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hsX, by rwa [dist_comm]⟩, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, hsL.1, ?_, hsL.2.2⟩
    · intro he; rw [he] at hsu; exact (ne_of_gt (m5i_hu5_not_pL hT hs)) hsu
    · intro he; rw [he] at hsu
      exact (ne_of_gt (m5i_hu5_qL hT hs (j := k + 2 - 1) (by omega))) hsu
  · rw [v10Upper_eq (by omega)]
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hrX, by rwa [dist_comm]⟩, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨hrR.1, ?_, ?_, ?_⟩
    · intro he; rw [he] at hru; exact (ne_of_gt (m5i_hu5_not_pR hT hs)) hru
    · simpa using hrR.2.1
    · intro he; rw [he] at hru
      exact (ne_of_gt (m5i_hu5_qR hT hs (by omega) (by omega))) hru

/-- After reserving the two forced flanks, a degree-six fifth neighbor has at
most one neighbor outside the five explicitly accounted-for vertices. -/
theorem m5i_ext_u5_bound {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {k : ℕ} {u5 : Plane} {adj_L adj_R : Bool}
    (hT : intTEff C r ≤ 5 * Real.pi / 6)
    (hs : M5iCornerShape C r k u5 adj_L adj_R)
    (hdeg6 : (unitNbs M.X u5).card = 6) :
    ∃ sL rR : Plane,
      sL ∈ v10Upper C r (k + 2) ∧ rR ∈ v10Upper C r (k + 3) ∧
      sL ≠ rR ∧ dist u5 sL = 1 ∧ dist u5 rR = 1 ∧
      (unitNbs M.X u5 \ {ivP C r (k + 3), ivQ C r (k + 2),
        ivQ C r (k + 3), sL, rR}).card ≤ 1 := by
  classical
  obtain ⟨_, _, sL, rR, wTop, hsL, hrR, hne, hsU, hrU, hnbs⟩ :=
    m5i_u5_deg6_flanks hT hs hdeg6
  refine ⟨sL, rR, hsL, hrR, hne, hsU, hrU, ?_⟩
  calc
    _ ≤ ({wTop} : Finset Plane).card := Finset.card_le_card (by
      intro x hx
      rw [hnbs] at hx
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      tauto)
    _ = 1 := Finset.card_singleton _

private lemma card_sdiff_sub {α : Type*} [DecidableEq α] (A B : Finset α) :
    (A \ B).card = A.card - (A ∩ B).card := by
  have h := Finset.card_sdiff_add_card_inter A B
  omega

/-- Exact actual-degree subtraction for distinct named corner neighbors. -/
theorem m5i_ext_u5_actual_degree {X : Finset Plane}
    {u pC qL qR : Plane} {K : Finset Plane}
    (adjL adjR sAdj rAdj : Bool)
    (hpC : pC ∈ unitNbs X u)
    (hK_pC : pC ∈ K)
    (hK_qL : adjL = true → qL ∈ unitNbs X u ∧ qL ∈ K)
    (hK_qR : adjR = true → qR ∈ unitNbs X u ∧ qR ∈ K)
    (hs : sAdj = true → ∃ s ∈ unitNbs X u ∩ K, s ≠ pC ∧ s ≠ qL ∧ s ≠ qR)
    (hr : rAdj = true → ∃ r ∈ unitNbs X u ∩ K, r ≠ pC ∧ r ≠ qL ∧ r ≠ qR ∧
      (∀ s, sAdj = true → s ∈ unitNbs X u ∩ K → s ≠ pC → s ≠ qL → s ≠ qR → r ≠ s → True))
    (h_sr_disj : sAdj = true → rAdj = true →
      ∃ s r, s ∈ unitNbs X u ∩ K ∧ r ∈ unitNbs X u ∩ K ∧
        s ≠ pC ∧ s ≠ qL ∧ s ≠ qR ∧ r ≠ pC ∧ r ≠ qL ∧ r ≠ qR ∧ s ≠ r)
    (hpqL : pC ≠ qL) (hpqR : pC ≠ qR) (hqLR : qL ≠ qR)
    :
    ((unitNbs X u) \ K).card ≤
      ((unitNbs X u).card - 1) -
        (if adjL then 1 else 0) - (if adjR then 1 else 0) -
        (if sAdj then 1 else 0) - (if rAdj then 1 else 0) := by
  classical
  -- Lower bound `|unitNbs X u ∩ K| ≥ 1 + b(adjL) + b(adjR) + b(sAdj) + b(rAdj)`:
  set I := unitNbs X u ∩ K
  have hpC_I : pC ∈ I := Finset.mem_inter.mpr ⟨hpC, hK_pC⟩
  -- Build an explicit subset `A ⊆ I` of cardinality `1 + b(adjL) + b(adjR)`:
  let A0 : Finset Plane := {pC}
  let A1 : Finset Plane := if adjL then insert qL A0 else A0
  let A2 : Finset Plane := if adjR then insert qR A1 else A1
  have hA2_sub : A2 ⊆ I := by
    intro x hx
    have hA1_sub : A1 ⊆ I := by
      intro y hy; dsimp only [A1] at hy
      split_ifs at hy with hL
      · rcases Finset.mem_insert.mp hy with rfl | hy0
        · exact Finset.mem_inter.mpr (hK_qL hL)
        · exact (Finset.mem_singleton.mp hy0) ▸ hpC_I
      · exact (Finset.mem_singleton.mp hy) ▸ hpC_I
    dsimp only [A2] at hx
    split_ifs at hx with hR
    · rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact Finset.mem_inter.mpr (hK_qR hR)
      · exact hA1_sub hx1
    · exact hA1_sub hx
  have hA2_mem : ∀ x ∈ A2, x = pC ∨ x = qL ∨ x = qR := by
    intro x hx; dsimp only [A2] at hx
    have hA1_m : ∀ y ∈ A1, y = pC ∨ y = qL := by
      intro y hy; dsimp only [A1] at hy
      split_ifs at hy with hL
      · rcases Finset.mem_insert.mp hy with rfl | hy0
        · exact Or.inr rfl
        · exact Or.inl (Finset.mem_singleton.mp hy0)
      · exact Or.inl (Finset.mem_singleton.mp hy)
    split_ifs at hx with hR
    · rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact Or.inr (Or.inr rfl)
      · rcases hA1_m x hx1 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
    · rcases hA1_m x hx with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  have hA2_card : A2.card = 1 + (if adjL then 1 else 0) + (if adjR then 1 else 0) := by
    dsimp only [A2, A1, A0]
    cases adjL <;> cases adjR <;> simp [hpqL.symm, hpqR.symm, hqLR.symm]
  have hI_card : 1 + (if adjL then 1 else 0) + (if adjR then 1 else 0) +
      (if sAdj then 1 else 0) + (if rAdj then 1 else 0) ≤ I.card := by
    cases hsB : sAdj <;> cases hrB : rAdj
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      rw [← hA2_card]; exact Finset.card_le_card hA2_sub
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      obtain ⟨r, hrI, hr1, hr2, hr3, _⟩ := hr hrB
      have hr_not : r ∉ A2 := fun h => by
        rcases hA2_mem r h with rfl | rfl | rfl <;> contradiction
      have hsub := Finset.insert_subset hrI hA2_sub
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hr_not, hA2_card] at hc
      omega
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      obtain ⟨s, hsI, hs1, hs2, hs3⟩ := hs hsB
      have hs_not : s ∉ A2 := fun h => by
        rcases hA2_mem s h with rfl | rfl | rfl <;> contradiction
      have hsub := Finset.insert_subset hsI hA2_sub
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hs_not, hA2_card] at hc
      omega
    · simp only [↓reduceIte]
      obtain ⟨s, r, hsI, hrI, hs1, hs2, hs3, hr1, hr2, hr3, hsr⟩ := h_sr_disj hsB hrB
      have hs_not : s ∉ A2 := fun h => by
        rcases hA2_mem s h with rfl | rfl | rfl <;> contradiction
      have hr_not : r ∉ insert s A2 := by
        rw [Finset.mem_insert]; push Not
        refine ⟨hsr.symm, fun h => ?_⟩
        rcases hA2_mem r h with rfl | rfl | rfl <;> contradiction
      have hsub := Finset.insert_subset hrI (Finset.insert_subset hsI hA2_sub)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hr_not, Finset.card_insert_of_notMem hs_not, hA2_card] at hc
      omega
  have hsdiff : ((unitNbs X u) \ K).card = (unitNbs X u).card - I.card := card_sdiff_sub (unitNbs X u) K
  rw [hsdiff]
  cases adjL <;> cases adjR <;> cases sAdj <;> cases rAdj <;>
    simp only [Bool.false_eq_true, ↓reduceIte] at hI_card ⊢ <;>
    omega

/-- The fifth neighbor is fresh for every clean run invariant before the
corner. The remaining processed-neighbor exclusion is a separate assertion. -/
theorem m5i_u5_not_processed {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {k : ℕ} {u5 : Plane} {adj_L adj_R : Bool}
    (hT : intTEff C r ≤ 5 * Real.pi / 6)
    (hs : M5iCornerShape C r k u5 adj_L adj_R)
    {Wx : Finset Plane} {F : RunFrontier M}
    (hinv : CleanV10Core C r (intLen C r) (k + 1) Wx F) : u5 ∉ F.proc := by
  classical
  have hD := hs.hkD
  have hu : dist (ivP C r (k + 3)) u5 = 1 := by
    have huN : u5 ∈ unitNbs M.X (ivP C r (k + 3)) := by rw [hs.hu5_nbs]; simp
    exact (Finset.mem_filter.mp huN).2
  have hp : u5 ≠ F.pPrev := by
    rw [hinv.hpPrev]
    intro he
    rw [he, dist_comm] at hu
    exact (interval_p_p_dist_gt_one C r (j₁ := k + 1) (j₂ := k + 3)
      (by omega) (by omega)).2.1 hu
  have hq : u5 ≠ F.qPrev := by
    rw [hinv.hqPrev]
    intro he
    have h := m5i_hu5_qL hT hs (j := k + 1) le_rfl
    rw [he, dist_self] at h
    linarith
  intro hproc
  exact hinv.sep_future hproc hp hq
    (ivP_mem_runFutureSet C r (j := k + 3) (by omega) (by omega)) (by rwa [dist_comm])

/-- Exact charged-count routing: the low branch supplies the reserved-bit
subtractions, while the high branch retains the actual only-33 witness and
strict geometric credit. The numerical budgets are supplied by the actual degree-five bound. -/
theorem mnti_charged_count_routes {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {m : ℕ} {wA wB : Plane} {SA SB : Finset Plane}
    (d : MntiCornerData C r m wA wB) (sa ra : Bool)
    (hpa : ivP C r (m + 1) ∉ SA) (hqa : ivQ C r m ∉ SA) (hwb : wB ∉ SA)
    (hpb : ivP C r (m + 2) ∉ SB) (hqb : ivQ C r (m + 2) ∉ SB) (hwa : wA ∉ SB)
    (hsa : sa = true → ∃ s ∈ mntiOutA C r m wA wB, s ∉ SA)
    (hra : ra = true → ∃ s ∈ mntiOutB C r m wA wB, s ∉ SB) :
    (¬ IsOnly33 C r m wA wB ∧
      ((unitNbs M.X wA ∩ SA).card ≤ 2 - (if sa then 1 else 0) ∨
       (unitNbs M.X wB ∩ SB).card ≤ 2 - (if ra then 1 else 0))) ∨
    (IsOnly33 C r m wA wB ∧
      ¬ (dist wA (ivQ C r m) = 1 ∧ dist wA wB = 1) ∧
      ¬ (dist wB (ivQ C r (m + 2)) = 1 ∧ dist wB wA = 1) ∧
      Real.pi / 3 + (259 : ℝ) * ddeg < intConc C r m + intConc C r (m + 1)) := by
  by_cases h33 : IsOnly33 C r m wA wB
  · have hf := mnti_only33_not_both_flags d h33
    exact Or.inr ⟨h33, hf.1, hf.2, mnti_only33_conc_gt_259 d h33⟩
  · exact Or.inl ⟨h33, mnti_forbid33_with_reserved sa ra h33 hpa hqa hwb hpb hqb hwa hsa hra⟩

/-- The Boolean flags of an actual only-33 corner satisfy both degree budgets. -/
theorem mnti_only33_flag_bounds {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {m : ℕ} {wA wB : Plane} {aqL aqR aw : Bool}
    (d : MntiCornerData C r m wA wB) (h33 : IsOnly33 C r m wA wB)
    (hL : dist wA (ivQ C r m) = 1 ↔ aqL = true)
    (hR : dist wB (ivQ C r (m + 2)) = 1 ↔ aqR = true)
    (hW : dist wA wB = 1 ↔ aw = true) :
    (if aqL then 1 else 0) + (if aw then 1 else 0) ≤ (1 : ℕ) ∧
      (if aqR then 1 else 0) + (if aw then 1 else 0) ≤ (1 : ℕ) := by
  obtain ⟨hA, hB⟩ := mnti_only33_not_both_flags d h33
  have hA' : ¬ (aqL = true ∧ aw = true) := fun h => hA ⟨hL.mpr h.1, hW.mpr h.2⟩
  have hB' : ¬ (aqR = true ∧ aw = true) := fun h => hB
    ⟨hR.mpr h.1, by rw [dist_comm]; exact hW.mpr h.2⟩
  cases aqL <;> cases aqR <;> cases aw <;> simp_all


private lemma mem_insOpt_iff {o : Option Plane} {s : Finset Plane} {x : Plane} :
    x ∈ insOpt o s ↔ o = some x ∨ x ∈ s := by
  classical
  cases o with
  | none => simp [insOpt]
  | some v => simp [insOpt, eq_comm]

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

private theorem extract_open6_charged {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    {F : RunFrontier M} {i : Fin C.poly.verts.length} {P : List DP10}
    {L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex : Bool}
    (hcov : RunFrontierCov C F i) (hP : SoundPool10 F P)
    (sM : Option Plane)
    (hs_eq : F.sPrev.isSome = (L4_ge_2 && has_R_km2 && !t_km2_ex))
    (hr_eq : F.rCur.isSome = (has_L_km1 && !t_km2_ex))
    (ht_eq : F.tPrev.isSome = t_km2_ex)
    (hsM_eq : sM.isSome = has_R_km1)
    (hsM_spec : ∀ u, sM = some u →
      u ∈ M.X ∧ u ∉ F.proc ∧
      (∀ x ∈ F.proc, dist x u = 1 → x = F.qPrev ∨ F.tPrev = some x ∨ u ∈ F.charged))
    (hrNext_drop : ∀ u, F.rNext = some u → ∀ x ∈ F.proc, ¬ runIsActive F x → dist x u ≠ 1)
    (htPrev_cov : ∀ t, F.tPrev = some t →
      unitNbs M.X t ⊆ insert F.pPrev (insert F.qPrev (insOpt sM (insOpt F.tPrev (insOpt F.sPrev (insOpt F.rCur F.charged)))))) :
    ∃ F' : Open6Frontier M false,
      F'.proc = F.proc ∧ F'.pM = F.pPrev ∧ F'.qM = some F.qPrev ∧ F'.sM = sM ∧
      F'.charged = insOpt F.tPrev (insOpt F.sPrev (insOpt F.rCur F.charged)) \ insOpt sM ∅ ∧
      Open6Cov C F' i ∧
      SoundPool6 F' (poolExtractRunToOpen6 L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex P) := by
  classical
  let F' : Open6Frontier M false :=
    { proc := F.proc
      hproc_sub := F.hproc_sub
      charged := insOpt F.tPrev (insOpt F.sPrev (insOpt F.rCur F.charged)) \ insOpt sM ∅
      hcharged_sub := Finset.sdiff_subset.trans (insOpt_subset
        (insOpt_subset (insOpt_subset F.hcharged_sub (fun r hr => (F.hr_sub r hr).1))
          (fun s hs => (F.hs_sub s hs).1))
        (fun t ht => F.hproc_sub (F.ht_mem t ht).1))
      pM := F.pPrev
      hpM_mem := F.hp_mem
      hpM_not_ch := fun h => notMem_insOpt
        (notMem_insOpt
          (notMem_insOpt F.hp_not_ch (fun r hr h' => (F.hr_sub r hr).2.1 (h' ▸ F.hp_mem)))
          (fun s hs h' => (F.hs_sub s hs).2.1 (h' ▸ F.hp_mem)))
        (fun t ht h' => (F.ht_mem t ht).2.2.1 h') (Finset.mem_sdiff.mp h).1
      qM := some F.qPrev
      hqM_spec := fun q hq => by
        cases hq
        refine ⟨F.hproc_sub F.hq_mem, ?_, F.hpq_ne.symm, F.hq_mem⟩
        intro h
        exact notMem_insOpt
          (notMem_insOpt
            (notMem_insOpt F.hq_not_ch (fun r hr h' => (F.hr_sub r hr).2.1 (h' ▸ F.hq_mem)))
            (fun s hs h' => (F.hs_sub s hs).2.1 (h' ▸ F.hq_mem)))
          (fun t ht h' => (F.ht_mem t ht).2.2.2 h') (Finset.mem_sdiff.mp h).1
      sM := sM
      hsM_spec := fun u hu => by
        have hs := hsM_spec u hu
        exact ⟨hs.1, hs.2.1, fun h => (Finset.mem_sdiff.mp h).2 (by simp [insOpt, hu]),
          fun q hq => by cases hq; exact fun h => hs.2.1 (h ▸ F.hq_mem)⟩ }
  have hpPrev2_not_sM : C.poly.v (C.poly.prev i) ∉ insOpt sM ∅ := by
    intro h; rcases mem_insOpt_iff.mp h with hs | h0
    · exact (hsM_spec _ hs).2.1 hcov.hpPrev2_proc
    · cases h0
  have hmem_next : ∀ w, w ∈ insOpt F.tPrev (insOpt F.sPrev (insOpt F.rCur F.charged)) →
      w ∈ F'.charged ∪ open6Deferred F' := by
    intro w hw
    by_cases hws : w ∈ insOpt sM ∅
    · rcases mem_insOpt_iff.mp hws with hs | h0
      · exact Finset.mem_union_right _ ((mem_open6Deferred_iff F' w).mpr (Or.inr (Or.inr hs)))
      · cases h0
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hw, hws⟩)
  refine ⟨F', rfl, rfl, rfl, rfl, rfl, ⟨hcov.hpPrev, Finset.mem_sdiff.mpr ⟨by simp [mem_insOpt_iff, hcov.hpPrev2_ch], hpPrev2_not_sM⟩, ?_⟩, ?_⟩
  · intro x hx hxp hxq v hv
    by_cases ht : F.tPrev = some x
    · have hv1 := htPrev_cov x ht hv
      simp only [Finset.mem_insert, mem_insOpt_iff] at hv1
      rcases hv1 with rfl | rfl | hs | ht' | hs' | hr' | hc'
      · exact Finset.mem_union_right _ ((mem_open6Deferred_iff F' _).mpr (Or.inl rfl))
      · exact Finset.mem_union_right _ ((mem_open6Deferred_iff F' _).mpr (Or.inr (Or.inl rfl)))
      · exact Finset.mem_union_right _ ((mem_open6Deferred_iff F' _).mpr (Or.inr (Or.inr hs)))
      · exact hmem_next v (by simp [mem_insOpt_iff, ht'])
      · exact hmem_next v (by simp [mem_insOpt_iff, hs'])
      · exact hmem_next v (by simp [mem_insOpt_iff, hr'])
      · exact hmem_next v (by simp [mem_insOpt_iff, hc'])
    · have hnotAct : ¬ runIsActive F x := by
        rintro (rfl | rfl | ht')
        · exact hxp rfl
        · exact hxq rfl
        · exact ht ht'
      rcases Finset.mem_union.mp (hcov.hcov_inner x hx hnotAct hv) with hc | hd
      · exact hmem_next v (by simp [mem_insOpt_iff, hc])
      · rcases (mem_runDeferred_iff F v).mp hd with rfl | rfl | ht' | hs' | hr' | hrn
        · exact Finset.mem_union_right _ ((mem_open6Deferred_iff F' _).mpr (Or.inl rfl))
        · exact Finset.mem_union_right _ ((mem_open6Deferred_iff F' _).mpr (Or.inr (Or.inl rfl)))
        · exact hmem_next v (by simp [mem_insOpt_iff, ht'])
        · exact hmem_next v (by simp [mem_insOpt_iff, hs'])
        · exact hmem_next v (by simp [mem_insOpt_iff, hr'])
        · exact absurd (Finset.mem_filter.mp hv).2 (hrNext_drop v hrn x hx hnotAct)
  · exact SoundPool6.paretoMap_from10
      (fun d hd => SoundDP6.extractRunToOpen6 sM hs_eq hr_eq ht_eq hsM_eq hsM_spec hd) hP

/-- Unflushed open extraction retaining its unique reserved flank and complement coverage. -/
theorem mergedTCore_extract_open6Compl_reserved {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) {E m : ℕ} {Wx U : Finset Plane} {F : RunFrontier M}
    {P : List DP10} (hinv : MergedTCore C r E m Wx U F) (hP : SoundPool10 F P)
    (sM : Option Plane) (hsM : ∀ u, sM = some u → u ∈ U) (hUs : ∀ u ∈ U, sM = some u)
    {L4_ge_2 has_R_km2 has_L_km1 : Bool}
    (hs_eq : F.sPrev.isSome = (L4_ge_2 && has_R_km2 && !F.tPrev.isSome))
    (hr_eq : F.rCur.isSome = (has_L_km1 && !F.tPrev.isSome)) :
    ∃ F' : Open6Frontier M false,
      F'.proc = F.proc ∧ F'.pM = ivP C r m ∧ F'.qM = some (ivQ C r m) ∧ F'.sM = sM ∧
      F'.charged = insOpt F.tPrev (insOpt F.sPrev (insOpt F.rCur F.charged)) \ insOpt sM ∅ ∧
      Open6Cov C F' (intVert C r m) ∧
      Open6Compl F' (Wx ∪ runFutureSet C r E m) ∧
      SoundPool6 F'
        (poolExtractRunToOpen6 L4_ge_2 has_R_km2 sM.isSome has_L_km1 F.tPrev.isSome P) := by
  classical
  have hspec : ∀ u, sM = some u →
      u ∈ M.X ∧ u ∉ F.proc ∧
      (∀ x ∈ F.proc, dist x u = 1 → x = F.qPrev ∨ F.tPrev = some x ∨ u ∈ F.charged) := by
    intro u hu
    refine ⟨(hinv.hU u (hsM u hu)).1, (hinv.hU u (hsM u hu)).2.1, fun x hx hd => ?_⟩
    rcases hinv.reserved_far (hsM u hu) hx hd with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have hdrop : ∀ u, F.rNext = some u → ∀ x ∈ F.proc, ¬ runIsActive F x → dist x u ≠ 1 := by
    intro u hu; rw [hinv.hrNext_spec] at hu; cases hu
  have htcov : ∀ t0, F.tPrev = some t0 →
      unitNbs M.X t0 ⊆ insert F.pPrev (insert F.qPrev
        (insOpt sM (insOpt F.tPrev (insOpt F.sPrev (insOpt F.rCur F.charged))))) := by
    intro t0 h0 v hv
    have h3 := (hinv.htPrev_spec t0 h0).2 hv
    simp only [Finset.mem_insert, mem_insOpt_iff]
    rcases Finset.mem_insert.mp h3 with h3 | h3
    · exact Or.inr (Or.inl h3)
    · rcases Finset.mem_union.mp h3 with h3 | h3
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h3)))))
      · exact Or.inr (Or.inr (Or.inl (hUs v h3)))
  obtain ⟨F', h1, h2, h3, h4, hch, hcov, hP'⟩ :=
    extract_open6_charged C (L4_ge_2 := L4_ge_2) (has_R_km2 := has_R_km2)
      (has_R_km1 := sM.isSome) (has_L_km1 := has_L_km1) (t_km2_ex := F.tPrev.isSome)
      hinv.hcov hP sM hs_eq hr_eq rfl rfl hspec hdrop htcov
  refine ⟨F', h1, by rw [h2, hinv.hpPrev], by rw [h3, hinv.hqPrev], h4, hch, hcov, ?_, hP'⟩
  intro v hvX hvW hvP hvD
  have hdef := (not_congr (mem_open6Deferred_iff F' v)).mp hvD
  simp only [not_or] at hdef
  have hvS : sM ≠ some v := by rw [← h4]; exact hdef.2.2
  have hvU : v ∉ U := fun hu => hvS (hUs v hu)
  have hvW' : v ∉ Wx ∪ runFutureSet C r E m ∪ U := by simp_all
  have hc := hinv.hcompl v hvX hvW' (by rwa [← h1])
  rw [hch]
  refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
  · rcases Finset.mem_union.mp hc with hc | hd
    · simp [mem_insOpt_iff, hc]
    · rcases (mem_runDeferred_iff F v).mp hd with he | he | he | he | he | he
      · exact False.elim (hdef.1 (by rwa [h2]))
      · exact False.elim (hdef.2.1 (by rw [h3, he]))
      · simp [mem_insOpt_iff, he]
      · simp [mem_insOpt_iff, he]
      · simp [mem_insOpt_iff, he]
      · rw [hinv.hrNext_spec] at he; cases he
  · simpa [mem_insOpt_iff] using hvS

/-- Window-level reserved-flank extraction with transported ownership. -/
theorem mergedT_extract_open6Compl_reserved {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    {t E m : ℕ} {U : Finset Plane} {F : RunFrontier M} {P : List DP10}
    (hinv : MergedTRunInv C nodeGeom r0 rule t E m U F) (hP : SoundPool10 F P)
    (sM : Option Plane) (hsM : ∀ u, sM = some u → u ∈ U) (hUs : ∀ u ∈ U, sM = some u)
    {L4_ge_2 has_R_km2 has_L_km1 : Bool}
    (hs_eq : F.sPrev.isSome = (L4_ge_2 && has_R_km2 && !F.tPrev.isSome))
    (hr_eq : F.rCur.isSome = (has_L_km1 && !F.tPrev.isSome)) :
    ∃ F' : Open6Frontier M false,
      F'.proc = F.proc ∧ F'.pM = ivP C (cycShift (numIntervals_pos C) r0 t) m ∧ F'.qM = some (ivQ C (cycShift (numIntervals_pos C) r0 t) m) ∧ F'.sM = sM ∧
      F'.charged = insOpt F.tPrev (insOpt F.sPrev (insOpt F.rCur F.charged)) \ insOpt sM ∅ ∧
      Open6Cov C F' (intVert C (cycShift (numIntervals_pos C) r0 t) m) ∧
      Open6Compl F' (cleanWx C nodeGeom r0 rule t ∪ runFutureSet C (cycShift (numIntervals_pos C) r0 t) E m) ∧
      SoundPool6 F'
        (poolExtractRunToOpen6 L4_ge_2 has_R_km2 sM.isSome has_L_km1 F.tPrev.isSome P) ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
    (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F'.proc := by
  obtain ⟨F', h1, h2, h3, h4, hch, hcov, hc, hP'⟩ :=
    mergedTCore_extract_open6Compl_reserved C _ hinv.core hP sM hsM hUs hs_eq hr_eq
  exact ⟨F', h1, h2, h3, h4, hch, hcov, hc, hP', by rw [h1]; exact hinv.hown⟩

private theorem charged_degree_five {X S : Finset Plane} {u p q w : Plane}
    (aq aw sa : Bool) (h5 : (unitNbs X u).card ≤ 5)
    (hp : p ∈ unitNbs X u) (hpq : p ≠ q) (hpw : p ≠ w) (hqw : q ≠ w)
    (hq : aq = true → q ∈ unitNbs X u) (hw : aw = true → w ∈ unitNbs X u)
    (hpS : p ∉ S) (hqS : q ∉ S) (hwS : w ∉ S)
    (hs : sa = true → ∃ v ∈ unitNbs X u \ {p, q, w}, v ∉ S) :
    (unitNbs X u ∩ S).card ≤ 4 - (if aq then 1 else 0) -
      (if sa then 1 else 0) - (if aw then 1 else 0) := by
  classical
  let K := unitNbs X u \ S
  have h := m5i_ext_u5_actual_degree (K := K) aq aw sa false hp
    (Finset.mem_sdiff.mpr ⟨hp, hpS⟩)
    (fun ha => ⟨hq ha, Finset.mem_sdiff.mpr ⟨hq ha, hqS⟩⟩)
    (fun ha => ⟨hw ha, Finset.mem_sdiff.mpr ⟨hw ha, hwS⟩⟩)
    (fun ha => by
      obtain ⟨v, hv, hvS⟩ := hs ha
      have hn := (Finset.mem_sdiff.mp hv).1
      have he := (Finset.mem_sdiff.mp hv).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
      exact ⟨v, Finset.mem_inter.mpr ⟨hn, Finset.mem_sdiff.mpr ⟨hn, hvS⟩⟩, he⟩)
    (by simp) (by simp) hpq hpw hqw
  have he : unitNbs X u ∩ S ⊆ unitNbs X u \ K := by
    intro x hx
    obtain ⟨hn, hs⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_sdiff.mpr ⟨hn, fun hh => (Finset.mem_sdiff.mp hh).2 hs⟩
  have hc := Finset.card_le_card he
  cases aq <;> cases aw <;> cases sa <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> omega

/-- Exact v9 degree-five budgets for both charged corner-neighbor sets. -/
theorem mnti_charged_degree_bounds {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {m : ℕ} {wA wB : Plane} {SA SB : Finset Plane}
    (d : MntiCornerData C r m wA wB) (aqL aqR aw sa ra : Bool)
    (hL : aqL = true → dist wA (ivQ C r m) = 1)
    (hR : aqR = true → dist wB (ivQ C r (m + 2)) = 1)
    (hW : aw = true → dist wA wB = 1)
    (hpa : ivP C r (m + 1) ∉ SA) (hqa : ivQ C r m ∉ SA) (hwb : wB ∉ SA)
    (hpb : ivP C r (m + 2) ∉ SB) (hqb : ivQ C r (m + 2) ∉ SB) (hwa : wA ∉ SB)
    (hsa : sa = true → ∃ s ∈ mntiOutA C r m wA wB, s ∉ SA)
    (hra : ra = true → ∃ s ∈ mntiOutB C r m wA wB, s ∉ SB) :
    (unitNbs M.X wA ∩ SA).card ≤
        4 - (if aqL then 1 else 0) - (if sa then 1 else 0) - (if aw then 1 else 0) ∧
    (unitNbs M.X wB ∩ SB).card ≤
        4 - (if aw then 1 else 0) - (if aqR then 1 else 0) - (if ra then 1 else 0) := by
  have hqaX : ivQ C r m ∈ M.X := by
    have ht := d.htriA
    unfold isTriEdge at ht
    rwa [intVert_next] at ht
  have hqbX : ivQ C r (m + 2) ∈ M.X := by
    have ht := d.htriB
    unfold isTriEdge at ht
    rwa [intVert_next] at ht
  have hpaN : ivP C r (m + 1) ∈ unitNbs M.X wA :=
    Finset.mem_filter.mpr ⟨C.mem_X _, by rw [dist_comm]; exact (Finset.mem_filter.mp d.hA).2⟩
  have hpbN : ivP C r (m + 2) ∈ unitNbs M.X wB :=
    Finset.mem_filter.mpr ⟨C.mem_X _, by rw [dist_comm]; exact (Finset.mem_filter.mp d.hB).2⟩
  have hpaqa : ivP C r (m + 1) ≠ ivQ C r m := by
    intro he
    have h := (ivQ_dists C r m).2
    rw [he, dist_self] at h; norm_num at h
  have hpbqb : ivP C r (m + 2) ≠ ivQ C r (m + 2) := by
    intro he
    have h := (ivQ_dists C r (m + 2)).1
    rw [he, dist_self] at h; norm_num at h
  have hqaB : ivQ C r m ≠ wB := by
    intro he
    apply d.cross_nonadjacent.2.1
    rw [← he, dist_comm]; exact (ivQ_dists C r m).2
  have hqbA : ivQ C r (m + 2) ≠ wA := by
    intro he
    apply d.cross_nonadjacent.1
    rw [← he, dist_comm]; exact (ivQ_dists C r (m + 2)).1
  have ha := charged_degree_five aqL aw sa d.hcardA hpaN hpaqa d.hneB.2.2.symm hqaB
    (fun h => Finset.mem_filter.mpr ⟨hqaX, hL h⟩)
    (fun h => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp d.hB).1, hW h⟩)
    hpa hqa hwb hsa
  have hb := charged_degree_five aqR aw ra d.hcardB hpbN hpbqb d.hneA.2.2.symm hqbA
    (fun h => Finset.mem_filter.mpr ⟨hqbX, hR h⟩)
    (fun h => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp d.hA).1, by rw [dist_comm]; exact hW h⟩)
    hpb hqb hwa hra
  refine ⟨ha, ?_⟩
  cases aqR <;> cases aw <;> cases ra <;> simp_all

/-- In forbid-33 mode exactly one side may be designated low; that side gets
the minimum of the reserved-bit bound and the degree-five bound. -/
theorem mnti_forbid33_exact_budgets {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {m : ℕ} {wA wB : Plane} {SA SB : Finset Plane}
    (d : MntiCornerData C r m wA wB) (aqL aqR aw sa ra : Bool)
    (hL : aqL = true → dist wA (ivQ C r m) = 1)
    (hR : aqR = true → dist wB (ivQ C r (m + 2)) = 1)
    (hW : aw = true → dist wA wB = 1)
    (hpa : ivP C r (m + 1) ∉ SA) (hqa : ivQ C r m ∉ SA) (hwb : wB ∉ SA)
    (hpb : ivP C r (m + 2) ∉ SB) (hqb : ivQ C r (m + 2) ∉ SB) (hwa : wA ∉ SB)
    (hsa : sa = true → ∃ s ∈ mntiOutA C r m wA wB, s ∉ SA)
    (hra : ra = true → ∃ s ∈ mntiOutB C r m wA wB, s ∉ SB)
    (hnot : ¬ IsOnly33 C r m wA wB) :
    let ea := 4 - (if aqL then 1 else 0) - (if sa then 1 else 0) - (if aw then 1 else 0)
    let eb := 4 - (if aw then 1 else 0) - (if aqR then 1 else 0) - (if ra then 1 else 0)
    ((unitNbs M.X wA ∩ SA).card ≤ min (2 - (if sa then 1 else 0)) ea ∧
      (unitNbs M.X wB ∩ SB).card ≤ eb) ∨
    ((unitNbs M.X wA ∩ SA).card ≤ ea ∧
      (unitNbs M.X wB ∩ SB).card ≤ min (2 - (if ra then 1 else 0)) eb) := by
  obtain ⟨ha, hb⟩ := mnti_charged_degree_bounds d aqL aqR aw sa ra hL hR hW
    hpa hqa hwb hpb hqb hwa hsa hra
  rcases mnti_forbid33_with_reserved sa ra hnot hpa hqa hwb hpb hqb hwa hsa hra with hl | hr
  · exact Or.inl ⟨le_min hl ha, hb⟩
  · exact Or.inr ⟨ha, le_min hr hb⟩

private lemma cos_rev (a b : ℝ) : Real.cos (a - b) = Real.cos (b - a) := by
  rw [← Real.cos_neg, neg_sub]

/-- A fifth corner neighbor is strictly separated from every merged apex
entirely on its left. The merged-apex angle condition is part of its geometry. -/
theorem m5i_u5_merged_left_sep {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {k j : ℕ} {u5 : Plane} {adj_L adj_R : Bool}
    (hT : intTEff C r ≤ 5 * Real.pi / 6)
    (hs : M5iCornerShape C r k u5 adj_L adj_R) (hj : j ≤ k)
    (hang : walkAngle C (deg3Idx C r) j - walkAngle C (deg3Idx C r) (j + 1) ≤ Real.pi / 3) :
    1 < dist u5 (mergedApex C r j) := by
  have hD := hs.hkD
  have hpi := Real.pi_pos
  obtain ⟨hu, hlo, hhi⟩ := hs.sector
  let θ := fun n => walkAngle C (deg3Idx C r) n
  let γ := cornerAngle C (deg3Idx C r) (k + 2) u5
  have hedge : ∀ n, ivP C r (n + 1) - ivP C r n = uVec (θ n) :=
    fun n => edge_uVec_eq C (deg3Idx C r) n
  have hq : ivQ C r (j + 1) = ivP C r (j + 2) + uVec (θ (j + 1) + 2 * Real.pi / 3) :=
    qInt_eq_add_uVec_right (hedge (j + 1))
  have ht : mergedApex C r j - ivQ C r (j + 1) = uVec (θ j + 2 * Real.pi / 3) := by
    have h := qInt_eq_add_uVec_right (hedge j)
    change ivQ C r j = ivP C r (j + 1) + uVec (θ j + 2 * Real.pi / 3) at h
    unfold mergedApex
    rw [h]; abel
  have htne : mergedApex C r j ≠ ivQ C r (j + 1) := by
    intro he
    have h := mergedApex_dist_right C r j
    rw [he, dist_self] at h; norm_num at h
  refine one_lt_dist_of_dot_nonpos (le_of_lt (m5i_hu5_qL hT hs (j := j + 1) (by omega))) htne ?_
  have hdiff : u5 - ivQ C r (j + 1) =
      (∑ n ∈ Finset.Ico (j + 2) (k + 3), uVec (θ n)) + uVec γ -
        uVec (θ (j + 1) + 2 * Real.pi / 3) := by
    have hsum := polyline_diff_eq_sum_Ico C (deg3Idx C r) (by omega : j + 2 ≤ k + 3)
    change ivP C r (k + 3) - ivP C r (j + 2) = _ at hsum
    rw [hu, hq, ← hsum]; dsimp [γ]; abel
  rw [hdiff, ht, dot2_sub_left, dot2_add_left]
  have hsum : dot2 (∑ n ∈ Finset.Ico (j + 2) (k + 3), uVec (θ n))
      (uVec (θ j + 2 * Real.pi / 3)) ≤ 0 := by
    rw [dot2_sum_left]
    refine Finset.sum_nonpos fun n hn => ?_
    obtain ⟨hn1, hn2⟩ := Finset.mem_Ico.mp hn
    have hb := interval_walkAngle_span C r hT (k₁ := j) (k₂ := n) (by omega) (by omega)
    rw [dot2_uVec_eq_cos, cos_rev]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le (by dsimp [θ]; linarith) (by dsimp [θ]; linarith)
  have hc1 : dot2 (uVec γ) (uVec (θ j + 2 * Real.pi / 3)) ≤ 1 / 2 := by
    rw [dot2_uVec_eq_cos, cos_rev, ← Real.cos_pi_div_three]
    have h1 := interval_walkAngle_span C r hT (k₁ := j) (k₂ := k + 2) (by omega) (by omega)
    have h2 := interval_walkAngle_span C r hT (k₁ := j) (k₂ := k + 3) (by omega) (by omega)
    apply Real.cos_le_cos_of_nonneg_of_le_pi (by linarith)
    · dsimp [θ, γ]; linarith
    · dsimp [θ, γ]; linarith
  have hc2 : 1 / 2 ≤ dot2 (uVec (θ (j + 1) + 2 * Real.pi / 3))
      (uVec (θ j + 2 * Real.pi / 3)) := by
    rw [dot2_uVec_eq_cos, cos_rev,
      show θ j + 2 * Real.pi / 3 - (θ (j + 1) + 2 * Real.pi / 3) = θ j - θ (j + 1) by ring,
      ← Real.cos_pi_div_three]
    have h1 := interval_walkAngle_span C r hT (k₁ := j) (k₂ := j + 1) (by omega) (by omega)
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by dsimp [θ]; linarith) (by linarith) hang
  linarith

private lemma ivP_ne {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) {j₁ j₂ : ℕ} (h : j₁ < j₂) (h2 : j₂ ≤ intLen C r + 1) :
    ivP C r j₁ ≠ ivP C r j₂ := by
  have hD5 := intLen_add_five_le_verts_length C r
  intro heq
  have hidx : intVert C r j₁ = intVert C r j₂ := C.poly.v_inj heq
  have hsh : intVert C r j₂ = shiftVert C (intVert C r j₁) (j₂ - j₁) := by
    show shiftVert C (deg3Idx C r) j₂ = shiftVert C (shiftVert C (deg3Idx C r) j₁) (j₂ - j₁)
    rw [shiftVert_add]; congr 1; omega
  refine shiftVert_ne_self_of_pos_lt C (intVert C r j₁) (by omega : 1 ≤ j₂ - j₁) (by omega) ?_
  rw [← hsh]; exact hidx.symm

private lemma gd_left_edge_term {γ θm θk θa' : ℝ} (h2 : γ ≤ θm + Real.pi)
    (h3 : θa' + 2 * Real.pi / 3 ≤ γ) (hk : θm ≤ θk) (ha : θa' ≤ θm)
    (hspan : θk - θa' ≤ 5 * Real.pi / 6) :
    0 ≤ Real.cos (θm - θk) + Real.cos (γ - θk) := by
  have hpi := Real.pi_pos
  rw [Real.cos_add_cos]
  have c1 : 0 ≤ Real.cos ((θm - θk + (γ - θk)) / 2) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  have c2 : 0 ≤ Real.cos ((θm - θk - (γ - θk)) / 2) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  nlinarith [mul_nonneg c1 c2]

/-- Strict separation from the earlier boundary chain. -/
theorem m5i_u5_boundary_left_sep {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {k j : ℕ} {u5 : Plane} {adj_L adj_R : Bool}
    (hT : intTEff C r ≤ 5 * Real.pi / 6)
    (hs : M5iCornerShape C r k u5 adj_L adj_R) (hj : j ≤ k + 1) :
    1 < dist u5 (ivP C r j) := by
  have hD := hs.hkD
  have hpi := Real.pi_pos
  obtain ⟨hu, hlo, hhi⟩ := hs.sector
  refine one_lt_dist_of_dot_nonpos (le_of_lt (m5i_hu5_not_pL hT hs))
    (ivP_ne C r (by omega) (by omega)) ?_
  have hed := edge_uVec_eq C (deg3Idx C r) (k + 2)
  have hub : u5 - ivP C r (k + 2) = uVec (walkAngle C (deg3Idx C r) (k + 2)) +
      uVec (cornerAngle C (deg3Idx C r) (k + 2) u5) := by
    conv_lhs => rw [hu]
    rw [← hed]; simp only [ivP, intVert, shiftVert]; abel
  have hsum := polyline_diff_eq_sum_Ico C (deg3Idx C r) (by omega : j ≤ k + 2)
  change ivP C r (k + 2) - ivP C r j = _ at hsum
  rw [show ivP C r j - ivP C r (k + 2) = -(ivP C r (k + 2) - ivP C r j) by abel,
    dot2_neg_right, hub, hsum]
  apply neg_nonpos.mpr
  rw [dot2_comm, dot2_sum_left]
  refine Finset.sum_nonneg fun n hn => ?_
  obtain ⟨hn1, hn2⟩ := Finset.mem_Ico.mp hn
  rw [dot2_comm, dot2_add_left, dot2_uVec_eq_cos, dot2_uVec_eq_cos]
  have h1 := interval_walkAngle_span C r hT (k₁ := n) (k₂ := k + 2) (by omega) (by omega)
  have h2 := interval_walkAngle_span C r hT (k₁ := k + 2) (k₂ := k + 3) (by omega) (by omega)
  have h3 := interval_walkAngle_span C r hT (k₁ := n) (k₂ := k + 3) (by omega) (by omega)
  exact gd_left_edge_term (by linarith) hlo h1.1 h2.1 h3.2

private theorem unit_step_dist (p : Plane) (θ : ℝ) : dist p (p + uVec θ) = 1 := by
  have hs : dist p (p + uVec θ) ^ 2 = 1 := by
    rw [plane_dist_sq]
    simp only [PiLp.add_apply, uVec, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  nlinarith [dist_nonneg (x := p) (y := p + uVec θ)]

/-- Every current-block selectable point already processed by a clean left run
is separated from the fifth neighbor, including merged-apex endpoint cases. -/
theorem m5i_u5_local_processed_sep {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {k : ℕ} {u5 x : Plane} {adj_L adj_R : Bool}
    (hT : intTEff C r ≤ 5 * Real.pi / 6)
    (hs : M5iCornerShape C r k u5 adj_L adj_R)
    {Wx : Finset Plane} {F : RunFrontier M}
    (hinv : CleanV10Core C r (intLen C r) (k + 1) Wx F)
    (hx : x ∈ F.proc) {b : GeomBlockSpec} {ek : EndKind}
    (hown : LeftEndpoint C (deg3Idx C r) 0 (intLen C r) b ek x) : dist x u5 ≠ 1 := by
  classical
  have hD := hs.hkD
  have hp : ∀ j, j ≤ intLen C r → ivP C r j ∈ F.proc → dist (ivP C r j) u5 ≠ 1 := by
    intro j hj hjp
    by_cases hjk : j ≤ k + 1
    · rw [dist_comm]; exact ne_of_gt (m5i_u5_boundary_left_sep hT hs hjk)
    · exact False.elim ((hinv.hfresh _ (ivP_mem_runFutureSet C r (by omega) hj)).1 hjp)
  have hq : ∀ j, j < intLen C r → ivQ C r j ∈ F.proc → dist (ivQ C r j) u5 ≠ 1 := by
    intro j hj hjp
    by_cases hjk : j ≤ k + 1
    · rw [dist_comm]; exact ne_of_gt (m5i_hu5_qL hT hs hjk)
    · exact False.elim ((hinv.hfresh _ (ivQ_mem_runFutureSet C r (by omega) hj (hs.htri j hj))).1 hjp)
  have hn : ∀ c, 1 ≤ c → c < intLen C r → x ∈ unitNbs M.X (ivP C r c) → dist x u5 ≠ 1 := by
    intro c hc hcD hnb
    by_cases he : c = k + 3
    · rw [he, hs.hu5_nbs] at hnb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
      rcases hnb with rfl | rfl | rfl | rfl | rfl
      · exact hp _ (by omega) hx
      · exact hp _ (by omega) hx
      · exact hq _ (by omega) hx
      · exact hq _ (by omega) hx
      · simp
    · obtain ⟨c0, rfl⟩ : ∃ c0, c = c0 + 1 := ⟨c - 1, by omega⟩
      have hh := (deg4_tri_tri_unitNbs C (intVert C r (c0 + 1))
        (hs.hdeg _ hc hcD he) (by rw [prev_intVert_succ]; exact hs.htri _ (by omega))
        (hs.htri _ hcD)).2.2.2.2.2.2.2
      rw [prev_intVert_succ, next_intVert] at hh
      change unitNbs M.X (ivP C r (c0 + 1)) =
        {ivP C r c0, ivP C r (c0 + 2), ivQ C r c0, ivQ C r (c0 + 1)} at hh
      rw [hh] at hnb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
      rcases hnb with rfl | rfl | rfl | rfl
      · exact hp _ (by omega) hx
      · exact hp _ (by omega) hx
      · exact hq _ (by omega) hx
      · exact hq _ (by omega) hx
  cases hown with
  | p1 h => exact hp _ (by omega) hx
  | q0 h _ =>
    have he : intLen C r - 1 + 1 = intLen C r := by omega
    have hx' : ivQ C r (intLen C r - 1) ∈ F.proc := by simpa only [ivQ, ivP, intVert, shiftVert, he] using hx
    simpa only [ivQ, ivP, intVert, shiftVert, he] using hq (intLen C r - 1) (by omega) hx'
  | pDeep a _ ha _ _ => exact hp a (by omega) hx
  | qDeep a _ ha _ _ _ => exact hq a (by omega) hx
  | tApex a _ _ ha _ _ _ _ hang =>
    change dist (mergedApex C r a) u5 ≠ 1
    change mergedApex C r a ∈ F.proc at hx
    by_cases hak : a ≤ k
    · rw [dist_comm]; exact ne_of_gt (m5i_u5_merged_left_sep hT hs hak hang)
    · have hfut : ivQ C r (a + 1) ∈ runFutureSet C r (intLen C r) (k + 1) :=
        ivQ_mem_runFutureSet C r (by omega) (by omega) (hs.htri _ (by omega))
      have hpx : mergedApex C r a ≠ F.pPrev := by
        rw [hinv.hpPrev]
        intro he
        have h := mergedApex_dist_right C r a
        rw [he, dist_comm] at h
        exact (interval_p_q_dist_gt_one_right C r hT (by omega) (by omega)).2.1 h
      have hqx : mergedApex C r a ≠ F.qPrev := by
        rw [hinv.hqPrev]
        intro he
        by_cases hae : a = k + 1
        · have he' : ivQ C r (a + 1) = ivP C r (a + 1) := by
            rw [← hae] at he
            unfold mergedApex at he
            exact add_left_cancel (sub_eq_iff_eq_add.mp he)
          have hd := (ivQ_dists C r (a + 1)).1
          rw [he', dist_self] at hd; norm_num at hd
        · have hd := mergedApex_dist_right C r a
          rw [he, dist_comm] at hd
          exact (interval_q_q_dist_gt_one C r hT (by omega) (by omega)).2.1 hd
      exact False.elim (hinv.sep_future hx hpx hqx hfut (by rw [dist_comm]; exact mergedApex_dist_right C r a))
  | intNbTri c _ γ u hc hcD _ _ _ _ _ _ hu _ _ =>
    apply hn c (by omega) hcD
    refine Finset.mem_filter.mpr ⟨F.hproc_sub hx, ?_⟩
    rw [hu]; exact unit_step_dist _ _
  | intNbMidNt c _ _ γ u hc hcD _ _ _ _ _ _ _ _ hu _ _ _ =>
    apply hn c (by omega) (by omega)
    refine Finset.mem_filter.mpr ⟨F.hproc_sub hx, ?_⟩
    rw [hu]; exact unit_step_dist _ _

/-- The same current-block separation in the absolute window coordinates. -/
theorem m5i_u5_shifted_processed_sep {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {k : ℕ} {u5 x : Plane} {adj_L adj_R : Bool}
    (hT : intTEff C r ≤ 5 * Real.pi / 6)
    (hs : M5iCornerShape C r k u5 adj_L adj_R)
    {Wx : Finset Plane} {F : RunFrontier M}
    (hinv : CleanV10Core C r (intLen C r) (k + 1) Wx F)
    (hx : x ∈ F.proc) {b : GeomBlockSpec} {ek : EndKind}
    {i₀ : Fin C.poly.verts.length} {lo hi : ℕ}
    (hsh : shiftVert C i₀ lo = deg3Idx C r) (hlen : hi = lo + intLen C r)
    (hown : LeftEndpoint C i₀ lo hi b ek x) : dist x u5 ≠ 1 := by
  classical
  have hD := hs.hkD
  have hp : ∀ j, j ≤ intLen C r → ivP C r j ∈ F.proc → dist (ivP C r j) u5 ≠ 1 := by
    intro j hj hjp
    by_cases hjk : j ≤ k + 1
    · rw [dist_comm]; exact ne_of_gt (m5i_u5_boundary_left_sep hT hs hjk)
    · exact False.elim ((hinv.hfresh _ (ivP_mem_runFutureSet C r (by omega) hj)).1 hjp)
  have hq : ∀ j, j < intLen C r → ivQ C r j ∈ F.proc → dist (ivQ C r j) u5 ≠ 1 := by
    intro j hj hjp
    by_cases hjk : j ≤ k + 1
    · rw [dist_comm]; exact ne_of_gt (m5i_hu5_qL hT hs hjk)
    · exact False.elim ((hinv.hfresh _ (ivQ_mem_runFutureSet C r (by omega) hj (hs.htri j hj))).1 hjp)
  have hn : ∀ c, 1 ≤ c → c < intLen C r → x ∈ unitNbs M.X (ivP C r c) → dist x u5 ≠ 1 := by
    intro c hc hcD hnb
    by_cases he : c = k + 3
    · rw [he, hs.hu5_nbs] at hnb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
      rcases hnb with rfl | rfl | rfl | rfl | rfl
      · exact hp _ (by omega) hx
      · exact hp _ (by omega) hx
      · exact hq _ (by omega) hx
      · exact hq _ (by omega) hx
      · simp
    · obtain ⟨c0, rfl⟩ : ∃ c0, c = c0 + 1 := ⟨c - 1, by omega⟩
      have hh := (deg4_tri_tri_unitNbs C (intVert C r (c0 + 1))
        (hs.hdeg _ hc hcD he) (by rw [prev_intVert_succ]; exact hs.htri _ (by omega))
        (hs.htri _ hcD)).2.2.2.2.2.2.2
      rw [prev_intVert_succ, next_intVert] at hh
      change unitNbs M.X (ivP C r (c0 + 1)) =
        {ivP C r c0, ivP C r (c0 + 2), ivQ C r c0, ivQ C r (c0 + 1)} at hh
      rw [hh] at hnb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
      rcases hnb with rfl | rfl | rfl | rfl
      · exact hp _ (by omega) hx
      · exact hp _ (by omega) hx
      · exact hq _ (by omega) hx
      · exact hq _ (by omega) hx
  have hrew : ∀ a, lo ≤ a → shiftVert C i₀ a = intVert C r (a - lo) := by
    intro a ha
    change _ = shiftVert C (deg3Idx C r) (a - lo)
    rw [← hsh, shiftVert_add]; congr 1; omega
  cases hown with
  | p1 h =>
    have he : hi - 1 - lo = intLen C r - 1 := by omega
    rw [hrew (hi - 1) (by omega), he] at hx ⊢
    exact hp _ (by omega) hx
  | q0 h _ =>
    have he : hi - 1 - lo = intLen C r - 1 := by omega
    have he' : hi - lo = intLen C r - 1 + 1 := by omega
    rw [hrew (hi - 1) (by omega), hrew hi (by omega), he, he'] at hx ⊢
    exact hq _ (by omega) hx
  | pDeep a hlo hhi _ _ =>
    rw [hrew a hlo] at hx ⊢
    exact hp _ (by omega) hx
  | qDeep a hlo hhi _ _ _ =>
    rw [hrew a hlo, hrew (a + 1) (by omega), show a + 1 - lo = a - lo + 1 by omega] at hx ⊢
    exact hq _ (by omega) hx
  | tApex a hht hlo hhi ha hm htr1 htr2 hang =>
    have h1 := hrew a hlo
    have h2 := hrew (a + 1) (by omega)
    have h3 := hrew (a + 2) (by omega)
    rw [show a + 1 - lo = a - lo + 1 by omega] at h2
    rw [show a + 2 - lo = a - lo + 2 by omega] at h3
    rw [h1, h2, h3] at hx ⊢
    rw [h1] at htr1
    rw [h2] at htr2
    have hang' : walkAngle C (deg3Idx C r) (a - lo) -
        walkAngle C (deg3Idx C r) (a - lo + 1) ≤ Real.pi / 3 := by
      have hA := walkAngle_shift_diff C i₀ lo (a - lo)
      have hB := walkAngle_shift_diff C i₀ lo (a - lo + 1)
      rw [hsh, show lo + (a - lo) = a by omega] at hA
      rw [hsh, show lo + (a - lo + 1) = a + 1 by omega] at hB
      linarith
    exact m5i_u5_local_processed_sep hT hs hinv hx
      (LeftEndpoint.tApex (a - lo) hht (by omega) (by omega) ha hm htr1 htr2 hang')
  | intNbTri c _ γ u hc hcD _ _ _ _ _ _ hu _ _ =>
    apply hn (c - lo) (by omega) (by omega)
    refine Finset.mem_filter.mpr ⟨F.hproc_sub hx, ?_⟩
    have hd : dist (C.poly.v (shiftVert C i₀ c)) x = 1 := by rw [hu]; exact unit_step_dist _ _
    rwa [hrew c (by omega)] at hd
  | intNbMidNt c _ _ γ u hc hcD _ _ _ _ _ _ _ _ hu _ _ _ =>
    apply hn (c - lo) (by omega) (by omega)
    refine Finset.mem_filter.mpr ⟨F.hproc_sub hx, ?_⟩
    have hd : dist (C.poly.v (shiftVert C i₀ c)) x = 1 := by rw [hu]; exact unit_step_dist _ _
    rwa [hrew c (by omega)] at hd

/-- All processed-neighbor exclusions in the original m5i corner interface,
from monotonicity and chord-free window ownership alone. -/
theorem m5i_u5_far_of_monotone {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {k : ℕ} {u5 : Plane} {adj_L adj_R : Bool}
    (hs : M5iCornerShape C (cycShift (numIntervals_pos C) r0 t) k u5 adj_L adj_R)
    {F : RunFrontier M}
    (hinv : CleanV10Inv C nodeGeom r0 rule t
      (intLen C (cycShift (numIntervals_pos C) r0 t)) (k + 1) F) :
    u5 ∉ F.proc ∧ ∀ x ∈ F.proc, dist x u5 ≠ 1 := by
  classical
  let r := cycShift (numIntervals_pos C) r0 t
  let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
  let b := blockOf rule.la t
  let i₀ := winBaseIdx C r0 rule.la
  let off := winOffExt C r0 rule.la rule.nodes.length
  have hT := hg.hT_bound t ht hnm1
  have hD := hs.hkD
  have hb : b < blocks.length := blockOf_lt_length nodeGeom (rule := rule) ht
  have hsh : shiftVert C i₀ (off b) = deg3Idx C r := shiftVert_winOffExt_blockOf C r0 ht.le
  have hlen : off (b + 1) = off b + intLen C r := winOffExt_blockOf_succ C r0 ht
  have hget : blocks.getD b defaultBlockSpec = nodeGeom (rule.nodes[t]'ht) := by
    rw [list_getD_eq_getElem' blocks b defaultBlockSpec hb]
    exact ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht
  have hnb : u5 ∈ unitNbs M.X (ivP C r (k + 3)) := by rw [hs.hu5_nbs]; simp
  have hy := (interval_u5_endpoints hg ht hnm1 (c := k + 3) (by omega) (by omega)
    (hs.htri (k + 2) (by omega)) (hs.htri (k + 3) (by omega)) hnb
    hs.hu5_ne.1 hs.hu5_ne.2.2.1 hs.hu5_ne.2.2.2.1 hs.hu5_ne.2.2.2.2).2
  refine ⟨m5i_u5_not_processed hT hs hinv.core, ?_⟩
  intro x hx
  have ho := hinv.hown x hx
  rcases ho with he | ⟨i, hi, hib, kL, hL⟩
  · have hpD : C.poly.v (shiftVert C i₀ (off (b + 1))) = ivP C r (intLen C r) := by
      rw [hlen, ← shiftVert_add, hsh]; rfl
    have hxD : ivP C r (intLen C r) ∈ F.proc := by rw [← hpD, ← he]; exact hx
    exact False.elim ((hinv.core.hfresh _ (ivP_mem_runFutureSet C r (by omega) le_rfl)).1 hxD)
  · obtain ⟨i', hi', kL', _, hiB, hL', hmax⟩ := leftEndpoint_max_rep hg hi (by change b + 1 ≤ blocks.length; omega) hL
    by_cases hic : i' = b
    · subst i'
      exact m5i_u5_shifted_processed_sep hT hs hinv.core hx hsh hlen hL'
    have hil : i' < b := by dsimp [b] at *; omega
    by_cases hadj : b = i' + 1
    · by_cases hkq : kL' = .q0
      · subst kL'
        obtain ⟨hxq, htr⟩ := leftEndpoint_q0_eq hL'
        have hpos := ruleWindowGeom_block_len_pos hg hi'
        have hprev : C.poly.prev (shiftVert C i₀ (off (i' + 1))) =
            shiftVert C i₀ (off (i' + 1) - 1) := by
          have hn := shiftVert_next C i₀ (off (i' + 1) - 1)
          rw [show off (i' + 1) - 1 + 1 = off (i' + 1) by dsimp [off] at *; omega] at hn
          rw [← hn, C.poly.prev_next]
        have htri := ruleWindowGeom_tri_of_tL hg hi' htr
        have hfirst : isTriEdge M.X C (deg3Idx C r) := by simpa only [intVert_zero] using hs.htri 0 (by omega)
        have hshared := (tri_deg3_shared_apex M.hX C (deg3Idx C r) (deg3Idx_deg C r)
          (by rw [← hsh, hadj]; exact htri) hfirst).1
        have heq : x = ivQ C r 0 := by
          rw [hxq, ← hprev, ← hadj, hsh, hshared]
          simp only [ivQ, ← intVert_next, intVert_zero]
        rw [heq, dist_comm]
        exact ne_of_gt (m5i_hu5_qL hT hs (j := 0) (by omega))
      · have hgetL : blocks.getD i' defaultBlockSpec = blocks[i']'hi' := list_getD_eq_getElem' ..
        have hn : NonModeledPair blocks i' b kL' .deep := by
          cases hmL : (blocks[i']'hi').isM1 with
          | false =>
            unfold NonModeledPair
            simp only [hadj, ↓reduceIte]
            rw [← hadj, hget, hgetL]
            simp only [hmL, hnm1, Bool.not_false, and_self, ↓reduceIte]
            split_ifs <;> simp [hkq]
          | true =>
            have hk := leftEndpoint_of_m1_eq_p1 hg hi' hmL hL'
            unfold NonModeledPair
            simp only [hadj, ↓reduceIte]
            rw [← hadj, hget, hgetL]
            simp [hmL, hnm1, hk]
        exact (hcf hil hb hL' hy hn).2.1
    · have hn : NonModeledPair blocks i' b kL' .deep := by
        unfold NonModeledPair
        simp only [hadj, ↓reduceIte]
        split_ifs
        · simp
        · exact ⟨fun hk => hmax (by dsimp [b] at *; omega) hk, by simp⟩
      exact (hcf hil hb hL' hy hn).2.1

/-- The original m5i geometric record now has no processed-set separation premise. -/
theorem mkM5iCornerGeom_unconditional {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {k : ℕ} {u5 : Plane} {adj_L adj_R : Bool}
    (hs : M5iCornerShape C (cycShift (numIntervals_pos C) r0 t) k u5 adj_L adj_R) :
    M5iCornerGeom C nodeGeom r0 rule t k u5 adj_L adj_R :=
  mkM5iCornerGeom_of_monotone hg hcf ht hnm1 hs
    (fun _ hinv => m5i_u5_far_of_monotone hg hcf ht hnm1 hs hinv)

/-- The monotone m5i executor with processed-set separation discharged. -/
theorem m5i_winInv2_step_std_std_geom {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {Fs : Frontier M} {P : List DP13} {tL_in : Bool} {em_in : Nat}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in (.std Fs))
    (hP : SoundPool13 Fs P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.std Fs))
    {em_out : Nat} (hem2 : em_out ≠ 2)
    {k : ℕ} {u5 : Plane} {adj_L adj_R : Bool}
    (hs : M5iCornerShape C (cycShift (numIntervals_pos C) r0 t) k u5 adj_L adj_R)
    (hrh : em_in = 1 → t ≠ 0 → RhombusFree12 C (cycShift (numIntervals_pos C) r0 t))
    (L4_ge_2 M_ge_2 st3 : Bool) :
    ∃ (has_L1 : Bool) (q1 : ℕ) (qsL : List ℕ) (q_ext_k qR1_ext : ℕ) (qsR : List ℕ)
      (F' : Frontier M),
      (has_L1 = true → em_in = 1 ∧ t ≠ 0) ∧ q1 ≤ 3 ∧
      qsL.length = k ∧ (∀ q ∈ qsL, q ≤ 3) ∧ q_ext_k ≤ 4 ∧
      (dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 1)) (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 2)) = 1 → q_ext_k ≤ 3) ∧ qR1_ext ≤ 4 ∧
      qsR.length + k + 5 = intLen C (cycShift (numIntervals_pos C) r0 t) ∧ (∀ q ∈ qsR, q ≤ 3) ∧
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F') ∧
      SoundJuncPool (.std F')
        (.std (poolExtractRunToFrontier M_ge_2 false false (false && decide (qsR.length = 0))
          false st3 false 0
          (poolV10Cols false qsR
            (poolM5iCorner L4_ge_2 adj_L adj_R has_L1 qsL q_ext_k qR1_ext
              (poolInitRunFromFrontier tL_in tL_in has_L1 q1
                (poolPrepNonM1 tL_in true (t == 0) em_in P)))))) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') :=
  m5i_winInv2_step_std_std hg hcf ht hnm1 hcov hP hinv hem2 (mkM5iCornerGeom_unconditional hg hcf ht hnm1 hs) (fun h1 h2 => hq12_of_rhombusFree12 C _ (hg.hT_bound t ht hnm1) (le_trans (by
    omega : 3 ≤ k + 5) hs.hkD) (hrh h1 h2)) L4_ge_2 M_ge_2 st3


/-- The monotone m5i executor with processed-set separation discharged. -/
theorem m5i_winInv2_step_std_m1In_geom {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht1 : t + 1 < rule.nodes.length)
    (hm1_next : (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true)
    {Fs : Frontier M} {P : List DP13} {tL_in : Bool} {em_in : Nat}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in (.std Fs))
    (hP : SoundPool13 Fs P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.std Fs))
    {k : ℕ} {u5 : Plane} {adj_L adj_R : Bool}
    (hs : M5iCornerShape C (cycShift (numIntervals_pos C) r0 t) k u5 adj_L adj_R)
    (hrh : em_in = 1 → t ≠ 0 → RhombusFree12 C (cycShift (numIntervals_pos C) r0 t))
    (L4_ge_2 M_ge_2 : Bool) :
    ∃ (has_L1 : Bool) (q1 : ℕ) (qsL : List ℕ) (q_ext_k qR1_ext : ℕ) (qsR : List ℕ)
      (Fmi' : M1InFrontier M),
      (has_L1 = true → em_in = 1 ∧ t ≠ 0) ∧ q1 ≤ 3 ∧
      qsL.length = k ∧ (∀ q ∈ qsL, q ≤ 3) ∧ q_ext_k ≤ 4 ∧
      (dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 1)) (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 2)) = 1 → q_ext_k ≤ 3) ∧ qR1_ext ≤ 4 ∧
      qsR.length + k + 5 = intLen C (cycShift (numIntervals_pos C) r0 t) ∧ (∀ q ∈ qsR, q ≤ 3) ∧
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In Fmi') ∧
      SoundJuncPool (.m1In Fmi')
        (.std (poolExtractRunToM1In M_ge_2 false false (false && decide (qsR.length = 0))
          false true
          (poolV10Cols false qsR
            (poolM5iCorner L4_ge_2 adj_L adj_R has_L1 qsL q_ext_k qR1_ext
              (poolInitRunFromFrontier tL_in tL_in has_L1 q1
                (poolPrepNonM1 tL_in true (t == 0) em_in P)))))) ∧
      WinInv2 C nodeGeom r0 rule 2 (t + 1) (.m1In Fmi') :=
  m5i_winInv2_step_std_m1In hg hcf ht hnm1 ht1 hm1_next hcov hP hinv (mkM5iCornerGeom_unconditional hg hcf ht hnm1 hs) (fun h1 h2 => hq12_of_rhombusFree12 C _ (hg.hT_bound t ht hnm1)
    (le_trans (by omega : 3 ≤ k + 5) hs.hkD) (hrh h1 h2)) L4_ge_2 M_ge_2


/-- The monotone m5i executor with processed-set separation discharged. -/
theorem m5i_winInv2_step_m1_std_geom {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {Fm : M1OutFrontier M} {P : List DP14} {em_in : Nat}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.m1 Fm))
    {em_out : Nat} (hem2 : em_out ≠ 2)
    {k : ℕ} {u5 : Plane} {adj_L adj_R : Bool}
    (hs : M5iCornerShape C (cycShift (numIntervals_pos C) r0 t) k u5 adj_L adj_R)
    (in_m1_sel st1_is_2 : Bool) (qb_ext : ℕ)
    (hqb : in_m1_sel = true →
      (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) \ {ivP C (cycShift (numIntervals_pos C) r0 t) 0, ivP C (cycShift (numIntervals_pos C) r0 t) 1, ivQ C (cycShift (numIntervals_pos C) r0 t) 1}).card ≤ qb_ext)
    (L4_ge_2 M_ge_2 st3 : Bool) :
    ∃ (q1 : ℕ) (qsL : List ℕ) (q_ext_k qR1_ext : ℕ) (qsR : List ℕ) (F' : Frontier M),
      q1 ≤ 3 ∧
      qsL.length = k ∧ (∀ q ∈ qsL, q ≤ 3) ∧ q_ext_k ≤ 4 ∧
      (dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 1)) (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 2)) = 1 → q_ext_k ≤ 3) ∧ qR1_ext ≤ 4 ∧
      qsR.length + k + 5 = intLen C (cycShift (numIntervals_pos C) r0 t) ∧ (∀ q ∈ qsR, q ≤ 3) ∧
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F') ∧
      SoundJuncPool (.std F')
        (.std (poolExtractRunToFrontier M_ge_2 false false (false && decide (qsR.length = 0))
          false st3 false 0
          (poolV10Cols false qsR
            (poolM5iCorner L4_ge_2 adj_L adj_R false qsL q_ext_k qR1_ext
              (poolInitRunFromM1 in_m1_sel false st1_is_2 q1 qb_ext P))))) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') :=
  m5i_winInv2_step_m1_std hg hcf ht hnm1 hcov hP hinv hem2 (mkM5iCornerGeom_unconditional hg hcf ht hnm1 hs) in_m1_sel st1_is_2 qb_ext hqb L4_ge_2 M_ge_2 st3


/-- The monotone m5i executor with processed-set separation discharged. -/
theorem m5i_winInv2_step_m1_m1In_geom {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht1 : t + 1 < rule.nodes.length)
    (hm1_next : (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true)
    {Fm : M1OutFrontier M} {P : List DP14} {em_in : Nat}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.m1 Fm))
    {k : ℕ} {u5 : Plane} {adj_L adj_R : Bool}
    (hs : M5iCornerShape C (cycShift (numIntervals_pos C) r0 t) k u5 adj_L adj_R)
    (in_m1_sel st1_is_2 : Bool) (qb_ext : ℕ)
    (hqb : in_m1_sel = true →
      (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) \ {ivP C (cycShift (numIntervals_pos C) r0 t) 0, ivP C (cycShift (numIntervals_pos C) r0 t) 1, ivQ C (cycShift (numIntervals_pos C) r0 t) 1}).card ≤ qb_ext)
    (L4_ge_2 M_ge_2 : Bool) :
    ∃ (q1 : ℕ) (qsL : List ℕ) (q_ext_k qR1_ext : ℕ) (qsR : List ℕ) (Fmi' : M1InFrontier M),
      q1 ≤ 3 ∧
      qsL.length = k ∧ (∀ q ∈ qsL, q ≤ 3) ∧ q_ext_k ≤ 4 ∧
      (dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 1)) (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 2)) = 1 → q_ext_k ≤ 3) ∧ qR1_ext ≤ 4 ∧
      qsR.length + k + 5 = intLen C (cycShift (numIntervals_pos C) r0 t) ∧ (∀ q ∈ qsR, q ≤ 3) ∧
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In Fmi') ∧
      SoundJuncPool (.m1In Fmi')
        (.std (poolExtractRunToM1In M_ge_2 false false (false && decide (qsR.length = 0))
          false true
          (poolV10Cols false qsR
            (poolM5iCorner L4_ge_2 adj_L adj_R false qsL q_ext_k qR1_ext
              (poolInitRunFromM1 in_m1_sel false st1_is_2 q1 qb_ext P))))) ∧
      WinInv2 C nodeGeom r0 rule 2 (t + 1) (.m1In Fmi') :=
  m5i_winInv2_step_m1_m1In hg hcf ht hnm1 ht1 hm1_next hcov hP hinv (mkM5iCornerGeom_unconditional hg hcf ht hnm1 hs) in_m1_sel st1_is_2 qb_ext hqb L4_ge_2 M_ge_2


/-- The first apex needs only its left degree-four flank to bound charged neighbors. -/
theorem single_col_apex_charged_le_three {M : MinimalCounterexample19_72}
    (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (hT : intTEff C r ≤ 5 * Real.pi / 6) (hD : 2 ≤ intLen C r)
    (hdeg1 : (unitNbs M.X (ivP C r 1)).card = 4)
    (ht0 : isTriEdge M.X C (intVert C r 0))
    (ht1 : isTriEdge M.X C (intVert C r 1))
    {A : Finset Plane} (hp1 : ivP C r 1 ∉ A) (hp2 : ivP C r 2 ∉ A)
    (hq0 : ivQ C r 0 ∉ A) : (unitNbs M.X (ivQ C r 1) ∩ A).card ≤ 3 := by
  classical
  have hf := deg4_tri_tri_unitNbs C (intVert C r 1) hdeg1
    (by rw [prev_intVert_succ]; exact ht0) ht1
  rw [prev_intVert_succ, next_intVert] at hf
  have hnb : unitNbs M.X (ivP C r 1) = {ivP C r 0, ivP C r 2, ivQ C r 0, ivQ C r 1} :=
    hf.2.2.2.2.2.2.2
  have hed : dist (ivP C r 1) (ivP C r 2) = 1 := by
    have h := C.edge_dist_one (intVert C r 1); rwa [intVert_next] at h
  have hpd := qInt_dists hed
  have hp12 : ivP C r 1 ≠ ivP C r 2 := ne_of_apply_ne (dist (ivP C r 1)) (by rw [hed, dist_self]; norm_num)
  have hn1 : ivP C r 1 ∈ unitNbs M.X (ivQ C r 1) :=
    Finset.mem_filter.mpr ⟨C.mem_X _, by rw [dist_comm]; exact hpd.1⟩
  have hn2 : ivP C r 2 ∈ unitNbs M.X (ivQ C r 1) :=
    Finset.mem_filter.mpr ⟨C.mem_X _, by rw [dist_comm]; exact hpd.2⟩
  have h6 := M.deg_le_six (ivQ_mem_X C r ht1)
  let B := unitNbs M.X (ivQ C r 1) ∩ A
  have hB : B ⊆ unitNbs M.X (ivQ C r 1) := Finset.inter_subset_left
  have hp1B : ivP C r 1 ∉ B := fun h => hp1 (Finset.mem_inter.mp h).2
  have hp2B : ivP C r 2 ∉ B := fun h => hp2 (Finset.mem_inter.mp h).2
  have hc := Finset.card_le_card (Finset.insert_subset hn1 (Finset.insert_subset hn2 hB))
  rw [Finset.card_insert_of_notMem (by simp [hp12, hp1B]), Finset.card_insert_of_notMem hp2B] at hc
  by_cases hd6 : (unitNbs M.X (ivQ C r 1)).card = 6
  · have hsub : unitNbs M.X (ivP C r 1) ⊆ {ivQ C r 1, ivP C r 0, ivQ C r 0, ivP C r 2} := by
      rw [hnb]; intro x hx; simpa only [Finset.mem_insert, Finset.mem_singleton, or_comm, or_left_comm, or_assoc] using hx
    have hneq : dist (ivQ C r 1) (ivP C r 0) ≠ 1 := by
      rw [dist_comm]; exact (interval_p_q_dist_gt_one_right C r hT (by omega : 0 + 1 ≤ 1) (by omega)).2.1
    have hdq := GeomPentagon.apex_deg6_forces_adj_q M.hX hn1 hsub hneq hd6
    have hnq : ivQ C r 0 ∈ unitNbs M.X (ivQ C r 1) := Finset.mem_filter.mpr ⟨ivQ_mem_X C r ht0, hdq⟩
    have hqB : ivQ C r 0 ∉ B := fun h => hq0 (Finset.mem_inter.mp h).2
    have hc3 := Finset.card_le_card (Finset.insert_subset hnq (Finset.insert_subset hn1 (Finset.insert_subset hn2 hB)))
    rw [Finset.card_insert_of_notMem (by simp [show ivQ C r 0 ≠ ivP C r 1 from hf.2.2.1,
      show ivQ C r 0 ≠ ivP C r 2 from hf.2.2.2.1, hqB]),
      Finset.card_insert_of_notMem (by simp [hp12, hp1B]), Finset.card_insert_of_notMem hp2B] at hc3
    change B.card ≤ 3
    omega
  · change B.card ≤ 3
    omega


private lemma initStep_charged_iff {M : MinimalCounterexample19_72} {F : Frontier M}
    {a b c : Bool} {qe : Nat} (S : RunInitStep F a b c qe)
    (hb : b = true ∨ F.qCur = none) (v : Plane) :
    v ∈ S.nextFrontier.charged ↔
      (v = S.qNew ∨ v = F.pCur ∨ (c = false ∧ F.sCur = some v) ∨ v ∈ F.charged) ∧
        S.r1 ≠ some v := by
  classical
  show v ∈ initStep1Charged F S.qNew b c \ insOpt S.r1 ∅ ↔ _
  unfold initStep1Charged
  rcases hb with rfl | hq
  · cases c <;> simp [mem_insOpt_iff]
  · cases b <;> cases c <;> simp [mem_insOpt_iff, hq]


/-- Single-column entry with no degree or triangle requirement beyond column one. -/
theorem corner_single_init_std {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {F : Frontier M} {P : List DP13} (Wx : Finset Plane)
    (hcov : FrontierCov C F (intVert C r 0)) (hP : SoundPool13 F P)
    (hpre : F.preSet = ∅)
    (hD : 2 ≤ intLen C r)
    (hdeg0 : (unitNbs M.X (ivP C r 0)).card = 3)
    (hdeg1 : (unitNbs M.X (ivP C r 1)).card = 4)
    (htri : ∀ j, j < 2 → isTriEdge M.X C (intVert C r j))
    (hp1 : ivP C r 1 ∉ F.proc ∧ ivP C r 1 ∉ F.charged ∧
      ∀ x ∈ F.proc, dist x (ivP C r 1) = 1 → x = F.pCur)
    (hq0 : ivQ C r 0 ∉ F.proc ∧
      (F.qCur = none → ivQ C r 0 ∉ F.charged ∧ ∀ x ∈ F.proc, dist x (ivQ C r 0) = 1 → x = F.pCur))
    (hdeepP : ∀ j, 2 ≤ j → j ≤ 2 →
      ivP C r j ∉ F.charged ∧ ∀ x ∈ F.proc, dist x (ivP C r j) ≠ 1 ∧ x ≠ ivP C r j)
    (hdeepQ : ∀ j, 1 ≤ j → j < 2 →
      ivQ C r j ∉ F.charged ∧ ∀ x ∈ F.proc, dist x (ivQ C r j) ≠ 1 ∧ x ≠ ivQ C r j)
    (r1 : Option Plane)
    (hs : ∀ u, F.sCur = some u →
      u ∉ Wx ∧ u ≠ ivQ C r 0 ∧ u ∉ runFutureSet C r 2 0)
    (hr1_s : ∀ u, r1 = some u → F.sCur = some u)
    (hr1_none : r1 = none → ∀ u, F.sCur = some u → dist (ivQ C r 1) u ≠ 1) :
    ∃ (q_ext1 : ℕ) (F1 : RunFrontier M), q_ext1 ≤ 3 ∧
      F1.proc = insert (ivP C r 1) (insert (ivQ C r 1) F.proc) ∧
      F1.rCur = r1 ∧
      F1.pPrev = ivP C r 1 ∧ F1.qPrev = ivQ C r 1 ∧
      F1.tPrev = none ∧ F1.sPrev = none ∧ F1.rNext = none ∧
      RunFrontierCov C F1 (intVert C r 1) ∧
      RunCompl F1 (insert (ivQ C r 0) (Wx ∪ runFutureSet C r 2 0)) ∧
      SoundPool10 F1
        (poolInitRunFromFrontier F.qCur.isSome F.qCur.isSome r1.isSome q_ext1 P) := by
  classical
  have hpCur : F.pCur = ivP C r 0 := hcov.hpCur
  have htri0 := htri 0 (by omega)
  have htri1 := htri 1 (by omega)
  obtain ⟨-, -, -, -, hnb0'⟩ := deg3_unitNbs_of_tri_out C (intVert C r 0) hdeg0 htri0
  have hnb0 : unitNbs M.X (ivP C r 0) =
      {C.poly.v (C.poly.prev (intVert C r 0)), ivP C r 1, ivQ C r 0} := by
    have h := hnb0'; rw [next_intVert] at h; exact h
  have hframe := deg4_tri_tri_unitNbs C (intVert C r 1) hdeg1
    (by rw [prev_intVert_succ]; exact htri0) htri1
  rw [prev_intVert_succ, next_intVert] at hframe
  have hnb1 : unitNbs M.X (ivP C r 1) = {ivP C r 0, ivP C r 2, ivQ C r 0, ivQ C r 1} :=
    hframe.2.2.2.2.2.2.2
  have hQ1_X : ivQ C r 1 ∈ M.X := ivQ_mem_X C r htri1
  have hQ0_X : ivQ C r 0 ∈ M.X := ivQ_mem_X C r htri0
  have hQ0_Q1 : ivQ C r 0 ≠ ivQ C r 1 := hframe.1
  have hP1_Q0 : ivP C r 1 ≠ ivQ C r 0 := hframe.2.2.1.symm
  have hP1_Q1 : ivP C r 1 ≠ ivQ C r 1 := hframe.2.2.2.2.2.1.symm
  have hq_shared : ∀ q, F.qCur = some q → q = ivQ C r 0 := by
    intro q hq
    obtain ⟨htin, hqe⟩ := hcov.hq_tri q hq
    have h := (tri_deg3_shared_apex M.hX C (intVert C r 0) hdeg0 htin htri0).1
    rw [next_intVert] at h
    rw [hqe, h]
  have hP1f0 : ivP C r 1 ∈ runFutureSet C r 2 0 :=
    ivP_mem_runFutureSet C r le_rfl (by omega)
  have hP2f0 : ivP C r 2 ∈ runFutureSet C r 2 0 :=
    ivP_mem_runFutureSet C r (by omega) (by omega)
  have hQ1f0 : ivQ C r 1 ∈ runFutureSet C r 2 0 :=
    ivQ_mem_runFutureSet C r le_rfl (by omega) htri1
  -- the pending flank is not adjacent to `p_1`, `p_2`
  have hu_p1 : ∀ u, F.sCur = some u → dist (ivP C r 1) u ≠ 1 := by
    intro u hu hd
    have hsub := F.hs_sub u hu
    have hmem : u ∈ unitNbs M.X (ivP C r 1) := Finset.mem_filter.mpr ⟨hsub.1, hd⟩
    rw [hnb1] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h
    · exact hsub.2.1 (by rw [h, ← hpCur]; exact F.hp_mem)
    · exact (hs u hu).2.2 (by rw [h]; exact hP2f0)
    · exact (hs u hu).2.1 h
    · exact (hs u hu).2.2 (by rw [h]; exact hQ1f0)
  -- complement charging outside `W`
  let W : Finset Plane := insert (ivQ C r 0) (Wx ∪ runFutureSet C r 2 0)
  have hWfut : ∀ {y}, y ∈ runFutureSet C r 2 0 → y ∈ W :=
    fun h => Finset.mem_insert_of_mem (Finset.mem_union_right _ h)
  have hWWx : ∀ {y}, y ∈ Wx → y ∈ W :=
    fun h => Finset.mem_insert_of_mem (Finset.mem_union_left _ h)
  have hpCurW : unitNbs M.X F.pCur ⊆ W ∪ F.charged ∪ F.deferred := by
    intro v hv
    rw [hpCur, hnb0] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hcov.hpPrev_ch)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hWfut hP1f0))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
  obtain ⟨F', hproc, hch, hpC, hqC, hsC, -, hcov', hP', hcompl'⟩ :=
    outer_complCharge13 C hcov hP hpre W hpCurW
  have hW_notch : ∀ y ∈ W, y ∉ F.charged → y ∉ F'.charged := by
    intro y hyW hyc hy'
    rw [hch] at hy'
    rcases Finset.mem_union.mp hy' with h | h
    · exact hyc h
    · exact (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ hyW)))
  have hch_mono : ∀ {y}, y ∈ F.charged → y ∈ F'.charged := fun h => by
    rw [hch]; exact Finset.mem_union_left _ h
  have hpC' : F'.pCur = ivP C r 0 := by rw [hpC, hpCur]
  have hs' : ∀ u, F'.sCur = some u → F.sCur = some u := fun u h => by rw [← hsC]; exact h
  have hu_notch' : ∀ u, F.sCur = some u → u ∉ F'.charged :=
    fun u h => (F'.hs_sub u (by rw [hsC]; exact h)).2.2
  have hQ0_notch : ivQ C r 0 ∉ F'.charged := by
    cases hq : F.qCur with
    | none => exact hW_notch _ (Finset.mem_insert_self _ _) (hq0.2 hq).1
    | some q =>
      have hqe := hq_shared q hq
      have := (F'.hq_sub q (by rw [hqC, hq])).2.2
      rwa [hqe] at this
  have hP1_notch : ivP C r 1 ∉ F'.charged := hW_notch _ (hWfut hP1f0) hp1.2.1
  have hP2_notch : ivP C r 2 ∉ F'.charged :=
    hW_notch _ (hWfut hP2f0) (hdeepP 2 le_rfl (by omega)).1
  have hQ1_notch : ivQ C r 1 ∉ F'.charged :=
    hW_notch _ (hWfut hQ1f0) (hdeepQ 1 le_rfl (by omega)).1
  have hQ1_notproc : ivQ C r 1 ∉ F.proc := fun h =>
    ((hdeepQ 1 le_rfl (by omega)).2 _ h).2 rfl
  -- the init step
  let qe : ℕ := (unitNbs M.X (ivQ C r 1) ∩ (F'.charged \ insOpt r1 ∅)).card
  let S : RunInitStep F' F.qCur.isSome F.qCur.isSome r1.isSome qe :=
    { p1 := ivP C r 1
      q1 := ivQ C r 1
      qNew := ivQ C r 0
      r1 := r1
      hprevq := by rw [hqC]
      hmerge_eq := by
        intro h
        obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp h
        rw [hqC, hq, hq_shared q hq]
      hr1_eq := rfl
      hr1_merge_s := by
        intro h u hu
        obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.mp h
        have h2 := (hr1_s u' hu')
        rw [hs' u hu] at h2
        rw [hu']; exact h2.symm
      hp1_X := C.mem_X _
      hq1_X := hQ1_X
      hqNew_X := hQ0_X
      hp1_fresh :=
        ⟨by rw [hproc]; exact hp1.1, hP1_notch, hP1_Q0,
          (fun q hq => by rw [hqC] at hq; rw [hq_shared q hq]; exact hP1_Q0.symm),
          (fun u hu h => (hs u (hs' u hu)).2.2 (by rw [h]; exact hP1f0))⟩
      hq1_fresh :=
        ⟨by rw [hproc]; exact hQ1_notproc, hQ1_notch, hP1_Q1.symm, hQ0_Q1.symm,
          (fun q hq => by rw [hqC] at hq; rw [hq_shared q hq]; exact hQ0_Q1),
          (fun u hu h => (hs u (hs' u hu)).2.2 (by rw [h]; exact hQ1f0))⟩
      hp1_only_p := by
        intro x hx hd
        rw [hproc] at hx
        rw [hpC]; exact hp1.2.2 x hx hd
      hq1_no_proc := by
        intro x hx
        rw [hproc] at hx
        exact ((hdeepQ 1 le_rfl (by omega)).2 x hx).1
      hp1_ext := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv
        obtain ⟨hnb, hc⟩ := Finset.mem_inter.mp hv
        have hc' : v ∈ F'.charged := (Finset.mem_sdiff.mp hc).1
        rw [hnb1] at hnb
        simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
        rcases hnb with rfl | rfl | rfl | rfl
        · exact F'.hp_not_ch (hpC' ▸ hc')
        · exact hP2_notch hc'
        · exact hQ0_notch hc'
        · exact hQ1_notch hc'
      hq1_ext := le_refl _
      hqOld_not_p1q1 := by
        intro h q hq
        rw [hqC] at hq
        rw [hq] at h; cases h
      hsCur_not_p1q1 := by
        intro h u hu
        have hn : r1 = none := by
          cases hr : r1 with
          | none => rfl
          | some x => rw [hr] at h; cases h
        exact ⟨hu_p1 u (hs' u hu), hr1_none hn u (hs' u hu)⟩
      hqNew_nbs := by
        intro h x hx hd
        have hn : F.qCur = none := by
          cases hq : F.qCur with
          | none => rfl
          | some q => rw [hq] at h; cases h
        rw [hproc] at hx
        rw [hpC]; exact (hq0.2 hn).2 x hx hd
      hr1_spec := by
        intro u hu
        have hsu := (hr1_s u hu)
        have hsub := F.hs_sub u hsu
        refine ⟨hsub.1, fun hm => ?_, fun x hx hd => ?_⟩
        · simp only [Finset.mem_insert] at hm
          rcases hm with h | h | h
          · exact (hs u hsu).2.2 (by rw [h]; exact hP1f0)
          · exact (hs u hsu).2.2 (by rw [h]; exact hQ1f0)
          · rw [hproc] at h; exact hsub.2.1 h
        · simp only [Finset.mem_insert] at hx
          rcases hx with h | h | h
          · rw [h] at hd; exact absurd hd (hu_p1 u hsu)
          · exact Or.inl h
          · exact Or.inr ⟨h, Or.inl (by rw [hsC]; exact hsu)⟩ }
  have hb : F.qCur.isSome = true ∨ F'.qCur = none := by
    rw [hqC]; cases F.qCur <;> simp
  have hch1 := initStep_charged_iff S hb
  have hch1_mp : ∀ {v}, v ∈ S.nextFrontier.charged →
      v = ivQ C r 0 ∨ v = F'.pCur ∨ F.sCur = some v ∨ v ∈ F'.charged := by
    intro v h
    rcases ((hch1 v).mp h).1 with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl (hs' v h.2)))
    · exact Or.inr (Or.inr (Or.inr h))
  have hch1_of : ∀ {v}, (v = ivQ C r 0 ∨ v = F'.pCur ∨ v ∈ F'.charged) →
      v ∈ S.nextFrontier.charged := by
    intro v h
    refine (hch1 v).mpr ⟨?_, fun hr => ?_⟩
    · rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
    · have hr' : r1 = some v := hr
      have hsv := (hr1_s v hr')
      rcases h with h | h | h
      · exact (hs v hsv).2.1 h
      · exact (F.hs_sub v hsv).2.1 (by rw [h, hpC]; exact F.hp_mem)
      · exact hu_notch' v hsv h
  have hproc1 : S.nextFrontier.proc = insert (ivP C r 1) (insert (ivQ C r 1) F.proc) := by
    show insert (ivP C r 1) (insert (ivQ C r 1) F'.proc) = _
    rw [hproc]
  have hdefP : ivP C r 1 ∈ runDeferred S.nextFrontier :=
    (mem_runDeferred_iff S.nextFrontier _).mpr (Or.inl rfl)
  have hpCur_cov1 : unitNbs M.X F'.pCur ⊆ S.nextFrontier.charged ∪ runDeferred S.nextFrontier := by
    intro v hv
    rw [hpC', hnb0] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact Finset.mem_union_left _ (hch1_of (Or.inr (Or.inr (hch_mono hcov.hpPrev_ch))))
    · exact Finset.mem_union_right _ hdefP
    · exact Finset.mem_union_left _ (hch1_of (Or.inl rfl))
  obtain ⟨hcov1, hP1⟩ := outer_initRunFromFrontier_cov C hcov' hP' S
    (by rw [next_intVert]) (fun h => S.hmerge_eq h) hpCur_cov1
  rw [next_intVert] at hcov1
  have hc1 : RunCompl S.nextFrontier W := runCompl_init S hcompl'
  refine ⟨qe, S.nextFrontier, ?_, hproc1, rfl, rfl, rfl, rfl, rfl, rfl, hcov1, hc1, hP1⟩
  exact single_col_apex_charged_le_three C r hT hD hdeg1 htri0 htri1
    (fun h => hP1_notch (Finset.mem_sdiff.mp h).1)
    (fun h => hP2_notch (Finset.mem_sdiff.mp h).1)
    (fun h => hQ0_notch (Finset.mem_sdiff.mp h).1)

private lemma m1InitStep_charged_iff {M : MinimalCounterexample19_72} {F : M1OutFrontier M}
    {a c : Bool} {qe qb : Nat} (S : M1RunInitStep F a false c qe qb)
    (hr1 : S.r1 = none) (v : Plane) :
    v ∈ S.nextFrontier.charged ↔
      v = S.qB ∨ v = F.pCur ∨ F.qLeft = some v ∨ v ∈ F.charged := by
  classical
  show v ∈ insert S.qB (insert F.pCur (insOpt F.qLeft F.charged)) \ insOpt S.r1 ∅ ↔ _
  rw [hr1]
  simp [mem_insOpt_iff]


/-- Single-column entry from M1, without a clean second column. -/
theorem corner_single_init_m1 {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {F : M1OutFrontier M} {P : List DP14} (Wx : Finset Plane)
    (hcov : M1OutCov C F (intVert C r 0)) (hP : SoundPoolM1Out F P)
    (hD : 2 ≤ intLen C r)
    (hdeg0 : (unitNbs M.X (ivP C r 0)).card = 3)
    (hdeg1 : (unitNbs M.X (ivP C r 1)).card = 4)
    (htri : ∀ j, j < 2 → isTriEdge M.X C (intVert C r j))
    (hp1 : ivP C r 1 ∉ F.proc ∧ ivP C r 1 ∉ F.charged ∧
      ∀ x ∈ F.proc, dist x (ivP C r 1) = 1 → x = F.pCur)
    (hq0 : ivQ C r 0 ∉ F.proc ∧ ivQ C r 0 ∉ F.charged ∧
      ∀ x ∈ F.proc, dist x (ivQ C r 0) = 1 → x = F.pCur ∨ F.qLeft = some x)
    (hdeepP : ∀ j, 2 ≤ j → j ≤ 2 →
      ivP C r j ∉ F.charged ∧ ∀ x ∈ F.proc, dist x (ivP C r j) ≠ 1 ∧ x ≠ ivP C r j)
    (hdeepQ : ∀ j, 1 ≤ j → j < 2 →
      ivQ C r j ∉ F.charged ∧ ∀ x ∈ F.proc, dist x (ivQ C r j) ≠ 1 ∧ x ≠ ivQ C r j)
    (hqL : ∀ q, F.qLeft = some q →
      q ≠ ivQ C r 0 ∧ q ∉ Wx ∧ q ∉ runFutureSet C r 2 0 ∧
      dist (ivP C r 1) q ≠ 1 ∧ dist (ivQ C r 1) q ≠ 1)
    (hWx_sep : ∀ y ∈ Wx,
      (∀ j, j + 2 ≤ 2 → dist (ivQ C r j) y ≠ 1 ∧ ivQ C r j ≠ y) ∧
      (∀ j, j ≤ 2 → ivP C r j ≠ y))
    (in_m1_sel st1_is_2 : Bool) (qb_ext : ℕ)
    (hqb : in_m1_sel = true →
      (unitNbs M.X (ivQ C r 0) \ {ivP C r 0, ivP C r 1, ivQ C r 1}).card ≤ qb_ext) :
    ∃ (q_ext1 : ℕ) (F1 : RunFrontier M), q_ext1 ≤ 3 ∧
      F1.proc = insert (ivP C r 1) (insert (ivQ C r 1) (insert (ivQ C r 0) F.proc)) ∧
      F1.rCur = none ∧
      F1.pPrev = ivP C r 1 ∧ F1.qPrev = ivQ C r 1 ∧
      F1.tPrev = none ∧ F1.sPrev = none ∧ F1.rNext = none ∧
      RunFrontierCov C F1 (intVert C r 1) ∧
      RunCompl F1 (insert (ivQ C r 0) (Wx ∪ runFutureSet C r 2 0)) ∧
      SoundPool10 F1 (poolInitRunFromM1 in_m1_sel false st1_is_2 q_ext1 qb_ext P) := by
  classical
  have hpCur : F.pCur = ivP C r 0 := hcov.hpCur
  have htri0 := htri 0 (by omega)
  have htri1 := htri 1 (by omega)
  obtain ⟨-, -, -, -, hnb0'⟩ := deg3_unitNbs_of_tri_out C (intVert C r 0) hdeg0 htri0
  have hnb0 : unitNbs M.X (ivP C r 0) =
      {C.poly.v (C.poly.prev (intVert C r 0)), ivP C r 1, ivQ C r 0} := by
    have h := hnb0'; rw [next_intVert] at h; exact h
  have hframe := deg4_tri_tri_unitNbs C (intVert C r 1) hdeg1
    (by rw [prev_intVert_succ]; exact htri0) htri1
  rw [prev_intVert_succ, next_intVert] at hframe
  have hnb1 : unitNbs M.X (ivP C r 1) = {ivP C r 0, ivP C r 2, ivQ C r 0, ivQ C r 1} :=
    hframe.2.2.2.2.2.2.2
  have hQ1_X : ivQ C r 1 ∈ M.X := ivQ_mem_X C r htri1
  have hQ0_X : ivQ C r 0 ∈ M.X := ivQ_mem_X C r htri0
  have hQ0_Q1 : ivQ C r 0 ≠ ivQ C r 1 := hframe.1
  have hP1_Q0 : ivP C r 1 ≠ ivQ C r 0 := hframe.2.2.1.symm
  have hP1_Q1 : ivP C r 1 ≠ ivQ C r 1 := hframe.2.2.2.2.2.1.symm
  have hP1f0 : ivP C r 1 ∈ runFutureSet C r 2 0 :=
    ivP_mem_runFutureSet C r le_rfl (by omega)
  have hP2f0 : ivP C r 2 ∈ runFutureSet C r 2 0 :=
    ivP_mem_runFutureSet C r (by omega) (by omega)
  have hQ1f0 : ivQ C r 1 ∈ runFutureSet C r 2 0 :=
    ivQ_mem_runFutureSet C r le_rfl (by omega) htri1
  -- complement charging outside `W`
  let W : Finset Plane := insert (ivQ C r 0) (Wx ∪ runFutureSet C r 2 0)
  have hWfut : ∀ {y}, y ∈ runFutureSet C r 2 0 → y ∈ W :=
    fun h => Finset.mem_insert_of_mem (Finset.mem_union_right _ h)
  have hWWx : ∀ {y}, y ∈ Wx → y ∈ W :=
    fun h => Finset.mem_insert_of_mem (Finset.mem_union_left _ h)
  obtain ⟨F', hproc, hch, hpC, hqC, -, hcov', hP', hcompl'⟩ := outer_complChargeM1Out C hcov hP W
  have hW_notch : ∀ y ∈ W, y ∉ F.charged → y ∉ F'.charged := by
    intro y hyW hyc hy'
    rw [hch] at hy'
    rcases Finset.mem_union.mp hy' with h | h
    · exact hyc h
    · exact (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ hyW)))
  have hpC' : F'.pCur = ivP C r 0 := by rw [hpC, hpCur]
  have hQ0_notch : ivQ C r 0 ∉ F'.charged := hW_notch _ (Finset.mem_insert_self _ _) hq0.2.1
  have hP1_notch : ivP C r 1 ∉ F'.charged := hW_notch _ (hWfut hP1f0) hp1.2.1
  have hP2_notch : ivP C r 2 ∉ F'.charged :=
    hW_notch _ (hWfut hP2f0) (hdeepP 2 le_rfl (by omega)).1
  have hQ1_notch : ivQ C r 1 ∉ F'.charged :=
    hW_notch _ (hWfut hQ1f0) (hdeepQ 1 le_rfl (by omega)).1
  have hQ1_notproc : ivQ C r 1 ∉ F.proc := fun h =>
    ((hdeepQ 1 le_rfl (by omega)).2 _ h).2 rfl
  have hqL' : ∀ q, F'.qLeft = some q →
      q ≠ ivQ C r 0 ∧ q ∉ Wx ∧ q ∉ runFutureSet C r 2 0 ∧
      dist (ivP C r 1) q ≠ 1 ∧ dist (ivQ C r 1) q ≠ 1 :=
    fun q hq => hqL q (by rw [← hqC]; exact hq)
  -- the init step
  let qe : ℕ := (unitNbs M.X (ivQ C r 1) ∩ (F'.charged \ insOpt none ∅)).card
  let S : M1RunInitStep F' in_m1_sel false st1_is_2 qe qb_ext :=
    { p1 := ivP C r 1
      q1 := ivQ C r 1
      qB := ivQ C r 0
      r1 := none
      hp1_X := C.mem_X _
      hq1_X := hQ1_X
      hqB_X := hQ0_X
      hr1_eq := rfl
      hp1_fresh :=
        ⟨(by rw [hproc]; exact hp1.1), hP1_notch, hP1_Q0,
          (fun q hq h => (hqL' q hq).2.2.1 (by rw [h]; exact hP1f0))⟩
      hq1_fresh :=
        ⟨(by rw [hproc]; exact hQ1_notproc), hQ1_notch, hP1_Q1.symm, hQ0_Q1.symm,
          (fun q hq h => (hqL' q hq).2.2.1 (by rw [h]; exact hQ1f0))⟩
      hqB_fresh := ⟨(by rw [hproc]; exact hq0.1), hQ0_notch, (fun q hq => (hqL' q hq).1)⟩
      hp1_only_p := by
        intro x hx hd
        rw [hproc] at hx
        rw [hpC]; exact hp1.2.2 x hx hd
      hp1_ext := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv
        obtain ⟨hnb, hc⟩ := Finset.mem_inter.mp hv
        have hc' : v ∈ F'.charged := (Finset.mem_sdiff.mp hc).1
        rw [hnb1] at hnb
        simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
        rcases hnb with rfl | rfl | rfl | rfl
        · exact F'.hp_not_ch (hpC' ▸ hc')
        · exact hP2_notch hc'
        · exact hQ0_notch hc'
        · exact hQ1_notch hc'
      hp1_no_qL := fun q hq => (hqL' q hq).2.2.2.1
      hq1_no_proc := by
        intro x hx
        rw [hproc] at hx
        exact ((hdeepQ 1 le_rfl (by omega)).2 x hx).1
      hq1_ext := le_refl _
      hq1_no_qL := fun q hq => (hqL' q hq).2.2.2.2
      hqB_only_proc := by
        intro x hx hd
        rw [hproc] at hx
        rw [hpC, hqC]; exact hq0.2.2 x hx hd
      hqB_ext := fun h => by
        refine le_trans (Finset.card_le_card ?_) (hqb h)
        intro v hv
        obtain ⟨hnb, hc⟩ := Finset.mem_inter.mp hv
        have hc' : v ∈ F'.charged := (Finset.mem_sdiff.mp hc).1
        refine Finset.mem_sdiff.mpr ⟨hnb, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (rfl | rfl | rfl)
        · exact F'.hp_not_ch (hpC' ▸ hc')
        · exact hP1_notch hc'
        · exact hQ1_notch hc'
      hr1_spec := fun _ h => by cases h }
  have hch1 : ∀ v, v ∈ S.nextFrontier.charged ↔
      v = ivQ C r 0 ∨ v = F'.pCur ∨ F'.qLeft = some v ∨ v ∈ F'.charged :=
    m1InitStep_charged_iff S rfl
  have hproc1 : S.nextFrontier.proc =
      insert (ivP C r 1) (insert (ivQ C r 1) (insert (ivQ C r 0) F.proc)) := by
    show insert (ivP C r 1) (insert (ivQ C r 1) (insert (ivQ C r 0) F'.proc)) = _
    rw [hproc]
  have hdefP : ivP C r 1 ∈ runDeferred S.nextFrontier :=
    (mem_runDeferred_iff S.nextFrontier _).mpr (Or.inl rfl)
  have hdefQ : ivQ C r 1 ∈ runDeferred S.nextFrontier :=
    (mem_runDeferred_iff S.nextFrontier _).mpr (Or.inr (Or.inl rfl))
  have hpCur_cov1 : unitNbs M.X F'.pCur ⊆ S.nextFrontier.charged ∪ runDeferred S.nextFrontier := by
    intro v hv
    rw [hpC', hnb0] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact Finset.mem_union_left _ ((hch1 _).mpr (Or.inr (Or.inr (Or.inr hcov'.hpPrev_ch))))
    · exact Finset.mem_union_right _ hdefP
    · exact Finset.mem_union_left _ ((hch1 _).mpr (Or.inl rfl))
  have hqB_cov : unitNbs M.X S.qB ⊆ S.nextFrontier.charged ∪ runDeferred S.nextFrontier := by
    intro v hv
    have hvX : v ∈ M.X := (Finset.mem_filter.mp hv).1
    have hdv : dist (ivQ C r 0) v = 1 := (Finset.mem_filter.mp hv).2
    by_cases hvW : v ∈ W
    · rcases Finset.mem_insert.mp hvW with h | hvW
      · exact Finset.mem_union_left _ ((hch1 _).mpr (Or.inl h))
      rcases Finset.mem_union.mp hvW with hvW | hvW
      · exact absurd hdv ((hWx_sep v hvW).1 0 (by omega)).1
      obtain ⟨-, hj | hj⟩ := (mem_runFutureSet_iff C r _ 0).mp hvW
      · obtain ⟨j, h1, h2, rfl⟩ := hj
        by_cases hj1 : j = 1
        · subst hj1; exact Finset.mem_union_right _ hdefP
        · exact absurd hdv (by
            exact (interval_p_q_dist_gt_one_left C r hT (j₁ := 0) (by omega) (le_trans h2 hD)).2.1)
      · obtain ⟨j, h1, h2, rfl⟩ := hj
        by_cases hj1 : j = 1
        · subst hj1; exact Finset.mem_union_right _ hdefQ
        · omega
    · by_cases hvP : v ∈ F'.proc
      · rcases S.hqB_only_proc v hvP (by rw [dist_comm]; exact hdv) with h | h
        · exact Finset.mem_union_left _ ((hch1 _).mpr (Or.inr (Or.inl h)))
        · exact Finset.mem_union_left _ ((hch1 _).mpr (Or.inr (Or.inr (Or.inl h))))
      · rcases Finset.mem_union.mp (hcompl' v hvX hvW hvP) with hk | hnb
        · rcases Finset.mem_insert.mp hk with h | h
          · exact Finset.mem_union_left _ ((hch1 _).mpr (Or.inr (Or.inl h)))
          · rcases mem_insOpt_iff.mp h with h | h
            · exact Finset.mem_union_left _ ((hch1 _).mpr (Or.inr (Or.inr (Or.inl h))))
            · exact Finset.mem_union_left _ ((hch1 _).mpr (Or.inr (Or.inr (Or.inr h))))
        · exact hpCur_cov1 hnb
  obtain ⟨hcov1, hP1⟩ := outer_initRunFromM1_cov C hcov' hP' S
    (by rw [next_intVert]) hpCur_cov1 hqB_cov
  rw [next_intVert] at hcov1
  have hc1 : RunCompl S.nextFrontier W := runCompl_initM1 S hcompl' hpCur_cov1
  refine ⟨qe, S.nextFrontier, ?_, hproc1, rfl, rfl, rfl, rfl, rfl, rfl, hcov1, hc1, hP1⟩
  exact single_col_apex_charged_le_three C r hT hD hdeg1 htri0 htri1
    (fun h => hP1_notch (Finset.mem_sdiff.mp h).1)
    (fun h => hP2_notch (Finset.mem_sdiff.mp h).1)
    (fun h => hQ0_notch (Finset.mem_sdiff.mp h).1)

/-- Exact L4=1 extraction, with an arbitrary actual upper flank reserved for the corner. -/
theorem single_col_extract_open6Compl {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    {F : RunFrontier M} {i : Fin C.poly.verts.length} {P : List DP10} {W : Finset Plane}
    (hcov : RunFrontierCov C F i) (hP : SoundPool10 F P) (hcompl : RunCompl F W)
    (ht : F.tPrev = none) (hs : F.sPrev = none) (hrn : F.rNext = none)
    (sM : Option Plane)
    (hsM : ∀ u, sM = some u → u ∈ M.X ∧ u ∉ F.proc ∧
      (∀ x ∈ F.proc, dist x u = 1 → x = F.qPrev ∨ u ∈ F.charged)) :
    ∃ F' : Open6Frontier M false,
      F'.proc = F.proc ∧ F'.pM = F.pPrev ∧ F'.qM = some F.qPrev ∧ F'.sM = sM ∧
      F'.charged = insOpt F.rCur F.charged \ insOpt sM ∅ ∧
      Open6Cov C F' i ∧ Open6Compl F' W ∧
      SoundPool6 F' (poolExtractRunToOpen6 false false sM.isSome F.rCur.isSome false P) := by
  classical
  obtain ⟨F', hp, hpm, hqm, hsm, hch, hc, hP'⟩ := extract_open6_charged C hcov hP sM
    (L4_ge_2 := false) (has_R_km2 := false) (has_L_km1 := F.rCur.isSome)
    (t_km2_ex := false) (has_R_km1 := sM.isSome)
    (by simp [hs]) (by simp) (by simp [ht]) rfl
    (fun u hu => ⟨(hsM u hu).1, (hsM u hu).2.1, fun x hx hd =>
      ((hsM u hu).2.2 x hx hd).elim Or.inl (fun h => Or.inr (Or.inr h))⟩)
    (fun u hu => by rw [hrn] at hu; cases hu)
    (fun u hu => by rw [ht] at hu; cases hu)
  simp only [ht, hs, insOpt] at hch
  refine ⟨F', hp, hpm, hqm, hsm, hch, hc, ?_, hP'⟩
  intro v hvX hvW hvp hvd
  have hp0 : v ∉ F.proc := by rwa [hp] at hvp
  have hs0 : sM ≠ some v := fun h => hvd (by
    apply (mem_open6Deferred_iff F' v).mpr
    exact Or.inr (Or.inr (hsm.trans h)))
  have hfinish : v ∈ insOpt F.rCur F.charged → v ∈ F'.charged := fun hv => by
    rw [hch]
    exact Finset.mem_sdiff.mpr ⟨hv, by
      change v ∉ insOpt sM ∅
      simp [mem_insOpt_iff, hs0]⟩
  rcases Finset.mem_union.mp (hcompl v hvX hvW hp0) with hv | hv
  · exact hfinish ((mem_insOpt_iff).mpr (Or.inr hv))
  · rcases (mem_runDeferred_iff F v).mp hv with hv | hv | hv | hv | hv | hv
    · exact False.elim (hvd ((mem_open6Deferred_iff F' v).mpr (Or.inl (hv.trans hpm.symm))))
    · exact False.elim (hvd ((mem_open6Deferred_iff F' v).mpr
        (Or.inr (Or.inl (hqm.trans (congrArg some hv.symm))))))
    · rw [ht] at hv; cases hv
    · rw [hs] at hv; cases hv
    · exact hfinish ((mem_insOpt_iff).mpr (Or.inl hv))
    · rw [hrn] at hv; cases hv

/-- Direct right-side extraction with zero intervening column steps. -/
theorem corner_right_one_std {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {E m : ℕ} {F : RunFrontier M} {P : List DP10}
    (hinv : MergedTRunInv C nodeGeom r0 rule t E m ∅ F) (hP : SoundPool10 F P)
    (hE : E = m + 2) (hED : E = intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1))).card = 4)
    (htri0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) m))
    (htri1 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 1)))
    (sM : Option Plane) (leave_s : Bool)
    (hsM : ∀ sm, sM = some sm →
      sm ∈ F.charged ∧ sm ∉ F.proc ∧ sm ≠ ivP C (cycShift (numIntervals_pos C) r0 t) (m + 3) ∧ dist (ivQ C (cycShift (numIntervals_pos C) r0 t) m) sm = 1)
    (has_L_M : Bool) (hs : F.sPrev = none) (htp : F.tPrev = none)
    (hr_eq : F.rCur.isSome = has_L_M)
    {em_out : Nat} (hem2 : em_out ≠ 2)
    (hem1 : em_out ≠ 1 → leave_s = false ∨ sM = none) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F') ∧
      SoundJuncPool (.std F')
        (.std (poolExtractRunToFrontier false false sM.isSome has_L_M false false
          leave_s 0 P)) ∧
      WinInv2 C nodeGeom r0 rule em_out (t + 1) (.std F') := by
  have h := mergedT_extract_std_gen hg hcf ht hnm1 hinv hP hE hED hdeg1 htri0 htri1
    sM leave_s hsM false false has_L_M false
    (by simp [hs]) (by simpa [htp] using hr_eq) hem2 hem1
  simpa only [htp, Option.isSome_none] using h

/-- Direct right-side extraction with zero intervening column steps. -/
theorem corner_right_one_m1In {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht1 : t + 1 < rule.nodes.length)
    (hm1_next : (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true)
    {E m : ℕ} {F : RunFrontier M} {P : List DP10}
    (hinv : MergedTRunInv C nodeGeom r0 rule t E m ∅ F) (hP : SoundPool10 F P)
    (hE : E = m + 2) (hED : E = intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1))).card = 4)
    (htri0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) m))
    (htri1 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 1)))
    (sM : Option Plane)
    (hsM : ∀ sm, sM = some sm → sm ∈ F.charged ∧ sm ∉ F.proc)
    (has_L_M : Bool) (hs : F.sPrev = none) (htp : F.tPrev = none)
    (hr_eq : F.rCur.isSome = has_L_M)
    (hst3 :
      (∀ sm, sM = some sm → dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)) sm = 1) ∧
      (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)) ∩ insOpt sM F.charged).card ≤ 2) :
    ∃ Fmi' : M1InFrontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In Fmi') ∧
      SoundJuncPool (.m1In Fmi')
        (.std (poolExtractRunToM1In false false sM.isSome has_L_M false false P)) ∧
      WinInv2 C nodeGeom r0 rule 2 (t + 1) (.m1In Fmi') := by
  have h := mergedT_extract_m1In_gen hg ht hnm1 ht1 hm1_next hinv hP hE hED hdeg1 htri0 htri1
    sM hsM false false has_L_M false
    (by simp [hs]) (by simpa [htp] using hr_eq) (fun _ => hst3)
  simpa only [htp, Option.isSome_none] using h

private lemma mx_blockOf_succ (la t : Nat) : blockOf la (t + 1) = blockOf la t + 1 := by
  by_cases hla : la = 1 <;> simp [blockOf, hla]

private lemma mx_colStep_proc_iff {M : MinimalCounterexample19_72} {F : RunFrontier M}
    {a b c d e f g h i j : Bool} {te qe : Nat}
    (S : RunColStep F a b c d e f g h i j te qe) (htC : S.tCur = none) (v : Plane) :
    v ∈ S.nextFrontier.proc ↔ v = S.pK ∨ v = S.qK ∨ v ∈ F.proc := by
  classical
  show v ∈ DPRun.colNextProc F S.pK S.qK S.tCur ↔ _
  simp [DPRun.colNextProc, mem_insOpt_iff, htC]

private lemma mx_nonModeled_deep_p1 (blocks : List GeomBlockSpec) {i : Nat} (hi : i < blocks.length)
    (hnm : (blocks[i]'hi).isM1 = false) : NonModeledPair blocks i (i + 1) .deep .p1 := by
  unfold NonModeledPair
  have hbi : blocks.getD i defaultBlockSpec = blocks[i]'hi := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  simp only [↓reduceIte, hbi, hnm]
  cases (blocks.getD (i + 1) defaultBlockSpec).isM1 <;> simp


/-- Ownership of `p_j` (`j + 2 ≤ D`) by the current block. -/
private lemma mx_own_p {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {j : Nat} (hjD : j + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t)) :
    ∃ (i : Nat) (_hi : i < blockOf rule.la t + 1)
      (hbl : i < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length) (kL : EndKind),
      LeftEndpoint C (winBaseIdx C r0 rule.la)
        (winOffExt C r0 rule.la rule.nodes.length i)
        (winOffExt C r0 rule.la rule.nodes.length (i + 1))
        ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[i]'hbl) kL
        (ivP C (cycShift (numIntervals_pos C) r0 t) j) :=
  ⟨blockOf rule.la t, Nat.lt_succ_self _, blockOf_lt_length nodeGeom ht, .deep, interval_p_leftDeep hg ht hnm1 hjD⟩

/-- Ownership of `q_j` (`j + 2 ≤ D`) by the current block. -/
private lemma mx_own_q {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {j : Nat} (hjD : j + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (htri : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j)) :
    ∃ (i : Nat) (_hi : i < blockOf rule.la t + 1)
      (hbl : i < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length) (kL : EndKind),
      LeftEndpoint C (winBaseIdx C r0 rule.la)
        (winOffExt C r0 rule.la rule.nodes.length i)
        (winOffExt C r0 rule.la rule.nodes.length (i + 1))
        ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[i]'hbl) kL
        (ivQ C (cycShift (numIntervals_pos C) r0 t) j) :=
  ⟨blockOf rule.la t, Nat.lt_succ_self _, blockOf_lt_length nodeGeom ht, .deep,
    interval_q_leftDeep hg ht hnm1 hjD htri⟩


/-- The boundary vertex `p_{D+1}` just past the end junction of interval `t` is the `.p1`
`RightEndpoint` of the next block (whenever that block exists in the window). -/
private lemma mx_next_p1 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    {t : Nat} (ht : t < rule.nodes.length)
    (hnext : blockOf rule.la t + 1 < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length) :
    RightEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1 + 1))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t + 1]'hnext) .p1
      (ivP C (cycShift (numIntervals_pos C) r0 t)
        (intLen C (cycShift (numIntervals_pos C) r0 t) + 1)) := by
  have hstep := winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) ht
  have hoff : winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1) + 1 ≤
      winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1 + 1) := by
    by_cases h : t + 1 < rule.nodes.length
    · have h1 := winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) h
      rw [mx_blockOf_succ] at h1
      have h2 := intLen_pos C (cycShift (numIntervals_pos C) r0 (t + 1))
      omega
    · have ht1 : t + 1 = rule.nodes.length := by omega
      have hb : blockOf rule.la rule.nodes.length = blockOf rule.la t + 1 := by
        rw [← ht1, mx_blockOf_succ]
      have h1 := winOffExt_ra_succ C r0 rule.la rule.nodes.length
      rw [hb] at h1
      omega
  show RightEndpoint C _ _ _ _ .p1 (C.poly.v (intVert C _ _))
  rw [intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le
    (intLen C (cycShift (numIntervals_pos C) r0 t) + 1),
    show winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) +
        (intLen C (cycShift (numIntervals_pos C) r0 t) + 1) =
      winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1) + 1 from by omega]
  exact RightEndpoint.p1 hoff


private lemma mx_fut_rightEndpoint {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false) {E : ℕ}
    (hE : E ≤ intLen C (cycShift (numIntervals_pos C) r0 t)) {y : Plane}
    (hy : y ∈ runFutureSet C (cycShift (numIntervals_pos C) r0 t) E 0) :
    ∃ kR : EndKind, kR ≠ .q0 ∧
      RightEndpoint C (winBaseIdx C r0 rule.la)
        (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
        (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
        ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'(blockOf_lt_length nodeGeom ht))
        kR y := by
  obtain ⟨hyX, hj | hj⟩ := (mem_runFutureSet_iff C _ _ 0).mp hy
  · obtain ⟨j, hj1, hjE, rfl⟩ := hj
    by_cases h1 : j = 1
    · subst h1
      refine ⟨.p1, (by intro h; cases h), ?_⟩
      show RightEndpoint C _ _ _ _ .p1 (C.poly.v (intVert C _ 1))
      rw [intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le 1]
      exact RightEndpoint.p1 (ruleWindowGeom_block_len_pos hg (blockOf_lt_length nodeGeom ht))
    · exact ⟨.deep, (by intro h; cases h),
        interval_p_rightDeep hg ht hnm1 (by omega) (le_trans hjE hE)⟩
  · obtain ⟨j, hj1, hjE, rfl⟩ := hj
    have htri : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j) := by
      show qInt (C.poly.v (intVert C _ j)) (C.poly.v (C.poly.next (intVert C _ j))) ∈ M.X
      rw [next_intVert]; exact hyX
    exact ⟨.deep, (by intro h; cases h),
      interval_q_rightDeep hg ht hnm1 (by omega) (lt_of_lt_of_le hjE hE) htri⟩

private lemma mx_fut_mem_futureSel {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false) {E : ℕ}
    (hE : E ≤ intLen C (cycShift (numIntervals_pos C) r0 t)) {y : Plane}
    (hy : y ∈ runFutureSet C (cycShift (numIntervals_pos C) r0 t) E 0) :
    y ∈ futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t) := by
  obtain ⟨kR, -, hR⟩ := mx_fut_rightEndpoint hg ht hnm1 hE hy
  exact (mem_futureSelSet_iff C _ _ _ _).mpr
    ⟨((mem_runFutureSet_iff C _ _ 0).mp hy).1, _, blockOf_lt_length nodeGeom ht, kR, le_rfl, hR⟩

/-- The extended reserved set `cleanWx ∪ R` (`R` = deep right endpoints of the current block)
consists of future-selectable vertices. -/
private lemma mx_Wx_mem_futureSel {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    {t : Nat} (ht : t < rule.nodes.length) {R : Finset Plane}
    (hR : ∀ y ∈ R, y ∈ M.X ∧ RightEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'(blockOf_lt_length nodeGeom ht))
      .deep y) {y : Plane}
    (hy : y ∈ cleanWx C nodeGeom r0 rule t ∪ R) :
    y ∈ futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t) := by
  classical
  rcases Finset.mem_union.mp hy with hy | hy
  · obtain ⟨hnext, hye⟩ := mem_cleanWx_iff.mp hy
    rw [hye]
    exact (mem_futureSelSet_iff C _ _ _ _).mpr
      ⟨C.mem_X _, _, hnext, .p1, Nat.le_succ _, mx_next_p1 ht hnext⟩
  · exact (mem_futureSelSet_iff C _ _ _ _).mpr
      ⟨(hR y hy).1, _, blockOf_lt_length nodeGeom ht, .deep, le_rfl, (hR y hy).2⟩

/-- Separation of the extended reserved set from the run columns `≤ E`. -/
private lemma mx_Wx_sep {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false) {E : ℕ}
    (hE : E ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (htri : ∀ j, j < E → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    {R : Finset Plane}
    (hR_sep : ∀ y ∈ R,
      (∀ j, j + 2 ≤ E → dist (ivQ C (cycShift (numIntervals_pos C) r0 t) j) y ≠ 1 ∧
          ivQ C (cycShift (numIntervals_pos C) r0 t) j ≠ y) ∧
      (∀ j, j ≤ E → ivP C (cycShift (numIntervals_pos C) r0 t) j ≠ y)) :
    ∀ y ∈ cleanWx C nodeGeom r0 rule t ∪ R,
      (∀ j, j + 2 ≤ E → dist (ivQ C (cycShift (numIntervals_pos C) r0 t) j) y ≠ 1 ∧
          ivQ C (cycShift (numIntervals_pos C) r0 t) j ≠ y) ∧
      (∀ j, j ≤ E → ivP C (cycShift (numIntervals_pos C) r0 t) j ≠ y) := by
  classical
  intro y hy
  rcases Finset.mem_union.mp hy with hy | hy
  · obtain ⟨hnext, hye⟩ := mem_cleanWx_iff.mp hy
    have hb := blockOf_lt_length nodeGeom (rule := rule) ht
    have hbm1 : ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'hb).isM1 =
        false := by
      rw [ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht]; exact hnm1
    rw [hye]
    refine ⟨fun j hjD => ?_, fun j hj => ivP_ne C _ (by omega) le_rfl⟩
    have h := hcf (i := blockOf rule.la t) (j := blockOf rule.la t + 1) (Nat.lt_succ_self _)
      hnext (interval_q_leftDeep hg ht hnm1 (by omega) (htri j (by omega))) (mx_next_p1 ht hnext)
      (mx_nonModeled_deep_p1 _ hb hbm1)
    exact ⟨h.2.1, h.2.2⟩
  · exact hR_sep y hy

/-- Window-owned single-column entry; corner reservations remain outside the charged set. -/
theorem corner_single_enter_std {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {F : Frontier M} {P : List DP13}
    (hpb : PreBodyStd C nodeGeom r0 rule t F) (hP : SoundPool13 F P)
    (hD : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    {R : Finset Plane}
    (hR : ∀ y ∈ R, y ∈ M.X ∧ RightEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'(blockOf_lt_length nodeGeom ht))
      .deep y)
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card = 4)
    (htri : ∀ j, j < 2 →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (r1 : Option Plane)
    (hr1_s : ∀ u, r1 = some u →
      F.sCur = some u)
    (hr1_none : r1 = none → ∀ u, F.sCur = some u →
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 1) u ≠ 1) :
    ∃ (q_ext1 : ℕ) (F1 : RunFrontier M), q_ext1 ≤ 3 ∧ F1.rCur = r1 ∧
      F1.pPrev = ivP C (cycShift (numIntervals_pos C) r0 t) 1 ∧
      F1.qPrev = ivQ C (cycShift (numIntervals_pos C) r0 t) 1 ∧
      F1.tPrev = none ∧ F1.sPrev = none ∧ F1.rNext = none ∧
      RunFrontierCov C F1 (intVert C (cycShift (numIntervals_pos C) r0 t) 1) ∧
      RunCompl F1 (insert (ivQ C (cycShift (numIntervals_pos C) r0 t) 0)
        ((cleanWx C nodeGeom r0 rule t ∪ R) ∪ runFutureSet C (cycShift (numIntervals_pos C) r0 t) 2 0)) ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F1.proc ∧
      SoundPool10 F1
        (poolInitRunFromFrontier F.qCur.isSome F.qCur.isSome r1.isSome q_ext1 P) := by
  classical
  have hT := hg.hT_bound t ht hnm1
  have hb := blockOf_lt_length nodeGeom (rule := rule) ht
  have h0 := intVert_zero C (cycShift (numIntervals_pos C) r0 t)
  have hn0 : C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) =
      intVert C (cycShift (numIntervals_pos C) r0 t) 1 := by
    rw [← h0]; exact next_intVert C _ 0
  have htri0 := htri 0 (by omega)
  have ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = true := by
    by_contra hne
    have hf : (nodeGeom (rule.nodes[t]'ht)).t0 = false := by simpa using hne
    exact (hg.hmatch t ht).2.2.2.2.2.2.1 hf hnm1 (h0 ▸ htri0)
  have hP1eq : ivP C (cycShift (numIntervals_pos C) r0 t) 1 =
      C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 t))) := by rw [hn0]
  have hQ0eq : ivQ C (cycShift (numIntervals_pos C) r0 t) 0 =
      qInt (C.poly.v (deg3Idx C (cycShift (numIntervals_pos C) r0 t)))
        (C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 t)))) := by
    rw [hn0, ← h0]
  have hstep := winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) ht
  have hQ0_fut : ivQ C (cycShift (numIntervals_pos C) r0 t) 0 ∈
      futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t) := by
    refine (mem_futureSelSet_iff C _ _ _ _).mpr
      ⟨ivQ_mem_X C _ htri0, _, hb, .q0, le_rfl, ?_⟩
    show RightEndpoint C _ _ _ _ .q0
      (qInt (C.poly.v (intVert C _ 0)) (C.poly.v (intVert C _ 1)))
    rw [intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le 0,
      intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le 1]
    exact RightEndpoint.q0 (by rw [hstep]; omega)
      (Or.inl (by
        rw [ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht]; exact ht0))
  have hresF : ∀ y ∈ cleanWx C nodeGeom r0 rule t ∪ R,
      y ∈ futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t) := by
    intro y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · exact mx_Wx_mem_futureSel ht hR (Finset.mem_union_left _ hy)
    · exact (mem_futureSelSet_iff C _ _ _ _).mpr ⟨(hR y hy).1, _, hb, .deep, le_rfl, (hR y hy).2⟩
  have hfutF : ∀ y ∈ runFutureSet C (cycShift (numIntervals_pos C) r0 t) 2 0,
      y ∈ futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t) := by
    intro y hy
    obtain ⟨hyX, hy | hy⟩ := (mem_runFutureSet_iff C _ _ _).mp hy
    · obtain ⟨j, hj, hjD, rfl⟩ := hy
      by_cases hj1 : j = 1
      · subst j
        exact (mem_futureSelSet_iff C _ _ _ _).mpr ⟨hyX, _, hb, .p1, le_rfl, by
          show RightEndpoint C _ _ _ _ .p1 (C.poly.v (intVert C _ 1))
          rw [intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le 1]
          exact RightEndpoint.p1 (ruleWindowGeom_block_len_pos hg hb)⟩
      · exact (mem_futureSelSet_iff C _ _ _ _).mpr
          ⟨hyX, _, hb, .deep, le_rfl, interval_p_rightDeep hg ht hnm1 (by omega) (by omega)⟩
    · obtain ⟨j, hj, hjD, rfl⟩ := hy
      exact (mem_futureSelSet_iff C _ _ _ _).mpr
        ⟨hyX, _, hb, .deep, le_rfl, interval_q_rightDeep hg ht hnm1 hj (by omega) (htri j hjD)⟩
  obtain ⟨qe, F1, hqe, hproc1, hr1, hpp, hqq, htp, hsp, hrn, hcov1, hcompl1, hP1⟩ :=
    corner_single_init_std C (cycShift (numIntervals_pos C) r0 t) hT (cleanWx C nodeGeom r0 rule t ∪ R)
      (by rw [h0]; exact hpb.hcov) hP hpb.hpre_empty (by omega)
      (by
        show (unitNbs M.X (C.poly.v (intVert C _ 0))).card = 3
        rw [h0]; exact deg3Idx_deg C _)
      hdeg1 htri
      (by rw [hP1eq]; exact hpb.hpNext_fr)
      (by rw [hQ0eq]; exact hpb.hqNext_fr ht ht0)
      (fun j hj2 hjD => by
        have h := hpb.hdeep hb (C.mem_X _) (interval_p_rightDeep hg ht hnm1 hj2 (by omega))
        exact ⟨h.1, fun x hx => ⟨(h.2 x hx).2.1, (h.2 x hx).2.2⟩⟩)
      (fun j hj1 hjD => by
        have h := hpb.hdeep hb (ivQ_mem_X C _ (htri j hjD))
          (interval_q_rightDeep hg ht hnm1 hj1 (by omega) (htri j hjD))
        exact ⟨h.1, fun x hx => ⟨(h.2 x hx).2.1, (h.2 x hx).2.2⟩⟩)
      r1
      (fun u hu =>
        ⟨fun hW => hpb.hs_not_fut u hu (hresF u hW),
          fun he => hpb.hs_not_fut u hu (he ▸ hQ0_fut),
          fun hf => hpb.hs_not_fut u hu (hfutF u hf)⟩)
      hr1_s hr1_none
  refine ⟨qe, F1, hqe, hr1, hpp, hqq, htp, hsp, hrn, hcov1, hcompl1, ?_, hP1⟩
  rw [hproc1, blockOf_succ]
  have hown' : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F.proc :=
    ownedBefore_step_of_mem C hb hpb.hown (fun _ => ⟨.deep, by
      rw [shiftVert_winOffExt_blockOf C r0 (la := rule.la) (k := rule.nodes.length) ht.le, ← h0]
      exact interval_p_leftDeep hg ht hnm1 (by omega)⟩)
  exact ownedBefore_insert C
    (ownedBefore_insert C hown' (Or.inr ⟨_, Nat.lt_succ_self _, hb, .deep,
      interval_q_leftDeep hg ht hnm1 (by omega) (htri 1 (by omega))⟩))
    (Or.inr ⟨_, Nat.lt_succ_self _, hb, .deep, interval_p_leftDeep hg ht hnm1 (by omega)⟩)

/-- Window-owned single-column entry from M1 at an arbitrary following corner. -/
theorem corner_single_enter_m1 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {Fm : M1OutFrontier M} {P : List DP14} {em_in : Nat}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.m1 Fm))
    (hD : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    {R : Finset Plane}
    (hR : ∀ y ∈ R, y ∈ M.X ∧ RightEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'(blockOf_lt_length nodeGeom ht))
      .deep y)
    (hR_sep : ∀ y ∈ R,
      (∀ j, j + 2 ≤ 2 → dist (ivQ C (cycShift (numIntervals_pos C) r0 t) j) y ≠ 1 ∧
          ivQ C (cycShift (numIntervals_pos C) r0 t) j ≠ y) ∧
      (∀ j, j ≤ 2 → ivP C (cycShift (numIntervals_pos C) r0 t) j ≠ y))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card = 4)
    (htri : ∀ j, j < 2 →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (in_m1_sel st1_is_2 : Bool) (qb_ext : ℕ)
    (hqb : in_m1_sel = true →
      (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) \
        {ivP C (cycShift (numIntervals_pos C) r0 t) 0,
          ivP C (cycShift (numIntervals_pos C) r0 t) 1,
          ivQ C (cycShift (numIntervals_pos C) r0 t) 1}).card ≤ qb_ext) :
    ∃ (q_ext1 : ℕ) (F1 : RunFrontier M), q_ext1 ≤ 3 ∧ F1.rCur = none ∧
      F1.pPrev = ivP C (cycShift (numIntervals_pos C) r0 t) 1 ∧ F1.qPrev = ivQ C (cycShift (numIntervals_pos C) r0 t) 1 ∧
      F1.tPrev = none ∧ F1.sPrev = none ∧ F1.rNext = none ∧
      RunFrontierCov C F1 (intVert C (cycShift (numIntervals_pos C) r0 t) 1) ∧
      RunCompl F1 (insert (ivQ C (cycShift (numIntervals_pos C) r0 t) 0)
        ((cleanWx C nodeGeom r0 rule t ∪ R) ∪ runFutureSet C (cycShift (numIntervals_pos C) r0 t) 2 0)) ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F1.proc ∧
      SoundPool10 F1 (poolInitRunFromM1 in_m1_sel false st1_is_2 q_ext1 qb_ext P) := by
  classical
  have hE : 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) := by omega
  have hT := hg.hT_bound t ht hnm1
  have hb := blockOf_lt_length nodeGeom (rule := rule) ht
  have h0 := intVert_zero C (cycShift (numIntervals_pos C) r0 t)
  have hn0 : C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) =
      intVert C (cycShift (numIntervals_pos C) r0 t) 1 := by
    rw [← h0]; exact next_intVert C _ 0
  have htri0 := htri 0 (by omega)
  have htri1 := htri 1 (by omega)
  have ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = true := by
    by_contra hne
    have hf : (nodeGeom (rule.nodes[t]'ht)).t0 = false := by simpa using hne
    exact (hg.hmatch t ht).2.2.2.2.2.2.1 hf hnm1 (h0 ▸ htri0)
  have hP1eq : ivP C (cycShift (numIntervals_pos C) r0 t) 1 =
      C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 t))) := by rw [hn0]
  have hQ0eq : ivQ C (cycShift (numIntervals_pos C) r0 t) 0 =
      qInt (C.poly.v (deg3Idx C (cycShift (numIntervals_pos C) r0 t)))
        (C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 t)))) := by
    rw [hn0, ← h0]
  have hstep := winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) ht
  have hnot : ∀ Fmi, (JuncFrontier.m1 Fm : JuncFrontier M) ≠ .m1In Fmi := fun _ h => nomatch h
  have hdisj : Disjoint Fm.charged
      (futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t)) :=
    hinv.hinv.hch_disj hnot
  have hm := hinv.hinv.hm1 Fm rfl
  have hpN := winInv_pNext_fresh hg hcf ht.le hb hcov hinv.hinv.hown
    (fun _ h => nomatch h)
    (fun Fm' hF => by
      cases hF
      exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.2.1⟩)
    (fun _ h => nomatch h)
  have hqN := winInv_qNext_fresh hg hcf ht.le hb
    (Or.inl (by
      rw [ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht]; exact ht0))
    hcov hinv.hinv.hown
    (fun _ h => nomatch h) (fun _ h => nomatch h)
    (fun Fm' hF => by
      cases hF
      exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1⟩)
    hnot
  have hP1f0 : ivP C (cycShift (numIntervals_pos C) r0 t) 1 ∈
      runFutureSet C (cycShift (numIntervals_pos C) r0 t)
        (intLen C (cycShift (numIntervals_pos C) r0 t)) 0 :=
    ivP_mem_runFutureSet C _ le_rfl (by omega)
  have hQ1f0 : ivQ C (cycShift (numIntervals_pos C) r0 t) 1 ∈
      runFutureSet C (cycShift (numIntervals_pos C) r0 t)
        (intLen C (cycShift (numIntervals_pos C) r0 t)) 0 :=
    ivQ_mem_runFutureSet C _ le_rfl (by omega) htri1
  have hQ0_fut : ivQ C (cycShift (numIntervals_pos C) r0 t) 0 ∈
      futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t) := by
    refine (mem_futureSelSet_iff C _ _ _ _).mpr
      ⟨ivQ_mem_X C _ htri0, _, hb, .q0, le_rfl, ?_⟩
    show RightEndpoint C _ _ _ _ .q0
      (qInt (C.poly.v (intVert C _ 0)) (C.poly.v (intVert C _ 1)))
    rw [intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le 0,
      intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le 1]
    exact RightEndpoint.q0 (by rw [hstep]; omega)
      (Or.inl (by
        rw [ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht]; exact ht0))
  -- separation of `qLeft` from every non-`q0` right endpoint of blocks `≥ b`
  have hqsep : ∀ q, Fm.qLeft = some q →
      ∀ (j : ℕ) (hj : j < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length),
        blockOf rule.la t ≤ j → ∀ (kR : EndKind), kR ≠ .q0 → ∀ (y : Plane),
        RightEndpoint C (winBaseIdx C r0 rule.la)
          (winOffExt C r0 rule.la rule.nodes.length j)
          (winOffExt C r0 rule.la rule.nodes.length (j + 1))
          ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[j]'hj) kR y →
        1 < dist q y ∧ dist q y ≠ 1 ∧ q ≠ y := by
    intro q hq j hj hbj kR hkR y hy
    obtain ⟨hb2, hbl2, hxL⟩ := hm.2.2.2.2.1 q hq
    exact mx_qLeft_sep_right hg hcf ht.le hm.1 hm.2.1 hm.2.2.1 hb2 hbl2 hxL hj hbj hkR hy
  have hq0 : ivQ C (cycShift (numIntervals_pos C) r0 t) 0 ∉ Fm.proc ∧
      ivQ C (cycShift (numIntervals_pos C) r0 t) 0 ∉ Fm.charged ∧
      ∀ x ∈ Fm.proc, dist x (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) = 1 →
        x = Fm.pCur ∨ Fm.qLeft = some x := by
    refine ⟨?_, fun hc => Finset.disjoint_left.mp hdisj hc hQ0_fut, ?_⟩
    · rw [hQ0eq]; exact hqN.1
    · rw [hQ0eq]
      intro x hx hd
      rcases hqN.2.2 rfl x hx hd with h | ⟨Fm', hEq, hx'⟩
      · left; rw [h]; exact hcov.1.hpCur.symm
      · cases hEq; exact Or.inr hx'
  obtain ⟨qe, F1, hqe, hproc1, hr1, hpp, hqq, htp, hsp, hrn, hcov1, hcompl1, hP1⟩ :=
    corner_single_init_m1 C (cycShift (numIntervals_pos C) r0 t) hT
      (cleanWx C nodeGeom r0 rule t ∪ R)
      (by rw [h0]; exact hcov.1) hP hE
      (by
        show (unitNbs M.X (C.poly.v (intVert C _ 0))).card = 3
        rw [h0]; exact deg3Idx_deg C _)
      hdeg1 htri
      ⟨(by rw [hP1eq]; exact hpN.1),
        (fun hc => Finset.disjoint_left.mp hdisj hc (mx_fut_mem_futureSel hg ht hnm1 le_rfl hP1f0)),
        (by rw [hP1eq, hcov.1.hpCur]; exact hpN.2.2)⟩
      hq0
      (fun j hj2 hjD => by
        have h := winInv_deep_dist_gt_one hg hcf ht hnm1 hcov hinv.hinv hnot (C.mem_X _)
          (interval_p_rightDeep hg ht hnm1 hj2 (le_trans hjD hE))
        exact ⟨h.1, fun x hx => ⟨(h.2 x hx).2.1, (h.2 x hx).2.2⟩⟩)
      (fun j hj1 hjD => by
        have h := winInv_deep_dist_gt_one hg hcf ht hnm1 hcov hinv.hinv hnot
          (ivQ_mem_X C _ (htri j hjD)) (interval_q_rightDeep hg ht hnm1 hj1 (lt_of_lt_of_le hjD hE) (htri j hjD))
        exact ⟨h.1, fun x hx => ⟨(h.2 x hx).2.1, (h.2 x hx).2.2⟩⟩)
      (fun q hq => by
        refine ⟨?_, fun hW => ?_, fun hf => ?_, ?_, ?_⟩
        · rw [hQ0eq]; exact hqN.2.1 Fm rfl q hq
        · rcases Finset.mem_union.mp hW with hW | hW
          · obtain ⟨hnext, hqe⟩ := mem_cleanWx_iff.mp hW
            exact (hqsep q hq _ hnext (Nat.le_succ _) .p1 (by intro h; cases h) _
              (mx_next_p1 ht hnext)).2.2 hqe
          · exact (hqsep q hq _ hb le_rfl .deep (by intro h; cases h) _ (hR q hW).2).2.2 rfl
        · obtain ⟨kR, hkR, hR'⟩ := mx_fut_rightEndpoint hg ht hnm1 hE hf
          exact (hqsep q hq _ hb le_rfl kR hkR _ hR').2.2 rfl
        · obtain ⟨kR, hkR, hR'⟩ := mx_fut_rightEndpoint hg ht hnm1 le_rfl hP1f0
          rw [dist_comm]; exact (hqsep q hq _ hb le_rfl kR hkR _ hR').2.1
        · obtain ⟨kR, hkR, hR'⟩ := mx_fut_rightEndpoint hg ht hnm1 le_rfl hQ1f0
          rw [dist_comm]; exact (hqsep q hq _ hb le_rfl kR hkR _ hR').2.1)
      (mx_Wx_sep hg hcf ht hnm1 hE htri hR_sep)
      in_m1_sel st1_is_2 qb_ext hqb
  refine ⟨qe, F1, hqe, hr1, hpp, hqq, htp, hsp, hrn, hcov1, hcompl1, ?_, hP1⟩
  rw [hproc1, blockOf_succ]
  have hown' : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) Fm.proc :=
    ownedBefore_step_of_mem C hb hinv.hinv.hown (fun _ => ⟨.deep, by
      rw [shiftVert_winOffExt_blockOf C r0 (la := rule.la) (k := rule.nodes.length) ht.le, ← h0]
      exact interval_p_leftDeep hg ht hnm1 (by omega)⟩)
  exact ownedBefore_insert C
    (ownedBefore_insert C
      (ownedBefore_insert C hown' (Or.inr (mx_own_q hg ht hnm1 (j := 0) (by omega) htri0)))
      (Or.inr (mx_own_q hg ht hnm1 (by omega) (htri 1 (by omega)))))
    (Or.inr (mx_own_p hg ht hnm1 (by omega)))

private theorem outer_bridgeMid5_actual_degree_cov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    {F : Open6Frontier M false} {i : Fin C.poly.verts.length} {P : List DP6}
    {has_sL has_rR adj_L adj_R s_adj r_adj : Bool} {qR1_ext : Nat}
    (hcov : Open6Cov C F i) (hP : SoundPool6 F P)
    (qM_val : Plane) (hqM_eq : F.qM = some qM_val)
    (hqM_geom : qM_val = qInt (C.poly.v i) (C.poly.v (C.poly.next i)))
    (hsL_eq : F.sM.isSome = has_sL)
    (_hdeg_c : (unitNbs M.X (C.poly.v (C.poly.next i))).card = 5)
    (_htriL : isTriEdge M.X C i)
    (htriR : isTriEdge M.X C (C.poly.next i))
    (u5 : Plane)
    (hu5_nbs : unitNbs M.X (C.poly.v (C.poly.next i)) =
      {C.poly.v i, C.poly.v (C.poly.next (C.poly.next i)), qM_val,
       qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i))), u5})
    (hu5_X : u5 ∈ M.X)
    (hu5_ne : u5 ≠ C.poly.v i ∧ u5 ≠ C.poly.v (C.poly.next i) ∧
      u5 ≠ C.poly.v (C.poly.next (C.poly.next i)) ∧ u5 ≠ qM_val ∧
      u5 ≠ qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i))))
    (_hu5_not_pL : dist u5 (C.poly.v i) ≠ 1)
    (_hu5_not_pR : dist u5 (C.poly.v (C.poly.next (C.poly.next i))) ≠ 1)
    (r1 : Option Plane) (hr1_eq : r1.isSome = has_rR)
    (hpC_fresh : C.poly.v (C.poly.next i) ∉ F.proc ∧ C.poly.v (C.poly.next i) ∉ F.charged ∧
      (∀ u, F.sM = some u → u ≠ C.poly.v (C.poly.next i)))
    (hpNext_fresh : C.poly.v (C.poly.next (C.poly.next i)) ∉ F.proc ∧
      C.poly.v (C.poly.next (C.poly.next i)) ∉ F.charged)
    (hu5_fresh : u5 ∉ F.proc ∧ u5 ∉ F.charged ∧ (∀ u, F.sM = some u → u ≠ u5))
    (hqC_fresh :
      let qC := qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i)))
      qC ∉ F.proc ∧ qC ∉ F.charged ∧ (∀ u, F.sM = some u → u ≠ qC))
    (hpC_no_sM : ∀ u, F.sM = some u → dist (C.poly.v (C.poly.next i)) u ≠ 1)
    (hu5_only_proc : ∀ x ∈ F.proc, dist x u5 = 1 → adj_L = true ∧ x = qM_val)
    (_hu5_adjL_iff : dist u5 qM_val = 1 → adj_L = true)
    (hu5_adjR_iff : dist u5 (qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i)))) = 1 → adj_R = true)
    (hu5_sM_iff : ∀ u, F.sM = some u → dist u5 u = 1 → s_adj = true)
    (hu5_adjL_rev : adj_L = true → dist u5 qM_val = 1)
    (hu5_adjR_rev : adj_R = true → dist u5 (qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i)))) = 1)
    (hu5_sM_rev : s_adj = true → ∃ s, F.sM = some s ∧ dist u5 s = 1)
    (hu5_r1_rev : r_adj = true → ∃ r, r1 = some r ∧ dist u5 r = 1)
    (hqC_no_proc : ∀ x ∈ F.proc,
      dist x (qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i)))) ≠ 1)
    (hqC_ext : (unitNbs M.X (qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i)))) ∩ (F.charged \ insOpt r1 ∅)).card ≤ qR1_ext)
    (hqC_no_sM : ∀ u, F.sM = some u →
      dist (qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i)))) u ≠ 1)
    (hr1_spec : ∀ r, r1 = some r →
      let pC := C.poly.v (C.poly.next i)
      let qC := qInt pC (C.poly.v (C.poly.next (C.poly.next i)))
      r ∈ M.X ∧ r ∉ insert pC (insert qC (insert u5 F.proc)) ∧
      (∀ x ∈ insert pC (insert qC F.proc), dist x r = 1 → x = qC ∨ (x ∈ F.proc ∧ r ∈ F.charged)) ∧
      (dist u5 r = 1 → r_adj = true))
    (hsM_not_qC : ∀ u, F.sM = some u → u ≠ qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i))))
    (hr1_ne_sM : ∀ s r, F.sM = some s → r1 = some r → s ≠ r)
    (hclose_cov :
      let pC := C.poly.v (C.poly.next i)
      let qC := qInt pC (C.poly.v (C.poly.next (C.poly.next i)))
      ∀ x, (x = F.pM ∨ x = qM_val ∨ x = u5) →
        unitNbs M.X x ⊆
          insert u5 (insert F.pM (insert qM_val (insOpt F.sM F.charged))) ∪
            insert pC (insert qC (insOpt r1 ∅))) :
    let ext_u5 := ((unitNbs M.X u5).card - 1) -
      (if adj_L then 1 else 0) - (if adj_R then 1 else 0) -
      (if s_adj then 1 else 0) - (if r_adj then 1 else 0)
    ∃ S : Mid5CornerStep F has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext,
      S.pC = C.poly.v (C.poly.next i) ∧
      S.qC = qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i))) ∧
      S.u5 = u5 ∧
      RunFrontierCov C S.nextFrontier (C.poly.next i) ∧
      SoundPool10 S.nextFrontier
        (poolBridgeMid5ToRun has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext P) := by
  classical
  let iC := C.poly.next i
  let pC := C.poly.v iC
  let pNext := C.poly.v (C.poly.next iC)
  let qC := qInt pC pNext
  have hprev_iC : C.poly.prev iC = i := C.poly.prev_next i
  have hpC_ne_qC : pC ≠ qC := by
    have h1 := (qInt_dists (C.edge_dist_one iC)).1
    intro h; change C.poly.v iC = qInt (C.poly.v iC) (C.poly.v (C.poly.next iC)) at h
    rw [← h, dist_self] at h1; norm_num at h1
  have hpC_ne_qM : pC ≠ qM_val := by
    have h2 := (qInt_dists (C.edge_dist_one i)).2
    intro h; rw [hqM_geom] at h; change C.poly.v (C.poly.next i) = qInt (C.poly.v i) (C.poly.v (C.poly.next i)) at h
    rw [← h, dist_self] at h2; norm_num at h2
  have hqM_ne_qC : qM_val ≠ qC := fun h => hqC_fresh.1 (by
    change qC ∈ F.proc; rw [← h]; exact (F.hqM_spec qM_val hqM_eq).2.2.2)
  have hnbs_pC_eq : unitNbs M.X pC =
      {C.poly.v (C.poly.prev iC), pNext, qInt (C.poly.v (C.poly.prev iC)) pC, qC, u5} := by
    simpa [hprev_iC, hqM_geom, iC, pC, pNext, qC] using hu5_nbs
  have ⟨hpC_only_pq, hpC_ext0⟩ := deg5_tri_tri_nbs_proc_and_ext C iC hnbs_pC_eq F.hproc_sub
    hpNext_fresh.1 hqC_fresh.1 hu5_fresh.1
    (by rw [hprev_iC, ← hcov.hpM]; exact F.hpM_not_ch) hpNext_fresh.2
    (by rw [hprev_iC, ← hqM_geom]; exact (F.hqM_spec qM_val hqM_eq).2.1)
    hqC_fresh.2.1 hu5_fresh.2.1
  have hpC_ext : unitNbs M.X pC ∩ (F.charged \ insOpt r1 ∅) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv; obtain ⟨hnb, hsd⟩ := Finset.mem_inter.mp hv
    have hm : v ∈ unitNbs M.X pC ∩ F.charged := Finset.mem_inter.mpr ⟨hnb, (Finset.mem_sdiff.mp hsd).1⟩
    rw [hpC_ext0] at hm; cases hm
  have hpC_only_pq' : ∀ x ∈ F.proc, dist x pC = 1 → x = F.pM ∨ x = qM_val := by
    intro x hx hdx
    have h := hpC_only_pq x hx hdx
    rwa [hprev_iC, ← hqM_geom, ← hcov.hpM] at h
  -- Prove `hu5_ext` directly from `OuterStripStep.mid5_ext_card_le` + `inter_charged_card_le_sdiff`!
  let K : Finset Plane := insert pC (insert qM_val (insert qC (insOpt F.sM (insOpt r1 ∅))))
  have hK_disj : ∀ v ∈ K, v ∉ F.charged \ insOpt r1 ∅ := by
    intro v hv hch
    obtain ⟨hvCh, hvNotR1⟩ := Finset.mem_sdiff.mp hch
    simp only [K, Finset.mem_insert, mem_insOpt_iff, Finset.notMem_empty, or_false] at hv
    rcases hv with rfl | hv2 | rfl | hs | hr
    · exact hpC_fresh.2.1 hvCh
    · rw [hv2] at hvCh; exact (F.hqM_spec qM_val hqM_eq).2.1 hvCh
    · exact hqC_fresh.2.1 hvCh
    · exact (F.hsM_spec v hs).2.2.1 hvCh
    · exact hvNotR1 (by simp [mem_insOpt_iff, hr])
  have hpC_nb_u5 : pC ∈ unitNbs M.X u5 := by
    have hu5_nb_pC : u5 ∈ unitNbs M.X pC := by rw [hu5_nbs]; simp
    exact Finset.mem_filter.mpr ⟨C.mem_X iC, by rw [dist_comm]; exact (Finset.mem_filter.mp hu5_nb_pC).2⟩
  have hu5_card_le := m5i_ext_u5_actual_degree (K := K) adj_L adj_R s_adj r_adj hpC_nb_u5
    (Finset.mem_insert_self _ _)
    (fun hL => ⟨Finset.mem_filter.mpr ⟨(F.hqM_spec qM_val hqM_eq).1, hu5_adjL_rev hL⟩,
      Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩)
    (fun hR => ⟨Finset.mem_filter.mpr ⟨htriR, hu5_adjR_rev hR⟩,
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))⟩)
    (fun hs => by
      obtain ⟨s, hsF, hds⟩ := hu5_sM_rev hs
      exact ⟨s, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨(F.hsM_spec s hsF).1, hds⟩,
        by simp [K, mem_insOpt_iff, hsF]⟩,
        hpC_fresh.2.2 s hsF, (F.hsM_spec s hsF).2.2.2 qM_val hqM_eq |>.symm, hsM_not_qC s hsF⟩)
    (fun hr => by
      obtain ⟨r, hr1, hdr⟩ := hu5_r1_rev hr
      have hrs := hr1_spec r hr1
      refine ⟨r, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hrs.1, hdr⟩,
        by simp [K, mem_insOpt_iff, hr1]⟩, ?_, ?_, ?_, fun _ _ _ _ _ _ _ => trivial⟩
      · intro h; exact hrs.2.1 (by rw [h]; exact Finset.mem_insert_self _ _)
      · intro h; exact hrs.2.1 (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (F.hqM_spec qM_val hqM_eq).2.2.2)))
      · intro h; exact hrs.2.1 (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    (fun hs hr => by
      obtain ⟨s, hsF, hds⟩ := hu5_sM_rev hs
      obtain ⟨r, hr1, hdr⟩ := hu5_r1_rev hr
      have hrs := hr1_spec r hr1
      refine ⟨s, r,
        Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨(F.hsM_spec s hsF).1, hds⟩,
          by simp [K, mem_insOpt_iff, hsF]⟩,
        Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hrs.1, hdr⟩,
          by simp [K, mem_insOpt_iff, hr1]⟩,
        hpC_fresh.2.2 s hsF, (F.hsM_spec s hsF).2.2.2 qM_val hqM_eq |>.symm, hsM_not_qC s hsF,
        (fun h => hrs.2.1 (by rw [h]; exact Finset.mem_insert_self _ _)),
        (fun h => hrs.2.1 (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (F.hqM_spec qM_val hqM_eq).2.2.2)))),
        (fun h => hrs.2.1 (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))),
        hr1_ne_sM s r hsF hr1⟩)
    hpC_ne_qM hpC_ne_qC hqM_ne_qC
  have hu5_ext : (unitNbs M.X u5 ∩ (F.charged \ insOpt r1 ∅)).card ≤
      ((unitNbs M.X u5).card - 1) - (if adj_L then 1 else 0) - (if adj_R then 1 else 0) -
        (if s_adj then 1 else 0) - (if r_adj then 1 else 0) :=
    le_trans (inter_charged_card_le_sdiff hK_disj) hu5_card_le
  let S : Mid5CornerStep F has_sL has_rR adj_L adj_R s_adj r_adj
      (((unitNbs M.X u5).card - 1) - (if adj_L then 1 else 0) - (if adj_R then 1 else 0) -
        (if s_adj then 1 else 0) - (if r_adj then 1 else 0)) qR1_ext :=
    { qM_val := qM_val
      hqM_eq := hqM_eq
      hsL_eq := hsL_eq
      pC := pC
      u5 := u5
      qC := qC
      r1 := r1
      hpC_X := C.mem_X iC
      hu5_X := hu5_X
      hqC_X := htriR
      hr1_eq := hr1_eq
      hpC_fresh := ⟨hpC_fresh.1, hpC_fresh.2.1, hu5_ne.2.1.symm, hpC_ne_qC, hpC_fresh.2.2⟩
      hu5_fresh := ⟨hu5_fresh.1, hu5_fresh.2.1, hu5_ne.2.2.2.2, hu5_fresh.2.2⟩
      hqC_fresh := hqC_fresh
      hpC_only_pq := hpC_only_pq'
      hpC_ext := hpC_ext
      hpC_no_sM := hpC_no_sM
      hu5_only_proc := hu5_only_proc
      hu5_ext := hu5_ext
      hu5_sM := hu5_sM_iff
      hqC_no_proc := hqC_no_proc
      hqC_ext := hqC_ext
      hqC_no_sM := hqC_no_sM
      hu5_qC := hu5_adjR_iff
      hr1_spec := hr1_spec }
  have ⟨hcov', hP'⟩ := outer_bridgeMid5ToRun_cov C hcov hP S rfl (by
    intro x hx v hv
    have hv' := hclose_cov x hx hv
    rcases Finset.mem_union.mp hv' with hc | hd
    · by_cases hvr : v ∈ insOpt r1 ∅
      · rcases mem_insOpt_iff.mp hvr with hr | h0
        · exact Finset.mem_union_right _ ((mem_runDeferred_iff S.nextFrontier v).mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr))))))
        · cases h0
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hc, hvr⟩)
    · exact Finset.mem_union_right _ (by simpa [Mid5CornerStep.nextFrontier, runDeferred, S, insOpt] using hd))
  exact ⟨S, rfl, rfl, rfl, hcov', hP'⟩


/-- Corner transition with the actual fifth-neighbor degree, including the exact degree-five budget. -/
theorem m5i_corner_compl_exact_degree {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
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
    let ext_u5 := ((unitNbs M.X u5).card - 1) -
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
  have hu5_only_proc : ∀ x ∈ F.proc, dist x u5 = 1 →
      adj_L = true ∧ x = qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) c))
        (C.poly.v (C.poly.next (intVert C (cycShift (numIntervals_pos C) r0 t) c))) := by
    intro x hx hd
    have hp : x ≠ F.pM := by
      intro he
      apply hu5_not_pL
      rw [he, hcov.hpM] at hd
      simpa only [dist_comm] using hd
    by_cases hq : F.qM = some x
    · have he := Option.some.inj (hq.symm.trans hqM_eq)
      refine ⟨hu5_adjL.mp ?_, he⟩
      rw [he] at hd
      simpa only [dist_comm] using hd
    · have hv := hcov.hcov_inner x hx hp hq (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu5_nb).1, hd⟩)
      rcases Finset.mem_union.mp hv with hc | hdfr
      · exact False.elim (hu5_fresh.2.1 hc)
      · rcases (mem_open6Deferred_iff F u5).mp hdfr with he | he | he
        · exact False.elim (hu5_fresh.1 (he ▸ F.hpM_mem))
        · exact False.elim (hu5_ne.2.2.2.1 (Option.some.inj (he.symm.trans hqM_eq)))
        · exact False.elim (hu5_fresh.2.2 u5 he rfl)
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
    outer_bridgeMid5_actual_degree_cov C hcov hP _ hqM_eq rfl hsL_eq hdeg_c htriL htriR u5 hu5_nbs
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


private lemma cb_fut_ne {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6) {E m : ℕ}
    (hE : E ≤ intLen C r) {y : Plane} (hy : y ∈ runFutureSet C r E (m + 1)) :
    y ≠ ivP C r (m + 1) ∧ y ≠ ivQ C r (m + 1) := by
  have hPKN : ivP C r (m + 1) ≠ ivP C r (m + 2) := by
    have h := C.poly.v_ne_next (intVert C r (m + 1))
    rw [next_intVert] at h
    exact h
  have hQK_ne_PN : ivQ C r (m + 1) ≠ ivP C r (m + 2) := fun h => by
    have hd : dist (ivP C r (m + 2)) (ivQ C r (m + 1)) = 1 := (ivQ_dists C r (m + 1)).2
    rw [h, dist_self] at hd; norm_num at hd
  obtain ⟨-, hj | hj⟩ := (mem_runFutureSet_iff C r E (m + 1)).mp hy
  · obtain ⟨j, hj1, hjE, rfl⟩ := hj
    refine ⟨?_, ?_⟩
    · by_cases hj2 : j = m + 2
      · subst hj2; exact hPKN.symm
      · exact (interval_p_p_dist_gt_one C r (j₁ := m + 1) (j₂ := j) (by omega)
          (by omega)).2.2.symm
    · by_cases hj2 : j = m + 2
      · subst hj2; exact hQK_ne_PN.symm
      · exact (interval_p_q_dist_gt_one_left C r hT (j₁ := m + 1) (j₂ := j) (by omega)
          (by omega)).2.2.symm
  · obtain ⟨j, hj1, hjE, rfl⟩ := hj
    refine ⟨(interval_p_q_dist_gt_one_right C r hT (j₁ := m + 1) (j₂ := j) (by omega)
      (by omega)).2.2.symm, ?_⟩
    by_cases hj2 : j = m + 2
    · subst hj2; exact (ivQ_succ_ne C r hT (k := m + 1) (by omega)).symm
    · exact (interval_q_q_dist_gt_one C r hT (j₁ := m + 1) (j₂ := j) (by omega)
        (by omega)).2.2.symm

/-! ## Section 1: `Open6Compl` Extraction from a Clean Run -/

/-- Re-entry after a fifth-neighbor corner keeps its actual right flank deferred. -/
theorem mergedTCore_of_mid5_reserved {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {E c : ℕ} {Wx W : Finset Plane} {F : Open6Frontier M false}
    {has_sL has_rR adj_L adj_R s_adj r_adj : Bool} {ext_u5 qR1_ext : ℕ}
    (S : Mid5CornerStep F has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext)
    (hcE : c + 3 ≤ E) (hE : E ≤ intLen C r)
    (hpM : F.pM = ivP C r c) (hqM : S.qM_val = ivQ C r c)
    (hSp : S.pC = ivP C r (c + 1)) (hSq : S.qC = ivQ C r (c + 1))
    (hcov : RunFrontierCov C S.nextFrontier (intVert C r (c + 1)))
    (hcompl : RunCompl S.nextFrontier W)
    (hW : ∀ v ∈ W, v ∈ Wx ∪ runFutureSet C r E (c + 1) ∨
      v ∈ S.nextFrontier.proc ∨ v ∈ S.nextFrontier.charged ∪ runDeferred S.nextFrontier)
    (hnbs : unitNbs M.X S.pC ⊆
      insert (ivP C r (c + 2)) (insert S.qC S.nextFrontier.charged))
    (hfut : ∀ y ∈ runFutureSet C r E (c + 1),
      y ∉ F.proc ∧ y ∉ F.charged ∧ F.sM ≠ some y)
    (hu5_fut : S.u5 ∉ runFutureSet C r E (c + 1))
    (hr1 : ∀ y, S.r1 = some y → y ∉ Wx ∧ y ∉ runFutureSet C r E (c + 1) ∧
      dist (ivQ C r (c + 2)) y ≠ 1)
    (hWx_sep : ∀ y ∈ Wx, (∀ j, j + 2 ≤ E → dist (ivQ C r j) y ≠ 1 ∧ ivQ C r j ≠ y) ∧
      (∀ j, j ≤ E → ivP C r j ≠ y))
    (hWx_ch : ∀ y ∈ Wx, y ∉ F.charged ∧ y ≠ S.u5 ∧ F.sM ≠ some y)
    (hproc_ch : ∀ x ∈ F.proc, x ≠ F.pM → F.qM ≠ some x →
      x ∈ F.charged ∨ ∀ j, c + 1 ≤ j → j < E → dist x (ivQ C r j) ≠ 1) :
    MergedTCore C r E (c + 1) Wx ∅ S.nextFrontier := by
  classical
  have hch : ∀ v ∈ S.nextFrontier.charged,
      v = S.u5 ∨ v = F.pM ∨ v = S.qM_val ∨ F.sM = some v ∨ v ∈ F.charged := by
    intro v hv
    change v ∈ insert S.u5 (insert F.pM (insert S.qM_val (insOpt F.sM F.charged))) \ insOpt S.r1 ∅ at hv
    simpa only [Finset.mem_insert, mem_insOpt_iff] using (Finset.mem_sdiff.mp hv).1
  have hproc : ∀ v, v ∈ S.nextFrontier.proc ↔ v = S.pC ∨ v = S.qC ∨ v = S.u5 ∨ v ∈ F.proc := by
    intro v; change v ∈ insert S.pC (insert S.qC (insert S.u5 F.proc)) ↔ _; simp
  have hcharge : ∀ v, v ∈ S.nextFrontier.proc →
      (v = S.u5 ∨ v = F.pM ∨ v = S.qM_val ∨ v ∈ F.charged) → v ∈ S.nextFrontier.charged := by
    intro v hv hp
    change v ∈ insert S.u5 (insert F.pM (insert S.qM_val (insOpt F.sM F.charged))) \ insOpt S.r1 ∅
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · simp only [Finset.mem_insert, mem_insOpt_iff]
      rcases hp with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · intro hh
      rcases mem_insOpt_iff.mp hh with hh | hh
      · exact (S.hr1_spec v hh).2.1 hv
      · cases hh
  refine
    { hm_pos := by omega
      hm_end := by omega
      hend := hE
      hcov := hcov
      hqPrev := hSq
      hrNext_spec := rfl
      htPrev_spec := fun _ h => by cases h
      hsPrev_spec := fun _ h => by cases h
      hrCur_spec := hr1
      hpPrev_nbs := hnbs
      hcompl := ?_
      hfresh := ?_
      hU := by simp
      hWx_sep := hWx_sep
      hWx_ch := ?_
      hproc_ch := ?_ }
  · intro v hvX hvW hvP
    have hvW' : v ∉ Wx ∪ runFutureSet C r E (c + 1) := by simpa only [Finset.union_empty] using hvW
    by_cases hv : v ∈ W
    · rcases hW v hv with hh | hh | hh
      · exact False.elim (hvW' hh)
      · exact False.elim (hvP hh)
      · exact hh
    · exact hcompl v hvX hv hvP
  · intro y hy
    obtain ⟨hyp, hyc, hys⟩ := hfut y hy
    have hne := cb_fut_ne C r hT hE hy
    constructor
    · intro hp
      rcases (hproc y).mp hp with h | h | h | h
      · exact hne.1 (h.trans hSp)
      · exact hne.2 (h.trans hSq)
      · exact hu5_fut (h ▸ hy)
      · exact hyp h
    · intro hc
      rcases hch y hc with h | h | h | h | h
      · exact hu5_fut (h ▸ hy)
      · exact hyp (h ▸ F.hpM_mem)
      · exact hyp (h ▸ (F.hqM_spec S.qM_val S.hqM_eq).2.2.2)
      · exact hys h
      · exact hyc h
  · intro y hy hc
    rcases hch y hc with h | h | h | h | h
    · exact (hWx_ch y hy).2.1 h
    · exact (hWx_sep y hy).2 c (by omega) (hpM ▸ h.symm)
    · exact ((hWx_sep y hy).1 c (by omega)).2 (hqM ▸ h.symm)
    · exact (hWx_ch y hy).2.2 h
    · exact (hWx_ch y hy).1 h
  · intro x hx hxp hxq _
    rcases (hproc x).mp hx with h | h | h | h
    · exact False.elim (hxp h)
    · exact False.elim (hxq h)
    · exact Or.inl (hcharge x hx (Or.inl h))
    · by_cases hp : x = F.pM
      · exact Or.inl (hcharge x hx (Or.inr (Or.inl hp)))
      by_cases hq : F.qM = some x
      · have he := Option.some.inj (S.hqM_eq.symm.trans hq)
        exact Or.inl (hcharge x hx (Or.inr (Or.inr (Or.inl he.symm))))
      rcases hproc_ch x h hp hq with hh | hh
      · exact Or.inl (hcharge x hx (Or.inr (Or.inr (Or.inr hh))))
      · exact Or.inr hh

/-- Re-entry after a non-triangular corner with its actual right flank deferred. -/
theorem mergedTCore_of_midnt_reserved {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {E c : ℕ} {Wx W : Finset Plane} {F : MidNtFrontier M}
    {has_rR aw aqR ra : Bool} {ext_wb qR1_ext : ℕ}
    (S : MidNtToRunStep F has_rR aw aqR ra ext_wb qR1_ext)
    (hcE : c + 3 ≤ E) (hE : E ≤ intLen C r)
    (hpM : F.pA = ivP C r c)
    (hSp : S.pB = ivP C r (c + 1)) (hSq : S.qB = ivQ C r (c + 1))
    (hcov : RunFrontierCov C S.nextFrontier (intVert C r (c + 1)))
    (hcompl : RunCompl S.nextFrontier W)
    (hW : ∀ v ∈ W, v ∈ Wx ∪ runFutureSet C r E (c + 1) ∨
      v ∈ S.nextFrontier.proc ∨ v ∈ S.nextFrontier.charged ∪ runDeferred S.nextFrontier)
    (hnbs : unitNbs M.X S.pB ⊆
      insert (ivP C r (c + 2)) (insert S.qB S.nextFrontier.charged))
    (hfut : ∀ y ∈ runFutureSet C r E (c + 1),
      y ∉ F.proc ∧ y ∉ F.charged)
    (hwB_fut : S.wB ∉ runFutureSet C r E (c + 1))
    (hr1 : ∀ y, S.r1 = some y → y ∉ Wx ∧ y ∉ runFutureSet C r E (c + 1) ∧
      dist (ivQ C r (c + 2)) y ≠ 1)
    (hWx_sep : ∀ y ∈ Wx, (∀ j, j + 2 ≤ E → dist (ivQ C r j) y ≠ 1 ∧ ivQ C r j ≠ y) ∧
      (∀ j, j ≤ E → ivP C r j ≠ y))
    (hWx_ch : ∀ y ∈ Wx, y ∉ F.charged ∧ y ≠ S.wB ∧ y ≠ F.wA)
    (hproc_ch : ∀ x ∈ F.proc, x ≠ F.pA → x ≠ F.wA →
      x ∈ F.charged ∨ ∀ j, c + 1 ≤ j → j < E → dist x (ivQ C r j) ≠ 1) :
    MergedTCore C r E (c + 1) Wx ∅ S.nextFrontier := by
  classical
  have hch : ∀ v ∈ S.nextFrontier.charged,
      v = S.wB ∨ v = F.pA ∨ v = F.wA ∨ v ∈ F.charged := by
    intro v hv
    change v ∈ insert S.wB (insert F.pA (insert F.wA F.charged)) \ insOpt S.r1 ∅ at hv
    simpa only [Finset.mem_insert, mem_insOpt_iff] using (Finset.mem_sdiff.mp hv).1
  have hproc : ∀ v, v ∈ S.nextFrontier.proc ↔ v = S.pB ∨ v = S.qB ∨ v = S.wB ∨ v ∈ F.proc := by
    intro v; change v ∈ insert S.pB (insert S.qB (insert S.wB F.proc)) ↔ _; simp
  have hcharge : ∀ v, v ∈ S.nextFrontier.proc →
      (v = S.wB ∨ v = F.pA ∨ v = F.wA ∨ v ∈ F.charged) → v ∈ S.nextFrontier.charged := by
    intro v hv hp
    change v ∈ insert S.wB (insert F.pA (insert F.wA F.charged)) \ insOpt S.r1 ∅
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · simp only [Finset.mem_insert]
      rcases hp with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · intro hh
      rcases mem_insOpt_iff.mp hh with hh | hh
      · exact (S.hr1_spec v hh).2.1 hv
      · cases hh
  refine
    { hm_pos := by omega
      hm_end := by omega
      hend := hE
      hcov := hcov
      hqPrev := hSq
      hrNext_spec := rfl
      htPrev_spec := fun _ h => by cases h
      hsPrev_spec := fun _ h => by cases h
      hrCur_spec := hr1
      hpPrev_nbs := hnbs
      hcompl := ?_
      hfresh := ?_
      hU := by simp
      hWx_sep := hWx_sep
      hWx_ch := ?_
      hproc_ch := ?_ }
  · intro v hvX hvW hvP
    have hvW' : v ∉ Wx ∪ runFutureSet C r E (c + 1) := by simpa only [Finset.union_empty] using hvW
    by_cases hv : v ∈ W
    · rcases hW v hv with hh | hh | hh
      · exact False.elim (hvW' hh)
      · exact False.elim (hvP hh)
      · exact hh
    · exact hcompl v hvX hv hvP
  · intro y hy
    obtain ⟨hyp, hyc⟩ := hfut y hy
    have hne := cb_fut_ne C r hT hE hy
    constructor
    · intro hp
      rcases (hproc y).mp hp with h | h | h | h
      · exact hne.1 (h.trans hSp)
      · exact hne.2 (h.trans hSq)
      · exact hwB_fut (h ▸ hy)
      · exact hyp h
    · intro hc
      rcases hch y hc with h | h | h | h
      · exact hwB_fut (h ▸ hy)
      · exact hyp (h ▸ F.hpA_mem)
      · exact hyp (h ▸ F.hwA_mem)
      · exact hyc h
  · intro y hy hc
    rcases hch y hc with h | h | h | h
    · exact (hWx_ch y hy).2.1 h
    · exact (hWx_sep y hy).2 c (by omega) (hpM ▸ h.symm)
    · exact (hWx_ch y hy).2.2 h
    · exact (hWx_ch y hy).1 h
  · intro x hx hxp hxq _
    rcases (hproc x).mp hx with h | h | h | h
    · exact False.elim (hxp h)
    · exact False.elim (hxq h)
    · exact Or.inl (hcharge x hx (Or.inl h))
    · by_cases hp : x = F.pA
      · exact Or.inl (hcharge x hx (Or.inr (Or.inl hp)))
      by_cases hq : x = F.wA
      · exact Or.inl (hcharge x hx (Or.inr (Or.inr (Or.inl hq))))
      rcases hproc_ch x h hp hq with hh | hh
      · exact Or.inl (hcharge x hx (Or.inr (Or.inr (Or.inr hh))))
      · exact Or.inr hh

/-- Exact left budget in either the full or designated-low certificate branch. -/
theorem mnti_left_mode_budget {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {m : ℕ} {wA wB : Plane} {A : Finset Plane}
    (d : MntiCornerData C r m wA wB) (aqL aw sa low : Bool)
    (hL : aqL = true → dist wA (ivQ C r m) = 1)
    (hW : aw = true → dist wA wB = 1)
    (hp : ivP C r (m + 1) ∉ A) (hq : ivQ C r m ∉ A) (hw : wB ∉ A)
    (hs : sa = true → ∃ s ∈ mntiOutA C r m wA wB, s ∉ A)
    (hlow : low = true → (mntiOutA C r m wA wB).card ≤ 2) :
    (unitNbs M.X wA ∩ A).card ≤
      if low then min (2 - (if sa then 1 else 0))
        (4 - (if aqL then 1 else 0) - (if sa then 1 else 0) - (if aw then 1 else 0))
      else 4 - (if aqL then 1 else 0) - (if sa then 1 else 0) - (if aw then 1 else 0) := by
  classical
  have hfull := (mnti_charged_degree_bounds (SB := ∅) d aqL false aw sa false hL
    (by simp) hW hp hq hw (by simp) (by simp) (by simp) hs (by simp)).1
  cases hl : low
  · simpa only [hl, Bool.false_eq_true, ↓reduceIte] using hfull
  · simp only [↓reduceIte, le_min_iff]
    refine ⟨?_, hfull⟩
    have hb := hlow hl
    cases hsa : sa
    · have h := mnti_ext_le_outCard (wA := wA) hp hq hw
      simpa only [hsa, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] using h.trans hb
    · obtain ⟨u, hu, hua⟩ := hs hsa
      have h := mnti_ext_add_one_le_outCard hp hq hw hu hua
      simp only [↓reduceIte]
      omega

/-- Exact right budget in either the full or designated-low certificate branch. -/
theorem mnti_right_mode_budget {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {m : ℕ} {wA wB : Plane} {B : Finset Plane}
    (d : MntiCornerData C r m wA wB) (aqR aw ra low : Bool)
    (hR : aqR = true → dist wB (ivQ C r (m + 2)) = 1)
    (hW : aw = true → dist wA wB = 1)
    (hp : ivP C r (m + 2) ∉ B) (hq : ivQ C r (m + 2) ∉ B) (hw : wA ∉ B)
    (hs : ra = true → ∃ s ∈ mntiOutB C r m wA wB, s ∉ B)
    (hlow : low = true → (mntiOutB C r m wA wB).card ≤ 2) :
    (unitNbs M.X wB ∩ B).card ≤
      if low then min (2 - (if ra then 1 else 0))
        (4 - (if aw then 1 else 0) - (if aqR then 1 else 0) - (if ra then 1 else 0))
      else 4 - (if aw then 1 else 0) - (if aqR then 1 else 0) - (if ra then 1 else 0) := by
  classical
  have hfull := (mnti_charged_degree_bounds (SA := ∅) d false aqR aw false ra
    (by simp) hR hW (by simp) (by simp) (by simp) hp hq hw (by simp) hs).2
  cases hl : low
  · simpa only [hl, Bool.false_eq_true, ↓reduceIte] using hfull
  · simp only [↓reduceIte, le_min_iff]
    refine ⟨?_, hfull⟩
    have hb := hlow hl
    cases hra : ra
    · have h := mnti_extB_le_outCard (wB := wB) hp hq hw
      simpa only [hra, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] using h.trans hb
    · obtain ⟨u, hu, hub⟩ := hs hra
      have h := mnti_extB_add_one_le_outCard hp hq hw hu hub
      simp only [↓reduceIte]
      omega

/-- Phase A with the exact v9 full/low budget discharged from actual outward sets. -/
theorem mnti_stepA_compl_exact {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {c : Nat} (hcD : c + 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    {i i1 i2 : Fin C.poly.verts.length}
    (hi : i = intVert C (cycShift (numIntervals_pos C) r0 t) c)
    (h1 : C.poly.next i = i1) (h2 : C.poly.next i1 = i2)
    {L4_is_zero : Bool} {F : Open6Frontier M L4_is_zero} {P : List DP6}
    {has_sL aqL sa aw low : Bool} {W : Finset Plane}
    (hcov : Open6Cov C F i) (hcompl : Open6Compl F W)
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F.proc)
    (hP : SoundPool6 F P)
    (hsL_eq : F.sM.isSome = has_sL)
    (hdeg_a : (unitNbs M.X (C.poly.v i1)).card = 4)
    (htriL : isTriEdge M.X C i) (hnot_triR : ¬ isTriEdge M.X C i1)
    (htriR2 : isTriEdge M.X C i2)
    (hqM_eq : F.qM = some (qInt (C.poly.v i) (C.poly.v i1)))
    (wA wB : Plane)
    (d : MntiCornerData C (cycShift (numIntervals_pos C) r0 t) c wA wB)
    (hL : aqL = true → dist wA (ivQ C (cycShift (numIntervals_pos C) r0 t) c) = 1)
    (hW : aw = true → dist wA wB = 1)
    (hwb : wB ∉ F.charged)
    (hs : sa = true → ∃ s ∈ mntiOutA C (cycShift (numIntervals_pos C) r0 t) c wA wB, s ∉ F.charged)
    (hlow : low = true → (mntiOutA C (cycShift (numIntervals_pos C) r0 t) c wA wB).card ≤ 2)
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
    (hwA_qM : ∀ q, F.qM = some q → dist wA q = 1 → aqL = true)
    (hwA_sM : ∀ u, F.sM = some u → dist wA u = 1 → sa = true)
    (hknown : ∀ x, (x = F.pM ∨ F.qM = some x) →
      ∀ v ∈ unitNbs M.X x, v ∈ W ∨ v ∈ F.proc →
        v ∈ insert (C.poly.v i1) (insert wA (insert F.pM (insOpt F.qM (insOpt F.sM F.charged))))) :
    ∃ S : MidNtStepA F has_sL aqL sa (if low then min (2 - (if sa then 1 else 0)) (4 - (if aqL then 1 else 0) - (if sa then 1 else 0) - (if aw then 1 else 0)) else 4 - (if aqL then 1 else 0) - (if sa then 1 else 0) - (if aw then 1 else 0)),
      S.pA = C.poly.v i1 ∧ S.wA = wA ∧
      MidNtCov C S.nextFrontier i1 ∧
      MidNtCompl S.nextFrontier W ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1))
        S.nextFrontier.proc ∧
      SoundPoolMidNt S.nextFrontier (poolBridgeMidNtStepA L4_is_zero has_sL aqL sa (if low then min (2 - (if sa then 1 else 0)) (4 - (if aqL then 1 else 0) - (if sa then 1 else 0) - (if aw then 1 else 0)) else 4 - (if aqL then 1 else 0) - (if sa then 1 else 0) - (if aw then 1 else 0)) P) := by
  subst hi; subst h1; subst h2
  have hwAX : wA ∈ M.X := (Finset.mem_filter.mp d.hA).1
  have hwAnb : dist (C.poly.v (C.poly.next (intVert C (cycShift (numIntervals_pos C) r0 t) c))) wA = 1 := by
    simpa only [ivP, intVert_next] using (Finset.mem_filter.mp d.hA).2
  have hwA_left : dist (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) c)) wA ≠ 1 := by
    intro hd
    rcases common_unit_nb_eq_qInt_or_qExt (C.edge_dist_one _) hd hwAnb with he | he
    · exact hwA_ne.2.2.2 he
    · exact C.qExt_not_mem _ (he ▸ hwAX)
  have hwA_only_proc : ∀ x ∈ F.proc, dist x wA = 1 → aqL = true ∧ F.qM = some x := by
    intro x hx hd
    have hp : x ≠ F.pM := by
      intro he
      rw [he, hcov.hpM] at hd
      exact hwA_left hd
    by_cases hq : F.qM = some x
    · exact ⟨hwA_qM x hq (by simpa only [dist_comm] using hd), hq⟩
    · have hv := hcov.hcov_inner x hx hp hq (Finset.mem_filter.mpr ⟨hwAX, hd⟩)
      rcases Finset.mem_union.mp hv with hc | hdf
      · exact False.elim (hwA_fresh.2.1 hc)
      · rcases (mem_open6Deferred_iff F wA).mp hdf with he | he | he
        · exact False.elim (hwA_fresh.1 (he ▸ F.hpM_mem))
        · exact False.elim (hwA_fresh.2.2.1 wA he rfl)
        · exact False.elim (hwA_fresh.2.2.2 wA he rfl)
  have hpa : ivP C (cycShift (numIntervals_pos C) r0 t) (c + 1) ∉ F.charged := by
    simpa only [ivP, intVert_next] using hpA_fresh.2.1
  have hqa : ivQ C (cycShift (numIntervals_pos C) r0 t) c ∉ F.charged := by
    simpa only [ivQ, intVert_next] using (F.hqM_spec _ hqM_eq).2.1
  have hb := mnti_left_mode_budget d aqL aw sa low hL hW hpa hqa hwb hs hlow
  exact midnt_stepA_compl hg ht hnm1 hcD rfl rfl rfl hcov hcompl hown hP hsL_eq
    hdeg_a htriL hnot_triR htriR2 hqM_eq wA hwA_nbs hwA_ne hpA_fresh hpB_fresh
    hwA_fresh hpA_no_sM hwA_only_proc hwA_qM hb hwA_sM hknown

/-- Phase B with the exact v9 full/low budget and arbitrary right flank. -/
theorem mnti_toRun_compl_exact {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {c : Nat} (hc1 : 1 ≤ c) (hcD : c + 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    {i i1 i2 : Fin C.poly.verts.length}
    (hi : i = intVert C (cycShift (numIntervals_pos C) r0 t) c)
    (h1 : C.poly.next i = i1) (h2 : C.poly.next i1 = i2)
    {F : MidNtFrontier M} {P : List DPMidNt}
    {has_rR aw aqR ra low : Bool} {qR1_ext : Nat} {W : Finset Plane}
    (hcov : MidNtCov C F i) (hcompl : MidNtCompl F W)
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F.proc)
    (hP : SoundPoolMidNt F P)
    (hnt : ¬ isTriEdge M.X C i)
    (htriL0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (c - 1)))
    (htriR : isTriEdge M.X C i1)
    (wB : Plane)
    (d : MntiCornerData C (cycShift (numIntervals_pos C) r0 t) (c - 1) F.wA wB)
    (hR : aqR = true → dist wB (ivQ C (cycShift (numIntervals_pos C) r0 t) (c + 1)) = 1)
    (hW : aw = true → dist F.wA wB = 1)
    (hwB_nbs : unitNbs M.X (C.poly.v i1) =
      {C.poly.v i, C.poly.v i2, qInt (C.poly.v i1) (C.poly.v i2), wB})
    (hwB_ne : wB ≠ C.poly.v i ∧ wB ≠ C.poly.v i1 ∧ wB ≠ C.poly.v i2 ∧
      wB ≠ qInt (C.poly.v i1) (C.poly.v i2))
    (r1 : Option Plane) (hr1_eq : r1.isSome = has_rR)
    (hs : ra = true → ∃ s ∈ mntiOutB C (cycShift (numIntervals_pos C) r0 t) (c - 1) F.wA wB,
      s ∉ F.charged \ insOpt r1 ∅)
    (hlow : low = true → (mntiOutB C (cycShift (numIntervals_pos C) r0 t) (c - 1) F.wA wB).card ≤ 2)
    (hpB_fresh : C.poly.v i1 ∉ F.proc ∧ C.poly.v i1 ∉ F.charged)
    (hpNext_fresh : C.poly.v i2 ∉ F.proc ∧ C.poly.v i2 ∉ F.charged)
    (hwB_fresh : wB ∉ F.proc ∧ wB ∉ F.charged)
    (hqB_fresh : qInt (C.poly.v i1) (C.poly.v i2) ∉ F.proc ∧
      qInt (C.poly.v i1) (C.poly.v i2) ∉ F.charged)
    (hWrev : dist F.wA wB = 1 → aw = true)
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
    ∃ S : MidNtToRunStep F has_rR aw aqR ra (if low then min (2 - (if ra then 1 else 0)) (4 - (if aw then 1 else 0) - (if aqR then 1 else 0) - (if ra then 1 else 0)) else 4 - (if aw then 1 else 0) - (if aqR then 1 else 0) - (if ra then 1 else 0)) qR1_ext,
      S.pB = C.poly.v i1 ∧ S.wB = wB ∧ S.qB = qInt (C.poly.v i1) (C.poly.v i2) ∧
      RunFrontierCov C S.nextFrontier i1 ∧
      RunCompl S.nextFrontier W ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1))
        S.nextFrontier.proc ∧
      unitNbs M.X (C.poly.v i1) ⊆
        insert (C.poly.v i2) (insert (qInt (C.poly.v i1) (C.poly.v i2)) S.nextFrontier.charged) ∧
      SoundPool10 S.nextFrontier (poolBridgeMidNtToRun has_rR aw aqR ra (if low then min (2 - (if ra then 1 else 0)) (4 - (if aw then 1 else 0) - (if aqR then 1 else 0) - (if ra then 1 else 0)) else 4 - (if aw then 1 else 0) - (if aqR then 1 else 0) - (if ra then 1 else 0)) qR1_ext P) := by
  subst hi; subst h1; subst h2
  have hwBX : wB ∈ M.X := (Finset.mem_filter.mp d.hB).1
  have hwB_only_wA : ∀ x ∈ F.proc, dist x wB = 1 → aw = true ∧ x = F.wA := by
    intro x hx hd
    have hp : x ≠ F.pA := by
      intro he
      apply d.cross_nonadjacent.2.1
      have hc : c - 1 + 1 = c := by omega
      rw [he, hcov.hpA] at hd
      simpa only [hc, ivP, dist_comm] using hd
    by_cases hw : x = F.wA
    · exact ⟨hWrev (hw ▸ hd), hw⟩
    · have hv := hcov.hcov_inner x hx hp hw (Finset.mem_filter.mpr ⟨hwBX, hd⟩)
      simp only [Finset.mem_insert] at hv
      rcases hv with he | he | hc
      · exact False.elim (hwB_fresh.1 (he ▸ F.hpA_mem))
      · exact False.elim (hwB_fresh.1 (he ▸ F.hwA_mem))
      · exact False.elim (hwB_fresh.2 hc)
  have he : c - 1 + 2 = c + 1 := by omega
  have hp : ivP C (cycShift (numIntervals_pos C) r0 t) (c - 1 + 2) ∉ F.charged \ insOpt r1 ∅ := by
    intro hh
    have hn : ivP C (cycShift (numIntervals_pos C) r0 t) (c - 1 + 2) ∉ F.charged := by
      simpa only [he, ivP, intVert_next] using hpB_fresh.2
    exact hn (Finset.mem_sdiff.mp hh).1
  have hq : ivQ C (cycShift (numIntervals_pos C) r0 t) (c - 1 + 2) ∉ F.charged \ insOpt r1 ∅ := by
    intro hh
    have hn : ivQ C (cycShift (numIntervals_pos C) r0 t) (c - 1 + 2) ∉ F.charged := by
      simpa only [he, ivQ, intVert_next] using hqB_fresh.2
    exact hn (Finset.mem_sdiff.mp hh).1
  have hb := mnti_right_mode_budget d aqR aw ra low (by simpa only [he] using hR) hW
    hp hq (fun hh => F.hwA_not_ch (Finset.mem_sdiff.mp hh).1) hs hlow
  exact midnt_toRun_compl hg ht hnm1 hc1 hcD rfl rfl rfl hcov hcompl hown hP
    hnt htriL0 htriR wB hwB_nbs hwB_ne r1 hr1_eq hpB_fresh hpNext_fresh hwB_fresh hqB_fresh
    hwB_only_wA hb hqB_no_proc hqB_ext hwB_qB hr1_spec hknown

/-- Separation includes the last possible merged apex immediately before the corner. -/
theorem m5i_u5_merged_left_sep_inclusive {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {k j : ℕ} {u5 : Plane} {adj_L adj_R : Bool}
    (hT : intTEff C r ≤ 5 * Real.pi / 6)
    (hs : M5iCornerShape C r k u5 adj_L adj_R) (hj : j ≤ k + 1)
    (hang : walkAngle C (deg3Idx C r) j - walkAngle C (deg3Idx C r) (j + 1) ≤ Real.pi / 3) :
    1 < dist u5 (mergedApex C r j) := by
  have hD := hs.hkD
  have hpi := Real.pi_pos
  obtain ⟨hu, hlo, hhi⟩ := hs.sector
  let θ := fun n => walkAngle C (deg3Idx C r) n
  let γ := cornerAngle C (deg3Idx C r) (k + 2) u5
  have hedge : ∀ n, ivP C r (n + 1) - ivP C r n = uVec (θ n) :=
    fun n => edge_uVec_eq C (deg3Idx C r) n
  have hq : ivQ C r (j + 1) = ivP C r (j + 2) + uVec (θ (j + 1) + 2 * Real.pi / 3) :=
    qInt_eq_add_uVec_right (hedge (j + 1))
  have ht : mergedApex C r j - ivQ C r (j + 1) = uVec (θ j + 2 * Real.pi / 3) := by
    have h := qInt_eq_add_uVec_right (hedge j)
    change ivQ C r j = ivP C r (j + 1) + uVec (θ j + 2 * Real.pi / 3) at h
    unfold mergedApex
    rw [h]; abel
  have htne : mergedApex C r j ≠ ivQ C r (j + 1) := by
    intro he
    have h := mergedApex_dist_right C r j
    rw [he, dist_self] at h; norm_num at h
  have huq : u5 ≠ ivQ C r (j + 1) := by
    by_cases he : j + 1 = k + 2
    · rw [he]; exact hs.hu5_ne.2.2.2.1
    · intro heq
      have hd := m5i_hu5_qL hT hs (j := j + 1) (by omega)
      rw [heq, dist_self] at hd
      linarith
  have hdist : 1 ≤ dist u5 (ivQ C r (j + 1)) :=
    M.hX hs.mem_X (ivQ_mem_X C r (hs.htri (j + 1) (by omega))) huq
  refine one_lt_dist_of_dot_nonpos hdist htne ?_
  have hdiff : u5 - ivQ C r (j + 1) =
      (∑ n ∈ Finset.Ico (j + 2) (k + 3), uVec (θ n)) + uVec γ -
        uVec (θ (j + 1) + 2 * Real.pi / 3) := by
    have hsum := polyline_diff_eq_sum_Ico C (deg3Idx C r) (by omega : j + 2 ≤ k + 3)
    change ivP C r (k + 3) - ivP C r (j + 2) = _ at hsum
    rw [hu, hq, ← hsum]; dsimp [γ]; abel
  rw [hdiff, ht, dot2_sub_left, dot2_add_left]
  have hsum : dot2 (∑ n ∈ Finset.Ico (j + 2) (k + 3), uVec (θ n))
      (uVec (θ j + 2 * Real.pi / 3)) ≤ 0 := by
    rw [dot2_sum_left]
    refine Finset.sum_nonpos fun n hn => ?_
    obtain ⟨hn1, hn2⟩ := Finset.mem_Ico.mp hn
    have hb := interval_walkAngle_span C r hT (k₁ := j) (k₂ := n) (by omega) (by omega)
    rw [dot2_uVec_eq_cos, cos_rev]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le (by dsimp [θ]; linarith) (by dsimp [θ]; linarith)
  have hc1 : dot2 (uVec γ) (uVec (θ j + 2 * Real.pi / 3)) ≤ 1 / 2 := by
    rw [dot2_uVec_eq_cos, cos_rev, ← Real.cos_pi_div_three]
    have h1 := interval_walkAngle_span C r hT (k₁ := j) (k₂ := k + 2) (by omega) (by omega)
    have h2 := interval_walkAngle_span C r hT (k₁ := j) (k₂ := k + 3) (by omega) (by omega)
    apply Real.cos_le_cos_of_nonneg_of_le_pi (by linarith)
    · dsimp [θ, γ]; linarith
    · dsimp [θ, γ]; linarith
  have hc2 : 1 / 2 ≤ dot2 (uVec (θ (j + 1) + 2 * Real.pi / 3))
      (uVec (θ j + 2 * Real.pi / 3)) := by
    rw [dot2_uVec_eq_cos, cos_rev,
      show θ j + 2 * Real.pi / 3 - (θ (j + 1) + 2 * Real.pi / 3) = θ j - θ (j + 1) by ring,
      ← Real.cos_pi_div_three]
    have h1 := interval_walkAngle_span C r hT (k₁ := j) (k₂ := j + 1) (by omega) (by omega)
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by dsimp [θ]; linarith) (by linarith) hang
  linarith

/-- Even a deferred merged apex cannot be adjacent to the untouched future run. -/
theorem mergedT_sep_future_except_pq {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {E m : ℕ} {Wx U : Finset Plane} {F : RunFrontier M}
    (h : MergedTCore C r E m Wx U F) {x : Plane} (hx : x ∈ F.proc)
    (hp : x ≠ F.pPrev) (hq : x ≠ F.qPrev) {y : Plane}
    (hy : y ∈ runFutureSet C r E m) : dist x y ≠ 1 := by
  by_cases ht : F.tPrev = some x
  · intro hd
    have hm : y ∈ unitNbs M.X x := Finset.mem_filter.mpr
      ⟨((mem_runFutureSet_iff C r E m).mp hy).1, hd⟩
    rcases Finset.mem_insert.mp ((h.htPrev_spec x ht).2 hm) with he | hh
    · exact (h.hfresh y hy).1 (he ▸ F.hq_mem)
    · rcases Finset.mem_union.mp hh with hc | hu
      · exact (h.hfresh y hy).2 hc
      · exact (h.hU y hu).2.2.2.2.2 hy
  · exact h.sep_future hx (by
      rintro (he | he | he)
      · exact hp he
      · exact hq he
      · exact ht he) hy

/-- Processed-set separation for arbitrary merged frontiers. -/
theorem m5i_u5_not_processed_merged {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {k : ℕ} {u5 : Plane} {adj_L adj_R : Bool}
    (hT : intTEff C r ≤ 5 * Real.pi / 6)
    (hs : M5iCornerShape C r k u5 adj_L adj_R)
    {Wx U : Finset Plane} {F : RunFrontier M}
    (hinv : MergedTCore C r (intLen C r) (k + 1) Wx U F) : u5 ∉ F.proc := by
  classical
  have hD := hs.hkD
  have hu : dist (ivP C r (k + 3)) u5 = 1 := by
    have huN : u5 ∈ unitNbs M.X (ivP C r (k + 3)) := by rw [hs.hu5_nbs]; simp
    exact (Finset.mem_filter.mp huN).2
  have hp : u5 ≠ F.pPrev := by
    rw [hinv.hpPrev]
    intro he
    rw [he, dist_comm] at hu
    exact (interval_p_p_dist_gt_one C r (j₁ := k + 1) (j₂ := k + 3)
      (by omega) (by omega)).2.1 hu
  have hq : u5 ≠ F.qPrev := by
    rw [hinv.hqPrev]
    intro he
    have h := m5i_hu5_qL hT hs (j := k + 1) le_rfl
    rw [he, dist_self] at h
    linarith
  intro hproc
  exact mergedT_sep_future_except_pq hinv hproc hp hq
    (ivP_mem_runFutureSet C r (j := k + 3) (by omega) (by omega)) (by rwa [dist_comm])


/-- Processed-set separation for arbitrary merged frontiers. -/
theorem m5i_u5_local_processed_sep_merged {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {k : ℕ} {u5 x : Plane} {adj_L adj_R : Bool}
    (hT : intTEff C r ≤ 5 * Real.pi / 6)
    (hs : M5iCornerShape C r k u5 adj_L adj_R)
    {Wx U : Finset Plane} {F : RunFrontier M}
    (hinv : MergedTCore C r (intLen C r) (k + 1) Wx U F)
    (hx : x ∈ F.proc) {b : GeomBlockSpec} {ek : EndKind}
    (hown : LeftEndpoint C (deg3Idx C r) 0 (intLen C r) b ek x) : dist x u5 ≠ 1 := by
  classical
  have hD := hs.hkD
  have hp : ∀ j, j ≤ intLen C r → ivP C r j ∈ F.proc → dist (ivP C r j) u5 ≠ 1 := by
    intro j hj hjp
    by_cases hjk : j ≤ k + 1
    · rw [dist_comm]; exact ne_of_gt (m5i_u5_boundary_left_sep hT hs hjk)
    · exact False.elim ((hinv.hfresh _ (ivP_mem_runFutureSet C r (by omega) hj)).1 hjp)
  have hq : ∀ j, j < intLen C r → ivQ C r j ∈ F.proc → dist (ivQ C r j) u5 ≠ 1 := by
    intro j hj hjp
    by_cases hjk : j ≤ k + 1
    · rw [dist_comm]; exact ne_of_gt (m5i_hu5_qL hT hs hjk)
    · exact False.elim ((hinv.hfresh _ (ivQ_mem_runFutureSet C r (by omega) hj (hs.htri j hj))).1 hjp)
  have hn : ∀ c, 1 ≤ c → c < intLen C r → x ∈ unitNbs M.X (ivP C r c) → dist x u5 ≠ 1 := by
    intro c hc hcD hnb
    by_cases he : c = k + 3
    · rw [he, hs.hu5_nbs] at hnb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
      rcases hnb with rfl | rfl | rfl | rfl | rfl
      · exact hp _ (by omega) hx
      · exact hp _ (by omega) hx
      · exact hq _ (by omega) hx
      · exact hq _ (by omega) hx
      · simp
    · obtain ⟨c0, rfl⟩ : ∃ c0, c = c0 + 1 := ⟨c - 1, by omega⟩
      have hh := (deg4_tri_tri_unitNbs C (intVert C r (c0 + 1))
        (hs.hdeg _ hc hcD he) (by rw [prev_intVert_succ]; exact hs.htri _ (by omega))
        (hs.htri _ hcD)).2.2.2.2.2.2.2
      rw [prev_intVert_succ, next_intVert] at hh
      change unitNbs M.X (ivP C r (c0 + 1)) =
        {ivP C r c0, ivP C r (c0 + 2), ivQ C r c0, ivQ C r (c0 + 1)} at hh
      rw [hh] at hnb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
      rcases hnb with rfl | rfl | rfl | rfl
      · exact hp _ (by omega) hx
      · exact hp _ (by omega) hx
      · exact hq _ (by omega) hx
      · exact hq _ (by omega) hx
  cases hown with
  | p1 h => exact hp _ (by omega) hx
  | q0 h _ =>
    have he : intLen C r - 1 + 1 = intLen C r := by omega
    have hx' : ivQ C r (intLen C r - 1) ∈ F.proc := by simpa only [ivQ, ivP, intVert, shiftVert, he] using hx
    simpa only [ivQ, ivP, intVert, shiftVert, he] using hq (intLen C r - 1) (by omega) hx'
  | pDeep a _ ha _ _ => exact hp a (by omega) hx
  | qDeep a _ ha _ _ _ => exact hq a (by omega) hx
  | tApex a _ _ ha _ _ _ _ hang =>
    change dist (mergedApex C r a) u5 ≠ 1
    change mergedApex C r a ∈ F.proc at hx
    by_cases hak : a ≤ k
    · rw [dist_comm]; exact ne_of_gt (m5i_u5_merged_left_sep hT hs hak hang)
    · have hfut : ivQ C r (a + 1) ∈ runFutureSet C r (intLen C r) (k + 1) :=
        ivQ_mem_runFutureSet C r (by omega) (by omega) (hs.htri _ (by omega))
      have hpx : mergedApex C r a ≠ F.pPrev := by
        rw [hinv.hpPrev]
        intro he
        have h := mergedApex_dist_right C r a
        rw [he, dist_comm] at h
        exact (interval_p_q_dist_gt_one_right C r hT (by omega) (by omega)).2.1 h
      have hqx : mergedApex C r a ≠ F.qPrev := by
        rw [hinv.hqPrev]
        intro he
        by_cases hae : a = k + 1
        · have he' : ivQ C r (a + 1) = ivP C r (a + 1) := by
            rw [← hae] at he
            unfold mergedApex at he
            exact add_left_cancel (sub_eq_iff_eq_add.mp he)
          have hd := (ivQ_dists C r (a + 1)).1
          rw [he', dist_self] at hd; norm_num at hd
        · have hd := mergedApex_dist_right C r a
          rw [he, dist_comm] at hd
          exact (interval_q_q_dist_gt_one C r hT (by omega) (by omega)).2.1 hd
      exact False.elim (mergedT_sep_future_except_pq hinv hx hpx hqx hfut (by rw [dist_comm]; exact mergedApex_dist_right C r a))
  | intNbTri c _ γ u hc hcD _ _ _ _ _ _ hu _ _ =>
    apply hn c (by omega) hcD
    refine Finset.mem_filter.mpr ⟨F.hproc_sub hx, ?_⟩
    rw [hu]; exact unit_step_dist _ _
  | intNbMidNt c _ _ γ u hc hcD _ _ _ _ _ _ _ _ hu _ _ _ =>
    apply hn c (by omega) (by omega)
    refine Finset.mem_filter.mpr ⟨F.hproc_sub hx, ?_⟩
    rw [hu]; exact unit_step_dist _ _


/-- Processed-set separation for arbitrary merged frontiers. -/
theorem m5i_u5_shifted_processed_sep_merged {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {k : ℕ} {u5 x : Plane} {adj_L adj_R : Bool}
    (hT : intTEff C r ≤ 5 * Real.pi / 6)
    (hs : M5iCornerShape C r k u5 adj_L adj_R)
    {Wx U : Finset Plane} {F : RunFrontier M}
    (hinv : MergedTCore C r (intLen C r) (k + 1) Wx U F)
    (hx : x ∈ F.proc) {b : GeomBlockSpec} {ek : EndKind}
    {i₀ : Fin C.poly.verts.length} {lo hi : ℕ}
    (hsh : shiftVert C i₀ lo = deg3Idx C r) (hlen : hi = lo + intLen C r)
    (hown : LeftEndpoint C i₀ lo hi b ek x) : dist x u5 ≠ 1 := by
  classical
  have hD := hs.hkD
  have hp : ∀ j, j ≤ intLen C r → ivP C r j ∈ F.proc → dist (ivP C r j) u5 ≠ 1 := by
    intro j hj hjp
    by_cases hjk : j ≤ k + 1
    · rw [dist_comm]; exact ne_of_gt (m5i_u5_boundary_left_sep hT hs hjk)
    · exact False.elim ((hinv.hfresh _ (ivP_mem_runFutureSet C r (by omega) hj)).1 hjp)
  have hq : ∀ j, j < intLen C r → ivQ C r j ∈ F.proc → dist (ivQ C r j) u5 ≠ 1 := by
    intro j hj hjp
    by_cases hjk : j ≤ k + 1
    · rw [dist_comm]; exact ne_of_gt (m5i_hu5_qL hT hs hjk)
    · exact False.elim ((hinv.hfresh _ (ivQ_mem_runFutureSet C r (by omega) hj (hs.htri j hj))).1 hjp)
  have hn : ∀ c, 1 ≤ c → c < intLen C r → x ∈ unitNbs M.X (ivP C r c) → dist x u5 ≠ 1 := by
    intro c hc hcD hnb
    by_cases he : c = k + 3
    · rw [he, hs.hu5_nbs] at hnb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
      rcases hnb with rfl | rfl | rfl | rfl | rfl
      · exact hp _ (by omega) hx
      · exact hp _ (by omega) hx
      · exact hq _ (by omega) hx
      · exact hq _ (by omega) hx
      · simp
    · obtain ⟨c0, rfl⟩ : ∃ c0, c = c0 + 1 := ⟨c - 1, by omega⟩
      have hh := (deg4_tri_tri_unitNbs C (intVert C r (c0 + 1))
        (hs.hdeg _ hc hcD he) (by rw [prev_intVert_succ]; exact hs.htri _ (by omega))
        (hs.htri _ hcD)).2.2.2.2.2.2.2
      rw [prev_intVert_succ, next_intVert] at hh
      change unitNbs M.X (ivP C r (c0 + 1)) =
        {ivP C r c0, ivP C r (c0 + 2), ivQ C r c0, ivQ C r (c0 + 1)} at hh
      rw [hh] at hnb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
      rcases hnb with rfl | rfl | rfl | rfl
      · exact hp _ (by omega) hx
      · exact hp _ (by omega) hx
      · exact hq _ (by omega) hx
      · exact hq _ (by omega) hx
  have hrew : ∀ a, lo ≤ a → shiftVert C i₀ a = intVert C r (a - lo) := by
    intro a ha
    change _ = shiftVert C (deg3Idx C r) (a - lo)
    rw [← hsh, shiftVert_add]; congr 1; omega
  cases hown with
  | p1 h =>
    have he : hi - 1 - lo = intLen C r - 1 := by omega
    rw [hrew (hi - 1) (by omega), he] at hx ⊢
    exact hp _ (by omega) hx
  | q0 h _ =>
    have he : hi - 1 - lo = intLen C r - 1 := by omega
    have he' : hi - lo = intLen C r - 1 + 1 := by omega
    rw [hrew (hi - 1) (by omega), hrew hi (by omega), he, he'] at hx ⊢
    exact hq _ (by omega) hx
  | pDeep a hlo hhi _ _ =>
    rw [hrew a hlo] at hx ⊢
    exact hp _ (by omega) hx
  | qDeep a hlo hhi _ _ _ =>
    rw [hrew a hlo, hrew (a + 1) (by omega), show a + 1 - lo = a - lo + 1 by omega] at hx ⊢
    exact hq _ (by omega) hx
  | tApex a hht hlo hhi ha hm htr1 htr2 hang =>
    have h1 := hrew a hlo
    have h2 := hrew (a + 1) (by omega)
    have h3 := hrew (a + 2) (by omega)
    rw [show a + 1 - lo = a - lo + 1 by omega] at h2
    rw [show a + 2 - lo = a - lo + 2 by omega] at h3
    rw [h1, h2, h3] at hx ⊢
    rw [h1] at htr1
    rw [h2] at htr2
    have hang' : walkAngle C (deg3Idx C r) (a - lo) -
        walkAngle C (deg3Idx C r) (a - lo + 1) ≤ Real.pi / 3 := by
      have hA := walkAngle_shift_diff C i₀ lo (a - lo)
      have hB := walkAngle_shift_diff C i₀ lo (a - lo + 1)
      rw [hsh, show lo + (a - lo) = a by omega] at hA
      rw [hsh, show lo + (a - lo + 1) = a + 1 by omega] at hB
      linarith
    exact m5i_u5_local_processed_sep_merged hT hs hinv hx
      (LeftEndpoint.tApex (a - lo) hht (by omega) (by omega) ha hm htr1 htr2 hang')
  | intNbTri c _ γ u hc hcD _ _ _ _ _ _ hu _ _ =>
    apply hn (c - lo) (by omega) (by omega)
    refine Finset.mem_filter.mpr ⟨F.hproc_sub hx, ?_⟩
    have hd : dist (C.poly.v (shiftVert C i₀ c)) x = 1 := by rw [hu]; exact unit_step_dist _ _
    rwa [hrew c (by omega)] at hd
  | intNbMidNt c _ _ γ u hc hcD _ _ _ _ _ _ _ _ hu _ _ _ =>
    apply hn (c - lo) (by omega) (by omega)
    refine Finset.mem_filter.mpr ⟨F.hproc_sub hx, ?_⟩
    have hd : dist (C.poly.v (shiftVert C i₀ c)) x = 1 := by rw [hu]; exact unit_step_dist _ _
    rwa [hrew c (by omega)] at hd


/-- Processed-set separation for arbitrary merged frontiers. -/
theorem m5i_u5_far_merged {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {k : ℕ} {u5 : Plane} {adj_L adj_R : Bool}
    (hs : M5iCornerShape C (cycShift (numIntervals_pos C) r0 t) k u5 adj_L adj_R)
    {U : Finset Plane} {F : RunFrontier M}
    (hinv : MergedTRunInv C nodeGeom r0 rule t
      (intLen C (cycShift (numIntervals_pos C) r0 t)) (k + 1) U F) :
    u5 ∉ F.proc ∧ ∀ x ∈ F.proc, dist x u5 ≠ 1 := by
  classical
  let r := cycShift (numIntervals_pos C) r0 t
  let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
  let b := blockOf rule.la t
  let i₀ := winBaseIdx C r0 rule.la
  let off := winOffExt C r0 rule.la rule.nodes.length
  have hT := hg.hT_bound t ht hnm1
  have hD := hs.hkD
  have hb : b < blocks.length := blockOf_lt_length nodeGeom (rule := rule) ht
  have hsh : shiftVert C i₀ (off b) = deg3Idx C r := shiftVert_winOffExt_blockOf C r0 ht.le
  have hlen : off (b + 1) = off b + intLen C r := winOffExt_blockOf_succ C r0 ht
  have hget : blocks.getD b defaultBlockSpec = nodeGeom (rule.nodes[t]'ht) := by
    rw [list_getD_eq_getElem' blocks b defaultBlockSpec hb]
    exact ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht
  have hnb : u5 ∈ unitNbs M.X (ivP C r (k + 3)) := by rw [hs.hu5_nbs]; simp
  have hy := (interval_u5_endpoints hg ht hnm1 (c := k + 3) (by omega) (by omega)
    (hs.htri (k + 2) (by omega)) (hs.htri (k + 3) (by omega)) hnb
    hs.hu5_ne.1 hs.hu5_ne.2.2.1 hs.hu5_ne.2.2.2.1 hs.hu5_ne.2.2.2.2).2
  refine ⟨m5i_u5_not_processed_merged hT hs hinv.core, ?_⟩
  intro x hx
  have ho := hinv.hown x hx
  rcases ho with he | ⟨i, hi, hib, kL, hL⟩
  · have hpD : C.poly.v (shiftVert C i₀ (off (b + 1))) = ivP C r (intLen C r) := by
      rw [hlen, ← shiftVert_add, hsh]; rfl
    have hxD : ivP C r (intLen C r) ∈ F.proc := by rw [← hpD, ← he]; exact hx
    exact False.elim ((hinv.core.hfresh _ (ivP_mem_runFutureSet C r (by omega) le_rfl)).1 hxD)
  · obtain ⟨i', hi', kL', _, hiB, hL', hmax⟩ := leftEndpoint_max_rep hg hi (by change b + 1 ≤ blocks.length; omega) hL
    by_cases hic : i' = b
    · subst i'
      exact m5i_u5_shifted_processed_sep_merged hT hs hinv.core hx hsh hlen hL'
    have hil : i' < b := by dsimp [b] at *; omega
    by_cases hadj : b = i' + 1
    · by_cases hkq : kL' = .q0
      · subst kL'
        obtain ⟨hxq, htr⟩ := leftEndpoint_q0_eq hL'
        have hpos := ruleWindowGeom_block_len_pos hg hi'
        have hprev : C.poly.prev (shiftVert C i₀ (off (i' + 1))) =
            shiftVert C i₀ (off (i' + 1) - 1) := by
          have hn := shiftVert_next C i₀ (off (i' + 1) - 1)
          rw [show off (i' + 1) - 1 + 1 = off (i' + 1) by dsimp [off] at *; omega] at hn
          rw [← hn, C.poly.prev_next]
        have htri := ruleWindowGeom_tri_of_tL hg hi' htr
        have hfirst : isTriEdge M.X C (deg3Idx C r) := by simpa only [intVert_zero] using hs.htri 0 (by omega)
        have hshared := (tri_deg3_shared_apex M.hX C (deg3Idx C r) (deg3Idx_deg C r)
          (by rw [← hsh, hadj]; exact htri) hfirst).1
        have heq : x = ivQ C r 0 := by
          rw [hxq, ← hprev, ← hadj, hsh, hshared]
          simp only [ivQ, ← intVert_next, intVert_zero]
        rw [heq, dist_comm]
        exact ne_of_gt (m5i_hu5_qL hT hs (j := 0) (by omega))
      · have hgetL : blocks.getD i' defaultBlockSpec = blocks[i']'hi' := list_getD_eq_getElem' ..
        have hn : NonModeledPair blocks i' b kL' .deep := by
          cases hmL : (blocks[i']'hi').isM1 with
          | false =>
            unfold NonModeledPair
            simp only [hadj, ↓reduceIte]
            rw [← hadj, hget, hgetL]
            simp only [hmL, hnm1, Bool.not_false, and_self, ↓reduceIte]
            split_ifs <;> simp [hkq]
          | true =>
            have hk := leftEndpoint_of_m1_eq_p1 hg hi' hmL hL'
            unfold NonModeledPair
            simp only [hadj, ↓reduceIte]
            rw [← hadj, hget, hgetL]
            simp [hmL, hnm1, hk]
        exact (hcf hil hb hL' hy hn).2.1
    · have hn : NonModeledPair blocks i' b kL' .deep := by
        unfold NonModeledPair
        simp only [hadj, ↓reduceIte]
        split_ifs
        · simp
        · exact ⟨fun hk => hmax (by dsimp [b] at *; omega) hk, by simp⟩
      exact (hcf hil hb hL' hy hn).2.1


/-- Open extraction retains additional corner reservations in complement coverage. -/
theorem mergedTCore_extract_open6Compl_keep_reserved {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) {E m : ℕ} {Wx U : Finset Plane} {F : RunFrontier M}
    {P : List DP10} (hinv : MergedTCore C r E m Wx U F) (hP : SoundPool10 F P)
    (sM : Option Plane) (hsM : ∀ u, sM = some u → u ∈ U) (htU : ∀ x, F.tPrev = some x → ∀ u ∈ U, dist x u = 1 → sM = some u)
    {L4_ge_2 has_R_km2 has_L_km1 : Bool}
    (hs_eq : F.sPrev.isSome = (L4_ge_2 && has_R_km2 && !F.tPrev.isSome))
    (hr_eq : F.rCur.isSome = (has_L_km1 && !F.tPrev.isSome)) :
    ∃ F' : Open6Frontier M false,
      F'.proc = F.proc ∧ F'.pM = ivP C r m ∧ F'.qM = some (ivQ C r m) ∧ F'.sM = sM ∧
      F'.charged = insOpt F.tPrev (insOpt F.sPrev (insOpt F.rCur F.charged)) \ insOpt sM ∅ ∧
      Open6Cov C F' (intVert C r m) ∧
      Open6Compl F' (Wx ∪ runFutureSet C r E m ∪ U) ∧
      SoundPool6 F'
        (poolExtractRunToOpen6 L4_ge_2 has_R_km2 sM.isSome has_L_km1 F.tPrev.isSome P) := by
  classical
  have hspec : ∀ u, sM = some u →
      u ∈ M.X ∧ u ∉ F.proc ∧
      (∀ x ∈ F.proc, dist x u = 1 → x = F.qPrev ∨ F.tPrev = some x ∨ u ∈ F.charged) := by
    intro u hu
    refine ⟨(hinv.hU u (hsM u hu)).1, (hinv.hU u (hsM u hu)).2.1, fun x hx hd => ?_⟩
    rcases hinv.reserved_far (hsM u hu) hx hd with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have hdrop : ∀ u, F.rNext = some u → ∀ x ∈ F.proc, ¬ runIsActive F x → dist x u ≠ 1 := by
    intro u hu; rw [hinv.hrNext_spec] at hu; cases hu
  have htcov : ∀ t0, F.tPrev = some t0 →
      unitNbs M.X t0 ⊆ insert F.pPrev (insert F.qPrev
        (insOpt sM (insOpt F.tPrev (insOpt F.sPrev (insOpt F.rCur F.charged))))) := by
    intro t0 h0 v hv
    have h3 := (hinv.htPrev_spec t0 h0).2 hv
    simp only [Finset.mem_insert, mem_insOpt_iff]
    rcases Finset.mem_insert.mp h3 with h3 | h3
    · exact Or.inr (Or.inl h3)
    · rcases Finset.mem_union.mp h3 with h3 | h3
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h3)))))
      · exact Or.inr (Or.inr (Or.inl (htU t0 h0 v h3 (Finset.mem_filter.mp hv).2)))
  obtain ⟨F', h1, h2, h3, h4, hch, hcov, hP'⟩ :=
    extract_open6_charged C (L4_ge_2 := L4_ge_2) (has_R_km2 := has_R_km2)
      (has_R_km1 := sM.isSome) (has_L_km1 := has_L_km1) (t_km2_ex := F.tPrev.isSome)
      hinv.hcov hP sM hs_eq hr_eq rfl rfl hspec hdrop htcov
  refine ⟨F', h1, by rw [h2, hinv.hpPrev], by rw [h3, hinv.hqPrev], h4, hch, hcov, ?_, hP'⟩
  intro v hvX hvW hvP hvD
  have hdef := (not_congr (mem_open6Deferred_iff F' v)).mp hvD
  simp only [not_or] at hdef
  have hvS : sM ≠ some v := by rw [← h4]; exact hdef.2.2
  have hc := hinv.hcompl v hvX hvW (by rwa [← h1])
  rw [hch]
  refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
  · rcases Finset.mem_union.mp hc with hc | hd
    · simp [mem_insOpt_iff, hc]
    · rcases (mem_runDeferred_iff F v).mp hd with he | he | he | he | he | he
      · exact False.elim (hdef.1 (by rwa [h2]))
      · exact False.elim (hdef.2.1 (by rw [h3, he]))
      · simp [mem_insOpt_iff, he]
      · simp [mem_insOpt_iff, he]
      · simp [mem_insOpt_iff, he]
      · rw [hinv.hrNext_spec] at he; cases he
  · simpa [mem_insOpt_iff] using hvS


/-- Window-owned open extraction with additional corner reservations. -/
theorem mergedT_extract_open6Compl_keep_reserved {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    {t E m : ℕ} {U : Finset Plane} {F : RunFrontier M} {P : List DP10}
    (hinv : MergedTRunInv C nodeGeom r0 rule t E m U F) (hP : SoundPool10 F P)
    (sM : Option Plane) (hsM : ∀ u, sM = some u → u ∈ U) (htU : ∀ x, F.tPrev = some x → ∀ u ∈ U, dist x u = 1 → sM = some u)
    {L4_ge_2 has_R_km2 has_L_km1 : Bool}
    (hs_eq : F.sPrev.isSome = (L4_ge_2 && has_R_km2 && !F.tPrev.isSome))
    (hr_eq : F.rCur.isSome = (has_L_km1 && !F.tPrev.isSome)) :
    ∃ F' : Open6Frontier M false,
      F'.proc = F.proc ∧ F'.pM = ivP C (cycShift (numIntervals_pos C) r0 t) m ∧ F'.qM = some (ivQ C (cycShift (numIntervals_pos C) r0 t) m) ∧ F'.sM = sM ∧
      F'.charged = insOpt F.tPrev (insOpt F.sPrev (insOpt F.rCur F.charged)) \ insOpt sM ∅ ∧
      Open6Cov C F' (intVert C (cycShift (numIntervals_pos C) r0 t) m) ∧
      Open6Compl F' (cleanWx C nodeGeom r0 rule t ∪ runFutureSet C (cycShift (numIntervals_pos C) r0 t) E m ∪ U) ∧
      SoundPool6 F'
        (poolExtractRunToOpen6 L4_ge_2 has_R_km2 sM.isSome has_L_km1 F.tPrev.isSome P) ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
    (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F'.proc := by
  obtain ⟨F', h1, h2, h3, h4, hch, hcov, hc, hP'⟩ :=
    mergedTCore_extract_open6Compl_keep_reserved C _ hinv.core hP sM hsM htU hs_eq hr_eq
  exact ⟨F', h1, h2, h3, h4, hch, hcov, hc, hP', by rw [h1]; exact hinv.hown⟩


/-- At an L4=0 entry a newly exposed triangular apex can be attached at zero DP cost. -/
theorem open6L0_attach_apex {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {F : Open6Frontier M true} {i : Fin C.poly.verts.length} {P : List DP6} {W : Finset Plane}
    (hcov : Open6Cov C F i) (hcompl : Open6Compl F W) (hP : SoundPool6 F P)
    (hs : F.sM = none) (q : Plane) (hqX : q ∈ M.X) (hqp : q ∉ F.proc) (hqc : q ∉ F.charged)
    (hcompat : ∀ u, F.qM = some u → u = q)
    (honly : F.qM = none → ∀ x ∈ F.proc, dist x q = 1 → x = F.pM) :
    ∃ G : Open6Frontier M true,
      G.proc = F.proc ∧ G.charged = F.charged ∧ G.pM = F.pM ∧ G.qM = some q ∧ G.sM = none ∧
      Open6Cov C G i ∧ Open6Compl G W ∧ SoundPool6 G P := by
  classical
  let G : Open6Frontier M true :=
    { proc := F.proc
      hproc_sub := F.hproc_sub
      charged := F.charged
      hcharged_sub := F.hcharged_sub
      pM := F.pM
      hpM_mem := F.hpM_mem
      hpM_not_ch := F.hpM_not_ch
      qM := some q
      hqM_spec := by
        intro u hu
        cases hu
        exact ⟨hqX, hqc, fun he => hqp (he ▸ F.hpM_mem), hqp⟩
      sM := none
      hsM_spec := fun _ h => by cases h }
  have hdef : open6Deferred F ⊆ open6Deferred G := by
    intro x hx
    rcases (mem_open6Deferred_iff F x).mp hx with hx | hx | hx
    · exact (mem_open6Deferred_iff G x).mpr (Or.inl hx)
    · have he := hcompat x hx
      exact (mem_open6Deferred_iff G x).mpr (Or.inr (Or.inl (by change some q = some x; rw [he])))
    · rw [hs] at hx; cases hx
  refine ⟨G, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · refine ⟨hcov.hpM, hcov.hpPrev_ch, ?_⟩
    intro x hx hp _ v hv
    have hn : F.qM ≠ some x := fun he => (F.hqM_spec x he).2.2.2 hx
    rcases Finset.mem_union.mp (hcov.hcov_inner x hx hp hn hv) with hc | hd
    · exact Finset.mem_union_left _ hc
    · exact Finset.mem_union_right _ (hdef hd)
  · intro v hvX hvW hvp hvd
    exact hcompl v hvX hvW hvp (fun hh => hvd (hdef hh))
  · obtain ⟨dp, hdp, hsound⟩ := hP
    refine ⟨dp, hdp, ?_⟩
    intro kv hkv hpos
    obtain ⟨T, pre, hsub, hpre, hind, hne, hxp, hcp, _, hxq, hcq, _, hscore⟩ := hsound kv hkv hpos
    refine ⟨T, pre, hsub, hpre, hind, hne, hxp, hcp, (fun h => by cases h), hxq, ?_,
      (fun _ h => by cases h), hscore⟩
    intro u hu hnb
    have he : q = u := Option.some.inj hu
    subst u
    cases heq : F.qM with
    | none =>
      obtain ⟨_, _, x, hx, hd⟩ := Finset.mem_filter.mp hnb
      have hex : x = F.pM := honly heq x (hsub hx) hd
      have hxtrue : kv.1.xp = true := hxp.mp (hex ▸ hx)
      exact Or.inl (by simp [hxtrue])
    | some v =>
      have hvq := hcompat v heq
      simpa only [hvq] using hcq v heq (by simpa only [hvq] using hnb)

/-- L4=0 standard entry exposes q0 even when no incoming triangular apex is alive. -/
theorem mnti_L0_enter_std {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hD : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    {F0 : Frontier M} {P : List DP13} (hpre : PreBodyStd C nodeGeom r0 rule t F0)
    (hP : SoundPool13 F0 P) (qa_in : Bool) (hqa : F0.qCur.isSome = qa_in)
    (htri0 : isTriEdge M.X C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)))
    (W : Finset Plane)
    (hpW : ivP C (cycShift (numIntervals_pos C) r0 t) 1 ∈ W)
    (hqW : ivQ C (cycShift (numIntervals_pos C) r0 t) 0 ∈ W) :
    ∃ F : Open6Frontier M true,
      F.proc = F0.proc ∧ F.pM = ivP C (cycShift (numIntervals_pos C) r0 t) 0 ∧
      F.qM = some (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) ∧ F.sM = none ∧
      Open6Cov C F (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) ∧ Open6Compl F W ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F.proc ∧
      SoundPool6 F (poolFrontierToOpen6L0 qa_in P) := by
  classical
  let r := cycShift (numIntervals_pos C) r0 t
  let q := ivQ C r 0
  have he : q = qInt (C.poly.v (deg3Idx C r)) (C.poly.v (C.poly.next (deg3Idx C r))) := by
    dsimp [q, ivQ]; rw [← intVert_next, intVert_zero]
  have ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = true := by
    by_contra hn
    have hf : (nodeGeom (rule.nodes[t]'ht)).t0 = false := by simpa using hn
    exact (hg.hmatch t ht).2.2.2.2.2.2.1 hf hnm1 htri0
  have hqn := hpre.hqNext_fr ht ht0
  have hqp : q ∉ F0.proc := by rw [he]; exact hqn.1
  have hcompat : ∀ u, F0.qCur = some u → u = q := by
    intro u hu
    obtain ⟨hin, hue⟩ := hpre.hcov.hq_tri u hu
    rw [he]
    exact hue.trans (tri_deg3_shared_apex M.hX C (deg3Idx C r) (deg3Idx_deg C r) hin htri0).1
  have hqc : q ∉ F0.charged := by
    cases ho : F0.qCur with
    | none => rw [he]; exact (hqn.2 ho).1
    | some u => have h := (F0.hq_sub u ho).2.2; rwa [hcompat u ho] at h
  have hb := blockOf_lt_length nodeGeom (rule := rule) ht
  have hqF : q ∈ futureSelSet C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes)
      (blockOf rule.la t) := by
    refine (mem_futureSelSet_iff C _ _ _ _).mpr ⟨?_, _, hb, .q0, le_rfl, ?_⟩
    · rw [he]; exact htri0
    · change RightEndpoint C _ _ _ _ .q0 (qInt (C.poly.v (intVert C r 0)) (C.poly.v (intVert C r 1)))
      rw [intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le 0,
        intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le 1]
      exact RightEndpoint.q0 (by rw [winOffExt_blockOf_succ C r0 ht]; omega)
        (Or.inl (by rw [ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht]; exact ht0))
  obtain ⟨F, hproc, hpm, hqm, hsm, _, hch, hcov, hcompl, _, hpool⟩ :=
    open6Compl_of_frontier_L0 hg ht hpre hP qa_in hqa W
      (by simpa only [ivP, ← intVert_next, intVert_zero] using hpW)
      (fun _ => by simpa only [ivQ, ← intVert_next, intVert_zero] using hqW)
  have hqFc : q ∉ F.charged := by
    intro hh
    rcases hch q hh with hh | hh | hh
    · exact hqc hh
    · exact hpre.hs_not_fut q hh hqF
    · exact hh.2.1 hqW
  obtain ⟨G, hGp, hGc, hGpm, hGqm, hGsm, hGcov, hGcompl, hGP⟩ :=
    open6L0_attach_apex hcov hcompl hpool hsm q (by rw [he]; exact htri0)
      (by rwa [hproc]) hqFc
      (fun u hu => hcompat u (by rwa [hqm] at hu))
      (fun hn x hx hd => by
        rw [hqm] at hn
        rw [hpm]
        apply (hqn.2 hn).2 x (by rwa [hproc] at hx)
        rwa [← he])
  refine ⟨G, hGp.trans hproc, ?_, hGqm, hGsm, hGcov, hGcompl, ?_, hGP⟩
  · rw [hGpm, hpm]; exact hpre.hcov.hpCur.trans (by rw [ivP, intVert_zero])
  · rw [hGp, hproc, blockOf_succ]
    exact ownedBefore_step_of_mem C hb hpre.hown (fun _ => ⟨.deep, by
      rw [shiftVert_winOffExt_blockOf C r0 ht.le]
      simpa only [intVert_zero] using interval_p_leftDeep hg ht hnm1 (j := 0) (by omega)⟩)

/-- M1 entry into the zero-column non-triangular corner, with ownership advanced. -/
theorem mnti_L0_enter_m1 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = true)
    (hD : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    {Fm : M1OutFrontier M} {P : List DP14} {em_in : ℕ}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P) (hinv : WinInv2 C nodeGeom r0 rule em_in t (.m1 Fm))
    (W : Finset Plane) (hpW : ivP C (cycShift (numIntervals_pos C) r0 t) 1 ∈ W) :
    ∃ F : Open6Frontier M true,
      F.proc = Fm.proc ∧ F.pM = ivP C (cycShift (numIntervals_pos C) r0 t) 0 ∧
      F.qM = some (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) ∧ F.sM = none ∧
      Open6Cov C F (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) ∧ Open6Compl F W ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F.proc ∧
      SoundPool6 F (poolM1OutToOpen6L0 P) := by
  obtain ⟨F, hp, hpm, hqm, hs, _, hc, hcompl, ho, hpool⟩ :=
    open6Compl_of_m1_L0 hg hcf ht ht0 hcov hP hinv W
      (by simpa only [ivP, ← intVert_next, intVert_zero] using hpW)
  refine ⟨F, hp, ?_, ?_, hs, hc, hcompl, ?_, hpool⟩
  · rw [hpm, hcov.1.hpCur, ivP, intVert_zero]
  · simpa only [ivQ, ← intVert_next, intVert_zero] using hqm
  · rw [blockOf_succ]
    exact ownedBefore_step_of_mem C (blockOf_lt_length nodeGeom ht) ho (fun _ => ⟨.deep, by
      rw [shiftVert_winOffExt_blockOf C r0 ht.le]
      simpa only [intVert_zero] using interval_p_leftDeep hg ht hnm1 (j := 0) (by omega)⟩)

/-- Zero-column exit uses the exact v9 full/low budget, independent of the input record budget. -/
theorem mnti_toR0_finish_exact {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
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
    (d : MntiCornerData C (cycShift (numIntervals_pos C) r0 t) (c - 1) F.wA S.wB)
    (low : Bool)
    (hR : aqR = true → dist S.wB (ivQ C (cycShift (numIntervals_pos C) r0 t) (c + 1)) = 1)
    (hW : aw = true → dist F.wA S.wB = 1)
    (hlow : low = true →
      (mntiOutB C (cycShift (numIntervals_pos C) r0 t) (c - 1) F.wA S.wB).card ≤ 2)
    (hknown : ∀ x, (x = F.pA ∨ x = F.wA ∨ x = S.pB ∨ x = S.wB) →
      ∀ v ∈ unitNbs M.X x, v ∈ W ∨ v ∈ F.proc →
        v ∈ S.nextFrontier.charged ∪ S.nextFrontier.deferred) :
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F') ∧
      SoundJuncPool (.std F') (.std (poolBridgeMidNtToR0 aw aqR (if low then min 2 (4 - (if aw then 1 else 0) - (if aqR then 1 else 0)) else 4 - (if aw then 1 else 0) - (if aqR then 1 else 0)) P)) ∧
      WinInv2 C nodeGeom r0 rule 0 (t + 1) (.std F') := by
  subst hi; subst h1; subst h2
  have he : c - 1 + 2 = c + 1 := by omega
  have hp : ivP C (cycShift (numIntervals_pos C) r0 t) (c - 1 + 2) ∉ F.charged := by
    simpa only [he, hpB_eq, ivP, intVert_next] using S.hpB_fresh.2.1
  have hq : ivQ C (cycShift (numIntervals_pos C) r0 t) (c - 1 + 2) ∉ F.charged := by
    simpa only [he, hqB_eq, ivQ, intVert_next] using S.hqB_fresh.2
  have hb := mnti_right_mode_budget d aqR aw false low (by simpa only [he] using hR) hW
    hp hq F.hwA_not_ch (by simp) hlow
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] at hb
  let S' : MidNtToR0Step F aw aqR (if low then min 2 (4 - (if aw then 1 else 0) - (if aqR then 1 else 0)) else 4 - (if aw then 1 else 0) - (if aqR then 1 else 0)) := { S with hwB_ext := hb }
  exact midnt_toR0_finish hg hcf ht hnm1 htL hc1 hcD rfl rfl rfl hcov hcompl hown hP
    hnt htriL0 htri_end S' hpB_eq hpD_eq hqB_eq hwB_nb hknown

private lemma cut_ex_ivP_ne {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) {j₁ j₂ : ℕ} (h : j₁ < j₂) (h2 : j₂ ≤ intLen C r + 1) :
    ivP C r j₁ ≠ ivP C r j₂ := by
  have hD5 := intLen_add_five_le_verts_length C r
  intro heq
  have hidx : intVert C r j₁ = intVert C r j₂ := C.poly.v_inj heq
  have hsh : intVert C r j₂ = shiftVert C (intVert C r j₁) (j₂ - j₁) := by
    show shiftVert C (deg3Idx C r) j₂ = shiftVert C (shiftVert C (deg3Idx C r) j₁) (j₂ - j₁)
    rw [shiftVert_add]; congr 1; omega
  refine shiftVert_ne_self_of_pos_lt C (intVert C r j₁) (by omega : 1 ≤ j₂ - j₁) (by omega) ?_
  rw [← hsh]; exact hidx.symm

private lemma cut_ex_ivQ_ne_base {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (j : ℕ) :
    ivQ C r j ≠ ivP C r j ∧ ivQ C r j ≠ ivP C r (j + 1) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hd := (ivQ_dists C r j).1
    rw [h, dist_self] at hd; norm_num at hd
  · have hd := (ivQ_dists C r j).2
    rw [h, dist_self] at hd; norm_num at hd

private lemma cut_ex_nb_deg4 {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (m : ℕ)
    (hdeg : (unitNbs M.X (ivP C r (m + 1))).card = 4)
    (htri0 : isTriEdge M.X C (intVert C r m))
    (htri1 : isTriEdge M.X C (intVert C r (m + 1))) :
    unitNbs M.X (ivP C r (m + 1)) =
      {ivP C r m, ivP C r (m + 2), ivQ C r m, ivQ C r (m + 1)} := by
  have h := (deg4_tri_tri_unitNbs C (intVert C r (m + 1)) hdeg
    (by rw [prev_intVert_succ]; exact htri0) htri1).2.2.2.2.2.2.2
  rw [prev_intVert_succ, next_intVert] at h
  exact h

private lemma cut_ex_fut_cases {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) {m : ℕ} {v : Plane} (h : v ∈ runFutureSet C r (m + 2) m) :
    v = ivP C r (m + 2) ∨ v = ivQ C r (m + 1) ∨ v = ivP C r (m + 1) := by
  obtain ⟨-, hj | hj⟩ := (mem_runFutureSet_iff C r (m + 2) m).mp h
  · obtain ⟨j, hj1, hj2, rfl⟩ := hj
    by_cases hj' : j = m + 1
    · subst hj'; exact Or.inr (Or.inr rfl)
    · have hj'' : j = m + 2 := by omega
      subst hj''; exact Or.inl rfl
  · obtain ⟨j, hj1, hj2, rfl⟩ := hj
    have hj' : j = m + 1 := by omega
    subst hj'; exact Or.inr (Or.inl rfl)

private lemma cut_ex_extract_charged_iff {M : MinimalCounterexample19_72} {F : RunFrontier M}
    {a b c d e f ls : Bool} (S : RunExtractPbStep F a b c d e f ls)
    (hsM : ∀ sm, S.sM = some sm → sm ∈ F.charged) (v : Plane) :
    v ∈ S.nextFrontier.charged ↔
      (v = F.pPrev ∨ v = F.qPrev ∨ F.tPrev = some v ∨ F.sPrev = some v ∨ F.rCur = some v ∨
        v ∈ F.charged) ∧ (ls = true → S.sM ≠ some v) := by
  classical
  have h1 := hsM v
  cases ls
  · have hE : S.nextFrontier.charged = extractPbCharged F S.sM false := rfl
    rw [hE]
    simp [extractPbCharged, mem_insOpt_iff]
    tauto
  · have hE : S.nextFrontier.charged = extractPbCharged F S.sM true \ insOpt S.sM ∅ := rfl
    rw [hE]
    simp [extractPbCharged, mem_insOpt_iff]

private lemma cut_ex_act_nbs {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) {m : ℕ} {Wx : Finset Plane} {F : RunFrontier M}
    (hinv : MergedTCore C r (m + 2) m Wx ∅ F)
    (hdeg1 : (unitNbs M.X (ivP C r (m + 1))).card = 4)
    (htri0 : isTriEdge M.X C (intVert C r m))
    (htri1 : isTriEdge M.X C (intVert C r (m + 1)))
    {x : Plane} (hx : runIsActive F x ∨ x = ivP C r (m + 1))
    {v : Plane} (hv : v ∈ unitNbs M.X x) :
    v = ivP C r (m + 2) ∨ v = ivQ C r (m + 1) ∨ v = ivP C r (m + 1) ∨ v ∈ runDeferred F ∨
      v ∈ F.charged := by
  classical
  have hdp : F.pPrev ∈ runDeferred F := (mem_runDeferred_iff F _).mpr (Or.inl rfl)
  have hdq : F.qPrev ∈ runDeferred F := (mem_runDeferred_iff F _).mpr (Or.inr (Or.inl rfl))
  rcases hx with hact | hx
  · rcases hact with h | h | h
    · subst h
      have h3 := hinv.hpPrev_nbs hv
      simp only [Finset.mem_insert] at h3
      rcases h3 with h3 | h3 | h3
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (h3 ▸ hdq))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h3)))
    · subst h
      rw [hinv.hqPrev] at hv
      rcases hinv.q_nbs le_rfl (by omega) hv with h | h | h | h | h
      · exact absurd (Finset.mem_filter.mp hv).2 ((hinv.hWx_sep v h).1 m le_rfl).1
      · rcases cut_ex_fut_cases C r h with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
      · exact absurd h (Finset.notMem_empty v)
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · have h3 := (hinv.htPrev_spec x h).2 hv
      rcases Finset.mem_insert.mp h3 with h3 | h3
      · exact Or.inr (Or.inr (Or.inr (Or.inl (h3 ▸ hdq))))
      · rw [Finset.union_empty] at h3
        exact Or.inr (Or.inr (Or.inr (Or.inr h3)))
  · subst hx
    rw [cut_ex_nb_deg4 C r m hdeg1 htri0 htri1] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with h | h | h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [h, ← hinv.hpPrev]; exact hdp))))
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [h, ← hinv.hqPrev]; exact hdq))))
    · exact Or.inr (Or.inl h)

private lemma cut_mem_deferred {M : MinimalCounterexample19_72} (F : Frontier M) (x : Plane) :
    x ∈ F.deferred ↔ x = F.pCur ∨ F.qCur = some x ∨ F.sCur = some x := by
  classical
  unfold Frontier.deferred
  cases hq : F.qCur <;> cases hs : F.sCur <;> simp [eq_comm, or_comm, or_left_comm]


/-- Interior clean-run extraction with the certificate endpoint charge and an explicit prepaid set.
The endpoint need not have degree three; all charged neighbors are retained in preSet. -/
theorem mergedTCore_extract_defect {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {m : ℕ} {Wx : Finset Plane} {F : RunFrontier M} {P : List DP10}
    (hinv : MergedTCore C r (m + 2) m Wx ∅ F) (hP : SoundPool10 F P)
    (hdeg1 : (unitNbs M.X (ivP C r (m + 1))).card = 4)
    (htri0 : isTriEdge M.X C (intVert C r m))
    (htri1 : isTriEdge M.X C (intVert C r (m + 1)))
    (sM : Option Plane) (end_ext : ℕ)
    (hsM : ∀ sm, sM = some sm → sm ∈ F.charged ∧ sm ∉ F.proc)
    (M_ge_2 has_R_Mm1 has_L_M st3 : Bool)
    (hs_eq : F.sPrev.isSome = (M_ge_2 && has_R_Mm1 && !F.tPrev.isSome))
    (hr_eq : F.rCur.isSome = (has_L_M && !F.tPrev.isSome)) :
    ∃ F' : Frontier M,
      F'.proc = insert (ivP C r (m + 2)) (insert (ivP C r (m + 1)) F.proc) ∧
      F'.pCur = ivP C r (m + 2) ∧ F'.qCur = some (ivQ C r (m + 1)) ∧
      F'.sCur = (if false then sM else none) ∧
      F'.preSet ⊆ unitNbs M.X F'.pCur \ (F'.charged ∪ F'.deferred) ∧
      (∀ y ∈ F'.preSet, y ∉ Wx) ∧
      FrontierCov C F' (intVert C r (m + 2)) ∧
      SoundPool13 F'
        (poolExtractRunToFrontier M_ge_2 has_R_Mm1 sM.isSome has_L_M F.tPrev.isSome st3
          false end_ext P) := by
  classical
  have hE := hinv.hend
  have hpPrev : F.pPrev = ivP C r m := hinv.hpPrev
  have hqPrev : F.qPrev = ivQ C r m := hinv.hqPrev
  let S := mergedTExtractStep C r hT hinv hdeg1 htri0 htri1 sM false
    (fun sm h => hsM sm h) M_ge_2 has_R_Mm1 has_L_M st3 hs_eq hr_eq
  have hchS : ∀ v, v ∈ S.nextFrontier.charged ↔
      (v = F.pPrev ∨ v = F.qPrev ∨ F.tPrev = some v ∨ F.sPrev = some v ∨ F.rCur = some v ∨
        v ∈ F.charged) ∧ (false = true → sM ≠ some v) :=
    cut_ex_extract_charged_iff S (fun sm h => (hsM sm h).1)
  have hbase_of : ∀ v, v ∈ runDeferred F ∨ v ∈ F.charged →
      (v = F.pPrev ∨ v = F.qPrev ∨ F.tPrev = some v ∨ F.sPrev = some v ∨ F.rCur = some v ∨
        v ∈ F.charged) := by
    rintro v (h | h)
    · rcases (mem_runDeferred_iff F v).mp h with h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · rw [hinv.hrNext_spec] at h; cases h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  have hprocS : ∀ v, v ∈ S.nextFrontier.proc ↔ v = ivP C r (m + 1) ∨ v ∈ F.proc := by
    intro v
    show v ∈ insert (ivP C r (m + 1)) F.proc ↔ _
    simp
  have hPK_fut : ivP C r (m + 1) ∈ runFutureSet C r (m + 2) m :=
    ivP_mem_runFutureSet C r le_rfl (by omega)
  have hPE_fut : ivP C r (m + 2) ∈ runFutureSet C r (m + 2) m :=
    ivP_mem_runFutureSet C r (by omega) le_rfl
  have hQK_fut : ivQ C r (m + 1) ∈ runFutureSet C r (m + 2) m :=
    ivQ_mem_runFutureSet C r le_rfl (by omega) htri1
  have hnn : C.poly.next (C.poly.next (intVert C r m)) = intVert C r (m + 2) := by
    rw [next_intVert, next_intVert]
  have hPE_QK : ivP C r (m + 2) ≠ ivQ C r (m + 1) := (cut_ex_ivQ_ne_base C r (m + 1)).2.symm
  have hfut_notS : ∀ y ∈ runFutureSet C r (m + 2) m, y ∉ S.nextFrontier.charged := by
    intro y hy hc
    have hyF := hinv.hfresh y hy
    rcases ((hchS _).mp hc).1 with h | h | h | h | h | h
    · exact hyF.1 (h ▸ F.hp_mem)
    · exact hyF.1 (h ▸ F.hq_mem)
    · exact hyF.1 (F.ht_mem y h).1
    · exact (hinv.hsPrev_spec y h).2.1 hy
    · exact (hinv.hrCur_spec y h).2.1 hy
    · exact hyF.2 h
  have hWx_notS : ∀ y ∈ Wx, y ∉ S.nextFrontier.charged := by
    intro y hy hc
    rcases ((hchS _).mp hc).1 with h | h | h | h | h | h
    · rw [hpPrev] at h; exact (hinv.hWx_sep y hy).2 m (by omega) h.symm
    · rw [hqPrev] at h; exact ((hinv.hWx_sep y hy).1 m le_rfl).2 h.symm
    · exact (hinv.htPrev_spec y h).1 hy
    · exact (hinv.hsPrev_spec y h).1 hy
    · exact (hinv.hrCur_spec y h).1 hy
    · exact hinv.hWx_ch y hy h
  have hbase_mem : ∀ v, v ∈ runDeferred F ∨ v ∈ F.charged →
      (if false then sM else none) = some v ∨ v ∈ S.nextFrontier.charged := by
    intro v hb
    by_cases hc : false = true ∧ sM = some v
    · left; simp only [hc.1, ↓reduceIte]; exact hc.2
    · right; exact (hchS v).mpr ⟨hbase_of v hb, fun hl hs => hc ⟨hl, hs⟩⟩
  have htarget : ∀ v, (v = ivP C r (m + 2) ∨ v = ivQ C r (m + 1) ∨ v = ivP C r (m + 1) ∨
      v ∈ runDeferred F ∨ v ∈ F.charged) →
      v ∈ insert (C.poly.v (C.poly.next (C.poly.next (intVert C r m))))
        (insert S.qB (insOpt (if false then S.sM else none)
          (insert S.pB S.nextFrontier.charged))) := by
    intro v hv
    rw [hnn]
    show v ∈ insert (ivP C r (m + 2)) (insert (ivQ C r (m + 1))
      (insOpt (if false then sM else none)
        (insert (ivP C r (m + 1)) S.nextFrontier.charged)))
    simp only [Finset.mem_insert, mem_insOpt_iff]
    rcases hv with h | h | h | hb
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · rcases hbase_mem v hb with h' | h'
      · exact Or.inr (Or.inr (Or.inl h'))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h')))
  obtain ⟨F', h1, h2, h3, h4, h5, h6, hcov', hP'⟩ :=
    outer_extractRunToFrontier_preSet_cov (end_ext := end_ext) C hinv.hcov hP S
      (unitNbs M.X (ivP C r (m + 2)) ∩ S.nextFrontier.charged)
      Finset.inter_subset_right
      (by rw [hnn]; exact Finset.inter_subset_left)
      (by rw [next_intVert]; rfl)
      (by rw [next_intVert]; exact htri1)
      (by rw [next_intVert, next_intVert]; rfl)
      (by
        rw [hnn]; intro h
        rcases (hprocS _).mp h with h | h
        · exact cut_ex_ivP_ne C r (by omega : m + 1 < m + 2) (by omega) h.symm
        · exact (hinv.hfresh _ hPE_fut).1 h)
      (by rw [hnn]; exact hfut_notS _ hPE_fut)
      (by rw [hnn]; exact hPE_QK)
      (by intro u h; change (if false then sM else none) = some u at h; simp at h)
      (by
        rw [hnn]; intro x hx hd
        rcases (hprocS x).mp hx with h | hxF
        · exact h
        · exfalso
          rcases mergedTCore_proc_fut hinv hxF hPE_fut hd with hxp | hxq
          · rw [hxp, hpPrev] at hd
            exact (interval_p_p_dist_gt_one C r (j₁ := m) (j₂ := m + 2) le_rfl hE).2.1 hd
          · rw [hxq, hqPrev] at hd
            exact (interval_p_q_dist_gt_one_left C r hT (j₁ := m) (j₂ := m + 2) le_rfl hE).2.1 hd)
      (by
        rw [hnn]
        refine Nat.le_trans (Nat.le_zero.mpr (Finset.card_eq_zero.mpr ?_)) (Nat.zero_le _)
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv
        obtain ⟨hnb, hch⟩ := Finset.mem_inter.mp hv
        obtain ⟨hch1, hch2⟩ := Finset.mem_sdiff.mp hch
        exact hch2 (Finset.mem_inter.mpr ⟨hnb, hch1⟩))
      (by intro u h; change (if false then sM else none) = some u at h; simp at h)
      (by intro u h; rw [hinv.hrNext_spec] at h; cases h)
      (by
        intro x hx v hv
        exact htarget v (cut_ex_act_nbs C r hinv hdeg1 htri0 htri1 hx hv))
  rw [hnn] at h1 h3 hcov'
  have hSsub : ∀ y ∈ F'.preSet,
      y ∈ unitNbs M.X (ivP C r (m + 2)) ∧ y ∈ S.nextFrontier.charged := by
    intro y hy; rw [h6] at hy; exact Finset.mem_inter.mp hy
  refine ⟨F', h1, h3, h4, h5, ?_, ?_, hcov', hP'⟩
  · intro y hy
    obtain ⟨hy1, hy2⟩ := hSsub y hy
    rw [Finset.mem_sdiff, h3]
    refine ⟨hy1, fun hmem => ?_⟩
    rcases Finset.mem_union.mp hmem with hc | hd
    · rw [h2] at hc
      rcases Finset.mem_insert.mp hc with hc | hc
      · have hpb : S.pB ∈ S.nextFrontier.charged := hc ▸ hy2
        exact S.nextFrontier.hp_not_ch hpb
      · exact (Finset.mem_sdiff.mp hc).2 (by rw [h6] at hy; exact hy)
    · rcases (cut_mem_deferred F' y).mp hd with h | h | h
      · rw [h3] at h; rw [h] at hy2; exact hfut_notS _ hPE_fut hy2
      · rw [h4] at h
        have hq : S.qB = y := Option.some.inj h
        exact (S.nextFrontier.hq_sub S.qB rfl).2.2 (hq ▸ hy2)
      · rw [h5] at h; exact (S.nextFrontier.hs_sub y h).2.2 hy2
  · intro y hy hW
    exact hWx_notS y hW (hSsub y hy).2

/-- Endpoint-defect extraction charges its unmodeled neighbors and reserves only the next
boundary vertex and next apex; the pool uses the supplied exact endpoint budget. -/
theorem mergedTCore_extract_defect_modeled {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {m : ℕ} {Wx : Finset Plane} {F : RunFrontier M} {P : List DP10}
    (hinv : MergedTCore C r (m + 2) m Wx ∅ F) (hP : SoundPool10 F P)
    (hdeg1 : (unitNbs M.X (ivP C r (m + 1))).card = 4)
    (htri0 : isTriEdge M.X C (intVert C r m))
    (htri1 : isTriEdge M.X C (intVert C r (m + 1)))
    (sM : Option Plane) (end_ext : ℕ)
    (hext : (unitNbs M.X (ivP C r (m + 2)) \
      {ivP C r (m + 1), ivP C r (m + 3), ivQ C r (m + 1), ivQ C r (m + 2)}).card ≤ end_ext)
    (hsM : ∀ sm, sM = some sm → sm ∈ F.charged ∧ sm ∉ F.proc)
    (M_ge_2 has_R_Mm1 has_L_M st3 : Bool)
    (hs_eq : F.sPrev.isSome = (M_ge_2 && has_R_Mm1 && !F.tPrev.isSome))
    (hr_eq : F.rCur.isSome = (has_L_M && !F.tPrev.isSome)) :
    ∃ F' : Frontier M,
      F'.proc = insert (ivP C r (m + 2)) (insert (ivP C r (m + 1)) F.proc) ∧
      F'.pCur = ivP C r (m + 2) ∧ F'.qCur = some (ivQ C r (m + 1)) ∧
      F'.sCur = (if false then sM else none) ∧
      F'.preSet ⊆ unitNbs M.X F'.pCur \ (F'.charged ∪ F'.deferred) ∧
      (∀ y ∈ F'.preSet, (y = ivP C r (m + 3) ∨ y = ivQ C r (m + 2)) ∧ y ∉ Wx) ∧
      (∀ y ∈ Wx, y ∉ F'.charged) ∧
      (∀ y ∈ F'.charged, y = ivP C r (m + 1) ∨ y ∈ runDeferred F ∨ y ∈ F.charged) ∧
      (∀ y ∈ F.charged ∪ runDeferred F, y ∉ F'.preSet → y ∈ F'.charged) ∧
      FrontierCov C F' (intVert C r (m + 2)) ∧
      SoundPool13 F'
        (poolExtractRunToFrontier M_ge_2 has_R_Mm1 sM.isSome has_L_M F.tPrev.isSome st3
          false end_ext P) := by
  classical
  have hE := hinv.hend
  have hpPrev : F.pPrev = ivP C r m := hinv.hpPrev
  have hqPrev : F.qPrev = ivQ C r m := hinv.hqPrev
  let S := mergedTExtractStep C r hT hinv hdeg1 htri0 htri1 sM false
    (fun sm h => hsM sm h) M_ge_2 has_R_Mm1 has_L_M st3 hs_eq hr_eq
  have hchS : ∀ v, v ∈ S.nextFrontier.charged ↔
      (v = F.pPrev ∨ v = F.qPrev ∨ F.tPrev = some v ∨ F.sPrev = some v ∨ F.rCur = some v ∨
        v ∈ F.charged) ∧ (false = true → sM ≠ some v) :=
    cut_ex_extract_charged_iff S (fun sm h => (hsM sm h).1)
  have hbase_of : ∀ v, v ∈ runDeferred F ∨ v ∈ F.charged →
      (v = F.pPrev ∨ v = F.qPrev ∨ F.tPrev = some v ∨ F.sPrev = some v ∨ F.rCur = some v ∨
        v ∈ F.charged) := by
    rintro v (h | h)
    · rcases (mem_runDeferred_iff F v).mp h with h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · rw [hinv.hrNext_spec] at h; cases h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  have hprocS : ∀ v, v ∈ S.nextFrontier.proc ↔ v = ivP C r (m + 1) ∨ v ∈ F.proc := by
    intro v
    show v ∈ insert (ivP C r (m + 1)) F.proc ↔ _
    simp
  have hPK_fut : ivP C r (m + 1) ∈ runFutureSet C r (m + 2) m :=
    ivP_mem_runFutureSet C r le_rfl (by omega)
  have hPE_fut : ivP C r (m + 2) ∈ runFutureSet C r (m + 2) m :=
    ivP_mem_runFutureSet C r (by omega) le_rfl
  have hQK_fut : ivQ C r (m + 1) ∈ runFutureSet C r (m + 2) m :=
    ivQ_mem_runFutureSet C r le_rfl (by omega) htri1
  have hnn : C.poly.next (C.poly.next (intVert C r m)) = intVert C r (m + 2) := by
    rw [next_intVert, next_intVert]
  have hPE_QK : ivP C r (m + 2) ≠ ivQ C r (m + 1) := (cut_ex_ivQ_ne_base C r (m + 1)).2.symm
  have hfut_notS : ∀ y ∈ runFutureSet C r (m + 2) m, y ∉ S.nextFrontier.charged := by
    intro y hy hc
    have hyF := hinv.hfresh y hy
    rcases ((hchS _).mp hc).1 with h | h | h | h | h | h
    · exact hyF.1 (h ▸ F.hp_mem)
    · exact hyF.1 (h ▸ F.hq_mem)
    · exact hyF.1 (F.ht_mem y h).1
    · exact (hinv.hsPrev_spec y h).2.1 hy
    · exact (hinv.hrCur_spec y h).2.1 hy
    · exact hyF.2 h
  have hWx_notS : ∀ y ∈ Wx, y ∉ S.nextFrontier.charged := by
    intro y hy hc
    rcases ((hchS _).mp hc).1 with h | h | h | h | h | h
    · rw [hpPrev] at h; exact (hinv.hWx_sep y hy).2 m (by omega) h.symm
    · rw [hqPrev] at h; exact ((hinv.hWx_sep y hy).1 m le_rfl).2 h.symm
    · exact (hinv.htPrev_spec y h).1 hy
    · exact (hinv.hsPrev_spec y h).1 hy
    · exact (hinv.hrCur_spec y h).1 hy
    · exact hinv.hWx_ch y hy h
  have hbase_mem : ∀ v, v ∈ runDeferred F ∨ v ∈ F.charged →
      (if false then sM else none) = some v ∨ v ∈ S.nextFrontier.charged := by
    intro v hb
    by_cases hc : false = true ∧ sM = some v
    · left; simp only [hc.1, ↓reduceIte]; exact hc.2
    · right; exact (hchS v).mpr ⟨hbase_of v hb, fun hl hs => hc ⟨hl, hs⟩⟩
  have htarget : ∀ v, (v = ivP C r (m + 2) ∨ v = ivQ C r (m + 1) ∨ v = ivP C r (m + 1) ∨
      v ∈ runDeferred F ∨ v ∈ F.charged) →
      v ∈ insert (C.poly.v (C.poly.next (C.poly.next (intVert C r m))))
        (insert S.qB (insOpt (if false then S.sM else none)
          (insert S.pB S.nextFrontier.charged))) := by
    intro v hv
    rw [hnn]
    show v ∈ insert (ivP C r (m + 2)) (insert (ivQ C r (m + 1))
      (insOpt (if false then sM else none)
        (insert (ivP C r (m + 1)) S.nextFrontier.charged)))
    simp only [Finset.mem_insert, mem_insOpt_iff]
    rcases hv with h | h | h | hb
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · rcases hbase_mem v hb with h' | h'
      · exact Or.inr (Or.inr (Or.inl h'))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h')))
  let Sw := (unitNbs M.X (ivP C r (m + 2)) ∩ S.nextFrontier.charged) ∩
    {ivP C r (m + 3), ivQ C r (m + 2)}
  have hSw : Sw ⊆ unitNbs M.X (ivP C r (m + 2)) ∩ S.nextFrontier.charged :=
    Finset.inter_subset_left
  have hbudget : (unitNbs M.X (ivP C r (m + 2)) ∩ (S.nextFrontier.charged \ Sw)).card ≤ end_ext := by
    apply (Finset.card_le_card ?_).trans hext
    intro v hv
    obtain ⟨hvN, hvCS⟩ := Finset.mem_inter.mp hv
    obtain ⟨hvC, hvS⟩ := Finset.mem_sdiff.mp hvCS
    refine Finset.mem_sdiff.mpr ⟨hvN, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h | h)
    · exact hfut_notS _ hPK_fut (h ▸ hvC)
    · exact hvS (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hvN, hvC⟩, by simp [h]⟩)
    · exact hfut_notS _ hQK_fut (h ▸ hvC)
    · exact hvS (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hvN, hvC⟩, by simp [h]⟩)
  obtain ⟨F', h1, h2, h3, h4, h5, h6, hcov', hP'⟩ :=
    outer_extractRunToFrontier_preSet_cov (end_ext := end_ext) C hinv.hcov hP S
      Sw
      (hSw.trans Finset.inter_subset_right)
      (by rw [hnn]; exact hSw.trans Finset.inter_subset_left)
      (by rw [next_intVert]; rfl)
      (by rw [next_intVert]; exact htri1)
      (by rw [next_intVert, next_intVert]; rfl)
      (by
        rw [hnn]; intro h
        rcases (hprocS _).mp h with h | h
        · exact cut_ex_ivP_ne C r (by omega : m + 1 < m + 2) (by omega) h.symm
        · exact (hinv.hfresh _ hPE_fut).1 h)
      (by rw [hnn]; exact hfut_notS _ hPE_fut)
      (by rw [hnn]; exact hPE_QK)
      (by intro u h; change (if false then sM else none) = some u at h; simp at h)
      (by
        rw [hnn]; intro x hx hd
        rcases (hprocS x).mp hx with h | hxF
        · exact h
        · exfalso
          rcases mergedTCore_proc_fut hinv hxF hPE_fut hd with hxp | hxq
          · rw [hxp, hpPrev] at hd
            exact (interval_p_p_dist_gt_one C r (j₁ := m) (j₂ := m + 2) le_rfl hE).2.1 hd
          · rw [hxq, hqPrev] at hd
            exact (interval_p_q_dist_gt_one_left C r hT (j₁ := m) (j₂ := m + 2) le_rfl hE).2.1 hd)
      (by rw [hnn]; exact hbudget)
      (by intro u h; change (if false then sM else none) = some u at h; simp at h)
      (by intro u h; rw [hinv.hrNext_spec] at h; cases h)
      (by
        intro x hx v hv
        exact htarget v (cut_ex_act_nbs C r hinv hdeg1 htri0 htri1 hx hv))
  rw [hnn] at h1 h3 hcov'
  have hSsub : ∀ y ∈ F'.preSet,
      y ∈ unitNbs M.X (ivP C r (m + 2)) ∧ y ∈ S.nextFrontier.charged := by
    intro y hy; rw [h6] at hy; exact Finset.mem_inter.mp (hSw hy)
  refine ⟨F', h1, h3, h4, h5, ?_, ?_, ?_, ?_, ?_, hcov', hP'⟩
  · intro y hy
    obtain ⟨hy1, hy2⟩ := hSsub y hy
    rw [Finset.mem_sdiff, h3]
    refine ⟨hy1, fun hmem => ?_⟩
    rcases Finset.mem_union.mp hmem with hc | hd
    · rw [h2] at hc
      rcases Finset.mem_insert.mp hc with hc | hc
      · have hpb : S.pB ∈ S.nextFrontier.charged := hc ▸ hy2
        exact S.nextFrontier.hp_not_ch hpb
      · exact (Finset.mem_sdiff.mp hc).2 (by rw [h6] at hy; exact hy)
    · rcases (cut_mem_deferred F' y).mp hd with h | h | h
      · rw [h3] at h; rw [h] at hy2; exact hfut_notS _ hPE_fut hy2
      · rw [h4] at h
        have hq : S.qB = y := Option.some.inj h
        exact (S.nextFrontier.hq_sub S.qB rfl).2.2 (hq ▸ hy2)
      · rw [h5] at h; exact (S.nextFrontier.hs_sub y h).2.2 hy2
  · intro y hy
    refine ⟨?_, fun hW => hWx_notS y hW (hSsub y hy).2⟩
    rw [h6] at hy
    simpa only [Finset.mem_insert, Finset.mem_singleton] using (Finset.mem_inter.mp hy).2


  · intro y hy hc
    rw [h2] at hc
    rcases Finset.mem_insert.mp hc with he | hc
    · exact (hinv.hWx_sep y hy).2 (m + 1) (by omega) he.symm
    · exact hWx_notS y hy (Finset.mem_sdiff.mp hc).1
  · intro y hy
    rw [h2] at hy
    rcases Finset.mem_insert.mp hy with he | hy
    · exact Or.inl he
    rcases ((hchS y).mp (Finset.mem_sdiff.mp hy).1).1 with he | he | he | he | he | hc
    · exact Or.inr (Or.inl ((mem_runDeferred_iff F y).mpr (Or.inl he)))
    · exact Or.inr (Or.inl ((mem_runDeferred_iff F y).mpr (Or.inr (Or.inl he))))
    · exact Or.inr (Or.inl ((mem_runDeferred_iff F y).mpr (Or.inr (Or.inr (Or.inl he)))))
    · exact Or.inr (Or.inl ((mem_runDeferred_iff F y).mpr (Or.inr (Or.inr (Or.inr (Or.inl he))))))
    · exact Or.inr (Or.inl ((mem_runDeferred_iff F y).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he)))))))
    · exact Or.inr (Or.inr hc)
  · intro y hy hn
    rw [h2]
    apply Finset.mem_insert_of_mem
    refine Finset.mem_sdiff.mpr ⟨?_, by rwa [← h6]⟩
    exact (hbase_mem y ((Finset.mem_union.mp hy).symm)).resolve_left (by simp)

/-- The exact one-neighbor budget at a degree-four/non-triangular or degree-five/triangular endpoint. -/
theorem endpoint_defect_external_le_one {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {j : ℕ} (hj : j + 2 ≤ intLen C r)
    (htri : isTriEdge M.X C (intVert C r j))
    (hdeg : (unitNbs M.X (ivP C r (j + 1))).card ≤ 4 ∨
      isTriEdge M.X C (intVert C r (j + 1)) ∧
      (unitNbs M.X (ivP C r (j + 1))).card ≤ 5) :
    (unitNbs M.X (ivP C r (j + 1)) \ {ivP C r j, ivP C r (j + 2), ivQ C r j, ivQ C r (j + 1)}).card ≤ 1 := by
  classical
  let N := unitNbs M.X (ivP C r (j + 1))
  change (N \ {ivP C r j, ivP C r (j + 2), ivQ C r j, ivQ C r (j + 1)}).card ≤ 1
  have hp : ivP C r j ∈ N := by
    apply Finset.mem_filter.mpr
    refine ⟨C.mem_X _, ?_⟩
    rw [dist_comm]
    simpa only [ivP, intVert_next] using C.edge_dist_one (intVert C r j)
  have hn : ivP C r (j + 2) ∈ N :=
    Finset.mem_filter.mpr ⟨C.mem_X _, by simpa only [ivP, intVert_next] using C.edge_dist_one (intVert C r (j + 1))⟩
  have hq : ivQ C r j ∈ N :=
    Finset.mem_filter.mpr ⟨ivQ_mem_X C r htri, (ivQ_dists C r j).2⟩
  have hpn : ivP C r j ≠ ivP C r (j + 2) := cut_ex_ivP_ne C r (by omega) (by omega)
  have hpq : ivP C r j ≠ ivQ C r j := (cut_ex_ivQ_ne_base C r j).1.symm
  have hnq : ivP C r (j + 2) ≠ ivQ C r j := by
    have h := interval_p_q_dist_gt_one_left C r hT (j₁ := j) (j₂ := j + 2) le_rfl hj
    exact h.2.2.symm
  have hK : ({ivP C r j, ivP C r (j + 2), ivQ C r j} : Finset Plane) ⊆ N := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have h3 : ({ivP C r j, ivP C r (j + 2), ivQ C r j} : Finset Plane).card = 3 := by
    simp [hpn, hpq, hnq]
  rcases hdeg with hd | ⟨ht, hd⟩
  · have hc := Finset.card_sdiff_add_card_eq_card hK
    rw [h3] at hc
    have hsub : N \ {ivP C r j, ivP C r (j + 2), ivQ C r j, ivQ C r (j + 1)} ⊆
        N \ {ivP C r j, ivP C r (j + 2), ivQ C r j} := by
      intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hx ⊢
      exact ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1⟩
    have hb := Finset.card_le_card hsub
    change N.card ≤ 4 at hd
    omega
  · have hqn : ivQ C r (j + 1) ∈ N :=
      Finset.mem_filter.mpr ⟨ivQ_mem_X C r ht, (ivQ_dists C r (j + 1)).1⟩
    have hqq := ivQ_succ_ne C r hT hj
    have hpqn : ivP C r j ≠ ivQ C r (j + 1) :=
      (interval_p_q_dist_gt_one_right C r hT (j₁ := j) (j₂ := j + 1) (by omega) (by omega)).2.2
    have hnqn : ivP C r (j + 2) ≠ ivQ C r (j + 1) :=
      (cut_ex_ivQ_ne_base C r (j + 1)).2.symm
    have hK4 : ({ivP C r j, ivP C r (j + 2), ivQ C r j, ivQ C r (j + 1)} : Finset Plane) ⊆ N := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hc := Finset.card_sdiff_add_card_eq_card hK4
    have h4 : ({ivP C r j, ivP C r (j + 2), ivQ C r j, ivQ C r (j + 1)} : Finset Plane).card = 4 := by
      simp [hpn, hpq, hnq, hpqn, hnqn, hqq]
    rw [h4] at hc
    change N.card ≤ 5 at hd
    omega

/-- A merged clean prefix lands at the final defective interior vertex with exact end_ext=1. -/
theorem endpoint_defect_extract_mergedT {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {m : ℕ} {F : RunFrontier M} {P : List DP10}
    (hinv : MergedTRunInv C nodeGeom r0 rule t (m + 2) m ∅ F) (hP : SoundPool10 F P)
    (hD : m + 3 = intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1))).card = 4)
    (htri0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) m))
    (htri1 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 1)))
    (hdefect : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 2))).card ≤ 4 ∨
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 2)) ∧
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 2))).card ≤ 5)
    (sM : Option Plane) (hsM : ∀ sm, sM = some sm → sm ∈ F.charged ∧ sm ∉ F.proc)
    (M_ge_2 has_R_Mm1 has_L_M st3 : Bool)
    (hs_eq : F.sPrev.isSome = (M_ge_2 && has_R_Mm1 && !F.tPrev.isSome))
    (hr_eq : F.rCur.isSome = (has_L_M && !F.tPrev.isSome)) :
    ∃ F' : Frontier M,
      F'.proc = insert (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 2))
        (insert (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1)) F.proc) ∧
      F'.pCur = ivP C (cycShift (numIntervals_pos C) r0 t) (m + 2) ∧
      F'.qCur = some (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 1)) ∧ F'.sCur = none ∧
      F'.preSet ⊆ unitNbs M.X F'.pCur \ (F'.charged ∪ F'.deferred) ∧
      (∀ y ∈ F'.preSet, y = ivP C (cycShift (numIntervals_pos C) r0 t) (m + 3) ∨
        y = ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2)) ∧
      FrontierCov C F' (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 2)) ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F'.proc ∧
      SoundPool13 F' (poolExtractRunToFrontier M_ge_2 has_R_Mm1 sM.isSome has_L_M
        F.tPrev.isSome st3 false 1 P) := by
  have hT := hg.hT_bound t ht hnm1
  have hext := endpoint_defect_external_le_one C _ hT (j := m + 1) (by omega) htri1 hdefect
  obtain ⟨G, hp, hpc, hq, hs, hpre, hchar, _, _, _, hc, hpool⟩ :=
    mergedTCore_extract_defect_modeled C _ hT hinv.core hP hdeg1 htri0 htri1
      sM 1 hext hsM M_ge_2 has_R_Mm1 has_L_M st3 hs_eq hr_eq
  refine ⟨G, hp, hpc, hq, hs, hpre, fun y hy => (hchar y hy).1, hc, ?_, hpool⟩
  rw [hp]
  have ho : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F.proc := by
    rw [blockOf_succ]; exact hinv.hown
  refine ownedBefore_succ_insert ht (kL := .p1) ?_ (ownedBefore_succ_insert ht
    (interval_p_leftDeep hg ht hnm1 (j := m + 1) (by omega)) ho)
  have he : m + 2 = intLen C (cycShift (numIntervals_pos C) r0 t) - 1 := by omega
  rw [he]
  exact interval_p_leftP1 ht

/-- Separation at the last clean column permits only its live apex as a neighbor. -/
theorem m5i_u5_last_local_sep {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {k : ℕ} {u5 x : Plane} {adj_L adj_R : Bool}
    (hT : intTEff C r ≤ 5 * Real.pi / 6)
    (hs : M5iCornerShape C r k u5 adj_L adj_R)
    {Wx U : Finset Plane} {F : RunFrontier M}
    (hinv : MergedTCore C r (intLen C r) (k + 2) Wx U F)
    (hx : x ∈ F.proc) (hxq : x ≠ F.qPrev) {b : GeomBlockSpec} {ek : EndKind}
    (hown : LeftEndpoint C (deg3Idx C r) 0 (intLen C r) b ek x) : dist x u5 ≠ 1 := by
  classical
  have hD := hs.hkD
  have hp : ∀ j, j ≤ intLen C r → ivP C r j ∈ F.proc → dist (ivP C r j) u5 ≠ 1 := by
    intro j hj hjp
    by_cases he : j = k + 2
    · subst j; rw [dist_comm]; exact ne_of_gt (m5i_hu5_not_pL hT hs)
    by_cases hjk : j ≤ k + 1
    · rw [dist_comm]; exact ne_of_gt (m5i_u5_boundary_left_sep hT hs hjk)
    · exact False.elim ((hinv.hfresh _ (ivP_mem_runFutureSet C r (by omega) hj)).1 hjp)
  have hq : ∀ j, j < intLen C r → ivQ C r j ∈ F.proc → ivQ C r j ≠ F.qPrev → dist (ivQ C r j) u5 ≠ 1 := by
    intro j hj hjp hjq
    by_cases he : j = k + 2
    · exact False.elim (hjq (he ▸ hinv.hqPrev.symm))
    by_cases hjk : j ≤ k + 1
    · rw [dist_comm]; exact ne_of_gt (m5i_hu5_qL hT hs hjk)
    · exact False.elim ((hinv.hfresh _ (ivQ_mem_runFutureSet C r (by omega) hj (hs.htri j hj))).1 hjp)
  have hn : ∀ c, 1 ≤ c → c < intLen C r → x ∈ unitNbs M.X (ivP C r c) → dist x u5 ≠ 1 := by
    intro c hc hcD hnb
    by_cases he : c = k + 3
    · rw [he, hs.hu5_nbs] at hnb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
      rcases hnb with rfl | rfl | rfl | rfl | rfl
      · exact hp _ (by omega) hx
      · exact hp _ (by omega) hx
      · exact hq _ (by omega) hx hxq
      · exact hq _ (by omega) hx hxq
      · simp
    · obtain ⟨c0, rfl⟩ : ∃ c0, c = c0 + 1 := ⟨c - 1, by omega⟩
      have hh := (deg4_tri_tri_unitNbs C (intVert C r (c0 + 1))
        (hs.hdeg _ hc hcD he) (by rw [prev_intVert_succ]; exact hs.htri _ (by omega))
        (hs.htri _ hcD)).2.2.2.2.2.2.2
      rw [prev_intVert_succ, next_intVert] at hh
      change unitNbs M.X (ivP C r (c0 + 1)) =
        {ivP C r c0, ivP C r (c0 + 2), ivQ C r c0, ivQ C r (c0 + 1)} at hh
      rw [hh] at hnb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
      rcases hnb with rfl | rfl | rfl | rfl
      · exact hp _ (by omega) hx
      · exact hp _ (by omega) hx
      · exact hq _ (by omega) hx hxq
      · exact hq _ (by omega) hx hxq
  cases hown with
  | p1 h => exact hp _ (by omega) hx
  | q0 h _ =>
    have he : intLen C r - 1 + 1 = intLen C r := by omega
    have hx' : ivQ C r (intLen C r - 1) ∈ F.proc := by simpa only [ivQ, ivP, intVert, shiftVert, he] using hx
    simpa only [ivQ, ivP, intVert, shiftVert, he] using hq (intLen C r - 1) (by omega) hx' (by simpa only [ivQ, ivP, intVert, shiftVert, he] using hxq)
  | pDeep a _ ha _ _ => exact hp a (by omega) hx
  | qDeep a _ ha _ _ _ => exact hq a (by omega) hx hxq
  | tApex a _ _ ha _ _ _ _ hang =>
    change dist (mergedApex C r a) u5 ≠ 1
    change mergedApex C r a ∈ F.proc at hx
    by_cases hak : a ≤ k + 1
    · rw [dist_comm]; exact ne_of_gt (m5i_u5_merged_left_sep_inclusive hT hs hak hang)
    · have hfut : ivQ C r (a + 1) ∈ runFutureSet C r (intLen C r) (k + 2) :=
        ivQ_mem_runFutureSet C r (by omega) (by omega) (hs.htri _ (by omega))
      have hpx : mergedApex C r a ≠ F.pPrev := by
        rw [hinv.hpPrev]
        intro he
        have h := mergedApex_dist_right C r a
        rw [he, dist_comm] at h
        exact (interval_p_q_dist_gt_one_right C r hT (by omega) (by omega)).2.1 h
      have hqx : mergedApex C r a ≠ F.qPrev := by
        rw [hinv.hqPrev]
        intro he
        by_cases hae : a = k + 2
        · have he' : ivQ C r (a + 1) = ivP C r (a + 1) := by
            rw [← hae] at he
            unfold mergedApex at he
            exact add_left_cancel (sub_eq_iff_eq_add.mp he)
          have hd := (ivQ_dists C r (a + 1)).1
          rw [he', dist_self] at hd; norm_num at hd
        · have hd := mergedApex_dist_right C r a
          rw [he, dist_comm] at hd
          exact (interval_q_q_dist_gt_one C r hT (by omega) (by omega)).2.1 hd
      exact False.elim (mergedT_sep_future_except_pq hinv hx hpx hqx hfut (by rw [dist_comm]; exact mergedApex_dist_right C r a))
  | intNbTri c _ γ u hc hcD _ _ _ _ _ _ hu _ _ =>
    apply hn c (by omega) hcD
    refine Finset.mem_filter.mpr ⟨F.hproc_sub hx, ?_⟩
    rw [hu]; exact unit_step_dist _ _
  | intNbMidNt c _ _ γ u hc hcD _ _ _ _ _ _ _ _ hu _ _ _ =>
    apply hn c (by omega) (by omega)
    refine Finset.mem_filter.mpr ⟨F.hproc_sub hx, ?_⟩
    rw [hu]; exact unit_step_dist _ _


/-- Processed-set separation for arbitrary merged frontiers. -/
theorem m5i_u5_last_shifted_sep {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {k : ℕ} {u5 x : Plane} {adj_L adj_R : Bool}
    (hT : intTEff C r ≤ 5 * Real.pi / 6)
    (hs : M5iCornerShape C r k u5 adj_L adj_R)
    {Wx U : Finset Plane} {F : RunFrontier M}
    (hinv : MergedTCore C r (intLen C r) (k + 2) Wx U F)
    (hx : x ∈ F.proc) (hxq : x ≠ F.qPrev) {b : GeomBlockSpec} {ek : EndKind}
    {i₀ : Fin C.poly.verts.length} {lo hi : ℕ}
    (hsh : shiftVert C i₀ lo = deg3Idx C r) (hlen : hi = lo + intLen C r)
    (hown : LeftEndpoint C i₀ lo hi b ek x) : dist x u5 ≠ 1 := by
  classical
  have hD := hs.hkD
  have hp : ∀ j, j ≤ intLen C r → ivP C r j ∈ F.proc → dist (ivP C r j) u5 ≠ 1 := by
    intro j hj hjp
    by_cases he : j = k + 2
    · subst j; rw [dist_comm]; exact ne_of_gt (m5i_hu5_not_pL hT hs)
    by_cases hjk : j ≤ k + 1
    · rw [dist_comm]; exact ne_of_gt (m5i_u5_boundary_left_sep hT hs hjk)
    · exact False.elim ((hinv.hfresh _ (ivP_mem_runFutureSet C r (by omega) hj)).1 hjp)
  have hq : ∀ j, j < intLen C r → ivQ C r j ∈ F.proc → ivQ C r j ≠ F.qPrev → dist (ivQ C r j) u5 ≠ 1 := by
    intro j hj hjp hjq
    by_cases he : j = k + 2
    · exact False.elim (hjq (he ▸ hinv.hqPrev.symm))
    by_cases hjk : j ≤ k + 1
    · rw [dist_comm]; exact ne_of_gt (m5i_hu5_qL hT hs hjk)
    · exact False.elim ((hinv.hfresh _ (ivQ_mem_runFutureSet C r (by omega) hj (hs.htri j hj))).1 hjp)
  have hn : ∀ c, 1 ≤ c → c < intLen C r → x ∈ unitNbs M.X (ivP C r c) → dist x u5 ≠ 1 := by
    intro c hc hcD hnb
    by_cases he : c = k + 3
    · rw [he, hs.hu5_nbs] at hnb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
      rcases hnb with rfl | rfl | rfl | rfl | rfl
      · exact hp _ (by omega) hx
      · exact hp _ (by omega) hx
      · exact hq _ (by omega) hx hxq
      · exact hq _ (by omega) hx hxq
      · simp
    · obtain ⟨c0, rfl⟩ : ∃ c0, c = c0 + 1 := ⟨c - 1, by omega⟩
      have hh := (deg4_tri_tri_unitNbs C (intVert C r (c0 + 1))
        (hs.hdeg _ hc hcD he) (by rw [prev_intVert_succ]; exact hs.htri _ (by omega))
        (hs.htri _ hcD)).2.2.2.2.2.2.2
      rw [prev_intVert_succ, next_intVert] at hh
      change unitNbs M.X (ivP C r (c0 + 1)) =
        {ivP C r c0, ivP C r (c0 + 2), ivQ C r c0, ivQ C r (c0 + 1)} at hh
      rw [hh] at hnb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
      rcases hnb with rfl | rfl | rfl | rfl
      · exact hp _ (by omega) hx
      · exact hp _ (by omega) hx
      · exact hq _ (by omega) hx hxq
      · exact hq _ (by omega) hx hxq
  have hrew : ∀ a, lo ≤ a → shiftVert C i₀ a = intVert C r (a - lo) := by
    intro a ha
    change _ = shiftVert C (deg3Idx C r) (a - lo)
    rw [← hsh, shiftVert_add]; congr 1; omega
  cases hown with
  | p1 h =>
    have he : hi - 1 - lo = intLen C r - 1 := by omega
    rw [hrew (hi - 1) (by omega), he] at hx hxq ⊢
    exact hp _ (by omega) hx
  | q0 h _ =>
    have he : hi - 1 - lo = intLen C r - 1 := by omega
    have he' : hi - lo = intLen C r - 1 + 1 := by omega
    rw [hrew (hi - 1) (by omega), hrew hi (by omega), he, he'] at hx hxq ⊢
    exact hq _ (by omega) hx hxq
  | pDeep a hlo hhi _ _ =>
    rw [hrew a hlo] at hx hxq ⊢
    exact hp _ (by omega) hx
  | qDeep a hlo hhi _ _ _ =>
    rw [hrew a hlo, hrew (a + 1) (by omega), show a + 1 - lo = a - lo + 1 by omega] at hx hxq ⊢
    exact hq _ (by omega) hx hxq
  | tApex a hht hlo hhi ha hm htr1 htr2 hang =>
    have h1 := hrew a hlo
    have h2 := hrew (a + 1) (by omega)
    have h3 := hrew (a + 2) (by omega)
    rw [show a + 1 - lo = a - lo + 1 by omega] at h2
    rw [show a + 2 - lo = a - lo + 2 by omega] at h3
    rw [h1, h2, h3] at hx hxq ⊢
    rw [h1] at htr1
    rw [h2] at htr2
    have hang' : walkAngle C (deg3Idx C r) (a - lo) -
        walkAngle C (deg3Idx C r) (a - lo + 1) ≤ Real.pi / 3 := by
      have hA := walkAngle_shift_diff C i₀ lo (a - lo)
      have hB := walkAngle_shift_diff C i₀ lo (a - lo + 1)
      rw [hsh, show lo + (a - lo) = a by omega] at hA
      rw [hsh, show lo + (a - lo + 1) = a + 1 by omega] at hB
      linarith
    exact m5i_u5_last_local_sep hT hs hinv hx hxq
      (LeftEndpoint.tApex (a - lo) hht (by omega) (by omega) ha hm htr1 htr2 hang')
  | intNbTri c _ γ u hc hcD _ _ _ _ _ _ hu _ _ =>
    apply hn (c - lo) (by omega) (by omega)
    refine Finset.mem_filter.mpr ⟨F.hproc_sub hx, ?_⟩
    have hd : dist (C.poly.v (shiftVert C i₀ c)) x = 1 := by rw [hu]; exact unit_step_dist _ _
    rwa [hrew c (by omega)] at hd
  | intNbMidNt c _ _ γ u hc hcD _ _ _ _ _ _ _ _ hu _ _ _ =>
    apply hn (c - lo) (by omega) (by omega)
    refine Finset.mem_filter.mpr ⟨F.hproc_sub hx, ?_⟩
    have hd : dist (C.poly.v (shiftVert C i₀ c)) x = 1 := by rw [hu]; exact unit_step_dist _ _
    rwa [hrew c (by omega)] at hd


/-- Processed-set separation for arbitrary merged frontiers. -/
theorem m5i_u5_last_far {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {k : ℕ} {u5 : Plane} {adj_L adj_R : Bool}
    (hs : M5iCornerShape C (cycShift (numIntervals_pos C) r0 t) k u5 adj_L adj_R)
    {U : Finset Plane} {F : RunFrontier M}
    (hinv : MergedTRunInv C nodeGeom r0 rule t
      (intLen C (cycShift (numIntervals_pos C) r0 t)) (k + 2) U F) :
    u5 ∉ F.proc ∧ ∀ x ∈ F.proc, x ≠ F.qPrev → dist x u5 ≠ 1 := by
  classical
  let r := cycShift (numIntervals_pos C) r0 t
  let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
  let b := blockOf rule.la t
  let i₀ := winBaseIdx C r0 rule.la
  let off := winOffExt C r0 rule.la rule.nodes.length
  have hT := hg.hT_bound t ht hnm1
  have hD := hs.hkD
  have hb : b < blocks.length := blockOf_lt_length nodeGeom (rule := rule) ht
  have hsh : shiftVert C i₀ (off b) = deg3Idx C r := shiftVert_winOffExt_blockOf C r0 ht.le
  have hlen : off (b + 1) = off b + intLen C r := winOffExt_blockOf_succ C r0 ht
  have hget : blocks.getD b defaultBlockSpec = nodeGeom (rule.nodes[t]'ht) := by
    rw [list_getD_eq_getElem' blocks b defaultBlockSpec hb]
    exact ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht
  have hnb : u5 ∈ unitNbs M.X (ivP C r (k + 3)) := by rw [hs.hu5_nbs]; simp
  have hy := (interval_u5_endpoints hg ht hnm1 (c := k + 3) (by omega) (by omega)
    (hs.htri (k + 2) (by omega)) (hs.htri (k + 3) (by omega)) hnb
    hs.hu5_ne.1 hs.hu5_ne.2.2.1 hs.hu5_ne.2.2.2.1 hs.hu5_ne.2.2.2.2).2
  have hnot : u5 ∉ F.proc := by
    intro hu
    apply mergedT_sep_future_except_pq hinv.core hu
      (by rw [hinv.core.hpPrev]; exact hs.hu5_ne.1)
      (by rw [hinv.core.hqPrev]; exact hs.hu5_ne.2.2.2.1)
      (ivP_mem_runFutureSet C r (j := k + 3) (by omega) (by omega))
    simpa only [dist_comm] using (Finset.mem_filter.mp hnb).2
  refine ⟨hnot, ?_⟩
  intro x hx hxq
  have ho := hinv.hown x hx
  rcases ho with he | ⟨i, hi, hib, kL, hL⟩
  · have hpD : C.poly.v (shiftVert C i₀ (off (b + 1))) = ivP C r (intLen C r) := by
      rw [hlen, ← shiftVert_add, hsh]; rfl
    have hxD : ivP C r (intLen C r) ∈ F.proc := by rw [← hpD, ← he]; exact hx
    exact False.elim ((hinv.core.hfresh _ (ivP_mem_runFutureSet C r (by omega) le_rfl)).1 hxD)
  · obtain ⟨i', hi', kL', _, hiB, hL', hmax⟩ := leftEndpoint_max_rep hg hi (by change b + 1 ≤ blocks.length; omega) hL
    by_cases hic : i' = b
    · subst i'
      exact m5i_u5_last_shifted_sep hT hs hinv.core hx hxq hsh hlen hL'
    have hil : i' < b := by dsimp [b] at *; omega
    by_cases hadj : b = i' + 1
    · by_cases hkq : kL' = .q0
      · subst kL'
        obtain ⟨hxq, htr⟩ := leftEndpoint_q0_eq hL'
        have hpos := ruleWindowGeom_block_len_pos hg hi'
        have hprev : C.poly.prev (shiftVert C i₀ (off (i' + 1))) =
            shiftVert C i₀ (off (i' + 1) - 1) := by
          have hn := shiftVert_next C i₀ (off (i' + 1) - 1)
          rw [show off (i' + 1) - 1 + 1 = off (i' + 1) by dsimp [off] at *; omega] at hn
          rw [← hn, C.poly.prev_next]
        have htri := ruleWindowGeom_tri_of_tL hg hi' htr
        have hfirst : isTriEdge M.X C (deg3Idx C r) := by simpa only [intVert_zero] using hs.htri 0 (by omega)
        have hshared := (tri_deg3_shared_apex M.hX C (deg3Idx C r) (deg3Idx_deg C r)
          (by rw [← hsh, hadj]; exact htri) hfirst).1
        have heq : x = ivQ C r 0 := by
          rw [hxq, ← hprev, ← hadj, hsh, hshared]
          simp only [ivQ, ← intVert_next, intVert_zero]
        rw [heq, dist_comm]
        exact ne_of_gt (m5i_hu5_qL hT hs (j := 0) (by omega))
      · have hgetL : blocks.getD i' defaultBlockSpec = blocks[i']'hi' := list_getD_eq_getElem' ..
        have hn : NonModeledPair blocks i' b kL' .deep := by
          cases hmL : (blocks[i']'hi').isM1 with
          | false =>
            unfold NonModeledPair
            simp only [hadj, ↓reduceIte]
            rw [← hadj, hget, hgetL]
            simp only [hmL, hnm1, Bool.not_false, and_self, ↓reduceIte]
            split_ifs <;> simp [hkq]
          | true =>
            have hk := leftEndpoint_of_m1_eq_p1 hg hi' hmL hL'
            unfold NonModeledPair
            simp only [hadj, ↓reduceIte]
            rw [← hadj, hget, hgetL]
            simp [hmL, hnm1, hk]
        exact (hcf hil hb hL' hy hn).2.1
    · have hn : NonModeledPair blocks i' b kL' .deep := by
        unfold NonModeledPair
        simp only [hadj, ↓reduceIte]
        split_ifs
        · simp
        · exact ⟨fun hk => hmax (by dsimp [b] at *; omega) hk, by simp⟩
      exact (hcf hil hb hL' hy hn).2.1



private lemma corner_bool_if_mul (b : Bool) (c : Int) :
    (if b then c else 0) = c * (if b then 1 else 0) := by cases b <;> simp

/-- Open extraction may reuse an already deferred left or right flank without charging it twice. -/
theorem extractRunToOpen6_reuse_flank {M : MinimalCounterexample19_72} {F : RunFrontier M}
    {L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex : Bool} {d : DP10}
    (sM : Option Plane)
    (hs_eq : F.sPrev.isSome = (L4_ge_2 && has_R_km2 && !t_km2_ex))
    (hr_eq : F.rCur.isSome = (has_L_km1 && !t_km2_ex))
    (ht_eq : F.tPrev.isSome = t_km2_ex)
    (hsM_eq : sM.isSome = has_R_km1)
    (hsM_spec : ∀ u, sM = some u →
      u ∈ M.X ∧ u ∉ F.proc ∧
      (∀ x ∈ F.proc, dist x u = 1 → x = F.qPrev ∨ F.tPrev = some x ∨ u ∈ insOpt F.sPrev (insOpt F.rCur F.charged)))
    (hd : SoundDP10 F d) :
    SoundDP6
      ({ proc := F.proc
         hproc_sub := F.hproc_sub
         charged := insOpt F.tPrev (insOpt F.sPrev (insOpt F.rCur F.charged)) \ insOpt sM ∅
         hcharged_sub := Finset.sdiff_subset.trans (insOpt_subset
           (insOpt_subset (insOpt_subset F.hcharged_sub (fun r hr => (F.hr_sub r hr).1))
             (fun s hs => (F.hs_sub s hs).1))
           (fun t ht => F.hproc_sub (F.ht_mem t ht).1))
         pM := F.pPrev
         hpM_mem := F.hp_mem
         hpM_not_ch := fun h => notMem_insOpt
           (notMem_insOpt
             (notMem_insOpt F.hp_not_ch (fun r hr h' => (F.hr_sub r hr).2.1 (h' ▸ F.hp_mem)))
             (fun s hs h' => (F.hs_sub s hs).2.1 (h' ▸ F.hp_mem)))
           (fun t ht h' => (F.ht_mem t ht).2.2.1 h') (Finset.mem_sdiff.mp h).1
         qM := some F.qPrev
         hqM_spec := fun q hq => by
           cases hq
           refine ⟨F.hproc_sub F.hq_mem, ?_, F.hpq_ne.symm, F.hq_mem⟩
           intro h
           exact notMem_insOpt
             (notMem_insOpt
               (notMem_insOpt F.hq_not_ch (fun r hr h' => (F.hr_sub r hr).2.1 (h' ▸ F.hq_mem)))
               (fun s hs h' => (F.hs_sub s hs).2.1 (h' ▸ F.hq_mem)))
             (fun t ht h' => (F.ht_mem t ht).2.2.2 h') (Finset.mem_sdiff.mp h).1
         sM := sM
         hsM_spec := fun u hu => by
           have hs := hsM_spec u hu
           exact ⟨hs.1, hs.2.1, fun h => (Finset.mem_sdiff.mp h).2 (by simp [insOpt, hu]),
             fun q hq => by cases hq; exact fun h => hs.2.1 (h ▸ F.hq_mem)⟩ } :
        Open6Frontier M false)
      (DPCorner.extractRunToOpen6 L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex d) := by
  classical
  set s_km2_op : Bool := L4_ge_2 && has_R_km2 && !t_km2_ex
  set r_km1_op : Bool := has_L_km1 && !t_km2_ex
  let F' : Open6Frontier M false :=
    { proc := F.proc
      hproc_sub := F.hproc_sub
      charged := insOpt F.tPrev (insOpt F.sPrev (insOpt F.rCur F.charged)) \ insOpt sM ∅
      hcharged_sub := Finset.sdiff_subset.trans (insOpt_subset
        (insOpt_subset (insOpt_subset F.hcharged_sub (fun r hr => (F.hr_sub r hr).1))
          (fun s hs => (F.hs_sub s hs).1))
        (fun t ht => F.hproc_sub (F.ht_mem t ht).1))
      pM := F.pPrev
      hpM_mem := F.hp_mem
      hpM_not_ch := fun h => notMem_insOpt
        (notMem_insOpt
          (notMem_insOpt F.hp_not_ch (fun r hr h' => (F.hr_sub r hr).2.1 (h' ▸ F.hp_mem)))
          (fun s hs h' => (F.hs_sub s hs).2.1 (h' ▸ F.hp_mem)))
        (fun t ht h' => (F.ht_mem t ht).2.2.1 h') (Finset.mem_sdiff.mp h).1
      qM := some F.qPrev
      hqM_spec := fun q hq => by
        cases hq
        refine ⟨F.hproc_sub F.hq_mem, ?_, F.hpq_ne.symm, F.hq_mem⟩
        intro h
        exact notMem_insOpt
          (notMem_insOpt
            (notMem_insOpt F.hq_not_ch (fun r hr h' => (F.hr_sub r hr).2.1 (h' ▸ F.hq_mem)))
            (fun s hs h' => (F.hs_sub s hs).2.1 (h' ▸ F.hq_mem)))
          (fun t ht h' => (F.ht_mem t ht).2.2.2 h') (Finset.mem_sdiff.mp h).1
      sM := sM
      hsM_spec := fun u hu => by
        have hs := hsM_spec u hu
        exact ⟨hs.1, hs.2.1, fun h => (Finset.mem_sdiff.mp h).2 (by simp [insOpt, hu]),
          fun q hq => by cases hq; exact fun h => hs.2.1 (h ▸ F.hq_mem)⟩ }
  have hstep : ∀ (xs : DP10) (acc : DP6), SoundDP10 F xs → SoundDP6 F' acc →
      SoundDP6 F' (xs.foldl (fun acc kv =>
        let k := kv.1; let sc_p := kv.2
        if sc_p ≤ NEG then acc
        else
          let sc : Int :=
            sc_p +
            (if s_km2_op && k.cs then W_N else 0) +
            (if r_km1_op && k.cr then W_N else 0) +
            (if t_km2_ex && !k.xt && k.ct then W_N else 0)
          let cs_raw : Bool := has_R_km1 && (k.xq || k.xt)
          let k6 : Open6State := DP6.norm
            { xp := k.xp, xq := k.xq, cp := k.cp, cq := k.cq, cs := cs_raw, ne := k.ne } has_R_km1
          DP6.insertMax k6 sc acc) acc) := by
    intro xs
    induction xs with
    | nil => intro acc _ hacc; exact hacc
    | cons hd_kv tl ih =>
      intro acc hxs hacc
      simp only [List.foldl_cons]
      apply ih _ (fun q hq => hxs q (List.mem_cons_of_mem _ hq))
      rcases hd_kv with ⟨k, sc_p⟩
      by_cases hle : sc_p ≤ NEG
      · simp [hle]; exact hacc
      · simp only [hle, ↓reduceIte]
        apply SoundDP6.insertMax hacc
        intro _
        have hgt0 : NEG < sc_p := lt_of_not_ge hle
        obtain ⟨T, pre, hsub, hpre, hind, hne, _, hxp, hxq, hxt, hcp, hcq, hct, hcs, hcr, _, hsc⟩ :=
          hxs (k, sc_p) (List.mem_cons_self ..) hgt0
        let Sfl : Finset Plane := insOpt sM ∅
        let pre_sw : Finset Plane := pre ∪ (openNbPlane M.X T ∩ (insOpt F.sPrev (insOpt F.rCur F.charged) ∩ Sfl))
        have hpre_sw_sub : pre_sw ⊆ openNbPlane M.X T := Finset.union_subset hpre Finset.inter_subset_left
        let SsPrev : Finset Plane := F.sPrev.elim ∅ (fun u => if u ∈ openNbPlane M.X T ∧ u ∉ pre then {u} else ∅)
        let SrCur : Finset Plane := F.rCur.elim ∅ (fun u => if u ∈ openNbPlane M.X T ∧ u ∉ pre then {u} else ∅)
        let StPrev : Finset Plane := F.tPrev.elim ∅ (fun u => if u ∈ openNbPlane M.X T ∧ u ∉ pre then {u} else ∅)
        have hzero_le : ∀ b : Bool, (0 : Int) ≤ if b then 1 else 0 := fun b => by cases b <;> decide
        have hSs_le : (SsPrev.card : Int) ≤ if s_km2_op && k.cs then 1 else 0 := by
          cases hs : F.sPrev with
          | none => simp only [SsPrev, hs, Option.elim_none, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
          | some u =>
            have hop : s_km2_op = true := by rw [← hs_eq, hs]; rfl
            by_cases hnb : u ∈ openNbPlane M.X T ∧ u ∉ pre
            · have hEq : SsPrev = {u} := by simp [SsPrev, hs, hnb]
              rw [hEq, Finset.card_singleton, Nat.cast_one]
              have h1 : k.cs = true := (hcs u hs hnb.1).resolve_right hnb.2
              simp [hop, h1]
            · have hEq : SsPrev = ∅ := by simp [SsPrev, hs, hnb]
              rw [hEq, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
        have hSr_le : (SrCur.card : Int) ≤ if r_km1_op && k.cr then 1 else 0 := by
          cases hr : F.rCur with
          | none => simp only [SrCur, hr, Option.elim_none, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
          | some u =>
            have hop : r_km1_op = true := by rw [← hr_eq, hr]; rfl
            by_cases hnb : u ∈ openNbPlane M.X T ∧ u ∉ pre
            · have hEq : SrCur = {u} := by simp [SrCur, hr, hnb]
              rw [hEq, Finset.card_singleton, Nat.cast_one]
              have h1 : k.cr = true := (hcr u hr hnb.1).resolve_right hnb.2
              simp [hop, h1]
            · have hEq : SrCur = ∅ := by simp [SrCur, hr, hnb]
              rw [hEq, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
        have hSt_le : (StPrev.card : Int) ≤ if t_km2_ex && !k.xt && k.ct then 1 else 0 := by
          cases ht : F.tPrev with
          | none => simp only [StPrev, ht, Option.elim_none, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
          | some u =>
            have hop : t_km2_ex = true := by rw [← ht_eq, ht]; rfl
            by_cases hnb : u ∈ openNbPlane M.X T ∧ u ∉ pre
            · have hEq : StPrev = {u} := by simp [StPrev, ht, hnb]
              rw [hEq, Finset.card_singleton, Nat.cast_one]
              have hxt_f : k.xt = false := by
                cases h : k.xt with
                | false => rfl
                | true => exact absurd ((hxt u ht).mpr h) (Finset.mem_filter.mp hnb.1).2.1
              have h1 : k.ct = true := (hct u ht hnb.1).resolve_right hnb.2
              simp [hop, hxt_f, h1]
            · have hEq : StPrev = ∅ := by simp [StPrev, ht, hnb]
              rw [hEq, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
        have haccount : ∀ u, u ∈ openNbPlane M.X T →
            u ∈ insOpt F.sPrev (insOpt F.rCur F.charged) →
            u ∈ (openNbPlane M.X T ∩ (F.charged ∪ pre)) ∪ (SsPrev ∪ (SrCur ∪ StPrev)) := by
          intro u huNb huCh
          by_cases hup : u ∈ pre
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨huNb, Finset.mem_union_right _ hup⟩)
          · rcases mem_insOpt_iff.mp huCh with hs | hu2
            · exact Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [SsPrev, hs, huNb, hup]))
            · rcases mem_insOpt_iff.mp hu2 with hr | huOld
              · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [SrCur, hr, huNb, hup])))
              · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨huNb, Finset.mem_union_left _ huOld⟩)
        have hsub_all : openNbPlane M.X T ∩ (F'.charged ∪ pre_sw) ⊆
            (openNbPlane M.X T ∩ (F.charged ∪ pre)) ∪ (SsPrev ∪ (SrCur ∪ StPrev)) := by
          intro u hu
          obtain ⟨huNb, huCP⟩ := Finset.mem_inter.mp hu
          rcases Finset.mem_union.mp huCP with huCh | huPre
          · by_cases hup : u ∈ pre
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨huNb, Finset.mem_union_right _ hup⟩)
            · rcases mem_insOpt_iff.mp (Finset.mem_sdiff.mp huCh).1 with ht | huB
              · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (by simp [StPrev, ht, huNb, hup])))
              · exact haccount u huNb huB
          · rcases Finset.mem_union.mp huPre with hp | hp
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨huNb, Finset.mem_union_right _ hp⟩)
            · exact haccount u huNb (Finset.mem_inter.mp (Finset.mem_inter.mp hp).2).1
        have hcard_all : ((openNbPlane M.X T ∩ (F'.charged ∪ pre_sw)).card : Int) ≤
            ((openNbPlane M.X T ∩ (F.charged ∪ pre)).card : Int) +
            (if s_km2_op && k.cs then (1 : Int) else 0) +
            (if r_km1_op && k.cr then 1 else 0) +
            (if t_km2_ex && !k.xt && k.ct then 1 else 0) := by
          have c0 := Finset.card_le_card hsub_all
          have c1 := Finset.card_union_le (openNbPlane M.X T ∩ (F.charged ∪ pre)) (SsPrev ∪ (SrCur ∪ StPrev))
          have c2 := Finset.card_union_le SsPrev (SrCur ∪ StPrev)
          have c3 := Finset.card_union_le SrCur StPrev
          have hci : ((openNbPlane M.X T ∩ (F'.charged ∪ pre_sw)).card : Int) ≤
              ((openNbPlane M.X T ∩ (F.charged ∪ pre)).card : Int) +
              (SsPrev.card : Int) + (SrCur.card : Int) + (StPrev.card : Int) := by
            exact_mod_cast (by omega : (openNbPlane M.X T ∩ (F'.charged ∪ pre_sw)).card ≤
              (openNbPlane M.X T ∩ (F.charged ∪ pre)).card + SsPrev.card + SrCur.card + StPrev.card)
          linarith
        refine ⟨T, pre_sw, hsub, hpre_sw_sub, hind, hne, hxp, ?_, (fun _ q hq => by cases hq; exact hxq),
          (fun h => by cases h), ?_, ?_, ?_⟩
        · intro hnb
          have hxp_f : k.xp = false := by
            cases h : k.xp with | false => rfl | true => exact absurd (hxp.mpr h) (Finset.mem_filter.mp hnb).2.1
          exact (hcp hnb).imp (by simp [DP6.norm, hxp_f]) (fun hp => Finset.mem_union_left _ hp)
        · intro q hq hnb; cases hq
          have hxq_f : k.xq = false := by
            cases h : k.xq with | false => rfl | true => exact absurd (hxq.mpr h) (Finset.mem_filter.mp hnb).2.1
          exact (hcq hnb).imp (by simp [DP6.norm, hxq_f]) (fun hp => Finset.mem_union_left _ hp)
        · intro u hu hnb
          have hRM : has_R_km1 = true := by change sM = some u at hu; rw [← hsM_eq, hu]; rfl
          obtain ⟨_, _, x, hxT, hdxu⟩ := Finset.mem_filter.mp hnb
          rcases (hsM_spec u hu).2.2 x (hsub hxT) hdxu with rfl | htx | huCh
          · left; have h1 : k.xq = true := hxq.mp hxT; simp [DP6.norm, hRM, h1]
          · left; have h1 : k.xt = true := (hxt x htx).mp hxT; simp [DP6.norm, hRM, h1]
          · right
            have hu' : sM = some u := hu
            have huSfl : u ∈ Sfl := by unfold Sfl; simp [insOpt, hu']
            exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hnb, Finset.mem_inter.mpr ⟨huCh, huSfl⟩⟩)
        · simp only [Open6Frontier.penScorePre, RunFrontier.penScorePre] at hsc ⊢
          have hWN : W_N ≤ 0 := by decide
          have hm := mul_le_mul_of_nonpos_left hcard_all hWN
          rw [corner_bool_if_mul (s_km2_op && k.cs) W_N,
              corner_bool_if_mul (r_km1_op && k.cr) W_N,
              corner_bool_if_mul (t_km2_ex && !k.xt && k.ct) W_N]
          linarith
  exact hstep d [] hd (fun _ h => by cases h)

private theorem extract_open6_reuse_charged {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    {F : RunFrontier M} {i : Fin C.poly.verts.length} {P : List DP10}
    {L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex : Bool}
    (hcov : RunFrontierCov C F i) (hP : SoundPool10 F P)
    (sM : Option Plane)
    (hs_eq : F.sPrev.isSome = (L4_ge_2 && has_R_km2 && !t_km2_ex))
    (hr_eq : F.rCur.isSome = (has_L_km1 && !t_km2_ex))
    (ht_eq : F.tPrev.isSome = t_km2_ex)
    (hsM_eq : sM.isSome = has_R_km1)
    (hsM_spec : ∀ u, sM = some u →
      u ∈ M.X ∧ u ∉ F.proc ∧
      (∀ x ∈ F.proc, dist x u = 1 → x = F.qPrev ∨ F.tPrev = some x ∨ u ∈ insOpt F.sPrev (insOpt F.rCur F.charged)))
    (hrNext_drop : ∀ u, F.rNext = some u → ∀ x ∈ F.proc, ¬ runIsActive F x → dist x u ≠ 1)
    (htPrev_cov : ∀ t, F.tPrev = some t →
      unitNbs M.X t ⊆ insert F.pPrev (insert F.qPrev (insOpt sM (insOpt F.tPrev (insOpt F.sPrev (insOpt F.rCur F.charged)))))) :
    ∃ F' : Open6Frontier M false,
      F'.proc = F.proc ∧ F'.pM = F.pPrev ∧ F'.qM = some F.qPrev ∧ F'.sM = sM ∧
      F'.charged = insOpt F.tPrev (insOpt F.sPrev (insOpt F.rCur F.charged)) \ insOpt sM ∅ ∧
      Open6Cov C F' i ∧
      SoundPool6 F' (poolExtractRunToOpen6 L4_ge_2 has_R_km2 has_R_km1 has_L_km1 t_km2_ex P) := by
  classical
  let F' : Open6Frontier M false :=
    { proc := F.proc
      hproc_sub := F.hproc_sub
      charged := insOpt F.tPrev (insOpt F.sPrev (insOpt F.rCur F.charged)) \ insOpt sM ∅
      hcharged_sub := Finset.sdiff_subset.trans (insOpt_subset
        (insOpt_subset (insOpt_subset F.hcharged_sub (fun r hr => (F.hr_sub r hr).1))
          (fun s hs => (F.hs_sub s hs).1))
        (fun t ht => F.hproc_sub (F.ht_mem t ht).1))
      pM := F.pPrev
      hpM_mem := F.hp_mem
      hpM_not_ch := fun h => notMem_insOpt
        (notMem_insOpt
          (notMem_insOpt F.hp_not_ch (fun r hr h' => (F.hr_sub r hr).2.1 (h' ▸ F.hp_mem)))
          (fun s hs h' => (F.hs_sub s hs).2.1 (h' ▸ F.hp_mem)))
        (fun t ht h' => (F.ht_mem t ht).2.2.1 h') (Finset.mem_sdiff.mp h).1
      qM := some F.qPrev
      hqM_spec := fun q hq => by
        cases hq
        refine ⟨F.hproc_sub F.hq_mem, ?_, F.hpq_ne.symm, F.hq_mem⟩
        intro h
        exact notMem_insOpt
          (notMem_insOpt
            (notMem_insOpt F.hq_not_ch (fun r hr h' => (F.hr_sub r hr).2.1 (h' ▸ F.hq_mem)))
            (fun s hs h' => (F.hs_sub s hs).2.1 (h' ▸ F.hq_mem)))
          (fun t ht h' => (F.ht_mem t ht).2.2.2 h') (Finset.mem_sdiff.mp h).1
      sM := sM
      hsM_spec := fun u hu => by
        have hs := hsM_spec u hu
        exact ⟨hs.1, hs.2.1, fun h => (Finset.mem_sdiff.mp h).2 (by simp [insOpt, hu]),
          fun q hq => by cases hq; exact fun h => hs.2.1 (h ▸ F.hq_mem)⟩ }
  have hpPrev2_not_sM : C.poly.v (C.poly.prev i) ∉ insOpt sM ∅ := by
    intro h; rcases mem_insOpt_iff.mp h with hs | h0
    · exact (hsM_spec _ hs).2.1 hcov.hpPrev2_proc
    · cases h0
  have hmem_next : ∀ w, w ∈ insOpt F.tPrev (insOpt F.sPrev (insOpt F.rCur F.charged)) →
      w ∈ F'.charged ∪ open6Deferred F' := by
    intro w hw
    by_cases hws : w ∈ insOpt sM ∅
    · rcases mem_insOpt_iff.mp hws with hs | h0
      · exact Finset.mem_union_right _ ((mem_open6Deferred_iff F' w).mpr (Or.inr (Or.inr hs)))
      · cases h0
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hw, hws⟩)
  refine ⟨F', rfl, rfl, rfl, rfl, rfl, ⟨hcov.hpPrev, Finset.mem_sdiff.mpr ⟨by simp [mem_insOpt_iff, hcov.hpPrev2_ch], hpPrev2_not_sM⟩, ?_⟩, ?_⟩
  · intro x hx hxp hxq v hv
    by_cases ht : F.tPrev = some x
    · have hv1 := htPrev_cov x ht hv
      simp only [Finset.mem_insert, mem_insOpt_iff] at hv1
      rcases hv1 with rfl | rfl | hs | ht' | hs' | hr' | hc'
      · exact Finset.mem_union_right _ ((mem_open6Deferred_iff F' _).mpr (Or.inl rfl))
      · exact Finset.mem_union_right _ ((mem_open6Deferred_iff F' _).mpr (Or.inr (Or.inl rfl)))
      · exact Finset.mem_union_right _ ((mem_open6Deferred_iff F' _).mpr (Or.inr (Or.inr hs)))
      · exact hmem_next v (by simp [mem_insOpt_iff, ht'])
      · exact hmem_next v (by simp [mem_insOpt_iff, hs'])
      · exact hmem_next v (by simp [mem_insOpt_iff, hr'])
      · exact hmem_next v (by simp [mem_insOpt_iff, hc'])
    · have hnotAct : ¬ runIsActive F x := by
        rintro (rfl | rfl | ht')
        · exact hxp rfl
        · exact hxq rfl
        · exact ht ht'
      rcases Finset.mem_union.mp (hcov.hcov_inner x hx hnotAct hv) with hc | hd
      · exact hmem_next v (by simp [mem_insOpt_iff, hc])
      · rcases (mem_runDeferred_iff F v).mp hd with rfl | rfl | ht' | hs' | hr' | hrn
        · exact Finset.mem_union_right _ ((mem_open6Deferred_iff F' _).mpr (Or.inl rfl))
        · exact Finset.mem_union_right _ ((mem_open6Deferred_iff F' _).mpr (Or.inr (Or.inl rfl)))
        · exact hmem_next v (by simp [mem_insOpt_iff, ht'])
        · exact hmem_next v (by simp [mem_insOpt_iff, hs'])
        · exact hmem_next v (by simp [mem_insOpt_iff, hr'])
        · exact absurd (Finset.mem_filter.mp hv).2 (hrNext_drop v hrn x hx hnotAct)
  · exact SoundPool6.paretoMap_from10
      (fun d hd => extractRunToOpen6_reuse_flank sM hs_eq hr_eq ht_eq hsM_eq hsM_spec hd) hP


/-- Exact open extraction with any unprocessed corner flank, including a reused deferred flank. -/
theorem mergedTCore_extract_open6Compl_any_flank {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) {E m : ℕ} {Wx U : Finset Plane} {F : RunFrontier M}
    {P : List DP10} (hinv : MergedTCore C r E m Wx U F) (hP : SoundPool10 F P)
    (sM : Option Plane) (hsM : ∀ u, sM = some u → u ∈ M.X ∧ u ∉ F.proc ∧ u ≠ ivP C r (m + 1)) (htU : ∀ x, F.tPrev = some x → ∀ u ∈ U, dist x u = 1 → sM = some u)
    {L4_ge_2 has_R_km2 has_L_km1 : Bool}
    (hs_eq : F.sPrev.isSome = (L4_ge_2 && has_R_km2 && !F.tPrev.isSome))
    (hr_eq : F.rCur.isSome = (has_L_km1 && !F.tPrev.isSome)) :
    ∃ F' : Open6Frontier M false,
      F'.proc = F.proc ∧ F'.pM = ivP C r m ∧ F'.qM = some (ivQ C r m) ∧ F'.sM = sM ∧
      F'.charged = insOpt F.tPrev (insOpt F.sPrev (insOpt F.rCur F.charged)) \ insOpt sM ∅ ∧
      Open6Cov C F' (intVert C r m) ∧
      Open6Compl F' (Wx ∪ runFutureSet C r E m ∪ U) ∧
      SoundPool6 F'
        (poolExtractRunToOpen6 L4_ge_2 has_R_km2 sM.isSome has_L_km1 F.tPrev.isSome P) := by
  classical
  have hspec : ∀ u, sM = some u →
      u ∈ M.X ∧ u ∉ F.proc ∧
      (∀ x ∈ F.proc, dist x u = 1 → x = F.qPrev ∨ F.tPrev = some x ∨ u ∈ insOpt F.sPrev (insOpt F.rCur F.charged)) := by
    intro u hu
    refine ⟨(hsM u hu).1, (hsM u hu).2.1, ?_⟩
    intro x hx hd
    by_cases hq : x = F.qPrev
    · exact Or.inl hq
    by_cases ht : F.tPrev = some x
    · exact Or.inr (Or.inl ht)
    refine Or.inr (Or.inr ?_)
    have hnb : u ∈ unitNbs M.X x := Finset.mem_filter.mpr ⟨(hsM u hu).1, hd⟩
    by_cases hp : x = F.pPrev
    · rw [hp] at hnb
      rcases Finset.mem_insert.mp (hinv.hpPrev_nbs hnb) with he | hh
      · exact False.elim ((hsM u hu).2.2 he)
      · rcases Finset.mem_insert.mp hh with he | hc
        · exact False.elim ((hsM u hu).2.1 (he ▸ F.hq_mem))
        · exact mem_insOpt_iff.mpr (Or.inr (mem_insOpt_iff.mpr (Or.inr hc)))
    · have hn : ¬ runIsActive F x := by
        rintro (he | he | he)
        · exact hp he
        · exact hq he
        · exact ht he
      rcases Finset.mem_union.mp (hinv.hcov.hcov_inner x hx hn hnb) with hc | hdfr
      · exact mem_insOpt_iff.mpr (Or.inr (mem_insOpt_iff.mpr (Or.inr hc)))
      · rcases (mem_runDeferred_iff F u).mp hdfr with he | he | he | he | he | he
        · exact False.elim ((hsM u hu).2.1 (he ▸ F.hp_mem))
        · exact False.elim ((hsM u hu).2.1 (he ▸ F.hq_mem))
        · exact False.elim ((hsM u hu).2.1 (F.ht_mem u he).1)
        · exact mem_insOpt_iff.mpr (Or.inl he)
        · exact mem_insOpt_iff.mpr (Or.inr (mem_insOpt_iff.mpr (Or.inl he)))
        · rw [hinv.hrNext_spec] at he; cases he
  have hdrop : ∀ u, F.rNext = some u → ∀ x ∈ F.proc, ¬ runIsActive F x → dist x u ≠ 1 := by
    intro u hu; rw [hinv.hrNext_spec] at hu; cases hu
  have htcov : ∀ t0, F.tPrev = some t0 →
      unitNbs M.X t0 ⊆ insert F.pPrev (insert F.qPrev
        (insOpt sM (insOpt F.tPrev (insOpt F.sPrev (insOpt F.rCur F.charged))))) := by
    intro t0 h0 v hv
    have h3 := (hinv.htPrev_spec t0 h0).2 hv
    simp only [Finset.mem_insert, mem_insOpt_iff]
    rcases Finset.mem_insert.mp h3 with h3 | h3
    · exact Or.inr (Or.inl h3)
    · rcases Finset.mem_union.mp h3 with h3 | h3
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h3)))))
      · exact Or.inr (Or.inr (Or.inl (htU t0 h0 v h3 (Finset.mem_filter.mp hv).2)))
  obtain ⟨F', h1, h2, h3, h4, hch, hcov, hP'⟩ :=
    extract_open6_reuse_charged C (L4_ge_2 := L4_ge_2) (has_R_km2 := has_R_km2)
      (has_R_km1 := sM.isSome) (has_L_km1 := has_L_km1) (t_km2_ex := F.tPrev.isSome)
      hinv.hcov hP sM hs_eq hr_eq rfl rfl hspec hdrop htcov
  refine ⟨F', h1, by rw [h2, hinv.hpPrev], by rw [h3, hinv.hqPrev], h4, hch, hcov, ?_, hP'⟩
  intro v hvX hvW hvP hvD
  have hdef := (not_congr (mem_open6Deferred_iff F' v)).mp hvD
  simp only [not_or] at hdef
  have hvS : sM ≠ some v := by rw [← h4]; exact hdef.2.2
  have hc := hinv.hcompl v hvX hvW (by rwa [← h1])
  rw [hch]
  refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
  · rcases Finset.mem_union.mp hc with hc | hd
    · simp [mem_insOpt_iff, hc]
    · rcases (mem_runDeferred_iff F v).mp hd with he | he | he | he | he | he
      · exact False.elim (hdef.1 (by rwa [h2]))
      · exact False.elim (hdef.2.1 (by rw [h3, he]))
      · simp [mem_insOpt_iff, he]
      · simp [mem_insOpt_iff, he]
      · simp [mem_insOpt_iff, he]
      · rw [hinv.hrNext_spec] at he; cases he
  · simpa [mem_insOpt_iff] using hvS



/-- The degree-six hexagon supplies an actual unprocessed flank for arbitrary merged entry. -/
theorem m5i_hex_open6_from_mergedT {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {k : ℕ} {u5 : Plane} {adj_L adj_R : Bool}
    (hs : M5iCornerShape C (cycShift (numIntervals_pos C) r0 t) k u5 adj_L adj_R)
    (hdeg6 : (unitNbs M.X u5).card = 6)
    {F : RunFrontier M} {P : List DP10}
    (hinv : MergedTRunInv C nodeGeom r0 rule t
      (intLen C (cycShift (numIntervals_pos C) r0 t)) (k + 2) ∅ F)
    (hP : SoundPool10 F P)
    {L4_ge_2 has_R_km2 has_L_km1 : Bool}
    (hs_eq : F.sPrev.isSome = (L4_ge_2 && has_R_km2 && !F.tPrev.isSome))
    (hr_eq : F.rCur.isSome = (has_L_km1 && !F.tPrev.isSome)) :
    ∃ (sL rR : Plane) (G : Open6Frontier M false),
      sL ∈ v10Upper C (cycShift (numIntervals_pos C) r0 t) (k + 2) ∧
      rR ∈ v10Upper C (cycShift (numIntervals_pos C) r0 t) (k + 3) ∧
      sL ≠ rR ∧ dist u5 sL = 1 ∧ dist u5 rR = 1 ∧
      rR ∉ F.proc ∧ G.proc = F.proc ∧
      G.pM = ivP C (cycShift (numIntervals_pos C) r0 t) (k + 2) ∧
      G.qM = some (ivQ C (cycShift (numIntervals_pos C) r0 t) (k + 2)) ∧ G.sM = some sL ∧
      u5 ∉ G.proc ∧ u5 ∉ G.charged ∧
      Open6Cov C G (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2)) ∧
      Open6Compl G (insert u5 (cleanWx C nodeGeom r0 rule t ∪
        runFutureSet C (cycShift (numIntervals_pos C) r0 t)
          (intLen C (cycShift (numIntervals_pos C) r0 t)) (k + 2))) ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) G.proc ∧
      SoundPool6 G (poolExtractRunToOpen6 L4_ge_2 has_R_km2 true has_L_km1 F.tPrev.isSome P) := by
  classical
  let r := cycShift (numIntervals_pos C) r0 t
  have hT := hg.hT_bound t ht hnm1
  obtain ⟨_, _, sL, rR, _, hsL, hrR, hsr, hsu, hru, _⟩ := m5i_u5_deg6_flanks hT hs hdeg6
  obtain ⟨hunp, hfar⟩ := m5i_u5_last_far hg hcf ht hnm1 hs hinv
  have hsLn := hsL
  have hrRn := hrR
  rw [v10Upper_eq (by omega)] at hsLn hrRn
  have hsX := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hsLn).1).1
  have hsnb := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hsLn).1).2
  have hsneq : sL ≠ F.qPrev := by
    intro he
    rw [he, hinv.core.hqPrev, dist_self] at hsnb
    norm_num at hsnb
  have hrneq : rR ≠ F.qPrev := by
    intro he
    apply (Finset.mem_sdiff.mp hrRn).2
    rw [he, hinv.core.hqPrev]
    simp
  have hsnp : sL ∉ F.proc := fun hp => hfar sL hp hsneq (by simpa only [dist_comm] using hsu)
  have hrnp : rR ∉ F.proc := fun hp => hfar rR hp hrneq (by simpa only [dist_comm] using hru)
  have hsnext : sL ≠ ivP C r (k + 3) := by
    intro he
    apply (Finset.mem_sdiff.mp hsLn).2
    simp [he, r]
  obtain ⟨A, hap, ham, haq, has, _, hac, hcompl, hpool⟩ :=
    mergedTCore_extract_open6Compl_any_flank C r hinv.core hP (some sL)
      (by intro u hu; cases hu; exact ⟨hsX, hsnp, hsnext⟩)
      (by intro x hx u hu; cases hu) hs_eq hr_eq
  let G := eraseChargedOpen6 A {u5}
  have hgproc : G.proc = F.proc := hap
  have hgcov : Open6Cov C G (intVert C r (k + 2)) := by
    refine ⟨hac.hpM, ?_, ?_⟩
    · exact Finset.mem_sdiff.mpr ⟨hac.hpPrev_ch, by
        intro hh
        have he := Finset.mem_singleton.mp hh
        apply hunp
        rw [← he]
        have hh := hinv.core.hcov.hpPrev2_proc
        exact hh⟩
    · intro x hx hxp hxq v hv
      rcases Finset.mem_union.mp (hac.hcov_inner x hx hxp hxq hv) with hc | hd
      · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hc, ?_⟩)
        intro hh
        have he := Finset.mem_singleton.mp hh
        apply hfar x (by rwa [← hap]) ?_ (by simpa only [he] using (Finset.mem_filter.mp hv).2)
        intro heq
        apply hxq
        change A.qM = some x
        rw [haq, heq, hinv.core.hqPrev]
      · exact Finset.mem_union_right _ hd
  have hgcompl : Open6Compl G (insert u5 (cleanWx C nodeGeom r0 rule t ∪
      runFutureSet C r (intLen C r) (k + 2))) := by
    intro v hvX hvW hvP hvD
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · apply hcompl v hvX ?_ hvP hvD
      simpa only [Finset.union_empty] using fun hh => hvW (Finset.mem_insert_of_mem hh)
    · intro hh
      exact hvW (Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hh)))
  refine ⟨sL, rR, G, hsL, hrR, hsr, hsu, hru, hrnp, hgproc, ham, haq, has,
    (by rwa [hgproc]), ?_, hgcov, hgcompl, ?_, ?_⟩
  · exact fun hh => (Finset.mem_sdiff.mp hh).2 (Finset.mem_singleton_self _)
  · rw [hgproc]; exact hinv.hown
  · exact soundPool6_preSwap {u5} hpool


/-- The fifth neighbor is separated from every possible merged apex on its right. -/
theorem m5i_u5_merged_right_sep_inclusive {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {k j : ℕ} {u5 : Plane} {adj_L adj_R : Bool}
    (hT : intTEff C r ≤ 5 * Real.pi / 6)
    (hs : M5iCornerShape C r k u5 adj_L adj_R) (hj : k + 3 ≤ j)
    (hjD : j + 1 < intLen C r)
    (hang : walkAngle C (deg3Idx C r) j - walkAngle C (deg3Idx C r) (j + 1) ≤ Real.pi / 3) :
    1 < dist u5 (mergedApex C r j) := by
  have hpi := Real.pi_pos
  obtain ⟨hu, hlo, hhi⟩ := hs.sector
  let θ := fun n => walkAngle C (deg3Idx C r) n
  let γ := cornerAngle C (deg3Idx C r) (k + 2) u5
  have hedge : ∀ n, ivP C r (n + 1) - ivP C r n = uVec (θ n) :=
    fun n => edge_uVec_eq C (deg3Idx C r) n
  have hq : ivQ C r j = ivP C r j + uVec (θ j + Real.pi / 3) :=
    qInt_eq_add_uVec_left (hedge j)
  have ht : mergedApex C r j - ivQ C r j = uVec (θ (j + 1) + Real.pi / 3) := by
    have h := qInt_eq_add_uVec_left (hedge (j + 1))
    change ivQ C r (j + 1) = ivP C r (j + 1) + uVec (θ (j + 1) + Real.pi / 3) at h
    unfold mergedApex
    rw [h]; abel
  have htne : mergedApex C r j ≠ ivQ C r j := by
    intro he
    have h := mergedApex_dist_left C r j
    rw [he, dist_self] at h; norm_num at h
  have huq : u5 ≠ ivQ C r j := by
    by_cases he : j = k + 3
    · rw [he]; exact hs.hu5_ne.2.2.2.2
    · intro heq
      have hd := m5i_hu5_qR hT hs (j := j) (by omega) (by omega)
      rw [heq, dist_self] at hd
      linarith
  have hdist : 1 ≤ dist u5 (ivQ C r j) :=
    M.hX hs.mem_X (ivQ_mem_X C r (hs.htri j (by omega))) huq
  refine one_lt_dist_of_dot_nonpos hdist htne ?_
  have hdiff : u5 - ivQ C r j =
      -(∑ n ∈ Finset.Ico (k + 3) j, uVec (θ n)) + uVec γ -
        uVec (θ j + Real.pi / 3) := by
    have hsum := polyline_diff_eq_sum_Ico C (deg3Idx C r) hj
    change ivP C r j - ivP C r (k + 3) = _ at hsum
    rw [hu, hq, ← hsum]; dsimp [γ]; abel
  rw [hdiff, dot2_sub_left, dot2_add_left, ht]
  have hsum : 0 ≤ dot2 (∑ n ∈ Finset.Ico (k + 3) j, uVec (θ n))
      (uVec (θ (j + 1) + Real.pi / 3)) := by
    rw [dot2_sum_left]
    refine Finset.sum_nonneg fun n hn => ?_
    obtain ⟨hn1, hn2⟩ := Finset.mem_Ico.mp hn
    have hb := interval_walkAngle_span C r hT (k₁ := n) (k₂ := j + 1) (by omega) hjD
    rw [dot2_uVec_eq_cos]
    exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by dsimp [θ]; linarith) (by dsimp [θ]; linarith)
  have hc1 : dot2 (uVec γ) (uVec (θ (j + 1) + Real.pi / 3)) ≤ 1 / 2 := by
    rw [dot2_uVec_eq_cos, ← Real.cos_pi_div_three]
    have h1 := interval_walkAngle_span C r hT (k₁ := k + 3) (k₂ := j + 1) (by omega) hjD
    have h2 := interval_walkAngle_span C r hT (k₁ := k + 2) (k₂ := j + 1) (by omega) hjD
    apply Real.cos_le_cos_of_nonneg_of_le_pi (by linarith)
    · dsimp [θ, γ]; linarith
    · dsimp [θ, γ]; linarith
  have hc2 : 1 / 2 ≤ dot2 (uVec (θ j + Real.pi / 3))
      (uVec (θ (j + 1) + Real.pi / 3)) := by
    rw [dot2_uVec_eq_cos,
      show θ j + Real.pi / 3 - (θ (j + 1) + Real.pi / 3) = θ j - θ (j + 1) by ring,
      ← Real.cos_pi_div_three]
    have h1 := interval_walkAngle_span C r hT (k₁ := j) (k₂ := j + 1) (by omega) hjD
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by dsimp [θ]; linarith) (by linarith) hang
  have hn : dot2 (-(∑ n ∈ Finset.Ico (k + 3) j, uVec (θ n)))
      (uVec (θ (j + 1) + Real.pi / 3)) =
      -dot2 (∑ n ∈ Finset.Ico (k + 3) j, uVec (θ n)) (uVec (θ (j + 1) + Real.pi / 3)) := by
    simp [dot2]; ring
  linarith


/-- A right hexagon flank cannot also be a merged apex with the next clean column. -/
theorem m5i_right_flank_not_adj_next {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {k : ℕ} {u5 rR : Plane} {adj_L adj_R : Bool}
    (hT : intTEff C r ≤ 5 * Real.pi / 6)
    (hs : M5iCornerShape C r k u5 adj_L adj_R)
    (hrR : rR ∈ v10Upper C r (k + 3)) (hru : dist u5 rR = 1) :
    dist (ivQ C r (k + 4)) rR ≠ 1 := by
  classical
  intro hd
  have hD := hs.hkD
  have hr := hrR
  rw [v10Upper_eq (by omega)] at hr
  obtain ⟨hnb, hn⟩ := Finset.mem_sdiff.mp hr
  obtain ⟨hrX, hqr⟩ := Finset.mem_filter.mp hnb
  have hrp : rR ≠ ivP C r (k + 4) := by
    intro he; apply hn; simp [he]
  have heq := shared_upper_eq_mergedApex C r hT (j := k + 3) (by omega) hqr
    (by simpa only [Nat.add_assoc] using hd) (by simpa only [Nat.add_assoc] using hrp)
  have hclean : CleanAt C r (k + 3) :=
    ⟨hs.hdeg _ (by omega) (by omega) (by omega),
      hs.htri _ (by omega), hs.htri _ (by omega)⟩
  have hmem : mergedApex C r (k + 3) ∈ M.X := heq ▸ hrX
  have hne : mergedApex C r (k + 3) ≠ ivP C r (k + 3 + 1) := by
    rw [← heq]; simpa only [Nat.add_assoc] using hrp
  have hang := (cleanAt_conc_le_600_of_merged hclean hmem hne).2
  rw [← pi_div_three_eq_ddeg, intConc_eq_walkAngle_sub] at hang
  have hfar := m5i_u5_merged_right_sep_inclusive hT hs (j := k + 3) (by omega) (by omega) hang
  exact (ne_of_gt hfar) (heq ▸ hru)

/-- Exact A5 entry from M1: the degree-five bound pays the single external neighbor in the transition itself. -/
theorem a5_from_m1_entry_exact {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C))
    (htri : isTriEdge M.X C (deg3Idx C r))
    {F : M1OutFrontier M} {P : List DP14}
    (hcov : M1OutCov C F (deg3Idx C r)) (hP : SoundPoolM1Out F P)
    (hp1_not_proc : C.poly.v (C.poly.next (deg3Idx C r)) ∉ F.proc)
    (hp1_not_ch : C.poly.v (C.poly.next (deg3Idx C r)) ∉ F.charged)
    (hp1_ne_qL : ∀ q, F.qLeft = some q → q ≠ C.poly.v (C.poly.next (deg3Idx C r)))
    (hp1_only_pB : ∀ x ∈ F.proc, dist x (C.poly.v (C.poly.next (deg3Idx C r))) = 1 → x = F.pCur)
    (hT : intTEff C r ≤ 5 * Real.pi / 6)
    (hD : 2 ≤ intLen C r)
    (hdeg1 : (unitNbs M.X (ivP C r 1)).card ≤ 5)
    (htri1 : isTriEdge M.X C (intVert C r 1))
    (hp2_free : ivP C r 2 ∉ insOpt F.qLeft F.charged)
    (hq1_free : ivQ C r 1 ∉ insOpt F.qLeft F.charged)
    (hqB_not_proc : qInt (C.poly.v (deg3Idx C r)) (C.poly.v (C.poly.next (deg3Idx C r))) ∉ F.proc)
    (hqB_not_ch : qInt (C.poly.v (deg3Idx C r)) (C.poly.v (C.poly.next (deg3Idx C r))) ∉ F.charged)
    (hqB_ne_qL : ∀ q, F.qLeft = some q → q ≠ qInt (C.poly.v (deg3Idx C r)) (C.poly.v (C.poly.next (deg3Idx C r))))
    (hqB_only : ∀ x ∈ F.proc,
      dist x (qInt (C.poly.v (deg3Idx C r)) (C.poly.v (C.poly.next (deg3Idx C r)))) = 1 →
      x = F.pCur ∨ F.qLeft = some x) :
    ∃ F' : Frontier M,
      F'.proc = insert (C.poly.v (C.poly.next (deg3Idx C r))) F.proc ∧
      F'.pCur = C.poly.v (C.poly.next (deg3Idx C r)) ∧
      F'.qCur = some (qInt (C.poly.v (deg3Idx C r)) (C.poly.v (C.poly.next (deg3Idx C r)))) ∧
      F'.sCur = none ∧
      F'.charged = insert F.pCur (insOpt F.qLeft F.charged) ∧ F'.preSet = ∅ ∧
      FrontierCov C F' (C.poly.next (deg3Idx C r)) ∧
      SoundPool13 F' (poolStepA5FromM1 P) := by
  classical
  have hnext : intVert C r 1 = C.poly.next (deg3Idx C r) := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, ← intVert_next, intVert_zero]
  have hp1_ext : (unitNbs M.X (C.poly.v (C.poly.next (deg3Idx C r))) ∩
      insOpt F.qLeft F.charged).card ≤ 1 := by
    have htri0 : isTriEdge M.X C (intVert C r 0) := by simpa only [intVert_zero] using htri
    have hext := endpoint_defect_external_le_one C r hT (j := 0) hD htri0 (Or.inr ⟨htri1, hdeg1⟩)
    have hp0_free : ivP C r 0 ∉ insOpt F.qLeft F.charged := by
      rw [ivP, intVert_zero, ← hcov.hpCur]
      exact notMem_insOpt F.hp_not_ch (fun q hq => (F.hq_sub q hq).2.2)
    have hq0_free : ivQ C r 0 ∉ insOpt F.qLeft F.charged := by
      simpa only [ivQ, Nat.zero_add, hnext, intVert_zero] using
        (notMem_insOpt hqB_not_ch hqB_ne_qL)
    calc
      _ ≤ (unitNbs M.X (ivP C r 1) \ {ivP C r 0, ivP C r 2, ivQ C r 0, ivQ C r 1}).card := by
        apply Finset.card_le_card
        intro v hv
        obtain ⟨hnb, hc⟩ := Finset.mem_inter.mp hv
        refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
        · simpa only [ivP, hnext] using hnb
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl | rfl | rfl | rfl)
          · exact hp0_free hc
          · exact hp2_free hc
          · exact hq0_free hc
          · exact hq1_free hc
      _ ≤ 1 := hext
  let i := deg3Idx C r
  let p1 := C.poly.v (C.poly.next i)
  let qB := qInt (C.poly.v i) p1
  have htri_out := deg3_unitNbs_of_tri_out C i (deg3Idx_deg C r) htri
  have hqB_ne_p1 : qB ≠ p1 := htri_out.2.2.1
  have hnbs_pB : unitNbs M.X F.pCur = {C.poly.v (C.poly.prev i), p1, qB} := by
    rw [hcov.hpCur]; exact htri_out.2.2.2.2
  let F' : Frontier M :=
    { proc := insert p1 F.proc
      hproc_sub := Finset.insert_subset (C.mem_X _) F.hproc_sub
      charged := insert F.pCur (insOpt F.qLeft F.charged)
      hcharged_sub := Finset.insert_subset (F.hproc_sub F.hp_mem)
        (insOpt_subset F.hcharged_sub (fun q hq => (F.hq_sub q hq).1))
      pCur := p1
      hp_mem := Finset.mem_insert_self p1 F.proc
      hp_not_ch := by
        rw [Finset.mem_insert]; push Not
        exact ⟨fun h => hp1_not_proc (by change p1 ∈ F.proc; rw [h]; exact F.hp_mem), notMem_insOpt hp1_not_ch hp1_ne_qL⟩
      qCur := some qB
      sCur := none
      hq_sub := fun q hq => by
        cases hq
        refine ⟨htri, by rw [Finset.mem_insert]; push Not; exact ⟨hqB_ne_p1, hqB_not_proc⟩, ?_⟩
        rw [Finset.mem_insert]; push Not
        exact ⟨fun h => hqB_not_proc (by change qB ∈ F.proc; rw [h]; exact F.hp_mem), notMem_insOpt hqB_not_ch hqB_ne_qL⟩
      hs_sub := fun _ h => by cases h
      hqs_ne := fun _ _ _ h => by cases h }
  refine ⟨F', rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, ?_, ?_, Finset.empty_subset _, ?_⟩, ?_⟩
  · rw [C.poly.prev_next, ← hcov.hpCur]; exact Finset.mem_insert_self _ _
  · intro q hq; cases hq; rw [C.poly.prev_next]; exact ⟨htri, rfl⟩
  · intro x hx hne v hv
    refine Finset.mem_union_left _ ?_
    have hx_old : x ∈ F.proc := (Finset.mem_insert.mp hx).resolve_left hne
    by_cases hxp : x = F.pCur
    · subst hxp
      rw [hnbs_pB] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (mem_insOpt_iff.mpr (Or.inr hcov.hpPrev_ch)))
      · exact Finset.mem_union_right _ ((cut_mem_deferred F' _).mpr (Or.inl rfl))
      · exact Finset.mem_union_right _ ((cut_mem_deferred F' _).mpr (Or.inr (Or.inl rfl)))
    · rcases Finset.mem_union.mp (hcov.hcov_inner x hx_old hxp hv) with hL | hR
      · exact Finset.mem_union_left _ hL
      · rw [hnbs_pB] at hR; simp only [Finset.mem_insert, Finset.mem_singleton] at hR
        rcases hR with rfl | rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (mem_insOpt_iff.mpr (Or.inr hcov.hpPrev_ch)))
        · exact Finset.mem_union_right _ ((cut_mem_deferred F' _).mpr (Or.inl rfl))
        · exact Finset.mem_union_right _ ((cut_mem_deferred F' _).mpr (Or.inr (Or.inl rfl)))
  · exact SoundPool13.paretoMap_from14
      (fun d hd => SoundDP13.stepA5FromM1 p1 qB (C.mem_X _) hp1_not_proc hp1_not_ch hp1_ne_qL
        hp1_only_pB hp1_ext htri hqB_not_proc hqB_ne_p1 hqB_not_ch hqB_ne_qL hqB_only hd ∅ (fun _ h => by cases h)) hP

/-- Window geometry discharges every freshness and separation condition of the exact A5/M1 entry. -/
theorem a5_from_m1_window_entry_exact {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = true)
    (hD : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card ≤ 5)
    (htri1 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) 1))
    {Fm : M1OutFrontier M} {P : List DP14} {em_in : Nat}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.m1 Fm)) :
    ∃ F1 : Frontier M,
      F1.proc = insert (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (1))) Fm.proc ∧ F1.pCur = (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (1))) ∧ F1.qCur = some (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (0))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (1)))) ∧
      F1.sCur = none ∧
      F1.charged = insert Fm.pCur (insOpt Fm.qLeft Fm.charged) ∧
      F1.preSet = ∅ ∧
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
  have hm := hinv.hinv.hm1 Fm rfl
  have hdeep_free : ∀ {y : Plane}, y ∈ M.X →
      RightEndpoint C i₀ (off b) (off (b + 1)) (blocks[b]'hb_lt) .deep y →
      y ∉ insOpt Fm.qLeft Fm.charged := by
    intro y hyX hyR hy
    rcases mem_insOpt_iff.mp hy with hq | hc
    · obtain ⟨hb2, hbl2, hxL⟩ := hm.2.2.2.2.1 y hq
      exact (mx_qLeft_sep_right hg hcf ht.le hm.1 hm.2.1 hm.2.2.1 hb2 hbl2 hxL
        hb_lt le_rfl (by intro h; cases h) hyR).2.2 rfl
    · exact (winInv_deep_dist_gt_one hg hcf ht hnm1 hcov hinv.hinv hnot_m1In hyX hyR).1 hc
  have hp2_free : ivP C r 2 ∉ insOpt Fm.qLeft Fm.charged :=
    hdeep_free (C.mem_X _) (interval_p_rightDeep hg ht hnm1 (j := 2) le_rfl (by omega))
  have hq1_free : ivQ C r 1 ∉ insOpt Fm.qLeft Fm.charged :=
    hdeep_free (ivQ_mem_X C r htri1)
      (interval_q_rightDeep hg ht hnm1 (j := 1) le_rfl (by omega) htri1)
  obtain ⟨F1, h1p, h1pc, h1q, h1s, h1ch, h1pre, hFcov1, hP1⟩ :=
    a5_from_m1_entry_exact C r htri hcov.1 hP
      hpN_fr.1
      (Finset.disjoint_right.mp hch_d hpN_fut)
      (fun q hq => (hpN_fr.2.1 Fm rfl q hq).1)
      (fun x hx hd => by rw [hcov.1.hpCur]; exact hpN_fr.2.2 x hx hd)
      (hg.hT_bound t ht hnm1) (by dsimp [r]; omega) hdeg1 htri1 hp2_free hq1_free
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
    h1ch, h1pre, by rw [← hnx]; exact hFcov1, ?_, hP1⟩
  rw [h1p']
  exact ownedBefore_succ_insert ht (interval_p_leftDeep hg ht hnm1 (j := 1) (by omega)) hown0

/-- Complement charging before the A5 transition preserves its exact pool and leaves no prepaid set. -/
theorem a5_from_m1_entry_compl {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C))
    (htri : isTriEdge M.X C (deg3Idx C r))
    {F : M1OutFrontier M} {P : List DP14}
    (hcov : M1OutCov C F (deg3Idx C r)) (hP : SoundPoolM1Out F P)
    (hp1_not_proc : C.poly.v (C.poly.next (deg3Idx C r)) ∉ F.proc)
    (hp1_not_ch : C.poly.v (C.poly.next (deg3Idx C r)) ∉ F.charged)
    (hp1_ne_qL : ∀ q, F.qLeft = some q → q ≠ C.poly.v (C.poly.next (deg3Idx C r)))
    (hp1_only_pB : ∀ x ∈ F.proc, dist x (C.poly.v (C.poly.next (deg3Idx C r))) = 1 → x = F.pCur)
    (hT : intTEff C r ≤ 5 * Real.pi / 6)
    (hD : 2 ≤ intLen C r)
    (hdeg1 : (unitNbs M.X (ivP C r 1)).card ≤ 5)
    (htri1 : isTriEdge M.X C (intVert C r 1))
    (hp2_free : ivP C r 2 ∉ insOpt F.qLeft F.charged)
    (hq1_free : ivQ C r 1 ∉ insOpt F.qLeft F.charged)
    (hqB_not_proc : qInt (C.poly.v (deg3Idx C r)) (C.poly.v (C.poly.next (deg3Idx C r))) ∉ F.proc)
    (hqB_not_ch : qInt (C.poly.v (deg3Idx C r)) (C.poly.v (C.poly.next (deg3Idx C r))) ∉ F.charged)
    (hqB_ne_qL : ∀ q, F.qLeft = some q → q ≠ qInt (C.poly.v (deg3Idx C r)) (C.poly.v (C.poly.next (deg3Idx C r))))
    (hqB_only : ∀ x ∈ F.proc,
      dist x (qInt (C.poly.v (deg3Idx C r)) (C.poly.v (C.poly.next (deg3Idx C r)))) = 1 →
      x = F.pCur ∨ F.qLeft = some x)
    (W : Finset Plane)
    (hp1W : ivP C r 1 ∈ W) (hp2W : ivP C r 2 ∈ W)
    (hq0W : ivQ C r 0 ∈ W) (hq1W : ivQ C r 1 ∈ W) :
    ∃ G : Frontier M,
      G.proc = insert (ivP C r 1) F.proc ∧ G.pCur = ivP C r 1 ∧
      G.qCur = some (ivQ C r 0) ∧ G.sCur = none ∧ G.preSet = ∅ ∧
      FrontierCov C G (intVert C r 1) ∧
      (∀ v ∈ M.X, v ∉ W → v ∉ G.proc → v ∈ G.charged ∪ G.deferred) ∧
      (∀ v ∈ W, v ∈ G.charged → v = F.pCur ∨ F.qLeft = some v ∨ v ∈ F.charged) ∧
      SoundPool13 G (poolStepA5FromM1 P) := by
  classical
  have hn : intVert C r 1 = C.poly.next (deg3Idx C r) := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, ← intVert_next, intVert_zero]
  have hp1W' : C.poly.v (C.poly.next (deg3Idx C r)) ∈ W := by
    simpa only [ivP, hn] using hp1W
  have hq0W' : qInt (C.poly.v (deg3Idx C r)) (C.poly.v (C.poly.next (deg3Idx C r))) ∈ W := by
    simpa only [ivQ, Nat.zero_add, hn, intVert_zero] using hq0W
  obtain ⟨Fw, hwp, hwc, hwpc, hwq, _, hwcov, hwP, hwcompl⟩ := outer_complChargeM1Out C hcov hP W
  have hw_notch : ∀ v ∈ W, v ∉ F.charged → v ∉ Fw.charged := by
    intro v hv hn hc
    rw [hwc] at hc
    rcases Finset.mem_union.mp hc with hc | hc
    · exact hn hc
    · exact (Finset.mem_sdiff.mp hc).2 (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ hv)))
  have hw_opt : ∀ v ∈ W, v ∉ insOpt F.qLeft F.charged → v ∉ insOpt Fw.qLeft Fw.charged := by
    intro v hv hn hc
    rcases mem_insOpt_iff.mp hc with hq | hc
    · rw [hwq] at hq
      exact hn (mem_insOpt_iff.mpr (Or.inl hq))
    · exact hw_notch v hv (fun hh => hn (mem_insOpt_iff.mpr (Or.inr hh))) hc
  obtain ⟨G, hgp, hgpc, hgq, hgs, hgc, hgpre, hgcov, hgP⟩ :=
    a5_from_m1_entry_exact C r htri hwcov hwP
      (by rwa [hwp]) (hw_notch _ hp1W' hp1_not_ch)
      (fun q hq => hp1_ne_qL q (by rwa [hwq] at hq))
      (fun x hx hd => by rw [hwpc]; exact hp1_only_pB x (by rwa [hwp] at hx) hd)
      hT hD hdeg1 htri1 (hw_opt _ hp2W hp2_free) (hw_opt _ hq1W hq1_free)
      (by rwa [hwp]) (hw_notch _ hq0W' hqB_not_ch)
      (fun q hq => hqB_ne_qL q (by rwa [hwq] at hq))
      (fun x hx hd => by rw [hwpc, hwq]; exact hqB_only x (by rwa [hwp] at hx) hd)
  refine ⟨G, ?_, ?_, ?_, hgs, hgpre, ?_, ?_, ?_, hgP⟩
  · simpa only [ivP, hn, hwp] using hgp
  · simpa only [ivP, hn] using hgpc
  · simpa only [ivQ, Nat.zero_add, hn, intVert_zero] using hgq
  · rwa [hn]
  · intro v hvX hvW hvP
    have hvP0 : v ∉ Fw.proc := fun hh => hvP (by rw [hgp]; exact Finset.mem_insert_of_mem hh)
    rcases Finset.mem_union.mp (hwcompl v hvX hvW hvP0) with hk | hnb
    · exact Finset.mem_union_left _ (by rwa [hgc])
    · have hnb0 := (deg3_unitNbs_of_tri_out C (deg3Idx C r) (deg3Idx_deg C r) htri).2.2.2.2
      rw [hwcov.hpCur, hnb0] at hnb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
      rcases hnb with rfl | rfl | rfl
      · apply Finset.mem_union_left
        rw [hgc]
        exact Finset.mem_insert_of_mem (mem_insOpt_iff.mpr (Or.inr hwcov.hpPrev_ch))
      · exact False.elim (hvW hp1W')
      · exact False.elim (hvW hq0W')
  · intro v hv hc
    rw [hgc, hwpc, hwq, hwc] at hc
    rcases Finset.mem_insert.mp hc with he | hc
    · exact Or.inl he
    rcases mem_insOpt_iff.mp hc with hq | hc
    · exact Or.inr (Or.inl hq)
    rcases Finset.mem_union.mp hc with hc | hc
    · exact Or.inr (Or.inr hc)
    · exact False.elim ((Finset.mem_sdiff.mp hc).2 (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ hv))))

/-- The apex budget is independent of the interval entry index. -/
theorem shifted_col_apex_charged_le_three {M : MinimalCounterexample19_72}
    (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    {j : ℕ} (hT : intTEff C r ≤ 5 * Real.pi / 6) (hD : j + 2 ≤ intLen C r)
    (hdeg1 : (unitNbs M.X (ivP C r (j + 1))).card = 4)
    (ht0 : isTriEdge M.X C (intVert C r j))
    (ht1 : isTriEdge M.X C (intVert C r (j + 1)))
    {A : Finset Plane} (hp1 : ivP C r (j + 1) ∉ A) (hp2 : ivP C r (j + 2) ∉ A)
    (hq0 : ivQ C r j ∉ A) : (unitNbs M.X (ivQ C r (j + 1)) ∩ A).card ≤ 3 := by
  classical
  have hf := deg4_tri_tri_unitNbs C (intVert C r (j + 1)) hdeg1
    (by rw [prev_intVert_succ]; exact ht0) ht1
  rw [prev_intVert_succ, next_intVert] at hf
  have hnb : unitNbs M.X (ivP C r (j + 1)) = {ivP C r j, ivP C r (j + 2), ivQ C r j, ivQ C r (j + 1)} :=
    hf.2.2.2.2.2.2.2
  have hed : dist (ivP C r (j + 1)) (ivP C r (j + 2)) = 1 := by
    have h := C.edge_dist_one (intVert C r (j + 1)); rwa [intVert_next] at h
  have hpd := qInt_dists hed
  have hp12 : ivP C r (j + 1) ≠ ivP C r (j + 2) := ne_of_apply_ne (dist (ivP C r (j + 1))) (by rw [hed, dist_self]; norm_num)
  have hn1 : ivP C r (j + 1) ∈ unitNbs M.X (ivQ C r (j + 1)) :=
    Finset.mem_filter.mpr ⟨C.mem_X _, by rw [dist_comm]; exact hpd.1⟩
  have hn2 : ivP C r (j + 2) ∈ unitNbs M.X (ivQ C r (j + 1)) :=
    Finset.mem_filter.mpr ⟨C.mem_X _, by rw [dist_comm]; exact hpd.2⟩
  have h6 := M.deg_le_six (ivQ_mem_X C r ht1)
  let B := unitNbs M.X (ivQ C r (j + 1)) ∩ A
  have hB : B ⊆ unitNbs M.X (ivQ C r (j + 1)) := Finset.inter_subset_left
  have hp1B : ivP C r (j + 1) ∉ B := fun h => hp1 (Finset.mem_inter.mp h).2
  have hp2B : ivP C r (j + 2) ∉ B := fun h => hp2 (Finset.mem_inter.mp h).2
  have hc := Finset.card_le_card (Finset.insert_subset hn1 (Finset.insert_subset hn2 hB))
  rw [Finset.card_insert_of_notMem (by simp [hp12, hp1B]), Finset.card_insert_of_notMem hp2B] at hc
  by_cases hd6 : (unitNbs M.X (ivQ C r (j + 1))).card = 6
  · have hsub : unitNbs M.X (ivP C r (j + 1)) ⊆ {ivQ C r (j + 1), ivP C r j, ivQ C r j, ivP C r (j + 2)} := by
      rw [hnb]; intro x hx; simpa only [Finset.mem_insert, Finset.mem_singleton, or_comm, or_left_comm, or_assoc] using hx
    have hneq : dist (ivQ C r (j + 1)) (ivP C r j) ≠ 1 := by
      rw [dist_comm]; exact (interval_p_q_dist_gt_one_right C r hT (by omega : j + 1 ≤ j + 1) (by omega)).2.1
    have hdq := GeomPentagon.apex_deg6_forces_adj_q M.hX hn1 hsub hneq hd6
    have hnq : ivQ C r j ∈ unitNbs M.X (ivQ C r (j + 1)) := Finset.mem_filter.mpr ⟨ivQ_mem_X C r ht0, hdq⟩
    have hqB : ivQ C r j ∉ B := fun h => hq0 (Finset.mem_inter.mp h).2
    have hc3 := Finset.card_le_card (Finset.insert_subset hnq (Finset.insert_subset hn1 (Finset.insert_subset hn2 hB)))
    rw [Finset.card_insert_of_notMem (by simp [show ivQ C r j ≠ ivP C r (j + 1) from hf.2.2.1,
      show ivQ C r j ≠ ivP C r (j + 2) from hf.2.2.2.1, hqB]),
      Finset.card_insert_of_notMem (by simp [hp12, hp1B]), Finset.card_insert_of_notMem hp2B] at hc3
    change B.card ≤ 3
    omega
  · change B.card ≤ 3
    omega


/-- Clean-strip entry after an endpoint defect, with an arbitrary charged reserved flank. -/
theorem endpoint_clean_init {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) {j : ℕ}
    (hT : intTEff C r ≤ 5 * Real.pi / 6) (hD : j + 3 ≤ intLen C r)
    {F : Frontier M} {P : List DP13} {W : Finset Plane}
    (hcov : FrontierCov C F (intVert C r (j + 1))) (hP : SoundPool13 F P)
    (hpre : F.preSet = ∅) (hsc : F.sCur = none)
    (hcompl : ∀ v ∈ M.X, v ∉ W → v ∉ F.proc → v ∈ F.charged ∪ F.deferred)
    (hdeg : (unitNbs M.X (ivP C r (j + 2))).card = 4)
    (htri0 : isTriEdge M.X C (intVert C r (j + 1)))
    (htri1 : isTriEdge M.X C (intVert C r (j + 2)))
    (hp : ivP C r (j + 2) ∉ F.proc ∧ ivP C r (j + 2) ∉ F.charged)
    (hpn : ivP C r (j + 3) ∉ F.charged)
    (hqn : ivQ C r (j + 1) ∉ F.proc ∧ ivQ C r (j + 1) ∉ F.charged)
    (hq : ivQ C r (j + 2) ∉ F.proc ∧ ivQ C r (j + 2) ∉ F.charged)
    (hcover : unitNbs M.X F.pCur ⊆ insert (ivP C r (j + 2))
      (insert (ivQ C r (j + 1)) (insOpt F.qCur F.charged)))
    (r1 : Option Plane) (hr : ∀ v, r1 = some v → v ∈ F.charged ∧ v ∉ F.proc) :
    ∃ (qe : ℕ) (S : RunInitStep F F.qCur.isSome false r1.isSome qe),
      qe ≤ 3 ∧ S.p1 = ivP C r (j + 2) ∧ S.q1 = ivQ C r (j + 2) ∧
      S.qNew = ivQ C r (j + 1) ∧ S.r1 = r1 ∧
      RunFrontierCov C S.nextFrontier (intVert C r (j + 2)) ∧
      RunCompl S.nextFrontier W ∧
      SoundPool10 S.nextFrontier (poolInitRunFromFrontier F.qCur.isSome false r1.isSome qe P) := by
  classical
  have hpc : F.pCur = ivP C r (j + 1) := hcov.hpCur
  have hf := deg4_tri_tri_unitNbs C (intVert C r (j + 1 + 1)) hdeg
    (by rw [prev_intVert_succ]; exact htri0) htri1
  rw [prev_intVert_succ, next_intVert] at hf
  have hnb : unitNbs M.X (ivP C r (j + 2)) =
      {ivP C r (j + 1), ivP C r (j + 3), ivQ C r (j + 1), ivQ C r (j + 2)} := hf.2.2.2.2.2.2.2
  have hqo : ∀ q, F.qCur = some q → q = ivQ C r j := by
    intro q hq
    have he := (hcov.hq_tri q hq).2
    rw [prev_intVert_succ] at he
    exact he
  have hqop : dist (ivP C r (j + 2)) (ivQ C r j) ≠ 1 := by
    rw [dist_comm]
    exact (interval_p_q_dist_gt_one_left C r hT (j₁ := j) (j₂ := j + 2) (by omega) (by omega)).2.1
  have hqoq : dist (ivQ C r (j + 2)) (ivQ C r j) ≠ 1 := by
    rw [dist_comm]
    exact (interval_q_q_dist_gt_one C r hT (j₁ := j) (j₂ := j + 2) (by omega) (by omega)).2.1
  have hqop_ne : ivQ C r j ≠ ivP C r (j + 2) :=
    (interval_p_q_dist_gt_one_left C r hT (j₁ := j) (j₂ := j + 2) (by omega) (by omega)).2.2
  have hqoq_ne : ivQ C r j ≠ ivQ C r (j + 2) :=
    (interval_q_q_dist_gt_one C r hT (j₁ := j) (j₂ := j + 2) (by omega) (by omega)).2.2
  have hqon_ne : ivQ C r j ≠ ivQ C r (j + 1) :=
    (ivQ_succ_dist_ge_one C r hT (j := j) (by omega)).2
  have hnew_sep : ∀ x ∈ F.proc, x ≠ F.pCur → ∀ y ∈ M.X,
      y ∉ F.charged → y ≠ F.pCur → F.qCur ≠ some y → dist x y ≠ 1 := by
    intro x hx hxp y hy hyc hyp hyq hd
    have hh := hcov.hcov_inner x hx hxp (Finset.mem_filter.mpr ⟨hy, hd⟩)
    rcases Finset.mem_union.mp hh with hh | hh
    · rcases Finset.mem_union.mp hh with hc | hd
      · exact hyc hc
      · rcases (cut_mem_deferred F y).mp hd with he | he | he
        · exact hyp he
        · exact hyq he
        · rw [hsc] at he; cases he
    · rw [hpre] at hh; cases hh
  have hp_only : ∀ x ∈ F.proc, dist x (ivP C r (j + 2)) = 1 → x = F.pCur := by
    intro x hx hd
    by_contra hxp
    exact hnew_sep x hx hxp _ (C.mem_X _) hp.2
      (fun he => hp.1 (by change ivP C r (j + 2) = F.pCur at he; rw [he]; exact F.hp_mem))
      (fun he => hqop_ne (hqo _ he).symm) hd
  have hq_no : ∀ x ∈ F.proc, dist x (ivQ C r (j + 2)) ≠ 1 := by
    intro x hx
    by_cases he : x = F.pCur
    · rw [he, hpc]
      exact (interval_p_q_dist_gt_one_right C r hT (j₁ := j + 1) (j₂ := j + 2) (by omega) (by omega)).2.1
    · exact hnew_sep x hx he _ (ivQ_mem_X C r htri1) hq.2
        (fun hh => hq.1 (hh ▸ F.hp_mem)) (fun hh => hqoq_ne (hqo _ hh).symm)
  have hqn_only : ∀ x ∈ F.proc, dist x (ivQ C r (j + 1)) = 1 → x = F.pCur := by
    intro x hx hd
    by_contra hxp
    exact hnew_sep x hx hxp _ (ivQ_mem_X C r htri0) hqn.2
      (fun he => hqn.1 (he ▸ F.hp_mem)) (fun he => hqon_ne (hqo _ he).symm) hd
  have hp_ch : ∀ v ∈ F.charged, dist (ivP C r (j + 2)) v ≠ 1 := by
    intro v hv hd
    have hn : v ∈ unitNbs M.X (ivP C r (j + 2)) := Finset.mem_filter.mpr ⟨F.hcharged_sub hv, hd⟩
    rw [hnb] at hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl
    · exact F.hp_not_ch (hpc ▸ hv)
    · exact hpn hv
    · exact hqn.2 hv
    · exact hq.2 hv
  let qe := (unitNbs M.X (ivQ C r (j + 2)) ∩ (F.charged \ insOpt r1 ∅)).card
  let S : RunInitStep F F.qCur.isSome false r1.isSome qe :=
    { p1 := ivP C r (j + 2)
      q1 := ivQ C r (j + 2)
      qNew := ivQ C r (j + 1)
      r1 := r1
      hprevq := rfl
      hmerge_eq := fun h => by cases h
      hr1_eq := rfl
      hr1_merge_s := fun _ _ h => by rw [hsc] at h; cases h
      hp1_X := C.mem_X _
      hq1_X := ivQ_mem_X C r htri1
      hqNew_X := ivQ_mem_X C r htri0
      hp1_fresh := ⟨hp.1, hp.2, hf.2.2.1.symm,
        fun q h => by rw [hqo q h]; exact hqop_ne,
        fun _ h => by rw [hsc] at h; cases h⟩
      hq1_fresh := ⟨hq.1, hq.2, hf.2.2.2.2.2.1, hf.1.symm,
        fun q h => by rw [hqo q h]; exact hqoq_ne,
        fun _ h => by rw [hsc] at h; cases h⟩
      hp1_only_p := hp_only
      hq1_no_proc := hq_no
      hp1_ext := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro v hv
        exact hp_ch v (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).2).1
          (Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).2
      hq1_ext := le_refl _
      hqOld_not_p1q1 := fun _ q h => by rw [hqo q h]; exact ⟨hqop, hqoq⟩
      hsCur_not_p1q1 := fun _ _ h => by rw [hsc] at h; cases h
      hqNew_nbs := fun _ => hqn_only
      hr1_spec := by
        intro v hv
        obtain ⟨hvc, hvp⟩ := hr v hv
        refine ⟨F.hcharged_sub hvc, ?_, ?_⟩
        · simp only [Finset.mem_insert]
          rintro (rfl | rfl | hh)
          · exact hp.2 hvc
          · exact hq.2 hvc
          · exact hvp hh
        · intro x hx hd
          rcases Finset.mem_insert.mp hx with he | hx
          · exact False.elim (hp_ch v hvc (he ▸ hd))
          · rcases Finset.mem_insert.mp hx with he | hx
            · exact Or.inl he
            · exact Or.inr ⟨hx, Or.inr hvc⟩ }
  have hlift : ∀ v ∈ initStep1Charged F S.qNew false r1.isSome,
      v ∈ S.nextFrontier.charged ∪ runDeferred S.nextFrontier := by
    intro v hv
    by_cases hh : r1 = some v
    · exact Finset.mem_union_right _ ((mem_runDeferred_iff S.nextFrontier v).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hh))))))
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv, by simpa [mem_insOpt_iff] using hh⟩)
  have hpc_cov : unitNbs M.X F.pCur ⊆ S.nextFrontier.charged ∪ runDeferred S.nextFrontier := by
    intro v hv
    rcases Finset.mem_insert.mp (hcover hv) with he | hv
    · rw [he]
      exact Finset.mem_union_right _ ((mem_runDeferred_iff S.nextFrontier _).mpr (Or.inl rfl))
    · apply hlift
      rcases Finset.mem_insert.mp hv with he | hv
      · rw [he]; exact Finset.mem_insert_self _ _
      · have he : initStep1Charged F S.qNew false r1.isSome =
            insert S.qNew (insert F.pCur (insOpt F.qCur F.charged)) := by
          simp [initStep1Charged, hsc, insOpt]
        rw [he]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv)
  obtain ⟨hc, hpool⟩ := outer_initRunFromFrontier_cov C hcov hP S
    (by rw [intVert_next]) (fun h => by cases h) hpc_cov
  refine ⟨qe, S, ?_, rfl, rfl, rfl, rfl, ?_, runCompl_init S hcompl, hpool⟩
  · exact shifted_col_apex_charged_le_three C r (j := j + 1) hT (by omega) hdeg htri0 htri1
      (fun h => hp.2 (Finset.mem_sdiff.mp h).1)
      (fun h => hpn (Finset.mem_sdiff.mp h).1)
      (fun h => hqn.2 (Finset.mem_sdiff.mp h).1)
  · simpa only [intVert_next, Nat.add_assoc] using hc

/-- Exact A5/M1 window entry with complement coverage ready for a shifted clean strip. -/
theorem a5_from_m1_window_compl {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = true)
    (hD : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card ≤ 5)
    (htri1 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) 1))
    {Fm : M1OutFrontier M} {P : List DP14} {em_in : Nat}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.m1 Fm))
    (W : Finset Plane)
    (hp1W : ivP C (cycShift (numIntervals_pos C) r0 t) 1 ∈ W)
    (hp2W : ivP C (cycShift (numIntervals_pos C) r0 t) 2 ∈ W)
    (hq0W : ivQ C (cycShift (numIntervals_pos C) r0 t) 0 ∈ W)
    (hq1W : ivQ C (cycShift (numIntervals_pos C) r0 t) 1 ∈ W) :
    ∃ F1 : Frontier M,
      F1.proc = insert (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (1))) Fm.proc ∧ F1.pCur = (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (1))) ∧ F1.qCur = some (qInt (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (0))) (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (1)))) ∧
      F1.sCur = none ∧
      F1.preSet = ∅ ∧
      FrontierCov C F1 (intVert C (cycShift (numIntervals_pos C) r0 t) (1)) ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F1.proc ∧
      (∀ v ∈ M.X, v ∉ W → v ∉ F1.proc → v ∈ F1.charged ∪ F1.deferred) ∧
      (∀ v ∈ W, v ∈ F1.charged → v = Fm.pCur ∨ Fm.qLeft = some v ∨ v ∈ Fm.charged) ∧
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
  have hm := hinv.hinv.hm1 Fm rfl
  have hdeep_free : ∀ {y : Plane}, y ∈ M.X →
      RightEndpoint C i₀ (off b) (off (b + 1)) (blocks[b]'hb_lt) .deep y →
      y ∉ insOpt Fm.qLeft Fm.charged := by
    intro y hyX hyR hy
    rcases mem_insOpt_iff.mp hy with hq | hc
    · obtain ⟨hb2, hbl2, hxL⟩ := hm.2.2.2.2.1 y hq
      exact (mx_qLeft_sep_right hg hcf ht.le hm.1 hm.2.1 hm.2.2.1 hb2 hbl2 hxL
        hb_lt le_rfl (by intro h; cases h) hyR).2.2 rfl
    · exact (winInv_deep_dist_gt_one hg hcf ht hnm1 hcov hinv.hinv hnot_m1In hyX hyR).1 hc
  have hp2_free : ivP C r 2 ∉ insOpt Fm.qLeft Fm.charged :=
    hdeep_free (C.mem_X _) (interval_p_rightDeep hg ht hnm1 (j := 2) le_rfl (by omega))
  have hq1_free : ivQ C r 1 ∉ insOpt Fm.qLeft Fm.charged :=
    hdeep_free (ivQ_mem_X C r htri1)
      (interval_q_rightDeep hg ht hnm1 (j := 1) le_rfl (by omega) htri1)
  obtain ⟨F1, h1p, h1pc, h1q, h1s, h1pre, hFcov1, hcompl1, hWch1, hP1⟩ :=
    a5_from_m1_entry_compl C r htri hcov.1 hP
      hpN_fr.1
      (Finset.disjoint_right.mp hch_d hpN_fut)
      (fun q hq => (hpN_fr.2.1 Fm rfl q hq).1)
      (fun x hx hd => by rw [hcov.1.hpCur]; exact hpN_fr.2.2 x hx hd)
      (hg.hT_bound t ht hnm1) (by dsimp [r]; omega) hdeg1 htri1 hp2_free hq1_free
      hqN_fr.1
      (Finset.disjoint_right.mp hch_d hqB_fut)
      (fun q hq => hqN_fr.2.1 Fm rfl q hq)
      (fun x hx hd => by
        rcases hqN_fr.2.2 rfl x hx hd with hcur | ⟨Fm', hEq, hqL⟩
        · exact Or.inl (by rw [hcov.1.hpCur]; exact hcur)
        · cases hEq; exact Or.inr hqL) W hp1W hp2W hq0W hq1W
  have hown0 : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) Fm.proc :=
    ownedBefore_succ hg ht hnm1 hinv.hinv.hown
  refine ⟨F1, h1p, h1pc, h1q, h1s, h1pre, hFcov1, ?_, hcompl1, hWch1, hP1⟩
  rw [h1p]
  exact ownedBefore_succ_insert ht (interval_p_leftDeep hg ht hnm1 (j := 1) (by omega)) hown0


/-- Cutting before an endpoint defect retains the final vertex and apex as protected data. -/
theorem mergedTCore_cut_endpoint {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) {m : ℕ} {Wx : Finset Plane} {F : RunFrontier M}
    (hT : intTEff C r ≤ 5 * Real.pi / 6)
    (h : MergedTCore C r (m + 3) m Wx ∅ F) :
    MergedTCore C r (m + 2) m (insert (ivP C r (m + 3)) (insert (ivQ C r (m + 2)) Wx)) ∅ F := by
  classical
  have hsub : runFutureSet C r (m + 2) m ⊆ runFutureSet C r (m + 3) m := by
    intro y hy
    obtain ⟨hyX, hp | hq⟩ := (mem_runFutureSet_iff C r (m + 2) m).mp hy
    · obtain ⟨j, hj1, hj2, he⟩ := hp
      exact (mem_runFutureSet_iff C r (m + 3) m).mpr ⟨hyX, Or.inl ⟨j, hj1, by omega, he⟩⟩
    · obtain ⟨j, hj1, hj2, he⟩ := hq
      exact (mem_runFutureSet_iff C r (m + 3) m).mpr ⟨hyX, Or.inr ⟨j, hj1, by omega, he⟩⟩
  have htail : ∀ y ∈ M.X, y = ivP C r (m + 3) ∨ y = ivQ C r (m + 2) →
      y ∈ runFutureSet C r (m + 3) m := by
    intro y hy he
    refine (mem_runFutureSet_iff C r (m + 3) m).mpr ⟨hy, ?_⟩
    rcases he with he | he
    · exact Or.inl ⟨m + 3, by omega, le_rfl, he⟩
    · exact Or.inr ⟨m + 2, by omega, by omega, he⟩
  have hnewWx : ∀ y ∈ M.X, y ∈ insert (ivP C r (m + 3)) (insert (ivQ C r (m + 2)) Wx) →
      y ∈ Wx ∨ y ∈ runFutureSet C r (m + 3) m := by
    intro y hyX hy
    simp only [Finset.mem_insert] at hy
    rcases hy with he | he | hw
    · exact Or.inr (htail y hyX (Or.inl he))
    · exact Or.inr (htail y hyX (Or.inr he))
    · exact Or.inl hw
  refine
    { hm_pos := h.hm_pos
      hm_end := le_rfl
      hend := by have := h.hend; omega
      hcov := h.hcov
      hqPrev := h.hqPrev
      hrNext_spec := h.hrNext_spec
      htPrev_spec := ?_
      hsPrev_spec := ?_
      hrCur_spec := ?_
      hpPrev_nbs := h.hpPrev_nbs
      hcompl := ?_
      hfresh := fun y hy => h.hfresh y (hsub hy)
      hU := by simp
      hWx_sep := ?_
      hWx_ch := ?_
      hproc_ch := ?_ }
  · intro x hx
    refine ⟨?_, (h.htPrev_spec x hx).2⟩
    intro hw
    rcases hnewWx x (F.hproc_sub (F.ht_mem x hx).1) hw with hw | hf
    · exact (h.htPrev_spec x hx).1 hw
    · exact (h.hfresh x hf).1 (F.ht_mem x hx).1
  · intro x hx
    refine ⟨?_, fun hf => (h.hsPrev_spec x hx).2.1 (hsub hf), (h.hsPrev_spec x hx).2.2⟩
    intro hw
    rcases hnewWx x (F.hs_sub x hx).1 hw with hw | hf
    · exact (h.hsPrev_spec x hx).1 hw
    · exact (h.hsPrev_spec x hx).2.1 hf
  · intro x hx
    refine ⟨?_, fun hf => (h.hrCur_spec x hx).2.1 (hsub hf), (h.hrCur_spec x hx).2.2⟩
    intro hw
    rcases hnewWx x (F.hr_sub x hx).1 hw with hw | hf
    · exact (h.hrCur_spec x hx).1 hw
    · exact (h.hrCur_spec x hx).2.1 hf
  · intro y hyX hyW hyP
    apply h.hcompl y hyX ?_ hyP
    intro hw
    simp only [Finset.union_empty, Finset.mem_union] at hw
    apply hyW
    simp only [Finset.union_empty, Finset.mem_union, Finset.mem_insert]
    rcases hw with hw | hf
    · exact Or.inl (Or.inr (Or.inr hw))
    · obtain ⟨_, hp | hq⟩ := (mem_runFutureSet_iff C r (m + 3) m).mp hf
      · obtain ⟨j, hj1, hj2, he⟩ := hp
        by_cases hj : j = m + 3
        · exact Or.inl (Or.inl (by simpa only [hj] using he))
        · exact Or.inr ((mem_runFutureSet_iff C r (m + 2) m).mpr
            ⟨hyX, Or.inl ⟨j, hj1, by omega, he⟩⟩)
      · obtain ⟨j, hj1, hj2, he⟩ := hq
        by_cases hj : j = m + 2
        · exact Or.inl (Or.inr (Or.inl (by simpa only [hj] using he)))
        · exact Or.inr ((mem_runFutureSet_iff C r (m + 2) m).mpr
            ⟨hyX, Or.inr ⟨j, hj1, by omega, he⟩⟩)
  · intro y hy
    simp only [Finset.mem_insert] at hy
    rcases hy with rfl | rfl | hy
    · refine ⟨fun j hj => ?_, fun j hj => cut_ex_ivP_ne C r (by omega) (by have := h.hend; omega)⟩
      exact (interval_p_q_dist_gt_one_left C r hT (j₁ := j) (j₂ := m + 3) (by omega) h.hend).2
    · refine ⟨fun j hj => ?_, fun j hj => ?_⟩
      · exact (interval_q_q_dist_gt_one C r hT (j₁ := j) (j₂ := m + 2) (by omega) (by have := h.hend; omega)).2
      · by_cases he : j = m + 2
        · rw [he]; exact (cut_ex_ivQ_ne_base C r (m + 2)).1.symm
        · exact (interval_p_q_dist_gt_one_right C r hT (j₁ := j) (j₂ := m + 2)
            (by omega) (by have := h.hend; omega)).2.2
    · exact ⟨fun j hj => (h.hWx_sep y hy).1 j (by omega), fun j hj => (h.hWx_sep y hy).2 j (by omega)⟩
  · intro y hy hc
    rcases hnewWx y (F.hcharged_sub hc) hy with hw | hf
    · exact h.hWx_ch y hw hc
    · exact (h.hfresh y hf).2 hc
  · intro x hx hp hq ht
    rcases h.hproc_ch x hx hp hq ht with hc | hf
    · exact Or.inl hc
    · exact Or.inr (fun j hj hjE => hf j hj (by omega))


/-- Protected endpoint extraction leaves the last step fresh and has an empty prepaid set. -/
theorem endpoint_defect_extract_protected {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {m : ℕ} {Wx : Finset Plane} {F : RunFrontier M} {P : List DP10}
    (hinv : MergedTCore C r (m + 3) m Wx ∅ F) (hP : SoundPool10 F P)
    (hdeg1 : (unitNbs M.X (ivP C r (m + 1))).card = 4)
    (htri0 : isTriEdge M.X C (intVert C r m))
    (htri1 : isTriEdge M.X C (intVert C r (m + 1)))
    (hdefect : (unitNbs M.X (ivP C r (m + 2))).card ≤ 4 ∨
      isTriEdge M.X C (intVert C r (m + 2)) ∧ (unitNbs M.X (ivP C r (m + 2))).card ≤ 5)
    (hWx_nb : ∀ v ∈ Wx, dist (ivP C r (m + 2)) v ≠ 1)
    (sM : Option Plane) (hsM : ∀ sm, sM = some sm → sm ∈ F.charged ∧ sm ∉ F.proc)
    (M_ge_2 has_R_Mm1 has_L_M st3 : Bool)
    (hs_eq : F.sPrev.isSome = (M_ge_2 && has_R_Mm1 && !F.tPrev.isSome))
    (hr_eq : F.rCur.isSome = (has_L_M && !F.tPrev.isSome)) :
    ∃ G : Frontier M,
      G.proc = insert (ivP C r (m + 2)) (insert (ivP C r (m + 1)) F.proc) ∧
      G.pCur = ivP C r (m + 2) ∧ G.qCur = some (ivQ C r (m + 1)) ∧
      G.sCur = none ∧ G.preSet = ∅ ∧
      ivP C r (m + 3) ∉ G.proc ∧ ivP C r (m + 3) ∉ G.charged ∧
      ivQ C r (m + 2) ∉ G.proc ∧ ivQ C r (m + 2) ∉ G.charged ∧
      (∀ v ∈ Wx, v ∉ G.charged) ∧
      unitNbs M.X G.pCur ⊆ insert (ivP C r (m + 3))
        (insert (ivQ C r (m + 2)) (G.charged ∪ G.deferred)) ∧
      FrontierCov C G (intVert C r (m + 2)) ∧
      SoundPool13 G (poolExtractRunToFrontier M_ge_2 has_R_Mm1 sM.isSome has_L_M
        F.tPrev.isSome st3 false 1 P) := by
  classical
  have hD := hinv.hend
  have hc := mergedTCore_cut_endpoint C r hT hinv
  have hext := endpoint_defect_external_le_one C r hT (j := m + 1) (by omega) htri1 hdefect
  obtain ⟨G, hgp, hgpc, hgq, hgs, _, hpre, hWx, hch, hpaid, hcov, hpool⟩ :=
    mergedTCore_extract_defect_modeled C r hT hc hP hdeg1 htri0 htri1
      sM 1 hext hsM M_ge_2 has_R_Mm1 has_L_M st3 hs_eq hr_eq
  have hgpre : G.preSet = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨he, hn⟩ := hpre v hv
    apply hn
    simp only [Finset.mem_insert]
    rcases he with he | he
    · exact Or.inl he
    · exact Or.inr (Or.inl he)
  have hpf : ivP C r (m + 3) ∈ runFutureSet C r (m + 3) m :=
    ivP_mem_runFutureSet C r (by omega) le_rfl
  have hqf : ivQ C r (m + 2) ∈ M.X → ivQ C r (m + 2) ∈ runFutureSet C r (m + 3) m := by
    intro hx
    exact (mem_runFutureSet_iff C r (m + 3) m).mpr ⟨hx, Or.inr ⟨m + 2, by omega, by omega, rfl⟩⟩
  have hpnp : ivP C r (m + 3) ∉ G.proc := by
    rw [hgp]
    simp only [Finset.mem_insert]
    rintro (he | he | hh)
    · exact cut_ex_ivP_ne C r (by omega : m + 2 < m + 3) (by omega) he.symm
    · exact cut_ex_ivP_ne C r (by omega : m + 1 < m + 3) (by omega) he.symm
    · exact (hinv.hfresh _ hpf).1 hh
  have hqnp : ivQ C r (m + 2) ∉ G.proc := by
    intro hh
    have hx := G.hproc_sub hh
    rw [hgp] at hh
    simp only [Finset.mem_insert] at hh
    rcases hh with he | he | hh
    · exact (cut_ex_ivQ_ne_base C r (m + 2)).1 he
    · exact (interval_p_q_dist_gt_one_right C r hT (j₁ := m + 1) (j₂ := m + 2)
        (by omega) (by omega)).2.2 he.symm
    · exact (hinv.hfresh _ (hqf hx)).1 hh
  refine ⟨G, hgp, hgpc, hgq, hgs, hgpre, hpnp,
    hWx _ (Finset.mem_insert_self _ _), hqnp,
    hWx _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
    fun v hv => hWx v (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv)), ?_, hcov, hpool⟩
  intro v hv
  have hnb : v ∈ unitNbs M.X (ivP C r (m + 2)) := by rwa [hgpc] at hv
  obtain ⟨hvX, hdv⟩ := Finset.mem_filter.mp hnb
  by_cases he : v = ivP C r (m + 3)
  · exact Finset.mem_insert.mpr (Or.inl he)
  by_cases hq : v = ivQ C r (m + 2)
  · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl hq))
  apply Finset.mem_insert_of_mem
  apply Finset.mem_insert_of_mem
  by_cases hf : v ∈ runFutureSet C r (m + 3) m
  · obtain ⟨_, hp | hq'⟩ := (mem_runFutureSet_iff C r (m + 3) m).mp hf
    · obtain ⟨j, hj1, hj2, heq⟩ := hp
      have hj : j = m + 1 ∨ j = m + 2 ∨ j = m + 3 := by omega
      rcases hj with rfl | rfl | rfl
      · apply Finset.mem_union_left
        have hpch := hcov.hpPrev_ch
        rw [prev_intVert_succ] at hpch
        exact heq ▸ hpch
      · rw [heq, dist_self] at hdv; norm_num at hdv
      · exact False.elim (he heq)
    · obtain ⟨j, hj1, hj2, heq⟩ := hq'
      have hj : j = m + 1 ∨ j = m + 2 := by omega
      rcases hj with rfl | rfl
      · apply Finset.mem_union_right
        exact (cut_mem_deferred G v).mpr (Or.inr (Or.inl (by rw [hgq, heq])))
      · exact False.elim (hq heq)
  · have hvnp : v ∉ F.proc := by
      intro hp
      have hEf : ivP C r (m + 2) ∈ runFutureSet C r (m + 3) m :=
        ivP_mem_runFutureSet C r (by omega) (by omega)
      rcases mergedTCore_proc_fut hinv hp hEf (by rwa [dist_comm]) with hp | hq
      · rw [hp, hinv.hpPrev, dist_comm] at hdv
        exact (interval_p_p_dist_gt_one C r (j₁ := m) (j₂ := m + 2) le_rfl (by omega)).2.1 hdv
      · rw [hq, hinv.hqPrev, dist_comm] at hdv
        exact (interval_p_q_dist_gt_one_left C r hT (j₁ := m) (j₂ := m + 2) le_rfl (by omega)).2.1 hdv
    have hpaid0 := hinv.hcompl v hvX (by
      simp only [Finset.union_empty, Finset.mem_union]
      rintro (hw | hh)
      · exact hWx_nb v hw hdv
      · exact hf hh) hvnp
    exact Finset.mem_union_left _ (hpaid v hpaid0 (by rw [hgpre]; simp))


/-- Exact final plain step from a protected endpoint-defect frontier. -/
theorem endpoint_final_step_exact {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) {m : ℕ} (hT : intTEff C r ≤ 5 * Real.pi / 6)
    (hD : m + 3 ≤ intLen C r) {F : Frontier M} {P : List DP13}
    (hcov : FrontierCov C F (intVert C r (m + 2))) (hP : SoundPool13 F P)
    (hq : F.qCur = some (ivQ C r (m + 1))) (hs : F.sCur = none) (hpre : F.preSet = ∅)
    (hpN : ivP C r (m + 3) ∉ F.proc ∧ ivP C r (m + 3) ∉ F.charged)
    (hqN : ivQ C r (m + 2) ∉ F.proc ∧ ivQ C r (m + 2) ∉ F.charged)
    (hcover : unitNbs M.X F.pCur ⊆ insert (ivP C r (m + 3))
      (insert (ivQ C r (m + 2)) (F.charged ∪ F.deferred)))
    (et : Bool) (het : et = true ↔ isTriEdge M.X C (intVert C r (m + 2))) :
    ∃ G : Frontier M,
      G.proc = insert (ivP C r (m + 3)) F.proc ∧ G.pCur = ivP C r (m + 3) ∧
      G.qCur = (if et then some (ivQ C r (m + 2)) else none) ∧ G.sCur = none ∧
      G.preSet = unitNbs M.X (ivP C r (m + 3)) ∩ F.charged ∧
      G.preSet ⊆ unitNbs M.X G.pCur \ (G.charged ∪ G.deferred) ∧
      FrontierCov C G (intVert C r (m + 3)) ∧
      SoundPool13 G (poolStepPlain13 0 et true false P) := by
  classical
  have hpc : F.pCur = ivP C r (m + 2) := hcov.hpCur
  have hqold : ∀ q, F.qCur = some q → q = ivQ C r (m + 1) := by
    intro q he; rw [hq] at he; exact (Option.some.inj he).symm
  have hqop := (interval_p_q_dist_gt_one_left C r hT (j₁ := m + 1) (j₂ := m + 3) (by omega) hD).2
  have hqq := (ivQ_succ_dist_ge_one C r hT (j := m + 1) (by omega)).2
  have hclosed : ∀ x ∈ F.proc, x ≠ F.pCur → ∀ y ∈ M.X,
      y ∉ F.proc → y ∉ F.charged → y ≠ ivQ C r (m + 1) → dist x y ≠ 1 := by
    intro x hx hxp y hyX hyp hyc hyq hd
    have hh := hcov.hcov_inner x hx hxp (Finset.mem_filter.mpr ⟨hyX, hd⟩)
    rcases Finset.mem_union.mp hh with hh | hh
    · rcases Finset.mem_union.mp hh with hh | hh
      · exact hyc hh
      · rcases (cut_mem_deferred F y).mp hh with he | he | he
        · exact hyp (he ▸ F.hp_mem)
        · exact hyq (hqold y he)
        · rw [hs] at he; cases he
    · rw [hpre] at hh; cases hh
  have hp_only : ∀ x ∈ F.proc, dist x (ivP C r (m + 3)) = 1 → x = F.pCur := by
    intro x hx hd
    by_contra hn
    exact hclosed x hx hn _ (C.mem_X _) hpN.1 hpN.2 hqop.2.symm hd
  have hq_only : et = true → ∀ x ∈ F.proc, dist x (ivQ C r (m + 2)) = 1 → x = F.pCur := by
    intro he x hx hd
    by_contra hn
    exact hclosed x hx hn _ (ivQ_mem_X C r (het.mp he)) hqN.1 hqN.2 hqq.symm hd
  let Sw := unitNbs M.X (ivP C r (m + 3)) ∩ F.charged
  have hbudget : (unitNbs M.X (ivP C r (m + 3)) ∩ (F.charged \ Sw)).card ≤ 0 := by
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v hv
    obtain ⟨hn, hc⟩ := Finset.mem_inter.mp hv
    exact (Finset.mem_sdiff.mp hc).2 (Finset.mem_inter.mpr ⟨hn, (Finset.mem_sdiff.mp hc).1⟩)
  have hqfree : et = true →
      ivQ C r (m + 2) ∉ F.proc ∧ ivQ C r (m + 2) ≠ ivP C r (m + 3) ∧
      ivQ C r (m + 2) ≠ F.pCur ∧
      (false = false → ivQ C r (m + 2) ∉ F.charged ∧
        (∀ q, F.qCur = some q → ivQ C r (m + 2) ≠ q) ∧
        (∀ x ∈ F.proc, dist x (ivQ C r (m + 2)) = 1 → x = F.pCur)) := by
    intro he
    refine ⟨hqN.1, (cut_ex_ivQ_ne_base C r (m + 2)).2,
      by rw [hpc]; exact (cut_ex_ivQ_ne_base C r (m + 2)).1,
      fun _ => ⟨hqN.2, fun q h => by rw [hqold q h]; exact hqq.symm, hq_only he⟩⟩
  have hcovpc : unitNbs M.X F.pCur ⊆ insert (ivP C r (m + 3))
      (insOpt (if et then some (ivQ C r (m + 2)) else none) (insert F.pCur (F.charged ∪ F.deferred))) := by
    intro v hv
    rcases Finset.mem_insert.mp (hcover hv) with he | hh
    · exact Finset.mem_insert.mpr (Or.inl he)
    apply Finset.mem_insert_of_mem
    rcases Finset.mem_insert.mp hh with he | hh
    · have ht : et = true := het.mpr (by
        show qInt (C.poly.v (intVert C r (m + 2))) (C.poly.v (C.poly.next (intVert C r (m + 2)))) ∈ M.X
        rw [intVert_next]
        change ivQ C r (m + 2) ∈ M.X
        rw [← he]; exact (Finset.mem_filter.mp hv).1)
      rw [ht]; exact mem_insOpt_iff.mpr (Or.inl (by simp [he]))
    · exact mem_insOpt_iff.mpr (Or.inr (Finset.mem_insert_of_mem hh))
  obtain ⟨G, hgp, hgc, hgpc, hgq, hgs, hgpre, hgcov, hgP⟩ :=
    outer_stepPlain_preSet_cov C hcov hs hP Sw Finset.inter_subset_right
      (by rw [intVert_next]; exact Finset.inter_subset_left) 0 et true false
      (by rw [hq]; rfl) het.mp (fun h => by cases h)
      (by rw [intVert_next]; exact hpN.1) (by rw [intVert_next]; exact hpN.2)
      (by rw [intVert_next]; exact hp_only) (by rw [intVert_next]; exact hbudget)
      (fun q h => by rw [intVert_next, hqold q h]; exact hqop.2)
      (fun _ q h => by rw [intVert_next, hqold q h, dist_comm]; exact hqop.1)
      (by simpa only [intVert_next] using hqfree)
      (by simpa only [intVert_next] using hcovpc)
  rw [intVert_next] at hgp hgpc hgq hgcov
  refine ⟨G, hgp, hgpc, hgq, hgs, hgpre, ?_, hgcov, hgP⟩
  intro v hv
  rw [hgpre] at hv
  obtain ⟨hnb, hc⟩ := Finset.mem_inter.mp hv
  refine Finset.mem_sdiff.mpr ⟨by rwa [hgpc], ?_⟩
  intro hh
  rcases Finset.mem_union.mp hh with hh | hh
  · rw [hgc, hq] at hh
    simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_insert] at hh
    rcases hh with he | he | hh
    · exact F.hp_not_ch (he ▸ hc)
    · exact (F.hq_sub _ hq).2.2 (he ▸ hc)
    · exact (Finset.mem_sdiff.mp hh).2 (Finset.mem_inter.mpr ⟨hnb, hc⟩)
  · rcases (cut_mem_deferred G v).mp hh with he | he | he
    · apply hpN.2
      have heq : v = ivP C r (m + 3) := he.trans hgpc
      rwa [← heq]
    · rw [hgq] at he
      cases het' : et with
      | false => simp [het'] at he
      | true =>
        have he' : ivQ C r (m + 2) = v := by simpa only [het', ↓reduceIte, Option.some.injEq] using he
        exact hqN.2 (he' ▸ hc)
    · rw [hgs] at he; cases he


/-- Exact merged-prefix exit through a triangular degree-five endpoint defect. -/
theorem endpoint_tri_defect_bridge_mergedT {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (htL : (nodeGeom (rule.nodes[t]'ht)).tL = true)
    {m : ℕ} {F : RunFrontier M} {P : List DP10}
    (hinv : MergedTRunInv C nodeGeom r0 rule t (m + 3) m ∅ F) (hP : SoundPool10 F P)
    (hD : m + 3 = intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1))).card = 4)
    (htri0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) m))
    (htri1 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 1)))
    (hdeg2 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 2))).card ≤ 5)
    (sM : Option Plane) (hsM : ∀ sm, sM = some sm → sm ∈ F.charged ∧ sm ∉ F.proc)
    (M_ge_2 has_R_Mm1 has_L_M st3 : Bool)
    (hs_eq : F.sPrev.isSome = (M_ge_2 && has_R_Mm1 && !F.tPrev.isSome))
    (hr_eq : F.rCur.isSome = (has_L_M && !F.tPrev.isSome)) :
    ∃ G : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std G) ∧
      SoundJuncPool (.std G) (.std (poolStepPlain13 0 true true false
        (poolExtractRunToFrontier M_ge_2 has_R_Mm1 sM.isSome has_L_M F.tPrev.isSome st3 false 1 P))) ∧
      WinInv2 C nodeGeom r0 rule 0 (t + 1) (.std G) := by
  classical
  let r := cycShift (numIntervals_pos C) r0 t
  have hT := hg.hT_bound t ht hnm1
  have htri2 : isTriEdge M.X C (intVert C r (m + 2)) := by
    have hh := (hg.hmatch t ht).2.2.2.2.2.2.2.1 htL
    rw [← intVert_last C r, ← hD,
      show m + 3 = m + 2 + 1 from by omega, prev_intVert_succ] at hh
    exact hh
  have hWx_nb : ∀ v ∈ cleanWx C nodeGeom r0 rule t, dist (ivP C r (m + 2)) v ≠ 1 := by
    intro v hv
    obtain ⟨_, he⟩ := mem_cleanWx_iff.mp hv
    rw [← hD] at he
    rw [he]
    have hh := dist_prev_next_ne_one C (intVert C r (m + 2 + 1))
    rw [prev_intVert_succ, next_intVert] at hh
    exact hh
  obtain ⟨A, hap, hapc, haq, has, hapre, hpn, hpc, hqn, hqc, hWc, hcover, hacov, haP⟩ :=
    endpoint_defect_extract_protected C r hT hinv.core hP hdeg1 htri0 htri1
      (Or.inr ⟨htri2, hdeg2⟩) hWx_nb sM hsM M_ge_2 has_R_Mm1 has_L_M st3 hs_eq hr_eq
  obtain ⟨B, hbp, hbpc, hbq, hbs, hbpre, hbpre_sub, hbcov, hbP⟩ :=
    endpoint_final_step_exact C r hT hinv.core.hend hacov haP haq has hapre
      ⟨hpn, hpc⟩ ⟨hqn, hqc⟩ hcover true ⟨fun _ => htri2, fun _ => rfl⟩
  have hjunc : intVert C r (m + 3) = deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)) := by
    rw [hD, intVert_last, cycNext_eq_cycShift_one, cycShift_add]
  have hownA : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) A.proc := by
    rw [hap]
    have hown0 : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F.proc := by
      rw [blockOf_succ]; exact hinv.hown
    refine ownedBefore_succ_insert ht (kL := .p1) ?_
      (ownedBefore_succ_insert ht (interval_p_leftDeep hg ht hnm1 (j := m + 1) (by omega)) hown0)
    have he : m + 2 = intLen C r - 1 := by dsimp [r]; omega
    rw [he]; exact interval_p_leftP1 ht
  have hownB : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) B.proc := by
    rw [hbp]
    change OwnedBefore _ _ _ _ _ (insert (C.poly.v (intVert C r (m + 3))) A.proc)
    rw [hjunc]
    exact ownedBefore_succ_insert_junc ht hownA
  have hdisj : Disjoint B.preSet (futureSelSet C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes)
      (blockOf rule.la (t + 1))) := by
    apply Finset.disjoint_left.mpr
    intro v hv hfut
    rw [hbpre] at hv
    obtain ⟨hnb, hc⟩ := Finset.mem_inter.mp hv
    have hnbEnd := endJunc_nbs_of_tri C r (d := m + 2) hD htri2
    rw [hnbEnd] at hnb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
    rcases hnb with he | he | he
    · exact A.hp_not_ch ((he.trans hapc.symm) ▸ hc)
    · apply hWc v ?_ hc
      obtain ⟨_, j, hj, _, hjb, _⟩ := (mem_futureSelSet_iff C _ _ _ _).mp hfut
      refine mem_cleanWx_iff.mpr ⟨?_, ?_⟩
      · rw [blockOf_succ] at hjb; omega
      · rw [← hD]; exact he
    · exact hqc (he ▸ hc)
  exact winInv2_finish_nonM1_std hg hcf ht hnm1 htL.symm (em_out := 0) (by decide)
    (fun _ => hbs) hownB (by rw [← hjunc]; exact hbcov)
    (by rw [hbq]; rfl) (fun _ h => by rw [hbs] at h; cases h)
    hbpre_sub hdisj hbP


/-- Future prepaid markers can be removed at a non-M1 junction without changing its pool. -/
theorem winInv2_finish_nonM1_std_trim {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {et : Bool} (het : et = (nodeGeom (rule.nodes[t]'ht)).tL)
    {F : Frontier M} {P : List DP13}
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F.proc)
    (hcov : FrontierCov C F (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))))
    (hq : F.qCur.isSome = et) (hs : F.sCur = none)
    (hpre : F.preSet ⊆ unitNbs M.X F.pCur \ (F.charged ∪ F.deferred))
    (hP : SoundPool13 F P) :
    ∃ G : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) et (.std G) ∧
      SoundJuncPool (.std G) (.std P) ∧ WinInv2 C nodeGeom r0 rule 0 (t + 1) (.std G) := by
  classical
  let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
  let b := blockOf rule.la t
  let b1 := blockOf rule.la (t + 1)
  have hb : b < blocks.length := blockOf_lt_length nodeGeom ht
  have hbb : b1 = b + 1 := blockOf_succ rule.la t
  have hget : blocks[b]'hb = nodeGeom (rule.nodes[t]'ht) :=
    ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht
  have hqn_cond : F.qCur = none → b1 = 0 ∨
      ∃ hbl : b1 - 1 < blocks.length,
        (blocks[b1 - 1]'hbl).isAnc = false ∧ (blocks[b1 - 1]'hbl).tL = false := by
    intro hn
    right
    have hbl : b1 - 1 < blocks.length := by omega
    have he : blocks[b1 - 1]'hbl = blocks[b]'hb := by congr 1; omega
    refine ⟨hbl, by rw [he, hget]; exact (hg.hmatch t ht).1, ?_⟩
    rw [he, hget, ← het, ← hq, hn]; rfl
  have hnm_cond : 0 < b1 → ∀ hbl : b1 - 1 < blocks.length,
      (blocks[b1 - 1]'hbl).isM1 = false := by
    intro _ hbl
    have he : blocks[b1 - 1]'hbl = blocks[b]'hb := by congr 1; omega
    rw [he, hget]; exact hnm1
  let V := futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
    blocks b1
  have hno : ∀ v ∈ V, ∀ x ∈ F.proc, x ≠ F.pCur → dist x v = 1 → v ∈ F.deferred := by
    intro v hv x hx hn hd
    exact winInv_proc_no_future_adj hg hcf (by omega) (F := .std F) ⟨hcov, hq⟩ hown
      (fun G hG hqn => by cases hG; exact hqn_cond hqn)
      (fun G hG hp hbl => by cases hG; exact hnm_cond hp hbl)
      (fun _ h => nomatch h) (fun _ h => nomatch h) hv hx (by rwa [← hcov.hpCur]) hd
  let A : Frontier M := { F with preSet := F.preSet \ V }
  have haCov : FrontierCov C A (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) := by
    refine ⟨hcov.hpCur, hcov.hpPrev_ch, hcov.hq_tri,
      Finset.sdiff_subset.trans hcov.hpre_nb, ?_⟩
    intro x hx hn v hv
    rcases Finset.mem_union.mp (hcov.hcov_inner x hx hn hv) with hh | hh
    · exact Finset.mem_union_left _ hh
    · by_cases hV : v ∈ V
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (hno v hV x hx hn (Finset.mem_filter.mp hv).2))
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hh, hV⟩)
  have haP : SoundPool13 A P := by
    obtain ⟨d, hd, hsound⟩ := hP
    refine ⟨d, hd, fun st hst => ?_⟩
    obtain ⟨T, pre, hT, hp, hi, hn, hxp, hcp, hcq, hcs, hw, hscore⟩ := hsound st hst
    exact ⟨T, pre, hT, hp, hi, hn, hxp, hcp, hcq, hcs,
      fun w hmem hnb => hw w (Finset.mem_sdiff.mp hmem).1 hnb, hscore⟩
  have haPre : A.preSet ⊆ unitNbs M.X A.pCur \ (A.charged ∪ A.deferred) :=
    Finset.sdiff_subset.trans hpre
  have haDisj : Disjoint A.preSet V := Finset.sdiff_disjoint
  exact winInv2_finish_nonM1_std hg hcf ht hnm1 het (F1 := A) (em_out := 0) (by decide)
    (fun _ => hs) hown haCov hq (fun _ h => by change F.sCur = some _ at h; rw [hs] at h; cases h)
    haPre haDisj haP

/-- Exact final endpoint-defect bridge for both triangular and non-triangular exits. -/
theorem endpoint_defect_bridge_mergedT {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {m : ℕ} {F : RunFrontier M} {P : List DP10}
    (hinv : MergedTRunInv C nodeGeom r0 rule t (m + 3) m ∅ F) (hP : SoundPool10 F P)
    (hD : m + 3 = intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1))).card = 4)
    (htri0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) m))
    (htri1 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 1)))
    (hdefect : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 2))).card ≤ 4 ∨
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 2)) ∧
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 2))).card ≤ 5)
    (sM : Option Plane) (hsM : ∀ sm, sM = some sm → sm ∈ F.charged ∧ sm ∉ F.proc)
    (M_ge_2 has_R_Mm1 has_L_M st3 : Bool)
    (hs_eq : F.sPrev.isSome = (M_ge_2 && has_R_Mm1 && !F.tPrev.isSome))
    (hr_eq : F.rCur.isSome = (has_L_M && !F.tPrev.isSome)) :
    ∃ G : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) (nodeGeom (rule.nodes[t]'ht)).tL (.std G) ∧
      SoundJuncPool (.std G) (.std (poolStepPlain13 0 (nodeGeom (rule.nodes[t]'ht)).tL true false
        (poolExtractRunToFrontier M_ge_2 has_R_Mm1 sM.isSome has_L_M F.tPrev.isSome st3 false 1 P))) ∧
      WinInv2 C nodeGeom r0 rule 0 (t + 1) (.std G) := by
  classical
  let r := cycShift (numIntervals_pos C) r0 t
  have hT := hg.hT_bound t ht hnm1
  have het : (nodeGeom (rule.nodes[t]'ht)).tL = true ↔ isTriEdge M.X C (intVert C r (m + 2)) := by
    have hprev : C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) r)) = intVert C r (m + 2) := by
      rw [← intVert_last C r, ← hD, show m + 3 = m + 2 + 1 from by omega, prev_intVert_succ]
    constructor
    · intro hh
      have htri := (hg.hmatch t ht).2.2.2.2.2.2.2.1 hh
      rwa [hprev] at htri
    · intro htri
      cases he : (nodeGeom (rule.nodes[t]'ht)).tL with
      | true => rfl
      | false =>
        have hnt := (hg.hmatch t ht).2.2.2.2.2.2.2.2 he hnm1
        rw [hprev] at hnt
        exact False.elim (hnt htri)
  have hWx_nb : ∀ v ∈ cleanWx C nodeGeom r0 rule t, dist (ivP C r (m + 2)) v ≠ 1 := by
    intro v hv
    obtain ⟨_, he⟩ := mem_cleanWx_iff.mp hv
    rw [← hD] at he
    rw [he]
    have hh := dist_prev_next_ne_one C (intVert C r (m + 2 + 1))
    rw [prev_intVert_succ, next_intVert] at hh
    exact hh
  obtain ⟨A, hap, hapc, haq, has, hapre, hpn, hpc, hqn, hqc, hWc, hcover, hacov, haP⟩ :=
    endpoint_defect_extract_protected C r hT hinv.core hP hdeg1 htri0 htri1
      hdefect hWx_nb sM hsM M_ge_2 has_R_Mm1 has_L_M st3 hs_eq hr_eq
  obtain ⟨B, hbp, hbpc, hbq, hbs, hbpre, hbpre_sub, hbcov, hbP⟩ :=
    endpoint_final_step_exact C r hT hinv.core.hend hacov haP haq has hapre
      ⟨hpn, hpc⟩ ⟨hqn, hqc⟩ hcover (nodeGeom (rule.nodes[t]'ht)).tL het
  have hjunc : intVert C r (m + 3) = deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)) := by
    rw [hD, intVert_last, cycNext_eq_cycShift_one, cycShift_add]
  have hownA : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) A.proc := by
    rw [hap]
    have hown0 : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F.proc := by
      rw [blockOf_succ]; exact hinv.hown
    refine ownedBefore_succ_insert ht (kL := .p1) ?_
      (ownedBefore_succ_insert ht (interval_p_leftDeep hg ht hnm1 (j := m + 1) (by omega)) hown0)
    have he : m + 2 = intLen C r - 1 := by dsimp [r]; omega
    rw [he]; exact interval_p_leftP1 ht
  have hownB : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) B.proc := by
    rw [hbp]
    change OwnedBefore _ _ _ _ _ (insert (C.poly.v (intVert C r (m + 3))) A.proc)
    rw [hjunc]
    exact ownedBefore_succ_insert_junc ht hownA
  exact winInv2_finish_nonM1_std_trim hg hcf ht hnm1 rfl hownB
    (by rw [← hjunc]; exact hbcov)
    (by rw [hbq]; cases (nodeGeom (rule.nodes[t]'ht)).tL <;> rfl) hbs hbpre_sub hbP

/-- The exact A5/M1 entry produces the reusable plain-prefix invariant without a second charge. -/
theorem a5_from_m1_plainMid_exact {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = true)
    (hD : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    {Fm : M1OutFrontier M} {P : List DP14} {em_in : Nat}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P)
    (hinv : WinInv2 C nodeGeom r0 rule em_in t (.m1 Fm))
    {W : Finset Plane} (hW : PlainW C r0 t W)
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card ≤ 5)
    (htri1 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) 1)) :
    ∃ F1 : Frontier M,
      PlainBase C nodeGeom r0 rule t (m1BaseFrontier Fm) ∧
      PlainMid C r0 t W (m1BaseFrontier Fm) 1 F1 ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F1.proc ∧
      SoundPool13 F1 (DPEval.poolStepA5FromM1 P) := by
  classical
  have hb := blockOf_lt_length nodeGeom (rule := rule) ht
  have hnot : ∀ Fmi, (JuncFrontier.m1 Fm : JuncFrontier M) ≠ .m1In Fmi := fun _ h => nomatch h
  have hm := hinv.hinv.hm1 Fm rfl
  have h0 := intVert_zero C (cycShift (numIntervals_pos C) r0 t)
  have htri0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) 0) := by
    rw [h0]; exact (hg.hmatch t ht).2.2.2.2.2.1 ht0
  have hdisj : Disjoint Fm.charged
      (futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t)) :=
    hinv.hinv.hch_disj hnot
  have hpN := winInv_pNext_fresh hg hcf ht.le hb hcov hinv.hinv.hown
    (fun _ h => nomatch h)
    (fun Fm' hF => by
      cases hF
      exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.2.1⟩)
    (fun _ h => nomatch h)
  have hqsep : ∀ q, Fm.qLeft = some q →
      ∀ (j : ℕ) (hj : j < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length),
        blockOf rule.la t ≤ j → ∀ (kR : EndKind), kR ≠ .q0 → ∀ (y : Plane),
        RightEndpoint C (winBaseIdx C r0 rule.la)
          (winOffExt C r0 rule.la rule.nodes.length j)
          (winOffExt C r0 rule.la rule.nodes.length (j + 1))
          ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[j]'hj) kR y →
        1 < dist q y ∧ dist q y ≠ 1 ∧ q ≠ y := by
    intro q hq j hj hbj kR hkR y hy
    obtain ⟨hb2, hbl2, hxL⟩ := hm.2.2.2.2.1 q hq
    exact mx_qLeft_sep_right hg hcf ht.le hm.1 hm.2.1 hm.2.2.1 hb2 hbl2 hxL hj hbj hkR hy
  have hdeepF : ∀ {y : Plane}, y ∈ M.X →
      RightEndpoint C (winBaseIdx C r0 rule.la)
        (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
        (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
        ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'hb) .deep y →
      y ∉ Fm.charged ∧ (∀ x ∈ Fm.proc, 1 < dist x y ∧ dist x y ≠ 1 ∧ x ≠ y) :=
    fun hyX hyR => winInv_deep_dist_gt_one hg hcf ht hnm1 hcov hinv.hinv hnot hyX hyR
  -- the base frontier
  have hbase : PlainBase C nodeGeom r0 rule t (m1BaseFrontier Fm) := by
    refine ⟨hcov.1.hpCur, rfl, ?_, ?_, ?_⟩
    · intro _ y hyX hyR
      have h := hdeepF hyX hyR
      refine ⟨fun hc => ?_, h.2⟩
      rcases mem_insOpt_iff.mp hc with hq | hc
      · exact (hqsep y hq _ hb le_rfl .deep (by intro h; cases h) _ hyR).2.2 rfl
      · exact h.1 hc
    · intro x hx hd
      show x = Fm.pCur
      rw [hcov.1.hpCur]; exact hpN.2.2 x hx hd
    · intro v hc hfut hd
      rcases mem_insOpt_iff.mp hc with hq | hc
      · exact (ne_of_gt (m1_qLeft_junc_sep hg hcf ht hnm1 (by omega) hinv hq))
          (by simpa only [dist_comm] using hd)
      · exact Finset.disjoint_left.mp hdisj hc
          (futureSelSet_anti C _ _ _ (by rw [mx_blockOf_succ]; omega) hfut)
  obtain ⟨F1, h1p, h1pc, h1q, h1s, h1pre, hcov1, hown1, hcompl1, hWch1, hP1⟩ :=
    a5_from_m1_window_compl hg hcf ht hnm1 ht0 hD hdeg1 htri1 hcov hP hinv W
      (hW.hp 1 le_rfl (by omega)) (hW.hp 2 (by omega) (by omega))
      (hW.hq 0 (by omega) htri0) (hW.hq 1 (by omega) htri1)
  refine ⟨F1, hbase, ?_, hown1, hP1⟩
  refine ⟨hcov1, h1s, h1pre, ?_, ?_, ?_, hcompl1⟩
  · intro k hk _
    have he : k = 0 := by omega
    subst k; exact h1q
  · intro x hx
    rw [h1p] at hx
    rcases Finset.mem_insert.mp hx with he | hx
    · exact Or.inr ⟨1, le_rfl, le_rfl, he⟩
    · exact Or.inl hx
  · intro v hv
    by_cases hVW : v ∈ W
    · rcases hWch1 v hVW hv with hp | hq | hc
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0, by omega, by simpa only [intVert_zero] using hp.trans hcov.1.hpCur⟩)))
      · exact Or.inl (mem_insOpt_iff.mpr (Or.inl hq))
      · exact Or.inl (mem_insOpt_iff.mpr (Or.inr hc))
    · exact Or.inr (Or.inr (Or.inl ⟨F1.hcharged_sub hv, hVW⟩))


/-- An endpoint-defect plain prefix enters its clean strip with the exact unmerged init pool. -/
theorem plainB_one_clean_init {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {F0 F : Frontier M} {P : List DP13} {W : Finset Plane}
    (hbase : PlainBase C nodeGeom r0 rule t F0) (hW : PlainW C r0 t W)
    (hmid : PlainMid C r0 t W F0 1 F) (hP : SoundPool13 F P)
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F.proc)
    (hD : 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg2 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 2)).card = 4)
    (htri1 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) 1))
    (htri2 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) 2))
    (r1 : Option Plane) (hr : ∀ v, r1 = some v → v ∈ F.charged ∧ v ∉ F.proc) :
    ∃ (qe : ℕ) (S : RunInitStep F F.qCur.isSome false r1.isSome qe),
      qe ≤ 3 ∧ S.p1 = ivP C (cycShift (numIntervals_pos C) r0 t) 2 ∧
      S.q1 = ivQ C (cycShift (numIntervals_pos C) r0 t) 2 ∧
      S.qNew = ivQ C (cycShift (numIntervals_pos C) r0 t) 1 ∧ S.r1 = r1 ∧
      RunFrontierCov C S.nextFrontier (intVert C (cycShift (numIntervals_pos C) r0 t) 2) ∧
      RunCompl S.nextFrontier W ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) S.nextFrontier.proc ∧
      SoundPool10 S.nextFrontier (poolInitRunFromFrontier F.qCur.isSome false r1.isSome qe P) := by
  classical
  let r := cycShift (numIntervals_pos C) r0 t
  have hT := hg.hT_bound t ht hnm1
  obtain ⟨hp2np, hp2nc, _, _, _, hq1, hnb⟩ :=
    plainB_step_core hg ht hnm1 hbase hW (k := 0) (by omega) hmid
      (fun _ _ => (ivQ_succ_dist_ge_one C r hT (j := 0) (by dsimp [r]; omega)).2)
  have hp3 := plainB_deep_fresh ht hbase hmid (C.mem_X (intVert C r 3))
    (interval_p_rightDeep hg ht hnm1 (j := 3) (by omega) (by omega))
    (hW.hp 3 (by omega) (by omega))
    (fun i hi hj => by
      have he : i = 1 := by omega
      subst i
      exact (interval_p_p_dist_gt_one C r (j₁ := 1) (j₂ := 3) (by omega) (by dsimp [r]; omega)).2.2.symm)
    (fun i hi => by omega)
  have hq2 := plainB_deep_fresh ht hbase hmid (ivQ_mem_X C r htri2)
    (interval_q_rightDeep hg ht hnm1 (j := 2) (by omega) (by omega) htri2)
    (hW.hq 2 (by omega) htri2)
    (fun i hi hj => by
      have he : i = 1 := by omega
      subst i
      exact (interval_p_q_dist_gt_one_right C r hT (j₁ := 1) (j₂ := 2)
        (by omega) (by dsimp [r]; omega)).2.2.symm)
    (fun i hi => by omega)
  have hcover : unitNbs M.X F.pCur ⊆ insert (ivP C r 2) (insert (ivQ C r 1) (insOpt F.qCur F.charged)) := by
    intro v hv
    have hv' := hv
    rw [hmid.hcov.hpCur] at hv'
    rcases hnb v hv' with he | ⟨_, he⟩ | hh
    · exact Finset.mem_insert.mpr (Or.inl he)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl he))
    apply Finset.mem_insert_of_mem
    apply Finset.mem_insert_of_mem
    rcases Finset.mem_union.mp hh with hc | hd
    · exact mem_insOpt_iff.mpr (Or.inr hc)
    · rcases (cut_mem_deferred F v).mp hd with he | he | he
      · have hdist := (Finset.mem_filter.mp hv).2
        rw [he, dist_self] at hdist; norm_num at hdist
      · exact mem_insOpt_iff.mpr (Or.inl he)
      · rw [hmid.hs] at he; cases he
  obtain ⟨qe, S, hqe, hp, hq, hqn, hr1, hc, hcompl, hpool⟩ :=
    endpoint_clean_init C r (j := 0) hT (by dsimp [r]; omega) hmid.hcov hP hmid.hpre hmid.hs hmid.hcompl
      hdeg2 htri1 htri2 ⟨hp2np, hp2nc⟩ hp3.2.1 ⟨(hq1 htri1).1, (hq1 htri1).2.1⟩
      ⟨hq2.1, hq2.2.1⟩ hcover r1 hr
  refine ⟨qe, S, hqe, hp, hq, hqn, hr1, hc, hcompl, ?_, hpool⟩
  change OwnedBefore _ _ _ _ _ (insert S.p1 (insert S.q1 F.proc))
  rw [hp, hq]
  exact ownedBefore_succ_insert ht (interval_p_leftDeep hg ht hnm1 (j := 2) (by omega))
    (ownedBefore_succ_insert ht (interval_q_leftDeep hg ht hnm1 (j := 2) (by omega) htri2) hown)


/-- The shortest A5 interval from M1 uses exactly its entry and two zero-budget steps. -/
theorem a5_from_m1_three_exact {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = true)
    (hD : intLen C (cycShift (numIntervals_pos C) r0 t) = 3)
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card ≤ 5)
    (hdeg2 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 2)).card ≤ 4)
    (htri : ∀ j, j < 3 → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    {Fm : M1OutFrontier M} {P : List DP14} {em_in : ℕ}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P) (hinv : WinInv2 C nodeGeom r0 rule em_in t (.m1 Fm)) :
    ∃ G : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std G) ∧
      SoundJuncPool (.std G) (.std (poolStepPlain13 0 true true false
        (poolStepPlain13 0 true true false (poolStepA5FromM1 P)))) ∧
      WinInv2 C nodeGeom r0 rule 0 (t + 1) (.std G) := by
  classical
  have hT := hg.hT_bound t ht hnm1
  have hW := plainW_junc hg hcf ht hnm1 (juncThirdSep_of_lastNt hg hcf ht hnm1)
  obtain ⟨F1, hbase, hmid, hown, hP1⟩ :=
    a5_from_m1_plainMid_exact hg hcf ht hnm1 ht0 (by omega) hcov hP hinv hW hdeg1 (htri 1 (by omega))
  have he : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      ((fun _ : ℕ => true) j = true ↔ isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j)) :=
    fun j hj => ⟨fun _ => htri j (by omega), fun _ => rfl⟩
  obtain ⟨F2, hmid2, hown2, hP2⟩ :=
    plainB_step_mid hg ht hnm1 hbase hW (k := 0) (by omega) hmid hown hP1 he
      (fun _ _ => (ivQ_succ_dist_ge_one C _ hT (j := 0) (by omega)).2) 0
      (plainK_ext_le hT he (k := 1) (by omega) (by simpa using hdeg2))
  exact plainB_stepLast_finish hg hcf ht hnm1 hbase hW
    (plainWjunc_fut C nodeGeom r0 rule t) (k := 1) (by omega) hmid2 hown2 hP2 he
    (fun _ _ => (ivQ_succ_dist_ge_one C _ hT (j := 1) (by omega)).2)


/-- An unmerged endpoint initializer hands its actual reserved flank to the merged-run invariant.
The processed-vertex separation field follows from coverage and future freshness. -/
theorem mergedTCore_of_endpoint_init {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {E j : ℕ} (hjE : j + 4 ≤ E) (hE : E ≤ intLen C r)
    {F : Frontier M} {Wx W : Finset Plane} {has_L1 : Bool} {qe : ℕ}
    (S : RunInitStep F F.qCur.isSome false has_L1 qe)
    (hcov : FrontierCov C F (intVert C r (j + 1)))
    (hpre : F.preSet = ∅) (hs : F.sCur = none)
    (hp : S.p1 = ivP C r (j + 2)) (hq : S.q1 = ivQ C r (j + 2))
    (hqn : S.qNew = ivQ C r (j + 1))
    (htriTail : ∀ k, j + 2 ≤ k → k < E → isTriEdge M.X C (intVert C r k))
    (hrcov : RunFrontierCov C S.nextFrontier (intVert C r (j + 2)))
    (hcompl : RunCompl S.nextFrontier W)
    (hW : ∀ v ∈ W, v ∈ Wx ∪ runFutureSet C r E (j + 2) ∨
      v ∈ S.nextFrontier.proc ∨ v ∈ S.nextFrontier.charged ∪ runDeferred S.nextFrontier)
    (hnbs : unitNbs M.X S.p1 ⊆ insert (ivP C r (j + 3)) (insert S.q1 S.nextFrontier.charged))
    (hfut : ∀ y ∈ runFutureSet C r E (j + 2), y ∉ F.proc ∧ y ∉ F.charged)
    (hr1 : ∀ y, S.r1 = some y → y ∉ Wx ∧ y ∉ runFutureSet C r E (j + 2) ∧
      dist (ivQ C r (j + 3)) y ≠ 1)
    (hWx_sep : ∀ y ∈ Wx, (∀ k, k + 2 ≤ E → dist (ivQ C r k) y ≠ 1 ∧ ivQ C r k ≠ y) ∧
      (∀ k, k ≤ E → ivP C r k ≠ y))
    (hWx_ch : ∀ y ∈ Wx, y ∉ F.charged) :
    MergedTCore C r E (j + 2) Wx ∅ S.nextFrontier := by
  classical
  have hpc : F.pCur = ivP C r (j + 1) := hcov.hpCur
  have hqo : ∀ q, F.qCur = some q → q = ivQ C r j := by
    intro q hq0
    have hh := (hcov.hq_tri q hq0).2
    rw [prev_intVert_succ] at hh
    exact hh
  have hch : ∀ v ∈ S.nextFrontier.charged,
      v = S.qNew ∨ v = F.pCur ∨ F.qCur = some v ∨ v ∈ F.charged := by
    intro v hv
    have hv0 := (Finset.mem_sdiff.mp hv).1
    change v ∈ initStep1Charged F S.qNew false has_L1 at hv0
    have hc0 : (if !has_L1 then insOpt F.sCur F.charged else F.charged) = F.charged := by
      rw [hs]; cases has_L1 <;> rfl
    simpa only [initStep1Charged, Bool.not_false, ite_true, hc0, Finset.mem_insert,
      mem_insOpt_iff] using hv0
  have hproc : ∀ v, v ∈ S.nextFrontier.proc ↔ v = S.p1 ∨ v = S.q1 ∨ v ∈ F.proc := by
    intro v; change v ∈ insert S.p1 (insert S.q1 F.proc) ↔ _; simp
  have hold_charge : F.pCur ∈ S.nextFrontier.charged := by
    change F.pCur ∈ initStep1Charged F S.qNew false has_L1 \ insOpt S.r1 ∅
    refine Finset.mem_sdiff.mpr ⟨by simp [initStep1Charged], ?_⟩
    intro hh
    rcases mem_insOpt_iff.mp hh with hh | hh
    · exact (S.hr1_spec _ hh).2.1 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem F.hp_mem))
    · cases hh
  have hqfuture : ∀ y ∈ runFutureSet C r E (j + 2), y ≠ S.qNew ∧ F.qCur ≠ some y := by
    intro y hy
    obtain ⟨_, hy | hy⟩ := (mem_runFutureSet_iff C r E (j + 2)).mp hy
    · obtain ⟨k, hk, hkE, rfl⟩ := hy
      refine ⟨?_, fun hq0 => ?_⟩
      · rw [hqn]
        exact (interval_p_q_dist_gt_one_left C r hT (j₁ := j + 1) (j₂ := k)
          (by omega) (by omega)).2.2.symm
      · exact (interval_p_q_dist_gt_one_left C r hT (j₁ := j) (j₂ := k)
          (by omega) (by omega)).2.2 (hqo _ hq0).symm
    · obtain ⟨k, hk, hkE, rfl⟩ := hy
      refine ⟨?_, fun hq0 => ?_⟩
      · rw [hqn]
        exact (interval_q_q_dist_gt_one C r hT (j₁ := j + 1) (j₂ := k)
          (by omega) (by omega)).2.2.symm
      · exact (interval_q_q_dist_gt_one C r hT (j₁ := j) (j₂ := k)
          (by omega) (by omega)).2.2 (hqo _ hq0).symm
  refine
    { hm_pos := by omega
      hm_end := by omega
      hend := hE
      hcov := hrcov
      hqPrev := hq
      hrNext_spec := rfl
      htPrev_spec := fun _ h => by cases h
      hsPrev_spec := fun _ h => by cases h
      hrCur_spec := hr1
      hpPrev_nbs := hnbs
      hcompl := ?_
      hfresh := ?_
      hU := by simp
      hWx_sep := hWx_sep
      hWx_ch := ?_
      hproc_ch := ?_ }
  · intro v hvX hvW hvP
    have hvW' : v ∉ Wx ∪ runFutureSet C r E (j + 2) := by simpa using hvW
    by_cases hv : v ∈ W
    · rcases hW v hv with hh | hh | hh
      · exact False.elim (hvW' hh)
      · exact False.elim (hvP hh)
      · exact hh
    · exact hcompl v hvX hv hvP
  · intro y hy
    have hne := cb_fut_ne C r hT hE hy
    refine ⟨?_, ?_⟩
    · intro hh
      rcases (hproc y).mp hh with hh | hh | hh
      · exact hne.1 (hh.trans hp)
      · exact hne.2 (hh.trans hq)
      · exact (hfut y hy).1 hh
    · intro hh
      rcases hch y hh with hh | hh | hh | hh
      · exact (hqfuture y hy).1 hh
      · exact (hfut y hy).1 (hh ▸ F.hp_mem)
      · exact (hqfuture y hy).2 hh
      · exact (hfut y hy).2 hh
  · intro y hy hh
    rcases hch y hh with hh | hh | hh | hh
    · exact ((hWx_sep y hy).1 (j + 1) (by omega)).2 (hqn ▸ hh.symm)
    · exact (hWx_sep y hy).2 (j + 1) (by omega) (hpc ▸ hh.symm)
    · exact ((hWx_sep y hy).1 j (by omega)).2 (hqo y hh).symm
    · exact hWx_ch y hy hh
  · intro x hx hxp hxq _
    rcases (hproc x).mp hx with hh | hh | hx
    · exact False.elim (hxp hh)
    · exact False.elim (hxq hh)
    by_cases hxc : x = F.pCur
    · exact Or.inl (hxc ▸ hold_charge)
    right
    intro k hk hkE hd
    by_cases hke : k = j + 2
    · subst k
      exact S.hq1_no_proc x hx (by rwa [hq])
    have hy : ivQ C r k ∈ runFutureSet C r E (j + 2) :=
      ivQ_mem_runFutureSet C r (by omega) hkE (htriTail k hk hkE)
    have hv := hcov.hcov_inner x hx hxc (Finset.mem_filter.mpr
      ⟨((mem_runFutureSet_iff C r E (j + 2)).mp hy).1, hd⟩)
    rcases Finset.mem_union.mp hv with hv | hv
    · rcases Finset.mem_union.mp hv with hv | hv
      · exact (hfut _ hy).2 hv
      · rcases (cut_mem_deferred F _).mp hv with hv | hv | hv
        · exact (hfut _ hy).1 (hv ▸ F.hp_mem)
        · exact (hqfuture _ hy).2 hv
        · rw [hs] at hv; cases hv
    · rw [hpre] at hv; cases hv


/-- Hexagon forcing includes a single clean vertex on either side of the corner. -/
theorem m5i_u5_deg6_flanks_small_sides {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {c : ℕ} {u5 : Plane}
    (hT : intTEff C r ≤ 5 * Real.pi / 6) (hc : 1 ≤ c) (hcD : c + 3 ≤ intLen C r)
    (htriL : isTriEdge M.X C (intVert C r c))
    (htriR : isTriEdge M.X C (intVert C r (c + 1)))
    (hnbs : unitNbs M.X (ivP C r (c + 1)) =
      {ivP C r c, ivP C r (c + 2), ivQ C r c, ivQ C r (c + 1), u5})
    (hne : u5 ≠ ivP C r c ∧ u5 ≠ ivP C r (c + 2) ∧
      u5 ≠ ivQ C r c ∧ u5 ≠ ivQ C r (c + 1))
    (hdeg6 : (unitNbs M.X u5).card = 6) :
    dist u5 (ivQ C r c) = 1 ∧ dist u5 (ivQ C r (c + 1)) = 1 ∧
    ∃ sL rR wTop : Plane,
      sL ∈ v10Upper C r c ∧ rR ∈ v10Upper C r (c + 1) ∧
      sL ≠ rR ∧ dist u5 sL = 1 ∧ dist u5 rR = 1 ∧
      unitNbs M.X u5 = {ivP C r (c + 1), ivQ C r c, ivQ C r (c + 1), sL, rR, wTop} := by
  classical
  have hpi := Real.pi_pos
  have hnb : u5 ∈ unitNbs M.X (ivP C r (c + 1)) := by rw [hnbs]; simp
  have huX := (Finset.mem_filter.mp hnb).1
  have hsec := corner_nb_sector C (deg3Idx C r) c hnb hne.1 hne.2.1
  have hu : u5 = ivP C r (c + 1) + uVec (cornerAngle C (deg3Idx C r) c u5) := hsec.1
  have hedge : ∀ k, ivP C r (k + 1) - ivP C r k = uVec (walkAngle C (deg3Idx C r) k) :=
    fun k => edge_uVec_eq C (deg3Idx C r) k
  have hneg : ∀ a : ℝ, uVec (a + Real.pi) = -uVec a := by
    intro a; ext i; fin_cases i <;> simp [uVec, Real.cos_add_pi, Real.sin_add_pi]
  have hlo := hsec.2.2.2.1 htriR hne.2.2.2
  have hhi := hsec.2.2.2.2 htriL hne.2.2.1
  have hsp := interval_walkAngle_span C r hT (k₁ := c) (k₂ := c + 1) (by omega) (by omega)
  have hpL : ivP C r c = ivP C r (c + 1) + uVec (walkAngle C (deg3Idx C r) c + Real.pi) := by
    rw [hneg, ← hedge c]; abel
  have hpR : ivP C r (c + 2) = ivP C r (c + 1) + uVec (walkAngle C (deg3Idx C r) (c + 1)) :=
    sub_eq_iff_eq_add'.mp (hedge (c + 1))
  have hnotL : 1 < dist u5 (ivP C r c) := by
    have hh := (one_lt_dist_add_uVec (ivP C r (c + 1))
      (x := cornerAngle C (deg3Idx C r) c u5) (y := walkAngle C (deg3Idx C r) c + Real.pi)
      (by linarith) (by linarith)).1
    rwa [← hu, ← hpL] at hh
  have hnotR : 1 < dist u5 (ivP C r (c + 2)) := by
    have hh := (one_lt_dist_add_uVec (ivP C r (c + 1))
      (x := walkAngle C (deg3Idx C r) (c + 1)) (y := cornerAngle C (deg3Idx C r) c u5)
      (by linarith) (by linarith)).1
    rwa [← hu, ← hpR, dist_comm] at hh
  have hqL : 1 < dist u5 (ivQ C r (c - 1)) :=
    corner_nb_q_left C r hT (m := c) (a := c) (a' := c + 1) hu (by linarith) hlo
      (by omega) (by omega) hhi (by omega) le_rfl (le_of_lt hnotL) (by omega)
  have hqR : 1 < dist u5 (ivQ C r (c + 2)) :=
    corner_nb_q_right C r hT (c := c + 1) (a := c) (a' := c + 1) hu (by linarith) hlo
      (by omega) hhi (by omega) (le_of_lt hnotR) (by omega) (by omega)
  have hx := m5i_deg_u5_six_hex_forcing (C := C) (r := r) (c := c + 1) (u5 := u5)
    (by omega) (by omega) hT (by simpa using htriL) htriR (by simpa using hnbs)
    (by simpa using hne) hdeg6
  simp only [Nat.add_sub_cancel] at hx
  obtain ⟨ha, _, sL, rR, wTop, hdist, hsL, hrR, _, hnbs6, hsLa, hrRa, _⟩ := hx
  have hsN : sL ∈ unitNbs M.X u5 := by rw [hnbs6]; simp
  have hrN : rR ∈ unitNbs M.X u5 := by rw [hnbs6]; simp
  obtain ⟨hsX, hsu⟩ := Finset.mem_filter.mp hsN
  obtain ⟨hrX, hru⟩ := Finset.mem_filter.mp hrN
  refine ⟨ha.1, ha.2, sL, rR, wTop, ?_, ?_, hdist.1, hsu, hru, hnbs6⟩
  · rw [v10Upper_eq hc]
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hsX, by rwa [dist_comm]⟩, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, hsL.1, ?_, hsL.2.2⟩
    · intro he; rw [he] at hsu; exact (ne_of_gt hnotL) hsu
    · intro he; rw [he] at hsu; exact (ne_of_gt hqL) hsu
  · rw [v10Upper_eq (by omega)]
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hrX, by rwa [dist_comm]⟩, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨hrR.1, ?_, ?_, ?_⟩
    · intro he; rw [he] at hru; exact (ne_of_gt hnotR) hru
    · simpa using hrR.2.1
    · intro he; rw [he] at hru; exact (ne_of_gt hqR) hru


private theorem endpoint_plainW {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false) :
    PlainW C r0 t (plainWint C r0 t ∪ cleanWx C nodeGeom r0 rule t) := by
  apply plainW_of_future hg ht hnm1
  intro y hy k hk hd
  by_cases he : k + 2 = intLen C (cycShift (numIntervals_pos C) r0 t)
  · obtain ⟨_, hye⟩ := mem_cleanWx_iff.mp hy
    have hh := dist_prev_next_ne_one C (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2))
    rw [show k + 2 = k + 1 + 1 from by omega, prev_intVert_succ, next_intVert] at hh
    exact False.elim (hh (by simpa only [ivP, ← he, hye] using hd))
  · exact False.elim ((deep_cleanWx_sep hcf ht hnm1
      (interval_p_leftDeep hg ht hnm1 (j := k + 1) (by omega)) hy).2.1 hd)

/-- An endpoint-defect prefix initializes the full merged clean run, including a non-triangular first edge.
Only the actual reserved-flank state is supplied; future freshness and ownership are derived. -/
theorem plainB_clean_run_entry {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {F0 F : Frontier M} {P : List DP13}
    (hbase : PlainBase C nodeGeom r0 rule t F0)
    (hmid : PlainMid C r0 t (plainWint C r0 t ∪ cleanWx C nodeGeom r0 rule t) F0 1 F)
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F.proc)
    (hP : SoundPool13 F P)
    (hD : 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg2 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 2)).card = 4)
    (htri : ∀ k, 1 ≤ k → k < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) k))
    (r1 : Option Plane) (hr : ∀ v, r1 = some v → v ∈ F.charged ∧ v ∉ F.proc)
    (hrFar : ∀ v, r1 = some v → dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 3) v ≠ 1) :
    ∃ (qe : ℕ) (G : RunFrontier M), qe ≤ 3 ∧ G.rCur = r1 ∧
      G.tPrev = none ∧ G.sPrev = none ∧ G.rNext = none ∧
      MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 2 ∅ G ∧
      SoundPool10 G (poolInitRunFromFrontier F.qCur.isSome false r1.isSome qe P) := by
  classical
  let r := cycShift (numIntervals_pos C) r0 t
  let D := intLen C r
  let Wx := cleanWx C nodeGeom r0 rule t
  let W := plainWint C r0 t ∪ Wx
  have hT := hg.hT_bound t ht hnm1
  have hW := endpoint_plainW hg hcf ht hnm1
  obtain ⟨qe, S, hqe, hSp, hSq, hSqn, hSr, hcov, hcompl, hownS, hPS⟩ :=
    plainB_one_clean_init hg ht hnm1 hbase hW hmid hP hown hD hdeg2
      (htri 1 (by omega) (by omega)) (htri 2 (by omega) (by omega)) r1 hr
  have hfut : ∀ y ∈ runFutureSet C r D 2, y ∉ F.proc ∧ y ∉ F.charged := by
    intro y hy
    obtain ⟨hyX, hy | hy⟩ := (mem_runFutureSet_iff C r D 2).mp hy
    · obtain ⟨k, hk, hkD, rfl⟩ := hy
      have hh := plainB_deep_fresh ht hbase hmid hyX
        (interval_p_rightDeep hg ht hnm1 (j := k) (by omega) hkD)
        (hW.hp k (by omega) hkD)
        (fun i hi hj => by
          have he : i = 1 := by omega
          subst i
          exact (interval_p_p_dist_gt_one C r (j₁ := 1) (j₂ := k) (by omega) hkD).2.2.symm)
        (fun i hi => by omega)
      exact ⟨hh.1, hh.2.1⟩
    · obtain ⟨k, hk, hkD, rfl⟩ := hy
      have hh := plainB_deep_fresh ht hbase hmid hyX
        (interval_q_rightDeep hg ht hnm1 (j := k) (by omega) hkD (htri k (by omega) hkD))
        (hW.hq k hkD (htri k (by omega) hkD))
        (fun i hi hj => by
          have he : i = 1 := by omega
          subst i
          exact (interval_p_q_dist_gt_one_right C r hT (j₁ := 1) (j₂ := k) (by omega) hkD).2.2.symm)
        (fun i hi => by omega)
      exact ⟨hh.1, hh.2.1⟩
  have hWx_sep : ∀ y ∈ Wx, (∀ k, k + 2 ≤ D → dist (ivQ C r k) y ≠ 1 ∧ ivQ C r k ≠ y) ∧
      (∀ k, k ≤ D → ivP C r k ≠ y) := by
    intro y hy
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · by_cases hk0 : k = 0
      · subst k
        have hA := deep_cleanWx_sep hcf ht hnm1
          (interval_p_leftDeep hg ht hnm1 (j := 0) (by omega)) hy
        have hB := deep_cleanWx_sep hcf ht hnm1
          (interval_p_leftDeep hg ht hnm1 (j := 1) (by omega)) hy
        obtain ⟨_, hye⟩ := mem_cleanWx_iff.mp hy
        refine ⟨?_, fun he => ?_⟩
        · rw [hye]
          exact interval_phantom_apex_sep C r hT (c := 0) (by dsimp [r]; omega)
            (by rw [dist_comm, ← hye]; exact hA.1) (by rw [dist_comm, ← hye]; exact hB.1)
        · have hd := (ivQ_dists C r 0).1
          rw [he] at hd
          exact hA.2.1 hd
      · exact (deep_cleanWx_sep hcf ht hnm1
          (interval_q_leftDeep hg ht hnm1 (j := k) hk (htri k (by omega) (by dsimp [D, r] at hk; omega))) hy).2
    · obtain ⟨_, hye⟩ := mem_cleanWx_iff.mp hy
      rw [hye]
      exact ivP_ne C r (by dsimp [D, r] at hk; omega) le_rfl

  have hWx_ch : ∀ y ∈ Wx, y ∉ F.charged := by
    intro y hy hc
    obtain ⟨hnext, hye⟩ := mem_cleanWx_iff.mp hy
    have hyf : y ∈ futureSelSet C (winBaseIdx C r0 rule.la)
        (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes)
        (blockOf rule.la (t + 1)) := by
      rw [hye]
      apply (mem_futureSelSet_iff C _ _ _ _).mpr
      exact ⟨C.mem_X _, _, hnext, .p1, by rw [blockOf_succ], mx_next_p1 ht hnext⟩
    have hyd : dist (C.poly.v (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)))) y = 1 := by
      rw [hye]
      have he : intVert C r D = deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)) := by
        dsimp [D]; rw [intVert_last, cycNext_eq_cycShift_one, cycShift_add]
      rw [← he]
      have hh := C.edge_dist_one (intVert C r D)
      rwa [next_intVert] at hh
    rcases hmid.hch y hc with hh | hh | hh | hh | hh
    · exact hbase.hjunc y hh hyf hyd
    · rw [hbase.hq_none] at hh; cases hh.1
    · exact hh.2 (Finset.mem_union_right _ hy)
    · obtain ⟨k, hk, he⟩ := hh
      exact (hWx_sep y hy).2 k (by dsimp [D]; omega) he.symm
    · obtain ⟨k, hk, _⟩ := hh; omega
  have hq1nc : ivQ C r 1 ∉ F.charged := by
    have hh := plainB_step_core hg ht hnm1 hbase hW (k := 0) (by omega) hmid
      (fun _ _ => (ivQ_succ_dist_ge_one C r hT (j := 0) (by dsimp [r]; omega)).2)
    exact (hh.2.2.2.2.2.1 (htri 1 (by omega) (by omega))).2.1
  have hch0 : initStep1Charged F S.qNew false r1.isSome =
      insert S.qNew (insert F.pCur (insOpt F.qCur F.charged)) := by
    unfold initStep1Charged
    rw [hmid.hs]
    cases r1 <;> rfl
  have hclosed : ∀ v, (v = S.qNew ∨ v = F.pCur ∨ F.qCur = some v ∨ v ∈ F.charged) →
      v ∈ S.nextFrontier.charged ∪ runDeferred S.nextFrontier := by
    intro v hv
    by_cases hr0 : S.r1 = some v
    · exact Finset.mem_union_right _ ((mem_runDeferred_iff S.nextFrontier v).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr0))))))
    · apply Finset.mem_union_left
      change v ∈ initStep1Charged F S.qNew false r1.isSome \ insOpt S.r1 ∅
      rw [hch0]
      exact Finset.mem_sdiff.mpr ⟨by simpa only [Finset.mem_insert, mem_insOpt_iff] using hv,
        by simpa only [mem_insOpt_iff, Finset.notMem_empty, or_false] using hr0⟩
  have hclosed_proc : ∀ v, (v = S.qNew ∨ v = F.pCur) → v ∈ S.nextFrontier.charged := by
    intro v hv
    have hh := hclosed v (hv.elim Or.inl (Or.inr ∘ Or.inl))
    rcases Finset.mem_union.mp hh with hh | hh
    · exact hh
    · rcases (mem_runDeferred_iff S.nextFrontier v).mp hh with he | he | he | he | he | he
      · rcases hv with rfl | rfl
        · exact False.elim (S.hp1_fresh.2.2.1 he.symm)
        · exact False.elim (S.hp1_fresh.1 (by change F.pCur = S.p1 at he; rw [← he]; exact F.hp_mem))
      · rcases hv with rfl | rfl
        · exact False.elim (S.hq1_fresh.2.2.2.1 he.symm)
        · exact False.elim (S.hq1_fresh.1 (by change F.pCur = S.q1 at he; rw [← he]; exact F.hp_mem))
      · cases he
      · cases he
      · have hrC := (hr v (hSr ▸ he)).1
        rcases hv with rfl | rfl
        · exact False.elim (hq1nc (hSqn ▸ hrC))
        · exact False.elim (F.hp_not_ch hrC)
      · cases he
  have hWred : ∀ v ∈ W, v ∈ Wx ∪ runFutureSet C r D 2 ∨
      v ∈ S.nextFrontier.proc ∨ v ∈ S.nextFrontier.charged ∪ runDeferred S.nextFrontier := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · rcases mem_plainWint.mp hv with ⟨k, hkD, rfl⟩ | ⟨k, hkD, htk, rfl⟩
      · by_cases hk : 2 < k
        · exact Or.inl (Finset.mem_union_right _ (ivP_mem_runFutureSet C r hk hkD))
        have hc : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases hc with rfl | rfl | rfl
        · apply Or.inr ∘ Or.inr
          apply hclosed
          right; right; right
          have hh := hmid.hcov.hpPrev_ch
          simpa only [prev_intVert_succ] using hh
        · exact Or.inr (Or.inr (hclosed _ (Or.inr (Or.inl hmid.hcov.hpCur.symm))))
        · exact Or.inr (Or.inl (by have hh : S.p1 ∈ S.nextFrontier.proc := S.nextFrontier.hp_mem; rw [hSp] at hh; exact hh))
      · by_cases hk : 2 < k
        · exact Or.inl (Finset.mem_union_right _ (ivQ_mem_runFutureSet C r hk hkD htk))
        have hc : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases hc with rfl | rfl | rfl
        · exact Or.inr (Or.inr (hclosed _ (Or.inr (Or.inr (Or.inl (hmid.hq_some 0 rfl htk))))))
        · exact Or.inr (Or.inr (hclosed _ (Or.inl hSqn.symm)))
        · exact Or.inr (Or.inl (by have hh : S.q1 ∈ S.nextFrontier.proc := S.nextFrontier.hq_mem; rw [hSq] at hh; exact hh))
    · exact Or.inl (Finset.mem_union_left _ hv)
  have hnbs : unitNbs M.X S.p1 ⊆ insert (ivP C r 3) (insert S.q1 S.nextFrontier.charged) := by
    have hh := (deg4_tri_tri_unitNbs C (intVert C r 2) hdeg2
      (by rw [prev_intVert_succ]; exact htri 1 (by omega) (by omega)) (htri 2 (by omega) (by omega))).2.2.2.2.2.2.2
    rw [prev_intVert_succ, next_intVert] at hh
    intro v hv
    rw [hSp] at hv
    rw [hh] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with he | he | he | he
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (hclosed_proc v (Or.inr (he.trans hmid.hcov.hpCur.symm))))
    · exact Finset.mem_insert.mpr (Or.inl he)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (hclosed_proc v (Or.inl (he.trans hSqn.symm))))
    · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl (he.trans hSq.symm)))
  have hcore := mergedTCore_of_endpoint_init C r hT (j := 0) hD le_rfl S hmid.hcov hmid.hpre hmid.hs
    hSp hSq hSqn (fun k hk0 hk => htri k (by omega) hk) hcov hcompl hWred hnbs hfut
    (fun v hv => ⟨fun hvW => hWx_ch v hvW (hr v (hSr ▸ hv)).1,
      fun hvf => (hfut v hvf).2 (hr v (hSr ▸ hv)).1, hrFar v (hSr ▸ hv)⟩) hWx_sep hWx_ch
  exact ⟨qe, S.nextFrontier, hqe, hSr, rfl, rfl, rfl, ⟨hcore, by rw [← blockOf_succ]; exact hownS⟩, hPS⟩


/-- The actual first upper flank is already charged and unprocessed after an endpoint prefix. -/
theorem plainB_initial_flank_reserved {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {F0 F : Frontier M} (hbase : PlainBase C nodeGeom r0 rule t F0)
    (hmid : PlainMid C r0 t (plainWint C r0 t ∪ cleanWx C nodeGeom r0 rule t) F0 1 F)
    (hD : 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (htri2 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) 2))
    {v : Plane} (hv : v ∈ v10Upper C (cycShift (numIntervals_pos C) r0 t) 2) :
    v ∈ F.charged ∧ v ∉ F.proc := by
  classical
  let r := cycShift (numIntervals_pos C) r0 t
  have hT := hg.hT_bound t ht hnm1
  have hv0 := hv
  rw [v10Upper_eq (by omega)] at hv0
  obtain ⟨hvn, hvnot⟩ := Finset.mem_sdiff.mp hv0
  obtain ⟨hvX, hvd⟩ := Finset.mem_filter.mp hvn
  have hnot : v ≠ ivP C r 2 ∧ v ≠ ivP C r 3 ∧ v ≠ ivQ C r 1 ∧ v ≠ ivQ C r 3 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hvnot
  have hpsep : ∀ k, k ≤ intLen C r → v ≠ ivP C r k := by
    intro k hk he
    by_cases hk1 : k ≤ 1
    · have hh := interval_p_q_dist_gt_one_right C r hT (j₁ := k) (j₂ := 2) (by omega) (by dsimp [r]; omega)
      exact hh.2.1 (by simpa only [he, dist_comm] using hvd)
    by_cases hk2 : k = 2
    · subst k; exact hnot.1 he
    by_cases hk3 : k = 3
    · subst k; exact hnot.2.1 he
    exact (interval_p_q_dist_gt_one_left C r hT (j₁ := 2) (j₂ := k) (by omega) hk).2.1
      (by simpa only [he] using hvd)
  have hqsep : ∀ k, k < intLen C r → v ≠ ivQ C r k := by
    intro k hk he
    by_cases hk0 : k = 0
    · subst k
      exact (interval_q_q_dist_gt_one C r hT (j₁ := 0) (j₂ := 2) (by omega) (by dsimp [r]; omega)).2.1
        (by simpa only [he, dist_comm] using hvd)
    by_cases hk1 : k = 1
    · subst k; exact hnot.2.2.1 he
    by_cases hk2 : k = 2
    · subst k; rw [he, dist_self] at hvd; norm_num at hvd
    by_cases hk3 : k = 3
    · subst k; exact hnot.2.2.2 he
    exact (interval_q_q_dist_gt_one C r hT (j₁ := 2) (j₂ := k) (by omega) hk).2.1
      (by simpa only [he] using hvd)
  have hvW : v ∉ plainWint C r0 t ∪ cleanWx C nodeGeom r0 rule t := by
    intro hh
    rcases Finset.mem_union.mp hh with hh | hh
    · rcases mem_plainWint.mp hh with ⟨k, hk, he⟩ | ⟨k, hk, _, he⟩
      · exact hpsep k hk he
      · exact hqsep k hk he
    · exact (deep_cleanWx_sep hcf ht hnm1
        (interval_q_leftDeep hg ht hnm1 (j := 2) (by omega) htri2) hh).2.1 hvd
  have hvproc : v ∉ F.proc := by
    intro hh
    rcases hmid.hproc v hh with hh | ⟨k, hk1, hk2, he⟩
    · have hdeep := hbase.hdeep (blockOf_lt_length nodeGeom ht) (ivQ_mem_X C r htri2)
        (interval_q_rightDeep hg ht hnm1 (j := 2) (by omega) (by omega) htri2)
      exact (hdeep.2 v hh).2.1 (by simpa only [dist_comm] using hvd)
    · exact hpsep k (by dsimp [r]; omega) he
  refine ⟨?_, hvproc⟩
  rcases Finset.mem_union.mp (hmid.hcompl v hvX hvW hvproc) with hh | hh
  · exact hh
  · rcases (cut_mem_deferred F v).mp hh with hh | hh | hh
    · exact False.elim (hvproc (hh ▸ F.hp_mem))
    · have he := (hmid.hcov.hq_tri v hh).2
      rw [prev_intVert_succ] at he
      exact False.elim (hqsep 0 (by dsimp [r]; omega) he)
    · rw [hmid.hs] at hh; cases hh

/-- Exact A5 entry from M1 followed by initialization of an arbitrary first clean flank. -/
theorem a5_from_m1_merged_entry {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = true)
    (hD : 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card ≤ 5)
    (hdeg2 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 2)).card = 4)
    (htri : ∀ k, k < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) k))
    {Fm : M1OutFrontier M} {P : List DP14} {em_in : ℕ}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P) (hinv : WinInv2 C nodeGeom r0 rule em_in t (.m1 Fm))
    (r1 : Option Plane)
    (hr : ∀ v, r1 = some v → v ∈ v10Upper C (cycShift (numIntervals_pos C) r0 t) 2 ∧
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 3) v ≠ 1) :
    ∃ (qe : ℕ) (G : RunFrontier M), qe ≤ 3 ∧ G.rCur = r1 ∧
      G.tPrev = none ∧ G.sPrev = none ∧ G.rNext = none ∧
      MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 2 ∅ G ∧
      SoundPool10 G (poolInitRunFromFrontier true false r1.isSome qe (poolStepA5FromM1 P)) := by
  obtain ⟨F1, hb, hm, ho, hP1⟩ := a5_from_m1_plainMid_exact hg hcf ht hnm1 ht0 (by omega)
    hcov hP hinv (endpoint_plainW hg hcf ht hnm1) hdeg1 (htri 1 (by omega))
  obtain ⟨qe, G, hqe, hGr, hGt, hGs, hGn, hG, hPG⟩ := plainB_clean_run_entry hg hcf ht hnm1 hb hm ho hP1 hD hdeg2 (fun k _ hk => htri k hk) r1
    (fun v hv => plainB_initial_flank_reserved hg hcf ht hnm1 hb hm hD (htri 2 (by omega)) (hr v hv).1)
    (fun v hv => (hr v hv).2)
  have hq : F1.qCur.isSome = true := by rw [hm.hq_some 0 rfl (htri 0 (by omega))]; rfl
  exact ⟨qe, G, hqe, hGr, hGt, hGs, hGn, hG, by rwa [hq] at hPG⟩


/-- Forgetting the old live apex in base bookkeeping preserves a triangular plain prefix. -/
theorem plainBase_of_std_tri_prefix {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    {t : ℕ} {F0 F : Frontier M} {W : Finset Plane} {j : ℕ}
    (hpre : PreBodyStd C nodeGeom r0 rule t F0)
    (htri0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) 0))
    (hmid : PlainMid C r0 t W F0 j F) :
    ∃ B : Frontier M, PlainBase C nodeGeom r0 rule t B ∧ PlainMid C r0 t W B j F := by
  let B : Frontier M := { F0 with
    qCur := none
    hq_sub := fun _ h => by cases h
    hqs_ne := fun _ _ h => by cases h }
  have hb : PlainBase C nodeGeom r0 rule t B :=
    { hpCur := hpre.hcov.hpCur
      hq_none := rfl
      hdeep := hpre.hdeep
      hpNext := hpre.hpNext_fr.2.2
      hjunc := by
        intro v hv hfut _
        exact Finset.disjoint_left.mp hpre.hdisj hv
          (futureSelSet_anti C _ _ _ (by rw [blockOf_succ]; omega) hfut) }
  refine ⟨B, hb, hmid.hcov, hmid.hs, hmid.hpre, hmid.hq_some, hmid.hproc, ?_, hmid.hcompl⟩
  intro v hv
  rcases hmid.hch v hv with hh | hh | hh | hh | hh
  · exact Or.inl hh
  · exact False.elim (hh.2 htri0)
  · exact Or.inr (Or.inr (Or.inl hh))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hh)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hh)))

/-- Exact A5 entry from a prepared standard frontier into its merged clean run. -/
theorem a5_std_merged_entry {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hD : 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card ≤ 5)
    (hdeg2 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 2)).card = 4)
    (htri : ∀ k, k < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) k))
    {F : Frontier M} {P : List DP13} (hpre : PreBodyStd C nodeGeom r0 rule t F)
    (hP : SoundPool13 F P) (hs : F.sCur = none)
    (r1 : Option Plane)
    (hr : ∀ v, r1 = some v → v ∈ v10Upper C (cycShift (numIntervals_pos C) r0 t) 2 ∧
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 3) v ≠ 1) :
    ∃ (qe : ℕ) (G : RunFrontier M), qe ≤ 3 ∧ G.rCur = r1 ∧
      G.tPrev = none ∧ G.sPrev = none ∧ G.rNext = none ∧
      MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 2 ∅ G ∧
      SoundPool10 G (poolInitRunFromFrontier true false r1.isSome qe
        (poolStepPlain13 1 true F.qCur.isSome F.qCur.isSome P)) := by
  have he : ∀ k, k < intLen C (cycShift (numIntervals_pos C) r0 t) →
      ((fun _ : ℕ => true) k = true ↔ isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) k)) :=
    fun k hk => ⟨fun _ => htri k hk, fun _ => rfl⟩
  obtain ⟨F1, hm, ho, hP1⟩ := left_defect_step0_std hg ht hnm1 (by omega) hpre hP hs
    F.qCur.isSome rfl (endpoint_plainW hg hcf ht hnm1) he 1
    (plainK_ext_le (hg.hT_bound t ht hnm1) he (k := 0) (by omega) (by simpa using hdeg1))
  obtain ⟨B, hb, hmB⟩ := plainBase_of_std_tri_prefix hpre (htri 0 (by omega)) hm
  obtain ⟨qe, G, hqe, hGr, hGt, hGs, hGn, hG, hPG⟩ :=
    plainB_clean_run_entry hg hcf ht hnm1 hb hmB ho hP1 hD hdeg2 (fun k _ hk => htri k hk) r1
      (fun v hv => plainB_initial_flank_reserved hg hcf ht hnm1 hb hmB hD (htri 2 (by omega)) (hr v hv).1)
      (fun v hv => (hr v hv).2)
  have hq : F1.qCur.isSome = true := by rw [hm.hq_some 0 rfl (htri 0 (by omega))]; rfl
  refine ⟨qe, G, hqe, hGr, hGt, hGs, hGn, hG, ?_⟩
  simpa only [hq, Bool.and_true] using hPG


private theorem corner_mem_paretoMap {α β : Type} {leB : β → β → Bool} {f : α → β}
    {P : List α} {y : β} (hy : y ∈ paretoMap leB f P) : ∃ d ∈ P, y = f d := by
  unfold paretoMap at hy
  have hadd : ∀ (acc : List β) (z : β), y ∈ paretoAdd leB acc z → y ∈ acc ∨ y = z := by
    intro acc z hh
    unfold paretoAdd at hh
    split_ifs at hh
    · exact Or.inl hh
    · rcases List.mem_cons.mp hh with hh | hh
      · exact Or.inr hh
      · exact Or.inl (List.mem_filter.mp hh).1
  have hfold : ∀ (xs : List α) (acc : List β),
      y ∈ xs.foldl (fun a d => paretoAdd leB a (f d)) acc → y ∈ acc ∨ ∃ d ∈ xs, y = f d := by
    intro xs
    induction xs with
    | nil => intro acc hh; exact Or.inl hh
    | cons d tl ih =>
      intro acc hh
      rcases ih _ hh with hh | ⟨d', hd', he⟩
      · rcases hadd _ _ hh with hh | hh
        · exact Or.inl hh
        · exact Or.inr ⟨d, List.mem_cons_self .., hh⟩
      · exact Or.inr ⟨d', List.mem_cons_of_mem d hd', he⟩
  exact (hfold P [] hy).resolve_left (by simp)

private theorem chargeXp_sound_mono {M : MinimalCounterexample19_72} {F : Frontier M}
    {x y : DP13} (n : ℕ) (hle : DP13.leBool x y = true)
    (hy : SoundDP13 F (y.chargeXp n)) : SoundDP13 F (x.chargeXp n) := by
  intro st hact
  have hc := DP13.le_of_leBool hle st
  have hxy : (x.chargeXp n).get st ≤ (y.chargeXp n).get st := by
    by_cases hn : n = 0
    · simpa [DP13.chargeXp, hn] using hc
    have hx : ¬ x.get st ≤ NEG := by
      intro hh
      simp [DP13.chargeXp, hn, DP13.get_ofFn, hh] at hact
    have hy0 : ¬ y.get st ≤ NEG := by omega
    simp only [DP13.chargeXp, beq_iff_eq, hn, ↓reduceIte, DP13.get_ofFn, hx, hy0]
    split_ifs <;> omega
  obtain ⟨T, pre, hsub, hp, hi, hn, hxp, hcp, hcq, hcs, hw, hscore⟩ := hy st (lt_of_lt_of_le hact hxy)
  exact ⟨T, pre, hsub, hp, hi, hn, hxp, hcp, hcq, hcs, hw, le_trans hxy hscore⟩

/-- Separate Pareto pruning of M1 closure and junction charging preserves the fused proof. -/
theorem soundPool_chargeXp_after_close {M : MinimalCounterexample19_72} {F : Frontier M}
    {P : List DP14} (n : ℕ)
    (hP : SoundPool13 F (paretoMap DP13.leBool (fun d => (closeM1NonTri d).chargeXp n) P)) :
    SoundPool13 F (DPEval.poolChargeXp13 n (poolCloseM1NonTri P)) := by
  obtain ⟨d, hd, hs⟩ := hP
  obtain ⟨d0, hd0, rfl⟩ := corner_mem_paretoMap hd
  have hQ : ∃ x ∈ poolCloseM1NonTri P, SoundDP13 F (x.chargeXp n) :=
    soundPool_paretoMap (SA := fun x : DP14 => x = d0) (SB := fun x : DP13 => SoundDP13 F (x.chargeXp n))
      (fun _ _ h hS => chargeXp_sound_mono n h hS) (fun _ h => by subst h; exact hs) ⟨d0, hd0, rfl⟩
  exact soundPool_paretoMap (fun _ _ h hS => SoundDP13.mono_leBool h hS) (fun _ h => h) hQ

/-- The certified non-triangular M1 preparation uses the two explicitly pruned pools. -/
theorem ant_from_m1_prepare_exact {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = false)
    {Fm : M1OutFrontier M} {P : List DP14} {em_in : ℕ}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P) (hinv : WinInv2 C nodeGeom r0 rule em_in t (.m1 Fm)) :
    ∃ F : Frontier M, F.qCur = none ∧ F.sCur = none ∧
      PreBodyStd C nodeGeom r0 rule t F ∧
      SoundPool13 F (DPEval.poolChargeXp13 1 (poolCloseM1NonTri P)) := by
  obtain ⟨F, _, _, hq, hs, hPF, hpre⟩ := preBodyStd_of_winInv_m1 hg hcf ht hnm1 ht0 hcov hP hinv.hinv
  exact ⟨F, hq, hs, hpre, soundPool_chargeXp_after_close 1 hPF⟩

private theorem plainBase_of_std_qNone {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    {t : ℕ} {F : Frontier M} (hpre : PreBodyStd C nodeGeom r0 rule t F) (hq : F.qCur = none) :
    PlainBase C nodeGeom r0 rule t F :=
  { hpCur := hpre.hcov.hpCur
    hq_none := hq
    hdeep := hpre.hdeep
    hpNext := hpre.hpNext_fr.2.2
    hjunc := by
      intro v hv hfut _
      exact Finset.disjoint_left.mp hpre.hdisj hv
        (futureSelSet_anti C _ _ _ (by rw [blockOf_succ]; omega) hfut) }

/-- The Ant prefix with no incoming live apex enters the clean run with the exact pool. -/
theorem ant_std_qNone_merged_entry {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = false)
    (hD : 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card ≤ 4)
    (hdeg2 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 2)).card = 4)
    (htri : ∀ k, 1 ≤ k → k < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) k))
    {F : Frontier M} {P : List DP13} (hpre : PreBodyStd C nodeGeom r0 rule t F)
    (hP : SoundPool13 F P) (hq : F.qCur = none) (hs : F.sCur = none)
    (r1 : Option Plane)
    (hr : ∀ v, r1 = some v → v ∈ v10Upper C (cycShift (numIntervals_pos C) r0 t) 2 ∧
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 3) v ≠ 1) :
    ∃ (qe : ℕ) (G : RunFrontier M), qe ≤ 3 ∧ G.rCur = r1 ∧
      G.tPrev = none ∧ G.sPrev = none ∧ G.rNext = none ∧
      MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 2 ∅ G ∧
      SoundPool10 G (poolInitRunFromFrontier false false r1.isSome qe
        (poolStepPlain13 1 false false false P)) := by
  classical
  let e : ℕ → Bool := fun k => decide (k ≠ 0)
  have hnt : ¬ isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) 0) := by
    rw [intVert_zero]; exact (hg.hmatch t ht).2.2.2.2.2.2.1 ht0 hnm1
  have he : ∀ k, k < intLen C (cycShift (numIntervals_pos C) r0 t) →
      (e k = true ↔ isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) k)) := by
    intro k hk
    by_cases hk0 : k = 0
    · subst k; simp [e, hnt]
    · simp [e, hk0, htri k (by omega) hk]
  obtain ⟨F1, hm, ho, hP1⟩ := left_defect_step0_std hg ht hnm1 (by omega) hpre hP hs
    false (by rw [hq]; rfl) (endpoint_plainW hg hcf ht hnm1) he 1
    (plainK_ext_le (hg.hT_bound t ht hnm1) he (k := 0) (by omega) (by simpa [e] using hdeg1))
  have hb := plainBase_of_std_qNone hpre hq
  obtain ⟨qe, G, hqe, hGr, hGt, hGs, hGn, hG, hPG⟩ :=
    plainB_clean_run_entry hg hcf ht hnm1 hb hm ho hP1 hD hdeg2 htri r1
      (fun v hv => plainB_initial_flank_reserved hg hcf ht hnm1 hb hm hD (htri 2 (by omega) (by omega)) (hr v hv).1)
      (fun v hv => (hr v hv).2)
  have hq1 : F1.qCur = none := by
    cases hh : F1.qCur with
    | none => rfl
    | some q =>
      have htr := (hm.hcov.hq_tri q hh).1
      rw [prev_intVert_succ] at htr
      exact False.elim (hnt htr)
  refine ⟨qe, G, hqe, hGr, hGt, hGs, hGn, hG, ?_⟩
  simpa [hq1, e] using hPG

/-- Non-triangular M1 preparation and the Ant clean-run entry compose with the exact v9 pool. -/
theorem ant_from_m1_merged_entry {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = false)
    (hD : 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card ≤ 4)
    (hdeg2 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 2)).card = 4)
    (htri : ∀ k, 1 ≤ k → k < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) k))
    {Fm : M1OutFrontier M} {P : List DP14} {em_in : ℕ}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P) (hinv : WinInv2 C nodeGeom r0 rule em_in t (.m1 Fm))
    (r1 : Option Plane)
    (hr : ∀ v, r1 = some v → v ∈ v10Upper C (cycShift (numIntervals_pos C) r0 t) 2 ∧
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 3) v ≠ 1) :
    ∃ (qe : ℕ) (G : RunFrontier M), qe ≤ 3 ∧ G.rCur = r1 ∧
      G.tPrev = none ∧ G.sPrev = none ∧ G.rNext = none ∧
      MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 2 ∅ G ∧
      SoundPool10 G (poolInitRunFromFrontier false false r1.isSome qe
        (poolStepPlain13 1 false false false (DPEval.poolChargeXp13 1 (poolCloseM1NonTri P)))) := by
  obtain ⟨F, hq, hs, hpre, hPF⟩ := ant_from_m1_prepare_exact hg hcf ht hnm1 ht0 hcov hP hinv
  exact ant_std_qNone_merged_entry hg hcf ht hnm1 ht0 hD hdeg1 hdeg2 htri hpre hPF hq hs r1 hr


/-- Closing the old-apex bookkeeping supplies a plain base for a non-triangular prefix. -/
theorem plainBase_of_std_nt_prefix {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = false)
    (hD : 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    {F0 F : Frontier M} {W : Finset Plane} {j : ℕ}
    (hpre : PreBodyStd C nodeGeom r0 rule t F0) (hmid : PlainMid C r0 t W F0 j F) :
    ∃ B : Frontier M, PlainBase C nodeGeom r0 rule t B ∧ PlainMid C r0 t W B j F := by
  classical
  let B : Frontier M := { F0 with
    charged := insOpt F0.qCur F0.charged
    hcharged_sub := insOpt_subset F0.hcharged_sub (fun q hq => (F0.hq_sub q hq).1)
    hp_not_ch := notMem_insOpt F0.hp_not_ch (fun q hq he => (F0.hq_sub q hq).2.1 (he ▸ F0.hp_mem))
    qCur := none
    sCur := none
    hq_sub := fun _ h => by cases h
    hs_sub := fun _ h => by cases h
    hqs_ne := fun _ _ h => by cases h }
  have hb : blockOf rule.la t < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length :=
    blockOf_lt_length nodeGeom ht
  have ht0b : ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'hb).t0 = false := by
    rw [ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht]; exact ht0
  have hbase : PlainBase C nodeGeom r0 rule t B := by
    refine ⟨hpre.hcov.hpCur, rfl, ?_, hpre.hpNext_fr.2.2, ?_⟩
    · intro hb' y hyX hy
      have hh := hpre.hdeep hb' hyX hy
      refine ⟨?_, hh.2⟩
      intro hc
      rcases mem_insOpt_iff.mp hc with hc | hc
      · exact (hpre.hq_deep hb ht0b y hc hy).2.2 rfl
      · exact hh.1 hc
    · intro y hc hfut hd
      rcases mem_insOpt_iff.mp hc with hc | hc
      · have hh := (hpre.hq_deep hb ht0b y hc
          (interval_p_rightDeep hg ht hnm1 hD le_rfl)).2.1
        rw [intVert_last, cycNext_eq_cycShift_one, cycShift_add] at hh
        exact hh (by simpa only [dist_comm] using hd)
      · exact Finset.disjoint_left.mp hpre.hdisj hc
          (futureSelSet_anti C _ _ _ (by rw [blockOf_succ]; omega) hfut)
  refine ⟨B, hbase, hmid.hcov, hmid.hs, hmid.hpre, hmid.hq_some, hmid.hproc, ?_, hmid.hcompl⟩
  intro v hv
  rcases hmid.hch v hv with hh | hh | hh | hh | hh
  · exact Or.inl (mem_insOpt_iff.mpr (Or.inr hh))
  · exact Or.inl (mem_insOpt_iff.mpr (Or.inl hh.1))
  · exact Or.inr (Or.inr (Or.inl hh))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hh)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hh)))

/-- Exact Ant entry with either incoming live-apex state. -/
theorem ant_std_merged_entry {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = false)
    (hD : 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card ≤ 4)
    (hdeg2 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 2)).card = 4)
    (htri : ∀ k, 1 ≤ k → k < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) k))
    {F : Frontier M} {P : List DP13} (hpre : PreBodyStd C nodeGeom r0 rule t F)
    (hP : SoundPool13 F P) (hs : F.sCur = none)
    (r1 : Option Plane)
    (hr : ∀ v, r1 = some v → v ∈ v10Upper C (cycShift (numIntervals_pos C) r0 t) 2 ∧
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 3) v ≠ 1) :
    ∃ (qe : ℕ) (G : RunFrontier M), qe ≤ 3 ∧ G.rCur = r1 ∧
      G.tPrev = none ∧ G.sPrev = none ∧ G.rNext = none ∧
      MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 2 ∅ G ∧
      SoundPool10 G (poolInitRunFromFrontier false false r1.isSome qe
        (poolStepPlain13 1 false F.qCur.isSome false P)) := by
  classical
  let e : ℕ → Bool := fun k => decide (k ≠ 0)
  have hnt : ¬ isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) 0) := by
    rw [intVert_zero]; exact (hg.hmatch t ht).2.2.2.2.2.2.1 ht0 hnm1
  have he : ∀ k, k < intLen C (cycShift (numIntervals_pos C) r0 t) →
      (e k = true ↔ isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) k)) := by
    intro k hk
    by_cases hk0 : k = 0
    · subst k; simp [e, hnt]
    · simp [e, hk0, htri k (by omega) hk]
  obtain ⟨F1, hm, ho, hP1⟩ := left_defect_step0_std hg ht hnm1 (by omega) hpre hP hs
    F.qCur.isSome rfl (endpoint_plainW hg hcf ht hnm1) he 1
    (plainK_ext_le (hg.hT_bound t ht hnm1) he (k := 0) (by omega) (by simpa [e] using hdeg1))
  obtain ⟨B, hb, hmB⟩ := plainBase_of_std_nt_prefix hg ht hnm1 ht0 (by omega) hpre hm
  obtain ⟨qe, G, hqe, hGr, hGt, hGs, hGn, hG, hPG⟩ :=
    plainB_clean_run_entry hg hcf ht hnm1 hb hmB ho hP1 hD hdeg2 htri r1
      (fun v hv => plainB_initial_flank_reserved hg hcf ht hnm1 hb hmB hD (htri 2 (by omega) (by omega)) (hr v hv).1)
      (fun v hv => (hr v hv).2)
  have hq1 : F1.qCur = none := by
    cases hh : F1.qCur with
    | none => rfl
    | some q =>
      have htr := (hm.hcov.hq_tri q hh).1
      rw [prev_intVert_succ] at htr
      exact False.elim (hnt htr)
  refine ⟨qe, G, hqe, hGr, hGt, hGs, hGn, hG, ?_⟩
  simpa [hq1, e] using hPG



/-- An exact endpoint entry and any certified clean-run continuation close into WinInv2.
The continuation is solely a clean-run invariant/pool transformer. -/
theorem endpoint_clean_tail_bridge {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {m : ℕ} (hlen : m + 2 = intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1))).card = 4)
    (htri0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) m))
    (htri1 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 1)))
    (initP : ℕ → List DP10) (Q : List DP10) (r1 sM : Option Plane)
    (M_ge_2 has_R_Mm1 has_L_M tau st3 : Bool)
    (hentry : ∃ (qe : ℕ) (G : RunFrontier M), qe ≤ 3 ∧ G.rCur = r1 ∧
      G.tPrev = none ∧ G.sPrev = none ∧ G.rNext = none ∧
      MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 2 ∅ G ∧
      SoundPool10 G (initP qe))
    (hclean : ∀ (qe : ℕ) (G : RunFrontier M), qe ≤ 3 → G.rCur = r1 →
      G.tPrev = none → G.sPrev = none → G.rNext = none →
      MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 2 ∅ G →
      SoundPool10 G (initP qe) →
      ∃ H : RunFrontier M,
        MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) m ∅ H ∧
        SoundPool10 H Q ∧ H.tPrev.isSome = tau ∧
        H.sPrev.isSome = (M_ge_2 && has_R_Mm1 && !tau) ∧ H.rCur.isSome = (has_L_M && !tau) ∧
        ∀ v, sM = some v → v ∈ H.charged ∧ v ∉ H.proc ∧
          v ≠ ivP C (cycShift (numIntervals_pos C) r0 t) (m + 3) ∧
          dist (ivQ C (cycShift (numIntervals_pos C) r0 t) m) v = 1) :
    ∃ F : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F) ∧
      SoundJuncPool (.std F) (.std
        (poolExtractRunToFrontier M_ge_2 has_R_Mm1 sM.isSome has_L_M tau st3 false 0 Q)) ∧
      WinInv2 C nodeGeom r0 rule 0 (t + 1) (.std F) := by
  obtain ⟨qe, G, hqe, hr, hGt, hGs, hGn, hG, hPG⟩ := hentry
  obtain ⟨H, hH, hPH, hHt, hHs, hHr, hS⟩ := hclean qe G hqe hr hGt hGs hGn hG hPG
  obtain ⟨F, hF, hPF, hinv⟩ := mergedT_extract_std_gen hg hcf ht hnm1 hH hPH hlen.symm rfl
    hdeg htri0 htri1 sM false hS M_ge_2 has_R_Mm1 has_L_M st3
    (by rwa [hHt]) (by rwa [hHt]) (em_out := 0) (by decide) (fun _ => Or.inl rfl)
  exact ⟨F, hF, by rwa [hHt] at hPF, hinv⟩

/-- Exact three-edge plain endpoint bridge, including all short endpoint-defect flag patterns. -/
theorem endpoint_three_std_exact {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hD : intLen C (cycShift (numIntervals_pos C) r0 t) = 3)
    {F : Frontier M} {P : List DP13} (hpre : PreBodyStd C nodeGeom r0 rule t F)
    (hP : SoundPool13 F P) (hs : F.sCur = none)
    (e : ℕ → Bool) (he : ∀ k, k < 3 → (e k = true ↔
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) k)))
    (a b : ℕ)
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card ≤
      a + 2 + (e 0).toNat + (e 1).toNat)
    (hdeg2 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 2)).card ≤
      b + 2 + (e 1).toNat + (e 2).toNat) :
    ∃ G : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) (e 2) (.std G) ∧
      SoundJuncPool (.std G) (.std (poolStepPlain13 0 (e 2) (e 1) false
        (poolStepPlain13 b (e 1) (e 0) false
          (poolStepPlain13 a (e 0) F.qCur.isSome (F.qCur.isSome && e 0) P)))) ∧
      WinInv2 C nodeGeom r0 rule 0 (t + 1) (.std G) := by
  classical
  let ext : ℕ → ℕ := fun k => if k = 1 then a else b
  have hT := hg.hT_bound t ht hnm1
  have he' : ∀ k, k < intLen C (cycShift (numIntervals_pos C) r0 t) → (e k = true ↔
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) k)) := by simpa only [hD] using he
  have hbnd : ∀ k, k + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) →
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (k + 1)) \
        plainK C r0 t e k).card ≤ ext (k + 1) := by
    intro k hk
    apply plainK_ext_le hT he' hk
    have hh : k = 0 ∨ k = 1 := by omega
    rcases hh with rfl | rfl
    · simpa [ext] using hdeg1
    · simpa [ext] using hdeg2
  have hout := plain_defect_exec hg hcf ht hnm1 hpre hP hs F.qCur.isSome rfl
    (plainW_junc hg hcf ht hnm1 (juncThirdSep_of_lastNt hg hcf ht hnm1))
    (plainWjunc_fut C nodeGeom r0 rule t) he'
    (fun k hk _ _ => (ivQ_succ_dist_ge_one C _ hT (by omega)).2) ext hbnd (k := 1) (by omega)
  simpa only [plainChainPool, ext, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceAdd] using hout

/-- Exact four-edge plain endpoint bridge for a single clean vertex between the defects. -/
theorem endpoint_four_std_exact {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hD : intLen C (cycShift (numIntervals_pos C) r0 t) = 4)
    {F : Frontier M} {P : List DP13} (hpre : PreBodyStd C nodeGeom r0 rule t F)
    (hP : SoundPool13 F P) (hs : F.sCur = none)
    (e : ℕ → Bool) (he : ∀ k, k < 4 → (e k = true ↔
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) k)))
    (a b c : ℕ)
    (hdeg : ∀ k, k < 3 → (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (k + 1))).card ≤
      (if k = 0 then a else if k = 1 then b else c) + 2 + (e k).toNat + (e (k + 1)).toNat) :
    ∃ G : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) (e 3) (.std G) ∧
      SoundJuncPool (.std G) (.std (poolStepPlain13 0 (e 3) (e 2) false
        (poolStepPlain13 c (e 2) (e 1) false (poolStepPlain13 b (e 1) (e 0) false
          (poolStepPlain13 a (e 0) F.qCur.isSome (F.qCur.isSome && e 0) P))))) ∧
      WinInv2 C nodeGeom r0 rule 0 (t + 1) (.std G) := by
  classical
  let ext : ℕ → ℕ := fun k => if k = 1 then a else if k = 2 then b else c
  have hT := hg.hT_bound t ht hnm1
  have he' : ∀ k, k < intLen C (cycShift (numIntervals_pos C) r0 t) → (e k = true ↔
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) k)) := by simpa only [hD] using he
  have hbnd : ∀ k, k + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) →
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (k + 1)) \
        plainK C r0 t e k).card ≤ ext (k + 1) := by
    intro k hk
    apply plainK_ext_le hT he' hk
    simpa [ext, Nat.add_eq_right] using hdeg k (by omega)
  have hout := plain_defect_exec hg hcf ht hnm1 hpre hP hs F.qCur.isSome rfl
    (plainW_junc hg hcf ht hnm1 (juncThirdSep_of_lastNt hg hcf ht hnm1))
    (plainWjunc_fut C nodeGeom r0 rule t) he'
    (fun k hk _ _ => (ivQ_succ_dist_ge_one C _ hT (by omega)).2) ext hbnd (k := 2) (by omega)
  simpa only [plainChainPool, ext, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceAdd] using hout


/-- A one-column endpoint clean strip exits immediately, without a RunColStep. -/
theorem endpoint_single_clean_exit {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hD : intLen C (cycShift (numIntervals_pos C) r0 t) = 4)
    (hdeg3 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 3)).card = 4)
    (htri2 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) 2))
    (htri3 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) 3))
    (initP : ℕ → List DP10) (r1 : Option Plane)
    (hentry : ∃ (qe : ℕ) (G : RunFrontier M), qe ≤ 3 ∧ G.rCur = r1 ∧
      G.tPrev = none ∧ G.sPrev = none ∧ G.rNext = none ∧
      MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 2 ∅ G ∧
      SoundPool10 G (initP qe)) :
    ∃ (qe : ℕ) (F : Frontier M), qe ≤ 3 ∧
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F) ∧
      SoundJuncPool (.std F) (.std
        (poolExtractRunToFrontier false false false r1.isSome false false false 0 (initP qe))) ∧
      WinInv2 C nodeGeom r0 rule 0 (t + 1) (.std F) := by
  obtain ⟨qe, G, hqe, hr, hGt, hGs, _, hG, hPG⟩ := hentry
  obtain ⟨F, hF, hPF, hinv⟩ := mergedT_extract_std_gen hg hcf ht hnm1 hG hPG (by omega) rfl
    hdeg3 htri2 htri3 none false (fun _ h => by cases h) false false r1.isSome false
    (by rw [hGs, hGt]; rfl) (by rw [hr, hGt]; simp)
    (em_out := 0) (by decide) (fun _ => Or.inl rfl)
  exact ⟨qe, F, hqe, hF, by simpa only [hGt, Option.isSome_none] using hPF, hinv⟩

/-- The shortest Ant interval from M1 closes with exactly the certified preparation and three plain steps. -/
theorem ant_from_m1_three_exact {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = false)
    (hD : intLen C (cycShift (numIntervals_pos C) r0 t) = 3)
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card ≤ 4)
    (hdeg2 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 2)).card ≤ 4)
    (htri1 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) 1))
    (htri2 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) 2))
    {Fm : M1OutFrontier M} {P : List DP14} {em_in : ℕ}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P) (hinv : WinInv2 C nodeGeom r0 rule em_in t (.m1 Fm)) :
    ∃ F : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F) ∧
      SoundJuncPool (.std F) (.std (poolStepPlain13 0 true true false
        (poolStepPlain13 0 true false false (poolStepPlain13 1 false false false
          (DPEval.poolChargeXp13 1 (poolCloseM1NonTri P)))))) ∧
      WinInv2 C nodeGeom r0 rule 0 (t + 1) (.std F) := by
  classical
  obtain ⟨F0, hq, hs, hpre, hPF⟩ := ant_from_m1_prepare_exact hg hcf ht hnm1 ht0 hcov hP hinv
  let e : ℕ → Bool := fun k => decide (k ≠ 0)
  have he : ∀ k, k < 3 → (e k = true ↔
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) k)) := by
    intro k hk
    have hh : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hh with rfl | rfl | rfl
    · have hn := (hg.hmatch t ht).2.2.2.2.2.2.1 ht0 hnm1
      simpa [e, intVert_zero] using (iff_of_false (by decide : ¬ (false = true)) hn)
    · simp [e, htri1]
    · simp [e, htri2]
  have hh := endpoint_three_std_exact hg hcf ht hnm1 hD hpre hPF hs e he 1 0
    (by simpa [e] using hdeg1) (by simpa [e] using hdeg2)
  simpa [e, hq] using hh

/-- Standard A5/Ant entry, an abstract certified clean run, and exact standard exit.
Only the clean-run transformation is supplied by the caller. -/
theorem a5_ant_std_clean_bridge {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (et0 : Bool) (ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = et0)
    (hD : 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card ≤
      4 + (if et0 then 1 else 0))
    (hdeg2 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 2)).card = 4)
    (htri : ∀ k, 1 ≤ k → k < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) k))
    {F : Frontier M} {P : List DP13} (hpre : PreBodyStd C nodeGeom r0 rule t F)
    (hP : SoundPool13 F P) (hs : F.sCur = none)
    (r1 sM : Option Plane)
    (hr : ∀ v, r1 = some v → v ∈ v10Upper C (cycShift (numIntervals_pos C) r0 t) 2 ∧
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 3) v ≠ 1)
    {m : ℕ} (hlen : m + 2 = intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1))).card = 4)
    (Q : List DP10) (M_ge_2 has_R_Mm1 has_L_M tau st3 : Bool)
    (hclean : ∀ (qe : ℕ) (G : RunFrontier M), qe ≤ 3 → G.rCur = r1 →
      G.tPrev = none → G.sPrev = none → G.rNext = none →
      MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 2 ∅ G →
      SoundPool10 G (poolInitRunFromFrontier et0 false r1.isSome qe
        (poolStepPlain13 1 et0 F.qCur.isSome (F.qCur.isSome && et0) P)) →
      ∃ H : RunFrontier M,
        MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) m ∅ H ∧
        SoundPool10 H Q ∧ H.tPrev.isSome = tau ∧
        H.sPrev.isSome = (M_ge_2 && has_R_Mm1 && !tau) ∧ H.rCur.isSome = (has_L_M && !tau) ∧
        ∀ v, sM = some v → v ∈ H.charged ∧ v ∉ H.proc ∧
          v ≠ ivP C (cycShift (numIntervals_pos C) r0 t) (m + 3) ∧
          dist (ivQ C (cycShift (numIntervals_pos C) r0 t) m) v = 1) :
    ∃ G : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std G) ∧
      SoundJuncPool (.std G) (.std
        (poolExtractRunToFrontier M_ge_2 has_R_Mm1 sM.isSome has_L_M tau st3 false 0 Q)) ∧
      WinInv2 C nodeGeom r0 rule 0 (t + 1) (.std G) := by
  have hentry : ∃ (qe : ℕ) (G : RunFrontier M), qe ≤ 3 ∧ G.rCur = r1 ∧
      G.tPrev = none ∧ G.sPrev = none ∧ G.rNext = none ∧
      MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 2 ∅ G ∧
      SoundPool10 G (poolInitRunFromFrontier et0 false r1.isSome qe
        (poolStepPlain13 1 et0 F.qCur.isSome (F.qCur.isSome && et0) P)) := by
    cases et0 with
    | false =>
      simpa only [Bool.and_false] using
        ant_std_merged_entry hg hcf ht hnm1 ht0 hD (by simpa using hdeg1) hdeg2 htri hpre hP hs r1 hr
    | true =>
      have htri0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) 0) := by
        rw [intVert_zero]
        exact (hg.hmatch t ht).2.2.2.2.2.1 ht0
      have hall : ∀ k, k < intLen C (cycShift (numIntervals_pos C) r0 t) →
          isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) k) := by
        intro k hk
        by_cases hk0 : k = 0
        · simpa [hk0] using htri0
        · exact htri k (by omega) hk
      simpa only [Bool.and_true] using
        a5_std_merged_entry hg hcf ht hnm1 hD (by simpa using hdeg1) hdeg2 hall hpre hP hs r1 hr
  exact endpoint_clean_tail_bridge hg hcf ht hnm1 hlen hdeg
    (htri m (by omega) (by omega)) (htri (m + 1) (by omega) (by omega))
    _ Q r1 sM M_ge_2 has_R_Mm1 has_L_M tau st3 hentry hclean

/-- Exact A5/Ant M1 entry and standard exit around an abstract certified clean run. -/
theorem a5_ant_m1_clean_bridge {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (et0 : Bool) (ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = et0)
    (hD : 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card ≤
      4 + (if et0 then 1 else 0))
    (hdeg2 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 2)).card = 4)
    (htri : ∀ k, 1 ≤ k → k < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) k))
    {Fm : M1OutFrontier M} {P : List DP14} {em_in : ℕ}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P) (hinv : WinInv2 C nodeGeom r0 rule em_in t (.m1 Fm))
    (r1 sM : Option Plane)
    (hr : ∀ v, r1 = some v → v ∈ v10Upper C (cycShift (numIntervals_pos C) r0 t) 2 ∧
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 3) v ≠ 1)
    {m : ℕ} (hlen : m + 2 = intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1))).card = 4)
    (Q : List DP10) (M_ge_2 has_R_Mm1 has_L_M tau st3 : Bool)
    (hclean : ∀ (qe : ℕ) (G : RunFrontier M), qe ≤ 3 → G.rCur = r1 →
      G.tPrev = none → G.sPrev = none → G.rNext = none →
      MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 2 ∅ G →
      SoundPool10 G (poolInitRunFromFrontier et0 false r1.isSome qe
        (if et0 then poolStepA5FromM1 P else
          poolStepPlain13 1 false false false (DPEval.poolChargeXp13 1 (poolCloseM1NonTri P)))) →
      ∃ H : RunFrontier M,
        MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) m ∅ H ∧
        SoundPool10 H Q ∧ H.tPrev.isSome = tau ∧
        H.sPrev.isSome = (M_ge_2 && has_R_Mm1 && !tau) ∧ H.rCur.isSome = (has_L_M && !tau) ∧
        ∀ v, sM = some v → v ∈ H.charged ∧ v ∉ H.proc ∧
          v ≠ ivP C (cycShift (numIntervals_pos C) r0 t) (m + 3) ∧
          dist (ivQ C (cycShift (numIntervals_pos C) r0 t) m) v = 1) :
    ∃ G : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std G) ∧
      SoundJuncPool (.std G) (.std
        (poolExtractRunToFrontier M_ge_2 has_R_Mm1 sM.isSome has_L_M tau st3 false 0 Q)) ∧
      WinInv2 C nodeGeom r0 rule 0 (t + 1) (.std G) := by
  have hentry : ∃ (qe : ℕ) (G : RunFrontier M), qe ≤ 3 ∧ G.rCur = r1 ∧
      G.tPrev = none ∧ G.sPrev = none ∧ G.rNext = none ∧
      MergedTRunInv C nodeGeom r0 rule t (intLen C (cycShift (numIntervals_pos C) r0 t)) 2 ∅ G ∧
      SoundPool10 G (poolInitRunFromFrontier et0 false r1.isSome qe
        (if et0 then poolStepA5FromM1 P else
          poolStepPlain13 1 false false false (DPEval.poolChargeXp13 1 (poolCloseM1NonTri P)))) := by
    cases et0 with
    | false =>
      simpa only [Bool.false_eq_true, ↓reduceIte] using
        ant_from_m1_merged_entry hg hcf ht hnm1 ht0 hD (by simpa using hdeg1) hdeg2 htri hcov hP hinv r1 hr
    | true =>
      have htri0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) 0) := by
        rw [intVert_zero]
        exact (hg.hmatch t ht).2.2.2.2.2.1 ht0
      have hall : ∀ k, k < intLen C (cycShift (numIntervals_pos C) r0 t) →
          isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) k) := by
        intro k hk
        by_cases hk0 : k = 0
        · simpa [hk0] using htri0
        · exact htri k (by omega) hk
      simpa only [↓reduceIte] using
        a5_from_m1_merged_entry hg hcf ht hnm1 ht0 hD (by simpa using hdeg1) hdeg2 hall hcov hP hinv r1 hr
  exact endpoint_clean_tail_bridge hg hcf ht hnm1 hlen hdeg
    (htri m (by omega) (by omega)) (htri (m + 1) (by omega) (by omega))
    _ Q r1 sM M_ge_2 has_R_Mm1 has_L_M tau st3 hentry hclean

/-- Closed processed vertices cannot meet any triangular apex of the remaining m5i tail.
This supplies the processed-neighbor field of merged re-entry from coverage. -/
theorem mid5_processed_tail_sep {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {E c : ℕ} {F : Open6Frontier M false}
    {has_sL has_rR adj_L adj_R s_adj r_adj : Bool} {ext_u5 qR1_ext : ℕ}
    (S : Mid5CornerStep F has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext)
    (hE : E ≤ intLen C r)
    (hqM : S.qM_val = ivQ C r c) (hSq : S.qC = ivQ C r (c + 1))
    (hcov : Open6Cov C F (intVert C r c))
    (htri : ∀ j, c + 2 ≤ j → j < E → isTriEdge M.X C (intVert C r j))
    (hfut : ∀ y ∈ runFutureSet C r E (c + 1),
      y ∉ F.proc ∧ y ∉ F.charged ∧ F.sM ≠ some y) :
    ∀ x ∈ F.proc, x ≠ F.pM → F.qM ≠ some x →
      ∀ j, c + 1 ≤ j → j < E → dist x (ivQ C r j) ≠ 1 := by
  intro x hx hxp hxq j hj hje hd
  by_cases hj0 : j = c + 1
  · subst j
    exact S.hqC_no_proc x hx (hSq ▸ hd)
  have hj2 : c + 2 ≤ j := by omega
  have hqX : ivQ C r j ∈ M.X := by
    have h := htri j hj2 hje
    change qInt (C.poly.v (intVert C r j)) (C.poly.v (C.poly.next (intVert C r j))) ∈ M.X at h
    simpa only [next_intVert] using h
  obtain ⟨hnp, hnc, hns⟩ := hfut _ (ivQ_mem_runFutureSet C r hj2 hje (htri j hj2 hje))
  rcases Finset.mem_union.mp (hcov.hcov_inner x hx hxp hxq (Finset.mem_filter.mpr ⟨hqX, hd⟩)) with hh | hh
  · exact hnc hh
  · rcases (mem_open6Deferred_iff F _).mp hh with he | he | he
    · exact hnp (he ▸ F.hpM_mem)
    · have heq : ivQ C r j = ivQ C r c := (Option.some.inj (he.symm.trans S.hqM_eq)).trans hqM
      exact (interval_q_q_dist_gt_one C r hT (j₁ := c) (j₂ := j) hj2 (by omega)).2.2 heq.symm
    · exact hns he

/-- Midnt coverage supplies the processed-neighbor field of merged re-entry. -/
theorem midnt_processed_tail_sep {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C))
    {E c : ℕ} {F : MidNtFrontier M}
    {has_rR aw aqR ra : Bool} {ext_wb qR1_ext : ℕ}
    (S : MidNtToRunStep F has_rR aw aqR ra ext_wb qR1_ext)
    (hSq : S.qB = ivQ C r (c + 1))
    (hcov : MidNtCov C F (intVert C r c))
    (htri : ∀ j, c + 2 ≤ j → j < E → isTriEdge M.X C (intVert C r j))
    (hfut : ∀ y ∈ runFutureSet C r E (c + 1), y ∉ F.proc ∧ y ∉ F.charged) :
    ∀ x ∈ F.proc, x ≠ F.pA → x ≠ F.wA →
      ∀ j, c + 1 ≤ j → j < E → dist x (ivQ C r j) ≠ 1 := by
  intro x hx hxp hxw j hj hje hd
  by_cases hj0 : j = c + 1
  · subst j
    exact S.hqB_no_proc x hx (hSq ▸ hd)
  have hj2 : c + 2 ≤ j := by omega
  have hqX : ivQ C r j ∈ M.X := by
    have h := htri j hj2 hje
    change qInt (C.poly.v (intVert C r j)) (C.poly.v (C.poly.next (intVert C r j))) ∈ M.X at h
    simpa only [next_intVert] using h
  obtain ⟨hnp, hnc⟩ := hfut _ (ivQ_mem_runFutureSet C r hj2 hje (htri j hj2 hje))
  have hn := hcov.hcov_inner x hx hxp hxw (Finset.mem_filter.mpr ⟨hqX, hd⟩)
  simp only [Finset.mem_insert] at hn
  rcases hn with he | he | hh
  · exact hnp (he ▸ F.hpA_mem)
  · exact hnp (he ▸ F.hwA_mem)
  · exact hnc hh

/-- Actual mnti geometry chooses a designated low side or the strict high certificate.
The low-side choice precedes all reservations, so the same choice works in both DP phases. -/
theorem mnti_certified_mode_cases {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} (hfam : IntervalNodeFamily C r .mnti) :
    ∃ (m : ℕ) (wA wB : Plane), MntiCornerData C r m wA wB ∧
      V9Cert C r 0 .none .none 0 0 ∅ ∅ ∧
      ((∃ lowA lowB : Bool, lowA ≠ lowB ∧
          (lowA = true → (mntiOutA C r m wA wB).card ≤ 2) ∧
          (lowB = true → (mntiOutB C r m wA wB).card ≤ 2)) ∨
       (IsOnly33 C r m wA wB ∧
        Real.pi / 3 + (259 : ℝ) * ddeg < intConc C r m + intConc C r (m + 1) ∧
        V9Cert C r (-259) .none .none 0 0 ∅ ∅)) := by
  obtain ⟨m, wA, wB, d⟩ := mnti_corner_data_exists hfam
  refine ⟨m, wA, wB, d, V9Cert.of_zone (ZoneCert.of_family hfam), ?_⟩
  by_cases h33 : IsOnly33 C r m wA wB
  · refine Or.inr ⟨h33, mnti_only33_conc_gt_259 d h33, ?_⟩
    have h := mnti_hi_cert_unconditional hfam d h33
      LFlankV9.none (RFlankV9.none (m + 2)) (Nat.zero_le m) (le_refl _)
    rwa [expo_zero (le_refl 0)] at h
  · rcases not_isOnly33_iff.mp h33 with hA | hB
    · exact Or.inl ⟨true, false, by decide, fun _ => hA, by simp⟩
    · exact Or.inl ⟨false, true, by decide, by simp, fun _ => hB⟩

/-- The left corner sector for every mnti side length, including zero clean vertices. -/
theorem mnti_data_sectorA {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {m : ℕ} {wA wB : Plane}
    (d : MntiCornerData C r m wA wB) :
    wA = ivP C r (m + 1) + uVec (cornerAngle C (deg3Idx C r) m wA) ∧
    walkAngle C (deg3Idx C r) (m + 1) + Real.pi / 3 ≤ cornerAngle C (deg3Idx C r) m wA ∧
    walkAngle C (deg3Idx C r) (m + 2) + 2 * Real.pi / 3 ≤ cornerAngle C (deg3Idx C r) m wA ∧
    cornerAngle C (deg3Idx C r) m wA ≤ walkAngle C (deg3Idx C r) m + Real.pi / 3 := by
  have ha := corner_nb_sector C (deg3Idx C r) m d.hA d.hneA.1 d.hneA.2.2
  have hbd : wA ∈ bdIntNbs M.X C (intVert C r (m + 1)) := by
    unfold bdIntNbs
    rw [prev_intVert_succ, next_intVert]
    exact Finset.mem_erase.mpr ⟨d.hneA.1, Finset.mem_erase.mpr ⟨d.hneA.2.2, d.hA⟩⟩
  have hmid := midnt_wA_angle_ge C (deg3Idx C r) m d.hnt
    (by change 3 ≤ (unitNbs M.X (ivP C r (m + 1))).card; rw [d.hdegA]; norm_num)
    (by change 4 ≤ (unitNbs M.X (ivP C r (m + 2))).card; rw [d.hdegB]) hbd
  exact ⟨ha.1, ha.2.1, hmid, ha.2.2.2.2 d.htriA d.hneA.2.1⟩

/-- The right corner sector for every mnti side length. -/
theorem mnti_data_sectorB {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {m : ℕ} {wA wB : Plane}
    (d : MntiCornerData C r m wA wB) :
    wB = ivP C r (m + 2) + uVec (cornerAngle C (deg3Idx C r) (m + 1) wB) ∧
    walkAngle C (deg3Idx C r) (m + 2) + 2 * Real.pi / 3 ≤ cornerAngle C (deg3Idx C r) (m + 1) wB ∧
    cornerAngle C (deg3Idx C r) (m + 1) wB ≤ walkAngle C (deg3Idx C r) (m + 1) + 2 * Real.pi / 3 ∧
    cornerAngle C (deg3Idx C r) (m + 1) wB ≤ walkAngle C (deg3Idx C r) m + Real.pi / 3 := by
  have hb := corner_nb_sector C (deg3Idx C r) (m + 1) d.hB d.hneB.2.2 d.hneB.1
  have hbd : wB ∈ bdIntNbs M.X C (intVert C r (m + 2)) := by
    unfold bdIntNbs
    rw [prev_intVert_succ, next_intVert]
    exact Finset.mem_erase.mpr ⟨d.hneB.2.2, Finset.mem_erase.mpr ⟨d.hneB.1, d.hB⟩⟩
  have hmid := midnt_wB_angle_le C (deg3Idx C r) m d.hnt
    (by change 4 ≤ (unitNbs M.X (ivP C r (m + 1))).card; rw [d.hdegA])
    (by change 3 ≤ (unitNbs M.X (ivP C r (m + 2))).card; rw [d.hdegB]; norm_num) hbd
  exact ⟨hb.1, hb.2.2.2.1 d.htriB d.hneB.2.1, hb.2.2.1, hmid⟩

/-- Corner separation without a minimum clean-side length. -/
theorem mnti_data_hwA_pR {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {m : ℕ} {wA wB : Plane} (hT : intTEff C r ≤ 5 * Real.pi / 6)
    (d : MntiCornerData C r m wA wB) {j : ℕ} (hj : m + 3 ≤ j)
    (hjD : j ≤ intLen C r) : 1 < dist wA (ivP C r j) := by
  have hpi := Real.pi_pos
  obtain ⟨hu, hlo, hmid, hhi⟩ := mnti_data_sectorA d
  exact corner_nb_p_right C r hT (c := m + 1) (a := m) hu (by linarith) hhi (by omega)
    (M.hX (Finset.mem_filter.mp d.hA).1 (C.mem_X _) d.hneA.2.2) (by omega) hjD

/-- Corner separation without a minimum clean-side length. -/
theorem mnti_data_hwA_qR {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {m : ℕ} {wA wB : Plane} (hT : intTEff C r ≤ 5 * Real.pi / 6)
    (d : MntiCornerData C r m wA wB) {j : ℕ} (hj : m + 2 ≤ j)
    (hjD : j < intLen C r) : 1 < dist wA (ivQ C r j) := by
  have hpi := Real.pi_pos
  obtain ⟨hu, hlo, hmid, hhi⟩ := mnti_data_sectorA d
  exact corner_nb_q_right C r hT (c := m + 1) (a := m) (a' := m + 2) hu (by linarith) hmid
    (by omega) hhi (by omega) (M.hX (Finset.mem_filter.mp d.hA).1 (C.mem_X _) d.hneA.2.2) (by omega) hjD

/-- Corner separation without a minimum clean-side length. -/
theorem mnti_data_hwA_qL {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {m : ℕ} {wA wB : Plane} (hT : intTEff C r ≤ 5 * Real.pi / 6)
    (d : MntiCornerData C r m wA wB) {j : ℕ} (hj : j + 1 ≤ m) :
    1 < dist wA (ivQ C r j) := by
  have hpi := Real.pi_pos
  obtain ⟨hu, hlo, hmid, hhi⟩ := mnti_data_sectorA d
  have hD := d.hlen
  exact corner_nb_q_left C r hT (m := m) (a := m) (a' := m + 2) hu (by linarith) hmid
    (by omega) (by omega) hhi (by omega) le_rfl (M.hX (Finset.mem_filter.mp d.hA).1 (C.mem_X _) d.hneA.1)
    (by omega)

/-- Corner separation without a minimum clean-side length. -/
theorem mnti_data_hwB_pR {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {m : ℕ} {wA wB : Plane} (hT : intTEff C r ≤ 5 * Real.pi / 6)
    (d : MntiCornerData C r m wA wB) {j : ℕ} (hj : m + 3 ≤ j)
    (hjD : j ≤ intLen C r) : 1 < dist wB (ivP C r j) := by
  have hpi := Real.pi_pos
  obtain ⟨hu, hlo, hhi1, hhi⟩ := mnti_data_sectorB d
  have hD := d.hlen
  rcases Nat.eq_or_lt_of_le hj with rfl | hlt
  · have hsp := interval_walkAngle_span C r hT (k₁ := m) (k₂ := m + 2) (by omega) (by omega)
    have hpN : ivP C r (m + 3) = ivP C r (m + 2) + uVec (walkAngle C (deg3Idx C r) (m + 2)) :=
      sub_eq_iff_eq_add'.mp (edge_uVec_eq C (deg3Idx C r) (m + 2))
    have h := (one_lt_dist_add_uVec (ivP C r (m + 2)) (x := walkAngle C (deg3Idx C r) (m + 2))
      (y := cornerAngle C (deg3Idx C r) (m + 1) wB) (by linarith) (by linarith)).1
    rw [← hu, ← hpN, dist_comm] at h
    exact h
  · exact corner_nb_p_right C r hT (c := m + 2) (a := m) hu (by linarith) hhi (by omega)
      (M.hX (Finset.mem_filter.mp d.hB).1 (C.mem_X _) d.hneB.1) (by omega) hjD

/-- Corner separation without a minimum clean-side length. -/
theorem mnti_data_hwB_qR {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {m : ℕ} {wA wB : Plane} (hT : intTEff C r ≤ 5 * Real.pi / 6)
    (d : MntiCornerData C r m wA wB) {j : ℕ} (hj : m + 3 ≤ j)
    (hjD : j < intLen C r) : 1 < dist wB (ivQ C r j) := by
  have hpi := Real.pi_pos
  obtain ⟨hu, hlo, hhi1, hhi⟩ := mnti_data_sectorB d
  exact corner_nb_q_right C r hT (c := m + 2) (a := m) (a' := m + 2) hu (by linarith) hlo
    (by omega) hhi (by omega) (M.hX (Finset.mem_filter.mp d.hB).1 (C.mem_X _) d.hneB.1) (by omega) hjD

/-- Corner separation without a minimum clean-side length. -/
theorem mnti_data_hwB_qL {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {m : ℕ} {wA wB : Plane} (hT : intTEff C r ≤ 5 * Real.pi / 6)
    (d : MntiCornerData C r m wA wB) {j : ℕ} (hj : j ≤ m) :
    1 < dist wB (ivQ C r j) := by
  have hpi := Real.pi_pos
  obtain ⟨hu, hlo, hhi1, hhi⟩ := mnti_data_sectorB d
  have hD := d.hlen
  exact corner_nb_q_left C r hT (m := m + 1) (a := m) (a' := m + 2) hu (by linarith) hlo
    (by omega) (by omega) hhi (by omega) (by omega) (M.hX (Finset.mem_filter.mp d.hB).1 (C.mem_X _) d.hneB.2.2)
    (by omega)

/-- The corner data identify the complete right-neighbor set, including at an R0 exit. -/
theorem mnti_data_neighborsB {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {m : ℕ} {wA wB : Plane}
    (d : MntiCornerData C r m wA wB) :
    unitNbs M.X (ivP C r (m + 2)) =
      {ivP C r (m + 1), ivP C r (m + 3), ivQ C r (m + 2), wB} := by
  classical
  obtain ⟨u, _, _, _, _, _, _, _, hn⟩ := deg4_tri_right_exists_unique_w C
    (intVert C r (m + 2)) d.hdegB (by rw [prev_intVert_succ]; exact d.hnt) d.htriB
  rw [prev_intVert_succ, next_intVert] at hn
  have hb := d.hB
  rw [hn] at hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with hh | hh | hh | hh
  · exact False.elim (d.hneB.2.2 hh)
  · exact False.elim (d.hneB.1 hh)
  · exact False.elim (d.hneB.2.1 hh)
  · simpa only [hh] using hn

/-- The complete left-neighbor set, without a minimum left clean-side length. -/
theorem mnti_data_neighborsA {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {m : ℕ} {wA wB : Plane}
    (d : MntiCornerData C r m wA wB) :
    unitNbs M.X (ivP C r (m + 1)) =
      {ivP C r m, ivP C r (m + 2), ivQ C r m, wA} := by
  classical
  obtain ⟨u, _, _, _, _, _, _, _, hn⟩ := deg4_tri_left_exists_unique_w C
    (intVert C r (m + 1)) d.hdegA (by rw [prev_intVert_succ]; exact d.htriA) d.hnt
  rw [prev_intVert_succ, next_intVert] at hn
  have ha := d.hA
  rw [hn] at ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with hh | hh | hh | hh
  · exact False.elim (d.hneA.1 hh)
  · exact False.elim (d.hneA.2.2 hh)
  · exact False.elim (d.hneA.2.1 hh)
  · simpa only [hh] using hn

/-- R0 step construction from actual corner geometry and the live frontier's freshness.
All processed-neighbor separation and the exact full/low budget are derived here. -/
theorem mnti_R0_step_of_cov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {m : ℕ} {F : MidNtFrontier M} {wB : Plane}
    (d : MntiCornerData C r m F.wA wB)
    (hcov : MidNtCov C F (intVert C r (m + 1)))
    (aw aqR low : Bool)
    (hW : dist F.wA wB = 1 ↔ aw = true)
    (hR : dist wB (ivQ C r (m + 2)) = 1 ↔ aqR = true)
    (hlow : low = true → (mntiOutB C r m F.wA wB).card ≤ 2)
    (hpB : ivP C r (m + 2) ∉ F.proc ∧ ivP C r (m + 2) ∉ F.charged)
    (hpD : ivP C r (m + 3) ∉ F.proc ∧ ivP C r (m + 3) ∉ F.charged)
    (hwB : wB ∉ F.proc ∧ wB ∉ F.charged)
    (hqB : ivQ C r (m + 2) ∉ F.proc ∧ ivQ C r (m + 2) ∉ F.charged)
    (hpD_ext : unitNbs M.X (ivP C r (m + 3)) ∩ F.charged = ∅) :
    ∃ S : MidNtToR0Step F aw aqR
        (if low then min 2 (4 - (if aw then 1 else 0) - (if aqR then 1 else 0))
         else 4 - (if aw then 1 else 0) - (if aqR then 1 else 0)),
      S.pB = ivP C r (m + 2) ∧ S.wB = wB ∧
      S.pD = ivP C r (m + 3) ∧ S.qB = ivQ C r (m + 2) := by
  classical
  have hn := mnti_data_neighborsB d
  have hqX : ivQ C r (m + 2) ∈ M.X := by
    have h := d.htriB
    change qInt (C.poly.v (intVert C r (m + 2)))
      (C.poly.v (C.poly.next (intVert C r (m + 2)))) ∈ M.X at h
    simpa only [next_intVert] using h
  have hpA : F.pA = ivP C r (m + 1) := hcov.hpA
  have hpB_ne_wB : ivP C r (m + 2) ≠ wB := by
    intro he
    have hd := (Finset.mem_filter.mp d.hB).2
    rw [he, dist_self] at hd
    norm_num at hd
  have hpB_ne_pD : ivP C r (m + 2) ≠ ivP C r (m + 3) := by
    have h := C.poly.v_ne_next (intVert C r (m + 2))
    simpa only [next_intVert] using h
  have hqne := cut_ex_ivQ_ne_base C r (m + 2)
  have hwb_only : ∀ x ∈ F.proc, dist x wB = 1 → aw = true ∧ x = F.wA := by
    intro x hx hd
    by_cases he : x = F.wA
    · exact ⟨hW.mp (he ▸ hd), he⟩
    have hp : x ≠ F.pA := by
      intro hh
      apply d.cross_nonadjacent.2.1
      simpa only [hh, hpA, dist_comm] using hd
    have hc := hcov.hcov_inner x hx hp he (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp d.hB).1, hd⟩)
    simp only [Finset.mem_insert] at hc
    rcases hc with hh | hh | hh
    · exact False.elim (hwB.1 (hh ▸ F.hpA_mem))
    · exact False.elim (hwB.1 (hh ▸ F.hwA_mem))
    · exact False.elim (hwB.2 hh)
  have hpD_sep : ∀ x ∈ F.proc, dist x (ivP C r (m + 3)) ≠ 1 := by
    intro x hx hd
    by_cases ha : x = F.pA
    · have h := (interval_p_p_dist_gt_one C r (j₁ := m + 1) (j₂ := m + 3) (by omega) d.hlen).1
      exact (ne_of_gt h) (by simpa only [ha, hpA] using hd)
    by_cases hw : x = F.wA
    · exact (ne_of_gt (mnti_data_hwA_pR hT d (le_refl _) d.hlen)) (hw ▸ hd)
    have hc := hcov.hcov_inner x hx ha hw (Finset.mem_filter.mpr ⟨C.mem_X _, hd⟩)
    simp only [Finset.mem_insert] at hc
    rcases hc with hh | hh | hh
    · exact hpD.1 (by change C.poly.v (intVert C r (m + 3)) ∈ F.proc; rw [hh]; exact F.hpA_mem)
    · exact hpD.1 (by change C.poly.v (intVert C r (m + 3)) ∈ F.proc; rw [hh]; exact F.hwA_mem)
    · exact hpD.2 hh
  have hqB_sep : ∀ x ∈ F.proc, dist x (ivQ C r (m + 2)) ≠ 1 := by
    intro x hx hd
    by_cases ha : x = F.pA
    · have h := (interval_p_q_dist_gt_one_right C r hT (j₁ := m + 1) (j₂ := m + 2)
          (by omega) (by have := d.hlen; omega)).1
      exact (ne_of_gt h) (by simpa only [ha, hpA] using hd)
    by_cases hw : x = F.wA
    · exact (ne_of_gt (mnti_data_hwA_qR hT d (le_refl _) (by have := d.hlen; omega))) (hw ▸ hd)
    have hc := hcov.hcov_inner x hx ha hw (Finset.mem_filter.mpr ⟨hqX, hd⟩)
    simp only [Finset.mem_insert] at hc
    rcases hc with hh | hh | hh
    · exact hqB.1 (hh ▸ F.hpA_mem)
    · exact hqB.1 (hh ▸ F.hwA_mem)
    · exact hqB.2 hh
  have hb := mnti_right_mode_budget d aqR aw false low hR.mpr hW.mpr
    hpB.2 hqB.2 F.hwA_not_ch (by simp) hlow
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] at hb
  let S : MidNtToR0Step F aw aqR
      (if low then min 2 (4 - (if aw then 1 else 0) - (if aqR then 1 else 0))
       else 4 - (if aw then 1 else 0) - (if aqR then 1 else 0)) :=
    { pB := ivP C r (m + 2)
      wB := wB
      pD := ivP C r (m + 3)
      qB := ivQ C r (m + 2)
      hpB_X := C.mem_X _
      hwB_X := (Finset.mem_filter.mp d.hB).1
      hpD_X := C.mem_X _
      hqB_X := hqX
      hpB_fresh := ⟨hpB.1, hpB.2, hpB_ne_wB, hpB_ne_pD, hqne.1.symm⟩
      hwB_fresh := ⟨hwB.1, hwB.2, d.hneB.1, d.hneB.2.1⟩
      hpD_fresh := ⟨hpD.1, hpD.2, hqne.2.symm⟩
      hqB_fresh := hqB
      hpB_only_pA := by
        intro x hx hd
        have hxN : x ∈ unitNbs M.X (ivP C r (m + 2)) :=
          Finset.mem_filter.mpr ⟨F.hproc_sub hx, by rwa [dist_comm]⟩
        rw [hn] at hxN
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxN
        rcases hxN with hh | hh | hh | hh
        · exact hh.trans hpA.symm
        · exact False.elim (hpD.1 (hh ▸ hx))
        · exact False.elim (hqB.1 (hh ▸ hx))
        · exact False.elim (hwB.1 (hh ▸ hx))
      hpB_ext := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨hxN, hxch⟩ := Finset.mem_inter.mp hx
        rw [hn] at hxN
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxN
        rcases hxN with hh | hh | hh | hh
        · exact F.hpA_not_ch (hpA.symm ▸ (hh ▸ hxch))
        · exact hpD.2 (hh ▸ hxch)
        · exact hqB.2 (hh ▸ hxch)
        · exact hwB.2 (hh ▸ hxch)
      hwB_only_wA := hwb_only
      hwB_ext := hb
      hpD_no_proc := hpD_sep
      hpD_no_wB := ne_of_gt (mnti_data_hwB_pR hT d (le_refl _) d.hlen)
      hpD_ext := hpD_ext
      hqB_no_proc := hqB_sep
      hqB_wB := hR.mp }
  exact ⟨S, rfl, rfl, rfl, rfl⟩

/-- Phase A charges every old processed neighbor of either new live vertex. -/
theorem midnt_stepA_processed_cover {M : MinimalCounterexample19_72} {L0 : Bool}
    {F : Open6Frontier M L0} {has_sL aqL sa : Bool} {ext : ℕ}
    (S : MidNtStepA F has_sL aqL sa ext) :
    ∀ x, x = S.pA ∨ x = S.wA → ∀ v ∈ S.nextFrontier.proc, dist x v = 1 →
      v = S.pA ∨ v = S.wA ∨ v ∈ S.nextFrontier.charged := by
  intro x hx v hv hd
  change v ∈ insert S.pA (insert S.wA F.proc) at hv
  simp only [Finset.mem_insert] at hv
  rcases hv with hh | hh | hv
  · exact Or.inl hh
  · exact Or.inr (Or.inl hh)
  apply Or.inr ∘ Or.inr
  change v ∈ insert F.pM (insOpt F.qM (insOpt F.sM F.charged))
  simp only [Finset.mem_insert, mem_insOpt_iff]
  rcases hx with rfl | rfl
  · rcases S.hpA_only_pq v hv (by rwa [dist_comm]) with hh | hh
    · exact Or.inl hh
    · exact Or.inr (Or.inl hh)
  · exact Or.inr (Or.inl (S.hwA_only_proc v hv (by rwa [dist_comm])).2)

/-- Every actual mnti corner neighbor is separated from the next-block reservation,
including the case with no clean vertex on the right. -/
theorem mnti_data_Wx_sep {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {m : ℕ} {wA wB : Plane}
    (d : MntiCornerData C (cycShift (numIntervals_pos C) r0 t) m wA wB) :
    ∀ y ∈ cleanWx C nodeGeom r0 rule t,
      dist (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 1)) y ≠ 1 ∧
      dist wA y ≠ 1 ∧
      dist (ivP C (cycShift (numIntervals_pos C) r0 t) (m + 2)) y ≠ 1 ∧
      dist wB y ≠ 1 := by
  intro y hy
  have hlen := d.hlen
  have ha : wA ∈ bdIntNbs M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 1)) := by
    unfold bdIntNbs
    rw [prev_intVert_succ, next_intVert]
    exact Finset.mem_erase.mpr ⟨d.hneA.1, Finset.mem_erase.mpr ⟨d.hneA.2.2, d.hA⟩⟩
  have hb : wB ∈ bdIntNbs M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 2)) := by
    unfold bdIntNbs
    rw [prev_intVert_succ, next_intVert]
    exact Finset.mem_erase.mpr ⟨d.hneB.2.2, Finset.mem_erase.mpr ⟨d.hneB.1, d.hB⟩⟩
  refine ⟨(deep_cleanWx_sep hcf ht hnm1 (interval_p_leftDeep hg ht hnm1 (by omega)) hy).2.1,
    (deep_cleanWx_sep hcf ht hnm1
      (interval_midnt_wA_leftDeep hg ht hnm1 (e := m + 1) (by omega) (by omega)
        d.hnt d.htriA d.htriB ha d.hneA.2.1) hy).2.1, ?_,
    (deep_cleanWx_sep hcf ht hnm1
      (interval_midnt_wB_leftDeep hg ht hnm1 (e := m + 1) (by omega) (by omega)
        d.hnt d.htriA d.htriB hb d.hneB.2.1) hy).2.1⟩
  by_cases hd : m + 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t)
  · exact (deep_cleanWx_sep hcf ht hnm1 (interval_p_leftDeep hg ht hnm1 hd) hy).2.1
  · have he : intLen C (cycShift (numIntervals_pos C) r0 t) = m + 3 := by omega
    obtain ⟨_, hy'⟩ := mem_cleanWx_iff.mp hy
    rw [he] at hy'
    rw [hy']
    have hn := dist_prev_next_ne_one C (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 3))
    rw [prev_intVert_succ, next_intVert] at hn
    exact hn

/-- Merged re-entry with processed-neighbor separation derived from coverage. -/
theorem mergedTCore_of_mid5_cov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {E c : ℕ} {Wx W : Finset Plane} {F : Open6Frontier M false}
    {has_sL has_rR adj_L adj_R s_adj r_adj : Bool} {ext_u5 qR1_ext : ℕ}
    (S : Mid5CornerStep F has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext)
    (hcE : c + 3 ≤ E) (hE : E ≤ intLen C r)
    (hpM : F.pM = ivP C r c) (hqM : S.qM_val = ivQ C r c)
    (hSp : S.pC = ivP C r (c + 1)) (hSq : S.qC = ivQ C r (c + 1))
    (hcov : RunFrontierCov C S.nextFrontier (intVert C r (c + 1)))
    (hcompl : RunCompl S.nextFrontier W)
    (hW : ∀ v ∈ W, v ∈ Wx ∪ runFutureSet C r E (c + 1) ∨
      v ∈ S.nextFrontier.proc ∨ v ∈ S.nextFrontier.charged ∪ runDeferred S.nextFrontier)
    (hnbs : unitNbs M.X S.pC ⊆
      insert (ivP C r (c + 2)) (insert S.qC S.nextFrontier.charged))
    (hfut : ∀ y ∈ runFutureSet C r E (c + 1),
      y ∉ F.proc ∧ y ∉ F.charged ∧ F.sM ≠ some y)
    (hu5_fut : S.u5 ∉ runFutureSet C r E (c + 1))
    (hr1 : ∀ y, S.r1 = some y → y ∉ Wx ∧ y ∉ runFutureSet C r E (c + 1) ∧
      dist (ivQ C r (c + 2)) y ≠ 1)
    (hWx_sep : ∀ y ∈ Wx, (∀ j, j + 2 ≤ E → dist (ivQ C r j) y ≠ 1 ∧ ivQ C r j ≠ y) ∧
      (∀ j, j ≤ E → ivP C r j ≠ y))
    (hWx_ch : ∀ y ∈ Wx, y ∉ F.charged ∧ y ≠ S.u5 ∧ F.sM ≠ some y)
    (hcov_in : Open6Cov C F (intVert C r c))
    (htri : ∀ j, c + 2 ≤ j → j < E → isTriEdge M.X C (intVert C r j)) :
    MergedTCore C r E (c + 1) Wx ∅ S.nextFrontier := by
  exact mergedTCore_of_mid5_reserved C r hT S hcE hE hpM hqM hSp hSq hcov hcompl hW hnbs
    hfut hu5_fut hr1 hWx_sep hWx_ch
    (fun x hx hxp hxq => Or.inr
      (mid5_processed_tail_sep C r hT S hE hqM hSq hcov_in htri hfut x hx hxp hxq))

/-- Merged re-entry with processed-neighbor separation derived from coverage. -/
theorem mergedTCore_of_midnt_cov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {E c : ℕ} {Wx W : Finset Plane} {F : MidNtFrontier M}
    {has_rR aw aqR ra : Bool} {ext_wb qR1_ext : ℕ}
    (S : MidNtToRunStep F has_rR aw aqR ra ext_wb qR1_ext)
    (hcE : c + 3 ≤ E) (hE : E ≤ intLen C r)
    (hpM : F.pA = ivP C r c)
    (hSp : S.pB = ivP C r (c + 1)) (hSq : S.qB = ivQ C r (c + 1))
    (hcov : RunFrontierCov C S.nextFrontier (intVert C r (c + 1)))
    (hcompl : RunCompl S.nextFrontier W)
    (hW : ∀ v ∈ W, v ∈ Wx ∪ runFutureSet C r E (c + 1) ∨
      v ∈ S.nextFrontier.proc ∨ v ∈ S.nextFrontier.charged ∪ runDeferred S.nextFrontier)
    (hnbs : unitNbs M.X S.pB ⊆
      insert (ivP C r (c + 2)) (insert S.qB S.nextFrontier.charged))
    (hfut : ∀ y ∈ runFutureSet C r E (c + 1),
      y ∉ F.proc ∧ y ∉ F.charged)
    (hwB_fut : S.wB ∉ runFutureSet C r E (c + 1))
    (hr1 : ∀ y, S.r1 = some y → y ∉ Wx ∧ y ∉ runFutureSet C r E (c + 1) ∧
      dist (ivQ C r (c + 2)) y ≠ 1)
    (hWx_sep : ∀ y ∈ Wx, (∀ j, j + 2 ≤ E → dist (ivQ C r j) y ≠ 1 ∧ ivQ C r j ≠ y) ∧
      (∀ j, j ≤ E → ivP C r j ≠ y))
    (hWx_ch : ∀ y ∈ Wx, y ∉ F.charged ∧ y ≠ S.wB ∧ y ≠ F.wA)
    (hcov_in : MidNtCov C F (intVert C r c))
    (htri : ∀ j, c + 2 ≤ j → j < E → isTriEdge M.X C (intVert C r j)) :
    MergedTCore C r E (c + 1) Wx ∅ S.nextFrontier := by
  exact mergedTCore_of_midnt_reserved C r hT S hcE hE hpM hSp hSq hcov hcompl hW hnbs
    hfut hwB_fut hr1 hWx_sep hWx_ch
    (fun x hx hxp hxw => Or.inr
      (midnt_processed_tail_sep C r S hSq hcov_in htri hfut x hx hxp hxw))


/-- The existing R0 kernel requires every unprocessed neighbor of the outgoing
endpoint to remain reserved. In particular, terminal windows cannot discard this
reservation merely because their `cleanWx` set is empty. -/
theorem midnt_R0_reservation_necessary {M : MinimalCounterexample19_72}
    {F : MidNtFrontier M} {W : Finset Plane} {aw aqR : Bool} {ext : ℕ}
    (hcompl : MidNtCompl F W) (S : MidNtToR0Step F aw aqR ext)
    {v : Plane} (hv : v ∈ unitNbs M.X S.pD) (hvp : v ∉ F.proc) : v ∈ W := by
  classical
  by_contra hvW
  have hc := hcompl v (Finset.mem_filter.mp hv).1 hvW hvp
    (fun he => hvp (he ▸ F.hpA_mem)) (fun he => hvp (he ▸ F.hwA_mem))
  have hi := Finset.mem_inter.mpr ⟨hv, hc⟩
  rw [S.hpD_ext] at hi
  exact Finset.notMem_empty v hi

/-- R0 output retaining an explicit prepaid endpoint-neighbor set. -/
noncomputable def mntiR0PreFrontier {M : MinimalCounterexample19_72} {F : MidNtFrontier M}
    {Sw : Finset Plane} {aw aqR : Bool} {ext : ℕ}
    (S : MidNtToR0Step (eraseChargedMidNt F Sw) aw aqR ext) : Frontier M :=
  { S.nextFrontier with preSet := Sw }

/-- The unchanged R0 pool with a prepaid endpoint set. The full right-neighbor
budget pays any removed marker newly reached by `wB`; merely changing `preSet`
would not establish the additional realization condition. -/
theorem soundDP13_midnt_R0_preSet {M : MinimalCounterexample19_72} {F : MidNtFrontier M}
    {Sw : Finset Plane} {aw aqR : Bool} {ext_wb : Nat} {d : DPMidNt}
    (S : MidNtToR0Step (eraseChargedMidNt F Sw) aw aqR ext_wb)
    (hSw : Sw ⊆ F.charged) (hSw_nb : Sw ⊆ unitNbs M.X S.pD)
    (hpB_ext : unitNbs M.X S.pB ∩ F.charged = ∅)
    (hwB_ext : (unitNbs M.X S.wB ∩ F.charged).card ≤ ext_wb)
    (hd : SoundDPMidNt F d) :
    SoundDP13 (mntiR0PreFrontier S) (DPCorner.bridgeMidNtToR0 aw aqR ext_wb d) := by
  classical
  intro s' hgt
  rw [DPCorner.bridgeMidNtToR0, DP13.get_ofFn] at hgt ⊢
  set pairs := d.flatMap (fun kv => mid5Choices.map fun ch => (kv, ch))
  set evalX : (MidNtState × Int) × (Bool × Bool × Bool) → Int := fun x =>
    let (t, sc) := bridgeMidNtToR0Entry aw aqR ext_wb x.1.1 x.1.2 x.2
    if t == s' then sc else NEG
  obtain ⟨⟨⟨k, sc0⟩, ⟨xp_b, xw_b, xp_D⟩⟩, hx_mem, hx_eq⟩ := exists_eq_foldl_max_of_gt pairs evalX NEG hgt
  rw [← hx_eq] at hgt ⊢
  dsimp only [evalX] at hgt ⊢
  have hkv : (k, sc0) ∈ d := by
    rw [List.mem_flatMap] at hx_mem
    obtain ⟨kv, hkv_m, hch_m⟩ := hx_mem
    rw [List.mem_map] at hch_m
    obtain ⟨_, _, heq⟩ := hch_m
    have := Prod.mk.inj heq |>.1
    exact this ▸ hkv_m
  set res := bridgeMidNtToR0Entry aw aqR ext_wb k sc0 (xp_b, xw_b, xp_D) with hres_def
  have hts : (res.1 == s') = true := by
    by_contra hne; have hf := Bool.eq_false_iff.mpr hne; simp [hf] at hgt
  have hs'_eq : res.1 = s' := eq_of_beq hts
  simp only [hts, ↓reduceIte] at hgt ⊢
  have hguard : ((((sc0 ≤ NEG || (xp_b && k.xpA)) || (xw_b && aw && k.xwA)) || (xp_b && xw_b)) || (xp_b && xp_D)) = false := by
    by_contra hg; have ht := Bool.eq_true_of_not_eq_false hg
    have hneg : res.2 = NEG := by simp [hres_def, bridgeMidNtToR0Entry, ht]
    rw [hneg] at hgt; exact absurd hgt (lt_irrefl _)
  have hres_eq :
      res =
        (let sc_b : Int :=
          sc0 +
          W_S * ((if xp_b then (1 : Int) else 0) + (if xw_b then 1 else 0)) +
          W_N * (if xw_b then (ext_wb : Int) else 0) +
          (if !k.xpA && (k.cpA || xp_b) then W_N else 0) +
          (if !k.xwA && (k.cwA || (aw && xw_b)) then W_N else 0) +
          (if !xw_b && (xp_b || (aw && k.xwA)) then W_N else 0)
         let sc : Int :=
          sc_b + (if xp_D then W_S else 0) + (if !xp_b && (k.xpA || xw_b || xp_D) then W_N else 0)
         let cov_qb : Bool := xp_b || xp_D || (aqR && xw_b)
         let new_ne : Bool := k.ne || xp_b || xw_b || xp_D
         let t' : State13 := if !new_ne then .empty else if xp_D then .on cov_qb false else .off xp_b cov_qb false
         (t', sc)) := by
    simp only [hres_def, bridgeMidNtToR0Entry, hguard, Bool.false_eq_true, ↓reduceIte]
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff,
      decide_eq_false_iff_not] at hguard
  obtain ⟨⟨⟨⟨hv_not_le, hno_pb_pa⟩, hno_wb_wa⟩, hno_pb_wb⟩, hno_pb_pD⟩ := hguard
  obtain ⟨T, pre, hsub, hpre, hind, hne, _, hxpA, hxwA, hcpA, hcwA, hsc⟩ := hd (k, sc0) hkv (lt_of_not_ge hv_not_le)
  dsimp only at hne hxpA hxwA hcpA hcwA hsc
  let Ap : Finset Plane := if xp_b then {S.pB} else ∅
  let Aw : Finset Plane := if xw_b then {S.wB} else ∅
  let AD : Finset Plane := if xp_D then {S.pD} else ∅
  let T' : Finset Plane := T ∪ (Ap ∪ (Aw ∪ AD))
  let pre' : Finset Plane := (pre ∪ (openNbPlane M.X (T'.erase S.pD) ∩ Sw)) \ T'
  have hT_sub_T' : T ⊆ T' := Finset.subset_union_left
  have hpre'_sub : pre' ⊆ openNbPlane M.X T' := by
    intro v hv
    obtain ⟨hv0, hvn⟩ := Finset.mem_sdiff.mp hv
    rcases Finset.mem_union.mp hv0 with hvp | hva
    · obtain ⟨hvX, _, x, hxT, hdxv⟩ := Finset.mem_filter.mp (hpre hvp)
      exact Finset.mem_filter.mpr ⟨hvX, hvn, x, hT_sub_T' hxT, hdxv⟩
    · obtain ⟨hvX, _, x, hxT, hdxv⟩ := Finset.mem_filter.mp (Finset.mem_inter.mp hva).1
      exact Finset.mem_filter.mpr ⟨hvX, hvn, x, (Finset.mem_erase.mp hxT).2, hdxv⟩
  have hmem_T' : ∀ x, x ∈ T' ↔
      x ∈ T ∨ (xp_b = true ∧ x = S.pB) ∨ (xw_b = true ∧ x = S.wB) ∨ (xp_D = true ∧ x = S.pD) := by
    intro x; simp only [T', Ap, Aw, AD, Finset.mem_union]
    constructor
    · rintro (h | h | h | h)
      · exact Or.inl h
      · cases hp : xp_b <;> simp [hp] at h; exact Or.inr (Or.inl ⟨rfl, h⟩)
      · cases hw : xw_b <;> simp [hw] at h; exact Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))
      · cases hD : xp_D <;> simp [hD] at h; exact Or.inr (Or.inr (Or.inr ⟨rfl, h⟩))
    · rintro (h | ⟨hp, rfl⟩ | ⟨hw, rfl⟩ | ⟨hD, rfl⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl (by simp [hp]))
      · exact Or.inr (Or.inr (Or.inl (by simp [hw])))
      · exact Or.inr (Or.inr (Or.inr (by simp [hD])))
  have hT'_sub : T' ⊆ S.nextFrontier.proc := by
    intro x hx
    change x ∈ insert S.pD (insert S.pB (insert S.wB F.proc))
    rcases (hmem_T' x).mp hx with hxT | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hsub hxT)))
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    · exact Finset.mem_insert_self _ _
  have hT'_ind : IsIndepPlane T' := by
    intro x hx y hy hxy hd1
    rcases (hmem_T' x).mp hx with hxT | ⟨hx1, rfl⟩ | ⟨hx2, rfl⟩ | ⟨hx3, rfl⟩ <;>
      rcases (hmem_T' y).mp hy with hyT | ⟨hy1, rfl⟩ | ⟨hy2, rfl⟩ | ⟨hy3, rfl⟩
    · exact hind hxT hyT hxy hd1
    · have h1 := hxpA.mp ((S.hpB_only_pA x (hsub hxT) hd1) ▸ hxT); simp [hy1, h1] at hno_pb_pa
    · obtain ⟨haw, rfl⟩ := S.hwB_only_wA x (hsub hxT) hd1
      have h1 := hxwA.mp hxT; simp [hy2, haw, h1] at hno_wb_wa
    · exact S.hpD_no_proc x (hsub hxT) hd1
    · rw [dist_comm] at hd1
      have h1 := hxpA.mp ((S.hpB_only_pA y (hsub hyT) hd1) ▸ hyT); simp [hx1, h1] at hno_pb_pa
    · exact hxy rfl
    · simp [hx1, hy2] at hno_pb_wb
    · simp [hx1, hy3] at hno_pb_pD
    · rw [dist_comm] at hd1
      obtain ⟨haw, rfl⟩ := S.hwB_only_wA y (hsub hyT) hd1
      have h1 := hxwA.mp hyT; simp [hx2, haw, h1] at hno_wb_wa
    · simp [hy1, hx2] at hno_pb_wb
    · exact hxy rfl
    · exact S.hpD_no_wB hd1
    · rw [dist_comm] at hd1; exact S.hpD_no_proc y (hsub hyT) hd1
    · simp [hy1, hx3] at hno_pb_pD
    · rw [dist_comm] at hd1; exact S.hpD_no_wB hd1
    · exact hxy rfl
  have hs'_fields :
      (s'.ne = (k.ne || xp_b || xw_b || xp_D)) ∧
      (s'.xp = xp_D) ∧
      (s'.cp = if xp_D then false else if (k.ne || xp_b || xw_b) then xp_b else false) ∧
      (s'.cq = if !(k.ne || xp_b || xw_b || xp_D) then false else (xp_b || xp_D || (aqR && xw_b))) := by
    rw [← hs'_eq, hres_eq]; dsimp only
    cases hne_b : k.ne <;> cases hp : xp_b <;> cases hw : xw_b <;> cases hD : xp_D <;>
      simp [State13.ne, State13.xp, State13.cp, State13.cq]
  have hT'_ne : s'.ne = true → T'.Nonempty := by
    intro h; rw [hs'_fields.1] at h
    by_cases h1 : k.ne = true
    · obtain ⟨v, hv⟩ := hne h1; exact ⟨v, (hmem_T' v).mpr (Or.inl hv)⟩
    · by_cases h2 : xp_b = true
      · exact ⟨S.pB, (hmem_T' S.pB).mpr (Or.inr (Or.inl ⟨h2, rfl⟩))⟩
      · by_cases h3 : xw_b = true
        · exact ⟨S.wB, (hmem_T' S.wB).mpr (Or.inr (Or.inr (Or.inl ⟨h3, rfl⟩)))⟩
        · have h4 : xp_D = true := by
            cases h1' : k.ne <;> cases h2' : xp_b <;> cases h3' : xw_b <;> cases h4' : xp_D <;> simp_all
          exact ⟨S.pD, (hmem_T' S.pD).mpr (Or.inr (Or.inr (Or.inr ⟨h4, rfl⟩)))⟩
  have hT'_xp : S.pD ∈ T' ↔ s'.xp = true := by
    rw [hs'_fields.2.1, hmem_T']; constructor
    · rintro (hT | ⟨_, hne'⟩ | ⟨_, hne'⟩ | ⟨h, _⟩)
      · exact absurd (hsub hT) S.hpD_fresh.1
      · exact absurd hne'.symm S.hpB_fresh.2.2.2.1
      · exact absurd hne'.symm S.hwB_fresh.2.2.1
      · exact h
    · intro h; exact Or.inr (Or.inr (Or.inr ⟨h, rfl⟩))
  have hT'_cp : S.pD ∈ openNbPlane M.X T' → s'.cp = true ∨ S.pD ∈ pre' := by
    intro hnb; left
    obtain ⟨_, hpD_not_T', x, hxT', hd1⟩ := Finset.mem_filter.mp hnb
    have hDf : xp_D = false := by
      cases h : xp_D with
      | false => rfl
      | true => exact absurd ((hmem_T' S.pD).mpr (Or.inr (Or.inr (Or.inr ⟨h, rfl⟩)))) hpD_not_T'
    rcases (hmem_T' x).mp hxT' with hxT | ⟨hp, rfl⟩ | ⟨_, rfl⟩ | ⟨hD, _⟩
    · exact absurd hd1 (S.hpD_no_proc x (hsub hxT))
    · rw [hs'_fields.2.2.1, hDf, hp]; simp
    · exact absurd hd1 S.hpD_no_wB
    · simp [hDf] at hD
  have hT'_cq : ∀ q, some S.qB = some q → q ∈ openNbPlane M.X T' → s'.cq = true ∨ q ∈ pre' := by
    intro q hq hnb; cases hq; left
    obtain ⟨_, _, x, hxT', hd1⟩ := Finset.mem_filter.mp hnb
    rcases (hmem_T' x).mp hxT' with hxT | ⟨hp, rfl⟩ | ⟨hw, rfl⟩ | ⟨hD, rfl⟩
    · exact absurd hd1 (S.hqB_no_proc x (hsub hxT))
    · rw [hs'_fields.2.2.2, hp]; simp
    · have haR := S.hqB_wB hd1; rw [hs'_fields.2.2.2, hw, haR]; simp
    · rw [hs'_fields.2.2.2, hD]; simp
  have hdisj_TA : Disjoint T (Ap ∪ (Aw ∪ AD)) := by
    rw [Finset.disjoint_left]; intro x hxT hxA
    simp only [Ap, Aw, AD, Finset.mem_union] at hxA
    rcases hxA with h | h | h
    · cases hp : xp_b <;> simp [hp] at h; exact S.hpB_fresh.1 (h ▸ hsub hxT)
    · cases hw : xw_b <;> simp [hw] at h; exact S.hwB_fresh.1 (h ▸ hsub hxT)
    · cases hD : xp_D <;> simp [hD] at h; exact S.hpD_fresh.1 (h ▸ hsub hxT)
  have hdisj_p : Disjoint Ap (Aw ∪ AD) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    cases hp : xp_b <;> simp [Ap, hp] at h1
    simp only [Aw, AD, Finset.mem_union] at h2
    rcases h2 with h | h
    · cases hw : xw_b <;> simp [hw] at h; exact S.hpB_fresh.2.2.1 (h1.symm.trans h)
    · cases hD : xp_D <;> simp [hD] at h; exact S.hpB_fresh.2.2.2.1 (h1.symm.trans h)
  have hdisj_wD : Disjoint Aw AD := by
    rw [Finset.disjoint_left]; intro x h1 h2
    cases hw : xw_b <;> simp [Aw, hw] at h1
    cases hD : xp_D <;> simp [AD, hD] at h2
    exact S.hwB_fresh.2.2.1 (h1.symm.trans h2)
  have hT'_card : (T'.card : Int) = (T.card : Int) +
      ((if xp_b then (1 : Int) else 0) + (if xw_b then 1 else 0)) + (if xp_D then 1 else 0) := by
    have c1 := Finset.card_union_of_disjoint hdisj_TA
    have c2 := Finset.card_union_of_disjoint hdisj_p
    have c3 := Finset.card_union_of_disjoint hdisj_wD
    have hAp : (Ap.card : Int) = if xp_b then 1 else 0 := by cases xp_b <;> simp [Ap]
    have hAw : (Aw.card : Int) = if xw_b then 1 else 0 := by cases xw_b <;> simp [Aw]
    have hAD : (AD.card : Int) = if xp_D then 1 else 0 := by cases xp_D <;> simp [AD]
    have hc : T'.card = T.card + Ap.card + Aw.card + AD.card := by dsimp only [T']; rw [c1, c2, c3]; omega
    have hci : (T'.card : Int) = (T.card : Int) + (Ap.card : Int) + (Aw.card : Int) + (AD.card : Int) := by exact_mod_cast hc
    linarith
  let C0 : Finset Plane := openNbPlane M.X T ∩ (F.charged ∪ pre)
  let EwB : Finset Plane := if xw_b then unitNbs M.X S.wB ∩ F.charged else ∅
  let SpA : Finset Plane := if F.pA ∈ openNbPlane M.X T' ∧ F.pA ∉ pre' then {F.pA} else ∅
  let SwA : Finset Plane := if F.wA ∈ openNbPlane M.X T' ∧ F.wA ∉ pre' then {F.wA} else ∅
  let SwB : Finset Plane := if S.wB ∈ openNbPlane M.X T' ∧ S.wB ∉ pre' then {S.wB} else ∅
  let SpB : Finset Plane := if S.pB ∈ openNbPlane M.X T' ∧ S.pB ∉ pre' then {S.pB} else ∅
  have hzero_le : ∀ b : Bool, (0 : Int) ≤ if b then 1 else 0 := fun b => by cases b <;> decide
  have hEwB_le : (EwB.card : Int) ≤ if xw_b then (ext_wb : Int) else 0 := by
    cases hw : xw_b <;> simp [EwB, hw]; exact_mod_cast hwB_ext
  have hSpA_le : (SpA.card : Int) ≤ if !k.xpA && (k.cpA || xp_b) then 1 else 0 := by
    by_cases hnb : F.pA ∈ openNbPlane M.X T' ∧ F.pA ∉ pre'
    · have hEq : SpA = {F.pA} := by simp [SpA, hnb]
      rw [hEq, Finset.card_singleton, Nat.cast_one]
      obtain ⟨hpX, hp_not_T', x, hxT', hdxp⟩ := Finset.mem_filter.mp hnb.1
      have hp_not_pre : F.pA ∉ pre := fun h => hnb.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h, hp_not_T'⟩)
      have hxp_f : k.xpA = false := by
        cases h : k.xpA with | false => rfl | true => exact absurd (hT_sub_T' (hxpA.mpr h)) hp_not_T'
      rcases (hmem_T' x).mp hxT' with hxT | ⟨hp, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · have hnbT : F.pA ∈ openNbPlane M.X T := Finset.mem_filter.mpr ⟨hpX, fun h => hp_not_T' (hT_sub_T' h), x, hxT, hdxp⟩
        have h1 : k.cpA = true := (hcpA hnbT).resolve_right hp_not_pre
        simp [hxp_f, h1]
      · simp [hxp_f, hp]
      · rw [dist_comm] at hdxp; exact absurd (S.hwB_only_wA F.pA F.hpA_mem hdxp).2 F.hpw_ne
      · rw [dist_comm] at hdxp; exact absurd hdxp (S.hpD_no_proc F.pA F.hpA_mem)
    · have hEq : SpA = ∅ := by simp [SpA, hnb]
      rw [hEq, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
  have hSwA_le : (SwA.card : Int) ≤ if !k.xwA && (k.cwA || (aw && xw_b)) then 1 else 0 := by
    by_cases hnb : F.wA ∈ openNbPlane M.X T' ∧ F.wA ∉ pre'
    · have hEq : SwA = {F.wA} := by simp [SwA, hnb]
      rw [hEq, Finset.card_singleton, Nat.cast_one]
      obtain ⟨hwX, hw_not_T', x, hxT', hdxw⟩ := Finset.mem_filter.mp hnb.1
      have hw_not_pre : F.wA ∉ pre := fun h => hnb.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h, hw_not_T'⟩)
      have hxw_f : k.xwA = false := by
        cases h : k.xwA with | false => rfl | true => exact absurd (hT_sub_T' (hxwA.mpr h)) hw_not_T'
      rcases (hmem_T' x).mp hxT' with hxT | ⟨_, rfl⟩ | ⟨hw, rfl⟩ | ⟨_, rfl⟩
      · have hnbT : F.wA ∈ openNbPlane M.X T := Finset.mem_filter.mpr ⟨hwX, fun h => hw_not_T' (hT_sub_T' h), x, hxT, hdxw⟩
        have h1 : k.cwA = true := (hcwA hnbT).resolve_right hw_not_pre
        simp [hxw_f, h1]
      · rw [dist_comm] at hdxw; exact absurd (S.hpB_only_pA F.wA F.hwA_mem hdxw) F.hpw_ne.symm
      · rw [dist_comm] at hdxw; have haw := (S.hwB_only_wA F.wA F.hwA_mem hdxw).1; simp [hxw_f, haw, hw]
      · rw [dist_comm] at hdxw; exact absurd hdxw (S.hpD_no_proc F.wA F.hwA_mem)
    · have hEq : SwA = ∅ := by simp [SwA, hnb]
      rw [hEq, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
  have hSwB_le : (SwB.card : Int) ≤ if !xw_b && (xp_b || (aw && k.xwA)) then 1 else 0 := by
    by_cases hnb : S.wB ∈ openNbPlane M.X T' ∧ S.wB ∉ pre'
    · have hEq : SwB = {S.wB} := by simp [SwB, hnb]
      rw [hEq, Finset.card_singleton, Nat.cast_one]
      obtain ⟨_, hw_not_T', x, hxT', hdxw⟩ := Finset.mem_filter.mp hnb.1
      have hwf : xw_b = false := by
        cases h : xw_b with
        | false => rfl
        | true => exact absurd ((hmem_T' S.wB).mpr (Or.inr (Or.inr (Or.inl ⟨h, rfl⟩)))) hw_not_T'
      rcases (hmem_T' x).mp hxT' with hxT | ⟨hp, rfl⟩ | ⟨hw, _⟩ | ⟨_, rfl⟩
      · obtain ⟨haw, rfl⟩ := S.hwB_only_wA x (hsub hxT) hdxw
        have h1 := hxwA.mp hxT; simp [hwf, haw, h1]
      · simp [hwf, hp]
      · simp [hwf] at hw
      · rw [dist_comm] at hdxw; exact absurd hdxw S.hpD_no_wB
    · have hEq : SwB = ∅ := by simp [SwB, hnb]
      rw [hEq, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
  have hSpB_le : (SpB.card : Int) ≤ if !xp_b && (k.xpA || xw_b || xp_D) then 1 else 0 := by
    by_cases hnb : S.pB ∈ openNbPlane M.X T' ∧ S.pB ∉ pre'
    · have hEq : SpB = {S.pB} := by simp [SpB, hnb]
      rw [hEq, Finset.card_singleton, Nat.cast_one]
      obtain ⟨_, hp_not_T', x, hxT', hdxp⟩ := Finset.mem_filter.mp hnb.1
      have hpf : xp_b = false := by
        cases h : xp_b with
        | false => rfl
        | true => exact absurd ((hmem_T' S.pB).mpr (Or.inr (Or.inl ⟨h, rfl⟩))) hp_not_T'
      rcases (hmem_T' x).mp hxT' with hxT | ⟨hp, _⟩ | ⟨hw, rfl⟩ | ⟨hD, rfl⟩
      · have h1 := hxpA.mp ((S.hpB_only_pA x (hsub hxT) hdxp) ▸ hxT); simp [hpf, h1]
      · simp [hpf] at hp
      · simp [hpf, hw]
      · simp [hpf, hD]
    · have hEq : SpB = ∅ := by simp [SpB, hnb]
      rw [hEq, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
  have hpre_bound : ∀ v ∈ pre', v ∈ C0 ∪ EwB := by
    intro v hv
    obtain ⟨hv0, hvn⟩ := Finset.mem_sdiff.mp hv
    rcases Finset.mem_union.mp hv0 with hvp | hva
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hpre hvp, Finset.mem_union_right _ hvp⟩)
    · obtain ⟨hvn0, hvs⟩ := Finset.mem_inter.mp hva
      obtain ⟨hvX, _, x, hxT, hdxv⟩ := Finset.mem_filter.mp hvn0
      have hxc := Finset.mem_erase.mp hxT
      have hvch : v ∈ F.charged := hSw hvs
      rcases (hmem_T' x).mp hxc.2 with hx | ⟨_, he⟩ | ⟨hw, he⟩ | ⟨_, he⟩
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
          ⟨Finset.mem_filter.mpr ⟨hvX, fun hh => hvn (hT_sub_T' hh), x, hx, hdxv⟩,
            Finset.mem_union_left _ hvch⟩)
      · have hh : v ∈ unitNbs M.X S.pB ∩ F.charged :=
          Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hvX, he ▸ hdxv⟩, hvch⟩
        rw [hpB_ext] at hh
        exact False.elim (Finset.notMem_empty _ hh)
      · exact Finset.mem_union_right _ (by
          simp only [EwB, hw, ↓reduceIte, Finset.mem_inter, unitNbs, Finset.mem_filter]
          exact ⟨⟨hvX, he ▸ hdxv⟩, hvch⟩)
      · exact False.elim (hxc.1 he)
  have hpre_in_all : ∀ v ∈ pre', v ∈ C0 ∪ (EwB ∪ (SpA ∪ (SwA ∪ (SwB ∪ SpB)))) := by
    intro v hv
    rcases Finset.mem_union.mp (hpre_bound v hv) with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ h)
  have hsub_all : openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre') ⊆
      C0 ∪ (EwB ∪ (SpA ∪ (SwA ∪ (SwB ∪ SpB)))) := by
    intro v hv
    rw [Finset.mem_inter, Finset.mem_union] at hv
    obtain ⟨hvNb, hvCh | hvPre'⟩ := hv
    · by_cases hvp : v ∈ pre'
      · exact hpre_in_all v hvp
      · change v ∈ insert S.pB (insert S.wB (insert F.pA (insert F.wA (F.charged \ Sw)))) at hvCh
        rcases Finset.mem_insert.mp hvCh with rfl | hv1
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_union_right _ (by simp [SpB, hvNb, hvp])))))
        · rcases Finset.mem_insert.mp hv1 with rfl | hv2
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [SwB, hvNb, hvp])))))
          · rcases Finset.mem_insert.mp hv2 with rfl | hv3
            · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [SpA, hvNb, hvp])))
            · rcases Finset.mem_insert.mp hv3 with rfl | hvOld
              · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
                  (Finset.mem_union_left _ (by simp [SwA, hvNb, hvp]))))
              · have hvOldFull : v ∈ F.charged := (Finset.mem_sdiff.mp hvOld).1
                obtain ⟨hvX, hv_not_T', x, hxT', hdxv⟩ := Finset.mem_filter.mp hvNb
                rcases (hmem_T' x).mp hxT' with hxT | ⟨_, rfl⟩ | ⟨hw, rfl⟩ | ⟨_, rfl⟩
                · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
                    ⟨Finset.mem_filter.mpr ⟨hvX, fun h => hv_not_T' (hT_sub_T' h), x, hxT, hdxv⟩, Finset.mem_union_left _ hvOldFull⟩)
                · have hm : v ∈ unitNbs M.X S.pB ∩ F.charged := Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hvX, hdxv⟩, hvOldFull⟩
                  rw [hpB_ext] at hm; cases hm
                · exact Finset.mem_union_right _ (Finset.mem_union_left _ (by
                    simp only [EwB, hw, ↓reduceIte, Finset.mem_inter, unitNbs, Finset.mem_filter]
                    exact ⟨⟨hvX, hdxv⟩, hvOldFull⟩))
                · have hm : v ∈ unitNbs M.X S.pD ∩ (eraseChargedMidNt F Sw).charged := Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hvX, hdxv⟩, hvOld⟩
                  rw [S.hpD_ext] at hm; cases hm
    · exact hpre_in_all v hvPre'
  have hcard_all : ((openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre')).card : Int) ≤
      (C0.card : Int) + (if xw_b then (ext_wb : Int) else 0) +
      (if !k.xpA && (k.cpA || xp_b) then 1 else 0) +
      (if !k.xwA && (k.cwA || (aw && xw_b)) then 1 else 0) +
      (if !xw_b && (xp_b || (aw && k.xwA)) then 1 else 0) +
      (if !xp_b && (k.xpA || xw_b || xp_D) then 1 else 0) := by
    have c0 := Finset.card_le_card hsub_all
    have c1 := Finset.card_union_le C0 (EwB ∪ (SpA ∪ (SwA ∪ (SwB ∪ SpB))))
    have c2 := Finset.card_union_le EwB (SpA ∪ (SwA ∪ (SwB ∪ SpB)))
    have c3 := Finset.card_union_le SpA (SwA ∪ (SwB ∪ SpB))
    have c4 := Finset.card_union_le SwA (SwB ∪ SpB)
    have c5 := Finset.card_union_le SwB SpB
    have hci : ((openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre')).card : Int) ≤
        (C0.card : Int) + (EwB.card : Int) + (SpA.card : Int) + (SwA.card : Int) + (SwB.card : Int) + (SpB.card : Int) := by
      exact_mod_cast (by omega : (openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre')).card ≤
        C0.card + EwB.card + SpA.card + SwA.card + SwB.card + SpB.card)
    linarith
  have hpreSet : ∀ v ∈ Sw, v ∈ openNbPlane M.X (T'.erase S.pD) → v ∈ pre' := by
    intro v hvs hvn
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hvn, hvs⟩), ?_⟩
    intro hvT
    have hvne : v ≠ S.pD := by
      intro he
      have hh := (Finset.mem_filter.mp (hSw_nb hvs)).2
      rw [he, dist_self] at hh
      norm_num at hh
    exact (Finset.mem_filter.mp hvn).2.1 (Finset.mem_erase.mpr ⟨hvne, hvT⟩)
  refine ⟨T', pre', hT'_sub, hpre'_sub, hT'_ind, hT'_ne, hT'_xp, hT'_cp, hT'_cq,
    fun _ h => (by cases h), hpreSet, ?_⟩
  have hres2 : res.2 =
      sc0 +
      W_S * ((if xp_b then (1 : Int) else 0) + (if xw_b then 1 else 0)) +
      W_N * (if xw_b then (ext_wb : Int) else 0) +
      (if !k.xpA && (k.cpA || xp_b) then W_N else 0) +
      (if !k.xwA && (k.cwA || (aw && xw_b)) then W_N else 0) +
      (if !xw_b && (xp_b || (aw && k.xwA)) then W_N else 0) +
      (if xp_D then W_S else 0) +
      (if !xp_b && (k.xpA || xw_b || xp_D) then W_N else 0) := by
    rw [hres_eq]
  rw [hres2]
  simp only [MidNtFrontier.penScorePre, Frontier.penScorePre] at hsc ⊢
  have hWN : W_N ≤ 0 := by decide
  have hm := mul_le_mul_of_nonpos_left hcard_all hWN
  rw [corner_bool_if_mul xp_D W_S,
      corner_bool_if_mul (!k.xpA && (k.cpA || xp_b)) W_N,
      corner_bool_if_mul (!k.xwA && (k.cwA || (aw && xw_b))) W_N,
      corner_bool_if_mul (!xw_b && (xp_b || (aw && k.xwA))) W_N,
      corner_bool_if_mul (!xp_b && (k.xpA || xw_b || xp_D)) W_N]
  rw [show (mntiR0PreFrontier S).charged = S.nextFrontier.charged from rfl]
  linarith


/-- Construct the R0 step after reserving all already charged endpoint neighbors. -/
theorem mnti_R0_step_trim_of_cov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (r : Fin (numIntervals C)) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {m : ℕ} {F : MidNtFrontier M} {wB : Plane}
    (d : MntiCornerData C r m F.wA wB)
    (hcov : MidNtCov C F (intVert C r (m + 1)))
    (aw aqR low : Bool)
    (hW : dist F.wA wB = 1 ↔ aw = true)
    (hR : dist wB (ivQ C r (m + 2)) = 1 ↔ aqR = true)
    (hlow : low = true → (mntiOutB C r m F.wA wB).card ≤ 2)
    (hpB : ivP C r (m + 2) ∉ F.proc ∧ ivP C r (m + 2) ∉ F.charged)
    (hpD : ivP C r (m + 3) ∉ F.proc ∧ ivP C r (m + 3) ∉ F.charged)
    (hwB : wB ∉ F.proc ∧ wB ∉ F.charged)
    (hqB : ivQ C r (m + 2) ∉ F.proc ∧ ivQ C r (m + 2) ∉ F.charged)
    :
    ∃ S : MidNtToR0Step (eraseChargedMidNt F (unitNbs M.X (ivP C r (m + 3)) ∩ F.charged)) aw aqR
        (if low then min 2 (4 - (if aw then 1 else 0) - (if aqR then 1 else 0))
         else 4 - (if aw then 1 else 0) - (if aqR then 1 else 0)),
      S.pB = ivP C r (m + 2) ∧ S.wB = wB ∧
      S.pD = ivP C r (m + 3) ∧ S.qB = ivQ C r (m + 2) := by
  classical
  have hn := mnti_data_neighborsB d
  have hqX : ivQ C r (m + 2) ∈ M.X := by
    have h := d.htriB
    change qInt (C.poly.v (intVert C r (m + 2)))
      (C.poly.v (C.poly.next (intVert C r (m + 2)))) ∈ M.X at h
    simpa only [next_intVert] using h
  have hpA : F.pA = ivP C r (m + 1) := hcov.hpA
  have hpB_ne_wB : ivP C r (m + 2) ≠ wB := by
    intro he
    have hd := (Finset.mem_filter.mp d.hB).2
    rw [he, dist_self] at hd
    norm_num at hd
  have hpB_ne_pD : ivP C r (m + 2) ≠ ivP C r (m + 3) := by
    have h := C.poly.v_ne_next (intVert C r (m + 2))
    simpa only [next_intVert] using h
  have hqne := cut_ex_ivQ_ne_base C r (m + 2)
  have hwb_only : ∀ x ∈ F.proc, dist x wB = 1 → aw = true ∧ x = F.wA := by
    intro x hx hd
    by_cases he : x = F.wA
    · exact ⟨hW.mp (he ▸ hd), he⟩
    have hp : x ≠ F.pA := by
      intro hh
      apply d.cross_nonadjacent.2.1
      simpa only [hh, hpA, dist_comm] using hd
    have hc := hcov.hcov_inner x hx hp he (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp d.hB).1, hd⟩)
    simp only [Finset.mem_insert] at hc
    rcases hc with hh | hh | hh
    · exact False.elim (hwB.1 (hh ▸ F.hpA_mem))
    · exact False.elim (hwB.1 (hh ▸ F.hwA_mem))
    · exact False.elim (hwB.2 hh)
  have hpD_sep : ∀ x ∈ F.proc, dist x (ivP C r (m + 3)) ≠ 1 := by
    intro x hx hd
    by_cases ha : x = F.pA
    · have h := (interval_p_p_dist_gt_one C r (j₁ := m + 1) (j₂ := m + 3) (by omega) d.hlen).1
      exact (ne_of_gt h) (by simpa only [ha, hpA] using hd)
    by_cases hw : x = F.wA
    · exact (ne_of_gt (mnti_data_hwA_pR hT d (le_refl _) d.hlen)) (hw ▸ hd)
    have hc := hcov.hcov_inner x hx ha hw (Finset.mem_filter.mpr ⟨C.mem_X _, hd⟩)
    simp only [Finset.mem_insert] at hc
    rcases hc with hh | hh | hh
    · exact hpD.1 (by change C.poly.v (intVert C r (m + 3)) ∈ F.proc; rw [hh]; exact F.hpA_mem)
    · exact hpD.1 (by change C.poly.v (intVert C r (m + 3)) ∈ F.proc; rw [hh]; exact F.hwA_mem)
    · exact hpD.2 hh
  have hqB_sep : ∀ x ∈ F.proc, dist x (ivQ C r (m + 2)) ≠ 1 := by
    intro x hx hd
    by_cases ha : x = F.pA
    · have h := (interval_p_q_dist_gt_one_right C r hT (j₁ := m + 1) (j₂ := m + 2)
          (by omega) (by have := d.hlen; omega)).1
      exact (ne_of_gt h) (by simpa only [ha, hpA] using hd)
    by_cases hw : x = F.wA
    · exact (ne_of_gt (mnti_data_hwA_qR hT d (le_refl _) (by have := d.hlen; omega))) (hw ▸ hd)
    have hc := hcov.hcov_inner x hx ha hw (Finset.mem_filter.mpr ⟨hqX, hd⟩)
    simp only [Finset.mem_insert] at hc
    rcases hc with hh | hh | hh
    · exact hqB.1 (hh ▸ F.hpA_mem)
    · exact hqB.1 (hh ▸ F.hwA_mem)
    · exact hqB.2 hh
  have hb := mnti_right_mode_budget d aqR aw false low hR.mpr hW.mpr
    hpB.2 hqB.2 F.hwA_not_ch (by simp) hlow
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] at hb
  let S : MidNtToR0Step (eraseChargedMidNt F (unitNbs M.X (ivP C r (m + 3)) ∩ F.charged)) aw aqR
      (if low then min 2 (4 - (if aw then 1 else 0) - (if aqR then 1 else 0))
       else 4 - (if aw then 1 else 0) - (if aqR then 1 else 0)) :=
    { pB := ivP C r (m + 2)
      wB := wB
      pD := ivP C r (m + 3)
      qB := ivQ C r (m + 2)
      hpB_X := C.mem_X _
      hwB_X := (Finset.mem_filter.mp d.hB).1
      hpD_X := C.mem_X _
      hqB_X := hqX
      hpB_fresh := ⟨hpB.1, (fun hh => hpB.2 (Finset.mem_sdiff.mp hh).1), hpB_ne_wB, hpB_ne_pD, hqne.1.symm⟩
      hwB_fresh := ⟨hwB.1, (fun hh => hwB.2 (Finset.mem_sdiff.mp hh).1), d.hneB.1, d.hneB.2.1⟩
      hpD_fresh := ⟨hpD.1, (fun hh => hpD.2 (Finset.mem_sdiff.mp hh).1), hqne.2.symm⟩
      hqB_fresh := ⟨hqB.1, (fun hh => hqB.2 (Finset.mem_sdiff.mp hh).1)⟩
      hpB_only_pA := by
        intro x hx hd
        have hxN : x ∈ unitNbs M.X (ivP C r (m + 2)) :=
          Finset.mem_filter.mpr ⟨F.hproc_sub hx, by rwa [dist_comm]⟩
        rw [hn] at hxN
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxN
        rcases hxN with hh | hh | hh | hh
        · exact hh.trans hpA.symm
        · exact False.elim (hpD.1 (hh ▸ hx))
        · exact False.elim (hqB.1 (hh ▸ hx))
        · exact False.elim (hwB.1 (hh ▸ hx))
      hpB_ext := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨hxN, hxch0⟩ := Finset.mem_inter.mp hx
        have hxch : x ∈ F.charged := (Finset.mem_sdiff.mp hxch0).1
        rw [hn] at hxN
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxN
        rcases hxN with hh | hh | hh | hh
        · exact F.hpA_not_ch (hpA.symm ▸ (hh ▸ hxch))
        · exact hpD.2 (hh ▸ hxch)
        · exact hqB.2 (hh ▸ hxch)
        · exact hwB.2 (hh ▸ hxch)
      hwB_only_wA := hwb_only
      hwB_ext := (Finset.card_le_card (Finset.inter_subset_inter_left
        (Finset.sdiff_subset : F.charged \ (unitNbs M.X (ivP C r (m + 3)) ∩ F.charged) ⊆ F.charged))).trans hb
      hpD_no_proc := hpD_sep
      hpD_no_wB := ne_of_gt (mnti_data_hwB_pR hT d (le_refl _) d.hlen)
      hpD_ext := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨hxn, hxc⟩ := Finset.mem_inter.mp hx
        exact (Finset.mem_sdiff.mp hxc).2 (Finset.mem_inter.mpr ⟨hxn, (Finset.mem_sdiff.mp hxc).1⟩)
      hqB_no_proc := hqB_sep
      hqB_wB := hR.mp }
  exact ⟨S, rfl, rfl, rfl, rfl⟩


/-- Pool form of the strengthened R0 realization, with the original pool unchanged. -/
theorem soundPool13_midnt_R0_preSet {M : MinimalCounterexample19_72} {F : MidNtFrontier M}
    {Sw : Finset Plane} {aw aqR : Bool} {ext : ℕ} {P : List DPMidNt}
    (S : MidNtToR0Step (eraseChargedMidNt F Sw) aw aqR ext)
    (hSw : Sw ⊆ F.charged) (hSw_nb : Sw ⊆ unitNbs M.X S.pD)
    (hpB_ext : unitNbs M.X S.pB ∩ F.charged = ∅)
    (hwB_ext : (unitNbs M.X S.wB ∩ F.charged).card ≤ ext)
    (hP : SoundPoolMidNt F P) :
    SoundPool13 (mntiR0PreFrontier S) (poolBridgeMidNtToR0 aw aqR ext P) :=
  SoundPool13.paretoMap_fromMidNt
    (fun _ hd => soundDP13_midnt_R0_preSet S hSw hSw_nb hpB_ext hwB_ext hd) hP

/-- Coverage for the prepaid R0 output uses the original charged set, recovered
as trimmed charges together with the explicit prepaid markers. -/
theorem mnti_R0_preSet_cov {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    {F : MidNtFrontier M} {Sw : Finset Plane} {aw aqR : Bool} {ext : ℕ}
    {i : Fin C.poly.verts.length}
    (S : MidNtToR0Step (eraseChargedMidNt F Sw) aw aqR ext)
    (hcov : MidNtCov C F i) (hSw_nb : Sw ⊆ unitNbs M.X S.pD)
    (hpB : S.pB = C.poly.v (C.poly.next i))
    (hpD : S.pD = C.poly.v (C.poly.next (C.poly.next i)))
    (hqB : S.qB = qInt (C.poly.v (C.poly.next i)) (C.poly.v (C.poly.next (C.poly.next i))))
    (htri : isTriEdge M.X C (C.poly.next i))
    (hclose : ∀ x, x = F.pA ∨ x = F.wA ∨ x = S.pB ∨ x = S.wB →
      unitNbs M.X x ⊆ S.nextFrontier.charged ∪ S.nextFrontier.deferred ∪ Sw) :
    FrontierCov C (mntiR0PreFrontier S) (C.poly.next (C.poly.next i)) := by
  classical
  refine ⟨hpD, ?_, ?_, hSw_nb, ?_⟩
  · rw [C.poly.prev_next, ← hpB]
    exact Finset.mem_insert_self _ _
  · intro q hq
    change some S.qB = some q at hq
    cases hq
    rw [C.poly.prev_next]
    exact ⟨htri, hqB⟩
  · intro x hx hne v hv
    change x ∈ insert S.pD (insert S.pB (insert S.wB F.proc)) at hx
    simp only [Finset.mem_insert] at hx
    change v ∈ S.nextFrontier.charged ∪ S.nextFrontier.deferred ∪ Sw
    rcases hx with he | he | he | hx
    · exact False.elim (hne he)
    · exact hclose x (Or.inr (Or.inr (Or.inl he))) hv
    · exact hclose x (Or.inr (Or.inr (Or.inr he))) hv
    · by_cases hp : x = F.pA
      · exact hclose x (Or.inl hp) hv
      by_cases hw : x = F.wA
      · exact hclose x (Or.inr (Or.inl hw)) hv
      have hh := hcov.hcov_inner x hx hp hw hv
      simp only [Finset.mem_insert] at hh
      by_cases hvs : v ∈ Sw
      · exact Finset.mem_union_right _ hvs
      apply Finset.mem_union_left
      apply Finset.mem_union_left
      change v ∈ insert S.pB (insert S.wB (insert F.pA (insert F.wA (F.charged \ Sw))))
      simp only [Finset.mem_insert]
      rcases hh with hh | hh | hh
      · exact Or.inr (Or.inr (Or.inl hh))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hh)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨hh, hvs⟩))))

/-- Exact R0 completion after phase A. Closure on the protected set and on old
processed vertices is derived from the actual transition and window geometry. -/
theorem mnti_R0_finish_after_stepA {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (htL : (nodeGeom (rule.nodes[t]'ht)).tL = true)
    {m : ℕ} (hD : intLen C (cycShift (numIntervals_pos C) r0 t) = m + 3)
    {L0 : Bool} {F0 : Open6Frontier M L0} {has_sL aqL sa : Bool} {extA : ℕ}
    (A : MidNtStepA F0 has_sL aqL sa extA) {wB : Plane}
    (d : MntiCornerData C (cycShift (numIntervals_pos C) r0 t) m A.wA wB)
    (hcov : MidNtCov C A.nextFrontier (intVert C (cycShift (numIntervals_pos C) r0 t) (m + 1)))
    (hcompl : MidNtCompl A.nextFrontier
      (insert A.wA (insert wB (cleanWx C nodeGeom r0 rule t ∪
        runFutureSet C (cycShift (numIntervals_pos C) r0 t) (m + 3) m))))
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) A.nextFrontier.proc)
    {P : List DPMidNt} (hP : SoundPoolMidNt A.nextFrontier P)
    (aw aqR low : Bool)
    (hW : dist A.wA wB = 1 ↔ aw = true)
    (hR : dist wB (ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2)) = 1 ↔ aqR = true)
    (hlow : low = true → (mntiOutB C (cycShift (numIntervals_pos C) r0 t) m A.wA wB).card ≤ 2)
    (hpB : ivP C (cycShift (numIntervals_pos C) r0 t) (m + 2) ∉ A.nextFrontier.proc ∧
      ivP C (cycShift (numIntervals_pos C) r0 t) (m + 2) ∉ A.nextFrontier.charged)
    (hpD : ivP C (cycShift (numIntervals_pos C) r0 t) (m + 3) ∉ A.nextFrontier.proc ∧
      ivP C (cycShift (numIntervals_pos C) r0 t) (m + 3) ∉ A.nextFrontier.charged)
    (hwB : wB ∉ A.nextFrontier.proc ∧ wB ∉ A.nextFrontier.charged)
    (hqB : ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2) ∉ A.nextFrontier.proc ∧
      ivQ C (cycShift (numIntervals_pos C) r0 t) (m + 2) ∉ A.nextFrontier.charged)
    :
    ∃ G : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std G) ∧
      SoundJuncPool (.std G) (.std (poolBridgeMidNtToR0 aw aqR
        (if low then min 2 (4 - (if aw then 1 else 0) - (if aqR then 1 else 0))
         else 4 - (if aw then 1 else 0) - (if aqR then 1 else 0)) P)) ∧
      WinInv2 C nodeGeom r0 rule 0 (t + 1) (.std G) := by
  classical
  let r := cycShift (numIntervals_pos C) r0 t
  have hpA : A.pA = ivP C r (m + 1) := hcov.hpA
  let Sw := unitNbs M.X (ivP C r (m + 3)) ∩ A.nextFrontier.charged
  obtain ⟨S, hSpB, hSwB, hSpD, hSqB⟩ := mnti_R0_step_trim_of_cov C r
    (hg.hT_bound t ht hnm1) d hcov aw aqR low hW hR hlow hpB hpD hwB hqB
  have hclosed : ∀ v, (v = A.pA ∨ v = A.wA ∨ v = ivP C r (m + 2) ∨ v = wB ∨
      v ∈ A.nextFrontier.charged ∨ v = ivP C r (m + 3) ∨ v = ivQ C r (m + 2)) →
      v ∈ S.nextFrontier.charged ∪ S.nextFrontier.deferred ∪ Sw := by
    intro v hv
    by_cases hvs : v ∈ Sw
    · exact Finset.mem_union_right _ hvs
    apply Finset.mem_union_left
    simp only [MidNtToR0Step.nextFrontier, Frontier.deferred,
      Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, hSpB, hSwB, hSpD, hSqB]
    change (v = ivP C r (m + 2) ∨ v = wB ∨ v = A.pA ∨ v = A.wA ∨
      v ∈ A.nextFrontier.charged \ Sw) ∨ v = ivQ C r (m + 2) ∨ v = ivP C r (m + 3)
    rcases hv with h | h | h | h | h | h | h
    · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨h, hvs⟩)))))
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  have hknown : ∀ x, (x = A.nextFrontier.pA ∨ x = A.nextFrontier.wA ∨ x = S.pB ∨ x = S.wB) →
      ∀ v ∈ unitNbs M.X x,
        v ∈ insert A.wA (insert wB (cleanWx C nodeGeom r0 rule t ∪ runFutureSet C r (m + 3) m)) ∨
          v ∈ A.nextFrontier.proc →
        v ∈ S.nextFrontier.charged ∪ S.nextFrontier.deferred ∪ Sw := by
    intro x hx v hv hwhere
    have hd := (Finset.mem_filter.mp hv).2
    rcases hwhere with hw | hproc
    · simp only [Finset.mem_insert, Finset.mem_union] at hw
      rcases hw with he | he | hwx | hfut
      · exact hclosed v (Or.inr (Or.inl he))
      · exact hclosed v (Or.inr (Or.inr (Or.inr (Or.inl he))))
      · obtain ⟨h1, h2, h3, h4⟩ := mnti_data_Wx_sep hg hcf ht hnm1 d v hwx
        rcases hx with he | he | he | he
        · exact False.elim (h1 (by simpa only [he, show A.nextFrontier.pA = A.pA from rfl, hpA] using hd))
        · exact False.elim (h2 (by simpa only [he, show A.nextFrontier.wA = A.wA from rfl] using hd))
        · exact False.elim (h3 (by simpa only [he, hSpB] using hd))
        · exact False.elim (h4 (by simpa only [he, hSwB] using hd))
      · obtain ⟨_, hj | hj⟩ := (mem_runFutureSet_iff C r (m + 3) m).mp hfut
        · obtain ⟨j, hj1, hj2, he⟩ := hj
          have hj' : j = m + 1 ∨ j = m + 2 ∨ j = m + 3 := by omega
          rcases hj' with rfl | rfl | rfl
          · exact hclosed v (Or.inl (he.trans hpA.symm))
          · exact hclosed v (Or.inr (Or.inr (Or.inl he)))
          · exact hclosed v (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he))))))
        · obtain ⟨j, hj1, hj2, he⟩ := hj
          have hj' : j = m + 1 ∨ j = m + 2 := by omega
          rcases hj' with rfl | rfl
          · apply False.elim
            apply d.hnt
            change qInt (C.poly.v (intVert C r (m + 1))) (C.poly.v (C.poly.next (intVert C r (m + 1)))) ∈ M.X
            rw [next_intVert]
            change ivQ C r (m + 1) ∈ M.X
            exact he ▸ (Finset.mem_filter.mp hv).1
          · exact hclosed v (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr he))))))
    · rcases hx with he | he | he | he
      · have hh := midnt_stepA_processed_cover A x (Or.inl he) v hproc hd
        exact hclosed v (hh.elim Or.inl (fun hh => hh.elim (Or.inr ∘ Or.inl)
          (fun hc => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc)))))))
      · have hh := midnt_stepA_processed_cover A x (Or.inr he) v hproc hd
        exact hclosed v (hh.elim Or.inl (fun hh => hh.elim (Or.inr ∘ Or.inl)
          (fun hc => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc)))))))
      · exact hclosed v (Or.inl (S.hpB_only_pA v hproc (by simpa only [he, dist_comm] using hd)))
      · exact hclosed v (Or.inr (Or.inl (S.hwB_only_wA v hproc (by simpa only [he, dist_comm] using hd)).2))
  have hclose : ∀ x, x = A.nextFrontier.pA ∨ x = A.nextFrontier.wA ∨ x = S.pB ∨ x = S.wB →
      unitNbs M.X x ⊆ S.nextFrontier.charged ∪ S.nextFrontier.deferred ∪ Sw := by
    intro x hx
    exact unitNbs_subset_of_midNtCompl hcompl
      (fun v hv => hclosed v (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hv)))))) (hknown x hx)
  have hSw_nb : Sw ⊆ unitNbs M.X S.pD := by rw [hSpD]; exact Finset.inter_subset_left
  have hSw_ch : Sw ⊆ A.nextFrontier.charged := Finset.inter_subset_right
  have hpB_ext : unitNbs M.X S.pB ∩ A.nextFrontier.charged = ∅ := by
    rw [hSpB, mnti_data_neighborsB d]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hn, hc⟩ := Finset.mem_inter.mp hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with he | he | he | he
    · exact A.nextFrontier.hpA_not_ch (by change A.pA ∈ A.nextFrontier.charged; rw [hpA, ← he]; exact hc)
    · exact hpD.2 (he ▸ hc)
    · exact hqB.2 (he ▸ hc)
    · exact hwB.2 (he ▸ hc)
  have hwB_ext := mnti_right_mode_budget d aqR aw false low hR.mpr hW.mpr
    hpB.2 hqB.2 A.nextFrontier.hwA_not_ch (by simp) hlow
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] at hwB_ext
  have hPG := soundPool13_midnt_R0_preSet S hSw_ch hSw_nb hpB_ext
    (by rwa [hSwB]) hP
  have hcovG := mnti_R0_preSet_cov C S hcov hSw_nb
    (by simpa only [intVert_next] using hSpB)
    (by simpa only [intVert_next] using hSpD)
    (by simpa only [intVert_next] using hSqB)
    (by simpa only [intVert_next] using d.htriB) hclose
  have hpreG : (mntiR0PreFrontier S).preSet ⊆ unitNbs M.X (mntiR0PreFrontier S).pCur \
      ((mntiR0PreFrontier S).charged ∪ (mntiR0PreFrontier S).deferred) := by
    intro v hv
    refine Finset.mem_sdiff.mpr ⟨hSw_nb hv, ?_⟩
    have hvch := hSw_ch hv
    intro hh
    simp only [mntiR0PreFrontier, MidNtToR0Step.nextFrontier, Frontier.deferred,
      Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, hSpB, hSwB, hSpD, hSqB] at hh
    change (v = ivP C r (m + 2) ∨ v = wB ∨ v = A.pA ∨ v = A.wA ∨
      v ∈ A.nextFrontier.charged \ Sw) ∨ v = ivQ C r (m + 2) ∨ v = ivP C r (m + 3) at hh
    rcases hh with (he | he | he | he | hc) | he | he
    · exact hpB.2 (he ▸ hvch)
    · exact hwB.2 (he ▸ hvch)
    · exact A.nextFrontier.hpA_not_ch (by change A.pA ∈ A.nextFrontier.charged; rw [← he]; exact hvch)
    · exact A.nextFrontier.hwA_not_ch (by change A.wA ∈ A.nextFrontier.charged; rw [← he]; exact hvch)
    · exact (Finset.mem_sdiff.mp hc).2 hv
    · exact hqB.2 (he ▸ hvch)
    · exact hpD.2 (he ▸ hvch)
  have hwbInt : wB ∈ bdIntNbs M.X C (intVert C r (m + 2)) := by
    unfold bdIntNbs
    rw [prev_intVert_succ, next_intVert]
    exact Finset.mem_erase.mpr ⟨d.hneB.2.2, Finset.mem_erase.mpr ⟨d.hneB.1, d.hB⟩⟩
  have hpBown := interval_p_leftP1 (C := C) (r0 := r0) (rule := rule) (nodeGeom := nodeGeom) ht
  have hwBown := interval_midnt_wB_leftDeep hg ht hnm1 (e := m + 1) (by omega)
    (by dsimp [r] at *; omega) d.hnt (by simpa using d.htriA) d.htriB hwbInt d.hneB.2.1
  have hjunc : intVert C r (m + 3) = deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)) := by
    rw [← hD, intVert_last, cycNext_eq_cycShift_one, cycShift_add]
  have hownG : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) (mntiR0PreFrontier S).proc := by
    change OwnedBefore _ _ _ _ _ (insert S.pD (insert S.pB (insert S.wB A.nextFrontier.proc)))
    rw [hSpD, hSpB, hSwB]
    have hPB : ivP C r (m + 2) = ivP C r (intLen C r - 1) := by rw [hD]; rfl
    rw [hPB]
    change OwnedBefore _ _ _ _ _ (insert (C.poly.v (intVert C r (m + 3))) _)
    rw [hjunc]
    exact ownedBefore_succ_insert_junc ht (ownedBefore_succ_insert ht hpBown
      (ownedBefore_succ_insert ht hwBown hown))
  exact winInv2_finish_nonM1_std_trim hg hcf ht hnm1 htL.symm hownG
    (by
      simp only [intVert_next] at hcovG
      change FrontierCov C (mntiR0PreFrontier S) (intVert C r (m + 3)) at hcovG
      rw [hjunc] at hcovG
      exact hcovG) rfl rfl hpreG hPG


#print axioms m1_qLeft_junc_sep
#print axioms juncThirdSep_of_lastNt
#print axioms plainShape_std_exec_geom
#print axioms plainShape_m1_all_exec_geom
#print axioms defectKind_std_exec_geom
#print axioms defectKind_m1_all_exec_geom
#print axioms m5i_u5_deg6_flanks
#print axioms m5i_ext_u5_bound
#print axioms m5i_ext_u5_actual_degree
#print axioms m5i_u5_not_processed
#print axioms mnti_charged_count_routes
#print axioms mnti_only33_flag_bounds
#print axioms mergedTCore_extract_open6Compl_reserved
#print axioms mergedT_extract_open6Compl_reserved
#print axioms mnti_charged_degree_bounds
#print axioms mnti_forbid33_exact_budgets
#print axioms m5i_u5_merged_left_sep
#print axioms m5i_u5_boundary_left_sep
#print axioms m5i_u5_local_processed_sep
#print axioms m5i_u5_shifted_processed_sep
#print axioms m5i_u5_far_of_monotone
#print axioms mkM5iCornerGeom_unconditional
#print axioms m5i_winInv2_step_std_std_geom
#print axioms m5i_winInv2_step_std_m1In_geom
#print axioms m5i_winInv2_step_m1_std_geom
#print axioms m5i_winInv2_step_m1_m1In_geom
#print axioms single_col_apex_charged_le_three
#print axioms corner_single_init_std
#print axioms corner_single_init_m1
#print axioms single_col_extract_open6Compl
#print axioms corner_right_one_std
#print axioms corner_right_one_m1In
#print axioms corner_single_enter_std
#print axioms corner_single_enter_m1
#print axioms m5i_corner_compl_exact_degree
#print axioms mergedTCore_of_mid5_reserved
#print axioms mergedTCore_of_midnt_reserved
#print axioms mnti_left_mode_budget
#print axioms mnti_right_mode_budget
#print axioms mnti_stepA_compl_exact
#print axioms mnti_toRun_compl_exact
#print axioms m5i_u5_merged_left_sep_inclusive
#print axioms mergedT_sep_future_except_pq
#print axioms m5i_u5_not_processed_merged
#print axioms m5i_u5_local_processed_sep_merged
#print axioms m5i_u5_shifted_processed_sep_merged
#print axioms m5i_u5_far_merged
#print axioms mergedTCore_extract_open6Compl_keep_reserved
#print axioms mergedT_extract_open6Compl_keep_reserved
#print axioms open6L0_attach_apex
#print axioms mnti_L0_enter_std
#print axioms mnti_L0_enter_m1
#print axioms mnti_toR0_finish_exact
#print axioms mergedTCore_extract_defect
#print axioms mergedTCore_extract_defect_modeled
#print axioms endpoint_defect_external_le_one
#print axioms endpoint_defect_extract_mergedT
#print axioms m5i_u5_last_local_sep
#print axioms m5i_u5_last_shifted_sep
#print axioms m5i_u5_last_far
#print axioms extractRunToOpen6_reuse_flank
#print axioms mergedTCore_extract_open6Compl_any_flank
#print axioms m5i_hex_open6_from_mergedT
#print axioms m5i_u5_merged_right_sep_inclusive
#print axioms m5i_right_flank_not_adj_next
#print axioms a5_from_m1_entry_exact
#print axioms a5_from_m1_window_entry_exact
#print axioms a5_from_m1_entry_compl
#print axioms shifted_col_apex_charged_le_three
#print axioms endpoint_clean_init
#print axioms a5_from_m1_window_compl
#print axioms mergedTCore_cut_endpoint
#print axioms endpoint_defect_extract_protected
#print axioms endpoint_final_step_exact
#print axioms endpoint_tri_defect_bridge_mergedT
#print axioms winInv2_finish_nonM1_std_trim
#print axioms endpoint_defect_bridge_mergedT
#print axioms a5_from_m1_plainMid_exact
#print axioms plainB_one_clean_init
#print axioms a5_from_m1_three_exact
#print axioms mergedTCore_of_endpoint_init
#print axioms m5i_u5_deg6_flanks_small_sides
#print axioms plainB_clean_run_entry
#print axioms plainB_initial_flank_reserved
#print axioms a5_from_m1_merged_entry
#print axioms plainBase_of_std_tri_prefix
#print axioms a5_std_merged_entry
#print axioms soundPool_chargeXp_after_close
#print axioms ant_from_m1_prepare_exact
#print axioms ant_std_qNone_merged_entry
#print axioms ant_from_m1_merged_entry
#print axioms plainBase_of_std_nt_prefix
#print axioms ant_std_merged_entry
#print axioms endpoint_clean_tail_bridge
#print axioms endpoint_three_std_exact
#print axioms endpoint_four_std_exact
#print axioms endpoint_single_clean_exit
#print axioms ant_from_m1_three_exact
#print axioms a5_ant_std_clean_bridge
#print axioms a5_ant_m1_clean_bridge
#print axioms mid5_processed_tail_sep
#print axioms midnt_processed_tail_sep
#print axioms mnti_certified_mode_cases
#print axioms mnti_data_sectorA
#print axioms mnti_data_sectorB
#print axioms mnti_data_hwA_pR
#print axioms mnti_data_hwA_qR
#print axioms mnti_data_hwA_qL
#print axioms mnti_data_hwB_pR
#print axioms mnti_data_hwB_qR
#print axioms mnti_data_hwB_qL
#print axioms mnti_data_neighborsB
#print axioms mnti_data_neighborsA
#print axioms mnti_R0_step_of_cov
#print axioms midnt_stepA_processed_cover
#print axioms mnti_data_Wx_sep
#print axioms mergedTCore_of_mid5_cov
#print axioms mergedTCore_of_midnt_cov
#print axioms midnt_R0_reservation_necessary
#print axioms soundDP13_midnt_R0_preSet
#print axioms mnti_R0_step_trim_of_cov
#print axioms soundPool13_midnt_R0_preSet
#print axioms mnti_R0_preSet_cov
#print axioms mnti_R0_finish_after_stepA

end Erdos1066.Lower19_72.OuterV10Corners
