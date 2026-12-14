module

public import Erdos1066.Lower19_72_OuterWindowExec

@[expose] public section

/-!
# Master Window-Execution Separation Corollaries & Lifecycle Steps (`19 / 72`)

Zero-`sorry`, zero-`native_decide` separation and lifecycle layer built on `OuterWindowExec`:

1. **Section 1 (Inter-Block Freshness & 1-Hop Separation):**
   - `leftEndpoint_of_m1_eq_p1`, `rightEndpoint_of_m1_eq_p1`, `leftEndpoint_start_vertex`
   - `winInv_pPrev_notMem_futureSel`, `winInv_w0_notMem_futureSel`
   - `winInv_not_qPrev_mem_proc`, `winInv_deep_dist_gt_one`
   - `winInv_pNext_fresh`, `winInv_qNext_fresh`, `winInv_m1_wB_fresh`, `winInv_proc_no_future_adj`
2. **Section 2 (`winInv_init`, `winInv_close`):**
   Exact `WinInv`-preserving initialization for `rule.la ∈ {0, 1}` and right-anchor contradiction
   closure for `rule.ra ∈ {0, 1}` matching `OuterWindowRefute.ruleDirectWitness_refutes` verbatim!
-/

namespace Erdos1066.Lower19_72.OuterWindowSteps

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
open Erdos1066.Lower19_72.DPRun (insOpt)
open Erdos1066.Lower19_72.DPM1
open Erdos1066.Lower19_72.DPRuleCheck hiding poolCloseS13
open Erdos1066.Lower19_72.DPEval
open Erdos1066.Lower19_72.OuterDecomp
open Erdos1066.Lower19_72.OuterChord
open Erdos1066.Lower19_72.OuterInterval
open Erdos1066.Lower19_72.OuterStripGeo
open Erdos1066.Lower19_72.OuterClose
open Erdos1066.Lower19_72.OuterChordBridge
open Erdos1066.Lower19_72.OuterExactOffset
open Erdos1066.Lower19_72.OuterWindowBridge
open Erdos1066.Lower19_72.OuterWindowSound
open Erdos1066.Lower19_72.OuterStepBridge
open Erdos1066.Lower19_72.OuterCertRunner
open Erdos1066.Lower19_72.OuterIntervalDP
open Erdos1066.Lower19_72.OuterPreSwap
open Erdos1066.Lower19_72.OuterChordCert
open Erdos1066.Lower19_72.OuterChordWindow
open Erdos1066.Lower19_72.OuterChordApply
open Erdos1066.Lower19_72.OuterRunFix
open Erdos1066.Lower19_72.OuterGeomBridge
open Erdos1066.Lower19_72.OuterWindowExec

/-! ## Section 1: Auxiliary Block-Index & Endpoint Separation Lemmas -/

private lemma poly_next_ne_self {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (i : Fin C.poly.verts.length) : C.poly.v (C.poly.next i) ≠ C.poly.v i := by
  intro h; have hd := C.edge_dist_one i; rw [h, dist_self] at hd; norm_num at hd

private lemma poly_prev_ne_self {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (i : Fin C.poly.verts.length) : C.poly.v (C.poly.prev i) ≠ C.poly.v i := by
  intro h; have hd := C.edge_dist_one (C.poly.prev i); rw [C.poly.next_prev, h, dist_self] at hd; norm_num at hd

lemma leftEndpoint_of_m1_eq_p1 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    {i : Nat} (hi : i < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length)
    (hm1 : ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[i]'hi).isM1 = true)
    {kL : EndKind} {x : Plane}
    (hx : LeftEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length i)
      (winOffExt C r0 rule.la rule.nodes.length (i + 1))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[i]'hi) kL x) :
    kL = .p1 := by
  cases hx with
  | p1 _ => rfl
  | q0 _ htr =>
    exfalso
    rcases ruleBlocks_index_cases nodeGeom rule.la rule.ra rule.nodes hi with
      ⟨h1, hz⟩ | ⟨t, ht, hbt⟩ | ⟨h2, heq⟩
    · rw [ruleBlocks_getElem_la1' nodeGeom rule.nodes h1 hz hi] at hm1; cases hm1
    · have hget := ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht
      simp only [hbt] at hget
      rw [hget] at hm1 htr
      have hna := (hg.hmatch t ht).1
      have htLf := (hg.hm1_nt t ht hm1).2.1
      rcases htr with hA | hB
      · rw [htLf] at hA; cases hA
      · rw [hna] at hB; cases hB
    · rw [ruleBlocks_getElem_ra1' nodeGeom rule.nodes h2 heq hi] at hm1; cases hm1
  | pDeep _ _ _ _ hnm1 => rw [hm1] at hnm1; cases hnm1
  | qDeep _ _ _ _ hnm1 _ => rw [hm1] at hnm1; cases hnm1
  | tApex _ _ _ _ _ hnm1 _ _ _ => rw [hm1] at hnm1; cases hnm1
  | intNbTri _ _ _ _ _ _ _ _ _ hnm1 _ _ _ _ _ => rw [hm1] at hnm1; cases hnm1
  | intNbMidNt _ _ _ _ _ _ _ _ _ _ _ _ hnm1 _ _ _ _ _ _ => rw [hm1] at hnm1; cases hnm1

lemma rightEndpoint_of_m1_eq_p1 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    {j : Nat} (hj : j < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length)
    (hm1 : ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[j]'hj).isM1 = true)
    {kR : EndKind} {y : Plane}
    (hy : RightEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length j)
      (winOffExt C r0 rule.la rule.nodes.length (j + 1))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[j]'hj) kR y) :
    kR = .p1 := by
  cases hy with
  | p1 _ => rfl
  | q0 _ htr =>
    exfalso
    rcases ruleBlocks_index_cases nodeGeom rule.la rule.ra rule.nodes hj with
      ⟨h1, hz⟩ | ⟨t, ht, hbt⟩ | ⟨h2, heq⟩
    · rw [ruleBlocks_getElem_la1' nodeGeom rule.nodes h1 hz hj] at hm1; cases hm1
    · have hget := ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht
      simp only [hbt] at hget
      rw [hget] at hm1 htr
      have hna := (hg.hmatch t ht).1
      have ht0f := (hg.hm1_nt t ht hm1).1
      rcases htr with hA | hB
      · rw [ht0f] at hA; cases hA
      · rw [hna] at hB; cases hB
    · rw [ruleBlocks_getElem_ra1' nodeGeom rule.nodes h2 heq hj] at hm1; cases hm1
  | pDeep _ _ _ _ hnm1 => rw [hm1] at hnm1; cases hnm1
  | qDeep _ _ _ _ hnm1 _ => rw [hm1] at hnm1; cases hnm1
  | tApex _ _ _ _ _ hnm1 _ _ _ => rw [hm1] at hnm1; cases hnm1
  | intNbTri _ _ _ _ _ _ _ _ _ hnm1 _ _ _ _ _ => rw [hm1] at hnm1; cases hnm1
  | intNbMidNt _ _ _ _ _ _ _ _ _ _ _ _ hnm1 _ _ _ _ _ _ => rw [hm1] at hnm1; cases hnm1

lemma leftEndpoint_start_vertex {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : Nat} (ht : t < rule.nodes.length) :
    let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
    let i₀ := winBaseIdx C r0 rule.la
    let off := winOffExt C r0 rule.la rule.nodes.length
    let b := blockOf rule.la t
    have hb : b < blocks.length := by
      rw [ruleBlocks_length]; by_cases h1 : rule.la = 1 <;> simp [b, blockOf, h1] <;> omega
    ∃ kL : EndKind,
      (intLen C (cycShift (numIntervals_pos C) r0 t) = 1 → kL = .p1) ∧
      (2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) → kL = .deep) ∧
      LeftEndpoint C i₀ (off b) (off (b + 1)) (blocks[b]'hb) kL
        (C.poly.v (deg3Idx C (cycShift (numIntervals_pos C) r0 t))) := by
  intro blocks i₀ off b hb
  have hsh : shiftVert C i₀ (off b) = deg3Idx C (cycShift (numIntervals_pos C) r0 t) :=
    shiftVert_winOffExt_blockOf C r0 (by omega)
  have hstep : off (b + 1) = off b + intLen C (cycShift (numIntervals_pos C) r0 t) :=
    winOffExt_blockOf_succ C r0 ht
  have hget : blocks[b]'hb = nodeGeom (rule.nodes[t]'ht) :=
    ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht
  have hm := hg.hmatch t ht
  by_cases h1 : intLen C (cycShift (numIntervals_pos C) r0 t) = 1
  · refine ⟨.p1, fun _ => rfl, fun h2 => by omega, ?_⟩
    rw [← hsh, show off b = off (b + 1) - 1 by omega]
    exact LeftEndpoint.p1 (by omega)
  · have h2 : 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) := by
      have := intLen_pos C (cycShift (numIntervals_pos C) r0 t); omega
    have hnm1 : (blocks[b]'hb).isM1 = false := by
      by_contra h
      have hT : (nodeGeom (rule.nodes[t]'ht)).isM1 = true := by rw [← hget]; exact Bool.eq_true_of_not_eq_false h
      have := hm.2.2.2.2.1 hT; omega
    refine ⟨.deep, fun h => by omega, fun _ => rfl, ?_⟩
    rw [← hsh]
    exact LeftEndpoint.pDeep (off b) le_rfl (by omega) (by rw [hget]; exact hm.1) hnm1

private lemma rightEndpoint_p1_eq {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {i₀ : Fin C.poly.verts.length} {bLo bHi : Nat} {b : GeomBlockSpec} {y : Plane}
    (hy : RightEndpoint C i₀ bLo bHi b .p1 y) :
    y = C.poly.v (shiftVert C i₀ (bLo + 1)) := by
  cases hy; rfl

private lemma rightEndpoint_q0_eq {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {i₀ : Fin C.poly.verts.length} {bLo bHi : Nat} {b : GeomBlockSpec} {y : Plane}
    (hy : RightEndpoint C i₀ bLo bHi b .q0 y) :
    y = qInt (C.poly.v (shiftVert C i₀ bLo)) (C.poly.v (shiftVert C i₀ (bLo + 1))) ∧
    (b.t0 = true ∨ b.isAnc = true) := by
  cases hy with | q0 _ htr => exact ⟨rfl, htr⟩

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

/-- **Universal `pPrev ∉ futureSelSet` Theorem (`winInv_pPrev_notMem_futureSel`):**
Works uniformly for ALL `t ≤ rule.nodes.length` and BOTH `rule.la = 0` and `rule.la = 1`! -/
theorem winInv_pPrev_notMem_futureSel {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t ≤ rule.nodes.length) :
    let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
    let i₀ := winBaseIdx C r0 rule.la
    let off := winOffExt C r0 rule.la rule.nodes.length
    C.poly.v (C.poly.prev (deg3Idx C (cycShift (numIntervals_pos C) r0 t))) ∉
      futureSelSet C i₀ off blocks (blockOf rule.la t) := by
  intro blocks i₀ off hmem
  let b := blockOf rule.la t
  let iCur := deg3Idx C (cycShift (numIntervals_pos C) r0 t)
  let pCur := C.poly.v iCur
  let pPrev := C.poly.v (C.poly.prev iCur)
  have hsh_b : shiftVert C i₀ (off b) = iCur := shiftVert_winOffExt_blockOf C r0 ht
  have hdpP : dist pCur pPrev = 1 := by
    rw [dist_comm]; have := C.edge_dist_one (C.poly.prev iCur); rwa [C.poly.next_prev] at this
  rw [mem_futureSelSet_iff] at hmem
  obtain ⟨_, j0, hj0, kR0, hbj0, hy0⟩ := hmem
  obtain ⟨j, hj, kR, hbj, _, hy, hmin⟩ := rightEndpoint_min_rep hg hbj0 hj0 hy0
  have hnot_eq_p1 : j = b → kR ≠ .p1 := by
    rintro rfl rfl
    have heq := rightEndpoint_p1_eq hy
    have hnext : shiftVert C i₀ (off b + 1) = C.poly.next iCur := by
      rw [← shiftVert_next, hsh_b]
    rw [hnext] at heq
    exact (C.poly.prev_ne_next iCur) (C.poly.v_inj heq)
  have hnot_eq_q0 : j = b → kR ≠ .q0 := by
    rintro rfl rfl
    obtain ⟨heq, htr⟩ := rightEndpoint_q0_eq hy
    have htri_out : isTriEdge M.X C iCur := by
      have := ruleWindowGeom_tri_of_t0 hg hj htr; rwa [hsh_b] at this
    have hnext : shiftVert C i₀ (off b + 1) = C.poly.next iCur := by
      rw [← shiftVert_next, hsh_b]
    rw [hsh_b, hnext] at heq
    exact (deg3_unitNbs_of_tri_out C iCur (deg3Idx_deg C _) htri_out).1 heq.symm
  by_cases hb0 : b = 0
  · have ht0 : t = 0 := by by_cases h1 : rule.la = 1 <;> simp [b, blockOf, h1] at hb0; exact hb0
    have hla0 : rule.la ≠ 1 := by intro h1; simp [b, blockOf, h1] at hb0
    have h0_lt : 0 < rule.nodes.length := hg.hnodes_pos
    have h0_bl : 0 < blocks.length := by rw [ruleBlocks_length]; omega
    by_cases hj0' : j = 0
    · subst hj0'
      cases hk : kR with
      | p1 => exact hnot_eq_p1 hb0.symm hk
      | q0 => exact hnot_eq_q0 hb0.symm hk
      | deep =>
        rw [hk] at hy
        have hnm1 : (nodeGeom (rule.nodes[0]'h0_lt)).isM1 = false := by
          have h1 := (RightEndpoint.not_anc_m1_of_deep hy).2
          have hget := ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes h0_lt
          simp only [blockOf, hla0, ↓reduceIte] at hget; rwa [← hget]
        have hT := hg.hT_bound 0 h0_lt hnm1
        have hstep0 := winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) h0_lt
        simp only [blockOf, hla0, ↓reduceIte] at hstep0
        have hsh0 : shiftVert C i₀ (off 0) = deg3Idx C (cycShift (numIntervals_pos C) r0 0) := by
          simpa [b, hb0, iCur, ht0] using hsh_b
        have hgt := (singleBlock_dist_gt_one_of_deep_shift C i₀ (cycShift (numIntervals_pos C) r0 0)
          hsh0 hstep0 hT _ hy).1
        have hCur0 : deg3Idx C (cycShift (numIntervals_pos C) r0 0) = iCur := by simp [iCur, ht0]
        rw [hCur0] at hgt; linarith
    · have hj1 : 0 < j := by omega
      obtain ⟨kL, hkL1, hkL2, hx0⟩ := leftEndpoint_start_vertex hg h0_lt
      simp only [blockOf, hla0, ↓reduceIte] at hx0
      have hsh0 : deg3Idx C (cycShift (numIntervals_pos C) r0 0) = iCur := by simp [iCur, ht0]
      rw [hsh0] at hx0
      by_cases hadj : j = 1 ∧ intLen C (cycShift (numIntervals_pos C) r0 0) = 1 ∧ (kR = .p1 ∨ kR = .q0)
      · obtain ⟨rfl, hl1, hk1 | hk1⟩ := hadj
        · subst hk1
          have heq := rightEndpoint_p1_eq hy
          have hstep0 := winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) h0_lt
          simp only [blockOf, hla0, ↓reduceIte, hl1] at hstep0
          have hstep0' : off 1 = off 0 + 1 := hstep0
          have hof0 : off 0 = 0 := by simp [off, winOffExt, hla0, winOff]
          have hsh2 : shiftVert C i₀ (off 1 + 1) = shiftVert C iCur 2 := by
            rw [show off 1 + 1 = 0 + 2 by omega, ← shiftVert_add]
            have : shiftVert C i₀ 0 = iCur := by simpa [hof0, hb0] using hsh_b
            rw [this]
          have hv6 : 6 ≤ C.poly.verts.length := by
            have := intLen_add_five_le_verts_length C r0; have := intLen_pos C r0; omega
          rw [hsh2] at heq
          exact shiftVert_ne_prev_of_range C iCur (p := 2) (by omega) (by omega) (C.poly.v_inj heq).symm
        · subst hk1
          obtain ⟨heq, _⟩ := rightEndpoint_q0_eq hy
          have hstep0 := winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) h0_lt
          simp only [blockOf, hla0, ↓reduceIte, hl1] at hstep0
          have hof0 : off 0 = 0 := by simp [off, winOffExt, hla0, winOff]
          have hsh1 : shiftVert C i₀ (off 1) = C.poly.next iCur := by
            rw [show off 1 = off 0 + 1 by omega, ← shiftVert_next, show shiftVert C i₀ (off 0) = iCur by simpa [hb0] using hsh_b]
          have hsh2 : shiftVert C i₀ (off 1 + 1) = C.poly.next (C.poly.next iCur) := by
            rw [← shiftVert_next, hsh1]
          rw [hsh1, hsh2] at heq
          have hqd := (qInt_dists (C.edge_dist_one (C.poly.next iCur))).1
          rw [← heq] at hqd
          exact dist_prev_next_ne_one C iCur (by rwa [dist_comm])
      · have hnm : NonModeledPair blocks 0 j kL kR := by
          unfold NonModeledPair
          have hget0 : blocks.getD 0 defaultBlockSpec = blocks[0]'h0_bl := list_getD_eq_getElem' ..
          have hgetj : blocks.getD j defaultBlockSpec = blocks[j]'hj := list_getD_eq_getElem' ..
          by_cases hj1' : j = 1
          · subst hj1'
            simp only [↓reduceIte, hget0, hgetj]
            by_cases hmL : (blocks[0]'h0_bl).isM1 = true <;> by_cases hmR : (blocks[1]'hj).isM1 = true
            · simp only [hmL, hmR, Bool.not_true, and_self, Bool.false_eq_true, ↓reduceIte]
              exact ⟨leftEndpoint_of_m1_eq_p1 hg h0_bl hmL hx0, rightEndpoint_of_m1_eq_p1 hg hj hmR hy⟩
            · have hmRf : (blocks[1]'hj).isM1 = false := Bool.eq_false_iff.mpr hmR
              simp only [hmL, hmRf, Bool.not_true, Bool.not_false, and_true, Bool.false_eq_true, ↓reduceIte]
              have hl1 : intLen C (cycShift (numIntervals_pos C) r0 0) = 1 := by
                have hget_0 := ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes h0_lt
                simp only [blockOf, hla0, ↓reduceIte] at hget_0
                exact (hg.hmatch 0 h0_lt).2.2.2.2.1 (hget_0 ▸ hmL)
              have hkR_d : kR = .deep := by
                cases kR with | deep => rfl | p1 => exact absurd ⟨rfl, hl1, Or.inl rfl⟩ hadj | q0 => exact absurd ⟨rfl, hl1, Or.inr rfl⟩ hadj
              exact ⟨leftEndpoint_of_m1_eq_p1 hg h0_bl hmL hx0, hkR_d⟩
            · have hmLf : (blocks[0]'h0_bl).isM1 = false := Bool.eq_false_iff.mpr hmL
              simp only [hmLf, hmR, Bool.not_false, Bool.not_true, true_and, Bool.false_eq_true, ↓reduceIte]
              have hkR_p1 : kR = .p1 := rightEndpoint_of_m1_eq_p1 hg hj hmR hy
              have hlen2 : 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 0) := by
                have := intLen_pos C (cycShift (numIntervals_pos C) r0 0)
                by_contra h; exact hadj ⟨rfl, by omega, Or.inl hkR_p1⟩
              exact ⟨hkL2 hlen2, hkR_p1⟩
            · have hmLf : (blocks[0]'h0_bl).isM1 = false := Bool.eq_false_iff.mpr hmL
              have hmRf : (blocks[1]'hj).isM1 = false := Bool.eq_false_iff.mpr hmR
              simp only [hmLf, hmRf, Bool.not_false, and_self, ↓reduceIte]
              have hne_q0L : kL ≠ .q0 := by
                by_cases hl1 : intLen C (cycShift (numIntervals_pos C) r0 0) = 1
                · rw [hkL1 hl1]; decide
                · rw [hkL2 (by have := intLen_pos C (cycShift (numIntervals_pos C) r0 0); omega)]; decide
              split_ifs with htr
              · refine ⟨hne_q0L, ?_⟩
                intro hkRq
                have hmin1 := hmin (by omega) hkRq
                rw [hgetj, hget0] at hmin1
                rcases htr with ⟨hanc0, _⟩ | ⟨hanc1, htL0⟩ | ⟨_, hanc1f, htL0, _⟩
                · have hget_0 := ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes h0_lt
                  simp only [blockOf, hla0, ↓reduceIte] at hget_0
                  rw [hget_0, (hg.hmatch 0 h0_lt).1] at hanc0; cases hanc0
                · rcases hmin1 with ⟨_, ht01f⟩ | ⟨hanc1f, _, _⟩
                  · have hget_0 := ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes h0_lt
                    simp only [blockOf, hla0, ↓reduceIte] at hget_0
                    rcases ruleBlocks_index_cases nodeGeom rule.la rule.ra rule.nodes hj with
                      ⟨h1, _⟩ | ⟨t1, ht1, hbt1⟩ | ⟨hra1, heq1⟩
                    · exact absurd h1 hla0
                    · have hget1 := ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht1
                      simp only [hbt1] at hget1
                      rw [hget1, (hg.hmatch t1 ht1).1] at hanc1; cases hanc1
                    · have hk1 : rule.nodes.length = 1 := by simp only [blockOf, hla0, ↓reduceIte] at heq1; omega
                      have hb1_eq := ruleBlocks_getElem_ra1' nodeGeom rule.nodes hra1 heq1 hj
                      rw [hb1_eq] at ht01f; dsimp only [rightAncSpec] at ht01f
                      rw [hk1] at ht01f
                      rw [list_getD_eq_getElem' (rule.nodes.map nodeGeom) 0 defaultBlockSpec (by simp; omega)] at ht01f
                      simp only [List.getElem_map] at ht01f
                      rw [← hget_0, htL0] at ht01f; cases ht01f
                  · rw [hanc1] at hanc1f; cases hanc1f
                · rcases hmin1 with ⟨hanc1, _⟩ | ⟨_, _, htL0f⟩
                  · rw [hanc1] at hanc1f; cases hanc1f
                  · rw [htL0] at htL0f; cases htL0f
              · by_cases hl1 : intLen C (cycShift (numIntervals_pos C) r0 0) = 1
                · have hkRd : kR = .deep := by
                    cases kR with | deep => rfl | p1 => exact absurd ⟨rfl, hl1, Or.inl rfl⟩ hadj | q0 => exact absurd ⟨rfl, hl1, Or.inr rfl⟩ hadj
                  simp [hkRd]
                · have hkLd : kL = .deep := hkL2 (by have := intLen_pos C (cycShift (numIntervals_pos C) r0 0); omega)
                  simp [hkLd]
          · simp only [hj1', ↓reduceIte]
            have hne_q0L : kL ≠ .q0 := by
              by_cases hl1 : intLen C (cycShift (numIntervals_pos C) r0 0) = 1
              · rw [hkL1 hl1]; decide
              · rw [hkL2 (by have := intLen_pos C (cycShift (numIntervals_pos C) r0 0); omega)]; decide
            split_ifs with h3
            · intro h; exact hne_q0L h.1
            · exact ⟨fun hq => absurd hq hne_q0L, fun hq => hmin (by omega) hq⟩
        have hgt := (hcf hj1 hj hx0 hy hnm).1
        linarith
  · -- Case `b ≥ 1`:
    have hbm_lt : b - 1 < blocks.length := by
      dsimp only [blocks]; rw [ruleBlocks_length]
      by_cases h1 : rule.la = 1 <;> simp [b, blockOf, h1] at hb0 ⊢ <;> omega
    have hpos_bm : off (b - 1) + 1 ≤ off b := by
      have := ruleWindowGeom_block_len_pos hg hbm_lt; rwa [show b - 1 + 1 = b by omega] at this
    have hpPrev_eq : pPrev = C.poly.v (shiftVert C i₀ (off b - 1)) := by
      dsimp only [pPrev]; congr 1
      have h1 := shiftVert_next C i₀ (off b - 1)
      rw [show off b - 1 + 1 = off b by omega, hsh_b] at h1; rw [← h1, C.poly.prev_next]
    have hx_bm : LeftEndpoint C i₀ (off (b - 1)) (off (b - 1 + 1)) (blocks[b - 1]'hbm_lt) .p1 pPrev := by
      rw [hpPrev_eq, show b - 1 + 1 = b by omega]
      exact LeftEndpoint.p1 hpos_bm
    have hlt_bm : b - 1 < j := by omega
    have hnm : NonModeledPair blocks (b - 1) j .p1 kR := by
      unfold NonModeledPair
      have hgetL : blocks.getD (b - 1) defaultBlockSpec = blocks[b - 1]'hbm_lt := list_getD_eq_getElem' ..
      have hgetR : blocks.getD j defaultBlockSpec = blocks[j]'hj := list_getD_eq_getElem' ..
      by_cases hjb : j = b
      · subst hjb
        have hadj : b - 1 + 1 = b := by omega
        simp only [hadj, ↓reduceIte, hgetL, hgetR]
        have hkRd : kR = .deep := by
          cases hk : kR with | deep => rfl | p1 => exact absurd hk (hnot_eq_p1 rfl) | q0 => exact absurd hk (hnot_eq_q0 rfl)
        have hmRf : (blocks[b]'hj).isM1 = false := (RightEndpoint.not_anc_m1_of_deep (hkRd ▸ hy)).2
        cases hmL : (blocks[b - 1]'hbm_lt).isM1 with
        | true => simp [hmRf, hkRd]
        | false =>
          simp only [hmRf, Bool.not_false, and_self, ↓reduceIte]
          split_ifs <;> simp [hkRd]
      · have hne_adj : j ≠ b - 1 + 1 := by omega
        simp only [hne_adj, ↓reduceIte]
        split_ifs with h3
        · intro h; cases h.1
        · exact ⟨(fun h => nomatch h), fun hq => hmin (by omega) hq⟩
    have hgt := (hcf hlt_bm hj hx_bm hy hnm).1
    rw [dist_self] at hgt; linarith

/-- **Unique Interior Neighbor `w0 ∉ futureSelSet` Theorem (`winInv_w0_notMem_futureSel`):**
At ANY non-triangular start edge of interval `t < k` (both non-`M1` and `M1`!), the unique interior
neighbor `w0` of `pCur = v (deg3Idx C (r0 + t))` satisfies `w0 ∉ futureSelSet ... (blockOf la t)`! -/
theorem winInv_w0_notMem_futureSel {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnt : ¬ isTriEdge M.X C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)))
    {w0 : Plane} (hw0_nb : w0 ∈ unitNbs M.X (C.poly.v (deg3Idx C (cycShift (numIntervals_pos C) r0 t))))
    (hw0_ne_pN : w0 ≠ C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 t)))) :
    let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
    let i₀ := winBaseIdx C r0 rule.la
    let off := winOffExt C r0 rule.la rule.nodes.length
    w0 ∉ futureSelSet C i₀ off blocks (blockOf rule.la t) := by
  intro blocks i₀ off hmem
  let b := blockOf rule.la t
  let r := cycShift (numIntervals_pos C) r0 t
  let iCur := deg3Idx C r
  let pCur := C.poly.v iCur
  have hsh_b : shiftVert C i₀ (off b) = iCur := shiftVert_winOffExt_blockOf C r0 (by omega)
  have hdw0 : dist pCur w0 = 1 := (Finset.mem_filter.mp hw0_nb).2
  have hb_lt : b < blocks.length := by
    rw [ruleBlocks_length]; by_cases h1 : rule.la = 1 <;> simp [b, blockOf, h1] <;> omega
  have hget_b : blocks[b]'hb_lt = nodeGeom (rule.nodes[t]'ht) :=
    ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht
  have hstep_b : off (b + 1) = off b + intLen C r := winOffExt_blockOf_succ C r0 ht
  rw [mem_futureSelSet_iff] at hmem
  obtain ⟨_, j0, hj0, kR0, hbj0, hy0⟩ := hmem
  obtain ⟨j, hj, kR, hbj, _, hy, hmin⟩ := rightEndpoint_min_rep hg hbj0 hj0 hy0
  by_cases hjb : j = b
  · subst hjb
    cases hkR : kR with
    | p1 =>
      rw [hkR] at hy
      have heq := rightEndpoint_p1_eq hy
      have hnext : shiftVert C i₀ (off b + 1) = C.poly.next iCur := by rw [← shiftVert_next, hsh_b]
      rw [hnext] at heq; exact hw0_ne_pN heq
    | q0 =>
      rw [hkR] at hy
      obtain ⟨_, htr⟩ := rightEndpoint_q0_eq hy
      have := ruleWindowGeom_tri_of_t0 hg hj htr
      rw [hsh_b] at this; exact hnt this
    | deep =>
      rw [hkR] at hy
      have hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false := by
        have h1 := (RightEndpoint.not_anc_m1_of_deep hy).2; rwa [← hget_b]
      have hgt := (singleBlock_dist_gt_one_of_deep_shift C i₀ r hsh_b hstep_b (hg.hT_bound t ht hnm1) _ hy).1
      linarith
  · obtain ⟨kL, hkL1, hkL2, hx_b⟩ := leftEndpoint_start_vertex hg ht
    have hlt_bj : b < j := by omega
    by_cases hadj1 : j = b + 1 ∧ intLen C r = 1 ∧ (kR = .p1 ∨ kR = .q0)
    · obtain ⟨rfl, hl1, hk1 | hk1⟩ := hadj1
      · subst hk1
        have heq := rightEndpoint_p1_eq hy
        have hsh1 : shiftVert C i₀ (off (b + 1)) = C.poly.next iCur := by
          rw [hstep_b, hl1, ← shiftVert_next, hsh_b]
        have hsh2 : shiftVert C i₀ (off (b + 1) + 1) = C.poly.next (C.poly.next iCur) := by
          rw [← shiftVert_next, hsh1]
        rw [hsh2] at heq; rw [heq] at hdw0
        have h1 := dist_prev_next_ne_one C (C.poly.next iCur)
        rw [C.poly.prev_next] at h1; exact h1 hdw0
      · subst hk1
        obtain ⟨heq, _⟩ := rightEndpoint_q0_eq hy
        have hsh1 : shiftVert C i₀ (off (b + 1)) = C.poly.next iCur := by
          rw [hstep_b, hl1, ← shiftVert_next, hsh_b]
        have hsh2 : shiftVert C i₀ (off (b + 1) + 1) = C.poly.next (C.poly.next iCur) := by
          rw [← shiftVert_next, hsh1]
        rw [hsh1, hsh2] at heq
        have hqd := (qInt_dists (C.edge_dist_one (C.poly.next iCur))).1
        rw [← heq] at hqd
        exact hnt ((isTriEdge_iff_exists_common_nb C iCur).mpr
          ⟨w0, (Finset.mem_filter.mp hw0_nb).1, hdw0, hqd⟩)
    · have hnm : NonModeledPair blocks b j kL kR := by
        unfold NonModeledPair
        have hgetL : blocks.getD b defaultBlockSpec = blocks[b]'hb_lt := list_getD_eq_getElem' ..
        have hgetR : blocks.getD j defaultBlockSpec = blocks[j]'hj := list_getD_eq_getElem' ..
        have hne_q0L : kL ≠ .q0 := by
          by_cases hl1 : intLen C r = 1
          · rw [hkL1 hl1]; decide
          · rw [hkL2 (by change 2 ≤ intLen C r; have := intLen_pos C r; omega)]; decide
        by_cases hj1' : j = b + 1
        · subst hj1'
          simp only [↓reduceIte, hgetL, hgetR]
          cases hmL : (blocks[b]'hb_lt).isM1 with
          | true =>
            have hl1 : intLen C r = 1 := (hg.hmatch t ht).2.2.2.2.1 (hget_b ▸ hmL)
            cases hmR : (blocks[b + 1]'hj).isM1 with
            | true =>
              simp only [Bool.not_true, and_self, Bool.false_eq_true, ↓reduceIte]
              exact ⟨hkL1 hl1, rightEndpoint_of_m1_eq_p1 hg hj hmR hy⟩
            | false =>
              simp only [Bool.not_true, Bool.not_false, and_true, Bool.false_eq_true, ↓reduceIte]
              have hkRd : kR = .deep := by
                cases kR with | deep => rfl | p1 => exact absurd ⟨rfl, hl1, Or.inl rfl⟩ hadj1 | q0 => exact absurd ⟨rfl, hl1, Or.inr rfl⟩ hadj1
              exact ⟨hkL1 hl1, hkRd⟩
          | false =>
            simp only [Bool.not_false, true_and]
            cases hmR : (blocks[b + 1]'hj).isM1 with
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have hkRp1 : kR = .p1 := rightEndpoint_of_m1_eq_p1 hg hj hmR hy
              have h2 : 2 ≤ intLen C r := by
                have := intLen_pos C r; by_contra h; exact hadj1 ⟨rfl, by omega, Or.inl hkRp1⟩
              exact ⟨hkL2 h2, hkRp1⟩
            | false =>
              simp only [Bool.not_false, ↓reduceIte]
              split_ifs with htr
              · refine ⟨hne_q0L, fun hkRq => ?_⟩
                have hmin1 := hmin (by omega) hkRq
                change (blocks.getD (b + 1) defaultBlockSpec).isAnc = true ∧
                  (!(blocks.getD (b + 1) defaultBlockSpec).t0) = true ∨
                  (!(blocks.getD (b + 1) defaultBlockSpec).isAnc) = true ∧
                  (blocks.getD (b + 1) defaultBlockSpec).t0 = true ∧
                  (!(blocks.getD (b + 1 - 1) defaultBlockSpec).tL) = true at hmin1
                rw [show b + 1 - 1 = b by omega, hgetR, hgetL] at hmin1
                rcases htr with ⟨hancL, _⟩ | ⟨hancR, htLL⟩ | ⟨_, hancRf, htLL, _⟩
                · rw [hget_b, (hg.hmatch t ht).1] at hancL; cases hancL
                · rcases hmin1 with ⟨_, ht0Rf⟩ | ⟨hancRf', _, _⟩
                  · rcases ruleBlocks_index_cases nodeGeom rule.la rule.ra rule.nodes hj with
                      ⟨_, hz⟩ | ⟨t1, ht1, hbt1⟩ | ⟨hra1, heq1⟩
                    · omega
                    · have hget1 := ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht1
                      simp only [hbt1] at hget1
                      rw [hget1, (hg.hmatch t1 ht1).1] at hancR; cases hancR
                    · have ht_last : t + 1 = rule.nodes.length := by
                        by_cases h1 : rule.la = 1 <;> simp [b, blockOf, h1] at heq1 <;> omega
                      have hbeq := ruleBlocks_getElem_ra1' nodeGeom rule.nodes hra1 heq1 hj
                      rw [hbeq] at ht0Rf; dsimp only [rightAncSpec] at ht0Rf
                      rw [list_getD_eq_getElem' (rule.nodes.map nodeGeom) (rule.nodes.length - 1) defaultBlockSpec (by simp; omega)] at ht0Rf
                      simp only [List.getElem_map] at ht0Rf
                      have hteq : rule.nodes.length - 1 = t := by omega
                      simp only [hteq] at ht0Rf
                      rw [← hget_b, htLL] at ht0Rf; cases ht0Rf
                  · rw [hancR] at hancRf'; cases hancRf'
                · rcases hmin1 with ⟨hancR, _⟩ | ⟨_, _, htLLf⟩
                  · rw [hancR] at hancRf; cases hancRf
                  · rw [htLL] at htLLf; cases htLLf
              · by_cases hl1 : intLen C r = 1
                · have hkRd : kR = .deep := by
                    cases kR with | deep => rfl | p1 => exact absurd ⟨rfl, hl1, Or.inl rfl⟩ hadj1 | q0 => exact absurd ⟨rfl, hl1, Or.inr rfl⟩ hadj1
                  simp [hkRd]
                · have hkLd : kL = .deep := hkL2 (by change 2 ≤ intLen C r; have := intLen_pos C r; omega)
                  simp [hkLd]
        · simp only [hj1', ↓reduceIte]
          split_ifs with h3
          · intro h; exact hne_q0L h.1
          · exact ⟨fun hq => absurd hq hne_q0L, fun hq => hmin (by omega) hq⟩
      have hgt := (hcf hlt_bj hj hx_b hy hnm).1
      linarith

/-- Helper: for `.std Fs` or `.m1 Fm`, `qInt (prev iCur) iCur` (`LeftEndpoint (b - 1) .q0`)
can NEVER belong to `juncProc F`! -/
lemma winInv_not_qPrev_mem_proc {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : Nat} (ht : t ≤ rule.nodes.length)
    {F : JuncFrontier M} {tL_in : Bool}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in F)
    (hstd_q : ∀ Fs, F = .std Fs → Fs.qCur = none →
      blockOf rule.la t = 0 ∨
      ∃ hbl : blockOf rule.la t - 1 < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length,
        ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t - 1]'hbl).isAnc = false ∧
        ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t - 1]'hbl).tL = false)
    (hm1_q : ∀ Fm, F = .m1 Fm →
      0 < t ∧ intLen C (cycShift (numIntervals_pos C) r0 (t - 1)) = 1 ∧
      ¬ isTriEdge M.X C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t - 1))))
    (hnot_m1In : ∀ Fmi, F ≠ .m1In Fmi)
    (hb_pos : 0 < blockOf rule.la t)
    (hbm : blockOf rule.la t - 1 < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length)
    {x : Plane} (hx : x ∈ juncProc F)
    (hxL : LeftEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t - 1))
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t - 1]'hbm) .q0 x) :
    False := by
  let i₀ := winBaseIdx C r0 rule.la
  let off := winOffExt C r0 rule.la rule.nodes.length
  let b := blockOf rule.la t
  let r := cycShift (numIntervals_pos C) r0 t
  have hsh_b : shiftVert C i₀ (off b) = deg3Idx C r := shiftVert_winOffExt_blockOf C r0 ht
  have hpos_bm : off (b - 1) + 1 ≤ off b := by
    have := ruleWindowGeom_block_len_pos hg hbm; rwa [show b - 1 + 1 = b by omega] at this
  have hprev_v : C.poly.prev (deg3Idx C r) = shiftVert C i₀ (off b - 1) := by
    have h1 := shiftVert_next C i₀ (off b - 1)
    rw [show off b - 1 + 1 = off b by omega, hsh_b] at h1; rw [← h1, C.poly.prev_next]
  obtain ⟨hxe, htrL⟩ := leftEndpoint_q0_eq hxL
  have htri_in : isTriEdge M.X C (C.poly.prev (deg3Idx C r)) := by
    have := ruleWindowGeom_tri_of_tL hg hbm htrL
    dsimp only at this
    rwa [show b - 1 + 1 = b by omega, hsh_b] at this
  cases F with
  | m1In Fmi => exact absurd rfl (hnot_m1In Fmi)
  | m1 Fm =>
    obtain ⟨ht_pos, hl1, hnt_prev⟩ := hm1_q Fm rfl
    have hprev_eq : C.poly.prev (deg3Idx C r) = deg3Idx C (cycShift (numIntervals_pos C) r0 (t - 1)) := by
      have h1 := intLen_eq_one_next_eq C (cycShift (numIntervals_pos C) r0 (t - 1)) hl1
      rw [cycShift_add, show t - 1 + 1 = t by omega] at h1; rw [← h1, C.poly.prev_next]
    rw [hprev_eq] at htri_in; exact hnt_prev htri_in
  | std Fs =>
    obtain ⟨hFcov, _⟩ := hcov
    cases hq : Fs.qCur with
    | some q =>
      have hqe : q = x := by rw [hxe, hsh_b, ← hprev_v]; exact (hFcov.hq_tri q hq).2
      exact (Fs.hq_sub q hq).2.1 (hqe ▸ hx)
    | none =>
      rcases hstd_q Fs rfl hq with hb0 | ⟨_, hna, htLf⟩
      · omega
      · rcases htrL with htL | hanc
        · rw [htLf] at htL; cases htL
        · rw [hna] at hanc; cases hanc

/-- **Universal Deep-Vertex Freshness & Separation (`winInv_deep_dist_gt_one`):**
For ANY `.deep` `RightEndpoint` `y` of non-`M1` interval `t < k` (`y ∈ M.X`, `F ≠ .m1In`),
EVERY processed vertex `x ∈ juncProc F` (including `pCur`!) satisfies
**`1 < dist x y ∧ dist x y ≠ 1 ∧ x ≠ y`**, and `y ∉ juncCharged F`! -/
theorem winInv_deep_dist_gt_one {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {F : JuncFrontier M} {tL_in : Bool}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in F)
    (hinv : WinInv C nodeGeom r0 rule t F)
    (hnot_m1In : ∀ Fmi, F ≠ .m1In Fmi)
    {y : Plane} (hyX : y ∈ M.X)
    (hy : RightEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'(by
        rw [ruleBlocks_length]; by_cases h1 : rule.la = 1 <;> simp [blockOf, h1] <;> omega))
      .deep y) :
    y ∉ juncCharged F ∧
    (∀ x ∈ juncProc F, 1 < dist x y ∧ dist x y ≠ 1 ∧ x ≠ y) := by
  let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
  let i₀ := winBaseIdx C r0 rule.la
  let off := winOffExt C r0 rule.la rule.nodes.length
  let b := blockOf rule.la t
  let r := cycShift (numIntervals_pos C) r0 t
  have hb_lt : b < blocks.length := by
    rw [ruleBlocks_length]; by_cases h1 : rule.la = 1 <;> simp [b, blockOf, h1] <;> omega
  have hsh_b : shiftVert C i₀ (off b) = deg3Idx C r := shiftVert_winOffExt_blockOf C r0 (by omega)
  have hstep_b : off (b + 1) = off b + intLen C r := winOffExt_blockOf_succ C r0 ht
  have hget_b : blocks[b]'hb_lt = nodeGeom (rule.nodes[t]'ht) :=
    ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht
  have hy_fut : y ∈ futureSelSet C i₀ off blocks b :=
    (mem_futureSelSet_iff ..).mpr ⟨hyX, b, hb_lt, .deep, le_rfl, hy⟩
  refine ⟨Finset.disjoint_right.mp (hinv.hch_disj hnot_m1In) hy_fut, fun x hx => ?_⟩
  rcases hinv.hown x hx with rfl | ⟨i0, hi0, hbl0, kL0, hx0⟩
  · rw [hsh_b]
    exact singleBlock_dist_gt_one_of_deep_shift C i₀ r hsh_b hstep_b (hg.hT_bound t ht hnm1) _ hy
  · obtain ⟨i, hi, kL, _, hib, hxL, hmax⟩ := leftEndpoint_max_rep hg hi0 (le_of_lt hb_lt) hx0
    have hnm : NonModeledPair blocks i b kL .deep := by
      apply nonModeledPair_deep_right hib hb_lt (by rw [hget_b]; exact hnm1)
      · intro hadj; dsimp only; intro _ hkq
        subst hkq
        have hi_eq : i = b - 1 := by omega
        have hxL' : LeftEndpoint C i₀ (off (b - 1)) (off b) (blocks[b - 1]'(hi_eq ▸ hi)) .q0 x := by
          subst hi_eq; rwa [show b - 1 + 1 = b by omega] at hxL
        exact winInv_not_qPrev_mem_proc hg (by omega) hcov
          (fun Fs hF => (hinv.hstd Fs hF).2.1)
          (fun Fm hF => let hm := hinv.hm1 Fm hF; ⟨hm.1, hm.2.1, hm.2.2.1⟩)
          hnot_m1In (by omega) (hi_eq ▸ hi) hx hxL'
      · exact fun hge hq => hmax (by omega) hq
      · exact fun hadj hm1i => leftEndpoint_of_m1_eq_p1 hg hi hm1i hxL
    exact hcf hib hb_lt hxL hy hnm

/-- **Universal Next-Vertex Freshness & 1-Hop Separation (`winInv_pNext_fresh`):**
Works for ALL THREE constructors (`.std`, `.m1`, `.m1In`) whenever `b = blockOf la t < blocks.length`! -/
theorem winInv_pNext_fresh {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t ≤ rule.nodes.length)
    (hb_lt : blockOf rule.la t < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length)
    {F : JuncFrontier M} {tL_in : Bool}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in F)
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t) (juncProc F))
    (hstd_q : ∀ Fs, F = .std Fs → Fs.qCur = none →
      blockOf rule.la t = 0 ∨
      ∃ hbl : blockOf rule.la t - 1 < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length,
        ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t - 1]'hbl).isAnc = false ∧
        ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t - 1]'hbl).tL = false)
    (hm1_q : ∀ Fm, F = .m1 Fm →
      0 < t ∧ intLen C (cycShift (numIntervals_pos C) r0 (t - 1)) = 1 ∧
      ¬ isTriEdge M.X C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t - 1))) ∧
      (∀ q, Fm.qLeft = some q →
        1 < blockOf rule.la t ∧
        ∃ hbl : blockOf rule.la t - 2 < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length,
          LeftEndpoint C (winBaseIdx C r0 rule.la)
            (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t - 2))
            (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t - 1))
            ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t - 2]'hbl) .q0 q))
    (hm1In_q : ∀ Fmi, F = .m1In Fmi →
      ∃ ht' : t < rule.nodes.length, (nodeGeom (rule.nodes[t]'ht')).isM1 = true) :
    let iCur := deg3Idx C (cycShift (numIntervals_pos C) r0 t)
    let pNext := C.poly.v (C.poly.next iCur)
    pNext ∉ juncProc F ∧
    (∀ Fm, F = .m1 Fm → ∀ q, Fm.qLeft = some q → q ≠ pNext ∧ dist q pNext ≠ 1) ∧
    (∀ x ∈ juncProc F, dist x pNext = 1 → x = C.poly.v iCur) := by
  let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
  let i₀ := winBaseIdx C r0 rule.la
  let off := winOffExt C r0 rule.la rule.nodes.length
  let b := blockOf rule.la t
  let r := cycShift (numIntervals_pos C) r0 t
  let iCur := deg3Idx C r
  let pNext := C.poly.v (C.poly.next iCur)
  have hb_lt' : b < blocks.length := hb_lt
  have hsh_b : shiftVert C i₀ (off b) = iCur := shiftVert_winOffExt_blockOf C r0 ht
  have hsh_n : shiftVert C i₀ (off b + 1) = C.poly.next iCur := by rw [← shiftVert_next, hsh_b]
  have hpos_b : off b + 1 ≤ off (b + 1) := ruleWindowGeom_block_len_pos hg hb_lt
  have hy_pN : RightEndpoint C i₀ (off b) (off (b + 1)) (blocks[b]'hb_lt) .p1 pNext := by
    dsimp only [pNext]; rw [← hsh_n]; exact RightEndpoint.p1 hpos_b
  have hsep_proc : ∀ x ∈ juncProc F, x ≠ C.poly.v iCur → x ≠ pNext ∧ dist x pNext ≠ 1 := by
    intro x hx hne
    rcases hown x hx with rfl | ⟨i0, hi0, hbl0, kL0, hx0⟩
    · exact absurd (by rw [hsh_b]) hne
    · obtain ⟨i, hi, kL, _, hib, hxL, hmax⟩ := leftEndpoint_max_rep hg hi0 (by omega) hx0
      by_cases hadj : i + 1 = b ∧ kL = .p1
      · obtain ⟨hadj', rfl⟩ := hadj
        have hxe := leftEndpoint_p1_eq hxL
        have hpos_i : off i + 1 ≤ off b := by
          have := ruleWindowGeom_block_len_pos hg hi; rwa [hadj'] at this
        have hprev : shiftVert C i₀ (off (i + 1) - 1) = C.poly.prev iCur := by
          rw [hadj']
          have h1 := shiftVert_next C i₀ (off b - 1)
          rw [show off b - 1 + 1 = off b by omega, hsh_b] at h1; rw [← h1, C.poly.prev_next]
        rw [hprev] at hxe; rw [hxe]
        exact ⟨fun h => (C.poly.prev_ne_next iCur) (C.poly.v_inj h), dist_prev_next_ne_one C iCur⟩
      · by_cases hadj_q0 : i + 1 = b ∧ kL = .q0
        · obtain ⟨hadj', rfl⟩ := hadj_q0
          have hieq : i = b - 1 := by omega
          have hxL' : LeftEndpoint C i₀ (off (b - 1)) (off b) (blocks[b - 1]'(hieq ▸ hi)) .q0 x := by
            subst hieq; rwa [show b - 1 + 1 = b by omega] at hxL
          cases F with
          | std _ | m1 _ =>
            exact False.elim (winInv_not_qPrev_mem_proc hg ht hcov hstd_q
              (fun Fm hF => let hm := hm1_q Fm hF; ⟨hm.1, hm.2.1, hm.2.2.1⟩)
              (fun _ h => by cases h) (by omega) (hieq ▸ hi) hx hxL')
          | m1In Fmi =>
            obtain ⟨ht', hm1T⟩ := hm1In_q Fmi rfl
            have hnt_cur : ¬ isTriEdge M.X C iCur := (hg.hm1_nt t ht' hm1T).2.2
            obtain ⟨hxe, _⟩ := leftEndpoint_q0_eq hxL'
            have hpos_bm : off (b - 1) + 1 ≤ off b := by
              have := ruleWindowGeom_block_len_pos hg (m := b - 1) (hieq ▸ hi)
              rwa [show b - 1 + 1 = b by omega] at this
            have hprev : shiftVert C i₀ (off b - 1) = C.poly.prev iCur := by
              have h1 := shiftVert_next C i₀ (off b - 1)
              rw [show off b - 1 + 1 = off b by omega, hsh_b] at h1; rw [← h1, C.poly.prev_next]
            rw [hprev, hsh_b] at hxe
            have hqd := qInt_dists (C.edge_dist_one (C.poly.prev iCur))
            rw [C.poly.next_prev, ← hxe] at hqd
            refine ⟨fun h => dist_prev_next_ne_one C iCur
              (by change dist (C.poly.v (C.poly.prev iCur)) pNext = 1; rw [← h]; exact hqd.1), fun hd => ?_⟩
            exact hnt_cur ((isTriEdge_iff_exists_common_nb C iCur).mpr ⟨x, Fmi.hproc_sub hx, hqd.2, by rwa [dist_comm]⟩)
        · have hnm : NonModeledPair blocks i b kL .p1 := by
            unfold NonModeledPair
            have hgetL : blocks.getD i defaultBlockSpec = blocks[i]'hi := list_getD_eq_getElem' ..
            have hgetR : blocks.getD b defaultBlockSpec = blocks[b]'hb_lt := list_getD_eq_getElem' ..
            by_cases h1 : b = i + 1
            · have hkLd : kL = .deep := by
                cases kL with
                | deep => rfl
                | p1 => exact absurd ⟨h1.symm, rfl⟩ hadj
                | q0 => exact absurd ⟨h1.symm, rfl⟩ hadj_q0
              have hmLf : (blocks[i]'hi).isM1 = false := by
                by_contra h
                have := leftEndpoint_of_m1_eq_p1 hg hi (Bool.eq_true_of_not_eq_false h) hxL
                rw [hkLd] at this; cases this
              simp only [h1, ↓reduceIte]
              rw [show blocks.getD (i + 1) defaultBlockSpec = blocks[b]'hb_lt by rw [← h1]; exact hgetR, hgetL]
              cases hmR : (blocks[b]'hb_lt).isM1 with
              | true => simp [hmLf, hkLd]
              | false =>
                simp only [hmLf, Bool.not_false, and_self, ↓reduceIte]
                split_ifs <;> simp [hkLd]
            · simp only [h1, ↓reduceIte]
              split_ifs with h3
              · intro h; cases h.2
              · exact ⟨fun hq => hmax (by omega) hq, fun hq => by cases hq⟩
          have hgt := hcf hib hb_lt hxL hy_pN hnm
          exact ⟨hgt.2.2, hgt.2.1⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hmem
    exact (hsep_proc pNext hmem (poly_next_ne_self C iCur)).1 rfl
  · intro Fm hF q hq
    obtain ⟨ht_pos, hl1, hnt, hqL⟩ := hm1_q Fm hF
    obtain ⟨hb2, hbl2, hxL⟩ := hqL q hq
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
        have h1 := winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) (t := t - 1) (by omega)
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
    have hnm : NonModeledPair blocks i' b kL' .p1 := by
      unfold NonModeledPair
      have hne_adj : b ≠ i' + 1 := by omega
      simp only [hne_adj, ↓reduceIte]
      split_ifs with h3
      · intro h; cases h.2
      · exact ⟨fun hq => hmax' (by omega) hq, fun hq => by cases hq⟩
    have hgt := hcf hib' hb_lt hxL' hy_pN hnm
    exact ⟨hgt.2.2, hgt.2.1⟩
  · intro x hx hdx
    by_contra hne
    exact (hsep_proc x hx hne).2 hdx

/-- **Universal Next-Apex Freshness & 1-Hop Separation (`winInv_qNext_fresh`):**
Whenever `b = blockOf la t < blocks.length`, `(blocks[b]).t0 ∨ (blocks[b]).isAnc`, and `F ≠ .m1In`,
`qNext = qInt (v iCur) (v (next iCur))` is fresh from `juncProc F` and `Fm.qLeft`, and when
`tL_in = false`, every `x ∈ juncProc F` adjacent to `qNext` satisfies `x = v iCur ∨ Fm.qLeft = some x`! -/
theorem winInv_qNext_fresh {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t ≤ rule.nodes.length)
    (hb_lt : blockOf rule.la t < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length)
    (htr_b : ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'hb_lt).t0 = true ∨
             ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'hb_lt).isAnc = true)
    {F : JuncFrontier M} {tL_in : Bool}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in F)
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t) (juncProc F))
    (hstd_q : ∀ Fs, F = .std Fs → Fs.qCur = none →
      blockOf rule.la t = 0 ∨
      ∃ hbl : blockOf rule.la t - 1 < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length,
        ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t - 1]'hbl).isAnc = false ∧
        ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t - 1]'hbl).tL = false)
    (hstd_not_m1 : ∀ Fs, F = .std Fs → 0 < blockOf rule.la t →
      ∀ hbl : blockOf rule.la t - 1 < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length,
        ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t - 1]'hbl).isM1 = false)
    (hm1_q : ∀ Fm, F = .m1 Fm →
      0 < t ∧ intLen C (cycShift (numIntervals_pos C) r0 (t - 1)) = 1 ∧
      ¬ isTriEdge M.X C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t - 1))) ∧
      (∀ q, Fm.qLeft = some q →
        1 < blockOf rule.la t ∧
        ∃ hbl : blockOf rule.la t - 2 < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length,
          LeftEndpoint C (winBaseIdx C r0 rule.la)
            (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t - 2))
            (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t - 1))
            ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t - 2]'hbl) .q0 q) ∧
      (Fm.qLeft = none →
        blockOf rule.la t ≤ 1 ∨
        ∃ hbl : blockOf rule.la t - 2 < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length,
          ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t - 2]'hbl).isAnc = false ∧
          ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t - 2]'hbl).tL = false))
    (hnot_m1In : ∀ Fmi, F ≠ .m1In Fmi) :
    let iCur := deg3Idx C (cycShift (numIntervals_pos C) r0 t)
    let qNext := qInt (C.poly.v iCur) (C.poly.v (C.poly.next iCur))
    qNext ∉ juncProc F ∧
    (∀ Fm, F = .m1 Fm → ∀ q, Fm.qLeft = some q → q ≠ qNext) ∧
    (tL_in = false → ∀ x ∈ juncProc F, dist x qNext = 1 →
      x = C.poly.v iCur ∨ (∃ Fm, F = .m1 Fm ∧ Fm.qLeft = some x)) := by
  let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
  let i₀ := winBaseIdx C r0 rule.la
  let off := winOffExt C r0 rule.la rule.nodes.length
  let b := blockOf rule.la t
  let r := cycShift (numIntervals_pos C) r0 t
  let iCur := deg3Idx C r
  let qNext := qInt (C.poly.v iCur) (C.poly.v (C.poly.next iCur))
  have hb_lt' : b < blocks.length := hb_lt
  have htr_b' : (blocks[b]'hb_lt').t0 = true ∨ (blocks[b]'hb_lt').isAnc = true := htr_b
  have hsh_b : shiftVert C i₀ (off b) = iCur := shiftVert_winOffExt_blockOf C r0 ht
  have hsh_n : shiftVert C i₀ (off b + 1) = C.poly.next iCur := by rw [← shiftVert_next, hsh_b]
  have hpos_b : off b + 1 ≤ off (b + 1) := ruleWindowGeom_block_len_pos hg hb_lt
  have htri_out : isTriEdge M.X C iCur := by
    have := ruleWindowGeom_tri_of_t0 hg hb_lt htr_b; rwa [hsh_b] at this
  have hto := deg3_unitNbs_of_tri_out C iCur (deg3Idx_deg C r) htri_out
  have hy_qN : RightEndpoint C i₀ (off b) (off (b + 1)) (blocks[b]'hb_lt) .q0 qNext := by
    dsimp only [qNext]; rw [← hsh_n, ← hsh_b]; exact RightEndpoint.q0 hpos_b htr_b
  have hmRf : (blocks[b]'hb_lt).isM1 = false := by
    by_contra hm1
    have := rightEndpoint_of_m1_eq_p1 hg hb_lt (Bool.eq_true_of_not_eq_false hm1) hy_qN; cases this
  have hqL_ne_qNext : ∀ Fm, F = .m1 Fm → ∀ q, Fm.qLeft = some q → q ≠ qNext := by
    intro Fm hF q hq heq
    obtain ⟨ht_pos, hl1, hnt_prev, hqL, _⟩ := hm1_q Fm hF
    obtain ⟨hb2, hbl2, hxL⟩ := hqL q hq
    have hbm_eq : blockOf rule.la (t - 1) = b - 1 := by
      by_cases h1 : rule.la = 1 <;> simp [b, blockOf, h1]; omega
    have hsh_prev : shiftVert C i₀ (off (b - 1)) = deg3Idx C (cycShift (numIntervals_pos C) r0 (t - 1)) := by
      have := shiftVert_winOffExt_blockOf C r0 (la := rule.la) (k := rule.nodes.length) (t := t - 1) (by omega)
      rwa [hbm_eq] at this
    have hnext_prev : C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 (t - 1))) = iCur := by
      have h1 := intLen_eq_one_next_eq C (cycShift (numIntervals_pos C) r0 (t - 1)) hl1
      rwa [cycShift_add, show t - 1 + 1 = t by omega] at h1
    obtain ⟨hqe, _⟩ := leftEndpoint_q0_eq hxL
    have hpos2 : off (b - 2) + 1 ≤ off (b - 1) := by
      have := ruleWindowGeom_block_len_pos hg hbl2; rwa [show b - 2 + 1 = b - 1 by omega] at this
    have hprev_e : C.poly.prev (deg3Idx C (cycShift (numIntervals_pos C) r0 (t - 1))) =
        shiftVert C i₀ (off (b - 1) - 1) := by
      have h1 := shiftVert_next C i₀ (off (b - 1) - 1)
      rw [show off (b - 1) - 1 + 1 = off (b - 1) by omega, hsh_prev] at h1; rw [← h1, C.poly.prev_next]
    have hd1 : dist (C.poly.v (deg3Idx C (cycShift (numIntervals_pos C) r0 (t - 1)))) qNext = 1 := by
      rw [← heq, hqe, hsh_prev, ← hprev_e]
      have := (qInt_dists (C.edge_dist_one (C.poly.prev (deg3Idx C (cycShift (numIntervals_pos C) r0 (t - 1)))))).2
      rwa [C.poly.next_prev] at this
    have hd2 : dist (C.poly.v iCur) qNext = 1 := (qInt_dists (C.edge_dist_one iCur)).1
    exact hnt_prev ((isTriEdge_iff_exists_common_nb C _).mpr ⟨qNext, htri_out, hd1, by rwa [hnext_prev]⟩)
  have hnt_of_false : tL_in = false → 0 < b →
      ¬ isTriEdge M.X C (C.poly.prev iCur) ∧
      ∃ hbm : b - 1 < blocks.length, (blocks[b - 1]'hbm).isAnc = false ∧ (blocks[b - 1]'hbm).tL = false := by
    intro htLf hb_pos
    cases F with
    | m1In Fmi => exact absurd rfl (hnot_m1In Fmi)
    | m1 Fm =>
      obtain ⟨ht_pos, hl1, hnt_prev, _, _⟩ := hm1_q Fm rfl
      have hprev_eq : C.poly.prev iCur = deg3Idx C (cycShift (numIntervals_pos C) r0 (t - 1)) := by
        dsimp only [iCur, r]
        have h1 := intLen_eq_one_next_eq C (cycShift (numIntervals_pos C) r0 (t - 1)) hl1
        rw [cycShift_add, show t - 1 + 1 = t by omega] at h1; rw [← h1, C.poly.prev_next]
      have hbm_lt : b - 1 < blocks.length := by omega
      refine ⟨by rwa [hprev_eq], hbm_lt, ?_⟩
      have hbm_eq : blockOf rule.la (t - 1) = b - 1 := by
        by_cases h1 : rule.la = 1 <;> simp [b, blockOf, h1]; omega
      have hget_m := ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes (t := t - 1) (by omega)
      simp only [hbm_eq] at hget_m
      have hm_m := hg.hmatch (t - 1) (by omega)
      refine ⟨by rw [hget_m]; exact hm_m.1, ?_⟩
      by_contra htLT
      have htr_in := ruleWindowGeom_tri_of_tL hg hbm_lt (Or.inl (Bool.eq_true_of_not_eq_false htLT))
      dsimp only at htr_in
      rw [show b - 1 + 1 = b by omega, hsh_b, hprev_eq] at htr_in
      exact hnt_prev htr_in
    | std Fs =>
      obtain ⟨_, hq_is⟩ := hcov
      have hqn : Fs.qCur = none := Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp (hq_is.trans htLf))
      rcases hstd_q Fs rfl hqn with hb0 | ⟨hbl, hna, htLf'⟩
      · omega
      · refine ⟨?_, hbl, hna, htLf'⟩
        rcases ruleBlocks_index_cases nodeGeom rule.la rule.ra rule.nodes hbl with
          ⟨h1, hz⟩ | ⟨tm, htm, hbtm⟩ | ⟨_, heq⟩
        · rw [ruleBlocks_getElem_la1' nodeGeom rule.nodes h1 hz hbl] at hna; cases hna
        · have hget_m := ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes htm
          simp only [hbtm] at hget_m
          have hm_m := hg.hmatch tm htm
          have htm_eq : tm + 1 = t := by
            have hb_pos' : 0 < blockOf rule.la t := hb_pos
            by_cases h1 : rule.la = 1 <;> simp only [blockOf, h1, ↓reduceIte] at hbtm hb_pos' <;> omega
          have hm1_f : (nodeGeom (rule.nodes[tm]'htm)).isM1 = false := by
            have := hstd_not_m1 Fs rfl hb_pos hbl; rwa [hget_m] at this
          have hnt' := hm_m.2.2.2.2.2.2.2.2 (hget_m ▸ htLf') hm1_f
          rwa [cycNext_eq_cycShift_one, cycShift_add, htm_eq] at hnt'
        · have hb_pos' : 0 < blockOf rule.la t := hb_pos
          by_cases h1 : rule.la = 1 <;> simp only [blockOf, h1, ↓reduceIte] at heq hb_pos' <;> omega
  have hsep_false : tL_in = false → ∀ x ∈ juncProc F, x ≠ C.poly.v iCur →
      x ≠ qNext ∧ (dist x qNext = 1 → ∃ Fm, F = .m1 Fm ∧ Fm.qLeft = some x) := by
    intro htLf x hx hne
    rcases hown x hx with rfl | ⟨i0, hi0, hbl0, kL0, hx0⟩
    · exact absurd (by rw [hsh_b]) hne
    · have hb_pos : 0 < b := by omega
      obtain ⟨hnt_prev, hbm_lt, hna_prev, htLf_prev⟩ := hnt_of_false htLf hb_pos
      obtain ⟨i, hi, kL, _, hib, hxL, hmax⟩ := leftEndpoint_max_rep hg hi0 (by omega) hx0
      by_cases hadj : i + 1 = b ∧ kL = .p1
      · obtain ⟨hadj', rfl⟩ := hadj
        have hxe := leftEndpoint_p1_eq hxL
        have hpos_i : off i + 1 ≤ off b := by
          have := ruleWindowGeom_block_len_pos hg hi; rwa [hadj'] at this
        have hprev : shiftVert C i₀ (off (i + 1) - 1) = C.poly.prev iCur := by
          rw [hadj']
          have h1 := shiftVert_next C i₀ (off b - 1)
          rw [show off b - 1 + 1 = off b by omega, hsh_b] at h1; rw [← h1, C.poly.prev_next]
        rw [hprev] at hxe; rw [hxe]
        refine ⟨hto.1.symm, fun hd => False.elim (hnt_prev ?_)⟩
        refine (isTriEdge_iff_exists_common_nb C (C.poly.prev iCur)).mpr ⟨qNext, htri_out, hd, ?_⟩
        rw [C.poly.next_prev]; exact (qInt_dists (C.edge_dist_one iCur)).1
      · by_cases hm1_qL_case : b = i + 2 ∧ (blocks.getD (i + 1) defaultBlockSpec).isM1 = true ∧ kL = .q0
        · obtain ⟨hbi2, hm1_mid, rfl⟩ := hm1_qL_case
          cases F with
          | m1In Fmi => exact absurd rfl (hnot_m1In Fmi)
          | std Fs =>
            exfalso
            have hget_ip1 : blocks.getD (i + 1) defaultBlockSpec = blocks[b - 1]'hbm_lt := by
              rw [list_getD_eq_getElem' blocks (i + 1) defaultBlockSpec (by omega)]; congr 1; omega
            rw [hget_ip1, hstd_not_m1 Fs rfl hb_pos hbm_lt] at hm1_mid; cases hm1_mid
          | m1 Fm =>
            obtain ⟨_, _, _, hqL, hqLn⟩ := hm1_q Fm rfl
            have hi_eq : i = b - 2 := by omega
            have hxL' : LeftEndpoint C i₀ (off (b - 2)) (off (b - 1)) (blocks[b - 2]'(by omega)) .q0 x := by
              subst hi_eq; rwa [show b - 2 + 1 = b - 1 by omega] at hxL
            obtain ⟨hxe, htr2⟩ := leftEndpoint_q0_eq hxL'
            cases hq : Fm.qLeft with
            | none =>
              exfalso
              rcases hqLn hq with hle1 | ⟨_, hna2, htL2f⟩
              · omega
              · rcases htr2 with htL2 | hanc2
                · rw [htL2f] at htL2; cases htL2
                · rw [hna2] at hanc2; cases hanc2
            | some q =>
              obtain ⟨_, _, hqL_ep⟩ := hqL q hq
              obtain ⟨hqe, _⟩ := leftEndpoint_q0_eq hqL_ep
              have hqx : q = x := hqe.trans hxe.symm
              subst hqx
              exact ⟨hqL_ne_qNext Fm rfl q hq, fun _ => ⟨Fm, rfl, hq⟩⟩
        · have hnm : NonModeledPair blocks i b kL .q0 := by
            unfold NonModeledPair
            have hgetL : blocks.getD i defaultBlockSpec = blocks[i]'hi := list_getD_eq_getElem' ..
            have hgetR : blocks.getD b defaultBlockSpec = blocks[b]'hb_lt := list_getD_eq_getElem' ..
            have hrb_unsh : ((blocks[b]'hb_lt).isAnc = true ∧ (!(blocks[b]'hb_lt).t0) = true) ∨
                ((!(blocks[b]'hb_lt).isAnc) = true ∧ (blocks[b]'hb_lt).t0 = true ∧ (!(blocks[b - 1]'hbm_lt).tL) = true) := by
              cases hanc : (blocks[b]'hb_lt).isAnc with
              | false =>
                have ht0b : (blocks[b]'hb_lt).t0 = true := htr_b'.resolve_right (by rw [hanc]; decide)
                exact Or.inr ⟨rfl, ht0b, by simp [htLf_prev]⟩
              | true =>
                rcases ruleBlocks_index_cases nodeGeom rule.la rule.ra rule.nodes hb_lt with
                  ⟨_, hz⟩ | ⟨tb, htb, hbtb⟩ | ⟨hra1, heq⟩
                · omega
                · have hget_tb := ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes htb
                  simp only [hbtb] at hget_tb
                  rw [hget_tb, (hg.hmatch tb htb).1] at hanc; cases hanc
                · have hbeq := ruleBlocks_getElem_ra1' nodeGeom rule.nodes hra1 heq hb_lt
                  have hkp := hg.hnodes_pos
                  have hbm_eq : blockOf rule.la (rule.nodes.length - 1) = b - 1 := by
                    by_cases h1 : rule.la = 1 <;> simp [b, blockOf, h1] at heq ⊢ <;> omega
                  have hget_last := ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes
                    (t := rule.nodes.length - 1) (by omega)
                  simp only [hbm_eq] at hget_last
                  left; refine ⟨rfl, ?_⟩
                  rw [hbeq]; dsimp only [rightAncSpec]
                  rw [list_getD_eq_getElem' (rule.nodes.map nodeGeom) (rule.nodes.length - 1) defaultBlockSpec (by simp; omega)]
                  simp only [List.getElem_map]
                  change !(nodeGeom (rule.nodes[rule.nodes.length - 1]'(by omega))).tL = true
                  rw [← hget_last]; change !(blocks[b - 1]'hbm_lt).tL = true; rw [htLf_prev]; rfl
            by_cases h1 : b = i + 1
            · have hnq0 : kL ≠ .q0 := by
                rintro rfl
                have hieq : i = b - 1 := by omega
                have hxL' : LeftEndpoint C i₀ (off (b - 1)) (off b) (blocks[b - 1]'hbm_lt) .q0 x := by
                  subst hieq; rwa [show b - 1 + 1 = b by omega] at hxL
                exact winInv_not_qPrev_mem_proc hg ht hcov hstd_q
                  (fun Fm hF => let hm := hm1_q Fm hF; ⟨hm.1, hm.2.1, hm.2.2.1⟩) hnot_m1In hb_pos hbm_lt hx hxL'
              have hkLd : kL = .deep := by
                cases kL with | deep => rfl | p1 => exact absurd ⟨h1.symm, rfl⟩ hadj | q0 => exact absurd rfl hnq0
              have hmLf : (blocks[i]'hi).isM1 = false := by
                by_contra hm1
                have := leftEndpoint_of_m1_eq_p1 hg hi (Bool.eq_true_of_not_eq_false hm1) hxL; rw [hkLd] at this; cases this
              simp only [h1, ↓reduceIte]
              rw [show blocks.getD (i + 1) defaultBlockSpec = blocks[b]'hb_lt by rw [← h1]; exact hgetR, hgetL]
              simp only [hmLf, hmRf, Bool.not_false, and_self, ↓reduceIte]
              have hgi : blocks[i]'hi = blocks[b - 1]'hbm_lt := by congr 1; omega
              have hnot_tt : ¬(((blocks[i]'hi).isAnc = true ∧ (blocks[b]'hb_lt).t0 = true) ∨
                  ((blocks[b]'hb_lt).isAnc = true ∧ (blocks[i]'hi).tL = true) ∨
                  ((!(blocks[i]'hi).isAnc) = true ∧ (!(blocks[b]'hb_lt).isAnc) = true ∧
                   (blocks[i]'hi).tL = true ∧ (blocks[b]'hb_lt).t0 = true)) := by
                rw [hgi, hna_prev, htLf_prev]; simp
              simp only [hnot_tt, ↓reduceIte, hkLd]; decide
            · simp only [h1, ↓reduceIte]
              split_ifs with h3
              · rintro ⟨hkLq, _⟩; exact hm1_qL_case ⟨h3.1, h3.2, hkLq⟩
              · refine ⟨fun hq => hmax (by omega) hq, fun _ => ?_⟩
                have hget_bm : blocks.getD (b - 1) defaultBlockSpec = blocks[b - 1]'hbm_lt := list_getD_eq_getElem' ..
                rw [hgetR, hget_bm]; exact hrb_unsh
          have hgt := hcf hib hb_lt hxL hy_qN hnm
          exact ⟨hgt.2.2, fun hd => absurd hd hgt.2.1⟩
  refine ⟨?_, hqL_ne_qNext, ?_⟩
  · by_cases htL : tL_in = true
    · cases F with
      | m1In Fmi => exact absurd rfl (hnot_m1In Fmi)
      | m1 Fm => simp [JuncCov] at hcov; rw [htL] at hcov; cases hcov.2
      | std Fs =>
        obtain ⟨hFcov, hq_is⟩ := hcov
        obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (hq_is.trans htL)
        obtain ⟨htri_in, hqe⟩ := hFcov.hq_tri q hq
        have hsh_ap := (tri_deg3_shared_apex M.hX C iCur (deg3Idx_deg C r) htri_in htri_out).1
        change qNext ∉ juncProc (.std Fs)
        rw [show qNext = q from hsh_ap.symm.trans hqe.symm]
        exact (Fs.hq_sub q hq).2.1
    · intro hmem
      exact (hsep_false (Bool.eq_false_iff.mpr htL) qNext hmem hto.2.1).1 rfl
  · intro htLf x hx hdx
    by_cases hcur : x = C.poly.v iCur
    · exact Or.inl hcur
    · exact Or.inr ((hsep_false htLf x hx hcur).2 hdx)

/-- **Universal `M1OutFrontier` `wB` Freshness (`winInv_m1_wB_fresh`):**
Works at EVERY `t ≤ rule.nodes.length` (INCLUDING `t = k, ra = 0` where `b = blocks.length`!):
every neighbor `w ∈ unitNbs M.X Fm.pCur` with `w ≠ pPrev` satisfies `w ∉ Fm.proc` and
`∀ x ∈ Fm.proc, dist x w = 1 → x = Fm.pCur ∨ Fm.qLeft = some x ∨ w ∈ Fm.preSet`! -/
theorem winInv_m1_wB_fresh {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t ≤ rule.nodes.length)
    {Fm : M1OutFrontier M}
    (hcov : M1OutCov C Fm (deg3Idx C (cycShift (numIntervals_pos C) r0 t)))
    (hinv : WinInv C nodeGeom r0 rule t (.m1 Fm)) :
    let iCur := deg3Idx C (cycShift (numIntervals_pos C) r0 t)
    ∀ w ∈ unitNbs M.X Fm.pCur,
      w ≠ C.poly.v (C.poly.prev iCur) →
      w ∉ Fm.proc ∧
      (∀ x ∈ Fm.proc, dist x w = 1 → x = Fm.pCur ∨ Fm.qLeft = some x ∨ w ∈ Fm.preSet) := by
  let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
  let i₀ := winBaseIdx C r0 rule.la
  let off := winOffExt C r0 rule.la rule.nodes.length
  let b := blockOf rule.la t
  let r := cycShift (numIntervals_pos C) r0 t
  let iCur := deg3Idx C r
  obtain ⟨ht_pos, hl1, hnt_prev, _, _, _, hpre_inv⟩ := hinv.hm1 Fm rfl
  have hsh_b : shiftVert C i₀ (off b) = iCur := shiftVert_winOffExt_blockOf C r0 ht
  have hb_pos : 0 < b := by by_cases h1 : rule.la = 1 <;> simp [b, blockOf, h1]; omega
  have hbm_lt : b - 1 < blocks.length := by
    rw [ruleBlocks_length]; by_cases h1 : rule.la = 1 <;> simp [b, blockOf, h1] <;> omega
  have hbm_eq : blockOf rule.la (t - 1) = b - 1 := by
    by_cases h1 : rule.la = 1 <;> simp [b, blockOf, h1]; omega
  have hsh_bm : shiftVert C i₀ (off (b - 1)) = deg3Idx C (cycShift (numIntervals_pos C) r0 (t - 1)) := by
    have := shiftVert_winOffExt_blockOf C r0 (la := rule.la) (k := rule.nodes.length) (t := t - 1) (by omega)
    rwa [hbm_eq] at this
  have hstep_bm : off b = off (b - 1) + 1 := by
    have := winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) (t := t - 1) (by omega)
    rwa [hbm_eq, show b - 1 + 1 = b by omega, hl1] at this
  have hprev_eq : C.poly.prev iCur = deg3Idx C (cycShift (numIntervals_pos C) r0 (t - 1)) := by
    dsimp only [iCur, r]
    have h1 := intLen_eq_one_next_eq C (cycShift (numIntervals_pos C) r0 (t - 1)) hl1
    rw [cycShift_add, show t - 1 + 1 = t by omega] at h1; rw [← h1, C.poly.prev_next]
  have hnext_prev : C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 (t - 1))) = iCur := by
    rw [← hprev_eq, C.poly.next_prev]
  have hy_pB : RightEndpoint C i₀ (off (b - 1)) (off (b - 1 + 1)) (blocks[b - 1]'hbm_lt) .p1 Fm.pCur := by
    rw [hcov.hpCur, show b - 1 + 1 = b by omega]
    change RightEndpoint C i₀ (off (b - 1)) (off b) (blocks[b - 1]'hbm_lt) .p1 (C.poly.v iCur)
    rw [← hsh_b, hstep_bm]
    exact RightEndpoint.p1 (by omega)
  dsimp only
  intro w hw hw_ne_pP
  refine ⟨?_, fun x hx hdx => ?_⟩
  · intro hw_proc
    have hdw : dist Fm.pCur w = 1 := (Finset.mem_filter.mp hw).2
    have hw_ne_pB : w ≠ Fm.pCur := fun h => by rw [h, dist_self] at hdw; norm_num at hdw
    rcases hinv.hown w hw_proc with hcur | ⟨i0, hi0, _, kL0, hx0⟩
    · exact hw_ne_pB (by rw [hcov.hpCur]; exact hcur.trans (congrArg C.poly.v hsh_b))
    · by_cases hi0_eq : i0 = b - 1
      · subst hi0_eq
        have hx0' : LeftEndpoint C i₀ (off (b - 1)) (off b) (blocks[b - 1]'hbm_lt) kL0 w := by
          rwa [show b - 1 + 1 = b by omega] at hx0
        cases hk0 : kL0 with
        | p1 =>
          rw [hk0] at hx0'
          have hwe := leftEndpoint_p1_eq hx0'
          rw [show off b - 1 = off (b - 1) by omega, hsh_bm, ← hprev_eq] at hwe
          exact hw_ne_pP hwe
        | q0 =>
          rw [hk0] at hx0'
          obtain ⟨_, htr⟩ := leftEndpoint_q0_eq hx0'
          have htr_in := ruleWindowGeom_tri_of_tL hg hbm_lt htr
          dsimp only at htr_in
          rw [show b - 1 + 1 = b by omega, hsh_b, hprev_eq] at htr_in
          exact hnt_prev htr_in
        | deep =>
          rw [hk0] at hx0'
          cases hx0' with
          | pDeep _ h1 h2 _ _ => omega
          | qDeep _ h1 h2 _ _ _ => omega
          | tApex _ _ h1 h2 _ _ _ _ _ => omega
          | intNbTri _ _ _ _ h1 h2 _ _ _ _ _ _ _ _ _ => omega
          | intNbMidNt _ _ _ _ _ h1 h2 _ _ _ _ _ _ _ _ _ _ _ _ => omega
      · have hi0_lt : i0 < b - 1 := by omega
        obtain ⟨i, hi, kL, _, hibm, hxL, hmax⟩ := leftEndpoint_max_rep hg hi0_lt (le_of_lt hbm_lt) hx0
        by_cases hadj : i + 1 = b - 1 ∧ kL = .p1
        · obtain ⟨hadj', rfl⟩ := hadj
          have hwe := leftEndpoint_p1_eq hxL
          have hpos_i : off i + 1 ≤ off (b - 1) := by
            have := ruleWindowGeom_block_len_pos hg hi; rwa [hadj'] at this
          have hprev2 : shiftVert C i₀ (off (i + 1) - 1) = C.poly.prev (deg3Idx C (cycShift (numIntervals_pos C) r0 (t - 1))) := by
            rw [hadj']
            have h1 := shiftVert_next C i₀ (off (b - 1) - 1)
            rw [show off (b - 1) - 1 + 1 = off (b - 1) by omega, hsh_bm] at h1; rw [← h1, C.poly.prev_next]
          rw [hprev2] at hwe; rw [hwe, hcov.hpCur] at hdw
          change dist (C.poly.v iCur) _ = 1 at hdw
          rw [← hnext_prev] at hdw
          exact dist_prev_next_ne_one C _ (by rwa [dist_comm])
        · by_cases hadj_q0 : i + 1 = b - 1 ∧ kL = .q0
          · obtain ⟨hadj', rfl⟩ := hadj_q0
            obtain ⟨hwe, _⟩ := leftEndpoint_q0_eq hxL
            have hpos_i : off i + 1 ≤ off (b - 1) := by
              have := ruleWindowGeom_block_len_pos hg hi; rwa [hadj'] at this
            have hprev2 : shiftVert C i₀ (off (b - 1) - 1) = C.poly.prev (deg3Idx C (cycShift (numIntervals_pos C) r0 (t - 1))) := by
              have h1 := shiftVert_next C i₀ (off (b - 1) - 1)
              rw [show off (b - 1) - 1 + 1 = off (b - 1) by omega, hsh_bm] at h1; rw [← h1, C.poly.prev_next]
            rw [hadj', hprev2, hsh_bm] at hwe
            have hd1 : dist (C.poly.v (deg3Idx C (cycShift (numIntervals_pos C) r0 (t - 1)))) w = 1 := by
              rw [hwe]
              have := (qInt_dists (C.edge_dist_one (C.poly.prev (deg3Idx C (cycShift (numIntervals_pos C) r0 (t - 1)))))).2
              rwa [C.poly.next_prev] at this
            exact hnt_prev ((isTriEdge_iff_exists_common_nb C _).mpr
              ⟨w, (Finset.mem_filter.mp hw).1, hd1, by rw [hnext_prev, ← hcov.hpCur]; exact hdw⟩)
          · have hnm : NonModeledPair blocks i (b - 1) kL .p1 := by
              unfold NonModeledPair
              have hgetL : blocks.getD i defaultBlockSpec = blocks[i]'hi := list_getD_eq_getElem' ..
              have hgetR : blocks.getD (b - 1) defaultBlockSpec = blocks[b - 1]'hbm_lt := list_getD_eq_getElem' ..
              by_cases h1 : b - 1 = i + 1
              · have hkLd : kL = .deep := by
                  cases kL with
                  | deep => rfl
                  | p1 => exact absurd ⟨h1.symm, rfl⟩ hadj
                  | q0 => exact absurd ⟨h1.symm, rfl⟩ hadj_q0
                have hmLf : (blocks[i]'hi).isM1 = false := by
                  by_contra hm1
                  have := leftEndpoint_of_m1_eq_p1 hg hi (Bool.eq_true_of_not_eq_false hm1) hxL; rw [hkLd] at this; cases this
                simp only [h1, ↓reduceIte]
                rw [show blocks.getD (i + 1) defaultBlockSpec = blocks[b - 1]'hbm_lt by rw [← h1]; exact hgetR, hgetL]
                cases hmR : (blocks[b - 1]'hbm_lt).isM1 with
                | true => simp [hmLf, hkLd]
                | false =>
                  simp only [hmLf, Bool.not_false, and_self, ↓reduceIte]
                  split_ifs <;> simp [hkLd]
              · simp only [h1, ↓reduceIte]
                split_ifs with h3
                · intro h; cases h.2
                · exact ⟨fun hq => hmax (by omega) hq, fun hq => by cases hq⟩
            have hgt := (hcf hibm hbm_lt hxL hy_pB hnm).1
            rw [dist_comm] at hgt; linarith
  · by_cases hxp : x = Fm.pCur
    · exact Or.inl hxp
    · exact Or.inr (Or.inr (hpre_inv w hw hw_ne_pP x hx hxp hdx))

/-- **Universal `preSwap` Future-Adjacency Lemma (`winInv_proc_no_future_adj`):**
Does NOT assume `hch_disj`! Proves BEFORE calling `*_erase_futureSel` that NO `x ∈ juncProc F \ {pCur}`
can be adjacent to ANY `v ∈ futureSelSet ... (blockOf la t)` unless `v` is ALREADY covered by `Fs.deferred`
(for `.std Fs`) or `unitNbs M.X Fm.pCur` (for `.m1 Fm`)! -/
theorem winInv_proc_no_future_adj {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t ≤ rule.nodes.length)
    {F : JuncFrontier M} {tL_in : Bool}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in F)
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t) (juncProc F))
    (hstd_q : ∀ Fs, F = .std Fs → Fs.qCur = none →
      blockOf rule.la t = 0 ∨
      ∃ hbl : blockOf rule.la t - 1 < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length,
        ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t - 1]'hbl).isAnc = false ∧
        ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t - 1]'hbl).tL = false)
    (hstd_not_m1 : ∀ Fs, F = .std Fs → 0 < blockOf rule.la t →
      ∀ hbl : blockOf rule.la t - 1 < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length,
        ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t - 1]'hbl).isM1 = false)
    (hm1_q : ∀ Fm, F = .m1 Fm →
      0 < t ∧ intLen C (cycShift (numIntervals_pos C) r0 (t - 1)) = 1 ∧
      ¬ isTriEdge M.X C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t - 1))) ∧
      (∀ q, Fm.qLeft = some q →
        1 < blockOf rule.la t ∧
        ∃ hbl : blockOf rule.la t - 2 < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length,
          LeftEndpoint C (winBaseIdx C r0 rule.la)
            (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t - 2))
            (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t - 1))
            ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t - 2]'hbl) .q0 q) ∧
      (Fm.qLeft = none →
        blockOf rule.la t ≤ 1 ∨
        ∃ hbl : blockOf rule.la t - 2 < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length,
          ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t - 2]'hbl).isAnc = false ∧
          ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t - 2]'hbl).tL = false))
    (hnot_m1In : ∀ Fmi, F ≠ .m1In Fmi)
    {v : Plane}
    (hv : v ∈ futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t))
    {x : Plane} (hx : x ∈ juncProc F)
    (hx_ne : x ≠ C.poly.v (deg3Idx C (cycShift (numIntervals_pos C) r0 t)))
    (hdx : dist x v = 1) :
    match F with
    | .std Fs => v ∈ Fs.deferred
    | .m1 Fm => v ∈ unitNbs M.X Fm.pCur
    | .m1In _ => False := by
  let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
  let i₀ := winBaseIdx C r0 rule.la
  let off := winOffExt C r0 rule.la rule.nodes.length
  let b := blockOf rule.la t
  let r := cycShift (numIntervals_pos C) r0 t
  let iCur := deg3Idx C r
  have hsh_b : shiftVert C i₀ (off b) = iCur := shiftVert_winOffExt_blockOf C r0 ht
  rw [mem_futureSelSet_iff] at hv
  obtain ⟨hvX, j0, hj0, kR0, hbj0, hy0⟩ := hv
  obtain ⟨j, hj, kR, hbj, _, hy, hmin⟩ := rightEndpoint_min_rep hg hbj0 hj0 hy0
  by_cases hjb : j = b
  · subst hjb
    cases hkR : kR with
    | p1 =>
      rw [hkR] at hy
      have hve := rightEndpoint_p1_eq hy
      have hsh_n : shiftVert C i₀ (off b + 1) = C.poly.next iCur := by rw [← shiftVert_next, hsh_b]
      rw [hsh_n] at hve; rw [hve] at hdx
      have hEq := (winInv_pNext_fresh hg hcf ht hj hcov hown hstd_q
        (fun Fm hF => let hm := hm1_q Fm hF; ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1⟩)
        (fun Fmi hF => absurd hF (hnot_m1In Fmi))).2.2 x hx hdx
      exact absurd hEq hx_ne
    | q0 =>
      rw [hkR] at hy
      obtain ⟨hve, htr⟩ := rightEndpoint_q0_eq hy
      have hsh_n : shiftVert C i₀ (off b + 1) = C.poly.next iCur := by rw [← shiftVert_next, hsh_b]
      rw [hsh_b, hsh_n] at hve
      have htri_out : isTriEdge M.X C iCur := by
        have := ruleWindowGeom_tri_of_t0 hg hj htr; rwa [hsh_b] at this
      cases F with
      | m1In Fmi => exact absurd rfl (hnot_m1In Fmi)
      | m1 Fm =>
        dsimp only
        rw [hve, hcov.1.hpCur]
        exact Finset.mem_filter.mpr ⟨htri_out, (qInt_dists (C.edge_dist_one iCur)).1⟩
      | std Fs =>
        dsimp only
        by_cases htL : tL_in = true
        · obtain ⟨hFcov, hq_is⟩ := hcov
          obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (hq_is.trans htL)
          obtain ⟨htri_in, hqe⟩ := hFcov.hq_tri q hq
          have hsh_ap := (tri_deg3_shared_apex M.hX C iCur (deg3Idx_deg C r) htri_in htri_out).1
          rw [hve, show qInt (C.poly.v iCur) (C.poly.v (C.poly.next iCur)) = q from hsh_ap.symm.trans hqe.symm]
          unfold Frontier.deferred; cases Fs.sCur <;> simp [hq]
        · have htLf : tL_in = false := Bool.eq_false_iff.mpr htL
          rw [hve] at hdx
          rcases (winInv_qNext_fresh hg hcf ht hj htr hcov hown hstd_q hstd_not_m1 hm1_q hnot_m1In).2.2 htLf x hx hdx with hEq | ⟨_, hEq, _⟩
          · exact absurd hEq hx_ne
          · cases hEq
    | deep =>
      rw [hkR] at hy
      rcases hown x hx with hcur | ⟨i0, hi0, _, kL0, hx0⟩
      · exact absurd (by rw [hcur, hsh_b]) hx_ne
      · obtain ⟨i, hi, kL, _, hib, hxL, hmax⟩ := leftEndpoint_max_rep hg hi0 (by omega) hx0
        have hmRf : (blocks[b]'hj).isM1 = false := (RightEndpoint.not_anc_m1_of_deep hy).2
        have hnm : NonModeledPair blocks i b kL .deep := by
          apply nonModeledPair_deep_right hib hj hmRf
          · intro hadj; dsimp only; intro _ hkq
            subst hkq
            have hieq : i = b - 1 := by omega
            have hxL' : LeftEndpoint C i₀ (off (b - 1)) (off b) (blocks[b - 1]'(hieq ▸ hi)) .q0 x := by
              subst hieq; rwa [show b - 1 + 1 = b by omega] at hxL
            exact winInv_not_qPrev_mem_proc hg ht hcov hstd_q
              (fun Fm hF => let hm := hm1_q Fm hF; ⟨hm.1, hm.2.1, hm.2.2.1⟩) hnot_m1In (by omega) (hieq ▸ hi) hx hxL'
          · exact fun hge hq => hmax (by omega) hq
          · exact fun hadj hm1i => leftEndpoint_of_m1_eq_p1 hg hi hm1i hxL
        have hgt := (hcf hib hj hxL hy hnm).1; linarith
  · -- `b < j`:
    rcases hown x hx with hcur | ⟨i0, hi0, _, kL0, hx0⟩
    · exact absurd (by rw [hcur, hsh_b]) hx_ne
    · obtain ⟨i, hi, kL, _, hib, hxL, hmax⟩ := leftEndpoint_max_rep hg hi0 (by omega) hx0
      have hij : i < j := by omega
      have hne_adj : j ≠ i + 1 := by omega
      have hnm : NonModeledPair blocks i j kL kR := by
        unfold NonModeledPair
        simp only [hne_adj, ↓reduceIte]
        split_ifs with h3
        · rintro ⟨hkLq, _⟩
          subst hkLq
          have hieq : i = b - 1 := by omega
          have hxL' : LeftEndpoint C i₀ (off (b - 1)) (off b) (blocks[b - 1]'(hieq ▸ hi)) .q0 x := by
            subst hieq; rwa [show b - 1 + 1 = b by omega] at hxL
          exact winInv_not_qPrev_mem_proc hg ht hcov hstd_q
            (fun Fm hF => let hm := hm1_q Fm hF; ⟨hm.1, hm.2.1, hm.2.2.1⟩) hnot_m1In (by omega) (hieq ▸ hi) hx hxL'
        · exact ⟨fun hq => by
            by_cases hib1 : i + 1 = b
            · exfalso
              subst hq
              have hieq : i = b - 1 := by omega
              have hxL' : LeftEndpoint C i₀ (off (b - 1)) (off b) (blocks[b - 1]'(hieq ▸ hi)) .q0 x := by
                subst hieq; rwa [show b - 1 + 1 = b by omega] at hxL
              exact winInv_not_qPrev_mem_proc hg ht hcov hstd_q
                (fun Fm hF => let hm := hm1_q Fm hF; ⟨hm.1, hm.2.1, hm.2.2.1⟩) hnot_m1In (by omega) (hieq ▸ hi) hx hxL'
            · exact hmax (by omega) hq,
            fun hq => hmin (by omega) hq⟩
      have hgt := (hcf hij hj hxL hy hnm).1; linarith

/-! ## Section 2: `WinInv`-Preserving Initialization (`winInv_init`) & Closure (`winInv_close`) -/

/-- **Window Initialization Theorem (`winInv_init`):**
For ANY rule `rule : RuleSpec` with `RuleWindowGeom`, `WindowChordFree`, `rule.la ∈ {0, 1}`, and
(when `rule.la = 1`) `(unitNbs M.X pPrev).card ≤ 4`, initializes `F0 : JuncFrontier M` satisfying
`JuncCov`, `SoundJuncPool`, and `WinInv ... 0 F0` matching `OuterWindowRefute.ruleDirectWitness_refutes`! -/
theorem winInv_init {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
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
      WinInv C nodeGeom r0 rule 0 F0 := by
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
      by rw [hinit_eq]; exact hP', ?_⟩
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
      by rw [hinit_eq]; exact hP0, ?_⟩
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

/-- **Window Right-Anchor Contradiction Closure (`winInv_close`):**
Closes `WinInv ... rule.nodes.length Fk` for BOTH `rule.ra = 0` (`none`) AND `rule.ra = 1` (`tri4`),
matching `OuterWindowRefute.ruleDirectWitness_refutes`'s `hclose` verbatim! -/
theorem winInv_close {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    (hra_deg : rule.ra = 1 →
      (unitNbs M.X (C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 rule.nodes.length))))).card ≤ 4)
    {Fk : JuncFrontier M} {P_end : JuncPool} {tL_end : Bool}
    (hclose : closeJuncPoolNonNeg P_end tL_end rule.ra = true)
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 rule.nodes.length)) tL_end Fk)
    (hP : SoundJuncPool Fk P_end)
    (hinv : WinInv C nodeGeom r0 rule rule.nodes.length Fk) :
    False := by
  let k := rule.nodes.length
  let rEnd := cycShift (numIntervals_pos C) r0 k
  let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
  let i₀ := winBaseIdx C r0 rule.la
  let off := winOffExt C r0 rule.la k
  have hnot_m1In : ∀ Fmi, Fk ≠ .m1In Fmi := fun Fmi hEq => by
    obtain ⟨⟨hlt, _⟩, _, _, _⟩ := hinv.hm1In Fmi hEq; omega
  have hra := hg.hra_le
  by_cases h1 : rule.ra = 1
  · rw [h1] at hclose
    have hb_lt : blockOf rule.la k < blocks.length := by
      dsimp only [blocks]; rw [ruleBlocks_length]
      by_cases hla1 : rule.la = 1 <;> simp [blockOf, hla1, h1, k]
    have hanc_r : (blocks[blockOf rule.la k]'hb_lt).isAnc = true := by
      rw [ruleBlocks_getElem_ra1' nodeGeom rule.nodes h1 rfl hb_lt]; rfl
    have hsh_b : shiftVert C i₀ (off (blockOf rule.la k)) = deg3Idx C rEnd :=
      shiftVert_winOffExt_blockOf C r0 le_rfl
    have hsh_n : shiftVert C i₀ (off (blockOf rule.la k) + 1) = C.poly.next (deg3Idx C rEnd) := by
      rw [← shiftVert_next, hsh_b]
    have hpos_b : off (blockOf rule.la k) + 1 ≤ off (blockOf rule.la k + 1) :=
      ruleWindowGeom_block_len_pos hg hb_lt
    have hpN_fut : C.poly.v (C.poly.next (deg3Idx C rEnd)) ∈ futureSelSet C i₀ off blocks (blockOf rule.la k) :=
      (mem_futureSelSet_iff ..).mpr ⟨C.mem_X _, blockOf rule.la k, hb_lt, .p1, le_rfl,
        by rw [← hsh_n]; exact RightEndpoint.p1 hpos_b⟩
    have hqN_fut : qInt (C.poly.v (deg3Idx C rEnd)) (C.poly.v (C.poly.next (deg3Idx C rEnd))) ∈
        futureSelSet C i₀ off blocks (blockOf rule.la k) :=
      (mem_futureSelSet_iff ..).mpr ⟨hg.hra_tri h1, blockOf rule.la k, hb_lt, .q0, le_rfl,
        by rw [← hsh_n, ← hsh_b]; exact RightEndpoint.q0 hpos_b (Or.inr hanc_r)⟩
    have hpN_fr := winInv_pNext_fresh hg hcf le_rfl hb_lt hcov hinv.hown
      (fun Fs hF => (hinv.hstd Fs hF).2.1)
      (fun Fm hF => let hm := hinv.hm1 Fm hF; ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.2.1⟩)
      (fun Fmi hF => absurd hF (hnot_m1In Fmi))
    have hqN_fr := winInv_qNext_fresh hg hcf le_rfl hb_lt (Or.inr hanc_r) hcov hinv.hown
      (fun Fs hF => (hinv.hstd Fs hF).2.1)
      (fun Fs hF => (hinv.hstd Fs hF).2.2.2.2.2)
      (fun Fm hF => let hm := hinv.hm1 Fm hF; ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1⟩)
      hnot_m1In
    refine outer_closeJunc_tri4_no2hop C rEnd hcov hP (hg.hra_tri h1) (hra_deg h1) ?_ ?_ hnot_m1In hclose
    · intro Fs hEq; subst hEq
      have hch_d := hinv.hch_disj hnot_m1In
      have hs_d := (hinv.hstd Fs rfl).2.2.1
      have hpCur_eq : Fs.pCur = C.poly.v (deg3Idx C rEnd) := hcov.1.hpCur
      refine ⟨hpN_fr.1, Finset.disjoint_right.mp hch_d hpN_fut,
        fun u hu heq => hs_d u hu (heq ▸ hpN_fut),
        fun x hx hd => by rw [hpCur_eq]; exact hpN_fr.2.2 x hx hd,
        hqN_fr.1,
        fun htLf => ⟨Finset.disjoint_right.mp hch_d hqN_fut,
          fun u hu heq => hs_d u hu (heq ▸ hqN_fut),
          fun x hx hd => by
            rcases hqN_fr.2.2 htLf x hx hd with hcur | ⟨_, hEq, _⟩
            · rw [hpCur_eq]; exact hcur
            · cases hEq⟩⟩
    · intro Fm hEq; subst hEq
      obtain ⟨ht_pos, hl1, _, _, _, _, _⟩ := hinv.hm1 Fm rfl
      have hrP_eq : cycPrev (numIntervals_pos C) rEnd = cycShift (numIntervals_pos C) r0 (k - 1) := by
        dsimp only [rEnd]
        conv_lhs => rw [show k = (k - 1) + 1 by omega]
        rw [← cycShift_add, ← cycNext_eq_cycShift_one, cycPrev_cycNext]
      have hpCur_eq : Fm.pCur = C.poly.v (deg3Idx C rEnd) := hcov.1.hpCur
      have htLf : tL_end = false := hcov.2
      refine ⟨by rwa [hrP_eq], hpN_fr.1,
        fun x hx hd => by rw [hpCur_eq]; exact hpN_fr.2.2 x hx hd,
        hqN_fr.1,
        fun x hx hd => by
          rcases hqN_fr.2.2 htLf x hx hd with hcur | ⟨Fm', hEq, hqL⟩
          · exact Or.inl (by rw [hpCur_eq]; exact hcur)
          · cases hEq; exact Or.inr hqL⟩
  · have hra0 : rule.ra = 0 := by omega
    rw [hra0] at hclose
    refine outer_closeJunc_none C rEnd hcov hP ?_ hnot_m1In hclose
    intro Fm hEq; subst hEq
    obtain ⟨ht_pos, hl1, _, _, _, _, hpre_inv⟩ := hinv.hm1 Fm rfl
    have hrP_eq : cycPrev (numIntervals_pos C) rEnd = cycShift (numIntervals_pos C) r0 (k - 1) := by
      dsimp only [rEnd]
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      rw [← cycShift_add, ← cycNext_eq_cycShift_one, cycPrev_cycNext]
    have hprev_eq : C.poly.prev (deg3Idx C rEnd) = deg3Idx C (cycPrev (numIntervals_pos C) rEnd) := by
      have h1 := intLen_eq_one_next_eq C (cycPrev (numIntervals_pos C) rEnd) (by rwa [hrP_eq])
      rw [← cycNext_eq_cycShift_one, cycNext_cycPrev] at h1; rw [← h1, C.poly.prev_next]
    have hwB := winInv_m1_wB_fresh hg hcf le_rfl hcov.1 hinv
    refine ⟨by rwa [hrP_eq], ?_, ?_⟩
    · intro wB hwB_nb hwB_ne_pP _
      exact hwB wB hwB_nb (by rwa [hprev_eq])
    · intro x hx hdx
      by_cases hxp : x = Fm.pCur
      · exact Or.inl hxp
      · right
        have hpN_nb : C.poly.v (C.poly.next (deg3Idx C rEnd)) ∈ unitNbs M.X Fm.pCur := by
          rw [hcov.1.hpCur]; exact Finset.mem_filter.mpr ⟨C.mem_X _, C.edge_dist_one _⟩
        have hpN_ne_pP : C.poly.v (C.poly.next (deg3Idx C rEnd)) ≠ C.poly.v (C.poly.prev (deg3Idx C rEnd)) :=
          fun h => (C.poly.prev_ne_next _) (C.poly.v_inj h).symm
        exact hpre_inv _ hpN_nb hpN_ne_pP x hx hxp hdx

end Erdos1066.Lower19_72.OuterWindowSteps
