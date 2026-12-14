module

public import Erdos1066.Lower19_72_OuterRuleSound_M5iExec
import all Erdos1066.Lower19_72_OuterV10SubExec2
import all Erdos1066.Lower19_72_OuterV10CornerCompose
import all Erdos1066.Lower19_72_OuterMidCorner
import all Erdos1066.Lower19_72_OuterRuleSound_SharedM1

@[expose] public section

set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

/-!
# Step 5 (helper): V2 left-phase executors for the `mnti` corner family

`WinInvV2` / `WinInv3V2` versions of the frozen `mnti` left-phase runners:

* `open6Compl_of_m1_L0_v2`, `mnti_L0_m1_open_v2`: `L4 = 0` entry from an `M1` output frontier;
* `mnti_left_open_std_v2`, `mnti_left_open_m1_v2`: `1 ≤ L4` left sub-strip run into
  `MntiOpenInv` + `SoundPool6` + `OwnedBefore`;
* `mnti_sel_mem_U0`: selected `M1` corner slots lie in the first left column.
-/

namespace Erdos1066.Lower19_72.OuterRuleSound

section MidCornerV2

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
open Erdos1066.Lower19_72.OuterMidCorner

/-- `WinInvV2` version of `open6Compl_of_m1_L0`. -/
theorem open6Compl_of_m1_L0_v2 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = true)
    {Fm : M1OutFrontier M} {P : List DP14}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P)
    (hinv : WinInvV2 C nodeGeom r0 rule t (.m1 Fm))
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
  have hch_d : Disjoint Fm.charged (futureSelSet C i₀ off blocks b) := hinv.hch_disj hnot_m1In
  have hpN_fr := winInv_pNext_fresh hg hcf (by omega) hb_lt hcov hinv.hown
    (fun Fs hF => (hinv.hstd Fs hF).2.1)
    (fun Fm' hF => let hm := hinv.hm1 Fm' hF; ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.2.1⟩)
    (fun Fmi hF => absurd hF (hnot_m1In Fmi))
  have hqN_fr := winInv_qNext_fresh hg hcf (by omega) hb_lt (Or.inl (by rw [hget_b]; exact ht0)) hcov
    hinv.hown
    (fun Fs hF => (hinv.hstd Fs hF).2.1)
    (fun Fs hF => (hinv.hstd Fs hF).2.2.2.2.2)
    (fun Fm' hF => let hm := hinv.hm1 Fm' hF;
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
    rw [h1p]; exact hinv.hown
  · exact SoundPool6.paretoMap_from14
      (fun d hd => SoundDP6.m1OutToOpen6L0 qB htri hqB_not_proc hqB_not_ch hqB_ne_qL hqB_only hd) hP1

end MidCornerV2

section CornerComposeV2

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
open Erdos1066.Lower19_72.OuterV10Corners
open Erdos1066.Lower19_72.OuterV10CornerCompose

/-- `WinInvV2` version of `mnti_L0_m1_open`. -/
theorem mnti_L0_m1_open_v2 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {wA wB : Plane} (d : MntiCornerData C (cycShift (numIntervals_pos C) r0 t) 0 wA wB)
    {Fm : M1OutFrontier M} {P : List DP14}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hinv : WinInvV2 C nodeGeom r0 rule t (.m1 Fm)) (hP : SoundPoolM1Out Fm P) :
    ∃ G : Open6Frontier M true, G.proc = Fm.proc ∧ G.sM = none ∧
      MntiOpenInv C (cycShift (numIntervals_pos C) r0 t) 0 wA wB (cleanWx C nodeGeom r0 rule t) G ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) G.proc ∧
      SoundPool6 G (poolM1OutToOpen6L0 P) := by
  classical
  obtain ⟨hcovL, hinvL⟩ := m1GeomLift_winInv3 hg hcf ht.le hcov hinv
  have hnotL : ∀ Fmi, (JuncFrontier.m1 (m1GeomLift Fm) : JuncFrontier M) ≠ .m1In Fmi :=
    fun _ h => nomatch h
  let r := cycShift (numIntervals_pos C) r0 t
  let W0 := insert wA (insert wB (cleanWx C nodeGeom r0 rule t ∪ runFutureSet C r (intLen C r) 0))
  let W := insert (ivQ C r 0) W0
  have hD := d.hlen
  have hDr : 3 ≤ intLen C r := d.hlen
  have hb := blockOf_lt_length nodeGeom (rule := rule) ht
  have hR := mnti_corner_right_endpoints hg ht hnm1 d
  have hnot : ∀ Fmi, (JuncFrontier.m1 Fm : JuncFrontier M) ≠ .m1In Fmi := fun _ h => nomatch h
  have hdisj := hinv.hch_disj hnot
  have hm := hinv.hm1 Fm rfl
  have ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = true := by
    by_contra he
    exact (hg.hmatch t ht).2.2.2.2.2.2.1 (Bool.eq_false_iff.mpr he) hnm1
      (by simpa only [intVert_zero] using d.htriA)
  have hpN := winInv_pNext_fresh hg hcf ht.le hb hcov hinv.hown
    (fun _ h => nomatch h)
    (fun Fm' hF => by cases hF; exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.2.1⟩)
    (fun _ h => nomatch h)
  have hqsep : ∀ q, Fm.qLeft = some q →
      ∀ (j : ℕ) (hj : j < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length),
        blockOf rule.la t ≤ j → ∀ (kR : EndKind), kR ≠ .q0 → ∀ (y : Plane),
        RightEndpoint C (winBaseIdx C r0 rule.la)
          (winOffExt C r0 rule.la rule.nodes.length j)
          (winOffExt C r0 rule.la rule.nodes.length (j + 1))
          ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[j]'hj) kR y → q ≠ y := by
    intro q hq j hj hbj kR hkR y hy
    obtain ⟨hb2, hbl2, hxL⟩ := hm.2.2.2.2.1 q hq
    exact (mx_qLeft_sep_right hg hcf ht.le hm.1 hm.2.1 hm.2.2.1 hb2 hbl2 hxL hj hbj hkR hy).2.2
  have hwF : ∀ y ∈ W0, y ∈ futureSelSet C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t) := by
    intro y hy
    simp only [W0, Finset.mem_insert, Finset.mem_union] at hy
    rcases hy with he | he | hwx | hf
    · exact mx_Wx_mem_futureSel ht hR (Finset.mem_union_right _ (by simp [he]))
    · exact mx_Wx_mem_futureSel ht hR (Finset.mem_union_right _ (by simp [he]))
    · exact mx_Wx_mem_futureSel ht hR (Finset.mem_union_left _ hwx)
    · exact mx_fut_mem_futureSel hg ht hnm1 (le_refl _) hf
  have hwq : ∀ y ∈ W0, Fm.qLeft ≠ some y := by
    intro y hy hq
    simp only [W0, Finset.mem_insert, Finset.mem_union] at hy
    rcases hy with he | he | hwx | hf
    · exact hqsep y hq _ hb le_rfl .deep (by decide) _ (hR _ (by simp [he])).2 rfl
    · exact hqsep y hq _ hb le_rfl .deep (by decide) _ (hR _ (by simp [he])).2 rfl
    · obtain ⟨hnext, he⟩ := mem_cleanWx_iff.mp hwx
      exact hqsep y hq _ hnext (Nat.le_succ _) .p1 (by decide) _ (mx_next_p1 ht hnext) he
    · obtain ⟨k, hk, he⟩ := mx_fut_rightEndpoint hg ht hnm1 (le_refl _) hf
      exact hqsep y hq _ hb le_rfl k hk _ he rfl
  have hdeep : ∀ y ∈ ({wA, wB} : Finset Plane), y ∉ Fm.proc := by
    intro y hy hh
    exact (winInv_deep_dist_gt_one hg hcf ht hnm1 hcovL hinvL.h2.hinv hnotL (hR y hy).1 (hR y hy).2).2 y hh |>.2.2 <| rfl
  have hfproc : ∀ y ∈ runFutureSet C r (intLen C r) 0, y ∉ Fm.proc := by
    intro y hy
    obtain ⟨k, hk, he⟩ := mx_fut_rightEndpoint hg ht hnm1 (le_refl _) hy
    cases k with
    | q0 => exact False.elim (hk rfl)
    | p1 =>
      have hy1 := rightEndpoint_p1_eq he
      rw [← intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le 1] at hy1
      rw [hy1]
      simpa only [ivP, ← intVert_next, intVert_zero] using (show C.poly.v (C.poly.next (deg3Idx C r)) ∉ Fm.proc from hpN.1)
    | deep =>
      intro hh
      exact (winInv_deep_dist_gt_one hg hcf ht hnm1 hcovL hinvL.h2.hinv hnotL
        ((mem_runFutureSet_iff C r _ _).mp hy).1 he).2 y hh |>.2.2 <| rfl
  have hpW : ivP C r 1 ∈ W := by
    apply Finset.mem_insert_of_mem ∘ Finset.mem_insert_of_mem ∘ Finset.mem_insert_of_mem
    exact Finset.mem_union_right _ ((mem_runFutureSet_iff C r _ _).mpr ⟨C.mem_X _, Or.inl ⟨1, by omega, by omega, rfl⟩⟩)
  obtain ⟨F, hFp, _, hFq, hFs, hch, hFc, hFcomp, ho, hPF⟩ :=
    open6Compl_of_m1_L0_v2 hg hcf ht ht0 hcov hP hinv W
      (by simpa only [ivP, ← intVert_next, intVert_zero] using hpW)
  have hwch : ∀ y ∈ W0, y ∉ F.charged := by
    intro y hy hh
    rcases hch y hh with hc | hq | hn
    · exact Finset.disjoint_right.mp hdisj (hwF y hy) hc
    · exact hwq y hy hq
    · exact hn.2.1 (Finset.mem_insert_of_mem hy)
  have hf : ∀ y ∈ runFutureSet C r (intLen C r) 0, y ∉ F.proc ∧ y ∉ F.charged := by
    intro y hy
    exact ⟨by rw [hFp]; exact hfproc y hy,
      hwch y (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ hy)))⟩
  have hwa : wA ∉ F.proc ∧ wA ∉ F.charged :=
    ⟨by rw [hFp]; exact hdeep wA (by simp), hwch wA (Finset.mem_insert_self _ _)⟩
  have hwb : wB ∉ F.proc ∧ wB ∉ F.charged :=
    ⟨by rw [hFp]; exact hdeep wB (by simp), hwch wB (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))⟩
  obtain ⟨G, hGp, hGs, hiG, hPG⟩ := mnti_L0_openInv hg hcf ht hnm1 d
    (by simpa only [intVert_zero] using hFc) hFcomp hPF
    (by simpa only [ivQ, ← intVert_next, intVert_zero] using hFq) hFs hf hwa hwb
    (fun y hy => hwch y (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hy))))
  refine ⟨G, hGp.trans hFp, hGs, hiG, ?_, hPG⟩
  rw [hGp, blockOf_succ]
  exact ownedBefore_step_of_mem C hb ho (fun _ => ⟨.deep, by
    rw [shiftVert_winOffExt_blockOf C r0 ht.le]
    simpa only [intVert_zero] using interval_p_leftDeep hg ht hnm1 (j := 0) (by omega)⟩)

end CornerComposeV2

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.OuterWindowChord
open Erdos1066.Lower19_72.OuterExactOffset
open Erdos1066.Lower19_72.GeomBook
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.OuterChord
open Erdos1066.Lower19_72.OuterDecomp
open Erdos1066.Lower19_72.OuterInterval
open Erdos1066.Lower19_72.OuterCleanRun
open Erdos1066.Lower19_72.OuterColGeo
open Erdos1066.Lower19_72.OuterStripGeo
open Erdos1066.Lower19_72.OuterTurnBridge
open Erdos1066.Lower19_72.OuterPentagonCredits
open Erdos1066.Lower19_72.OuterCrossJunc
open Erdos1066.Lower19_72.OuterClassifyBase
open Erdos1066.Lower19_72.OuterMergedT
open Erdos1066.Lower19_72.OuterV10Geom
open Erdos1066.Lower19_72.CertCheck
open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.OuterChordWindow
open Erdos1066.Lower19_72.DPRun (DP10 State10 RunFrontier SoundDP10 RunColStep insOpt insOpt_subset notMem_insOpt colNextProc colNextCharged colFlanks)
open Erdos1066.Lower19_72.DPM1
open Erdos1066.Lower19_72.DPBridge
open Erdos1066.Lower19_72.DPCorner
open Erdos1066.Lower19_72.DPEval
open Erdos1066.Lower19_72.DPRuleCheck hiding poolCloseS13
open Erdos1066.Lower19_72.CertRuleBase
open Erdos1066.Lower19_72.OuterCertRunner
open Erdos1066.Lower19_72.OuterChordCert
open Erdos1066.Lower19_72.OuterWindowBridge
open Erdos1066.Lower19_72.OuterWindowExec
open Erdos1066.Lower19_72.OuterWindowSteps
open Erdos1066.Lower19_72.OuterWindowTrans
open Erdos1066.Lower19_72.OuterWindowSound
open Erdos1066.Lower19_72.OuterWindowRefute
open Erdos1066.Lower19_72.OuterStripRun
open Erdos1066.Lower19_72.OuterStripExec
open Erdos1066.Lower19_72.OuterRunBridge
open Erdos1066.Lower19_72.OuterRunFix
open Erdos1066.Lower19_72.OuterV10Traj
open Erdos1066.Lower19_72.OuterV10Exact
open Erdos1066.Lower19_72.OuterV10Exec
open Erdos1066.Lower19_72.OuterV10ExecRun
open Erdos1066.Lower19_72.OuterV10Corners
open Erdos1066.Lower19_72.OuterV10CornerCompose
open Erdos1066.Lower19_72.OuterWinInv3
open Erdos1066.Lower19_72.OuterV10ExecWin
open Erdos1066.Lower19_72.OuterClassifyGeom hiding effectiveFirst effectiveLast
open Erdos1066.Lower19_72.OuterGeomDischarge
open Erdos1066.Lower19_72.OuterIntraSep
open Erdos1066.Lower19_72.OuterCleanV10
open Erdos1066.Lower19_72.OuterMergedTExec
open Erdos1066.Lower19_72.OuterMidCorner hiding blockOf_lt_length blockOf_succ
open Erdos1066.Lower19_72.OuterS3Exec
open Erdos1066.Lower19_72.OuterV10SubExec
open Erdos1066.Lower19_72.OuterV10SubExec2

section MntiExecV2

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}

/-- A selected `M1` corner slot (`cornerUpperR_gen` of the preceding `M1` interval) lying in
`apexUpper C r 0` lies in the first left sub-strip column of `mnti`. -/
lemma mnti_sel_mem_U0 {r rM1 : Fin (numIntervals C)} {L4 : ℕ} (hL4 : 1 ≤ L4) {wA wB : Plane}
    (d : OuterMntiM1Geom.MntiCornerData C r L4 wA wB) (ctxL : SubStripCtx C r 0 L4)
    (hLctx : MntiLeftCtx C r L4 wA ctxL)
    (hr : cycNext (numIntervals_pos C) rM1 = r) (hm1 : IsM1Edge C rM1) {s : Plane}
    (hs_up : s ∈ apexUpper C r 0) (hs_c : s ∈ cornerUpperR_gen C rM1) :
    s ∈ ctxL.U ⟨0, by omega⟩ := by
  obtain ⟨_, hU0_pq, _⟩ := subRunUSep_mnti_left hL4 d ctxL hLctx
  have hs1 : s ∈ apexUpper C rM1 0 := (Finset.mem_erase.mp hs_c).2
  have hEq := m1_apexUpper0_eq hm1
  dsimp only at hEq
  rw [hEq, hr] at hs1
  have hd : dist (ivQ C r 0) s = 1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hs1).1).2
  have hU0e := hLctx.2 ⟨0, by omega⟩
  dsimp only at hU0e
  rw [hU0e]
  split_ifs with h1
  · rw [v10Upper_succ]; exact hs_up
  · rw [v10Upper_succ]
    exact Finset.mem_erase.mpr ⟨fun he => (hU0_pq wA (by simp)).2.2 (he ▸ hd), hs_up⟩


/-- V2 `mnti` left-side (`1 ≤ L4`) standard-entry runner. -/
theorem mnti_left_open_std_v2 {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
    {rule : RuleSpec} (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    {L4 : ℕ} (hL4 : 1 ≤ L4) {wA wB : Plane}
    (d : OuterMntiM1Geom.MntiCornerData C (cycShift (numIntervals_pos C) r0 t) L4 wA wB)
    (ctxL : SubStripCtx C (cycShift (numIntervals_pos C) r0 t) 0 L4)
    (hsmallL : ctxL.subConc 0 (L4 + 1) < 600 * ddeg)
    (hLctx : MntiLeftCtx C (cycShift (numIntervals_pos C) r0 t) L4 wA ctxL)
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card = 4)
    (htri0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) 0))
    {Fs : Frontier M} {P : List DP13} {tL_in : Bool} {em_in : ℕ}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in (.std Fs))
    (hP : SoundPool13 Fs P) {pid_in : ℕ}
    (hinv : WinInv3V2 C nodeGeom r0 rule pid_in em_in t (.std Fs))
    (hsh_in : em_in = 1 → t ≠ 0 → ctxL.subColState 0 = .st2 ∧ 2 ≤ L4)
    (htri2 : 2 ≤ L4 → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) 2))
    (T_L : FixPoolTable) (hTL : T_L.closedOK = true) (ctrlL : ℕ → ℕ)
    (hinitL : poolLeBool DP10.leBool (T_L.poolAt (ctrlL 0))
      (poolInitRunFromFrontier tL_in tL_in (ctxL.subColState 0).hasL (ctxL.subColState 0).qExt
        (poolPrepNonM1 tL_in true (t == 0) em_in P)) = true)
    (hstepL : ∀ k < L4 - 1,
      (ctrlL k, ctrlL (k + 1),
        (ctxL.subRawBranch k).params (ctxL.subRawState k) (ctxL.subColState (k + 1))) ∈ T_L.edges) :
    let rt := cycShift (numIntervals_pos C) r0 t
    ∃ (anchorL baseL : Finset Plane) (FL : RunFrontier M) (Fopen : Open6Frontier M false),
      SubRunReady C rt ctxL false false anchorL baseL (L4 - 1) FL ∧
      (∀ {y : Plane}, y ∈ M.X →
        OuterChordApply.RightEndpoint C (winBaseIdx C r0 rule.la)
          (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
          (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
          ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'(OuterMidCorner.blockOf_lt_length nodeGeom ht))
          .deep y →
        ∀ x ∈ anchorL, x ≠ ivQ C rt 0 → x ≠ y ∧ dist x y ≠ 1) ∧
      Fopen.proc = FL.proc ∧
      Fopen.sM = subRightSlot ctxL false false (L4 - 1) ∧
      MntiOpenInv C rt L4 wA wB (cleanWx C nodeGeom r0 rule t) Fopen ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) Fopen.proc ∧
      SoundPool6 Fopen (poolExtractRunToOpen6 (decide (2 ≤ L4))
        (ctxL.subRawState (L4 - 1)).prevPrev.hasR (ctxL.subColState (L4 - 1)).hasR
        (ctxL.subRawState (L4 - 1)).prev.hasL (ctxL.subRawState (L4 - 1)).merged
        (T_L.poolAt (ctrlL (L4 - 1)))) := by
  let rt := cycShift (numIntervals_pos C) r0 t
  have hlen_rt : intLen C (cycShift (numIntervals_pos C) r0 t) = intLen C rt := rfl
  have hD := d.hlen
  have hb := OuterMidCorner.blockOf_lt_length nodeGeom ht
  have ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = true := by
    by_contra hne
    exact (hg.hmatch t ht).2.2.2.2.2.2.1 (Bool.eq_false_iff.mpr hne) hnm1 (by simpa only [intVert_zero] using htri0)
  obtain ⟨F, -, -, -, -, hs_ne1, hs_t0, hqF, hshF, hPF, hpre⟩ :=
    winInv3V2_prep_nonM1_std hg hcf ht hnm1 ht0.symm rfl hcov hP hinv
  have hWxL := subRunWxSep_cleanWx hg hcf ht hnm1 hhasT ctxL
  obtain ⟨hUL, hU0_pq, hU0L⟩ := subRunUSep_mnti_left hL4 d ctxL hLctx
  obtain ⟨hEsepL, hcov0, hp1_sep, hq1_sep, hp0_nbs, hfut_ch, hWx_ch, hq_true, hq_false⟩ :=
    subEntrySep_of_preBodyStd hg ht hnm1 hhasT ctxL (E := intLen C rt) hL4 (by omega) le_rfl false htri0 hpre
  have hown0 : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F.proc :=
    ownedBefore_step_of_mem C hb hpre.hown (fun _ => ⟨.deep, by
      rw [shiftVert_winOffExt_blockOf C r0 ht.le, ← intVert_zero C rt]
      exact interval_p_leftDeep hg ht hnm1 (by omega)⟩)
  have hR := mnti_corner_right_endpoints hg ht hnm1 d
  have hU_init : Disjoint F.proc {wA, wB} ∧ (∀ u ∈ ({wA, wB} : Finset Plane), u ∉ F.charged) ∧
      (∀ u ∈ ({wA, wB} : Finset Plane), F.sCur ≠ some u) := by
    refine ⟨Finset.disjoint_right.mpr (fun u hu hx => ((hpre.hdeep hb (hR u hu).1 (hR u hu).2).2 _ hx).2.2 rfl),
      fun u hu => (hpre.hdeep hb (hR u hu).1 (hR u hu).2).1,
      fun u hu hs => hpre.hs_not_fut u hs ((mem_futureSelSet_iff C _ _ _ _).mpr ⟨(hR u hu).1, _, hb, .deep, le_rfl, (hR u hu).2⟩)⟩
  have hWx0 : ∀ y ∈ cleanWx C nodeGeom r0 rule t, ivP C rt 0 ≠ y ∧ ivQ C rt 0 ≠ y := fun y hy =>
    ⟨(OuterGeomDischarge.deep_cleanWx_sep hcf ht hnm1 (interval_p_leftDeep hg ht hnm1 (j := 0) (by omega)) hy).2.2,
     (OuterGeomDischarge.deep_cleanWx_sep hcf ht hnm1 (interval_q_leftDeep hg ht hnm1 (j := 0) (by omega) htri0) hy).2.2⟩
  have hsh_sub : ∀ u, F.sCur = some u → subLeftSlot ctxL false false 0 = some u := by
    intro u hu
    have hst2 : ctxL.subColState 0 = .st2 ∧ 2 ≤ L4 := by
      by_cases hem1 : em_in = 1
      · by_cases ht0' : t = 0
        · exact absurd hu (by rw [hs_t0 ht0']; simp)
        · exact hsh_in hem1 ht0'
      · exact absurd hu (by rw [hs_ne1 hem1]; simp)
    have hu_mem : ∀ v, F.sCur = some v → v ∈ ctxL.U ⟨0, by omega⟩ := by
      intro v hv
      obtain ⟨_, hv_up, _⟩ := hshF v hv
      have hU0e := hLctx.2 ⟨0, by omega⟩
      dsimp only at hU0e
      rw [hU0e]
      split_ifs with h1
      · rw [v10Upper_succ]; exact hv_up
      · omega
    exact (subLeftSlot_of_sharedEntryV2 ctxL hsmallL hL4 false hshF hst2.1 hu_mem
      (htri2 hst2.2) (ivQ_succ_ne C _ ctxL.hT (k := 1) (by omega)) u hu).1
  obtain ⟨F1, hR0, hW0, hown1, hP1⟩ := sub_init_fromFrontier_win hg ht hnm1 ctxL hsmallL hL4 false
    (E := intLen C rt) (by omega) le_rfl hUL hU0L hWx0
    (fun u hu => ⟨(hU0_pq u hu).1, (hU0_pq u hu).2.1⟩)
    htri0 hdeg1 hcov0 hPF hpre.hpre_empty hown0 hp0_nbs hWx_ch hfut_ch hU_init
    hsh_sub hp1_sep hq1_sep hEsepL F.qCur.isSome hq_true
    (fun hf => by obtain ⟨h1, h2, h3⟩ := hq_false hf; exact ⟨h1, h2, fun q hq => False.elim (h3 q hq)⟩)
  have hP1' : AnchoredPrepay.SoundPool10Pre F.proc (subEntryPending ctxL false false) F1 F.proc
      (subActivePending ctxL false false 0) (T_L.poolAt (ctrlL 0)) :=
    subSoundPool10Pre_of_poolLeBool (by simpa only [hqF, subEffCol_false] using hinitL) hP1
  obtain ⟨baseL, FL, hRFL, hWFL, hownFL, hPFL⟩ :=
    sub_v10_ctrl_run_win hg ht hnm1 hhasT ctxL hsmallL (by simp) T_L hTL ctrlL (L := L4 - 1) (by omega)
      (fun k hk => by simpa only [subEffRawState_false, subEffCol_false] using hstepL k hk)
      hEsepL hR0 hW0 hWxL hUL hown1 hP1'
  obtain ⟨Fopen, hFp, hFpM, hFqM, hFsM, hcovO, hcomplO, hp_nbsO, hq_procO, hfutO, hWxO, hUO, hPO⟩ :=
    subRunWin_extract_open6 ctxL hsmallL hL4 (by simp) hEsepL hWxL hUL hRFL hWFL hPFL (fun h => by cases h)
  have hMnti : MntiOpenInv C rt L4 wA wB (cleanWx C nodeGeom r0 rule t) Fopen := by
    have hcomp_eq : cleanWx C nodeGeom r0 rule t ∪ runFutureSet C rt (intLen C rt) (0 + L4) ∪ {wA, wB} =
        insert wA (insert wB (cleanWx C nodeGeom r0 rule t ∪ runFutureSet C rt (intLen C rt) L4)) := by
      rw [Nat.zero_add]; ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
      exact ⟨fun h => by rcases h with (h | h) | (h | h); exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h)); exact Or.inl h; exact Or.inr (Or.inl h),
        fun h => by rcases h with h | h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl (Or.inl h); exact Or.inl (Or.inr h)⟩
    refine ⟨by simpa only [Nat.zero_add] using hcovO, by simpa only [Nat.zero_add] using hFqM,
      by rwa [← hcomp_eq], by simpa only [Nat.zero_add] using hp_nbsO,
      by simpa only [Nat.zero_add] using hq_procO, by simpa only [Nat.zero_add] using hfutO,
      hWxO, hUO wA (by simp), hUO wB (by simp)⟩
  exact ⟨F.proc, baseL, FL, Fopen, hRFL,
    fun hyX hyR x hx _ => ⟨((hpre.hdeep hb hyX hyR).2 x hx).2.2, ((hpre.hdeep hb hyX hyR).2 x hx).2.1⟩,
    hFp, hFsM, hMnti, by simpa only [OuterMidCorner.blockOf_succ, hFp] using hownFL,
    by simpa only [subEffRawState_false, subEffCol_false] using hPO⟩

/-- V2 `mnti` left-side (`1 ≤ L4`) `M1`-entry runner. -/
theorem mnti_left_open_m1_v2 {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
    {rule : RuleSpec} (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    {L4 : ℕ} (hL4 : 1 ≤ L4) {wA wB : Plane}
    (d : OuterMntiM1Geom.MntiCornerData C (cycShift (numIntervals_pos C) r0 t) L4 wA wB)
    (ctxL : SubStripCtx C (cycShift (numIntervals_pos C) r0 t) 0 L4)
    (hsmallL : ctxL.subConc 0 (L4 + 1) < 600 * ddeg)
    (hLctx : MntiLeftCtx C (cycShift (numIntervals_pos C) r0 t) L4 wA ctxL)
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card = 4)
    (htri0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) 0))
    {Fm : M1OutFrontier M} {P : List DP14} {em_in : ℕ}
    {pid_in : ℕ}
    (htri1 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) 1))
    (hcov : JuncCovV2 C (cycShift (numIntervals_pos C) r0 t) false (.m1 Fm))
    (hP : SoundJuncPoolV2 C (cycShift (numIntervals_pos C) r0 t) (.m1 Fm) (.m1 P))
    (hinv : WinInv3V2 C nodeGeom r0 rule pid_in em_in t (.m1 Fm))
    (selected : Bool)
    (hsel_info : selected = true →
      em_in = 2 ∧ (CertRule.poolGet pid_in).1 = .m1 P ∧
      IsM1Edge C (cycShift (numIntervals_pos C) r0 (t - 1)) ∧
      OuterM1Credits.m1Delta C (cycShift (numIntervals_pos C) r0 (t - 1)) ≤ Real.pi / 3 ∧
      ∃ sOpt : Option Plane,
        (∀ s, sOpt = some s → s ∈ ctxL.U ⟨0, by omega⟩) ∧
        (cornerUpperR_gen C (cycShift (numIntervals_pos C) r0 (t - 1)) \
          (match sOpt with | none => ∅ | some s => {s})).card ≤ 1)
    (T_L : FixPoolTable) (hTL : T_L.closedOK = true) (ctrlL : ℕ → ℕ)
    (hinitL : poolLeBool DP10.leBool (T_L.poolAt (ctrlL 0))
      (poolInitRunFromM1 selected (ctxL.subColState 0).hasL (decide (ctxL.subColState 0 = .st2))
        (ctxL.subColState 0).qExt (if ctxL.subColState 0 = .st2 then 1 else 2) P) = true)
    (hstepL : ∀ k < L4 - 1,
      (ctrlL k, ctrlL (k + 1),
        (ctxL.subRawBranch k).params (ctxL.subRawState k) (ctxL.subColState (k + 1))) ∈ T_L.edges) :
    let rt := cycShift (numIntervals_pos C) r0 t
    ∃ (anchorL baseL : Finset Plane) (FL : RunFrontier M) (Fopen : Open6Frontier M false),
      SubRunReady C rt ctxL false false anchorL baseL (L4 - 1) FL ∧
      (∀ {y : Plane}, y ∈ M.X →
        OuterChordApply.RightEndpoint C (winBaseIdx C r0 rule.la)
          (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
          (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
          ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'(OuterMidCorner.blockOf_lt_length nodeGeom ht))
          .deep y →
        ∀ x ∈ anchorL, x ≠ ivQ C rt 0 → x ≠ y ∧ dist x y ≠ 1) ∧
      Fopen.proc = FL.proc ∧
      Fopen.sM = subRightSlot ctxL false false (L4 - 1) ∧
      MntiOpenInv C rt L4 wA wB (cleanWx C nodeGeom r0 rule t) Fopen ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) Fopen.proc ∧
      SoundPool6 Fopen (poolExtractRunToOpen6 (decide (2 ≤ L4))
        (ctxL.subRawState (L4 - 1)).prevPrev.hasR (ctxL.subColState (L4 - 1)).hasR
        (ctxL.subRawState (L4 - 1)).prev.hasL (ctxL.subRawState (L4 - 1)).merged
        (T_L.poolAt (ctrlL (L4 - 1)))) := by
  let rt := cycShift (numIntervals_pos C) r0 t
  have hlen_rt : intLen C (cycShift (numIntervals_pos C) r0 t) = intLen C rt := rfl
  have hD := d.hlen
  have hb := OuterMidCorner.blockOf_lt_length nodeGeom ht
  obtain ⟨hcovL, hinvL⟩ := m1GeomLift_winInv3 hg hcf ht.le hcov hinv.hinv
  have hnot : ∀ Fmi, (JuncFrontier.m1 (m1GeomLift Fm) : JuncFrontier M) ≠ .m1In Fmi :=
    fun _ h => nomatch h
  have hm := hinv.hinv.hm1 Fm rfl
  have hWxL := subRunWxSep_cleanWx hg hcf ht hnm1 hhasT ctxL
  obtain ⟨hUL, hU0_pq, hU0L⟩ := subRunUSep_mnti_left hL4 d ctxL hLctx
  obtain ⟨_, _, _, _, hWx_ch, _, _, _, hqL_clean, _⟩ :=
    subEntrySep_of_m1Out hg hcf ht hnm1 hhasT ctxL (E := intLen C rt) hsmallL hL4 (by omega) le_rfl false
      htri0 (fun h => by cases h) hcovL hinvL
  have hR := mnti_corner_right_endpoints hg ht hnm1 d
  have hU_init : Disjoint Fm.proc {wA, wB} ∧ (∀ u ∈ ({wA, wB} : Finset Plane), u ∉ Fm.charged) ∧
      (∀ u ∈ ({wA, wB} : Finset Plane), Fm.qLeft ≠ some u) := by
    refine ⟨Finset.disjoint_right.mpr (fun u hu hx =>
        ((winInv_deep_dist_gt_one hg hcf ht hnm1 hcovL hinvL.h2.hinv hnot (hR u hu).1 (hR u hu).2).2 _ hx).2.2 rfl),
      fun u hu => (winInv_deep_dist_gt_one hg hcf ht hnm1 hcovL hinvL.h2.hinv hnot (hR u hu).1 (hR u hu).2).1,
      fun u hu hq => by
        obtain ⟨hb2, hbl2, hxL⟩ := hm.2.2.2.2.1 u hq
        exact (qLeft_sep_right_se2 hg hcf ht.le hm.1 hm.2.1 hm.2.2.1 hb2 hbl2 hxL hb le_rfl
          (by intro h; cases h) (hR u hu).2).2.2 rfl⟩
  have hWx0 : ∀ y ∈ cleanWx C nodeGeom r0 rule t,
      ivP C rt 0 ≠ y ∧ ivQ C rt 0 ≠ y ∧ dist (ivQ C rt 0) y ≠ 1 := fun y hy => by
    have hp := OuterGeomDischarge.deep_cleanWx_sep hcf ht hnm1 (interval_p_leftDeep hg ht hnm1 (j := 0) (by omega)) hy
    have hq := OuterGeomDischarge.deep_cleanWx_sep hcf ht hnm1 (interval_q_leftDeep hg ht hnm1 (j := 0) (by omega) htri0) hy
    exact ⟨hp.2.2, hq.2.2, hq.2.1⟩
  obtain ⟨F1, hEsepL, hR0, hW0, hown1, hP1⟩ := sub_init_fromM1_win_v2 hg hcf ht hnm1 hhasT ctxL hsmallL hL4 false
    (E := intLen C rt) (by omega) le_rfl hUL hU0L hWx0 hU0_pq
    htri0 hdeg1 (fun h => by cases h) hcov hP hinv hWx_ch
    (fun q hq y hy => by
      obtain ⟨_, _, _, _, _, _, _, h8, _⟩ := hqL_clean q hq
      exact h8 y hy)
    hU_init selected
    (fun hs => by
      obtain ⟨he2, hpg, hm1e, hdl, sOpt, hs1, hs2⟩ := hsel_info hs
      exact ⟨he2, hpg, hm1e, hdl, ⟨hdeg1, htri1, htri0⟩, sOpt, hs1, hs2⟩)
  have hP1' : AnchoredPrepay.SoundPool10Pre (insert (ivQ C rt 0) Fm.proc) (subEntryPending ctxL false false)
      F1 (insert (ivQ C rt 0) Fm.proc) (subActivePending ctxL false false 0) (T_L.poolAt (ctrlL 0)) :=
    subSoundPool10Pre_of_poolLeBool (by simpa only [subEffCol_false] using hinitL) hP1
  obtain ⟨baseL, FL, hRFL, hWFL, hownFL, hPFL⟩ :=
    sub_v10_ctrl_run_win hg ht hnm1 hhasT ctxL hsmallL (by simp) T_L hTL ctrlL (L := L4 - 1) (by omega)
      (fun k hk => by simpa only [subEffRawState_false, subEffCol_false] using hstepL k hk)
      hEsepL hR0 hW0 hWxL hUL hown1 hP1'
  obtain ⟨Fopen, hFp, hFpM, hFqM, hFsM, hcovO, hcomplO, hp_nbsO, hq_procO, hfutO, hWxO, hUO, hPO⟩ :=
    subRunWin_extract_open6 ctxL hsmallL hL4 (by simp) hEsepL hWxL hUL hRFL hWFL hPFL (fun h => by cases h)
  have hMnti : MntiOpenInv C rt L4 wA wB (cleanWx C nodeGeom r0 rule t) Fopen := by
    have hcomp_eq : cleanWx C nodeGeom r0 rule t ∪ runFutureSet C rt (intLen C rt) (0 + L4) ∪ {wA, wB} =
        insert wA (insert wB (cleanWx C nodeGeom r0 rule t ∪ runFutureSet C rt (intLen C rt) L4)) := by
      rw [Nat.zero_add]; ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
      exact ⟨fun h => by rcases h with (h | h) | (h | h); exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h)); exact Or.inl h; exact Or.inr (Or.inl h),
        fun h => by rcases h with h | h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl (Or.inl h); exact Or.inl (Or.inr h)⟩
    refine ⟨by simpa only [Nat.zero_add] using hcovO, by simpa only [Nat.zero_add] using hFqM,
      by rwa [← hcomp_eq], by simpa only [Nat.zero_add] using hp_nbsO,
      by simpa only [Nat.zero_add] using hq_procO, by simpa only [Nat.zero_add] using hfutO,
      hWxO, hUO wA (by simp), hUO wB (by simp)⟩
  exact ⟨insert (ivQ C rt 0) Fm.proc, baseL, FL, Fopen, hRFL,
    fun {y} hyX hyR x hx hxq0 => by
      rcases Finset.mem_insert.mp hx with rfl | hxF
      · exact absurd rfl hxq0
      · exact ⟨((winInv_deep_dist_gt_one hg hcf ht hnm1 hcovL hinvL.h2.hinv hnot hyX hyR).2 x hxF).2.2,
          ((winInv_deep_dist_gt_one hg hcf ht hnm1 hcovL hinvL.h2.hinv hnot hyX hyR).2 x hxF).2.1⟩,
    hFp, hFsM, hMnti, by simpa only [OuterMidCorner.blockOf_succ, hFp] using hownFL,
    by simpa only [subEffRawState_false, subEffCol_false] using hPO⟩

end MntiExecV2

end Erdos1066.Lower19_72.OuterRuleSound
