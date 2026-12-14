module

public import Erdos1066.Lower19_72_OuterWindowSteps

@[expose] public section

/-!
# Master `WinInv`-Preserving Interval Preparation, `triD1`, & `M1` Transitions (`19 / 72`)

Zero-`sorry`, zero-`native_decide` single-interval execution layer built on `OuterWindowSteps`:

1. **`poolPrepNonM1` & `winInv_prep_nonM1`:**
   Executes `_prep_non_m1` (`poolCloseS13` + optional `poolChargeXp13 1`) on any non-`M1` interval
   `t < rule.nodes.length`, proving **`F'.preSet = ∅` UNCONDITIONALLY** and preserving `WinInv`!
2. **`poolStepTriD1` & `winInv_step_triD1`:**
   Executes single-edge triangular (`clean_h0`, `intLen C r = 1`, `isTriEdge`) intervals from BOTH
   `.std Fs` (via 2-hop-free `outer_stepPlain_preSet_cov`) AND `.m1 Fm` (via 2-hop-free
   `outer_stepA5FromM1_preSet_cov`), advancing `WinInv ... t → WinInv ... (t + 1)`!
3. **`poolStepM1Junc` & `winInv_step_M1`:**
   Executes `merged1` (`intLen C r = 1`, `¬ isTriEdge`) intervals from ALL THREE junction frontier
   constructors (`.std Fs`, `.m1 Fm`, AND `.m1In Fmi`), advancing `WinInv ... t → WinInv ... (t + 1)`!
-/

namespace Erdos1066.Lower19_72.OuterWindowTrans

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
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
open Erdos1066.Lower19_72.OuterWindowSteps

private lemma mem_deferred_iff {M : MinimalCounterexample19_72} (F : Frontier M) (x : Plane) :
    x ∈ F.deferred ↔ x = F.pCur ∨ F.qCur = some x ∨ F.sCur = some x := by
  classical
  unfold Frontier.deferred
  cases hq : F.qCur <;> cases hs : F.sCur <;> simp [eq_comm, or_comm, or_left_comm]

/-! ## Section 1: Non-`M1` Junction Preparation (`winInv_prep_nonM1`) -/

/-- Exact pure-kernel DP pool transformation for `_prep_non_m1` on `.std P13`. -/
def poolPrepNonM1 (tL_in t0_cur is_first : Bool) (em_in : Nat) (P : List DP13) : List DP13 :=
  let P1 := if !is_first && em_in != 1 then poolCloseS13 P else P
  let ext_j := if !is_first && !tL_in && !t0_cur then 1 else 0
  if ext_j == 0 then P1 else poolChargeXp13 ext_j P1

/-- **Universal Non-`M1` Preparation (`winInv_prep_nonM1`):**
Preserves `JuncCov`, `SoundPool13`, and `WinInv ... t (.std F')`, closes `sCur` whenever
`!is_first && em_in != 1`, and proves **`F'.preSet = ∅`** unconditionally for EVERY `t < k`! -/
theorem winInv_prep_nonM1 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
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
    (hinv : WinInv C nodeGeom r0 rule t (.std Fs)) :
    ∃ F' : Frontier M,
      F'.proc = Fs.proc ∧ F'.pCur = Fs.pCur ∧ F'.qCur = Fs.qCur ∧
      (!is_first && em_in != 1 → F'.sCur = none) ∧
      F'.preSet = ∅ ∧
      (t0_cur = false →
        unitNbs M.X F'.pCur ⊆
          insert (C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 t))))
            (F'.charged ∪ F'.deferred)) ∧
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in (.std F') ∧
      SoundPool13 F' (poolPrepNonM1 tL_in t0_cur is_first em_in P) ∧
      WinInv C nodeGeom r0 rule t (.std F') := by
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
  have hpre_empty_of_cover : (is_first = true ∨ tL_in = true ∨ t0_cur = true) → Fs.preSet = ∅ := by
    intro hor
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    have hvs := hpre_std hv
    obtain ⟨hnb, hnot_u⟩ := Finset.mem_sdiff.mp hvs
    rw [Finset.mem_union, Finset.mem_union] at hnot_u; push Not at hnot_u
    obtain ⟨⟨hv_nch, hv_ndef⟩, hv_nfut⟩ := hnot_u
    rcases hor with hf | htL | ht0
    · have ht0' : t = 0 := by rw [hf] at hfirst; exact beq_iff_eq.mp hfirst.symm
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
    · obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (hcov.2.trans htL)
      obtain ⟨htri_in, hqe⟩ := hcov.1.hq_tri q hq
      have hti := deg3_unitNbs_of_tri_in C iCur (deg3Idx_deg C r) htri_in
      rw [hcov.1.hpCur, hti.2.2.2.2] at hnb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
      rcases hnb with rfl | rfl | rfl
      · exact hv_nch hcov.1.hpPrev_ch
      · exact hv_nfut hpN_fut
      · exact hv_ndef (by rw [← hqe]; exact (mem_deferred_iff Fs q).mpr (Or.inr (Or.inl hq)))
    · have ht0T : (nodeGeom (rule.nodes[t]'ht)).t0 = true := by rw [← ht0_eq]; exact ht0
      have htr : isTriEdge M.X C iCur := (hg.hmatch t ht).2.2.2.2.2.1 ht0T
      have hto := deg3_unitNbs_of_tri_out C iCur (deg3Idx_deg C r) htr
      rw [hcov.1.hpCur, hto.2.2.2.2] at hnb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
      rcases hnb with rfl | rfl | rfl
      · exact hv_nch hcov.1.hpPrev_ch
      · exact hv_nfut hpN_fut
      · have hqN_fut : qInt (C.poly.v iCur) (C.poly.v (C.poly.next iCur)) ∈ futureSelSet C i₀ off blocks b :=
          (mem_futureSelSet_iff ..).mpr ⟨htr, b, hb_lt, .q0, le_rfl,
            by rw [← hsh_n, ← hsh_b]; exact RightEndpoint.q0 hpos_b (Or.inl (by rw [hget_b]; exact ht0T))⟩
        exact hv_nfut hqN_fut
  by_cases h1f : is_first = true
  · have ht0' : t = 0 := by rw [h1f] at hfirst; exact beq_iff_eq.mp hfirst.symm
    refine ⟨Fs, rfl, rfl, rfl, fun h => by simp [h1f] at h, hpre_empty_of_cover (Or.inl h1f),
      fun ht0f => ?_, hcov, ?_, hinv⟩
    · have hnt : ¬ isTriEdge M.X C (deg3Idx C r0) := by
        have h := (hg.hmatch t ht).2.2.2.2.2.2.1 (ht0_eq ▸ ht0f) hnm1
        simpa [ht0', cycShift_zero] using h
      simpa [ht0', cycShift_zero] using hfirst_std ht0' hnt
    · simpa [poolPrepNonM1, h1f] using hP
  · have hf_false : is_first = false := Bool.eq_false_iff.mpr h1f
    have ht_ne0 : t ≠ 0 := by intro ht0'; simp [ht0', hf_false] at hfirst
    have hE_ex : is_first = false → tL_in = false → t0_cur = false →
        ∀ F1 : Frontier M,
          F1.proc = Fs.proc → F1.pCur = Fs.pCur → F1.qCur = Fs.qCur →
          (F1.sCur = Fs.sCur ∨ F1.sCur = none) →
          Fs.charged ⊆ F1.charged → F1.charged ⊆ Fs.charged ∪ Fs.deferred →
          FrontierCov C F1 iCur →
          ∃ E : Finset Plane,
            E ⊆ unitNbs M.X F1.pCur \ (F1.charged ∪ F1.deferred) ∧ E.card ≤ 1 ∧ Fs.preSet ⊆ E ∧
            unitNbs M.X F1.pCur ⊆ insert (C.poly.v (C.poly.next iCur)) (F1.charged ∪ E ∪ F1.deferred) := by
      intro _ _ ht0f F1 _ h1pc h1q h1s_or _ h1subcd hcov1
      let E : Finset Plane := unitNbs M.X F1.pCur \ (F1.charged ∪ F1.deferred ∪ futureSelSet C i₀ off blocks b)
      obtain ⟨w0, _, _, _, _, hw0_nbs⟩ := deg3_exists_unique_intNb C iCur (deg3Idx_deg C r)
      refine ⟨E, fun v hv => by
        obtain ⟨hnb, hnu⟩ := Finset.mem_sdiff.mp hv
        exact Finset.mem_sdiff.mpr ⟨hnb, fun h => hnu (Finset.mem_union_left _ h)⟩, ?_, ?_, ?_⟩
      · have hE_sub_w0 : E ⊆ {w0} := by
          intro v hv
          obtain ⟨hnb, hnu⟩ := Finset.mem_sdiff.mp hv
          rw [Finset.mem_union, Finset.mem_union] at hnu; push Not at hnu
          rw [hcov1.hpCur, hw0_nbs] at hnb
          simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
          rcases hnb with rfl | rfl | rfl
          · exact absurd hcov1.hpPrev_ch hnu.1.1
          · exact absurd hpN_fut hnu.2
          · exact Finset.mem_singleton_self _
        exact le_trans (Finset.card_le_card hE_sub_w0) (by simp)
      · intro v hv
        obtain ⟨hnb, hnu⟩ := Finset.mem_sdiff.mp (hpre_std hv)
        rw [Finset.mem_union, Finset.mem_union] at hnu; push Not at hnu
        refine Finset.mem_sdiff.mpr ⟨by rwa [h1pc], ?_⟩
        rw [Finset.mem_union, Finset.mem_union]; push Not
        refine ⟨⟨fun hc1 => ?_, fun hd1 => ?_⟩, hnu.2⟩
        · rcases Finset.mem_union.mp (h1subcd hc1) with hc0 | hd0
          · exact hnu.1.1 hc0
          · exact hnu.1.2 hd0
        · rcases (mem_deferred_iff F1 v).mp hd1 with rfl | hq1 | hs1
          · exact hnu.1.2 ((mem_deferred_iff Fs _).mpr (Or.inl h1pc))
          · exact hnu.1.2 ((mem_deferred_iff Fs _).mpr (Or.inr (Or.inl (h1q.symm.trans hq1))))
          · rcases h1s_or with hseq | hsn
            · exact hnu.1.2 ((mem_deferred_iff Fs _).mpr (Or.inr (Or.inr (hseq.symm.trans hs1))))
            · rw [hsn] at hs1; cases hs1
      · intro v hv
        by_cases hvpN : v = C.poly.v (C.poly.next iCur)
        · exact hvpN ▸ Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem ?_
          by_cases hcd : v ∈ F1.charged ∪ F1.deferred
          · rcases Finset.mem_union.mp hcd with hc | hd
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ hc)
            · exact Finset.mem_union_right _ hd
          · have hnt : ¬ isTriEdge M.X C iCur := (hg.hmatch t ht).2.2.2.2.2.2.1 (ht0_eq ▸ ht0f) hnm1
            have hv_nfut : v ∉ futureSelSet C i₀ off blocks b :=
              winInv_w0_notMem_futureSel hg hcf ht hnt (by rw [← hcov1.hpCur]; exact hv) hvpN
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_sdiff.mpr ⟨hv, by rw [Finset.mem_union]; push Not; exact ⟨hcd, hv_nfut⟩⟩))
    obtain ⟨F1, h1p, h1pc, h1q, h1s_or, h1s, h1pre, h1cov_pCur, hcov1, hP1⟩ :=
      outer_prepNonM1_std_cov C (em_in := em_in) hcov hP hE_ex
    have h1pre_empty : F1.preSet = ∅ := by
      by_cases hall : is_first = false ∧ tL_in = false ∧ t0_cur = false
      · exact h1pre (Or.inr hall)
      · apply h1pre; left; apply hpre_empty_of_cover
        cases is_first <;> cases tL_in <;> cases t0_cur <;> simp at hall ⊢
    have hown1 : OwnedBefore C i₀ off blocks b F1.proc := by
      rw [h1p]; exact hinv.hown
    have hpP_not_fut : C.poly.v (C.poly.prev iCur) ∉ futureSelSet C i₀ off blocks b :=
      winInv_pPrev_notMem_futureSel hg hcf (by omega)
    have hno_nb : ∀ v ∈ futureSelSet C i₀ off blocks b,
        ∀ x ∈ F1.proc, x ≠ F1.pCur → dist x v = 1 → v ∈ F1.deferred ∨ v ∈ F1.preSet := by
      intro v hv x hx hne hdx
      left
      exact winInv_proc_no_future_adj hg hcf (by omega) hcov1 hown1
        (fun Fs' hF hqn => by cases hF; exact hqn_std (h1q.symm.trans hqn))
        (fun Fs' hF hb hbl => by cases hF; exact hnm1_std hb hbl)
        (fun _ h => nomatch h) (fun _ h => nomatch h) hv hx (by rwa [← hcov1.1.hpCur]) hdx
    obtain ⟨h2p, h2pc, h2q, h2s, h2pre, hdisj2, hFcov2, hP2⟩ :=
      frontierCov_erase_futureSel C hcov1.1 hP1 (futureSelSet C i₀ off blocks b) hpP_not_fut hno_nb
    let F2 := eraseChargedFrontier F1 (futureSelSet C i₀ off blocks b)
    have h2cov_pCur : t0_cur = false →
        unitNbs M.X F2.pCur ⊆ insert (C.poly.v (C.poly.next iCur)) (F2.charged ∪ F2.deferred) := by
      intro ht0f v hv
      by_cases hvpN : v = C.poly.v (C.poly.next iCur)
      · exact hvpN ▸ Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem ?_
        cases htL : tL_in with
        | true =>
          obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp
            (show F2.qCur.isSome = true by rw [show F2.qCur = Fs.qCur from h2q.trans h1q]; exact hcov.2.trans htL)
          obtain ⟨htri_in, hqe⟩ := hFcov2.hq_tri q hq
          have hti := deg3_unitNbs_of_tri_in C iCur (deg3Idx_deg C r) htri_in
          rw [hFcov2.hpCur, hti.2.2.2.2] at hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl
          · exact Finset.mem_union_left _ hFcov2.hpPrev_ch
          · exact absurd rfl hvpN
          · exact Finset.mem_union_right _ (by rw [← hqe]; exact (mem_deferred_iff F2 q).mpr (Or.inr (Or.inl hq)))
        | false =>
          have h1mem := h1cov_pCur ⟨hf_false, htL, ht0f⟩ (by rwa [← h2pc])
          rcases Finset.mem_insert.mp h1mem with rfl | hcd
          · exact absurd rfl hvpN
          · rcases Finset.mem_union.mp hcd with hc1 | hd1
            · have hnt : ¬ isTriEdge M.X C iCur := (hg.hmatch t ht).2.2.2.2.2.2.1 (ht0_eq ▸ ht0f) hnm1
              have hv_nfut : v ∉ futureSelSet C i₀ off blocks b :=
                winInv_w0_notMem_futureSel hg hcf ht hnt (by rw [← hFcov2.hpCur]; exact hv) hvpN
              exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hc1, hv_nfut⟩)
            · exact Finset.mem_union_right _ (by
                rcases (mem_deferred_iff F1 v).mp hd1 with rfl | hq1 | hs1
                · exact (mem_deferred_iff F2 _).mpr (Or.inl h2pc.symm)
                · exact (mem_deferred_iff F2 _).mpr (Or.inr (Or.inl (h2q.trans hq1)))
                · exact (mem_deferred_iff F2 _).mpr (Or.inr (Or.inr (h2s.trans hs1))))
    refine ⟨F2, h2p.trans h1p, h2pc.trans h1pc, h2q.trans h1q, fun h => h2s.trans (h1s h),
      h2pre.trans h1pre_empty, h2cov_pCur, ⟨hFcov2, by rw [h2q, h1q]; exact hcov.2⟩, hP2, ?_⟩
    refine ⟨(by change OwnedBefore C i₀ off blocks b F2.proc; rw [h2p, h1p]; exact hinv.hown),
      (fun _ => hdisj2), ?_, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    intro Fs' hEq; cases hEq
    refine ⟨(fun q hq => hq_std q ((h2q.trans h1q).symm.trans hq)),
      (fun hqn => hqn_std ((h2q.trans h1q).symm.trans hqn)),
      (fun u hu => by
        rcases h1s_or with hseq | hsn
        · exact hs_std u ((h2s.trans hseq).symm.trans hu)
        · rw [h2s, hsn] at hu; cases hu),
      (by rw [h2pre, h1pre_empty]; exact Finset.empty_subset _),
      (fun ht0' => absurd ht0' ht_ne0),
      hnm1_std⟩

/-! ## Section 2: Single-Edge Triangular Step (`winInv_step_triD1`) -/

/-- Pure-kernel DP pool transition for a single triangular edge (`clean_h0`, `intLen C r = 1`, `isTriEdge`). -/
def poolStepTriD1 (tL_in : Bool) : JuncPool → List DP13
  | .std P13 => poolStepPlain13 0 true tL_in tL_in P13
  | .m1 P14 => poolStepA5FromM1 P14

/-- **2-Hop-Free Single-Edge Triangular Step (`winInv_step_triD1`):**
Handles BOTH `F = .std Fs` (with `Fs.sCur = none`) AND `F = .m1 Fm`, advancing
`WinInv ... t F → WinInv ... (t + 1) (.std F')` with ZERO 2-hop hypotheses! -/
theorem winInv_step_triD1 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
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
    refine ⟨F2, ⟨hFcov2, by rw [h2q, h1q]; rfl⟩, hP2,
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

/-! ## Section 3: Single-Interval `M1` (`merged1`) Step (`winInv_step_M1`) -/

/-- Exact pure-kernel DP pool transformation for `merged1` (`v6_post_pipeline.py:289-294`). -/
def poolStepM1Junc (tL_in is_first : Bool) (em_in : Nat) : JuncPool → List DP14
  | .m1 P14 => poolStepM1 false false (paretoMap DP13.leBool (fun d => (closeM1NonTri d).chargeXp 1) P14)
  | .std P13 =>
    let P1 := if !is_first && !tL_in then poolChargeXp13 1 P13 else P13
    poolStepM1 tL_in (em_in == 2) P1

/-- **Universal 2-Hop-Free Single-Interval `M1` Step (`winInv_step_M1`):**
Executes `merged1` from ALL THREE junction frontier constructors (`.std Fs`, `.m1 Fm`, AND
`.m1In Fmi`), advancing `WinInv ... t F → WinInv ... (t + 1) (.m1 F')` with ZERO 2-hop hypotheses! -/
theorem winInv_step_M1 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = true)
    {F : JuncFrontier M} {P : JuncPool} {tL_in is_first : Bool} {em_in : Nat}
    (hfirst : is_first = (t == 0))
    (hem2 : em_in = 2 ↔ ∃ Fmi, F = .m1In Fmi)
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in F)
    (hP : SoundJuncPool F P)
    (hinv : WinInv C nodeGeom r0 rule t F) :
    ∃ F' : M1OutFrontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) false (.m1 F') ∧
      SoundJuncPool (.m1 F') (.m1 (poolStepM1Junc tL_in is_first em_in P)) ∧
      WinInv C nodeGeom r0 rule (t + 1) (.m1 F') := by
  classical
  let blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
  let i₀ := winBaseIdx C r0 rule.la
  let off := winOffExt C r0 rule.la rule.nodes.length
  let b := blockOf rule.la t
  let r := cycShift (numIntervals_pos C) r0 t
  let iCur := deg3Idx C r
  let iNext := deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))
  let pNext := C.poly.v iNext
  have hl1 : intLen C r = 1 := (hg.hmatch t ht).2.2.2.2.1 hm1
  have hnt : ¬ isTriEdge M.X C iCur := (hg.hm1_nt t ht hm1).2.2
  have hb_lt : b < blocks.length := by
    dsimp only [blocks]; rw [ruleBlocks_length]
    by_cases h1 : rule.la = 1 <;> simp [b, blockOf, h1] <;> omega
  have hb1_eq : blockOf rule.la (t + 1) = b + 1 := by
    by_cases h1 : rule.la = 1 <;> simp [b, blockOf, h1]
  have hsh_b : shiftVert C i₀ (off b) = iCur := shiftVert_winOffExt_blockOf C r0 (by omega)
  have hstep_b : off (b + 1) = off b + 1 := by
    have := winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) ht
    rwa [hl1] at this
  have hnext_r : cycNext (numIntervals_pos C) r = cycShift (numIntervals_pos C) r0 (t + 1) := by
    dsimp only [r]; rw [cycNext_eq_cycShift_one, cycShift_add]
  have hnext_eq : C.poly.next iCur = iNext := by
    have h1 := intLen_eq_one_next_eq C r hl1
    rwa [cycShift_add] at h1
  have hpN_eq : C.poly.v (C.poly.next iCur) = pNext := congrArg C.poly.v hnext_eq
  have hiB_eq : deg3Idx C (cycNext (numIntervals_pos C) r) = iNext := congrArg (deg3Idx C) hnext_r
  have hpB_eq : C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r)) = pNext := congrArg C.poly.v hiB_eq
  have hprev_next : C.poly.prev iNext = iCur := by rw [← hnext_eq, C.poly.prev_next]
  have hsh_b1 : shiftVert C i₀ (off (b + 1)) = iNext := by
    rw [hstep_b, ← shiftVert_next, hsh_b, hnext_eq]
  have hpN_fut : pNext ∈ futureSelSet C i₀ off blocks b :=
    (mem_futureSelSet_iff ..).mpr ⟨C.mem_X _, b, hb_lt, .p1, le_rfl,
      by dsimp only [pNext]; rw [← hsh_b1, hstep_b]; exact RightEndpoint.p1 (by omega)⟩
  have hpN_fr := winInv_pNext_fresh hg hcf (by omega) hb_lt hcov hinv.hown
    (fun Fs hF => (hinv.hstd Fs hF).2.1)
    (fun Fm hF => let hm := hinv.hm1 Fm hF; ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.2.1⟩)
    (fun Fmi hF => (hinv.hm1In Fmi hF).1)
  -- Helper: finish `WinInv ... (t + 1) (.m1 F')` from any `F1 : M1OutFrontier M` after `m1OutCov_erase_futureSel`!
  have hfinish_m1 : ∀ (F1 : M1OutFrontier M) (P_out : List DP14),
      F1.proc = insert pNext (juncProc F) →
      (∀ w ∈ F1.preSet, w ∉ F1.proc) →
      (∀ q, F1.qLeft = some q →
        1 < blockOf rule.la (t + 1) ∧
        ∃ hbl : blockOf rule.la (t + 1) - 2 < blocks.length,
          LeftEndpoint C i₀ (off (blockOf rule.la (t + 1) - 2)) (off (blockOf rule.la (t + 1) - 1))
            (blocks[blockOf rule.la (t + 1) - 2]'hbl) .q0 q) →
      (F1.qLeft = none →
        blockOf rule.la (t + 1) ≤ 1 ∨
        ∃ hbl : blockOf rule.la (t + 1) - 2 < blocks.length,
          (blocks[blockOf rule.la (t + 1) - 2]'hbl).isAnc = false ∧
          (blocks[blockOf rule.la (t + 1) - 2]'hbl).tL = false) →
      (∀ w ∈ unitNbs M.X F1.pCur, w ≠ C.poly.v (C.poly.prev iNext) →
        ∀ x ∈ F1.proc, x ≠ F1.pCur → dist x w = 1 → w ∈ F1.preSet) →
      M1OutCov C F1 iNext →
      SoundPoolM1Out F1 P_out →
      ∃ F' : M1OutFrontier M,
        JuncCov C iNext false (.m1 F') ∧
        SoundJuncPool (.m1 F') (.m1 P_out) ∧
        WinInv C nodeGeom r0 rule (t + 1) (.m1 F') := by
    intro F1 P_out h1p h1pre_np h1qL h1qLn h1pre_inv hmcov1 hP1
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
    have hcov1_j : JuncCov C iNext false (.m1 F1) := ⟨hmcov1, rfl⟩
    have hpP1_not_fut : C.poly.v (C.poly.prev iNext) ∉ futureSelSet C i₀ off blocks (blockOf rule.la (t + 1)) :=
      winInv_pPrev_notMem_futureSel hg hcf (by omega)
    have hno_nb1 : ∀ v ∈ futureSelSet C i₀ off blocks (blockOf rule.la (t + 1)),
        ∀ x ∈ F1.proc, x ≠ F1.pCur → dist x v = 1 → v = F1.pCur ∨ F1.qLeft = some v ∨ v ∈ unitNbs M.X F1.pCur := by
      intro v hv x hx hne hdx
      exact Or.inr (Or.inr (winInv_proc_no_future_adj hg hcf (by omega) hcov1_j hown1
        (fun _ h => nomatch h) (fun _ h => nomatch h)
        (fun Fm' hF => by
          cases hF
          exact ⟨Nat.succ_pos t, by simpa using hl1, by simpa using hnt, h1qL, h1qLn⟩)
        (fun _ h => nomatch h) hv hx (by rwa [← hmcov1.hpCur]) hdx))
    obtain ⟨h2p, h2pc, h2qL, h2pre, hdisj2, hmcov2, hP2⟩ :=
      m1OutCov_erase_futureSel C hmcov1 hP1 (futureSelSet C i₀ off blocks (blockOf rule.la (t + 1))) hpP1_not_fut hno_nb1
    let F2 := eraseChargedM1Out F1 (futureSelSet C i₀ off blocks (blockOf rule.la (t + 1)))
    refine ⟨F2, ⟨hmcov2, rfl⟩, hP2,
      ⟨(by change OwnedBefore C i₀ off blocks (blockOf rule.la (t + 1)) F2.proc; rwa [h2p]),
       (fun _ => hdisj2), (fun _ h => nomatch h), ?_, (fun _ h => nomatch h)⟩⟩
    intro Fm' hEq; cases hEq
    refine ⟨Nat.succ_pos t, by simpa using hl1, by simpa using hnt,
      fun w hw => by rw [h2p]; exact h1pre_np w (h2pre ▸ hw),
      fun q hq => h1qL q (h2qL.symm.trans hq),
      fun hqn => h1qLn (h2qL.symm.trans hqn),
      fun w hw hne_pP x hx hne hdx => by
        rw [h2pre]; exact h1pre_inv w (by rwa [← h2pc]) hne_pP x (h2p ▸ hx) (by rwa [← h2pc]) hdx⟩
  cases F with
  | m1In Fmi =>
    cases P with
    | m1 _ => exact False.elim hP
    | std P13 =>
      have hem2_eq : em_in = 2 := hem2.mpr ⟨Fmi, rfl⟩
      have htL_true : tL_in = true := hcov.2
      obtain ⟨_, hpN_not_ch, hqSel_ep⟩ := hinv.hm1In Fmi rfl
      let Sw : Finset Plane := unitNbs M.X pNext ∩ Fmi.charged
      have hSw_ch : ∀ w ∈ Sw, w ∉ insert pNext Fmi.proc ∧ w ∈ Fmi.charged := by
        intro w hw
        obtain ⟨hnb, hch⟩ := Finset.mem_inter.mp hw
        refine ⟨?_, hch⟩
        rw [Finset.mem_insert]; push Not
        refine ⟨fun h => by have hd := (Finset.mem_filter.mp hnb).2; rw [h, dist_self] at hd; norm_num at hd,
          fun hmem => Fmi.hp_not_ch ?_⟩
        have hEq := hpN_fr.2.2 w hmem (by rw [hpN_eq, dist_comm]; exact (Finset.mem_filter.mp hnb).2)
        rwa [hcov.1.hpCur, ← hEq]
      have hpB_ext : unitNbs M.X pNext ∩ (Fmi.charged \ Sw) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv; obtain ⟨hnb, hsd⟩ := Finset.mem_inter.mp hv
        exact (Finset.mem_sdiff.mp hsd).2 (Finset.mem_inter.mpr ⟨hnb, (Finset.mem_sdiff.mp hsd).1⟩)
      obtain ⟨F1, h1p, _, h1pc, h1qL, h1pre, hmcov1, hP1⟩ :=
        outer_stepM1_fromM1In_wB_cov C r hl1 hnt hcov.1 hP
          (by rw [hpB_eq, ← hpN_eq]; exact hpN_fr.1)
          (by rw [hpB_eq, ← hpN_eq]; exact hpN_not_ch)
          (fun x hx hd => by rw [hcov.1.hpCur]; exact hpN_fr.2.2 x hx (by rw [hpN_eq, ← hpB_eq]; exact hd))
          Sw (by rw [hpB_eq]; exact Finset.inter_subset_left)
          (by rw [hpB_eq]; exact hSw_ch)
          (by rw [hpB_eq]; exact hpB_ext)
      have hP1' : SoundPoolM1Out F1 (poolStepM1Junc tL_in is_first em_in (.std P13)) := by
        unfold poolStepM1Junc; simp only [htL_true, hem2_eq, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]; exact hP1
      refine hfinish_m1 F1 _ (by dsimp only [juncProc]; rw [h1p, hpB_eq])
        (fun w hw => by
          rw [h1pre] at hw; rw [h1p, hpB_eq]; exact (hSw_ch w hw).1)
        (fun q hq => by
          rw [h1qL, Option.some.injEq] at hq; subst hq
          obtain ⟨hb_pos, hbl, hep⟩ := hqSel_ep
          refine ⟨by omega, by omega, ?_⟩
          have heq1 : blockOf rule.la (t + 1) - 2 = b - 1 := by omega
          have heq2 : blockOf rule.la (t + 1) - 1 = b := by omega
          simpa [heq1, heq2, b, blocks, i₀, off] using hep)
        (fun hqn => by rw [h1qL] at hqn; cases hqn)
        (fun w hw hne_pP x hx hne hdx => ?_)
        (by rw [← hiB_eq]; exact hmcov1) hP1'
      rw [h1p] at hx
      have hx_old : x ∈ Fmi.proc := (Finset.mem_insert.mp hx).resolve_left (by rwa [← h1pc])
      have hdwN : dist pNext w = 1 := by
        have := (Finset.mem_filter.mp hw).2; rwa [h1pc, hpB_eq] at this
      have hw_not_pCur : w ≠ Fmi.pCur := by
        rw [hcov.1.hpCur]; change w ≠ C.poly.v iCur; rwa [← hprev_next]
      have hw_not_nb_pCur : w ∉ unitNbs M.X Fmi.pCur := fun hnb => by
        have hd1 : dist (C.poly.v iCur) w = 1 := by rw [← hcov.1.hpCur]; exact (Finset.mem_filter.mp hnb).2
        exact hnt ((isTriEdge_iff_exists_common_nb C iCur).mpr
          ⟨w, (Finset.mem_filter.mp hw).1, hd1, by rwa [hnext_eq]⟩)
      have hx_ne_pCur : x ≠ Fmi.pCur := fun h => hw_not_nb_pCur
        (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, by rwa [← h]⟩)
      have hmem := hcov.1.hcov_inner x hx_old hx_ne_pCur (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, hdx⟩)
      rcases Finset.mem_union.mp hmem with hL | hR
      · simp only [Finset.mem_insert] at hL
        rcases hL with rfl | rfl | hch
        · exact absurd rfl hw_not_pCur
        · exfalso
          have hdq : dist (C.poly.v iCur) Fmi.qSel = 1 := by
            rw [hcov.1.hq_tri.2]
            have := (qInt_dists (C.edge_dist_one (C.poly.prev iCur))).2
            rwa [C.poly.next_prev] at this
          exact hw_not_nb_pCur (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, by rwa [hcov.1.hpCur]⟩)
        · rw [h1pre]; exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, hdwN⟩, hch⟩
      · exact absurd hR hw_not_nb_pCur
  | std Fs =>
    cases P with
    | m1 _ => exact False.elim hP
    | std P13 =>
      have hem2_ne : em_in ≠ 2 := fun h => by obtain ⟨Fmi, hEq⟩ := hem2.mp h; cases hEq
      have hem2_b : (em_in == 2) = false := beq_false_of_ne hem2_ne
      obtain ⟨hq_std, hqn_std, hs_std, hpre_std, hfirst_std, _⟩ := hinv.hstd Fs rfl
      have hch_d : Disjoint Fs.charged (futureSelSet C i₀ off blocks b) := hinv.hch_disj (fun _ h => by cases h)
      -- Step A: optional `poolChargeXp13 1` when `!is_first && !tL_in`, establishing `F1.preSet = ∅`
      -- and `unitNbs M.X F1.pCur ⊆ insert pNext (F1.charged ∪ F1.deferred)`!
      let P1 : List DP13 := if !is_first && !tL_in then poolChargeXp13 1 P13 else P13
      have hStepA : ∃ F1 : Frontier M,
          F1.proc = Fs.proc ∧ F1.pCur = Fs.pCur ∧ F1.qCur = Fs.qCur ∧ F1.sCur = Fs.sCur ∧
          F1.preSet = ∅ ∧
          Disjoint F1.charged (futureSelSet C i₀ off blocks b) ∧
          unitNbs M.X F1.pCur ⊆ insert pNext (F1.charged ∪ F1.deferred) ∧
          FrontierCov C F1 iCur ∧ SoundPool13 F1 P1 := by
        by_cases hch_flag : (!is_first && !tL_in) = true
        · have htLf : tL_in = false := by cases is_first <;> cases tL_in <;> simp at hch_flag ⊢
          let E : Finset Plane := unitNbs M.X Fs.pCur \ (Fs.charged ∪ Fs.deferred ∪ futureSelSet C i₀ off blocks b)
          obtain ⟨w0, _, _, _, _, hw0_nbs⟩ := deg3_exists_unique_intNb C iCur (deg3Idx_deg C r)
          have hE_sub : E ⊆ unitNbs M.X Fs.pCur \ (Fs.charged ∪ Fs.deferred) := fun v hv => by
            obtain ⟨hnb, hnu⟩ := Finset.mem_sdiff.mp hv
            exact Finset.mem_sdiff.mpr ⟨hnb, fun h => hnu (Finset.mem_union_left _ h)⟩
          have hE_card : E.card ≤ 1 := by
            have hE_w0 : E ⊆ {w0} := by
              intro v hv
              obtain ⟨hnb, hnu⟩ := Finset.mem_sdiff.mp hv
              rw [Finset.mem_union, Finset.mem_union] at hnu; push Not at hnu
              rw [hcov.1.hpCur, hw0_nbs] at hnb
              simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
              rcases hnb with rfl | rfl | rfl
              · exact absurd hcov.1.hpPrev_ch hnu.1.1
              · exact absurd (by simpa [pNext, ← hnext_eq] using hpN_fut) hnu.2
              · exact Finset.mem_singleton_self _
            exact le_trans (Finset.card_le_card hE_w0) (by simp)
          obtain ⟨F1, h1p, h1ch, h1pc, h1q, h1s, h1pre, hFcov1, hP1⟩ :=
            outer_chargeXp_cov C hcov.1 hP E hE_sub 1 hE_card
          refine ⟨F1, h1p, h1pc, h1q, h1s, ?_, ?_, ?_, hFcov1, by simpa [P1, hch_flag] using hP1⟩
          · rw [h1pre, Finset.sdiff_eq_empty_iff_subset]; exact hpre_std
          · rw [h1ch, Finset.disjoint_union_left]
            exact ⟨hch_d, Finset.disjoint_left.mpr fun v hv => by
              have hnu := (Finset.mem_sdiff.mp hv).2
              rw [Finset.mem_union, Finset.mem_union] at hnu; push Not at hnu; exact hnu.2⟩
          · intro v hv
            by_cases hvpN : v = pNext
            · exact hvpN ▸ Finset.mem_insert_self _ _
            · refine Finset.mem_insert_of_mem ?_
              by_cases hcd : v ∈ Fs.charged ∪ Fs.deferred
              · rcases Finset.mem_union.mp hcd with hc | hd
                · exact Finset.mem_union_left _ (by rw [h1ch]; exact Finset.mem_union_left _ hc)
                · exact Finset.mem_union_right _ (by
                    rcases (mem_deferred_iff Fs v).mp hd with rfl | hq | hs
                    · exact (mem_deferred_iff F1 _).mpr (Or.inl h1pc.symm)
                    · exact (mem_deferred_iff F1 _).mpr (Or.inr (Or.inl (h1q.trans hq)))
                    · exact (mem_deferred_iff F1 _).mpr (Or.inr (Or.inr (h1s.trans hs))))
              · have hv_nfut : v ∉ futureSelSet C i₀ off blocks b :=
                  winInv_w0_notMem_futureSel hg hcf ht hnt
                    (by rw [← hcov.1.hpCur, ← h1pc]; exact hv) (by rwa [hnext_eq])
                exact Finset.mem_union_left _ (by
                  rw [h1ch]; exact Finset.mem_union_right _
                    (Finset.mem_sdiff.mpr ⟨by rwa [← h1pc], by rw [Finset.mem_union]; push Not; exact ⟨hcd, hv_nfut⟩⟩))
        · have hcov_pCur : unitNbs M.X Fs.pCur ⊆ insert pNext (Fs.charged ∪ Fs.deferred) := by
            have hor : is_first = true ∨ tL_in = true := by
              cases is_first <;> cases tL_in <;> simp at hch_flag ⊢
            rcases hor with hf | htLT
            · have ht0' : t = 0 := by rw [hf] at hfirst; exact beq_iff_eq.mp hfirst.symm
              have hnt0 : ¬ isTriEdge M.X C (deg3Idx C r0) := by simpa [iCur, r, ht0', cycShift_zero] using hnt
              have := hfirst_std ht0' hnt0
              rw [← hpN_eq]; simpa [iCur, r, ht0', cycShift_zero] using this
            · obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (hcov.2.trans htLT)
              obtain ⟨htri_in, hqe⟩ := hcov.1.hq_tri q hq
              have hti := deg3_unitNbs_of_tri_in C iCur (deg3Idx_deg C r) htri_in
              intro v hv
              rw [hcov.1.hpCur, hti.2.2.2.2] at hv
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl | rfl
              · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hcov.1.hpPrev_ch)
              · rw [hpN_eq]; exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
                  (by rw [← hqe]; exact (mem_deferred_iff Fs q).mpr (Or.inr (Or.inl hq))))
          have hpre_em : Fs.preSet = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro v hv
            obtain ⟨hnb, hnu⟩ := Finset.mem_sdiff.mp (hpre_std hv)
            rw [Finset.mem_union, Finset.mem_union] at hnu; push Not at hnu
            rcases Finset.mem_insert.mp (hcov_pCur hnb) with rfl | hcd
            · exact hnu.2 hpN_fut
            · rcases Finset.mem_union.mp hcd with hc | hd
              · exact hnu.1.1 hc
              · exact hnu.1.2 hd
          refine ⟨Fs, rfl, rfl, rfl, rfl, hpre_em, hch_d, hcov_pCur, hcov.1, ?_⟩
          simp only [P1, hch_flag]; exact hP
      obtain ⟨F1, h1p, h1pc, h1q, h1s, h1pre, h1ch_d, h1cov_pCur, hFcov1, hP1⟩ := hStepA
      have hcov1 : JuncCov C iCur tL_in (.std F1) := ⟨hFcov1, by rw [h1q]; exact hcov.2⟩
      obtain ⟨F2, h2pre_np, h2pre_in, h2spec, hcov2, hP2⟩ :=
        outer_stepM1_junc_wB_cov C r hl1 hnt hcov1 (P := .std P1) hP1
          (fun Fs' hEq => by
            cases hEq
            refine ⟨by rw [h1p, hpB_eq, ← hpN_eq]; exact hpN_fr.1,
              Finset.disjoint_right.mp h1ch_d (by rw [hpB_eq]; exact hpN_fut),
              fun x hx hd => by rw [h1pc, hcov.1.hpCur]; exact hpN_fr.2.2 x (by dsimp only [juncProc]; rw [← h1p]; exact hx) (by rw [hpN_eq, ← hpB_eq]; exact hd),
              fun u hu heq => hs_std u (h1s.symm.trans hu) (by rw [heq, hpB_eq]; exact hpN_fut),
              by rw [hpB_eq]; exact h1cov_pCur⟩)
          (fun _ h => nomatch h) (fun _ h => nomatch h)
      obtain ⟨h2p, h2qL, _, _⟩ := h2spec
      have hP2' : SoundPoolM1Out F2 (poolStepM1Junc tL_in is_first em_in (.std P13)) := by
        unfold poolStepM1Junc; rw [hem2_b]; exact hP2
      refine hfinish_m1 F2 _ (by dsimp only [juncProc]; rw [h2p, hpB_eq, h1p])
        h2pre_np
        (fun q hq => by
          obtain ⟨hb_pos, hbl, hep⟩ := hq_std q (h1q.symm.trans (h2qL.symm.trans hq))
          refine ⟨by omega, by omega, ?_⟩
          have heq1 : blockOf rule.la (t + 1) - 2 = b - 1 := by omega
          have heq2 : blockOf rule.la (t + 1) - 1 = b := by omega
          simpa [heq1, heq2, b, blocks, i₀, off] using hep)
        (fun hqn => by
          rcases hqn_std (h1q.symm.trans (h2qL.symm.trans hqn)) with hb0 | ⟨hbl, hna, htLf⟩
          · left; omega
          · right
            have heq1 : blockOf rule.la (t + 1) - 2 = b - 1 := by omega
            refine ⟨by omega, ?_, ?_⟩
            · simpa [heq1, b, blocks] using hna
            · simpa [heq1, b, blocks] using htLf)
        (fun w hw hne_pP x hx hne hdx => ?_)
        (by rw [← hiB_eq]; exact hcov2.1) hP2'
      rw [h2p] at hx
      have hx_old : x ∈ F1.proc := (Finset.mem_insert.mp hx).resolve_left (by rwa [← hcov2.1.hpCur])
      have hdwN : dist pNext w = 1 := by
        have := (Finset.mem_filter.mp hw).2; rwa [hcov2.1.hpCur, hpB_eq] at this
      have hw_not_pCur : w ≠ F1.pCur := by
        rw [hFcov1.hpCur, ← hprev_next]; exact hne_pP
      have hw_not_nb_pCur : w ∉ unitNbs M.X F1.pCur := fun hnb => by
        have hd1 : dist (C.poly.v iCur) w = 1 := by rw [← hFcov1.hpCur]; exact (Finset.mem_filter.mp hnb).2
        exact hnt ((isTriEdge_iff_exists_common_nb C iCur).mpr
          ⟨w, (Finset.mem_filter.mp hw).1, hd1, by rwa [hnext_eq]⟩)
      have hx_ne_pCur : x ≠ F1.pCur := fun h => hw_not_nb_pCur
        (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, by rwa [← h]⟩)
      have hmem := hFcov1.hcov_inner x hx_old hx_ne_pCur (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, hdx⟩)
      rw [h1pre, Finset.union_empty] at hmem
      have hw_in_ch0 : w ∈ (match F1.sCur with | some u => insert u F1.charged | none => F1.charged) := by
        rcases Finset.mem_union.mp hmem with hc | hd
        · cases F1.sCur <;> simp [hc]
        · rcases (mem_deferred_iff F1 w).mp hd with rfl | hq | hs
          · exact absurd rfl hw_not_pCur
          · exfalso
            obtain ⟨_, hqe⟩ := hFcov1.hq_tri w hq
            have hdwA : dist (C.poly.v iCur) w = 1 := by
              rw [hqe]
              have := (qInt_dists (C.edge_dist_one (C.poly.prev iCur))).2
              rwa [C.poly.next_prev] at this
            exact hw_not_nb_pCur (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, by rwa [hFcov1.hpCur]⟩)
          · simp [hs]
      exact (h2pre_in w hw).1 F1 rfl hw_in_ch0
  | m1 Fm =>
    cases P with
    | std _ => exact False.elim hP
    | m1 P14 =>
      obtain ⟨ht_pos, hl1_prev, hnt_prev, _, _, _, _⟩ := hinv.hm1 Fm rfl
      have hch_d : Disjoint Fm.charged (futureSelSet C i₀ off blocks b) := hinv.hch_disj (fun _ h => by cases h)
      have hwA_fr := winInv_m1_wB_fresh hg hcf (by omega) hcov.1 hinv
      obtain ⟨F2, h2pre_np, h2pre_in, h2spec, hcov2, hP2⟩ :=
        outer_stepM1_junc_wB_cov C r hl1 hnt hcov hP
          (fun _ h => nomatch h)
          (fun Fm' hEq => by
            cases hEq
            refine ⟨fun wA hwA_nb hwA_ne_pP hwA_ne_pN => ?_,
              fun x hx hd => by rw [hcov.1.hpCur]; exact hpN_fr.2.2 x hx hd,
              by rw [hpB_eq, ← hpN_eq]; exact hpN_fr.1,
              Finset.disjoint_right.mp hch_d (by rw [hpB_eq]; exact hpN_fut),
              fun q hq => by rw [hpB_eq, ← hpN_eq]; exact (hpN_fr.2.1 Fm rfl q hq).1⟩
            obtain ⟨h1, h2⟩ := hwA_fr wA hwA_nb hwA_ne_pP
            exact ⟨h1, h2, by rw [hpB_eq, ← hpN_eq]; exact hwA_ne_pN⟩)
          (fun _ h => nomatch h)
      obtain ⟨h2p, h2qL, _, _, _, _⟩ := h2spec
      refine hfinish_m1 F2 _ (by dsimp only [juncProc]; rw [h2p, hpB_eq])
        h2pre_np
        (fun _ hq => by rw [h2qL] at hq; cases hq)
        (fun _ => ?_)
        (fun w hw hne_pP x hx hne hdx => ?_)
        (by rw [← hiB_eq]; exact hcov2.1) hP2
      · right
        have hbm_lt : blockOf rule.la (t + 1) - 2 < blocks.length := by omega
        have hbm_eq : blockOf rule.la (t - 1) = blockOf rule.la (t + 1) - 2 := by
          by_cases h1 : rule.la = 1 <;> simp [blockOf, h1]; omega
        have hget_m := ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes (t := t - 1) (by omega)
        simp only [hbm_eq] at hget_m
        refine ⟨hbm_lt, by rw [hget_m]; exact (hg.hmatch (t - 1) (by omega)).1, ?_⟩
        by_contra htLT
        have htr_in := ruleWindowGeom_tri_of_tL hg hbm_lt (Or.inl (Bool.eq_true_of_not_eq_false htLT))
        dsimp only at htr_in
        have hidx : blockOf rule.la (t + 1) - 2 + 1 = b := by
          by_cases h1 : rule.la = 1 <;> simp [b, blockOf, h1]; omega
        rw [hidx, hsh_b] at htr_in
        have hprev_eq : C.poly.prev iCur = deg3Idx C (cycShift (numIntervals_pos C) r0 (t - 1)) := by
          dsimp only [iCur, r]
          have h1 := intLen_eq_one_next_eq C (cycShift (numIntervals_pos C) r0 (t - 1)) hl1_prev
          rw [cycShift_add, show t - 1 + 1 = t by omega] at h1; rw [← h1, C.poly.prev_next]
        rw [hprev_eq] at htr_in; exact hnt_prev htr_in
      · rw [h2p] at hx
        have hx_old : x ∈ Fm.proc := (Finset.mem_insert.mp hx).resolve_left (by rwa [← hcov2.1.hpCur])
        have hdwN : dist pNext w = 1 := by
          have := (Finset.mem_filter.mp hw).2; rwa [hcov2.1.hpCur, hpB_eq] at this
        have hw_not_pCur : w ≠ Fm.pCur := by
          rw [hcov.1.hpCur]; change w ≠ C.poly.v iCur; rwa [← hprev_next]
        have hw_not_nb_pCur : w ∉ unitNbs M.X Fm.pCur := fun hnb => by
          have hd1 : dist (C.poly.v iCur) w = 1 := by rw [← hcov.1.hpCur]; exact (Finset.mem_filter.mp hnb).2
          exact hnt ((isTriEdge_iff_exists_common_nb C iCur).mpr
            ⟨w, (Finset.mem_filter.mp hw).1, hd1, by rwa [hnext_eq]⟩)
        have hx_ne_pCur : x ≠ Fm.pCur := fun h => hw_not_nb_pCur
          (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, by rwa [← h]⟩)
        have hmem := hcov.1.hcov_inner x hx_old hx_ne_pCur (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, hdx⟩)
        rcases Finset.mem_union.mp hmem with hL | hR
        · rcases Finset.mem_insert.mp hL with rfl | hins
          · exact absurd rfl hw_not_pCur
          · exact (h2pre_in w hw).2 Fm rfl hins
        · exact absurd hR hw_not_nb_pCur

end Erdos1066.Lower19_72.OuterWindowTrans
