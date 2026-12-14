module

public import Erdos1066.Lower19_72_OuterRuleSound_Exits
import all Erdos1066.Lower19_72_OuterV10SubExec2
import all Erdos1066.Lower19_72_OuterV10ExecWin
import all Erdos1066.Lower19_72_OuterRuleSound_SharedM1

@[expose] public section

set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Step 5 (helper): V2 left-open executors for the `m5i` corner family

`WinInv3V2` / `JuncCovV2` / `SoundJuncPoolV2` versions of the frozen `OuterV10SubExec2`
left-side `m5i` runners (`m5i_left_open_std_v2`, `m5i_left_open_m1_v2`), together with the
`SharedEntryPayloadV2`-preserving standard pre-body preparation
(`winInv3V2_prep_nonM1_std`) and the small flank-membership geometry lemmas used by the
`m5i` step (`m5i_shared_mem_U0`, `m5i_sel_mem_U0`, `m5i_shared_exit_mem_U`).
-/

namespace Erdos1066.Lower19_72.OuterRuleSound

section PrepV2

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.GeomBook
open Erdos1066.Lower19_72.GeomPentagon
open Erdos1066.Lower19_72.ConeChord
open Erdos1066.Lower19_72.OuterModel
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
open Erdos1066.Lower19_72.OuterRunBridge
open Erdos1066.Lower19_72.OuterRunFix
open Erdos1066.Lower19_72.OuterGeomBridge
open Erdos1066.Lower19_72.OuterWindowExec
open Erdos1066.Lower19_72.OuterWindowSteps
open Erdos1066.Lower19_72.OuterWindowTrans
open Erdos1066.Lower19_72.OuterStripRun
open Erdos1066.Lower19_72.OuterStripExec
open Erdos1066.Lower19_72.OuterDispatch
open Erdos1066.Lower19_72.OuterMidCorner
open Erdos1066.Lower19_72.OuterCrossJunc
open Erdos1066.Lower19_72.OuterPentagonCredits
open Erdos1066.Lower19_72.OuterTurnBridge
open Erdos1066.Lower19_72.OuterGeomDischarge
open Erdos1066.Lower19_72.OuterMntiM1Geom
open Erdos1066.Lower19_72.OuterNodeSpec
open Erdos1066.Lower19_72.OuterClassifyFine
open Erdos1066.Lower19_72.OuterIntraSep
open Erdos1066.Lower19_72.OuterCleanRun
open Erdos1066.Lower19_72.OuterCleanV10
open Erdos1066.Lower19_72.OuterMergedT
open Erdos1066.Lower19_72.OuterMergedTExec
open Erdos1066.Lower19_72.OuterMntiExec
open Erdos1066.Lower19_72.OuterV10Geom
open Erdos1066.Lower19_72.OuterV10Exact
open Erdos1066.Lower19_72.OuterV10Traj
open Erdos1066.Lower19_72.OuterV10Exec
open Erdos1066.Lower19_72.OuterV10ExecRun
open Erdos1066.Lower19_72.OuterV10Corners
open Erdos1066.Lower19_72.OuterV10CornerCompose
open Erdos1066.Lower19_72.OuterWinInv3
open Erdos1066.Lower19_72.OuterClassifyBase
open Erdos1066.Lower19_72.CertCheck
open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPRun (DP10 State10 RunFrontier SoundDP10 RunColStep insOpt insOpt_subset notMem_insOpt colNextProc colNextCharged colFlanks)
open Erdos1066.Lower19_72.DPM1
open Erdos1066.Lower19_72.DPBridge
open Erdos1066.Lower19_72.DPCorner
open Erdos1066.Lower19_72.DPRuleCheck hiding poolCloseS13
open Erdos1066.Lower19_72.DPEval
open Erdos1066.Lower19_72.CertRuleBase
open Erdos1066.Lower19_72.OuterV10ExecWin

/-- **`SharedEntryPayloadV2`-preserving standard pre-body preparation on `WinInv3V2`.** -/
theorem winInv3V2_prep_nonM1_std {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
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
    {pid_in : ℕ} (hinv : WinInv3V2 C nodeGeom r0 rule pid_in em_in t (.std Fs)) :
    ∃ F' : Frontier M,
      F'.proc = Fs.proc ∧ F'.pCur = Fs.pCur ∧ F'.qCur = Fs.qCur ∧
      (F'.sCur = Fs.sCur ∨ F'.sCur = none) ∧
      (em_in ≠ 1 → F'.sCur = none) ∧
      (t = 0 → F'.sCur = none) ∧
      F'.qCur.isSome = tL_in ∧
      SharedEntryPayloadV2 C (cycShift (numIntervals_pos C) r0 t) F' ∧
      SoundPool13 F' (poolPrepNonM1 tL_in t0_cur is_first em_in P) ∧
      PreBodyStd C nodeGeom r0 rule t F' := by
  classical
  have hem2 : em_in ≠ 2 := fun h2 => by
    obtain ⟨_, hEq⟩ := hinv.hm1In_iff.mpr ⟨h2, fun _ h => nomatch h⟩; cases hEq
  have hinv2 : WinInv2 C nodeGeom r0 rule em_in t (.std Fs) :=
    { hinv := hinv.hinv.toWinInv_std
      hs_of_ne1 := hinv.hs_of_ne1
      hm1In_iff := ⟨fun h => absurd h hem2, fun ⟨_, h⟩ => nomatch h⟩
      hs_first := hinv.hs_first }
  have hsh0 : SharedEntryPayloadV2 C (cycShift (numIntervals_pos C) r0 t) Fs := hinv.hs_shared ht
  by_cases ht0' : t = 0
  · have hf : is_first = true := by rw [hfirst, ht0']; rfl
    have hs : Fs.sCur = none := hinv2.hs_first ht0' Fs rfl
    obtain ⟨hpre, hpc⟩ := winInv_first_prepared hg ht ht0' hnm1 hcov hinv2.hinv
    refine ⟨Fs, rfl, rfl, rfl, Or.inl rfl, fun _ => hs, fun _ => hs, hcov.2, hsh0, ?_,
      preBodyStd_of_winInv_prepared hg hcf ht hnm1 hcov hinv2.hinv hpre hpc⟩
    simpa [poolPrepNonM1, hf] using hP
  · by_cases hem1 : em_in ≠ 1
    · obtain ⟨F', h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
        winInv2_prep_nonM1_std hg hcf ht hnm1 ht0_eq hfirst hcov hP hinv2
      have hsn : F'.sCur = none := h4 hem1
      exact ⟨F', h1, h2, h3, Or.inr hsn, h4, h5, h6, sharedEntryPayloadV2_of_none hsn, h7, h8⟩
    · have hem_eq : em_in = 1 := by omega
      have hf_false : is_first = false := by rw [hfirst]; simpa using ht0'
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
      obtain ⟨hq_std, hqn_std, hs_std, hpre_std, _, hnm1_std⟩ := hinv2.hinv.hstd Fs rfl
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
        · rw [hf_false] at hf; cases hf
        · obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (hcov.2.trans htL)
          obtain ⟨htri_in, hqe⟩ := hcov.1.hq_tri q hq
          have hti := deg3_unitNbs_of_tri_in C iCur (deg3Idx_deg C r) htri_in
          rw [hcov.1.hpCur, hti.2.2.2.2] at hnb
          simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
          rcases hnb with rfl | rfl | rfl
          · exact hv_nch hcov.1.hpPrev_ch
          · exact hv_nfut hpN_fut
          · exact hv_ndef (by rw [← hqe]; exact (mem_frontierDeferred_ew Fs q).mpr (Or.inr (Or.inl hq)))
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
          · rcases (mem_frontierDeferred_ew F1 v).mp hd1 with rfl | hq1 | hs1
            · exact hnu.1.2 ((mem_frontierDeferred_ew Fs _).mpr (Or.inl h1pc))
            · exact hnu.1.2 ((mem_frontierDeferred_ew Fs _).mpr (Or.inr (Or.inl (h1q.symm.trans hq1))))
            · rcases h1s_or with hseq | hsn
              · exact hnu.1.2 ((mem_frontierDeferred_ew Fs _).mpr (Or.inr (Or.inr (hseq.symm.trans hs1))))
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
      obtain ⟨F1, h1p, h1pc, h1q, h1s_or, _, h1pre, h1cov_pCur, hcov1, hP1⟩ :=
        outer_prepNonM1_std_cov C (em_in := em_in) hcov hP hE_ex
      have h1pre_empty : F1.preSet = ∅ := by
        by_cases hall : is_first = false ∧ tL_in = false ∧ t0_cur = false
        · exact h1pre (Or.inr hall)
        · apply h1pre; left; apply hpre_empty_of_cover
          cases is_first <;> cases tL_in <;> cases t0_cur <;> simp at hall ⊢
      have hown1 : OwnedBefore C i₀ off blocks b F1.proc := by rw [h1p]; exact hinv2.hinv.hown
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
      have h2cov_pCur : (nodeGeom (rule.nodes[t]'ht)).t0 = false →
          unitNbs M.X F2.pCur ⊆ insert (C.poly.v (C.poly.next iCur)) (F2.charged ∪ F2.deferred) := by
        intro ht0f' v hv
        have ht0f : t0_cur = false := ht0_eq.trans ht0f'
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
            · exact Finset.mem_union_right _ (by rw [← hqe]; exact (mem_frontierDeferred_ew F2 q).mpr (Or.inr (Or.inl hq)))
          | false =>
            have h1mem := h1cov_pCur ⟨hf_false, htL, ht0f⟩ (by rwa [← h2pc])
            rcases Finset.mem_insert.mp h1mem with rfl | hcd
            · exact absurd rfl hvpN
            · rcases Finset.mem_union.mp hcd with hc1 | hd1
              · have hnt : ¬ isTriEdge M.X C iCur := (hg.hmatch t ht).2.2.2.2.2.2.1 ht0f' hnm1
                have hv_nfut : v ∉ futureSelSet C i₀ off blocks b :=
                  winInv_w0_notMem_futureSel hg hcf ht hnt (by rw [← hFcov2.hpCur]; exact hv) hvpN
                exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hc1, hv_nfut⟩)
              · exact Finset.mem_union_right _ (by
                  rcases (mem_frontierDeferred_ew F1 v).mp hd1 with rfl | hq1 | hs1
                  · exact (mem_frontierDeferred_ew F2 _).mpr (Or.inl h2pc.symm)
                  · exact (mem_frontierDeferred_ew F2 _).mpr (Or.inr (Or.inl (h2q.trans hq1)))
                  · exact (mem_frontierDeferred_ew F2 _).mpr (Or.inr (Or.inr (h2s.trans hs1))))
      have h2win : WinInv C nodeGeom r0 rule t (.std F2) := by
        refine ⟨(by change OwnedBefore C i₀ off blocks b F2.proc; rw [h2p, h1p]; exact hinv2.hinv.hown),
          (fun _ => hdisj2), ?_, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
        intro Fs' hEq; cases hEq
        refine ⟨(fun q hq => hq_std q ((h2q.trans h1q).symm.trans hq)),
          (fun hqn => hqn_std ((h2q.trans h1q).symm.trans hqn)),
          (fun u hu => by
            rcases h1s_or with hseq | hsn
            · exact hs_std u ((h2s.trans hseq).symm.trans hu)
            · rw [h2s, hsn] at hu; cases hu),
          (by rw [h2pre, h1pre_empty]; exact Finset.empty_subset _),
          (fun h => absurd h ht0'),
          hnm1_std⟩
      have h2s_or : F2.sCur = Fs.sCur ∨ F2.sCur = none := by rw [h2s]; exact h1s_or
      have hsh2 : SharedEntryPayloadV2 C r F2 := by
        intro u hu
        rcases h2s_or with hseq | hsn
        · exact hsh0 u (hseq.symm.trans hu)
        · rw [hsn] at hu; cases hu
      refine ⟨F2, h2p.trans h1p, h2pc.trans h1pc, h2q.trans h1q, h2s_or,
        fun h => absurd hem_eq h, fun h => absurd h ht0', by rw [h2q, h1q]; exact hcov.2, hsh2,
        hP2, preBodyStd_of_winInv_prepared hg hcf ht hnm1 (tL_in := tL_in)
          ⟨hFcov2, by rw [h2q, h1q]; exact hcov.2⟩
          h2win (h2pre.trans h1pre_empty) h2cov_pCur⟩


end PrepV2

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

section M5iExecV2

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}

/-- Reflection of `p` through a unit neighbour `q` lies at distance `2`. -/
private lemma dist_two_of_reflect {p q u v : Plane} (hq : q = p + v) (hu : u = q + v)
    (h1 : dist p q = 1) : dist p u = 2 := by
  have h2 : u - p = (2 : ℝ) • (q - p) := by rw [hu, hq, two_smul]; abel
  rw [dist_comm, dist_eq_norm, h2, norm_smul, ← dist_eq_norm, dist_comm, h1]; norm_num

/-- A `SharedEntryPayloadV2` flank point lies in the first left sub-strip column of `m5i`
(for `L4 = 1` it is at distance `2` from the corner `p_2`, hence differs from `u5`). -/
lemma m5i_shared_mem_U0 {r : Fin (numIntervals C)} {L4 R4 : ℕ} (hL4 : 1 ≤ L4) {u5 : Plane}
    (d : M5CornerData C r L4 u5) (ctxL : SubStripCtx C r 0 L4) (ctxR : SubStripCtx C r L4 R4)
    (hM5ctx : M5iSubCtx C r L4 R4 u5 ctxL ctxR) {v : Plane}
    (hv_up : v ∈ apexUpper C r 0)
    (hv_rep : v = intApex C r 1 + uVec (walkAngle C (deg3Idx C r) 1 + 2 * Real.pi / 3)) :
    v ∈ ctxL.U ⟨0, by omega⟩ := by
  have hU0e := hM5ctx.2.2.1 ⟨0, by omega⟩
  dsimp only at hU0e
  rw [hU0e]
  split_ifs with h1
  · rw [v10Upper_succ]; exact hv_up
  · rw [v10Upper_succ]
    refine Finset.mem_erase.mpr ⟨fun he => ?_, hv_up⟩
    have hq : ivQ C r 1 = ivP C r 2 + uVec (walkAngle C (deg3Idx C r) 1 + 2 * Real.pi / 3) :=
      qInt_eq_add_uVec_right (edge_uVec_eq C (deg3Idx C r) 1)
    have h2 := dist_two_of_reflect hq hv_rep (ivQ_dists C r 1).2
    have hu5 : u5 ∈ unitNbs M.X (ivP C r (L4 + 1)) := by rw [d.hnbs]; simp
    rw [show L4 + 1 = 2 by omega] at hu5
    have h1' := (Finset.mem_filter.mp hu5).2
    rw [he] at h2; linarith

/-- A selected `M1` corner slot (`cornerUpperR_gen` of the preceding `M1` interval) lying in
`apexUpper C r 0` lies in the first left sub-strip column of `m5i`. -/
lemma m5i_sel_mem_U0 {r rM1 : Fin (numIntervals C)} {L4 R4 : ℕ} (hL4 : 1 ≤ L4) {u5 : Plane}
    (d : M5CornerData C r L4 u5) (ctxL : SubStripCtx C r 0 L4) (ctxR : SubStripCtx C r L4 R4)
    (hM5ctx : M5iSubCtx C r L4 R4 u5 ctxL ctxR)
    (htri : ∀ j < L4, isTriEdge M.X C (intVert C r j))
    (hr : cycNext (numIntervals_pos C) rM1 = r) (hm1 : IsM1Edge C rM1) {s : Plane}
    (hs_up : s ∈ apexUpper C r 0) (hs_c : s ∈ cornerUpperR_gen C rM1) :
    s ∈ ctxL.U ⟨0, by omega⟩ := by
  obtain ⟨_, hU0_pq, _⟩ := subRunUSep_m5i_left hL4 d ctxL ctxR hM5ctx htri
  have hs1 : s ∈ apexUpper C rM1 0 := (Finset.mem_erase.mp hs_c).2
  have hEq := m1_apexUpper0_eq hm1
  dsimp only at hEq
  rw [hEq, hr] at hs1
  have hd : dist (ivQ C r 0) s = 1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hs1).1).2
  have hU0e := hM5ctx.2.2.1 ⟨0, by omega⟩
  dsimp only at hU0e
  rw [hU0e]
  split_ifs with h1
  · rw [v10Upper_succ]; exact hs_up
  · rw [v10Upper_succ]
    exact Finset.mem_erase.mpr ⟨fun he => hU0_pq.2.2 (he ▸ hd), hs_up⟩

/-- A realized shared right flank at a `TriJunction` lies in the last right sub-strip column
of `m5i` (for `R4 = 1` it is at distance `2` from the corner, hence differs from `u5`). -/
lemma m5i_shared_exit_mem_U {r : Fin (numIntervals C)} {L4 R4 : ℕ} (hR4 : 1 ≤ R4) {u5 : Plane}
    (hD_eq : intLen C r = L4 + R4 + 2)
    (d : M5CornerData C r L4 u5) (ctxL : SubStripCtx C r 0 L4) (ctxR : SubStripCtx C r L4 R4)
    (hM5ctx : M5iSubCtx C r L4 R4 u5 ctxL ctxR)
    (hJ : TriJunction C r) (hRB : CleanAt C r (intLen C r - 2))
    (hLA : CleanAt C (cycNext (numIntervals_pos C) r) 0) {w : Plane}
    (hwL : w ∈ apexUpper C r (intLen C r - 3))
    (hwR : w ∈ apexUpper C (cycNext (numIntervals_pos C) r) 0) :
    w ∈ ctxR.U ⟨R4 - 1, by omega⟩ := by
  have hlen : intLen C r = (L4 + R4 - 1) + 3 := by omega
  have hn2 : intLen C r - 2 = (L4 + R4 - 1) + 1 := by omega
  have hn3 : intLen C r - 3 = L4 + R4 - 1 := by omega
  rw [hn2] at hRB; rw [hn3] at hwL
  obtain ⟨_, _, hw_rep, _⟩ := rs_shared_flank_geometry hlen hJ hRB hLA hwL hwR
  have hUe := hM5ctx.2.2.2.2 ⟨R4 - 1, by omega⟩
  dsimp only at hUe
  rw [hUe]
  split_ifs with h1
  · have hidx : L4 + R4 - 1 = L4 := by omega
    rw [hidx] at hwL hw_rep
    rw [v10Upper_succ]
    refine Finset.mem_erase.mpr ⟨fun he => ?_, hwL⟩
    have hq : ivQ C r (L4 + 1) =
        ivP C r (L4 + 1) + uVec (walkAngle C (deg3Idx C r) (L4 + 1) + Real.pi / 3) :=
      qInt_eq_add_uVec_left (edge_uVec_eq C (deg3Idx C r) (L4 + 1))
    have h2 := dist_two_of_reflect hq hw_rep (ivQ_dists C r (L4 + 1)).1
    have hu5 : u5 ∈ unitNbs M.X (ivP C r (L4 + 1)) := by rw [d.hnbs]; simp
    have h1' := (Finset.mem_filter.mp hu5).2
    rw [he] at h2; linarith
  · rw [show L4 + (R4 - 1) + 1 = (L4 + R4 - 1) + 1 by omega, v10Upper_succ]; exact hwL

/-- V2 `m5i` left-side standard-entry runner into `M5OpenInv` + `SoundPool6` + `OwnedBefore`. -/
theorem m5i_left_open_std_v2 {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
    {rule : RuleSpec} (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    {L4 R4 : ℕ} (hL4 : 1 ≤ L4) (hR4 : 1 ≤ R4)
    (hD_eq : intLen C (cycShift (numIntervals_pos C) r0 t) = L4 + R4 + 2)
    {u5 : Plane} (d : M5CornerData C (cycShift (numIntervals_pos C) r0 t) L4 u5)
    (ctxL : SubStripCtx C (cycShift (numIntervals_pos C) r0 t) 0 L4)
    (hsmallL : ctxL.subConc 0 (L4 + 1) < 600 * ddeg)
    (ctxR : SubStripCtx C (cycShift (numIntervals_pos C) r0 t) L4 R4)
    (hM5ctx : M5iSubCtx C (cycShift (numIntervals_pos C) r0 t) L4 R4 u5 ctxL ctxR)
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card = 4)
    (htri : ∀ j < intLen C (cycShift (numIntervals_pos C) r0 t),
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    {Fs : Frontier M} {P : List DP13} {tL_in : Bool} {em_in : ℕ}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in (.std Fs))
    (hP : SoundPool13 Fs P) {pid_in : ℕ}
    (hinv : WinInv3V2 C nodeGeom r0 rule pid_in em_in t (.std Fs))
    (hsh_in : em_in = 1 → t ≠ 0 → ctxL.subColState 0 = .st2)
    (pinR_L : Bool)
    (hpinR_ang : pinR_L = true → (ctxL.U ⟨L4 - 1, by omega⟩).card = 1 →
      ∀ w ∈ ctxL.U ⟨L4 - 1, by omega⟩, ∃ a : ℝ, 0 < a ∧ a < 2 * Real.pi / 3 ∧
        w = ivQ C (cycShift (numIntervals_pos C) r0 t) (0 + (L4 - 1) + 1) +
          uVec (walkAngle C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) (0 + (L4 - 1) + 1) + a))
    (T_L : FixPoolTable) (hTL : T_L.closedOK = true) (ctrlL : ℕ → ℕ)
    (hinitL : poolLeBool DP10.leBool (T_L.poolAt (ctrlL 0))
      (poolInitRunFromFrontier tL_in tL_in (subEffCol ctxL false pinR_L 0).hasL
        (subEffCol ctxL false pinR_L 0).qExt (poolPrepNonM1 tL_in true (t == 0) em_in P)) = true)
    (hstepL : ∀ k < L4 - 1,
      (ctrlL k, ctrlL (k + 1),
        (ctxL.subRawBranch k).params (ctxL.subRawState k) (subEffCol ctxL false pinR_L (k + 1))) ∈ T_L.edges) :
    let rt := cycShift (numIntervals_pos C) r0 t
    ∃ (anchorL baseL : Finset Plane) (FL : RunFrontier M) (Fopen : Open6Frontier M false),
      SubRunReady C rt ctxL false pinR_L anchorL baseL (L4 - 1) FL ∧
      (∀ {y : Plane}, y ∈ M.X →
        OuterChordApply.RightEndpoint C (winBaseIdx C r0 rule.la)
          (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
          (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
          ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'(OuterMidCorner.blockOf_lt_length nodeGeom ht))
          .deep y →
        ∀ x ∈ anchorL, x ≠ ivQ C rt 0 → x ≠ y ∧ dist x y ≠ 1) ∧
      Fopen.proc = FL.proc ∧
      Fopen.sM = subRightSlot ctxL false pinR_L (L4 - 1) ∧
      M5OpenInv C rt L4 u5 (cleanWx C nodeGeom r0 rule t) Fopen ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) Fopen.proc ∧
      SoundPool6 Fopen (poolExtractRunToOpen6 (decide (2 ≤ L4))
        (ctxL.subRawState (L4 - 1)).prevPrev.hasR (subEffCol ctxL false pinR_L (L4 - 1)).hasR
        (ctxL.subRawState (L4 - 1)).prev.hasL (ctxL.subRawState (L4 - 1)).merged
        (T_L.poolAt (ctrlL (L4 - 1)))) := by
  let rt := cycShift (numIntervals_pos C) r0 t
  have hlen_rt : intLen C (cycShift (numIntervals_pos C) r0 t) = intLen C rt := rfl
  have hb := OuterMidCorner.blockOf_lt_length nodeGeom ht
  have ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = true := by
    by_contra hne
    exact (hg.hmatch t ht).2.2.2.2.2.2.1 (Bool.eq_false_iff.mpr hne) hnm1
      (by simpa only [intVert_zero] using htri 0 (by omega))
  obtain ⟨F, -, -, -, -, hs_ne1, hs_t0, hqF, hshF, hPF, hpre⟩ :=
    winInv3V2_prep_nonM1_std hg hcf ht hnm1 ht0.symm rfl hcov hP hinv
  have hWxL := subRunWxSep_cleanWx hg hcf ht hnm1 hhasT ctxL
  obtain ⟨hUL, hU0_pq, hU0L⟩ := subRunUSep_m5i_left hL4 d ctxL ctxR hM5ctx (fun j hj => htri j (by omega))
  obtain ⟨hEsepL, hcov0, hp1_sep, hq1_sep, hp0_nbs, hfut_ch, hWx_ch, hq_true, hq_false⟩ :=
    subEntrySep_of_preBodyStd hg ht hnm1 hhasT ctxL (E := intLen C rt) hL4 (by omega) le_rfl pinR_L
      (htri 0 (by omega)) hpre
  have hown0 : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F.proc :=
    ownedBefore_step_of_mem C hb hpre.hown (fun _ => ⟨.deep, by
      rw [shiftVert_winOffExt_blockOf C r0 ht.le, ← intVert_zero C rt]
      exact interval_p_leftDeep hg ht hnm1 (by omega)⟩)
  have hu5_right : OuterChordApply.RightEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'hb) .deep u5 :=
    (interval_u5_endpoints hg ht hnm1 (c := L4 + 1) (by omega) (by omega)
      (by simpa only [Nat.add_sub_cancel] using d.htriL) d.htriR (by rw [d.hnbs]; simp)
      (by simpa only [Nat.add_sub_cancel] using d.hne.1) d.hne.2.2.1
      (by simpa only [Nat.add_sub_cancel] using d.hne.2.2.2.1) d.hne.2.2.2.2).2
  have hu5_fut : u5 ∈ futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t) :=
    (mem_futureSelSet_iff C _ _ _ _).mpr ⟨m5_u5_mem_X d, _, hb, .deep, le_rfl, hu5_right⟩
  have hU_init : Disjoint F.proc {u5} ∧ (∀ u ∈ ({u5} : Finset Plane), u ∉ F.charged) ∧
      (∀ u ∈ ({u5} : Finset Plane), F.sCur ≠ some u) := by
    refine ⟨Finset.disjoint_singleton_right.mpr (fun hx => ((hpre.hdeep hb (m5_u5_mem_X d) hu5_right).2 _ hx).2.2 rfl),
      fun u hu => by rw [Finset.mem_singleton.mp hu]; exact (hpre.hdeep hb (m5_u5_mem_X d) hu5_right).1,
      fun u hu hs => by rw [Finset.mem_singleton.mp hu] at hs; exact hpre.hs_not_fut u5 hs hu5_fut⟩
  have hWx0 : ∀ y ∈ cleanWx C nodeGeom r0 rule t, ivP C rt 0 ≠ y ∧ ivQ C rt 0 ≠ y := fun y hy =>
    ⟨(OuterGeomDischarge.deep_cleanWx_sep hcf ht hnm1 (interval_p_leftDeep hg ht hnm1 (j := 0) (by omega)) hy).2.2,
     (OuterGeomDischarge.deep_cleanWx_sep hcf ht hnm1
       (interval_q_leftDeep hg ht hnm1 (j := 0) (by omega) (htri 0 (by omega))) hy).2.2⟩
  have hsh_sub : ∀ u, F.sCur = some u → subLeftSlot ctxL false pinR_L 0 = some u := by
    intro u hu
    have hst2 : ∀ v, F.sCur = some v → ctxL.subColState 0 = .st2 := fun v hv => by
      by_cases hem1 : em_in = 1
      · by_cases ht0' : t = 0
        · exact absurd hv (by rw [hs_t0 ht0']; simp)
        · exact hsh_in hem1 ht0'
      · exact absurd hv (by rw [hs_ne1 hem1]; simp)
    have hu_mem : ∀ v, F.sCur = some v → v ∈ ctxL.U ⟨0, by omega⟩ := by
      intro v hv
      obtain ⟨_, hv_up, hv_rep⟩ := hshF v hv
      exact m5i_shared_mem_U0 hL4 d ctxL ctxR hM5ctx hv_up hv_rep
    exact (subLeftSlot_of_sharedEntryV2 ctxL hsmallL hL4 pinR_L hshF (hst2 u hu) hu_mem
      (htri 2 (by omega)) (ivQ_succ_ne C _ ctxL.hT (k := 1) (by omega)) u hu).1
  obtain ⟨F1, hR0, hW0, hown1, hP1⟩ := sub_init_fromFrontier_win hg ht hnm1 ctxL hsmallL hL4 pinR_L
    (E := intLen C rt) (by omega) le_rfl hUL hU0L hWx0
    (fun u hu => by rw [Finset.mem_singleton.mp hu]; exact ⟨hU0_pq.1, hU0_pq.2.1⟩)
    (htri 0 (by omega)) hdeg1 hcov0 hPF hpre.hpre_empty hown0 hp0_nbs hWx_ch hfut_ch hU_init
    hsh_sub hp1_sep hq1_sep hEsepL F.qCur.isSome hq_true
    (fun hf => by obtain ⟨h1, h2, h3⟩ := hq_false hf; exact ⟨h1, h2, fun q hq => False.elim (h3 q hq)⟩)
  have hP1' : AnchoredPrepay.SoundPool10Pre F.proc (subEntryPending ctxL false pinR_L) F1 F.proc
      (subActivePending ctxL false pinR_L 0) (T_L.poolAt (ctrlL 0)) :=
    subSoundPool10Pre_of_poolLeBool (by simpa only [hqF] using hinitL) hP1
  obtain ⟨baseL, FL, hRFL, hWFL, hownFL, hPFL⟩ :=
    sub_v10_ctrl_run_win hg ht hnm1 hhasT ctxL hsmallL (by simp) T_L hTL ctrlL (L := L4 - 1) (by omega)
      (fun k hk => by simpa only [subEffRawState_false] using hstepL k hk)
      hEsepL hR0 hW0 hWxL hUL hown1 hP1'
  obtain ⟨Fopen, hFp, hFpM, hFqM, hFsM, hcovO, hcomplO, hp_nbsO, hq_procO, hfutO, hWxO, hUO, hPO⟩ :=
    subRunWin_extract_open6 ctxL hsmallL hL4 (by simp) hEsepL hWxL hUL hRFL hWFL hPFL hpinR_ang
  have hM5 : M5OpenInv C rt L4 u5 (cleanWx C nodeGeom r0 rule t) Fopen := by
    have hcomp_eq : cleanWx C nodeGeom r0 rule t ∪ runFutureSet C rt (intLen C rt) (0 + L4) ∪ {u5} =
        insert u5 (cleanWx C nodeGeom r0 rule t ∪ runFutureSet C rt (intLen C rt) L4) := by
      rw [Nat.zero_add]; ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
      exact ⟨fun h => by rcases h with (h | h) | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h,
        fun h => by rcases h with h | h | h; exact Or.inr h; exact Or.inl (Or.inl h); exact Or.inl (Or.inr h)⟩
    refine ⟨by simpa only [Nat.zero_add] using hcovO, by simpa only [Nat.zero_add] using hFqM,
      by rwa [← hcomp_eq], by simpa only [Nat.zero_add] using hp_nbsO,
      by simpa only [Nat.zero_add] using hq_procO, by simpa only [Nat.zero_add] using hfutO,
      hWxO, hUO u5 (Finset.mem_singleton_self _)⟩
  exact ⟨F.proc, baseL, FL, Fopen, hRFL,
    fun hyX hyR x hx _ => ⟨((hpre.hdeep hb hyX hyR).2 x hx).2.2, ((hpre.hdeep hb hyX hyR).2 x hx).2.1⟩,
    hFp, hFsM, hM5, by rwa [hFp], by simpa only [subEffRawState_false] using hPO⟩

/-- V2 `m5i` left-side `M1`-entry runner into `M5OpenInv` + `SoundPool6` + `OwnedBefore`. -/
theorem m5i_left_open_m1_v2 {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
    {rule : RuleSpec} (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    {L4 R4 : ℕ} (hL4 : 1 ≤ L4) (hR4 : 1 ≤ R4)
    (hD_eq : intLen C (cycShift (numIntervals_pos C) r0 t) = L4 + R4 + 2)
    {u5 : Plane} (d : M5CornerData C (cycShift (numIntervals_pos C) r0 t) L4 u5)
    (ctxL : SubStripCtx C (cycShift (numIntervals_pos C) r0 t) 0 L4)
    (hsmallL : ctxL.subConc 0 (L4 + 1) < 600 * ddeg)
    (ctxR : SubStripCtx C (cycShift (numIntervals_pos C) r0 t) L4 R4)
    (hM5ctx : M5iSubCtx C (cycShift (numIntervals_pos C) r0 t) L4 R4 u5 ctxL ctxR)
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card = 4)
    (htri : ∀ j < intLen C (cycShift (numIntervals_pos C) r0 t),
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    {Fm : M1OutFrontier M} {P : List DP14} {em_in : ℕ}
    {pid_in : ℕ}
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
    (pinR_L : Bool)
    (hpinR_ang : pinR_L = true → (ctxL.U ⟨L4 - 1, by omega⟩).card = 1 →
      ∀ w ∈ ctxL.U ⟨L4 - 1, by omega⟩, ∃ a : ℝ, 0 < a ∧ a < 2 * Real.pi / 3 ∧
        w = ivQ C (cycShift (numIntervals_pos C) r0 t) (0 + (L4 - 1) + 1) +
          uVec (walkAngle C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) (0 + (L4 - 1) + 1) + a))
    (hpinR_q0 : pinR_L = true → L4 = 1 → (ctxL.U ⟨0, by omega⟩).card = 1 →
      ∀ w ∈ ctxL.U ⟨0, by omega⟩, dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) w ≠ 1)
    (T_L : FixPoolTable) (hTL : T_L.closedOK = true) (ctrlL : ℕ → ℕ)
    (hinitL : poolLeBool DP10.leBool (T_L.poolAt (ctrlL 0))
      (poolInitRunFromM1 selected (subEffCol ctxL false pinR_L 0).hasL
        (decide (subEffCol ctxL false pinR_L 0 = .st2)) (subEffCol ctxL false pinR_L 0).qExt
        (if subEffCol ctxL false pinR_L 0 = .st2 then 1 else 2) P) = true)
    (hstepL : ∀ k < L4 - 1,
      (ctrlL k, ctrlL (k + 1),
        (ctxL.subRawBranch k).params (ctxL.subRawState k) (subEffCol ctxL false pinR_L (k + 1))) ∈ T_L.edges) :
    let rt := cycShift (numIntervals_pos C) r0 t
    ∃ (anchorL baseL : Finset Plane) (FL : RunFrontier M) (Fopen : Open6Frontier M false),
      SubRunReady C rt ctxL false pinR_L anchorL baseL (L4 - 1) FL ∧
      (∀ {y : Plane}, y ∈ M.X →
        OuterChordApply.RightEndpoint C (winBaseIdx C r0 rule.la)
          (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
          (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
          ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'(OuterMidCorner.blockOf_lt_length nodeGeom ht))
          .deep y →
        ∀ x ∈ anchorL, x ≠ ivQ C rt 0 → x ≠ y ∧ dist x y ≠ 1) ∧
      Fopen.proc = FL.proc ∧
      Fopen.sM = subRightSlot ctxL false pinR_L (L4 - 1) ∧
      M5OpenInv C rt L4 u5 (cleanWx C nodeGeom r0 rule t) Fopen ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) Fopen.proc ∧
      SoundPool6 Fopen (poolExtractRunToOpen6 (decide (2 ≤ L4))
        (ctxL.subRawState (L4 - 1)).prevPrev.hasR (subEffCol ctxL false pinR_L (L4 - 1)).hasR
        (ctxL.subRawState (L4 - 1)).prev.hasL (ctxL.subRawState (L4 - 1)).merged
        (T_L.poolAt (ctrlL (L4 - 1)))) := by
  let rt := cycShift (numIntervals_pos C) r0 t
  have hlen_rt : intLen C (cycShift (numIntervals_pos C) r0 t) = intLen C rt := rfl
  have hb := OuterMidCorner.blockOf_lt_length nodeGeom ht
  obtain ⟨hcovL, hinvL⟩ := m1GeomLift_winInv3 hg hcf ht.le hcov hinv.hinv
  have hnot : ∀ Fmi, (JuncFrontier.m1 (m1GeomLift Fm) : JuncFrontier M) ≠ .m1In Fmi :=
    fun _ h => nomatch h
  have hm := hinv.hinv.hm1 Fm rfl
  have hWxL := subRunWxSep_cleanWx hg hcf ht hnm1 hhasT ctxL
  obtain ⟨hUL, hU0_pq, hU0L⟩ := subRunUSep_m5i_left hL4 d ctxL ctxR hM5ctx (fun j hj => htri j (by omega))
  obtain ⟨_, _, _, _, hWx_ch, _, _, _, hqL_clean, _⟩ :=
    subEntrySep_of_m1Out hg hcf ht hnm1 hhasT ctxL (E := intLen C rt) hsmallL hL4 (by omega) le_rfl pinR_L
      (htri 0 (by omega)) hpinR_q0 hcovL hinvL
  have hu5_right : OuterChordApply.RightEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'hb) .deep u5 :=
    (interval_u5_endpoints hg ht hnm1 (c := L4 + 1) (by omega) (by omega)
      (by simpa only [Nat.add_sub_cancel] using d.htriL) d.htriR (by rw [d.hnbs]; simp)
      (by simpa only [Nat.add_sub_cancel] using d.hne.1) d.hne.2.2.1
      (by simpa only [Nat.add_sub_cancel] using d.hne.2.2.2.1) d.hne.2.2.2.2).2
  have hu5_deep := winInv_deep_dist_gt_one hg hcf ht hnm1 hcovL hinvL.h2.hinv hnot (m5_u5_mem_X d) hu5_right
  have hU_init : Disjoint Fm.proc {u5} ∧ (∀ u ∈ ({u5} : Finset Plane), u ∉ Fm.charged) ∧
      (∀ u ∈ ({u5} : Finset Plane), Fm.qLeft ≠ some u) := by
    refine ⟨Finset.disjoint_singleton_right.mpr (fun hx => (hu5_deep.2 _ hx).2.2 rfl),
      fun u hu => by rw [Finset.mem_singleton.mp hu]; exact hu5_deep.1,
      fun u hu hq => by
        rw [Finset.mem_singleton.mp hu] at hq
        obtain ⟨hb2, hbl2, hxL⟩ := hm.2.2.2.2.1 u5 hq
        exact (qLeft_sep_right_se2 hg hcf ht.le hm.1 hm.2.1 hm.2.2.1 hb2 hbl2 hxL hb le_rfl
          (by intro h; cases h) hu5_right).2.2 rfl⟩
  have hWx0 : ∀ y ∈ cleanWx C nodeGeom r0 rule t,
      ivP C rt 0 ≠ y ∧ ivQ C rt 0 ≠ y ∧ dist (ivQ C rt 0) y ≠ 1 := fun y hy => by
    have hp := OuterGeomDischarge.deep_cleanWx_sep hcf ht hnm1 (interval_p_leftDeep hg ht hnm1 (j := 0) (by omega)) hy
    have hq := OuterGeomDischarge.deep_cleanWx_sep hcf ht hnm1
      (interval_q_leftDeep hg ht hnm1 (j := 0) (by omega) (htri 0 (by omega))) hy
    exact ⟨hp.2.2, hq.2.2, hq.2.1⟩
  have hst2_eq : (subEffCol ctxL false pinR_L 0 = .st2) ↔ (ctxL.subColState 0 = .st2) := by
    unfold subEffCol
    cases ctxL.subColState 0 <;> simp only [Bool.false_eq_true, and_false, ↓reduceIte, reduceCtorEq]
    split_ifs <;> simp
  obtain ⟨F1, hEsepL, hR0, hW0, hown1, hP1⟩ := sub_init_fromM1_win_v2 hg hcf ht hnm1 hhasT ctxL hsmallL hL4 pinR_L
    (E := intLen C rt) (by omega) le_rfl hUL hU0L hWx0
    (fun u hu => by rw [Finset.mem_singleton.mp hu]; exact hU0_pq)
    (htri 0 (by omega)) hdeg1 hpinR_q0 hcov hP hinv hWx_ch
    (fun q hq y hy => by
      obtain ⟨_, _, _, _, _, _, _, h8, _⟩ := hqL_clean q hq
      exact h8 y hy)
    hU_init selected
    (fun hs => by
      obtain ⟨he2, hpg, hm1e, hdl, sOpt, hs1, hs2⟩ := hsel_info hs
      exact ⟨he2, hpg, hm1e, hdl, ⟨hdeg1, htri 1 (by omega), htri 0 (by omega)⟩, sOpt, hs1, hs2⟩)
  have hP1' : AnchoredPrepay.SoundPool10Pre (insert (ivQ C rt 0) Fm.proc) (subEntryPending ctxL false pinR_L)
      F1 (insert (ivQ C rt 0) Fm.proc) (subActivePending ctxL false pinR_L 0) (T_L.poolAt (ctrlL 0)) :=
    subSoundPool10Pre_of_poolLeBool (by simpa only [hst2_eq] using hinitL) hP1
  obtain ⟨baseL, FL, hRFL, hWFL, hownFL, hPFL⟩ :=
    sub_v10_ctrl_run_win hg ht hnm1 hhasT ctxL hsmallL (by simp) T_L hTL ctrlL (L := L4 - 1) (by omega)
      (fun k hk => by simpa only [subEffRawState_false] using hstepL k hk)
      hEsepL hR0 hW0 hWxL hUL hown1 hP1'
  obtain ⟨Fopen, hFp, hFpM, hFqM, hFsM, hcovO, hcomplO, hp_nbsO, hq_procO, hfutO, hWxO, hUO, hPO⟩ :=
    subRunWin_extract_open6 ctxL hsmallL hL4 (by simp) hEsepL hWxL hUL hRFL hWFL hPFL hpinR_ang
  have hM5 : M5OpenInv C rt L4 u5 (cleanWx C nodeGeom r0 rule t) Fopen := by
    have hcomp_eq : cleanWx C nodeGeom r0 rule t ∪ runFutureSet C rt (intLen C rt) (0 + L4) ∪ {u5} =
        insert u5 (cleanWx C nodeGeom r0 rule t ∪ runFutureSet C rt (intLen C rt) L4) := by
      rw [Nat.zero_add]; ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
      exact ⟨fun h => by rcases h with (h | h) | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h,
        fun h => by rcases h with h | h | h; exact Or.inr h; exact Or.inl (Or.inl h); exact Or.inl (Or.inr h)⟩
    refine ⟨by simpa only [Nat.zero_add] using hcovO, by simpa only [Nat.zero_add] using hFqM,
      by rwa [← hcomp_eq], by simpa only [Nat.zero_add] using hp_nbsO,
      by simpa only [Nat.zero_add] using hq_procO, by simpa only [Nat.zero_add] using hfutO,
      hWxO, hUO u5 (Finset.mem_singleton_self _)⟩
  exact ⟨insert (ivQ C rt 0) Fm.proc, baseL, FL, Fopen, hRFL,
    fun {y} hyX hyR x hx hxq0 => by
      rcases Finset.mem_insert.mp hx with rfl | hxF
      · exact absurd rfl hxq0
      · exact ⟨((winInv_deep_dist_gt_one hg hcf ht hnm1 hcovL hinvL.h2.hinv hnot hyX hyR).2 x hxF).2.2,
          ((winInv_deep_dist_gt_one hg hcf ht hnm1 hcovL hinvL.h2.hinv hnot hyX hyR).2 x hxF).2.1⟩,
    hFp, hFsM, hM5, by rwa [hFp], by simpa only [subEffRawState_false] using hPO⟩

end M5iExecV2

end Erdos1066.Lower19_72.OuterRuleSound
