module

public import Erdos1066.Lower19_72_OuterRuleSound_M1Run
import all Erdos1066.Lower19_72_OuterV10ExecWin
import all Erdos1066.Lower19_72_OuterV10SubExec

@[expose] public section

set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
set_option autoImplicit false

/-!
# V2 standard-exit wrappers (`WinInv3V2`) for clean runs and sub-strip runs

* `winInv3V2_finish_nonM1_std_shared`: V2 finisher carrying `SharedEntryPayloadV2`.
* `runWin_extract_std_v2`: clean-run `.std` exit (mirror of `runWin_extract_std_winInv3`) whose
  `em_out = 1` hypothesis only asks for strip-independent junction geometry.
* `subRunWin_extract_std_v2`: sub-strip `.std` exit (mirror of `subRunWin_extract_std_winInv3`).
-/

namespace Erdos1066.Lower19_72.OuterRuleSound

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
open Erdos1066.Lower19_72.DPRun (DP10 State10 RunFrontier SoundDP10 RunColStep insOpt insOpt_subset notMem_insOpt)
open Erdos1066.Lower19_72.DPM1
open Erdos1066.Lower19_72.DPBridge
open Erdos1066.Lower19_72.DPCorner
open Erdos1066.Lower19_72.DPEval
open Erdos1066.Lower19_72.DPRuleCheck hiding poolCloseS13
open Erdos1066.Lower19_72.CertRuleBase
open Erdos1066.Lower19_72.OuterDecomp
open Erdos1066.Lower19_72.OuterPentagonCredits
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
open Erdos1066.Lower19_72.OuterWindowRefute
open Erdos1066.Lower19_72.OuterWindowExec
open Erdos1066.Lower19_72.OuterWindowSteps
open Erdos1066.Lower19_72.OuterWindowTrans
open Erdos1066.Lower19_72.OuterStripExec
open Erdos1066.Lower19_72.OuterStripRun
open Erdos1066.Lower19_72.OuterCleanRun
open Erdos1066.Lower19_72.OuterMergedT
open Erdos1066.Lower19_72.OuterTurnBridge
open Erdos1066.Lower19_72.OuterCrossJunc
open Erdos1066.Lower19_72.OuterLawA
open Erdos1066.Lower19_72.OuterM1Credits
open Erdos1066.Lower19_72.OuterClassifyBase
open Erdos1066.Lower19_72.OuterClassifyFine
open Erdos1066.Lower19_72.OuterDispatch
open Erdos1066.Lower19_72.OuterCleanV10
open Erdos1066.Lower19_72.OuterGeomDischarge
open Erdos1066.Lower19_72.OuterIntraSep
open Erdos1066.Lower19_72.OuterV10Geom
open Erdos1066.Lower19_72.OuterV10Exact
open Erdos1066.Lower19_72.OuterV10Traj
open Erdos1066.Lower19_72.OuterV10Exec
open Erdos1066.Lower19_72.OuterV10ExecRun
open Erdos1066.Lower19_72.OuterV10Corners
open Erdos1066.Lower19_72.OuterV10CornerCompose
open Erdos1066.Lower19_72.OuterWinInv3
open Erdos1066.Lower19_72.OuterV10ExecWin
open Erdos1066.Lower19_72.OuterV10SubExec
open Erdos1066.Lower19_72.OuterV10SubExec2
open Erdos1066.Lower19_72.OuterClassifyGeom hiding effectiveFirst effectiveLast EndKind
open Erdos1066.Lower19_72.OuterMidCorner
open Erdos1066.Lower19_72.OuterMntiExec
open Erdos1066.Lower19_72.OuterS3Exec
open Erdos1066.Lower19_72.CertData
open Erdos1066.Lower19_72.CertRule

/-! ## Section A: V2 `.std` finisher with strip-independent shared payload -/

/-- V2 analogue of `OuterWinInv3.winInv3_finish_nonM1_std_shared`: closes a prepared standard
frontier into `JuncCovV2` + `SoundJuncPoolV2` + `WinInv3V2`, carrying `SharedEntryPayloadV2`. -/
theorem winInv3V2_finish_nonM1_std_shared {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : Nat → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : Nat} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {tL_out : Bool} (htL_eq : tL_out = (nodeGeom (rule.nodes[t]'ht)).tL)
    {F1 : Frontier M} {P_out : List DP13} {em_out pid_out : Nat}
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
      SharedEntryPayloadV2 C (cycShift (numIntervals_pos C) r0 (t + 1)) F1)
    (hP1 : DPRuleCheck.SoundPool13 F1 P_out) :
    ∃ F' : Frontier M,
      JuncCovV2 C (cycShift (numIntervals_pos C) r0 (t + 1)) tL_out (.std F') ∧
      SoundJuncPoolV2 C (cycShift (numIntervals_pos C) r0 (t + 1)) (.std F') (.std P_out) ∧
      WinInv3V2 C nodeGeom r0 rule pid_out em_out (t + 1) (.std F') := by
  obtain ⟨F', hs, hc, hp, hi⟩ := winInv_finish_nonM1_std_sCur
    hg hcf ht hnm1 htL_eq hown1 hFcov1 hq_eq hs_wit hpre_sub hpre_disj hP1
  refine ⟨F', hc, hp, ?_⟩
  exact
    { hinv := WinInv.toV2 hi
      hs_of_ne1 := fun hne Fs he => by cases he; exact hs.trans (hs1 hne)
      hs_first := fun h => by omega
      hm1In_iff := ⟨(fun ⟨_, h⟩ => by cases h), (fun h => absurd h.1 hem2)⟩
      hs_shared := fun ht1 u hu => hshared ht1 u (hs.symm.trans hu)
      hm1_qLeft_em2 := fun _ h => by cases h }


end Erdos1066.Lower19_72.OuterRuleSound

namespace Erdos1066.Lower19_72.OuterV10ExecWin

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
open Erdos1066.Lower19_72.OuterRuleSound (JuncCovV2 SoundJuncPoolV2 WinInv3V2 SharedEntryPayloadV2 winInv3V2_finish_nonM1_std_shared sharedEntryPayloadV2_of_clean_exit sharedEntryPayloadV2_of_none sharedEntryPayloadV2_of_sub_exit)

/-- V2 clean-run `.std` exit. -/
theorem runWin_extract_std_v2 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    (hS : CleanStrip C (cycShift (numIntervals_pos C) r0 t))
    {anchor initialCharged U : Finset Plane} {m : ℕ} {F : RunFrontier M} {P : List DP10}
    (Esep : RunEntrySeparation C (cycShift (numIntervals_pos C) r0 t) anchor initialCharged)
    (H : RunEndLayout C (cycShift (numIntervals_pos C) r0 t) anchor initialCharged m F)
    (W : RunWinInv C (cycShift (numIntervals_pos C) r0 t)
      (intLen C (cycShift (numIntervals_pos C) r0 t)) m
      (cleanWx C nodeGeom r0 rule t) U anchor F)
    (hU : RunUSep C (cycShift (numIntervals_pos C) r0 t)
      (intLen C (cycShift (numIntervals_pos C) r0 t)) U)
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F.proc)
    (hmE : m + 2 = intLen C (cycShift (numIntervals_pos C) r0 t))
    (sM : Option Plane)
    (hsM_sub : ∀ sm, sM = some sm → v10RightSlot C (cycShift (numIntervals_pos C) r0 t) m = some sm)
    (hpend_done : entryPending C (cycShift (numIntervals_pos C) r0 t) ⊆
      F.charged ∪ runDeferred F ∪ insOpt sM ∅)
    (hP : PrefixPrepay.SoundPool10Pre F anchor (entryPending C (cycShift (numIntervals_pos C) r0 t)) P)
    (M_ge_2 has_R_Mm1 has_L_M t_Mm1_ex st_M_is_3 leave_s : Bool)
    (hs_eq : F.sPrev.isSome = (M_ge_2 && has_R_Mm1 && !t_Mm1_ex))
    (hr_eq : F.rCur.isSome = (has_L_M && !t_Mm1_ex))
    (ht_eq : F.tPrev.isSome = true → t_Mm1_ex = true)
    (hst3 : sM.isSome = true → st_M_is_3 = (v10ColState C (cycShift (numIntervals_pos C) r0 t) m).is3)
    {em_out pid_out : ℕ} (hem2 : em_out ≠ 2) (hleave : em_out ≠ 1 → leave_s = false)
    (hshared_out : em_out = 1 → t + 1 < rule.nodes.length →
      ∀ u, (if leave_s then sM else none) = some u →
        let r := cycShift (numIntervals_pos C) r0 t
        let r' := cycNext (numIntervals_pos C) r
        TriJunction C r ∧
        (∃ w, w ∈ apexUpper C r (intLen C r - 3) ∩ apexUpper C r' 0) ∧
        CleanAt C r' 0) :
    ∃ F' : Frontier M,
      JuncCovV2 C (cycShift (numIntervals_pos C) r0 (t + 1)) true (.std F') ∧
      SoundJuncPoolV2 C (cycShift (numIntervals_pos C) r0 (t + 1)) (.std F')
        (.std (poolExtractRunToFrontier M_ge_2 has_R_Mm1 sM.isSome has_L_M t_Mm1_ex st_M_is_3 leave_s 0 P)) ∧
      WinInv3V2 C nodeGeom r0 rule pid_out em_out (t + 1) (.std F') := by
  classical
  set r := cycShift (numIntervals_pos C) r0 t
  set Wx := cleanWx C nodeGeom r0 rule t
  have hm : 1 ≤ m := H.hm
  have hend : 3 ≤ intLen C r := by omega
  have hWx : RunWxSep C r (intLen C r) Wx := runWxSep_cleanWx hg hcf ht hnm1 hhasT hS
  have hlast : intVert C r (m + 2) = deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)) := by
    rw [cycShift_succ_ew, hmE]; exact intVert_last C r
  have htriB : isTriEdge M.X C (intVert C r (m + 1)) := hS.htri (m + 1) (by omega)
  have htriE : isTriEdge M.X C (C.poly.prev (intVert C r (m + 2))) := by rw [prev_intVert_succ]; exact htriB
  have hdegE : (unitNbs M.X (ivP C r (m + 2))).card = 3 := by
    show (unitNbs M.X (C.poly.v (intVert C r (m + 2)))).card = 3; rw [hlast]; exact deg3Idx_deg C _
  have hnbE : unitNbs M.X (ivP C r (m + 2)) = {ivP C r (m + 1), ivP C r (m + 3), ivQ C r (m + 1)} := by
    have hh := (deg3_unitNbs_of_tri_in C (intVert C r (m + 2)) hdegE htriE).2.2.2.2
    rw [prev_intVert_succ, next_intVert] at hh; exact hh
  have htL : (nodeGeom (rule.nodes[t]'ht)).tL = true := by
    by_contra hne
    have hf : (nodeGeom (rule.nodes[t]'ht)).tL = false := by simpa using hne
    refine (hg.hmatch t ht).2.2.2.2.2.2.2.2 hf hnm1 ?_
    rw [← cycShift_succ_ew, ← hlast]; exact htriE
  obtain ⟨⟨S, hSpB, hSqB, hSsM⟩⟩ := runWin_build_extractStep hS Esep H hmE sM hsM_sub M_ge_2 has_R_Mm1 has_L_M t_Mm1_ex
    st_M_is_3 leave_s hs_eq hr_eq ht_eq hst3
  have hpE_not_proc : ivP C r (m + 2) ∉ S.nextFrontier.proc := by
    intro hx; rcases Finset.mem_insert.mp hx with he | hxF
    · rw [hSpB] at he
      have hd := C.edge_dist_one (intVert C r (m + 1))
      rw [next_intVert, show m + 1 + 1 = m + 2 by omega] at hd
      change dist (ivP C r (m + 1)) (ivP C r (m + 2)) = 1 at hd
      rw [he, dist_self] at hd; norm_num at hd
    · rcases H.hproc _ hxF with hxA | ⟨i, hi1, hi2, he | he⟩ | ⟨i, hi1, hi2, hmt, he⟩
      · exact (Esep.p (m + 2) (by omega) (by omega)).1 hxA
      · exact (interval_p_p_dist_gt_one C r (j₁ := i) (j₂ := m + 2) (by omega) (by omega)).2.2 he.symm
      · exact (interval_p_q_dist_gt_one_left C r hS.hT (j₁ := i) (j₂ := m + 2) (by omega) (by omega)).2.2 he.symm
      · exact upper_ne_p hS hi1 (by omega) (by omega)
          (v10RightSlot_mem hS hi1 (by omega) (v10RightSlot_merge hS hi1 (by omega) hmt)) he.symm
  have hpE_not_ch_F : ivP C r (m + 2) ∉ F.charged := by
    intro hc; rcases H.hcharged _ hc with hc0 | hx | ⟨i, hi1, hi2, hU'⟩
    · exact (Esep.p (m + 2) (by omega) (by omega)).2.1 hc0
    · exact hpE_not_proc (Finset.mem_insert_of_mem hx)
    · exact upper_ne_p hS hi1 (by omega) (by omega) hU' rfl
  have hpE_not_chS : ivP C r (m + 2) ∉ S.nextFrontier.charged := by
    intro hc
    have h1 : ivP C r (m + 2) ∈ extractPbCharged F sM leave_s := by
      cases hL : leave_s <;> simp only [PrepayExtractPbStep.nextFrontier, hL, ↓reduceIte, Bool.false_eq_true, hSsM] at hc
      · exact hc
      · exact (Finset.mem_sdiff.mp hc).1
    unfold extractPbCharged at h1; simp only [Finset.mem_insert, mem_insOpt_ew] at h1
    rcases h1 with he | he | ht0 | hs0 | hr0 | hrest
    · exact (interval_p_p_dist_gt_one C r (j₁ := m) (j₂ := m + 2) le_rfl (by omega)).2.2 (H.hp.symm.trans he.symm)
    · exact (interval_p_q_dist_gt_one_left C r hS.hT (j₁ := m) (j₂ := m + 2) le_rfl (by omega)).2.2 (H.hq.symm.trans he.symm)
    · obtain ⟨hm2, hmt, he⟩ := H.provenance _ ht0
      exact upper_ne_p hS (by omega) (by omega) (by omega)
        (v10RightSlot_mem hS (by omega) (by omega) (v10RightSlot_merge hS (by omega) (by omega) hmt)) he.symm
    · rw [H.hs] at hs0; split at hs0
      · cases hs0
      · unfold columnRightOpen at hs0; split at hs0
        · cases hs0
        · exact upper_ne_p hS (by omega) (by omega) (by omega) (v10RightSlot_mem hS (by omega) (by omega) hs0) rfl
    · rw [H.hr] at hr0; split at hr0
      · rename_i hm1; subst hm1; exact upper_ne_p hS le_rfl hend (by omega) (firstLeftSlot_mem hS hend hr0) rfl
      · unfold columnLeftOpen at hr0; split at hr0
        · cases hr0
        · rw [show m - 1 + 1 = m by omega] at hr0
          exact upper_ne_p hS hm (by omega) (by omega) (v10LeftSlot_mem hS hm (by omega) hr0) rfl
    · cases hL : leave_s with
      | false =>
        simp only [hL, Bool.not_false, ↓reduceIte, mem_insOpt_ew] at hrest
        rcases hrest with hsm | hcF
        · exact upper_ne_p hS hm (by omega) (by omega) (v10RightSlot_mem hS hm (by omega) (hsM_sub _ hsm)) rfl
        · exact hpE_not_ch_F hcF
      | true =>
        simp only [hL, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrest
        exact hpE_not_ch_F hrest
  have hpE_ne_qB : ivP C r (m + 2) ≠ ivQ C r (m + 1) := fun h => by
    have hd := (ivQ_dists C r (m + 1)).2; rw [h, dist_self] at hd; norm_num at hd
  have hpE_only_pB : ∀ x ∈ S.nextFrontier.proc, dist x (ivP C r (m + 2)) = 1 → x = S.pB := by
    intro x hx hd
    rcases Finset.mem_insert.mp hx with rfl | hxF
    · rfl
    · exfalso
      rcases H.hproc x hxF with hxA | ⟨i, hi1, hi2, rfl | rfl⟩ | ⟨i, hi1, hi2, hmt, rfl⟩
      · exact (Esep.p (m + 2) (by omega) (by omega)).2.2 x hxA hd
      · exact (interval_p_p_dist_gt_one C r (j₁ := i) (j₂ := m + 2) (by omega) (by omega)).2.1 hd
      · exact (interval_p_q_dist_gt_one_left C r hS.hT (j₁ := i) (j₂ := m + 2) (by omega) (by omega)).2.1 hd
      · exact (merged_far_p hS (j := i) (i := m + 2) (by omega) (by omega) hmt).1 hd
  have hsm_E : ∀ u, S.nextFrontier.sCur = some u → dist (ivP C r (m + 2)) u ≠ 1 ∧ ivP C r (m + 2) ≠ u := by
    intro u hu
    have hsm : sM = some u := by
      change (if leave_s then S.sM else none) = some u at hu
      rw [hSsM] at hu; split at hu
      · exact hu
      · cases hu
    have hU' := v10RightSlot_mem hS hm (by omega) (hsM_sub u hsm)
    exact ⟨fun hd => (upper_far_p_right hS hm (k := m + 2) (by omega) (by omega) (by omega) hU').2.1 (by rw [dist_comm]; exact hd),
      fun h => upper_ne_p hS hm (by omega) (by omega) hU' h.symm⟩
  have htarget_of_cd : ∀ v, v ∈ F.charged ∪ runDeferred F ∪ insOpt sM ∅ →
      v ∈ insert (ivP C r (m + 2)) (insert S.qB (insOpt (if leave_s then S.sM else none)
        (insert S.pB S.nextFrontier.charged))) := by
    intro v hv
    have hin : v ∈ insOpt (if leave_s then S.sM else none) S.nextFrontier.charged := by
      have h1 : v ∈ extractPbCharged F sM false := by
        unfold extractPbCharged; simp only [Bool.not_false, ↓reduceIte, Finset.mem_insert, mem_insOpt_ew]
        rcases Finset.mem_union.mp hv with hcd | hsm
        · rcases Finset.mem_union.mp hcd with hc | hd
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hc)))))
          · rcases (mem_deferred (F := F)).mp hd with rfl | rfl | ht0 | hs0 | hr0 | hrn0
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl ht0))
            · exact Or.inr (Or.inr (Or.inr (Or.inl hs0)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr0))))
            · rw [H.hrn] at hrn0; cases hrn0
        · rcases mem_insOpt_ew.mp hsm with hsm | h0
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hsm)))))
          · exact False.elim (Finset.notMem_empty _ h0)
      by_cases hL : leave_s = true
      · by_cases hvs : sM = some v
        · simp [hL, mem_insOpt_ew, hSsM, hvs]
        · refine mem_insOpt_ew.mpr (Or.inr ?_)
          simp only [PrepayExtractPbStep.nextFrontier, hL, ↓reduceIte, hSsM]
          refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
          · unfold extractPbCharged at h1 ⊢
            simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert, mem_insOpt_ew] at h1 ⊢
            rcases h1 with rfl | rfl | h1 | h1 | h1 | h1 | h1
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl h1))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
            · exact absurd h1 hvs
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h1))))
          · intro h; rcases mem_insOpt_ew.mp h with h | h0
            · exact hvs h
            · exact Finset.notMem_empty _ h0
      · have hLf : leave_s = false := Bool.eq_false_iff.mpr hL
        simp only [hLf, Bool.false_eq_true, ↓reduceIte, mem_insOpt_ew, PrepayExtractPbStep.nextFrontier, hSsM]
        exact Or.inr h1
    simp only [Finset.mem_insert, mem_insOpt_ew] at hin ⊢
    rcases hin with hs | hc
    · exact Or.inr (Or.inr (Or.inl hs))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hc)))
  have hnn : C.poly.next (C.poly.next (intVert C r m)) = intVert C r (m + 2) := by
    rw [next_intVert, next_intVert]
  let Sw : Finset Plane := unitNbs M.X (ivP C r (m + 2)) ∩ S.nextFrontier.charged
  obtain ⟨F1, hproc1, hch1, hp1, hq1, hs1, hpre1, hcov1, hP1⟩ :=
    outer_extractRunToFrontier_prepay_cov (end_ext := 0) C W.hcov hP S (hSsM.symm ▸ hpend_done) Sw
      Finset.inter_subset_right
      (by rw [hnn]; exact Finset.inter_subset_left)
      (by rw [next_intVert, hSpB])
      (by rw [next_intVert]; exact htriB)
      (by rw [next_intVert, next_intVert, hSqB])
      (by rw [hnn]; exact hpE_not_proc)
      (by rw [hnn]; exact hpE_not_chS)
      (by rw [hnn, hSqB]; exact hpE_ne_qB)
      (by rw [hnn]; exact fun u hu => (hsm_E u hu).2.symm)
      (by rw [hnn]; exact hpE_only_pB)
      (by
        rw [hnn]
        refine Nat.le_zero.mpr (Finset.card_eq_zero.mpr ?_)
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv
        obtain ⟨hnb, hch⟩ := Finset.mem_inter.mp hv
        exact (Finset.mem_sdiff.mp hch).2 (Finset.mem_inter.mpr ⟨hnb, (Finset.mem_sdiff.mp hch).1⟩))
      (by rw [hnn]; exact fun u hu => (hsm_E u hu).1)
      H.hrn
      (by
        rw [hnn]
        intro x hx v hv
        rcases runWin_active_nbs hS Esep H W hWx hU hmE sM hpend_done
          (hx.elim Or.inl (fun h => Or.inr (Or.inl (h.trans hSpB)))) hv with hcd | rfl | rfl | rfl | ⟨hxq, _⟩
        · exact htarget_of_cd v hcd
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mem_insOpt_ew.mpr (Or.inr (hSpB ▸ Finset.mem_insert_self _ _))))
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hSqB ▸ Finset.mem_insert_self _ _)
        · exfalso
          rcases hx with (rfl | rfl | ht0) | rfl
          · exact (interval_p_q_dist_gt_one_right C r hS.hT (j₁ := m) (j₂ := m + 1) le_rfl (by omega)).2.2 (H.hp.symm.trans hxq)
          · have hd := (deg4_tri_tri_unitNbs C (intVert C r (m + 1)) (hS.hdeg (m + 1) (by omega) (by omega))
              (by rw [prev_intVert_succ]; exact hS.htri m (by omega)) htriB).1
            rw [prev_intVert_succ, next_intVert] at hd; exact hd (H.hq.symm.trans hxq)
          · obtain ⟨hm2, hmt, he⟩ := H.provenance _ ht0
            exact upper_ne_q hS (by omega) (by omega) (by omega)
              (v10RightSlot_mem hS (by omega) (by omega) (v10RightSlot_merge hS (by omega) (by omega) hmt)) (he.symm.trans hxq)
          · rw [hSpB] at hxq
            have hd := (ivQ_dists C r (m + 1)).1; rw [← hxq, dist_self] at hd; norm_num at hd)
  rw [hnn] at hproc1 hp1 hcov1
  have hpre_sub : F1.preSet ⊆ unitNbs M.X F1.pCur \ (F1.charged ∪ F1.deferred) := by
    intro y hy
    have hmem : y ∈ Sw := hpre1 ▸ hy
    obtain ⟨hnb, hchS⟩ := Finset.mem_inter.mp hmem
    refine Finset.mem_sdiff.mpr ⟨hp1.symm ▸ hnb, fun hcd => ?_⟩
    rcases Finset.mem_union.mp hcd with hc | hd
    · rw [hch1] at hc
      rcases Finset.mem_insert.mp hc with rfl | hc'
      · exact S.nextFrontier.hp_not_ch hchS
      · exact (Finset.mem_sdiff.mp hc').2 hmem
    · rcases (mem_frontierDeferred_ew F1 y).mp hd with rfl | hq' | hs'
      · rw [hp1] at hchS; exact hpE_not_chS hchS
      · rw [hq1] at hq'; cases hq'; exact (S.nextFrontier.hq_sub S.qB rfl).2.2 hchS
      · exact (S.nextFrontier.hs_sub y (hs1.symm.trans hs')).2.2 hchS
  have hWx_not_chS : ∀ y ∈ Wx, y ∉ S.nextFrontier.charged := by
    intro y hy hc
    have h1 : y ∈ extractPbCharged F sM leave_s := by
      cases hL : leave_s <;> simp only [PrepayExtractPbStep.nextFrontier, hL, ↓reduceIte, Bool.false_eq_true, hSsM] at hc
      · exact hc
      · exact (Finset.mem_sdiff.mp hc).1
    unfold extractPbCharged at h1; simp only [Finset.mem_insert, mem_insOpt_ew] at h1
    rcases h1 with rfl | rfl | ht0 | hs0 | hr0 | hrest
    · exact hWx.hp _ hy m (by omega) H.hp.symm
    · exact (hWx.hq _ hy m (by omega)).2 H.hq.symm
    · obtain ⟨hm2, hmt, he⟩ := H.provenance _ ht0
      exact (hWx.ht _ hy (m - 1) (by omega) (by omega) hmt).2 he.symm
    · rw [H.hs] at hs0; split at hs0
      · cases hs0
      · unfold columnRightOpen at hs0; split at hs0
        · cases hs0
        · exact Finset.disjoint_left.mp (v10Upper_disjoint_of_sep (by omega)
            (fun z hz => (hWx.hq z hz (m - 1) (by omega)).1)) (v10RightSlot_mem hS (by omega) (by omega) hs0) hy
    · rw [H.hr] at hr0; split at hr0
      · rename_i hm1; subst hm1
        exact Finset.disjoint_left.mp (v10Upper_disjoint_of_sep le_rfl
          (fun z hz => (hWx.hq z hz 1 (by omega)).1)) (firstLeftSlot_mem hS hend hr0) hy
      · unfold columnLeftOpen at hr0; split at hr0
        · cases hr0
        · rw [show m - 1 + 1 = m by omega] at hr0
          exact Finset.disjoint_left.mp (v10Upper_disjoint_of_sep hm
            (fun z hz => (hWx.hq z hz m (by omega)).1)) (v10LeftSlot_mem hS hm (by omega) hr0) hy
    · cases hL : leave_s with
      | false =>
        simp only [hL, Bool.not_false, ↓reduceIte, mem_insOpt_ew] at hrest
        rcases hrest with hsm | hcF
        · exact Finset.disjoint_left.mp (v10Upper_disjoint_of_sep hm
            (fun z hz => (hWx.hq z hz m (by omega)).1)) (v10RightSlot_mem hS hm (by omega) (hsM_sub _ hsm)) hy
        · exact W.hWx_ch y hy hcF
      | true =>
        simp only [hL, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrest
        exact W.hWx_ch y hy hrest
  have hpre_disj : Disjoint F1.preSet (futureSelSet C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes)
      (blockOf rule.la (t + 1))) := by
    refine Finset.disjoint_left.mpr fun y hy hfut => ?_
    obtain ⟨hnb, hchS⟩ := Finset.mem_inter.mp (hpre1 ▸ hy)
    have hy_eq : y = ivP C r (m + 3) := by
      rw [hnbE] at hnb; simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
      rcases hnb with rfl | rfl | rfl
      · exact False.elim (S.nextFrontier.hp_not_ch (by change S.pB ∈ S.nextFrontier.charged; rw [hSpB]; exact hchS))
      · rfl
      · exact False.elim ((S.nextFrontier.hq_sub S.qB rfl).2.2 (by rw [hSqB]; exact hchS))
    obtain ⟨_, j, hj, _, hbj, _⟩ := (mem_futureSelSet_iff C _ _ _ _).mp hfut
    have hnext : blockOf rule.la t + 1 < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length := by
      rw [blockOf_succ] at hbj; omega
    have hy_Wx : y ∈ Wx := by
      rw [hy_eq, mem_cleanWx_iff]
      refine ⟨hnext, ?_⟩
      show C.poly.v (intVert C r (m + 3)) = _
      rw [show m + 3 = intLen C r + 1 by omega]
    exact hWx_not_chS y hy_Wx hchS
  have hown1 : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F1.proc := by
    rw [hproc1, blockOf_succ]
    change OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1)
      (insert (ivP C r (m + 2)) (insert S.pB F.proc))
    rw [hSpB]
    refine ownedBefore_insert C (ownedBefore_insert C hown (Or.inr ?_)) (Or.inl ?_)
    · refine ⟨blockOf rule.la t, Nat.lt_succ_self _, blockOf_lt_length nodeGeom ht, .p1, ?_⟩
      rw [show m + 1 = intLen C r - 1 by omega]
      exact interval_p_leftP1 ht
    · show C.poly.v (intVert C r (m + 2)) = _
      rw [winOffExt_blockOf_succ C r0 ht, ← hmE,
        ← intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le (m + 2)]
  have hFcov1 : FrontierCov C F1 (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) := by
    rw [← hlast]; exact hcov1
  have hs_right : ∀ u, F1.sCur = some u → u = v10RightPoint C r (intLen C r - 2) := fun u hu => by
    have hsm : sM = some u := by rw [hs1, hSsM] at hu; split at hu <;> [exact hu; cases hu]
    have hR := hsM_sub u hsm
    have hsub : intLen C r - 2 = m := by omega
    rw [hsub]
    unfold v10RightSlot at hR; split at hR
    · exact (Option.some.inj hR).symm
    · cases hR
  refine winInv3V2_finish_nonM1_std_shared hg hcf ht hnm1 (tL_out := true) htL.symm hem2
    (fun hne => by rw [hs1]; simp [hleave hne]) hown1 hFcov1
    (by rw [hq1]; rfl)
    (fun u hu => ⟨ivQ C r m,
      by rw [hproc1]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (H.hq ▸ F.hq_mem)),
      by rw [hp1]; exact (interval_p_q_dist_gt_one_left C r hS.hT (j₁ := m) (j₂ := m + 2) le_rfl (by omega)).2.2,
      by
        have hsm : sM = some u := by rw [hs1, hSsM] at hu; split at hu <;> [exact hu; cases hu]
        have hU' := v10RightSlot_mem hS hm (by omega) (hsM_sub u hsm)
        rw [v10Upper_eq hm] at hU'
        exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hU').1).2⟩)
    hpre_sub hpre_disj ?_ hP1
  intro ht1 u hu
  have hu' : (if leave_s then sM else none) = some u := by rwa [hs1, hSsM] at hu
  have hem1 : em_out = 1 := by
    by_contra hne
    rw [hleave hne] at hu'; simp at hu'
  obtain ⟨hJ, ⟨w, hw⟩, hLA⟩ := hshared_out hem1 ht1 u hu'
  rw [cycShift_succ_ew]
  exact sharedEntryPayloadV2_of_clean_exit hS hend hs_right hJ hLA hw u hu

end Erdos1066.Lower19_72.OuterV10ExecWin

namespace Erdos1066.Lower19_72.OuterV10SubExec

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
open Erdos1066.Lower19_72.OuterRuleSound (JuncCovV2 SoundJuncPoolV2 WinInv3V2 SharedEntryPayloadV2 winInv3V2_finish_nonM1_std_shared sharedEntryPayloadV2_of_clean_exit sharedEntryPayloadV2_of_none sharedEntryPayloadV2_of_sub_exit)

section SubStripEngineV2

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
  {r : Fin (numIntervals C)} {off sz : ℕ}

/-- V2 sub-strip `.std` exit. -/
theorem subRunWin_extract_std_v2 {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
    {rule : RuleSpec} (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ctx : SubStripCtx C (cycShift (numIntervals_pos C) r0 t) off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) (hsz : 1 ≤ sz) (pinL : Bool)
    (hE_eq : off + sz + 2 = intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdegB : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (off + sz + 1))).card = 4)
    (htriB : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (off + sz + 1)))
    {anchor base : Finset Plane} {F : RunFrontier M} {P : List DP10}
    (hEsep : SubEntrySep C (cycShift (numIntervals_pos C) r0 t)
      (intLen C (cycShift (numIntervals_pos C) r0 t)) ctx pinL false anchor)
    (hWx : SubRunWxSep C (cycShift (numIntervals_pos C) r0 t) ctx
      (intLen C (cycShift (numIntervals_pos C) r0 t)) (cleanWx C nodeGeom r0 rule t))
    (H : SubRunReady C (cycShift (numIntervals_pos C) r0 t) ctx pinL false anchor base (sz - 1) F)
    (W : SubRunWinInv C (cycShift (numIntervals_pos C) r0 t) ctx pinL false
      (intLen C (cycShift (numIntervals_pos C) r0 t)) (sz - 1) (cleanWx C nodeGeom r0 rule t) ∅ anchor F)
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F.proc)
    (hP : AnchoredPrepay.SoundPool10Pre anchor (subEntryPending ctx pinL false) F base
      (subActivePending ctx pinL false (sz - 1)) P)
    (leave_s : Bool) {em_out pid_out : ℕ} (hem2 : em_out ≠ 2)
    (hem1 : em_out ≠ 1 → leave_s = false ∨ subRightSlot ctx pinL false (sz - 1) = none)
    (hshared : em_out = 1 → t + 1 < rule.nodes.length → leave_s = true →
      ∀ sm, subRightSlot ctx pinL false (sz - 1) = some sm →
        let rt := cycShift (numIntervals_pos C) r0 t
        (ctx.U ⟨sz - 1, by omega⟩).card = 2 ∧ CleanAt C rt (intLen C rt - 2) ∧ TriJunction C rt ∧
        CleanAt C (cycNext (numIntervals_pos C) rt) 0 ∧
        ∃ w, w ∈ ctx.U ⟨sz - 1, by omega⟩ ∧ w ∈ apexUpper C (cycNext (numIntervals_pos C) rt) 0) :
    let s := subEffRawState ctx pinL (sz - 1)
    ∃ F' : Frontier M,
      JuncCovV2 C (cycShift (numIntervals_pos C) r0 (t + 1)) true (.std F') ∧
      SoundJuncPoolV2 C (cycShift (numIntervals_pos C) r0 (t + 1)) (.std F')
        (.std (poolExtractRunToFrontier (decide (2 ≤ sz)) s.prevPrev.hasR s.prev.hasR s.prev.hasL
          s.merged false leave_s 0 P)) ∧
      WinInv3V2 C nodeGeom r0 rule pid_out em_out (t + 1) (.std F') := by
  classical
  let rt := cycShift (numIntervals_pos C) r0 t
  let Wx := cleanWx C nodeGeom r0 rule t
  let sM := subRightSlot ctx pinL false (sz - 1)
  have hE_rt : off + sz + 2 = intLen C rt := hE_eq
  have hkm : off + (sz - 1) + 1 = off + sz := by omega
  have hP0 : PrefixPrepay.SoundPool10Pre F anchor (subEntryPending ctx pinL false) P :=
    AnchoredPrepay.SoundPool10Pre.to_anchor (subActivePending_end ctx pinL false hsz ▸ hP)
  obtain ⟨hrn, _, _, _, _, hpend_done, _, ht_prov⟩ :=
    subRunWin_end_flags ctx hsmall hsz (pinL := pinL) (pinR := false) (by simp) H W
  obtain ⟨hsPrev_mem, hrCur_mem⟩ := subRunWin_prev_mem ctx hsz H
  obtain ⟨⟨S, hSpB, hSqB, hSsM⟩⟩ := subRunWin_build_extractStep ctx hsmall hsz pinL
    hE_eq.symm le_rfl hEsep H W hdegB htriB false leave_s (fun h => by cases h)
  have hlast : intVert C rt (off + sz + 2) = deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)) := by
    rw [cycShift_succ_se, hE_eq]; exact intVert_last C rt
  have htriE : isTriEdge M.X C (C.poly.prev (intVert C rt (off + sz + 2))) := by
    rw [prev_intVert_succ]; exact htriB
  have hdegE : (unitNbs M.X (ivP C rt (off + sz + 2))).card = 3 := by
    show (unitNbs M.X (C.poly.v (intVert C rt (off + sz + 2)))).card = 3; rw [hlast]; exact deg3Idx_deg C _
  have hnbE : unitNbs M.X (ivP C rt (off + sz + 2)) =
      {ivP C rt (off + sz + 1), ivP C rt (off + sz + 3), ivQ C rt (off + sz + 1)} := by
    have hh := (OuterClose.deg3_unitNbs_of_tri_in C (intVert C rt (off + sz + 2)) hdegE htriE).2.2.2.2
    rw [prev_intVert_succ, next_intVert] at hh; exact hh
  have htL : (nodeGeom (rule.nodes[t]'ht)).tL = true := by
    by_contra hne
    have hf : (nodeGeom (rule.nodes[t]'ht)).tL = false := by simpa using hne
    refine (hg.hmatch t ht).2.2.2.2.2.2.2.2 hf hnm1 ?_
    rw [← cycShift_succ_se, ← hlast]; exact htriE
  have hpE_not_proc : ivP C rt (off + sz + 2) ∉ S.nextFrontier.proc := by
    intro hx; rcases Finset.mem_insert.mp hx with he | hxF
    · rw [hSpB] at he
      have hd := C.edge_dist_one (intVert C rt (off + sz + 1)); rw [intVert_next] at hd
      change dist (ivP C rt (off + sz + 1)) (ivP C rt (off + sz + 2)) = 1 at hd
      rw [he, dist_self] at hd; norm_num at hd
    · rcases H.hproc _ hxF with hxA | ⟨i, hi, he | he⟩ | ⟨i, hi, hm, he⟩
      · exact (hEsep.hp (off + sz + 2) (by omega) (by omega) _ hxA).1 rfl
      · exact (interval_p_p_dist_gt_one C rt (j₁ := off + i + 1) (j₂ := off + sz + 2) (by omega) (by omega)).2.2 he.symm
      · exact (interval_p_q_dist_gt_one_left C rt ctx.hT (j₁ := off + i + 1) (j₂ := off + sz + 2) (by omega) (by omega)).2.2 he.symm
      · exact (sub_merged_far_p ctx hsmall (k := i) (j := off + sz + 2) (by omega) (by omega) hm).2 he.symm
  have hS_ch_cases : ∀ v ∈ S.nextFrontier.charged,
      v = ivP C rt (off + sz) ∨ v = ivQ C rt (off + sz) ∨ F.tPrev = some v ∨
      F.sPrev = some v ∨ F.rCur = some v ∨ sM = some v ∨ v ∈ F.charged := by
    intro v hc
    have h1 : v ∈ extractPbCharged F sM leave_s := by
      cases hL : leave_s <;> simp only [PrepayExtractPbStep.nextFrontier, hL, ite_true, ite_false, Bool.false_eq_true, hSsM] at hc
      · exact hc
      · exact (Finset.mem_sdiff.mp hc).1
    unfold extractPbCharged at h1; simp only [Finset.mem_insert, mem_insOpt_se] at h1
    rcases h1 with rfl | rfl | ht0 | hs0 | hr0 | hrest
    · exact Or.inl (H.hp.trans (by rw [hkm]))
    · exact Or.inr (Or.inl (H.hq.trans (by rw [hkm])))
    · exact Or.inr (Or.inr (Or.inl ht0))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hs0)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr0))))
    · cases hL : leave_s with
      | false =>
        simp only [hL, Bool.not_false, ite_true, mem_insOpt_se] at hrest
        rcases hrest with hsm | hcF
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hsm)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hcF)))))
      | true =>
        simp only [hL, Bool.not_true, Bool.false_eq_true, ite_false] at hrest
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hrest)))))
  have hpE_not_chS : ivP C rt (off + sz + 2) ∉ S.nextFrontier.charged := by
    intro hc
    rcases hS_ch_cases _ hc with he | he | ht0 | hs0 | hr0 | hsm | hcF
    · exact (interval_p_p_dist_gt_one C rt (j₁ := off + sz) (j₂ := off + sz + 2) le_rfl (by omega)).2.2 he.symm
    · exact (interval_p_q_dist_gt_one_left C rt ctx.hT (j₁ := off + sz) (j₂ := off + sz + 2) le_rfl (by omega)).2.2 he.symm
    · obtain ⟨h2, hm, he⟩ := ht_prov _ ht0
      exact (sub_merged_far_p ctx hsmall (k := sz - 2) (j := off + sz + 2) (by omega) (by omega)
        (by simpa only [show off + (sz - 2) + 1 = off + sz - 1 by omega] using hm)).2
        (by simpa only [show off + (sz - 2) + 1 = off + sz - 1 by omega] using he.symm)
    · exact (sub_upper_not_adj_any_p ctx hsmall (k := off + sz + 2) (by omega) (hsPrev_mem _ hs0).2).2 rfl
    · exact (sub_upper_not_adj_any_p ctx hsmall (k := off + sz + 2) (by omega) (hrCur_mem _ hr0)).2 rfl
    · exact (sub_upper_not_adj_any_p ctx hsmall (k := off + sz + 2) (by omega) (sub_rightSlot_mem ctx pinL false (by omega) hsm)).2 rfl
    · exact W.hfut_ch _ (ivP_mem_runFutureSet C rt (E := intLen C rt) (m := off + (sz - 1) + 1) (j := off + sz + 2) (by omega) (by omega)) hcF
  have hWx_not_chS : ∀ y ∈ Wx, y ∉ S.nextFrontier.charged := by
    intro y hy hc
    rcases hS_ch_cases y hc with rfl | rfl | ht0 | hs0 | hr0 | hsm | hcF
    · exact hWx.hp _ hy (off + sz) (by omega) (by omega) rfl
    · exact (hWx.hq _ hy (off + sz) (by omega) (by omega)
        (by simpa only [show off + (sz - 1) + 1 = off + sz by omega] using ctx.htri (sz - 1) (by omega))).2 rfl
    · obtain ⟨h2, hm, rfl⟩ := ht_prov _ ht0
      exact (hWx.ht _ hy (sz - 2) (by omega) (by simpa only [show off + (sz - 2) + 1 = off + sz - 1 by omega] using hm)).2
        (by simp [show off + (sz - 2) + 1 = off + sz - 1 by omega])
    · have hd := sub_upper_dist_q ctx (hsPrev_mem y hs0).2; dsimp only at hd
      exact (hWx.hq y hy (off + (sz - 2) + 1) (by omega) (by omega) (ctx.htri (sz - 2) (by omega))).1 hd
    · have hd := sub_upper_dist_q ctx (hrCur_mem y hr0); dsimp only at hd
      exact (hWx.hq y hy (off + (sz - 1) + 1) (by omega) (by omega) (ctx.htri (sz - 1) (by omega))).1 hd
    · have hd := sub_upper_dist_q ctx (sub_rightSlot_mem ctx pinL false (by omega) hsm); dsimp only at hd
      exact (hWx.hq y hy (off + (sz - 1) + 1) (by omega) (by omega) (ctx.htri (sz - 1) (by omega))).1 hd
    · exact W.hWx_ch y hy hcF
  have hpE_only_pB : ∀ x ∈ S.nextFrontier.proc, dist x (ivP C rt (off + sz + 2)) = 1 → x = S.pB := by
    intro x hx hd
    rcases Finset.mem_insert.mp hx with rfl | hxF
    · rfl
    · exfalso
      rcases H.hproc x hxF with hxA | ⟨i, hi, rfl | rfl⟩ | ⟨i, hi, hm, rfl⟩
      · exact (hEsep.hp (off + sz + 2) (by omega) (by omega) x hxA).2 hd
      · exact (interval_p_p_dist_gt_one C rt (j₁ := off + i + 1) (j₂ := off + sz + 2) (by omega) (by omega)).2.1 hd
      · exact (interval_p_q_dist_gt_one_left C rt ctx.hT (j₁ := off + i + 1) (j₂ := off + sz + 2) (by omega) (by omega)).2.1 hd
      · exact (sub_merged_far_p ctx hsmall (k := i) (j := off + sz + 2) (by omega) (by omega) hm).1 hd
  have hsm_E : ∀ u, S.nextFrontier.sCur = some u → dist (ivP C rt (off + sz + 2)) u ≠ 1 ∧ ivP C rt (off + sz + 2) ≠ u := by
    intro u hu
    have hsm : sM = some u := by
      change (if leave_s then S.sM else none) = some u at hu
      rw [hSsM] at hu; split at hu
      · exact hu
      · cases hu
    have hUu := sub_rightSlot_mem ctx pinL false (by omega) hsm
    exact ⟨(sub_upper_not_adj_any_p ctx hsmall (k := off + sz + 2) (by omega) hUu).1,
      (sub_upper_not_adj_any_p ctx hsmall (k := off + sz + 2) (by omega) hUu).2⟩
  have htarget_of_cd : ∀ v, v ∈ F.charged ∪ runDeferred F ∪ insOpt sM ∅ →
      v ∈ insert (ivP C rt (off + sz + 2)) (insert S.qB (insOpt (if leave_s then S.sM else none)
        (insert S.pB S.nextFrontier.charged))) := by
    intro v hv
    have hin : v ∈ insOpt (if leave_s then S.sM else none) S.nextFrontier.charged := by
      have h1 : v ∈ extractPbCharged F sM false := by
        unfold extractPbCharged; simp only [Bool.not_false, ite_true, Finset.mem_insert, mem_insOpt_se]
        rcases Finset.mem_union.mp hv with hcd | hsm
        · rcases Finset.mem_union.mp hcd with hc | hd
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hc)))))
          · rcases (mem_deferred (F := F)).mp hd with rfl | rfl | ht0 | hs0 | hr0 | hrn0
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl ht0))
            · exact Or.inr (Or.inr (Or.inr (Or.inl hs0)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr0))))
            · rw [hrn] at hrn0; cases hrn0
        · rcases mem_insOpt_se.mp hsm with hsm | h0
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hsm)))))
          · exact False.elim (Finset.notMem_empty _ h0)
      by_cases hL : leave_s = true
      · by_cases hvs : sM = some v
        · exact mem_insOpt_se.mpr (Or.inl (by rw [hSsM, hL]; exact hvs))
        · refine mem_insOpt_se.mpr (Or.inr ?_)
          simp only [PrepayExtractPbStep.nextFrontier, hL, ite_true, hSsM]
          refine Finset.mem_sdiff.mpr ⟨?_, fun h => by rcases mem_insOpt_se.mp h with h1' | h0; exact hvs h1'; exact Finset.notMem_empty _ h0⟩
          unfold extractPbCharged at h1 ⊢
          simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, Finset.mem_insert, mem_insOpt_se] at h1 ⊢
          rcases h1 with rfl | rfl | h1 | h1 | h1 | h1 | h1
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl h1))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
          · exact absurd h1 hvs
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h1))))
      · have hLf : leave_s = false := Bool.eq_false_iff.mpr hL
        simp only [hLf, Bool.false_eq_true, ite_false, mem_insOpt_se, PrepayExtractPbStep.nextFrontier, hSsM]
        exact Or.inr h1
    simp only [Finset.mem_insert, mem_insOpt_se] at hin ⊢
    rcases hin with hs | hc
    · exact Or.inr (Or.inr (Or.inl hs))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hc)))
  have hact := subRunWin_active_nbs ctx hsmall hsz hEsep hWx
    (fun _ h => absurd h (Finset.notMem_empty _)) (fun _ h => absurd h (Finset.notMem_empty _)) H W ht_prov
  have hnn : C.poly.next (C.poly.next (intVert C rt (off + (sz - 1) + 1))) = intVert C rt (off + sz + 2) := by
    rw [hkm, next_intVert, next_intVert]
  let Sw : Finset Plane := unitNbs M.X (ivP C rt (off + sz + 2)) ∩ S.nextFrontier.charged
  obtain ⟨F1, hproc1, hch1, hp1, hq1, hs1, hpre1, hcov1, hP1⟩ :=
    outer_extractRunToFrontier_prepay_cov (end_ext := 0) C W.hcov hP0 S (hSsM.symm ▸ hpend_done) Sw
      Finset.inter_subset_right
      (by rw [hnn]; exact Finset.inter_subset_left)
      (by rw [hkm, next_intVert, hSpB])
      (by rw [hkm, next_intVert]; exact htriB)
      (by rw [hkm, next_intVert, next_intVert, hSqB])
      (by rw [hnn]; exact hpE_not_proc)
      (by rw [hnn]; exact hpE_not_chS)
      (by
        rw [hnn, hSqB]; intro h
        have hd := (ivQ_dists C rt (off + sz + 1)).2
        rw [show off + sz + 1 + 1 = off + sz + 2 by omega] at hd
        change dist (C.poly.v (intVert C rt (off + sz + 2))) (ivQ C rt (off + sz + 1)) = 1 at hd
        rw [h, dist_self] at hd; exact zero_ne_one hd)
      (by rw [hnn]; exact fun u hu => (hsm_E u hu).2.symm)
      (by rw [hnn]; exact hpE_only_pB)
      (by
        rw [hnn]; refine Nat.le_zero.mpr (Finset.card_eq_zero.mpr ?_)
        rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
        obtain ⟨hnb, hch⟩ := Finset.mem_inter.mp hv
        exact (Finset.mem_sdiff.mp hch).2 (Finset.mem_inter.mpr ⟨hnb, (Finset.mem_sdiff.mp hch).1⟩))
      (by rw [hnn]; exact fun u hu => (hsm_E u hu).1)
      hrn
      (by
        rw [hnn]; intro x hx v hv
        rcases hx with (rfl | rfl | ht0) | rfl
        · have hv1 := hact.1 hv
          rcases Finset.mem_insert.mp hv1 with rfl | hv2
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mem_insOpt_se.mpr (Or.inr (hSpB ▸ Finset.mem_insert_self _ _))))
          · rcases Finset.mem_insert.mp hv2 with rfl | hcd
            · exact htarget_of_cd _ (Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_deferred (F := F)).mpr (Or.inr (Or.inl rfl)))))
            · exact htarget_of_cd v hcd
        · have hv1 := hact.2.1 rfl hv
          rcases Finset.mem_insert.mp hv1 with rfl | hv2
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mem_insOpt_se.mpr (Or.inr (hSpB ▸ Finset.mem_insert_self _ _))))
          · rcases Finset.mem_insert.mp hv2 with rfl | hcd
            · exact Finset.mem_insert_of_mem (hSqB ▸ Finset.mem_insert_self _ _)
            · exact htarget_of_cd v hcd
        · exact htarget_of_cd v (hact.2.2 x ht0 hv)
        · rw [hSpB] at hv
          have hnbB' := (OuterChordBridge.deg4_tri_tri_unitNbs C (intVert C rt (off + sz + 1)) hdegB
            (by rw [prev_intVert_succ]; simpa only [hkm] using ctx.htri (sz - 1) (by omega)) htriB).2.2.2.2.2.2.2
          rw [prev_intVert_succ, next_intVert] at hnbB'; rw [hnbB'] at hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact htarget_of_cd _ (Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_deferred (F := F)).mpr (Or.inl (H.hp.trans (by rw [hkm])).symm))))
          · exact Finset.mem_insert_self _ _
          · exact htarget_of_cd _ (Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_deferred (F := F)).mpr (Or.inr (Or.inl (H.hq.trans (by rw [hkm])).symm)))))
          · exact Finset.mem_insert_of_mem (hSqB ▸ Finset.mem_insert_self _ _))
  rw [hnn] at hproc1 hp1 hcov1
  have hpre_sub : F1.preSet ⊆ unitNbs M.X F1.pCur \ (F1.charged ∪ F1.deferred) := by
    intro y hy
    have hmem : y ∈ Sw := hpre1 ▸ hy
    obtain ⟨hnb, hchS⟩ := Finset.mem_inter.mp hmem
    refine Finset.mem_sdiff.mpr ⟨hp1.symm ▸ hnb, fun hcd => ?_⟩
    rcases Finset.mem_union.mp hcd with hc | hd
    · rw [hch1] at hc
      rcases Finset.mem_insert.mp hc with rfl | hc'
      · exact S.nextFrontier.hp_not_ch hchS
      · exact (Finset.mem_sdiff.mp hc').2 hmem
    · rcases (mem_frontierDeferred_se F1 y).mp hd with rfl | hq' | hs'
      · rw [hp1] at hchS; exact hpE_not_chS hchS
      · rw [hq1] at hq'; cases hq'; exact (S.nextFrontier.hq_sub S.qB rfl).2.2 hchS
      · exact (S.nextFrontier.hs_sub y (hs1.symm.trans hs')).2.2 hchS
  have hpre_disj : Disjoint F1.preSet
      (futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1))) := by
    refine Finset.disjoint_left.mpr fun y hy hfut => ?_
    obtain ⟨hnb, hchS⟩ := Finset.mem_inter.mp (hpre1 ▸ hy)
    rw [hnbE] at hnb; simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
    rcases hnb with rfl | rfl | rfl
    · exact S.nextFrontier.hp_not_ch (by change S.pB ∈ S.nextFrontier.charged; rw [hSpB]; exact hchS)
    · obtain ⟨_, j, hj, _, hbj, _⟩ := (mem_futureSelSet_iff C _ _ _ _).mp hfut
      have hnext : blockOf rule.la t + 1 < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length := by
        rw [← OuterMidCorner.blockOf_succ]; omega
      have hyWx : ivP C rt (off + sz + 3) ∈ Wx := by
        rw [mem_cleanWx_iff]; refine ⟨hnext, ?_⟩
        show C.poly.v (intVert C rt (off + sz + 3)) = _
        rw [show off + sz + 3 = intLen C rt + 1 by omega]
      exact hWx_not_chS _ hyWx hchS
    · exact (S.nextFrontier.hq_sub S.qB rfl).2.2 (by rw [hSqB]; exact hchS)
  have hown1 : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) F1.proc := by
    rw [hproc1, OuterMidCorner.blockOf_succ]
    refine ownedBefore_insert C (ownedBefore_insert C hown ?_) ?_
    · rw [hSpB]
      refine Or.inr ⟨blockOf rule.la t, Nat.lt_succ_self _, OuterMidCorner.blockOf_lt_length nodeGeom ht, .p1, ?_⟩
      have hpos : winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + 1 ≤
          winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1) := by
        rw [winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) ht]; omega
      have hsub : winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1) - 1 =
          winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + (off + sz + 1) := by
        rw [winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) ht]; omega
      show OuterChordApply.LeftEndpoint C _ _ _ _ .p1 (C.poly.v (intVert C rt (off + sz + 1)))
      rw [intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le (off + sz + 1), ← hsub]
      exact OuterChordApply.LeftEndpoint.p1 hpos
    · refine Or.inl ?_
      rw [hE_eq, intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le (intLen C rt),
        ← winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) ht]
  have hs_wit : ∀ u, F1.sCur = some u → ∃ q ∈ F1.proc, q ≠ F1.pCur ∧ dist q u = 1 := by
    intro u hu
    have hsm : sM = some u := by
      rw [hs1, hSsM] at hu; split at hu
      · exact hu
      · cases hu
    refine ⟨F.qPrev, ?_, ?_, ?_⟩
    · rw [hproc1]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem F.hq_mem)
    · rw [hp1, H.hq, hkm]
      exact (interval_p_q_dist_gt_one_left C rt ctx.hT (j₁ := off + sz) (j₂ := off + sz + 2) le_rfl (by omega)).2.2
    · have hd := sub_upper_dist_q ctx (sub_rightSlot_mem ctx pinL false (by omega) hsm)
      dsimp only at hd; rw [H.hq]; exact hd
  have hsh_pay : t + 1 < rule.nodes.length → SharedEntryPayloadV2 C (cycShift (numIntervals_pos C) r0 (t + 1)) F1 := by
    intro ht1 u hu
    have hu0 := hu
    rw [hs1, hSsM] at hu
    have hLtrue : leave_s = true := by
      by_cases hL : leave_s = true
      · exact hL
      · have hLf : leave_s = false := Bool.eq_false_iff.mpr hL
        rw [hLf] at hu; simp at hu
    have hsm : sM = some u := by rw [hLtrue] at hu; simpa using hu
    have hem1_eq : em_out = 1 := by
      by_contra hne
      rcases hem1 hne with hf | hnone
      · exact absurd hLtrue (by simp [hf])
      · change subRightSlot ctx pinL false (sz - 1) = some u at hsm
        rw [hnone] at hsm; cases hsm
    obtain ⟨hc2, hRB, hJ, hLA, w, hw1, hw2⟩ := hshared hem1_eq ht1 hLtrue u hsm
    rw [cycShift_succ_se]
    exact sharedEntryPayloadV2_of_sub_exit ctx hsz hE_eq hc2 hRB hJ hLA hw1 hw2 (pinL := pinL)
      (fun u' hu' => by rw [hs1, hSsM, hLtrue] at hu'; simpa using hu') u hu0
  exact winInv3V2_finish_nonM1_std_shared hg hcf ht hnm1 htL.symm hem2
    (fun hne => by
      rw [hs1, hSsM]
      rcases hem1 hne with hf | hnone
      · simp [hf]
      · simp [hnone])
    hown1 (by rwa [← hlast]) (by rw [hq1]; rfl) hs_wit hpre_sub hpre_disj hsh_pay hP1

end SubStripEngineV2

/-- V2 trajectory-indexed clean-strip execution (`.std` exit, `em_out ∈ {0, 1}`). -/
theorem clean_v10_exec_ctrl_std_v2 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    {tL_in : Bool} {Jf : JuncFrontier M} {Jp : JuncPool} {em_in pid_in : ℕ}
    (hcov : JuncCovV2 C (cycShift (numIntervals_pos C) r0 t) tL_in Jf)
    (hpool : SoundJuncPoolV2 C (cycShift (numIntervals_pos C) r0 t) Jf Jp)
    (hinv : WinInv3V2 C nodeGeom r0 rule pid_in em_in t Jf)
    (hnot_m1In : ∀ Fmi, Jf ≠ .m1In Fmi)
    (hlfree : em_in = 1 → 0 < t →
      LFreeAt C (cycShift (numIntervals_pos C) r0 t) ∧
      v10ColState C (cycShift (numIntervals_pos C) r0 t) 1 = .st2)
    (hS : CleanStrip C (cycShift (numIntervals_pos C) r0 t))
    (hend : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hreal : hReal C (cycShift (numIntervals_pos C) r0 t) ≤ 3)
    {cap : ℕ}
    (selected : Bool)
    (hsel_info : ∀ Fm P14, Jf = .m1 Fm → Jp = .m1 P14 → selected = true →
      em_in = 2 ∧ (CertRule.poolGet pid_in).1 = .m1 P14 ∧
      let rM1 := cycShift (numIntervals_pos C) r0 (t - 1)
      IsM1Edge C rM1 ∧ OuterM1Credits.m1Delta C rM1 ≤ Real.pi / 3 ∧
      ∃ sOpt : Option Plane,
        (∀ s, sOpt = some s → s ∈ v10Upper C (cycShift (numIntervals_pos C) r0 t) 1) ∧
        (cornerUpperR_gen C rM1 \ (match sOpt with | none => ∅ | some s => {s})).card ≤ 1)
    (T : FixPoolTable) (hT : T.closedOK = true) (ctrl : ℕ → ℕ)
    (hstep : ∀ k < intLen C (cycShift (numIntervals_pos C) r0 t) - 4,
      let r := cycShift (numIntervals_pos C) r0 t
      (ctrl k, ctrl (k + 1),
        (v10RawBranch C r k).params (v10EffectiveRawState C r k) (v10ColState C r (k + 2))) ∈ T.edges)
    (hfin : 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) →
      let r := cycShift (numIntervals_pos C) r0 t
      let n := intLen C r - 4
      let s := v10EffectiveState C r cap n
      let c := effectiveLast (v10ColState C r (n + 2))
      let b := frozenFinishBranch s (v10RawBranch C r n)
      (ctrl n, ctrl (n + 1), b.params s c) ∈ T.edges)
    (P_out : List DP13) {em_out pid_out : ℕ} (hem2 : em_out ≠ 2) (leave_s : Bool)
    (hleave : em_out ≠ 1 → leave_s = false)
    (hshared_out : em_out = 1 → t + 1 < rule.nodes.length →
      ∀ u, (if leave_s then
        (if v10ColState C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t) - 2) = .st1R
          then none else v10RightSlot C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t) - 2))
        else none) = some u →
        let r := cycShift (numIntervals_pos C) r0 t
        let r' := cycNext (numIntervals_pos C) r
        TriJunction C r ∧
        (∃ w, w ∈ apexUpper C r (intLen C r - 3) ∩ apexUpper C r' 0) ∧
        CleanAt C r' 0)
    (hinit_std : ∀ Fs P13, Jf = .std Fs → Jp = .std P13 →
      let r := cycShift (numIntervals_pos C) r0 t
      let c1 := effectiveFirst (v10ColState C r 1)
      let c1L := effectiveLast c1
      let P13' := poolPrepNonM1 tL_in true (t == 0) em_in P13
      (intLen C r = 3 →
        poolLeBool DP13.leBool P_out
          (poolExtractRunToFrontier false false c1L.hasR c1L.hasL false c1L.is3 leave_s 0
            (poolInitRunFromFrontier tL_in tL_in c1L.hasL c1L.qExt P13')) = true) ∧
      (4 ≤ intLen C r →
        poolLeBool DP10.leBool (T.poolAt (ctrl 0))
          (poolInitRunFromFrontier tL_in tL_in c1.hasL c1.qExt P13') = true))
    (hinit_m1 : ∀ Fm P14, Jf = .m1 Fm → Jp = .m1 P14 →
      let r := cycShift (numIntervals_pos C) r0 t
      let c1 := effectiveFirst (v10ColState C r 1)
      let c1L := effectiveLast c1
      let qb := if v10ColState C r 1 = .st2 then 1 else 2
      (intLen C r = 3 →
        poolLeBool DP13.leBool P_out
          (poolExtractRunToFrontier false false c1L.hasR c1L.hasL false c1L.is3 leave_s 0
            (poolInitRunFromM1 selected c1L.hasL (decide (v10ColState C r 1 = .st2)) c1L.qExt qb P14)) = true) ∧
      (4 ≤ intLen C r →
        poolLeBool DP10.leBool (T.poolAt (ctrl 0))
          (poolInitRunFromM1 selected c1.hasL (decide (v10ColState C r 1 = .st2)) c1.qExt qb P14) = true))
    (hexit_ge4 : 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) →
      let r := cycShift (numIntervals_pos C) r0 t
      let n := intLen C r - 4
      let s := v10EffectiveState C r cap n
      let c := effectiveLast (v10ColState C r (n + 2))
      let b := frozenFinishBranch s (v10RawBranch C r n)
      let fS := frozenNormalize cap (frozenAdvance s (n + 2) c b)
      poolLeBool DP13.leBool P_out
        (poolExtractRunToFrontier true fS.prevPrev.hasR fS.prev.hasR fS.prev.hasL fS.merged fS.prev.is3
          leave_s 0 (T.poolAt (ctrl (n + 1)))) = true) :
    ∃ F' : Frontier M,
      JuncCovV2 C (cycShift (numIntervals_pos C) r0 (t + 1)) true (.std F') ∧
      SoundJuncPoolV2 C (cycShift (numIntervals_pos C) r0 (t + 1)) (.std F') (.std P_out) ∧
      WinInv3V2 C nodeGeom r0 rule pid_out em_out (t + 1) (.std F') := by
  classical
  set r := cycShift (numIntervals_pos C) r0 t
  have ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = true := by
    by_contra hne
    exact (hg.hmatch t ht).2.2.2.2.2.2.1 (Bool.eq_false_iff.mpr hne) hnm1 (intVert_zero C r ▸ hS.htri 0 (by omega))
  have hWx : RunWxSep C r (intLen C r) (cleanWx C nodeGeom r0 rule t) :=
    runWxSep_cleanWx hg hcf ht hnm1 hhasT hS
  have hU0 : RunUSep C r (intLen C r) ∅ := runUSep_empty C r (intLen C r)
  have hmono13 : ∀ {F' : Frontier M} {Q : List DP13},
      SoundPool13 F' Q → poolLeBool DP13.leBool P_out Q = true → SoundPool13 F' P_out := fun ⟨d, hd, hs⟩ hle =>
    let ⟨w, hw, hdw⟩ := List.any_eq_true.mp (List.all_eq_true.mp hle d hd)
    ⟨w, hw, SoundDP13.mono_leBool hdw hs⟩
  have hmono10 : ∀ {anchor : Finset Plane} {F1 : RunFrontier M} {Q : List DP10},
      AnchoredPrepay.SoundPool10Pre anchor (entryPending C r) F1 anchor (pendingFrom C r 1) Q →
      poolLeBool DP10.leBool (T.poolAt (ctrl 0)) Q = true →
      AnchoredPrepay.SoundPool10Pre anchor (entryPending C r) F1 anchor (pendingFrom C r 1)
        (T.poolAt (ctrl 0)) := fun ⟨d, hd, hs⟩ hle =>
    let ⟨w, hw, hdw⟩ := List.any_eq_true.mp (List.all_eq_true.mp hle d hd)
    ⟨w, hw, AnchoredPrepay.SoundDP10Pre.mono_leBool hdw hs⟩
  cases Jf with
  | m1In Fmi => exact absurd rfl (hnot_m1In Fmi)
  | std Fs =>
    cases Jp with
    | m1 _ => exact False.elim hpool
    | std P13 =>
      obtain ⟨F0, _, _, _, _, _, _, hq_tL, hsh0, hP0, hpb⟩ :=
        winInv3_prep_nonM1_std hg hcf ht hnm1 ht0.symm rfl hcov hpool.toSoundJuncPool
          (OuterRuleSound.winInv3_of_winInv3V2_std ht hinv hlfree)
      have hU_init : Disjoint F0.proc ∅ ∧ (∀ u ∈ (∅ : Finset Plane), u ∉ F0.charged) ∧ (∀ u ∈ (∅ : Finset Plane), F0.sCur ≠ some u) :=
        ⟨Finset.disjoint_empty_right _, fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _)⟩
      by_cases hlen3 : intLen C r = 3
      · obtain ⟨ic, F1, hE1, hL1, hW1, hO1, hpend1, hP1⟩ :=
          v10_init_fromFrontier_win_len3 hg hcf ht hnm1 hhasT hpb hP0 hS hlen3 hsh0 ∅
            (runUSep_empty C r 3) hU_init
        let c1L := effectiveLast (effectiveFirst (v10ColState C r 1))
        let sM := if v10ColState C r 1 = .st1R then none else v10RightSlot C r 1
        have hsM_eq : sM.isSome = c1L.hasR := by
          cases hc : v10ColState C r 1 <;> simp [sM, c1L, hc, effectiveFirst, effectiveLast, V10ColState.hasR, v10RightSlot_isSome]
        obtain ⟨F', hcov', hP', hinv'⟩ := runWin_extract_std_v2 hg hcf ht hnm1 hhasT hS hE1 hL1
          (by change RunWinInv C r (intLen C r) 1 _ ∅ F0.proc F1; rw [hlen3]; exact hW1)
          hU0 hO1 (by change 1 + 2 = intLen C r; omega) sM (fun sm hsm => by dsimp only [sM] at hsm; split at hsm <;> [cases hsm; exact hsm]) hpend1 hP1
          false false c1L.hasL false c1L.is3 leave_s
          (by rw [hL1.hs]; rfl)
          (by rw [hL1.hr]; simp [firstLeftSlot, c1L]; cases v10ColState C r 1 <;> rfl)
          (fun h => by rw [hL1.ht] at h; simp at h)
          (fun _ => by dsimp only [c1L]; cases v10ColState C r 1 <;> rfl)
          hem2 hleave (by simpa only [show intLen C r - 2 = 1 by omega] using hshared_out)
        refine ⟨F', hcov', hmono13 (F' := F') hP' ?_, hinv'⟩
        rw [hsM_eq, hq_tL]; exact (hinit_std Fs P13 rfl rfl).1 hlen3
      · have hge4 : 4 ≤ intLen C r := by omega
        set n := intLen C r - 4
        have hn_eq : n + 4 = intLen C r := by omega
        obtain ⟨F1, hE1, hR1, hW1, hO1, hP1⟩ :=
          v10_init_fromFrontier_win hg hcf ht hnm1 hhasT hpb hP0 hS hend hsh0 ∅ hU0 hU_init
        have hP1_T := hmono10 hP1 (by rw [hq_tL]; exact (hinit_std Fs P13 rfl rfl).2 hge4)
        obtain ⟨G, hLG, hWG, hOG, hpendG, hPG⟩ :=
          clean_v10_ctrl_table_run_win hg ht hnm1 hhasT hS T hT ctrl
            (cap := cap) (E := intLen C r) (n := n) hn_eq.le hreal hstep (hfin hge4)
            hE1 hR1 hW1 hWx hU0 hO1 hP1_T
        obtain ⟨hsM_eq, hs_eq, hr_eq, ht_eq, hist3⟩ := frozenFinal_extract_flags hS (cap := cap) (n := n) hn_eq.le hLG
        let sM := if v10ColState C r (n + 2) = .st1R then none else v10RightSlot C r (n + 2)
        obtain ⟨F', hcov', hP', hinv'⟩ := runWin_extract_std_v2 hg hcf ht hnm1 hhasT hS hE1 hLG hWG hU0 hOG
          (by omega) sM (fun sm hsm => by dsimp only [sM] at hsm; split at hsm <;> [cases hsm; exact hsm])
          (hpendG hn_eq) hPG true _ _ _ _ leave_s hs_eq hr_eq ht_eq (fun _ => hist3)
          hem2 hleave (by simpa only [show intLen C r - 2 = n + 2 by omega] using hshared_out)
        refine ⟨F', hcov', hmono13 (F' := F') hP' ?_, hinv'⟩
        rw [hsM_eq]; exact hexit_ge4 hge4
  | m1 Fm =>
    cases Jp with
    | std _ => exact False.elim hpool
    | m1 P14 =>
      have hU_init : Disjoint Fm.proc ∅ ∧ (∀ u ∈ (∅ : Finset Plane), u ∉ Fm.charged) ∧ (∀ u ∈ (∅ : Finset Plane), Fm.qLeft ≠ some u) :=
        ⟨Finset.disjoint_empty_right _, fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _)⟩
      have hcov_m1 : JuncCovV2 C r false (.m1 Fm) := by
        cases tL_in with | false => exact hcov | true => exact absurd hcov.2 (by decide)
      by_cases hlen3 : intLen C r = 3
      · obtain ⟨ic, F1, hE1, hL1, hW1, hO1, hpend1, hP1⟩ :=
          OuterRuleSound.v10_init_fromM1_win_len3_v2 hg hcf ht hnm1 hhasT hcov_m1 hpool hinv hS hlen3
            selected (hsel_info Fm P14 rfl rfl) ∅ (runUSep_empty C r 3) hU_init
        let c1L := effectiveLast (effectiveFirst (v10ColState C r 1))
        let sM := if v10ColState C r 1 = .st1R then none else v10RightSlot C r 1
        have hsM_eq : sM.isSome = c1L.hasR := by
          cases hc : v10ColState C r 1 <;> simp [sM, c1L, hc, effectiveFirst, effectiveLast, V10ColState.hasR, v10RightSlot_isSome]
        obtain ⟨F', hcov', hP', hinv'⟩ := runWin_extract_std_v2 hg hcf ht hnm1 hhasT hS hE1 hL1
          (by change RunWinInv C r (intLen C r) 1 _ ∅ _ F1; rw [hlen3]; exact hW1)
          hU0 hO1 (by change 1 + 2 = intLen C r; omega) sM (fun sm hsm => by dsimp only [sM] at hsm; split at hsm <;> [cases hsm; exact hsm]) hpend1 hP1
          false false c1L.hasL false c1L.is3 leave_s
          (by rw [hL1.hs]; rfl)
          (by rw [hL1.hr]; simp [firstLeftSlot, c1L]; cases v10ColState C r 1 <;> rfl)
          (fun h => by rw [hL1.ht] at h; simp at h)
          (fun _ => by dsimp only [c1L]; cases v10ColState C r 1 <;> rfl)
          hem2 hleave (by simpa only [show intLen C r - 2 = 1 by omega] using hshared_out)
        refine ⟨F', hcov', hmono13 (F' := F') hP' ?_, hinv'⟩
        rw [hsM_eq]; exact (hinit_m1 Fm P14 rfl rfl).1 hlen3
      · have hge4 : 4 ≤ intLen C r := by omega
        set n := intLen C r - 4
        have hn_eq : n + 4 = intLen C r := by omega
        obtain ⟨F1, hE1, hR1, hW1, hO1, hP1⟩ :=
          OuterRuleSound.v10_init_fromM1_win_v2 hg hcf ht hnm1 hhasT hcov_m1 hpool hinv hS hend
            selected (hsel_info Fm P14 rfl rfl) ∅ hU0 hU_init
        have hP1_T := hmono10 hP1 ((hinit_m1 Fm P14 rfl rfl).2 hge4)
        obtain ⟨G, hLG, hWG, hOG, hpendG, hPG⟩ :=
          clean_v10_ctrl_table_run_win hg ht hnm1 hhasT hS T hT ctrl
            (cap := cap) (E := intLen C r) (n := n) hn_eq.le hreal hstep (hfin hge4)
            hE1 hR1 hW1 hWx hU0 hO1 hP1_T
        obtain ⟨hsM_eq, hs_eq, hr_eq, ht_eq, hist3⟩ := frozenFinal_extract_flags hS (cap := cap) (n := n) hn_eq.le hLG
        let sM := if v10ColState C r (n + 2) = .st1R then none else v10RightSlot C r (n + 2)
        obtain ⟨F', hcov', hP', hinv'⟩ := runWin_extract_std_v2 hg hcf ht hnm1 hhasT hS hE1 hLG hWG hU0 hOG
          (by omega) sM (fun sm hsm => by dsimp only [sM] at hsm; split at hsm <;> [cases hsm; exact hsm])
          (hpendG hn_eq) hPG true _ _ _ _ leave_s hs_eq hr_eq ht_eq (fun _ => hist3)
          hem2 hleave (by simpa only [show intLen C r - 2 = n + 2 by omega] using hshared_out)
        refine ⟨F', hcov', hmono13 (F' := F') hP' ?_, hinv'⟩
        rw [hsM_eq]; exact hexit_ge4 hge4

/-- V2 trajectory-indexed clean-strip execution (`.m1In` exit, `em_out = 2`). -/
theorem clean_v10_exec_ctrl_m1In_v2 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    (ht1 : t + 1 < rule.nodes.length)
    (hm1_next : (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true)
    (hdm_next : OuterM1Credits.m1Delta C (cycShift (numIntervals_pos C) r0 (t + 1)) ≤ Real.pi / 3)
    {tL_in : Bool} {Jf : JuncFrontier M} {Jp : JuncPool} {em_in pid_in : ℕ}
    (hcov : JuncCovV2 C (cycShift (numIntervals_pos C) r0 t) tL_in Jf)
    (hpool : SoundJuncPoolV2 C (cycShift (numIntervals_pos C) r0 t) Jf Jp)
    (hinv : WinInv3V2 C nodeGeom r0 rule pid_in em_in t Jf)
    (hnot_m1In : ∀ Fmi, Jf ≠ .m1In Fmi)
    (hlfree : em_in = 1 → 0 < t →
      LFreeAt C (cycShift (numIntervals_pos C) r0 t) ∧
      v10ColState C (cycShift (numIntervals_pos C) r0 t) 1 = .st2)
    (hS : CleanStrip C (cycShift (numIntervals_pos C) r0 t))
    (hend : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hreal : hReal C (cycShift (numIntervals_pos C) r0 t) ≤ 3)
    {cap : ℕ}
    (selected : Bool)
    (hsel_info : ∀ Fm P14, Jf = .m1 Fm → Jp = .m1 P14 → selected = true →
      em_in = 2 ∧ (CertRule.poolGet pid_in).1 = .m1 P14 ∧
      let rM1 := cycShift (numIntervals_pos C) r0 (t - 1)
      IsM1Edge C rM1 ∧ OuterM1Credits.m1Delta C rM1 ≤ Real.pi / 3 ∧
      ∃ sOpt : Option Plane,
        (∀ s, sOpt = some s → s ∈ v10Upper C (cycShift (numIntervals_pos C) r0 t) 1) ∧
        (cornerUpperR_gen C rM1 \ (match sOpt with | none => ∅ | some s => {s})).card ≤ 1)
    (T : FixPoolTable) (hT : T.closedOK = true) (ctrl : ℕ → ℕ)
    (hstep : ∀ k < intLen C (cycShift (numIntervals_pos C) r0 t) - 4,
      let r := cycShift (numIntervals_pos C) r0 t
      (ctrl k, ctrl (k + 1),
        (v10RawBranch C r k).params (v10EffectiveRawState C r k) (v10ColState C r (k + 2))) ∈ T.edges)
    (hfin : 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) →
      let r := cycShift (numIntervals_pos C) r0 t
      let n := intLen C r - 4
      let s := v10EffectiveState C r cap n
      let c := effectiveLast (v10ColState C r (n + 2))
      let b := frozenFinishBranch s (v10RawBranch C r n)
      (ctrl n, ctrl (n + 1), b.params s c) ∈ T.edges)
    (P_out : List DP13)
    {pid_out : ℕ}
    (hqB_corner :
      v10ColState C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t) - 2) ≠ .st3 →
        (cornerUpperL_gen C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t) - 3)).card ≤ 1 ∨
        ((cornerUpperL_gen C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t) - 3)).card ≤ 2 ∧
          ∀ sm, (if v10ColState C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t) - 2) = .st1R then none
              else v10RightSlot C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t) - 2)) = some sm →
            dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (intLen C (cycShift (numIntervals_pos C) r0 t) - 2 + 1)) sm = 1))
    (hinit_std : ∀ Fs P13, Jf = .std Fs → Jp = .std P13 →
      let r := cycShift (numIntervals_pos C) r0 t
      let c1 := effectiveFirst (v10ColState C r 1)
      let c1L := effectiveLast c1
      let P13' := poolPrepNonM1 tL_in true (t == 0) em_in P13
      (intLen C r = 3 →
        poolLeBool DP13.leBool P_out
          (poolExtractRunToM1In false false c1L.hasR c1L.hasL false c1L.is3
            (poolInitRunFromFrontier tL_in tL_in c1L.hasL c1L.qExt P13')) = true) ∧
      (4 ≤ intLen C r →
        poolLeBool DP10.leBool (T.poolAt (ctrl 0))
          (poolInitRunFromFrontier tL_in tL_in c1.hasL c1.qExt P13') = true))
    (hinit_m1 : ∀ Fm P14, Jf = .m1 Fm → Jp = .m1 P14 →
      let r := cycShift (numIntervals_pos C) r0 t
      let c1 := effectiveFirst (v10ColState C r 1)
      let c1L := effectiveLast c1
      let qb := if v10ColState C r 1 = .st2 then 1 else 2
      (intLen C r = 3 →
        poolLeBool DP13.leBool P_out
          (poolExtractRunToM1In false false c1L.hasR c1L.hasL false c1L.is3
            (poolInitRunFromM1 selected c1L.hasL (decide (v10ColState C r 1 = .st2)) c1L.qExt qb P14)) = true) ∧
      (4 ≤ intLen C r →
        poolLeBool DP10.leBool (T.poolAt (ctrl 0))
          (poolInitRunFromM1 selected c1.hasL (decide (v10ColState C r 1 = .st2)) c1.qExt qb P14) = true))
    (hexit_ge4 : 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) →
      let r := cycShift (numIntervals_pos C) r0 t
      let n := intLen C r - 4
      let s := v10EffectiveState C r cap n
      let c := effectiveLast (v10ColState C r (n + 2))
      let b := frozenFinishBranch s (v10RawBranch C r n)
      let fS := frozenNormalize cap (frozenAdvance s (n + 2) c b)
      poolLeBool DP13.leBool P_out
        (poolExtractRunToM1In true fS.prevPrev.hasR fS.prev.hasR fS.prev.hasL fS.merged fS.prev.is3
          (T.poolAt (ctrl (n + 1)))) = true) :
    ∃ Fmi' : M1InFrontier M,
      JuncCovV2 C (cycShift (numIntervals_pos C) r0 (t + 1)) true (.m1In Fmi') ∧
      SoundJuncPoolV2 C (cycShift (numIntervals_pos C) r0 (t + 1)) (.m1In Fmi') (.std P_out) ∧
      WinInv3V2 C nodeGeom r0 rule pid_out 2 (t + 1) (.m1In Fmi') := by
  classical
  set r := cycShift (numIntervals_pos C) r0 t
  have ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = true := by
    by_contra hne
    exact (hg.hmatch t ht).2.2.2.2.2.2.1 (Bool.eq_false_iff.mpr hne) hnm1 (intVert_zero C r ▸ hS.htri 0 (by omega))
  have hWx : RunWxSep C r (intLen C r) (cleanWx C nodeGeom r0 rule t) :=
    runWxSep_cleanWx hg hcf ht hnm1 hhasT hS
  have hU0 : RunUSep C r (intLen C r) ∅ := runUSep_empty C r (intLen C r)
  have hmonoM1 : ∀ {wB : Plane} {Fmi' : M1InFrontier M} {Q : List DP13},
      OuterRuleSound.SoundPoolM1InV2 wB Fmi' Q → poolLeBool DP13.leBool P_out Q = true →
      OuterRuleSound.SoundPoolM1InV2 wB Fmi' P_out := fun ⟨d, hd, hs⟩ hle =>
    let ⟨w, hw, hdw⟩ := List.any_eq_true.mp (List.all_eq_true.mp hle d hd)
    ⟨w, hw, OuterRuleSound.SoundM1InV2.mono_leBool hdw hs⟩
  have hmono10 : ∀ {anchor : Finset Plane} {F1 : RunFrontier M} {Q : List DP10},
      AnchoredPrepay.SoundPool10Pre anchor (entryPending C r) F1 anchor (pendingFrom C r 1) Q →
      poolLeBool DP10.leBool (T.poolAt (ctrl 0)) Q = true →
      AnchoredPrepay.SoundPool10Pre anchor (entryPending C r) F1 anchor (pendingFrom C r 1)
        (T.poolAt (ctrl 0)) := fun ⟨d, hd, hs⟩ hle =>
    let ⟨w, hw, hdw⟩ := List.any_eq_true.mp (List.all_eq_true.mp hle d hd)
    ⟨w, hw, AnchoredPrepay.SoundDP10Pre.mono_leBool hdw hs⟩
  have hqB_helper : ∀ {m : ℕ} (hmE : m + 2 = intLen C r), (v10ColState C r m).is3 = false →
      (cornerUpperL_gen C r (intLen C r - 3)).card ≤ 1 ∨
      ((cornerUpperL_gen C r (intLen C r - 3)).card ≤ 2 ∧
        ∀ sm, (if v10ColState C r m = .st1R then none else v10RightSlot C r m) = some sm →
          dist (ivQ C r (m + 1)) sm = 1) := by
    intro m hmE his3
    have hm_eq : intLen C r - 2 = m := by omega
    have hne3 : v10ColState C r (intLen C r - 2) ≠ .st3 := by
      rw [hm_eq]; intro h; rw [h] at his3; cases his3
    have h := hqB_corner hne3
    rwa [hm_eq] at h
  cases Jf with
  | m1In Fmi => exact absurd rfl (hnot_m1In Fmi)
  | std Fs =>
    cases Jp with
    | m1 _ => exact False.elim hpool
    | std P13 =>
      obtain ⟨F0, _, _, _, _, _, _, hq_tL, hsh0, hP0, hpb⟩ :=
        winInv3_prep_nonM1_std hg hcf ht hnm1 ht0.symm rfl hcov hpool.toSoundJuncPool
          (OuterRuleSound.winInv3_of_winInv3V2_std ht hinv hlfree)
      have hU_init : Disjoint F0.proc ∅ ∧ (∀ u ∈ (∅ : Finset Plane), u ∉ F0.charged) ∧ (∀ u ∈ (∅ : Finset Plane), F0.sCur ≠ some u) :=
        ⟨Finset.disjoint_empty_right _, fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _)⟩
      by_cases hlen3 : intLen C r = 3
      · obtain ⟨ic, F1, hE1, hL1, hW1, hO1, hpend1, hP1⟩ :=
          v10_init_fromFrontier_win_len3 hg hcf ht hnm1 hhasT hpb hP0 hS hlen3 hsh0 ∅
            (runUSep_empty C r 3) hU_init
        let c1L := effectiveLast (effectiveFirst (v10ColState C r 1))
        let sM := if v10ColState C r 1 = .st1R then none else v10RightSlot C r 1
        have hsM_eq : sM.isSome = c1L.hasR := by
          cases hc : v10ColState C r 1 <;> simp [sM, c1L, hc, effectiveFirst, effectiveLast, V10ColState.hasR, v10RightSlot_isSome]
        have his3 : c1L.is3 = (v10ColState C r 1).is3 := by dsimp only [c1L]; cases v10ColState C r 1 <;> rfl
        obtain ⟨Fmi', hcov', hP', hinv'⟩ := OuterRuleSound.runWin_extract_m1In_v2 hg hcf ht hnm1 hhasT ht1 hm1_next hdm_next hS hE1 hL1
          (by change RunWinInv C r (intLen C r) 1 _ ∅ F0.proc F1; rw [hlen3]; exact hW1)
          hO1 (by change 1 + 2 = intLen C r; omega) sM (fun sm hsm => by dsimp only [sM] at hsm; split at hsm <;> [cases hsm; exact hsm]) hpend1 hP1
          false false c1L.hasL false c1L.is3
          (by rw [hL1.hs]; rfl)
          (by rw [hL1.hr]; simp [firstLeftSlot, c1L]; cases v10ColState C r 1 <;> rfl)
          (fun h => by rw [hL1.ht] at h; simp at h)
          (fun _ => his3) (fun h => hqB_helper (m := 1) (by omega) (his3.symm.trans h))
        refine ⟨Fmi', hcov', hmonoM1 (wB := m1ActualB C (cycShift (numIntervals_pos C) r0 (t + 1))) (Fmi' := Fmi') hP' ?_, hinv'⟩
        rw [hsM_eq, hq_tL]; exact (hinit_std Fs P13 rfl rfl).1 hlen3
      · have hge4 : 4 ≤ intLen C r := by omega
        set n := intLen C r - 4
        have hn_eq : n + 4 = intLen C r := by omega
        obtain ⟨F1, hE1, hR1, hW1, hO1, hP1⟩ :=
          v10_init_fromFrontier_win hg hcf ht hnm1 hhasT hpb hP0 hS hend hsh0 ∅ hU0 hU_init
        have hP1_T := hmono10 hP1 (by rw [hq_tL]; exact (hinit_std Fs P13 rfl rfl).2 hge4)
        obtain ⟨G, hLG, hWG, hOG, hpendG, hPG⟩ :=
          clean_v10_ctrl_table_run_win hg ht hnm1 hhasT hS T hT ctrl
            (cap := cap) (E := intLen C r) (n := n) hn_eq.le hreal hstep (hfin hge4)
            hE1 hR1 hW1 hWx hU0 hO1 hP1_T
        obtain ⟨hsM_eq, hs_eq, hr_eq, ht_eq, hist3⟩ := frozenFinal_extract_flags hS (cap := cap) (n := n) hn_eq.le hLG
        let sM := if v10ColState C r (n + 2) = .st1R then none else v10RightSlot C r (n + 2)
        obtain ⟨Fmi', hcov', hP', hinv'⟩ := OuterRuleSound.runWin_extract_m1In_v2 hg hcf ht hnm1 hhasT ht1 hm1_next hdm_next hS hE1 hLG hWG hOG
          (by omega) sM (fun sm hsm => by dsimp only [sM] at hsm; split at hsm <;> [cases hsm; exact hsm])
          (hpendG hn_eq) hPG true _ _ _ _ hs_eq hr_eq ht_eq (fun _ => hist3)
          (fun h => hqB_helper (m := n + 2) (by omega) (hist3.symm.trans h))
        refine ⟨Fmi', hcov', hmonoM1 (wB := m1ActualB C (cycShift (numIntervals_pos C) r0 (t + 1))) (Fmi' := Fmi') hP' ?_, hinv'⟩
        rw [hsM_eq]; exact hexit_ge4 hge4
  | m1 Fm =>
    cases Jp with
    | std _ => exact False.elim hpool
    | m1 P14 =>
      have hU_init : Disjoint Fm.proc ∅ ∧ (∀ u ∈ (∅ : Finset Plane), u ∉ Fm.charged) ∧ (∀ u ∈ (∅ : Finset Plane), Fm.qLeft ≠ some u) :=
        ⟨Finset.disjoint_empty_right _, fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _)⟩
      have hcov_m1 : JuncCovV2 C r false (.m1 Fm) := by
        cases tL_in with | false => exact hcov | true => exact absurd hcov.2 (by decide)
      by_cases hlen3 : intLen C r = 3
      · obtain ⟨ic, F1, hE1, hL1, hW1, hO1, hpend1, hP1⟩ :=
          OuterRuleSound.v10_init_fromM1_win_len3_v2 hg hcf ht hnm1 hhasT hcov_m1 hpool hinv hS hlen3
            selected (hsel_info Fm P14 rfl rfl) ∅ (runUSep_empty C r 3) hU_init
        let c1L := effectiveLast (effectiveFirst (v10ColState C r 1))
        let sM := if v10ColState C r 1 = .st1R then none else v10RightSlot C r 1
        have hsM_eq : sM.isSome = c1L.hasR := by
          cases hc : v10ColState C r 1 <;> simp [sM, c1L, hc, effectiveFirst, effectiveLast, V10ColState.hasR, v10RightSlot_isSome]
        have his3 : c1L.is3 = (v10ColState C r 1).is3 := by dsimp only [c1L]; cases v10ColState C r 1 <;> rfl
        obtain ⟨Fmi', hcov', hP', hinv'⟩ := OuterRuleSound.runWin_extract_m1In_v2 hg hcf ht hnm1 hhasT ht1 hm1_next hdm_next hS hE1 hL1
          (by change RunWinInv C r (intLen C r) 1 _ ∅ _ F1; rw [hlen3]; exact hW1)
          hO1 (by change 1 + 2 = intLen C r; omega) sM (fun sm hsm => by dsimp only [sM] at hsm; split at hsm <;> [cases hsm; exact hsm]) hpend1 hP1
          false false c1L.hasL false c1L.is3
          (by rw [hL1.hs]; rfl)
          (by rw [hL1.hr]; simp [firstLeftSlot, c1L]; cases v10ColState C r 1 <;> rfl)
          (fun h => by rw [hL1.ht] at h; simp at h)
          (fun _ => his3) (fun h => hqB_helper (m := 1) (by omega) (his3.symm.trans h))
        refine ⟨Fmi', hcov', hmonoM1 (wB := m1ActualB C (cycShift (numIntervals_pos C) r0 (t + 1))) (Fmi' := Fmi') hP' ?_, hinv'⟩
        rw [hsM_eq]; exact (hinit_m1 Fm P14 rfl rfl).1 hlen3
      · have hge4 : 4 ≤ intLen C r := by omega
        set n := intLen C r - 4
        have hn_eq : n + 4 = intLen C r := by omega
        obtain ⟨F1, hE1, hR1, hW1, hO1, hP1⟩ :=
          OuterRuleSound.v10_init_fromM1_win_v2 hg hcf ht hnm1 hhasT hcov_m1 hpool hinv hS hend
            selected (hsel_info Fm P14 rfl rfl) ∅ hU0 hU_init
        have hP1_T := hmono10 hP1 ((hinit_m1 Fm P14 rfl rfl).2 hge4)
        obtain ⟨G, hLG, hWG, hOG, hpendG, hPG⟩ :=
          clean_v10_ctrl_table_run_win hg ht hnm1 hhasT hS T hT ctrl
            (cap := cap) (E := intLen C r) (n := n) hn_eq.le hreal hstep (hfin hge4)
            hE1 hR1 hW1 hWx hU0 hO1 hP1_T
        obtain ⟨hsM_eq, hs_eq, hr_eq, ht_eq, hist3⟩ := frozenFinal_extract_flags hS (cap := cap) (n := n) hn_eq.le hLG
        let sM := if v10ColState C r (n + 2) = .st1R then none else v10RightSlot C r (n + 2)
        obtain ⟨Fmi', hcov', hP', hinv'⟩ := OuterRuleSound.runWin_extract_m1In_v2 hg hcf ht hnm1 hhasT ht1 hm1_next hdm_next hS hE1 hLG hWG hOG
          (by omega) sM (fun sm hsm => by dsimp only [sM] at hsm; split at hsm <;> [cases hsm; exact hsm])
          (hpendG hn_eq) hPG true _ _ _ _ hs_eq hr_eq ht_eq (fun _ => hist3)
          (fun h => hqB_helper (m := n + 2) (by omega) (hist3.symm.trans h))
        refine ⟨Fmi', hcov', hmonoM1 (wB := m1ActualB C (cycShift (numIntervals_pos C) r0 (t + 1))) (Fmi' := Fmi') hP' ?_, hinv'⟩
        rw [hsM_eq]; exact hexit_ge4 hge4

end Erdos1066.Lower19_72.OuterV10SubExec
