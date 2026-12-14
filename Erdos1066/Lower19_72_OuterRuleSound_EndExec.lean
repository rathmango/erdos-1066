module

public import Erdos1066.Lower19_72_OuterRuleSound_Exits
import all Erdos1066.Lower19_72_OuterV10SubExec2

@[expose] public section

set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Step 5 (helper): V2 executors for the end-defect sub-strip families

`WinInv3V2` / `JuncCovV2` / `SoundJuncPoolV2` versions of the frozen `OuterV10SubExec2`
executors for `m5e` / `mnte` (`end_defect_v10_v2`), covering standard entry (through the
`WinInv3V2 → WinInv3` upgrade) and `M1` entry (through `sub_init_fromM1_win_v2` and
`winInv3_step_d3_fromM1_exact`).
-/

namespace Erdos1066.Lower19_72.OuterRuleSound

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

section EndDefectV2

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}

/-- **V2 `m5e`/`mnte` execution (`D = 3` and `D ≥ 4`), standard or `M1` entry, `em_out = 0`.** -/
theorem end_defect_v10_v2 {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
    {rule : RuleSpec} (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    (hD : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg_clean : ∀ k, 1 ≤ k → k + 1 < intLen C (cycShift (numIntervals_pos C) r0 t) →
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) k)).card = 4)
    (htri : ∀ k, k + 1 < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) k))
    (hdefect : EndDefectAt C (cycShift (numIntervals_pos C) r0 t)
      (intLen C (cycShift (numIntervals_pos C) r0 t) - 1))
    (etL : Bool)
    (hetL : etL = true ↔ isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t)
      (intLen C (cycShift (numIntervals_pos C) r0 t) - 1)))
    {F : JuncFrontier M} {Jp : JuncPool} {tL_in : Bool} {pid_in em_in pid_out : ℕ}
    (hcov : JuncCovV2 C (cycShift (numIntervals_pos C) r0 t) tL_in F)
    (hP : SoundJuncPoolV2 C (cycShift (numIntervals_pos C) r0 t) F Jp)
    (hinv : WinInv3V2 C nodeGeom r0 rule pid_in em_in t F)
    (hnot_m1In : ∀ Fmi, F ≠ .m1In Fmi)
    (hlfree : em_in = 1 → 0 < t →
      LFreeAt C (cycShift (numIntervals_pos C) r0 t) ∧
      v10ColState C (cycShift (numIntervals_pos C) r0 t) 1 = .st2)
    (selected : Bool)
    (hsel_info : ∀ P14, Jp = .m1 P14 → selected = true →
      em_in = 2 ∧ (CertRule.poolGet pid_in).1 = .m1 P14 ∧
      IsM1Edge C (cycShift (numIntervals_pos C) r0 (t - 1)) ∧
      OuterM1Credits.m1Delta C (cycShift (numIntervals_pos C) r0 (t - 1)) ≤ Real.pi / 3 ∧
      ∃ sOpt : Option Plane,
        (∀ s, sOpt = some s → s ∈ v10Upper C (cycShift (numIntervals_pos C) r0 t) 1) ∧
        (cornerUpperR_gen C (cycShift (numIntervals_pos C) r0 (t - 1)) \
          (match sOpt with | none => ∅ | some s => {s})).card ≤ 1)
    (P_out : List DP13)
    (hD3_std : intLen C (cycShift (numIntervals_pos C) r0 t) = 3 → ∀ P13, Jp = .std P13 →
      (em_in ≠ 1 ∨ t = 0) ∧
      poolLeBool DP13.leBool P_out
        (poolStepPlain13 0 etL true false
          (poolStepPlain13 1 true true false
            (poolStepPlain13 0 true tL_in (tL_in && true)
              (poolPrepNonM1 tL_in true (t == 0) em_in P13)))) = true)
    (hD3_m1 : intLen C (cycShift (numIntervals_pos C) r0 t) = 3 → ∀ P14, Jp = .m1 P14 →
      poolLeBool DP13.leBool P_out
        (poolStepPlain13 0 etL true false
          (poolStepPlain13 1 true true false
            (poolStepPlain13 0 true false false (poolCloseM1NonTri P14)))) = true)
    (hD4 : 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) →
      ∃ (ctx : SubStripCtx C (cycShift (numIntervals_pos C) r0 t) 0
          (intLen C (cycShift (numIntervals_pos C) r0 t) - 3)) (T : FixPoolTable) (ctrl : ℕ → ℕ),
        ctx.subConc 0 (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 + 1) < 600 * ddeg ∧
        (∀ i : Fin (intLen C (cycShift (numIntervals_pos C) r0 t) - 3),
          ctx.U i = v10Upper C (cycShift (numIntervals_pos C) r0 t) (i.val + 1)) ∧
        T.closedOK = true ∧
        (∀ P13, Jp = .std P13 →
          poolLeBool DP10.leBool (T.poolAt (ctrl 0))
            (poolInitRunFromFrontier tL_in tL_in (ctx.subColState 0).hasL (ctx.subColState 0).qExt
              (poolPrepNonM1 tL_in true (t == 0) em_in P13)) = true) ∧
        (∀ P14, Jp = .m1 P14 →
          poolLeBool DP10.leBool (T.poolAt (ctrl 0))
            (poolInitRunFromM1 selected (ctx.subColState 0).hasL (decide (ctx.subColState 0 = .st2))
              (ctx.subColState 0).qExt (if ctx.subColState 0 = .st2 then 1 else 2) P14) = true) ∧
        (∀ k < intLen C (cycShift (numIntervals_pos C) r0 t) - 3 - 1,
          (ctrl k, ctrl (k + 1),
            (ctx.subRawBranch k).params (ctx.subRawState k) (ctx.subColState (k + 1))) ∈ T.edges) ∧
        poolLeBool DP13.leBool P_out
          (poolStepPlain13 0 etL true false
            (poolExtractRunToFrontier
              (decide (2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) - 3))
              (ctx.subRawState (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 - 1)).prevPrev.hasR
              (ctx.subRawState (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 - 1)).prev.hasR
              (ctx.subRawState (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 - 1)).prev.hasL
              (ctx.subRawState (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 - 1)).merged
              false false 1
              (T.poolAt (ctrl (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 - 1))))) = true) :
    ∃ G : Frontier M,
      JuncCovV2 C (cycShift (numIntervals_pos C) r0 (t + 1)) etL (.std G) ∧
      SoundJuncPoolV2 C (cycShift (numIntervals_pos C) r0 (t + 1)) (.std G) (.std P_out) ∧
      WinInv3V2 C nodeGeom r0 rule pid_out 0 (t + 1) (.std G) := by
  classical
  cases F with
  | m1In Fmi => exact absurd rfl (hnot_m1In Fmi)
  | std Fs =>
    cases Jp with
    | m1 P14 => exact False.elim hP
    | std P13 =>
      have hinv1 := winInv3_of_winInv3V2_std ht hinv hlfree
      obtain ⟨G, hG1, hG2, hG3⟩ := end_defect_v10_std_winInv3 hg hcf ht hnm1 hhasT hD hdeg_clean htri
        hdefect etL hetL hcov hP hinv1 P_out
        (fun h3 => hD3_std h3 P13 rfl)
        (fun h4 => by
          obtain ⟨ctx, T, ctrl, h1, h2, h3, h4s, _, h5, h6⟩ := hD4 h4
          exact ⟨ctx, T, ctrl, h1, h2, h3, h4s P13 rfl, h5, h6⟩)
      exact ⟨G, hG1, hG2, winInv3V2_of_winInv3_std_ne1 (by decide) hG3⟩
  | m1 Fm =>
    cases Jp with
    | std P13 => exact False.elim hP
    | m1 P14 =>
      have htl : tL_in = false := hcov.2
      subst htl
      let rt := cycShift (numIntervals_pos C) r0 t
      have hlen_rt : intLen C (cycShift (numIntervals_pos C) r0 t) = intLen C rt := rfl
      by_cases h3 : intLen C (cycShift (numIntervals_pos C) r0 t) = 3
      · obtain ⟨G, h1, h2, h3'⟩ := winInv3_step_d3_fromM1_exact hg hcf ht hnm1 h3
          (le_of_eq (hdeg_clean 1 le_rfl (by omega))) (htri 0 (by omega)) (htri 1 (by omega))
          (by simpa only [show intLen C (cycShift (numIntervals_pos C) r0 t) - 1 = 2 by omega] using hdefect)
          etL
          (by simpa only [show intLen C (cycShift (numIntervals_pos C) r0 t) - 1 = 2 by omega] using hetL)
          (pid_out := pid_out) hcov hP.toSoundPoolM1Out hinv.hinv
        exact ⟨G, h1, SoundPool13.of_poolLeBool (hD3_m1 h3 P14 rfl) h2, h3'⟩
      · have h4 : 4 ≤ intLen C rt := by omega
        obtain ⟨ctx, T, ctrl, hsmall, hU_eq, hTok, _, hinit_m, hstep, hexit⟩ := hD4 h4
        have hinit := hinit_m P14 rfl
        let sz := intLen C rt - 3
        have hsz_eq : intLen C (cycShift (numIntervals_pos C) r0 t) - 3 = sz := rfl
        have hsz : 1 ≤ sz := by omega
        have hE_eq : 0 + sz + 3 = intLen C rt := by omega
        have hWx := subRunWxSep_protectedWx hg hcf ht hnm1 hhasT ctx hsmall hE_eq (htri (0 + sz + 1) (by omega))
        have hU := subRunUSep_empty ctx (0 + sz + 2) (fun i _ => by simpa only [Nat.zero_add] using hU_eq i)
        obtain ⟨hcovL, hinvL⟩ := m1GeomLift_winInv3 hg hcf ht.le hcov hinv.hinv
        obtain ⟨_, _, _, _, hWx_ch_clean, _, _, _, hqL_clean, _⟩ :=
          subEntrySep_of_m1Out hg hcf ht hnm1 hhasT ctx (E := 0 + sz + 2) hsmall hsz (by omega) (by omega) false
            (htri 0 (by omega)) (fun h => by cases h) hcovL hinvL
        have hnot : ∀ Fmi, (JuncFrontier.m1 (m1GeomLift Fm) : JuncFrontier M) ≠ .m1In Fmi := fun _ h => nomatch h
        have hb := OuterMidCorner.blockOf_lt_length nodeGeom ht
        have hm := hinv.hinv.hm1 Fm rfl
        have hWx_ch : ∀ y ∈ ProtectedWx C nodeGeom r0 rule t (0 + sz), y ∉ Fm.charged := by
          intro y hy hc
          have hcL : y ∈ (m1GeomLift Fm).charged := hc
          rcases Finset.mem_insert.mp hy with rfl | hy1
          · exact (winInv_deep_dist_gt_one hg hcf ht hnm1 hcovL hinvL.h2.hinv hnot (C.mem_X _)
              (interval_p_rightDeep hg ht hnm1 (j := 0 + sz + 3) (by omega) (by omega))).1 hcL
          · rcases Finset.mem_insert.mp hy1 with rfl | hyC
            · by_cases htrE : isTriEdge M.X C (intVert C rt (0 + sz + 2))
              · exact (winInv_deep_dist_gt_one hg hcf ht hnm1 hcovL hinvL.h2.hinv hnot (ivQ_mem_X C rt htrE)
                  (interval_q_rightDeep hg ht hnm1 (j := 0 + sz + 2) (by omega) (by omega) htrE)).1 hcL
              · exact htrE (by simpa only [isTriEdge, ivQ, next_intVert] using Fm.hcharged_sub hc)
            · exact hWx_ch_clean y hyC hc
        have hWx0 : ∀ y ∈ ProtectedWx C nodeGeom r0 rule t (0 + sz),
            ivP C rt 0 ≠ y ∧ ivQ C rt 0 ≠ y ∧ dist (ivQ C rt 0) y ≠ 1 := by
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy1
          · have h1 := interval_p_p_dist_gt_one C rt (j₁ := 0) (j₂ := 0 + sz + 3) (by omega) (by omega)
            have h2 := interval_p_q_dist_gt_one_left C rt ctx.hT (j₁ := 0) (j₂ := 0 + sz + 3) (by omega) (by omega)
            exact ⟨h1.2.2, h2.2.2, h2.2.1⟩
          · rcases Finset.mem_insert.mp hy1 with rfl | hyC
            · have h1 := interval_p_q_dist_gt_one_right C rt ctx.hT (j₁ := 0) (j₂ := 0 + sz + 2) (by omega) (by omega)
              have h2 := interval_q_q_dist_gt_one C rt ctx.hT (j₁ := 0) (j₂ := 0 + sz + 2) (by omega) (by omega)
              exact ⟨h1.2.2, h2.2.2, h2.2.1⟩
            · have hp := OuterGeomDischarge.deep_cleanWx_sep hcf ht hnm1
                (interval_p_leftDeep hg ht hnm1 (j := 0) (by omega)) hyC
              have hq := OuterGeomDischarge.deep_cleanWx_sep hcf ht hnm1
                (interval_q_leftDeep hg ht hnm1 (j := 0) (by omega) (htri 0 (by omega))) hyC
              exact ⟨hp.2.2, hq.2.2, hq.2.1⟩
        have hqL_Wx : ∀ q, Fm.qLeft = some q →
            ∀ y ∈ ProtectedWx C nodeGeom r0 rule t (0 + sz), q ≠ y := by
          intro q hq y hy he
          obtain ⟨_, _, _, _, _, _, _, h8, _⟩ := hqL_clean q hq
          obtain ⟨hb2, hbl2, hxL⟩ := hm.2.2.2.2.1 q hq
          rcases Finset.mem_insert.mp hy with rfl | hy1
          · exact (qLeft_sep_right_se2 hg hcf ht.le hm.1 hm.2.1 hm.2.2.1 hb2 hbl2 hxL hb le_rfl
              (by intro h; cases h) (interval_p_rightDeep hg ht hnm1 (j := 0 + sz + 3) (by omega) (by omega))).2.2 he
          · rcases Finset.mem_insert.mp hy1 with rfl | hyC
            · by_cases htrE : isTriEdge M.X C (intVert C rt (0 + sz + 2))
              · exact (qLeft_sep_right_se2 hg hcf ht.le hm.1 hm.2.1 hm.2.2.1 hb2 hbl2 hxL hb le_rfl
                  (by intro h; cases h) (interval_q_rightDeep hg ht hnm1 (j := 0 + sz + 2) (by omega) (by omega) htrE)).2.2 he
              · exact htrE (by
                  have hqX := (Fm.hq_sub q hq).1; rw [he] at hqX
                  simpa only [isTriEdge, ivQ, next_intVert] using hqX)
            · exact h8 y hyC he
        obtain ⟨F1, hEsep, hR0, hW0, hown1, hP1⟩ := sub_init_fromM1_win_v2 hg hcf ht hnm1 hhasT ctx hsmall hsz false
          (E := 0 + sz + 2) (by omega) (by omega) hU
          (by rw [hU_eq ⟨0, by omega⟩]; simp only [Nat.zero_add, Finset.sdiff_self, Finset.empty_subset])
          hWx0 (fun _ h => absurd h (Finset.notMem_empty _)) (htri 0 (by omega))
          (hdeg_clean 1 le_rfl (by omega)) (fun h => by cases h) hcov hP hinv hWx_ch hqL_Wx
          ⟨Finset.disjoint_empty_right _, fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _)⟩
          selected
          (fun hs => by
            obtain ⟨he2, hpg, hm1e, hdl, sOpt, hs1, hs2⟩ := hsel_info P14 rfl hs
            exact ⟨he2, hpg, hm1e, hdl,
              ⟨hdeg_clean 1 le_rfl (by omega), htri 1 (by omega), htri 0 (by omega)⟩, sOpt,
              fun s h => by rw [hU_eq ⟨0, by omega⟩]; exact hs1 s h, hs2⟩)
        have hP1' : AnchoredPrepay.SoundPool10Pre (insert (ivQ C rt 0) Fm.proc) (subEntryPending ctx false false)
            F1 (insert (ivQ C rt 0) Fm.proc) (subActivePending ctx false false 0) (T.poolAt (ctrl 0)) :=
          subSoundPool10Pre_of_poolLeBool (by simpa only [subEffCol_false] using hinit) hP1
        obtain ⟨nextBase, G, hRG, hWG, hownG, hPG⟩ :=
          sub_v10_ctrl_run_win hg ht hnm1 hhasT ctx hsmall (by simp) T hTok ctrl (L := sz - 1) (by omega)
            (fun k hk => by simpa only [subEffRawState_false, subEffCol_false] using hstep k hk)
            hEsep hR0 hW0 hWx hU hown1 hP1'
        have hpEnd_na : ivP C rt (0 + sz + 3) ∉ insert (ivQ C rt 0) Fm.proc := fun hx => by
          rcases Finset.mem_insert.mp hx with he | hxF
          · exact (interval_p_q_dist_gt_one_left C rt ctx.hT (j₁ := 0) (j₂ := 0 + sz + 3) (by omega) (by omega)).2.2 he.symm
          · exact ((winInv_deep_dist_gt_one hg hcf ht hnm1 hcovL hinvL.h2.hinv hnot (C.mem_X _)
              (interval_p_rightDeep hg ht hnm1 (j := 0 + sz + 3) (by omega) (by omega))).2 _ hxF).2.2 rfl
        have hqEnd_na : ivQ C rt (0 + sz + 2) ∉ insert (ivQ C rt 0) Fm.proc := fun hx => by
          rcases Finset.mem_insert.mp hx with he | hxF
          · exact (interval_q_q_dist_gt_one C rt ctx.hT (j₁ := 0) (j₂ := 0 + sz + 2) (by omega) (by omega)).2.2 he.symm
          · have htrE : isTriEdge M.X C (intVert C rt (0 + sz + 2)) := by
              simpa only [isTriEdge, ivQ, next_intVert] using Fm.hproc_sub hxF
            exact ((winInv_deep_dist_gt_one hg hcf ht hnm1 hcovL hinvL.h2.hinv hnot (ivQ_mem_X C rt htrE)
              (interval_q_rightDeep hg ht hnm1 (j := 0 + sz + 2) (by omega) (by omega) htrE)).2 _ hxF).2.2 rfl
        obtain ⟨F', hF'cov, hF'P, hF'inv⟩ :=
          subRunWin_extract_endDefect_winInv3 hg hcf ht hnm1 ctx hsmall hsz hE_eq
            (hdeg_clean (0 + sz + 1) (by omega) (by omega))
            (htri (0 + sz + 1) (by omega))
            (by simpa only [show intLen C (cycShift (numIntervals_pos C) r0 t) - 1 = 0 + sz + 2 by omega] using hdefect)
            hEsep hWx hRG hWG hownG hPG hpEnd_na hqEnd_na etL
            (by simpa only [show intLen C (cycShift (numIntervals_pos C) r0 t) - 1 = 0 + sz + 2 by omega] using hetL)
        exact ⟨F', hF'cov, SoundPool13.of_poolLeBool hexit hF'P,
          winInv3V2_of_winInv3_std_ne1 (by decide) hF'inv⟩

end EndDefectV2

section A5AntV2

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}

/-- Shared `D ≥ 4` `A5`/`Ant` core under V2 invariants (standard or `M1` entry): the sub-strip
run state at the last column `sz - 1` (`off = 1`, `sz = D - 3`). -/
theorem a5_ant_v10_run_v2 {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
    {rule : RuleSpec} (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    (et0 : Bool) (ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = et0)
    (hD : 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card ≤ 4 + (if et0 then 1 else 0))
    (hdeg_clean : ∀ k, 2 ≤ k → k < intLen C (cycShift (numIntervals_pos C) r0 t) →
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) k)).card = 4)
    (htri : ∀ k, 1 ≤ k → k < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) k))
    {F : JuncFrontier M} {Jp : JuncPool} {tL_in : Bool} {pid_in em_in : ℕ}
    (hcov : JuncCovV2 C (cycShift (numIntervals_pos C) r0 t) tL_in F)
    (hP : SoundJuncPoolV2 C (cycShift (numIntervals_pos C) r0 t) F Jp)
    (hinv : WinInv3V2 C nodeGeom r0 rule pid_in em_in t F)
    (hnot_m1In : ∀ Fmi, F ≠ .m1In Fmi)
    (hem_in : ∀ P13, Jp = .std P13 → em_in ≠ 1 ∨ t = 0)
    (ctx : SubStripCtx C (cycShift (numIntervals_pos C) r0 t) 1 (intLen C (cycShift (numIntervals_pos C) r0 t) - 3))
    (hsmall : ctx.subConc 0 (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 + 1) < 600 * ddeg)
    (hU_eq : ∀ i : Fin (intLen C (cycShift (numIntervals_pos C) r0 t) - 3),
      ctx.U i = v10Upper C (cycShift (numIntervals_pos C) r0 t) (1 + i.val + 1))
    (T : FixPoolTable) (hT : T.closedOK = true) (ctrl : ℕ → ℕ)
    (hinit_std : ∀ P13, Jp = .std P13 →
      poolLeBool DP10.leBool (T.poolAt (ctrl 0))
        (poolInitRunFromFrontier et0 false (ctx.subColState 0).hasL (ctx.subColState 0).qExt
          (poolStepPlain13 1 et0 tL_in (tL_in && et0)
            (poolPrepNonM1 tL_in et0 (t == 0) em_in P13))) = true)
    (hinit_m1 : ∀ P14, Jp = .m1 P14 →
      poolLeBool DP10.leBool (T.poolAt (ctrl 0))
        (poolInitRunFromFrontier et0 false (ctx.subColState 0).hasL (ctx.subColState 0).qExt
          (if et0 then poolStepA5FromM1 P14
            else poolStepPlain13 1 false false false
              (DPEval.poolChargeXp13 1 (poolCloseM1NonTri P14)))) = true)
    (hstep : ∀ k < intLen C (cycShift (numIntervals_pos C) r0 t) - 4,
      (ctrl k, ctrl (k + 1),
        (ctx.subRawBranch k).params (ctx.subRawState k) (ctx.subColState (k + 1))) ∈ T.edges) :
    ∃ (anchor nextBase : Finset Plane) (G : RunFrontier M),
      SubEntrySep C (cycShift (numIntervals_pos C) r0 t)
        (intLen C (cycShift (numIntervals_pos C) r0 t)) ctx false false anchor ∧
      SubRunWxSep C (cycShift (numIntervals_pos C) r0 t) ctx
        (intLen C (cycShift (numIntervals_pos C) r0 t)) (cleanWx C nodeGeom r0 rule t) ∧
      SubRunReady C (cycShift (numIntervals_pos C) r0 t) ctx false false anchor nextBase
        (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 - 1) G ∧
      SubRunWinInv C (cycShift (numIntervals_pos C) r0 t) ctx false false
        (intLen C (cycShift (numIntervals_pos C) r0 t))
        (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 - 1) (cleanWx C nodeGeom r0 rule t) ∅ anchor G ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) G.proc ∧
      AnchoredPrepay.SoundPool10Pre anchor (subEntryPending ctx false false) G nextBase
        (subActivePending ctx false false (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 - 1))
        (T.poolAt (ctrl (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 - 1))) := by
  classical
  cases F with
  | m1In Fmi => exact absurd rfl (hnot_m1In Fmi)
  | std Fs =>
    cases Jp with
    | m1 P14 => exact False.elim hP
    | std P13 =>
      have hem := hem_in P13 rfl
      have hinv1 := winInv3_of_winInv3V2_std ht hinv
        (fun h1 hpos => (hem.elim (fun h => absurd h1 h) (fun h => absurd h (by omega))))
      obtain ⟨B, F1, hq1, hbase, hmid, hown1, hP1⟩ :=
        sub_plain_step0_std hg hcf ht hnm1 et0 ht0 hD hdeg1 (htri 1 le_rfl (by omega)) hcov hP hinv1 hem
      obtain ⟨nb, G, hEsep, hWx, hRG, hWG, hownG, hPG⟩ :=
        a5_ant_v10_plainMid_run hg hcf ht hnm1 hhasT hD ctx hsmall hU_eq
          (hdeg_clean 2 le_rfl (by omega)) htri hbase hmid hown1 hP1 T hT ctrl
          (by rw [hq1]; exact hinit_std P13 rfl) hstep
      exact ⟨F1.proc, nb, G, hEsep, hWx, hRG, hWG, hownG, hPG⟩
  | m1 Fm =>
    cases Jp with
    | std P13 => exact False.elim hP
    | m1 P14 =>
      have htl : tL_in = false := hcov.2
      subst htl
      obtain ⟨B, F1, hq1, hbase, hmid, hown1, hP1⟩ :=
        sub_plain_step0_m1_v2 hg hcf ht hnm1 et0 ht0 hD hdeg1 (htri 1 le_rfl (by omega)) hcov hP hinv
      obtain ⟨nb, G, hEsep, hWx, hRG, hWG, hownG, hPG⟩ :=
        a5_ant_v10_plainMid_run hg hcf ht hnm1 hhasT hD ctx hsmall hU_eq
          (hdeg_clean 2 le_rfl (by omega)) htri hbase hmid hown1 hP1 T hT ctrl
          (by rw [hq1]; exact hinit_m1 P14 rfl) hstep
      exact ⟨F1.proc, nb, G, hEsep, hWx, hRG, hWG, hownG, hPG⟩

/-- **V2 `A5`/`Ant` execution, standard exit (`em_out ∈ {0, 1}`), `D = 3` and `D ≥ 4`.** -/
theorem a5_ant_v10_v2 {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
    {rule : RuleSpec} (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    (et0 : Bool) (ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = et0)
    (hD : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card ≤ 4 + (if et0 then 1 else 0))
    (hdeg_clean : ∀ k, 2 ≤ k → k < intLen C (cycShift (numIntervals_pos C) r0 t) →
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) k)).card = 4)
    (htri : ∀ k, 1 ≤ k → k < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) k))
    {F : JuncFrontier M} {Jp : JuncPool} {tL_in : Bool} {pid_in em_in : ℕ}
    (hcov : JuncCovV2 C (cycShift (numIntervals_pos C) r0 t) tL_in F)
    (hP : SoundJuncPoolV2 C (cycShift (numIntervals_pos C) r0 t) F Jp)
    (hinv : WinInv3V2 C nodeGeom r0 rule pid_in em_in t F)
    (hnot_m1In : ∀ Fmi, F ≠ .m1In Fmi)
    (hem_in : ∀ P13, Jp = .std P13 → em_in ≠ 1 ∨ t = 0)
    (P_out : List DP13) {em_out pid_out : ℕ} (hem2 : em_out ≠ 2) (leave_s : Bool)
    (hD3_std : intLen C (cycShift (numIntervals_pos C) r0 t) = 3 → ∀ P13, Jp = .std P13 →
      em_out = 0 ∧
      poolLeBool DP13.leBool P_out
        (poolStepPlain13 0 true true false
          (poolStepPlain13 0 true et0 false
            (poolStepPlain13 1 et0 tL_in (tL_in && et0)
              (poolPrepNonM1 tL_in et0 (t == 0) em_in P13)))) = true)
    (hD3_m1 : intLen C (cycShift (numIntervals_pos C) r0 t) = 3 → ∀ P14, Jp = .m1 P14 →
      em_out = 0 ∧
      poolLeBool DP13.leBool P_out
        (if et0 then
          poolStepPlain13 0 true true false (poolStepPlain13 0 true true false (poolStepA5FromM1 P14))
         else
          poolStepPlain13 0 true true false
            (poolStepPlain13 0 true false false
              (poolStepPlain13 1 false false false
                (DPEval.poolChargeXp13 1 (poolCloseM1NonTri P14))))) = true)
    (hD4 : 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) →
      ∃ (ctx : SubStripCtx C (cycShift (numIntervals_pos C) r0 t) 1
          (intLen C (cycShift (numIntervals_pos C) r0 t) - 3)) (T : FixPoolTable) (ctrl : ℕ → ℕ),
        ctx.subConc 0 (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 + 1) < 600 * ddeg ∧
        (∀ i : Fin (intLen C (cycShift (numIntervals_pos C) r0 t) - 3),
          ctx.U i = v10Upper C (cycShift (numIntervals_pos C) r0 t) (1 + i.val + 1)) ∧
        T.closedOK = true ∧
        (∀ P13, Jp = .std P13 →
          poolLeBool DP10.leBool (T.poolAt (ctrl 0))
            (poolInitRunFromFrontier et0 false (ctx.subColState 0).hasL (ctx.subColState 0).qExt
              (poolStepPlain13 1 et0 tL_in (tL_in && et0)
                (poolPrepNonM1 tL_in et0 (t == 0) em_in P13))) = true) ∧
        (∀ P14, Jp = .m1 P14 →
          poolLeBool DP10.leBool (T.poolAt (ctrl 0))
            (poolInitRunFromFrontier et0 false (ctx.subColState 0).hasL (ctx.subColState 0).qExt
              (if et0 then poolStepA5FromM1 P14
                else poolStepPlain13 1 false false false
                  (DPEval.poolChargeXp13 1 (poolCloseM1NonTri P14)))) = true) ∧
        (∀ k < intLen C (cycShift (numIntervals_pos C) r0 t) - 3 - 1,
          (ctrl k, ctrl (k + 1),
            (ctx.subRawBranch k).params (ctx.subRawState k) (ctx.subColState (k + 1))) ∈ T.edges) ∧
        (em_out ≠ 1 → leave_s = false ∨
          subRightSlot ctx false false (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 - 1) = none) ∧
        (em_out = 1 → t + 1 < rule.nodes.length → leave_s = true →
          ∀ sm, subRightSlot ctx false false
              (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 - 1) = some sm →
            (v10Upper C (cycShift (numIntervals_pos C) r0 t)
              (intLen C (cycShift (numIntervals_pos C) r0 t) - 2)).card = 2 ∧
            CleanAt C (cycShift (numIntervals_pos C) r0 t)
              (intLen C (cycShift (numIntervals_pos C) r0 t) - 2) ∧
            TriJunction C (cycShift (numIntervals_pos C) r0 t) ∧
            CleanAt C (cycNext (numIntervals_pos C) (cycShift (numIntervals_pos C) r0 t)) 0 ∧
            ∃ w, w ∈ v10Upper C (cycShift (numIntervals_pos C) r0 t)
                (intLen C (cycShift (numIntervals_pos C) r0 t) - 2) ∧
              w ∈ apexUpper C (cycNext (numIntervals_pos C) (cycShift (numIntervals_pos C) r0 t)) 0) ∧
        poolLeBool DP13.leBool P_out
          (poolExtractRunToFrontier (decide (2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) - 3))
            (ctx.subRawState (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 - 1)).prevPrev.hasR
            (ctx.subRawState (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 - 1)).prev.hasR
            (ctx.subRawState (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 - 1)).prev.hasL
            (ctx.subRawState (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 - 1)).merged
            false leave_s 0
            (T.poolAt (ctrl (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 - 1)))) = true) :
    ∃ G : Frontier M,
      JuncCovV2 C (cycShift (numIntervals_pos C) r0 (t + 1)) true (.std G) ∧
      SoundJuncPoolV2 C (cycShift (numIntervals_pos C) r0 (t + 1)) (.std G) (.std P_out) ∧
      WinInv3V2 C nodeGeom r0 rule pid_out em_out (t + 1) (.std G) := by
  classical
  by_cases h3 : intLen C (cycShift (numIntervals_pos C) r0 t) = 3
  · cases F with
    | m1In Fmi => exact absurd rfl (hnot_m1In Fmi)
    | std Fs =>
      cases Jp with
      | m1 P14 => exact False.elim hP
      | std P13 =>
        obtain ⟨hem0, hle3⟩ := hD3_std h3 P13 rfl
        subst hem0
        have hem := hem_in P13 rfl
        have hinv1 := winInv3_of_winInv3V2_std ht hinv
          (fun h1 hpos => (hem.elim (fun h => absurd h1 h) (fun h => absurd h (by omega))))
        obtain ⟨G, hG1, hG2, hG3⟩ := a5_ant_v10_std_winInv3 hg hcf ht hnm1 hhasT et0 ht0 hD hdeg1
          hdeg_clean htri hcov hP hinv1 hem P_out (em_out := 0) (by decide) false
          (fun _ => ⟨rfl, hle3⟩) (fun h4 => absurd h4 (by omega))
        exact ⟨G, hG1, hG2, winInv3V2_of_winInv3_std_ne1 (by decide) hG3⟩
    | m1 Fm =>
      cases Jp with
      | std P13 => exact False.elim hP
      | m1 P14 =>
        have htl : tL_in = false := hcov.2
        subst htl
        obtain ⟨hem0, hle3⟩ := hD3_m1 h3 P14 rfl
        subst hem0
        obtain ⟨G, h1, h2, h3'⟩ := a5_ant_from_m1_three_v2 hg hcf ht hnm1 et0 ht0 h3 hdeg1
          (le_of_eq (hdeg_clean 2 le_rfl (by omega))) (fun j hj1 hj3 => htri j hj1 (by omega))
          (pid_out := pid_out) hcov hP hinv
        exact ⟨G, h1, SoundPool13.of_poolLeBool hle3 h2, h3'⟩
  · have h4 : 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) := by omega
    obtain ⟨ctx, T, ctrl, hsmall, hU_eq, hTok, hinit_s, hinit_m, hstep, hem1, hsh, hexit⟩ := hD4 h4
    obtain ⟨anchor, nb, G, hEsep, hWx, hRG, hWG, hownG, hPG⟩ :=
      a5_ant_v10_run_v2 hg hcf ht hnm1 hhasT et0 ht0 h4 hdeg1 hdeg_clean htri hcov hP hinv
        hnot_m1In hem_in ctx hsmall hU_eq T hTok ctrl hinit_s hinit_m
        (fun k hk => hstep k (by omega))
    have hUl : ctx.U ⟨intLen C (cycShift (numIntervals_pos C) r0 t) - 3 - 1, by omega⟩ =
        v10Upper C (cycShift (numIntervals_pos C) r0 t)
          (intLen C (cycShift (numIntervals_pos C) r0 t) - 2) := by
      rw [hU_eq]; congr 1; dsimp only; omega
    obtain ⟨F', hF'cov, hF'P, hF'inv⟩ :=
      subRunWin_extract_std_v2 hg hcf ht hnm1 ctx hsmall (by omega) false (by omega)
        (hdeg_clean (1 + (intLen C (cycShift (numIntervals_pos C) r0 t) - 3) + 1) (by omega) (by omega))
        (htri (1 + (intLen C (cycShift (numIntervals_pos C) r0 t) - 3) + 1) (by omega) (by omega))
        hEsep hWx hRG hWG hownG hPG leave_s (pid_out := pid_out) hem2 hem1
        (fun he1 ht1 hl sm hsm => by
          obtain ⟨a, b, c, d, w, hw1, hw2⟩ := hsh he1 ht1 hl sm hsm
          exact ⟨by rw [hUl]; exact a, b, c, d, w, by rw [hUl]; exact hw1, hw2⟩)
    exact ⟨F', hF'cov,
      SoundPool13.of_poolLeBool (by simpa only [subEffRawState_false] using hexit) hF'P, hF'inv⟩

/-- **V2 `A5`/`Ant` execution into `M1In` (`em_out = 2`, `D ≥ 4`).** -/
theorem a5_ant_v10_m1In_v2 {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
    {rule : RuleSpec} (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    (ht1 : t + 1 < rule.nodes.length) (hm1_next : (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true)
    (hdm_next : OuterM1Credits.m1Delta C (cycShift (numIntervals_pos C) r0 (t + 1)) ≤ Real.pi / 3)
    (et0 : Bool) (ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = et0)
    (hD : 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card ≤ 4 + (if et0 then 1 else 0))
    (hdeg_clean : ∀ k, 2 ≤ k → k < intLen C (cycShift (numIntervals_pos C) r0 t) →
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) k)).card = 4)
    (htri : ∀ k, 1 ≤ k → k < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) k))
    {F : JuncFrontier M} {Jp : JuncPool} {tL_in : Bool} {pid_in em_in : ℕ}
    (hcov : JuncCovV2 C (cycShift (numIntervals_pos C) r0 t) tL_in F)
    (hP : SoundJuncPoolV2 C (cycShift (numIntervals_pos C) r0 t) F Jp)
    (hinv : WinInv3V2 C nodeGeom r0 rule pid_in em_in t F)
    (hnot_m1In : ∀ Fmi, F ≠ .m1In Fmi)
    (hem_in : ∀ P13, Jp = .std P13 → em_in ≠ 1 ∨ t = 0)
    (ctx : SubStripCtx C (cycShift (numIntervals_pos C) r0 t) 1 (intLen C (cycShift (numIntervals_pos C) r0 t) - 3))
    (hsmall : ctx.subConc 0 (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 + 1) < 600 * ddeg)
    (hU_eq : ∀ i : Fin (intLen C (cycShift (numIntervals_pos C) r0 t) - 3),
      ctx.U i = v10Upper C (cycShift (numIntervals_pos C) r0 t) (1 + i.val + 1))
    (T : FixPoolTable) (hT : T.closedOK = true) (ctrl : ℕ → ℕ)
    (hinit_std : ∀ P13, Jp = .std P13 →
      poolLeBool DP10.leBool (T.poolAt (ctrl 0))
        (poolInitRunFromFrontier et0 false (ctx.subColState 0).hasL (ctx.subColState 0).qExt
          (poolStepPlain13 1 et0 tL_in (tL_in && et0)
            (poolPrepNonM1 tL_in et0 (t == 0) em_in P13))) = true)
    (hinit_m1 : ∀ P14, Jp = .m1 P14 →
      poolLeBool DP10.leBool (T.poolAt (ctrl 0))
        (poolInitRunFromFrontier et0 false (ctx.subColState 0).hasL (ctx.subColState 0).qExt
          (if et0 then poolStepA5FromM1 P14
            else poolStepPlain13 1 false false false
              (DPEval.poolChargeXp13 1 (poolCloseM1NonTri P14)))) = true)
    (hstep : ∀ k < intLen C (cycShift (numIntervals_pos C) r0 t) - 4,
      (ctrl k, ctrl (k + 1),
        (ctx.subRawBranch k).params (ctx.subRawState k) (ctx.subColState (k + 1))) ∈ T.edges)
    (hqB_corner :
      (cornerUpperL_gen C (cycShift (numIntervals_pos C) r0 t)
        (intLen C (cycShift (numIntervals_pos C) r0 t) - 3)).card ≤ 1 ∨
      ((cornerUpperL_gen C (cycShift (numIntervals_pos C) r0 t)
        (intLen C (cycShift (numIntervals_pos C) r0 t) - 3)).card ≤ 2 ∧
        ∀ sm, subRightSlot ctx false false
            (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 - 1) = some sm →
          dist (ivQ C (cycShift (numIntervals_pos C) r0 t)
            (1 + (intLen C (cycShift (numIntervals_pos C) r0 t) - 3) + 1)) sm = 1))
    (P_out : List DP13) {pid_out : ℕ}
    (hexit : poolLeBool DP13.leBool P_out
      (poolExtractRunToM1In (decide (2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) - 3))
        (ctx.subRawState (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 - 1)).prevPrev.hasR
        (ctx.subRawState (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 - 1)).prev.hasR
        (ctx.subRawState (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 - 1)).prev.hasL
        (ctx.subRawState (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 - 1)).merged false
        (T.poolAt (ctrl (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 - 1)))) = true) :
    ∃ Fmi' : M1InFrontier M,
      JuncCovV2 C (cycShift (numIntervals_pos C) r0 (t + 1)) true (.m1In Fmi') ∧
      SoundJuncPoolV2 C (cycShift (numIntervals_pos C) r0 (t + 1)) (.m1In Fmi') (.std P_out) ∧
      WinInv3V2 C nodeGeom r0 rule pid_out 2 (t + 1) (.m1In Fmi') := by
  classical
  obtain ⟨anchor, nb, G, hEsep, hWx, hRG, hWG, hownG, hPG⟩ :=
    a5_ant_v10_run_v2 hg hcf ht hnm1 hhasT et0 ht0 hD hdeg1 hdeg_clean htri hcov hP hinv
      hnot_m1In hem_in ctx hsmall hU_eq T hT ctrl hinit_std hinit_m1 hstep
  have hUl : ctx.U ⟨intLen C (cycShift (numIntervals_pos C) r0 t) - 3 - 1, by omega⟩ ⊆
      v10Upper C (cycShift (numIntervals_pos C) r0 t)
        (1 + (intLen C (cycShift (numIntervals_pos C) r0 t) - 3)) := by
    rw [hU_eq]
    have : 1 + (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 - 1) + 1 =
        1 + (intLen C (cycShift (numIntervals_pos C) r0 t) - 3) := by omega
    dsimp only; rw [this]
  obtain ⟨Fmi', hFcov, hFP, hFinv⟩ :=
    subRunWin_extract_m1In_v2 hg hcf ht hnm1 ht1 hm1_next hdm_next ctx hsmall (by omega) false
      (by omega) hUl
      (hdeg_clean (1 + (intLen C (cycShift (numIntervals_pos C) r0 t) - 3) + 1) (by omega) (by omega))
      (htri (1 + (intLen C (cycShift (numIntervals_pos C) r0 t) - 3) + 1) (by omega) (by omega))
      (pid_out := pid_out) hEsep hWx hRG hWG hownG hPG (fun _ h => by cases h) false
      (fun h => by cases h) (fun _ => hqB_corner)
  have hmonoM1 : ∀ {wB : Plane} {Fx : M1InFrontier M} {Q : List DP13},
      SoundPoolM1InV2 wB Fx Q → poolLeBool DP13.leBool P_out Q = true →
      SoundPoolM1InV2 wB Fx P_out := fun ⟨d, hd, hs⟩ hle =>
    let ⟨w, hw, hdw⟩ := List.any_eq_true.mp (List.all_eq_true.mp hle d hd)
    ⟨w, hw, SoundM1InV2.mono_leBool hdw hs⟩
  exact ⟨Fmi', hFcov,
    hmonoM1 (wB := m1ActualB C (cycShift (numIntervals_pos C) r0 (t + 1))) (Fx := Fmi') hFP
      (by simpa only [subEffRawState_false] using hexit), hFinv⟩

end A5AntV2

section DoubleDefectV2

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}

/-- **V2 double-defect execution** (`E5_5`, `E5_nt`, `Ent_5`, `Ent_nt`), standard or `M1` entry,
for `D = 3` and `D ≥ 5` (the canonical table has no `D = 4` double-end row). -/
theorem double_defect_v10_v2 {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
    {rule : RuleSpec} (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    (et0 etL : Bool) (ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = et0)
    (hD : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hD4 : intLen C (cycShift (numIntervals_pos C) r0 t) ≠ 4)
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card ≤ 4 + (if et0 then 1 else 0))
    (hdeg_clean : ∀ j, 2 ≤ j → j + 1 < intLen C (cycShift (numIntervals_pos C) r0 t) →
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4)
    (htri : ∀ j, 1 ≤ j → j + 1 < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (hdefect : EndDefectAt C (cycShift (numIntervals_pos C) r0 t)
      (intLen C (cycShift (numIntervals_pos C) r0 t) - 1))
    (hetL : etL = true ↔ isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t)
      (intLen C (cycShift (numIntervals_pos C) r0 t) - 1)))
    {F : JuncFrontier M} {Jp : JuncPool} {tL_in : Bool} {pid_in em_in pid_out : ℕ}
    (hcov : JuncCovV2 C (cycShift (numIntervals_pos C) r0 t) tL_in F)
    (hP : SoundJuncPoolV2 C (cycShift (numIntervals_pos C) r0 t) F Jp)
    (hinv : WinInv3V2 C nodeGeom r0 rule pid_in em_in t F)
    (hnot_m1In : ∀ Fmi, F ≠ .m1In Fmi)
    (hem_in : ∀ P13, Jp = .std P13 → em_in ≠ 1 ∨ t = 0)
    (P_out : List DP13)
    (hK0_std : intLen C (cycShift (numIntervals_pos C) r0 t) = 3 → ∀ P13, Jp = .std P13 →
      poolLeBool DP13.leBool P_out
        (poolStepPlain13 0 etL true false
          (poolStepPlain13 1 true et0 false
            (poolStepPlain13 1 et0 tL_in (tL_in && et0)
              (poolPrepNonM1 tL_in et0 (t == 0) em_in P13)))) = true)
    (hK0_m1 : intLen C (cycShift (numIntervals_pos C) r0 t) = 3 → ∀ P14, Jp = .m1 P14 →
      poolLeBool DP13.leBool P_out
        (if et0 then
          poolStepPlain13 0 etL true false (poolStepPlain13 1 true true false (poolStepA5FromM1 P14))
         else
          poolStepPlain13 0 etL true false
            (poolStepPlain13 1 true false false
              (poolStepPlain13 1 false false false
                (DPEval.poolChargeXp13 1 (poolCloseM1NonTri P14))))) = true)
    (hK2 : 5 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) →
      ∃ (ctx : SubStripCtx C (cycShift (numIntervals_pos C) r0 t) 1
          (intLen C (cycShift (numIntervals_pos C) r0 t) - 4)) (T : FixPoolTable) (ctrl : ℕ → ℕ),
        ctx.subConc 0 (intLen C (cycShift (numIntervals_pos C) r0 t) - 4 + 1) < 600 * ddeg ∧
        (∀ i : Fin (intLen C (cycShift (numIntervals_pos C) r0 t) - 4),
          ctx.U i = v10Upper C (cycShift (numIntervals_pos C) r0 t) (1 + i.val + 1)) ∧
        T.closedOK = true ∧
        (∀ P13, Jp = .std P13 →
          poolLeBool DP10.leBool (T.poolAt (ctrl 0))
            (poolInitRunFromFrontier et0 false (ctx.subColState 0).hasL (ctx.subColState 0).qExt
              (poolStepPlain13 1 et0 tL_in (tL_in && et0)
                (poolPrepNonM1 tL_in et0 (t == 0) em_in P13))) = true) ∧
        (∀ P14, Jp = .m1 P14 →
          poolLeBool DP10.leBool (T.poolAt (ctrl 0))
            (poolInitRunFromFrontier et0 false (ctx.subColState 0).hasL (ctx.subColState 0).qExt
              (if et0 then poolStepA5FromM1 P14
                else poolStepPlain13 1 false false false
                  (DPEval.poolChargeXp13 1 (poolCloseM1NonTri P14)))) = true) ∧
        (∀ j < intLen C (cycShift (numIntervals_pos C) r0 t) - 4 - 1,
          (ctrl j, ctrl (j + 1),
            (ctx.subRawBranch j).params (ctx.subRawState j) (ctx.subColState (j + 1))) ∈ T.edges) ∧
        poolLeBool DP13.leBool P_out
          (poolStepPlain13 0 etL true false
            (poolExtractRunToFrontier
              (decide (2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) - 4))
              (ctx.subRawState (intLen C (cycShift (numIntervals_pos C) r0 t) - 4 - 1)).prevPrev.hasR
              (ctx.subRawState (intLen C (cycShift (numIntervals_pos C) r0 t) - 4 - 1)).prev.hasR
              (ctx.subRawState (intLen C (cycShift (numIntervals_pos C) r0 t) - 4 - 1)).prev.hasL
              (ctx.subRawState (intLen C (cycShift (numIntervals_pos C) r0 t) - 4 - 1)).merged
              false false 1
              (T.poolAt (ctrl (intLen C (cycShift (numIntervals_pos C) r0 t) - 4 - 1))))) = true) :
    ∃ G : Frontier M,
      JuncCovV2 C (cycShift (numIntervals_pos C) r0 (t + 1)) etL (.std G) ∧
      SoundJuncPoolV2 C (cycShift (numIntervals_pos C) r0 (t + 1)) (.std G) (.std P_out) ∧
      WinInv3V2 C nodeGeom r0 rule pid_out 0 (t + 1) (.std G) := by
  classical
  cases F with
  | m1In Fmi => exact absurd rfl (hnot_m1In Fmi)
  | std Fs =>
    cases Jp with
    | m1 P14 => exact False.elim hP
    | std P13 =>
      have hem := hem_in P13 rfl
      have hinv1 := winInv3_of_winInv3V2_std ht hinv
        (fun h1 hpos => (hem.elim (fun h => absurd h1 h) (fun h => absurd h (by omega))))
      obtain ⟨G, hG1, hG2, hG3⟩ := double_defect_v10_std_winInv3 hg hcf ht hnm1 hhasT et0 etL ht0 hD
        hdeg1 hdeg_clean htri hdefect hetL hcov hP hinv1 hem P_out
        (fun h3 => hK0_std h3 P13 rfl) (fun h4 => absurd h4 hD4)
        (fun h5 => by
          obtain ⟨ctx, T, ctrl, h1, h2, h3, h4s, _, h5', h6⟩ := hK2 h5
          exact ⟨ctx, T, ctrl, h1, h2, h3, h4s P13 rfl, h5', h6⟩)
      exact ⟨G, hG1, hG2, winInv3V2_of_winInv3_std_ne1 (by decide) hG3⟩
  | m1 Fm =>
    cases Jp with
    | std P13 => exact False.elim hP
    | m1 P14 =>
      have htl : tL_in = false := hcov.2
      subst htl
      have hT := hg.hT_bound t ht hnm1
      by_cases h3 : intLen C (cycShift (numIntervals_pos C) r0 t) = 3
      · have hK0 := hK0_m1 h3 P14 rfl
        have hW := OuterS3Exec.plainW_junc hg hcf ht hnm1 (OuterV10Corners.juncThirdSep_of_lastNt hg hcf ht hnm1)
        have hdef2 : EndDefectAt C (cycShift (numIntervals_pos C) r0 t) 2 := by
          simpa only [show intLen C (cycShift (numIntervals_pos C) r0 t) - 1 = 2 by omega] using hdefect
        have hetL2 : etL = true ↔ isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) 2) := by
          simpa only [show intLen C (cycShift (numIntervals_pos C) r0 t) - 1 = 2 by omega] using hetL
        have htri1 := htri 1 le_rfl (by omega)
        cases het : et0 with
        | true =>
          have ht0' : (nodeGeom (rule.nodes[t]'ht)).t0 = true := ht0.trans het
          have htr0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) 0) := by
            rw [intVert_zero]; exact (hg.hmatch t ht).2.2.2.2.2.1 ht0'
          obtain ⟨F1, hbase, hmid, hown1, hP1⟩ :=
            a5_from_m1_plainMid_v2 hg hcf ht hnm1 ht0' (by omega) hcov hP hinv hW
              (by simpa [het] using hdeg1) htri1
          let e : ℕ → Bool := fun j => if j = 2 then etL else true
          have he : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) →
              (e j = true ↔ isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j)) := by
            intro j hj
            rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
            · simp only [e, show (0 : ℕ) ≠ 2 by decide, ite_false]; exact iff_of_true trivial htr0
            · simp only [e, show (1 : ℕ) ≠ 2 by decide, ite_false]; exact iff_of_true trivial htri1
            · simp only [e, ite_true]; exact hetL2
          have hdeg2 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 2)).card ≤
              1 + 2 + (e 1).toNat + (e 2).toNat := by
            rcases hdef2 with hd4 | ⟨htr2, hd5⟩
            · simp only [e, show (1 : ℕ) ≠ 2 by decide, ite_false, ite_true, Bool.toNat_true]; omega
            · have het_t : etL = true := hetL2.mpr htr2
              simp only [e, show (1 : ℕ) ≠ 2 by decide, ite_false, ite_true, het_t, Bool.toNat_true]; omega
          obtain ⟨F2, hmid2, hown2, hP2⟩ := OuterMntiExec.plainB_step_mid hg ht hnm1 hbase hW (k := 0) (by omega)
            hmid hown1 hP1 he (fun _ _ => (ivQ_succ_dist_ge_one C _ hT (j := 0) (by omega)).2) 1
            (plainK_ext_le hT he (k := 1) (by omega) hdeg2)
          obtain ⟨G, hGcov, hGP, hGinv2⟩ := OuterMntiExec.plainB_stepLast_finish hg hcf ht hnm1 hbase hW
            (OuterS3Exec.plainWjunc_fut C nodeGeom r0 rule t) (k := 1) (by omega) hmid2 hown2 hP2 he
            (fun _ _ => (ivQ_succ_dist_ge_one C _ hT (j := 1) (by omega)).2)
          exact ⟨G, by simpa [e] using hGcov,
            SoundPool13.of_poolLeBool (by simpa [e, het] using hK0) hGP,
            winInv3V2_of_std_sNone (by decide) (hGinv2.hs_of_ne1 (by decide) G rfl) hGinv2.hinv⟩
        | false =>
          have ht0' : (nodeGeom (rule.nodes[t]'ht)).t0 = false := ht0.trans het
          have hnt0 : ¬ isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) 0) := by
            rw [intVert_zero]; exact (hg.hmatch t ht).2.2.2.2.2.2.1 ht0' hnm1
          obtain ⟨F0, _, _, hq0, hs0, hPF0, hpre0⟩ :=
            preBodyStd_of_winInv3V2_m1_nt hg hcf ht hnm1 ht0' hcov hP hinv
          have hbase : OuterMntiExec.PlainBase C nodeGeom r0 rule t F0 :=
            { hpCur := hpre0.hcov.hpCur
              hq_none := hq0
              hdeep := hpre0.hdeep
              hpNext := hpre0.hpNext_fr.2.2
              hjunc := fun v hv hfut _ =>
                Finset.disjoint_left.mp hpre0.hdisj hv
                  (futureSelSet_anti C _ _ _ (by rw [OuterMidCorner.blockOf_succ]; omega) hfut) }
          let e : ℕ → Bool := fun j => if j = 0 then false else if j = 1 then true else etL
          have he : ∀ j, j < intLen C (cycShift (numIntervals_pos C) r0 t) →
              (e j = true ↔ isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j)) := by
            intro j hj
            rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
            · simp only [e, ite_true]; exact iff_of_false (by decide) hnt0
            · simp only [e, show (1 : ℕ) ≠ 0 by decide, ite_false, ite_true]
              exact iff_of_true trivial htri1
            · simp only [e, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false]
              exact hetL2
          have hdeg2 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 2)).card ≤
              1 + 2 + (e 1).toNat + (e 2).toNat := by
            rcases hdef2 with hd4 | ⟨htr2, hd5⟩
            · simp only [e, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
                show (2 : ℕ) ≠ 1 by decide, ite_false, ite_true, Bool.toNat_true]; omega
            · have het_t : etL = true := hetL2.mpr htr2
              simp only [e, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
                show (2 : ℕ) ≠ 1 by decide, ite_false, ite_true, het_t, Bool.toNat_true]; omega
          obtain ⟨F1, hmid1, hown1, hP1⟩ :=
            left_defect_step0_std hg ht hnm1 (by omega) hpre0 hPF0 hs0
              false (by rw [hq0]; rfl) hW he 1
              (plainK_ext_le hT he (k := 0) (by omega) (by simpa [e, het] using hdeg1))
          obtain ⟨F2, hmid2, hown2, hP2⟩ :=
            OuterMntiExec.plainB_step_mid hg ht hnm1 hbase hW (k := 0) (by omega) hmid1 hown1 hP1 he
              (fun h0 _ => False.elim (hnt0 h0)) 1
              (plainK_ext_le hT he (k := 1) (by omega) hdeg2)
          obtain ⟨G, hGcov, hGP, hGinv2⟩ :=
            OuterMntiExec.plainB_stepLast_finish hg hcf ht hnm1 hbase hW
              (OuterS3Exec.plainWjunc_fut C nodeGeom r0 rule t) (k := 1) (by omega) hmid2 hown2 hP2 he
              (fun _ _ => (ivQ_succ_dist_ge_one C _ hT (j := 1) (by omega)).2)
          have hGP' : SoundPool13 G
              (poolStepPlain13 0 etL true false
                (poolStepPlain13 1 true false false
                  (poolStepPlain13 1 false false false
                    (DPEval.poolChargeXp13 1 (poolCloseM1NonTri P14))))) := by
            change SoundPool13 G _ at hGP
            simpa [e] using hGP
          exact ⟨G, by simpa [e] using hGcov,
            SoundPool13.of_poolLeBool (by simpa [het] using hK0) hGP',
            winInv3V2_of_std_sNone (by decide) (hGinv2.hs_of_ne1 (by decide) G rfl) hGinv2.hinv⟩
      · have h5 : 5 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) := by omega
        obtain ⟨ctx, T, ctrl, hsmall, hU_eq, hTok, _, hinit_m, hstep, hexit⟩ := hK2 h5
        obtain ⟨B, F1, hq1, hbase, hmid, hown1, hP1⟩ :=
          sub_plain_step0_m1_v2 hg hcf ht hnm1 et0 ht0 (by omega) hdeg1 (htri 1 le_rfl (by omega))
            hcov hP hinv
        obtain ⟨G, hG1, hG2, hG3⟩ :=
          double_defect_v10_plainMid_exec hg hcf ht hnm1 hhasT h5 ctx hsmall hU_eq hdeg_clean htri
            hdefect etL hetL hbase hmid hown1 hP1 T hTok ctrl (by rw [hq1]; exact hinit_m P14 rfl)
            (fun j hj => hstep j (by omega)) P_out hexit
        exact ⟨G, hG1, hG2, winInv3V2_of_winInv3_std_ne1 (by decide) hG3⟩

end DoubleDefectV2

end Erdos1066.Lower19_72.OuterRuleSound
