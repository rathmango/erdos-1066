module

public import Erdos1066.Lower19_72_OuterRuleSound_MntiExec
import all Erdos1066.Lower19_72_OuterV10SubExec2

@[expose] public section

set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

/-!
# Step 5 (helper): V2 run executors for the `mnti` corner family

* `mnti_open_v2`: left phase (`L4 = 0` or `1 ≤ L4`, standard or `M1` entry) under `WinInv3V2`,
  ending in an `Open6` frontier with `MntiOpenInv`.
* `mnti_run_v2`: Phase A + Phase B; for `R4 = 0` the closing standard frontier, for `1 ≤ R4`
  the right-run frontier pack consumed by `subRunWin_extract_std_v2` /
  `subRunWin_extract_m1In_v2`.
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

section MntiRunV2

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}

/-- **V2 `mnti` left phase** (all `L4 ≥ 0`, standard or `M1` entry). -/
theorem mnti_open_v2 {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
    {rule : RuleSpec} (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    {L4 : ℕ} {wA wB : Plane}
    (d : OuterMntiM1Geom.MntiCornerData C (cycShift (numIntervals_pos C) r0 t) L4 wA wB)
    (hdeg_clean : ∀ j, 1 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4)
    (htri : ∀ j < intLen C (cycShift (numIntervals_pos C) r0 t), j ≠ L4 + 1 →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    {F : JuncFrontier M} {Jp : JuncPool} {tL_in : Bool} {pid_in em_in : ℕ}
    (hcov : JuncCovV2 C (cycShift (numIntervals_pos C) r0 t) tL_in F)
    (hP : SoundJuncPoolV2 C (cycShift (numIntervals_pos C) r0 t) F Jp)
    (hinv : WinInv3V2 C nodeGeom r0 rule pid_in em_in t F)
    (hnot_m1In : ∀ Fmi, F ≠ .m1In Fmi)
    (selected : Bool) (P_open : Bool → List DP6)
    (hLeft0_std : L4 = 0 → ∀ P13, Jp = .std P13 →
      poolLeBool DP6.leBool (P_open false)
        (poolFrontierToOpen6L0 tL_in (poolPrepNonM1 tL_in true (t == 0) em_in P13)) = true)
    (hLeft0_m1 : L4 = 0 → ∀ P14, Jp = .m1 P14 →
      poolLeBool DP6.leBool (P_open false) (poolM1OutToOpen6L0 P14) = true)
    (hLeft1 : 1 ≤ L4 →
      ∃ (ctxL : SubStripCtx C (cycShift (numIntervals_pos C) r0 t) 0 L4) (T_L : FixPoolTable)
        (ctrlL : ℕ → ℕ),
        ctxL.subConc 0 (L4 + 1) < 600 * ddeg ∧
        MntiLeftCtx C (cycShift (numIntervals_pos C) r0 t) L4 wA ctxL ∧
        (em_in = 1 → t ≠ 0 → ctxL.subColState 0 = .st2 ∧ 2 ≤ L4) ∧
        (∀ P14, Jp = .m1 P14 → selected = true →
          em_in = 2 ∧ (CertRule.poolGet pid_in).1 = .m1 P14 ∧
          IsM1Edge C (cycShift (numIntervals_pos C) r0 (t - 1)) ∧
          OuterM1Credits.m1Delta C (cycShift (numIntervals_pos C) r0 (t - 1)) ≤ Real.pi / 3 ∧
          ∃ sOpt : Option Plane,
            (∀ s, sOpt = some s → ∀ h0 : 0 < L4, s ∈ ctxL.U ⟨0, h0⟩) ∧
            (cornerUpperR_gen C (cycShift (numIntervals_pos C) r0 (t - 1)) \
              (match sOpt with | none => ∅ | some s => {s})).card ≤ 1) ∧
        T_L.closedOK = true ∧
        (∀ P13, Jp = .std P13 →
          poolLeBool DP10.leBool (T_L.poolAt (ctrlL 0))
            (poolInitRunFromFrontier tL_in tL_in (ctxL.subColState 0).hasL
              (ctxL.subColState 0).qExt (poolPrepNonM1 tL_in true (t == 0) em_in P13)) = true) ∧
        (∀ P14, Jp = .m1 P14 →
          poolLeBool DP10.leBool (T_L.poolAt (ctrlL 0))
            (poolInitRunFromM1 selected (ctxL.subColState 0).hasL
              (decide (ctxL.subColState 0 = .st2)) (ctxL.subColState 0).qExt
              (if ctxL.subColState 0 = .st2 then 1 else 2) P14) = true) ∧
        (∀ k < L4 - 1,
          (ctrlL k, ctrlL (k + 1),
            (ctxL.subRawBranch k).params (ctxL.subRawState k) (ctxL.subColState (k + 1))) ∈
              T_L.edges) ∧
        poolLeBool DP6.leBool (P_open (ctxL.subColState (L4 - 1)).hasR)
          (poolExtractRunToOpen6 (decide (2 ≤ L4)) (ctxL.subRawState (L4 - 1)).prevPrev.hasR
            (ctxL.subColState (L4 - 1)).hasR (ctxL.subRawState (L4 - 1)).prev.hasL
            (ctxL.subRawState (L4 - 1)).merged (T_L.poolAt (ctrlL (L4 - 1)))) = true) :
    ∃ (L0 : Bool) (_ : L0 = decide (L4 = 0)) (Fopen : Open6Frontier M L0),
      (L4 = 0 → Fopen.sM.isSome = false) ∧
      MntiOpenInv C (cycShift (numIntervals_pos C) r0 t) L4 wA wB (cleanWx C nodeGeom r0 rule t)
        Fopen ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) Fopen.proc ∧
      SoundPool6 Fopen (P_open Fopen.sM.isSome) ∧
      (∀ {R4 : ℕ} (_ : 1 ≤ R4)
        (ctxR : SubStripCtx C (cycShift (numIntervals_pos C) r0 t) (L4 + 1) R4),
        ctxR.subConc 0 (R4 + 1) < 600 * ddeg →
        ∀ k, k + 1 < R4 → MergedAt C (cycShift (numIntervals_pos C) r0 t) (L4 + 1 + k + 1) →
          ∀ x ∈ Fopen.proc,
            dist x (mergedApex C (cycShift (numIntervals_pos C) r0 t) (L4 + 1 + k + 1)) ≠ 1) := by
  classical
  let rt := cycShift (numIntervals_pos C) r0 t
  have hb := OuterMidCorner.blockOf_lt_length nodeGeom ht
  have hDl := d.hlen
  cases F with
  | m1In Fmi => exact absurd rfl (hnot_m1In Fmi)
  | std Fs =>
    cases Jp with
    | m1 P14 => exact False.elim hP
    | std P13 =>
      by_cases hL0 : L4 = 0
      · subst hL0
        have ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = true := by
          by_contra hne
          exact (hg.hmatch t ht).2.2.2.2.2.2.1 (Bool.eq_false_iff.mpr hne) hnm1
            (by simpa only [intVert_zero] using d.htriA)
        obtain ⟨F0, -, -, -, -, -, -, hqF, -, hPF, hpre⟩ :=
          winInv3V2_prep_nonM1_std hg hcf ht hnm1 ht0.symm rfl hcov hP hinv
        obtain ⟨Fopen, hFp, hFs, hI, hownO, hPO⟩ := mnti_L0_std_open hg hcf ht hnm1 d hpre hPF
        have hPO' : SoundPool6 Fopen (P_open Fopen.sM.isSome) := by
          rw [hFs, Option.isSome_none]
          exact SoundPool6.of_poolLeBool (by simpa only [hqF] using hLeft0_std rfl P13 rfl) hPO
        exact ⟨true, rfl, Fopen, fun _ => by rw [hFs]; rfl, hI, hownO, hPO',
          fun {R4} hR1 ctxR _ k hk hm x hx => by
            rw [hFp] at hx
            exact ((hpre.hdeep hb hm.1 (sub_tApex_rightDeep hg ht hnm1 hhasT ctxR hk hm)).2 x hx).2.1⟩
      · have hL1 : 1 ≤ L4 := by omega
        obtain ⟨ctxL, T_L, ctrlL, hsmallL, hLctx, hsh_in, _, hTL, hinitS, _, hstepL, hopen⟩ :=
          hLeft1 hL1
        obtain ⟨anchorL, baseL, FL, Fopen, hRFL, hAnc, hFp, hFsM, hI, hownO, hPO⟩ :=
          mnti_left_open_std_v2 hg hcf ht hnm1 hhasT hL1 d ctxL hsmallL hLctx
            (hdeg_clean 1 le_rfl (by omega)) (htri 0 (by omega) (by omega))
            hcov hP hinv hsh_in (fun h2 => htri 2 (by omega) (by omega)) T_L hTL ctrlL
            (hinitS P13 rfl) hstepL
        have hsM_is : Fopen.sM.isSome = (ctxL.subColState (L4 - 1)).hasR := by
          rw [hFsM, sub_rightSlot_isSome ctxL false false (by omega : L4 - 1 < L4), subEffCol_false]
        have hPO' : SoundPool6 Fopen (P_open Fopen.sM.isSome) := by
          rw [hsM_is]; exact SoundPool6.of_poolLeBool hopen hPO
        exact ⟨false, by simp [hL0], Fopen, fun h => absurd h hL0, hI, hownO, hPO',
          fun {R4} hR1 ctxR hsmallR k hk hm x hx => by
            rw [hFp] at hx
            exact mnti_left_tR_sep hg ht hnm1 hhasT hL1 hR1 ctxL ctxR hsmallR hRFL hAnc k hk hm x hx⟩
  | m1 Fm =>
    cases Jp with
    | std P13 => exact False.elim hP
    | m1 P14 =>
      have htl : tL_in = false := hcov.2
      subst htl
      by_cases hL0 : L4 = 0
      · subst hL0
        have hPv1 : SoundPoolM1Out Fm P14 := by
          obtain ⟨d0, hd0, hs0⟩ := hP
          exact ⟨d0, hd0, hs0.toSoundM1Out⟩
        obtain ⟨hcovL, hinvL⟩ := m1GeomLift_winInv3 hg hcf ht.le hcov hinv.hinv
        have hnot : ∀ Fmi, (JuncFrontier.m1 (m1GeomLift Fm) : JuncFrontier M) ≠ .m1In Fmi :=
          fun _ h => nomatch h
        obtain ⟨Fopen, hFp, hFs, hI, hownO, hPO⟩ :=
          mnti_L0_m1_open_v2 hg hcf ht hnm1 d hcov hinv.hinv hPv1
        have hPO' : SoundPool6 Fopen (P_open Fopen.sM.isSome) := by
          rw [hFs, Option.isSome_none]
          exact SoundPool6.of_poolLeBool (hLeft0_m1 rfl P14 rfl) hPO
        exact ⟨true, rfl, Fopen, fun _ => by rw [hFs]; rfl, hI, hownO, hPO',
          fun {R4} hR1 ctxR _ k hk hm x hx => by
            rw [hFp] at hx
            exact ((winInv_deep_dist_gt_one hg hcf ht hnm1 hcovL hinvL.h2.hinv hnot hm.1
              (sub_tApex_rightDeep hg ht hnm1 hhasT ctxR hk hm)).2 x hx).2.1⟩
      · have hL1 : 1 ≤ L4 := by omega
        obtain ⟨ctxL, T_L, ctrlL, hsmallL, hLctx, _, hsel, hTL, _, hinitM, hstepL, hopen⟩ :=
          hLeft1 hL1
        obtain ⟨anchorL, baseL, FL, Fopen, hRFL, hAnc, hFp, hFsM, hI, hownO, hPO⟩ :=
          mnti_left_open_m1_v2 hg hcf ht hnm1 hhasT hL1 d ctxL hsmallL hLctx
            (hdeg_clean 1 le_rfl (by omega)) (htri 0 (by omega) (by omega))
            (htri 1 (by omega) (by omega)) hcov hP hinv selected
            (fun hs => by
              obtain ⟨he2, hpg, hm1e, hdl, sOpt, hs1, hs2⟩ := hsel P14 rfl hs
              exact ⟨he2, hpg, hm1e, hdl, sOpt, fun s hs' => hs1 s hs' (by omega), hs2⟩)
            T_L hTL ctrlL (hinitM P14 rfl) hstepL
        have hsM_is : Fopen.sM.isSome = (ctxL.subColState (L4 - 1)).hasR := by
          rw [hFsM, sub_rightSlot_isSome ctxL false false (by omega : L4 - 1 < L4), subEffCol_false]
        have hPO' : SoundPool6 Fopen (P_open Fopen.sM.isSome) := by
          rw [hsM_is]; exact SoundPool6.of_poolLeBool hopen hPO
        exact ⟨false, by simp [hL0], Fopen, fun h => absurd h hL0, hI, hownO, hPO',
          fun {R4} hR1 ctxR hsmallR k hk hm x hx => by
            rw [hFp] at hx
            exact mnti_left_tR_sep hg ht hnm1 hhasT hL1 hR1 ctxL ctxR hsmallR hRFL hAnc k hk hm x hx⟩

/-- **V2 `mnti` Phase A + Phase B** from an open left phase: closing standard frontier for
`R4 = 0`, right-run frontier pack for `1 ≤ R4`. -/
theorem mnti_run_v2 {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
    {rule : RuleSpec} (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    {L4 R4 : ℕ} (hD_eq : intLen C (cycShift (numIntervals_pos C) r0 t) = L4 + R4 + 3)
    {wA wB : Plane}
    (d : OuterMntiM1Geom.MntiCornerData C (cycShift (numIntervals_pos C) r0 t) L4 wA wB)
    {L0 : Bool} (hL0 : L0 = decide (L4 = 0)) {Fopen : Open6Frontier M L0}
    (hL0_sM : L4 = 0 → Fopen.sM.isSome = false)
    (hI : MntiOpenInv C (cycShift (numIntervals_pos C) r0 t) L4 wA wB
      (cleanWx C nodeGeom r0 rule t) Fopen)
    (hownO : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) Fopen.proc)
    (P_open : Bool → List DP6) (hPO : SoundPool6 Fopen (P_open Fopen.sM.isSome))
    (hOpen_tR : ∀ (_ : 1 ≤ R4)
      (ctxR : SubStripCtx C (cycShift (numIntervals_pos C) r0 t) (L4 + 1) R4),
      ctxR.subConc 0 (R4 + 1) < 600 * ddeg →
      ∀ k, k + 1 < R4 → MergedAt C (cycShift (numIntervals_pos C) r0 t) (L4 + 1 + k + 1) →
        ∀ x ∈ Fopen.proc,
          dist x (mergedApex C (cycShift (numIntervals_pos C) r0 t) (L4 + 1 + k + 1)) ≠ 1)
    (lowA lowB : Bool)
    (hlowA : lowA = true →
      (OuterMntiM1Geom.mntiOutA C (cycShift (numIntervals_pos C) r0 t) L4 wA wB).card ≤ 2)
    (hlowB : lowB = true →
      (OuterMntiM1Geom.mntiOutB C (cycShift (numIntervals_pos C) r0 t) L4 wA wB).card ≤ 2)
    (P_mid : Bool → List DPMidNt)
    (hMid : let rt := cycShift (numIntervals_pos C) r0 t
      let aqL := decide (dist wA (ivQ C rt L4) = 1)
      let aw := decide (dist wA wB = 1)
      ∀ has_sL sa : Bool, (L4 = 0 → has_sL = false) → (sa = true → has_sL = true) →
        P_open has_sL ≠ [] →
        let eHi := 4 - (if aqL then 1 else 0) - (if sa then 1 else 0) - (if aw then 1 else 0)
        let extWa := if lowA then min (2 - (if sa then 1 else 0)) eHi else eHi
        poolLeBool DPMidNt.leBool (P_mid aw)
          (poolBridgeMidNtStepA (decide (L4 = 0)) has_sL aqL sa extWa (P_open has_sL)) = true) :
    let rt := cycShift (numIntervals_pos C) r0 t
    let aw := decide (dist wA wB = 1)
    let aqR := decide (dist wB (ivQ C rt (L4 + 2)) = 1)
    P_mid aw ≠ [] ∧
    (R4 = 0 →
      let eHi := 4 - (if aw then 1 else 0) - (if aqR then 1 else 0)
      let extWb := if lowB then min 2 eHi else eHi
      ∃ G : Frontier M,
        JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std G) ∧
        SoundJuncPool (.std G) (.std (poolBridgeMidNtToR0 aw aqR extWb (P_mid aw))) ∧
        OuterDispatch.WinInv2 C nodeGeom r0 rule 0 (t + 1) (.std G)) ∧
    (∀ (_ : 1 ≤ R4) (ctxR : SubStripCtx C rt (L4 + 1) R4),
      ctxR.subConc 0 (R4 + 1) < 600 * ddeg → MntiRightCtx C rt L4 R4 wB ctxR →
      ∀ (T_R : FixPoolTable), T_R.closedOK = true → ∀ ctrlR : ℕ → ℕ,
      (let ra := decide (∃ u, subLeftSlot ctxR false false 0 = some u ∧ dist wB u = 1)
       let eHi := 4 - (if aw then 1 else 0) - (if aqR then 1 else 0) - (if ra then 1 else 0)
       let extWb := if lowB then min (2 - (if ra then 1 else 0)) eHi else eHi
       poolLeBool DP10.leBool (T_R.poolAt (ctrlR 0))
        (poolBridgeMidNtToRun (ctxR.subColState 0).hasL aw aqR ra extWb (ctxR.subColState 0).qExt
          (P_mid aw)) = true) →
      (∀ k < R4 - 1,
        (ctrlR k, ctrlR (k + 1),
          (ctxR.subRawBranch k).params (ctxR.subRawState k) (ctxR.subColState (k + 1))) ∈
            T_R.edges) →
      ∃ anchor nextBase : Finset Plane, ∃ GR : RunFrontier M,
        SubEntrySep C rt (intLen C rt) ctxR false false anchor ∧
        SubRunWxSep C rt ctxR (intLen C rt) (cleanWx C nodeGeom r0 rule t) ∧
        SubRunReady C rt ctxR false false anchor nextBase (R4 - 1) GR ∧
        SubRunWinInv C rt ctxR false false (intLen C rt) (R4 - 1) (cleanWx C nodeGeom r0 rule t) ∅
          anchor GR ∧
        OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
          (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) GR.proc ∧
        AnchoredPrepay.SoundPool10Pre anchor (subEntryPending ctxR false false) GR nextBase
          (subActivePending ctxR false false (R4 - 1)) (T_R.poolAt (ctrlR (R4 - 1)))) := by
  classical
  intro rt aw aqR
  have hPne : P_open Fopen.sM.isSome ≠ [] := fun h => by
    rcases hPO with ⟨d0, hd0, _⟩; rw [h] at hd0; cases hd0
  have hsa_imp : decide (∃ s, Fopen.sM = some s ∧ dist wA s = 1) = true →
      Fopen.sM.isSome = true := fun h => by
    obtain ⟨s, hs, _⟩ := of_decide_eq_true h; rw [hs]; rfl
  have hmid' := hMid Fopen.sM.isSome (decide (∃ s, Fopen.sM = some s ∧ dist wA s = 1)) hL0_sM
    hsa_imp hPne
  have hmid'' : let rt := cycShift (numIntervals_pos C) r0 t
      let aqL := decide (dist wA (ivQ C rt L4) = 1)
      let sa := decide (∃ s, Fopen.sM = some s ∧ dist wA s = 1)
      let aw := decide (dist wA wB = 1)
      let eHi := 4 - (if aqL then 1 else 0) - (if sa then 1 else 0) - (if aw then 1 else 0)
      let extWa := if lowA then min (2 - (if sa then 1 else 0)) eHi else eHi
      poolLeBool DPMidNt.leBool (P_mid aw)
        (poolBridgeMidNtStepA L0 Fopen.sM.isSome aqL sa extWa (P_open Fopen.sM.isSome)) = true := by
    simpa only [hL0] using hmid'
  -- Phase A soundness gives `P_mid aw ≠ []`.
  obtain ⟨A, hpA, hwA, hcovA, hcomplA, hownA, hPA⟩ :=
    mnti_open_stepA hg hcf ht hnm1 d hI hownO hPO
      (decide (dist wA (ivQ C rt L4) = 1)) (decide (∃ s, Fopen.sM = some s ∧ dist wA s = 1))
      (decide (dist wA wB = 1)) lowA
      decide_eq_true_iff.symm decide_eq_true_iff.symm decide_eq_true_iff.symm hlowA
  have hPmid : SoundPoolMidNt A.nextFrontier (P_mid aw) := SoundPoolMidNt.of_poolLeBool hmid'' hPA
  have hPmid_ne : P_mid aw ≠ [] := fun h => by
    rcases hPmid with ⟨d0, hd0, _⟩; rw [h] at hd0; cases hd0
  refine ⟨hPmid_ne, fun hR0 => ?_, fun hR1 ctxR hsmallR hRctx T_R hTR ctrlR hinitR hstepR => ?_⟩
  · obtain ⟨_, G, hGcov, hGP, hGinv2⟩ := mnti_v10_open_to_R0 hg hcf ht hnm1 (by omega) d
      hI hownO hPO lowA lowB hlowA hlowB (P_mid aw) hmid''
    exact ⟨G, hGcov, hGP, hGinv2⟩
  · exact mnti_v10_open_to_right_run hg hcf ht hnm1 hhasT hR1 hD_eq d ctxR hsmallR hRctx
      hI hownO hPO (hOpen_tR hR1 ctxR hsmallR) lowA lowB hlowA hlowB (P_mid aw)
      hmid'' T_R hTR ctrlR (fun _ => hinitR) hstepR

end MntiRunV2

end Erdos1066.Lower19_72.OuterRuleSound
