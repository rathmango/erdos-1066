module

public import Erdos1066.Lower19_72_OuterRuleSound_M5iExec
import all Erdos1066.Lower19_72_OuterV10SubExec2

@[expose] public section

set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Step 5 (helper): V2 run executors for the `m5i` corner family

`m5i_run_budget_v2` (`deg(u5) ≤ 5`) and `m5i_run_hex_v2` (`deg(u5) = 6`) execute the left
sub-strip (standard or `M1` entry, through `m5i_left_open_std_v2` / `m5i_left_open_m1_v2`),
the mid-corner bridge and the right sub-strip (through the frozen
`m5i_v10_open_to_right_run`) under `WinInv3V2`, returning the final right-run frontier pack
consumed by `subRunWin_extract_std_v2` / `subRunWin_extract_m1In_v2`.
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

section M5iRunV2

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}

/-- **V2 `m5i` run executor, `deg(u5) ≤ 5` budget case** (standard or `M1` entry). -/
theorem m5i_run_budget_v2 {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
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
    (hsmallR : ctxR.subConc 0 (R4 + 1) < 600 * ddeg)
    (hM5ctx : M5iSubCtx C (cycShift (numIntervals_pos C) r0 t) L4 R4 u5 ctxL ctxR)
    (hdeg_clean : ∀ j, 1 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) → j ≠ L4 + 1 →
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4)
    (htri : ∀ j < intLen C (cycShift (numIntervals_pos C) r0 t),
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    {F : JuncFrontier M} {Jp : JuncPool} {tL_in : Bool} {pid_in em_in : ℕ}
    (hcov : JuncCovV2 C (cycShift (numIntervals_pos C) r0 t) tL_in F)
    (hP : SoundJuncPoolV2 C (cycShift (numIntervals_pos C) r0 t) F Jp)
    (hinv : WinInv3V2 C nodeGeom r0 rule pid_in em_in t F)
    (hnot_m1In : ∀ Fmi, F ≠ .m1In Fmi)
    (hsh_in : em_in = 1 → t ≠ 0 → ctxL.subColState 0 = .st2)
    (selected : Bool)
    (hsel_info : ∀ P14, Jp = .m1 P14 → selected = true →
      em_in = 2 ∧ (CertRule.poolGet pid_in).1 = .m1 P14 ∧
      IsM1Edge C (cycShift (numIntervals_pos C) r0 (t - 1)) ∧
      OuterM1Credits.m1Delta C (cycShift (numIntervals_pos C) r0 (t - 1)) ≤ Real.pi / 3 ∧
      ∃ sOpt : Option Plane,
        (∀ s, sOpt = some s → s ∈ ctxL.U ⟨0, by omega⟩) ∧
        (cornerUpperR_gen C (cycShift (numIntervals_pos C) r0 (t - 1)) \
          (match sOpt with | none => ∅ | some s => {s})).card ≤ 1)
    (hdeg5 : (unitNbs M.X u5).card ≤ 5)
    (T : FixPoolTable) (hT : T.closedOK = true) (ctrlL ctrlR : ℕ → ℕ) (P_open : List DP6)
    (hinit_std : ∀ P13, Jp = .std P13 →
      poolLeBool DP10.leBool (T.poolAt (ctrlL 0))
        (poolInitRunFromFrontier tL_in tL_in (ctxL.subColState 0).hasL (ctxL.subColState 0).qExt
          (poolPrepNonM1 tL_in true (t == 0) em_in P13)) = true)
    (hinit_m1 : ∀ P14, Jp = .m1 P14 →
      poolLeBool DP10.leBool (T.poolAt (ctrlL 0))
        (poolInitRunFromM1 selected (ctxL.subColState 0).hasL (decide (ctxL.subColState 0 = .st2))
          (ctxL.subColState 0).qExt (if ctxL.subColState 0 = .st2 then 1 else 2) P14) = true)
    (hstepL : ∀ k < L4 - 1,
      (ctrlL k, ctrlL (k + 1),
        (ctxL.subRawBranch k).params (ctxL.subRawState k) (ctxL.subColState (k + 1))) ∈ T.edges)
    (hopen : poolLeBool DP6.leBool P_open
      (poolExtractRunToOpen6 (decide (2 ≤ L4)) (ctxL.subRawState (L4 - 1)).prevPrev.hasR
        (ctxL.subColState (L4 - 1)).hasR (ctxL.subRawState (L4 - 1)).prev.hasL
        (ctxL.subRawState (L4 - 1)).merged (T.poolAt (ctrlL (L4 - 1)))) = true)
    (hinitR :
      let rt := cycShift (numIntervals_pos C) r0 t
      let adjL := decide (dist u5 (ivQ C rt L4) = 1)
      let adjR := decide (dist u5 (ivQ C rt (L4 + 1)) = 1)
      let sAdj := decide (∃ s, subRightSlot ctxL false false (L4 - 1) = some s ∧ dist u5 s = 1)
      let rAdj := decide (∃ u, subLeftSlot ctxR false false 0 = some u ∧ dist u5 u = 1)
      let extU5 := 4 - (if adjL then 1 else 0) - (if adjR then 1 else 0) -
        (if sAdj then 1 else 0) - (if rAdj then 1 else 0)
      P_open ≠ [] → poolLeBool DP10.leBool (T.poolAt (ctrlR 0))
        (poolBridgeMid5ToRun (ctxL.subColState (L4 - 1)).hasR (ctxR.subColState 0).hasL
          adjL adjR sAdj rAdj extU5 (ctxR.subColState 0).qExt P_open) = true)
    (hstepR : P_open ≠ [] → ∀ k < R4 - 1,
      (ctrlR k, ctrlR (k + 1),
        (ctxR.subRawBranch k).params (ctxR.subRawState k) (ctxR.subColState (k + 1))) ∈ T.edges) :
    let rt := cycShift (numIntervals_pos C) r0 t
    ∃ (anchor nextBase : Finset Plane) (GR : RunFrontier M),
      SubEntrySep C rt (intLen C rt) ctxR false false anchor ∧
      SubRunWxSep C rt ctxR (intLen C rt) (cleanWx C nodeGeom r0 rule t) ∧
      SubRunReady C rt ctxR false false anchor nextBase (R4 - 1) GR ∧
      SubRunWinInv C rt ctxR false false (intLen C rt) (R4 - 1) (cleanWx C nodeGeom r0 rule t) ∅ anchor GR ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) GR.proc ∧
      AnchoredPrepay.SoundPool10Pre anchor (subEntryPending ctxR false false) GR nextBase
        (subActivePending ctxR false false (R4 - 1)) (T.poolAt (ctrlR (R4 - 1))) ∧
      P_open ≠ [] := by
  classical
  let rt := cycShift (numIntervals_pos C) r0 t
  have hlen_rt : intLen C (cycShift (numIntervals_pos C) r0 t) = intLen C rt := rfl
  obtain ⟨anchorL, baseL, FL, Fopen, hRFL, hAnc, hFp, hFsM, hM5, hownO, hPO⟩ :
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
      M5OpenInv C rt L4 u5 (cleanWx C nodeGeom r0 rule t) Fopen ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) Fopen.proc ∧
      SoundPool6 Fopen (poolExtractRunToOpen6 (decide (2 ≤ L4))
        (ctxL.subRawState (L4 - 1)).prevPrev.hasR (subEffCol ctxL false false (L4 - 1)).hasR
        (ctxL.subRawState (L4 - 1)).prev.hasL (ctxL.subRawState (L4 - 1)).merged
        (T.poolAt (ctrlL (L4 - 1)))) := by
    cases F with
    | m1In Fmi => exact absurd rfl (hnot_m1In Fmi)
    | std Fs =>
      cases Jp with
      | m1 P14 => exact False.elim hP
      | std P13 =>
        exact m5i_left_open_std_v2 hg hcf ht hnm1 hhasT hL4 hR4 hD_eq d ctxL hsmallL ctxR hM5ctx
          (hdeg_clean 1 le_rfl (by omega) (by omega)) htri hcov hP hinv hsh_in false
          (fun h => by cases h) T hT ctrlL (by simpa only [subEffCol_false] using hinit_std P13 rfl)
          (fun k hk => by simpa only [subEffCol_false] using hstepL k hk)
    | m1 Fm =>
      cases Jp with
      | std P13 => exact False.elim hP
      | m1 P14 =>
        have htl : tL_in = false := hcov.2
        subst htl
        exact m5i_left_open_m1_v2 hg hcf ht hnm1 hhasT hL4 hR4 hD_eq d ctxL hsmallL ctxR hM5ctx
          (hdeg_clean 1 le_rfl (by omega) (by omega)) htri hcov hP hinv selected
          (hsel_info P14 rfl) false (fun h => by cases h) (fun h => by cases h)
          T hT ctrlL (by simpa only [subEffCol_false] using hinit_m1 P14 rfl)
          (fun k hk => by simpa only [subEffCol_false] using hstepL k hk)
  let adjL := decide (dist u5 (ivQ C rt L4) = 1)
  let adjR := decide (dist u5 (ivQ C rt (L4 + 1)) = 1)
  let sAdj := decide (∃ s, subRightSlot ctxL false false (L4 - 1) = some s ∧ dist u5 s = 1)
  let rAdj := decide (∃ u, subLeftSlot ctxR false false 0 = some u ∧ dist u5 u = 1)
  let extU5 := 4 - (if adjL then 1 else 0) - (if adjR then 1 else 0) -
    (if sAdj then 1 else 0) - (if rAdj then 1 else 0)
  have hsM_is : Fopen.sM.isSome = (ctxL.subColState (L4 - 1)).hasR := by
    rw [hFsM, sub_rightSlot_isSome ctxL false false (by omega : L4 - 1 < L4), subEffCol_false]
  have hPO' : SoundPool6 Fopen P_open :=
    SoundPool6.of_poolLeBool hopen (by simpa only [subEffCol_false] using hPO)
  have hPne : P_open ≠ [] := fun h => by rcases hPO' with ⟨d0, hd0, _⟩; rw [h] at hd0; cases hd0
  have hExtB := m5i_budget_extU5_bound ctxL.hT hL4 hR4 d ctxL ctxR hM5ctx hdeg5 hFsM hM5
  obtain ⟨nextBase, GR, hEsepR, hWxR, hRGR, hWGR, hownGR, hPGR⟩ :=
    m5i_v10_open_to_right_run hg hcf ht hnm1 hhasT hL4 hR4 hD_eq d ctxL hsmallL ctxR hsmallR hM5ctx
      htri false false hRFL hAnc hFp hFsM hM5 hPO' hownO adjL adjR sAdj rAdj extU5
      (fun h => decide_eq_true h) (fun h => decide_eq_true h)
      (fun s hs hd => decide_eq_true ⟨s, hFsM.symm.trans hs, hd⟩) (fun u hu hd => decide_eq_true ⟨u, hu, hd⟩) hExtB
      T hT ctrlR (by simpa only [hsM_is, subEffCol_false] using hinitR hPne)
      (fun k hk => by simpa only [subEffRawState_false] using hstepR hPne k hk)
  exact ⟨insert u5 Fopen.proc, nextBase, GR, hEsepR, hWxR, hRGR, hWGR, hownGR, hPGR, hPne⟩

/-- **V2 `m5i` run executor, `deg(u5) = 6` hexagon case** (standard or `M1` entry). -/
theorem m5i_run_hex_v2 {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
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
    (hsmallR : ctxR.subConc 0 (R4 + 1) < 600 * ddeg)
    (hM5ctx : M5iSubCtx C (cycShift (numIntervals_pos C) r0 t) L4 R4 u5 ctxL ctxR)
    (hdeg_clean : ∀ j, 1 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) → j ≠ L4 + 1 →
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4)
    (htri : ∀ j < intLen C (cycShift (numIntervals_pos C) r0 t),
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    {F : JuncFrontier M} {Jp : JuncPool} {tL_in : Bool} {pid_in em_in : ℕ}
    (hcov : JuncCovV2 C (cycShift (numIntervals_pos C) r0 t) tL_in F)
    (hP : SoundJuncPoolV2 C (cycShift (numIntervals_pos C) r0 t) F Jp)
    (hinv : WinInv3V2 C nodeGeom r0 rule pid_in em_in t F)
    (hnot_m1In : ∀ Fmi, F ≠ .m1In Fmi)
    (hsh_in : em_in = 1 → t ≠ 0 → ctxL.subColState 0 = .st2)
    (selected : Bool)
    (hsel_info : ∀ P14, Jp = .m1 P14 → selected = true →
      em_in = 2 ∧ (CertRule.poolGet pid_in).1 = .m1 P14 ∧
      IsM1Edge C (cycShift (numIntervals_pos C) r0 (t - 1)) ∧
      OuterM1Credits.m1Delta C (cycShift (numIntervals_pos C) r0 (t - 1)) ≤ Real.pi / 3 ∧
      ∃ sOpt : Option Plane,
        (∀ s, sOpt = some s → s ∈ ctxL.U ⟨0, by omega⟩) ∧
        (cornerUpperR_gen C (cycShift (numIntervals_pos C) r0 (t - 1)) \
          (match sOpt with | none => ∅ | some s => {s})).card ≤ 1)
    (hdeg6 : (unitNbs M.X u5).card = 6)
    (T : FixPoolTable) (hT : T.closedOK = true) (ctrlL ctrlR : ℕ → ℕ) (P_open : List DP6)
    (hinit_std : ∀ P13, Jp = .std P13 →
      poolLeBool DP10.leBool (T.poolAt (ctrlL 0))
        (poolInitRunFromFrontier tL_in tL_in (subEffCol ctxL false true 0).hasL
          (subEffCol ctxL false true 0).qExt (poolPrepNonM1 tL_in true (t == 0) em_in P13)) = true)
    (hinit_m1 : ∀ P14, Jp = .m1 P14 →
      poolLeBool DP10.leBool (T.poolAt (ctrlL 0))
        (poolInitRunFromM1 selected (subEffCol ctxL false true 0).hasL
          (decide (subEffCol ctxL false true 0 = .st2)) (subEffCol ctxL false true 0).qExt
          (if subEffCol ctxL false true 0 = .st2 then 1 else 2) P14) = true)
    (hstepL : ∀ k < L4 - 1,
      (ctrlL k, ctrlL (k + 1),
        (ctxL.subRawBranch k).params (ctxL.subRawState k) (subEffCol ctxL false true (k + 1))) ∈ T.edges)
    (hopen : poolLeBool DP6.leBool P_open
      (poolExtractRunToOpen6 (decide (2 ≤ L4)) (ctxL.subRawState (L4 - 1)).prevPrev.hasR
        (subEffCol ctxL false true (L4 - 1)).hasR (ctxL.subRawState (L4 - 1)).prev.hasL
        (ctxL.subRawState (L4 - 1)).merged (T.poolAt (ctrlL (L4 - 1)))) = true)
    (hinitR : P_open ≠ [] → poolLeBool DP10.leBool (T.poolAt (ctrlR 0))
      (poolBridgeMid5ToRun true true true true true true 1
        (subEffCol ctxR true false 0).qExt P_open) = true)
    (hstepR : P_open ≠ [] → ∀ k < R4 - 1,
      (ctrlR k, ctrlR (k + 1),
        (ctxR.subRawBranch k).params (subEffRawState ctxR true k) (ctxR.subColState (k + 1))) ∈ T.edges) :
    let rt := cycShift (numIntervals_pos C) r0 t
    ∃ (anchor nextBase : Finset Plane) (GR : RunFrontier M),
      SubEntrySep C rt (intLen C rt) ctxR true false anchor ∧
      SubRunWxSep C rt ctxR (intLen C rt) (cleanWx C nodeGeom r0 rule t) ∧
      SubRunReady C rt ctxR true false anchor nextBase (R4 - 1) GR ∧
      SubRunWinInv C rt ctxR true false (intLen C rt) (R4 - 1) (cleanWx C nodeGeom r0 rule t) ∅ anchor GR ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) GR.proc ∧
      AnchoredPrepay.SoundPool10Pre anchor (subEntryPending ctxR true false) GR nextBase
        (subActivePending ctxR true false (R4 - 1)) (T.poolAt (ctrlR (R4 - 1))) ∧
      P_open ≠ [] := by
  classical
  let rt := cycShift (numIntervals_pos C) r0 t
  have hlen_rt : intLen C (cycShift (numIntervals_pos C) r0 t) = intLen C rt := rfl
  obtain ⟨hLq, hRq, hgL0, hgR0, hconc, sL, rR, wTop, _, _, hsL_u, hrR_u, hRslot, hLslot,
      hpinR_ang, hpinR_q0, _, hnbs6⟩ :=
    m5i_hex_pin_flanks hL4 hR4 hD_eq d ctxL hsmallL ctxR hsmallR hM5ctx hdeg_clean htri hdeg6
  obtain ⟨anchorL, baseL, FL, Fopen, hRFL, hAnc, hFp, hFsM, hM5, hownO, hPO⟩ :
      ∃ (anchorL baseL : Finset Plane) (FL : RunFrontier M) (Fopen : Open6Frontier M false),
      SubRunReady C rt ctxL false true anchorL baseL (L4 - 1) FL ∧
      (∀ {y : Plane}, y ∈ M.X →
        OuterChordApply.RightEndpoint C (winBaseIdx C r0 rule.la)
          (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
          (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
          ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'(OuterMidCorner.blockOf_lt_length nodeGeom ht))
          .deep y →
        ∀ x ∈ anchorL, x ≠ ivQ C rt 0 → x ≠ y ∧ dist x y ≠ 1) ∧
      Fopen.proc = FL.proc ∧
      Fopen.sM = subRightSlot ctxL false true (L4 - 1) ∧
      M5OpenInv C rt L4 u5 (cleanWx C nodeGeom r0 rule t) Fopen ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) Fopen.proc ∧
      SoundPool6 Fopen (poolExtractRunToOpen6 (decide (2 ≤ L4))
        (ctxL.subRawState (L4 - 1)).prevPrev.hasR (subEffCol ctxL false true (L4 - 1)).hasR
        (ctxL.subRawState (L4 - 1)).prev.hasL (ctxL.subRawState (L4 - 1)).merged
        (T.poolAt (ctrlL (L4 - 1)))) := by
    cases F with
    | m1In Fmi => exact absurd rfl (hnot_m1In Fmi)
    | std Fs =>
      cases Jp with
      | m1 P14 => exact False.elim hP
      | std P13 =>
        exact m5i_left_open_std_v2 hg hcf ht hnm1 hhasT hL4 hR4 hD_eq d ctxL hsmallL ctxR hM5ctx
          (hdeg_clean 1 le_rfl (by omega) (by omega)) htri hcov hP hinv hsh_in true
          (fun _ => hpinR_ang) T hT ctrlL (hinit_std P13 rfl) hstepL
    | m1 Fm =>
      cases Jp with
      | std P13 => exact False.elim hP
      | m1 P14 =>
        have htl : tL_in = false := hcov.2
        subst htl
        exact m5i_left_open_m1_v2 hg hcf ht hnm1 hhasT hL4 hR4 hD_eq d ctxL hsmallL ctxR hM5ctx
          (hdeg_clean 1 le_rfl (by omega) (by omega)) htri hcov hP hinv selected
          (hsel_info P14 rfl) true (fun _ => hpinR_ang) (fun _ => hpinR_q0)
          T hT ctrlL (hinit_m1 P14 rfl) hstepL
  have hsM_is : Fopen.sM.isSome = true := by rw [hFsM, hRslot]; rfl
  have hLhasL : (subEffCol ctxR true false 0).hasL = true := by
    rw [← sub_leftSlot_isSome ctxR true false (by omega : 0 < R4), hLslot]; rfl
  have hExt1 : (unitNbs M.X u5 ∩ (Fopen.charged \ insOpt (subLeftSlot ctxR true false 0) ∅)).card ≤ 1 := by
    calc (unitNbs M.X u5 ∩ (Fopen.charged \ insOpt (subLeftSlot ctxR true false 0) ∅)).card
        ≤ ({wTop} : Finset Plane).card := Finset.card_le_card (by
          intro x hx
          obtain ⟨hxN, hxC⟩ := Finset.mem_inter.mp hx
          obtain ⟨hxCh, hxNotR⟩ := Finset.mem_sdiff.mp hxC
          rw [hnbs6] at hxN
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxN ⊢
          rcases hxN with rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hxCh (hM5.future _ ((mem_runFutureSet_iff C rt (intLen C rt) L4).mpr
              ⟨C.mem_X _, Or.inl ⟨L4 + 1, by omega, by omega, rfl⟩⟩)).2.1
          · exact absurd hxCh (Fopen.hqM_spec _ hM5.qM).2.1
          · exact absurd hxCh (hM5.future _ ((mem_runFutureSet_iff C rt (intLen C rt) L4).mpr
              ⟨ivQ_mem_X C rt d.htriR, Or.inr ⟨L4 + 1, by omega, by omega, rfl⟩⟩)).2.1
          · exact absurd hxCh (Fopen.hsM_spec x (hFsM.trans hRslot)).2.2.1
          · exact absurd (by simp [insOpt, hLslot]) hxNotR
          · rfl)
      _ = 1 := Finset.card_singleton _
  have hPO' : SoundPool6 Fopen P_open := SoundPool6.of_poolLeBool hopen hPO
  have hPne : P_open ≠ [] := fun h => by rcases hPO' with ⟨d0, hd0, _⟩; rw [h] at hd0; cases hd0
  obtain ⟨nextBase, GR, hEsepR, hWxR, hRGR, hWGR, hownGR, hPGR⟩ :=
    m5i_v10_open_to_right_run hg hcf ht hnm1 hhasT hL4 hR4 hD_eq d ctxL hsmallL ctxR hsmallR hM5ctx
      htri true true hRFL hAnc hFp hFsM hM5 hPO' hownO true true true true 1
      (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) hExt1
      T hT ctrlR (by simpa only [hsM_is, hLhasL] using hinitR hPne) (hstepR hPne)
  exact ⟨insert u5 Fopen.proc, nextBase, GR, hEsepR, hWxR, hRGR, hWGR, hownGR, hPGR, hPne⟩

end M5iRunV2

end Erdos1066.Lower19_72.OuterRuleSound
