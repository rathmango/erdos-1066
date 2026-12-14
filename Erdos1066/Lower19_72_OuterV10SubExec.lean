module

public import Erdos1066.Lower19_72_OuterV10ExecWin
public import Erdos1066.Lower19_72_OuterClassifyGeom

@[expose] public section

/-!
# Trajectory-Indexed Clean-Strip Control & Exact `v10` `SubStripCtx` Execution (`19 / 72`)

This module extends `OuterV10ExecWin` with:
1. **Trajectory-Indexed Clean-Strip Control (`ctrl : ℕ → ℕ`):**
   `clean_v10_exec_ctrl_std_winInv3`, `clean_v10_exec_ctrl_m1In_winInv3`,
   `clean_v10_exec_ctrl_open6`, and `clean_v10_refute_single_ctrl`, supporting finite-prefix +
   cyclic-tail automata and A1-pruned bisimulation DAGs indexed by `(step, state)` across both
   no-`.st3` strips and `.st3` strips (`hreal : hReal C r ≤ 3`).
2. **Prepay-Aware Corner-to-Run Bridges:**
   `soundDP10Pre_bridgeMid5ToRun` and `soundDP10Pre_bridgeMidNtToRun`, lifting `bridgeMid5ToRun`
   and `bridgeMidNtToRun` directly into `PrefixPrepay.SoundPool10Pre` with exact `qR1_ext ∈ {0, 1}`.
3. **Unified Exact `v10` `SubStripCtx` Execution Engine (`SubRunReady` / `SubRunWinInv`):**
   Exact `c.qExt ∈ {0, 1}` via `ctx.U` prepayment, exact `uS = true` on `(2, 1R, 2)` `te = 2`,
   exact `uR = true` on `(2, 1L*)` `te = 2`, arbitrary trajectory control `ctrl : ℕ → ℕ`, optional
   reserved set `U`, and endpoint singleton-flank pinning for `m5i` `deg(u5) = 6`.
-/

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

/-! ## Section 1: Trajectory-Indexed Clean-Strip Control (`ctrl : ℕ → ℕ`) -/

/-- **Trajectory-Indexed Interior Induction (`clean_v10_ctrl_interior_win`):**
Executes `L` interior clean-strip columns along an arbitrary trajectory `ctrl : ℕ → ℕ`
against a closed `FixPoolTable`, propagating `RunReady`, `RunWinInv`, `OwnedBefore`, and
`AnchoredPrepay.SoundPool10Pre`. -/
theorem clean_v10_ctrl_interior_win {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    (hS : CleanStrip C (cycShift (numIntervals_pos C) r0 t))
    (T : FixPoolTable) (hT : T.closedOK = true) (ctrl : ℕ → ℕ)
    {L E : ℕ} (hE : L + 4 ≤ E)
    (hreal : hReal C (cycShift (numIntervals_pos C) r0 t) ≤ 3)
    (hstep : ∀ k < L,
      let r := cycShift (numIntervals_pos C) r0 t
      (ctrl k, ctrl (k + 1),
        (v10RawBranch C r k).params (v10EffectiveRawState C r k) (v10ColState C r (k + 2))) ∈ T.edges)
    {anchor initialCharged base Wx U : Finset Plane} {F : RunFrontier M}
    (Esep : RunEntrySeparation C (cycShift (numIntervals_pos C) r0 t) anchor initialCharged)
    (H : RunReady C (cycShift (numIntervals_pos C) r0 t) anchor initialCharged base 1 F)
    (W : RunWinInv C (cycShift (numIntervals_pos C) r0 t) E 1 Wx U anchor F)
    (hWx : RunWxSep C (cycShift (numIntervals_pos C) r0 t) E Wx)
    (hU : RunUSep C (cycShift (numIntervals_pos C) r0 t) E U)
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F.proc)
    (hpool : AnchoredPrepay.SoundPool10Pre anchor (entryPending C (cycShift (numIntervals_pos C) r0 t))
      F base (pendingFrom C (cycShift (numIntervals_pos C) r0 t) 1) (T.poolAt (ctrl 0))) :
    let r := cycShift (numIntervals_pos C) r0 t
    ∃ nextBase : Finset Plane, ∃ G : RunFrontier M,
      RunReady C r anchor initialCharged nextBase (L + 1) G ∧
      RunWinInv C r E (L + 1) Wx U anchor G ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) G.proc ∧
      AnchoredPrepay.SoundPool10Pre anchor (entryPending C r) G nextBase (pendingFrom C r (L + 1))
        (T.poolAt (ctrl L)) := by
  set r := cycShift (numIntervals_pos C) r0 t
  induction L with
  | zero => exact ⟨base, F, H, W, hown, hpool⟩
  | succ L ih =>
    obtain ⟨base', G, hready, hwin, hown', d, hd, hsound⟩ :=
      ih (by omega) (fun k hk => hstep k (by omega))
    obtain ⟨G', hready', hwin', hown'', hstepG⟩ :=
      runReady_step_frozen_win hg ht hnm1 hhasT hS hready Esep hwin hWx hU hown' (by omega) hreal
    have hc := T.edge_sound hT (hstep L (Nat.lt_succ_self L))
    obtain ⟨w, hw, hle⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc d hd)
    exact ⟨_, G', hready', hwin', hown'', w, hw,
      AnchoredPrepay.SoundDP10Pre.of_leShiftZero hle (hstepG d hsound)⟩

/-- **Trajectory-Indexed Multi-Column Table Execution (`clean_v10_ctrl_table_run_win`):**
Executes `n` interior columns plus the final `effectiveLast`-normalized column along `ctrl : ℕ → ℕ`. -/
theorem clean_v10_ctrl_table_run_win {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    (hS : CleanStrip C (cycShift (numIntervals_pos C) r0 t))
    (T : FixPoolTable) (hT : T.closedOK = true) (ctrl : ℕ → ℕ)
    {cap E n : ℕ} (hE : n + 4 ≤ E)
    (hreal : hReal C (cycShift (numIntervals_pos C) r0 t) ≤ 3)
    (hstep : ∀ k < n,
      let r := cycShift (numIntervals_pos C) r0 t
      (ctrl k, ctrl (k + 1),
        (v10RawBranch C r k).params (v10EffectiveRawState C r k) (v10ColState C r (k + 2))) ∈ T.edges)
    (hfin : let r := cycShift (numIntervals_pos C) r0 t
      let s := v10EffectiveState C r cap n
      let c := effectiveLast (v10ColState C r (n + 2))
      let b := frozenFinishBranch s (v10RawBranch C r n)
      (ctrl n, ctrl (n + 1), b.params s c) ∈ T.edges)
    {anchor initialCharged base Wx U : Finset Plane} {F : RunFrontier M}
    (Esep : RunEntrySeparation C (cycShift (numIntervals_pos C) r0 t) anchor initialCharged)
    (H : RunReady C (cycShift (numIntervals_pos C) r0 t) anchor initialCharged base 1 F)
    (W : RunWinInv C (cycShift (numIntervals_pos C) r0 t) E 1 Wx U anchor F)
    (hWx : RunWxSep C (cycShift (numIntervals_pos C) r0 t) E Wx)
    (hU : RunUSep C (cycShift (numIntervals_pos C) r0 t) E U)
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F.proc)
    (hpool : AnchoredPrepay.SoundPool10Pre anchor (entryPending C (cycShift (numIntervals_pos C) r0 t))
      F base (pendingFrom C (cycShift (numIntervals_pos C) r0 t) 1) (T.poolAt (ctrl 0))) :
    let r := cycShift (numIntervals_pos C) r0 t
    let sM := if v10ColState C r (n + 2) = .st1R then none else v10RightSlot C r (n + 2)
    ∃ G : RunFrontier M,
      RunEndLayout C r anchor initialCharged (n + 2) G ∧
      RunWinInv C r E (n + 2) Wx U anchor G ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) G.proc ∧
      (n + 4 = intLen C r → entryPending C r ⊆ G.charged ∪ runDeferred G ∪ insOpt sM ∅) ∧
      PrefixPrepay.SoundPool10Pre G anchor (entryPending C r) (T.poolAt (ctrl (n + 1))) := by
  obtain ⟨base', F', hr, hw, ho, hpool'⟩ :=
    clean_v10_ctrl_interior_win hg ht hnm1 hhasT hS T hT ctrl hE hreal hstep
      Esep H W hWx hU hown hpool
  obtain ⟨nextBase, G, hterm, hwin, hown', hpend, hstepF⟩ :=
    runReady_finish_frozen_win hg ht hnm1 hhasT hS hr Esep hw hWx hU ho hE hreal (cap := cap)
  have hchk := T.edge_sound hT hfin
  obtain ⟨d, hd, hs⟩ := hpool'
  obtain ⟨w, hw', hle⟩ := List.any_eq_true.mp (List.all_eq_true.mp hchk d hd)
  have hsound := AnchoredPrepay.SoundDP10Pre.of_leShiftZero hle (hstepF d hs)
  exact ⟨G, runTerminal_to_endLayout hterm, hwin, hown', hpend, w, hw',
    fun kv hk hv => (hsound kv hk hv).to_anchor⟩

/-- **Trajectory-Indexed Multi-Column Open6 Table Execution (`clean_v10_ctrl_open6_run_win`):**
Same as `clean_v10_ctrl_table_run_win` without `effectiveLast` on the final column. -/
theorem clean_v10_ctrl_open6_run_win {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule) {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    (hS : CleanStrip C (cycShift (numIntervals_pos C) r0 t))
    (T : FixPoolTable) (hT : T.closedOK = true) (ctrl : ℕ → ℕ)
    {cap E n : ℕ} (hE : n + 4 ≤ E)
    (hreal : hReal C (cycShift (numIntervals_pos C) r0 t) ≤ 3)
    (hstep : ∀ k < n,
      let r := cycShift (numIntervals_pos C) r0 t
      (ctrl k, ctrl (k + 1),
        (v10RawBranch C r k).params (v10EffectiveRawState C r k) (v10ColState C r (k + 2))) ∈ T.edges)
    (hfin : let r := cycShift (numIntervals_pos C) r0 t
      let s := v10EffectiveState C r cap n
      let c := v10ColState C r (n + 2)
      let b := frozenFinishBranch s (v10RawBranch C r n)
      (ctrl n, ctrl (n + 1), b.params s c) ∈ T.edges)
    {anchor initialCharged base Wx U : Finset Plane} {F : RunFrontier M}
    (Esep : RunEntrySeparation C (cycShift (numIntervals_pos C) r0 t) anchor initialCharged)
    (H : RunReady C (cycShift (numIntervals_pos C) r0 t) anchor initialCharged base 1 F)
    (W : RunWinInv C (cycShift (numIntervals_pos C) r0 t) E 1 Wx U anchor F)
    (hWx : RunWxSep C (cycShift (numIntervals_pos C) r0 t) E Wx)
    (hU : RunUSep C (cycShift (numIntervals_pos C) r0 t) E U)
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F.proc)
    (hpool : AnchoredPrepay.SoundPool10Pre anchor (entryPending C (cycShift (numIntervals_pos C) r0 t))
      F base (pendingFrom C (cycShift (numIntervals_pos C) r0 t) 1) (T.poolAt (ctrl 0))) :
    let r := cycShift (numIntervals_pos C) r0 t
    ∃ G : RunFrontier M,
      RunEndLayout C r anchor initialCharged (n + 2) G ∧
      RunWinInv C r E (n + 2) Wx U anchor G ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) G.proc ∧
      (n + 4 = intLen C r → entryPending C r ⊆ G.charged ∪ runDeferred G ∪ insOpt (v10RightSlot C r (n + 2)) ∅) ∧
      PrefixPrepay.SoundPool10Pre G anchor (entryPending C r) (T.poolAt (ctrl (n + 1))) := by
  obtain ⟨base', F', hr, hw, ho, hpool'⟩ :=
    clean_v10_ctrl_interior_win hg ht hnm1 hhasT hS T hT ctrl hE hreal hstep
      Esep H W hWx hU hown hpool
  obtain ⟨nextBase, G, hterm, hwin, hown', hpend, hstepF⟩ :=
    runReady_finish_open6_win hg ht hnm1 hhasT hS hr Esep hw hWx hU ho hE hreal (cap := cap)
  have hchk := T.edge_sound hT hfin
  obtain ⟨d, hd, hs⟩ := hpool'
  obtain ⟨w, hw', hle⟩ := List.any_eq_true.mp (List.all_eq_true.mp hchk d hd)
  have hsound := AnchoredPrepay.SoundDP10Pre.of_leShiftZero hle (hstepF d hs)
  exact ⟨G, runTerminal_to_endLayout hterm, hwin, hown', hpend, w, hw',
    fun kv hk hv => (hsound kv hk hv).to_anchor⟩

/-- **Trajectory-Indexed Clean-Strip Execution (`std` exit, `em_out ∈ {0, 1}` → `WinInv3`):**
Handles BOTH `.std` and `.m1` incoming frontiers, BOTH `intLen = 3` and `intLen ≥ 4`, and BOTH
no-`.st3` and `.st3` strips (`hreal : hReal C r ≤ 3`) along any trajectory `ctrl : ℕ → ℕ`. -/
theorem clean_v10_exec_ctrl_std_winInv3 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    {tL_in : Bool} {Jf : JuncFrontier M} {Jp : JuncPool} {em_in : ℕ}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in Jf)
    (hpool : SoundJuncPool Jf Jp)
    (hinv : WinInv3 C nodeGeom r0 rule em_in t Jf)
    (hnot_m1In : ∀ Fmi, Jf ≠ .m1In Fmi)
    (hS : CleanStrip C (cycShift (numIntervals_pos C) r0 t))
    (hend : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hreal : hReal C (cycShift (numIntervals_pos C) r0 t) ≤ 3)
    {cap : ℕ}
    (selected : Bool)
    (hqb : ∀ Fm, Jf = .m1 Fm → selected = true →
      (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) \
        {ivP C (cycShift (numIntervals_pos C) r0 t) 0,
         ivP C (cycShift (numIntervals_pos C) r0 t) 1,
         ivQ C (cycShift (numIntervals_pos C) r0 t) 1}).card ≤
        if v10ColState C (cycShift (numIntervals_pos C) r0 t) 1 = .st2 then 1 else 2)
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
    (P_out : List DP13) {em_out : ℕ} (hem2 : em_out ≠ 2) (leave_s : Bool)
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
        CleanStrip C r' ∧ 3 ≤ intLen C r' ∧ v10ColState C r' 1 = .st2)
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
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F') ∧
      SoundJuncPool (.std F') (.std P_out) ∧
      WinInv3 C nodeGeom r0 rule em_out (t + 1) (.std F') := by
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
        winInv3_prep_nonM1_std hg hcf ht hnm1 ht0.symm rfl hcov hpool hinv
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
        obtain ⟨F', hcov', hP', hinv'⟩ := runWin_extract_std_winInv3 hg hcf ht hnm1 hhasT hS hE1 hL1
          (by change RunWinInv C r (intLen C r) 1 _ ∅ F0.proc F1; rw [hlen3]; exact hW1)
          hU0 hO1 (by change 1 + 2 = intLen C r; omega) sM (fun sm hsm => by dsimp only [sM] at hsm; split at hsm <;> [cases hsm; exact hsm]) hpend1 hP1
          false false c1L.hasL false c1L.is3 leave_s
          (by rw [hL1.hs]; rfl)
          (by rw [hL1.hr]; simp [firstLeftSlot, c1L]; cases v10ColState C r 1 <;> rfl)
          (fun h => by rw [hL1.ht] at h; simp at h)
          (fun _ => by dsimp only [c1L]; cases v10ColState C r 1 <;> rfl)
          hem2 hleave (by simpa only [show intLen C r - 2 = 1 by omega] using hshared_out)
        refine ⟨F', hcov', hmono13 hP' ?_, hinv'⟩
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
        obtain ⟨F', hcov', hP', hinv'⟩ := runWin_extract_std_winInv3 hg hcf ht hnm1 hhasT hS hE1 hLG hWG hU0 hOG
          (by omega) sM (fun sm hsm => by dsimp only [sM] at hsm; split at hsm <;> [cases hsm; exact hsm])
          (hpendG hn_eq) hPG true _ _ _ _ leave_s hs_eq hr_eq ht_eq (fun _ => hist3)
          hem2 hleave (by simpa only [show intLen C r - 2 = n + 2 by omega] using hshared_out)
        refine ⟨F', hcov', hmono13 hP' ?_, hinv'⟩
        rw [hsM_eq]; exact hexit_ge4 hge4
  | m1 Fm =>
    cases Jp with
    | std _ => exact False.elim hpool
    | m1 P14 =>
      have hU_init : Disjoint Fm.proc ∅ ∧ (∀ u ∈ (∅ : Finset Plane), u ∉ Fm.charged) ∧ (∀ u ∈ (∅ : Finset Plane), Fm.qLeft ≠ some u) :=
        ⟨Finset.disjoint_empty_right _, fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _)⟩
      have hcov_m1 : JuncCov C (deg3Idx C r) false (.m1 Fm) := by
        cases tL_in with | false => exact hcov | true => exact absurd hcov.2 (by decide)
      by_cases hlen3 : intLen C r = 3
      · obtain ⟨ic, F1, hE1, hL1, hW1, hO1, hpend1, hP1⟩ :=
          v10_init_fromM1_win_len3 hg hcf ht hnm1 hhasT hcov_m1 hpool hinv.h2 hS hlen3
            selected (hqb Fm rfl) ∅ (runUSep_empty C r 3) hU_init
        let c1L := effectiveLast (effectiveFirst (v10ColState C r 1))
        let sM := if v10ColState C r 1 = .st1R then none else v10RightSlot C r 1
        have hsM_eq : sM.isSome = c1L.hasR := by
          cases hc : v10ColState C r 1 <;> simp [sM, c1L, hc, effectiveFirst, effectiveLast, V10ColState.hasR, v10RightSlot_isSome]
        obtain ⟨F', hcov', hP', hinv'⟩ := runWin_extract_std_winInv3 hg hcf ht hnm1 hhasT hS hE1 hL1
          (by change RunWinInv C r (intLen C r) 1 _ ∅ _ F1; rw [hlen3]; exact hW1)
          hU0 hO1 (by change 1 + 2 = intLen C r; omega) sM (fun sm hsm => by dsimp only [sM] at hsm; split at hsm <;> [cases hsm; exact hsm]) hpend1 hP1
          false false c1L.hasL false c1L.is3 leave_s
          (by rw [hL1.hs]; rfl)
          (by rw [hL1.hr]; simp [firstLeftSlot, c1L]; cases v10ColState C r 1 <;> rfl)
          (fun h => by rw [hL1.ht] at h; simp at h)
          (fun _ => by dsimp only [c1L]; cases v10ColState C r 1 <;> rfl)
          hem2 hleave (by simpa only [show intLen C r - 2 = 1 by omega] using hshared_out)
        refine ⟨F', hcov', hmono13 hP' ?_, hinv'⟩
        rw [hsM_eq]; exact (hinit_m1 Fm P14 rfl rfl).1 hlen3
      · have hge4 : 4 ≤ intLen C r := by omega
        set n := intLen C r - 4
        have hn_eq : n + 4 = intLen C r := by omega
        obtain ⟨F1, hE1, hR1, hW1, hO1, hP1⟩ :=
          v10_init_fromM1_win hg hcf ht hnm1 hhasT hcov_m1 hpool hinv.h2 hS hend
            selected (hqb Fm rfl) ∅ hU0 hU_init
        have hP1_T := hmono10 hP1 ((hinit_m1 Fm P14 rfl rfl).2 hge4)
        obtain ⟨G, hLG, hWG, hOG, hpendG, hPG⟩ :=
          clean_v10_ctrl_table_run_win hg ht hnm1 hhasT hS T hT ctrl
            (cap := cap) (E := intLen C r) (n := n) hn_eq.le hreal hstep (hfin hge4)
            hE1 hR1 hW1 hWx hU0 hO1 hP1_T
        obtain ⟨hsM_eq, hs_eq, hr_eq, ht_eq, hist3⟩ := frozenFinal_extract_flags hS (cap := cap) (n := n) hn_eq.le hLG
        let sM := if v10ColState C r (n + 2) = .st1R then none else v10RightSlot C r (n + 2)
        obtain ⟨F', hcov', hP', hinv'⟩ := runWin_extract_std_winInv3 hg hcf ht hnm1 hhasT hS hE1 hLG hWG hU0 hOG
          (by omega) sM (fun sm hsm => by dsimp only [sM] at hsm; split at hsm <;> [cases hsm; exact hsm])
          (hpendG hn_eq) hPG true _ _ _ _ leave_s hs_eq hr_eq ht_eq (fun _ => hist3)
          hem2 hleave (by simpa only [show intLen C r - 2 = n + 2 by omega] using hshared_out)
        refine ⟨F', hcov', hmono13 hP' ?_, hinv'⟩
        rw [hsM_eq]; exact hexit_ge4 hge4

/-- **Trajectory-Indexed Clean-Strip Execution (`m1In` exit, `em_out = 2` → `WinInv3`):**
Handles BOTH `.std` and `.m1` incoming frontiers, BOTH `intLen = 3` and `intLen ≥ 4`, and BOTH
no-`.st3` and `.st3` strips (`hreal : hReal C r ≤ 3`) along any trajectory `ctrl : ℕ → ℕ`. -/
theorem clean_v10_exec_ctrl_m1In_winInv3 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    (ht1 : t + 1 < rule.nodes.length)
    (hm1_next : (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true)
    {tL_in : Bool} {Jf : JuncFrontier M} {Jp : JuncPool} {em_in : ℕ}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in Jf)
    (hpool : SoundJuncPool Jf Jp)
    (hinv : WinInv3 C nodeGeom r0 rule em_in t Jf)
    (hnot_m1In : ∀ Fmi, Jf ≠ .m1In Fmi)
    (hS : CleanStrip C (cycShift (numIntervals_pos C) r0 t))
    (hend : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hreal : hReal C (cycShift (numIntervals_pos C) r0 t) ≤ 3)
    {cap : ℕ}
    (selected : Bool)
    (hqb : ∀ Fm, Jf = .m1 Fm → selected = true →
      (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) \
        {ivP C (cycShift (numIntervals_pos C) r0 t) 0,
         ivP C (cycShift (numIntervals_pos C) r0 t) 1,
         ivQ C (cycShift (numIntervals_pos C) r0 t) 1}).card ≤
        if v10ColState C (cycShift (numIntervals_pos C) r0 t) 1 = .st2 then 1 else 2)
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
    (hqB_ext :
      let r := cycShift (numIntervals_pos C) r0 t
      let m := intLen C r - 2
      v10ColState C r m ≠ .st3 →
        (unitNbs M.X (ivQ C r (m + 1)) \ {ivP C r (m + 1), ivP C r (m + 2), ivQ C r m}).card ≤ 2 ∧
        (∀ sm, (if v10ColState C r m = .st1R then none else v10RightSlot C r m) = some sm →
          dist (ivQ C r (m + 1)) sm = 1 ∨ m = 1 ∨ ¬ MergedAt C r (m - 1) ∨
          dist (mergedApex C r (m - 1)) sm ≠ 1))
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
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In Fmi') ∧
      SoundJuncPool (.m1In Fmi') (.std P_out) ∧
      WinInv3 C nodeGeom r0 rule 2 (t + 1) (.m1In Fmi') := by
  classical
  set r := cycShift (numIntervals_pos C) r0 t
  have ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = true := by
    by_contra hne
    exact (hg.hmatch t ht).2.2.2.2.2.2.1 (Bool.eq_false_iff.mpr hne) hnm1 (intVert_zero C r ▸ hS.htri 0 (by omega))
  have hWx : RunWxSep C r (intLen C r) (cleanWx C nodeGeom r0 rule t) :=
    runWxSep_cleanWx hg hcf ht hnm1 hhasT hS
  have hU0 : RunUSep C r (intLen C r) ∅ := runUSep_empty C r (intLen C r)
  have hmonoM1 : ∀ {Fmi' : M1InFrontier M} {Q : List DP13},
      SoundPoolM1In Fmi' Q → poolLeBool DP13.leBool P_out Q = true → SoundPoolM1In Fmi' P_out := fun ⟨d, hd, hs⟩ hle =>
    let ⟨w, hw, hdw⟩ := List.any_eq_true.mp (List.all_eq_true.mp hle d hd)
    ⟨w, hw, SoundM1In.mono_leBool hdw hs⟩
  have hmono10 : ∀ {anchor : Finset Plane} {F1 : RunFrontier M} {Q : List DP10},
      AnchoredPrepay.SoundPool10Pre anchor (entryPending C r) F1 anchor (pendingFrom C r 1) Q →
      poolLeBool DP10.leBool (T.poolAt (ctrl 0)) Q = true →
      AnchoredPrepay.SoundPool10Pre anchor (entryPending C r) F1 anchor (pendingFrom C r 1)
        (T.poolAt (ctrl 0)) := fun ⟨d, hd, hs⟩ hle =>
    let ⟨w, hw, hdw⟩ := List.any_eq_true.mp (List.all_eq_true.mp hle d hd)
    ⟨w, hw, AnchoredPrepay.SoundDP10Pre.mono_leBool hdw hs⟩
  have hqB_helper : ∀ {anchor ic : Finset Plane} {m : ℕ} {F : RunFrontier M}
      (Esep : RunEntrySeparation C r anchor ic) (H : RunEndLayout C r anchor ic m F)
      (hmE : m + 2 = intLen C r),
      let sM := if v10ColState C r m = .st1R then none else v10RightSlot C r m
      (v10ColState C r m).is3 = false →
      ((unitNbs M.X (ivQ C r (m + 1)) ∩ insOpt sM F.charged) ∪
        (sM.elim ∅ fun sm =>
          if dist (ivQ C r (m + 1)) sm = 1 ∨ sm ∈ F.charged ∨ (∀ t0, F.tPrev = some t0 → dist t0 sm ≠ 1)
          then ∅ else {sm})).card ≤ 2 := by
    intro anchor ic m F Esep H hmE sM his3
    have hne3 : v10ColState C r m ≠ .st3 := by intro h; rw [h] at his3; cases his3
    have hm_eq : intLen C r - 2 = m := by omega
    obtain ⟨hcard, hsm_ok⟩ := hqB_ext (by rwa [hm_eq])
    rw [hm_eq] at hcard hsm_ok
    have hempty : (sM.elim (∅ : Finset Plane) fun sm =>
        if dist (ivQ C r (m + 1)) sm = 1 ∨ sm ∈ F.charged ∨ (∀ t0, F.tPrev = some t0 → dist t0 sm ≠ 1)
        then ∅ else {sm}) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      cases hs : sM with
      | none => rw [hs] at hu; exact Finset.notMem_empty _ hu
      | some sm =>
        rw [hs] at hu; simp only [Option.elim_some] at hu
        split_ifs at hu with hcond
        · exact Finset.notMem_empty _ hu
        · push Not at hcond
          obtain ⟨hnd, _, t0, ht0, hdt⟩ := hcond
          obtain ⟨hm2, hmt, rfl⟩ := H.provenance t0 ht0
          rcases hsm_ok sm hs with h1 | h2 | h3 | h4
          · exact hnd h1
          · omega
          · exact h3 hmt
          · exact h4 hdt
    rw [hempty, Finset.union_empty]
    refine (Finset.card_le_card ?_).trans hcard
    intro u hu
    obtain ⟨hnb, hch⟩ := Finset.mem_inter.mp hu
    refine Finset.mem_sdiff.mpr ⟨hnb, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    have hnsm : ∀ p, sM = some p → p ∈ v10Upper C r m := fun p hp => by
      have hR : v10RightSlot C r m = some p := by dsimp [sM] at hp; split at hp <;> [cases hp; exact hp]
      exact v10RightSlot_mem hS H.hm (by omega) hR
    have hnp_ch : ∀ j, m < j → j ≤ intLen C r → ivP C r j ∉ F.charged := fun j hj hjD hc => by
      rcases H.hcharged _ hc with hc0 | hx | ⟨i, hi1, hi2, hU'⟩
      · exact (Esep.p j (by omega) hjD).2.1 hc0
      · rcases H.hproc _ hx with hxA | ⟨i, hi1, hi2, he | he⟩ | ⟨i, hi1, hi2, hmt, he⟩
        · exact (Esep.p j (by omega) hjD).1 hxA
        · by_cases hij : i + 1 = j
          · have hd := C.edge_dist_one (intVert C r i); rw [next_intVert, hij] at hd
            change dist (ivP C r i) (ivP C r j) = 1 at hd
            rw [he, dist_self] at hd; norm_num at hd
          · exact (interval_p_p_dist_gt_one C r (j₁ := i) (j₂ := j) (by omega) hjD).2.2 he.symm
        · by_cases hij : i + 1 = j
          · have hd := (ivQ_dists C r i).2; rw [hij, he, dist_self] at hd; norm_num at hd
          · exact (interval_p_q_dist_gt_one_left C r hS.hT (j₁ := i) (j₂ := j) (by omega) hjD).2.2 he.symm
        · exact upper_ne_p hS hi1 (by omega) hjD
            (v10RightSlot_mem hS hi1 (by omega) (v10RightSlot_merge hS hi1 (by omega) hmt)) he.symm
      · exact upper_ne_p hS hi1 (by omega) hjD hU' rfl
    rcases (by unfold insOpt; cases sM <;> simp [eq_comm] : u ∈ insOpt sM F.charged ↔ sM = some u ∨ u ∈ F.charged).mp hch with hsm | hcF
    · exact ⟨fun h => upper_ne_p hS H.hm (by omega) (by omega) (hnsm _ hsm) h,
        fun h => upper_ne_p hS H.hm (by omega) (by omega) (hnsm _ hsm) h,
        fun h => upper_ne_q hS H.hm (by omega) (by omega) (hnsm _ hsm) h⟩
    · exact ⟨fun h => hnp_ch (m + 1) (by omega) (by omega) (h ▸ hcF),
        fun h => hnp_ch (m + 2) (by omega) (by omega) (h ▸ hcF),
        fun h => F.hq_not_ch (H.hq.symm ▸ h ▸ hcF)⟩
  cases Jf with
  | m1In Fmi => exact absurd rfl (hnot_m1In Fmi)
  | std Fs =>
    cases Jp with
    | m1 _ => exact False.elim hpool
    | std P13 =>
      obtain ⟨F0, _, _, _, _, _, _, hq_tL, hsh0, hP0, hpb⟩ :=
        winInv3_prep_nonM1_std hg hcf ht hnm1 ht0.symm rfl hcov hpool hinv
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
        obtain ⟨Fmi', hcov', hP', hinv'⟩ := runWin_extract_m1In_winInv3 hg hcf ht hnm1 hhasT ht1 hm1_next hS hE1 hL1
          (by change RunWinInv C r (intLen C r) 1 _ ∅ F0.proc F1; rw [hlen3]; exact hW1)
          hO1 (by change 1 + 2 = intLen C r; omega) sM (fun sm hsm => by dsimp only [sM] at hsm; split at hsm <;> [cases hsm; exact hsm]) hpend1 hP1
          false false c1L.hasL false c1L.is3
          (by rw [hL1.hs]; rfl)
          (by rw [hL1.hr]; simp [firstLeftSlot, c1L]; cases v10ColState C r 1 <;> rfl)
          (fun h => by rw [hL1.ht] at h; simp at h)
          (fun _ => his3) (fun h => hqB_helper hE1 hL1 (by omega) (his3.symm.trans h))
        refine ⟨Fmi', hcov', hmonoM1 hP' ?_, hinv'⟩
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
        obtain ⟨Fmi', hcov', hP', hinv'⟩ := runWin_extract_m1In_winInv3 hg hcf ht hnm1 hhasT ht1 hm1_next hS hE1 hLG hWG hOG
          (by omega) sM (fun sm hsm => by dsimp only [sM] at hsm; split at hsm <;> [cases hsm; exact hsm])
          (hpendG hn_eq) hPG true _ _ _ _ hs_eq hr_eq ht_eq (fun _ => hist3)
          (fun h => hqB_helper hE1 hLG (by omega) (hist3.symm.trans h))
        refine ⟨Fmi', hcov', hmonoM1 hP' ?_, hinv'⟩
        rw [hsM_eq]; exact hexit_ge4 hge4
  | m1 Fm =>
    cases Jp with
    | std _ => exact False.elim hpool
    | m1 P14 =>
      have hU_init : Disjoint Fm.proc ∅ ∧ (∀ u ∈ (∅ : Finset Plane), u ∉ Fm.charged) ∧ (∀ u ∈ (∅ : Finset Plane), Fm.qLeft ≠ some u) :=
        ⟨Finset.disjoint_empty_right _, fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _)⟩
      have hcov_m1 : JuncCov C (deg3Idx C r) false (.m1 Fm) := by
        cases tL_in with | false => exact hcov | true => exact absurd hcov.2 (by decide)
      by_cases hlen3 : intLen C r = 3
      · obtain ⟨ic, F1, hE1, hL1, hW1, hO1, hpend1, hP1⟩ :=
          v10_init_fromM1_win_len3 hg hcf ht hnm1 hhasT hcov_m1 hpool hinv.h2 hS hlen3
            selected (hqb Fm rfl) ∅ (runUSep_empty C r 3) hU_init
        let c1L := effectiveLast (effectiveFirst (v10ColState C r 1))
        let sM := if v10ColState C r 1 = .st1R then none else v10RightSlot C r 1
        have hsM_eq : sM.isSome = c1L.hasR := by
          cases hc : v10ColState C r 1 <;> simp [sM, c1L, hc, effectiveFirst, effectiveLast, V10ColState.hasR, v10RightSlot_isSome]
        have his3 : c1L.is3 = (v10ColState C r 1).is3 := by dsimp only [c1L]; cases v10ColState C r 1 <;> rfl
        obtain ⟨Fmi', hcov', hP', hinv'⟩ := runWin_extract_m1In_winInv3 hg hcf ht hnm1 hhasT ht1 hm1_next hS hE1 hL1
          (by change RunWinInv C r (intLen C r) 1 _ ∅ _ F1; rw [hlen3]; exact hW1)
          hO1 (by change 1 + 2 = intLen C r; omega) sM (fun sm hsm => by dsimp only [sM] at hsm; split at hsm <;> [cases hsm; exact hsm]) hpend1 hP1
          false false c1L.hasL false c1L.is3
          (by rw [hL1.hs]; rfl)
          (by rw [hL1.hr]; simp [firstLeftSlot, c1L]; cases v10ColState C r 1 <;> rfl)
          (fun h => by rw [hL1.ht] at h; simp at h)
          (fun _ => his3) (fun h => hqB_helper hE1 hL1 (by omega) (his3.symm.trans h))
        refine ⟨Fmi', hcov', hmonoM1 hP' ?_, hinv'⟩
        rw [hsM_eq]; exact (hinit_m1 Fm P14 rfl rfl).1 hlen3
      · have hge4 : 4 ≤ intLen C r := by omega
        set n := intLen C r - 4
        have hn_eq : n + 4 = intLen C r := by omega
        obtain ⟨F1, hE1, hR1, hW1, hO1, hP1⟩ :=
          v10_init_fromM1_win hg hcf ht hnm1 hhasT hcov_m1 hpool hinv.h2 hS hend
            selected (hqb Fm rfl) ∅ hU0 hU_init
        have hP1_T := hmono10 hP1 ((hinit_m1 Fm P14 rfl rfl).2 hge4)
        obtain ⟨G, hLG, hWG, hOG, hpendG, hPG⟩ :=
          clean_v10_ctrl_table_run_win hg ht hnm1 hhasT hS T hT ctrl
            (cap := cap) (E := intLen C r) (n := n) hn_eq.le hreal hstep (hfin hge4)
            hE1 hR1 hW1 hWx hU0 hO1 hP1_T
        obtain ⟨hsM_eq, hs_eq, hr_eq, ht_eq, hist3⟩ := frozenFinal_extract_flags hS (cap := cap) (n := n) hn_eq.le hLG
        let sM := if v10ColState C r (n + 2) = .st1R then none else v10RightSlot C r (n + 2)
        obtain ⟨Fmi', hcov', hP', hinv'⟩ := runWin_extract_m1In_winInv3 hg hcf ht hnm1 hhasT ht1 hm1_next hS hE1 hLG hWG hOG
          (by omega) sM (fun sm hsm => by dsimp only [sM] at hsm; split at hsm <;> [cases hsm; exact hsm])
          (hpendG hn_eq) hPG true _ _ _ _ hs_eq hr_eq ht_eq (fun _ => hist3)
          (fun h => hqB_helper hE1 hLG (by omega) (hist3.symm.trans h))
        refine ⟨Fmi', hcov', hmonoM1 hP' ?_, hinv'⟩
        rw [hsM_eq]; exact hexit_ge4 hge4

/-- **Trajectory-Indexed Clean-Strip Execution (`Open6` exit, NO `effectiveLast`!):**
Handles BOTH `.std` and `.m1` incoming frontiers, arbitrary external reserved set `U`, and
BOTH `intLen = 3` and `intLen ≥ 4` along any trajectory `ctrl : ℕ → ℕ`. -/
theorem clean_v10_exec_ctrl_open6 {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length)
    (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    {tL_in : Bool} {Jf : JuncFrontier M} {Jp : JuncPool} {em_in : ℕ}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in Jf)
    (hpool : SoundJuncPool Jf Jp)
    (hinv : WinInv3 C nodeGeom r0 rule em_in t Jf)
    (hnot_m1In : ∀ Fmi, Jf ≠ .m1In Fmi)
    (hS : CleanStrip C (cycShift (numIntervals_pos C) r0 t))
    (hend : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hreal : hReal C (cycShift (numIntervals_pos C) r0 t) ≤ 3)
    {cap : ℕ}
    (U : Finset Plane) (hU : RunUSep C (cycShift (numIntervals_pos C) r0 t)
      (intLen C (cycShift (numIntervals_pos C) r0 t)) U)
    (hU_fut : U ⊆ futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t))
    (hU_std : ∀ Fs, Jf = .std Fs → Disjoint Fs.proc U)
    (hU_m1 : ∀ Fm, Jf = .m1 Fm → Disjoint Fm.proc U ∧ (∀ u ∈ U, Fm.qLeft ≠ some u))
    (selected : Bool)
    (hqb : ∀ Fm, Jf = .m1 Fm → selected = true →
      (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) \
        {ivP C (cycShift (numIntervals_pos C) r0 t) 0,
         ivP C (cycShift (numIntervals_pos C) r0 t) 1,
         ivQ C (cycShift (numIntervals_pos C) r0 t) 1}).card ≤
        if v10ColState C (cycShift (numIntervals_pos C) r0 t) 1 = .st2 then 1 else 2)
    (T : FixPoolTable) (hT : T.closedOK = true) (ctrl : ℕ → ℕ)
    (hstep : ∀ k < intLen C (cycShift (numIntervals_pos C) r0 t) - 4,
      let r := cycShift (numIntervals_pos C) r0 t
      (ctrl k, ctrl (k + 1),
        (v10RawBranch C r k).params (v10EffectiveRawState C r k) (v10ColState C r (k + 2))) ∈ T.edges)
    (hfin : 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) →
      let r := cycShift (numIntervals_pos C) r0 t
      let n := intLen C r - 4
      let s := v10EffectiveState C r cap n
      let c := v10ColState C r (n + 2)
      let b := frozenFinishBranch s (v10RawBranch C r n)
      (ctrl n, ctrl (n + 1), b.params s c) ∈ T.edges)
    (P_out : List DP6)
    (hinit_std : ∀ Fs P13, Jf = .std Fs → Jp = .std P13 →
      let r := cycShift (numIntervals_pos C) r0 t
      let c1 := effectiveFirst (v10ColState C r 1)
      let P13' := poolPrepNonM1 tL_in true (t == 0) em_in P13
      (intLen C r = 3 →
        poolLeBool DP6.leBool P_out
          (poolExtractRunToOpen6 false false (v10ColState C r 1).hasR c1.hasL false
            (poolInitRunFromFrontier tL_in tL_in c1.hasL c1.qExt P13')) = true) ∧
      (4 ≤ intLen C r →
        poolLeBool DP10.leBool (T.poolAt (ctrl 0))
          (poolInitRunFromFrontier tL_in tL_in c1.hasL c1.qExt P13') = true))
    (hinit_m1 : ∀ Fm P14, Jf = .m1 Fm → Jp = .m1 P14 →
      let r := cycShift (numIntervals_pos C) r0 t
      let c1 := effectiveFirst (v10ColState C r 1)
      let qb := if v10ColState C r 1 = .st2 then 1 else 2
      (intLen C r = 3 →
        poolLeBool DP6.leBool P_out
          (poolExtractRunToOpen6 false false (v10ColState C r 1).hasR c1.hasL false
            (poolInitRunFromM1 selected c1.hasL (decide (v10ColState C r 1 = .st2)) c1.qExt qb P14)) = true) ∧
      (4 ≤ intLen C r →
        poolLeBool DP10.leBool (T.poolAt (ctrl 0))
          (poolInitRunFromM1 selected c1.hasL (decide (v10ColState C r 1 = .st2)) c1.qExt qb P14) = true))
    (hexit_ge4 : 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) →
      let r := cycShift (numIntervals_pos C) r0 t
      let n := intLen C r - 4
      let s := v10EffectiveState C r cap n
      let c := v10ColState C r (n + 2)
      let b := frozenFinishBranch s (v10RawBranch C r n)
      let fS := frozenNormalize cap (frozenAdvance s (n + 2) c b)
      poolLeBool DP6.leBool P_out
        (poolExtractRunToOpen6 true fS.prevPrev.hasR fS.prev.hasR fS.prev.hasL fS.merged
          (T.poolAt (ctrl (n + 1)))) = true) :
    let r := cycShift (numIntervals_pos C) r0 t
    let m := intLen C r - 2
    ∃ F' : Open6Frontier M false,
      F'.pM = ivP C r m ∧ F'.qM = some (ivQ C r m) ∧ F'.sM = v10RightSlot C r m ∧
      Disjoint F'.proc U ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F'.proc ∧
      Open6Cov C F' (intVert C r m) ∧
      SoundPool6 F' P_out := by
  classical
  set r := cycShift (numIntervals_pos C) r0 t
  have ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = true := by
    by_contra hne
    exact (hg.hmatch t ht).2.2.2.2.2.2.1 (Bool.eq_false_iff.mpr hne) hnm1 (intVert_zero C r ▸ hS.htri 0 (by omega))
  have hWx : RunWxSep C r (intLen C r) (cleanWx C nodeGeom r0 rule t) :=
    runWxSep_cleanWx hg hcf ht hnm1 hhasT hS
  have hmono6 : ∀ {F' : Open6Frontier M false} {Q : List DP6},
      SoundPool6 F' Q → poolLeBool DP6.leBool P_out Q = true → SoundPool6 F' P_out := fun ⟨d, hd, hs⟩ hle =>
    let ⟨w, hw, hdw⟩ := List.any_eq_true.mp (List.all_eq_true.mp hle d hd)
    ⟨w, hw, SoundDP6.mono_leBool hdw hs⟩
  have hmono10 : ∀ {anchor : Finset Plane} {F1 : RunFrontier M} {Q : List DP10},
      AnchoredPrepay.SoundPool10Pre anchor (entryPending C r) F1 anchor (pendingFrom C r 1) Q →
      poolLeBool DP10.leBool (T.poolAt (ctrl 0)) Q = true →
      AnchoredPrepay.SoundPool10Pre anchor (entryPending C r) F1 anchor (pendingFrom C r 1)
        (T.poolAt (ctrl 0)) := fun ⟨d, hd, hs⟩ hle =>
    let ⟨w, hw, hdw⟩ := List.any_eq_true.mp (List.all_eq_true.mp hle d hd)
    ⟨w, hw, AnchoredPrepay.SoundDP10Pre.mono_leBool hdw hs⟩
  have hprefix_of_len3 : ∀ {anchor : Finset Plane} {F1 : RunFrontier M} {Q : List DP10},
      intLen C r = 3 →
      AnchoredPrepay.SoundPool10Pre anchor (entryPending C r) F1 anchor (pendingFrom C r 1) Q →
      PrefixPrepay.SoundPool10Pre F1 anchor (entryPending C r) Q := fun _ ⟨d, hd, hs⟩ =>
    ⟨d, hd, fun kv hkv hgt => (hs kv hkv hgt).to_anchor⟩
  have hpend_of_len3 : ∀ {anchor : Finset Plane} {F1 : RunFrontier M},
      intLen C r = 3 → RunWinInv C r (intLen C r) 1 (cleanWx C nodeGeom r0 rule t) U anchor F1 →
      entryPending C r ⊆ F1.charged ∪ runDeferred F1 ∪ insOpt (v10RightSlot C r 1) ∅ := fun hlen3 W1 u hu => by
    have hemp : pendingFrom C r 1 = ∅ := by
      simpa only [show intLen C r - 2 = 1 by omega] using pendingFrom_end_empty hend
    exact W1.hpending_cov u hu (by simp [hemp])
  cases Jf with
  | m1In Fmi => exact absurd rfl (hnot_m1In Fmi)
  | std Fs =>
    cases Jp with
    | m1 _ => exact False.elim hpool
    | std P13 =>
      obtain ⟨F0, hF0p, _, _, _, _, _, hq_tL, hsh0, hP0, hpb⟩ :=
        winInv3_prep_nonM1_std hg hcf ht hnm1 ht0.symm rfl hcov hpool hinv
      have hU_init : Disjoint F0.proc U ∧ (∀ u ∈ U, u ∉ F0.charged) ∧ (∀ u ∈ U, F0.sCur ≠ some u) :=
        ⟨hF0p.symm ▸ hU_std Fs rfl,
         fun u hu hc => Finset.disjoint_left.mp hpb.hdisj hc (hU_fut hu),
         fun u hu hs => hpb.hs_not_fut u hs (hU_fut hu)⟩
      obtain ⟨F1, hE1, hR1, hW1, hO1, hP1⟩ :=
        v10_init_fromFrontier_win hg hcf ht hnm1 hhasT hpb hP0 hS hend hsh0 U hU hU_init
      by_cases hlen3 : intLen C r = 3
      · have hm_eq : intLen C r - 2 = 1 := by omega
        let c1 := effectiveFirst (v10ColState C r 1)
        have hL1 := runReady_to_endLayout le_rfl hR1 (by rw [hR1.hrn]; rfl)
        obtain ⟨F', hFp', hpm, hqm, hsm, hUd, hcov', hP'⟩ :=
          runWin_extract_open6 hS hE1 hL1 hW1 hWx hU (by omega)
            (hpend_of_len3 hlen3 hW1) (hprefix_of_len3 hlen3 hP1)
            false false c1.hasL false
            (by rw [hL1.hs]; rfl)
            (by rw [hL1.hr]; simp [firstLeftSlot, c1]; cases v10ColState C r 1 <;> rfl)
            (fun h => by rw [hL1.ht] at h; simp at h)
        refine ⟨F', by rw [hm_eq]; exact hpm, by rw [hm_eq]; exact hqm, by rw [hm_eq]; exact hsm,
          hUd, hFp'.symm ▸ hO1, by rw [hm_eq]; exact hcov', hmono6 hP' ?_⟩
        rw [v10RightSlot_isSome, hq_tL]; exact (hinit_std Fs P13 rfl rfl).1 hlen3
      · have hge4 : 4 ≤ intLen C r := by omega
        set n := intLen C r - 4
        have hn_eq : n + 4 = intLen C r := by omega
        have hm_eq : intLen C r - 2 = n + 2 := by omega
        have hP1_T := hmono10 hP1 (by rw [hq_tL]; exact (hinit_std Fs P13 rfl rfl).2 hge4)
        obtain ⟨G, hLG, hWG, hOG, hpendG, hPG⟩ :=
          clean_v10_ctrl_open6_run_win hg ht hnm1 hhasT hS T hT ctrl
            (cap := cap) (E := intLen C r) (n := n) hn_eq.le hreal hstep (hfin hge4)
            hE1 hR1 hW1 hWx hU hO1 hP1_T
        obtain ⟨hsM_eq, hs_eq, hr_eq, ht_eq⟩ := frozenOpen6_extract_flags hS (cap := cap) (n := n) hn_eq.le hLG
        obtain ⟨F', hFp', hpm, hqm, hsm, hUd, hcov', hP'⟩ :=
          runWin_extract_open6 hS hE1 hLG hWG hWx hU (by omega) (hpendG hn_eq) hPG
            true _ _ _ hs_eq hr_eq ht_eq
        refine ⟨F', by rw [hm_eq]; exact hpm, by rw [hm_eq]; exact hqm, by rw [hm_eq]; exact hsm,
          hUd, hFp'.symm ▸ hOG, by rw [hm_eq]; exact hcov', hmono6 hP' ?_⟩
        rw [hsM_eq]; exact hexit_ge4 hge4
  | m1 Fm =>
    cases Jp with
    | std _ => exact False.elim hpool
    | m1 P14 =>
      have hcov_m1 : JuncCov C (deg3Idx C r) false (.m1 Fm) := by
        cases tL_in with | false => exact hcov | true => exact absurd hcov.2 (by decide)
      have hU_init : Disjoint Fm.proc U ∧ (∀ u ∈ U, u ∉ Fm.charged) ∧ (∀ u ∈ U, Fm.qLeft ≠ some u) :=
        ⟨(hU_m1 Fm rfl).1,
         fun u hu hc => Finset.disjoint_left.mp (hinv.h2.hinv.hch_disj (fun _ h => nomatch h)) hc (hU_fut hu),
         (hU_m1 Fm rfl).2⟩
      obtain ⟨F1, hE1, hR1, hW1, hO1, hP1⟩ :=
        v10_init_fromM1_win hg hcf ht hnm1 hhasT hcov_m1 hpool hinv.h2 hS hend
          selected (hqb Fm rfl) U hU hU_init
      by_cases hlen3 : intLen C r = 3
      · have hm_eq : intLen C r - 2 = 1 := by omega
        let c1 := effectiveFirst (v10ColState C r 1)
        have hL1 := runReady_to_endLayout le_rfl hR1 (by rw [hR1.hrn]; rfl)
        obtain ⟨F', hFp', hpm, hqm, hsm, hUd, hcov', hP'⟩ :=
          runWin_extract_open6 hS hE1 hL1 hW1 hWx hU (by omega)
            (hpend_of_len3 hlen3 hW1) (hprefix_of_len3 hlen3 hP1)
            false false c1.hasL false
            (by rw [hL1.hs]; rfl)
            (by rw [hL1.hr]; simp [firstLeftSlot, c1]; cases v10ColState C r 1 <;> rfl)
            (fun h => by rw [hL1.ht] at h; simp at h)
        refine ⟨F', by rw [hm_eq]; exact hpm, by rw [hm_eq]; exact hqm, by rw [hm_eq]; exact hsm,
          hUd, hFp'.symm ▸ hO1, by rw [hm_eq]; exact hcov', hmono6 hP' ?_⟩
        rw [v10RightSlot_isSome]; exact (hinit_m1 Fm P14 rfl rfl).1 hlen3
      · have hge4 : 4 ≤ intLen C r := by omega
        set n := intLen C r - 4
        have hn_eq : n + 4 = intLen C r := by omega
        have hm_eq : intLen C r - 2 = n + 2 := by omega
        have hP1_T := hmono10 hP1 ((hinit_m1 Fm P14 rfl rfl).2 hge4)
        obtain ⟨G, hLG, hWG, hOG, hpendG, hPG⟩ :=
          clean_v10_ctrl_open6_run_win hg ht hnm1 hhasT hS T hT ctrl
            (cap := cap) (E := intLen C r) (n := n) hn_eq.le hreal hstep (hfin hge4)
            hE1 hR1 hW1 hWx hU hO1 hP1_T
        obtain ⟨hsM_eq, hs_eq, hr_eq, ht_eq⟩ := frozenOpen6_extract_flags hS (cap := cap) (n := n) hn_eq.le hLG
        obtain ⟨F', hFp', hpm, hqm, hsm, hUd, hcov', hP'⟩ :=
          runWin_extract_open6 hS hE1 hLG hWG hWx hU (by omega) (hpendG hn_eq) hPG
            true _ _ _ hs_eq hr_eq ht_eq
        refine ⟨F', by rw [hm_eq]; exact hpm, by rw [hm_eq]; exact hqm, by rw [hm_eq]; exact hsm,
          hUd, hFp'.symm ▸ hOG, by rw [hm_eq]; exact hcov', hmono6 hP' ?_⟩
        rw [hsM_eq]; exact hexit_ge4 hge4

/-- **Single-Interval Clean-Strip Tail Refutation (`clean_v10_refute_single_ctrl`):**
Refutes any 1-node clean-strip rule (`intLen = 3` or `intLen ≥ 4`, with or without `.st3`,
`hreal : hReal C r ≤ 3`) along an arbitrary trajectory `ctrl : ℕ → ℕ` whose exit pool closes
non-negatively (`closeJuncPoolNonNeg (.std P_out) true rule.ra = true`). -/
theorem clean_v10_refute_single_ctrl {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {nodeGeom : ℕ → GeomBlockSpec} {nodeT0 : ℕ → Bool}
    {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    (hlen1 : rule.nodes.length = 1) (hnodeT0 : ∀ n, nodeT0 n = (nodeGeom n).t0)
    (hla_deg : rule.la = 1 → (unitNbs M.X (C.poly.v (C.poly.prev (deg3Idx C r0)))).card ≤ 4)
    (hra_deg : rule.ra = 1 →
      (unitNbs M.X (C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 1))))).card ≤ 4)
    (hnm1 : (nodeGeom (rule.nodes[0]'(by omega))).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[0]'(by omega))).hasT = true)
    (hS : CleanStrip C (cycShift (numIntervals_pos C) r0 0))
    (hend : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 0))
    (hreal : hReal C (cycShift (numIntervals_pos C) r0 0) ≤ 3)
    {cap : ℕ}
    (T : FixPoolTable) (hT : T.closedOK = true) (ctrl : ℕ → ℕ)
    (hstep : ∀ k < intLen C (cycShift (numIntervals_pos C) r0 0) - 4,
      let r := cycShift (numIntervals_pos C) r0 0
      (ctrl k, ctrl (k + 1),
        (v10RawBranch C r k).params (v10EffectiveRawState C r k) (v10ColState C r (k + 2))) ∈ T.edges)
    (hfin : 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 0) →
      let r := cycShift (numIntervals_pos C) r0 0
      let n := intLen C r - 4
      let s := v10EffectiveState C r cap n
      let c := effectiveLast (v10ColState C r (n + 2))
      let b := frozenFinishBranch s (v10RawBranch C r n)
      (ctrl n, ctrl (n + 1), b.params s c) ∈ T.edges)
    (P_out : List DP13) (hclose : closeJuncPoolNonNeg (.std P_out) true rule.ra = true)
    (hinit : let r := cycShift (numIntervals_pos C) r0 0
      let init := initStartPool rule.la (nodeT0 (rule.nodes.getD 0 0))
      let c1 := effectiveFirst (v10ColState C r 1); let c1L := effectiveLast c1
      let P13' := poolPrepNonM1 init.2 true true 0 init.1
      (intLen C r = 3 → poolLeBool DP13.leBool P_out (poolExtractRunToFrontier false false c1L.hasR c1L.hasL false c1L.is3 false 0
          (poolInitRunFromFrontier init.2 init.2 c1L.hasL c1L.qExt P13')) = true) ∧
      (4 ≤ intLen C r → poolLeBool DP10.leBool (T.poolAt (ctrl 0))
          (poolInitRunFromFrontier init.2 init.2 c1.hasL c1.qExt P13') = true))
    (hexit_ge4 : 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 0) →
      let r := cycShift (numIntervals_pos C) r0 0; let n := intLen C r - 4
      let s := v10EffectiveState C r cap n
      let fS := frozenNormalize cap (frozenAdvance s (n + 2) (effectiveLast (v10ColState C r (n + 2))) (frozenFinishBranch s (v10RawBranch C r n)))
      poolLeBool DP13.leBool P_out (poolExtractRunToFrontier true fS.prevPrev.hasR fS.prev.hasR fS.prev.hasL fS.merged fS.prev.is3 false 0 (T.poolAt (ctrl (n + 1)))) = true) :
    False :=
  winInv3_single_refute hg hcf hlen1 hnodeT0 hla_deg hra_deg (em_out := 0) hclose fun Fs hcov0 hP0 hinv0 => by
    obtain ⟨F1, hcov1, hP1, hinv1⟩ := clean_v10_exec_ctrl_std_winInv3 hg hcf (t := 0) (by omega)
      hnm1 hhasT (Jp := .std (initStartPool rule.la (nodeT0 (rule.nodes.getD 0 0))).1)
      hcov0 hP0 hinv0 (fun _ h => nomatch h) hS hend hreal (cap := cap) false (fun _ h => nomatch h)
      T hT ctrl hstep hfin P_out (em_out := 0) (by decide) false (fun _ => rfl)
      (fun h => absurd h (by decide))
      (fun _ _ h1 h2 => by cases h1; cases h2; exact hinit)
      (fun _ _ h => nomatch h) hexit_ge4
    exact ⟨.std F1, hcov1, hP1, hinv1⟩

/-! ## Section 2: Prepay-Aware Corner-to-Run Bridges (`PrepayMid5Step` & `PrepayMidNtToRunStep`)

These lift `DPCorner.bridgeMid5ToRun` and `DPCorner.bridgeMidNtToRun` directly into
`PrefixPrepay.SoundPool10Pre` against an arbitrary right-side pending set `P`, keeping the
exact `qR1_ext = cR1.qExt ∈ {0, 1}` bound by routing `F.proc ∪ {u5}` (resp. `F.proc ∪ {wB}`)
contacts with `P` into `pre'` at zero extra penalty. -/

private lemma mem_insOpt_se {o : Option Plane} {s : Finset Plane} {x : Plane} :
    x ∈ insOpt o s ↔ o = some x ∨ x ∈ s := by
  classical
  unfold insOpt
  cases o with
  | none => simp
  | some v => simp [Finset.mem_insert, eq_comm]

private lemma bool_if_mul_se (b : Bool) (c : Int) :
    (if b then c else 0) = c * (if b then (1 : Int) else 0) := by
  cases b <;> simp

/-- Prepay-aware `mid5` corner step from `Open6Frontier M false` across `(pC, u5, qC)` into a
`RunFrontier` with pending set `P` erased from `charged` and prepaid from `insert u5 F.proc`. -/
structure PrepayMid5Step {M : MinimalCounterexample19_72} (F : Open6Frontier M false)
    (P : Finset Plane) (has_sL has_rR adj_L adj_R s_adj r_adj : Bool) (ext_u5 qR1_ext : Nat) where
  qM_val : Plane
  hqM_eq : F.qM = some qM_val
  hsL_eq : F.sM.isSome = has_sL
  pC : Plane
  u5 : Plane
  qC : Plane
  r1 : Option Plane
  hpC_X : pC ∈ M.X
  hu5_X : u5 ∈ M.X
  hqC_X : qC ∈ M.X
  hr1_eq : r1.isSome = has_rR
  hpC_fresh : pC ∉ F.proc ∧ pC ∉ F.charged ∧ pC ≠ u5 ∧ pC ≠ qC ∧ (∀ u, F.sM = some u → u ≠ pC)
  hu5_fresh : u5 ∉ F.proc ∧ u5 ∉ F.charged ∧ u5 ≠ qC ∧ (∀ u, F.sM = some u → u ≠ u5)
  hqC_fresh : qC ∉ F.proc ∧ qC ∉ F.charged ∧ (∀ u, F.sM = some u → u ≠ qC)
  hpC_only_pq : ∀ x ∈ F.proc, dist x pC = 1 → x = F.pM ∨ x = qM_val
  hpC_ext : unitNbs M.X pC ∩ (F.charged \ insOpt r1 ∅) = ∅
  hpC_no_sM : ∀ u, F.sM = some u → dist pC u ≠ 1
  hu5_only_proc : ∀ x ∈ F.proc, dist x u5 = 1 → adj_L = true ∧ x = qM_val
  hu5_ext : (unitNbs M.X u5 ∩ (F.charged \ insOpt r1 ∅)).card ≤ ext_u5
  hu5_sM : ∀ u, F.sM = some u → dist u5 u = 1 → s_adj = true
  hqC_no_proc : ∀ x ∈ F.proc, dist x qC ≠ 1
  hqC_ext : (unitNbs M.X qC ∩ ((F.charged \ P) \ insOpt r1 ∅)).card ≤ qR1_ext
  hqC_no_sM : ∀ u, F.sM = some u → dist qC u ≠ 1
  hu5_qC : dist u5 qC = 1 → adj_R = true
  hr1_spec : ∀ r, r1 = some r →
    r ∈ M.X ∧ r ∉ insert pC (insert qC (insert u5 F.proc)) ∧
    (∀ x ∈ insert pC (insert qC F.proc), dist x r = 1 → x = qC ∨ (x ∈ F.proc ∧ r ∈ F.charged)) ∧
    (dist u5 r = 1 → r_adj = true)
  hP_X : P ⊆ M.X
  hP_disj_proc : Disjoint P (insert pC (insert qC (insert u5 F.proc)))
  hP_not_sM : ∀ u, F.sM = some u → u ∉ P
  hP_not_r1 : ∀ r, r1 = some r → r ∉ P
  hP_contact : ∀ x ∈ insert u5 F.proc, ∀ u ∈ P, dist x u = 1 → u ∈ F.charged

/-- Target `RunFrontier` after crossing a prepay-aware `mid5` corner with `P` erased. -/
noncomputable def PrepayMid5Step.nextFrontier {M : MinimalCounterexample19_72}
    {F : Open6Frontier M false} {P : Finset Plane}
    {has_sL has_rR adj_L adj_R s_adj r_adj : Bool} {ext_u5 qR1_ext : Nat}
    (S : PrepayMid5Step F P has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext) : RunFrontier M :=
  { proc := insert S.pC (insert S.qC (insert S.u5 F.proc))
    hproc_sub := Finset.insert_subset S.hpC_X (Finset.insert_subset S.hqC_X (Finset.insert_subset S.hu5_X F.hproc_sub))
    charged := (insert S.u5 (insert F.pM (insert S.qM_val (insOpt F.sM F.charged))) \ P) \ insOpt S.r1 ∅
    hcharged_sub := Finset.sdiff_subset.trans (Finset.sdiff_subset.trans (Finset.insert_subset S.hu5_X
      (Finset.insert_subset (F.hproc_sub F.hpM_mem)
        (Finset.insert_subset (F.hqM_spec S.qM_val S.hqM_eq).1
          (insOpt_subset F.hcharged_sub (fun u hu => (F.hsM_spec u hu).1))))))
    pPrev := S.pC
    qPrev := S.qC
    hp_mem := Finset.mem_insert_self _ _
    hq_mem := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    hp_not_ch := by
      intro hmem
      have h1 := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hmem).1).1
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert] at h1
      rcases h1 with h | h | h | h
      · exact S.hpC_fresh.2.2.1 h
      · exact S.hpC_fresh.1 (h ▸ F.hpM_mem)
      · exact S.hpC_fresh.1 (h ▸ (F.hqM_spec S.qM_val S.hqM_eq).2.2.2)
      · exact notMem_insOpt S.hpC_fresh.2.1 S.hpC_fresh.2.2.2.2 h
    hq_not_ch := by
      intro hmem
      have h1 := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hmem).1).1
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert] at h1
      rcases h1 with h | h | h | h
      · exact S.hu5_fresh.2.2.1.symm h
      · exact S.hqC_fresh.1 (h ▸ F.hpM_mem)
      · exact S.hqC_fresh.1 (h ▸ (F.hqM_spec S.qM_val S.hqM_eq).2.2.2)
      · exact notMem_insOpt S.hqC_fresh.2.1 S.hqC_fresh.2.2 h
    hpq_ne := S.hpC_fresh.2.2.2.1
    tPrev := none
    ht_mem := fun _ h => by cases h
    sPrev := none
    rCur := S.r1
    rNext := none
    hs_sub := fun _ h => by cases h
    hr_sub := fun r hr => ⟨(S.hr1_spec r hr).1, (S.hr1_spec r hr).2.1,
      fun h => (Finset.mem_sdiff.mp h).2 (by simp [insOpt, hr])⟩
    hrn_sub := fun _ h => by cases h }

/-- Prepay-aware geometric soundness of `DPCorner.bridgeMid5ToRun`. -/
theorem soundDP10Pre_bridgeMid5ToRun {M : MinimalCounterexample19_72} {F : Open6Frontier M false}
    {P : Finset Plane} {has_sL has_rR adj_L adj_R s_adj r_adj : Bool} {ext_u5 qR1_ext : Nat}
    {d : DP6}
    (S : PrepayMid5Step F P has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext)
    (hd : SoundDP6 F d) :
    PrefixPrepay.SoundDP10Pre S.nextFrontier (insert S.u5 F.proc) P
      (DPCorner.bridgeMid5ToRun has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext d) := by
  classical
  have hinner : ∀ (kv : Open6State × Int) (chs : List (Bool × Bool × Bool)) (acc : DP10),
      (NEG < kv.2 → F.Realizes kv.1 kv.2) →
      PrefixPrepay.SoundDP10Pre S.nextFrontier (insert S.u5 F.proc) P acc →
      PrefixPrepay.SoundDP10Pre S.nextFrontier (insert S.u5 F.proc) P (chs.foldl (fun a ch =>
        match bridgeMid5Entry has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext kv.1 kv.2 ch with
        | none => a
        | some (k10, sc) => DP10.insertMax k10 sc a) acc) := by
    intro kv chs
    induction chs with
    | nil => intro acc _ hacc; exact hacc
    | cons ch tl ih =>
      intro acc hkv hacc
      simp only [List.foldl_cons]
      apply ih _ hkv
      rcases kv with ⟨k, sc0⟩
      dsimp only at hkv
      rcases ch with ⟨xp_c, xu_5, xq_c⟩
      cases hstep : bridgeMid5Entry has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext k sc0 (xp_c, xu_5, xq_c) with
      | none => exact hacc
      | some p =>
        rcases p with ⟨k10, sc⟩
        apply PrefixPrepay.SoundDP10Pre.insertMax hacc
        intro _
        dsimp only [bridgeMid5Entry] at hstep
        have hguard :
            ((((sc0 ≤ NEG || (xp_c && (k.xp || k.xq))) || (xu_5 && adj_L && k.xq)) ||
              (xq_c && (xp_c || (adj_R && xu_5)))) || (xp_c && xu_5)) = false := by
          by_contra hg; have ht := Bool.eq_true_of_not_eq_false hg; simp [ht] at hstep
        simp only [hguard, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨hk_eq, hsc_eq⟩
        subst hk_eq; subst hsc_eq
        rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff,
            decide_eq_false_iff_not] at hguard
        obtain ⟨⟨⟨⟨hv_not_le, hno_pc_pq⟩, hno_u5_q⟩, hno_qc⟩, hno_pc_u5⟩ := hguard
        obtain ⟨T, pre, hsub, hpre, hind, hne, hxp, hcp, hxq_all, _, hcq_all, hcs, hsc⟩ := hkv (lt_of_not_ge hv_not_le)
        have hxq : S.qM_val ∈ T ↔ k.xq = true := hxq_all rfl S.qM_val S.hqM_eq
        have hcq : S.qM_val ∈ openNbPlane M.X T → k.cq = true ∨ S.qM_val ∈ pre := hcq_all S.qM_val S.hqM_eq
        let Ap : Finset Plane := if xp_c then {S.pC} else ∅
        let Au : Finset Plane := if xu_5 then {S.u5} else ∅
        let Aq : Finset Plane := if xq_c then {S.qC} else ∅
        let T' : Finset Plane := T ∪ (Ap ∪ (Au ∪ Aq))
        let Sfl : Finset Plane := insOpt S.r1 ∅
        let ch_sw : Finset Plane := F.charged \ Sfl
        let ch_q : Finset Plane := (F.charged \ P) \ Sfl
        let Pu5 : Finset Plane := if xu_5 then unitNbs M.X S.u5 ∩ (F.charged ∩ P) else ∅
        let pre_sw : Finset Plane := (pre ∪ (openNbPlane M.X T ∩ (F.charged ∩ (Sfl ∪ P)))) ∪ Pu5
        let pre' : Finset Plane := pre_sw \ T'
        have hT_sub_T' : T ⊆ T' := Finset.subset_union_left
        have hmem_T' : ∀ x, x ∈ T' ↔
            x ∈ T ∨ (xp_c = true ∧ x = S.pC) ∨ (xu_5 = true ∧ x = S.u5) ∨ (xq_c = true ∧ x = S.qC) := by
          intro x; simp only [T', Ap, Au, Aq, Finset.mem_union]
          constructor
          · rintro (h | h | h | h)
            · exact Or.inl h
            · cases hp : xp_c <;> simp [hp] at h; exact Or.inr (Or.inl ⟨rfl, h⟩)
            · cases hu : xu_5 <;> simp [hu] at h; exact Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))
            · cases hq : xq_c <;> simp [hq] at h; exact Or.inr (Or.inr (Or.inr ⟨rfl, h⟩))
          · rintro (h | ⟨hp, rfl⟩ | ⟨hu, rfl⟩ | ⟨hq, rfl⟩)
            · exact Or.inl h
            · exact Or.inr (Or.inl (by simp [hp]))
            · exact Or.inr (Or.inr (Or.inl (by simp [hu])))
            · exact Or.inr (Or.inr (Or.inr (by simp [hq])))
        have hpre'_sub : pre' ⊆ openNbPlane M.X T' := by
          intro v hv; rw [Finset.mem_sdiff] at hv
          rcases Finset.mem_union.mp hv.1 with hv1 | hv2
          · have hvT : v ∈ openNbPlane M.X T := by
              rcases Finset.mem_union.mp hv1 with h1 | h2
              · exact hpre h1
              · exact (Finset.mem_inter.mp h2).1
            obtain ⟨hvX, _, x, hxT, hdxv⟩ := Finset.mem_filter.mp hvT
            exact Finset.mem_filter.mpr ⟨hvX, hv.2, x, hT_sub_T' hxT, hdxv⟩
          · cases hu : xu_5 <;> simp [Pu5, hu, unitNbs] at hv2
            obtain ⟨⟨hvX, hdxv⟩, _, _⟩ := hv2
            exact Finset.mem_filter.mpr ⟨hvX, hv.2, S.u5, (hmem_T' S.u5).mpr (Or.inr (Or.inr (Or.inl ⟨hu, rfl⟩))), hdxv⟩
        have hT'_sub : T' ⊆ S.nextFrontier.proc := by
          intro x hx
          change x ∈ insert S.pC (insert S.qC (insert S.u5 F.proc))
          rcases (hmem_T' x).mp hx with hxT | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hsub hxT)))
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        have hT'_ind : IsIndepPlane T' := by
          intro x hx y hy hxy hd1
          rcases (hmem_T' x).mp hx with hxT | ⟨hx1, rfl⟩ | ⟨hx2, rfl⟩ | ⟨hx3, rfl⟩ <;>
            rcases (hmem_T' y).mp hy with hyT | ⟨hy1, rfl⟩ | ⟨hy2, rfl⟩ | ⟨hy3, rfl⟩
          · exact hind hxT hyT hxy hd1
          · rcases S.hpC_only_pq x (hsub hxT) hd1 with rfl | rfl
            · have h1 := hxp.mp hxT; simp [hy1, h1] at hno_pc_pq
            · have h1 := hxq.mp hxT; simp [hy1, h1] at hno_pc_pq
          · obtain ⟨haL, rfl⟩ := S.hu5_only_proc x (hsub hxT) hd1
            have h1 := hxq.mp hxT; simp [hy2, haL, h1] at hno_u5_q
          · exact S.hqC_no_proc x (hsub hxT) hd1
          · rw [dist_comm] at hd1
            rcases S.hpC_only_pq y (hsub hyT) hd1 with rfl | rfl
            · have h1 := hxp.mp hyT; simp [hx1, h1] at hno_pc_pq
            · have h1 := hxq.mp hyT; simp [hx1, h1] at hno_pc_pq
          · exact hxy rfl
          · simp [hx1, hy2] at hno_pc_u5
          · simp [hy3, hx1] at hno_qc
          · rw [dist_comm] at hd1
            obtain ⟨haL, rfl⟩ := S.hu5_only_proc y (hsub hyT) hd1
            have h1 := hxq.mp hyT; simp [hx2, haL, h1] at hno_u5_q
          · simp [hy1, hx2] at hno_pc_u5
          · exact hxy rfl
          · have haR := S.hu5_qC hd1; simp [hy3, haR, hx2] at hno_qc
          · rw [dist_comm] at hd1; exact S.hqC_no_proc y (hsub hyT) hd1
          · simp [hx3, hy1] at hno_qc
          · rw [dist_comm] at hd1; have haR := S.hu5_qC hd1; simp [hx3, haR, hy2] at hno_qc
          · exact hxy rfl
        have hT'_ne : (k.ne || xp_c || xu_5 || xq_c) = true → T'.Nonempty := by
          intro h
          by_cases h1 : k.ne = true
          · obtain ⟨v, hv⟩ := hne h1; exact ⟨v, (hmem_T' v).mpr (Or.inl hv)⟩
          · by_cases h2 : xp_c = true
            · exact ⟨S.pC, (hmem_T' S.pC).mpr (Or.inr (Or.inl ⟨h2, rfl⟩))⟩
            · by_cases h3 : xu_5 = true
              · exact ⟨S.u5, (hmem_T' S.u5).mpr (Or.inr (Or.inr (Or.inl ⟨h3, rfl⟩)))⟩
              · have h4 : xq_c = true := by
                  cases h1' : k.ne <;> cases h2' : xp_c <;> cases h3' : xu_5 <;> cases h4' : xq_c <;> simp_all
                exact ⟨S.qC, (hmem_T' S.qC).mpr (Or.inr (Or.inr (Or.inr ⟨h4, rfl⟩)))⟩
        have hT'_xp : S.pC ∈ T' ↔ xp_c = true := by
          rw [hmem_T']; constructor
          · rintro (hT | ⟨h, _⟩ | ⟨_, hne'⟩ | ⟨_, hne'⟩)
            · exact absurd (hsub hT) S.hpC_fresh.1
            · exact h
            · exact absurd hne' S.hpC_fresh.2.2.1
            · exact absurd hne' S.hpC_fresh.2.2.2.1
          · intro h; exact Or.inr (Or.inl ⟨h, rfl⟩)
        have hT'_xq : S.qC ∈ T' ↔ xq_c = true := by
          rw [hmem_T']; constructor
          · rintro (hT | ⟨_, hne'⟩ | ⟨_, hne'⟩ | ⟨h, _⟩)
            · exact absurd (hsub hT) S.hqC_fresh.1
            · exact absurd hne'.symm S.hpC_fresh.2.2.2.1
            · exact absurd hne'.symm S.hu5_fresh.2.2.1
            · exact h
          · intro h; exact Or.inr (Or.inr (Or.inr ⟨h, rfl⟩))
        have hT'_cp : S.pC ∈ openNbPlane M.X T' → (k.xp || k.xq || xu_5 || xq_c) = true ∨ S.pC ∈ pre' := by
          intro hnb; left
          obtain ⟨_, _, x, hxT', hd1⟩ := Finset.mem_filter.mp hnb
          rcases (hmem_T' x).mp hxT' with hxT | ⟨_, rfl⟩ | ⟨hu, rfl⟩ | ⟨hq, rfl⟩
          · rcases S.hpC_only_pq x (hsub hxT) hd1 with rfl | rfl
            · have h1 := hxp.mp hxT; simp [h1]
            · have h1 := hxq.mp hxT; simp [h1]
          · simp at hd1
          · simp [hu]
          · simp [hq]
        have hT'_cq : S.qC ∈ openNbPlane M.X T' → (xp_c || (adj_R && xu_5)) = true ∨ S.qC ∈ pre' := by
          intro hnb; left
          obtain ⟨_, _, x, hxT', hd1⟩ := Finset.mem_filter.mp hnb
          rcases (hmem_T' x).mp hxT' with hxT | ⟨hp, rfl⟩ | ⟨hu, rfl⟩ | ⟨_, rfl⟩
          · exact absurd hd1 (S.hqC_no_proc x (hsub hxT))
          · simp [hp]
          · have haR := S.hu5_qC hd1; simp [haR, hu]
          · simp at hd1
        have hT'_cr : ∀ r, S.r1 = some r → r ∈ openNbPlane M.X T' → (has_rR && (xq_c || (r_adj && xu_5))) = true ∨ r ∈ pre' := by
          intro r hr hnb
          have hRR : has_rR = true := by rw [← S.hr1_eq, hr]; rfl
          obtain ⟨hrX, hr_not_T', x, hxT', hd1⟩ := Finset.mem_filter.mp hnb
          rcases (hmem_T' x).mp hxT' with hxT | ⟨_, rfl⟩ | ⟨hu, rfl⟩ | ⟨hq, rfl⟩
          · rcases (S.hr1_spec r hr).2.2.1 x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hsub hxT))) hd1 with rfl | ⟨_, hrCh⟩
            · exact absurd (hsub hxT) S.hqC_fresh.1
            · right
              have hrnbT : r ∈ openNbPlane M.X T := Finset.mem_filter.mpr ⟨hrX, fun h => hr_not_T' (hT_sub_T' h), x, hxT, hd1⟩
              have hrSfl : r ∈ Sfl := by unfold Sfl; simp [insOpt, hr]
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_inter.mpr ⟨hrnbT, Finset.mem_inter.mpr ⟨hrCh, Finset.mem_union_left _ hrSfl⟩⟩)), hr_not_T'⟩
          · rcases (S.hr1_spec r hr).2.2.1 S.pC (Finset.mem_insert_self _ _) hd1 with heq | ⟨hpP, _⟩
            · exact absurd heq S.hpC_fresh.2.2.2.1
            · exact absurd hpP S.hpC_fresh.1
          · left; have hra := (S.hr1_spec r hr).2.2.2 hd1; simp [hRR, hra, hu]
          · left; simp [hRR, hq]
        have hT'_paid : PrefixPrepay.Paid (insert S.u5 F.proc) P T' pre' := by
          intro x hxT' hxBase u huP hdxu
          have hu_not_T' : u ∉ T' := fun huT' => Finset.disjoint_left.mp S.hP_disj_proc huP (hT'_sub huT')
          have huCh : u ∈ F.charged := S.hP_contact x hxBase u huP hdxu
          refine Finset.mem_sdiff.mpr ⟨?_, hu_not_T'⟩
          rcases (hmem_T' x).mp hxT' with hxT | ⟨_, rfl⟩ | ⟨hu5, rfl⟩ | ⟨_, rfl⟩
          · have hunbT : u ∈ openNbPlane M.X T :=
              Finset.mem_filter.mpr ⟨S.hP_X huP, fun h => hu_not_T' (hT_sub_T' h), x, hxT, hdxu⟩
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_inter.mpr ⟨hunbT, Finset.mem_inter.mpr ⟨huCh, Finset.mem_union_right _ huP⟩⟩))
          · rcases Finset.mem_insert.mp hxBase with hp_eq | hp_mem
            · exact absurd hp_eq S.hpC_fresh.2.2.1
            · exact absurd hp_mem S.hpC_fresh.1
          · exact Finset.mem_union_right _ (by
              simp only [Pu5, hu5, ↓reduceIte, Finset.mem_inter, unitNbs, Finset.mem_filter]
              exact ⟨⟨S.hP_X huP, hdxu⟩, huCh, huP⟩)
          · rcases Finset.mem_insert.mp hxBase with hq_eq | hq_mem
            · exact absurd hq_eq.symm S.hu5_fresh.2.2.1
            · exact absurd hq_mem S.hqC_fresh.1
        have hdisj_TA : Disjoint T (Ap ∪ (Au ∪ Aq)) := by
          rw [Finset.disjoint_left]; intro x hxT hxA
          simp only [Ap, Au, Aq, Finset.mem_union] at hxA
          rcases hxA with h | h | h
          · cases hp : xp_c <;> simp [hp] at h; exact S.hpC_fresh.1 (h ▸ hsub hxT)
          · cases hu : xu_5 <;> simp [hu] at h; exact S.hu5_fresh.1 (h ▸ hsub hxT)
          · cases hq : xq_c <;> simp [hq] at h; exact S.hqC_fresh.1 (h ▸ hsub hxT)
        have hdisj_p : Disjoint Ap (Au ∪ Aq) := by
          rw [Finset.disjoint_left]; intro x h1 h2
          cases hp : xp_c <;> simp [Ap, hp] at h1
          simp only [Au, Aq, Finset.mem_union] at h2
          rcases h2 with h | h
          · cases hu : xu_5 <;> simp [hu] at h; exact S.hpC_fresh.2.2.1 (h1.symm.trans h)
          · cases hq : xq_c <;> simp [hq] at h; exact S.hpC_fresh.2.2.2.1 (h1.symm.trans h)
        have hdisj_uq : Disjoint Au Aq := by
          rw [Finset.disjoint_left]; intro x h1 h2
          cases hu : xu_5 <;> simp [Au, hu] at h1
          cases hq : xq_c <;> simp [Aq, hq] at h2
          exact S.hu5_fresh.2.2.1 (h1.symm.trans h2)
        have hT'_card : (T'.card : Int) = (T.card : Int) +
            ((if xp_c then (1 : Int) else 0) + (if xu_5 then 1 else 0)) + (if xq_c then 1 else 0) := by
          have c1 := Finset.card_union_of_disjoint hdisj_TA
          have c2 := Finset.card_union_of_disjoint hdisj_p
          have c3 := Finset.card_union_of_disjoint hdisj_uq
          have hAp : (Ap.card : Int) = if xp_c then 1 else 0 := by cases xp_c <;> simp [Ap]
          have hAu : (Au.card : Int) = if xu_5 then 1 else 0 := by cases xu_5 <;> simp [Au]
          have hAq : (Aq.card : Int) = if xq_c then 1 else 0 := by cases xq_c <;> simp [Aq]
          have hc : T'.card = T.card + Ap.card + Au.card + Aq.card := by dsimp only [T']; rw [c1, c2, c3]; omega
          have hci : (T'.card : Int) = (T.card : Int) + (Ap.card : Int) + (Au.card : Int) + (Aq.card : Int) := by exact_mod_cast hc
          linarith
        let C0 : Finset Plane := openNbPlane M.X T ∩ (F.charged ∪ pre)
        let Eu5 : Finset Plane := if xu_5 then unitNbs M.X S.u5 ∩ ch_sw else ∅
        let EqC : Finset Plane := if xq_c then unitNbs M.X S.qC ∩ ch_q else ∅
        let SpM : Finset Plane := if F.pM ∈ openNbPlane M.X T' ∧ F.pM ∉ pre' then {F.pM} else ∅
        let SqM : Finset Plane := if S.qM_val ∈ openNbPlane M.X T' ∧ S.qM_val ∉ pre' then {S.qM_val} else ∅
        let SsM : Finset Plane := F.sM.elim ∅ (fun u => if u ∈ openNbPlane M.X T' ∧ u ∉ pre' then {u} else ∅)
        let Su5 : Finset Plane := if S.u5 ∈ openNbPlane M.X T' ∧ S.u5 ∉ pre' then {S.u5} else ∅
        have hzero_le : ∀ b : Bool, (0 : Int) ≤ if b then 1 else 0 := fun b => by cases b <;> decide
        have hEu5_le : (Eu5.card : Int) ≤ if xu_5 then (ext_u5 : Int) else 0 := by
          cases hu : xu_5 <;> simp [Eu5, hu]; exact_mod_cast S.hu5_ext
        have hEqC_le : (EqC.card : Int) ≤ if xq_c then (qR1_ext : Int) else 0 := by
          cases hq : xq_c <;> simp [EqC, hq]; exact_mod_cast S.hqC_ext
        have hSpM_le : (SpM.card : Int) ≤ if !k.xp && (k.cp || xp_c) then 1 else 0 := by
          by_cases hnb : F.pM ∈ openNbPlane M.X T' ∧ F.pM ∉ pre'
          · have hEq : SpM = {F.pM} := by simp [SpM, hnb]
            rw [hEq, Finset.card_singleton, Nat.cast_one]
            obtain ⟨hpX, hp_not_T', x, hxT', hdxp⟩ := Finset.mem_filter.mp hnb.1
            have hp_not_pre : F.pM ∉ pre := fun h => hnb.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _ h), hp_not_T'⟩)
            have hxp_f : k.xp = false := by
              cases h : k.xp with | false => rfl | true => exact absurd (hT_sub_T' (hxp.mpr h)) hp_not_T'
            rcases (hmem_T' x).mp hxT' with hxT | ⟨hp, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
            · have hnbT : F.pM ∈ openNbPlane M.X T := Finset.mem_filter.mpr ⟨hpX, fun h => hp_not_T' (hT_sub_T' h), x, hxT, hdxp⟩
              have h1 : k.cp = true := (hcp hnbT).resolve_right hp_not_pre
              simp [hxp_f, h1]
            · simp [hxp_f, hp]
            · rw [dist_comm] at hdxp
              have hne' := (S.hu5_only_proc F.pM F.hpM_mem hdxp).2
              exact absurd hne'.symm (F.hqM_spec S.qM_val S.hqM_eq).2.2.1
            · rw [dist_comm] at hdxp; exact absurd hdxp (S.hqC_no_proc F.pM F.hpM_mem)
          · have hEq : SpM = ∅ := by simp [SpM, hnb]
            rw [hEq, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
        have hSqM_le : (SqM.card : Int) ≤ if !k.xq && (k.cq || xp_c || (adj_L && xu_5)) then 1 else 0 := by
          by_cases hnb : S.qM_val ∈ openNbPlane M.X T' ∧ S.qM_val ∉ pre'
          · have hEq : SqM = {S.qM_val} := by simp [SqM, hnb]
            rw [hEq, Finset.card_singleton, Nat.cast_one]
            obtain ⟨hqX, hq_not_T', x, hxT', hdxq⟩ := Finset.mem_filter.mp hnb.1
            have hq_not_pre : S.qM_val ∉ pre := fun h => hnb.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _ h), hq_not_T'⟩)
            have hxq_f : k.xq = false := by
              cases h : k.xq with | false => rfl | true => exact absurd (hT_sub_T' (hxq.mpr h)) hq_not_T'
            rcases (hmem_T' x).mp hxT' with hxT | ⟨hp, rfl⟩ | ⟨hu, rfl⟩ | ⟨_, rfl⟩
            · have hnbT : S.qM_val ∈ openNbPlane M.X T := Finset.mem_filter.mpr ⟨hqX, fun h => hq_not_T' (hT_sub_T' h), x, hxT, hdxq⟩
              have h1 : k.cq = true := (hcq hnbT).resolve_right hq_not_pre
              simp [hxq_f, h1]
            · simp [hxq_f, hp]
            · rw [dist_comm] at hdxq
              have haL := (S.hu5_only_proc S.qM_val (F.hqM_spec S.qM_val S.hqM_eq).2.2.2 hdxq).1
              simp [hxq_f, haL, hu]
            · rw [dist_comm] at hdxq; exact absurd hdxq (S.hqC_no_proc S.qM_val (F.hqM_spec S.qM_val S.hqM_eq).2.2.2)
          · have hEq : SqM = ∅ := by simp [SqM, hnb]
            rw [hEq, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
        have hSsM_le : (SsM.card : Int) ≤ if has_sL && (k.cs || (s_adj && xu_5)) then 1 else 0 := by
          cases hs : F.sM with
          | none => simp only [SsM, hs, Option.elim_none, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
          | some u =>
            have hsL : has_sL = true := by rw [← S.hsL_eq, hs]; rfl
            by_cases hnb : u ∈ openNbPlane M.X T' ∧ u ∉ pre'
            · have hEq : SsM = {u} := by simp [SsM, hs, hnb]
              rw [hEq, Finset.card_singleton, Nat.cast_one]
              obtain ⟨huX, hu_not_T', x, hxT', hdxu⟩ := Finset.mem_filter.mp hnb.1
              have hu_not_pre : u ∉ pre := fun h => hnb.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _ h), hu_not_T'⟩)
              rcases (hmem_T' x).mp hxT' with hxT | ⟨_, rfl⟩ | ⟨hu5, rfl⟩ | ⟨_, rfl⟩
              · have hnbT : u ∈ openNbPlane M.X T := Finset.mem_filter.mpr ⟨huX, fun h => hu_not_T' (hT_sub_T' h), x, hxT, hdxu⟩
                have h1 : k.cs = true := (hcs u hs hnbT).resolve_right hu_not_pre
                simp [hsL, h1]
              · exact absurd hdxu (S.hpC_no_sM u hs)
              · have hsa := S.hu5_sM u hs hdxu; simp [hsL, hsa, hu5]
              · exact absurd hdxu (S.hqC_no_sM u hs)
            · have hEq : SsM = ∅ := by simp [SsM, hs, hnb]
              rw [hEq, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
        have hSu5_le : (Su5.card : Int) ≤ if !xu_5 && ((xp_c || (adj_L && k.xq)) || (adj_R && xq_c)) then 1 else 0 := by
          by_cases hnb : S.u5 ∈ openNbPlane M.X T' ∧ S.u5 ∉ pre'
          · have hEq : Su5 = {S.u5} := by simp [Su5, hnb]
            rw [hEq, Finset.card_singleton, Nat.cast_one]
            obtain ⟨_, hu_not_T', x, hxT', hdxu⟩ := Finset.mem_filter.mp hnb.1
            have hu5_f : xu_5 = false := by
              cases h : xu_5 with
              | false => rfl
              | true => exact absurd ((hmem_T' S.u5).mpr (Or.inr (Or.inr (Or.inl ⟨h, rfl⟩)))) hu_not_T'
            rcases (hmem_T' x).mp hxT' with hxT | ⟨hp, rfl⟩ | ⟨hu5, rfl⟩ | ⟨hq, rfl⟩
            · obtain ⟨haL, rfl⟩ := S.hu5_only_proc x (hsub hxT) hdxu
              have h1 := hxq.mp hxT; simp [hu5_f, haL, h1]
            · simp [hu5_f, hp]
            · simp [hu5_f] at hu5
            · rw [dist_comm] at hdxu; have haR := S.hu5_qC hdxu; simp [hu5_f, haR, hq]
          · have hEq : Su5 = ∅ := by simp [Su5, hnb]
            rw [hEq, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
        have hpre_sw_in : ∀ v ∈ pre_sw, v ∈ C0 ∪ Eu5 := by
          intro v hv
          rcases Finset.mem_union.mp hv with hv1 | hv2
          · rcases Finset.mem_union.mp hv1 with hvP | hvS
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hpre hvP, Finset.mem_union_right _ hvP⟩)
            · obtain ⟨hvNbT, hvCS⟩ := Finset.mem_inter.mp hvS
              exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvNbT, Finset.mem_union_left _ (Finset.mem_inter.mp hvCS).1⟩)
          · refine Finset.mem_union_right _ ?_
            cases hu : xu_5 <;> simp [Pu5, hu] at hv2
            obtain ⟨hvNb, hvCh, hvP⟩ := hv2
            have hvNotSfl : v ∉ Sfl := by
              intro hS
              rcases mem_insOpt_se.mp hS with hr | h0
              · exact S.hP_not_r1 v hr hvP
              · exact Finset.notMem_empty _ h0
            simp only [Eu5, hu, ↓reduceIte, Finset.mem_inter, ch_sw, Finset.mem_sdiff]
            exact ⟨hvNb, hvCh, hvNotSfl⟩
        have hsub_all : openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre') ⊆
            C0 ∪ (Eu5 ∪ (EqC ∪ (SpM ∪ (SqM ∪ (SsM ∪ Su5))))) := by
          intro v hv
          rw [Finset.mem_inter, Finset.mem_union] at hv
          obtain ⟨hvNb, hvCh | hvPre'⟩ := hv
          · by_cases hvp : v ∈ pre'
            · rcases Finset.mem_union.mp (hpre_sw_in v (Finset.mem_sdiff.mp hvp).1) with hC | hE
              · exact Finset.mem_union_left _ hC
              · exact Finset.mem_union_right _ (Finset.mem_union_left _ hE)
            · obtain ⟨hvChP, hvNotSfl⟩ := Finset.mem_sdiff.mp hvCh
              obtain ⟨hvCh1, hvNotP⟩ := Finset.mem_sdiff.mp hvChP
              rcases Finset.mem_insert.mp hvCh1 with rfl | hv1
              · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
                  (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (by simp [Su5, hvNb, hvp]))))))
              · rcases Finset.mem_insert.mp hv1 with rfl | hv2
                · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
                    (Finset.mem_union_left _ (by simp [SpM, hvNb, hvp]))))
                · rcases Finset.mem_insert.mp hv2 with rfl | hv3
                  · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
                      (Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [SqM, hvNb, hvp])))))
                  · rcases mem_insOpt_se.mp hv3 with hs | hvOld
                    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
                        (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [SsM, hs, hvNb, hvp]))))))
                    · obtain ⟨hvX, hv_not_T', x, hxT', hdxv⟩ := Finset.mem_filter.mp hvNb
                      rcases (hmem_T' x).mp hxT' with hxT | ⟨_, rfl⟩ | ⟨hu5, rfl⟩ | ⟨hq, rfl⟩
                      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
                          ⟨Finset.mem_filter.mpr ⟨hvX, fun h => hv_not_T' (hT_sub_T' h), x, hxT, hdxv⟩, Finset.mem_union_left _ hvOld⟩)
                      · have hm : v ∈ unitNbs M.X S.pC ∩ ch_sw := Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hvX, hdxv⟩, Finset.mem_sdiff.mpr ⟨hvOld, hvNotSfl⟩⟩
                        rw [S.hpC_ext] at hm; cases hm
                      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (by
                          simp only [Eu5, hu5, ↓reduceIte, Finset.mem_inter, unitNbs, Finset.mem_filter]
                          exact ⟨⟨hvX, hdxv⟩, Finset.mem_sdiff.mpr ⟨hvOld, hvNotSfl⟩⟩))
                      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (by
                          simp only [EqC, hq, ↓reduceIte, Finset.mem_inter, unitNbs, Finset.mem_filter, ch_q]
                          exact ⟨⟨hvX, hdxv⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hvOld, hvNotP⟩, hvNotSfl⟩⟩)))
          · rcases Finset.mem_union.mp (hpre_sw_in v (Finset.mem_sdiff.mp hvPre').1) with hC | hE
            · exact Finset.mem_union_left _ hC
            · exact Finset.mem_union_right _ (Finset.mem_union_left _ hE)
        have hcard_all : ((openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre')).card : Int) ≤
            (C0.card : Int) + (if xu_5 then (ext_u5 : Int) else 0) + (if xq_c then (qR1_ext : Int) else 0) +
            (if !k.xp && (k.cp || xp_c) then 1 else 0) +
            (if !k.xq && (k.cq || xp_c || (adj_L && xu_5)) then 1 else 0) +
            (if has_sL && (k.cs || (s_adj && xu_5)) then 1 else 0) +
            (if !xu_5 && ((xp_c || (adj_L && k.xq)) || (adj_R && xq_c)) then 1 else 0) := by
          have c0 := Finset.card_le_card hsub_all
          have c1 := Finset.card_union_le C0 (Eu5 ∪ (EqC ∪ (SpM ∪ (SqM ∪ (SsM ∪ Su5)))))
          have c2 := Finset.card_union_le Eu5 (EqC ∪ (SpM ∪ (SqM ∪ (SsM ∪ Su5))))
          have c3 := Finset.card_union_le EqC (SpM ∪ (SqM ∪ (SsM ∪ Su5)))
          have c4 := Finset.card_union_le SpM (SqM ∪ (SsM ∪ Su5))
          have c5 := Finset.card_union_le SqM (SsM ∪ Su5)
          have c6 := Finset.card_union_le SsM Su5
          have hci : ((openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre')).card : Int) ≤
              (C0.card : Int) + (Eu5.card : Int) + (EqC.card : Int) +
              (SpM.card : Int) + (SqM.card : Int) + (SsM.card : Int) + (Su5.card : Int) := by
            exact_mod_cast (by omega : (openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre')).card ≤
              C0.card + Eu5.card + EqC.card + SpM.card + SqM.card + SsM.card + Su5.card)
          linarith
        refine ⟨T', pre', hT'_sub, hpre'_sub, hT'_ind, hT'_ne,
          by cases k.ne <;> cases xp_c <;> cases xu_5 <;> cases xq_c <;> simp,
          hT'_xp, hT'_xq, fun _ h => (by cases h),
          hT'_cp, hT'_cq, fun _ h => (by cases h), fun _ h => (by cases h), hT'_cr, fun _ h => (by cases h),
          hT'_paid, ?_⟩
        simp only [Open6Frontier.penScorePre, RunFrontier.penScorePre] at hsc ⊢
        have hWN : W_N ≤ 0 := by decide
        have hm := mul_le_mul_of_nonpos_left hcard_all hWN
        have h1 : (if xq_c then W_S + (qR1_ext : Int) * W_N else 0) =
            W_S * (if xq_c then (1 : Int) else 0) + W_N * (if xq_c then (qR1_ext : Int) else 0) := by
          cases xq_c <;> simp [mul_comm]
        rw [h1,
            bool_if_mul_se (!k.xp && (k.cp || xp_c)) W_N,
            bool_if_mul_se (!k.xq && (k.cq || xp_c || (adj_L && xu_5))) W_N,
            bool_if_mul_se (has_sL && (k.cs || (s_adj && xu_5))) W_N,
            bool_if_mul_se (!xu_5 && ((xp_c || (adj_L && k.xq)) || (adj_R && xq_c))) W_N]
        linarith
  have houter : ∀ (xs : DP6) (acc : DP10), SoundDP6 F xs →
      PrefixPrepay.SoundDP10Pre S.nextFrontier (insert S.u5 F.proc) P acc →
      PrefixPrepay.SoundDP10Pre S.nextFrontier (insert S.u5 F.proc) P (xs.foldl (fun acc kv =>
        mid5Choices.foldl (fun a ch =>
          match bridgeMid5Entry has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext kv.1 kv.2 ch with
          | none => a
          | some (k10, sc) => DP10.insertMax k10 sc a) acc) acc) := by
    intro xs
    induction xs with
    | nil => intro acc _ hacc; exact hacc
    | cons kv tl ih =>
      intro acc hxs hacc
      simp only [List.foldl_cons]
      exact ih _ (fun p hp => hxs p (List.mem_cons_of_mem _ hp))
        (hinner kv mid5Choices acc (fun hgt => hxs kv (List.mem_cons_self ..) hgt) hacc)
  exact houter d [] hd (PrefixPrepay.SoundDP10Pre.nil _)

/-- Pool lift of `soundDP10Pre_bridgeMid5ToRun`. -/
theorem soundPool10Pre_bridgeMid5ToRun {M : MinimalCounterexample19_72} {F : Open6Frontier M false}
    {P : Finset Plane} {has_sL has_rR adj_L adj_R s_adj r_adj : Bool} {ext_u5 qR1_ext : Nat}
    {pool : List DP6}
    (S : PrepayMid5Step F P has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext)
    (hP : SoundPool6 F pool) :
    PrefixPrepay.SoundPool10Pre S.nextFrontier (insert S.u5 F.proc) P
      (poolBridgeMid5ToRun has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext pool) :=
  soundPool_paretoMap (leB := DP10.leBool)
    (f := DPCorner.bridgeMid5ToRun has_sL has_rR adj_L adj_R s_adj r_adj ext_u5 qR1_ext)
    (fun _ _ hle hs => PrefixPrepay.SoundDP10Pre.mono_leBool hle hs)
    (fun _ hd => soundDP10Pre_bridgeMid5ToRun S hd) hP

/-- Prepay-aware Phase-B (`R4 ≥ 1`) step from `MidNtFrontier` across `(pB, wB, qB)` into a
`RunFrontier` with pending set `P` erased from `charged` and prepaid from `insert wB F.proc`. -/
structure PrepayMidNtToRunStep {M : MinimalCounterexample19_72} (F : MidNtFrontier M)
    (P : Finset Plane) (has_rR aw aqR ra : Bool) (ext_wb qR1_ext : Nat) where
  pB : Plane
  wB : Plane
  qB : Plane
  r1 : Option Plane
  hpB_X : pB ∈ M.X
  hwB_X : wB ∈ M.X
  hqB_X : qB ∈ M.X
  hr1_eq : r1.isSome = has_rR
  hpB_fresh : pB ∉ F.proc ∧ pB ∉ F.charged ∧ pB ≠ wB ∧ pB ≠ qB
  hwB_fresh : wB ∉ F.proc ∧ wB ∉ F.charged ∧ wB ≠ qB
  hqB_fresh : qB ∉ F.proc ∧ qB ∉ F.charged
  hpB_only_pA : ∀ x ∈ F.proc, dist x pB = 1 → x = F.pA
  hpB_ext : unitNbs M.X pB ∩ (F.charged \ insOpt r1 ∅) = ∅
  hwB_only_wA : ∀ x ∈ F.proc, dist x wB = 1 → aw = true ∧ x = F.wA
  hwB_ext : (unitNbs M.X wB ∩ (F.charged \ insOpt r1 ∅)).card ≤ ext_wb
  hqB_no_proc : ∀ x ∈ F.proc, dist x qB ≠ 1
  hqB_ext : (unitNbs M.X qB ∩ ((F.charged \ P) \ insOpt r1 ∅)).card ≤ qR1_ext
  hwB_qB : dist wB qB = 1 → aqR = true
  hr1_spec : ∀ r, r1 = some r →
    r ∈ M.X ∧ r ∉ insert pB (insert qB (insert wB F.proc)) ∧
    (∀ x ∈ insert pB (insert qB F.proc), dist x r = 1 → x = qB ∨ (x ∈ F.proc ∧ r ∈ F.charged)) ∧
    (dist wB r = 1 → ra = true)
  hP_X : P ⊆ M.X
  hP_disj_proc : Disjoint P (insert pB (insert qB (insert wB F.proc)))
  hP_not_r1 : ∀ r, r1 = some r → r ∉ P
  hP_contact : ∀ x ∈ insert wB F.proc, ∀ u ∈ P, dist x u = 1 → u ∈ F.charged

/-- Target `RunFrontier` after crossing a prepay-aware `mnti` Phase-B corner with `P` erased. -/
noncomputable def PrepayMidNtToRunStep.nextFrontier {M : MinimalCounterexample19_72}
    {F : MidNtFrontier M} {P : Finset Plane}
    {has_rR aw aqR ra : Bool} {ext_wb qR1_ext : Nat}
    (S : PrepayMidNtToRunStep F P has_rR aw aqR ra ext_wb qR1_ext) : RunFrontier M :=
  { proc := insert S.pB (insert S.qB (insert S.wB F.proc))
    hproc_sub := Finset.insert_subset S.hpB_X (Finset.insert_subset S.hqB_X (Finset.insert_subset S.hwB_X F.hproc_sub))
    charged := (insert S.wB (insert F.pA (insert F.wA F.charged)) \ P) \ insOpt S.r1 ∅
    hcharged_sub := Finset.sdiff_subset.trans (Finset.sdiff_subset.trans (Finset.insert_subset S.hwB_X
      (Finset.insert_subset (F.hproc_sub F.hpA_mem) (Finset.insert_subset (F.hproc_sub F.hwA_mem) F.hcharged_sub))))
    pPrev := S.pB
    qPrev := S.qB
    hp_mem := Finset.mem_insert_self _ _
    hq_mem := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    hp_not_ch := by
      intro hmem
      have h1 := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hmem).1).1
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert] at h1
      rcases h1 with h | h | h | h
      · exact S.hpB_fresh.2.2.1 h
      · exact S.hpB_fresh.1 (h ▸ F.hpA_mem)
      · exact S.hpB_fresh.1 (h ▸ F.hwA_mem)
      · exact S.hpB_fresh.2.1 h
    hq_not_ch := by
      intro hmem
      have h1 := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hmem).1).1
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert] at h1
      rcases h1 with h | h | h | h
      · exact S.hwB_fresh.2.2.symm h
      · exact S.hqB_fresh.1 (h ▸ F.hpA_mem)
      · exact S.hqB_fresh.1 (h ▸ F.hwA_mem)
      · exact S.hqB_fresh.2 h
    hpq_ne := S.hpB_fresh.2.2.2
    tPrev := none
    ht_mem := fun _ h => by cases h
    sPrev := none
    rCur := S.r1
    rNext := none
    hs_sub := fun _ h => by cases h
    hr_sub := fun r hr => ⟨(S.hr1_spec r hr).1, (S.hr1_spec r hr).2.1,
      fun h => (Finset.mem_sdiff.mp h).2 (by simp [insOpt, hr])⟩
    hrn_sub := fun _ h => by cases h }

/-- Prepay-aware geometric soundness of `DPCorner.bridgeMidNtToRun`. -/
theorem soundDP10Pre_bridgeMidNtToRun {M : MinimalCounterexample19_72} {F : MidNtFrontier M}
    {P : Finset Plane} {has_rR aw aqR ra : Bool} {ext_wb qR1_ext : Nat} {d : DPMidNt}
    (S : PrepayMidNtToRunStep F P has_rR aw aqR ra ext_wb qR1_ext)
    (hd : SoundDPMidNt F d) :
    PrefixPrepay.SoundDP10Pre S.nextFrontier (insert S.wB F.proc) P
      (DPCorner.bridgeMidNtToRun has_rR aw aqR ra ext_wb qR1_ext d) := by
  classical
  have hinner : ∀ (kv : MidNtState × Int) (chs : List (Bool × Bool × Bool)) (acc : DP10),
      (NEG < kv.2 → F.Realizes kv.1 kv.2) →
      PrefixPrepay.SoundDP10Pre S.nextFrontier (insert S.wB F.proc) P acc →
      PrefixPrepay.SoundDP10Pre S.nextFrontier (insert S.wB F.proc) P (chs.foldl (fun a ch =>
        match bridgeMidNtToRunEntry has_rR aw aqR ra ext_wb qR1_ext kv.1 kv.2 ch with
        | none => a
        | some (k10, sc) => DP10.insertMax k10 sc a) acc) := by
    intro kv chs
    induction chs with
    | nil => intro acc _ hacc; exact hacc
    | cons ch tl ih =>
      intro acc hkv hacc
      simp only [List.foldl_cons]
      apply ih _ hkv
      rcases kv with ⟨k, sc0⟩
      dsimp only at hkv
      rcases ch with ⟨xp_b, xw_b, xq_b⟩
      cases hstep : bridgeMidNtToRunEntry has_rR aw aqR ra ext_wb qR1_ext k sc0 (xp_b, xw_b, xq_b) with
      | none => exact hacc
      | some p =>
        rcases p with ⟨k10, sc⟩
        apply PrefixPrepay.SoundDP10Pre.insertMax hacc
        intro _
        dsimp only [bridgeMidNtToRunEntry] at hstep
        have hguard :
            ((((sc0 ≤ NEG || (xp_b && k.xpA)) || (xw_b && aw && k.xwA)) ||
              (xp_b && xw_b)) || (xq_b && (xp_b || (aqR && xw_b)))) = false := by
          by_contra hg; have ht := Bool.eq_true_of_not_eq_false hg; simp [ht] at hstep
        simp only [hguard, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨hk_eq, hsc_eq⟩
        subst hk_eq; subst hsc_eq
        rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff,
            decide_eq_false_iff_not] at hguard
        obtain ⟨⟨⟨⟨hv_not_le, hno_pb_pa⟩, hno_wb_wa⟩, hno_pb_wb⟩, hno_qb⟩ := hguard
        obtain ⟨T, pre, hsub, hpre, hind, hne, _, hxpA, hxwA, hcpA, hcwA, hsc⟩ := hkv (lt_of_not_ge hv_not_le)
        let Ap : Finset Plane := if xp_b then {S.pB} else ∅
        let Aw : Finset Plane := if xw_b then {S.wB} else ∅
        let Aq : Finset Plane := if xq_b then {S.qB} else ∅
        let T' : Finset Plane := T ∪ (Ap ∪ (Aw ∪ Aq))
        let Sfl : Finset Plane := insOpt S.r1 ∅
        let ch_sw : Finset Plane := F.charged \ Sfl
        let ch_q : Finset Plane := (F.charged \ P) \ Sfl
        let PwB : Finset Plane := if xw_b then unitNbs M.X S.wB ∩ (F.charged ∩ P) else ∅
        let pre_sw : Finset Plane := (pre ∪ (openNbPlane M.X T ∩ (F.charged ∩ (Sfl ∪ P)))) ∪ PwB
        let pre' : Finset Plane := pre_sw \ T'
        have hT_sub_T' : T ⊆ T' := Finset.subset_union_left
        have hmem_T' : ∀ x, x ∈ T' ↔
            x ∈ T ∨ (xp_b = true ∧ x = S.pB) ∨ (xw_b = true ∧ x = S.wB) ∨ (xq_b = true ∧ x = S.qB) := by
          intro x; simp only [T', Ap, Aw, Aq, Finset.mem_union]
          constructor
          · rintro (h | h | h | h)
            · exact Or.inl h
            · cases hp : xp_b <;> simp [hp] at h; exact Or.inr (Or.inl ⟨rfl, h⟩)
            · cases hw : xw_b <;> simp [hw] at h; exact Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))
            · cases hq : xq_b <;> simp [hq] at h; exact Or.inr (Or.inr (Or.inr ⟨rfl, h⟩))
          · rintro (h | ⟨hp, rfl⟩ | ⟨hw, rfl⟩ | ⟨hq, rfl⟩)
            · exact Or.inl h
            · exact Or.inr (Or.inl (by simp [hp]))
            · exact Or.inr (Or.inr (Or.inl (by simp [hw])))
            · exact Or.inr (Or.inr (Or.inr (by simp [hq])))
        have hpre'_sub : pre' ⊆ openNbPlane M.X T' := by
          intro v hv; rw [Finset.mem_sdiff] at hv
          rcases Finset.mem_union.mp hv.1 with hv1 | hv2
          · have hvT : v ∈ openNbPlane M.X T := by
              rcases Finset.mem_union.mp hv1 with h1 | h2
              · exact hpre h1
              · exact (Finset.mem_inter.mp h2).1
            obtain ⟨hvX, _, x, hxT, hdxv⟩ := Finset.mem_filter.mp hvT
            exact Finset.mem_filter.mpr ⟨hvX, hv.2, x, hT_sub_T' hxT, hdxv⟩
          · cases hw : xw_b <;> simp [PwB, hw, unitNbs] at hv2
            obtain ⟨⟨hvX, hdxv⟩, _, _⟩ := hv2
            exact Finset.mem_filter.mpr ⟨hvX, hv.2, S.wB, (hmem_T' S.wB).mpr (Or.inr (Or.inr (Or.inl ⟨hw, rfl⟩))), hdxv⟩
        have hT'_sub : T' ⊆ S.nextFrontier.proc := by
          intro x hx
          change x ∈ insert S.pB (insert S.qB (insert S.wB F.proc))
          rcases (hmem_T' x).mp hx with hxT | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hsub hxT)))
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        have hT'_ind : IsIndepPlane T' := by
          intro x hx y hy hxy hd1
          rcases (hmem_T' x).mp hx with hxT | ⟨hx1, rfl⟩ | ⟨hx2, rfl⟩ | ⟨hx3, rfl⟩ <;>
            rcases (hmem_T' y).mp hy with hyT | ⟨hy1, rfl⟩ | ⟨hy2, rfl⟩ | ⟨hy3, rfl⟩
          · exact hind hxT hyT hxy hd1
          · have h1 := hxpA.mp ((S.hpB_only_pA x (hsub hxT) hd1) ▸ hxT); simp [hy1, h1] at hno_pb_pa
          · obtain ⟨haw, rfl⟩ := S.hwB_only_wA x (hsub hxT) hd1
            have h1 := hxwA.mp hxT; simp [hy2, haw, h1] at hno_wb_wa
          · exact S.hqB_no_proc x (hsub hxT) hd1
          · rw [dist_comm] at hd1
            have h1 := hxpA.mp ((S.hpB_only_pA y (hsub hyT) hd1) ▸ hyT); simp [hx1, h1] at hno_pb_pa
          · exact hxy rfl
          · simp [hx1, hy2] at hno_pb_wb
          · simp [hy3, hx1] at hno_qb
          · rw [dist_comm] at hd1
            obtain ⟨haw, rfl⟩ := S.hwB_only_wA y (hsub hyT) hd1
            have h1 := hxwA.mp hyT; simp [hx2, haw, h1] at hno_wb_wa
          · simp [hy1, hx2] at hno_pb_wb
          · exact hxy rfl
          · have haR := S.hwB_qB hd1; simp [hy3, haR, hx2] at hno_qb
          · rw [dist_comm] at hd1; exact S.hqB_no_proc y (hsub hyT) hd1
          · simp [hx3, hy1] at hno_qb
          · rw [dist_comm] at hd1; have haR := S.hwB_qB hd1; simp [hx3, haR, hy2] at hno_qb
          · exact hxy rfl
        have hT'_ne : (k.ne || xp_b || xw_b || xq_b) = true → T'.Nonempty := by
          intro h
          by_cases h1 : k.ne = true
          · obtain ⟨v, hv⟩ := hne h1; exact ⟨v, (hmem_T' v).mpr (Or.inl hv)⟩
          · by_cases h2 : xp_b = true
            · exact ⟨S.pB, (hmem_T' S.pB).mpr (Or.inr (Or.inl ⟨h2, rfl⟩))⟩
            · by_cases h3 : xw_b = true
              · exact ⟨S.wB, (hmem_T' S.wB).mpr (Or.inr (Or.inr (Or.inl ⟨h3, rfl⟩)))⟩
              · have h4 : xq_b = true := by
                  cases h1' : k.ne <;> cases h2' : xp_b <;> cases h3' : xw_b <;> cases h4' : xq_b <;> simp_all
                exact ⟨S.qB, (hmem_T' S.qB).mpr (Or.inr (Or.inr (Or.inr ⟨h4, rfl⟩)))⟩
        have hT'_xp : S.pB ∈ T' ↔ xp_b = true := by
          rw [hmem_T']; constructor
          · rintro (hT | ⟨h, _⟩ | ⟨_, hne'⟩ | ⟨_, hne'⟩)
            · exact absurd (hsub hT) S.hpB_fresh.1
            · exact h
            · exact absurd hne' S.hpB_fresh.2.2.1
            · exact absurd hne' S.hpB_fresh.2.2.2
          · intro h; exact Or.inr (Or.inl ⟨h, rfl⟩)
        have hT'_xq : S.qB ∈ T' ↔ xq_b = true := by
          rw [hmem_T']; constructor
          · rintro (hT | ⟨_, hne'⟩ | ⟨_, hne'⟩ | ⟨h, _⟩)
            · exact absurd (hsub hT) S.hqB_fresh.1
            · exact absurd hne'.symm S.hpB_fresh.2.2.2
            · exact absurd hne'.symm S.hwB_fresh.2.2
            · exact h
          · intro h; exact Or.inr (Or.inr (Or.inr ⟨h, rfl⟩))
        have hT'_cp : S.pB ∈ openNbPlane M.X T' → (k.xpA || xw_b || xq_b) = true ∨ S.pB ∈ pre' := by
          intro hnb; left
          obtain ⟨_, _, x, hxT', hd1⟩ := Finset.mem_filter.mp hnb
          rcases (hmem_T' x).mp hxT' with hxT | ⟨_, rfl⟩ | ⟨hw, rfl⟩ | ⟨hq, rfl⟩
          · have h1 := hxpA.mp ((S.hpB_only_pA x (hsub hxT) hd1) ▸ hxT); simp [h1]
          · simp at hd1
          · simp [hw]
          · simp [hq]
        have hT'_cq : S.qB ∈ openNbPlane M.X T' → (xp_b || (aqR && xw_b)) = true ∨ S.qB ∈ pre' := by
          intro hnb; left
          obtain ⟨_, _, x, hxT', hd1⟩ := Finset.mem_filter.mp hnb
          rcases (hmem_T' x).mp hxT' with hxT | ⟨hp, rfl⟩ | ⟨hw, rfl⟩ | ⟨_, rfl⟩
          · exact absurd hd1 (S.hqB_no_proc x (hsub hxT))
          · simp [hp]
          · have haR := S.hwB_qB hd1; simp [haR, hw]
          · simp at hd1
        have hT'_cr : ∀ r, S.r1 = some r → r ∈ openNbPlane M.X T' → (has_rR && (xq_b || (ra && xw_b))) = true ∨ r ∈ pre' := by
          intro r hr hnb
          have hRR : has_rR = true := by rw [← S.hr1_eq, hr]; rfl
          obtain ⟨hrX, hr_not_T', x, hxT', hd1⟩ := Finset.mem_filter.mp hnb
          rcases (hmem_T' x).mp hxT' with hxT | ⟨_, rfl⟩ | ⟨hw, rfl⟩ | ⟨hq, rfl⟩
          · rcases (S.hr1_spec r hr).2.2.1 x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hsub hxT))) hd1 with rfl | ⟨_, hrCh⟩
            · exact absurd (hsub hxT) S.hqB_fresh.1
            · right
              have hrnbT : r ∈ openNbPlane M.X T := Finset.mem_filter.mpr ⟨hrX, fun h => hr_not_T' (hT_sub_T' h), x, hxT, hd1⟩
              have hrSfl : r ∈ Sfl := by unfold Sfl; simp [insOpt, hr]
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_inter.mpr ⟨hrnbT, Finset.mem_inter.mpr ⟨hrCh, Finset.mem_union_left _ hrSfl⟩⟩)), hr_not_T'⟩
          · rcases (S.hr1_spec r hr).2.2.1 S.pB (Finset.mem_insert_self _ _) hd1 with heq | ⟨hpP, _⟩
            · exact absurd heq S.hpB_fresh.2.2.2
            · exact absurd hpP S.hpB_fresh.1
          · left; have hra := (S.hr1_spec r hr).2.2.2 hd1; simp [hRR, hra, hw]
          · left; simp [hRR, hq]
        have hT'_paid : PrefixPrepay.Paid (insert S.wB F.proc) P T' pre' := by
          intro x hxT' hxBase u huP hdxu
          have hu_not_T' : u ∉ T' := fun huT' => Finset.disjoint_left.mp S.hP_disj_proc huP (hT'_sub huT')
          have huCh : u ∈ F.charged := S.hP_contact x hxBase u huP hdxu
          refine Finset.mem_sdiff.mpr ⟨?_, hu_not_T'⟩
          rcases (hmem_T' x).mp hxT' with hxT | ⟨_, rfl⟩ | ⟨hw, rfl⟩ | ⟨_, rfl⟩
          · have hunbT : u ∈ openNbPlane M.X T :=
              Finset.mem_filter.mpr ⟨S.hP_X huP, fun h => hu_not_T' (hT_sub_T' h), x, hxT, hdxu⟩
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_inter.mpr ⟨hunbT, Finset.mem_inter.mpr ⟨huCh, Finset.mem_union_right _ huP⟩⟩))
          · rcases Finset.mem_insert.mp hxBase with hp_eq | hp_mem
            · exact absurd hp_eq S.hpB_fresh.2.2.1
            · exact absurd hp_mem S.hpB_fresh.1
          · exact Finset.mem_union_right _ (by
              simp only [PwB, hw, ↓reduceIte, Finset.mem_inter, unitNbs, Finset.mem_filter]
              exact ⟨⟨S.hP_X huP, hdxu⟩, huCh, huP⟩)
          · rcases Finset.mem_insert.mp hxBase with hq_eq | hq_mem
            · exact absurd hq_eq.symm S.hwB_fresh.2.2
            · exact absurd hq_mem S.hqB_fresh.1
        have hdisj_TA : Disjoint T (Ap ∪ (Aw ∪ Aq)) := by
          rw [Finset.disjoint_left]; intro x hxT hxA
          simp only [Ap, Aw, Aq, Finset.mem_union] at hxA
          rcases hxA with h | h | h
          · cases hp : xp_b <;> simp [hp] at h; exact S.hpB_fresh.1 (h ▸ hsub hxT)
          · cases hw : xw_b <;> simp [hw] at h; exact S.hwB_fresh.1 (h ▸ hsub hxT)
          · cases hq : xq_b <;> simp [hq] at h; exact S.hqB_fresh.1 (h ▸ hsub hxT)
        have hdisj_p : Disjoint Ap (Aw ∪ Aq) := by
          rw [Finset.disjoint_left]; intro x h1 h2
          cases hp : xp_b <;> simp [Ap, hp] at h1
          simp only [Aw, Aq, Finset.mem_union] at h2
          rcases h2 with h | h
          · cases hw : xw_b <;> simp [hw] at h; exact S.hpB_fresh.2.2.1 (h1.symm.trans h)
          · cases hq : xq_b <;> simp [hq] at h; exact S.hpB_fresh.2.2.2 (h1.symm.trans h)
        have hdisj_wq : Disjoint Aw Aq := by
          rw [Finset.disjoint_left]; intro x h1 h2
          cases hw : xw_b <;> simp [Aw, hw] at h1
          cases hq : xq_b <;> simp [Aq, hq] at h2
          exact S.hwB_fresh.2.2 (h1.symm.trans h2)
        have hT'_card : (T'.card : Int) = (T.card : Int) +
            ((if xp_b then (1 : Int) else 0) + (if xw_b then 1 else 0)) + (if xq_b then 1 else 0) := by
          have c1 := Finset.card_union_of_disjoint hdisj_TA
          have c2 := Finset.card_union_of_disjoint hdisj_p
          have c3 := Finset.card_union_of_disjoint hdisj_wq
          have hAp : (Ap.card : Int) = if xp_b then 1 else 0 := by cases xp_b <;> simp [Ap]
          have hAw : (Aw.card : Int) = if xw_b then 1 else 0 := by cases xw_b <;> simp [Aw]
          have hAq : (Aq.card : Int) = if xq_b then 1 else 0 := by cases xq_b <;> simp [Aq]
          have hc : T'.card = T.card + Ap.card + Aw.card + Aq.card := by dsimp only [T']; rw [c1, c2, c3]; omega
          have hci : (T'.card : Int) = (T.card : Int) + (Ap.card : Int) + (Aw.card : Int) + (Aq.card : Int) := by exact_mod_cast hc
          linarith
        let C0 : Finset Plane := openNbPlane M.X T ∩ (F.charged ∪ pre)
        let EwB : Finset Plane := if xw_b then unitNbs M.X S.wB ∩ ch_sw else ∅
        let EqB : Finset Plane := if xq_b then unitNbs M.X S.qB ∩ ch_q else ∅
        let SpA : Finset Plane := if F.pA ∈ openNbPlane M.X T' ∧ F.pA ∉ pre' then {F.pA} else ∅
        let SwA : Finset Plane := if F.wA ∈ openNbPlane M.X T' ∧ F.wA ∉ pre' then {F.wA} else ∅
        let SwB : Finset Plane := if S.wB ∈ openNbPlane M.X T' ∧ S.wB ∉ pre' then {S.wB} else ∅
        have hzero_le : ∀ b : Bool, (0 : Int) ≤ if b then 1 else 0 := fun b => by cases b <;> decide
        have hEwB_le : (EwB.card : Int) ≤ if xw_b then (ext_wb : Int) else 0 := by
          cases hw : xw_b <;> simp [EwB, hw]; exact_mod_cast S.hwB_ext
        have hEqB_le : (EqB.card : Int) ≤ if xq_b then (qR1_ext : Int) else 0 := by
          cases hq : xq_b <;> simp [EqB, hq]; exact_mod_cast S.hqB_ext
        have hSpA_le : (SpA.card : Int) ≤ if !k.xpA && (k.cpA || xp_b) then 1 else 0 := by
          by_cases hnb : F.pA ∈ openNbPlane M.X T' ∧ F.pA ∉ pre'
          · have hEq : SpA = {F.pA} := by simp [SpA, hnb]
            rw [hEq, Finset.card_singleton, Nat.cast_one]
            obtain ⟨hpX, hp_not_T', x, hxT', hdxp⟩ := Finset.mem_filter.mp hnb.1
            have hp_not_pre : F.pA ∉ pre := fun h => hnb.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _ h), hp_not_T'⟩)
            have hxp_f : k.xpA = false := by
              cases h : k.xpA with | false => rfl | true => exact absurd (hT_sub_T' (hxpA.mpr h)) hp_not_T'
            rcases (hmem_T' x).mp hxT' with hxT | ⟨hp, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
            · have hnbT : F.pA ∈ openNbPlane M.X T := Finset.mem_filter.mpr ⟨hpX, fun h => hp_not_T' (hT_sub_T' h), x, hxT, hdxp⟩
              have h1 : k.cpA = true := (hcpA hnbT).resolve_right hp_not_pre
              simp [hxp_f, h1]
            · simp [hxp_f, hp]
            · rw [dist_comm] at hdxp; exact absurd (S.hwB_only_wA F.pA F.hpA_mem hdxp).2 F.hpw_ne
            · rw [dist_comm] at hdxp; exact absurd hdxp (S.hqB_no_proc F.pA F.hpA_mem)
          · have hEq : SpA = ∅ := by simp [SpA, hnb]
            rw [hEq, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
        have hSwA_le : (SwA.card : Int) ≤ if !k.xwA && (k.cwA || (aw && xw_b)) then 1 else 0 := by
          by_cases hnb : F.wA ∈ openNbPlane M.X T' ∧ F.wA ∉ pre'
          · have hEq : SwA = {F.wA} := by simp [SwA, hnb]
            rw [hEq, Finset.card_singleton, Nat.cast_one]
            obtain ⟨hwX, hw_not_T', x, hxT', hdxw⟩ := Finset.mem_filter.mp hnb.1
            have hw_not_pre : F.wA ∉ pre := fun h => hnb.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _ h), hw_not_T'⟩)
            have hxw_f : k.xwA = false := by
              cases h : k.xwA with | false => rfl | true => exact absurd (hT_sub_T' (hxwA.mpr h)) hw_not_T'
            rcases (hmem_T' x).mp hxT' with hxT | ⟨_, rfl⟩ | ⟨hw, rfl⟩ | ⟨_, rfl⟩
            · have hnbT : F.wA ∈ openNbPlane M.X T := Finset.mem_filter.mpr ⟨hwX, fun h => hw_not_T' (hT_sub_T' h), x, hxT, hdxw⟩
              have h1 : k.cwA = true := (hcwA hnbT).resolve_right hw_not_pre
              simp [hxw_f, h1]
            · rw [dist_comm] at hdxw; exact absurd (S.hpB_only_pA F.wA F.hwA_mem hdxw) F.hpw_ne.symm
            · rw [dist_comm] at hdxw; have haw := (S.hwB_only_wA F.wA F.hwA_mem hdxw).1; simp [hxw_f, haw, hw]
            · rw [dist_comm] at hdxw; exact absurd hdxw (S.hqB_no_proc F.wA F.hwA_mem)
          · have hEq : SwA = ∅ := by simp [SwA, hnb]
            rw [hEq, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
        have hSwB_le : (SwB.card : Int) ≤ if !xw_b && ((xp_b || (aw && k.xwA)) || (aqR && xq_b)) then 1 else 0 := by
          by_cases hnb : S.wB ∈ openNbPlane M.X T' ∧ S.wB ∉ pre'
          · have hEq : SwB = {S.wB} := by simp [SwB, hnb]
            rw [hEq, Finset.card_singleton, Nat.cast_one]
            obtain ⟨_, hw_not_T', x, hxT', hdxw⟩ := Finset.mem_filter.mp hnb.1
            have hwf : xw_b = false := by
              cases h : xw_b with
              | false => rfl
              | true => exact absurd ((hmem_T' S.wB).mpr (Or.inr (Or.inr (Or.inl ⟨h, rfl⟩)))) hw_not_T'
            rcases (hmem_T' x).mp hxT' with hxT | ⟨hp, rfl⟩ | ⟨hw, _⟩ | ⟨hq, rfl⟩
            · obtain ⟨haw, rfl⟩ := S.hwB_only_wA x (hsub hxT) hdxw
              have h1 := hxwA.mp hxT; simp [hwf, haw, h1]
            · simp [hwf, hp]
            · simp [hwf] at hw
            · rw [dist_comm] at hdxw; have haR := S.hwB_qB hdxw; simp [hwf, haR, hq]
          · have hEq : SwB = ∅ := by simp [SwB, hnb]
            rw [hEq, Finset.card_empty, Nat.cast_zero]; exact hzero_le _
        have hpre_sw_in : ∀ v ∈ pre_sw, v ∈ C0 ∪ EwB := by
          intro v hv
          rcases Finset.mem_union.mp hv with hv1 | hv2
          · rcases Finset.mem_union.mp hv1 with hvP | hvS
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hpre hvP, Finset.mem_union_right _ hvP⟩)
            · obtain ⟨hvNbT, hvCS⟩ := Finset.mem_inter.mp hvS
              exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvNbT, Finset.mem_union_left _ (Finset.mem_inter.mp hvCS).1⟩)
          · refine Finset.mem_union_right _ ?_
            cases hw : xw_b <;> simp [PwB, hw] at hv2
            obtain ⟨hvNb, hvCh, hvP⟩ := hv2
            have hvNotSfl : v ∉ Sfl := by
              intro hS
              rcases mem_insOpt_se.mp hS with hr | h0
              · exact S.hP_not_r1 v hr hvP
              · exact Finset.notMem_empty _ h0
            simp only [EwB, hw, ↓reduceIte, Finset.mem_inter, ch_sw, Finset.mem_sdiff]
            exact ⟨hvNb, hvCh, hvNotSfl⟩
        have hsub_all : openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre') ⊆
            C0 ∪ (EwB ∪ (EqB ∪ (SpA ∪ (SwA ∪ SwB)))) := by
          intro v hv
          rw [Finset.mem_inter, Finset.mem_union] at hv
          obtain ⟨hvNb, hvCh | hvPre'⟩ := hv
          · by_cases hvp : v ∈ pre'
            · rcases Finset.mem_union.mp (hpre_sw_in v (Finset.mem_sdiff.mp hvp).1) with hC | hE
              · exact Finset.mem_union_left _ hC
              · exact Finset.mem_union_right _ (Finset.mem_union_left _ hE)
            · obtain ⟨hvChP, hvNotSfl⟩ := Finset.mem_sdiff.mp hvCh
              obtain ⟨hvCh1, hvNotP⟩ := Finset.mem_sdiff.mp hvChP
              rcases Finset.mem_insert.mp hvCh1 with rfl | hv1
              · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
                  (Finset.mem_union_right _ (Finset.mem_union_right _ (by simp [SwB, hvNb, hvp])))))
              · rcases Finset.mem_insert.mp hv1 with rfl | hv2
                · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
                    (Finset.mem_union_left _ (by simp [SpA, hvNb, hvp]))))
                · rcases Finset.mem_insert.mp hv2 with rfl | hvOld
                  · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
                      (Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [SwA, hvNb, hvp])))))
                  · obtain ⟨hvX, hv_not_T', x, hxT', hdxv⟩ := Finset.mem_filter.mp hvNb
                    rcases (hmem_T' x).mp hxT' with hxT | ⟨_, rfl⟩ | ⟨hw, rfl⟩ | ⟨hq, rfl⟩
                    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
                        ⟨Finset.mem_filter.mpr ⟨hvX, fun h => hv_not_T' (hT_sub_T' h), x, hxT, hdxv⟩, Finset.mem_union_left _ hvOld⟩)
                    · have hm : v ∈ unitNbs M.X S.pB ∩ ch_sw := Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hvX, hdxv⟩, Finset.mem_sdiff.mpr ⟨hvOld, hvNotSfl⟩⟩
                      rw [S.hpB_ext] at hm; cases hm
                    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (by
                        simp only [EwB, hw, ↓reduceIte, Finset.mem_inter, unitNbs, Finset.mem_filter]
                        exact ⟨⟨hvX, hdxv⟩, Finset.mem_sdiff.mpr ⟨hvOld, hvNotSfl⟩⟩))
                    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (by
                        simp only [EqB, hq, ↓reduceIte, Finset.mem_inter, unitNbs, Finset.mem_filter, ch_q]
                        exact ⟨⟨hvX, hdxv⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hvOld, hvNotP⟩, hvNotSfl⟩⟩)))
          · rcases Finset.mem_union.mp (hpre_sw_in v (Finset.mem_sdiff.mp hvPre').1) with hC | hE
            · exact Finset.mem_union_left _ hC
            · exact Finset.mem_union_right _ (Finset.mem_union_left _ hE)
        have hcard_all : ((openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre')).card : Int) ≤
            (C0.card : Int) + (if xw_b then (ext_wb : Int) else 0) + (if xq_b then (qR1_ext : Int) else 0) +
            (if !k.xpA && (k.cpA || xp_b) then 1 else 0) +
            (if !k.xwA && (k.cwA || (aw && xw_b)) then 1 else 0) +
            (if !xw_b && ((xp_b || (aw && k.xwA)) || (aqR && xq_b)) then 1 else 0) := by
          have c0 := Finset.card_le_card hsub_all
          have c1 := Finset.card_union_le C0 (EwB ∪ (EqB ∪ (SpA ∪ (SwA ∪ SwB))))
          have c2 := Finset.card_union_le EwB (EqB ∪ (SpA ∪ (SwA ∪ SwB)))
          have c3 := Finset.card_union_le EqB (SpA ∪ (SwA ∪ SwB))
          have c4 := Finset.card_union_le SpA (SwA ∪ SwB)
          have c5 := Finset.card_union_le SwA SwB
          have hci : ((openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre')).card : Int) ≤
              (C0.card : Int) + (EwB.card : Int) + (EqB.card : Int) +
              (SpA.card : Int) + (SwA.card : Int) + (SwB.card : Int) := by
            exact_mod_cast (by omega : (openNbPlane M.X T' ∩ (S.nextFrontier.charged ∪ pre')).card ≤
              C0.card + EwB.card + EqB.card + SpA.card + SwA.card + SwB.card)
          linarith
        refine ⟨T', pre', hT'_sub, hpre'_sub, hT'_ind, hT'_ne,
          by cases k.ne <;> cases xp_b <;> cases xw_b <;> cases xq_b <;> simp,
          hT'_xp, hT'_xq, fun _ h => (by cases h),
          hT'_cp, hT'_cq, fun _ h => (by cases h), fun _ h => (by cases h), hT'_cr, fun _ h => (by cases h),
          hT'_paid, ?_⟩
        simp only [MidNtFrontier.penScorePre, RunFrontier.penScorePre] at hsc ⊢
        have hWN : W_N ≤ 0 := by decide
        have hm := mul_le_mul_of_nonpos_left hcard_all hWN
        have h1 : (if xq_b then W_S + (qR1_ext : Int) * W_N else 0) =
            W_S * (if xq_b then (1 : Int) else 0) + W_N * (if xq_b then (qR1_ext : Int) else 0) := by
          cases xq_b <;> simp [mul_comm]
        rw [h1,
            bool_if_mul_se (!k.xpA && (k.cpA || xp_b)) W_N,
            bool_if_mul_se (!k.xwA && (k.cwA || (aw && xw_b))) W_N,
            bool_if_mul_se (!xw_b && ((xp_b || (aw && k.xwA)) || (aqR && xq_b))) W_N]
        linarith
  have houter : ∀ (xs : DPMidNt) (acc : DP10), SoundDPMidNt F xs →
      PrefixPrepay.SoundDP10Pre S.nextFrontier (insert S.wB F.proc) P acc →
      PrefixPrepay.SoundDP10Pre S.nextFrontier (insert S.wB F.proc) P (xs.foldl (fun acc kv =>
        mid5Choices.foldl (fun a ch =>
          match bridgeMidNtToRunEntry has_rR aw aqR ra ext_wb qR1_ext kv.1 kv.2 ch with
          | none => a
          | some (k10, sc) => DP10.insertMax k10 sc a) acc) acc) := by
    intro xs
    induction xs with
    | nil => intro acc _ hacc; exact hacc
    | cons kv tl ih =>
      intro acc hxs hacc
      simp only [List.foldl_cons]
      exact ih _ (fun p hp => hxs p (List.mem_cons_of_mem _ hp))
        (hinner kv mid5Choices acc (fun hgt => hxs kv (List.mem_cons_self ..) hgt) hacc)
  exact houter d [] hd (PrefixPrepay.SoundDP10Pre.nil _)

/-- Pool lift of `soundDP10Pre_bridgeMidNtToRun`. -/
theorem soundPool10Pre_bridgeMidNtToRun {M : MinimalCounterexample19_72} {F : MidNtFrontier M}
    {P : Finset Plane} {has_rR aw aqR ra : Bool} {ext_wb qR1_ext : Nat}
    {pool : List DPMidNt}
    (S : PrepayMidNtToRunStep F P has_rR aw aqR ra ext_wb qR1_ext)
    (hP : SoundPoolMidNt F pool) :
    PrefixPrepay.SoundPool10Pre S.nextFrontier (insert S.wB F.proc) P
      (poolBridgeMidNtToRun has_rR aw aqR ra ext_wb qR1_ext pool) :=
  soundPool_paretoMap (leB := DP10.leBool)
    (f := DPCorner.bridgeMidNtToRun has_rR aw aqR ra ext_wb qR1_ext)
    (fun _ _ hle hs => PrefixPrepay.SoundDP10Pre.mono_leBool hle hs)
    (fun _ hd => soundDP10Pre_bridgeMidNtToRun S hd) hP


/-! ## Section 3: Unified Exact `v10` `SubStripCtx` Execution Engine

### Part 3.1: Local Slots, Pending Sets, Geometry & Separation Under `subConc 0 (sz + 1) < 600 * ddeg` -/

section SubStripEngine

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
  {r : Fin (numIntervals C)} {off sz : ℕ}

/-- Effective column state on `ctx : SubStripCtx C r off sz` with optional endpoint singleton
flank pinning (`pinL` pins a `.st1X` at `i = 0` to `.st1L`; `pinR` pins a `.st1X` at `i = sz - 1`
to `.st1R`, used for `m5i` `deg(u5) = 6`). When `pinL = false, pinR = false`, this is
definitionally `ctx.subColState`. -/
noncomputable def subEffCol (ctx : SubStripCtx C r off sz) (pinL pinR : Bool) (i : ℕ) : V10ColState :=
  let c := ctx.subColState i
  if i = 0 ∧ pinL = true ∧ c = .st1X then .st1L
  else if i + 1 = sz ∧ pinR = true ∧ c = .st1X then .st1R
  else c

noncomputable def subLeftSlot (ctx : SubStripCtx C r off sz) (pinL pinR : Bool) (i : ℕ) : Option Plane :=
  if _h : i < sz then
    if (subEffCol ctx pinL pinR i).hasL then some (ctx.subLeftPoint i) else none
  else none

noncomputable def subRightSlot (ctx : SubStripCtx C r off sz) (pinL pinR : Bool) (i : ℕ) : Option Plane :=
  if _h : i < sz then
    if (subEffCol ctx pinL pinR i).hasR then some (ctx.subRightPoint i) else none
  else none

noncomputable def subSlotSet (ctx : SubStripCtx C r off sz) (pinL pinR : Bool) (i : ℕ) : Finset Plane :=
  insOpt (subLeftSlot ctx pinL pinR i) (insOpt (subRightSlot ctx pinL pinR i) ∅)

noncomputable def subEntryPending (ctx : SubStripCtx C r off sz) (pinL pinR : Bool) : Finset Plane := by
  classical
  exact ((Finset.range sz).biUnion fun i =>
    if h : i < sz then subSlotSet ctx pinL pinR i ∩ ctx.U ⟨i, h⟩ else ∅) \
    insOpt (subLeftSlot ctx pinL pinR 0) ∅

noncomputable def subPendingFrom (ctx : SubStripCtx C r off sz) (pinL pinR : Bool) (k : ℕ) : Finset Plane := by
  classical
  exact (subEntryPending ctx pinL pinR).filter fun u =>
    ∀ i, (hi : i < sz) → i ≤ k → u ∉ ctx.U ⟨i, hi⟩

noncomputable def subColMerged (_ctx : SubStripCtx C r off sz) (k : ℕ) : Option Plane := by
  classical
  exact if MergedAt C r (off + k + 1) then some (mergedApex C r (off + k + 1)) else none

noncomputable def subColRightOpen (ctx : SubStripCtx C r off sz) (pinL pinR : Bool) (k : ℕ) : Option Plane := by
  classical
  exact if MergedAt C r (off + k + 1) then none else subRightSlot ctx pinL pinR k

noncomputable def subColLeftOpen (ctx : SubStripCtx C r off sz) (pinL pinR : Bool) (k : ℕ) : Option Plane := by
  classical
  exact if MergedAt C r (off + k + 1) then none else subLeftSlot ctx pinL pinR (k + 1)

noncomputable def subReadyParams (ctx : SubStripCtx C r off sz) (pinL pinR : Bool) (k : ℕ)
    (F : RunFrontier M) : RunColParams :=
  let rt := ctx.subRouteAt k
  let c := subEffCol ctx pinL pinR (k + 1)
  { stKm1Is3 := false
    tKm2Ex := F.tPrev.isSome
    tEx := rt.budget.exists
    uS := rt.uS
    uR := rt.uR
    sKm2Op := F.sPrev.isSome
    sKm1Op := (subEffCol ctx pinL pinR k).hasR && !rt.budget.exists
    rKm1Op := F.rCur.isSome
    rKOp := c.hasL && !rt.budget.exists
    closeTNow := false
    te := rt.budget.value
    qExtK := c.qExt }

lemma subEffCol_false (ctx : SubStripCtx C r off sz) (i : ℕ) :
    subEffCol ctx false false i = ctx.subColState i := by
  simp [subEffCol]

lemma subEffCol_ne_st3 (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) (pinL pinR : Bool) (i : ℕ) :
    subEffCol ctx pinL pinR i ≠ .st3 := by
  unfold subEffCol; dsimp only
  have h := ctx.sub_colState_ne_st3 hsmall i
  split_ifs <;> first | decide | exact h

lemma subEffCol_eq_interior (ctx : SubStripCtx C r off sz) (pinL pinR : Bool) {i : ℕ}
    (h1 : 1 ≤ i) (h2 : i + 1 < sz) :
    subEffCol ctx pinL pinR i = ctx.subColState i := by
  unfold subEffCol; dsimp only
  split_ifs with ha hb
  · omega
  · omega
  · rfl

lemma subEffCol_hasR_zero (ctx : SubStripCtx C r off sz) (pinL : Bool) :
    (subEffCol ctx pinL false 0).hasR = (ctx.subColState 0).hasR := by
  unfold subEffCol; dsimp only
  cases hc : ctx.subColState 0 <;> cases pinL <;> simp [V10ColState.hasR]

lemma subEffCol_hasL_last (ctx : SubStripCtx C r off sz) (pinR : Bool) (i : ℕ) :
    (subEffCol ctx false pinR i).hasL = (ctx.subColState i).hasL := by
  unfold subEffCol; dsimp only
  cases hc : ctx.subColState i <;> cases pinR <;> simp [V10ColState.hasL]
  split_ifs <;> rfl

lemma sub_tau_lt_pi_div_three (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) (j : Fin (sz + 1)) :
    ctx.τ j < Real.pi / 3 := by
  have h1 : ctx.τ j = ctx.subConc j.val 1 := by
    classical
    unfold SubStripCtx.subConc
    rw [← Finset.sum_subset (Finset.subset_univ {j}) (fun k _ hk => by
      have hne : k.val ≠ j.val := fun h => hk (Finset.mem_singleton.mpr (Fin.ext h))
      split_ifs with h; omega; rfl), Finset.sum_singleton]
    split_ifs with h
    · rfl
    · omega
  have hle := ctx.subConc_mono (lo₁ := j.val) (len₁ := 1) (lo₂ := 0) (len₂ := sz + 1)
    (Nat.zero_le _) (by omega)
  rw [← h1] at hle
  rw [pi_div_three_eq_ddeg]
  linarith

lemma sub_upper_strict_sector (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) {i : Fin sz} {w : Plane} (hw : w ∈ ctx.U i) :
    ∃ α : ℝ, w = ivQ C r (off + i.val + 1) + uVec (walkAngle C (deg3Idx C r) (off + i.val + 1) + α) ∧
      0 < α ∧ α < Real.pi ∧
      Real.pi / 3 - ctx.τ ⟨i.val + 1, by omega⟩ ≤ α ∧
      α ≤ 2 * Real.pi / 3 + ctx.τ ⟨i.val, by omega⟩ := by
  obtain ⟨α, hrep, _, _, hlo, hhi⟩ := ctx.hU_sector i w hw
  have ht0 := sub_tau_lt_pi_div_three ctx hsmall ⟨i.val, by omega⟩
  have ht1 := sub_tau_lt_pi_div_three ctx hsmall ⟨i.val + 1, by omega⟩
  exact ⟨α, hrep, by linarith, by linarith, hlo, hhi⟩

lemma sub_upper_mem_X (ctx : SubStripCtx C r off sz) {i : Fin sz} {w : Plane} (hw : w ∈ ctx.U i) :
    w ∈ M.X :=
  apexUpper_mem_X (ctx.hU_sub i hw)

lemma sub_upper_dist_q (ctx : SubStripCtx C r off sz) {i : Fin sz} {w : Plane} (hw : w ∈ ctx.U i) :
    dist (ivQ C r (off + i.val + 1)) w = 1 := by
  have hu := ctx.hU_sub i hw
  rw [v10Upper_eq (by omega)] at hu
  exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).2

lemma sub_upper_far_q_left (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) {i : Fin sz} {k : ℕ}
    (hk : k + 2 ≤ off + i.val + 1) {w : Plane} (hw : w ∈ ctx.U i) :
    1 < dist (ivQ C r k) w ∧ dist (ivQ C r k) w ≠ 1 ∧ ivQ C r k ≠ w := by
  obtain ⟨α, hrep, h0, hpi, _, _⟩ := sub_upper_strict_sector ctx hsmall hw
  have hf := interval_upper_q_dist_gt_one_right C r ctx.hT hk (by have := ctx.hM; omega) h0 hpi
  change 1 < dist (ivQ C r k) (ivQ C r (off + i.val + 1) + uVec (walkAngle C (deg3Idx C r) (off + i.val + 1) + α)) ∧ _ at hf
  simpa only [← hrep] using hf

lemma sub_upper_far_q_right (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) {i : Fin sz} {k : ℕ}
    (hk : off + i.val + 1 + 2 ≤ k) (hkD : k < intLen C r) {w : Plane} (hw : w ∈ ctx.U i) :
    1 < dist w (ivQ C r k) ∧ dist w (ivQ C r k) ≠ 1 ∧ w ≠ ivQ C r k := by
  obtain ⟨α, hrep, h0, hpi, _, _⟩ := sub_upper_strict_sector ctx hsmall hw
  have hf := interval_upper_q_dist_gt_one_left C r ctx.hT hk hkD h0 hpi
  change 1 < dist (ivQ C r (off + i.val + 1) + uVec (walkAngle C (deg3Idx C r) (off + i.val + 1) + α)) (ivQ C r k) ∧ _ at hf
  simpa only [← hrep] using hf

lemma sub_upper_far_p_left (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) {i : Fin sz} {k : ℕ}
    (hk : k + 1 ≤ off + i.val + 1) {w : Plane} (hw : w ∈ ctx.U i) :
    1 < dist (ivP C r k) w ∧ dist (ivP C r k) w ≠ 1 ∧ ivP C r k ≠ w := by
  obtain ⟨α, hrep, h0, hpi, _, _⟩ := sub_upper_strict_sector ctx hsmall hw
  have hf := interval_upper_p_dist_gt_one_right C r ctx.hT hk (by have := ctx.hM; omega) h0.le hpi
  change 1 < dist (ivP C r k) (ivQ C r (off + i.val + 1) + uVec (walkAngle C (deg3Idx C r) (off + i.val + 1) + α)) ∧ _ at hf
  simpa only [← hrep] using hf

lemma sub_upper_far_p_right (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) {i : Fin sz} {k : ℕ}
    (hk : off + i.val + 1 + 2 ≤ k) (hkD : k ≤ intLen C r) {w : Plane} (hw : w ∈ ctx.U i) :
    1 < dist w (ivP C r k) ∧ dist w (ivP C r k) ≠ 1 ∧ w ≠ ivP C r k := by
  obtain ⟨α, hrep, h0, hpi, _, _⟩ := sub_upper_strict_sector ctx hsmall hw
  have hf := interval_upper_p_dist_gt_one_left C r ctx.hT hk hkD h0 hpi.le
  change 1 < dist (ivQ C r (off + i.val + 1) + uVec (walkAngle C (deg3Idx C r) (off + i.val + 1) + α)) (ivP C r k) ∧ _ at hf
  simpa only [← hrep] using hf

private lemma dist_gt_one_uVec_add {θ a b : ℝ} (hcos : -(1 / 2 : ℝ) < Real.cos (b - a)) :
    1 < dist (0 : Plane) (uVec (θ + a) + uVec (θ + b)) := by
  have hsq : dist (0 : Plane) (uVec (θ + a) + uVec (θ + b)) ^ 2 = 2 + 2 * Real.cos (b - a) := by
    rw [plane_dist_sq]
    simp only [PiLp.zero_apply, PiLp.add_apply, uVec, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_sub, neg_sq]
    have h1 := Real.cos_sq_add_sin_sq (θ + a)
    have h2 := Real.cos_sq_add_sin_sq (θ + b)
    have h3 : Real.cos (b - a) = Real.cos (θ + b) * Real.cos (θ + a) + Real.sin (θ + b) * Real.sin (θ + a) := by
      rw [show b - a = (θ + b) - (θ + a) by ring, Real.cos_sub]
    nlinarith
  have hgt : (1 : ℝ) < dist (0 : Plane) (uVec (θ + a) + uVec (θ + b)) ^ 2 := by linarith
  nlinarith [dist_nonneg (x := (0 : Plane)) (y := uVec (θ + a) + uVec (θ + b))]

/-- Because `0 < α < π` strictly for every `w ∈ ctx.U i`, no upper neighbor is equal or adjacent to
ANY interval boundary vertex `ivP C r k` (`0 ≤ k ≤ intLen C r`), including corner endpoints. -/
lemma sub_upper_not_adj_any_p (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) {i : Fin sz} {k : ℕ}
    (hkD : k ≤ intLen C r) {w : Plane} (hw : w ∈ ctx.U i) :
    dist (ivP C r k) w ≠ 1 ∧ ivP C r k ≠ w := by
  by_cases hL : k + 1 ≤ off + i.val + 1
  · have h := sub_upper_far_p_left ctx hsmall hL hw; exact ⟨h.2.1, h.2.2⟩
  by_cases hR : off + i.val + 1 + 2 ≤ k
  · have h := sub_upper_far_p_right ctx hsmall hR hkD hw
    exact ⟨by rw [dist_comm]; exact h.2.1, h.2.2.symm⟩
  obtain ⟨α, hrep, h0, hpi, _, _⟩ := sub_upper_strict_sector ctx hsmall hw
  set j := off + i.val + 1
  have hq_rep : ivQ C r j = ivP C r j + uVec (walkAngle C (deg3Idx C r) j + Real.pi / 3) := by
    have he := edge_uVec_eq C (deg3Idx C r) j
    change qInt (C.poly.v (shiftVert C (deg3Idx C r) j)) (C.poly.v (shiftVert C (deg3Idx C r) (j + 1))) =
      C.poly.v (shiftVert C (deg3Idx C r) j) + uVec (walkAngle C (deg3Idx C r) j + Real.pi / 3)
    exact qInt_eq_add_uVec_left he
  have hp_succ : ivP C r (j + 1) = ivP C r j + uVec (walkAngle C (deg3Idx C r) j) := by
    have he := edge_uVec_eq C (deg3Idx C r) j
    change C.poly.v (shiftVert C (deg3Idx C r) (j + 1)) =
      C.poly.v (shiftVert C (deg3Idx C r) j) + uVec (walkAngle C (deg3Idx C r) j)
    rw [← he]; abel
  have hcases : k = j ∨ k = j + 1 := by omega
  have hc23 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  rcases hcases with rfl | rfl
  · have hgt : 1 < dist (ivP C r j) w := by
      have hsub : w = ivP C r j + (uVec (walkAngle C (deg3Idx C r) j + Real.pi / 3) +
          uVec (walkAngle C (deg3Idx C r) j + α)) := by rw [hrep, hq_rep]; abel
      rw [hsub, dist_self_add_right, ← dist_zero_left]
      apply dist_gt_one_uVec_add
      have hcos : Real.cos (2 * Real.pi / 3) < Real.cos |α - Real.pi / 3| :=
        Real.strictAntiOn_cos
          ⟨abs_nonneg _, by rw [abs_le]; constructor <;> linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          (by rw [abs_lt]; constructor <;> linarith [Real.pi_pos])
      rw [Real.cos_abs, hc23] at hcos
      linarith
    exact ⟨ne_of_gt hgt, fun h => by rw [h, dist_self] at hgt; linarith⟩
  · have hgt : 1 < dist (ivP C r (j + 1)) w := by
      have hdiff : uVec (walkAngle C (deg3Idx C r) j + Real.pi / 3) -
          uVec (walkAngle C (deg3Idx C r) j) =
          uVec (walkAngle C (deg3Idx C r) j + 2 * Real.pi / 3) := by
        ext c; fin_cases c <;>
          simp [uVec, Real.cos_add, Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three,
            show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.sin_pi_sub] <;> ring
      have hsub : w = ivP C r (j + 1) + (uVec (walkAngle C (deg3Idx C r) j + 2 * Real.pi / 3) +
          uVec (walkAngle C (deg3Idx C r) j + α)) := by
        rw [hrep, hq_rep, hp_succ, ← hdiff]; abel
      rw [hsub, dist_self_add_right, ← dist_zero_left]
      apply dist_gt_one_uVec_add
      have hcos : Real.cos (2 * Real.pi / 3) < Real.cos |α - 2 * Real.pi / 3| :=
        Real.strictAntiOn_cos
          ⟨abs_nonneg _, by rw [abs_le]; constructor <;> linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          (by rw [abs_lt]; constructor <;> linarith [Real.pi_pos])
      rw [Real.cos_abs, hc23] at hcos
      linarith
    exact ⟨ne_of_gt hgt, fun h => by rw [h, dist_self] at hgt; linarith⟩

lemma sub_upper_ne_q (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) {i : Fin sz} {k : ℕ}
    (hkD : k < intLen C r) {w : Plane} (hw : w ∈ ctx.U i) :
    ivQ C r k ≠ w := by
  by_cases hL : k + 2 ≤ off + i.val + 1
  · exact (sub_upper_far_q_left ctx hsmall hL hw).2.2
  by_cases hR : off + i.val + 1 + 2 ≤ k
  · exact (sub_upper_far_q_right ctx hsmall hR hkD hw).2.2.symm
  have hu := ctx.hU_sub i hw
  rw [v10Upper_eq (by omega)] at hu
  have hout := (Finset.mem_sdiff.mp hu).2
  have hcases : k = off + i.val ∨ k = off + i.val + 1 ∨ k = off + i.val + 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · intro he; apply hout; simp [he]
  · intro he; have hd := sub_upper_dist_q ctx hw; rw [← he, dist_self] at hd; norm_num at hd
  · intro he; apply hout; simp [he]

lemma sub_upper_disjoint_of_gap (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) {i₁ i₂ : Fin sz}
    (h12 : i₁.val + 2 ≤ i₂.val) : Disjoint (ctx.U i₁) (ctx.U i₂) := by
  refine Finset.disjoint_left.mpr fun w hw1 hw2 => ?_
  have hd := sub_upper_dist_q ctx hw1
  exact (sub_upper_far_q_left ctx hsmall (i := i₂) (k := off + i₁.val + 1) (by omega) hw2).2.1 hd

lemma sub_merged_far_p (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) {k j : ℕ}
    (hk : k + 1 < sz) (hjD : j ≤ intLen C r) (hmt : MergedAt C r (off + k + 1)) :
    dist (mergedApex C r (off + k + 1)) (ivP C r j) ≠ 1 ∧
      mergedApex C r (off + k + 1) ≠ ivP C r j := by
  have h := sub_upper_not_adj_any_p ctx hsmall hjD (ctx.hmerge_L ⟨k, by omega⟩ hk hmt)
  exact ⟨by rw [dist_comm]; exact h.1, h.2.symm⟩

lemma sub_merged_far_q (ctx : SubStripCtx C r off sz) {k j : ℕ}
    (hk : k + 1 < sz) (hjD : j < intLen C r) (hmt : MergedAt C r (off + k + 1))
    (hne1 : j ≠ off + k + 1) (hne2 : j ≠ off + k + 2) :
    dist (mergedApex C r (off + k + 1)) (ivQ C r j) ≠ 1 ∧
      mergedApex C r (off + k + 1) ≠ ivQ C r j := by
  have hg : walkAngle C (deg3Idx C r) (off + k + 2 - 1) - walkAngle C (deg3Idx C r) (off + k + 2) ≤ Real.pi / 3 := by
    rw [show off + k + 2 - 1 = off + k + 1 by omega, ← intConc_eq_walkAngle_sub]
    exact (ctx.sub_merged_conc_lt (i := ⟨k, by omega⟩) hk hmt).le
  by_cases hL : j + 2 ≤ off + k + 2
  · have hf := interval_q_tApex_dist_gt_one_right C r ctx.hT (j₁ := j) (j₂ := off + k + 2)
      hL (by have := ctx.hM; omega) hg
    rw [dist_comm]; exact ⟨hf.2.1, hf.2.2.symm⟩
  · have hf := interval_q_tApex_dist_gt_one_left C r ctx.hT (j₁ := off + k + 2) (j₂ := j)
      (by omega) (by omega) hjD hg
    exact ⟨hf.2.1, hf.2.2⟩

lemma sub_merged_far_merged (ctx : SubStripCtx C r off sz) {k₁ k₂ : ℕ}
    (h12 : k₁ + 2 ≤ k₂) (hk2 : k₂ + 1 < sz)
    (hm1 : MergedAt C r (off + k₁ + 1)) (hm2 : MergedAt C r (off + k₂ + 1)) :
    dist (mergedApex C r (off + k₁ + 1)) (mergedApex C r (off + k₂ + 1)) ≠ 1 ∧
      mergedApex C r (off + k₁ + 1) ≠ mergedApex C r (off + k₂ + 1) := by
  have hg1 : walkAngle C (deg3Idx C r) (off + k₁ + 2 - 1) - walkAngle C (deg3Idx C r) (off + k₁ + 2) ≤ Real.pi / 3 := by
    rw [show off + k₁ + 2 - 1 = off + k₁ + 1 by omega, ← intConc_eq_walkAngle_sub]
    exact (ctx.sub_merged_conc_lt (i := ⟨k₁, by omega⟩) (show k₁ + 1 < sz by omega) hm1).le
  have hg2 : walkAngle C (deg3Idx C r) (off + k₂ + 2 - 1) - walkAngle C (deg3Idx C r) (off + k₂ + 2) ≤ Real.pi / 3 := by
    rw [show off + k₂ + 2 - 1 = off + k₂ + 1 by omega, ← intConc_eq_walkAngle_sub]
    exact (ctx.sub_merged_conc_lt (i := ⟨k₂, by omega⟩) hk2 hm2).le
  have hf := interval_tApex_tApex_dist_gt_one C r ctx.hT
    (j₁ := off + k₁ + 2) (j₂ := off + k₂ + 2) (by omega) (by omega) (by have := ctx.hM; omega) hg1 hg2
  exact ⟨hf.2.1, hf.2.2⟩

private lemma cos_ge_quarter_se {δ : ℝ} (h0 : 0 ≤ δ) (hhi : δ ≤ 5 * Real.pi / 12) :
    (1 / 4 : ℝ) ≤ Real.cos δ := by
  have h1 : Real.cos (5 * Real.pi / 12) ≤ Real.cos δ :=
    Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]) hhi
  have h5 : Real.cos (5 * Real.pi / 12) = Real.cos (Real.pi / 4 + Real.pi / 6) := by ring_nf
  rw [h5, Real.cos_add, Real.cos_pi_div_four, Real.sin_pi_div_four,
      Real.cos_pi_div_six, Real.sin_pi_div_six] at h1
  have h2 : (141 : ℝ) / 100 ≤ Real.sqrt 2 := by
    have : ((141 : ℝ) / 100) ^ 2 ≤ 2 := by norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have h3 : (173 : ℝ) / 100 ≤ Real.sqrt 3 := by
    have : ((173 : ℝ) / 100) ^ 2 ≤ 3 := by norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  nlinarith

private lemma one_le_cos_add_sqrt3_sin_se {δ : ℝ} (h0 : 0 ≤ δ) (hhi : δ ≤ 5 * Real.pi / 12) :
    1 ≤ Real.cos δ + Real.sqrt 3 * Real.sin δ := by
  have hcos_nn : 0 ≤ Real.cos δ := by linarith [cos_ge_quarter_se h0 hhi]
  have hsin_nn : 0 ≤ Real.sin δ := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3nn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hsc := Real.sin_sq_add_cos_sq δ
  have hnn : 0 ≤ Real.cos δ + Real.sqrt 3 * Real.sin δ := add_nonneg hcos_nn (mul_nonneg hs3nn hsin_nn)
  have hprod : 0 ≤ 2 * Real.sqrt 3 * Real.cos δ * Real.sin δ :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hs3nn) hcos_nn) hsin_nn
  have hexp : (Real.cos δ + Real.sqrt 3 * Real.sin δ) ^ 2 =
      Real.cos δ ^ 2 + 2 * Real.sqrt 3 * Real.cos δ * Real.sin δ + Real.sqrt 3 ^ 2 * Real.sin δ ^ 2 := by ring
  have hsq : 1 ≤ (Real.cos δ + Real.sqrt 3 * Real.sin δ) ^ 2 := by
    rw [hexp, hsq3]; linarith [sq_nonneg (Real.sin δ)]
  nlinarith

/-- Sub-strip version of `merged_far_right_flank`: any merged apex at `off + i + 1` is at
distance `> 1` from any upper neighbor in column `k ≥ i + 2` with angle `a ∈ (0, 2π/3)`. -/
lemma sub_merged_far_right_flank (ctx : SubStripCtx C r off sz) {i k : ℕ}
    (hik : i + 2 ≤ k) (hk : k < sz) (ht : MergedAt C r (off + i + 1))
    {u : Plane} {a : ℝ} (ha : 0 < a) (hahi : a < 2 * Real.pi / 3)
    (hrep : u = ivQ C r (off + k + 1) + uVec (walkAngle C (deg3Idx C r) (off + k + 1) + a)) :
    1 < dist (mergedApex C r (off + i + 1)) u := by
  set m := off + i + 1
  set j := off + k + 1
  let δ := (walkAngle C (deg3Idx C r) (m + 1) - walkAngle C (deg3Idx C r) j) / 2
  have hjD : j + 1 < intLen C r := by have := ctx.hM; omega
  have hs := interval_walkAngle_span C r ctx.hT (by omega : m + 1 ≤ j) (by omega)
  have hd0 : 0 ≤ δ := by dsimp [δ]; linarith [hs.1]
  have hdhi : δ ≤ 5 * Real.pi / 12 := by dsimp [δ]; linarith [hs.2]
  have hcos0 : 0 ≤ Real.cos δ := by linarith [cos_ge_quarter_se hd0 hdhi]
  have hn : (1 : ℝ) ≤ ((j - (m + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j - (m + 1))
  have hmul := mul_le_mul_of_nonneg_right hn hcos0
  have ht0 : 0 ≤ intConc C r m := by
    have hτ := ctx.hτ_eq ⟨i + 1, by omega⟩ (show 1 ≤ i + 1 by omega) (show i + 1 < sz by omega)
    have hnn := ctx.hτ_nn ⟨i + 1, by omega⟩
    simpa only [m, Nat.add_assoc] using hτ ▸ hnn
  have ht1 : intConc C r m < Real.pi / 3 :=
    ctx.sub_merged_conc_lt (i := ⟨i, by omega⟩) (show i + 1 < sz by omega) ht
  have hbase := one_le_cos_add_sqrt3_sin_se hd0 hdhi
  have hp := monotone_cw_upper_dist_ge C (deg3Idx C r) (by omega : m + 1 ≤ j)
    (α := 2 * Real.pi / 3 + intConc C r m) (β := a)
    (fun l hl hl' => interval_walkAngle_mono C r (by omega) l hl (by omega))
    (by linarith [hs.1]) (hs.2.trans (by linarith [Real.pi_pos]))
  change ((j - (m + 1) : ℕ) : ℝ) * Real.cos δ + Real.sqrt 3 * Real.sin δ +
    Real.cos (a - δ) - Real.cos (2 * Real.pi / 3 + intConc C r m + δ) ≤
    dist (ivQ C r (m + 1) + uVec (walkAngle C (deg3Idx C r) (m + 1) + (2 * Real.pi / 3 + intConc C r m)))
      (ivQ C r j + uVec (walkAngle C (deg3Idx C r) j + a)) at hp
  have hmr : mergedApex C r m = ivQ C r (m + 1) +
      uVec (walkAngle C (deg3Idx C r) (m + 1) + (2 * Real.pi / 3 + intConc C r m)) := by
    obtain ⟨_, hqr, htc⟩ := merged_coordinates (C := C) (r := r) m
    have hθ : walkAngle C (deg3Idx C r) (m + 1) + (2 * Real.pi / 3 + intConc C r m) =
        walkAngle C (deg3Idx C r) m + 2 * Real.pi / 3 := by
      rw [intConc_eq_walkAngle_sub]; ring
    rw [hθ, htc, hqr]; abel
  rw [← hmr, ← hrep] at hp
  by_cases hsm : δ ≤ Real.pi / 6
  · have habs : |a - δ| < 2 * Real.pi / 3 - δ := by
      rw [abs_lt]; constructor <;> linarith [Real.pi_pos]
    have hca := Real.strictAntiOn_cos
      ⟨abs_nonneg _, by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ habs
    rw [Real.cos_abs] at hca
    have hcb : Real.cos (2 * Real.pi / 3 + intConc C r m + δ) ≤ Real.cos (2 * Real.pi / 3 + δ) := by
      by_cases hx : 2 * Real.pi / 3 + intConc C r m + δ ≤ Real.pi
      · exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) hx (by linarith)
      · have h := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
          (show 2 * Real.pi - (2 * Real.pi / 3 + intConc C r m + δ) ≤ Real.pi by linarith)
          (show 2 * Real.pi / 3 + δ ≤ 2 * Real.pi - (2 * Real.pi / 3 + intConc C r m + δ) by linarith)
        simpa only [Real.cos_two_pi_sub] using h
    have hid : Real.cos (2 * Real.pi / 3 - δ) - Real.cos (2 * Real.pi / 3 + δ) =
        Real.sqrt 3 * Real.sin δ := by
      rw [Real.cos_sub, Real.cos_add,
        show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
      ring
    have hsin : 0 ≤ Real.sqrt 3 * Real.sin δ := mul_nonneg (Real.sqrt_nonneg _)
      (Real.sin_nonneg_of_nonneg_of_le_pi hd0 (by linarith [Real.pi_pos]))
    linarith
  · have hca : 0 < Real.cos (a - δ) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos], by linarith [not_le.mp hsm]⟩
    have hcb := Real.cos_neg_of_pi_div_two_lt_of_lt
      (show Real.pi / 2 < 2 * Real.pi / 3 + intConc C r m + δ by linarith [Real.pi_pos])
      (show 2 * Real.pi / 3 + intConc C r m + δ < Real.pi + Real.pi / 2 by linarith [Real.pi_pos])
    linarith

lemma sub_card_one_pts (ctx : SubStripCtx C r off sz) {i : ℕ} (hi : i < sz) {u : Plane}
    (hU : ctx.U ⟨i, hi⟩ = {u}) :
    ctx.subLeftPoint i = u ∧ ctx.subRightPoint i = u := by
  obtain ⟨A, hA⟩ := ctx.subChosenSpan_exists ⟨i, hi⟩ (by rw [hU]; simp)
  have hl : A.l = u := by have := A.hl; rw [hU, Finset.mem_singleton] at this; exact this
  have hs : A.s = u := by have := A.hs; rw [hU, Finset.mem_singleton] at this; exact this
  simp [SubStripCtx.subLeftPoint, SubStripCtx.subRightPoint, hi, hA, hl, hs]

lemma sub_card_two_eq_pair (ctx : SubStripCtx C r off sz) {i : ℕ} (hi : i < sz)
    (h2 : (ctx.U ⟨i, hi⟩).card = 2) :
    ctx.subLeftPoint i ∈ ctx.U ⟨i, hi⟩ ∧
    ctx.subRightPoint i ∈ ctx.U ⟨i, hi⟩ ∧
    ctx.subLeftPoint i ≠ ctx.subRightPoint i ∧
    ctx.U ⟨i, hi⟩ = {ctx.subLeftPoint i, ctx.subRightPoint i} := by
  classical
  obtain ⟨A, hA⟩ := ctx.subChosenSpan_exists ⟨i, hi⟩ (Finset.card_pos.mp (by omega))
  have hL : ctx.subLeftPoint i = A.l := by simp [SubStripCtx.subLeftPoint, hi, hA]
  have hR : ctx.subRightPoint i = A.s := by simp [SubStripCtx.subRightPoint, hi, hA]
  have hne : A.l ≠ A.s := by
    intro he
    have hg := A.gap; rw [h2] at hg; norm_num at hg
    have hu : uVec (walkAngle C (deg3Idx C r) (off + i + 1) + A.aL) =
        uVec (walkAngle C (deg3Idx C r) (off + i + 1) + A.aR) := by
      have h1 := A.hl_rep; have h2' := A.hs_rep; rw [he] at h1
      exact add_left_cancel (h1.symm.trans h2')
    have hcos : Real.cos (A.aL - A.aR) = 1 := by
      have hc := congrArg (fun v : Plane => v 0) hu
      have hs := congrArg (fun v : Plane => v 1) hu
      simp only [uVec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at hc hs
      rw [show A.aL - A.aR = (walkAngle C (deg3Idx C r) (off + i + 1) + A.aL) -
          (walkAngle C (deg3Idx C r) (off + i + 1) + A.aR) by ring, Real.cos_sub, hc, hs, ← sq, ← sq]
      exact Real.cos_sq_add_sin_sq _
    have hlt := Real.strictAntiOn_cos
      ⟨le_rfl, by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [A.hR0, A.hLpi]⟩
      (show (0 : ℝ) < A.aL - A.aR by linarith [Real.pi_pos])
    rw [Real.cos_zero] at hlt; linarith
  have hsub : ({A.l, A.s} : Finset Plane) ⊆ ctx.U ⟨i, hi⟩ := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl; exact A.hl; exact A.hs
  have hcard_eq : ({A.l, A.s} : Finset Plane).card = (ctx.U ⟨i, hi⟩).card := by
    rw [Finset.card_pair hne, h2]
  rw [hL, hR]
  exact ⟨A.hl, A.hs, hne, (Finset.eq_of_subset_of_card_le hsub hcard_eq.ge).symm⟩

lemma sub_leftSlot_isSome (ctx : SubStripCtx C r off sz) (pinL pinR : Bool) {i : ℕ} (hi : i < sz) :
    (subLeftSlot ctx pinL pinR i).isSome = (subEffCol ctx pinL pinR i).hasL := by
  unfold subLeftSlot; simp only [hi, dite_true]; cases (subEffCol ctx pinL pinR i).hasL <;> rfl

lemma sub_rightSlot_isSome (ctx : SubStripCtx C r off sz) (pinL pinR : Bool) {i : ℕ} (hi : i < sz) :
    (subRightSlot ctx pinL pinR i).isSome = (subEffCol ctx pinL pinR i).hasR := by
  unfold subRightSlot; simp only [hi, dite_true]; cases (subEffCol ctx pinL pinR i).hasR <;> rfl

lemma sub_leftSlot_mem (ctx : SubStripCtx C r off sz) (pinL pinR : Bool) {i : ℕ} (hi : i < sz)
    {u : Plane} (hu : subLeftSlot ctx pinL pinR i = some u) : u ∈ ctx.U ⟨i, hi⟩ := by
  unfold subLeftSlot at hu; simp only [hi, dite_true] at hu
  split_ifs at hu with hL
  · have hne0 : ctx.subColState i ≠ .st0 := by
      intro h0; unfold subEffCol at hL; simp [h0, V10ColState.hasL] at hL
    obtain ⟨A, hA⟩ := ctx.subChosenSpan_exists ⟨i, hi⟩ (ctx.sub_colState_nonempty hi hne0)
    have he : A.l = u := by simpa [SubStripCtx.subLeftPoint, hi, hA] using hu
    exact he ▸ A.hl

lemma sub_rightSlot_mem (ctx : SubStripCtx C r off sz) (pinL pinR : Bool) {i : ℕ} (hi : i < sz)
    {u : Plane} (hu : subRightSlot ctx pinL pinR i = some u) : u ∈ ctx.U ⟨i, hi⟩ := by
  unfold subRightSlot at hu; simp only [hi, dite_true] at hu
  split_ifs at hu with hR
  · have hne0 : ctx.subColState i ≠ .st0 := by
      intro h0; unfold subEffCol at hR; simp [h0, V10ColState.hasR] at hR
    obtain ⟨A, hA⟩ := ctx.subChosenSpan_exists ⟨i, hi⟩ (ctx.sub_colState_nonempty hi hne0)
    have he : A.s = u := by simpa [SubStripCtx.subRightPoint, hi, hA] using hu
    exact he ▸ A.hs

private lemma uVec_inj_Icc {θ a b : ℝ} (ha0 : 0 ≤ a) (hapi : a ≤ Real.pi)
    (hb0 : 0 ≤ b) (hbpi : b ≤ Real.pi) (heq : uVec (θ + a) = uVec (θ + b)) : a = b := by
  have hcos : Real.cos (a - b) = 1 := by
    have hc := congrArg (fun v : Plane => v 0) heq
    have hs := congrArg (fun v : Plane => v 1) heq
    simp only [uVec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at hc hs
    rw [show a - b = (θ + a) - (θ + b) by ring, Real.cos_sub, hc, hs]
    nlinarith [Real.cos_sq_add_sin_sq (θ + b)]
  by_contra hne
  have hpos : 0 < |a - b| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hle : |a - b| ≤ Real.pi := abs_le.mpr ⟨by linarith, by linarith⟩
  have hlt := Real.strictAntiOn_cos ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hpos.le, hle⟩ hpos
  rw [Real.cos_zero, Real.cos_abs] at hlt
  linarith

lemma sub_rightSlot_merge (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) (pinL pinR : Bool) {i : ℕ} (hi : i + 1 < sz)
    (hm : MergedAt C r (off + i + 1)) :
    subRightSlot ctx pinL pinR i = some (mergedApex C r (off + i + 1)) := by
  have hst := (ctx.sub_merged_iff_states hsmall hi).1 hm
  have hmem := ctx.hmerge_L ⟨i, by omega⟩ hi hm
  have hhasR : (subEffCol ctx pinL pinR i).hasR = true := by
    unfold subEffCol
    rcases hst.1 with h | h <;> simp [h, V10ColState.hasR]
  have hlt : i < sz := by omega
  unfold subRightSlot; simp only [hlt, dite_true, hhasR, ite_true, Option.some.injEq]
  rcases hst.1 with h2 | h1r
  · have hc2 := (ctx.sub_colState_st2_iff hsmall hlt).mp h2
    obtain ⟨A, hA⟩ := ctx.subChosenSpan_exists ⟨i, hlt⟩ (Finset.card_pos.mp (by omega))
    have hL : ctx.subLeftPoint i = A.l := by simp [SubStripCtx.subLeftPoint, hlt, hA]
    have hR : ctx.subRightPoint i = A.s := by simp [SubStripCtx.subRightPoint, hlt, hA]
    have heqU := (sub_card_two_eq_pair ctx hlt hc2).2.2.2
    rw [heqU, hL, hR, Finset.mem_insert, Finset.mem_singleton] at hmem
    rw [hR]
    rcases hmem with htL | htR
    · exfalso
      obtain ⟨hql, _, htc⟩ := merged_coordinates (C := C) (r := r) (off + i + 1)
      have hτeq : ctx.τ ⟨i + 1, by omega⟩ = intConc C r (off + i + 1) := by
        simpa only [Nat.add_assoc] using ctx.hτ_eq ⟨i + 1, by omega⟩ (show 1 ≤ i + 1 by omega) hi
      have hτnn : 0 ≤ intConc C r (off + i + 1) := hτeq ▸ ctx.hτ_nn ⟨i + 1, by omega⟩
      have hτlt : intConc C r (off + i + 1) < Real.pi / 3 :=
        ctx.sub_merged_conc_lt (i := ⟨i, hlt⟩) hi hm
      have hrep_t : mergedApex C r (off + i + 1) = ivQ C r (off + i + 1) +
          uVec (walkAngle C (deg3Idx C r) (off + i + 1) + (Real.pi / 3 - intConc C r (off + i + 1))) := by
        rw [htc, hql, intConc_eq_walkAngle_sub]; congr 2; ring
      have hu : uVec (walkAngle C (deg3Idx C r) (off + i + 1) + A.aL) =
          uVec (walkAngle C (deg3Idx C r) (off + i + 1) + (Real.pi / 3 - intConc C r (off + i + 1))) := by
        have h1 := A.hl_rep; rw [← htL, hrep_t] at h1; exact add_left_cancel h1.symm
      have hg := A.gap; rw [hc2] at hg; norm_num at hg
      have haL := uVec_inj_Icc (by linarith [A.hR0, Real.pi_pos]) A.hLpi (by linarith) (by linarith [Real.pi_pos]) hu
      have hRlo := A.hR_lo; rw [hτeq] at hRlo
      linarith [Real.pi_pos]
    · exact htR.symm
  · have hc1 := ((ctx.sub_colState_st1R_iff hlt).mp h1r).1
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc1
    have hpts := sub_card_one_pts ctx hlt hw
    rw [hw, Finset.mem_singleton] at hmem
    rw [hpts.2, hmem]

lemma sub_leftSlot_merge (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) (pinL pinR : Bool) {i : ℕ} (hi : i + 1 < sz)
    (hm : MergedAt C r (off + i + 1)) :
    subLeftSlot ctx pinL pinR (i + 1) = some (mergedApex C r (off + i + 1)) := by
  have hst := (ctx.sub_merged_iff_states hsmall hi).1 hm
  have hmem := ctx.hmerge_R ⟨i, by omega⟩ hi hm
  have hhasL : (subEffCol ctx pinL pinR (i + 1)).hasL = true := by
    unfold subEffCol
    rcases hst.2 with h | h <;> simp [h, V10ColState.hasL]
  unfold subLeftSlot; simp only [hi, dite_true, hhasL, ite_true, Option.some.injEq]
  rcases hst.2 with h2 | h1l
  · have hc2 := (ctx.sub_colState_st2_iff hsmall hi).mp h2
    obtain ⟨B, hB⟩ := ctx.subChosenSpan_exists ⟨i + 1, hi⟩ (Finset.card_pos.mp (by omega))
    have hL : ctx.subLeftPoint (i + 1) = B.l := by simp [SubStripCtx.subLeftPoint, hi, hB]
    have hR : ctx.subRightPoint (i + 1) = B.s := by simp [SubStripCtx.subRightPoint, hi, hB]
    have heqU := (sub_card_two_eq_pair ctx hi hc2).2.2.2
    rw [heqU, hL, hR, Finset.mem_insert, Finset.mem_singleton] at hmem
    rw [hL]
    rcases hmem with htL | htR
    · exact htL.symm
    · exfalso
      obtain ⟨_, hqr, htc⟩ := merged_coordinates (C := C) (r := r) (off + i + 1)
      have hτeq : ctx.τ ⟨i + 1, by omega⟩ = intConc C r (off + i + 1) := by
        simpa only [Nat.add_assoc] using ctx.hτ_eq ⟨i + 1, by omega⟩ (show 1 ≤ i + 1 by omega) hi
      have hτnn : 0 ≤ intConc C r (off + i + 1) := hτeq ▸ ctx.hτ_nn ⟨i + 1, by omega⟩
      have hτlt : intConc C r (off + i + 1) < Real.pi / 3 :=
        ctx.sub_merged_conc_lt (i := ⟨i, by omega⟩) hi hm
      have hrep_t : mergedApex C r (off + i + 1) = ivQ C r (off + i + 2) +
          uVec (walkAngle C (deg3Idx C r) (off + i + 2) + (2 * Real.pi / 3 + intConc C r (off + i + 1))) := by
        have hθ : walkAngle C (deg3Idx C r) (off + i + 2) + (2 * Real.pi / 3 + intConc C r (off + i + 1)) =
            walkAngle C (deg3Idx C r) (off + i + 1) + 2 * Real.pi / 3 := by
          rw [intConc_eq_walkAngle_sub]; ring
        rw [hθ, htc, hqr]; abel
      have hu : uVec (walkAngle C (deg3Idx C r) (off + i + 2) + B.aR) =
          uVec (walkAngle C (deg3Idx C r) (off + i + 2) + (2 * Real.pi / 3 + intConc C r (off + i + 1))) := by
        have h1 := B.hs_rep
        rw [show off + (i + 1) + 1 = off + i + 2 by omega, ← htR, hrep_t] at h1
        exact add_left_cancel h1.symm
      have hg := B.gap; rw [hc2] at hg; norm_num at hg
      have haR := uVec_inj_Icc B.hR0 (by linarith [B.hLpi, Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith) hu
      have hLhi := B.hL_hi; rw [hτeq] at hLhi
      linarith [Real.pi_pos]
  · have hc1 := ((ctx.sub_colState_st1L_iff hi).mp h1l).1
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc1
    have hpts := sub_card_one_pts ctx hi hw
    rw [hw, Finset.mem_singleton] at hmem
    rw [hpts.1, hmem]

lemma sub_leftSlot_ne_rightSlot (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) (pinL pinR : Bool) {i : ℕ} (hi : i < sz)
    {u v : Plane} (hL : subLeftSlot ctx pinL pinR i = some u)
    (hR : subRightSlot ctx pinL pinR i = some v) : u ≠ v := by
  have h1 : (subEffCol ctx pinL pinR i).hasL = true := by rw [← sub_leftSlot_isSome ctx pinL pinR hi, hL]; rfl
  have h2 : (subEffCol ctx pinL pinR i).hasR = true := by rw [← sub_rightSlot_isSome ctx pinL pinR hi, hR]; rfl
  have hst2 : ctx.subColState i = .st2 := by
    have hne3 := ctx.sub_colState_ne_st3 hsmall i
    unfold subEffCol at h1 h2; dsimp only at h1 h2
    cases hc : ctx.subColState i with
    | st0 => simp [hc, V10ColState.hasL] at h1
    | st1L => simp [hc, V10ColState.hasR] at h2
    | st1R => simp [hc, V10ColState.hasL] at h1
    | st1X => simp only [hc] at h1 h2; split_ifs at h1 h2 <;> simp [V10ColState.hasL, V10ColState.hasR] at h1 h2
    | st2 => rfl
    | st3 => exact False.elim (hne3 hc)
  have hc2 := (ctx.sub_colState_st2_iff hsmall hi).mp hst2
  have hpair := sub_card_two_eq_pair ctx hi hc2
  have hu : ctx.subLeftPoint i = u := by simpa [subLeftSlot, hi, h1] using hL
  have hv : ctx.subRightPoint i = v := by simpa [subRightSlot, hi, h2] using hR
  rw [← hu, ← hv]; exact hpair.2.2.1

/-- An interior right slot (`1 ≤ i`) or an unpinned `i = 0` right slot is never adjacent to `ivQ (off + i)`. -/
lemma sub_rightSlot_not_prev (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) (pinL pinR : Bool) {i : ℕ} (hi : i < sz)
    (h0ok : i = 0 → pinR = false ∨ (ctx.U ⟨i, hi⟩).card = 2)
    {u : Plane} (hR : subRightSlot ctx pinL pinR i = some u) :
    dist (ivQ C r (off + i)) u ≠ 1 := by
  intro hd
  have hU := sub_rightSlot_mem ctx pinL pinR hi hR
  have hUq := sub_upper_dist_q ctx hU
  have hne_p : u ≠ ivP C r (off + i + 1) := (sub_upper_not_adj_any_p ctx hsmall (by have := ctx.hM; omega) hU).2.symm
  have heq : u = mergedApex C r (off + i) :=
    shared_upper_eq_mergedApex C r ctx.hT (j := off + i) (by have := ctx.hM; omega) hd hUq hne_p
  have hhasR : (subEffCol ctx pinL pinR i).hasR = true := by rw [← sub_rightSlot_isSome ctx pinL pinR hi, hR]; rfl
  have hle2 := ctx.sub_col_card_le_two hsmall ⟨i, hi⟩
  by_cases hc2 : (ctx.U ⟨i, hi⟩).card = 2
  · obtain ⟨A, hA⟩ := ctx.subChosenSpan_exists ⟨i, hi⟩ (Finset.card_pos.mp (by omega))
    have huA : A.s = u := by simpa [subRightSlot, hi, hhasR, SubStripCtx.subRightPoint, hA] using hR
    obtain ⟨_, hqr, htc⟩ := merged_coordinates (C := C) (r := r) (off + i)
    have hτle : ctx.τ ⟨i, by omega⟩ ≤ intConc C r (off + i) := ctx.hτ_le ⟨i, by omega⟩
    have hτ0 := ctx.hτ_nn ⟨i, by omega⟩
    have hτlt := sub_tau_lt_pi_div_three ctx hsmall ⟨i, by omega⟩
    have hconc_le : intConc C r (off + i) ≤ 5 * Real.pi / 6 := by
      have hs := interval_walkAngle_span C r ctx.hT (k₁ := off + i) (k₂ := off + i + 1) (by omega) (by have := ctx.hM; omega)
      rw [intConc_eq_walkAngle_sub]; exact hs.2
    have hrep_t : mergedApex C r (off + i) = ivQ C r (off + i + 1) +
        uVec (walkAngle C (deg3Idx C r) (off + i + 1) + (2 * Real.pi / 3 + intConc C r (off + i))) := by
      have hθ : walkAngle C (deg3Idx C r) (off + i + 1) + (2 * Real.pi / 3 + intConc C r (off + i)) =
          walkAngle C (deg3Idx C r) (off + i) + 2 * Real.pi / 3 := by
        rw [intConc_eq_walkAngle_sub]; ring
      rw [hθ, htc, hqr]; abel
    have hhu : uVec (walkAngle C (deg3Idx C r) (off + i + 1) + A.aR) =
        uVec (walkAngle C (deg3Idx C r) (off + i + 1) + (2 * Real.pi / 3 + intConc C r (off + i))) := by
      have h1 := A.hs_rep; rw [huA, heq, hrep_t] at h1; exact add_left_cancel h1.symm
    have hcos : Real.cos (2 * Real.pi / 3 + intConc C r (off + i) - A.aR) = 1 := by
      have hc := congrArg (fun v : Plane => v 0) hhu
      have hs := congrArg (fun v : Plane => v 1) hhu
      simp only [uVec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at hc hs
      rw [show 2 * Real.pi / 3 + intConc C r (off + i) - A.aR =
          (walkAngle C (deg3Idx C r) (off + i + 1) + (2 * Real.pi / 3 + intConc C r (off + i))) -
          (walkAngle C (deg3Idx C r) (off + i + 1) + A.aR) by ring, Real.cos_sub, hc, hs]
      nlinarith [Real.cos_sq_add_sin_sq (walkAngle C (deg3Idx C r) (off + i + 1) + (2 * Real.pi / 3 + intConc C r (off + i)))]
    have hg := A.gap; rw [hc2] at hg; norm_num at hg
    have haR_hi : A.aR < 2 * Real.pi / 3 := by linarith [A.hL_hi]
    have hdiff_pos : 0 < 2 * Real.pi / 3 + intConc C r (off + i) - A.aR := by linarith
    have hdiff_lt : 2 * Real.pi / 3 + intConc C r (off + i) - A.aR < 2 * Real.pi := by linarith [A.hR0, Real.pi_pos]
    have hne1 : Real.cos (2 * Real.pi / 3 + intConc C r (off + i) - A.aR) < 1 := by
      by_cases hle : 2 * Real.pi / 3 + intConc C r (off + i) - A.aR ≤ Real.pi
      · have h := Real.strictAntiOn_cos ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hdiff_pos.le, hle⟩ hdiff_pos
        simpa [Real.cos_zero] using h
      · have h := Real.strictAntiOn_cos ⟨le_rfl, by linarith [Real.pi_pos]⟩
          ⟨by linarith, by linarith⟩ (show 0 < 2 * Real.pi - (2 * Real.pi / 3 + intConc C r (off + i) - A.aR) by linarith)
        simpa [Real.cos_zero, Real.cos_two_pi_sub] using h
    linarith
  · have hc1 : (ctx.U ⟨i, hi⟩).card = 1 := by
      have hpos := Finset.Nonempty.card_pos ⟨u, hU⟩; omega
    by_cases hi0 : i = 0
    · subst hi0
      have hpR : pinR = false := (h0ok rfl).resolve_right hc2
      have h1r : ctx.subColState 0 = .st1R := by
        unfold subEffCol at hhasR; dsimp only at hhasR
        cases hc : ctx.subColState 0 with
        | st0 => simp [hc, V10ColState.hasR] at hhasR
        | st1L => simp [hc, V10ColState.hasR] at hhasR
        | st1R => rfl
        | st1X => simp only [hc, hpR, Bool.false_eq_true, and_false, false_and, ite_false] at hhasR; split_ifs at hhasR <;> simp [V10ColState.hasR] at hhasR
        | st2 => exact False.elim (hc2 ((ctx.sub_colState_st2_iff hsmall hi).mp hc))
        | st3 => exact False.elim (ctx.sub_colState_ne_st3 hsmall 0 hc)
      have h1r' := (ctx.sub_colState_st1R_iff hi).mp h1r
      have hm1 : MergedAt C r (off + 1) := ctx.sub_merged_of_mem_U hi (Or.inr rfl) h1r'.2.2.2
      have heu2 : u = mergedApex C r (off + 1) := Finset.card_le_one.mp hc1.le _ hU _ h1r'.2.2.2
      have hg : walkAngle C (deg3Idx C r) (off + 2 - 1) - walkAngle C (deg3Idx C r) (off + 2) ≤ Real.pi / 3 := by
        rw [show off + 2 - 1 = off + 1 by omega, ← intConc_eq_walkAngle_sub]
        exact (ctx.sub_merged_conc_lt (i := ⟨0, hi⟩) h1r'.2.2.1 hm1).le
      have hf := interval_q_tApex_dist_gt_one_right C r ctx.hT (j₁ := off) (j₂ := off + 2)
        (by omega) (by have := ctx.hM; omega) hg
      have hEq : mergedApex C r (off + 1) =
          qInt (C.poly.v (intVert C r (off + 2 - 1))) (C.poly.v (intVert C r (off + 2))) +
          qInt (C.poly.v (intVert C r (off + 2))) (C.poly.v (intVert C r (off + 2 + 1))) -
          C.poly.v (intVert C r (off + 2)) := rfl
      rw [heu2, hEq, Nat.add_zero] at hd
      exact hf.2.1 hd
    · have h1l : ctx.subColState i = .st1L :=
        (ctx.sub_colState_st1L_iff hi).mpr ⟨hc1, by omega, heq ▸ hU⟩
      unfold subEffCol at hhasR
      simp [h1l, V10ColState.hasR] at hhasR

/-- An interior left slot (`i + 1 < sz`) or an unpinned `card = 2` / `i ≥ 1` left slot is never
adjacent to `ivQ (off + i + 2)`. -/
lemma sub_leftSlot_not_next (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) (pinL pinR : Bool) {i : ℕ} (hi : i < sz)
    (hlok : i + 1 = sz → i = 0 → pinL = false ∨ (ctx.U ⟨i, hi⟩).card = 2)
    {u : Plane} (hL : subLeftSlot ctx pinL pinR i = some u) :
    dist (ivQ C r (off + i + 2)) u ≠ 1 := by
  intro hd
  have hU := sub_leftSlot_mem ctx pinL pinR hi hL
  have hUq := sub_upper_dist_q ctx hU
  have hne_p : u ≠ ivP C r (off + i + 2) := (sub_upper_not_adj_any_p ctx hsmall (by have := ctx.hM; omega) hU).2.symm
  have heq : u = mergedApex C r (off + i + 1) :=
    shared_upper_eq_mergedApex C r ctx.hT (j := off + i + 1) (by have := ctx.hM; omega) hUq hd hne_p
  have hhasL : (subEffCol ctx pinL pinR i).hasL = true := by rw [← sub_leftSlot_isSome ctx pinL pinR hi, hL]; rfl
  have hle2 := ctx.sub_col_card_le_two hsmall ⟨i, hi⟩
  by_cases hc2 : (ctx.U ⟨i, hi⟩).card = 2
  · obtain ⟨A, hA⟩ := ctx.subChosenSpan_exists ⟨i, hi⟩ (Finset.card_pos.mp (by omega))
    have huA : A.l = u := by simpa [subLeftSlot, hi, hhasL, SubStripCtx.subLeftPoint, hA] using hL
    obtain ⟨hql, _, htc⟩ := merged_coordinates (C := C) (r := r) (off + i + 1)
    have hτle : ctx.τ ⟨i + 1, by omega⟩ ≤ intConc C r (off + i + 1) := by
      simpa only [Nat.add_assoc] using ctx.hτ_le ⟨i + 1, by omega⟩
    have hτ0 := ctx.hτ_nn ⟨i + 1, by omega⟩
    have hτlt := sub_tau_lt_pi_div_three ctx hsmall ⟨i + 1, by omega⟩
    have hconc_le : intConc C r (off + i + 1) ≤ 5 * Real.pi / 6 := by
      have hs := interval_walkAngle_span C r ctx.hT (k₁ := off + i + 1) (k₂ := off + i + 2) (by omega) (by have := ctx.hM; omega)
      rw [intConc_eq_walkAngle_sub]; exact hs.2
    have hrep_t : mergedApex C r (off + i + 1) = ivQ C r (off + i + 1) +
        uVec (walkAngle C (deg3Idx C r) (off + i + 1) + (Real.pi / 3 - intConc C r (off + i + 1))) := by
      rw [htc, hql, intConc_eq_walkAngle_sub]; congr 2; ring
    have hhu : uVec (walkAngle C (deg3Idx C r) (off + i + 1) + A.aL) =
        uVec (walkAngle C (deg3Idx C r) (off + i + 1) + (Real.pi / 3 - intConc C r (off + i + 1))) := by
      have h1 := A.hl_rep; rw [huA, heq, hrep_t] at h1; exact add_left_cancel h1.symm
    have hcos : Real.cos (A.aL - (Real.pi / 3 - intConc C r (off + i + 1))) = 1 := by
      have hc := congrArg (fun v : Plane => v 0) hhu
      have hs := congrArg (fun v : Plane => v 1) hhu
      simp only [uVec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at hc hs
      rw [show A.aL - (Real.pi / 3 - intConc C r (off + i + 1)) =
          (walkAngle C (deg3Idx C r) (off + i + 1) + A.aL) -
          (walkAngle C (deg3Idx C r) (off + i + 1) + (Real.pi / 3 - intConc C r (off + i + 1))) by ring,
        Real.cos_sub, hc, hs]
      nlinarith [Real.cos_sq_add_sin_sq (walkAngle C (deg3Idx C r) (off + i + 1) + (Real.pi / 3 - intConc C r (off + i + 1)))]
    have hg := A.gap; rw [hc2] at hg; norm_num at hg
    have haL_lo : Real.pi / 3 < A.aL := by linarith [A.hR_lo]
    have hdiff_pos : 0 < A.aL - (Real.pi / 3 - intConc C r (off + i + 1)) := by linarith
    have hdiff_lt : A.aL - (Real.pi / 3 - intConc C r (off + i + 1)) < 2 * Real.pi := by linarith [A.hLpi, Real.pi_pos]
    have hne1 : Real.cos (A.aL - (Real.pi / 3 - intConc C r (off + i + 1))) < 1 := by
      by_cases hle : A.aL - (Real.pi / 3 - intConc C r (off + i + 1)) ≤ Real.pi
      · have h := Real.strictAntiOn_cos ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hdiff_pos.le, hle⟩ hdiff_pos
        simpa [Real.cos_zero] using h
      · have h := Real.strictAntiOn_cos ⟨le_rfl, by linarith [Real.pi_pos]⟩
          ⟨by linarith, by linarith⟩ (show 0 < 2 * Real.pi - (A.aL - (Real.pi / 3 - intConc C r (off + i + 1))) by linarith)
        simpa [Real.cos_zero, Real.cos_two_pi_sub] using h
    linarith
  · have hc1 : (ctx.U ⟨i, hi⟩).card = 1 := by
      have hpos := Finset.Nonempty.card_pos ⟨u, hU⟩; omega
    by_cases hi1 : 1 ≤ i
    · have h1l : ctx.subColState i = .st1L := by
        unfold subEffCol at hhasL; dsimp only at hhasL
        simp only [show i ≠ 0 by omega, false_and, ite_false] at hhasL
        cases hc : ctx.subColState i with
        | st0 => simp [hc, V10ColState.hasL] at hhasL
        | st1L => rfl
        | st1R => simp [hc, V10ColState.hasL] at hhasL
        | st1X => simp only [hc] at hhasL; split_ifs at hhasL <;> simp [V10ColState.hasL] at hhasL
        | st2 => exact False.elim (hc2 ((ctx.sub_colState_st2_iff hsmall hi).mp hc))
        | st3 => exact False.elim (ctx.sub_colState_ne_st3 hsmall i hc)
      have h1l' := (ctx.sub_colState_st1L_iff hi).mp h1l
      have hmL : MergedAt C r (off + i) := ctx.sub_merged_of_mem_U hi (Or.inl rfl) h1l'.2.2
      have heuL : u = mergedApex C r (off + i) := Finset.card_le_one.mp hc1.le _ hU _ h1l'.2.2
      have hg : walkAngle C (deg3Idx C r) (off + i + 1 - 1) - walkAngle C (deg3Idx C r) (off + i + 1) ≤ Real.pi / 3 := by
        rw [show off + i + 1 - 1 = off + i by omega, ← intConc_eq_walkAngle_sub]
        have hlt := ctx.sub_merged_conc_lt (i := ⟨i - 1, by omega⟩) (show (i - 1) + 1 < sz by omega)
          (by simpa only [show off + (i - 1) + 1 = off + i by omega] using hmL)
        simpa only [show off + (i - 1) + 1 = off + i by omega] using hlt.le
      have hf := interval_q_tApex_dist_gt_one_left C r ctx.hT (j₁ := off + i + 1) (j₂ := off + i + 2)
        (by omega) (by omega) (by have := ctx.hM; omega) hg
      have hEq : mergedApex C r (off + i) =
          qInt (C.poly.v (intVert C r (off + i + 1 - 1))) (C.poly.v (intVert C r (off + i + 1))) +
          qInt (C.poly.v (intVert C r (off + i + 1))) (C.poly.v (intVert C r (off + i + 1 + 1))) -
          C.poly.v (intVert C r (off + i + 1)) := rfl
      rw [heuL, hEq, dist_comm] at hd
      exact hf.2.1 hd
    · have hi0 : i = 0 := by omega
      subst hi0
      by_cases hlt1 : 1 < sz
      · have h1r : ctx.subColState 0 = .st1R :=
          (ctx.sub_colState_st1R_iff hi).mpr ⟨hc1, by simp, hlt1, heq ▸ hU⟩
        unfold subEffCol at hhasL; simp [h1r, V10ColState.hasL] at hhasL
      · have hpL : pinL = false := (hlok (by omega) rfl).resolve_right hc2
        unfold subEffCol at hhasL; dsimp only at hhasL
        cases hc : ctx.subColState 0 with
        | st0 => simp [hc, V10ColState.hasL] at hhasL
        | st1L => exact absurd ((ctx.sub_colState_st1L_iff hi).mp hc).2.1 (by omega)
        | st1R => simp [hc, V10ColState.hasL] at hhasL
        | st1X => simp only [hc, hpL, Bool.false_eq_true, and_false, false_and, ite_false] at hhasL; split_ifs at hhasL <;> simp [V10ColState.hasL] at hhasL
        | st2 => exact hc2 ((ctx.sub_colState_st2_iff hsmall hi).mp hc)
        | st3 => exact ctx.sub_colState_ne_st3 hsmall 0 hc

/-- Any right slot in column `k ≥ i + 2` is separated from `mergedApex C r (off + i + 1)`. -/
lemma sub_rightSlot_far_merged (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) (pinL pinR : Bool) {i k : ℕ}
    (hik : i + 2 ≤ k) (hk : k < sz) (hm : MergedAt C r (off + i + 1))
    (hpinR_ang : k + 1 = sz → pinR = true → (ctx.U ⟨k, hk⟩).card = 1 →
      ∀ w ∈ ctx.U ⟨k, hk⟩, ∃ a : ℝ, 0 < a ∧ a < 2 * Real.pi / 3 ∧
        w = ivQ C r (off + k + 1) + uVec (walkAngle C (deg3Idx C r) (off + k + 1) + a))
    {u : Plane} (hR : subRightSlot ctx pinL pinR k = some u) :
    dist (mergedApex C r (off + i + 1)) u ≠ 1 ∧ mergedApex C r (off + i + 1) ≠ u := by
  have hU := sub_rightSlot_mem ctx pinL pinR hk hR
  have hhasR : (subEffCol ctx pinL pinR k).hasR = true := by rw [← sub_rightSlot_isSome ctx pinL pinR hk, hR]; rfl
  have hle2 := ctx.sub_col_card_le_two hsmall ⟨k, hk⟩
  by_cases hc2 : (ctx.U ⟨k, hk⟩).card = 2
  · obtain ⟨A, hA⟩ := ctx.subChosenSpan_exists ⟨k, hk⟩ (Finset.card_pos.mp (by omega))
    have huA : A.s = u := by simpa [subRightSlot, hk, hhasR, SubStripCtx.subRightPoint, hA] using hR
    have hg := A.gap; rw [hc2] at hg; norm_num at hg
    have hτ0 := sub_tau_lt_pi_div_three ctx hsmall ⟨k, by omega⟩
    have hτ1 := sub_tau_lt_pi_div_three ctx hsmall ⟨k + 1, by omega⟩
    have hgt := sub_merged_far_right_flank ctx hik hk hm
      (a := A.aR) (by linarith [A.hR_lo]) (by linarith [A.hL_hi]) (huA ▸ A.hs_rep)
    exact ⟨ne_of_gt hgt, fun h => by rw [h, dist_self] at hgt; linarith⟩
  · have hc1 : (ctx.U ⟨k, hk⟩).card = 1 := by
      have hpos := Finset.Nonempty.card_pos ⟨u, hU⟩; omega
    by_cases hlast : k + 1 = sz
    · have hpR : pinR = true := by
        unfold subEffCol at hhasR; dsimp only at hhasR
        cases hc : ctx.subColState k with
        | st0 => simp [hc, V10ColState.hasR] at hhasR
        | st1L => simp [hc, V10ColState.hasR] at hhasR
        | st1R => exact absurd ((ctx.sub_colState_st1R_iff hk).mp hc).2.2.1 (by omega)
        | st1X =>
          simp only [hc] at hhasR
          cases hpL' : pinL <;> cases hpR' : pinR <;> simp [hpL', hpR', show k ≠ 0 by omega, V10ColState.hasR] at hhasR ⊢
        | st2 => exact False.elim (hc2 ((ctx.sub_colState_st2_iff hsmall hk).mp hc))
        | st3 => exact False.elim (ctx.sub_colState_ne_st3 hsmall k hc)
      obtain ⟨a, ha0, hahi, hrep⟩ := hpinR_ang hlast hpR hc1 u hU
      have hgt := sub_merged_far_right_flank ctx hik hk hm ha0 hahi hrep
      exact ⟨ne_of_gt hgt, fun h => by rw [h, dist_self] at hgt; linarith⟩
    · have h1r : ctx.subColState k = .st1R := by
        unfold subEffCol at hhasR; dsimp only at hhasR
        simp only [show k ≠ 0 by omega, hlast, false_and, ite_false] at hhasR
        cases hc : ctx.subColState k with
        | st0 => simp [hc, V10ColState.hasR] at hhasR
        | st1L => simp [hc, V10ColState.hasR] at hhasR
        | st1R => rfl
        | st1X => simp [hc, V10ColState.hasR] at hhasR
        | st2 => exact False.elim (hc2 ((ctx.sub_colState_st2_iff hsmall hk).mp hc))
        | st3 => exact False.elim (ctx.sub_colState_ne_st3 hsmall k hc)
      have h1r' := (ctx.sub_colState_st1R_iff hk).mp h1r
      have hmK : MergedAt C r (off + k + 1) := ctx.sub_merged_of_mem_U hk (Or.inr rfl) h1r'.2.2.2
      have heu : u = mergedApex C r (off + k + 1) := Finset.card_le_one.mp hc1.le _ hU _ h1r'.2.2.2
      rw [heu]
      exact sub_merged_far_merged ctx hik h1r'.2.2.1 hm hmK

lemma sub_entryPending_upper (ctx : SubStripCtx C r off sz) (pinL pinR : Bool) {u : Plane}
    (hu : u ∈ subEntryPending ctx pinL pinR) :
    ∃ i : Fin sz, u ∈ subSlotSet ctx pinL pinR i.val ∧ u ∈ ctx.U i := by
  classical
  have h1 := (Finset.mem_sdiff.mp hu).1
  obtain ⟨i, hi, hmem⟩ := Finset.mem_biUnion.mp h1
  have hlt : i < sz := Finset.mem_range.mp hi
  rw [dite_eq_left hlt] at hmem
  exact ⟨⟨i, hlt⟩, (Finset.mem_inter.mp hmem).1, (Finset.mem_inter.mp hmem).2⟩

lemma sub_entryPending_mem_X (ctx : SubStripCtx C r off sz) (pinL pinR : Bool) :
    subEntryPending ctx pinL pinR ⊆ M.X := by
  intro u hu
  obtain ⟨i, _, hU⟩ := sub_entryPending_upper ctx pinL pinR hu
  exact sub_upper_mem_X ctx hU

lemma sub_pendingFrom_subset (ctx : SubStripCtx C r off sz) (pinL pinR : Bool) (k : ℕ) :
    subPendingFrom ctx pinL pinR k ⊆ subEntryPending ctx pinL pinR :=
  Finset.filter_subset _ _

lemma sub_pendingFrom_antitone (ctx : SubStripCtx C r off sz) (pinL pinR : Bool) {k₁ k₂ : ℕ}
    (h12 : k₁ ≤ k₂) :
    subPendingFrom ctx pinL pinR k₂ ⊆ subPendingFrom ctx pinL pinR k₁ := by
  classical
  intro u hu
  obtain ⟨hE, hnot⟩ := Finset.mem_filter.mp hu
  exact Finset.mem_filter.mpr ⟨hE, fun i hi hik => hnot i hi (by omega)⟩

lemma sub_pendingFrom_end_empty (ctx : SubStripCtx C r off sz) (pinL pinR : Bool) (hsz : 1 ≤ sz) :
    subPendingFrom ctx pinL pinR (sz - 1) = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro u hu
  obtain ⟨hE, hnot⟩ := Finset.mem_filter.mp hu
  obtain ⟨i, _, hU⟩ := sub_entryPending_upper ctx pinL pinR hE
  exact hnot i.val i.isLt (by omega) hU

lemma sub_pendingFrom_upper_ge (ctx : SubStripCtx C r off sz) (pinL pinR : Bool) {k : ℕ}
    {u : Plane} (hu : u ∈ subPendingFrom ctx pinL pinR k) :
    ∃ i : Fin sz, k < i.val ∧ u ∈ subSlotSet ctx pinL pinR i.val ∧ u ∈ ctx.U i := by
  classical
  obtain ⟨hE, hnot⟩ := Finset.mem_filter.mp hu
  obtain ⟨i, hs, hU⟩ := sub_entryPending_upper ctx pinL pinR hE
  have hgt : k < i.val := by
    by_contra hle; exact hnot i.val i.isLt (by omega) hU
  exact ⟨i, hgt, hs, hU⟩

lemma sub_entryPending_upper_slots (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) (pinL pinR : Bool) {i : Fin sz} {u : Plane}
    (hu : u ∈ subEntryPending ctx pinL pinR) (hU : u ∈ ctx.U i) :
    u ∈ subSlotSet ctx pinL pinR i.val := by
  obtain ⟨j, hs, hUj⟩ := sub_entryPending_upper ctx pinL pinR hu
  by_cases hij : j.val = i.val
  · rwa [← hij]
  by_cases hgap1 : j.val + 2 ≤ i.val
  · exact False.elim (Finset.disjoint_left.mp (sub_upper_disjoint_of_gap ctx hsmall hgap1) hUj hU)
  by_cases hgap2 : i.val + 2 ≤ j.val
  · exact False.elim (Finset.disjoint_left.mp (sub_upper_disjoint_of_gap ctx hsmall hgap2) hU hUj)
  have hadj : j.val + 1 = i.val ∨ i.val + 1 = j.val := by omega
  rcases hadj with h1 | h2
  · have hUi : u ∈ ctx.U ⟨j.val + 1, by omega⟩ := by
      rwa [show (⟨j.val + 1, by omega⟩ : Fin sz) = i from Fin.ext h1]
    have hsh := ctx.sub_upper_shared_eq (i := j) (by omega) hUj hUi
    have hL := sub_leftSlot_merge ctx hsmall pinL pinR (i := j.val) (by omega) hsh.2
    rw [show j.val + 1 = i.val from h1] at hL
    exact mem_insOpt_se.mpr (Or.inl (hL.trans (congrArg some hsh.1.symm)))
  · have hUj' : u ∈ ctx.U ⟨i.val + 1, by omega⟩ := by
      rwa [show (⟨i.val + 1, by omega⟩ : Fin sz) = j from Fin.ext h2]
    have hsh := ctx.sub_upper_shared_eq (i := i) (by omega) hU hUj'
    have hR := sub_rightSlot_merge ctx hsmall pinL pinR (i := i.val) (by omega) hsh.2
    exact mem_insOpt_se.mpr (Or.inr (mem_insOpt_se.mpr (Or.inl (hR.trans (congrArg some hsh.1.symm)))))

lemma sub_rightSlot_mem_entryPending (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) (pinL pinR : Bool) {i : ℕ} (hi : i < sz)
    {u : Plane} (hu : subRightSlot ctx pinL pinR i = some u) :
    u ∈ subEntryPending ctx pinL pinR := by
  classical
  have hU := sub_rightSlot_mem ctx pinL pinR hi hu
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, ?_⟩, ?_⟩
  · rw [dite_eq_left hi]
    exact Finset.mem_inter.mpr ⟨mem_insOpt_se.mpr (Or.inr (mem_insOpt_se.mpr (Or.inl hu))), hU⟩
  · intro hL
    rcases mem_insOpt_se.mp hL with hL0 | h0
    · by_cases hi0 : i = 0
      · subst hi0; exact sub_leftSlot_ne_rightSlot ctx hsmall pinL pinR hi hL0 hu rfl
      by_cases hi1 : i = 1
      · subst hi1
        have hU0 := sub_leftSlot_mem ctx pinL pinR (by omega) hL0
        have hd0 : dist (ivQ C r (off + 1)) u = 1 := by
          simpa only [Nat.add_zero] using sub_upper_dist_q ctx hU0
        exact sub_rightSlot_not_prev ctx hsmall pinL pinR hi (fun h => by omega) hu hd0
      · have hU0 := sub_leftSlot_mem ctx pinL pinR (by omega) hL0
        exact Finset.disjoint_left.mp (sub_upper_disjoint_of_gap ctx hsmall (i₁ := ⟨0, by omega⟩) (i₂ := ⟨i, hi⟩) (show 0 + 2 ≤ i by omega)) hU0 hU
    · exact Finset.notMem_empty _ h0

lemma sub_leftSlot_mem_entryPending (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) (pinL pinR : Bool) {i : ℕ} (hi1 : 1 ≤ i) (hi : i < sz)
    {u : Plane} (hu : subLeftSlot ctx pinL pinR i = some u) :
    u ∈ subEntryPending ctx pinL pinR := by
  classical
  have hU := sub_leftSlot_mem ctx pinL pinR hi hu
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, ?_⟩, ?_⟩
  · rw [dite_eq_left hi]
    exact Finset.mem_inter.mpr ⟨mem_insOpt_se.mpr (Or.inl hu), hU⟩
  · intro hL
    rcases mem_insOpt_se.mp hL with hL0 | h0
    · by_cases hi1' : i = 1
      · subst hi1'
        exact sub_leftSlot_not_next ctx hsmall pinL pinR (i := 0) (by omega) (fun h _ => by omega) hL0
          (by simpa only [show off + 0 + 2 = off + 1 + 1 by omega] using sub_upper_dist_q ctx hU)
      · have hU0 := sub_leftSlot_mem ctx pinL pinR (by omega) hL0
        exact Finset.disjoint_left.mp (sub_upper_disjoint_of_gap ctx hsmall (i₁ := ⟨0, by omega⟩) (i₂ := ⟨i, hi⟩) (show 0 + 2 ≤ i by omega)) hU0 hU
    · exact Finset.notMem_empty _ h0

lemma sub_entryPending_diff_init (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) (pinL pinR : Bool) (hsz : 1 ≤ sz)
    {u : Plane} (hu : u ∈ subEntryPending ctx pinL pinR)
    (hnot : u ∉ subPendingFrom ctx pinL pinR 0) :
    subRightSlot ctx pinL pinR 0 = some u := by
  classical
  have hU0 : u ∈ ctx.U ⟨0, hsz⟩ := by
    by_contra hn; apply hnot
    refine Finset.mem_filter.mpr ⟨hu, fun i hi hi0 => ?_⟩
    have h0 : i = 0 := by omega
    subst h0; exact hn
  have hslot := sub_entryPending_upper_slots ctx hsmall pinL pinR (i := ⟨0, hsz⟩) hu hU0
  rcases mem_insOpt_se.mp hslot with hL | hR
  · exact False.elim ((Finset.mem_sdiff.mp hu).2 (mem_insOpt_se.mpr (Or.inl hL)))
  · rcases mem_insOpt_se.mp hR with hR | h0
    · exact hR
    · exact False.elim (Finset.notMem_empty _ h0)

lemma sub_pendingFrom_diff_step (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) (pinL pinR : Bool) {k : ℕ} (hk : k + 1 < sz)
    {u : Plane} (hu : u ∈ subPendingFrom ctx pinL pinR k)
    (hnot : u ∉ subPendingFrom ctx pinL pinR (k + 1)) :
    u ∈ subSlotSet ctx pinL pinR (k + 1) ∧ u ∈ ctx.U ⟨k + 1, hk⟩ := by
  classical
  obtain ⟨hE, hnotK⟩ := Finset.mem_filter.mp hu
  have hU : u ∈ ctx.U ⟨k + 1, hk⟩ := by
    by_contra hn; apply hnot
    refine Finset.mem_filter.mpr ⟨hE, fun i hi hik1 => ?_⟩
    by_cases he : i = k + 1
    · subst he; exact hn
    · exact hnotK i hi (by omega)
  exact ⟨sub_entryPending_upper_slots ctx hsmall pinL pinR (i := ⟨k + 1, hk⟩) hE hU, hU⟩

lemma sub_leftSlot_mem_pendingFrom (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) (pinL pinR : Bool) {k i : ℕ}
    (hki : k < i) (hi : i < sz) (hnm : k + 1 = i → ¬ MergedAt C r (off + k + 1))
    {u : Plane} (hu : subLeftSlot ctx pinL pinR i = some u) :
    u ∈ subPendingFrom ctx pinL pinR k := by
  classical
  have hU := sub_leftSlot_mem ctx pinL pinR hi hu
  refine Finset.mem_filter.mpr ⟨sub_leftSlot_mem_entryPending ctx hsmall pinL pinR (by omega) hi hu,
    fun j hj hjk hUj => ?_⟩
  by_cases hgap : j + 2 ≤ i
  · exact Finset.disjoint_left.mp (sub_upper_disjoint_of_gap ctx hsmall (i₁ := ⟨j, hj⟩) (i₂ := ⟨i, hi⟩) hgap) hUj hU
  · have hj_eq : j = k ∧ k + 1 = i := by omega
    have hUi : u ∈ ctx.U ⟨j + 1, by omega⟩ := by
      rwa [show (⟨j + 1, by omega⟩ : Fin sz) = ⟨i, hi⟩ from Fin.ext (show j + 1 = i by omega)]
    have hsh := ctx.sub_upper_shared_eq (i := ⟨j, hj⟩) (show j + 1 < sz by omega) hUj hUi
    exact hnm hj_eq.2 (hj_eq.1 ▸ hsh.2)

lemma sub_rightSlot_mem_pendingFrom (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) (pinL pinR : Bool) {k i : ℕ}
    (hki : k < i) (hi : i < sz) {u : Plane} (hu : subRightSlot ctx pinL pinR i = some u) :
    u ∈ subPendingFrom ctx pinL pinR k := by
  classical
  have hU := sub_rightSlot_mem ctx pinL pinR hi hu
  refine Finset.mem_filter.mpr ⟨sub_rightSlot_mem_entryPending ctx hsmall pinL pinR hi hu,
    fun j hj hjk hUj => ?_⟩
  by_cases hgap : j + 2 ≤ i
  · exact Finset.disjoint_left.mp (sub_upper_disjoint_of_gap ctx hsmall (i₁ := ⟨j, hj⟩) (i₂ := ⟨i, hi⟩) hgap) hUj hU
  · have hji : j + 1 = i := by omega
    exact sub_rightSlot_not_prev ctx hsmall pinL pinR hi (fun h => by omega) hu
      (by simpa only [show off + i = off + j + 1 by omega] using sub_upper_dist_q ctx hUj)

/-! ### Part 3.2: `SubProcessedAt`, `SubEntrySep`, `SubRunReady`, `SubRunWxSep`, `SubRunUSep`, `SubRunWinInv` -/

/-- Exact provenance of every processed vertex in a `SubStripCtx` run at column `k < sz`. -/
def SubProcessedAt (_ctx : SubStripCtx C r off sz) (anchor : Finset Plane) (k : ℕ) (x : Plane) : Prop :=
  x ∈ anchor ∨
  (∃ i ≤ k, x = ivP C r (off + i + 1) ∨ x = ivQ C r (off + i + 1)) ∨
  (∃ i, i < k ∧ MergedAt C r (off + i + 1) ∧ x = mergedApex C r (off + i + 1))

lemma subProcessedAt_mono (ctx : SubStripCtx C r off sz) {anchor : Finset Plane} {k₁ k₂ : ℕ}
    (h12 : k₁ ≤ k₂) {x : Plane} (hx : SubProcessedAt ctx anchor k₁ x) :
    SubProcessedAt ctx anchor k₂ x := by
  rcases hx with hA | ⟨i, hi, hPQ⟩ | ⟨i, hi, hm, ht⟩
  · exact Or.inl hA
  · exact Or.inr (Or.inl ⟨i, by omega, hPQ⟩)
  · exact Or.inr (Or.inr ⟨i, by omega, hm, ht⟩)

/-- Separation of the incoming `anchor` processed set from future columns of `ctx` up to `E`. -/
structure SubEntrySep (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (E : ℕ)
    (ctx : SubStripCtx C r off sz) (pinL pinR : Bool) (anchor : Finset Plane) : Prop where
  hp : ∀ j, off + 2 ≤ j → j ≤ E → ∀ x ∈ anchor, x ≠ ivP C r j ∧ dist x (ivP C r j) ≠ 1
  hq : ∀ j, off + 2 ≤ j → j < E → isTriEdge M.X C (intVert C r j) →
    ∀ x ∈ anchor, x ≠ ivQ C r j ∧ dist x (ivQ C r j) ≠ 1
  ht : ∀ k, k + 1 < sz → MergedAt C r (off + k + 1) →
    ∀ x ∈ anchor, dist x (mergedApex C r (off + k + 1)) ≠ 1
  hpend_fresh : ∀ u ∈ subEntryPending ctx pinL pinR, u ∉ anchor
  hr0_fresh : ∀ u, subLeftSlot ctx pinL pinR 0 = some u → u ∉ anchor

/-- Structural layout and prepayment readiness for a `RunFrontier` at column `k < sz` of `ctx`. -/
structure SubRunReady (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (ctx : SubStripCtx C r off sz) (pinL pinR : Bool)
    (anchor base : Finset Plane) (k : ℕ) (F : RunFrontier M) : Prop where
  hk : k < sz
  hanchor : anchor ⊆ base
  hbase : base ⊆ F.proc
  hproc : ∀ x ∈ F.proc, SubProcessedAt ctx anchor k x
  hp : F.pPrev = ivP C r (off + k + 1)
  hq : F.qPrev = ivQ C r (off + k + 1)
  ht : F.tPrev = if k = 0 then none else subColMerged ctx (k - 1)
  hs : F.sPrev = if k = 0 then none else subColRightOpen ctx pinL pinR (k - 1)
  hr : F.rCur = if k = 0 then subLeftSlot ctx pinL pinR 0 else subColLeftOpen ctx pinL pinR (k - 1)
  hrn : F.rNext = if 1 ≤ k ∧ (ctx.subRouteAt (k - 1)).uR = true then subLeftSlot ctx pinL pinR (k + 1) else none
  ht_not_ch : ∀ t, F.tPrev = some t → t ∉ F.charged
  hpending_not_ch : ∀ u ∈ subPendingFrom ctx pinL pinR k, u ∉ F.charged
  hright_not_ch : ∀ u, subRightSlot ctx pinL pinR k = some u → u ∉ F.charged
  hmerged_in_base : ∀ i, i < k → MergedAt C r (off + i + 1) → mergedApex C r (off + i + 1) ∈ base

/-- Separation of `Wx` from a `SubStripCtx` run up to column `E`. -/
structure SubRunWxSep (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (ctx : SubStripCtx C r off sz) (E : ℕ) (Wx : Finset Plane) : Prop where
  hp : ∀ y ∈ Wx, ∀ j, off + 1 ≤ j → j ≤ E → ivP C r j ≠ y
  hq : ∀ y ∈ Wx, ∀ j, off + 1 ≤ j → j + 2 ≤ E → isTriEdge M.X C (intVert C r j) →
    dist (ivQ C r j) y ≠ 1 ∧ ivQ C r j ≠ y
  ht : ∀ y ∈ Wx, ∀ k, k + 1 < sz → MergedAt C r (off + k + 1) →
    dist (mergedApex C r (off + k + 1)) y ≠ 1 ∧ mergedApex C r (off + k + 1) ≠ y

/-- Separation of an arbitrary external reserved set `U` from a `SubStripCtx` run up to `E`. -/
structure SubRunUSep (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (ctx : SubStripCtx C r off sz) (E : ℕ) (U : Finset Plane) : Prop where
  hX : U ⊆ M.X
  hp : ∀ u ∈ U, ∀ j, off + 1 ≤ j → j ≤ E → ivP C r j ≠ u
  hq : ∀ u ∈ U, ∀ j, off + 1 ≤ j → j < E → ivQ C r j ≠ u
  hq_adj : ∀ u ∈ U, ∀ k, k + 1 < sz → dist (ivQ C r (off + k + 1)) u ≠ 1
  ht : ∀ u ∈ U, ∀ k, k + 1 < sz → MergedAt C r (off + k + 1) →
    mergedApex C r (off + k + 1) ≠ u ∧ dist (mergedApex C r (off + k + 1)) u ≠ 1
  hupper : ∀ u ∈ U, ∀ i : Fin sz, u ∉ ctx.U i
  hU_diff : ∀ i : Fin sz, 1 ≤ i.val → v10Upper C r (off + i.val + 1) \ ctx.U i ⊆ U

lemma subRunUSep_empty (ctx : SubStripCtx C r off sz) (E : ℕ)
    (hU_eq : ∀ i : Fin sz, 1 ≤ i.val → ctx.U i = v10Upper C r (off + i.val + 1)) :
    SubRunUSep C r ctx E ∅ :=
  ⟨Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _),
    fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _),
    fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _),
    fun i hi => by rw [hU_eq i hi, Finset.sdiff_self]⟩

/-- Window coverage, complement, closed-vertex charging, and reservation invariant for a `SubStripCtx` run. -/
structure SubRunWinInv (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (ctx : SubStripCtx C r off sz) (pinL pinR : Bool) (E k : ℕ)
    (Wx U anchor : Finset Plane) (F : RunFrontier M) : Prop where
  hk : k < sz
  hE_lo : off + sz + 2 ≤ E
  hE_le : E ≤ intLen C r
  hcov : PrefixPrepay.Coverage C F (intVert C r (off + k + 1)) (subEntryPending ctx pinL pinR)
  hcompl : RunCompl F (Wx ∪ runFutureSet C r E (off + k + 1) ∪ U ∪ subEntryPending ctx pinL pinR)
  hp0_nbs : unitNbs M.X (ivP C r (off + 1)) ⊆
    insert (ivP C r (off + 2)) (insert (ivQ C r (off + 1)) F.charged) ∨ 1 ≤ k
  hq0_anchor : ivQ C r (off + 1) ∉ anchor ∧
    ∀ x ∈ anchor, dist x (ivQ C r (off + 1)) = 1 → x ∈ F.charged
  hWx_ch : ∀ y ∈ Wx, y ∉ F.charged
  hfut_ch : ∀ v ∈ runFutureSet C r E (off + k + 1), v ∉ F.charged
  hU_disj : Disjoint F.proc U
  hU_ch : ∀ u ∈ U, u ∉ F.charged
  hU_def : Disjoint U (runDeferred F)
  hclosed_ch : ∀ x ∈ F.proc, ¬ runIsActive F x → x ∉ anchor → x ∈ F.charged
  hpending_cov : ∀ u ∈ subEntryPending ctx pinL pinR, u ∉ subPendingFrom ctx pinL pinR k →
    u ∈ F.charged ∪ runDeferred F ∪ insOpt (subRightSlot ctx pinL pinR k) ∅

/-- Effective raw frozen state on `ctx`, updating only the column-0 slot label when `pinL = true`
(so `rKm1Op = F.rCur.isSome = true` at step `0` when `pinL = true` and `subColState 0 = .st1X`).
When `pinL = false`, this equals `ctx.subRawState k` for all `k`. -/
noncomputable def subEffRawState (ctx : SubStripCtx C r off sz) (pinL : Bool) : ℕ → FrozenState
  | 0 => { ctx.subRawState 0 with prev := subEffCol ctx pinL false 0 }
  | 1 => { ctx.subRawState 1 with prevPrev := subEffCol ctx pinL false 0 }
  | n + 2 => ctx.subRawState (n + 2)

lemma subEffRawState_false (ctx : SubStripCtx C r off sz) (k : ℕ) :
    subEffRawState ctx false k = ctx.subRawState k := by
  cases k with
  | zero =>
    unfold subEffRawState; simp only [subEffCol, Bool.false_eq_true, and_false, false_and, ite_false]
    have hp := ctx.subRawState_prev 0
    cases h : ctx.subRawState 0
    simp only [h] at hp; rw [hp]
  | succ m =>
    cases m with
    | zero =>
      unfold subEffRawState; simp only [subEffCol, Bool.false_eq_true, and_false, false_and, ite_false]
      have hpp := ctx.subRawState_prevPrev 0
      cases h : ctx.subRawState 1
      simp only [h] at hpp; rw [hpp]
    | succ _ => rfl

/-- `subReadyParams` matches `(ctx.subRawBranch k).params (subEffRawState ctx pinL k)
(subEffCol ctx pinL pinR (k + 1))` whenever `pinL` and `pinR` are not both `true`. -/
lemma subReadyParams_eq_raw (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) {pinL pinR : Bool}
    (hpin : ¬ (pinL = true ∧ pinR = true))
    {anchor base : Finset Plane} {k : ℕ} {F : RunFrontier M}
    (H : SubRunReady C r ctx pinL pinR anchor base k F) (hk1 : k + 1 < sz) :
    subReadyParams ctx pinL pinR k F =
      (ctx.subRawBranch k).params (subEffRawState ctx pinL k) (subEffCol ctx pinL pinR (k + 1)) := by
  have hspec := ctx.subRawBranch_spec hsmall hk1
  have hprev : (subEffRawState ctx pinL k).prev = subEffCol ctx pinL false k := by
    cases k with
    | zero => rfl
    | succ m =>
      cases m with
      | zero =>
        change (ctx.subRawState 1).prev = subEffCol ctx pinL false 1
        rw [ctx.subRawState_prev 1]
        unfold subEffCol; simp
      | succ n =>
        change (ctx.subRawState (n + 2)).prev = subEffCol ctx pinL false (n + 2)
        rw [ctx.subRawState_prev (n + 2)]
        unfold subEffCol; simp
  have hprev_eq_full : subEffCol ctx pinL pinR k = subEffCol ctx pinL false k := by
    cases hpR : pinR with
    | false => rfl
    | true =>
      have hpL : pinL = false := by cases pinL <;> simp_all
      subst hpL; unfold subEffCol; simp [show k + 1 ≠ sz by omega]
  have hne3p : (subEffRawState ctx pinL k).prev ≠ .st3 := by
    rw [hprev]; exact subEffCol_ne_st3 ctx hsmall pinL false k
  have his3p : (subEffRawState ctx pinL k).prev.is3 = false := by
    cases hc : (subEffRawState ctx pinL k).prev <;> simp_all [V10ColState.is3]
  have his3c : (subEffCol ctx pinL pinR (k + 1)).is3 = false := by
    have h := subEffCol_ne_st3 ctx hsmall pinL pinR (k + 1)
    cases hc : subEffCol ctx pinL pinR (k + 1) <;> simp_all [V10ColState.is3]
  have hmerged_eq : (subEffRawState ctx pinL k).merged = (ctx.subRawState k).merged := by
    cases k with | zero => rfl | succ m => cases m <;> rfl
  have htPrev_eq : F.tPrev.isSome = (subEffRawState ctx pinL k).merged := by
    rw [hmerged_eq, H.ht]
    cases k with
    | zero => simp [SubStripCtx.subRawState, frozenInit]
    | succ m =>
      have hm : m + 1 < sz := by omega
      have hsp := ctx.subRawBranch_spec hsmall hm
      have hex := ctx.subRouteAt_exists_iff hm
      change (subColMerged ctx m).isSome =
        (frozenAdvance (ctx.subRawState m) (m + 2) (ctx.subColState (m + 1)) (ctx.subRawBranch m)).merged
      unfold subColMerged frozenAdvance
      have hbud_ex : (ctx.subRawBranch m).budget.exists = true ↔ MergedAt C r (off + m + 1) := by
        have hb : (ctx.subRawBranch m).budget = (ctx.subRouteAt m).budget := congrArg V10Route.budget hsp.2.1
        rw [hb]; exact hex
      by_cases hmA : MergedAt C r (off + m + 1)
      · simp [hmA, hbud_ex.mpr hmA]
      · have hf : (ctx.subRawBranch m).budget.exists = false := by
          cases hb : (ctx.subRawBranch m).budget.exists with
          | false => rfl
          | true => exact False.elim (hmA (hbud_ex.mp hb))
        simp [hmA, hf]
  have hsPrev_eq : F.sPrev.isSome = ((subEffRawState ctx pinL k).prevPrev.hasR && !(subEffRawState ctx pinL k).merged) := by
    rw [H.hs, ← htPrev_eq, H.ht]
    cases k with
    | zero => simp [subEffRawState, SubStripCtx.subRawState, frozenInit, V10ColState.hasR]
    | succ m =>
      have hm : m < sz := by omega
      have hpp : (subEffRawState ctx pinL (m + 1)).prevPrev.hasR = (subEffCol ctx pinL pinR m).hasR := by
        cases m with
        | zero =>
          change (subEffCol ctx pinL false 0).hasR = (subEffCol ctx pinL pinR 0).hasR
          cases hpR : pinR with
          | false => rfl
          | true =>
            have hpL : pinL = false := by cases pinL <;> simp_all
            subst hpL; unfold subEffCol; simp [show 0 + 1 ≠ sz by omega]
        | succ n =>
          change (ctx.subRawState (n + 2)).prevPrev.hasR = (subEffCol ctx pinL pinR (n + 1)).hasR
          rw [ctx.subRawState_prevPrev (n + 1), subEffCol_eq_interior ctx pinL pinR (by omega) (by omega)]
      rw [hpp]
      dsimp only [subColRightOpen, subColMerged]
      by_cases hmA : MergedAt C r (off + m + 1)
      · simp [hmA]
      · simp [hmA, sub_rightSlot_isSome ctx pinL pinR hm]
  have hrCur_eq : F.rCur.isSome = ((subEffRawState ctx pinL k).prev.hasL && !(subEffRawState ctx pinL k).merged) := by
    rw [H.hr, ← htPrev_eq, H.ht, hprev, ← hprev_eq_full]
    cases k with
    | zero =>
      simp only [ite_true, Option.isSome_none, Bool.not_false, Bool.and_true]
      exact sub_leftSlot_isSome ctx pinL pinR (by omega)
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
      dsimp only [subColLeftOpen, subColMerged]
      by_cases hmA : MergedAt C r (off + m + 1)
      · simp [hmA]
      · simp only [hmA, ite_false, Option.isSome_none, Bool.not_false, Bool.and_true]
        exact sub_leftSlot_isSome ctx pinL pinR (by omega)
  have hroute : (ctx.subRawBranch k).route = ctx.subRouteAt k := hspec.2.1
  have hbud : (ctx.subRawBranch k).budget = (ctx.subRouteAt k).budget := congrArg V10Route.budget hroute
  have huS : (ctx.subRawBranch k).uS = (ctx.subRouteAt k).uS := congrArg V10Route.uS hroute
  have huR : (ctx.subRawBranch k).uR = (ctx.subRouteAt k).uR := congrArg V10Route.uR hroute
  have hclose : (ctx.subRawBranch k).closeNow = false := by
    have hc := congrArg V10Route.closeNow hroute
    have hne3c := ctx.sub_colState_ne_st3 hsmall (k + 1)
    have his3c' : (ctx.subColState (k + 1)).is3 = false := by
      cases h : ctx.subColState (k + 1) <;> simp_all [V10ColState.is3]
    change (ctx.subRawBranch k).route.closeNow = false
    rw [hc]; unfold SubStripCtx.subRouteAt
    rw [dite_eq_left hk1]; split_ifs <;> simp [his3c']
  unfold subReadyParams FrozenBranch.params
  rw [htPrev_eq, hsPrev_eq, hrCur_eq, his3p, hprev, ← hprev_eq_full, hbud, huS, huR, hclose]
  simp [V10ColState.sOp, V10ColState.rOp]

/-! ### Part 3.3A: Active Pending Set, Exact Budget/qExt Bounds, Unified Step Advance & Trajectory Induction -/

/-- Active pending set at column `k`: equals `subPendingFrom ctx pinL pinR k`, minus the active
lookahead slot `rNext` when step `k - 1` was a lookahead step (`uR = true`). -/
noncomputable def subActivePending (ctx : SubStripCtx C r off sz) (pinL pinR : Bool) (k : ℕ) : Finset Plane := by
  classical
  exact if 1 ≤ k ∧ (ctx.subRouteAt (k - 1)).uR = true then
    match subLeftSlot ctx pinL pinR (k + 1) with
    | some u => (subPendingFrom ctx pinL pinR k).erase u
    | none => subPendingFrom ctx pinL pinR k
  else subPendingFrom ctx pinL pinR k

lemma subActivePending_zero (ctx : SubStripCtx C r off sz) (pinL pinR : Bool) :
    subActivePending ctx pinL pinR 0 = subPendingFrom ctx pinL pinR 0 := by
  simp [subActivePending]

lemma subActivePending_subset (ctx : SubStripCtx C r off sz) (pinL pinR : Bool) (k : ℕ) :
    subActivePending ctx pinL pinR k ⊆ subPendingFrom ctx pinL pinR k := by
  classical
  unfold subActivePending
  split_ifs
  · cases subLeftSlot ctx pinL pinR (k + 1) with
    | none => exact Finset.Subset.rfl
    | some u => exact Finset.erase_subset _ _
  · exact Finset.Subset.rfl

lemma subActivePending_end (ctx : SubStripCtx C r off sz) (pinL pinR : Bool) (hsz : 1 ≤ sz) :
    subActivePending ctx pinL pinR (sz - 1) = ∅ :=
  Finset.subset_empty.mp (sub_pendingFrom_end_empty ctx pinL pinR hsz ▸
    subActivePending_subset ctx pinL pinR (sz - 1))

lemma subActivePending_step_sub (ctx : SubStripCtx C r off sz) (pinL pinR : Bool)
    {k : ℕ} (hk1 : k + 1 < sz) :
    subActivePending ctx pinL pinR (k + 1) ⊆ subActivePending ctx pinL pinR k := by
  classical
  intro u hu
  have hu1 : u ∈ subPendingFrom ctx pinL pinR (k + 1) := subActivePending_subset ctx pinL pinR (k + 1) hu
  have hu0 : u ∈ subPendingFrom ctx pinL pinR k := sub_pendingFrom_antitone ctx pinL pinR (by omega) hu1
  unfold subActivePending
  split_ifs with hcond
  · cases hL : subLeftSlot ctx pinL pinR (k + 1) with
    | none => exact hu0
    | some r0 =>
      refine Finset.mem_erase.mpr ⟨?_, hu0⟩
      intro heq
      have hU1 := sub_leftSlot_mem ctx pinL pinR hk1 hL
      exact (Finset.mem_filter.mp hu1).2 (k + 1) hk1 le_rfl (heq ▸ hU1)
  · exact hu0

lemma sub_uR_true_spec (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) {k : ℕ} (hk1 : k + 1 < sz)
    (huR : (ctx.subRouteAt k).uR = true) :
    MergedAt C r (off + k + 1) ∧ ctx.subColState k = .st2 ∧ ctx.subColState (k + 1) = .st1L ∧
      k + 2 < sz ∧ ctx.subColState (k + 2) = .st2 ∧
      ((ctx.subMergedExternal ⟨k, by omega⟩ hk1).card ≤ 2 ∨
        dist (mergedApex C r (off + k + 1)) (ctx.subLeftPoint (k + 2)) = 1) := by
  classical
  unfold SubStripCtx.subRouteAt at huR
  rw [dite_eq_left hk1] at huR
  split_ifs at huR with hm h22 h1r h1l
  · have hne3 := ctx.sub_colState_ne_st3 hsmall (k + 2)
    have h2 : ctx.subColState (k + 2) = .st2 := by
      have := h1l.2.2.2; simp [frozenMulti, hne3] at this; exact this
    refine ⟨hm, h1l.1, h1l.2.1, h1l.2.2.1, h2, ?_⟩
    simpa [decide_eq_true_eq] using huR

lemma sub_uS_true_spec (ctx : SubStripCtx C r off sz) {k : ℕ} (hk1 : k + 1 < sz)
    (huS : (ctx.subRouteAt k).uS = true) :
    MergedAt C r (off + k + 1) ∧ ctx.subColState k = .st1R ∧ ctx.subColState (k + 1) = .st2 ∧
      1 ≤ k ∧ ctx.subColState (k - 1) = .st2 ∧
      ((ctx.subMergedExternal ⟨k, by omega⟩ hk1).card ≤ 2 ∨
        dist (mergedApex C r (off + k + 1)) (ctx.subRightPoint (k - 1)) = 1) := by
  classical
  unfold SubStripCtx.subRouteAt at huS
  rw [dite_eq_left hk1] at huS
  split_ifs at huS with hm h22 h1r
  · refine ⟨hm, h1r.1, h1r.2.1, h1r.2.2.1, h1r.2.2.2, ?_⟩
    simpa [decide_eq_true_eq] using huS

lemma sub_st1L_not_merged_next (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) {k : ℕ} (hk1 : k + 1 < sz)
    (h1l : ctx.subColState k = .st1L) : ¬ MergedAt C r (off + k + 1) := by
  intro hm
  have hst := ((ctx.sub_merged_iff_states hsmall hk1).1 hm).1
  rcases hst with h | h <;> simp [h1l] at h

lemma sub_st1R_not_merged_prev (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < sz)
    (h1r : ctx.subColState k = .st1R) : ¬ MergedAt C r (off + k) := by
  intro hm
  have hst := ((ctx.sub_merged_iff_states hsmall (i := k - 1) (by omega)).1
    (by simpa only [show off + (k - 1) + 1 = off + k by omega] using hm)).2
  rw [show k - 1 + 1 = k by omega] at hst
  rcases hst with h | h <;> simp [h1r] at h

/-- Exact merged-apex external-neighbor budget bound (both normal and `uS = false` old-flank discount)
on any `SubStripCtx` with `subConc 0 (sz + 1) < 600 * ddeg`. -/
lemma sub_route_budget_bound (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) {pinL pinR : Bool}
    {E k : ℕ} {Wx U anchor base : Finset Plane} {F : RunFrontier M}
    (H : SubRunReady C r ctx pinL pinR anchor base k F)
    (W : SubRunWinInv C r ctx pinL pinR E k Wx U anchor F)
    (hk1 : k + 1 < sz) (hm : MergedAt C r (off + k + 1)) :
    let t := mergedApex C r (off + k + 1)
    let rNextNext := if (ctx.subRouteAt k).uR then subLeftSlot ctx pinL pinR (k + 2) else none
    let flanks := colFlanks (subColRightOpen ctx pinL pinR k) (subColLeftOpen ctx pinL pinR k) rNextNext
    let A := subActivePending ctx pinL pinR (k + 1)
    (unitNbs M.X t ∩ ((F.charged \ flanks) ∪ A)).card ≤ (ctx.subRouteAt k).budget.value ∧
    ((ctx.subRouteAt k).uS = false → ∀ s, F.sPrev = some s → dist t s = 1 →
      (ctx.subRouteAt k).budget.value = ((ctx.subRouteAt k).budget.value - 1) + 1 ∧
      (unitNbs M.X t ∩ ((F.charged \ flanks) ∪ A)).card ≤ (ctx.subRouteAt k).budget.value - 1) := by
  classical
  intro t rNextNext flanks A
  have hk : k < sz := by omega
  have hD : off + sz + 2 ≤ intLen C r := ctx.hM
  have hst := (ctx.sub_merged_iff_states hsmall hk1).1 hm
  have hsub_ext : unitNbs M.X t ∩ ((F.charged \ flanks) ∪ A) ⊆ ctx.subMergedExternal ⟨k, hk⟩ hk1 := by
    intro v hv
    obtain ⟨hvNb, hvIn⟩ := Finset.mem_inter.mp hv
    have hvNot : v ∉ ({ivQ C r (off + k + 1), ivQ C r (off + k + 2)} ∪ ctx.U ⟨k, hk⟩ ∪ ctx.U ⟨k + 1, hk1⟩) := by
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · intro he; subst he
        rcases Finset.mem_union.mp hvIn with hc | hA
        · exact F.hq_not_ch (H.hq ▸ (Finset.mem_sdiff.mp hc).1)
        · obtain ⟨i, _, _, hUi⟩ := sub_pendingFrom_upper_ge ctx pinL pinR (subActivePending_subset ctx pinL pinR (k + 1) hA)
          exact sub_upper_ne_q ctx hsmall (by omega) hUi rfl
      · intro he; subst he
        rcases Finset.mem_union.mp hvIn with hc | hA
        · exact W.hfut_ch _ (ivQ_mem_runFutureSet C r (by omega) (by have := W.hE_lo; omega)
            (ctx.htri (k + 1) hk1 |> fun h => by simpa only [Nat.add_assoc] using h)) (Finset.mem_sdiff.mp hc).1
        · obtain ⟨i, _, _, hUi⟩ := sub_pendingFrom_upper_ge ctx pinL pinR (subActivePending_subset ctx pinL pinR (k + 1) hA)
          exact sub_upper_ne_q ctx hsmall (by omega) hUi rfl
      · intro hUk
        rcases Finset.mem_union.mp hvIn with hc | hA
        · have hvCh : v ∈ F.charged := (Finset.mem_sdiff.mp hc).1
          have hvt : v ≠ t := fun h => by
            have hd := (Finset.mem_filter.mp hvNb).2; rw [h, dist_self] at hd; norm_num at hd
          rcases hst.1 with h2 | h1r
          · have hc2 := (ctx.sub_colState_st2_iff hsmall hk).mp h2
            have hpair := sub_card_two_eq_pair ctx hk hc2
            have hR := sub_rightSlot_merge ctx hsmall pinL pinR hk1 hm
            have htR : ctx.subRightPoint k = t := by
              have hhasR : (subEffCol ctx pinL pinR k).hasR = true := by unfold subEffCol; simp [h2, V10ColState.hasR]
              simpa [subRightSlot, hk, hhasR] using hR
            have hvL : v = ctx.subLeftPoint k := by
              rw [hpair.2.2.2, htR, Finset.mem_insert, Finset.mem_singleton] at hUk
              exact hUk.resolve_right hvt
            have hLslot : subLeftSlot ctx pinL pinR k = some v := by
              have hhasL : (subEffCol ctx pinL pinR k).hasL = true := by unfold subEffCol; simp [h2, V10ColState.hasL]
              simp [subLeftSlot, hk, hhasL, hvL]
            cases k with
            | zero =>
              exact (F.hr_sub v (by rw [H.hr]; simpa using hLslot)).2.2 hvCh
            | succ m =>
              by_cases hm_prev : MergedAt C r (off + m + 1)
              · have hLprev := sub_leftSlot_merge ctx hsmall pinL pinR (i := m) (by omega) hm_prev
                have hvt_prev : v = mergedApex C r (off + m + 1) := Option.some.inj (hLslot.symm.trans hLprev)
                exact H.ht_not_ch v (by rw [H.ht]; simp [subColMerged, hm_prev, hvt_prev]) hvCh
              · exact (F.hr_sub v (by rw [H.hr]; simp [subColLeftOpen, hm_prev, hLslot])).2.2 hvCh
          · have hc1 := ((ctx.sub_colState_st1R_iff hk).mp h1r).1
            exact hvt (Finset.card_le_one.mp hc1.le _ hUk _ (ctx.hmerge_L ⟨k, hk⟩ hk1 hm))
        · exact (Finset.mem_filter.mp (subActivePending_subset ctx pinL pinR (k + 1) hA)).2 k hk (by omega) hUk
      · intro hUk1
        rcases Finset.mem_union.mp hvIn with hc | hA
        · have hvCh : v ∈ F.charged := (Finset.mem_sdiff.mp hc).1
          have hvt : v ≠ t := fun h => by
            have hd := (Finset.mem_filter.mp hvNb).2; rw [h, dist_self] at hd; norm_num at hd
          rcases hst.2 with h2 | h1l
          · have hc2 := (ctx.sub_colState_st2_iff hsmall hk1).mp h2
            have hpair := sub_card_two_eq_pair ctx hk1 hc2
            have hL := sub_leftSlot_merge ctx hsmall pinL pinR hk1 hm
            have htL : ctx.subLeftPoint (k + 1) = t := by
              have hhasL : (subEffCol ctx pinL pinR (k + 1)).hasL = true := by unfold subEffCol; simp [h2, V10ColState.hasL]
              simpa [subLeftSlot, hk1, hhasL] using hL
            have hvR : v = ctx.subRightPoint (k + 1) := by
              rw [hpair.2.2.2, htL, Finset.mem_insert, Finset.mem_singleton] at hUk1
              exact hUk1.resolve_left hvt
            have hRslot : subRightSlot ctx pinL pinR (k + 1) = some v := by
              have hhasR : (subEffCol ctx pinL pinR (k + 1)).hasR = true := by unfold subEffCol; simp [h2, V10ColState.hasR]
              simp [subRightSlot, hk1, hhasR, hvR]
            exact H.hpending_not_ch v (sub_rightSlot_mem_pendingFrom ctx hsmall pinL pinR (by omega) hk1 hRslot) hvCh
          · have hc1 := ((ctx.sub_colState_st1L_iff hk1).mp h1l).1
            exact hvt (Finset.card_le_one.mp hc1.le _ hUk1 _ (ctx.hmerge_R ⟨k, hk⟩ hk1 hm))
        · exact (Finset.mem_filter.mp (subActivePending_subset ctx pinL pinR (k + 1) hA)).2 (k + 1) hk1 le_rfl hUk1
    exact Finset.mem_sdiff.mpr ⟨hvNb, hvNot⟩
  have hle3 : (ctx.subMergedExternal ⟨k, hk⟩ hk1).card ≤ 3 :=
    (ctx.sub_mergedExternal_le_three (i := ⟨k, hk⟩) hk1 hm).1
  have hs_in_ext : ∀ s, F.sPrev = some s → dist t s = 1 →
      s ∈ ctx.subMergedExternal ⟨k, hk⟩ hk1 ∧ s ∉ (F.charged \ flanks) ∪ A ∧ 1 ≤ k ∧ s ∈ ctx.U ⟨k - 1, by omega⟩ := by
    intro s hs hds
    have hk_pos : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [H.hs] at hs; simp [hk0] at hs
    have hs' : subColRightOpen ctx pinL pinR (k - 1) = some s := by
      rw [H.hs] at hs; simpa [show k ≠ 0 by omega] using hs
    have hnm_prev : ¬ MergedAt C r (off + (k - 1) + 1) := by
      intro hmp; simp [subColRightOpen, hmp] at hs'
    have hR_prev : subRightSlot ctx pinL pinR (k - 1) = some s := by simpa [subColRightOpen, hnm_prev] using hs'
    have hUs : s ∈ ctx.U ⟨k - 1, by omega⟩ := sub_rightSlot_mem ctx pinL pinR (by omega) hR_prev
    have hsExt : s ∈ ctx.subMergedExternal ⟨k, hk⟩ hk1 := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨sub_upper_mem_X ctx hUs, hds⟩, ?_⟩
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨⟨⟨fun h => sub_upper_ne_q ctx hsmall (by omega) hUs h.symm,
        fun h => sub_upper_ne_q ctx hsmall (by omega) hUs h.symm⟩,
        fun hUk => Finset.disjoint_left.mp (ctx.sub_not_merged_disjoint (i := ⟨k - 1, by omega⟩) (by dsimp; omega) hnm_prev) hUs
          (by rwa [show (⟨k - 1 + 1, by omega⟩ : Fin sz) = ⟨k, hk⟩ from Fin.ext (by dsimp; omega)])⟩,
        fun hUk1 => Finset.disjoint_left.mp (sub_upper_disjoint_of_gap ctx hsmall (i₁ := ⟨k - 1, by omega⟩) (i₂ := ⟨k + 1, hk1⟩) (show k - 1 + 2 ≤ k + 1 by omega)) hUs hUk1⟩
    have hsNotIn : s ∉ (F.charged \ flanks) ∪ A := by
      rw [Finset.mem_union]; rintro (hc | hA)
      · exact (F.hs_sub s hs).2.2 (Finset.mem_sdiff.mp hc).1
      · exact (Finset.mem_filter.mp (subActivePending_subset ctx pinL pinR (k + 1) hA)).2 (k - 1) (by omega) (by omega) hUs
    exact ⟨hsExt, hsNotIn, hk_pos, hUs⟩
  have hsub_erase_s : ∀ s, F.sPrev = some s → dist t s = 1 →
      unitNbs M.X t ∩ ((F.charged \ flanks) ∪ A) ⊆ (ctx.subMergedExternal ⟨k, hk⟩ hk1).erase s := by
    intro s hs hds v hv
    have ⟨_, hsNot, _, _⟩ := hs_in_ext s hs hds
    exact Finset.mem_erase.mpr ⟨fun hvs => hsNot (hvs ▸ (Finset.mem_inter.mp hv).2), hsub_ext hv⟩
  have hcard_erase_s : ∀ s, F.sPrev = some s → dist t s = 1 →
      (unitNbs M.X t ∩ ((F.charged \ flanks) ∪ A)).card ≤ (ctx.subMergedExternal ⟨k, hk⟩ hk1).card - 1 := by
    intro s hs hds
    have h1 := Finset.card_le_card (hsub_erase_s s hs hds)
    rw [Finset.card_erase_of_mem (hs_in_ext s hs hds).1] at h1
    exact h1
  unfold SubStripCtx.subRouteAt
  rw [dite_eq_left hk1, ite_eq_left hm]
  by_cases h22 : ctx.subColState k = .st2 ∧ ctx.subColState (k + 1) = .st2
  · rw [ite_eq_left h22]
    have hle2 := ctx.sub_two_bang_le_two hsmall (i := ⟨k, hk⟩) hk1 h22.1 h22.2 hm
    simp only [hle2, ite_true, FrozenBudget.value]
    refine ⟨(Finset.card_le_card hsub_ext).trans hle2, fun _ s hs hds => ⟨trivial, (hcard_erase_s s hs hds).trans (by omega)⟩⟩
  · rw [ite_eq_right h22]
    by_cases h1r : ctx.subColState k = .st1R ∧ ctx.subColState (k + 1) = .st2 ∧
        1 ≤ k ∧ ctx.subColState (k - 1) = .st2
    · rw [ite_eq_left h1r]
      by_cases hstar : (ctx.subMergedExternal ⟨k, hk⟩ hk1).card ≤ 2 ∨ dist t (ctx.subRightPoint (k - 1)) = 1
      · have hdt : decide ((ctx.subMergedExternal ⟨k, hk⟩ hk1).card ≤ 2 ∨
            dist (mergedApex C r (off + k + 1)) (ctx.subRightPoint (k - 1)) = 1) = true :=
          decide_eq_true hstar
        simp only [hdt, ite_true, FrozenBudget.value, Bool.true_eq_false, false_imp_iff, and_true]
        rcases hstar with hle2 | hd_s
        · exact (Finset.card_le_card hsub_ext).trans hle2
        · have hnm_prev := sub_st1R_not_merged_prev ctx hsmall h1r.2.2.1 hk h1r.1
          have hhasR_p : (subEffCol ctx pinL pinR (k - 1)).hasR = true := by
            unfold subEffCol; simp [h1r.2.2.2, V10ColState.hasR]
          have hsPrev : F.sPrev = some (ctx.subRightPoint (k - 1)) := by
            rw [H.hs]; simp [show k ≠ 0 by omega, subColRightOpen,
              show off + (k - 1) + 1 = off + k by omega, hnm_prev, subRightSlot, show k - 1 < sz by omega, hhasR_p]
          exact (hcard_erase_s _ hsPrev hd_s).trans (by omega)
      · have hdf : decide ((ctx.subMergedExternal ⟨k, hk⟩ hk1).card ≤ 2 ∨
            dist (mergedApex C r (off + k + 1)) (ctx.subRightPoint (k - 1)) = 1) = false :=
          decide_eq_false hstar
        simp only [hdf, Bool.false_eq_true, ite_false, FrozenBudget.value]
        refine ⟨(Finset.card_le_card hsub_ext).trans hle3, fun _ s hs hds => ⟨trivial, (hcard_erase_s s hs hds).trans (by omega)⟩⟩
    · rw [ite_eq_right h1r]
      by_cases h1l : ctx.subColState k = .st2 ∧ ctx.subColState (k + 1) = .st1L ∧
          k + 2 < sz ∧ frozenMulti (ctx.subColState (k + 2)) = true
      · rw [ite_eq_left h1l]
        by_cases hstar : (ctx.subMergedExternal ⟨k, hk⟩ hk1).card ≤ 2 ∨ dist t (ctx.subLeftPoint (k + 2)) = 1
        · have hdt : decide ((ctx.subMergedExternal ⟨k, hk⟩ hk1).card ≤ 2 ∨
              dist (mergedApex C r (off + k + 1)) (ctx.subLeftPoint (k + 2)) = 1) = true :=
            decide_eq_true hstar
          have huR_t : (ctx.subRouteAt k).uR = true := by
            unfold SubStripCtx.subRouteAt
            rw [dite_eq_left hk1, ite_eq_left hm, ite_eq_right h22, ite_eq_right h1r, ite_eq_left h1l]
            exact hdt
          simp only [hdt, ite_true, FrozenBudget.value]
          rcases hstar with hle2 | hd_r
          · refine ⟨(Finset.card_le_card hsub_ext).trans hle2, fun _ s hs hds => ⟨trivial, (hcard_erase_s s hs hds).trans (by omega)⟩⟩
          · have hne3_2 := ctx.sub_colState_ne_st3 hsmall (k + 2)
            have hst2_2 : ctx.subColState (k + 2) = .st2 := by
              have := h1l.2.2.2; simp [frozenMulti, hne3_2] at this; exact this
            have hhasL_2 : (subEffCol ctx pinL pinR (k + 2)).hasL = true := by
              unfold subEffCol; simp [hst2_2, V10ColState.hasL]
            have hL2 : subLeftSlot ctx pinL pinR (k + 2) = some (ctx.subLeftPoint (k + 2)) := by
              simp [subLeftSlot, h1l.2.2.1, hhasL_2]
            have hUr : ctx.subLeftPoint (k + 2) ∈ ctx.U ⟨k + 2, h1l.2.2.1⟩ :=
              sub_leftSlot_mem ctx pinL pinR h1l.2.2.1 hL2
            have hnm_next := sub_st1L_not_merged_next ctx hsmall h1l.2.2.1 h1l.2.1
            have hrExt : ctx.subLeftPoint (k + 2) ∈ ctx.subMergedExternal ⟨k, hk⟩ hk1 := by
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨sub_upper_mem_X ctx hUr, hd_r⟩, ?_⟩
              simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
              refine ⟨⟨⟨fun h => sub_upper_ne_q ctx hsmall (by omega) hUr h.symm,
                fun h => sub_upper_ne_q ctx hsmall (by omega) hUr h.symm⟩,
                fun hUk => Finset.disjoint_left.mp (sub_upper_disjoint_of_gap ctx hsmall (i₁ := ⟨k, hk⟩) (i₂ := ⟨k + 2, h1l.2.2.1⟩) (show k + 2 ≤ k + 2 by omega)) hUk hUr⟩,
                fun hUk1 => Finset.disjoint_left.mp (ctx.sub_not_merged_disjoint (i := ⟨k + 1, hk1⟩) (by dsimp; exact h1l.2.2.1) (by simpa only [Nat.add_assoc] using hnm_next)) hUk1 hUr⟩
            have hrNotIn : ctx.subLeftPoint (k + 2) ∉ (F.charged \ flanks) ∪ A := by
              rw [Finset.mem_union]; rintro (hc | hA)
              · exact (Finset.mem_sdiff.mp hc).2 (by
                  simp only [flanks, colFlanks, rNextNext, huR_t, ite_true, hL2, mem_insOpt_se]; tauto)
              · unfold A subActivePending at hA
                simp only [show 1 ≤ k + 1 by omega, Nat.add_sub_cancel, huR_t, and_self, ite_true,
                  show k + 1 + 1 = k + 2 by omega, hL2] at hA
                exact (Finset.mem_erase.mp hA).1 rfl
            refine ⟨?_, fun _ s hs hds => ⟨trivial, ?_⟩⟩
            · have hsub_r : unitNbs M.X t ∩ ((F.charged \ flanks) ∪ A) ⊆
                  (ctx.subMergedExternal ⟨k, hk⟩ hk1).erase (ctx.subLeftPoint (k + 2)) :=
                fun v hv => Finset.mem_erase.mpr ⟨fun hvr => hrNotIn (hvr ▸ (Finset.mem_inter.mp hv).2), hsub_ext hv⟩
              have hc := Finset.card_le_card hsub_r
              rw [Finset.card_erase_of_mem hrExt] at hc; omega
            · have ⟨hsExt, hsNot, hk_pos, hUs⟩ := hs_in_ext s hs hds
              have hne_sr : s ≠ ctx.subLeftPoint (k + 2) := fun he =>
                Finset.disjoint_left.mp (sub_upper_disjoint_of_gap ctx hsmall
                  (i₁ := ⟨k - 1, by omega⟩) (i₂ := ⟨k + 2, h1l.2.2.1⟩) (show k - 1 + 2 ≤ k + 2 by omega)) hUs (he ▸ hUr)
              have hsub_sr : unitNbs M.X t ∩ ((F.charged \ flanks) ∪ A) ⊆
                  ((ctx.subMergedExternal ⟨k, hk⟩ hk1).erase (ctx.subLeftPoint (k + 2))).erase s :=
                fun v hv => Finset.mem_erase.mpr ⟨fun hvs => hsNot (hvs ▸ (Finset.mem_inter.mp hv).2),
                  Finset.mem_erase.mpr ⟨fun hvr => hrNotIn (hvr ▸ (Finset.mem_inter.mp hv).2), hsub_ext hv⟩⟩
              have hc := Finset.card_le_card hsub_sr
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_sr, hsExt⟩),
                  Finset.card_erase_of_mem hrExt] at hc; omega
        · have hdf : decide ((ctx.subMergedExternal ⟨k, hk⟩ hk1).card ≤ 2 ∨
              dist (mergedApex C r (off + k + 1)) (ctx.subLeftPoint (k + 2)) = 1) = false :=
            decide_eq_false hstar
          simp only [hdf, Bool.false_eq_true, ite_false, FrozenBudget.value]
          refine ⟨(Finset.card_le_card hsub_ext).trans hle3, fun _ s hs hds => ⟨trivial, (hcard_erase_s s hs hds).trans (by omega)⟩⟩
      · rw [ite_eq_right h1l]
        simp only [FrozenBudget.value]
        refine ⟨(Finset.card_le_card hsub_ext).trans hle3, fun _ s hs hds => ⟨trivial, (hcard_erase_s s hs hds).trans (by omega)⟩⟩

/-- Exact `qExtK = (subEffCol ... (k + 1)).qExt ∈ {0, 1}` bound at step `k → k + 1`. -/
lemma sub_next_qExt_bound (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) {pinL pinR : Bool}
    {E k : ℕ} {Wx U anchor base : Finset Plane} {F : RunFrontier M}
    (H : SubRunReady C r ctx pinL pinR anchor base k F)
    (W : SubRunWinInv C r ctx pinL pinR E k Wx U anchor F)
    (hU : SubRunUSep C r ctx E U) (hk1 : k + 1 < sz) :
    let rNextNext := if (ctx.subRouteAt k).uR then subLeftSlot ctx pinL pinR (k + 2) else none
    let flanks := colFlanks (subColRightOpen ctx pinL pinR k) (subColLeftOpen ctx pinL pinR k) rNextNext
    (unitNbs M.X (ivQ C r (off + k + 2)) ∩ (F.charged \ flanks)).card ≤
      (subEffCol ctx pinL pinR (k + 1)).qExt := by
  classical
  intro rNextNext flanks
  have hsub_U : unitNbs M.X (ivQ C r (off + k + 2)) ∩ (F.charged \ flanks) ⊆ ctx.U ⟨k + 1, hk1⟩ := by
    intro v hv
    obtain ⟨hvNb, hvSD⟩ := Finset.mem_inter.mp hv
    have hvCh : v ∈ F.charged := (Finset.mem_sdiff.mp hvSD).1
    have hvV10 : v ∈ v10Upper C r (off + (k + 1) + 1) := by
      rw [v10Upper_eq (by omega)]
      refine Finset.mem_sdiff.mpr ⟨by simpa only [show off + (k + 1) + 1 = off + k + 2 by omega] using hvNb, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro he
        exact W.hfut_ch v (he ▸ ivP_mem_runFutureSet C r (E := E) (m := off + k + 1)
          (j := off + (k + 1) + 1) (by omega) (by have := W.hE_lo; omega)) hvCh
      · intro he
        exact W.hfut_ch v (he ▸ ivP_mem_runFutureSet C r (E := E) (m := off + k + 1)
          (j := off + (k + 1) + 1 + 1) (by omega) (by have := W.hE_lo; omega)) hvCh
      · intro he; exact F.hq_not_ch (by rw [H.hq, ← show off + (k + 1) + 1 - 1 = off + k + 1 by omega]; exact he ▸ hvCh)
      · intro he
        have hvX := F.hcharged_sub hvCh
        have hvF : v ∈ runFutureSet C r E (off + k + 1) :=
          (mem_runFutureSet_iff C r E (off + k + 1)).mpr
            ⟨hvX, Or.inr ⟨off + (k + 1) + 1 + 1, by omega, by have := W.hE_lo; omega, he⟩⟩
        exact W.hfut_ch v hvF hvCh
    by_contra hnotU
    have hvInU : v ∈ U := hU.hU_diff ⟨k + 1, hk1⟩ (by dsimp; omega) (Finset.mem_sdiff.mpr ⟨hvV10, hnotU⟩)
    exact W.hU_ch v hvInU hvCh
  have hne3 := subEffCol_ne_st3 ctx hsmall pinL pinR (k + 1)
  have heff_succ : subEffCol ctx pinL pinR (k + 1) =
      if k + 2 = sz ∧ pinR = true ∧ ctx.subColState (k + 1) = .st1X then .st1R else ctx.subColState (k + 1) := by
    unfold subEffCol; simp [show k + 1 + 1 = k + 2 by omega]
  cases hc : subEffCol ctx pinL pinR (k + 1) with
  | st0 =>
    have h0 : ctx.subColState (k + 1) = .st0 := by
      rw [heff_succ] at hc; split_ifs at hc; exact hc
    have hcard0 := (ctx.sub_colState_st0_iff hk1).mp h0
    have := (Finset.card_le_card hsub_U).trans hcard0.le
    simpa [V10ColState.qExt] using this
  | st1X =>
    have h1x : ctx.subColState (k + 1) = .st1X := by
      rw [heff_succ] at hc; split_ifs at hc; exact hc
    have hcard1 := ((ctx.sub_colState_st1X_iff hk1).mp h1x).1
    have := (Finset.card_le_card hsub_U).trans hcard1.le
    simpa [V10ColState.qExt] using this
  | st1L =>
    have h1l : ctx.subColState (k + 1) = .st1L := by
      rw [heff_succ] at hc; split_ifs at hc; exact hc
    have hm := (ctx.sub_merged_iff_states hsmall hk1).2.2 h1l
    have hc1 := ((ctx.sub_colState_st1L_iff hk1).mp h1l).1
    have hmem := ctx.hmerge_R ⟨k, by omega⟩ hk1 hm
    suffices hEmpty : unitNbs M.X (ivQ C r (off + k + 2)) ∩ (F.charged \ flanks) = ∅ by
      simp [hEmpty, V10ColState.qExt]
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    have hvU := hsub_U hv
    have hveq : v = mergedApex C r (off + k + 1) := Finset.card_le_one.mp hc1.le _ hvU _ hmem
    have hR := sub_rightSlot_merge ctx hsmall pinL pinR hk1 hm
    exact H.hright_not_ch v (hveq ▸ hR) (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).2).1
  | st1R =>
    suffices hEmpty : unitNbs M.X (ivQ C r (off + k + 2)) ∩ (F.charged \ flanks) = ∅ by
      simp [hEmpty, V10ColState.qExt]
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    have hvU := hsub_U hv
    have hc1 : (ctx.U ⟨k + 1, hk1⟩).card = 1 := by
      rw [heff_succ] at hc
      split_ifs at hc with h2
      · exact ((ctx.sub_colState_st1X_iff hk1).mp h2.2.2).1
      · exact ((ctx.sub_colState_st1R_iff hk1).mp hc).1
    have hhasR : (subEffCol ctx pinL pinR (k + 1)).hasR = true := by rw [hc]; rfl
    have hR : subRightSlot ctx pinL pinR (k + 1) = some (ctx.subRightPoint (k + 1)) := by
      simp [subRightSlot, hk1, hhasR]
    have hveq : v = ctx.subRightPoint (k + 1) :=
      Finset.card_le_one.mp hc1.le _ hvU _ (sub_rightSlot_mem ctx pinL pinR hk1 hR)
    exact H.hpending_not_ch v (sub_rightSlot_mem_pendingFrom ctx hsmall pinL pinR (by omega) hk1 (hveq ▸ hR))
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).2).1
  | st2 =>
    have h2 : ctx.subColState (k + 1) = .st2 := by
      rw [heff_succ] at hc; split_ifs at hc; exact hc
    have hc2 := (ctx.sub_colState_st2_iff hsmall hk1).mp h2
    have hpair := sub_card_two_eq_pair ctx hk1 hc2
    suffices hEmpty : unitNbs M.X (ivQ C r (off + k + 2)) ∩ (F.charged \ flanks) = ∅ by
      simp [hEmpty, V10ColState.qExt]
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    have hvU := hsub_U hv
    have hvCh := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).2).1
    have hvNfl := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).2).2
    rw [hpair.2.2.2, Finset.mem_insert, Finset.mem_singleton] at hvU
    rcases hvU with rfl | rfl
    · have hL : subLeftSlot ctx pinL pinR (k + 1) = some (ctx.subLeftPoint (k + 1)) := by
        simp [subLeftSlot, hk1, hc, V10ColState.hasL]
      by_cases hm : MergedAt C r (off + k + 1)
      · have hLm := sub_leftSlot_merge ctx hsmall pinL pinR hk1 hm
        have hRm := sub_rightSlot_merge ctx hsmall pinL pinR hk1 hm
        have heq : ctx.subLeftPoint (k + 1) = mergedApex C r (off + k + 1) := Option.some.inj (hL.symm.trans hLm)
        exact H.hright_not_ch _ (heq ▸ hRm) hvCh
      · exact hvNfl (by simp only [flanks, colFlanks, subColLeftOpen, hm, ite_false, hL, mem_insOpt_se]; tauto)
    · have hR : subRightSlot ctx pinL pinR (k + 1) = some (ctx.subRightPoint (k + 1)) := by
        simp [subRightSlot, hk1, hc, V10ColState.hasR]
      exact H.hpending_not_ch _ (sub_rightSlot_mem_pendingFrom ctx hsmall pinL pinR (by omega) hk1 hR) hvCh
  | st3 => exact False.elim (hne3 hc)

/-- Part 1 of `subRunWin_step_advance_core`: coverage and complement transport (`k → k + 1`). -/
private lemma subRunWin_advance_cov_compl (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) {pinL pinR : Bool}
    {E k : ℕ} {Wx U anchor base : Finset Plane} {F G : RunFrontier M}
    (hk1 : k + 1 < sz)
    (H : SubRunReady C r ctx pinL pinR anchor base k F)
    (Esep : SubEntrySep C r E ctx pinL pinR anchor)
    (W : SubRunWinInv C r ctx pinL pinR E k Wx U anchor F)
    (hWx : SubRunWxSep C r ctx E Wx) (hU : SubRunUSep C r ctx E U)
    (hproc : G.proc = colNextProc F (ivP C r (off + k + 2)) (ivQ C r (off + k + 2)) (subColMerged ctx k))
    (hp : G.pPrev = ivP C r (off + k + 2)) (hq : G.qPrev = ivQ C r (off + k + 2))
    (ht : G.tPrev = subColMerged ctx k)
    (hs : G.sPrev = subColRightOpen ctx pinL pinR k)
    (hr : G.rCur = subColLeftOpen ctx pinL pinR k)
    (hrn_upper : ∀ u, G.rNext = some u → ∃ j : Fin sz, k + 2 ≤ j.val ∧ u ∈ ctx.U j)
    (hrNext_carry : ∀ u, F.rNext = some u → G.rCur = some u)
    (hch_sup : ∀ u ∈ colNextCharged F (subColMerged ctx k) false,
      u ∉ colFlanks G.sPrev G.rCur G.rNext → u ∉ subPendingFrom ctx pinL pinR (k + 1) → u ∈ G.charged) :
    PrefixPrepay.Coverage C G (intVert C r (off + k + 2)) (subEntryPending ctx pinL pinR) ∧
    RunCompl G (Wx ∪ runFutureSet C r E (off + k + 2) ∪ U ∪ subEntryPending ctx pinL pinR) := by
  classical
  have hk : k < sz := by omega
  have hE_lo := W.hE_lo
  have hE_le := W.hE_le
  have hsub_proc : F.proc ⊆ G.proc := by
    intro x hx; rw [hproc]; unfold colNextProc
    simp [mem_insOpt_se, hx]
  have hF_to_G : ∀ v, v ∈ F.charged ∪ runDeferred F →
      v ∈ G.charged ∪ runDeferred G ∪ subEntryPending ctx pinL pinR := by
    intro v hv
    by_cases hvE : v ∈ subEntryPending ctx pinL pinR
    · exact Finset.mem_union_right _ hvE
    have hvNotP : v ∉ subPendingFrom ctx pinL pinR (k + 1) :=
      fun h => hvE (sub_pendingFrom_subset ctx pinL pinR (k + 1) h)
    by_cases hvFl : v ∈ colFlanks G.sPrev G.rCur G.rNext
    · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      simp only [colFlanks, mem_insOpt_se] at hvFl
      rcases hvFl with h1 | h2 | h3 | h0
      · exact (mem_deferred (F := G)).mpr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
      · exact (mem_deferred (F := G)).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2)))))
      · exact (mem_deferred (F := G)).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h3)))))
      · exact False.elim (Finset.notMem_empty _ h0)
    · have hvCol : v ∈ colNextCharged F (subColMerged ctx k) false ∨ v ∈ runDeferred G := by
        rcases Finset.mem_union.mp hv with hc | hd
        · exact Or.inl (by unfold colNextCharged; simp [mem_insOpt_se, hc])
        · rcases (mem_deferred (F := F)).mp hd with rfl | rfl | ht0 | hs0 | hr0 | hrn0
          · exact Or.inl (by unfold colNextCharged; simp [mem_insOpt_se])
          · exact Or.inl (by unfold colNextCharged; simp [mem_insOpt_se])
          · exact Or.inl (by unfold colNextCharged; simp [mem_insOpt_se, ht0])
          · exact Or.inl (by unfold colNextCharged; simp [mem_insOpt_se, hs0])
          · exact Or.inl (by unfold colNextCharged; simp [mem_insOpt_se, hr0])
          · exact Or.inr ((mem_deferred (F := G)).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hrNext_carry v hrn0)))))))
      rcases hvCol with hc | hd
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hch_sup v hc hvFl hvNotP))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hd)
  have hnb_pPrev : unitNbs M.X F.pPrev ⊆ G.charged ∪ runDeferred G ∪ subEntryPending ctx pinL pinR := by
    intro v hv
    by_cases hk0 : k = 0
    · subst hk0
      have hp0 := W.hp0_nbs.resolve_right (by omega)
      rw [H.hp, Nat.add_zero] at hv
      have h1 := hp0 hv
      simp only [Finset.mem_insert] at h1
      rcases h1 with rfl | rfl | hch
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_deferred (F := G)).mpr (Or.inl hp.symm)))
      · exact hF_to_G _ (Finset.mem_union_right _ ((mem_deferred (F := F)).mpr (Or.inr (Or.inl H.hq.symm))))
      · exact hF_to_G _ (Finset.mem_union_left _ hch)
    · have hcl := ctx.hclean k (by omega) hk
      have hpv : C.poly.prev (intVert C r (off + k + 1)) = intVert C r (off + k) := by
        exact prev_intVert_succ C r (off + k)
      have hnb' : unitNbs M.X (ivP C r (off + k + 1)) =
          {ivP C r (off + k), ivP C r (off + k + 2), ivQ C r (off + k), ivQ C r (off + k + 1)} := by
        have hh := (OuterChordBridge.deg4_tri_tri_unitNbs C (intVert C r (off + k + 1)) hcl.1
          (by rw [hpv]; exact hcl.2.2) hcl.2.1).2.2.2.2.2.2.2
        rw [hpv, next_intVert] at hh
        simpa only [ivP, ivQ, show off + k + 1 + 1 = off + k + 2 by omega] using hh
      rw [H.hp, hnb'] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · have hp2 : ivP C r (off + k) ∈ F.charged := by
          have hch := W.hcov.hpPrev2_ch; rw [hpv] at hch; exact hch
        exact hF_to_G _ (Finset.mem_union_left _ hp2)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_deferred (F := G)).mpr (Or.inl hp.symm)))
      · have hq_in : ivQ C r (off + k) ∈ F.charged ∪ runDeferred F := by
          by_cases hact : runIsActive F (ivQ C r (off + k))
          · exact Finset.mem_union_right _ (by
              rcases hact with h1 | h1 | h1
              · exact (mem_deferred (F := F)).mpr (Or.inl h1)
              · exact (mem_deferred (F := F)).mpr (Or.inr (Or.inl h1))
              · exact (mem_deferred (F := F)).mpr (Or.inr (Or.inr (Or.inl h1))))
          · by_cases hproc' : ivQ C r (off + k) ∈ F.proc
            · have hna : ivQ C r (off + k) ∉ anchor := by
                by_cases hk1' : k = 1
                · rw [hk1']; exact W.hq0_anchor.1
                · intro hA; exact (Esep.hq (off + k) (by omega) (by omega) hcl.2.2 _ hA).1 rfl
              exact Finset.mem_union_left _ (W.hclosed_ch _ hproc' hact hna)
            · refine W.hcompl _ (ivQ_mem_X C r hcl.2.2) ?_ hproc'
              simp only [Finset.mem_union, not_or]
              refine ⟨⟨⟨fun hW => (hWx.hq _ hW (off + k) (by omega) (by omega) hcl.2.2).2 rfl,
                fun hF => ?_⟩, fun hUu => hU.hq _ hUu (off + k) (by omega) (by omega) rfl⟩,
                fun hE' => ?_⟩
              · rcases ((mem_runFutureSet_iff C r E (off + k + 1)).mp hF).2 with ⟨j, hj1, hj2, he⟩ | ⟨j, hj1, hj2, he⟩
                · exact (interval_p_q_dist_gt_one_left C r ctx.hT (j₁ := off + k) (j₂ := j) (by omega) (by omega)).2.2 he
                · exact (interval_q_q_dist_gt_one C r ctx.hT (j₁ := off + k) (j₂ := j) (by omega) (by omega)).2.2 he
              · obtain ⟨j, _, hUj⟩ := sub_entryPending_upper ctx pinL pinR hE'
                exact sub_upper_ne_q ctx hsmall (by omega) hUj rfl
        exact hF_to_G _ hq_in
      · exact hF_to_G _ (Finset.mem_union_right _ ((mem_deferred (F := F)).mpr (Or.inr (Or.inl H.hq.symm))))
  have hnb_qPrev : unitNbs M.X F.qPrev ⊆ G.charged ∪ runDeferred G ∪ subEntryPending ctx pinL pinR := by
    intro v hv
    have hvX : v ∈ M.X := (Finset.mem_filter.mp hv).1
    have hdv : dist (ivQ C r (off + k + 1)) v = 1 := by rw [← H.hq]; exact (Finset.mem_filter.mp hv).2
    by_cases hvE : v ∈ subEntryPending ctx pinL pinR
    · exact Finset.mem_union_right _ hvE
    by_cases hvW : v ∈ Wx
    · exact False.elim ((hWx.hq v hvW (off + k + 1) (by omega) (by omega) (ctx.htri k (by omega))).1 hdv)
    by_cases hvU : v ∈ U
    · exact False.elim (hU.hq_adj v hvU k hk1 hdv)
    by_cases hvF : v ∈ runFutureSet C r E (off + k + 1)
    · rcases ((mem_runFutureSet_iff C r E (off + k + 1)).mp hvF).2 with ⟨j, hj1, hj2, rfl⟩ | ⟨j, hj1, hj2, rfl⟩
      · by_cases hj : j = off + k + 2
        · subst hj; exact Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_deferred (F := G)).mpr (Or.inl hp.symm)))
        · exact False.elim ((interval_p_q_dist_gt_one_left C r ctx.hT (j₁ := off + k + 1) (j₂ := j) (by omega) (by omega)).2.1 hdv)
      · by_cases hj : j = off + k + 2
        · subst hj; exact Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_deferred (F := G)).mpr (Or.inr (Or.inl hq.symm))))
        · exact False.elim ((interval_q_q_dist_gt_one C r ctx.hT (j₁ := off + k + 1) (j₂ := j) (by omega) (by omega)).2.1 hdv)
    by_cases hvP : v ∈ F.proc
    · by_cases hact : runIsActive F v
      · exact hF_to_G v (Finset.mem_union_right _ (by
          rcases hact with h1 | h1 | h1
          · exact (mem_deferred (F := F)).mpr (Or.inl h1)
          · exact (mem_deferred (F := F)).mpr (Or.inr (Or.inl h1))
          · exact (mem_deferred (F := F)).mpr (Or.inr (Or.inr (Or.inl h1)))))
      · by_cases hvA : v ∈ anchor
        · by_cases hk0 : k = 0
          · subst hk0
            exact hF_to_G v (Finset.mem_union_left _ (W.hq0_anchor.2 v hvA (by rw [dist_comm]; simpa only [Nat.add_zero] using hdv)))
          · exact False.elim ((Esep.hq (off + k + 1) (by omega) (by omega) (ctx.htri k (by omega)) v hvA).2 (by rw [dist_comm]; exact hdv))
        · exact hF_to_G v (Finset.mem_union_left _ (W.hclosed_ch v hvP hact hvA))
    · exact hF_to_G v (W.hcompl v hvX (by simp [hvW, hvF, hvU, hvE]) hvP)
  have hnb_tPrev : ∀ t0, F.tPrev = some t0 →
      unitNbs M.X t0 ⊆ G.charged ∪ runDeferred G ∪ subEntryPending ctx pinL pinR := by
    intro t0 ht0 v hv
    have hk_pos : 1 ≤ k := by by_contra h0; rw [H.ht] at ht0; simp [show k = 0 by omega] at ht0
    have hmt : MergedAt C r (off + (k - 1) + 1) ∧ t0 = mergedApex C r (off + (k - 1) + 1) := by
      rw [H.ht] at ht0; simp only [show k ≠ 0 by omega, ite_false, subColMerged] at ht0
      split_ifs at ht0 with hm
      · exact ⟨hm, (Option.some.inj ht0).symm⟩
    rcases hmt with ⟨hmt, rfl⟩
    have hvX : v ∈ M.X := (Finset.mem_filter.mp hv).1
    have hdv : dist (mergedApex C r (off + (k - 1) + 1)) v = 1 := (Finset.mem_filter.mp hv).2
    by_cases hvE : v ∈ subEntryPending ctx pinL pinR
    · exact Finset.mem_union_right _ hvE
    by_cases hvW : v ∈ Wx
    · exact False.elim ((hWx.ht v hvW (k - 1) (by omega) hmt).1 hdv)
    by_cases hvU : v ∈ U
    · exact False.elim ((hU.ht v hvU (k - 1) (by omega) hmt).2 hdv)
    by_cases hvF : v ∈ runFutureSet C r E (off + k + 1)
    · rcases ((mem_runFutureSet_iff C r E (off + k + 1)).mp hvF).2 with ⟨j, hj1, hj2, rfl⟩ | ⟨j, hj1, hj2, rfl⟩
      · exact False.elim ((sub_merged_far_p ctx hsmall (k := k - 1) (by omega) (by omega) hmt).1 hdv)
      · exact False.elim ((sub_merged_far_q ctx (k := k - 1) (by omega) (by omega) hmt (by omega) (by omega)).1 hdv)
    by_cases hvP : v ∈ F.proc
    · by_cases hact : runIsActive F v
      · exact hF_to_G v (Finset.mem_union_right _ (by
          rcases hact with h1 | h1 | h1
          · exact (mem_deferred (F := F)).mpr (Or.inl h1)
          · exact (mem_deferred (F := F)).mpr (Or.inr (Or.inl h1))
          · exact (mem_deferred (F := F)).mpr (Or.inr (Or.inr (Or.inl h1)))))
      · by_cases hvA : v ∈ anchor
        · exact False.elim (Esep.ht (k - 1) (by omega) hmt v hvA (by rw [dist_comm]; exact hdv))
        · exact hF_to_G v (Finset.mem_union_left _ (W.hclosed_ch v hvP hact hvA))
    · exact hF_to_G v (W.hcompl v hvX (by simp [hvW, hvF, hvU, hvE]) hvP)
  have hcovG : PrefixPrepay.Coverage C G (intVert C r (off + k + 2)) (subEntryPending ctx pinL pinR) := by
    refine ⟨hp, ?_, ?_, ?_⟩
    · rw [prev_intVert_succ]; change ivP C r (off + k + 1) ∈ G.proc; rw [← H.hp]; exact hsub_proc F.hp_mem
    · rw [prev_intVert_succ]; change ivP C r (off + k + 1) ∈ G.charged
      apply hch_sup (ivP C r (off + k + 1)) (by unfold colNextCharged; simp [H.hp, mem_insOpt_se])
      · intro hfl
        simp only [colFlanks, mem_insOpt_se] at hfl
        rcases hfl with h1 | h2 | h3 | h0
        · rw [hs] at h1; simp only [subColRightOpen] at h1; split_ifs at h1
          exact (sub_upper_not_adj_any_p ctx hsmall (by omega) (sub_rightSlot_mem ctx pinL pinR hk h1)).2 rfl
        · rw [hr] at h2; simp only [subColLeftOpen] at h2; split_ifs at h2
          exact (sub_upper_not_adj_any_p ctx hsmall (by omega) (sub_leftSlot_mem ctx pinL pinR hk1 h2)).2 rfl
        · obtain ⟨j, _, hUj⟩ := hrn_upper _ h3
          exact (sub_upper_not_adj_any_p ctx hsmall (by omega) hUj).2 rfl
        · exact Finset.notMem_empty _ h0
      · intro hp'
        obtain ⟨j, _, _, hUj⟩ := sub_pendingFrom_upper_ge ctx pinL pinR hp'
        exact (sub_upper_not_adj_any_p ctx hsmall (by omega) hUj).2 rfl
    · intro x hx hna
      rw [hproc] at hx; simp only [colNextProc, Finset.mem_insert, mem_insOpt_se] at hx
      rcases hx with rfl | rfl | hmt | hxF
      · exact False.elim (hna (Or.inl hp.symm))
      · exact False.elim (hna (Or.inr (Or.inl hq.symm)))
      · exact False.elim (hna (Or.inr (Or.inr (by rw [ht]; exact hmt))))
      · by_cases hactF : runIsActive F x
        · rcases hactF with rfl | rfl | ht0
          · exact hnb_pPrev
          · exact hnb_qPrev
          · exact hnb_tPrev x ht0
        · intro v hv
          rcases Finset.mem_union.mp (W.hcov.hcov_inner x hxF hactF hv) with hcd | hp'
          · exact hF_to_G v hcd
          · exact Finset.mem_union_right _ hp'
  have hcomplG : RunCompl G (Wx ∪ runFutureSet C r E (off + k + 2) ∪ U ∪ subEntryPending ctx pinL pinR) := by
    intro v hvX hvNot hvProc
    have hvNotF : v ∉ Wx ∪ runFutureSet C r E (off + k + 1) ∪ U ∪ subEntryPending ctx pinL pinR := by
      simp only [Finset.mem_union, not_or] at hvNot ⊢
      refine ⟨⟨⟨hvNot.1.1.1, fun hF => ?_⟩, hvNot.1.2⟩, hvNot.2⟩
      rcases ((mem_runFutureSet_iff C r E (off + k + 1)).mp hF).2 with ⟨j, hj1, hj2, rfl⟩ | ⟨j, hj1, hj2, rfl⟩
      · by_cases hj : j = off + k + 2
        · subst hj; exact hvProc (by rw [hproc]; exact Finset.mem_insert_self _ _)
        · exact hvNot.1.1.2 (ivP_mem_runFutureSet C r (by omega) hj2)
      · by_cases hj : j = off + k + 2
        · subst hj; exact hvProc (by rw [hproc]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        · exact hvNot.1.1.2 ((mem_runFutureSet_iff C r E (off + k + 2)).mpr ⟨hvX, Or.inr ⟨j, by omega, hj2, rfl⟩⟩)
    have hcd := W.hcompl v hvX hvNotF (fun h => hvProc (hsub_proc h))
    rcases Finset.mem_union.mp (hF_to_G v hcd) with hcdG | hp'
    · exact hcdG
    · exact False.elim (hvNot (Finset.mem_union_right _ hp'))
  exact ⟨hcovG, hcomplG⟩

/-- Part 2 of `subRunWin_step_advance_core`: `Wx`, future, and `U` disjointness transport (`k → k + 1`). -/
private lemma subRunWin_advance_sep (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) {pinL pinR : Bool}
    {E k : ℕ} {Wx U anchor base : Finset Plane} {F G : RunFrontier M}
    (hk1 : k + 1 < sz)
    (H : SubRunReady C r ctx pinL pinR anchor base k F)
    (W : SubRunWinInv C r ctx pinL pinR E k Wx U anchor F)
    (hWx : SubRunWxSep C r ctx E Wx) (hU : SubRunUSep C r ctx E U)
    (hproc : G.proc = colNextProc F (ivP C r (off + k + 2)) (ivQ C r (off + k + 2)) (subColMerged ctx k))
    (hp : G.pPrev = ivP C r (off + k + 2)) (hq : G.qPrev = ivQ C r (off + k + 2))
    (ht : G.tPrev = subColMerged ctx k)
    (hs : G.sPrev = subColRightOpen ctx pinL pinR k)
    (hr : G.rCur = subColLeftOpen ctx pinL pinR k)
    (hrn_upper : ∀ u, G.rNext = some u → ∃ j : Fin sz, k + 2 ≤ j.val ∧ u ∈ ctx.U j)
    (hch_sub : G.charged ⊆ colNextCharged F (subColMerged ctx k) false) :
    (∀ y ∈ Wx, y ∉ G.charged) ∧
    (∀ v ∈ runFutureSet C r E (off + k + 2), v ∉ G.charged) ∧
    Disjoint G.proc U ∧ (∀ u ∈ U, u ∉ G.charged) ∧ Disjoint U (runDeferred G) := by
  classical
  have hk : k < sz := by omega
  have hE_lo := W.hE_lo
  have hE_le := W.hE_le
  have hnot_in_colNext : ∀ v, v ∉ F.charged → v ≠ ivP C r (off + k + 1) → v ≠ ivQ C r (off + k + 1) →
      (∀ t0, F.tPrev = some t0 → v ≠ t0) → (∀ s0, F.sPrev = some s0 → v ≠ s0) →
      (∀ r0, F.rCur = some r0 → v ≠ r0) → v ∉ G.charged := by
    intro v h1 h2 h3 h4 h5 h6 hc
    have hc' := hch_sub hc
    unfold colNextCharged at hc'
    simp only [Bool.false_eq_true, ite_false, mem_insOpt_se, Finset.mem_insert] at hc'
    rcases hc' with hs0 | hr0 | ht0 | rfl | rfl | hch
    · exact h5 v hs0 rfl
    · exact h6 v hr0 rfl
    · exact h4 v ht0 rfl
    · exact h2 H.hp
    · exact h3 H.hq
    · exact h1 hch
  have hWxG : ∀ y ∈ Wx, y ∉ G.charged := by
    intro y hy
    apply hnot_in_colNext y (W.hWx_ch y hy) (hWx.hp y hy (off + k + 1) (by omega) (by omega)).symm
      (hWx.hq y hy (off + k + 1) (by omega) (by omega) (ctx.htri k (by omega))).2.symm
    · intro t0 ht0
      by_cases hk0 : k = 0
      · rw [H.ht] at ht0; simp [hk0] at ht0
      · rw [H.ht] at ht0; simp only [hk0, ite_false, subColMerged] at ht0; split_ifs at ht0 with hm
        have := Option.some.inj ht0; rw [← this]; exact (hWx.ht y hy (k - 1) (by omega) hm).2.symm
    · intro s0 hs0 he
      by_cases hk0 : k = 0
      · rw [H.hs, ite_eq_left hk0] at hs0; cases hs0
      · rw [H.hs, ite_eq_right hk0] at hs0; unfold subColRightOpen at hs0
        split_ifs at hs0 with hmp
        have hUs := sub_rightSlot_mem ctx pinL pinR (by omega) hs0
        have hdq := sub_upper_dist_q ctx hUs
        dsimp only at hdq
        exact (hWx.hq y hy (off + (k - 1) + 1) (by omega) (by omega) (ctx.htri (k - 1) (by omega))).1 (by rw [he]; exact hdq)
    · intro r0 hr0 he
      by_cases hk0 : k = 0
      · rw [H.hr, ite_eq_left hk0] at hr0
        have hUr := sub_leftSlot_mem ctx pinL pinR (by omega) hr0
        have hdq := sub_upper_dist_q ctx hUr
        dsimp only at hdq; rw [Nat.add_zero] at hdq
        exact (hWx.hq y hy (off + 1) (by omega) (by omega) (by simpa only [Nat.add_zero] using ctx.htri 0 (by omega))).1 (by rw [he]; exact hdq)
      · rw [H.hr, ite_eq_right hk0] at hr0; unfold subColLeftOpen at hr0
        split_ifs at hr0 with hmp
        have hUr := sub_leftSlot_mem ctx pinL pinR (by omega) hr0
        have hdq := sub_upper_dist_q ctx hUr
        dsimp only at hdq
        rw [show off + (k - 1 + 1) + 1 = off + k + 1 by omega] at hdq
        exact (hWx.hq y hy (off + k + 1) (by omega) (by omega) (ctx.htri k (by omega))).1 (by rw [he]; exact hdq)
  have hfutG : ∀ v ∈ runFutureSet C r E (off + k + 2), v ∉ G.charged := by
    intro v hv
    have hvF : v ∈ runFutureSet C r E (off + k + 1) := by
      rcases ((mem_runFutureSet_iff C r E (off + k + 2)).mp hv).2 with ⟨j, hj1, hj2, rfl⟩ | ⟨j, hj1, hj2, rfl⟩
      · exact ivP_mem_runFutureSet C r (by omega) hj2
      · exact (mem_runFutureSet_iff C r E (off + k + 1)).mpr ⟨((mem_runFutureSet_iff C r E (off + k + 2)).mp hv).1, Or.inr ⟨j, by omega, hj2, rfl⟩⟩
    apply hnot_in_colNext v (W.hfut_ch v hvF)
    · rcases ((mem_runFutureSet_iff C r E (off + k + 2)).mp hv).2 with ⟨j, hj1, hj2, rfl⟩ | ⟨j, hj1, hj2, rfl⟩
      · exact (interval_p_p_dist_gt_one C r (j₁ := off + k + 1) (j₂ := j) (by omega) (by omega)).2.2.symm
      · exact (interval_p_q_dist_gt_one_right C r ctx.hT (j₁ := off + k + 1) (j₂ := j) (by omega) (by omega)).2.2.symm
    · rcases ((mem_runFutureSet_iff C r E (off + k + 2)).mp hv).2 with ⟨j, hj1, hj2, rfl⟩ | ⟨j, hj1, hj2, rfl⟩
      · exact (interval_p_q_dist_gt_one_left C r ctx.hT (j₁ := off + k + 1) (j₂ := j) (by omega) (by omega)).2.2.symm
      · exact (interval_q_q_dist_gt_one C r ctx.hT (j₁ := off + k + 1) (j₂ := j) (by omega) (by omega)).2.2.symm
    · intro t0 ht0
      by_cases hk0 : k = 0
      · rw [H.ht] at ht0; simp [hk0] at ht0
      · rw [H.ht] at ht0; simp only [hk0, ite_false, subColMerged] at ht0; split_ifs at ht0 with hm
        have he := Option.some.inj ht0; rw [← he]
        rcases ((mem_runFutureSet_iff C r E (off + k + 2)).mp hv).2 with ⟨j, hj1, hj2, rfl⟩ | ⟨j, hj1, hj2, rfl⟩
        · exact (sub_merged_far_p ctx hsmall (k := k - 1) (by omega) (by omega) hm).2.symm
        · exact (sub_merged_far_q ctx (k := k - 1) (by omega) (by omega) hm (by omega) (by omega)).2.symm
    · intro s0 hs0 he
      by_cases hk0 : k = 0
      · rw [H.hs] at hs0; simp [hk0] at hs0
      · rw [H.hs] at hs0; simp only [hk0, ite_false, subColRightOpen] at hs0; split_ifs at hs0
        have hUs := sub_rightSlot_mem ctx pinL pinR (by omega) hs0
        rcases ((mem_runFutureSet_iff C r E (off + k + 2)).mp hv).2 with ⟨j, hj1, hj2, rfl⟩ | ⟨j, hj1, hj2, rfl⟩
        · exact (sub_upper_not_adj_any_p ctx hsmall (by omega) hUs).2 he
        · exact sub_upper_ne_q ctx hsmall (by omega) hUs he
    · intro r0 hr0 he
      have hUr : ∃ i : Fin sz, r0 ∈ ctx.U i := by
        by_cases hk0 : k = 0
        · rw [H.hr] at hr0; simp only [hk0, ite_true] at hr0; exact ⟨⟨0, by omega⟩, sub_leftSlot_mem ctx pinL pinR (by omega) hr0⟩
        · rw [H.hr] at hr0; simp only [hk0, ite_false, subColLeftOpen] at hr0; split_ifs at hr0
          exact ⟨⟨k - 1 + 1, by omega⟩, sub_leftSlot_mem ctx pinL pinR (by omega) hr0⟩
      obtain ⟨i, hUi⟩ := hUr
      rcases ((mem_runFutureSet_iff C r E (off + k + 2)).mp hv).2 with ⟨j, hj1, hj2, rfl⟩ | ⟨j, hj1, hj2, rfl⟩
      · exact (sub_upper_not_adj_any_p ctx hsmall (by omega) hUi).2 he
      · exact sub_upper_ne_q ctx hsmall (by omega) hUi he
  have hU_disjG : Disjoint G.proc U := by
    refine Finset.disjoint_left.mpr fun x hx hxU => ?_
    rw [hproc] at hx; simp only [colNextProc, Finset.mem_insert, mem_insOpt_se] at hx
    rcases hx with rfl | rfl | hmt | hxF
    · exact hU.hp _ hxU (off + k + 2) (by omega) (by omega) rfl
    · exact hU.hq _ hxU (off + k + 2) (by omega) (by omega) rfl
    · unfold subColMerged at hmt; split_ifs at hmt with hm
      exact (hU.ht _ hxU k hk1 hm).1 (Option.some.inj hmt)
    · exact Finset.disjoint_left.mp W.hU_disj hxF hxU
  have hU_chG : ∀ u ∈ U, u ∉ G.charged := by
    intro u hu
    apply hnot_in_colNext u (W.hU_ch u hu) (hU.hp u hu (off + k + 1) (by omega) (by omega)).symm
      (hU.hq u hu (off + k + 1) (by omega) (by omega)).symm
    · intro t0 ht0
      exact fun he => Finset.disjoint_left.mp W.hU_def hu ((mem_deferred (F := F)).mpr (Or.inr (Or.inr (Or.inl (he ▸ ht0)))))
    · intro s0 hs0
      exact fun he => Finset.disjoint_left.mp W.hU_def hu ((mem_deferred (F := F)).mpr (Or.inr (Or.inr (Or.inr (Or.inl (he ▸ hs0))))))
    · intro r0 hr0
      exact fun he => Finset.disjoint_left.mp W.hU_def hu ((mem_deferred (F := F)).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (he ▸ hr0)))))))
  have hU_defG : Disjoint U (runDeferred G) := by
    refine Finset.disjoint_left.mpr fun u hu hd => ?_
    rcases (mem_deferred (F := G)).mp hd with rfl | rfl | ht0 | hs0 | hr0 | hrn0
    · exact hU.hp _ hu (off + k + 2) (by omega) (by omega) hp.symm
    · exact hU.hq _ hu (off + k + 2) (by omega) (by omega) hq.symm
    · rw [ht] at ht0; unfold subColMerged at ht0; split_ifs at ht0 with hm
      exact (hU.ht _ hu k hk1 hm).1 (Option.some.inj ht0)
    · rw [hs] at hs0; unfold subColRightOpen at hs0; split_ifs at hs0
      exact hU.hupper _ hu ⟨k, hk⟩ (sub_rightSlot_mem ctx pinL pinR hk hs0)
    · rw [hr] at hr0; unfold subColLeftOpen at hr0; split_ifs at hr0
      exact hU.hupper _ hu ⟨k + 1, hk1⟩ (sub_leftSlot_mem ctx pinL pinR hk1 hr0)
    · obtain ⟨j, _, hUj⟩ := hrn_upper _ hrn0
      exact hU.hupper _ hu j hUj
  exact ⟨hWxG, hfutG, hU_disjG, hU_chG, hU_defG⟩

/-- Part 3 of `subRunWin_step_advance_core`: anchor, closed-vertex charging, and pending coverage (`k → k + 1`). -/
private lemma subRunWin_advance_closed_pend (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) {pinL pinR : Bool}
    {E k : ℕ} {Wx U anchor base : Finset Plane} {F G : RunFrontier M}
    (hk1 : k + 1 < sz)
    (H : SubRunReady C r ctx pinL pinR anchor base k F)
    (Esep : SubEntrySep C r E ctx pinL pinR anchor)
    (W : SubRunWinInv C r ctx pinL pinR E k Wx U anchor F)
    (hproc : G.proc = colNextProc F (ivP C r (off + k + 2)) (ivQ C r (off + k + 2)) (subColMerged ctx k))
    (hp : G.pPrev = ivP C r (off + k + 2)) (hq : G.qPrev = ivQ C r (off + k + 2))
    (ht : G.tPrev = subColMerged ctx k)
    (hs : G.sPrev = subColRightOpen ctx pinL pinR k)
    (hr : G.rCur = subColLeftOpen ctx pinL pinR k)
    (hrNext_carry : ∀ u, F.rNext = some u → G.rCur = some u)
    (hch_sup : ∀ u ∈ colNextCharged F (subColMerged ctx k) false,
      u ∉ colFlanks G.sPrev G.rCur G.rNext → u ∉ subPendingFrom ctx pinL pinR (k + 1) → u ∈ G.charged) :
    (ivQ C r (off + 1) ∉ anchor ∧ ∀ x ∈ anchor, dist x (ivQ C r (off + 1)) = 1 → x ∈ G.charged) ∧
    (∀ x ∈ G.proc, ¬ runIsActive G x → x ∉ anchor → x ∈ G.charged) ∧
    (∀ u ∈ subEntryPending ctx pinL pinR, u ∉ subPendingFrom ctx pinL pinR (k + 1) →
      u ∈ G.charged ∪ runDeferred G ∪ insOpt (subRightSlot ctx pinL pinR (k + 1)) ∅) := by
  classical
  have hk : k < sz := by omega
  have hE_lo := W.hE_lo
  have hE_le := W.hE_le
  have hsub_proc : F.proc ⊆ G.proc := by
    intro x hx; rw [hproc]; unfold colNextProc
    simp [mem_insOpt_se, hx]
  have hq0G : ivQ C r (off + 1) ∉ anchor ∧ ∀ x ∈ anchor, dist x (ivQ C r (off + 1)) = 1 → x ∈ G.charged := by
    refine ⟨W.hq0_anchor.1, fun x hxA hdx => ?_⟩
    have hxCh := W.hq0_anchor.2 x hxA hdx
    apply hch_sup x (by unfold colNextCharged; simp [mem_insOpt_se, hxCh])
    · intro hfl; simp only [colFlanks, mem_insOpt_se] at hfl
      rcases hfl with h1 | h2 | h3 | h0
      · rw [hs] at h1; unfold subColRightOpen at h1; split_ifs at h1
        exact Esep.hpend_fresh x (sub_rightSlot_mem_entryPending ctx hsmall pinL pinR hk h1) hxA
      · rw [hr] at h2; unfold subColLeftOpen at h2; split_ifs at h2
        exact Esep.hpend_fresh x (sub_leftSlot_mem_entryPending ctx hsmall pinL pinR (by omega) hk1 h2) hxA
      · exact (G.hrn_sub x h3).2.1 (hsub_proc (H.hbase (H.hanchor hxA)))
      · exact Finset.notMem_empty _ h0
    · intro hp'; exact Esep.hpend_fresh x (sub_pendingFrom_subset ctx pinL pinR (k + 1) hp') hxA
  have hclosedG : ∀ x ∈ G.proc, ¬ runIsActive G x → x ∉ anchor → x ∈ G.charged := by
    intro x hx hna hxa
    have hxF : x ∈ F.proc := by
      rw [hproc] at hx; simp only [colNextProc, Finset.mem_insert, mem_insOpt_se] at hx
      rcases hx with rfl | rfl | hmt | hxF
      · exact False.elim (hna (Or.inl hp.symm))
      · exact False.elim (hna (Or.inr (Or.inl hq.symm)))
      · exact False.elim (hna (Or.inr (Or.inr (by rw [ht]; exact hmt))))
      · exact hxF
    have hxCol : x ∈ colNextCharged F (subColMerged ctx k) false := by
      by_cases hactF : runIsActive F x
      · rcases hactF with rfl | rfl | ht0
        · unfold colNextCharged; simp [mem_insOpt_se]
        · unfold colNextCharged; simp [mem_insOpt_se]
        · unfold colNextCharged; simp [mem_insOpt_se, ht0]
      · unfold colNextCharged; simp [mem_insOpt_se, W.hclosed_ch x hxF hactF hxa]
    apply hch_sup x hxCol
    · intro hfl; simp only [colFlanks, mem_insOpt_se] at hfl
      rcases hfl with h1 | h2 | h3 | h0
      · exact (G.hs_sub x h1).2.1 (hsub_proc hxF)
      · exact (G.hr_sub x h2).2.1 (hsub_proc hxF)
      · exact (G.hrn_sub x h3).2.1 (hsub_proc hxF)
      · exact Finset.notMem_empty _ h0
    · intro hp'
      obtain ⟨j, hj, _, hUj⟩ := sub_pendingFrom_upper_ge ctx pinL pinR hp'
      rcases H.hproc x hxF with hxA | ⟨i, hik, rfl | rfl⟩ | ⟨i, hik, hm, rfl⟩
      · exact hxa hxA
      · exact (sub_upper_not_adj_any_p ctx hsmall (by omega) hUj).2 rfl
      · exact sub_upper_ne_q ctx hsmall (by omega) hUj rfl
      · exact Finset.disjoint_left.mp (sub_upper_disjoint_of_gap ctx hsmall
          (i₁ := ⟨i, by omega⟩) (i₂ := j) (show i + 2 ≤ j.val by omega)) (ctx.hmerge_L ⟨i, by omega⟩ (by dsimp; omega) hm) hUj
  have hpendG : ∀ u ∈ subEntryPending ctx pinL pinR, u ∉ subPendingFrom ctx pinL pinR (k + 1) →
      u ∈ G.charged ∪ runDeferred G ∪ insOpt (subRightSlot ctx pinL pinR (k + 1)) ∅ := by
    intro u hu hnot1
    by_cases hnot0 : u ∉ subPendingFrom ctx pinL pinR k
    · rcases Finset.mem_union.mp (W.hpending_cov u hu hnot0) with hcd | hR
      · by_cases hfl : u ∈ colFlanks G.sPrev G.rCur G.rNext
        · simp only [colFlanks, mem_insOpt_se] at hfl
          rcases hfl with h1 | h2 | h3 | h0
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_deferred (F := G)).mpr (Or.inr (Or.inr (Or.inr (Or.inl h1))))))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_deferred (F := G)).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2)))))))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_deferred (F := G)).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h3)))))))
          · exact False.elim (Finset.notMem_empty _ h0)
        · rcases Finset.mem_union.mp hcd with hc | hd
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hch_sup u (by unfold colNextCharged; simp [mem_insOpt_se, hc]) hfl hnot1))
          · rcases (mem_deferred (F := F)).mp hd with rfl | rfl | ht0 | hs0 | hr0 | hrn0
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hch_sup _ (by unfold colNextCharged; simp [mem_insOpt_se]) hfl hnot1))
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hch_sup _ (by unfold colNextCharged; simp [mem_insOpt_se]) hfl hnot1))
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hch_sup _ (by unfold colNextCharged; simp [mem_insOpt_se, ht0]) hfl hnot1))
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hch_sup _ (by unfold colNextCharged; simp [mem_insOpt_se, hs0]) hfl hnot1))
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hch_sup _ (by unfold colNextCharged; simp [mem_insOpt_se, hr0]) hfl hnot1))
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_deferred (F := G)).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hrNext_carry u hrn0))))))))
      · rcases mem_insOpt_se.mp hR with hR0 | h0
        · by_cases hm : MergedAt C r (off + k + 1)
          · have hRm := sub_rightSlot_merge ctx hsmall pinL pinR hk1 hm
            have heq : u = mergedApex C r (off + k + 1) := Option.some.inj (hR0.symm.trans hRm)
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              ((mem_deferred (F := G)).mpr (Or.inr (Or.inr (Or.inl (by rw [ht]; simp [subColMerged, hm, heq]))))))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              ((mem_deferred (F := G)).mpr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hs]; simp [subColRightOpen, hm, hR0])))))))
        · exact False.elim (Finset.notMem_empty _ h0)
    · push Not at hnot0
      obtain ⟨hslot, _⟩ := sub_pendingFrom_diff_step ctx hsmall pinL pinR hk1 hnot0 hnot1
      rcases mem_insOpt_se.mp hslot with hL1 | hR1
      · by_cases hm : MergedAt C r (off + k + 1)
        · have hLm := sub_leftSlot_merge ctx hsmall pinL pinR hk1 hm
          have heq : u = mergedApex C r (off + k + 1) := Option.some.inj (hL1.symm.trans hLm)
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            ((mem_deferred (F := G)).mpr (Or.inr (Or.inr (Or.inl (by rw [ht]; simp [subColMerged, hm, heq]))))))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            ((mem_deferred (F := G)).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hr]; simp [subColLeftOpen, hm, hL1]))))))))
      · rcases mem_insOpt_se.mp hR1 with hR1 | h0
        · exact Finset.mem_union_right _ (mem_insOpt_se.mpr (Or.inl hR1))
        · exact False.elim (Finset.notMem_empty _ h0)
  exact ⟨hq0G, hclosedG, hpendG⟩

/-- Core window-invariant step transport for `SubStripCtx` runs (`k → k + 1`). -/
private lemma subRunWin_step_advance_core (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) {pinL pinR : Bool}
    {E k : ℕ} {Wx U anchor base : Finset Plane} {F G : RunFrontier M}
    (hk1 : k + 1 < sz)
    (H : SubRunReady C r ctx pinL pinR anchor base k F)
    (Esep : SubEntrySep C r E ctx pinL pinR anchor)
    (W : SubRunWinInv C r ctx pinL pinR E k Wx U anchor F)
    (hWx : SubRunWxSep C r ctx E Wx) (hU : SubRunUSep C r ctx E U)
    (hproc : G.proc = colNextProc F (ivP C r (off + k + 2)) (ivQ C r (off + k + 2)) (subColMerged ctx k))
    (hp : G.pPrev = ivP C r (off + k + 2)) (hq : G.qPrev = ivQ C r (off + k + 2))
    (ht : G.tPrev = subColMerged ctx k)
    (hs : G.sPrev = subColRightOpen ctx pinL pinR k)
    (hr : G.rCur = subColLeftOpen ctx pinL pinR k)
    (hrn_upper : ∀ u, G.rNext = some u → ∃ j : Fin sz, k + 2 ≤ j.val ∧ u ∈ ctx.U j)
    (hrNext_carry : ∀ u, F.rNext = some u → G.rCur = some u)
    (hch_sub : G.charged ⊆ colNextCharged F (subColMerged ctx k) false)
    (hch_sup : ∀ u ∈ colNextCharged F (subColMerged ctx k) false,
      u ∉ colFlanks G.sPrev G.rCur G.rNext → u ∉ subPendingFrom ctx pinL pinR (k + 1) → u ∈ G.charged) :
    SubRunWinInv C r ctx pinL pinR E (k + 1) Wx U anchor G := by
  obtain ⟨hcovG, hcomplG⟩ := subRunWin_advance_cov_compl ctx hsmall hk1 H Esep W hWx hU
    hproc hp hq ht hs hr hrn_upper hrNext_carry hch_sup
  obtain ⟨hWxG, hfutG, hU_disjG, hU_chG, hU_defG⟩ := subRunWin_advance_sep ctx hsmall hk1 H W hWx hU
    hproc hp hq ht hs hr hrn_upper hch_sub
  obtain ⟨hq0G, hclosedG, hpendG⟩ := subRunWin_advance_closed_pend ctx hsmall hk1 H Esep W
    hproc hp hq ht hs hr hrNext_carry hch_sup
  exact ⟨hk1, W.hE_lo, W.hE_le, hcovG, hcomplG, Or.inr (by omega), hq0G, hWxG, hfutG,
    hU_disjG, hU_chG, hU_defG, hclosedG, hpendG⟩

/-- Freshness, processed-neighbor, and old-flank separation bundle for `SubStripCtx` step `k → k + 1`. -/
private lemma subRunReady_step_fresh_and_nbs (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) {pinL pinR : Bool}
    {E k : ℕ} {Wx U anchor base : Finset Plane} {F : RunFrontier M}
    (hk1 : k + 1 < sz)
    (H : SubRunReady C r ctx pinL pinR anchor base k F)
    (Esep : SubEntrySep C r E ctx pinL pinR anchor)
    (W : SubRunWinInv C r ctx pinL pinR E k Wx U anchor F) :
    let tCur := subColMerged ctx k
    let rNextNext := if (ctx.subRouteAt k).uR then subLeftSlot ctx pinL pinR (k + 2) else none
    let flanks := colFlanks (subColRightOpen ctx pinL pinR k) (subColLeftOpen ctx pinL pinR k) rNextNext
    (ivP C r (off + k + 2) ∉ F.proc ∧ ivP C r (off + k + 2) ∉ F.charged) ∧
    (ivQ C r (off + k + 2) ∉ F.proc ∧ ivQ C r (off + k + 2) ∉ F.charged ∧
      ivQ C r (off + k + 2) ≠ ivP C r (off + k + 2)) ∧
    (∀ t1, tCur = some t1 → t1 ∈ M.X ∧ t1 ∉ F.proc ∧ t1 ∉ F.charged ∧
      t1 ≠ ivP C r (off + k + 2) ∧ t1 ≠ ivQ C r (off + k + 2)) ∧
    (∀ x ∈ F.proc, dist x (ivP C r (off + k + 2)) = 1 → x = F.pPrev ∨ x = F.qPrev) ∧
    (∀ x ∈ F.proc, dist x (ivQ C r (off + k + 2)) = 1 → x = F.qPrev) ∧
    (∀ t1, tCur = some t1 → ∀ x ∈ F.proc, dist x t1 = 1 → x = F.qPrev ∨ F.tPrev = some x) ∧
    (unitNbs M.X (ivP C r (off + k + 2)) ∩ (F.charged \ flanks) = ∅) ∧
    (∀ u, F.rCur = some u → dist (ivP C r (off + k + 2)) u ≠ 1 ∧ dist (ivQ C r (off + k + 2)) u ≠ 1) ∧
    (∀ u, F.sPrev = some u → dist (ivP C r (off + k + 2)) u ≠ 1 ∧ dist (ivQ C r (off + k + 2)) u ≠ 1) ∧
    ((∀ u, F.rCur = some u → u ≠ ivP C r (off + k + 2) ∧ u ≠ ivQ C r (off + k + 2) ∧ ∀ t1, tCur = some t1 → u ≠ t1) ∧
     (∀ u, F.sPrev = some u → u ≠ ivP C r (off + k + 2) ∧ u ≠ ivQ C r (off + k + 2) ∧ ∀ t1, tCur = some t1 → u ≠ t1)) := by
  classical
  intro tCur rNextNext flanks
  have hk : k < sz := by omega
  have hE_lo := W.hE_lo
  have hE_le := W.hE_le
  have hD : off + sz + 2 ≤ intLen C r := ctx.hM
  have htriK : isTriEdge M.X C (intVert C r (off + k + 2)) := by
    simpa only [Nat.add_assoc] using ctx.htri (k + 1) hk1
  have hpK_not_proc : ivP C r (off + k + 2) ∉ F.proc := by
    intro hx
    rcases H.hproc _ hx with hxA | ⟨i, hi, h1 | h2⟩ | ⟨i, hi, hm, ht'⟩
    · exact (Esep.hp (off + k + 2) (by omega) (by omega) _ hxA).1 rfl
    · by_cases hik : i = k
      · subst i
        have hd := C.edge_dist_one (intVert C r (off + k + 1))
        rw [next_intVert] at hd
        change dist (ivP C r (off + k + 1)) (ivP C r (off + k + 2)) = 1 at hd
        rw [h1, dist_self] at hd; norm_num at hd
      · exact (interval_p_p_dist_gt_one C r (j₁ := off + i + 1) (j₂ := off + k + 2) (by omega) (by omega)).2.2 h1.symm
    · by_cases hik : i = k
      · subst i; have hd := (ivQ_dists C r (off + k + 1)).2
        rw [show off + k + 1 + 1 = off + k + 2 by omega, ← h2, dist_self] at hd; norm_num at hd
      · exact (interval_p_q_dist_gt_one_left C r ctx.hT (j₁ := off + i + 1) (j₂ := off + k + 2) (by omega) (by omega)).2.2 h2.symm
    · exact (sub_merged_far_p ctx hsmall (k := i) (j := off + k + 2) (by omega) (by omega) hm).2 ht'.symm
  have hqK_not_proc : ivQ C r (off + k + 2) ∉ F.proc := by
    intro hx
    rcases H.hproc _ hx with hxA | ⟨i, hi, h1 | h2⟩ | ⟨i, hi, hm, ht'⟩
    · exact (Esep.hq (off + k + 2) (by omega) (by omega) htriK _ hxA).1 rfl
    · exact (interval_p_q_dist_gt_one_right C r ctx.hT (j₁ := off + i + 1) (j₂ := off + k + 2) (by omega) (by omega)).2.2 h1.symm
    · by_cases hik : i = k
      · subst i
        exact (ivQ_succ_dist_ge_one C r ctx.hT (j := off + k + 1) (by omega)).2
          (by simpa only [show off + k + 1 + 1 = off + k + 2 by omega] using h2.symm)
      · exact (interval_q_q_dist_gt_one C r ctx.hT (j₁ := off + i + 1) (j₂ := off + k + 2) (by omega) (by omega)).2.2 h2.symm
    · exact (sub_merged_far_q ctx (k := i) (by omega) (by omega) hm (by omega) (by omega)).2 ht'.symm
  have hpK_fresh : ivP C r (off + k + 2) ∉ F.proc ∧ ivP C r (off + k + 2) ∉ F.charged :=
    ⟨hpK_not_proc, W.hfut_ch _ (ivP_mem_runFutureSet C r (E := E) (m := off + k + 1) (j := off + k + 2) (by omega) (by omega))⟩
  have hqK_fresh : ivQ C r (off + k + 2) ∉ F.proc ∧ ivQ C r (off + k + 2) ∉ F.charged ∧
      ivQ C r (off + k + 2) ≠ ivP C r (off + k + 2) :=
    ⟨hqK_not_proc, W.hfut_ch _ (ivQ_mem_runFutureSet C r (E := E) (m := off + k + 1) (j := off + k + 2) (by omega) (by omega) htriK),
      fun h => by have hd := (ivQ_dists C r (off + k + 2)).1; rw [h, dist_self] at hd; norm_num at hd⟩
  have htCur_fresh : ∀ t1, tCur = some t1 → t1 ∈ M.X ∧ t1 ∉ F.proc ∧ t1 ∉ F.charged ∧
      t1 ≠ ivP C r (off + k + 2) ∧ t1 ≠ ivQ C r (off + k + 2) := by
    intro t1 ht1
    dsimp only [tCur, subColMerged] at ht1; split_ifs at ht1 with hm
    have he := Option.some.inj ht1; subst he
    have hR := sub_rightSlot_merge ctx hsmall pinL pinR hk1 hm
    refine ⟨hm.1, ?_, H.hright_not_ch _ hR,
      (sub_merged_far_p ctx hsmall hk1 (j := off + k + 2) (by omega) hm).2,
      fun h => by
        have hd := OuterV10Geom.mergedApex_dist_right C r (off + k + 1)
        rw [show off + k + 1 + 1 = off + k + 2 by omega, h, dist_self] at hd; norm_num at hd⟩
    intro hx
    rcases H.hproc _ hx with hxA | ⟨i, hi, h1 | h2⟩ | ⟨i, hi, hmi, ht'⟩
    · exact Esep.hpend_fresh _ (sub_rightSlot_mem_entryPending ctx hsmall pinL pinR hk hR) hxA
    · exact (sub_merged_far_p ctx hsmall hk1 (j := off + i + 1) (by omega) hm).2 h1
    · exact sub_upper_ne_q ctx hsmall (by omega) (ctx.hmerge_L ⟨k, hk⟩ hk1 hm) h2.symm
    · by_cases hi1 : i + 1 = k
      · subst k; exact ctx.sub_consecutive_merged_ne (by omega) hk1 (by simpa only [Nat.add_assoc] using hmi) hm ht'.symm
      · exact (sub_merged_far_merged ctx (k₁ := i) (k₂ := k) (by omega) hk1 hmi hm).2 ht'.symm
  have hpK_nbs_proc : ∀ x ∈ F.proc, dist x (ivP C r (off + k + 2)) = 1 → x = F.pPrev ∨ x = F.qPrev := by
    intro x hx hd
    rcases H.hproc x hx with hxA | ⟨i, hi, rfl | rfl⟩ | ⟨i, hi, hm, rfl⟩
    · exact False.elim ((Esep.hp (off + k + 2) (by omega) (by omega) x hxA).2 hd)
    · by_cases hik : i = k
      · subst i; exact Or.inl H.hp.symm
      · exact False.elim ((interval_p_p_dist_gt_one C r (j₁ := off + i + 1) (j₂ := off + k + 2) (by omega) (by omega)).2.1 hd)
    · by_cases hik : i = k
      · subst i; exact Or.inr H.hq.symm
      · exact False.elim ((interval_p_q_dist_gt_one_left C r ctx.hT (j₁ := off + i + 1) (j₂ := off + k + 2) (by omega) (by omega)).2.1 hd)
    · exact False.elim ((sub_merged_far_p ctx hsmall (k := i) (j := off + k + 2) (by omega) (by omega) hm).1 hd)
  have hqK_nbs_proc : ∀ x ∈ F.proc, dist x (ivQ C r (off + k + 2)) = 1 → x = F.qPrev := by
    intro x hx hd
    rcases H.hproc x hx with hxA | ⟨i, hi, rfl | rfl⟩ | ⟨i, hi, hm, rfl⟩
    · exact False.elim ((Esep.hq (off + k + 2) (by omega) (by omega) htriK x hxA).2 hd)
    · exact False.elim ((interval_p_q_dist_gt_one_right C r ctx.hT (j₁ := off + i + 1) (j₂ := off + k + 2) (by omega) (by omega)).2.1 hd)
    · by_cases hik : i = k
      · subst i; exact H.hq.symm
      · exact False.elim ((interval_q_q_dist_gt_one C r ctx.hT (j₁ := off + i + 1) (j₂ := off + k + 2) (by omega) (by omega)).2.1 hd)
    · exact False.elim ((sub_merged_far_q ctx (k := i) (by omega) (by omega) hm (by omega) (by omega)).1 hd)
  have htCur_nbs_proc : ∀ t1, tCur = some t1 → ∀ x ∈ F.proc, dist x t1 = 1 → x = F.qPrev ∨ F.tPrev = some x := by
    intro t1 ht1 x hx hd
    dsimp only [tCur, subColMerged] at ht1; split_ifs at ht1 with hm
    have he := Option.some.inj ht1; subst he
    rcases H.hproc x hx with hxA | ⟨i, hi, rfl | rfl⟩ | ⟨i, hi, hmi, rfl⟩
    · exact False.elim (Esep.ht k hk1 hm x hxA hd)
    · exact False.elim ((sub_merged_far_p ctx hsmall hk1 (j := off + i + 1) (by omega) hm).1 (by rw [dist_comm]; exact hd))
    · by_cases hik : i = k
      · subst i; exact Or.inl H.hq.symm
      · exact False.elim ((sub_merged_far_q ctx hk1 (j := off + i + 1) (by omega) hm (by omega) (by omega)).1 (by rw [dist_comm]; exact hd))
    · by_cases hi1 : i + 1 = k
      · subst k; exact Or.inr (by rw [H.ht]; simp [subColMerged, hmi])
      · exact False.elim ((sub_merged_far_merged ctx (k₁ := i) (k₂ := k) (by omega) hk1 hmi hm).1 hd)
  have hpK_ext : unitNbs M.X (ivP C r (off + k + 2)) ∩ (F.charged \ flanks) = ∅ := by
    have hcl := ctx.hclean (k + 1) (by omega) hk1
    have hpv : C.poly.prev (intVert C r (off + k + 2)) = intVert C r (off + k + 1) := by
      simpa only [show off + k + 1 + 1 = off + k + 2 by omega] using prev_intVert_succ C r (off + k + 1)
    have hnb' : unitNbs M.X (ivP C r (off + k + 2)) =
        {ivP C r (off + k + 1), ivP C r (off + k + 3), ivQ C r (off + k + 1), ivQ C r (off + k + 2)} := by
      have hh := (OuterChordBridge.deg4_tri_tri_unitNbs C (intVert C r (off + k + 2))
        (by simpa only [Nat.add_assoc] using hcl.1)
        (by rw [hpv]; simpa only [Nat.add_assoc] using hcl.2.2)
        (by simpa only [Nat.add_assoc] using hcl.2.1)).2.2.2.2.2.2.2
      rw [hpv, next_intVert] at hh
      simpa only [ivP, ivQ, show off + k + 2 + 1 = off + k + 3 by omega] using hh
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    obtain ⟨hnb, hsd⟩ := Finset.mem_inter.mp hv
    have hvCh := (Finset.mem_sdiff.mp hsd).1
    rw [hnb'] at hnb; simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
    rcases hnb with rfl | rfl | rfl | rfl
    · exact F.hp_not_ch (H.hp ▸ hvCh)
    · exact W.hfut_ch _ (ivP_mem_runFutureSet C r (E := E) (m := off + k + 1) (j := off + k + 3) (by omega) (by omega)) hvCh
    · exact F.hq_not_ch (H.hq ▸ hvCh)
    · exact hqK_fresh.2.1 hvCh
  have hrCur_not_pKqK : ∀ u, F.rCur = some u → dist (ivP C r (off + k + 2)) u ≠ 1 ∧ dist (ivQ C r (off + k + 2)) u ≠ 1 := by
    intro u hu
    have hUr : u ∈ ctx.U ⟨k, hk⟩ ∧ subLeftSlot ctx pinL pinR k = some u := by
      by_cases hk0 : k = 0
      · subst hk0; rw [H.hr] at hu; simp only [ite_true] at hu
        exact ⟨sub_leftSlot_mem ctx pinL pinR hk hu, hu⟩
      · rw [H.hr] at hu; simp only [hk0, ite_false, subColLeftOpen] at hu; split_ifs at hu
        rw [show k - 1 + 1 = k by omega] at hu
        exact ⟨sub_leftSlot_mem ctx pinL pinR hk hu, hu⟩
    exact ⟨(sub_upper_not_adj_any_p ctx hsmall (k := off + k + 2) (by omega) hUr.1).1,
      sub_leftSlot_not_next ctx hsmall pinL pinR hk (fun hlast => by omega) hUr.2⟩
  have hsPrev_not_pKqK_base : ∀ u, F.sPrev = some u → dist (ivP C r (off + k + 2)) u ≠ 1 ∧ dist (ivQ C r (off + k + 2)) u ≠ 1 := by
    intro u hu
    have hk_pos : 1 ≤ k := by by_contra h0; rw [H.hs] at hu; simp [show k = 0 by omega] at hu
    rw [H.hs] at hu; simp only [show k ≠ 0 by omega, ite_false, subColRightOpen] at hu; split_ifs at hu
    have hUs := sub_rightSlot_mem ctx pinL pinR (by omega) hu
    exact ⟨(sub_upper_not_adj_any_p ctx hsmall (k := off + k + 2) (by omega) hUs).1,
      by rw [dist_comm]; exact (sub_upper_far_q_right ctx hsmall (i := ⟨k - 1, by omega⟩) (k := off + k + 2) (by dsimp; omega) (by omega) hUs).2.1⟩
  have hnew_ne_old :
      (∀ u, F.rCur = some u → u ≠ ivP C r (off + k + 2) ∧ u ≠ ivQ C r (off + k + 2) ∧ ∀ t1, tCur = some t1 → u ≠ t1) ∧
      (∀ u, F.sPrev = some u → u ≠ ivP C r (off + k + 2) ∧ u ≠ ivQ C r (off + k + 2) ∧ ∀ t1, tCur = some t1 → u ≠ t1) := by
    refine ⟨fun u hu => ?_, fun u hu => ?_⟩
    · have hUr : u ∈ ctx.U ⟨k, hk⟩ ∧ subLeftSlot ctx pinL pinR k = some u := by
        by_cases hk0 : k = 0
        · subst hk0; rw [H.hr] at hu; simp only [ite_true] at hu; exact ⟨sub_leftSlot_mem ctx pinL pinR hk hu, hu⟩
        · rw [H.hr] at hu; simp only [hk0, ite_false, subColLeftOpen] at hu; split_ifs at hu
          rw [show k - 1 + 1 = k by omega] at hu; exact ⟨sub_leftSlot_mem ctx pinL pinR hk hu, hu⟩
      refine ⟨(sub_upper_not_adj_any_p ctx hsmall (k := off + k + 2) (by omega) hUr.1).2.symm,
        (sub_upper_ne_q ctx hsmall (by omega) hUr.1).symm, fun t1 ht1 => ?_⟩
      dsimp only [tCur, subColMerged] at ht1; split_ifs at ht1 with hm
      have he := Option.some.inj ht1; subst he
      exact sub_leftSlot_ne_rightSlot ctx hsmall pinL pinR hk hUr.2 (sub_rightSlot_merge ctx hsmall pinL pinR hk1 hm)
    · have hk_pos : 1 ≤ k := by by_contra h0; rw [H.hs] at hu; simp [show k = 0 by omega] at hu
      rw [H.hs] at hu; simp only [show k ≠ 0 by omega, ite_false, subColRightOpen] at hu; split_ifs at hu with hm_prev
      have hUs := sub_rightSlot_mem ctx pinL pinR (by omega) hu
      refine ⟨(sub_upper_not_adj_any_p ctx hsmall (k := off + k + 2) (by omega) hUs).2.symm,
        (sub_upper_ne_q ctx hsmall (by omega) hUs).symm, fun t1 ht1 => ?_⟩
      dsimp only [tCur, subColMerged] at ht1; split_ifs at ht1 with hm
      have he := Option.some.inj ht1; subst he
      have hdisj := ctx.sub_not_merged_disjoint (i := ⟨k - 1, by omega⟩) (by dsimp; omega) hm_prev
      exact fun h => Finset.disjoint_left.mp hdisj hUs
        (by rw [h, show (⟨k - 1 + 1, by omega⟩ : Fin sz) = ⟨k, hk⟩ from Fin.ext (by dsimp; omega)]
            exact ctx.hmerge_L ⟨k, hk⟩ hk1 hm)
  exact ⟨hpK_fresh, hqK_fresh, htCur_fresh, hpK_nbs_proc, hqK_nbs_proc, htCur_nbs_proc,
    hpK_ext, hrCur_not_pKqK, hsPrev_not_pKqK_base, hnew_ne_old⟩

/-- Outgoing flank contact & freshness bundle (`hnext_flanks`) for `SubStripCtx` step `k → k + 1`. -/
private lemma subRunReady_step_next_flanks (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) {pinL pinR : Bool}
    {E k : ℕ} {anchor base : Finset Plane} {F : RunFrontier M}
    (hk1 : k + 1 < sz)
    (H : SubRunReady C r ctx pinL pinR anchor base k F)
    (Esep : SubEntrySep C r E ctx pinL pinR anchor) :
    let tCur := subColMerged ctx k
    let sNext := subColRightOpen ctx pinL pinR k
    let rCurNext := subColLeftOpen ctx pinL pinR k
    let rNextNext := if (ctx.subRouteAt k).uR then subLeftSlot ctx pinL pinR (k + 2) else none
    (∀ u, sNext = some u → u ∈ M.X ∧ u ∉ colNextProc F (ivP C r (off + k + 2)) (ivQ C r (off + k + 2)) tCur ∧
      ∀ x ∈ colNextProc F (ivP C r (off + k + 2)) (ivQ C r (off + k + 2)) tCur, dist x u = 1 →
        x = F.qPrev ∨ F.tPrev = some x ∨ (x ∈ F.proc ∧ (u ∈ F.charged ∨
          ((x ∈ base ∧ u ∈ subActivePending ctx pinL pinR k) ∨ (x ∈ anchor ∧ u ∈ subEntryPending ctx pinL pinR))))) ∧
    (∀ u, rCurNext = some u → u ∈ M.X ∧ u ∉ colNextProc F (ivP C r (off + k + 2)) (ivQ C r (off + k + 2)) tCur ∧
      ∀ x ∈ colNextProc F (ivP C r (off + k + 2)) (ivQ C r (off + k + 2)) tCur, dist x u = 1 →
        x = ivQ C r (off + k + 2) ∨ (x ∈ F.proc ∧ (F.rNext = some u ∨ (u ∈ F.charged ∨
          ((x ∈ base ∧ u ∈ subActivePending ctx pinL pinR k) ∨ (x ∈ anchor ∧ u ∈ subEntryPending ctx pinL pinR)))))) ∧
    (∀ u, rNextNext = some u → u ∈ M.X ∧ u ∉ colNextProc F (ivP C r (off + k + 2)) (ivQ C r (off + k + 2)) tCur ∧
      ∀ x ∈ colNextProc F (ivP C r (off + k + 2)) (ivQ C r (off + k + 2)) tCur, dist x u = 1 →
        tCur = some x ∨ (x ∈ F.proc ∧ (u ∈ F.charged ∨
          ((x ∈ base ∧ u ∈ subActivePending ctx pinL pinR k) ∨ (x ∈ anchor ∧ u ∈ subEntryPending ctx pinL pinR))))) := by
  classical
  intro tCur sNext rCurNext rNextNext
  have hk : k < sz := by omega
  have hD : off + sz + 2 ≤ intLen C r := ctx.hM
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    dsimp only [sNext, subColRightOpen] at hu; split_ifs at hu with hm
    have hUs := sub_rightSlot_mem ctx pinL pinR hk hu
    have huE := sub_rightSlot_mem_entryPending ctx hsmall pinL pinR hk hu
    have hu_not_proc : u ∉ colNextProc F (ivP C r (off + k + 2)) (ivQ C r (off + k + 2)) tCur := by
      simp only [colNextProc, tCur, subColMerged, hm, ite_false, insOpt, Finset.mem_insert, not_or]
      refine ⟨(sub_upper_not_adj_any_p ctx hsmall (k := off + k + 2) (by omega) hUs).2.symm,
        (sub_upper_ne_q ctx hsmall (by omega) hUs).symm, fun hxF => ?_⟩
      rcases H.hproc u hxF with hxA | ⟨i, hi, h1 | h2⟩ | ⟨i, hi, hmi, ht'⟩
      · exact Esep.hpend_fresh u huE hxA
      · exact (sub_upper_not_adj_any_p ctx hsmall (k := off + i + 1) (by omega) hUs).2 h1.symm
      · exact sub_upper_ne_q ctx hsmall (by omega) hUs h2.symm
      · by_cases hi1 : i + 1 = k
        · subst k
          exact sub_rightSlot_not_prev ctx hsmall pinL pinR hk (fun h => by omega) hu
            (by rw [ht']; simpa only [show off + (i + 1) = off + i + 1 by omega] using OuterV10Geom.mergedApex_dist_left C r (off + i + 1))
        · exact (sub_rightSlot_far_merged ctx hsmall pinL pinR (i := i) (k := k) (by omega) hk hmi
            (fun hlast => by omega) hu).2 ht'.symm
    refine ⟨sub_upper_mem_X ctx hUs, hu_not_proc, fun x hx hd => ?_⟩
    simp only [colNextProc, tCur, subColMerged, hm, ite_false, insOpt, Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hxF
    · exact False.elim ((sub_upper_not_adj_any_p ctx hsmall (k := off + k + 2) (by omega) hUs).1 hd)
    · have hUq := sub_upper_dist_q ctx hUs
      have hne_p : u ≠ ivP C r (off + k + 1 + 1) :=
        (sub_upper_not_adj_any_p ctx hsmall (k := off + k + 1 + 1) (by omega) hUs).2.symm
      have heq := shared_upper_eq_mergedApex C r ctx.hT (j := off + k + 1) (by omega) hUq
        (by simpa only [show off + k + 1 + 1 = off + k + 2 by omega] using hd) hne_p
      exact False.elim (hm ⟨heq ▸ sub_upper_mem_X ctx hUs, fun h => hne_p (heq.trans h)⟩)
    · rcases H.hproc x hxF with hxA | ⟨i, hi, rfl | rfl⟩ | ⟨i, hi, hmi, rfl⟩
      · exact Or.inr (Or.inr ⟨hxF, Or.inr (Or.inr ⟨hxA, huE⟩)⟩)
      · exact False.elim ((sub_upper_not_adj_any_p ctx hsmall (k := off + i + 1) (by omega) hUs).1 hd)
      · by_cases hik : i = k
        · subst i; exact Or.inl H.hq.symm
        · by_cases hik1 : i + 1 = k
          · subst k
            exact False.elim (sub_rightSlot_not_prev ctx hsmall pinL pinR hk (fun h => by omega) hu
              (by simpa only [Nat.add_assoc] using hd))
          · exact False.elim ((sub_upper_far_q_left ctx hsmall (i := ⟨k, hk⟩) (k := off + i + 1) (by dsimp; omega) hUs).2.1 hd)
      · by_cases hi1 : i + 1 = k
        · subst k; exact Or.inr (Or.inl (by rw [H.ht]; simp [subColMerged, hmi]))
        · exact False.elim ((sub_rightSlot_far_merged ctx hsmall pinL pinR (i := i) (k := k) (by omega) hk hmi
            (fun hlast => by omega) hu).1 hd)
  · intro u hu
    dsimp only [rCurNext, subColLeftOpen] at hu; split_ifs at hu with hm
    have hUr := sub_leftSlot_mem ctx pinL pinR hk1 hu
    have huE := sub_leftSlot_mem_entryPending ctx hsmall pinL pinR (by omega) hk1 hu
    have huP : u ∈ subPendingFrom ctx pinL pinR k :=
      sub_leftSlot_mem_pendingFrom ctx hsmall pinL pinR (by omega) hk1 (fun _ => hm) hu
    have hu_not_proc : u ∉ colNextProc F (ivP C r (off + k + 2)) (ivQ C r (off + k + 2)) tCur := by
      simp only [colNextProc, tCur, subColMerged, hm, ite_false, insOpt, Finset.mem_insert, not_or]
      refine ⟨(sub_upper_not_adj_any_p ctx hsmall (k := off + k + 2) (by omega) hUr).2.symm,
        (sub_upper_ne_q ctx hsmall (by omega) hUr).symm, fun hxF => ?_⟩
      rcases H.hproc u hxF with hxA | ⟨i, hi, h1 | h2⟩ | ⟨i, hi, hmi, ht'⟩
      · exact Esep.hpend_fresh u huE hxA
      · exact (sub_upper_not_adj_any_p ctx hsmall (k := off + i + 1) (by omega) hUr).2 h1.symm
      · exact sub_upper_ne_q ctx hsmall (by omega) hUr h2.symm
      · exact Finset.disjoint_left.mp (sub_upper_disjoint_of_gap ctx hsmall
          (i₁ := ⟨i, by omega⟩) (i₂ := ⟨k + 1, hk1⟩) (show i + 2 ≤ k + 1 by omega))
          (ctx.hmerge_L ⟨i, by omega⟩ (by dsimp; omega) hmi) (ht' ▸ hUr)
    refine ⟨sub_upper_mem_X ctx hUr, hu_not_proc, fun x hx hd => ?_⟩
    simp only [colNextProc, tCur, subColMerged, hm, ite_false, insOpt, Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hxF
    · exact False.elim ((sub_upper_not_adj_any_p ctx hsmall (k := off + k + 2) (by omega) hUr).1 hd)
    · exact Or.inl rfl
    · rcases H.hproc x hxF with hxA | ⟨i, hi, rfl | rfl⟩ | ⟨i, hi, hmi, rfl⟩
      · exact Or.inr ⟨hxF, Or.inr (Or.inr (Or.inr ⟨hxA, huE⟩))⟩
      · exact False.elim ((sub_upper_not_adj_any_p ctx hsmall (k := off + i + 1) (by omega) hUr).1 hd)
      · by_cases hik : i = k
        · subst i
          have hUq := sub_upper_dist_q ctx hUr
          have hne_p : u ≠ ivP C r (off + k + 1 + 1) :=
            (sub_upper_not_adj_any_p ctx hsmall (k := off + k + 1 + 1) (by omega) hUr).2.symm
          have heq := shared_upper_eq_mergedApex C r ctx.hT (j := off + k + 1) (by omega) hd
            (by simpa only [show off + k + 1 + 1 = off + (k + 1) + 1 by omega] using hUq) hne_p
          exact False.elim (hm ⟨heq ▸ sub_upper_mem_X ctx hUr, fun h => hne_p (heq.trans h)⟩)
        · exact False.elim ((sub_upper_far_q_left ctx hsmall (i := ⟨k + 1, hk1⟩) (k := off + i + 1) (by dsimp; omega) hUr).2.1 hd)
      · by_cases hrn : F.rNext = some u
        · exact Or.inr ⟨hxF, Or.inl hrn⟩
        · have huA : u ∈ subActivePending ctx pinL pinR k := by
            unfold subActivePending
            split_ifs with hc
            · rw [H.hrn] at hrn; simp only [hc] at hrn
              cases hL : subLeftSlot ctx pinL pinR (k + 1) with
              | none => exact huP
              | some r0 => exact Finset.mem_erase.mpr ⟨fun he => hrn (he ▸ hL), huP⟩
            · exact huP
          exact Or.inr ⟨hxF, Or.inr (Or.inr (Or.inl ⟨H.hmerged_in_base i hi hmi, huA⟩))⟩
  · intro u hu
    dsimp only [rNextNext] at hu; split_ifs at hu with huR
    have hsp := sub_uR_true_spec ctx hsmall hk1 huR
    have hUr := sub_leftSlot_mem ctx pinL pinR hsp.2.2.2.1 hu
    have huE := sub_leftSlot_mem_entryPending ctx hsmall pinL pinR (by omega) hsp.2.2.2.1 hu
    have huP : u ∈ subPendingFrom ctx pinL pinR k :=
      sub_leftSlot_mem_pendingFrom ctx hsmall pinL pinR (by omega) hsp.2.2.2.1 (fun h => by omega) hu
    have huA : u ∈ subActivePending ctx pinL pinR k := by
      unfold subActivePending; split_ifs with hc
      · cases hL : subLeftSlot ctx pinL pinR (k + 1) with
        | none => exact huP
        | some r0 =>
          refine Finset.mem_erase.mpr ⟨fun he => ?_, huP⟩
          have hU1 := sub_leftSlot_mem ctx pinL pinR hk1 hL
          have hnm_next := sub_st1L_not_merged_next ctx hsmall hsp.2.2.2.1 hsp.2.2.1
          exact Finset.disjoint_left.mp (ctx.sub_not_merged_disjoint (i := ⟨k + 1, hk1⟩) (by dsimp; exact hsp.2.2.2.1) (by simpa only [Nat.add_assoc] using hnm_next)) hU1 (he ▸ hUr)
      · exact huP
    have hu_not_proc : u ∉ colNextProc F (ivP C r (off + k + 2)) (ivQ C r (off + k + 2)) tCur := by
      simp only [colNextProc, tCur, subColMerged, hsp.1, ite_true, mem_insOpt_se, Finset.mem_insert, not_or]
      refine ⟨(sub_upper_not_adj_any_p ctx hsmall (k := off + k + 2) (by omega) hUr).2.symm,
        (sub_upper_ne_q ctx hsmall (by omega) hUr).symm,
        fun he => by
          have he' : mergedApex C r (off + k + 1) = u := Option.some.inj he
          exact Finset.disjoint_left.mp (sub_upper_disjoint_of_gap ctx hsmall
            (i₁ := ⟨k, hk⟩) (i₂ := ⟨k + 2, hsp.2.2.2.1⟩) (show k + 2 ≤ k + 2 by omega))
            (ctx.hmerge_L ⟨k, hk⟩ hk1 hsp.1) (he' ▸ hUr),
        fun hxF => ?_⟩
      rcases H.hproc u hxF with hxA | ⟨i, hi, h1 | h2⟩ | ⟨i, hi, hmi, ht'⟩
      · exact Esep.hpend_fresh u huE hxA
      · exact (sub_upper_not_adj_any_p ctx hsmall (k := off + i + 1) (by omega) hUr).2 h1.symm
      · exact sub_upper_ne_q ctx hsmall (by omega) hUr h2.symm
      · exact Finset.disjoint_left.mp (sub_upper_disjoint_of_gap ctx hsmall
          (i₁ := ⟨i, by omega⟩) (i₂ := ⟨k + 2, hsp.2.2.2.1⟩) (show i + 2 ≤ k + 2 by omega))
          (ctx.hmerge_L ⟨i, by omega⟩ (by dsimp; omega) hmi) (ht' ▸ hUr)
    refine ⟨sub_upper_mem_X ctx hUr, hu_not_proc, fun x hx hd => ?_⟩
    simp only [colNextProc, mem_insOpt_se, Finset.mem_insert] at hx
    rcases hx with rfl | rfl | htc | hxF
    · exact False.elim ((sub_upper_not_adj_any_p ctx hsmall (k := off + k + 2) (by omega) hUr).1 hd)
    · have hUq := sub_upper_dist_q ctx hUr
      have hne_p : u ≠ ivP C r (off + k + 2 + 1) :=
        (sub_upper_not_adj_any_p ctx hsmall (k := off + k + 2 + 1) (by omega) hUr).2.symm
      have heq := shared_upper_eq_mergedApex C r ctx.hT (j := off + k + 2) (by omega) hd
        (by simpa only [show off + k + 2 + 1 = off + (k + 2) + 1 by omega] using hUq) hne_p
      exact False.elim (sub_st1L_not_merged_next ctx hsmall hsp.2.2.2.1 hsp.2.2.1
        ⟨heq ▸ sub_upper_mem_X ctx hUr, fun h => hne_p (heq.trans h)⟩)
    · exact Or.inl htc
    · rcases H.hproc x hxF with hxA | ⟨i, hi, rfl | rfl⟩ | ⟨i, hi, hmi, rfl⟩
      · exact Or.inr ⟨hxF, Or.inr (Or.inr ⟨hxA, huE⟩)⟩
      · exact False.elim ((sub_upper_not_adj_any_p ctx hsmall (k := off + i + 1) (by omega) hUr).1 hd)
      · exact False.elim ((sub_upper_far_q_left ctx hsmall (i := ⟨k + 2, hsp.2.2.2.1⟩) (k := off + i + 1) (by dsimp; omega) hUr).2.1 hd)
      · exact Or.inr ⟨hxF, Or.inr (Or.inl ⟨H.hmerged_in_base i hi hmi, huA⟩)⟩

/-- Active-pending prepayment side conditions for `SubStripCtx` step `k → k + 1`. -/
private lemma subRunReady_step_prepay_A (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) {pinL pinR : Bool}
    {E k : ℕ} {anchor base : Finset Plane} {F : RunFrontier M}
    (hk1 : k + 1 < sz)
    (H : SubRunReady C r ctx pinL pinR anchor base k F)
    (Esep : SubEntrySep C r E ctx pinL pinR anchor) :
    let tCur := subColMerged ctx k
    let rNextNext := if (ctx.subRouteAt k).uR then subLeftSlot ctx pinL pinR (k + 2) else none
    let flanks := colFlanks (subColRightOpen ctx pinL pinR k) (subColLeftOpen ctx pinL pinR k) rNextNext
    let A := subActivePending ctx pinL pinR (k + 1)
    A ⊆ M.X ∧ Disjoint A (runDeferred F) ∧
    Disjoint A (colNextProc F (ivP C r (off + k + 2)) (ivQ C r (off + k + 2)) tCur) ∧
    (∀ u ∈ A, dist (ivP C r (off + k + 2)) u ≠ 1) ∧
    (∀ u ∈ A, dist (ivQ C r (off + k + 2)) u ≠ 1) ∧
    Disjoint A flanks ∧
    (∀ x ∈ F.proc, ∀ u ∈ A, dist x u = 1 →
      u ∈ F.charged ∨ (x ∈ base ∧ u ∈ subActivePending ctx pinL pinR k)) := by
  classical
  intro tCur rNextNext flanks A
  have hk : k < sz := by omega
  have hD : off + sz + 2 ≤ intLen C r := ctx.hM
  have hA_X : A ⊆ M.X := fun _ hu => sub_entryPending_mem_X ctx pinL pinR
    (sub_pendingFrom_subset ctx pinL pinR (k + 1) (subActivePending_subset ctx pinL pinR (k + 1) hu))
  have hA_def : Disjoint A (runDeferred F) := by
    refine Finset.disjoint_left.mpr fun u hu hd => ?_
    obtain ⟨j, hj, _, hUj⟩ := sub_pendingFrom_upper_ge ctx pinL pinR (subActivePending_subset ctx pinL pinR (k + 1) hu)
    rcases (mem_deferred (F := F)).mp hd with rfl | rfl | ht0 | hs0 | hr0 | hrn0
    · exact (sub_upper_not_adj_any_p ctx hsmall (k := off + k + 1) (by omega) hUj).2 H.hp.symm
    · exact sub_upper_ne_q ctx hsmall (by omega) hUj H.hq.symm
    · by_cases hk0 : k = 0
      · rw [H.ht] at ht0; simp [hk0] at ht0
      · rw [H.ht] at ht0; simp only [hk0, ite_false, subColMerged] at ht0; split_ifs at ht0 with hm
        exact Finset.disjoint_left.mp (sub_upper_disjoint_of_gap ctx hsmall
          (i₁ := ⟨k - 1, by omega⟩) (i₂ := j) (show k - 1 + 2 ≤ j.val by omega))
          (ctx.hmerge_L ⟨k - 1, by omega⟩ (by dsimp; omega) hm) (Option.some.inj ht0 ▸ hUj)
    · by_cases hk0 : k = 0
      · rw [H.hs] at hs0; simp [hk0] at hs0
      · rw [H.hs] at hs0; simp only [hk0, ite_false, subColRightOpen] at hs0; split_ifs at hs0
        exact Finset.disjoint_left.mp (sub_upper_disjoint_of_gap ctx hsmall
          (i₁ := ⟨k - 1, by omega⟩) (i₂ := j) (show k - 1 + 2 ≤ j.val by omega))
          (sub_rightSlot_mem ctx pinL pinR (by omega) hs0) hUj
    · have hUk : u ∈ ctx.U ⟨k, hk⟩ := by
        by_cases hk0 : k = 0
        · subst hk0; rw [H.hr] at hr0; simp only [ite_true] at hr0; exact sub_leftSlot_mem ctx pinL pinR hk hr0
        · rw [H.hr] at hr0; simp only [hk0, ite_false, subColLeftOpen] at hr0; split_ifs at hr0
          rw [show k - 1 + 1 = k by omega] at hr0; exact sub_leftSlot_mem ctx pinL pinR hk hr0
      exact (Finset.mem_filter.mp (subActivePending_subset ctx pinL pinR (k + 1) hu)).2 k hk (by omega) hUk
    · rw [H.hrn] at hrn0; split_ifs at hrn0
      exact (Finset.mem_filter.mp (subActivePending_subset ctx pinL pinR (k + 1) hu)).2 (k + 1) hk1 le_rfl
        (sub_leftSlot_mem ctx pinL pinR hk1 hrn0)
  have hA_fresh : Disjoint A (colNextProc F (ivP C r (off + k + 2)) (ivQ C r (off + k + 2)) tCur) := by
    refine Finset.disjoint_left.mpr fun u hu hx => ?_
    obtain ⟨j, hj, _, hUj⟩ := sub_pendingFrom_upper_ge ctx pinL pinR (subActivePending_subset ctx pinL pinR (k + 1) hu)
    simp only [colNextProc, Finset.mem_insert, mem_insOpt_se] at hx
    rcases hx with rfl | rfl | htc | hxF
    · exact (sub_upper_not_adj_any_p ctx hsmall (k := off + k + 2) (by omega) hUj).2 rfl
    · exact sub_upper_ne_q ctx hsmall (by omega) hUj rfl
    · dsimp only [tCur, subColMerged] at htc; split_ifs at htc with hm
      exact (Finset.mem_filter.mp (subActivePending_subset ctx pinL pinR (k + 1) hu)).2 k hk (by omega)
        (Option.some.inj htc ▸ ctx.hmerge_L ⟨k, hk⟩ hk1 hm)
    · rcases H.hproc u hxF with hxA | ⟨i, hi, h1 | h2⟩ | ⟨i, hi, hm, ht'⟩
      · exact Esep.hpend_fresh u (sub_pendingFrom_subset ctx pinL pinR (k + 1) (subActivePending_subset ctx pinL pinR (k + 1) hu)) hxA
      · exact (sub_upper_not_adj_any_p ctx hsmall (k := off + i + 1) (by omega) hUj).2 h1.symm
      · exact sub_upper_ne_q ctx hsmall (by omega) hUj h2.symm
      · exact Finset.disjoint_left.mp (sub_upper_disjoint_of_gap ctx hsmall
          (i₁ := ⟨i, by omega⟩) (i₂ := j) (show i + 2 ≤ j.val by omega))
          (ctx.hmerge_L ⟨i, by omega⟩ (by dsimp; omega) hm) (ht' ▸ hUj)
  have hpA : ∀ u ∈ A, dist (ivP C r (off + k + 2)) u ≠ 1 := fun u hu => by
    obtain ⟨j, _, _, hUj⟩ := sub_pendingFrom_upper_ge ctx pinL pinR (subActivePending_subset ctx pinL pinR (k + 1) hu)
    exact (sub_upper_not_adj_any_p ctx hsmall (k := off + k + 2) (by omega) hUj).1
  have hqA : ∀ u ∈ A, dist (ivQ C r (off + k + 2)) u ≠ 1 := fun u hu => by
    have huP := subActivePending_subset ctx pinL pinR (k + 1) hu
    obtain ⟨j, hj, _, hUj⟩ := sub_pendingFrom_upper_ge ctx pinL pinR huP
    by_cases hgap : k + 3 ≤ j.val
    · exact (sub_upper_far_q_left ctx hsmall (i := j) (k := off + k + 2) (by omega) hUj).2.1
    · have hj_eq : j.val = k + 2 := by omega
      intro hd
      have hUq := sub_upper_dist_q ctx hUj
      rw [hj_eq] at hUq
      have hne_p : u ≠ ivP C r (off + k + 2 + 1) :=
        (sub_upper_not_adj_any_p ctx hsmall (k := off + k + 2 + 1) (by omega) hUj).2.symm
      have heq := shared_upper_eq_mergedApex C r ctx.hT (j := off + k + 2) (by omega) hd
        (by simpa only [show off + k + 2 + 1 = off + (k + 2) + 1 by omega] using hUq) hne_p
      have hm : MergedAt C r (off + k + 2) := ⟨heq ▸ sub_upper_mem_X ctx hUj, fun h => hne_p (heq.trans h)⟩
      have hU1 : u ∈ ctx.U ⟨k + 1, hk1⟩ := by
        rw [heq]; simpa only [Nat.add_assoc] using ctx.hmerge_L ⟨k + 1, hk1⟩ (by dsimp; omega) (by simpa only [Nat.add_assoc] using hm)
      exact (Finset.mem_filter.mp huP).2 (k + 1) hk1 le_rfl hU1
  have hA_fl : Disjoint A flanks := by
    refine Finset.disjoint_left.mpr fun u hu hfl => ?_
    simp only [flanks, colFlanks, mem_insOpt_se] at hfl
    rcases hfl with h1 | h2 | h3 | h0
    · dsimp only [subColRightOpen] at h1; split_ifs at h1
      exact (Finset.mem_filter.mp (subActivePending_subset ctx pinL pinR (k + 1) hu)).2 k hk (by omega)
        (sub_rightSlot_mem ctx pinL pinR hk h1)
    · dsimp only [subColLeftOpen] at h2; split_ifs at h2
      exact (Finset.mem_filter.mp (subActivePending_subset ctx pinL pinR (k + 1) hu)).2 (k + 1) hk1 le_rfl
        (sub_leftSlot_mem ctx pinL pinR hk1 h2)
    · dsimp only [rNextNext] at h3; split_ifs at h3 with huR
      unfold A subActivePending at hu
      simp only [show 1 ≤ k + 1 by omega, Nat.add_sub_cancel, huR, and_self, ite_true,
        show k + 1 + 1 = k + 2 by omega, h3] at hu
      exact (Finset.mem_erase.mp hu).1 rfl
    · exact Finset.notMem_empty _ h0
  have hA_contact : ∀ x ∈ F.proc, ∀ u ∈ A, dist x u = 1 →
      u ∈ F.charged ∨ (x ∈ base ∧ u ∈ subActivePending ctx pinL pinR k) := by
    intro x hx u hu hd
    right
    refine ⟨?_, subActivePending_step_sub ctx pinL pinR hk1 hu⟩
    obtain ⟨j, hj, _, hUj⟩ := sub_pendingFrom_upper_ge ctx pinL pinR (subActivePending_subset ctx pinL pinR (k + 1) hu)
    rcases H.hproc x hx with hxA | ⟨i, hi, rfl | rfl⟩ | ⟨i, hi, hm, rfl⟩
    · exact H.hanchor hxA
    · exact False.elim ((sub_upper_not_adj_any_p ctx hsmall (k := off + i + 1) (by omega) hUj).1 hd)
    · exact False.elim ((sub_upper_far_q_left ctx hsmall (i := j) (k := off + i + 1) (by omega) hUj).2.1 hd)
    · exact H.hmerged_in_base i hi hm
  exact ⟨hA_X, hA_def, hA_fresh, hpA, hqA, hA_fl, hA_contact⟩

/-- Interval-local core of `subRunReady_step_raw_win` (without window-ownership framing). -/
private lemma subRunReady_step_raw_core (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) {pinL pinR : Bool}
    (hpin : ¬ (pinL = true ∧ pinR = true))
    {E k : ℕ} {Wx U anchor base : Finset Plane} {F : RunFrontier M}
    (hk1 : k + 1 < sz)
    (H : SubRunReady C r ctx pinL pinR anchor base k F)
    (Esep : SubEntrySep C r E ctx pinL pinR anchor)
    (W : SubRunWinInv C r ctx pinL pinR E k Wx U anchor F)
    (hWx : SubRunWxSep C r ctx E Wx) (hU : SubRunUSep C r ctx E U) :
    let nextBase := insOpt (subColMerged ctx k) base
    ∃ G : RunFrontier M,
      G.proc = colNextProc F (ivP C r (off + k + 2)) (ivQ C r (off + k + 2)) (subColMerged ctx k) ∧
      SubRunReady C r ctx pinL pinR anchor nextBase (k + 1) G ∧
      SubRunWinInv C r ctx pinL pinR E (k + 1) Wx U anchor G ∧
      (∀ dp, AnchoredPrepay.SoundDP10Pre anchor (subEntryPending ctx pinL pinR) F base
          (subActivePending ctx pinL pinR k) dp →
        AnchoredPrepay.SoundDP10Pre anchor (subEntryPending ctx pinL pinR) G nextBase
          (subActivePending ctx pinL pinR (k + 1))
          (stepColP ((ctx.subRawBranch k).params (subEffRawState ctx pinL k)
            (subEffCol ctx pinL pinR (k + 1))) dp)) := by
  classical
  have hk : k < sz := by omega
  have hD : off + sz + 2 ≤ intLen C r := ctx.hM
  have htriK : isTriEdge M.X C (intVert C r (off + k + 2)) := by
    simpa only [Nat.add_assoc] using ctx.htri (k + 1) hk1
  let p := subReadyParams ctx pinL pinR k F
  let tCur := subColMerged ctx k
  let sNext := subColRightOpen ctx pinL pinR k
  let rCurNext := subColLeftOpen ctx pinL pinR k
  let rNextNext := if (ctx.subRouteAt k).uR then subLeftSlot ctx pinL pinR (k + 2) else none
  let A := subActivePending ctx pinL pinR (k + 1)
  let flanks := colFlanks sNext rCurNext rNextNext
  have hparams_eq : p = (ctx.subRawBranch k).params (subEffRawState ctx pinL k) (subEffCol ctx pinL pinR (k + 1)) :=
    subReadyParams_eq_raw ctx hsmall hpin H hk1
  have hrn_eq : rNextNext.isSome = p.uR := by
    dsimp only [rNextNext, p, subReadyParams]
    cases huR : (ctx.subRouteAt k).uR with
    | false => rfl
    | true =>
      have hsp := sub_uR_true_spec ctx hsmall hk1 huR
      have hhasL : (subEffCol ctx pinL pinR (k + 2)).hasL = true := by
        unfold subEffCol; simp [hsp.2.2.2.2.1, V10ColState.hasL]
      simp [sub_leftSlot_isSome ctx pinL pinR hsp.2.2.2.1, hhasL]
  have htCur_eq : tCur.isSome = p.tEx := by
    dsimp only [tCur, subColMerged, p, subReadyParams]
    have hex := ctx.subRouteAt_exists_iff hk1
    by_cases hm : MergedAt C r (off + k + 1)
    · simp [hm, hex.mpr hm]
    · have hf : (ctx.subRouteAt k).budget.exists = false := by
        cases hb : (ctx.subRouteAt k).budget.exists with | false => rfl | true => exact False.elim (hm (hex.mp hb))
      simp [hm, hf]
  have hsNext_eq : sNext.isSome = p.sKm1Op := by
    dsimp only [sNext, subColRightOpen, p, subReadyParams]
    have hex := ctx.subRouteAt_exists_iff hk1
    by_cases hm : MergedAt C r (off + k + 1)
    · simp [hm, hex.mpr hm]
    · have hf : (ctx.subRouteAt k).budget.exists = false := by
        cases hb : (ctx.subRouteAt k).budget.exists with | false => rfl | true => exact False.elim (hm (hex.mp hb))
      simp [hm, hf, sub_rightSlot_isSome ctx pinL pinR hk]
  have hrCurNext_eq : rCurNext.isSome = p.rKOp := by
    dsimp only [rCurNext, subColLeftOpen, p, subReadyParams]
    have hex := ctx.subRouteAt_exists_iff hk1
    by_cases hm : MergedAt C r (off + k + 1)
    · simp [hm, hex.mpr hm]
    · have hf : (ctx.subRouteAt k).budget.exists = false := by
        cases hb : (ctx.subRouteAt k).budget.exists with | false => rfl | true => exact False.elim (hm (hex.mp hb))
      simp [hm, hf, sub_leftSlot_isSome ctx pinL pinR hk1]
  obtain ⟨hpK_fresh, hqK_fresh, htCur_fresh, hpK_nbs_proc, hqK_nbs_proc, htCur_nbs_proc,
    hpK_ext, hrCur_not_pKqK, hsPrev_not_pKqK_base, hnew_ne_old⟩ :=
    subRunReady_step_fresh_and_nbs ctx hsmall hk1 H Esep W
  have hqK_ext : (unitNbs M.X (ivQ C r (off + k + 2)) ∩ (F.charged \ flanks)).card ≤ p.qExtK :=
    sub_next_qExt_bound ctx hsmall H W hU hk1
  have hnext_flanks := subRunReady_step_next_flanks ctx hsmall hk1 H Esep
  obtain ⟨hA_X, hA_def, hA_fresh, hpA, hqA, hA_fl, hA_contact⟩ :=
    subRunReady_step_prepay_A ctx hsmall hk1 H Esep
  have hbuild : ∀ (uS_eff : Bool) (te_eff : ℕ),
      (uS_eff = false → ∀ u, F.sPrev = some u → ∀ t1, tCur = some t1 → dist t1 u ≠ 1) →
      (∀ t1, tCur = some t1 → (unitNbs M.X t1 ∩ ((F.charged \ flanks) ∪ A)).card ≤ te_eff) →
      ∃ S : AnchoredPrepay.ColStep anchor (subEntryPending ctx pinL pinR) F base
          (subActivePending ctx pinL pinR k) false F.tPrev.isSome p.tEx uS_eff p.uR
          F.sPrev.isSome p.sKm1Op F.rCur.isSome p.rKOp false te_eff p.qExtK,
        S.pK = ivP C r (off + k + 2) ∧ S.qK = ivQ C r (off + k + 2) ∧ S.tCur = tCur ∧
        S.sNext = sNext ∧ S.rCurNext = rCurNext ∧ S.rNextNext = rNextNext := by
    intro uS_eff te_eff hs_t hte_A
    refine ⟨{
      pK := ivP C r (off + k + 2), qK := ivQ C r (off + k + 2), tCur := tCur
      sNext := sNext, rCurNext := rCurNext, rNextNext := rNextNext
      ht_prev_eq := rfl, ht_cur_eq := htCur_eq, hs_prev_eq := rfl, hr_cur_eq := rfl
      hs_next_eq := hsNext_eq, hr_next_eq := hrCurNext_eq, hrn_next_eq := hrn_eq
      hpK_X := C.mem_X _, hqK_X := ivQ_mem_X C r htriK
      hpK_fresh := hpK_fresh, hqK_fresh := hqK_fresh, htCur_fresh := htCur_fresh
      hpK_nbs_proc := hpK_nbs_proc, hqK_nbs_proc := hqK_nbs_proc, htCur_nbs_proc := htCur_nbs_proc
      htCur_not_pK := fun t1 ht1 => by
        dsimp only [tCur, subColMerged] at ht1; split_ifs at ht1 with hm
        rw [← Option.some.inj ht1, dist_comm]
        exact (sub_merged_far_p ctx hsmall hk1 (j := off + k + 2) (by omega) hm).1
      hpK_ext := hpK_ext, hqK_ext := hqK_ext
      htCur_ext := fun t1 ht1 =>
        (Finset.card_le_card (Finset.inter_subset_inter_left Finset.subset_union_left)).trans (hte_A t1 ht1)
      hpPrev_not_qK := by
        rw [H.hp]
        exact (interval_p_q_dist_gt_one_right C r ctx.hT (j₁ := off + k + 1) (j₂ := off + k + 2) (by omega) (by omega)).2.1
      hpPrev_not_tCur := fun t1 ht1 => by
        dsimp only [tCur, subColMerged] at ht1; split_ifs at ht1 with hm
        rw [H.hp, ← Option.some.inj ht1, dist_comm]
        exact (sub_merged_far_p ctx hsmall hk1 (j := off + k + 1) (by omega) hm).1
      htPrev_not_pK := fun t0 ht0 => by
        by_cases hk0 : k = 0
        · rw [H.ht] at ht0; simp [hk0] at ht0
        · rw [H.ht] at ht0; simp only [hk0, ite_false, subColMerged] at ht0; split_ifs at ht0 with hm
          rw [← Option.some.inj ht0]
          exact (sub_merged_far_p ctx hsmall (k := k - 1) (j := off + k + 2) (by omega) (by omega) hm).1
      htPrev_not_qK := fun t0 ht0 => by
        by_cases hk0 : k = 0
        · rw [H.ht] at ht0; simp [hk0] at ht0
        · rw [H.ht] at ht0; simp only [hk0, ite_false, subColMerged] at ht0; split_ifs at ht0 with hm
          rw [← Option.some.inj ht0]
          exact (sub_merged_far_q ctx (k := k - 1) (by omega) (by omega) hm (by omega) (by omega)).1
      hsPrev_not_pKqK := fun u hu =>
        ⟨(hsPrev_not_pKqK_base u hu).1, (hsPrev_not_pKqK_base u hu).2, fun hf t1 ht1 => hs_t hf u hu t1 ht1⟩
      hrCur_not_pKqK := fun u hu =>
        ⟨(hrCur_not_pKqK u hu).1, (hrCur_not_pKqK u hu).2, fun h => by cases h⟩
      hnext_flanks := hnext_flanks, hnew_ne_old_flanks := hnew_ne_old }, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hclose : ∀ (uS_eff : Bool) (te_eff : ℕ)
      (S : AnchoredPrepay.ColStep anchor (subEntryPending ctx pinL pinR) F base
        (subActivePending ctx pinL pinR k) false F.tPrev.isSome p.tEx uS_eff p.uR
        F.sPrev.isSome p.sKm1Op F.rCur.isSome p.rKOp false te_eff p.qExtK),
      S.pK = ivP C r (off + k + 2) → S.qK = ivQ C r (off + k + 2) → S.tCur = tCur →
      S.sNext = sNext → S.rCurNext = rCurNext → S.rNextNext = rNextNext →
      (∀ t1, tCur = some t1 → (unitNbs M.X t1 ∩ ((F.charged \ flanks) ∪ A)).card ≤ te_eff) →
      ∃ G : RunFrontier M,
        G.proc = colNextProc F (ivP C r (off + k + 2)) (ivQ C r (off + k + 2)) tCur ∧
        SubRunReady C r ctx pinL pinR anchor (insOpt tCur base) (k + 1) G ∧
        SubRunWinInv C r ctx pinL pinR E (k + 1) Wx U anchor G ∧
        (∀ dp, AnchoredPrepay.SoundDP10Pre anchor (subEntryPending ctx pinL pinR) F base
            (subActivePending ctx pinL pinR k) dp →
          AnchoredPrepay.SoundDP10Pre anchor (subEntryPending ctx pinL pinR) G (insOpt tCur base) A
            (DP10.stepCol false F.tPrev.isSome p.tEx uS_eff p.uR F.sPrev.isSome p.sKm1Op F.rCur.isSome p.rKOp false te_eff p.qExtK dp)) := by
    intro uS_eff te_eff S hSp hSq hSt hSs hSr hSrn hte_A
    let pEff : RunColParams := { p with uS := uS_eff, te := te_eff }
    have hS_fl : colFlanks S.sNext S.rCurNext S.rNextNext = flanks := by rw [hSs, hSr, hSrn]
    have hS_fresh : Disjoint A (colNextProc F S.pK S.qK S.tCur) := by rwa [hSp, hSq, hSt]
    have hS_pA : ∀ u ∈ A, dist S.pK u ≠ 1 := by rwa [hSp]
    have hS_qA : ∀ u ∈ A, dist S.qK u ≠ 1 := by rwa [hSq]
    have hS_tA : ∀ t1, S.tCur = some t1 → (unitNbs M.X t1 ∩ ((F.charged \ colFlanks S.sNext S.rCurNext S.rNextNext) ∪ A)).card ≤ pEff.te := by
      intro t1 ht1; rw [hS_fl]; exact hte_A t1 (hSt ▸ ht1)
    have hS_fl_disj : Disjoint A (colFlanks S.sNext S.rCurNext S.rNextNext) := by rwa [hS_fl]
    let S' := AnchoredPrepay.colStep_charge_future (p := pEff) S hA_X hA_def hS_fresh hS_pA hS_qA hS_tA
    let G := OuterPreSwap.eraseChargedRun S'.nextFrontier A
    have hlay := AnchoredPrepay.prepay_next_layout (p := pEff) S hA_X hA_def hS_fresh hS_pA hS_qA hS_tA
    have hG_proc : G.proc = colNextProc F (ivP C r (off + k + 2)) (ivQ C r (off + k + 2)) tCur := by
      rw [hlay.1]; change colNextProc F S.pK S.qK S.tCur = _; rw [hSp, hSq, hSt]
    have hG_p : G.pPrev = ivP C r (off + k + 2) := hlay.2.1.trans hSp
    have hG_q : G.qPrev = ivQ C r (off + k + 2) := hlay.2.2.1.trans hSq
    have hG_t : G.tPrev = tCur :=
      hlay.2.2.2.1.trans (by change (if false then none else S.tCur) = tCur; simpa using hSt)
    have hG_s : G.sPrev = sNext := hlay.2.2.2.2.1.trans hSs
    have hG_r : G.rCur = rCurNext := hlay.2.2.2.2.2.1.trans hSr
    have hG_rn : G.rNext = rNextNext := hlay.2.2.2.2.2.2.1.trans hSrn
    have hG_ch_sub : G.charged ⊆ colNextCharged F tCur false :=
      hlay.2.2.2.2.2.2.2.trans (by change colNextCharged F S.tCur false \ _ ⊆ colNextCharged F tCur false; rw [hSt]; exact Finset.sdiff_subset)
    have hG_ch_sup : ∀ u ∈ colNextCharged F tCur false, u ∉ colFlanks G.sPrev G.rCur G.rNext →
        u ∉ subPendingFrom ctx pinL pinR (k + 1) → u ∈ G.charged := by
      intro u hu hnfl hnp
      have huNotA : u ∉ A := fun h => hnp (subActivePending_subset ctx pinL pinR (k + 1) h)
      refine Finset.mem_sdiff.mpr ⟨?_, huNotA⟩
      have hu' : u ∈ colNextCharged (chargePrepaid F A hA_X hA_def) S.tCur false := by
        rw [hSt]; unfold colNextCharged at hu ⊢
        simp only [Bool.false_eq_true, ite_false, mem_insOpt_se, Finset.mem_insert] at hu ⊢
        dsimp only [chargePrepaid]
        rcases hu with h | h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_union_left _ h)))))
      exact Finset.mem_sdiff.mpr ⟨hu', by rw [hG_s, hG_r, hG_rn, ← hSs, ← hSr, ← hSrn] at hnfl; exact hnfl⟩
    have hrn_upper : ∀ u, G.rNext = some u → ∃ j : Fin sz, k + 2 ≤ j.val ∧ u ∈ ctx.U j := by
      intro u hu; rw [hG_rn] at hu; dsimp only [rNextNext] at hu; split_ifs at hu with huR
      have hsp := sub_uR_true_spec ctx hsmall hk1 huR
      exact ⟨⟨k + 2, hsp.2.2.2.1⟩, le_rfl, sub_leftSlot_mem ctx pinL pinR hsp.2.2.2.1 hu⟩
    have hrNext_carry : ∀ u, F.rNext = some u → G.rCur = some u := by
      intro u hu
      rw [H.hrn] at hu; split_ifs at hu with hc
      have hsp := sub_uR_true_spec ctx hsmall (by omega : (k - 1) + 1 < sz) hc.2
      have h1l : ctx.subColState k = .st1L := by simpa only [show k - 1 + 1 = k by omega] using hsp.2.2.1
      have hnm := sub_st1L_not_merged_next ctx hsmall hk1 h1l
      rw [hG_r]; simp [rCurNext, subColLeftOpen, hnm, hu]
    have hwinG := subRunWin_step_advance_core ctx hsmall hk1 H Esep W hWx hU
      hG_proc hG_p hG_q hG_t hG_s hG_r hrn_upper hrNext_carry hG_ch_sub hG_ch_sup
    have hreadyG : SubRunReady C r ctx pinL pinR anchor (insOpt tCur base) (k + 1) G := by
      refine ⟨hk1, H.hanchor.trans (fun x hx => mem_insOpt_se.mpr (Or.inr hx)),
        ?_, ?_, hG_p, hG_q, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx; rw [hG_proc]; unfold colNextProc
        rcases mem_insOpt_se.mp hx with ht1 | hxb
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mem_insOpt_se.mpr (Or.inl ht1)))
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mem_insOpt_se.mpr (Or.inr (H.hbase hxb))))
      · intro x hx; rw [hG_proc] at hx; simp only [colNextProc, Finset.mem_insert, mem_insOpt_se] at hx
        rcases hx with rfl | rfl | ht1 | hxF
        · exact Or.inr (Or.inl ⟨k + 1, le_rfl, Or.inl (by ring_nf)⟩)
        · exact Or.inr (Or.inl ⟨k + 1, le_rfl, Or.inr (by ring_nf)⟩)
        · dsimp only [tCur, subColMerged] at ht1; split_ifs at ht1 with hm
          exact Or.inr (Or.inr ⟨k, Nat.lt_succ_self k, hm, (Option.some.inj ht1).symm⟩)
        · exact subProcessedAt_mono ctx (Nat.le_succ k) (H.hproc x hxF)
      · simpa using hG_t
      · simpa using hG_s
      · simpa using hG_r
      · simpa only [show 1 ≤ k + 1 by omega, Nat.add_sub_cancel, true_and, show k + 1 + 1 = k + 2 by omega] using hG_rn
      · intro t1 ht1; rw [hG_t] at ht1
        have hfr := htCur_fresh t1 ht1
        intro hch
        have hc := hG_ch_sub hch
        unfold colNextCharged at hc; simp only [Bool.false_eq_true, ite_false, mem_insOpt_se, Finset.mem_insert] at hc
        rcases hc with hs0 | hr0 | ht0 | rfl | rfl | hFch
        · exact (hnew_ne_old.2 _ hs0).2.2 _ ht1 rfl
        · exact (hnew_ne_old.1 _ hr0).2.2 _ ht1 rfl
        · exact hfr.2.1 (F.ht_mem _ ht0).1
        · exact hfr.2.1 F.hp_mem
        · exact hfr.2.1 F.hq_mem
        · exact hfr.2.2.1 hFch
      · intro u hu
        by_cases huA : u ∈ A
        · exact (Finset.mem_sdiff.mp · |>.2 huA)
        · have hu_rn : G.rNext = some u := by
            rw [hG_rn]; dsimp only [rNextNext]; unfold A subActivePending at huA
            simp only [show 1 ≤ k + 1 by omega, Nat.add_sub_cancel, true_and, show k + 1 + 1 = k + 2 by omega] at huA
            split_ifs at huA with huR
            · cases hL : subLeftSlot ctx pinL pinR (k + 2) with
              | none => rw [hL] at huA; exact False.elim (huA hu)
              | some r0 =>
                rw [hL] at huA
                have : u = r0 := by by_contra hne; exact huA (Finset.mem_erase.mpr ⟨hne, hu⟩)
                simp [huR, this]
            · exact False.elim (huA hu)
          exact (G.hrn_sub u hu_rn).2.2
      · intro u hu hch
        have huP : u ∈ subPendingFrom ctx pinL pinR k := sub_rightSlot_mem_pendingFrom ctx hsmall pinL pinR (by omega) hk1 hu
        have hUr := sub_rightSlot_mem ctx pinL pinR hk1 hu
        have hc := hG_ch_sub hch
        unfold colNextCharged at hc; simp only [Bool.false_eq_true, ite_false, mem_insOpt_se, Finset.mem_insert] at hc
        rcases hc with hs0 | hr0 | ht0 | rfl | rfl | hFch
        · by_cases hk0 : k = 0
          · rw [H.hs] at hs0; simp [hk0] at hs0
          · rw [H.hs] at hs0; simp only [hk0, ite_false, subColRightOpen] at hs0; split_ifs at hs0
            exact (Finset.mem_filter.mp huP).2 (k - 1) (by omega) (by omega) (sub_rightSlot_mem ctx pinL pinR (by omega) hs0)
        · have hUk : u ∈ ctx.U ⟨k, hk⟩ := by
            by_cases hk0 : k = 0
            · subst hk0; rw [H.hr] at hr0; simp only [ite_true] at hr0; exact sub_leftSlot_mem ctx pinL pinR hk hr0
            · rw [H.hr] at hr0; simp only [hk0, ite_false, subColLeftOpen] at hr0; split_ifs at hr0
              rw [show k - 1 + 1 = k by omega] at hr0; exact sub_leftSlot_mem ctx pinL pinR hk hr0
          exact (Finset.mem_filter.mp huP).2 k hk le_rfl hUk
        · by_cases hk0 : k = 0
          · rw [H.ht] at ht0; simp [hk0] at ht0
          · rw [H.ht] at ht0; simp only [hk0, ite_false, subColMerged] at ht0; split_ifs at ht0 with hm
            exact (Finset.mem_filter.mp huP).2 (k - 1) (by omega) (by omega)
              (Option.some.inj ht0 ▸ ctx.hmerge_L ⟨k - 1, by omega⟩ (by dsimp; omega) hm)
        · exact (sub_upper_not_adj_any_p ctx hsmall (k := off + k + 1) (by omega) hUr).2 H.hp.symm
        · exact sub_upper_ne_q ctx hsmall (by omega) hUr H.hq.symm
        · exact H.hpending_not_ch u huP hFch
      · intro i hi hmi
        by_cases hik : i = k
        · subst i; exact mem_insOpt_se.mpr (Or.inl (by simp [tCur, subColMerged, hmi]))
        · exact mem_insOpt_se.mpr (Or.inr (H.hmerged_in_base i (by omega) hmi))
    have hdp_tr : ∀ dp, AnchoredPrepay.SoundDP10Pre anchor (subEntryPending ctx pinL pinR) F base
        (subActivePending ctx pinL pinR k) dp →
        AnchoredPrepay.SoundDP10Pre anchor (subEntryPending ctx pinL pinR) G (insOpt tCur base) A
          (DP10.stepCol false F.tPrev.isSome p.tEx uS_eff p.uR F.sPrev.isSome p.sKm1Op F.rCur.isSome p.rKOp false te_eff p.qExtK dp) := fun dp hdp => by
      have hst' := AnchoredPrepay.stepCol_prepay_tCur (p := pEff) S hA_X hA_def hS_fresh hS_pA hS_qA hS_tA
        hS_fl_disj hA_contact H.hbase (H.hanchor.trans H.hbase) hdp
      simpa only [G, S', hSt, stepColP, pEff, p, subReadyParams] using hst'
    exact ⟨G, hG_proc, hreadyG, hwinG, hdp_tr⟩
  by_cases hdisc : p.uS = false ∧ ∃ s, F.sPrev = some s ∧ ∃ t1, tCur = some t1 ∧ dist t1 s = 1
  · obtain ⟨huSf, s, hs, t1, ht1, hdts⟩ := hdisc
    have hm : MergedAt C r (off + k + 1) ∧ t1 = mergedApex C r (off + k + 1) := by
      dsimp only [tCur, subColMerged] at ht1; split_ifs at ht1 with hm; exact ⟨hm, (Option.some.inj ht1).symm⟩
    have hbd := (sub_route_budget_bound ctx hsmall H W hk1 hm.1).2 huSf s hs (hm.2 ▸ hdts)
    obtain ⟨S, hSp, hSq, hSt, hSs, hSr, hSrn⟩ := hbuild true (p.te - 1) (fun h => by cases h)
      (fun t2 ht2 => by
        dsimp only [tCur, subColMerged] at ht2; simp only [hm.1, ite_true, Option.some.injEq] at ht2
        subst ht2; exact hbd.2)
    obtain ⟨G, hG_proc, hreadyG, hwinG, hdpG⟩ := hclose true (p.te - 1) S hSp hSq hSt hSs hSr hSrn
      (fun t2 ht2 => by
        dsimp only [tCur, subColMerged] at ht2; simp only [hm.1, ite_true, Option.some.injEq] at ht2
        subst ht2; exact hbd.2)
    refine ⟨G, hG_proc, hreadyG, hwinG, ?_⟩
    rw [← hparams_eq]
    exact AnchoredPrepay.discounted_step_transport p (p.te - 1) hbd.1 hdpG
  · have hno : p.uS = false → ∀ u, F.sPrev = some u → ∀ t1, tCur = some t1 → dist t1 u ≠ 1 := by
      intro hf u hu t1 ht1 hd; exact hdisc ⟨hf, u, hu, t1, ht1, hd⟩
    have hte_bd : ∀ t1, tCur = some t1 → (unitNbs M.X t1 ∩ ((F.charged \ flanks) ∪ A)).card ≤ p.te := by
      intro t1 ht1
      dsimp only [tCur, subColMerged] at ht1; split_ifs at ht1 with hm
      rw [← Option.some.inj ht1]
      exact (sub_route_budget_bound ctx hsmall H W hk1 hm).1
    obtain ⟨S, hSp, hSq, hSt, hSs, hSr, hSrn⟩ := hbuild p.uS p.te hno hte_bd
    obtain ⟨G, hG_proc, hreadyG, hwinG, hdpG⟩ := hclose p.uS p.te S hSp hSq hSt hSs hSr hSrn hte_bd
    refine ⟨G, hG_proc, hreadyG, hwinG, ?_⟩
    rw [← hparams_eq]; exact hdpG

/-- **Unified Exact `SubStripCtx` Interior Step (`subRunReady_step_raw_win`):**
Advances column `k → k + 1` (`k + 1 < sz`) along `(ctx.subRawBranch k).params (subEffRawState ctx pinL k)
(subEffCol ctx pinL pinR (k + 1))` for BOTH lookahead (`uR = true`) and non-lookahead (`uR = false`)
steps, preserving `SubRunReady`, `SubRunWinInv`, `OwnedBefore`, and `AnchoredPrepay.SoundDP10Pre`. -/
theorem subRunReady_step_raw_win {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
    {rule : RuleSpec} (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    (ctx : SubStripCtx C (cycShift (numIntervals_pos C) r0 t) off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) {pinL pinR : Bool}
    (hpin : ¬ (pinL = true ∧ pinR = true))
    {E k : ℕ} {Wx U anchor base : Finset Plane} {F : RunFrontier M}
    (hk1 : k + 1 < sz)
    (H : SubRunReady C (cycShift (numIntervals_pos C) r0 t) ctx pinL pinR anchor base k F)
    (Esep : SubEntrySep C (cycShift (numIntervals_pos C) r0 t) E ctx pinL pinR anchor)
    (W : SubRunWinInv C (cycShift (numIntervals_pos C) r0 t) ctx pinL pinR E k Wx U anchor F)
    (hWx : SubRunWxSep C (cycShift (numIntervals_pos C) r0 t) ctx E Wx)
    (hU : SubRunUSep C (cycShift (numIntervals_pos C) r0 t) ctx E U)
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F.proc) :
    let r' := cycShift (numIntervals_pos C) r0 t
    let nextBase := insOpt (subColMerged ctx k) base
    ∃ G : RunFrontier M,
      SubRunReady C r' ctx pinL pinR anchor nextBase (k + 1) G ∧
      SubRunWinInv C r' ctx pinL pinR E (k + 1) Wx U anchor G ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) G.proc ∧
      (∀ dp, AnchoredPrepay.SoundDP10Pre anchor (subEntryPending ctx pinL pinR) F base
          (subActivePending ctx pinL pinR k) dp →
        AnchoredPrepay.SoundDP10Pre anchor (subEntryPending ctx pinL pinR) G nextBase
          (subActivePending ctx pinL pinR (k + 1))
          (stepColP ((ctx.subRawBranch k).params (subEffRawState ctx pinL k)
            (subEffCol ctx pinL pinR (k + 1))) dp)) := by
  obtain ⟨G, hG_proc, hreadyG, hwinG, hdpG⟩ :=
    subRunReady_step_raw_core ctx hsmall hpin hk1 H Esep W hWx hU
  have hk : k < sz := by omega
  have hD := ctx.hM
  have htri_k : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (off + k + 1)) := ctx.htri k hk
  have htriK : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (off + k + 2)) := by
    simpa only [Nat.add_assoc] using ctx.htri (k + 1) hk1
  have hownG : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) G.proc := by
    rw [hG_proc]; unfold colNextProc
    have hown0 : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1)
        (insOpt (subColMerged ctx k) F.proc) := by
      dsimp only [subColMerged]; split_ifs with hm
      · have hcl := ctx.hclean (k + 1) (by omega) hk1
        have hdeg_k1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (off + k + 2))).card = 4 := by
          simpa only [Nat.add_assoc] using hcl.1
        exact ownedBefore_insert C hown (Or.inr ⟨blockOf rule.la t, Nat.lt_succ_self _,
          OuterMidCorner.blockOf_lt_length nodeGeom ht, .deep,
          interval_tApex_leftDeep hg ht hnm1 hhasT (j := off + k + 1) (by omega) htri_k htriK
            (merged_hang_le ht hdeg_k1 htri_k htriK hm.1 hm.2)⟩)
      · exact hown
    exact ownedBefore_insert C
      (ownedBefore_insert C hown0
        (Or.inr ⟨blockOf rule.la t, Nat.lt_succ_self _, OuterMidCorner.blockOf_lt_length nodeGeom ht, .deep,
          interval_q_leftDeep hg ht hnm1 (j := off + k + 2) (by omega) htriK⟩))
      (Or.inr ⟨blockOf rule.la t, Nat.lt_succ_self _, OuterMidCorner.blockOf_lt_length nodeGeom ht, .deep,
        interval_p_leftDeep hg ht hnm1 (j := off + k + 2) (by omega)⟩)
  exact ⟨G, hreadyG, hwinG, hownG, hdpG⟩

/-- **Trajectory-Indexed `SubStripCtx` Fixpoint Induction (`sub_v10_ctrl_run_win`):**
Runs `L` steps (`L < sz`) of `ctx` along an arbitrary trajectory controller `ctrl : ℕ → ℕ`
against a checked `FixPoolTable`. -/
theorem sub_v10_ctrl_run_win {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
    {rule : RuleSpec} (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    (ctx : SubStripCtx C (cycShift (numIntervals_pos C) r0 t) off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) {pinL pinR : Bool}
    (hpin : ¬ (pinL = true ∧ pinR = true))
    (T : FixPoolTable) (hT : T.closedOK = true) (ctrl : ℕ → ℕ)
    {L E : ℕ} (hL : L < sz)
    (hstep : ∀ k < L,
      (ctrl k, ctrl (k + 1),
        (ctx.subRawBranch k).params (subEffRawState ctx pinL k) (subEffCol ctx pinL pinR (k + 1))) ∈ T.edges)
    {Wx U anchor base : Finset Plane} {F : RunFrontier M}
    (Esep : SubEntrySep C (cycShift (numIntervals_pos C) r0 t) E ctx pinL pinR anchor)
    (H : SubRunReady C (cycShift (numIntervals_pos C) r0 t) ctx pinL pinR anchor base 0 F)
    (W : SubRunWinInv C (cycShift (numIntervals_pos C) r0 t) ctx pinL pinR E 0 Wx U anchor F)
    (hWx : SubRunWxSep C (cycShift (numIntervals_pos C) r0 t) ctx E Wx)
    (hU : SubRunUSep C (cycShift (numIntervals_pos C) r0 t) ctx E U)
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F.proc)
    (hpool : AnchoredPrepay.SoundPool10Pre anchor (subEntryPending ctx pinL pinR) F base
      (subActivePending ctx pinL pinR 0) (T.poolAt (ctrl 0))) :
    let r' := cycShift (numIntervals_pos C) r0 t
    ∃ nextBase : Finset Plane, ∃ G : RunFrontier M,
      SubRunReady C r' ctx pinL pinR anchor nextBase L G ∧
      SubRunWinInv C r' ctx pinL pinR E L Wx U anchor G ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) G.proc ∧
      AnchoredPrepay.SoundPool10Pre anchor (subEntryPending ctx pinL pinR) G nextBase
        (subActivePending ctx pinL pinR L) (T.poolAt (ctrl L)) := by
  induction L with
  | zero => exact ⟨base, F, H, W, hown, hpool⟩
  | succ L ih =>
    obtain ⟨base', G, hready, hwin, hown', d, hd, hsound⟩ :=
      ih (by omega) (fun k hk => hstep k (by omega))
    obtain ⟨G', hready', hwin', hown'', hstepG⟩ :=
      subRunReady_step_raw_win hg ht hnm1 hhasT ctx hsmall hpin hL hready Esep hwin hWx hU hown'
    have hedge := hstep L (Nat.lt_succ_self L)
    have hc := T.edge_sound hT hedge
    obtain ⟨w, hw, hle⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc d hd)
    exact ⟨_, G', hready', hwin', hown'', w, hw,
      AnchoredPrepay.SoundDP10Pre.of_leShiftZero hle (hstepG d hsound)⟩

/-! ### Part 3.3B: Unified Initializers & Extractors for `SubStripCtx` -/

/-- Monotonicity of `AnchoredPrepay.SoundPool10Pre` under `poolLeBool DP10.leBool`. -/
theorem subSoundPool10Pre_of_poolLeBool {anchor P base A : Finset Plane} {F : RunFrontier M}
    {Q1 Q2 : List DP10} (hle : poolLeBool DP10.leBool Q1 Q2 = true)
    (h2 : AnchoredPrepay.SoundPool10Pre anchor P F base A Q2) :
    AnchoredPrepay.SoundPool10Pre anchor P F base A Q1 := by
  obtain ⟨d, hd, hs⟩ := h2
  have hall := List.all_eq_true.mp hle d hd
  obtain ⟨w, hw, hle'⟩ := List.any_eq_true.mp hall
  exact ⟨w, hw, AnchoredPrepay.SoundDP10Pre.mono_leBool hle' hs⟩

private lemma sub_leftSlot_zero_not_entryPending (ctx : SubStripCtx C r off sz)
    (pinL pinR : Bool) {u : Plane} (hu : subLeftSlot ctx pinL pinR 0 = some u) :
    u ∉ subEntryPending ctx pinL pinR := fun h =>
  (Finset.mem_sdiff.mp h).2 (mem_insOpt_se.mpr (Or.inl hu))

private lemma mem_frontierDeferred_se (F : Frontier M) (x : Plane) :
    x ∈ F.deferred ↔ x = F.pCur ∨ F.qCur = some x ∨ F.sCur = some x := by
  classical
  unfold Frontier.deferred
  cases hq : F.qCur <;> cases hs : F.sCur <;> simp [eq_comm, or_comm, or_left_comm]

private lemma mem_open6Deferred_se {L4_is_zero : Bool} (F : Open6Frontier M L4_is_zero) (x : Plane) :
    x ∈ open6Deferred F ↔ x = F.pM ∨ F.qM = some x ∨ F.sM = some x := by
  classical
  simp [open6Deferred, mem_insOpt_se]

/-- Exact column-0 `qExt ∈ {0, 1}` bound on any `SubStripCtx` with `subConc 0 (sz + 1) < 600 * ddeg`,
reused across all four initializers (`fromFrontier`, `fromM1`, `fromMid5`, `fromMidNt`). -/
private lemma sub_col0_qExt_bound (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) (pinL pinR : Bool) (hsz : 1 ≤ sz)
    {S : Finset Plane}
    (hS_sub : S ⊆ ctx.U ⟨0, by omega⟩)
    (hS_not_P : ∀ u ∈ subEntryPending ctx pinL pinR, u ∉ S)
    (hS_not_L : ∀ u, subLeftSlot ctx pinL pinR 0 = some u → u ∉ S) :
    S.card ≤ (subEffCol ctx pinL pinR 0).qExt := by
  classical
  have hne3 := subEffCol_ne_st3 ctx hsmall pinL pinR 0
  have hne1L : ctx.subColState 0 ≠ .st1L := fun h => by
    have h0 := ((ctx.sub_colState_st1L_iff (by omega)).mp h).2.1; omega
  cases hc : subEffCol ctx pinL pinR 0 with
  | st0 =>
    have h0 : ctx.subColState 0 = .st0 := by
      unfold subEffCol at hc; dsimp only at hc
      split_ifs at hc; exact hc
    have hcard0 := (ctx.sub_colState_st0_iff (by omega)).mp h0
    simpa [V10ColState.qExt] using (Finset.card_le_card hS_sub).trans hcard0.le
  | st1X =>
    have h1x : ctx.subColState 0 = .st1X := by
      unfold subEffCol at hc; dsimp only at hc
      split_ifs at hc; exact hc
    have hcard1 := ((ctx.sub_colState_st1X_iff (by omega)).mp h1x).1
    simpa [V10ColState.qExt] using (Finset.card_le_card hS_sub).trans hcard1.le
  | st1L =>
    suffices hE : S = ∅ by simp [hE, V10ColState.qExt]
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    have hc1 : (ctx.U ⟨0, by omega⟩).card = 1 := by
      unfold subEffCol at hc; dsimp only at hc
      by_cases h1 : 0 = 0 ∧ pinL = true ∧ ctx.subColState 0 = .st1X
      · exact ((ctx.sub_colState_st1X_iff (by omega)).mp h1.2.2).1
      · rw [ite_eq_right h1] at hc
        by_cases h2 : 0 + 1 = sz ∧ pinR = true ∧ ctx.subColState 0 = .st1X
        · rw [ite_eq_left h2] at hc; cases hc
        · rw [ite_eq_right h2] at hc; exact False.elim (hne1L hc)
    have hL : subLeftSlot ctx pinL pinR 0 = some (ctx.subLeftPoint 0) := by
      simp [subLeftSlot, show 0 < sz by omega, hc, V10ColState.hasL]
    have hveq : v = ctx.subLeftPoint 0 :=
      Finset.card_le_one.mp hc1.le _ (hS_sub hv) _ (sub_leftSlot_mem ctx pinL pinR (by omega) hL)
    exact hS_not_L v (hveq ▸ hL) hv
  | st1R =>
    suffices hE : S = ∅ by simp [hE, V10ColState.qExt]
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    have hc1 : (ctx.U ⟨0, by omega⟩).card = 1 := by
      unfold subEffCol at hc; dsimp only at hc
      by_cases h1 : 0 = 0 ∧ pinL = true ∧ ctx.subColState 0 = .st1X
      · rw [ite_eq_left h1] at hc; cases hc
      · rw [ite_eq_right h1] at hc
        by_cases h2 : 0 + 1 = sz ∧ pinR = true ∧ ctx.subColState 0 = .st1X
        · exact ((ctx.sub_colState_st1X_iff (by omega)).mp h2.2.2).1
        · rw [ite_eq_right h2] at hc; exact ((ctx.sub_colState_st1R_iff (by omega)).mp hc).1
    have hR : subRightSlot ctx pinL pinR 0 = some (ctx.subRightPoint 0) := by
      simp [subRightSlot, show 0 < sz by omega, hc, V10ColState.hasR]
    have hveq : v = ctx.subRightPoint 0 :=
      Finset.card_le_one.mp hc1.le _ (hS_sub hv) _ (sub_rightSlot_mem ctx pinL pinR (by omega) hR)
    exact hS_not_P v (sub_rightSlot_mem_entryPending ctx hsmall pinL pinR (by omega) (hveq ▸ hR)) hv
  | st2 =>
    have h2 : ctx.subColState 0 = .st2 := by
      unfold subEffCol at hc; dsimp only at hc
      split_ifs at hc; exact hc
    have hpair := sub_card_two_eq_pair ctx (by omega) ((ctx.sub_colState_st2_iff hsmall (by omega)).mp h2)
    suffices hE : S = ∅ by simp [hE, V10ColState.qExt]
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    have hvU := hS_sub hv
    rw [hpair.2.2.2, Finset.mem_insert, Finset.mem_singleton] at hvU
    rcases hvU with rfl | rfl
    · have hL : subLeftSlot ctx pinL pinR 0 = some (ctx.subLeftPoint 0) := by
        simp [subLeftSlot, show 0 < sz by omega, hc, V10ColState.hasL]
      exact hS_not_L _ hL hv
    · have hR : subRightSlot ctx pinL pinR 0 = some (ctx.subRightPoint 0) := by
        simp [subRightSlot, show 0 < sz by omega, hc, V10ColState.hasR]
      exact hS_not_P _ (sub_rightSlot_mem_entryPending ctx hsmall pinL pinR (by omega) hR) hv
  | st3 => exact False.elim (hne3 hc)

/-- Interval-local core for `sub_init_fromFrontier_win` (works for BOTH `off = 0` with
`merge_here = F.qCur.isSome` AND `off = 1` with `merge_here = false`). -/
private lemma sub_init_fromFrontier_core (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) (hsz : 1 ≤ sz) (pinR : Bool)
    {E : ℕ} (hE_lo : off + sz + 2 ≤ E) (hE_le : E ≤ intLen C r)
    {Wx U : Finset Plane}
    (hU : SubRunUSep C r ctx E U)
    (hU0 : v10Upper C r (off + 1) \ ctx.U ⟨0, by omega⟩ ⊆ U)
    (hWx0 : ∀ y ∈ Wx, ivP C r off ≠ y ∧ ivQ C r off ≠ y)
    (hU0_pq : ∀ u ∈ U, ivP C r off ≠ u ∧ ivQ C r off ≠ u)
    (htri0 : isTriEdge M.X C (intVert C r off))
    (hdeg1 : (unitNbs M.X (ivP C r (off + 1))).card = 4)
    {F : Frontier M} {pool : List DP13}
    (hcov : OuterStepBridge.FrontierCov C F (intVert C r off)) (hpool : SoundPool13 F pool)
    (hpre_empty : F.preSet = ∅)
    (hp0_nbs : unitNbs M.X (ivP C r off) ⊆
      insert (ivP C r (off + 1)) (insert (ivQ C r off) (F.charged ∪ F.deferred)))
    (hWx_ch : ∀ y ∈ Wx, y ∉ F.charged) (hfut_ch : ∀ v ∈ runFutureSet C r E off, v ∉ F.charged)
    (hU_init : Disjoint F.proc U ∧ (∀ u ∈ U, u ∉ F.charged) ∧ (∀ u ∈ U, F.sCur ≠ some u))
    (hsh : ∀ u, F.sCur = some u → subLeftSlot ctx false pinR 0 = some u)
    (hp1_sep : ivP C r (off + 1) ∉ F.proc ∧ ∀ x ∈ F.proc, dist x (ivP C r (off + 1)) = 1 → x = ivP C r off)
    (hq1_sep : ivQ C r (off + 1) ∉ F.proc ∧ ∀ x ∈ F.proc, dist x (ivQ C r (off + 1)) ≠ 1)
    (hEsep : SubEntrySep C r E ctx false pinR F.proc)
    (merge_here : Bool)
    (hmerge_true : merge_here = true → F.qCur = some (ivQ C r off))
    (hmerge_false : merge_here = false →
      ivQ C r off ∉ F.charged ∧
      (∀ x ∈ F.proc, dist x (ivQ C r off) = 1 → x = ivP C r off) ∧
      (∀ q, F.qCur = some q →
        q ≠ ivP C r (off + 1) ∧ q ≠ ivQ C r (off + 1) ∧
        dist (ivP C r (off + 1)) q ≠ 1 ∧ dist (ivQ C r (off + 1)) q ≠ 1 ∧
        q ∉ subEntryPending ctx false pinR ∧ (∀ u, subLeftSlot ctx false pinR 0 = some u → q ≠ u) ∧
        (∀ y ∈ Wx, q ≠ y) ∧ (∀ u ∈ U, q ≠ u) ∧ q ∉ runFutureSet C r E (off + 1))) :
    ∃ F1 : RunFrontier M,
      F1.proc = insert (ivP C r (off + 1)) (insert (ivQ C r (off + 1)) F.proc) ∧
      SubRunReady C r ctx false pinR F.proc F.proc 0 F1 ∧
      SubRunWinInv C r ctx false pinR E 0 Wx U F.proc F1 ∧
      AnchoredPrepay.SoundPool10Pre F.proc (subEntryPending ctx false pinR) F1 F.proc
        (subActivePending ctx false pinR 0)
        (poolInitRunFromFrontier F.qCur.isSome merge_here
          (subEffCol ctx false pinR 0).hasL (subEffCol ctx false pinR 0).qExt pool) := by
  classical
  have hD : off + sz + 2 ≤ intLen C r := ctx.hM
  have htri1 : isTriEdge M.X C (intVert C r (off + 1)) := ctx.htri 0 (by omega)
  let W : Finset Plane := insert (ivQ C r off) (Wx ∪ runFutureSet C r E off ∪ U)
  have hp0_W : unitNbs M.X F.pCur ⊆ W ∪ F.charged ∪ F.deferred := by
    intro v hv; rw [hcov.hpCur] at hv
    have hv0 := hp0_nbs hv
    rcases Finset.mem_insert.mp hv0 with rfl | hv1
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _
          (ivP_mem_runFutureSet C r (E := E) (m := off) (j := off + 1) (by omega) (by omega))))))
    · rcases Finset.mem_insert.mp hv1 with rfl | hcd
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
      · rcases Finset.mem_union.mp hcd with hc | hd
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hc)
        · exact Finset.mem_union_right _ hd
  obtain ⟨F', hF'p, hF'ch, hF'pc, hF'q, hF's, hF'pre, hcov', hpool', hcompl'⟩ :=
    outer_complCharge13 C hcov hpool hpre_empty W hp0_W
  have hW_notch : ∀ y ∈ W, y ∉ F.charged → y ∉ F'.charged := fun y hyW hyc hy' => by
    rw [hF'ch] at hy'
    rcases Finset.mem_union.mp hy' with h | h
    · exact hyc h
    · exact (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hyW)))
  have hWx_notch : ∀ y ∈ Wx, y ∉ F'.charged := fun y hy =>
    hW_notch y (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ hy))) (hWx_ch y hy)
  have hfut_notch : ∀ v ∈ runFutureSet C r E off, v ∉ F'.charged := fun v hv =>
    hW_notch v (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _ hv))) (hfut_ch v hv)
  have hU_notch : ∀ u ∈ U, u ∉ F'.charged := fun u hu =>
    hW_notch u (Finset.mem_insert_of_mem (Finset.mem_union_right _ hu)) (hU_init.2.1 u hu)
  let P := subEntryPending ctx false pinR
  let r1 := subLeftSlot ctx false pinR 0
  let Fp := prepayFrontier F' P
  have hPX : P ⊆ M.X := fun _ hu => sub_entryPending_mem_X ctx false pinR hu
  have hP_contact : ∀ x ∈ F'.proc, x ≠ F'.pCur → ∀ u ∈ P, dist x u = 1 → u ∈ F'.charged := by
    intro x hx hne u hu hdx
    have hmem := hcov'.hcov_inner x hx hne (Finset.mem_filter.mpr ⟨hPX hu, hdx⟩)
    rw [hF'pre, Finset.union_empty] at hmem
    rcases Finset.mem_union.mp hmem with hc | hd
    · exact hc
    · exfalso
      rcases (mem_frontierDeferred_se F' u).mp hd with heq | hq' | hs'
      · exact hEsep.hpend_fresh u hu (by rw [← hF'p, heq]; exact F'.hp_mem)
      · cases hm : merge_here with
        | true =>
          have hqe := hmerge_true hm; rw [← hF'q] at hqe
          obtain ⟨j, _, hUj⟩ := sub_entryPending_upper ctx false pinR hu
          exact sub_upper_ne_q ctx hsmall (by omega) hUj (Option.some.inj (hqe.symm.trans hq'))
        | false => exact (hmerge_false hm).2.2 u (hF'q ▸ hq') |>.2.2.2.2.1 hu
      · exact sub_leftSlot_zero_not_entryPending ctx false pinR (hsh u (hF's ▸ hs')) hu
  have hpool_pre : SoundPool13 Fp pool := soundPool13_prepayFrontier P hpool' hP_contact
  have hnb_p1 : unitNbs M.X (ivP C r (off + 1)) =
      {ivP C r off, ivP C r (off + 2), ivQ C r off, ivQ C r (off + 1)} := by
    have hpv : C.poly.prev (intVert C r (off + 1)) = intVert C r off := prev_intVert_succ C r off
    have hh := (OuterChordBridge.deg4_tri_tri_unitNbs C (intVert C r (off + 1)) hdeg1
      (by rw [hpv]; exact htri0) htri1).2.2.2.2.2.2.2
    rw [hpv, next_intVert] at hh
    simpa only [ivP, ivQ, show off + 1 + 1 = off + 2 by omega] using hh
  have hq0_not_ch_F' : merge_here = false → ivQ C r off ∉ F'.charged := fun hf =>
    hW_notch _ (Finset.mem_insert_self _ _) (hmerge_false hf).1
  have hr1_ne_p0 : ∀ u, r1 = some u → u ≠ ivP C r off := fun u hu =>
    (sub_upper_not_adj_any_p ctx hsmall (k := off) (by omega) (sub_leftSlot_mem ctx false pinR (by omega) hu)).2.symm
  have hr1_ne_q0 : ∀ u, r1 = some u → u ≠ ivQ C r off := fun u hu =>
    (sub_upper_ne_q ctx hsmall (by omega) (sub_leftSlot_mem ctx false pinR (by omega) hu)).symm
  have hq1_ext_bd : (unitNbs M.X (ivQ C r (off + 1)) ∩ (Fp.charged \ insOpt r1 ∅)).card ≤
      (subEffCol ctx false pinR 0).qExt := by
    apply sub_col0_qExt_bound ctx hsmall false pinR hsz
    · intro v hv
      obtain ⟨hvNb, hvSD⟩ := Finset.mem_inter.mp hv
      have hvFp : v ∈ Fp.charged := (Finset.mem_sdiff.mp hvSD).1
      have hvCh' : v ∈ F'.charged := (Finset.mem_sdiff.mp hvFp).1
      have hvV10 : v ∈ v10Upper C r (off + 1) := by
        rw [v10Upper_eq (by omega)]
        refine Finset.mem_sdiff.mpr ⟨hvNb, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro he; exact hfut_notch v (he ▸ ivP_mem_runFutureSet C r (E := E) (m := off) (j := off + 1) (by omega) (by omega)) hvCh'
        · intro he; exact hfut_notch v (he ▸ ivP_mem_runFutureSet C r (E := E) (m := off) (j := off + 2) (by omega) (by omega)) hvCh'
        · intro he
          rw [show off + 1 - 1 = off by omega] at he; subst he
          cases hm : merge_here with
          | true => exact (F'.hq_sub _ (hF'q.symm ▸ hmerge_true hm)).2.2 hvCh'
          | false => exact hq0_not_ch_F' hm hvCh'
        · intro he
          exact hfut_notch v ((mem_runFutureSet_iff C r E off).mpr
            ⟨F'.hcharged_sub hvCh', Or.inr ⟨off + 2, by omega, by omega, by simpa only [Nat.add_assoc] using he⟩⟩) hvCh'
      by_contra hnotU
      exact hU_notch v (hU0 (Finset.mem_sdiff.mpr ⟨hvV10, hnotU⟩)) hvCh'
    · intro u hu hv; exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).2).1).2 hu
    · intro u hu hv; exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).2).2 (mem_insOpt_se.mpr (Or.inl hu))
  let hS_step : RunInitStep Fp F.qCur.isSome merge_here (subEffCol ctx false pinR 0).hasL
      (subEffCol ctx false pinR 0).qExt := {
    p1 := ivP C r (off + 1)
    q1 := ivQ C r (off + 1)
    qNew := ivQ C r off
    r1 := r1
    hprevq := by show F'.qCur.isSome = F.qCur.isSome; rw [hF'q]
    hmerge_eq := fun hm => by show F'.qCur = some (ivQ C r off); rw [hF'q]; exact hmerge_true hm
    hr1_eq := sub_leftSlot_isSome ctx false pinR (by omega)
    hr1_merge_s := fun _ u hu => hsh u (hF's ▸ hu)
    hp1_X := C.mem_X _
    hq1_X := ivQ_mem_X C r htri1
    hqNew_X := ivQ_mem_X C r htri0
    hp1_fresh := ⟨by show ivP C r (off + 1) ∉ F'.proc; rw [hF'p]; exact hp1_sep.1,
      fun hc => hfut_notch _ (ivP_mem_runFutureSet C r (E := E) (m := off) (j := off + 1) (by omega) (by omega)) (Finset.mem_sdiff.mp hc).1,
      fun h => by have hd := (ivQ_dists C r off).2; rw [← h, dist_self] at hd; norm_num at hd,
      fun q hq => by
        cases hm : merge_here with
        | true =>
          have hqe := Option.some.inj ((hF'q ▸ hq).symm.trans (hmerge_true hm))
          rw [hqe]; intro h; have hd := (ivQ_dists C r off).2; rw [h, dist_self] at hd; norm_num at hd
        | false => exact (hmerge_false hm).2.2 q (hF'q ▸ hq) |>.1,
      fun u hu => (sub_upper_not_adj_any_p ctx hsmall (k := off + 1) (by omega)
        (sub_leftSlot_mem ctx false pinR (by omega) (hsh u (hF's ▸ hu)))).2.symm⟩
    hq1_fresh := ⟨by show ivQ C r (off + 1) ∉ F'.proc; rw [hF'p]; exact hq1_sep.1,
      fun hc => hfut_notch _ (ivQ_mem_runFutureSet C r (E := E) (m := off) (j := off + 1) (by omega) (by omega) htri1) (Finset.mem_sdiff.mp hc).1,
      fun h => by have hd := (ivQ_dists C r (off + 1)).1; rw [h, dist_self] at hd; norm_num at hd,
      fun h => (ivQ_succ_dist_ge_one C r ctx.hT (j := off) (by omega)).2 h.symm,
      fun q hq => by
        cases hm : merge_here with
        | true =>
          have hqe := Option.some.inj ((hF'q ▸ hq).symm.trans (hmerge_true hm))
          rw [hqe]; exact (ivQ_succ_dist_ge_one C r ctx.hT (j := off) (by omega)).2
        | false => exact (hmerge_false hm).2.2 q (hF'q ▸ hq) |>.2.1,
      fun u hu => (sub_upper_ne_q ctx hsmall (by omega)
        (sub_leftSlot_mem ctx false pinR (by omega) (hsh u (hF's ▸ hu)))).symm⟩
    hp1_only_p := fun x hx hd => by
      show x = F'.pCur; rw [hF'pc, hcov.hpCur]; exact hp1_sep.2 x (hF'p ▸ hx) hd
    hq1_no_proc := fun x hx => hq1_sep.2 x (hF'p ▸ hx)
    hp1_ext := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      obtain ⟨hnb, hsd⟩ := Finset.mem_inter.mp hv
      have hvCh' := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hsd).1).1
      rw [hnb_p1] at hnb; simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
      rcases hnb with rfl | rfl | rfl | rfl
      · exact F'.hp_not_ch (hcov'.hpCur ▸ hvCh')
      · exact hfut_notch _ (ivP_mem_runFutureSet C r (E := E) (m := off) (j := off + 2) (by omega) (by omega)) hvCh'
      · cases hm : merge_here with
        | true => exact (F'.hq_sub _ (hF'q.symm ▸ hmerge_true hm)).2.2 hvCh'
        | false => exact hq0_not_ch_F' hm hvCh'
      · exact hfut_notch _ (ivQ_mem_runFutureSet C r (E := E) (m := off) (j := off + 1) (by omega) (by omega) htri1) hvCh'
    hq1_ext := hq1_ext_bd
    hqOld_not_p1q1 := fun hf q hq =>
      ⟨(hmerge_false hf).2.2 q (hF'q ▸ hq) |>.2.2.1, (hmerge_false hf).2.2 q (hF'q ▸ hq) |>.2.2.2.1⟩
    hsCur_not_p1q1 := fun hf u hu => by
      have hr1_s := hsh u (hF's ▸ hu)
      have hhasL : (subEffCol ctx false pinR 0).hasL = true := by
        rw [← sub_leftSlot_isSome ctx false pinR (by omega), hr1_s]; rfl
      exact absurd hhasL (by simp [hf])
    hqNew_nbs := fun hf x hx hd => by
      show x = F'.pCur; rw [hF'pc, hcov.hpCur]; exact (hmerge_false hf).2.1 x (hF'p ▸ hx) hd
    hr1_spec := fun u hu => by
      have hUr := sub_leftSlot_mem ctx false pinR (by omega) hu
      have huX := sub_upper_mem_X ctx hUr
      have hu_not_proc : u ∉ insert (ivP C r (off + 1)) (insert (ivQ C r (off + 1)) Fp.proc) := by
        simp only [Finset.mem_insert, not_or]
        refine ⟨(sub_upper_not_adj_any_p ctx hsmall (k := off + 1) (by omega) hUr).2.symm,
          (sub_upper_ne_q ctx hsmall (by omega) hUr).symm, fun hx => hEsep.hr0_fresh u hu (hF'p ▸ hx)⟩
      refine ⟨huX, hu_not_proc, fun x hx hd => ?_⟩
      simp only [Finset.mem_insert] at hx
      rcases hx with rfl | rfl | hxF
      · exact False.elim ((sub_upper_not_adj_any_p ctx hsmall (k := off + 1) (by omega) hUr).1 hd)
      · exact Or.inl rfl
      · right; refine ⟨hxF, ?_⟩
        by_cases hs' : F'.sCur = some u
        · exact Or.inl hs'
        · right
          have hxp : x ≠ F'.pCur := fun he =>
            (sub_upper_not_adj_any_p ctx hsmall (k := off) (by omega) hUr).1 (by rwa [he, hcov'.hpCur] at hd)
          have hmem := hcov'.hcov_inner x hxF hxp (Finset.mem_filter.mpr ⟨huX, hd⟩)
          rw [hF'pre, Finset.union_empty] at hmem
          rcases Finset.mem_union.mp hmem with hc | hdf
          · exact Finset.mem_sdiff.mpr ⟨hc, sub_leftSlot_zero_not_entryPending ctx false pinR hu⟩
          · exfalso
            rcases (mem_frontierDeferred_se F' u).mp hdf with heq | hq' | hs''
            · exact hr1_ne_p0 u hu (heq.trans hcov'.hpCur)
            · cases hm : merge_here with
              | true => exact hr1_ne_q0 u hu (Option.some.inj ((hF'q ▸ hq').symm.trans (hmerge_true hm)))
              | false => exact (hmerge_false hm).2.2 u (hF'q ▸ hq') |>.2.2.2.2.2.1 u hu rfl
            · exact hs' hs'' }
  let F1 := hS_step.nextFrontier
  have hF1_proc : F1.proc = insert (ivP C r (off + 1)) (insert (ivQ C r (off + 1)) F.proc) := by
    change insert (ivP C r (off + 1)) (insert (ivQ C r (off + 1)) F'.proc) = _; rw [hF'p]
  have hF1_ch_mem : ∀ v, v ∈ F1.charged →
      v = ivQ C r off ∨ v = ivP C r off ∨ (merge_here = false ∧ F.qCur = some v) ∨
      (v ∈ F'.charged ∧ v ∉ P) := by
    intro v hv
    have hv1 := (Finset.mem_sdiff.mp hv).1
    change v ∈ initStep1Charged Fp (ivQ C r off) merge_here (subEffCol ctx false pinR 0).hasL at hv1
    unfold initStep1Charged at hv1
    have hnot_s : ∀ w, Fp.sCur = some w → (subEffCol ctx false pinR 0).hasL = true := fun w hw => by
      rw [← sub_leftSlot_isSome ctx false pinR (by omega), hsh w (hF's ▸ hw)]; rfl
    rcases Finset.mem_insert.mp hv1 with rfl | hv2
    · exact Or.inl rfl
    · rcases Finset.mem_insert.mp hv2 with rfl | hv3
      · exact Or.inr (Or.inl hcov'.hpCur)
      · cases hm : merge_here with
        | true =>
          simp only [hm, Bool.not_true] at hv3
          cases hL : (subEffCol ctx false pinR 0).hasL with
          | true => simp only [hL, Bool.not_true] at hv3; exact Or.inr (Or.inr (Or.inr (Finset.mem_sdiff.mp hv3)))
          | false =>
            simp only [hL, Bool.not_false, ite_true] at hv3
            rcases mem_insOpt_se.mp hv3 with hs' | hc
            · exact absurd (hnot_s _ hs') (by simp [hL])
            · exact Or.inr (Or.inr (Or.inr (Finset.mem_sdiff.mp hc)))
        | false =>
          simp only [hm, Bool.not_false, ite_true] at hv3
          rcases mem_insOpt_se.mp hv3 with hq' | hv4
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, by rw [← hF'q]; exact hq'⟩))
          · cases hL : (subEffCol ctx false pinR 0).hasL with
            | true => simp only [hL, Bool.not_true] at hv4; exact Or.inr (Or.inr (Or.inr (Finset.mem_sdiff.mp hv4)))
            | false =>
              simp only [hL, Bool.not_false, ite_true] at hv4
              rcases mem_insOpt_se.mp hv4 with hs' | hc
              · exact absurd (hnot_s _ hs') (by simp [hL])
              · exact Or.inr (Or.inr (Or.inr (Finset.mem_sdiff.mp hc)))
  have hp0_ch1 : ivP C r off ∈ F1.charged := by
    refine Finset.mem_sdiff.mpr ⟨?_, fun h => ?_⟩
    · show ivP C r off ∈ initStep1Charged Fp (ivQ C r off) merge_here (subEffCol ctx false pinR 0).hasL
      unfold initStep1Charged; exact Finset.mem_insert_of_mem (by rw [show Fp.pCur = ivP C r off from hcov'.hpCur]; exact Finset.mem_insert_self _ _)
    · rcases mem_insOpt_se.mp h with h1 | h0
      · exact hr1_ne_p0 _ h1 rfl
      · exact Finset.notMem_empty _ h0
  have hq0_ch1 : ivQ C r off ∈ F1.charged := by
    refine Finset.mem_sdiff.mpr ⟨?_, fun h => ?_⟩
    · show ivQ C r off ∈ initStep1Charged Fp (ivQ C r off) merge_here (subEffCol ctx false pinR 0).hasL
      unfold initStep1Charged; exact Finset.mem_insert_self _ _
    · rcases mem_insOpt_se.mp h with h1 | h0
      · exact hr1_ne_q0 _ h1 rfl
      · exact Finset.notMem_empty _ h0
  have hF'_to_F1 : ∀ v, v ∈ F'.charged ∪ F'.deferred → v ∈ F1.charged ∪ runDeferred F1 ∪ P := by
    intro v hv
    by_cases hvP : v ∈ P
    · exact Finset.mem_union_right _ hvP
    · by_cases hvL : r1 = some v
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          ((mem_deferred (F := F1)).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hvL)))))))
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨?_, fun h => ?_⟩))
        · show v ∈ initStep1Charged Fp (ivQ C r off) merge_here (subEffCol ctx false pinR 0).hasL
          rcases Finset.mem_union.mp hv with hc | hd
          · have hcs : v ∈ Fp.charged := Finset.mem_sdiff.mpr ⟨hc, hvP⟩
            unfold initStep1Charged
            cases merge_here <;> cases (subEffCol ctx false pinR 0).hasL <;> simp [mem_insOpt_se, hcs]
          · rcases (mem_frontierDeferred_se F' v).mp hd with rfl | hq' | hs'
            · unfold initStep1Charged; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            · cases hm : merge_here with
              | true =>
                have hqe := Option.some.inj ((hF'q ▸ hq').symm.trans (hmerge_true hm))
                unfold initStep1Charged; rw [hqe]; exact Finset.mem_insert_self _ _
              | false =>
                unfold initStep1Charged
                exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (by exact mem_insOpt_se.mpr (Or.inl (show Fp.qCur = some v from hq'))))
            · exact absurd (hsh v (hF's ▸ hs')) hvL
        · rcases mem_insOpt_se.mp h with h1 | h0
          · exact hvL h1
          · exact Finset.notMem_empty _ h0
  have hready : SubRunReady C r ctx false pinR F.proc F.proc 0 F1 := by
    refine ⟨by omega, Finset.Subset.rfl, fun x hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hF'p ▸ hx)),
      ?_, rfl, rfl, rfl, rfl, rfl, rfl, (fun _ h => by cases h), ?_, ?_, (fun _ h => by omega)⟩
    · intro x hx; rw [hF1_proc] at hx
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact Or.inr (Or.inl ⟨0, le_rfl, Or.inl (by simp)⟩)
      · rcases Finset.mem_insert.mp hx1 with rfl | hx2
        · exact Or.inr (Or.inl ⟨0, le_rfl, Or.inr (by simp)⟩)
        · exact Or.inl hx2
    · intro u hu hch
      have huP := sub_pendingFrom_subset ctx false pinR 0 hu
      obtain ⟨j, _, hUj⟩ := sub_entryPending_upper ctx false pinR huP
      rcases hF1_ch_mem u hch with rfl | rfl | ⟨hm, hq'⟩ | ⟨_, hnotP⟩
      · exact sub_upper_ne_q ctx hsmall (by omega) hUj rfl
      · exact (sub_upper_not_adj_any_p ctx hsmall (k := off) (by omega) hUj).2 rfl
      · exact (hmerge_false hm).2.2 u hq' |>.2.2.2.2.1 huP
      · exact hnotP huP
    · intro u hu hch
      have huP := sub_rightSlot_mem_entryPending ctx hsmall false pinR (by omega) hu
      have hUr := sub_rightSlot_mem ctx false pinR (by omega) hu
      rcases hF1_ch_mem u hch with rfl | rfl | ⟨hm, hq'⟩ | ⟨_, hnotP⟩
      · exact sub_upper_ne_q ctx hsmall (by omega) hUr rfl
      · exact (sub_upper_not_adj_any_p ctx hsmall (k := off) (by omega) hUr).2 rfl
      · exact (hmerge_false hm).2.2 u hq' |>.2.2.2.2.1 huP
      · exact hnotP huP
  have hwin : SubRunWinInv C r ctx false pinR E 0 Wx U F.proc F1 := by
    refine ⟨by omega, hE_lo, hE_le, ?_, ?_, Or.inl ?_, ⟨hq1_sep.1, fun x hx hd => absurd hd (hq1_sep.2 x hx)⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨by show ivP C r (off + 1) = ivP C r (off + 0 + 1); simp, ?_, ?_, ?_⟩
      · rw [Nat.add_zero, prev_intVert_succ]; change ivP C r off ∈ F1.proc
        rw [hF1_proc]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by unfold ivP; rw [← hcov.hpCur]; exact F.hp_mem))
      · rw [Nat.add_zero, prev_intVert_succ]; exact hp0_ch1
      · intro x hx hna v hv
        rw [hF1_proc] at hx
        rcases Finset.mem_insert.mp hx with rfl | hx1
        · exact absurd (Or.inl rfl) hna
        · rcases Finset.mem_insert.mp hx1 with rfl | hxF
          · exact absurd (Or.inr (Or.inl rfl)) hna
          · by_cases hxp : x = F.pCur
            · rw [hxp, hcov.hpCur] at hv
              rcases Finset.mem_insert.mp (hp0_nbs hv) with rfl | hv1
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_deferred (F := F1)).mpr (Or.inl rfl)))
              · rcases Finset.mem_insert.mp hv1 with rfl | hcd
                · exact Finset.mem_union_left _ (Finset.mem_union_left _ hq0_ch1)
                · rcases Finset.mem_union.mp hcd with hc | hd
                  · exact hF'_to_F1 v (Finset.mem_union_left _ (hF'ch ▸ Finset.mem_union_left _ hc))
                  · exact hF'_to_F1 v (Finset.mem_union_right _ (by
                      rcases (mem_frontierDeferred_se F v).mp hd with rfl | hq' | hs'
                      · exact (mem_frontierDeferred_se F' _).mpr (Or.inl hF'pc.symm)
                      · exact (mem_frontierDeferred_se F' _).mpr (Or.inr (Or.inl (hF'q.trans hq')))
                      · exact (mem_frontierDeferred_se F' _).mpr (Or.inr (Or.inr (hF's.trans hs')))))
            · have hmem := hcov'.hcov_inner x (hF'p ▸ hxF) (hF'pc ▸ hxp) hv
              rw [hF'pre, Finset.union_empty] at hmem
              exact hF'_to_F1 v hmem
    · intro v hvX hvNot hvProc
      by_cases hvq0 : v = ivQ C r off
      · subst hvq0; exact Finset.mem_union_left _ hq0_ch1
      have hvNotW : v ∉ W := by
        simp only [W, Finset.mem_insert, Finset.mem_union, not_or]
        simp only [Finset.mem_union, not_or, Nat.add_zero] at hvNot
        refine ⟨hvq0, ⟨⟨hvNot.1.1.1, fun hF => ?_⟩, hvNot.1.2⟩⟩
        · rcases ((mem_runFutureSet_iff C r E off).mp hF).2 with ⟨j, hj1, hj2, rfl⟩ | ⟨j, hj1, hj2, rfl⟩
          · by_cases hj : j = off + 1
            · subst hj; exact hvProc (hF1_proc ▸ Finset.mem_insert_self _ _)
            · exact hvNot.1.1.2 (ivP_mem_runFutureSet C r (E := E) (m := off + 1) (j := j) (by omega) hj2)
          · by_cases hj : j = off + 1
            · subst hj; exact hvProc (hF1_proc ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            · exact hvNot.1.1.2 ((mem_runFutureSet_iff C r E (off + 1)).mpr ⟨hvX, Or.inr ⟨j, by omega, hj2, rfl⟩⟩)
      have hcd := hcompl' v hvX hvNotW (fun h => hvProc (hF1_proc ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hF'p ▸ h))))
      rcases Finset.mem_union.mp (hF'_to_F1 v hcd) with hcd1 | hp'
      · exact hcd1
      · exact False.elim (hvNot (Finset.mem_union_right _ hp'))
    · intro v hv; rw [hnb_p1] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp0_ch1)
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hq0_ch1)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · intro y hy hch
      rcases hF1_ch_mem y hch with rfl | rfl | ⟨hm, hq'⟩ | ⟨hc', _⟩
      · exact (hWx0 _ hy).2 rfl
      · exact (hWx0 _ hy).1 rfl
      · exact (hmerge_false hm).2.2 _ hq' |>.2.2.2.2.2.2.1 _ hy rfl
      · exact hWx_notch y hy hc'
    · intro v hv hch
      rw [Nat.add_zero] at hv
      have hv0 : v ∈ runFutureSet C r E off := by
        rcases ((mem_runFutureSet_iff C r E (off + 1)).mp hv).2 with ⟨j, hj1, hj2, rfl⟩ | ⟨j, hj1, hj2, rfl⟩
        · exact ivP_mem_runFutureSet C r (E := E) (m := off) (j := j) (by omega) hj2
        · exact (mem_runFutureSet_iff C r E off).mpr ⟨((mem_runFutureSet_iff C r E (off + 1)).mp hv).1, Or.inr ⟨j, by omega, hj2, rfl⟩⟩
      rcases hF1_ch_mem v hch with rfl | rfl | ⟨hm, hq'⟩ | ⟨hc', _⟩
      · rcases ((mem_runFutureSet_iff C r E (off + 1)).mp hv).2 with ⟨j, hj1, hj2, h⟩ | ⟨j, hj1, hj2, h⟩
        · exact (interval_p_q_dist_gt_one_left C r ctx.hT (j₁ := off) (j₂ := j) (by omega) (by omega)).2.2 h
        · exact (interval_q_q_dist_gt_one C r ctx.hT (j₁ := off) (j₂ := j) (by omega) (by omega)).2.2 h
      · rcases ((mem_runFutureSet_iff C r E (off + 1)).mp hv).2 with ⟨j, hj1, hj2, h⟩ | ⟨j, hj1, hj2, h⟩
        · exact (interval_p_p_dist_gt_one C r (j₁ := off) (j₂ := j) (by omega) (by omega)).2.2 h
        · exact (interval_p_q_dist_gt_one_right C r ctx.hT (j₁ := off) (j₂ := j) (by omega) (by omega)).2.2 h
      · exact (hmerge_false hm).2.2 _ hq' |>.2.2.2.2.2.2.2.2 hv
      · exact hfut_notch v hv0 hc'
    · refine Finset.disjoint_left.mpr fun x hx hxU => ?_
      rw [hF1_proc] at hx
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact hU.hp _ hxU (off + 1) (by omega) (by omega) rfl
      · rcases Finset.mem_insert.mp hx1 with rfl | hxF
        · exact hU.hq _ hxU (off + 1) (by omega) (by omega) rfl
        · exact Finset.disjoint_left.mp hU_init.1 hxF hxU
    · intro u hu hch
      rcases hF1_ch_mem u hch with rfl | rfl | ⟨hm, hq'⟩ | ⟨hc', _⟩
      · exact (hU0_pq _ hu).2 rfl
      · exact (hU0_pq _ hu).1 rfl
      · exact (hmerge_false hm).2.2 _ hq' |>.2.2.2.2.2.2.2.1 _ hu rfl
      · exact hU_notch u hu hc'
    · refine Finset.disjoint_left.mpr fun u hu hd => ?_
      rcases (mem_deferred (F := F1)).mp hd with rfl | rfl | ht0 | hs0 | hr0 | hrn0
      · exact hU.hp _ hu (off + 1) (by omega) (by omega) rfl
      · exact hU.hq _ hu (off + 1) (by omega) (by omega) rfl
      · cases ht0
      · cases hs0
      · exact hU.hupper _ hu ⟨0, by omega⟩ (sub_leftSlot_mem ctx false pinR (by omega) hr0)
      · cases hrn0
    · intro x hx hna hxa
      rw [hF1_proc] at hx
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact absurd (Or.inl rfl) hna
      · rcases Finset.mem_insert.mp hx1 with rfl | hxF
        · exact absurd (Or.inr (Or.inl rfl)) hna
        · exact absurd hxF hxa
    · intro u hu hnot0
      have hslot := (sub_entryPending_diff_init ctx hsmall false pinR hsz hu hnot0)
      exact Finset.mem_union_right _ (mem_insOpt_se.mpr (Or.inl hslot))
  have hsound_pre : AnchoredPrepay.SoundPool10Pre F.proc P F1 F.proc (subActivePending ctx false pinR 0)
      (poolInitRunFromFrontier F.qCur.isSome merge_here
        (subEffCol ctx false pinR 0).hasL (subEffCol ctx false pinR 0).qExt pool) := by
    rw [subActivePending_zero]
    have hpool1 : PrefixPrepay.SoundPool10Pre F1 F.proc P
        (poolInitRunFromFrontier F.qCur.isSome merge_here
          (subEffCol ctx false pinR 0).hasL (subEffCol ctx false pinR 0).qExt pool) := by
      refine soundPool_paretoMap (leB := DP10.leBool)
        (fun _ _ hle hs => PrefixPrepay.SoundDP10Pre.mono_leBool hle hs) ?_ hpool_pre
      intro d hd
      exact init_pre_from_frontier hS_step hd (fun x hx => hF'p ▸ hx) Finset.subset_union_right hPX
        (fun u hu => by
          obtain ⟨j, _, hUj⟩ := sub_entryPending_upper ctx false pinR hu
          rw [show Fp.pCur = ivP C r off from hcov'.hpCur]
          exact (sub_upper_not_adj_any_p ctx hsmall (k := off) (by omega) hUj).1)
        (Finset.disjoint_left.mpr fun u hu hx => by
          obtain ⟨j, _, hUj⟩ := sub_entryPending_upper ctx false pinR hu
          rw [hF1_proc] at hx
          rcases Finset.mem_insert.mp hx with rfl | hx1
          · exact (sub_upper_not_adj_any_p ctx hsmall (k := off + 1) (by omega) hUj).2 rfl
          · rcases Finset.mem_insert.mp hx1 with rfl | hxF
            · exact sub_upper_ne_q ctx hsmall (by omega) hUj rfl
            · exact hEsep.hpend_fresh u hu hxF)
    exact AnchoredPrepay.SoundPool10Pre.of_initial (sub_pendingFrom_subset ctx false pinR 0) hpool1
  exact ⟨F1, hF1_proc, hready, hwin, hsound_pre⟩

/-- **Unified `SubStripCtx` Entry from `Frontier` (`sub_init_fromFrontier_win`):**
Works for BOTH `off = 0` (`m5e`/`mnte`/`m5i`-L/`mnti`-L, `merge_here = F.qCur.isSome`)
AND `off = 1` (`A5`/`Ant`/`doubleEnd` after the first plain step, `merge_here = false`). -/
theorem sub_init_fromFrontier_win {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
    {rule : RuleSpec} (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ctx : SubStripCtx C (cycShift (numIntervals_pos C) r0 t) off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) (hsz : 1 ≤ sz) (pinR : Bool)
    {E : ℕ} (hE_lo : off + sz + 2 ≤ E) (hE_le : E ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    {Wx U : Finset Plane}
    (hU : SubRunUSep C (cycShift (numIntervals_pos C) r0 t) ctx E U)
    (hU0 : v10Upper C (cycShift (numIntervals_pos C) r0 t) (off + 1) \ ctx.U ⟨0, by omega⟩ ⊆ U)
    (hWx0 : ∀ y ∈ Wx, ivP C (cycShift (numIntervals_pos C) r0 t) off ≠ y ∧
      ivQ C (cycShift (numIntervals_pos C) r0 t) off ≠ y)
    (hU0_pq : ∀ u ∈ U, ivP C (cycShift (numIntervals_pos C) r0 t) off ≠ u ∧
      ivQ C (cycShift (numIntervals_pos C) r0 t) off ≠ u)
    (htri0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) off))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (off + 1))).card = 4)
    {F : Frontier M} {pool : List DP13}
    (hcov : OuterStepBridge.FrontierCov C F (intVert C (cycShift (numIntervals_pos C) r0 t) off))
    (hpool : SoundPool13 F pool) (hpre_empty : F.preSet = ∅)
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F.proc)
    (hp0_nbs : unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) off) ⊆
      insert (ivP C (cycShift (numIntervals_pos C) r0 t) (off + 1))
        (insert (ivQ C (cycShift (numIntervals_pos C) r0 t) off) (F.charged ∪ F.deferred)))
    (hWx_ch : ∀ y ∈ Wx, y ∉ F.charged)
    (hfut_ch : ∀ v ∈ runFutureSet C (cycShift (numIntervals_pos C) r0 t) E off, v ∉ F.charged)
    (hU_init : Disjoint F.proc U ∧ (∀ u ∈ U, u ∉ F.charged) ∧ (∀ u ∈ U, F.sCur ≠ some u))
    (hsh : ∀ u, F.sCur = some u → subLeftSlot ctx false pinR 0 = some u)
    (hp1_sep : ivP C (cycShift (numIntervals_pos C) r0 t) (off + 1) ∉ F.proc ∧
      ∀ x ∈ F.proc, dist x (ivP C (cycShift (numIntervals_pos C) r0 t) (off + 1)) = 1 →
        x = ivP C (cycShift (numIntervals_pos C) r0 t) off)
    (hq1_sep : ivQ C (cycShift (numIntervals_pos C) r0 t) (off + 1) ∉ F.proc ∧
      ∀ x ∈ F.proc, dist x (ivQ C (cycShift (numIntervals_pos C) r0 t) (off + 1)) ≠ 1)
    (hEsep : SubEntrySep C (cycShift (numIntervals_pos C) r0 t) E ctx false pinR F.proc)
    (merge_here : Bool)
    (hmerge_true : merge_here = true → F.qCur = some (ivQ C (cycShift (numIntervals_pos C) r0 t) off))
    (hmerge_false : merge_here = false →
      ivQ C (cycShift (numIntervals_pos C) r0 t) off ∉ F.charged ∧
      (∀ x ∈ F.proc, dist x (ivQ C (cycShift (numIntervals_pos C) r0 t) off) = 1 →
        x = ivP C (cycShift (numIntervals_pos C) r0 t) off) ∧
      (∀ q, F.qCur = some q →
        q ≠ ivP C (cycShift (numIntervals_pos C) r0 t) (off + 1) ∧
        q ≠ ivQ C (cycShift (numIntervals_pos C) r0 t) (off + 1) ∧
        dist (ivP C (cycShift (numIntervals_pos C) r0 t) (off + 1)) q ≠ 1 ∧
        dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (off + 1)) q ≠ 1 ∧
        q ∉ subEntryPending ctx false pinR ∧ (∀ u, subLeftSlot ctx false pinR 0 = some u → q ≠ u) ∧
        (∀ y ∈ Wx, q ≠ y) ∧ (∀ u ∈ U, q ≠ u) ∧
        q ∉ runFutureSet C (cycShift (numIntervals_pos C) r0 t) E (off + 1))) :
    let r' := cycShift (numIntervals_pos C) r0 t
    ∃ F1 : RunFrontier M,
      SubRunReady C r' ctx false pinR F.proc F.proc 0 F1 ∧
      SubRunWinInv C r' ctx false pinR E 0 Wx U F.proc F1 ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F1.proc ∧
      AnchoredPrepay.SoundPool10Pre F.proc (subEntryPending ctx false pinR) F1 F.proc
        (subActivePending ctx false pinR 0)
        (poolInitRunFromFrontier F.qCur.isSome merge_here
          (subEffCol ctx false pinR 0).hasL (subEffCol ctx false pinR 0).qExt pool) := by
  obtain ⟨F1, hF1p, hready, hwin, hpool1⟩ := sub_init_fromFrontier_core ctx hsmall hsz pinR
    hE_lo hE_le hU hU0 hWx0 hU0_pq htri0 hdeg1 hcov hpool hpre_empty hp0_nbs
    hWx_ch hfut_ch hU_init hsh hp1_sep hq1_sep hEsep merge_here hmerge_true hmerge_false
  have hD := ctx.hM
  have hown1 : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F1.proc := by
    rw [hF1p]
    exact ownedBefore_insert C
      (ownedBefore_insert C hown
        (Or.inr ⟨blockOf rule.la t, Nat.lt_succ_self _, OuterMidCorner.blockOf_lt_length nodeGeom ht, .deep,
          interval_q_leftDeep hg ht hnm1 (j := off + 1) (by omega) (ctx.htri 0 (by omega))⟩))
      (Or.inr ⟨blockOf rule.la t, Nat.lt_succ_self _, OuterMidCorner.blockOf_lt_length nodeGeom ht, .deep,
        interval_p_leftDeep hg ht hnm1 (j := off + 1) (by omega)⟩)
  exact ⟨F1, hready, hwin, hown1, hpool1⟩

/-- Interval-local core for `sub_init_fromM1_win` (`off = 0`, arbitrary `sz ≥ 1`, `pinR`, `Wx`, `U`). -/
private lemma sub_init_fromM1_core (ctx : SubStripCtx C r 0 sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) (hsz : 1 ≤ sz) (pinR : Bool)
    {E : ℕ} (hE_lo : sz + 2 ≤ E) (hE_le : E ≤ intLen C r)
    {Wx U : Finset Plane}
    (hU : SubRunUSep C r ctx E U)
    (hU0 : v10Upper C r 1 \ ctx.U ⟨0, by omega⟩ ⊆ U)
    (hWx0 : ∀ y ∈ Wx, ivP C r 0 ≠ y ∧ ivQ C r 0 ≠ y ∧ dist (ivQ C r 0) y ≠ 1)
    (hU0_pq : ∀ u ∈ U, ivP C r 0 ≠ u ∧ ivQ C r 0 ≠ u ∧ dist (ivQ C r 0) u ≠ 1)
    (htri0 : isTriEdge M.X C (intVert C r 0))
    (hdeg1 : (unitNbs M.X (ivP C r 1)).card = 4)
    {Fm : M1OutFrontier M} {pool : List DP14}
    (hcov : OuterStepBridge.M1OutCov C Fm (intVert C r 0)) (hpool : SoundPoolM1Out Fm pool)
    (hWx_ch : ∀ y ∈ Wx, y ∉ Fm.charged) (hfut_ch : ∀ v ∈ runFutureSet C r E 0, v ∉ Fm.charged)
    (hU_init : Disjoint Fm.proc U ∧ (∀ u ∈ U, u ∉ Fm.charged) ∧ (∀ u ∈ U, Fm.qLeft ≠ some u))
    (hp1_sep : ivP C r 1 ∉ Fm.proc ∧ ∀ x ∈ Fm.proc, dist x (ivP C r 1) = 1 → x = ivP C r 0)
    (hq0_sep : ivQ C r 0 ∉ Fm.proc ∧ ivQ C r 0 ∉ Fm.charged ∧
      ∀ x ∈ Fm.proc, dist x (ivQ C r 0) = 1 → x = ivP C r 0 ∨ Fm.qLeft = some x)
    (hq1_sep : ivQ C r 1 ∉ Fm.proc ∧ ∀ x ∈ Fm.proc, dist x (ivQ C r 1) ≠ 1)
    (hqL_sep : ∀ q, Fm.qLeft = some q →
      q ≠ ivP C r 1 ∧ dist (ivP C r 1) q ≠ 1 ∧
      q ≠ ivQ C r 0 ∧ q ≠ ivQ C r 1 ∧ dist (ivQ C r 1) q ≠ 1 ∧
      q ∉ subEntryPending ctx false pinR ∧ (∀ u, subLeftSlot ctx false pinR 0 = some u → q ≠ u) ∧
      (∀ y ∈ Wx, q ≠ y) ∧ q ∉ runFutureSet C r E 1)
    (hEsep : SubEntrySep C r E ctx false pinR (insert (ivQ C r 0) Fm.proc))
    (hpend_q0 : ∀ u ∈ subEntryPending ctx false pinR, dist (ivQ C r 0) u ≠ 1)
    (selected : Bool)
    (hqb : selected = true →
      (unitNbs M.X (ivQ C r 0) \ {ivP C r 0, ivP C r 1, ivQ C r 1}).card ≤
        if ctx.subColState 0 = .st2 then 1 else 2) :
    let anchor := insert (ivQ C r 0) Fm.proc
    ∃ F1 : RunFrontier M,
      F1.proc = insert (ivP C r 1) (insert (ivQ C r 1) anchor) ∧
      SubRunReady C r ctx false pinR anchor anchor 0 F1 ∧
      SubRunWinInv C r ctx false pinR E 0 Wx U anchor F1 ∧
      AnchoredPrepay.SoundPool10Pre anchor (subEntryPending ctx false pinR) F1 anchor
        (subActivePending ctx false pinR 0)
        (poolInitRunFromM1 selected (subEffCol ctx false pinR 0).hasL
          (decide (ctx.subColState 0 = .st2)) (subEffCol ctx false pinR 0).qExt
          (if ctx.subColState 0 = .st2 then 1 else 2) pool) := by
  classical
  have hD : 0 + sz + 2 ≤ intLen C r := ctx.hM
  have htri1 : isTriEdge M.X C (intVert C r 1) := by simpa only [Nat.zero_add] using ctx.htri 0 (by omega)
  have h0 : intVert C r 0 = deg3Idx C r := intVert_zero C r
  have hnb0 : unitNbs M.X (ivP C r 0) = {C.poly.v (C.poly.prev (intVert C r 0)), ivP C r 1, ivQ C r 0} := by
    obtain ⟨-, -, -, -, hnb0'⟩ := OuterClose.deg3_unitNbs_of_tri_out C (intVert C r 0) (by rw [h0]; exact deg3Idx_deg C r) htri0
    rw [next_intVert] at hnb0'; exact hnb0'
  have hnb_p1 : unitNbs M.X (ivP C r 1) = {ivP C r 0, ivP C r 2, ivQ C r 0, ivQ C r 1} := by
    have hpv : C.poly.prev (intVert C r 1) = intVert C r 0 := prev_intVert_succ C r 0
    have hh := (OuterChordBridge.deg4_tri_tri_unitNbs C (intVert C r 1) hdeg1
      (by rw [hpv]; exact htri0) htri1).2.2.2.2.2.2.2
    rw [hpv, next_intVert] at hh; exact hh
  let W : Finset Plane := insert (ivQ C r 0) (Wx ∪ runFutureSet C r E 0 ∪ U)
  obtain ⟨Fm', hF'p, hF'ch, hF'pc, hF'q, _, hcov', hpool', hcompl'⟩ := outer_complChargeM1Out C hcov hpool W
  have hW_notch : ∀ y ∈ W, y ∉ Fm.charged → y ∉ Fm'.charged := fun y hyW hyc hy' => by
    rw [hF'ch] at hy'
    rcases Finset.mem_union.mp hy' with h | h
    · exact hyc h
    · exact (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hyW)))
  have hWx_notch : ∀ y ∈ Wx, y ∉ Fm'.charged := fun y hy =>
    hW_notch y (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ hy))) (hWx_ch y hy)
  have hfut_notch : ∀ v ∈ runFutureSet C r E 0, v ∉ Fm'.charged := fun v hv =>
    hW_notch v (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _ hv))) (hfut_ch v hv)
  have hU_notch : ∀ u ∈ U, u ∉ Fm'.charged := fun u hu =>
    hW_notch u (Finset.mem_insert_of_mem (Finset.mem_union_right _ hu)) (hU_init.2.1 u hu)
  have hq0_notch : ivQ C r 0 ∉ Fm'.charged := hW_notch _ (Finset.mem_insert_self _ _) hq0_sep.2.1
  let P := subEntryPending ctx false pinR
  let r1 := subLeftSlot ctx false pinR 0
  let Fp := prepayM1Frontier Fm' P
  have hPX : P ⊆ M.X := fun _ hu => sub_entryPending_mem_X ctx false pinR hu
  have hP_contact : ∀ x ∈ Fm'.proc, x ≠ Fm'.pCur → ∀ u ∈ P, dist x u = 1 → u ∈ Fm'.charged := by
    intro x hx hne u hu hdx
    obtain ⟨j, _, hUj⟩ := sub_entryPending_upper ctx false pinR hu
    rcases Finset.mem_union.mp (hcov'.hcov_inner x hx hne (Finset.mem_filter.mpr ⟨hPX hu, hdx⟩)) with hk | hnb
    · rcases Finset.mem_insert.mp hk with rfl | hqch
      · exact False.elim ((sub_upper_not_adj_any_p ctx hsmall (k := 0) (by omega) hUj).2 hcov'.hpCur.symm)
      · rcases mem_insOpt_se.mp hqch with hq' | hc
        · exact False.elim ((hqL_sep u (hF'q ▸ hq')).2.2.2.2.2.1 hu)
        · exact hc
    · rw [hcov'.hpCur] at hnb
      exact False.elim ((sub_upper_not_adj_any_p ctx hsmall (k := 0) (by omega) hUj).1 (Finset.mem_filter.mp hnb).2)
  have hpool_pre : SoundPoolM1Out Fp pool := soundPoolM1Out_prepayFrontier P hpool' hP_contact
  have hr1_ne_p0 : ∀ u, r1 = some u → u ≠ ivP C r 0 := fun u hu =>
    (sub_upper_not_adj_any_p ctx hsmall (k := 0) (by omega) (sub_leftSlot_mem ctx false pinR (by omega) hu)).2.symm
  have hr1_ne_q0 : ∀ u, r1 = some u → u ≠ ivQ C r 0 := fun u hu =>
    (sub_upper_ne_q ctx hsmall (by omega) (sub_leftSlot_mem ctx false pinR (by omega) hu)).symm
  have hr1_st2 : ∀ u, r1 = some u → ctx.subColState 0 = .st2 := fun u hu => by
    have hhasL : (subEffCol ctx false pinR 0).hasL = true := by
      rw [← sub_leftSlot_isSome ctx false pinR (by omega)]
      change r1.isSome = true; rw [hu]; rfl
    have hne1L : ctx.subColState 0 ≠ .st1L := fun h => by
      have := ((ctx.sub_colState_st1L_iff (by omega)).mp h).2.1; omega
    have hne3 := ctx.sub_colState_ne_st3 hsmall 0
    cases hc : ctx.subColState 0 with
    | st0 => simp [subEffCol, hc, V10ColState.hasL] at hhasL
    | st1L => exact absurd hc hne1L
    | st1R => simp [subEffCol, hc, V10ColState.hasL] at hhasL
    | st1X =>
      by_cases h2 : 0 + 1 = sz ∧ pinR = true <;> simp [subEffCol, hc, h2, V10ColState.hasL] at hhasL
    | st2 => rfl
    | st3 => exact absurd hc hne3
  have hq1_ext_bd : (unitNbs M.X (ivQ C r 1) ∩ (Fp.charged \ insOpt r1 ∅)).card ≤
      (subEffCol ctx false pinR 0).qExt := by
    apply sub_col0_qExt_bound ctx hsmall false pinR hsz
    · intro v hv
      obtain ⟨hvNb, hvSD⟩ := Finset.mem_inter.mp hv
      have hvCh' : v ∈ Fm'.charged := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hvSD).1).1
      have hvV10 : v ∈ v10Upper C r 1 := by
        rw [v10Upper_eq le_rfl]
        refine Finset.mem_sdiff.mpr ⟨hvNb, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro he; exact hfut_notch v (he ▸ ivP_mem_runFutureSet C r (E := E) (m := 0) (j := 1) (by omega) (by omega)) hvCh'
        · intro he; exact hfut_notch v (he ▸ ivP_mem_runFutureSet C r (E := E) (m := 0) (j := 2) (by omega) (by omega)) hvCh'
        · intro he; exact hq0_notch (he ▸ hvCh')
        · intro he
          exact hfut_notch v ((mem_runFutureSet_iff C r E 0).mpr ⟨Fm'.hcharged_sub hvCh', Or.inr ⟨2, by omega, by omega, he⟩⟩) hvCh'
      by_contra hnotU
      exact hU_notch v (hU0 (Finset.mem_sdiff.mpr ⟨hvV10, hnotU⟩)) hvCh'
    · intro u hu hv; exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).2).1).2 hu
    · intro u hu hv; exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).2).2 (mem_insOpt_se.mpr (Or.inl hu))
  let hS_step : M1RunInitStep Fp selected (subEffCol ctx false pinR 0).hasL
      (decide (ctx.subColState 0 = .st2)) (subEffCol ctx false pinR 0).qExt
      (if ctx.subColState 0 = .st2 then 1 else 2) := {
    p1 := ivP C r 1, q1 := ivQ C r 1, qB := ivQ C r 0, r1 := r1
    hp1_X := C.mem_X _, hq1_X := ivQ_mem_X C r htri1, hqB_X := ivQ_mem_X C r htri0
    hr1_eq := sub_leftSlot_isSome ctx false pinR (by omega)
    hp1_fresh := ⟨by show ivP C r 1 ∉ Fm'.proc; rw [hF'p]; exact hp1_sep.1,
      fun hc => hfut_notch _ (ivP_mem_runFutureSet C r (E := E) (m := 0) (j := 1) (by omega) (by omega)) (Finset.mem_sdiff.mp hc).1,
      fun h => by have hd := (ivQ_dists C r 0).2; rw [← h, dist_self] at hd; norm_num at hd,
      fun q hq => (hqL_sep q (hF'q ▸ hq)).1⟩
    hq1_fresh := ⟨by show ivQ C r 1 ∉ Fm'.proc; rw [hF'p]; exact hq1_sep.1,
      fun hc => hfut_notch _ (ivQ_mem_runFutureSet C r (E := E) (m := 0) (j := 1) (by omega) (by omega) htri1) (Finset.mem_sdiff.mp hc).1,
      fun h => by have hd := (ivQ_dists C r 1).1; rw [h, dist_self] at hd; norm_num at hd,
      fun h => (ivQ_succ_dist_ge_one C r ctx.hT (j := 0) (by omega)).2 h.symm,
      fun q hq => (hqL_sep q (hF'q ▸ hq)).2.2.2.1⟩
    hqB_fresh := ⟨by show ivQ C r 0 ∉ Fm'.proc; rw [hF'p]; exact hq0_sep.1,
      fun hc => hq0_notch (Finset.mem_sdiff.mp hc).1,
      fun q hq => (hqL_sep q (hF'q ▸ hq)).2.2.1⟩
    hp1_only_p := fun x hx hd => by show x = Fm'.pCur; rw [hF'pc, hcov.hpCur]; exact hp1_sep.2 x (hF'p ▸ hx) hd
    hp1_ext := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      obtain ⟨hnb, hsd⟩ := Finset.mem_inter.mp hv
      have hvCh' := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hsd).1).1
      rw [hnb_p1] at hnb; simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
      rcases hnb with rfl | rfl | rfl | rfl
      · exact Fm'.hp_not_ch (hcov'.hpCur ▸ hvCh')
      · exact hfut_notch _ (ivP_mem_runFutureSet C r (E := E) (m := 0) (j := 2) (by omega) (by omega)) hvCh'
      · exact hq0_notch hvCh'
      · exact hfut_notch _ (ivQ_mem_runFutureSet C r (E := E) (m := 0) (j := 1) (by omega) (by omega) htri1) hvCh'
    hp1_no_qL := fun q hq => (hqL_sep q (hF'q ▸ hq)).2.1
    hq1_no_proc := fun x hx => hq1_sep.2 x (hF'p ▸ hx)
    hq1_ext := hq1_ext_bd
    hq1_no_qL := fun q hq => (hqL_sep q (hF'q ▸ hq)).2.2.2.2.1
    hqB_only_proc := fun x hx hd => by
      rcases hq0_sep.2.2 x (hF'p ▸ hx) hd with h | h
      · exact Or.inl (by show x = Fm'.pCur; rw [hF'pc, hcov.hpCur]; exact h)
      · exact Or.inr (by show Fm'.qLeft = some x; rw [hF'q]; exact h)
    hqB_ext := fun hsel => by
      refine (Finset.card_le_card ?_).trans (hqb hsel)
      intro v hv
      obtain ⟨hnb, hsd⟩ := Finset.mem_inter.mp hv
      have hvCh' := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hsd).1).1
      refine Finset.mem_sdiff.mpr ⟨hnb, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => Fm'.hp_not_ch (by rw [hcov'.hpCur]; show ivP C r 0 ∈ Fm'.charged; rw [← h]; exact hvCh'),
        fun h => hfut_notch v (h ▸ ivP_mem_runFutureSet C r (E := E) (m := 0) (j := 1) (by omega) (by omega)) hvCh',
        fun h => hfut_notch v (h ▸ ivQ_mem_runFutureSet C r (E := E) (m := 0) (j := 1) (by omega) (by omega) htri1) hvCh'⟩
    hr1_spec := fun u hu => by
      have hUr := sub_leftSlot_mem ctx false pinR (by omega) hu
      have huX := sub_upper_mem_X ctx hUr
      have hu_not_proc : u ∉ insert (ivP C r 1) (insert (ivQ C r 1) (insert (ivQ C r 0) Fp.proc)) := by
        simp only [Finset.mem_insert, not_or]
        refine ⟨(sub_upper_not_adj_any_p ctx hsmall (k := 1) (by omega) hUr).2.symm,
          (sub_upper_ne_q ctx hsmall (by omega) hUr).symm, hr1_ne_q0 u hu,
          fun hx => hEsep.hr0_fresh u hu (Finset.mem_insert_of_mem (hF'p ▸ hx))⟩
      refine ⟨huX, hu_not_proc, fun x hx hd => ?_, fun _ => decide_eq_true (hr1_st2 u hu)⟩
      simp only [Finset.mem_insert] at hx
      rcases hx with rfl | rfl | hxF
      · exact False.elim ((sub_upper_not_adj_any_p ctx hsmall (k := 1) (by omega) hUr).1 hd)
      · exact Or.inl rfl
      · right; refine ⟨hxF, ?_⟩
        have hxp : x ≠ Fm'.pCur := fun he =>
          (sub_upper_not_adj_any_p ctx hsmall (k := 0) (by omega) hUr).1 (by rwa [he, hcov'.hpCur] at hd)
        rcases Finset.mem_union.mp (hcov'.hcov_inner x hxF hxp (Finset.mem_filter.mpr ⟨huX, hd⟩)) with hk | hnb
        · rcases Finset.mem_insert.mp hk with heq | hqch
          · exact False.elim (hr1_ne_p0 u hu (heq.trans hcov'.hpCur))
          · rcases mem_insOpt_se.mp hqch with hq' | hc
            · exact False.elim ((hqL_sep u (hF'q ▸ hq')).2.2.2.2.2.2.1 u hu rfl)
            · exact Finset.mem_sdiff.mpr ⟨hc, sub_leftSlot_zero_not_entryPending ctx false pinR hu⟩
        · rw [hcov'.hpCur] at hnb
          exact False.elim ((sub_upper_not_adj_any_p ctx hsmall (k := 0) (by omega) hUr).1 (Finset.mem_filter.mp hnb).2) }
  let F1 := hS_step.nextFrontier
  let anchor := insert (ivQ C r 0) Fm.proc
  have hF1_proc : F1.proc = insert (ivP C r 1) (insert (ivQ C r 1) anchor) := by
    change insert (ivP C r 1) (insert (ivQ C r 1) (insert (ivQ C r 0) Fm'.proc)) = _; rw [hF'p]
  have hF1_ch_mem : ∀ v, v ∈ F1.charged →
      v = ivQ C r 0 ∨ v = ivP C r 0 ∨ Fm.qLeft = some v ∨ (v ∈ Fm'.charged ∧ v ∉ P) := by
    intro v hv
    have hv1 := (Finset.mem_sdiff.mp hv).1
    change v ∈ insert (ivQ C r 0) (insert Fm'.pCur (insOpt Fm'.qLeft Fp.charged)) at hv1
    rcases Finset.mem_insert.mp hv1 with rfl | hv2
    · exact Or.inl rfl
    · rcases Finset.mem_insert.mp hv2 with rfl | hv3
      · exact Or.inr (Or.inl hcov'.hpCur)
      · rcases mem_insOpt_se.mp hv3 with hq' | hc
        · exact Or.inr (Or.inr (Or.inl (hF'q ▸ hq')))
        · exact Or.inr (Or.inr (Or.inr (Finset.mem_sdiff.mp hc)))
  have hp0_ch1 : ivP C r 0 ∈ F1.charged := Finset.mem_sdiff.mpr
    ⟨Finset.mem_insert_of_mem (by rw [show Fp.pCur = ivP C r 0 from hcov'.hpCur]; exact Finset.mem_insert_self _ _),
     fun h => by rcases mem_insOpt_se.mp h with h1 | h0; exact hr1_ne_p0 _ h1 rfl; exact Finset.notMem_empty _ h0⟩
  have hq0_ch1 : ivQ C r 0 ∈ F1.charged := Finset.mem_sdiff.mpr
    ⟨Finset.mem_insert_self _ _,
     fun h => by rcases mem_insOpt_se.mp h with h1 | h0; exact hr1_ne_q0 _ h1 rfl; exact Finset.notMem_empty _ h0⟩
  have hFm'_to_F1 : ∀ v, v ∈ insert Fm'.pCur (insOpt Fm'.qLeft Fm'.charged) ∪ unitNbs M.X Fm'.pCur →
      v ∈ F1.charged ∪ runDeferred F1 ∪ P := by
    intro v hv
    by_cases hvP : v ∈ P
    · exact Finset.mem_union_right _ hvP
    · by_cases hvL : r1 = some v
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          ((mem_deferred (F := F1)).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hvL)))))))
      · rcases Finset.mem_union.mp hv with hk | hnb
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨?_, fun h => ?_⟩))
          · rcases Finset.mem_insert.mp hk with rfl | hqc
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            · rcases mem_insOpt_se.mp hqc with hq' | hc
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mem_insOpt_se.mpr (Or.inl hq')))
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mem_insOpt_se.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hc, hvP⟩))))
          · rcases mem_insOpt_se.mp h with h1 | h0
            · exact hvL h1
            · exact Finset.notMem_empty _ h0
        · rw [hcov'.hpCur, hnb0] at hnb; simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
          rcases hnb with rfl | rfl | rfl
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr
              ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mem_insOpt_se.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hcov'.hpPrev_ch, hvP⟩)))),
               fun h => by rcases mem_insOpt_se.mp h with h1 | h0; exact hvL h1; exact Finset.notMem_empty _ h0⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_deferred (F := F1)).mpr (Or.inl rfl)))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hq0_ch1)
  have hready : SubRunReady C r ctx false pinR anchor anchor 0 F1 := by
    refine ⟨by omega, Finset.Subset.rfl, fun x hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by
        rcases Finset.mem_insert.mp hx with rfl | hxF
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hF'p ▸ hxF))),
      ?_, rfl, rfl, rfl, rfl, rfl, rfl, (fun _ h => by cases h), ?_, ?_, (fun _ h => by omega)⟩
    · intro x hx; rw [hF1_proc] at hx
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact Or.inr (Or.inl ⟨0, le_rfl, Or.inl (by simp)⟩)
      · rcases Finset.mem_insert.mp hx1 with rfl | hxA
        · exact Or.inr (Or.inl ⟨0, le_rfl, Or.inr (by simp)⟩)
        · exact Or.inl hxA
    · intro u hu hch
      have huP := sub_pendingFrom_subset ctx false pinR 0 hu
      obtain ⟨j, _, hUj⟩ := sub_entryPending_upper ctx false pinR huP
      rcases hF1_ch_mem u hch with rfl | rfl | hq' | ⟨_, hnotP⟩
      · exact sub_upper_ne_q ctx hsmall (by omega) hUj rfl
      · exact (sub_upper_not_adj_any_p ctx hsmall (k := 0) (by omega) hUj).2 rfl
      · exact (hqL_sep u hq').2.2.2.2.2.1 huP
      · exact hnotP huP
    · intro u hu hch
      have huP := sub_rightSlot_mem_entryPending ctx hsmall false pinR (by omega) hu
      have hUr := sub_rightSlot_mem ctx false pinR (by omega) hu
      rcases hF1_ch_mem u hch with rfl | rfl | hq' | ⟨_, hnotP⟩
      · exact sub_upper_ne_q ctx hsmall (by omega) hUr rfl
      · exact (sub_upper_not_adj_any_p ctx hsmall (k := 0) (by omega) hUr).2 rfl
      · exact (hqL_sep u hq').2.2.2.2.2.1 huP
      · exact hnotP huP
  have hwin : SubRunWinInv C r ctx false pinR E 0 Wx U anchor F1 := by
    refine ⟨by omega, by omega, hE_le, ?_, ?_, Or.inl ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨rfl, ?_, ?_, ?_⟩
      · rw [Nat.zero_add, prev_intVert_succ]; change ivP C r 0 ∈ F1.proc
        rw [hF1_proc]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by unfold ivP; rw [← hcov.hpCur]; exact Fm.hp_mem)))
      · rw [Nat.zero_add, prev_intVert_succ]; exact hp0_ch1
      · intro x hx hna v hv
        rw [hF1_proc] at hx
        rcases Finset.mem_insert.mp hx with rfl | hx1
        · exact absurd (Or.inl rfl) hna
        · rcases Finset.mem_insert.mp hx1 with rfl | hxA
          · exact absurd (Or.inr (Or.inl rfl)) hna
          · rcases Finset.mem_insert.mp hxA with rfl | hxF
            · by_cases hvP : v ∈ P
              · exact Finset.mem_union_right _ hvP
              · by_cases hvW : v ∈ W
                · rcases Finset.mem_insert.mp hvW with rfl | hW'
                  · exact Finset.mem_union_left _ (Finset.mem_union_left _ hq0_ch1)
                  · rcases Finset.mem_union.mp hW' with hWF | hUu
                    · rcases Finset.mem_union.mp hWF with hWx' | hFut
                      · exact False.elim ((hWx0 v hWx').2.2 (Finset.mem_filter.mp hv).2)
                      · rcases ((mem_runFutureSet_iff C r E 0).mp hFut).2 with ⟨j, hj1, hj2, rfl⟩ | ⟨j, hj1, hj2, rfl⟩
                        · by_cases hj : j = 1
                          · subst hj; exact Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_deferred (F := F1)).mpr (Or.inl rfl)))
                          · exact False.elim ((interval_p_q_dist_gt_one_left C r ctx.hT (j₁ := 0) (j₂ := j) (by omega) (by omega)).2.1 (Finset.mem_filter.mp hv).2)
                        · by_cases hj : j = 1
                          · subst hj; exact Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_deferred (F := F1)).mpr (Or.inr (Or.inl rfl))))
                          · exact False.elim ((interval_q_q_dist_gt_one C r ctx.hT (j₁ := 0) (j₂ := j) (by omega) (by omega)).2.1 (Finset.mem_filter.mp hv).2)
                    · exact False.elim ((hU0_pq v hUu).2.2 (Finset.mem_filter.mp hv).2)
                · by_cases hvFp : v ∈ Fm'.proc
                  · rcases hq0_sep.2.2 v (hF'p ▸ hvFp) (by rw [dist_comm]; exact (Finset.mem_filter.mp hv).2) with rfl | hqL
                    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hp0_ch1)
                    · exact hFm'_to_F1 v (Finset.mem_union_left _ (Finset.mem_insert_of_mem (mem_insOpt_se.mpr (Or.inl (hF'q.symm ▸ hqL)))))
                  · exact hFm'_to_F1 v (hcompl' v (Finset.mem_filter.mp hv).1 hvW hvFp)
            · by_cases hxp : x = Fm.pCur
              · exact hFm'_to_F1 v (Finset.mem_union_right _ (by rwa [hF'pc, ← hxp]))
              · exact hFm'_to_F1 v (hcov'.hcov_inner x (hF'p ▸ hxF) (hF'pc ▸ hxp) hv)
    · intro v hvX hvNot hvProc
      by_cases hvq0 : v = ivQ C r 0
      · subst hvq0; exact Finset.mem_union_left _ hq0_ch1
      have hvNotW : v ∉ W := by
        simp only [W, Finset.mem_insert, Finset.mem_union, not_or]
        simp only [Finset.mem_union, not_or, Nat.zero_add] at hvNot
        refine ⟨hvq0, ⟨⟨hvNot.1.1.1, fun hF => ?_⟩, hvNot.1.2⟩⟩
        rcases ((mem_runFutureSet_iff C r E 0).mp hF).2 with ⟨j, hj1, hj2, rfl⟩ | ⟨j, hj1, hj2, rfl⟩
        · by_cases hj : j = 1
          · subst hj; exact hvProc (hF1_proc ▸ Finset.mem_insert_self _ _)
          · exact hvNot.1.1.2 (ivP_mem_runFutureSet C r (E := E) (m := 1) (j := j) (by omega) hj2)
        · by_cases hj : j = 1
          · subst hj; exact hvProc (hF1_proc ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          · exact hvNot.1.1.2 ((mem_runFutureSet_iff C r E 1).mpr ⟨hvX, Or.inr ⟨j, by omega, hj2, rfl⟩⟩)
      have hcd := hcompl' v hvX hvNotW (fun h => hvProc (hF1_proc ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hF'p ▸ h)))))
      rcases Finset.mem_union.mp (hFm'_to_F1 v hcd) with hcd1 | hp'
      · exact hcd1
      · exact False.elim (hvNot (Finset.mem_union_right _ hp'))
    · intro v hv; rw [hnb_p1] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp0_ch1)
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hq0_ch1)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · refine ⟨fun h => ?_, fun x hx hd => ?_⟩
      · rcases Finset.mem_insert.mp h with h0' | hxF
        · exact (ivQ_succ_dist_ge_one C r ctx.hT (j := 0) (by omega)).2 h0'.symm
        · exact hq1_sep.1 hxF
      · rcases Finset.mem_insert.mp hx with rfl | hxF
        · exact hq0_ch1
        · exact False.elim (hq1_sep.2 x hxF hd)
    · intro y hy hch
      rcases hF1_ch_mem y hch with rfl | rfl | hq' | ⟨hc', _⟩
      · exact (hWx0 _ hy).2.1 rfl
      · exact (hWx0 _ hy).1 rfl
      · exact (hqL_sep _ hq').2.2.2.2.2.2.2.1 _ hy rfl
      · exact hWx_notch y hy hc'
    · intro v hv hch
      rw [Nat.zero_add] at hv
      have hv0 : v ∈ runFutureSet C r E 0 := by
        rcases ((mem_runFutureSet_iff C r E 1).mp hv).2 with ⟨j, hj1, hj2, rfl⟩ | ⟨j, hj1, hj2, rfl⟩
        · exact ivP_mem_runFutureSet C r (E := E) (m := 0) (j := j) (by omega) hj2
        · exact (mem_runFutureSet_iff C r E 0).mpr ⟨((mem_runFutureSet_iff C r E 1).mp hv).1, Or.inr ⟨j, by omega, hj2, rfl⟩⟩
      rcases hF1_ch_mem v hch with rfl | rfl | hq' | ⟨hc', _⟩
      · rcases ((mem_runFutureSet_iff C r E 1).mp hv).2 with ⟨j, hj1, hj2, h⟩ | ⟨j, hj1, hj2, h⟩
        · exact (interval_p_q_dist_gt_one_left C r ctx.hT (j₁ := 0) (j₂ := j) (by omega) (by omega)).2.2 h
        · exact (interval_q_q_dist_gt_one C r ctx.hT (j₁ := 0) (j₂ := j) (by omega) (by omega)).2.2 h
      · rcases ((mem_runFutureSet_iff C r E 1).mp hv).2 with ⟨j, hj1, hj2, h⟩ | ⟨j, hj1, hj2, h⟩
        · exact (interval_p_p_dist_gt_one C r (j₁ := 0) (j₂ := j) (by omega) (by omega)).2.2 h
        · exact (interval_p_q_dist_gt_one_right C r ctx.hT (j₁ := 0) (j₂ := j) (by omega) (by omega)).2.2 h
      · exact (hqL_sep _ hq').2.2.2.2.2.2.2.2 hv
      · exact hfut_notch v hv0 hc'
    · refine Finset.disjoint_left.mpr fun x hx hxU => ?_
      rw [hF1_proc] at hx
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact hU.hp _ hxU 1 (by omega) (by omega) rfl
      · rcases Finset.mem_insert.mp hx1 with rfl | hxA
        · exact hU.hq _ hxU 1 (by omega) (by omega) rfl
        · rcases Finset.mem_insert.mp hxA with rfl | hxF
          · exact (hU0_pq _ hxU).2.1 rfl
          · exact Finset.disjoint_left.mp hU_init.1 hxF hxU
    · intro u hu hch
      rcases hF1_ch_mem u hch with rfl | rfl | hq' | ⟨hc', _⟩
      · exact (hU0_pq _ hu).2.1 rfl
      · exact (hU0_pq _ hu).1 rfl
      · exact hU_init.2.2 u hu hq'
      · exact hU_notch u hu hc'
    · refine Finset.disjoint_left.mpr fun u hu hd => ?_
      rcases (mem_deferred (F := F1)).mp hd with rfl | rfl | ht0 | hs0 | hr0 | hrn0
      · exact hU.hp _ hu 1 (by omega) (by omega) rfl
      · exact hU.hq _ hu 1 (by omega) (by omega) rfl
      · cases ht0
      · cases hs0
      · exact hU.hupper _ hu ⟨0, by omega⟩ (sub_leftSlot_mem ctx false pinR (by omega) hr0)
      · cases hrn0
    · intro x hx hna hxa
      rw [hF1_proc] at hx
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact absurd (Or.inl rfl) hna
      · rcases Finset.mem_insert.mp hx1 with rfl | hxA
        · exact absurd (Or.inr (Or.inl rfl)) hna
        · exact absurd hxA hxa
    · intro u hu hnot0
      exact Finset.mem_union_right _ (mem_insOpt_se.mpr (Or.inl (sub_entryPending_diff_init ctx hsmall false pinR hsz hu hnot0)))
  have hsound_pre : AnchoredPrepay.SoundPool10Pre anchor P F1 anchor (subActivePending ctx false pinR 0)
      (poolInitRunFromM1 selected (subEffCol ctx false pinR 0).hasL
        (decide (ctx.subColState 0 = .st2)) (subEffCol ctx false pinR 0).qExt
        (if ctx.subColState 0 = .st2 then 1 else 2) pool) := by
    rw [subActivePending_zero]
    have hpool0 : PrefixPrepay.SoundPool10Pre F1 Fm'.proc P
        (poolInitRunFromM1 selected (subEffCol ctx false pinR 0).hasL
          (decide (ctx.subColState 0 = .st2)) (subEffCol ctx false pinR 0).qExt
          (if ctx.subColState 0 = .st2 then 1 else 2) pool) := by
      refine soundPool_paretoMap (leB := DP10.leBool)
        (fun _ _ hle hs => PrefixPrepay.SoundDP10Pre.mono_leBool hle hs) ?_ hpool_pre
      intro d hd
      exact init_pre_from_m1 hS_step hd Finset.Subset.rfl Finset.subset_union_right hPX
        (fun u hu => by
          obtain ⟨j, _, hUj⟩ := sub_entryPending_upper ctx false pinR hu
          rw [show Fp.pCur = ivP C r 0 from hcov'.hpCur]
          exact (sub_upper_not_adj_any_p ctx hsmall (k := 0) (by omega) hUj).1)
        (Finset.disjoint_left.mpr fun u hu hx => by
          obtain ⟨j, _, hUj⟩ := sub_entryPending_upper ctx false pinR hu
          rw [hF1_proc] at hx
          rcases Finset.mem_insert.mp hx with rfl | hx1
          · exact (sub_upper_not_adj_any_p ctx hsmall (k := 1) (by omega) hUj).2 rfl
          · rcases Finset.mem_insert.mp hx1 with rfl | hxA
            · exact sub_upper_ne_q ctx hsmall (by omega) hUj rfl
            · exact hEsep.hpend_fresh u hu hxA)
    obtain ⟨d, hd, hs⟩ := hpool0
    refine AnchoredPrepay.SoundPool10Pre.of_initial (sub_pendingFrom_subset ctx false pinR 0) ⟨d, hd, ?_⟩
    intro kv hkv hgt
    obtain ⟨T, pre, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hpaid, hsc⟩ := hs kv hkv hgt
    refine ⟨T, pre, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, ?_, hsc⟩
    intro x hx hxA u hu hdxu
    rcases Finset.mem_insert.mp hxA with rfl | hxF
    · exact False.elim (hpend_q0 u hu hdxu)
    · exact hpaid x hx (hF'p ▸ hxF) u hu hdxu
  exact ⟨F1, hF1_proc, hready, hwin, hsound_pre⟩

/-- **Unified `SubStripCtx` Entry from `M1OutFrontier` (`sub_init_fromM1_win`, `off = 0`):**
Works for `m5e`/`mnte`, `m5i`-L, and `mnti`-L under M1-out entry, with arbitrary `sz ≥ 1`, `pinR`,
`Wx`, and `U`. -/
theorem sub_init_fromM1_win {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
    {rule : RuleSpec} (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ctx : SubStripCtx C (cycShift (numIntervals_pos C) r0 t) 0 sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) (hsz : 1 ≤ sz) (pinR : Bool)
    {E : ℕ} (hE_lo : sz + 2 ≤ E) (hE_le : E ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    {Wx U : Finset Plane}
    (hU : SubRunUSep C (cycShift (numIntervals_pos C) r0 t) ctx E U)
    (hU0 : v10Upper C (cycShift (numIntervals_pos C) r0 t) 1 \ ctx.U ⟨0, by omega⟩ ⊆ U)
    (hWx0 : ∀ y ∈ Wx, ivP C (cycShift (numIntervals_pos C) r0 t) 0 ≠ y ∧
      ivQ C (cycShift (numIntervals_pos C) r0 t) 0 ≠ y ∧
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) y ≠ 1)
    (hU0_pq : ∀ u ∈ U, ivP C (cycShift (numIntervals_pos C) r0 t) 0 ≠ u ∧
      ivQ C (cycShift (numIntervals_pos C) r0 t) 0 ≠ u ∧
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) u ≠ 1)
    (htri0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) 0))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card = 4)
    {Fm : M1OutFrontier M} {pool : List DP14}
    (hcov : OuterStepBridge.M1OutCov C Fm (intVert C (cycShift (numIntervals_pos C) r0 t) 0))
    (hpool : SoundPoolM1Out Fm pool)
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) Fm.proc)
    (hWx_ch : ∀ y ∈ Wx, y ∉ Fm.charged)
    (hfut_ch : ∀ v ∈ runFutureSet C (cycShift (numIntervals_pos C) r0 t) E 0, v ∉ Fm.charged)
    (hU_init : Disjoint Fm.proc U ∧ (∀ u ∈ U, u ∉ Fm.charged) ∧ (∀ u ∈ U, Fm.qLeft ≠ some u))
    (hp1_sep : ivP C (cycShift (numIntervals_pos C) r0 t) 1 ∉ Fm.proc ∧
      ∀ x ∈ Fm.proc, dist x (ivP C (cycShift (numIntervals_pos C) r0 t) 1) = 1 →
        x = ivP C (cycShift (numIntervals_pos C) r0 t) 0)
    (hq0_sep : ivQ C (cycShift (numIntervals_pos C) r0 t) 0 ∉ Fm.proc ∧
      ivQ C (cycShift (numIntervals_pos C) r0 t) 0 ∉ Fm.charged ∧
      ∀ x ∈ Fm.proc, dist x (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) = 1 →
        x = ivP C (cycShift (numIntervals_pos C) r0 t) 0 ∨ Fm.qLeft = some x)
    (hq1_sep : ivQ C (cycShift (numIntervals_pos C) r0 t) 1 ∉ Fm.proc ∧
      ∀ x ∈ Fm.proc, dist x (ivQ C (cycShift (numIntervals_pos C) r0 t) 1) ≠ 1)
    (hqL_sep : ∀ q, Fm.qLeft = some q →
      q ≠ ivP C (cycShift (numIntervals_pos C) r0 t) 1 ∧
      dist (ivP C (cycShift (numIntervals_pos C) r0 t) 1) q ≠ 1 ∧
      q ≠ ivQ C (cycShift (numIntervals_pos C) r0 t) 0 ∧
      q ≠ ivQ C (cycShift (numIntervals_pos C) r0 t) 1 ∧
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 1) q ≠ 1 ∧
      q ∉ subEntryPending ctx false pinR ∧ (∀ u, subLeftSlot ctx false pinR 0 = some u → q ≠ u) ∧
      (∀ y ∈ Wx, q ≠ y) ∧ q ∉ runFutureSet C (cycShift (numIntervals_pos C) r0 t) E 1)
    (hEsep : SubEntrySep C (cycShift (numIntervals_pos C) r0 t) E ctx false pinR
      (insert (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) Fm.proc))
    (hpend_q0 : ∀ u ∈ subEntryPending ctx false pinR,
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) u ≠ 1)
    (selected : Bool)
    (hqb : selected = true →
      (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) \
        {ivP C (cycShift (numIntervals_pos C) r0 t) 0,
         ivP C (cycShift (numIntervals_pos C) r0 t) 1,
         ivQ C (cycShift (numIntervals_pos C) r0 t) 1}).card ≤
        if ctx.subColState 0 = .st2 then 1 else 2) :
    let r' := cycShift (numIntervals_pos C) r0 t
    let anchor := insert (ivQ C r' 0) Fm.proc
    ∃ F1 : RunFrontier M,
      SubRunReady C r' ctx false pinR anchor anchor 0 F1 ∧
      SubRunWinInv C r' ctx false pinR E 0 Wx U anchor F1 ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F1.proc ∧
      AnchoredPrepay.SoundPool10Pre anchor (subEntryPending ctx false pinR) F1 anchor
        (subActivePending ctx false pinR 0)
        (poolInitRunFromM1 selected (subEffCol ctx false pinR 0).hasL
          (decide (ctx.subColState 0 = .st2)) (subEffCol ctx false pinR 0).qExt
          (if ctx.subColState 0 = .st2 then 1 else 2) pool) := by
  obtain ⟨F1, hF1p, hready, hwin, hpool1⟩ := sub_init_fromM1_core ctx hsmall hsz pinR
    hE_lo hE_le hU hU0 hWx0 hU0_pq htri0 hdeg1 hcov hpool hWx_ch hfut_ch hU_init
    hp1_sep hq0_sep hq1_sep hqL_sep hEsep hpend_q0 selected hqb
  have hD := ctx.hM
  have hown1 : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F1.proc := by
    rw [hF1p]
    exact ownedBefore_insert C
      (ownedBefore_insert C
        (ownedBefore_insert C hown
          (Or.inr ⟨blockOf rule.la t, Nat.lt_succ_self _, OuterMidCorner.blockOf_lt_length nodeGeom ht, .deep,
            interval_q_leftDeep hg ht hnm1 (j := 0) (by omega) htri0⟩))
        (Or.inr ⟨blockOf rule.la t, Nat.lt_succ_self _, OuterMidCorner.blockOf_lt_length nodeGeom ht, .deep,
          interval_q_leftDeep hg ht hnm1 (j := 1) (by omega) (by simpa only [Nat.zero_add] using ctx.htri 0 (by omega))⟩))
      (Or.inr ⟨blockOf rule.la t, Nat.lt_succ_self _, OuterMidCorner.blockOf_lt_length nodeGeom ht, .deep,
        interval_p_leftDeep hg ht hnm1 (j := 1) (by omega)⟩)
  exact ⟨F1, hready, hwin, hown1, hpool1⟩

/-- Interval-local core for `sub_init_fromMid5_win` (`m5i` corner `Open6Frontier → RunFrontier`,
arbitrary `pinL : Bool`, `sz ≥ 1`, `Wx`, `U = ∅`). -/
private lemma sub_init_fromMid5_core {L4 sz : ℕ} (ctx : SubStripCtx C r L4 sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) (hsz : 1 ≤ sz) (pinL : Bool)
    {u5 : Plane} (d : OuterV10CornerCompose.M5CornerData C r L4 u5)
    {Wx : Finset Plane} (hWx : SubRunWxSep C r ctx (intLen C r) Wx)
    (hU0 : v10Upper C r (L4 + 1) \ ctx.U ⟨0, by omega⟩ ⊆ {u5})
    (hWx0 : ∀ y ∈ Wx, ivP C r L4 ≠ y ∧ ivQ C r L4 ≠ y ∧ dist (ivQ C r L4) y ≠ 1 ∧ u5 ≠ y ∧ dist u5 y ≠ 1)
    {F : Open6Frontier M false} {pool : List DP6}
    (hM5 : OuterV10CornerCompose.M5OpenInv C r L4 u5 Wx F) (hpool : SoundPool6 F pool)
    (hpC_sep : ∀ x ∈ F.proc, dist x (ivP C r (L4 + 1)) = 1 → x = ivP C r L4 ∨ x = ivQ C r L4)
    (hqC_sep : ∀ x ∈ F.proc, dist x (ivQ C r (L4 + 1)) ≠ 1)
    (hu5_proc : ∀ x ∈ F.proc, dist x u5 = 1 → x = ivQ C r L4)
    (hsM_sep : ∀ s, F.sM = some s →
      dist (ivP C r (L4 + 1)) s ≠ 1 ∧ dist (ivQ C r (L4 + 1)) s ≠ 1 ∧
      s ∉ subEntryPending ctx pinL false ∧ (∀ u, subLeftSlot ctx pinL false 0 = some u → s ≠ u))
    (hEsep : SubEntrySep C r (intLen C r) ctx pinL false (insert u5 F.proc))
    (adjL adjR sAdj rAdj : Bool) (extU5 : ℕ)
    (hAdjL : dist u5 (ivQ C r L4) = 1 → adjL = true)
    (hAdjR : dist u5 (ivQ C r (L4 + 1)) = 1 → adjR = true)
    (hSAdj : ∀ s, F.sM = some s → dist u5 s = 1 → sAdj = true)
    (hRAdj : ∀ u, subLeftSlot ctx pinL false 0 = some u → dist u5 u = 1 → rAdj = true)
    (hExtU5 : (unitNbs M.X u5 ∩ (F.charged \ insOpt (subLeftSlot ctx pinL false 0) ∅)).card ≤ extU5) :
    let anchor := insert u5 F.proc
    ∃ F1 : RunFrontier M,
      F1.proc = insert (ivP C r (L4 + 1)) (insert (ivQ C r (L4 + 1)) anchor) ∧
      SubRunReady C r ctx pinL false anchor anchor 0 F1 ∧
      SubRunWinInv C r ctx pinL false (intLen C r) 0 Wx ∅ anchor F1 ∧
      AnchoredPrepay.SoundPool10Pre anchor (subEntryPending ctx pinL false) F1 anchor
        (subActivePending ctx pinL false 0)
        (poolBridgeMid5ToRun F.sM.isSome (subEffCol ctx pinL false 0).hasL
          adjL adjR sAdj rAdj extU5 (subEffCol ctx pinL false 0).qExt pool) := by
  classical
  have hD : L4 + sz + 2 ≤ intLen C r := ctx.hM
  have hu5_nb : u5 ∈ unitNbs M.X (ivP C r (L4 + 1)) := by rw [d.hnbs]; simp
  have hu5_X : u5 ∈ M.X := (Finset.mem_filter.mp hu5_nb).1
  have hfarR := OuterV10CornerCompose.m5_corner_far_right ctx.hT d
  let P := subEntryPending ctx pinL false
  let r1 := subLeftSlot ctx pinL false 0
  let W_open : Finset Plane := insert u5 (Wx ∪ runFutureSet C r (intLen C r) L4)
  have hPX : P ⊆ M.X := fun _ hu => sub_entryPending_mem_X ctx pinL false hu
  have hupper_in_ch : ∀ {i : Fin sz} {u : Plane}, u ∈ ctx.U i → u ∉ insert u5 F.proc → F.sM ≠ some u →
      u ∈ F.charged := by
    intro i u hUi huA hsMu
    have huX := sub_upper_mem_X ctx hUi
    have hu_notW : u ∉ W_open := by
      simp only [W_open, Finset.mem_insert, Finset.mem_union, not_or]
      refine ⟨fun h => huA (h ▸ Finset.mem_insert_self _ _), fun hW => ?_, fun hF => ?_⟩
      · exact (hWx.hq u hW (L4 + i.val + 1) (by omega) (by omega) (ctx.htri i.val i.isLt)).1
          (sub_upper_dist_q ctx hUi)
      · rcases ((mem_runFutureSet_iff C r (intLen C r) L4).mp hF).2 with ⟨j, hj1, hj2, rfl⟩ | ⟨j, hj1, hj2, rfl⟩
        · exact (sub_upper_not_adj_any_p ctx hsmall (k := j) hj2 hUi).2 rfl
        · exact sub_upper_ne_q ctx hsmall hj2 hUi rfl
    have hu_notDef : u ∉ open6Deferred F := by
      rw [mem_open6Deferred_se]; push Not
      refine ⟨fun h => (sub_upper_not_adj_any_p ctx hsmall (k := L4) (by omega) hUi).2 (hM5.cov.hpM ▸ h).symm,
        fun h => sub_upper_ne_q ctx hsmall (by omega) hUi (Option.some.inj (hM5.qM.symm.trans h)), hsMu⟩
    exact hM5.compl u huX hu_notW (fun h => huA (Finset.mem_insert_of_mem h)) hu_notDef
  have hpC_fut : ivP C r (L4 + 1) ∈ runFutureSet C r (intLen C r) L4 :=
    ivP_mem_runFutureSet C r (E := intLen C r) (m := L4) (j := L4 + 1) le_rfl (by omega)
  have hqC_fut : ivQ C r (L4 + 1) ∈ runFutureSet C r (intLen C r) L4 :=
    ivQ_mem_runFutureSet C r (E := intLen C r) (m := L4) (j := L4 + 1) le_rfl (by omega) d.htriR
  have hqC_ext_bd : (unitNbs M.X (ivQ C r (L4 + 1)) ∩ ((F.charged \ P) \ insOpt r1 ∅)).card ≤
      (subEffCol ctx pinL false 0).qExt := by
    apply sub_col0_qExt_bound ctx hsmall pinL false hsz
    · intro v hv
      obtain ⟨hvNb, hvSD⟩ := Finset.mem_inter.mp hv
      have hvCh : v ∈ F.charged := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hvSD).1).1
      have hvV10 : v ∈ v10Upper C r (L4 + 1) := by
        rw [v10Upper_eq (by omega)]
        refine Finset.mem_sdiff.mpr ⟨hvNb, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro he; exact (hM5.future _ hpC_fut).2.1 (he ▸ hvCh)
        · intro he; exact (hM5.future _ (ivP_mem_runFutureSet C r (E := intLen C r) (m := L4) (j := L4 + 2) (by omega) (by omega))).2.1 (he ▸ hvCh)
        · intro he; exact (F.hqM_spec _ hM5.qM).2.1 (he ▸ hvCh)
        · intro he; exact (hM5.future v ((mem_runFutureSet_iff C r (intLen C r) L4).mpr
            ⟨F.hcharged_sub hvCh, Or.inr ⟨L4 + 2, by omega, by omega, he⟩⟩)).2.1 hvCh
      by_contra hnotU
      have hvu5 : v = u5 := Finset.mem_singleton.mp (hU0 (Finset.mem_sdiff.mpr ⟨hvV10, hnotU⟩))
      exact hM5.u_fresh.2.1 (hvu5 ▸ hvCh)
    · intro u hu hv; exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).2).1).2 hu
    · intro u hu hv; exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).2).2 (mem_insOpt_se.mpr (Or.inl hu))
  let hS : PrepayMid5Step F P F.sM.isSome (subEffCol ctx pinL false 0).hasL
      adjL adjR sAdj rAdj extU5 (subEffCol ctx pinL false 0).qExt := {
    qM_val := ivQ C r L4, hqM_eq := hM5.qM, hsL_eq := rfl
    pC := ivP C r (L4 + 1), u5 := u5, qC := ivQ C r (L4 + 1), r1 := r1
    hpC_X := C.mem_X _, hu5_X := hu5_X, hqC_X := ivQ_mem_X C r d.htriR
    hr1_eq := sub_leftSlot_isSome ctx pinL false (by omega)
    hpC_fresh := ⟨(hM5.future _ hpC_fut).1, (hM5.future _ hpC_fut).2.1, d.hne.2.1.symm,
      fun h => by have hd := (ivQ_dists C r (L4 + 1)).1; rw [← h, dist_self] at hd; norm_num at hd,
      fun u hu h => (hM5.future _ hpC_fut).2.2 (h ▸ hu)⟩
    hu5_fresh := ⟨hM5.u_fresh.1, hM5.u_fresh.2.1, d.hne.2.2.2.2, fun u hu h => hM5.u_fresh.2.2 (h ▸ hu)⟩
    hqC_fresh := ⟨(hM5.future _ hqC_fut).1, (hM5.future _ hqC_fut).2.1,
      fun u hu h => (hM5.future _ hqC_fut).2.2 (h ▸ hu)⟩
    hpC_only_pq := fun x hx hd => by
      rcases hpC_sep x hx hd with rfl | rfl
      · exact Or.inl hM5.cov.hpM.symm
      · exact Or.inr rfl
    hpC_ext := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
      obtain ⟨hnb, hsd⟩ := Finset.mem_inter.mp hv
      have hvCh := (Finset.mem_sdiff.mp hsd).1
      rw [d.hnbs] at hnb; simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
      rcases hnb with rfl | rfl | rfl | rfl | rfl
      · exact F.hpM_not_ch (hM5.cov.hpM ▸ hvCh)
      · exact (hM5.future _ (ivP_mem_runFutureSet C r (E := intLen C r) (m := L4) (j := L4 + 2) (by omega) (by omega))).2.1 hvCh
      · exact (F.hqM_spec _ hM5.qM).2.1 hvCh
      · exact (hM5.future _ hqC_fut).2.1 hvCh
      · exact hM5.u_fresh.2.1 hvCh
    hpC_no_sM := fun s hs => (hsM_sep s hs).1
    hu5_only_proc := fun x hx hd => ⟨hAdjL (by rw [hu5_proc x hx hd, dist_comm] at hd; exact hd), hu5_proc x hx hd⟩
    hu5_ext := hExtU5
    hu5_sM := hSAdj
    hqC_no_proc := hqC_sep
    hqC_ext := hqC_ext_bd
    hqC_no_sM := fun s hs => (hsM_sep s hs).2.1
    hu5_qC := hAdjR
    hr1_spec := fun u hu => by
      have hUr := sub_leftSlot_mem ctx pinL false (by omega) hu
      have huX := sub_upper_mem_X ctx hUr
      have huA := hEsep.hr0_fresh u hu
      have hu_ch : u ∈ F.charged := hupper_in_ch hUr huA (fun hs => (hsM_sep u hs).2.2.2 u hu rfl)
      refine ⟨huX, ?_, fun x hx hd => ?_, hRAdj u hu⟩
      · simp only [Finset.mem_insert, not_or]
        exact ⟨(sub_upper_not_adj_any_p ctx hsmall (k := L4 + 1) (by omega) hUr).2.symm,
          (sub_upper_ne_q ctx hsmall (by omega) hUr).symm,
          fun h => huA (h ▸ Finset.mem_insert_self _ _), fun h => huA (Finset.mem_insert_of_mem h)⟩
      · simp only [Finset.mem_insert] at hx
        rcases hx with rfl | rfl | hxF
        · exact False.elim ((sub_upper_not_adj_any_p ctx hsmall (k := L4 + 1) (by omega) hUr).1 hd)
        · exact Or.inl rfl
        · exact Or.inr ⟨hxF, hu_ch⟩
    hP_X := hPX
    hP_disj_proc := Finset.disjoint_left.mpr fun u hu hx => by
      obtain ⟨i, _, hUi⟩ := sub_entryPending_upper ctx pinL false hu
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact (sub_upper_not_adj_any_p ctx hsmall (k := L4 + 1) (by omega) hUi).2 rfl
      · rcases Finset.mem_insert.mp hx1 with rfl | hxA
        · exact sub_upper_ne_q ctx hsmall (by omega) hUi rfl
        · exact hEsep.hpend_fresh u hu hxA
    hP_not_sM := fun s hs => (hsM_sep s hs).2.2.1
    hP_not_r1 := fun u hu => sub_leftSlot_zero_not_entryPending ctx pinL false hu
    hP_contact := fun _ _ u hu _ => by
      obtain ⟨i, _, hUi⟩ := sub_entryPending_upper ctx pinL false hu
      exact hupper_in_ch hUi (hEsep.hpend_fresh u hu) (fun hs => (hsM_sep u hs).2.2.1 hu) }
  let F1 := hS.nextFrontier
  let anchor := insert u5 F.proc
  have hF1_proc : F1.proc = insert (ivP C r (L4 + 1)) (insert (ivQ C r (L4 + 1)) anchor) := rfl
  have hF1_ch_mem : ∀ v, v ∈ F1.charged →
      (v = u5 ∨ v = ivP C r L4 ∨ v = ivQ C r L4 ∨ F.sM = some v ∨ v ∈ F.charged) ∧ v ∉ P ∧ r1 ≠ some v := by
    intro v hv
    obtain ⟨h1, hnr⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨h2, hnP⟩ := Finset.mem_sdiff.mp h1
    refine ⟨?_, hnP, fun h => hnr (mem_insOpt_se.mpr (Or.inl h))⟩
    rcases Finset.mem_insert.mp h2 with rfl | h3
    · exact Or.inl rfl
    · rcases Finset.mem_insert.mp h3 with rfl | h4
      · exact Or.inr (Or.inl hM5.cov.hpM)
      · rcases Finset.mem_insert.mp h4 with rfl | h5
        · exact Or.inr (Or.inr (Or.inl rfl))
        · rcases mem_insOpt_se.mp h5 with hs | hc
          · exact Or.inr (Or.inr (Or.inr (Or.inl hs)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr hc)))
  have hu5_notP : u5 ∉ P := fun h => hEsep.hpend_fresh u5 h (Finset.mem_insert_self _ _)
  have hpL_notP : ivP C r L4 ∉ P := fun h => by
    obtain ⟨i, _, hUi⟩ := sub_entryPending_upper ctx pinL false h
    exact (sub_upper_not_adj_any_p ctx hsmall (k := L4) (by omega) hUi).2 rfl
  have hqL_notP : ivQ C r L4 ∉ P := fun h => by
    obtain ⟨i, _, hUi⟩ := sub_entryPending_upper ctx pinL false h
    exact sub_upper_ne_q ctx hsmall (by omega) hUi rfl
  have hu5_ch1 : u5 ∈ F1.charged := Finset.mem_sdiff.mpr
    ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _, hu5_notP⟩,
     fun h => by rcases mem_insOpt_se.mp h with h1 | h0; exact hEsep.hr0_fresh u5 h1 (Finset.mem_insert_self _ _); exact Finset.notMem_empty _ h0⟩
  have hpL_ch1 : ivP C r L4 ∈ F1.charged := Finset.mem_sdiff.mpr
    ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (hM5.cov.hpM ▸ Finset.mem_insert_self _ _), hpL_notP⟩,
     fun h => by rcases mem_insOpt_se.mp h with h1 | h0; exact (sub_upper_not_adj_any_p ctx hsmall (k := L4) (by omega) (sub_leftSlot_mem ctx pinL false (by omega) h1)).2 rfl; exact Finset.notMem_empty _ h0⟩
  have hqL_ch1 : ivQ C r L4 ∈ F1.charged := Finset.mem_sdiff.mpr
    ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), hqL_notP⟩,
     fun h => by rcases mem_insOpt_se.mp h with h1 | h0; exact sub_upper_ne_q ctx hsmall (by omega) (sub_leftSlot_mem ctx pinL false (by omega) h1) rfl; exact Finset.notMem_empty _ h0⟩
  have hOpen_to_F1 : ∀ v, v ∈ F.charged ∪ open6Deferred F → v ∈ F1.charged ∪ runDeferred F1 ∪ P := by
    intro v hv
    by_cases hvP : v ∈ P
    · exact Finset.mem_union_right _ hvP
    · by_cases hvL : r1 = some v
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          ((mem_deferred (F := F1)).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hvL)))))))
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr
          ⟨Finset.mem_sdiff.mpr ⟨?_, hvP⟩, fun h => by rcases mem_insOpt_se.mp h with h1 | h0; exact hvL h1; exact Finset.notMem_empty _ h0⟩))
        rcases Finset.mem_union.mp hv with hc | hd
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mem_insOpt_se.mpr (Or.inr hc))))
        · rw [mem_open6Deferred_se] at hd
          rcases hd with rfl | hqM | hsM
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · rw [← Option.some.inj (hM5.qM.symm.trans hqM)]
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mem_insOpt_se.mpr (Or.inl hsM))))
  have hready : SubRunReady C r ctx pinL false anchor anchor 0 F1 := by
    refine ⟨by omega, Finset.Subset.rfl, fun x hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx),
      ?_, rfl, rfl, rfl, rfl, rfl, rfl, (fun _ h => by cases h), ?_, ?_, (fun _ h => by omega)⟩
    · intro x hx; rw [hF1_proc] at hx
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact Or.inr (Or.inl ⟨0, le_rfl, Or.inl (by simp)⟩)
      · rcases Finset.mem_insert.mp hx1 with rfl | hxA
        · exact Or.inr (Or.inl ⟨0, le_rfl, Or.inr (by simp)⟩)
        · exact Or.inl hxA
    · intro u hu hch; exact (hF1_ch_mem u hch).2.1 (sub_pendingFrom_subset ctx pinL false 0 hu)
    · intro u hu hch; exact (hF1_ch_mem u hch).2.1 (sub_rightSlot_mem_entryPending ctx hsmall pinL false (by omega) hu)
  have hwin : SubRunWinInv C r ctx pinL false (intLen C r) 0 Wx ∅ anchor F1 := by
    refine ⟨by omega, hD, le_rfl, ?_, ?_, Or.inl ?_, ?_, ?_, ?_,
      Finset.disjoint_empty_right _, fun _ h => absurd h (Finset.notMem_empty _), Finset.disjoint_empty_left _, ?_, ?_⟩
    · refine ⟨rfl, ?_, ?_, ?_⟩
      · rw [Nat.add_zero, prev_intVert_succ]; change ivP C r L4 ∈ F1.proc
        rw [hF1_proc]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by unfold ivP; rw [← hM5.cov.hpM]; exact F.hpM_mem)))
      · rw [Nat.add_zero, prev_intVert_succ]; exact hpL_ch1
      · intro x hx hna v hv
        rcases Finset.mem_insert.mp hx with rfl | hx1
        · exact absurd (Or.inl rfl) hna
        · rcases Finset.mem_insert.mp hx1 with rfl | hxA
          · exact absurd (Or.inr (Or.inl rfl)) hna
          · rcases Finset.mem_insert.mp hxA with rfl | hxF
            · -- `x = u5`
              have hvX := (Finset.mem_filter.mp hv).1
              have hdv := (Finset.mem_filter.mp hv).2
              by_cases hvP : v ∈ P
              · exact Finset.mem_union_right _ hvP
              · by_cases hvFp : v ∈ F.proc
                · rw [hu5_proc v hvFp (by rw [dist_comm]; exact hdv)]
                  exact Finset.mem_union_left _ (Finset.mem_union_left _ hqL_ch1)
                · by_cases hvW : v ∈ W_open
                  · rcases Finset.mem_insert.mp hvW with rfl | hW1
                    · rw [dist_self] at hdv; exact False.elim (zero_ne_one hdv)
                    · rcases Finset.mem_union.mp hW1 with hWx' | hFut
                      · exact False.elim ((hWx0 v hWx').2.2.2.2 hdv)
                      · rcases ((mem_runFutureSet_iff C r (intLen C r) L4).mp hFut).2 with ⟨j, hj1, hj2, rfl⟩ | ⟨j, hj1, hj2, rfl⟩
                        · by_cases hj : j = L4 + 1
                          · subst hj; exact Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_deferred (F := F1)).mpr (Or.inl rfl)))
                          · exact False.elim ((ne_of_gt (hfarR.1 j (by omega) hj2)) hdv)
                        · by_cases hj : j = L4 + 1
                          · subst hj; exact Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_deferred (F := F1)).mpr (Or.inr (Or.inl rfl))))
                          · exact False.elim ((ne_of_gt (hfarR.2 j (by omega) hj2)) hdv)
                  · by_cases hvDef : v ∈ open6Deferred F
                    · exact hOpen_to_F1 v (Finset.mem_union_right _ hvDef)
                    · exact hOpen_to_F1 v (Finset.mem_union_left _ (hM5.compl v hvX hvW hvFp hvDef))
            · by_cases hxp : x = F.pM
              · have hsub := hM5.p_nbs (hxp ▸ hv)
                rcases Finset.mem_insert.mp hsub with rfl | hsub1
                · exact Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_deferred (F := F1)).mpr (Or.inl rfl)))
                · rcases Finset.mem_insert.mp hsub1 with rfl | hc
                  · exact Finset.mem_union_left _ (Finset.mem_union_left _ hqL_ch1)
                  · exact hOpen_to_F1 v (Finset.mem_union_left _ hc)
              · by_cases hxq : F.qM = some x
                · have hxqv : x = ivQ C r L4 := Option.some.inj (hxq.symm.trans hM5.qM)
                  subst hxqv
                  have hvX := (Finset.mem_filter.mp hv).1
                  have hdv := (Finset.mem_filter.mp hv).2
                  by_cases hvP : v ∈ P
                  · exact Finset.mem_union_right _ hvP
                  · by_cases hvFp : v ∈ F.proc
                    · rcases hM5.q_proc v hvFp (by rw [dist_comm]; exact hdv) with rfl | hc
                      · exact hOpen_to_F1 _ (Finset.mem_union_right _ (mem_open6Deferred_se F _ |>.mpr (Or.inl rfl)))
                      · exact hOpen_to_F1 v (Finset.mem_union_left _ hc)
                    · by_cases hvW : v ∈ W_open
                      · rcases Finset.mem_insert.mp hvW with rfl | hW1
                        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hu5_ch1)
                        · rcases Finset.mem_union.mp hW1 with hWx' | hFut
                          · exact False.elim ((hWx0 v hWx').2.2.1 hdv)
                          · rcases ((mem_runFutureSet_iff C r (intLen C r) L4).mp hFut).2 with ⟨j, hj1, hj2, rfl⟩ | ⟨j, hj1, hj2, rfl⟩
                            · by_cases hj : j = L4 + 1
                              · subst hj; exact Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_deferred (F := F1)).mpr (Or.inl rfl)))
                              · exact False.elim ((interval_p_q_dist_gt_one_left C r ctx.hT (j₁ := L4) (j₂ := j) (by omega) hj2).2.1 hdv)
                            · by_cases hj : j = L4 + 1
                              · subst hj; exact False.elim ((ne_of_gt (OuterV10CornerCompose.m5_corner_apices_sep ctx.hT d)) hdv)
                              · exact False.elim ((interval_q_q_dist_gt_one C r ctx.hT (j₁ := L4) (j₂ := j) (by omega) hj2).2.1 hdv)
                      · by_cases hvDef : v ∈ open6Deferred F
                        · exact hOpen_to_F1 v (Finset.mem_union_right _ hvDef)
                        · exact hOpen_to_F1 v (Finset.mem_union_left _ (hM5.compl v hvX hvW hvFp hvDef))
                · exact hOpen_to_F1 v (hM5.cov.hcov_inner x hxF hxp hxq hv)
    · intro v hvX hvNot hvProc
      have hvNotW : v ∉ W_open := by
        simp only [W_open, Finset.mem_insert, Finset.mem_union, not_or]
        simp only [Finset.mem_union, not_or, Nat.add_zero] at hvNot
        refine ⟨fun h => hvProc (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))),
          hvNot.1.1.1, fun hF => ?_⟩
        rcases ((mem_runFutureSet_iff C r (intLen C r) L4).mp hF).2 with ⟨j, hj1, hj2, rfl⟩ | ⟨j, hj1, hj2, rfl⟩
        · by_cases hj : j = L4 + 1
          · subst hj; exact hvProc (Finset.mem_insert_self _ _)
          · exact hvNot.1.1.2 (ivP_mem_runFutureSet C r (E := intLen C r) (m := L4 + 1) (j := j) (by omega) hj2)
        · by_cases hj : j = L4 + 1
          · subst hj; exact hvProc (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          · exact hvNot.1.1.2 ((mem_runFutureSet_iff C r (intLen C r) (L4 + 1)).mpr ⟨hvX, Or.inr ⟨j, by omega, hj2, rfl⟩⟩)
      have hvNotFp : v ∉ F.proc := fun h => hvProc (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))
      have hcd : v ∈ F.charged ∪ open6Deferred F := by
        by_cases hd : v ∈ open6Deferred F
        · exact Finset.mem_union_right _ hd
        · exact Finset.mem_union_left _ (hM5.compl v hvX hvNotW hvNotFp hd)
      rcases Finset.mem_union.mp (hOpen_to_F1 v hcd) with hcd1 | hp'
      · exact hcd1
      · exact False.elim (hvNot (Finset.mem_union_right _ hp'))
    · intro v hv; rw [d.hnbs] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hpL_ch1)
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hqL_ch1)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu5_ch1)
    · refine ⟨fun h => ?_, fun x hx hd => ?_⟩
      · rcases Finset.mem_insert.mp h with h0 | hxF
        · exact d.hne.2.2.2.2 h0.symm
        · exact (hM5.future _ hqC_fut).1 hxF
      · rcases Finset.mem_insert.mp hx with rfl | hxF
        · exact hu5_ch1
        · exact False.elim (hqC_sep x hxF hd)
    · intro y hy hch
      rcases (hF1_ch_mem y hch).1 with rfl | rfl | rfl | hsM | hc
      · exact (hWx0 _ hy).2.2.2.1 rfl
      · exact (hWx0 _ hy).1 rfl
      · exact (hWx0 _ hy).2.1 rfl
      · exact (hM5.wx _ hy).2 hsM
      · exact (hM5.wx _ hy).1 hc
    · intro v hv hch
      rw [Nat.add_zero] at hv
      have hv0 : v ∈ runFutureSet C r (intLen C r) L4 := by
        rcases ((mem_runFutureSet_iff C r (intLen C r) (L4 + 1)).mp hv).2 with ⟨j, hj1, hj2, rfl⟩ | ⟨j, hj1, hj2, rfl⟩
        · exact ivP_mem_runFutureSet C r (E := intLen C r) (m := L4) (j := j) (by omega) hj2
        · exact (mem_runFutureSet_iff C r (intLen C r) L4).mpr ⟨((mem_runFutureSet_iff C r (intLen C r) (L4 + 1)).mp hv).1, Or.inr ⟨j, by omega, hj2, rfl⟩⟩
      rcases (hF1_ch_mem v hch).1 with rfl | rfl | rfl | hsM | hc
      · rcases ((mem_runFutureSet_iff C r (intLen C r) (L4 + 1)).mp hv).2 with ⟨j, hj1, hj2, he⟩ | ⟨j, hj1, hj2, he⟩
        · have hgt := hfarR.1 j (by omega) hj2; rw [← he, dist_self] at hgt; norm_num at hgt
        · have hgt := hfarR.2 j (by omega) hj2; rw [← he, dist_self] at hgt; norm_num at hgt
      · rcases ((mem_runFutureSet_iff C r (intLen C r) (L4 + 1)).mp hv).2 with ⟨j, hj1, hj2, he⟩ | ⟨j, hj1, hj2, he⟩
        · exact (interval_p_p_dist_gt_one C r (j₁ := L4) (j₂ := j) (by omega) hj2).2.2 he
        · exact (interval_p_q_dist_gt_one_right C r ctx.hT (j₁ := L4) (j₂ := j) (by omega) hj2).2.2 he
      · rcases ((mem_runFutureSet_iff C r (intLen C r) (L4 + 1)).mp hv).2 with ⟨j, hj1, hj2, he⟩ | ⟨j, hj1, hj2, he⟩
        · exact (interval_p_q_dist_gt_one_left C r ctx.hT (j₁ := L4) (j₂ := j) (by omega) hj2).2.2 he
        · exact (interval_q_q_dist_gt_one C r ctx.hT (j₁ := L4) (j₂ := j) (by omega) hj2).2.2 he
      · exact (hM5.future v hv0).2.2 hsM
      · exact (hM5.future v hv0).2.1 hc
    · intro x hx hna hxa
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact absurd (Or.inl rfl) hna
      · rcases Finset.mem_insert.mp hx1 with rfl | hxA
        · exact absurd (Or.inr (Or.inl rfl)) hna
        · exact absurd hxA hxa
    · intro u hu hnot0
      exact Finset.mem_union_right _ (mem_insOpt_se.mpr (Or.inl (sub_entryPending_diff_init ctx hsmall pinL false hsz hu hnot0)))
  have hsound_pre : AnchoredPrepay.SoundPool10Pre anchor P F1 anchor (subActivePending ctx pinL false 0)
      (poolBridgeMid5ToRun F.sM.isSome (subEffCol ctx pinL false 0).hasL
        adjL adjR sAdj rAdj extU5 (subEffCol ctx pinL false 0).qExt pool) := by
    rw [subActivePending_zero]
    exact AnchoredPrepay.SoundPool10Pre.of_initial (sub_pendingFrom_subset ctx pinL false 0)
      (soundPool10Pre_bridgeMid5ToRun hS hpool)
  exact ⟨F1, hF1_proc, hready, hwin, hsound_pre⟩

/-- **Unified `SubStripCtx` Entry from `mid5` Corner (`sub_init_fromMid5_win`):**
Bridges `Open6Frontier M false` across `(p_{L4+1}, u5, q_{L4+1})` into a right-side `SubStripCtx`
run with exact `qR1_ext = (subEffCol ctx pinL false 0).qExt ∈ {0, 1}`, supporting both `pinL = false`
(budget) and `pinL = true` (hexagon `deg(u5) = 6`). -/
theorem sub_init_fromMid5_win {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
    {rule : RuleSpec} (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {L4 sz : ℕ} (ctx : SubStripCtx C (cycShift (numIntervals_pos C) r0 t) L4 sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) (hsz : 1 ≤ sz) (pinL : Bool)
    {u5 : Plane} (d : OuterV10CornerCompose.M5CornerData C (cycShift (numIntervals_pos C) r0 t) L4 u5)
    {Wx : Finset Plane}
    (hWx : SubRunWxSep C (cycShift (numIntervals_pos C) r0 t) ctx
      (intLen C (cycShift (numIntervals_pos C) r0 t)) Wx)
    (hU0 : v10Upper C (cycShift (numIntervals_pos C) r0 t) (L4 + 1) \ ctx.U ⟨0, by omega⟩ ⊆ {u5})
    (hWx0 : ∀ y ∈ Wx, ivP C (cycShift (numIntervals_pos C) r0 t) L4 ≠ y ∧
      ivQ C (cycShift (numIntervals_pos C) r0 t) L4 ≠ y ∧
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) L4) y ≠ 1 ∧
      u5 ≠ y ∧ dist u5 y ≠ 1)
    {F : Open6Frontier M false} {pool : List DP6}
    (hM5 : OuterV10CornerCompose.M5OpenInv C (cycShift (numIntervals_pos C) r0 t) L4 u5 Wx F)
    (hpool : SoundPool6 F pool)
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F.proc)
    (hpC_sep : ∀ x ∈ F.proc, dist x (ivP C (cycShift (numIntervals_pos C) r0 t) (L4 + 1)) = 1 →
      x = ivP C (cycShift (numIntervals_pos C) r0 t) L4 ∨
      x = ivQ C (cycShift (numIntervals_pos C) r0 t) L4)
    (hqC_sep : ∀ x ∈ F.proc, dist x (ivQ C (cycShift (numIntervals_pos C) r0 t) (L4 + 1)) ≠ 1)
    (hu5_proc : ∀ x ∈ F.proc, dist x u5 = 1 → x = ivQ C (cycShift (numIntervals_pos C) r0 t) L4)
    (hsM_sep : ∀ s, F.sM = some s →
      dist (ivP C (cycShift (numIntervals_pos C) r0 t) (L4 + 1)) s ≠ 1 ∧
      dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (L4 + 1)) s ≠ 1 ∧
      s ∉ subEntryPending ctx pinL false ∧ (∀ u, subLeftSlot ctx pinL false 0 = some u → s ≠ u))
    (hEsep : SubEntrySep C (cycShift (numIntervals_pos C) r0 t)
      (intLen C (cycShift (numIntervals_pos C) r0 t)) ctx pinL false (insert u5 F.proc))
    (adjL adjR sAdj rAdj : Bool) (extU5 : ℕ)
    (hAdjL : dist u5 (ivQ C (cycShift (numIntervals_pos C) r0 t) L4) = 1 → adjL = true)
    (hAdjR : dist u5 (ivQ C (cycShift (numIntervals_pos C) r0 t) (L4 + 1)) = 1 → adjR = true)
    (hSAdj : ∀ s, F.sM = some s → dist u5 s = 1 → sAdj = true)
    (hRAdj : ∀ u, subLeftSlot ctx pinL false 0 = some u → dist u5 u = 1 → rAdj = true)
    (hExtU5 : (unitNbs M.X u5 ∩ (F.charged \ insOpt (subLeftSlot ctx pinL false 0) ∅)).card ≤ extU5) :
    let r' := cycShift (numIntervals_pos C) r0 t
    let anchor := insert u5 F.proc
    ∃ F1 : RunFrontier M,
      SubRunReady C r' ctx pinL false anchor anchor 0 F1 ∧
      SubRunWinInv C r' ctx pinL false (intLen C r') 0 Wx ∅ anchor F1 ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F1.proc ∧
      AnchoredPrepay.SoundPool10Pre anchor (subEntryPending ctx pinL false) F1 anchor
        (subActivePending ctx pinL false 0)
        (poolBridgeMid5ToRun F.sM.isSome (subEffCol ctx pinL false 0).hasL
          adjL adjR sAdj rAdj extU5 (subEffCol ctx pinL false 0).qExt pool) := by
  obtain ⟨F1, hF1p, hready, hwin, hpool1⟩ := sub_init_fromMid5_core ctx hsmall hsz pinL d
    hWx hU0 hWx0 hM5 hpool hpC_sep hqC_sep hu5_proc hsM_sep hEsep
    adjL adjR sAdj rAdj extU5 hAdjL hAdjR hSAdj hRAdj hExtU5
  have hD := ctx.hM
  have hu5_nb : u5 ∈ unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (L4 + 1)) := by
    rw [d.hnbs]; simp
  have hL_u5 := (interval_u5_endpoints hg ht hnm1 (c := L4 + 1) (by omega) (by omega)
    (by simpa only [Nat.add_sub_cancel] using d.htriL) d.htriR hu5_nb
    (by simpa only [Nat.add_sub_cancel] using d.hne.1) d.hne.2.2.1
    (by simpa only [Nat.add_sub_cancel] using d.hne.2.2.2.1) d.hne.2.2.2.2).1
  have hown1 : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F1.proc := by
    rw [hF1p]
    exact ownedBefore_insert C
      (ownedBefore_insert C
        (ownedBefore_insert C hown
          (Or.inr ⟨blockOf rule.la t, Nat.lt_succ_self _, OuterMidCorner.blockOf_lt_length nodeGeom ht, .deep, hL_u5⟩))
        (Or.inr ⟨blockOf rule.la t, Nat.lt_succ_self _, OuterMidCorner.blockOf_lt_length nodeGeom ht, .deep,
          interval_q_leftDeep hg ht hnm1 (j := L4 + 1) (by omega) d.htriR⟩))
      (Or.inr ⟨blockOf rule.la t, Nat.lt_succ_self _, OuterMidCorner.blockOf_lt_length nodeGeom ht, .deep,
        interval_p_leftDeep hg ht hnm1 (j := L4 + 1) (by omega)⟩)
  exact ⟨F1, hready, hwin, hown1, hpool1⟩

/-- Interval-local core for `sub_init_fromMidNt_win` (`mnti` Phase-B `MidNtFrontier → RunFrontier`,
`off = L4 + 1`, arbitrary `sz = R4 ≥ 1`, `Wx`, `U = ∅`). -/
private lemma sub_init_fromMidNt_core {L4 sz : ℕ} (ctx : SubStripCtx C r (L4 + 1) sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) (hsz : 1 ≤ sz)
    {wA wB : Plane} (d : OuterMntiM1Geom.MntiCornerData C r L4 wA wB)
    {Wx : Finset Plane} (hWx : SubRunWxSep C r ctx (intLen C r) Wx)
    (hU0 : v10Upper C r (L4 + 2) \ ctx.U ⟨0, by omega⟩ ⊆ {wB})
    (hWx0 : ∀ y ∈ Wx, ivP C r (L4 + 1) ≠ y ∧ wA ≠ y ∧ wB ≠ y ∧ dist wB y ≠ 1)
    {F : MidNtFrontier M} {pool : List DPMidNt}
    (hcov : OuterRunBridge.MidNtCov C F (intVert C r (L4 + 1))) (hwA_eq : F.wA = wA)
    (hcompl : OuterMidCorner.MidNtCompl F (insert wB (Wx ∪ runFutureSet C r (intLen C r) (L4 + 1))))
    (hpool : SoundPoolMidNt F pool)
    (hpA_cov : unitNbs M.X F.pA ⊆ insert (ivP C r (L4 + 2)) (insert F.wA F.charged))
    (hwA_cov : unitNbs M.X F.wA ⊆ insert wB (insert F.pA (insert F.wA F.charged)))
    (hWx_ch : ∀ y ∈ Wx, y ∉ F.charged)
    (hfut_ch : ∀ v ∈ runFutureSet C r (intLen C r) (L4 + 1), v ∉ F.proc ∧ v ∉ F.charged)
    (hwB_fresh : wB ∉ F.proc ∧ wB ∉ F.charged)
    (hpB_sep : ∀ x ∈ F.proc, dist x (ivP C r (L4 + 2)) = 1 → x = ivP C r (L4 + 1))
    (hqB_sep : ∀ x ∈ F.proc, dist x (ivQ C r (L4 + 2)) ≠ 1)
    (hwB_proc : ∀ x ∈ F.proc, dist x wB = 1 → x = wA)
    (hEsep : SubEntrySep C r (intLen C r) ctx false false (insert wB F.proc))
    (aw aqR ra : Bool) (extWB : ℕ)
    (hAW : dist wB wA = 1 → aw = true)
    (hAqR : dist wB (ivQ C r (L4 + 2)) = 1 → aqR = true)
    (hRA : ∀ u, subLeftSlot ctx false false 0 = some u → dist wB u = 1 → ra = true)
    (hExtWB : (unitNbs M.X wB ∩ (F.charged \ insOpt (subLeftSlot ctx false false 0) ∅)).card ≤ extWB) :
    let anchor := insert wB F.proc
    ∃ F1 : RunFrontier M,
      F1.proc = insert (ivP C r (L4 + 2)) (insert (ivQ C r (L4 + 2)) anchor) ∧
      SubRunReady C r ctx false false anchor anchor 0 F1 ∧
      SubRunWinInv C r ctx false false (intLen C r) 0 Wx ∅ anchor F1 ∧
      AnchoredPrepay.SoundPool10Pre anchor (subEntryPending ctx false false) F1 anchor
        (subActivePending ctx false false 0)
        (poolBridgeMidNtToRun (subEffCol ctx false false 0).hasL aw aqR ra extWB
          (subEffCol ctx false false 0).qExt pool) := by
  classical
  have hD : L4 + 1 + sz + 2 ≤ intLen C r := ctx.hM
  have hwB_X : wB ∈ M.X := (Finset.mem_filter.mp d.hB).1
  have hnbB := mnti_data_neighborsB d
  have hpB_fut : ivP C r (L4 + 2) ∈ runFutureSet C r (intLen C r) (L4 + 1) :=
    ivP_mem_runFutureSet C r (E := intLen C r) (m := L4 + 1) (j := L4 + 2) le_rfl (by omega)
  have hqB_fut : ivQ C r (L4 + 2) ∈ runFutureSet C r (intLen C r) (L4 + 1) :=
    ivQ_mem_runFutureSet C r (E := intLen C r) (m := L4 + 1) (j := L4 + 2) le_rfl (by omega) d.htriB
  let P := subEntryPending ctx false false
  let r1 := subLeftSlot ctx false false 0
  let W_nt : Finset Plane := insert wB (Wx ∪ runFutureSet C r (intLen C r) (L4 + 1))
  have hPX : P ⊆ M.X := fun _ hu => sub_entryPending_mem_X ctx false false hu
  have hupper_in_ch : ∀ {i : Fin sz} {u : Plane}, u ∈ ctx.U i → u ∉ insert wB F.proc → u ∈ F.charged := by
    intro i u hUi huA
    have huX := sub_upper_mem_X ctx hUi
    have hu_notW : u ∉ W_nt := by
      simp only [W_nt, Finset.mem_insert, Finset.mem_union, not_or]
      refine ⟨fun h => huA (h ▸ Finset.mem_insert_self _ _), fun hW => ?_, fun hF => ?_⟩
      · exact (hWx.hq u hW (L4 + 1 + i.val + 1) (by omega) (by omega) (ctx.htri i.val i.isLt)).1 (sub_upper_dist_q ctx hUi)
      · rcases ((mem_runFutureSet_iff C r (intLen C r) (L4 + 1)).mp hF).2 with ⟨j, hj1, hj2, rfl⟩ | ⟨j, hj1, hj2, rfl⟩
        · exact (sub_upper_not_adj_any_p ctx hsmall (k := j) hj2 hUi).2 rfl
        · exact sub_upper_ne_q ctx hsmall hj2 hUi rfl
    exact hcompl u huX hu_notW (fun h => huA (Finset.mem_insert_of_mem h))
      (fun h => huA (Finset.mem_insert_of_mem (h ▸ F.hpA_mem)))
      (fun h => huA (Finset.mem_insert_of_mem (h ▸ F.hwA_mem)))
  have hqB_ext_bd : (unitNbs M.X (ivQ C r (L4 + 2)) ∩ ((F.charged \ P) \ insOpt r1 ∅)).card ≤
      (subEffCol ctx false false 0).qExt := by
    apply sub_col0_qExt_bound ctx hsmall false false hsz
    · intro v hv
      obtain ⟨hvNb, hvSD⟩ := Finset.mem_inter.mp hv
      have hvCh : v ∈ F.charged := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hvSD).1).1
      have hvV10 : v ∈ v10Upper C r (L4 + 2) := by
        rw [v10Upper_eq (by omega)]
        refine Finset.mem_sdiff.mpr ⟨hvNb, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro he; exact (hfut_ch _ hpB_fut).2 (he ▸ hvCh)
        · intro he; exact (hfut_ch _ (ivP_mem_runFutureSet C r (E := intLen C r) (m := L4 + 1) (j := L4 + 3) (by omega) (by omega))).2 (he ▸ hvCh)
        · intro he
          have hnt : ivQ C r (L4 + 1) ∉ M.X := by
            have := d.hnt; unfold isTriEdge at this; rwa [next_intVert] at this
          exact hnt (he ▸ F.hcharged_sub hvCh)
        · intro he; exact (hfut_ch v ((mem_runFutureSet_iff C r (intLen C r) (L4 + 1)).mpr
            ⟨F.hcharged_sub hvCh, Or.inr ⟨L4 + 3, by omega, by omega, he⟩⟩)).2 hvCh
      by_contra hnotU
      have hvwB : v = wB := Finset.mem_singleton.mp (hU0 (Finset.mem_sdiff.mpr ⟨hvV10, hnotU⟩))
      exact hwB_fresh.2 (hvwB ▸ hvCh)
    · intro u hu hv; exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).2).1).2 hu
    · intro u hu hv; exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).2).2 (mem_insOpt_se.mpr (Or.inl hu))
  let hS : PrepayMidNtToRunStep F P (subEffCol ctx false false 0).hasL aw aqR ra extWB
      (subEffCol ctx false false 0).qExt := {
    pB := ivP C r (L4 + 2), wB := wB, qB := ivQ C r (L4 + 2), r1 := r1
    hpB_X := C.mem_X _, hwB_X := hwB_X, hqB_X := ivQ_mem_X C r d.htriB
    hr1_eq := sub_leftSlot_isSome ctx false false (by omega)
    hpB_fresh := ⟨(hfut_ch _ hpB_fut).1, (hfut_ch _ hpB_fut).2,
      fun h => by have hd := (Finset.mem_filter.mp d.hB).2; rw [h, dist_self] at hd; norm_num at hd,
      fun h => by have hd := (ivQ_dists C r (L4 + 2)).1; rw [← h, dist_self] at hd; norm_num at hd⟩
    hwB_fresh := ⟨hwB_fresh.1, hwB_fresh.2, d.hneB.2.1⟩
    hqB_fresh := ⟨(hfut_ch _ hqB_fut).1, (hfut_ch _ hqB_fut).2⟩
    hpB_only_pA := fun x hx hd => by rw [hcov.hpA]; exact hpB_sep x hx hd
    hpB_ext := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
      obtain ⟨hnb, hsd⟩ := Finset.mem_inter.mp hv
      have hvCh := (Finset.mem_sdiff.mp hsd).1
      rw [hnbB] at hnb; simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
      rcases hnb with rfl | rfl | rfl | rfl
      · exact F.hpA_not_ch (hcov.hpA ▸ hvCh)
      · exact (hfut_ch _ (ivP_mem_runFutureSet C r (E := intLen C r) (m := L4 + 1) (j := L4 + 3) (by omega) (by omega))).2 hvCh
      · exact (hfut_ch _ hqB_fut).2 hvCh
      · exact hwB_fresh.2 hvCh
    hwB_only_wA := fun x hx hd => ⟨hAW (by rw [hwB_proc x hx hd, dist_comm] at hd; exact hd), hwA_eq.symm ▸ hwB_proc x hx hd⟩
    hwB_ext := hExtWB
    hqB_no_proc := hqB_sep
    hqB_ext := hqB_ext_bd
    hwB_qB := hAqR
    hr1_spec := fun u hu => by
      have hUr := sub_leftSlot_mem ctx false false (by omega) hu
      have huX := sub_upper_mem_X ctx hUr
      have huA := hEsep.hr0_fresh u hu
      have hu_ch : u ∈ F.charged := hupper_in_ch hUr huA
      refine ⟨huX, ?_, fun x hx hd => ?_, hRA u hu⟩
      · simp only [Finset.mem_insert, not_or]
        exact ⟨(sub_upper_not_adj_any_p ctx hsmall (k := L4 + 2) (by omega) hUr).2.symm,
          (sub_upper_ne_q ctx hsmall (by omega) hUr).symm,
          fun h => huA (h ▸ Finset.mem_insert_self _ _), fun h => huA (Finset.mem_insert_of_mem h)⟩
      · simp only [Finset.mem_insert] at hx
        rcases hx with rfl | rfl | hxF
        · exact False.elim ((sub_upper_not_adj_any_p ctx hsmall (k := L4 + 2) (by omega) hUr).1 hd)
        · exact Or.inl rfl
        · exact Or.inr ⟨hxF, hu_ch⟩
    hP_X := hPX
    hP_disj_proc := Finset.disjoint_left.mpr fun u hu hx => by
      obtain ⟨i, _, hUi⟩ := sub_entryPending_upper ctx false false hu
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact (sub_upper_not_adj_any_p ctx hsmall (k := L4 + 2) (by omega) hUi).2 rfl
      · rcases Finset.mem_insert.mp hx1 with rfl | hxA
        · exact sub_upper_ne_q ctx hsmall (by omega) hUi rfl
        · exact hEsep.hpend_fresh u hu hxA
    hP_not_r1 := fun u hu => sub_leftSlot_zero_not_entryPending ctx false false hu
    hP_contact := fun _ _ u hu _ => by
      obtain ⟨i, _, hUi⟩ := sub_entryPending_upper ctx false false hu
      exact hupper_in_ch hUi (hEsep.hpend_fresh u hu) }
  let F1 := hS.nextFrontier
  let anchor := insert wB F.proc
  have hF1_proc : F1.proc = insert (ivP C r (L4 + 2)) (insert (ivQ C r (L4 + 2)) anchor) := rfl
  have hF1_ch_mem : ∀ v, v ∈ F1.charged →
      (v = wB ∨ v = ivP C r (L4 + 1) ∨ v = wA ∨ v ∈ F.charged) ∧ v ∉ P ∧ r1 ≠ some v := by
    intro v hv
    obtain ⟨h1, hnr⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨h2, hnP⟩ := Finset.mem_sdiff.mp h1
    refine ⟨?_, hnP, fun h => hnr (mem_insOpt_se.mpr (Or.inl h))⟩
    rcases Finset.mem_insert.mp h2 with rfl | h3
    · exact Or.inl rfl
    · rcases Finset.mem_insert.mp h3 with rfl | h4
      · exact Or.inr (Or.inl hcov.hpA)
      · rcases Finset.mem_insert.mp h4 with rfl | hc
        · exact Or.inr (Or.inr (Or.inl hwA_eq))
        · exact Or.inr (Or.inr (Or.inr hc))
  have hwB_ch1 : wB ∈ F1.charged := Finset.mem_sdiff.mpr
    ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _, fun h => hEsep.hpend_fresh wB h (Finset.mem_insert_self _ _)⟩,
     fun h => by rcases mem_insOpt_se.mp h with h1 | h0; exact hEsep.hr0_fresh wB h1 (Finset.mem_insert_self _ _); exact Finset.notMem_empty _ h0⟩
  have hpA_ch1 : ivP C r (L4 + 1) ∈ F1.charged := Finset.mem_sdiff.mpr
    ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (by unfold ivP; rw [← hcov.hpA]; exact Finset.mem_insert_self _ _),
      fun h => hEsep.hpend_fresh _ h (Finset.mem_insert_of_mem (by unfold ivP; rw [← hcov.hpA]; exact F.hpA_mem))⟩,
     fun h => by rcases mem_insOpt_se.mp h with h1 | h0; exact hEsep.hr0_fresh _ h1 (Finset.mem_insert_of_mem (by unfold ivP; rw [← hcov.hpA]; exact F.hpA_mem)); exact Finset.notMem_empty _ h0⟩
  have hwA_ch1 : wA ∈ F1.charged := Finset.mem_sdiff.mpr
    ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hwA_eq ▸ Finset.mem_insert_self _ _)),
      fun h => hEsep.hpend_fresh _ h (Finset.mem_insert_of_mem (hwA_eq ▸ F.hwA_mem))⟩,
     fun h => by rcases mem_insOpt_se.mp h with h1 | h0; exact hEsep.hr0_fresh _ h1 (Finset.mem_insert_of_mem (hwA_eq ▸ F.hwA_mem)); exact Finset.notMem_empty _ h0⟩
  have hMid_to_F1 : ∀ v, v ∈ insert wB (insert F.pA (insert F.wA F.charged)) → v ∈ F1.charged ∪ runDeferred F1 ∪ P := by
    intro v hv
    by_cases hvP : v ∈ P
    · exact Finset.mem_union_right _ hvP
    · by_cases hvL : r1 = some v
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          ((mem_deferred (F := F1)).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hvL)))))))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hv, hvP⟩, fun h => by rcases mem_insOpt_se.mp h with h1 | h0; exact hvL h1; exact Finset.notMem_empty _ h0⟩))
  have hready : SubRunReady C r ctx false false anchor anchor 0 F1 := by
    refine ⟨by omega, Finset.Subset.rfl, fun x hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx),
      ?_, rfl, rfl, rfl, rfl, rfl, rfl, (fun _ h => by cases h), ?_, ?_, (fun _ h => by omega)⟩
    · intro x hx; rw [hF1_proc] at hx
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact Or.inr (Or.inl ⟨0, le_rfl, Or.inl (by simp)⟩)
      · rcases Finset.mem_insert.mp hx1 with rfl | hxA
        · exact Or.inr (Or.inl ⟨0, le_rfl, Or.inr (by simp)⟩)
        · exact Or.inl hxA
    · intro u hu hch; exact (hF1_ch_mem u hch).2.1 (sub_pendingFrom_subset ctx false false 0 hu)
    · intro u hu hch; exact (hF1_ch_mem u hch).2.1 (sub_rightSlot_mem_entryPending ctx hsmall false false (by omega) hu)
  have hwin : SubRunWinInv C r ctx false false (intLen C r) 0 Wx ∅ anchor F1 := by
    refine ⟨by omega, hD, le_rfl, ?_, ?_, Or.inl ?_, ?_, ?_, ?_,
      Finset.disjoint_empty_right _, fun _ h => absurd h (Finset.notMem_empty _), Finset.disjoint_empty_left _, ?_, ?_⟩
    · refine ⟨rfl, ?_, ?_, ?_⟩
      · rw [Nat.add_zero, prev_intVert_succ]; change ivP C r (L4 + 1) ∈ F1.proc
        rw [hF1_proc]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by unfold ivP; rw [← hcov.hpA]; exact F.hpA_mem)))
      · rw [Nat.add_zero, prev_intVert_succ]; exact hpA_ch1
      · intro x hx hna v hv
        rcases Finset.mem_insert.mp hx with rfl | hx1
        · exact absurd (Or.inl rfl) hna
        · rcases Finset.mem_insert.mp hx1 with rfl | hxA
          · exact absurd (Or.inr (Or.inl rfl)) hna
          · rcases Finset.mem_insert.mp hxA with rfl | hxF
            · -- `x = wB`
              have hvX := (Finset.mem_filter.mp hv).1
              have hdv := (Finset.mem_filter.mp hv).2
              by_cases hvP : v ∈ P
              · exact Finset.mem_union_right _ hvP
              · by_cases hvFp : v ∈ F.proc
                · rw [hwB_proc v hvFp (by rw [dist_comm]; exact hdv)]
                  exact Finset.mem_union_left _ (Finset.mem_union_left _ hwA_ch1)
                · by_cases hvW : v ∈ W_nt
                  · rcases Finset.mem_insert.mp hvW with rfl | hW1
                    · rw [dist_self] at hdv; exact False.elim (zero_ne_one hdv)
                    · rcases Finset.mem_union.mp hW1 with hWx' | hFut
                      · exact False.elim ((hWx0 v hWx').2.2.2 hdv)
                      · rcases ((mem_runFutureSet_iff C r (intLen C r) (L4 + 1)).mp hFut).2 with ⟨j, hj1, hj2, rfl⟩ | ⟨j, hj1, hj2, rfl⟩
                        · by_cases hj : j = L4 + 2
                          · subst hj; exact Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_deferred (F := F1)).mpr (Or.inl rfl)))
                          · exact False.elim ((ne_of_gt (mnti_data_hwB_pR ctx.hT d (by omega) hj2)) hdv)
                        · by_cases hj : j = L4 + 2
                          · subst hj; exact Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_deferred (F := F1)).mpr (Or.inr (Or.inl rfl))))
                          · exact False.elim ((ne_of_gt (mnti_data_hwB_qR ctx.hT d (by omega) hj2)) hdv)
                  · exact hMid_to_F1 v (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                      (hcompl v hvX hvW hvFp (fun h => hvFp (h ▸ F.hpA_mem)) (fun h => hvFp (h ▸ F.hwA_mem))))))
            · by_cases hxp : x = F.pA
              · rcases Finset.mem_insert.mp (hpA_cov (hxp ▸ hv)) with rfl | h1
                · exact Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_deferred (F := F1)).mpr (Or.inl rfl)))
                · exact hMid_to_F1 v (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h1))
              · by_cases hxw : x = F.wA
                · exact hMid_to_F1 v (hwA_cov (hxw ▸ hv))
                · exact hMid_to_F1 v (Finset.mem_insert_of_mem (hcov.hcov_inner x hxF hxp hxw hv))
    · intro v hvX hvNot hvProc
      have hvNotW : v ∉ W_nt := by
        simp only [W_nt, Finset.mem_insert, Finset.mem_union, not_or]
        simp only [Finset.mem_union, not_or, Nat.add_zero] at hvNot
        refine ⟨fun h => hvProc (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))),
          hvNot.1.1.1, fun hF => ?_⟩
        rcases ((mem_runFutureSet_iff C r (intLen C r) (L4 + 1)).mp hF).2 with ⟨j, hj1, hj2, rfl⟩ | ⟨j, hj1, hj2, rfl⟩
        · by_cases hj : j = L4 + 2
          · subst hj; exact hvProc (Finset.mem_insert_self _ _)
          · exact hvNot.1.1.2 (ivP_mem_runFutureSet C r (E := intLen C r) (m := L4 + 2) (j := j) (by omega) hj2)
        · by_cases hj : j = L4 + 2
          · subst hj; exact hvProc (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          · exact hvNot.1.1.2 ((mem_runFutureSet_iff C r (intLen C r) (L4 + 2)).mpr ⟨hvX, Or.inr ⟨j, by omega, hj2, rfl⟩⟩)
      have hvNotFp : v ∉ F.proc := fun h => hvProc (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))
      have hc := hcompl v hvX hvNotW hvNotFp (fun h => hvNotFp (h ▸ F.hpA_mem)) (fun h => hvNotFp (h ▸ F.hwA_mem))
      rcases Finset.mem_union.mp (hMid_to_F1 v (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hc)))) with hcd1 | hp'
      · exact hcd1
      · exact False.elim (hvNot (Finset.mem_union_right _ hp'))
    · intro v hv; rw [hnbB] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hpA_ch1)
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hwB_ch1)
    · refine ⟨fun h => ?_, fun x hx hd => ?_⟩
      · rcases Finset.mem_insert.mp h with h0 | hxF
        · exact d.hneB.2.1 h0.symm
        · exact (hfut_ch _ hqB_fut).1 hxF
      · rcases Finset.mem_insert.mp hx with rfl | hxF
        · exact hwB_ch1
        · exact False.elim (hqB_sep x hxF (by simpa only [Nat.add_assoc] using hd))
    · intro y hy hch
      rcases (hF1_ch_mem y hch).1 with rfl | rfl | rfl | hc
      · exact (hWx0 _ hy).2.2.1 rfl
      · exact (hWx0 _ hy).1 rfl
      · exact (hWx0 _ hy).2.1 rfl
      · exact hWx_ch y hy hc
    · intro v hv hch
      rw [Nat.add_zero] at hv
      have hv0 : v ∈ runFutureSet C r (intLen C r) (L4 + 1) := by
        rcases ((mem_runFutureSet_iff C r (intLen C r) (L4 + 2)).mp hv).2 with ⟨j, hj1, hj2, rfl⟩ | ⟨j, hj1, hj2, rfl⟩
        · exact ivP_mem_runFutureSet C r (E := intLen C r) (m := L4 + 1) (j := j) (by omega) hj2
        · exact (mem_runFutureSet_iff C r (intLen C r) (L4 + 1)).mpr ⟨((mem_runFutureSet_iff C r (intLen C r) (L4 + 2)).mp hv).1, Or.inr ⟨j, by omega, hj2, rfl⟩⟩
      rcases (hF1_ch_mem v hch).1 with rfl | rfl | rfl | hc
      · rcases ((mem_runFutureSet_iff C r (intLen C r) (L4 + 2)).mp hv).2 with ⟨j, hj1, hj2, he⟩ | ⟨j, hj1, hj2, he⟩
        · have hgt := mnti_data_hwB_pR ctx.hT d (by omega) hj2; rw [← he, dist_self] at hgt; norm_num at hgt
        · have hgt := mnti_data_hwB_qR ctx.hT d (by omega) hj2; rw [← he, dist_self] at hgt; norm_num at hgt
      · rcases ((mem_runFutureSet_iff C r (intLen C r) (L4 + 2)).mp hv).2 with ⟨j, hj1, hj2, he⟩ | ⟨j, hj1, hj2, he⟩
        · exact (interval_p_p_dist_gt_one C r (j₁ := L4 + 1) (j₂ := j) (by omega) hj2).2.2 he
        · exact (interval_p_q_dist_gt_one_right C r ctx.hT (j₁ := L4 + 1) (j₂ := j) (by omega) hj2).2.2 he
      · rcases ((mem_runFutureSet_iff C r (intLen C r) (L4 + 2)).mp hv).2 with ⟨j, hj1, hj2, he⟩ | ⟨j, hj1, hj2, he⟩
        · have hgt := mnti_data_hwA_pR ctx.hT d (by omega) hj2; rw [← he, dist_self] at hgt; norm_num at hgt
        · have hgt := mnti_data_hwA_qR ctx.hT d (by omega) hj2; rw [← he, dist_self] at hgt; norm_num at hgt
      · exact (hfut_ch v hv0).2 hc
    · intro x hx hna hxa
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact absurd (Or.inl rfl) hna
      · rcases Finset.mem_insert.mp hx1 with rfl | hxA
        · exact absurd (Or.inr (Or.inl rfl)) hna
        · exact absurd hxA hxa
    · intro u hu hnot0
      exact Finset.mem_union_right _ (mem_insOpt_se.mpr (Or.inl (sub_entryPending_diff_init ctx hsmall false false hsz hu hnot0)))
  have hsound_pre : AnchoredPrepay.SoundPool10Pre anchor P F1 anchor (subActivePending ctx false false 0)
      (poolBridgeMidNtToRun (subEffCol ctx false false 0).hasL aw aqR ra extWB
        (subEffCol ctx false false 0).qExt pool) := by
    rw [subActivePending_zero]
    exact AnchoredPrepay.SoundPool10Pre.of_initial (sub_pendingFrom_subset ctx false false 0)
      (soundPool10Pre_bridgeMidNtToRun hS hpool)
  exact ⟨F1, hF1_proc, hready, hwin, hsound_pre⟩

/-- **Unified `SubStripCtx` Entry from `mnti` Phase-B Corner (`sub_init_fromMidNt_win`):**
Bridges `MidNtFrontier` across `(p_{L4+2}, wB, q_{L4+2})` into a right-side `SubStripCtx` (`R4 ≥ 1`)
with exact `qR1_ext = (subEffCol ctx false false 0).qExt ∈ {0, 1}`. -/
theorem sub_init_fromMidNt_win {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
    {rule : RuleSpec} (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {L4 sz : ℕ} (ctx : SubStripCtx C (cycShift (numIntervals_pos C) r0 t) (L4 + 1) sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) (hsz : 1 ≤ sz)
    {wA wB : Plane} (d : OuterMntiM1Geom.MntiCornerData C (cycShift (numIntervals_pos C) r0 t) L4 wA wB)
    {Wx : Finset Plane}
    (hWx : SubRunWxSep C (cycShift (numIntervals_pos C) r0 t) ctx
      (intLen C (cycShift (numIntervals_pos C) r0 t)) Wx)
    (hU0 : v10Upper C (cycShift (numIntervals_pos C) r0 t) (L4 + 2) \ ctx.U ⟨0, by omega⟩ ⊆ {wB})
    (hWx0 : ∀ y ∈ Wx, ivP C (cycShift (numIntervals_pos C) r0 t) (L4 + 1) ≠ y ∧
      wA ≠ y ∧ wB ≠ y ∧ dist wB y ≠ 1)
    {F : MidNtFrontier M} {pool : List DPMidNt}
    (hcov : OuterRunBridge.MidNtCov C F (intVert C (cycShift (numIntervals_pos C) r0 t) (L4 + 1)))
    (hwA_eq : F.wA = wA)
    (hcompl : OuterMidCorner.MidNtCompl F
      (insert wB (Wx ∪ runFutureSet C (cycShift (numIntervals_pos C) r0 t)
        (intLen C (cycShift (numIntervals_pos C) r0 t)) (L4 + 1))))
    (hpool : SoundPoolMidNt F pool)
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F.proc)
    (hpA_cov : unitNbs M.X F.pA ⊆
      insert (ivP C (cycShift (numIntervals_pos C) r0 t) (L4 + 2)) (insert F.wA F.charged))
    (hwA_cov : unitNbs M.X F.wA ⊆ insert wB (insert F.pA (insert F.wA F.charged)))
    (hWx_ch : ∀ y ∈ Wx, y ∉ F.charged)
    (hfut_ch : ∀ v ∈ runFutureSet C (cycShift (numIntervals_pos C) r0 t)
      (intLen C (cycShift (numIntervals_pos C) r0 t)) (L4 + 1), v ∉ F.proc ∧ v ∉ F.charged)
    (hwB_fresh : wB ∉ F.proc ∧ wB ∉ F.charged)
    (hpB_sep : ∀ x ∈ F.proc, dist x (ivP C (cycShift (numIntervals_pos C) r0 t) (L4 + 2)) = 1 →
      x = ivP C (cycShift (numIntervals_pos C) r0 t) (L4 + 1))
    (hqB_sep : ∀ x ∈ F.proc, dist x (ivQ C (cycShift (numIntervals_pos C) r0 t) (L4 + 2)) ≠ 1)
    (hwB_proc : ∀ x ∈ F.proc, dist x wB = 1 → x = wA)
    (hEsep : SubEntrySep C (cycShift (numIntervals_pos C) r0 t)
      (intLen C (cycShift (numIntervals_pos C) r0 t)) ctx false false (insert wB F.proc))
    (aw aqR ra : Bool) (extWB : ℕ)
    (hAW : dist wB wA = 1 → aw = true)
    (hAqR : dist wB (ivQ C (cycShift (numIntervals_pos C) r0 t) (L4 + 2)) = 1 → aqR = true)
    (hRA : ∀ u, subLeftSlot ctx false false 0 = some u → dist wB u = 1 → ra = true)
    (hExtWB : (unitNbs M.X wB ∩ (F.charged \ insOpt (subLeftSlot ctx false false 0) ∅)).card ≤ extWB) :
    let r' := cycShift (numIntervals_pos C) r0 t
    let anchor := insert wB F.proc
    ∃ F1 : RunFrontier M,
      SubRunReady C r' ctx false false anchor anchor 0 F1 ∧
      SubRunWinInv C r' ctx false false (intLen C r') 0 Wx ∅ anchor F1 ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F1.proc ∧
      AnchoredPrepay.SoundPool10Pre anchor (subEntryPending ctx false false) F1 anchor
        (subActivePending ctx false false 0)
        (poolBridgeMidNtToRun (subEffCol ctx false false 0).hasL aw aqR ra extWB
          (subEffCol ctx false false 0).qExt pool) := by
  obtain ⟨F1, hF1p, hready, hwin, hpool1⟩ := sub_init_fromMidNt_core ctx hsmall hsz d
    hWx hU0 hWx0 hcov hwA_eq hcompl hpool hpA_cov hwA_cov hWx_ch hfut_ch hwB_fresh
    hpB_sep hqB_sep hwB_proc hEsep aw aqR ra extWB hAW hAqR hRA hExtWB
  have hD := ctx.hM
  have hbd : wB ∈ bdIntNbs M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (L4 + 2)) := by
    unfold bdIntNbs
    rw [prev_intVert_succ, next_intVert]
    exact Finset.mem_erase.mpr ⟨d.hneB.2.2, Finset.mem_erase.mpr ⟨d.hneB.1, d.hB⟩⟩
  have hL_wB := OuterMidCorner.interval_midnt_wB_leftDeep hg ht hnm1 (e := L4 + 1) (by omega) (by omega)
    d.hnt (by simpa only [Nat.add_sub_cancel] using d.htriA) d.htriB
    (by simpa only [Nat.add_assoc] using hbd) (by simpa only [Nat.add_assoc] using d.hneB.2.1)
  have hown1 : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F1.proc := by
    rw [hF1p]
    exact ownedBefore_insert C
      (ownedBefore_insert C
        (ownedBefore_insert C hown
          (Or.inr ⟨blockOf rule.la t, Nat.lt_succ_self _, OuterMidCorner.blockOf_lt_length nodeGeom ht, .deep, hL_wB⟩))
        (Or.inr ⟨blockOf rule.la t, Nat.lt_succ_self _, OuterMidCorner.blockOf_lt_length nodeGeom ht, .deep,
          interval_q_leftDeep hg ht hnm1 (j := L4 + 2) (by omega) d.htriB⟩))
      (Or.inr ⟨blockOf rule.la t, Nat.lt_succ_self _, OuterMidCorner.blockOf_lt_length nodeGeom ht, .deep,
        interval_p_leftDeep hg ht hnm1 (j := L4 + 2) (by omega)⟩)
  exact ⟨F1, hready, hwin, hown1, hpool1⟩

/-! ### Part 3.3B-II: Unified Extractors (`std`, `m1In`, `endDefect`, `open6`) for `SubStripCtx` -/

private lemma cycShift_succ_se {K : ℕ} (hK : 0 < K) (r0 : Fin K) (m : ℕ) :
    cycShift hK r0 (m + 1) = cycNext hK (cycShift hK r0 m) := by
  ext; simp [cycShift, cycNext, Nat.add_assoc]

/-- Membership of `F.sPrev` and `F.rCur` at the terminal column `k = sz - 1`. -/
private lemma subRunWin_prev_mem (ctx : SubStripCtx C r off sz) (hsz : 1 ≤ sz)
    {pinL pinR : Bool} {anchor base : Finset Plane} {F : RunFrontier M}
    (H : SubRunReady C r ctx pinL pinR anchor base (sz - 1) F) :
    (∀ s0, F.sPrev = some s0 → 2 ≤ sz ∧ s0 ∈ ctx.U ⟨sz - 2, by omega⟩) ∧
    (∀ u0, F.rCur = some u0 → u0 ∈ ctx.U ⟨sz - 1, by omega⟩) := by
  refine ⟨fun s0 hs0 => ?_, fun u0 hu0 => ?_⟩
  · rw [H.hs] at hs0
    by_cases h0 : sz - 1 = 0
    · rw [ite_eq_left h0] at hs0; cases hs0
    · rw [ite_eq_right h0] at hs0; unfold subColRightOpen at hs0; split_ifs at hs0
      exact ⟨by omega, by simpa only [show sz - 1 - 1 = sz - 2 by omega] using sub_rightSlot_mem ctx pinL pinR (i := sz - 1 - 1) (by omega) hs0⟩
  · rw [H.hr] at hu0
    by_cases h0 : sz - 1 = 0
    · rw [ite_eq_left h0] at hu0; simpa only [h0] using sub_leftSlot_mem ctx pinL pinR (i := 0) (by omega) hu0
    · rw [ite_eq_right h0] at hu0; unfold subColLeftOpen at hu0; split_ifs at hu0
      simpa only [show sz - 1 - 1 + 1 = sz - 1 by omega] using sub_leftSlot_mem ctx pinL pinR (i := sz - 1 - 1 + 1) (by omega) hu0

/-- Exact terminal-column flag alignment and pending closure at `k = sz - 1`. -/
private lemma subRunWin_end_flags (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) (hsz : 1 ≤ sz)
    {pinL pinR : Bool} (hpin : ¬ (pinL = true ∧ pinR = true))
    {E : ℕ} {Wx U anchor base : Finset Plane} {F : RunFrontier M}
    (H : SubRunReady C r ctx pinL pinR anchor base (sz - 1) F)
    (W : SubRunWinInv C r ctx pinL pinR E (sz - 1) Wx U anchor F) :
    let s := subEffRawState ctx pinL (sz - 1)
    F.rNext = none ∧
    F.tPrev.isSome = s.merged ∧
    F.sPrev.isSome = (decide (2 ≤ sz) && s.prevPrev.hasR && !s.merged) ∧
    F.rCur.isSome = (s.prev.hasL && !s.merged) ∧
    (subRightSlot ctx pinL pinR (sz - 1)).isSome = (subEffCol ctx pinL pinR (sz - 1)).hasR ∧
    subEntryPending ctx pinL pinR ⊆ F.charged ∪ runDeferred F ∪ insOpt (subRightSlot ctx pinL pinR (sz - 1)) ∅ ∧
    (pinR = false → (subEffCol ctx pinL pinR (sz - 1)).hasR = s.prev.hasR) ∧
    (∀ t0, F.tPrev = some t0 → 2 ≤ sz ∧ MergedAt C r (off + sz - 1) ∧ t0 = mergedApex C r (off + sz - 1)) := by
  classical
  have hprev_eq : (subEffRawState ctx pinL (sz - 1)).prev = subEffCol ctx pinL false (sz - 1) := by
    cases h1 : sz - 1 with
    | zero => rfl
    | succ m =>
      cases m with
      | zero =>
        change (ctx.subRawState 1).prev = subEffCol ctx pinL false 1
        rw [ctx.subRawState_prev 1]; unfold subEffCol; simp
      | succ n =>
        change (ctx.subRawState (n + 2)).prev = subEffCol ctx pinL false (n + 2)
        rw [ctx.subRawState_prev (n + 2)]; unfold subEffCol; simp
  have hhasL_eq : (subEffCol ctx pinL pinR (sz - 1)).hasL = (subEffRawState ctx pinL (sz - 1)).prev.hasL := by
    rw [hprev_eq]
    cases hpR : pinR with
    | false => rfl
    | true =>
      have hpL : pinL = false := by cases pinL <;> simp_all
      subst hpL; unfold subEffCol
      simp only [Bool.false_eq_true, false_and, and_false, ite_false]
      split_ifs with h
      · rw [h.2.2]; rfl
      · rfl
  have hrNext_none : F.rNext = none := by
    rw [H.hrn]
    split_ifs with hcond
    · exfalso
      have hspec := sub_uR_true_spec ctx hsmall (k := sz - 1 - 1) (by omega) hcond.2
      omega
    · rfl
  have hmerged_eq : (subEffRawState ctx pinL (sz - 1)).merged =
      if 2 ≤ sz then decide (MergedAt C r (off + sz - 1)) else false := by
    by_cases h2 : 2 ≤ sz
    · rw [ite_eq_left h2]
      have hsucc : sz - 1 = (sz - 2) + 1 := by omega
      have hrm : (subEffRawState ctx pinL (sz - 1)).merged = (ctx.subRawState (sz - 1)).merged := by
        cases h1 : sz - 1 with
        | zero => omega
        | succ m => cases m <;> rfl
      rw [hrm, hsucc]
      change (frozenAdvance (ctx.subRawState (sz - 2)) (sz - 2 + 2)
        (ctx.subColState (sz - 2 + 1)) (ctx.subRawBranch (sz - 2))).merged = _
      have hb := (ctx.subRawBranch_spec hsmall (n := sz - 2) (by omega)).2.1
      have hme : (ctx.subRawBranch (sz - 2)).budget.exists = (ctx.subRouteAt (sz - 2)).budget.exists := by
        rw [← hb]; rfl
      change (ctx.subRawBranch (sz - 2)).budget.exists = _
      rw [hme]
      unfold SubStripCtx.subRouteAt
      rw [dite_eq_left (by omega : sz - 2 + 1 < sz)]
      rw [show off + (sz - 2) + 1 = off + sz - 1 by omega]
      by_cases hm : MergedAt C r (off + sz - 1)
      · rw [ite_eq_left hm, decide_eq_true hm]
        have hst : ∀ b : Bool, (if b = true then FrozenBudget.two else FrozenBudget.three).exists = true := by decide
        split_ifs
        all_goals first | rfl | exact hst _
      · rw [ite_eq_right hm, decide_eq_false hm]; rfl
    · rw [ite_eq_right h2]
      have h0 : sz - 1 = 0 := by omega
      rw [h0]; rfl
  have ht_prov : ∀ t0, F.tPrev = some t0 → 2 ≤ sz ∧ MergedAt C r (off + sz - 1) ∧ t0 = mergedApex C r (off + sz - 1) := by
    intro t0 ht0
    rw [H.ht] at ht0
    by_cases h0 : sz - 1 = 0
    · rw [ite_eq_left h0] at ht0; cases ht0
    · rw [ite_eq_right h0] at ht0
      unfold subColMerged at ht0
      rw [show off + (sz - 1 - 1) + 1 = off + sz - 1 by omega] at ht0
      by_cases hm : MergedAt C r (off + sz - 1)
      · rw [ite_eq_left hm] at ht0; exact ⟨by omega, hm, (Option.some.inj ht0).symm⟩
      · rw [ite_eq_right hm] at ht0; cases ht0
  have ht_isSome : F.tPrev.isSome = (subEffRawState ctx pinL (sz - 1)).merged := by
    rw [hmerged_eq, H.ht]
    by_cases h2 : 2 ≤ sz
    · rw [ite_eq_left h2, ite_eq_right (show sz - 1 ≠ 0 by omega)]
      unfold subColMerged; rw [show off + (sz - 1 - 1) + 1 = off + sz - 1 by omega]
      by_cases hm : MergedAt C r (off + sz - 1)
      · rw [ite_eq_left hm, decide_eq_true hm]; rfl
      · rw [ite_eq_right hm, decide_eq_false hm]; rfl
    · rw [ite_eq_right h2, ite_eq_left (show sz - 1 = 0 by omega)]; rfl
  have hs_isSome : F.sPrev.isSome =
      (decide (2 ≤ sz) && (subEffRawState ctx pinL (sz - 1)).prevPrev.hasR &&
        !(subEffRawState ctx pinL (sz - 1)).merged) := by
    rw [hmerged_eq, H.hs]
    by_cases h2 : 2 ≤ sz
    · rw [ite_eq_left h2, ite_eq_right (show sz - 1 ≠ 0 by omega), decide_eq_true h2, Bool.true_and]
      have hpp : (subEffRawState ctx pinL (sz - 1)).prevPrev = subEffCol ctx pinL pinR (sz - 2) := by
        have h1 : (subEffRawState ctx pinL (sz - 1)).prevPrev = subEffCol ctx pinL false (sz - 2) := by
          cases h2' : sz - 2 with
          | zero => rw [show sz - 1 = 1 by omega]; rfl
          | succ n =>
            rw [show sz - 1 = (n + 1) + 1 by omega]
            change (ctx.subRawState ((n + 1) + 1)).prevPrev = subEffCol ctx pinL false (n + 1)
            rw [ctx.subRawState_prevPrev (n + 1)]; unfold subEffCol; simp
        rw [h1]
        cases hpR : pinR with
        | false => rfl
        | true =>
          have hpL : pinL = false := by cases pinL <;> simp_all
          subst hpL; unfold subEffCol; simp [show sz - 2 + 1 ≠ sz by omega]
      rw [hpp, ← sub_rightSlot_isSome ctx pinL pinR (i := sz - 2) (by omega)]
      unfold subColRightOpen
      rw [show sz - 1 - 1 = sz - 2 by omega, show off + (sz - 2) + 1 = off + sz - 1 by omega]
      by_cases hm : MergedAt C r (off + sz - 1)
      · rw [ite_eq_left hm, decide_eq_true hm]; simp
      · rw [ite_eq_right hm, decide_eq_false hm]; simp
    · rw [ite_eq_right h2, ite_eq_left (show sz - 1 = 0 by omega), decide_eq_false h2]; rfl
  have hr_isSome : F.rCur.isSome =
      ((subEffRawState ctx pinL (sz - 1)).prev.hasL && !(subEffRawState ctx pinL (sz - 1)).merged) := by
    rw [hmerged_eq, H.hr, ← hhasL_eq, ← sub_leftSlot_isSome ctx pinL pinR (i := sz - 1) (by omega)]
    by_cases h2 : 2 ≤ sz
    · rw [ite_eq_left h2, ite_eq_right (show sz - 1 ≠ 0 by omega)]
      unfold subColLeftOpen
      rw [show sz - 1 - 1 + 1 = sz - 1 by omega, show off + (sz - 1 - 1) + 1 = off + sz - 1 by omega]
      by_cases hm : MergedAt C r (off + sz - 1)
      · rw [ite_eq_left hm, decide_eq_true hm]; simp
      · rw [ite_eq_right hm, decide_eq_false hm]; simp
    · have h0 : sz - 1 = 0 := by omega
      rw [ite_eq_right h2, ite_eq_left h0, h0]; simp
  have hpend_done : subEntryPending ctx pinL pinR ⊆
      F.charged ∪ runDeferred F ∪ insOpt (subRightSlot ctx pinL pinR (sz - 1)) ∅ := fun u hu =>
    W.hpending_cov u hu (by rw [sub_pendingFrom_end_empty ctx pinL pinR hsz]; exact Finset.notMem_empty _)
  refine ⟨hrNext_none, ht_isSome, hs_isSome, hr_isSome,
    sub_rightSlot_isSome ctx pinL pinR (by omega), hpend_done, ?_, ht_prov⟩
  intro hF; subst hF; rw [hprev_eq]

/-- Shared right-flank specification at `k = sz - 1` (used by both `build_extractStep` and `extract_open6`). -/
private lemma subRunWin_sM_spec (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) (hsz : 1 ≤ sz)
    {pinL pinR : Bool} {E : ℕ} {anchor base : Finset Plane} {F : RunFrontier M}
    (hEsep : SubEntrySep C r E ctx pinL pinR anchor)
    (H : SubRunReady C r ctx pinL pinR anchor base (sz - 1) F)
    (hpinR_ang : pinR = true → (ctx.U ⟨sz - 1, by omega⟩).card = 1 →
      ∀ w ∈ ctx.U ⟨sz - 1, by omega⟩, ∃ a : ℝ, 0 < a ∧ a < 2 * Real.pi / 3 ∧
        w = ivQ C r (off + (sz - 1) + 1) + uVec (walkAngle C (deg3Idx C r) (off + (sz - 1) + 1) + a))
    {u : Plane} (hu : subRightSlot ctx pinL pinR (sz - 1) = some u) :
    u ∈ M.X ∧ u ∉ F.proc ∧
    (∀ x ∈ F.proc, dist x u = 1 →
      x = F.qPrev ∨ F.tPrev = some x ∨ (x ∈ anchor ∧ u ∈ subEntryPending ctx pinL pinR)) := by
  have hD : off + sz + 2 ≤ intLen C r := ctx.hM
  have hUu := sub_rightSlot_mem ctx pinL pinR (by omega) hu
  have huP := sub_rightSlot_mem_entryPending ctx hsmall pinL pinR (by omega) hu
  have hu_not_proc : u ∉ F.proc := fun hx => by
    rcases H.hproc u hx with hxA | ⟨i, hi, he | he⟩ | ⟨i, hi, hm, he⟩
    · exact hEsep.hpend_fresh u huP hxA
    · exact (sub_upper_not_adj_any_p ctx hsmall (k := off + i + 1) (by omega) hUu).2 he.symm
    · exact sub_upper_ne_q ctx hsmall (by omega) hUu he.symm
    · by_cases heq : i + 1 = sz - 1
      · have hL := sub_leftSlot_merge ctx hsmall pinL pinR (i := i) (by omega) hm
        rw [heq] at hL
        exact sub_leftSlot_ne_rightSlot ctx hsmall pinL pinR (i := sz - 1) (by omega) hL hu he.symm
      · exact (sub_rightSlot_far_merged ctx hsmall pinL pinR (i := i) (k := sz - 1) (by omega) (by omega) hm
          (fun _ => hpinR_ang) hu).2 he.symm
  refine ⟨sub_upper_mem_X ctx hUu, hu_not_proc, fun x hx hd => ?_⟩
  rcases H.hproc x hx with hxA | ⟨i, hi, rfl | rfl⟩ | ⟨i, hi, hm, rfl⟩
  · exact Or.inr (Or.inr ⟨hxA, huP⟩)
  · exact False.elim ((sub_upper_not_adj_any_p ctx hsmall (k := off + i + 1) (by omega) hUu).1 hd)
  · by_cases he : i = sz - 1
    · subst he; exact Or.inl H.hq.symm
    · by_cases he1 : i + 1 = sz - 1
      · exact False.elim (sub_rightSlot_not_prev ctx hsmall pinL pinR (i := sz - 1) (by omega)
          (fun _ => by omega) hu (by simpa only [show off + (sz - 1) = off + i + 1 by omega] using hd))
      · have hfar := sub_upper_far_q_left ctx hsmall (i := ⟨sz - 1, by omega⟩) (k := off + i + 1)
          (by dsimp only; omega) hUu
        exact False.elim (hfar.2.1 hd)
  · by_cases he1 : i + 1 = sz - 1
    · refine Or.inr (Or.inl ?_)
      rw [H.ht, ite_eq_right (show sz - 1 ≠ 0 by omega)]
      unfold subColMerged; rw [show sz - 1 - 1 = i by omega, ite_eq_left hm]
    · exact False.elim ((sub_rightSlot_far_merged ctx hsmall pinL pinR (i := i) (k := sz - 1) (by omega) (by omega) hm
        (fun _ => hpinR_ang) hu).1 hd)

/-- Active-vertex neighborhood coverage at the terminal column `k = sz - 1` of a `SubStripCtx` run. -/
private lemma subRunWin_active_nbs (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) (hsz : 1 ≤ sz)
    {pinL pinR : Bool} {E : ℕ} {Wx U anchor base : Finset Plane} {F : RunFrontier M}
    (hEsep : SubEntrySep C r E ctx pinL pinR anchor)
    (hWx : SubRunWxSep C r ctx E Wx)
    (hU_hq : ∀ u ∈ U, ∀ j, off + 1 ≤ j → j < E → ivQ C r j ≠ u)
    (hU_ht : ∀ u ∈ U, ∀ k, k + 1 < sz → MergedAt C r (off + k + 1) →
      mergedApex C r (off + k + 1) ≠ u ∧ dist (mergedApex C r (off + k + 1)) u ≠ 1)
    (H : SubRunReady C r ctx pinL pinR anchor base (sz - 1) F)
    (W : SubRunWinInv C r ctx pinL pinR E (sz - 1) Wx U anchor F)
    (ht_prov : ∀ t0, F.tPrev = some t0 → 2 ≤ sz ∧ MergedAt C r (off + sz - 1) ∧ t0 = mergedApex C r (off + sz - 1)) :
    let sM := subRightSlot ctx pinL pinR (sz - 1)
    let tgt := F.charged ∪ runDeferred F ∪ insOpt sM ∅
    (unitNbs M.X F.pPrev ⊆ insert (ivP C r (off + sz + 1)) (insert F.qPrev tgt)) ∧
    (U = ∅ → unitNbs M.X F.qPrev ⊆ insert (ivP C r (off + sz + 1)) (insert (ivQ C r (off + sz + 1)) tgt)) ∧
    (∀ t0, F.tPrev = some t0 → unitNbs M.X t0 ⊆ tgt) := by
  classical
  have hD : off + sz + 2 ≤ intLen C r := ctx.hM
  have hE_lo := W.hE_lo
  have hE_le := W.hE_le
  have hkm : off + (sz - 1) + 1 = off + sz := by omega
  have hpend_done : subEntryPending ctx pinL pinR ⊆
      F.charged ∪ runDeferred F ∪ insOpt (subRightSlot ctx pinL pinR (sz - 1)) ∅ := fun u hu =>
    W.hpending_cov u hu (by rw [sub_pendingFrom_end_empty ctx pinL pinR hsz]; exact Finset.notMem_empty _)
  have hcd_sub : F.charged ∪ runDeferred F ⊆ F.charged ∪ runDeferred F ∪ insOpt (subRightSlot ctx pinL pinR (sz - 1)) ∅ :=
    Finset.subset_union_left
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    rw [H.hp, hkm] at hv
    by_cases h2 : 2 ≤ sz
    · have hnb : unitNbs M.X (ivP C r (off + sz)) =
          {ivP C r (off + sz - 1), ivP C r (off + sz + 1), ivQ C r (off + sz - 1), ivQ C r (off + sz)} := by
        have hprev : C.poly.prev (intVert C r (off + sz)) = intVert C r (off + sz - 1) := by
          rw [show off + sz = (off + sz - 1) + 1 by omega]; exact prev_intVert_succ C r _
        have hd4 : (unitNbs M.X (ivP C r (off + sz))).card = 4 := by
          simpa only [show off + (sz - 1) + 1 = off + sz by omega] using (ctx.hclean (sz - 1) (by omega) (by omega)).1
        have htL : isTriEdge M.X C (intVert C r (off + sz - 1)) := by
          simpa only [show off + (sz - 2) + 1 = off + sz - 1 by omega] using ctx.htri (sz - 2) (by omega)
        have htR : isTriEdge M.X C (intVert C r (off + sz)) := by
          simpa only [show off + (sz - 1) + 1 = off + sz by omega] using ctx.htri (sz - 1) (by omega)
        have hh := (OuterChordBridge.deg4_tri_tri_unitNbs C (intVert C r (off + sz)) hd4
          (by rw [hprev]; exact htL) htR).2.2.2.2.2.2.2
        rw [hprev, next_intVert] at hh
        have hqeq : qInt (C.poly.v (intVert C r (off + sz - 1))) (C.poly.v (intVert C r (off + sz))) =
            ivQ C r (off + sz - 1) := by
          show qInt (C.poly.v (intVert C r (off + sz - 1))) (C.poly.v (intVert C r (off + sz))) =
            qInt (C.poly.v (intVert C r (off + sz - 1))) (C.poly.v (intVert C r (off + sz - 1 + 1)))
          rw [show off + sz - 1 + 1 = off + sz by omega]
        rw [hqeq] at hh; exact hh
      rw [hnb] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hcd_sub (Finset.mem_union_left _ ?_)))
        have hchp := W.hcov.hpPrev2_ch
        rw [hkm, show off + sz = (off + sz - 1) + 1 by omega, prev_intVert_succ] at hchp
        exact hchp
      · exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
        by_cases hqp : ivQ C r (off + sz - 1) ∈ F.proc
        · by_cases hna : runIsActive F (ivQ C r (off + sz - 1))
          · rcases hna with he | he | ht0
            · exact hcd_sub (Finset.mem_union_right _ ((mem_deferred (F := F)).mpr (Or.inl he)))
            · exact hcd_sub (Finset.mem_union_right _ ((mem_deferred (F := F)).mpr (Or.inr (Or.inl he))))
            · exact hcd_sub (Finset.mem_union_right _ ((mem_deferred (F := F)).mpr (Or.inr (Or.inr (Or.inl ht0)))))
          · have hnotA : ivQ C r (off + sz - 1) ∉ anchor := by
              by_cases hsz2 : sz = 2
              · subst hsz2; exact W.hq0_anchor.1
              · intro ha; exact (hEsep.hq (off + sz - 1) (by omega) (by omega)
                  (by simpa only [show off + (sz - 2) + 1 = off + sz - 1 by omega] using ctx.htri (sz - 2) (by omega)) _ ha).1 rfl
            exact hcd_sub (Finset.mem_union_left _ (W.hclosed_ch _ hqp hna hnotA))
        · have hnotW : ivQ C r (off + sz - 1) ∉
              Wx ∪ runFutureSet C r E (off + (sz - 1) + 1) ∪ U ∪ subEntryPending ctx pinL pinR := by
            simp only [Finset.mem_union, not_or]
            refine ⟨⟨⟨fun hW => (hWx.hq _ hW (off + sz - 1) (by omega) (by omega)
                (by simpa only [show off + (sz - 2) + 1 = off + sz - 1 by omega] using ctx.htri (sz - 2) (by omega))).2 rfl, fun hF => ?_⟩,
              fun hUu => hU_hq _ hUu (off + sz - 1) (by omega) (by omega) rfl⟩,
              fun hP => by
                obtain ⟨i, _, hUi⟩ := sub_entryPending_upper ctx pinL pinR hP
                exact sub_upper_ne_q ctx hsmall (by omega) hUi rfl⟩
            rcases ((mem_runFutureSet_iff C r E (off + (sz - 1) + 1)).mp hF).2 with ⟨j, hj1, hj2, he⟩ | ⟨j, hj1, hj2, he⟩
            · exact (interval_p_q_dist_gt_one_left C r ctx.hT (j₁ := off + sz - 1) (j₂ := j) (by omega) (by omega)).2.2 he
            · exact (interval_q_q_dist_gt_one C r ctx.hT (j₁ := off + sz - 1) (j₂ := j) (by omega) (by omega)).2.2 he
          have htL : isTriEdge M.X C (intVert C r (off + sz - 1)) := by
            simpa only [show off + (sz - 2) + 1 = off + sz - 1 by omega] using ctx.htri (sz - 2) (by omega)
          exact hcd_sub (W.hcompl _ (ivQ_mem_X C r htL) hnotW hqp)
      · exact Finset.mem_insert_of_mem (H.hq ▸ hkm ▸ Finset.mem_insert_self _ _)
    · have hsz1 : sz = 1 := by omega
      have hp0 := W.hp0_nbs.resolve_right (by omega)
      have hv' := hp0 (by simpa only [hsz1] using hv)
      rcases Finset.mem_insert.mp hv' with rfl | hv1
      · simpa only [hsz1] using Finset.mem_insert_self (ivP C r (off + 2)) _
      · rcases Finset.mem_insert.mp hv1 with rfl | hc
        · exact Finset.mem_insert_of_mem (by
            have hq1 : F.qPrev = ivQ C r (off + 1) := by rw [H.hq, hkm, hsz1]
            rw [hq1]; exact Finset.mem_insert_self _ _)
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hcd_sub (Finset.mem_union_left _ hc)))
  · intro hU0 v hv
    have hvX := (Finset.mem_filter.mp hv).1
    have hdv := (Finset.mem_filter.mp hv).2
    rw [H.hq, hkm] at hdv
    by_cases hvP : v ∈ F.proc
    · by_cases hna : runIsActive F v
      · rcases hna with he | he | ht0
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hcd_sub (Finset.mem_union_right _ ((mem_deferred (F := F)).mpr (Or.inl he)))))
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hcd_sub (Finset.mem_union_right _ ((mem_deferred (F := F)).mpr (Or.inr (Or.inl he))))))
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hcd_sub (Finset.mem_union_right _ ((mem_deferred (F := F)).mpr (Or.inr (Or.inr (Or.inl ht0)))))))
      · by_cases hvA : v ∈ anchor
        · by_cases hsz1 : sz = 1
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hcd_sub (Finset.mem_union_left _
              (W.hq0_anchor.2 v hvA (by rw [dist_comm]; simpa only [hsz1] using hdv)))))
          · exact False.elim ((hEsep.hq (off + sz) (by omega) (by omega)
              (by simpa only [hkm] using ctx.htri (sz - 1) (by omega)) v hvA).2 (by rw [dist_comm]; exact hdv))
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hcd_sub (Finset.mem_union_left _ (W.hclosed_ch v hvP hna hvA))))
    · by_cases hvE : v ∈ subEntryPending ctx pinL pinR
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hpend_done hvE))
      · by_cases hvWx : v ∈ Wx
        · exact False.elim ((hWx.hq v hvWx (off + sz) (by omega) (by omega)
            (by simpa only [hkm] using ctx.htri (sz - 1) (by omega))).1 hdv)
        · by_cases hvFut : v ∈ runFutureSet C r E (off + (sz - 1) + 1)
          · rcases ((mem_runFutureSet_iff C r E (off + (sz - 1) + 1)).mp hvFut).2 with ⟨j, hj1, hj2, rfl⟩ | ⟨j, hj1, hj2, rfl⟩
            · by_cases hj : j = off + sz + 1
              · subst hj; exact Finset.mem_insert_self _ _
              · exact False.elim ((interval_p_q_dist_gt_one_left C r ctx.hT (j₁ := off + sz) (j₂ := j) (by omega) (by omega)).2.1 hdv)
            · by_cases hj : j = off + sz + 1
              · subst hj; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
              · exact False.elim ((interval_q_q_dist_gt_one C r ctx.hT (j₁ := off + sz) (j₂ := j) (by omega) (by omega)).2.1 hdv)
          · have hnotW : v ∉ Wx ∪ runFutureSet C r E (off + (sz - 1) + 1) ∪ U ∪ subEntryPending ctx pinL pinR := by
              simp [hU0, hvWx, hvFut, hvE]
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hcd_sub (W.hcompl v hvX hnotW hvP)))
  · intro t0 ht0 v hv
    obtain ⟨h2, hmt, rfl⟩ := ht_prov t0 ht0
    have hvX := (Finset.mem_filter.mp hv).1
    have hdv := (Finset.mem_filter.mp hv).2
    by_cases hvP : v ∈ F.proc
    · by_cases hna : runIsActive F v
      · rcases hna with he | he | ht'
        · exact hcd_sub (Finset.mem_union_right _ ((mem_deferred (F := F)).mpr (Or.inl he)))
        · exact hcd_sub (Finset.mem_union_right _ ((mem_deferred (F := F)).mpr (Or.inr (Or.inl he))))
        · exact hcd_sub (Finset.mem_union_right _ ((mem_deferred (F := F)).mpr (Or.inr (Or.inr (Or.inl ht')))))
      · by_cases hvA : v ∈ anchor
        · exact False.elim (hEsep.ht (sz - 2) (by omega) (by simpa only [show off + (sz - 2) + 1 = off + sz - 1 by omega] using hmt)
            v hvA (by rw [dist_comm, show off + (sz - 2) + 1 = off + sz - 1 by omega]; exact hdv))
        · exact hcd_sub (Finset.mem_union_left _ (W.hclosed_ch v hvP hna hvA))
    · by_cases hvE : v ∈ subEntryPending ctx pinL pinR
      · exact hpend_done hvE
      · by_cases hvWx : v ∈ Wx
        · exact False.elim ((hWx.ht v hvWx (sz - 2) (by omega)
            (by simpa only [show off + (sz - 2) + 1 = off + sz - 1 by omega] using hmt)).1
            (by simpa only [show off + (sz - 2) + 1 = off + sz - 1 by omega] using hdv))
        · by_cases hvU : v ∈ U
          · exact False.elim ((hU_ht v hvU (sz - 2) (by omega)
              (by simpa only [show off + (sz - 2) + 1 = off + sz - 1 by omega] using hmt)).2
              (by simpa only [show off + (sz - 2) + 1 = off + sz - 1 by omega] using hdv))
          · by_cases hvFut : v ∈ runFutureSet C r E (off + (sz - 1) + 1)
            · exfalso
              rcases ((mem_runFutureSet_iff C r E (off + (sz - 1) + 1)).mp hvFut).2 with ⟨j, hj1, hj2, rfl⟩ | ⟨j, hj1, hj2, rfl⟩
              · exact (sub_merged_far_p ctx hsmall (k := sz - 2) (j := j) (by omega) (by omega)
                  (by simpa only [show off + (sz - 2) + 1 = off + sz - 1 by omega] using hmt)).1
                  (by simpa only [show off + (sz - 2) + 1 = off + sz - 1 by omega] using hdv)
              · exact (sub_merged_far_q ctx (k := sz - 2) (j := j) (by omega) (by omega)
                  (by simpa only [show off + (sz - 2) + 1 = off + sz - 1 by omega] using hmt)
                  (by omega) (by omega)).1
                  (by simpa only [show off + (sz - 2) + 1 = off + sz - 1 by omega] using hdv)
            · have hnotW : v ∉ Wx ∪ runFutureSet C r E (off + (sz - 1) + 1) ∪ U ∪ subEntryPending ctx pinL pinR := by
                simp [hvWx, hvFut, hvU, hvE]
              exact hcd_sub (W.hcompl v hvX hnotW hvP)

private lemma subRunWin_extract_pB_props (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) (hsz : 1 ≤ sz) (pinL : Bool)
    {E : ℕ} (hE_eq : E = off + sz + 2) (hE_le : E ≤ intLen C r)
    {Wx anchor base : Finset Plane} {F : RunFrontier M}
    (hEsep : SubEntrySep C r E ctx pinL false anchor)
    (H : SubRunReady C r ctx pinL false anchor base (sz - 1) F)
    (W : SubRunWinInv C r ctx pinL false E (sz - 1) Wx ∅ anchor F)
    (hdegB : (unitNbs M.X (ivP C r (off + sz + 1))).card = 4)
    (htriB : isTriEdge M.X C (intVert C r (off + sz + 1))) (leave_s : Bool)
    (ht_prov : ∀ t0, F.tPrev = some t0 → 2 ≤ sz ∧ MergedAt C r (off + sz - 1) ∧ t0 = mergedApex C r (off + sz - 1)) :
    let sM := subRightSlot ctx pinL false (sz - 1)
    ivP C r (off + sz + 1) ∉ F.proc ∧
    ivP C r (off + sz + 1) ∉ extractPbCharged F sM leave_s ∧
    (∀ x ∈ F.proc, dist x (ivP C r (off + sz + 1)) = 1 → x = F.pPrev ∨ x = F.qPrev) ∧
    unitNbs M.X (ivP C r (off + sz + 1)) ∩ (F.charged \ (if leave_s then insOpt sM ∅ else ∅)) = ∅ ∧
    ((∀ s, F.sPrev = some s → dist (ivP C r (off + sz + 1)) s ≠ 1) ∧
     (∀ u, F.rCur = some u → dist (ivP C r (off + sz + 1)) u ≠ 1) ∧
     (∀ t, F.tPrev = some t → dist (ivP C r (off + sz + 1)) t ≠ 1) ∧
     (∀ sm, sM = some sm → dist (ivP C r (off + sz + 1)) sm ≠ 1)) := by
  classical
  have hD : off + sz + 2 ≤ intLen C r := ctx.hM
  have hkm : off + (sz - 1) + 1 = off + sz := by omega
  obtain ⟨hsPrev_mem, hrCur_mem⟩ := subRunWin_prev_mem ctx hsz H
  have hnbB : unitNbs M.X (ivP C r (off + sz + 1)) =
      {ivP C r (off + sz), ivP C r (off + sz + 2), ivQ C r (off + sz), ivQ C r (off + sz + 1)} := by
    have hpv := prev_intVert_succ C r (off + sz)
    have htL : isTriEdge M.X C (intVert C r (off + sz)) := by
      simpa only [hkm] using ctx.htri (sz - 1) (by omega)
    have hh := (OuterChordBridge.deg4_tri_tri_unitNbs C (intVert C r (off + sz + 1)) hdegB
      (by rw [hpv]; exact htL) htriB).2.2.2.2.2.2.2
    rw [hpv, next_intVert] at hh; exact hh
  let sM := subRightSlot ctx pinL false (sz - 1)
  have hpB_not_proc : ivP C r (off + sz + 1) ∉ F.proc := fun hx => by
    rcases H.hproc _ hx with hxA | ⟨i, hi, he | he⟩ | ⟨i, hi, hm, he⟩
    · exact (hEsep.hp (off + sz + 1) (by omega) (by omega) _ hxA).1 rfl
    · by_cases his : i = sz - 1
      · subst his; rw [hkm] at he
        have hd := C.edge_dist_one (intVert C r (off + sz)); rw [intVert_next] at hd
        change dist (ivP C r (off + sz)) (ivP C r (off + sz + 1)) = 1 at hd
        rw [he, dist_self] at hd; exact zero_ne_one hd
      · exact (interval_p_p_dist_gt_one C r (j₁ := off + i + 1) (j₂ := off + sz + 1) (by omega) (by omega)).2.2 he.symm
    · by_cases his : i = sz - 1
      · subst his; rw [hkm] at he
        have hd := (ivQ_dists C r (off + sz)).2; rw [he, dist_self] at hd; exact zero_ne_one hd
      · exact (interval_p_q_dist_gt_one_left C r ctx.hT (j₁ := off + i + 1) (j₂ := off + sz + 1) (by omega) (by omega)).2.2 he.symm
    · exact (sub_merged_far_p ctx hsmall (k := i) (j := off + sz + 1) (by omega) (by omega) hm).2 he.symm
  have hpB_not_ch : ivP C r (off + sz + 1) ∉ extractPbCharged F sM leave_s := by
    intro hc; unfold extractPbCharged at hc; simp only [Finset.mem_insert, mem_insOpt_se] at hc
    rcases hc with he | he | ht0 | hs0 | hr0 | hrest
    · rw [H.hp, hkm] at he
      have hd := C.edge_dist_one (intVert C r (off + sz)); rw [intVert_next] at hd
      change dist (ivP C r (off + sz)) (ivP C r (off + sz + 1)) = 1 at hd
      rw [← he, dist_self] at hd; exact zero_ne_one hd
    · rw [H.hq, hkm] at he
      have hd := (ivQ_dists C r (off + sz)).2; rw [← he, dist_self] at hd; exact zero_ne_one hd
    · obtain ⟨h2, hm, he⟩ := ht_prov _ ht0
      have heq : off + sz - 1 = off + (sz - 2) + 1 := by omega
      have hm' : MergedAt C r (off + (sz - 2) + 1) := by rwa [← heq]
      rw [heq] at he
      exact (sub_merged_far_p ctx hsmall (k := sz - 2) (j := off + sz + 1) (by omega) (by omega) hm').2 he.symm
    · exact (sub_upper_not_adj_any_p ctx hsmall (k := off + sz + 1) (by omega) (hsPrev_mem _ hs0).2).2 rfl
    · exact (sub_upper_not_adj_any_p ctx hsmall (k := off + sz + 1) (by omega) (hrCur_mem _ hr0)).2 rfl
    · have hfc : ivP C r (off + sz + 1) ∉ F.charged :=
        W.hfut_ch _ (ivP_mem_runFutureSet C r (E := E) (m := off + (sz - 1) + 1) (j := off + sz + 1) (by omega) (by omega))
      cases hL : leave_s with
      | false =>
        simp only [hL, Bool.not_false, ite_true, mem_insOpt_se] at hrest
        rcases hrest with hsm | hcF
        · exact (sub_upper_not_adj_any_p ctx hsmall (k := off + sz + 1) (by omega)
            (sub_rightSlot_mem ctx pinL false (by omega) hsm)).2 rfl
        · exact hfc hcF
      | true =>
        simp only [hL, Bool.not_true, Bool.false_eq_true, ite_false] at hrest
        exact hfc hrest
  have hpB_only : ∀ x ∈ F.proc, dist x (ivP C r (off + sz + 1)) = 1 → x = F.pPrev ∨ x = F.qPrev := fun x hx hd => by
    rcases H.hproc x hx with hxA | ⟨i, hi, rfl | rfl⟩ | ⟨i, hi, hm, rfl⟩
    · exact False.elim ((hEsep.hp (off + sz + 1) (by omega) (by omega) x hxA).2 hd)
    · by_cases he : i = sz - 1
      · subst he; exact Or.inl H.hp.symm
      · exact False.elim ((interval_p_p_dist_gt_one C r (j₁ := off + i + 1) (j₂ := off + sz + 1) (by omega) (by omega)).2.1 hd)
    · by_cases he : i = sz - 1
      · subst he; exact Or.inr H.hq.symm
      · exact False.elim ((interval_p_q_dist_gt_one_left C r ctx.hT (j₁ := off + i + 1) (j₂ := off + sz + 1) (by omega) (by omega)).2.1 hd)
    · exact False.elim ((sub_merged_far_p ctx hsmall (k := i) (j := off + sz + 1) (by omega) (by omega) hm).1 hd)
  have hpB_ext : unitNbs M.X (ivP C r (off + sz + 1)) ∩ (F.charged \ (if leave_s then insOpt sM ∅ else ∅)) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
    obtain ⟨hnb, hsd⟩ := Finset.mem_inter.mp hv
    have hvCh := (Finset.mem_sdiff.mp hsd).1
    rw [hnbB] at hnb; simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
    rcases hnb with rfl | rfl | rfl | rfl
    · exact F.hp_not_ch (by rw [H.hp, hkm]; exact hvCh)
    · exact W.hfut_ch _ (ivP_mem_runFutureSet C r (E := E) (m := off + (sz - 1) + 1) (j := off + sz + 2) (by omega) (by omega)) hvCh
    · exact F.hq_not_ch (by rw [H.hq, hkm]; exact hvCh)
    · exact W.hfut_ch _ (ivQ_mem_runFutureSet C r (E := E) (m := off + (sz - 1) + 1) (j := off + sz + 1) (by omega) (by omega) htriB) hvCh
  refine ⟨hpB_not_proc, hpB_not_ch, hpB_only, hpB_ext,
    fun s0 hs0 => (sub_upper_not_adj_any_p ctx hsmall (k := off + sz + 1) (by omega) (hsPrev_mem s0 hs0).2).1,
    fun u0 hu0 => (sub_upper_not_adj_any_p ctx hsmall (k := off + sz + 1) (by omega) (hrCur_mem u0 hu0)).1,
    fun t0 ht0 => by
      obtain ⟨h2, hm, rfl⟩ := ht_prov t0 ht0
      have heq : off + sz - 1 = off + (sz - 2) + 1 := by omega
      have hm' : MergedAt C r (off + (sz - 2) + 1) := by rwa [← heq]
      rw [dist_comm, heq]
      exact (sub_merged_far_p ctx hsmall (k := sz - 2) (j := off + sz + 1) (by omega) (by omega) hm').1,
    fun sm hsm => (sub_upper_not_adj_any_p ctx hsmall (k := off + sz + 1) (by omega)
      (sub_rightSlot_mem ctx pinL false (by omega) hsm)).1⟩

/-- Shared `PrepayExtractPbStep` builder at `k = sz - 1` (`pinR = false`, `U = ∅`, `E = off + sz + 2`),
serving `std`, `m1In`, and `endDefect` extractions uniformly. -/
private lemma subRunWin_build_extractStep (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) (hsz : 1 ≤ sz) (pinL : Bool)
    {E : ℕ} (hE_eq : E = off + sz + 2) (hE_le : E ≤ intLen C r)
    {Wx anchor base : Finset Plane} {F : RunFrontier M}
    (hEsep : SubEntrySep C r E ctx pinL false anchor)
    (H : SubRunReady C r ctx pinL false anchor base (sz - 1) F)
    (W : SubRunWinInv C r ctx pinL false E (sz - 1) Wx ∅ anchor F)
    (hdegB : (unitNbs M.X (ivP C r (off + sz + 1))).card = 4)
    (htriB : isTriEdge M.X C (intVert C r (off + sz + 1)))
    (st_M_is_3 leave_s : Bool)
    (hst3 : st_M_is_3 = true → 2 ≤ sz → MergedAt C r (off + sz - 1) →
      ∀ sm, subRightSlot ctx pinL false (sz - 1) = some sm → dist (mergedApex C r (off + sz - 1)) sm ≠ 1) :
    let s := subEffRawState ctx pinL (sz - 1)
    Nonempty { S : PrepayExtractPbStep F anchor (subEntryPending ctx pinL false)
        (decide (2 ≤ sz)) s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged st_M_is_3 leave_s //
      S.pB = ivP C r (off + sz + 1) ∧ S.qB = ivQ C r (off + sz + 1) ∧
      S.sM = subRightSlot ctx pinL false (sz - 1) } := by
  classical
  have hD : off + sz + 2 ≤ intLen C r := ctx.hM
  have hkm : off + (sz - 1) + 1 = off + sz := by omega
  obtain ⟨_, ht_eq, hs_eq, hr_eq, hsM_eq', _, hhasR_eq, ht_prov⟩ :=
    subRunWin_end_flags ctx hsmall hsz (pinL := pinL) (pinR := false) (by simp) H W
  obtain ⟨hsPrev_mem, hrCur_mem⟩ := subRunWin_prev_mem ctx hsz H
  obtain ⟨hpB_not_proc, hpB_not_ch, hpB_only, hpB_ext, hpB_nc⟩ :=
    subRunWin_extract_pB_props ctx hsmall hsz pinL hE_eq hE_le hEsep H W hdegB htriB leave_s ht_prov
  let sM := subRightSlot ctx pinL false (sz - 1)
  have hqB_not_proc : ivQ C r (off + sz + 1) ∉ insert (ivP C r (off + sz + 1)) F.proc := fun hx => by
    rcases Finset.mem_insert.mp hx with he | hxF
    · have hd := (ivQ_dists C r (off + sz + 1)).1; rw [he, dist_self] at hd; exact zero_ne_one hd
    · rcases H.hproc _ hxF with hxA | ⟨i, hi, he | he⟩ | ⟨i, hi, hm, he⟩
      · exact (hEsep.hq (off + sz + 1) (by omega) (by omega) htriB _ hxA).1 rfl
      · exact (interval_p_q_dist_gt_one_right C r ctx.hT (j₁ := off + i + 1) (j₂ := off + sz + 1) (by omega) (by omega)).2.2 he.symm
      · by_cases his : i = sz - 1
        · subst his; rw [hkm] at he
          exact (ivQ_succ_dist_ge_one C r ctx.hT (j := off + sz) (by omega)).2 he.symm
        · exact (interval_q_q_dist_gt_one C r ctx.hT (j₁ := off + i + 1) (j₂ := off + sz + 1) (by omega) (by omega)).2.2 he.symm
      · exact (sub_merged_far_q ctx (k := i) (j := off + sz + 1) (by omega) (by omega) hm (by omega) (by omega)).2 he.symm
  have hqB_not_ch : ivQ C r (off + sz + 1) ∉ extractPbCharged F sM leave_s := by
    intro hc; unfold extractPbCharged at hc; simp only [Finset.mem_insert, mem_insOpt_se] at hc
    rcases hc with he | he | ht0 | hs0 | hr0 | hrest
    · rw [H.hp, hkm] at he
      exact (interval_p_q_dist_gt_one_right C r ctx.hT (j₁ := off + sz) (j₂ := off + sz + 1) le_rfl (by omega)).2.2 he.symm
    · rw [H.hq, hkm] at he
      exact (ivQ_succ_dist_ge_one C r ctx.hT (j := off + sz) (by omega)).2 he.symm
    · obtain ⟨h2, hm, he⟩ := ht_prov _ ht0
      exact (sub_merged_far_q ctx (k := sz - 2) (j := off + sz + 1) (by omega) (by omega)
        (by simpa only [show off + (sz - 2) + 1 = off + sz - 1 by omega] using hm) (by omega) (by omega)).2
        (by simpa only [show off + (sz - 2) + 1 = off + sz - 1 by omega] using he.symm)
    · exact sub_upper_ne_q ctx hsmall (by omega) (hsPrev_mem _ hs0).2 rfl
    · exact sub_upper_ne_q ctx hsmall (by omega) (hrCur_mem _ hr0) rfl
    · have hfc : ivQ C r (off + sz + 1) ∉ F.charged :=
        W.hfut_ch _ (ivQ_mem_runFutureSet C r (E := E) (m := off + (sz - 1) + 1) (j := off + sz + 1) (by omega) (by omega) htriB)
      cases hL : leave_s with
      | false =>
        simp only [hL, Bool.not_false, ite_true, mem_insOpt_se] at hrest
        rcases hrest with hsm | hcF
        · exact sub_upper_ne_q ctx hsmall (by omega) (sub_rightSlot_mem ctx pinL false (by omega) hsm) rfl
        · exact hfc hcF
      | true =>
        simp only [hL, Bool.not_true, Bool.false_eq_true, ite_false] at hrest
        exact hfc hrest
  have hqB_only : ∀ x ∈ insert (ivP C r (off + sz + 1)) F.proc, dist x (ivQ C r (off + sz + 1)) = 1 →
      x = F.qPrev ∨ x = ivP C r (off + sz + 1) := fun x hx hd => by
    rcases Finset.mem_insert.mp hx with rfl | hxF
    · exact Or.inr rfl
    · rcases H.hproc x hxF with hxA | ⟨i, hi, rfl | rfl⟩ | ⟨i, hi, hm, rfl⟩
      · exact False.elim ((hEsep.hq (off + sz + 1) (by omega) (by omega) htriB x hxA).2 hd)
      · exact False.elim ((interval_p_q_dist_gt_one_right C r ctx.hT (j₁ := off + i + 1) (j₂ := off + sz + 1) (by omega) (by omega)).2.1 hd)
      · by_cases he : i = sz - 1
        · subst he; exact Or.inl H.hq.symm
        · exact False.elim ((interval_q_q_dist_gt_one C r ctx.hT (j₁ := off + i + 1) (j₂ := off + sz + 1) (by omega) (by omega)).2.1 hd)
      · exact False.elim ((sub_merged_far_q ctx (k := i) (j := off + sz + 1) (by omega) (by omega) hm (by omega) (by omega)).1 hd)
  have hsM_sp : ∀ sm, sM = some sm →
      sm ∈ M.X ∧ sm ∉ insert (ivP C r (off + sz + 1)) F.proc ∧ sm ≠ ivQ C r (off + sz + 1) ∧
      (∀ x ∈ F.proc, dist x sm = 1 →
        x = F.qPrev ∨ (st_M_is_3 = false ∧ F.tPrev = some x) ∨ sm ∈ F.charged ∨
        (x ∈ anchor ∧ sm ∈ subEntryPending ctx pinL false)) := by
    intro sm hsm
    have hUsm := sub_rightSlot_mem ctx pinL false (by omega) hsm
    obtain ⟨hsmX, hsm_np, hsm_adj⟩ := subRunWin_sM_spec ctx hsmall hsz hEsep H (fun h => by cases h) hsm
    refine ⟨hsmX, fun hx => ?_, (sub_upper_ne_q ctx hsmall (by omega) hUsm).symm, fun x hx hd => ?_⟩
    · rcases Finset.mem_insert.mp hx with he | hxF
      · exact (sub_upper_not_adj_any_p ctx hsmall (k := off + sz + 1) (by omega) hUsm).2 he.symm
      · exact hsm_np hxF
    · rcases hsm_adj x hx hd with hq | ht0 | hA
      · exact Or.inl hq
      · cases h3 : st_M_is_3 with
        | false => exact Or.inr (Or.inl ⟨rfl, ht0⟩)
        | true =>
          obtain ⟨h2, hm, rfl⟩ := ht_prov x ht0
          exact False.elim (hst3 h3 h2 hm sm hsm hd)
      · exact Or.inr (Or.inr (Or.inr hA))
  exact ⟨⟨{
    pB := ivP C r (off + sz + 1), qB := ivQ C r (off + sz + 1), sM := sM
    hpB_X := C.mem_X _, hqB_X := ivQ_mem_X C r htriB
    hs_eq := hs_eq, hr_eq := hr_eq, ht_eq := fun h => ht_eq.symm.trans h
    hsM_eq := hsM_eq'.trans (hhasR_eq rfl)
    hpB_fresh := ⟨hpB_not_proc, hpB_not_ch⟩
    hpB_only_pq := hpB_only
    hpB_ext := hpB_ext
    hpB_no_closed := hpB_nc
    hqB_fresh := ⟨hqB_not_proc, hqB_not_ch⟩
    hqB_only_qMpB := hqB_only
    hsM_spec := hsM_sp
  }, rfl, rfl, rfl⟩⟩

/-- **Unified `SubStripCtx` Standard Exit (`subRunWin_extract_std_winInv3`, `E = off + sz + 2 = intLen C r`):**
Extracts `SubRunReady` + `SubRunWinInv` + `AnchoredPrepay.SoundPool10Pre` at `k = sz - 1` into
`JuncCov ... true (.std F')`, `SoundJuncPool`, and `WinInv3 ... em_out (t + 1) (.std F')`. -/
theorem subRunWin_extract_std_winInv3 {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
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
    (leave_s : Bool) {em_out : ℕ} (hem2 : em_out ≠ 2)
    (hem1 : em_out ≠ 1 → leave_s = false ∨ subRightSlot ctx pinL false (sz - 1) = none)
    (hshared : em_out = 1 → t + 1 < rule.nodes.length → leave_s = true →
      ∀ sm, subRightSlot ctx pinL false (sz - 1) = some sm →
        let r1 := cycShift (numIntervals_pos C) r0 (t + 1)
        v10ColState C r1 1 = .st2 ∧ sm = v10LeftPoint C r1 1 ∧ dist (ivQ C r1 2) sm ≠ 1) :
    let s := subEffRawState ctx pinL (sz - 1)
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std F') ∧
      SoundJuncPool (.std F')
        (.std (poolExtractRunToFrontier (decide (2 ≤ sz)) s.prevPrev.hasR s.prev.hasR s.prev.hasL
          s.merged false leave_s 0 P)) ∧
      WinInv3 C nodeGeom r0 rule em_out (t + 1) (.std F') := by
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
  have hsh_pay : t + 1 < rule.nodes.length → SharedEntryPayload C (cycShift (numIntervals_pos C) r0 (t + 1)) F1 := by
    intro ht1 u hu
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
    exact hshared hem1_eq ht1 hLtrue u hsm
  exact OuterWinInv3.winInv3_finish_nonM1_std_shared hg hcf ht hnm1 htL.symm hem2
    (fun hne => by
      rw [hs1, hSsM]
      rcases hem1 hne with hf | hnone
      · simp [hf]
      · simp [hnone])
    hown1 (by rwa [← hlast]) (by rw [hq1]; rfl) hs_wit hpre_sub hpre_disj hsh_pay hP1

/-- **Unified `SubStripCtx` `m1In` Exit (`subRunWin_extract_m1In_winInv3`, `E = off + sz + 2 = intLen C r`):**
Extracts `SubRunReady` + `SubRunWinInv` + `AnchoredPrepay.SoundPool10Pre` at `k = sz - 1` into
`JuncCov ... true (.m1In Fmi')`, `SoundJuncPool`, and `WinInv3 ... 2 (t + 1) (.m1In Fmi')`. -/
theorem subRunWin_extract_m1In_winInv3 {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
    {rule : RuleSpec} (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ht1 : t + 1 < rule.nodes.length) (hm1_next : (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true)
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
    (hr0_not_qB : sz = 1 → pinL = true →
      ∀ u0, subLeftSlot ctx pinL false 0 = some u0 →
        dist (ivQ C (cycShift (numIntervals_pos C) r0 t) (off + 2)) u0 ≠ 1)
    (st_M_is_3 : Bool)
    (hst3 : st_M_is_3 = true → 2 ≤ sz →
      MergedAt C (cycShift (numIntervals_pos C) r0 t) (off + sz - 1) →
      ∀ sm, subRightSlot ctx pinL false (sz - 1) = some sm →
        dist (mergedApex C (cycShift (numIntervals_pos C) r0 t) (off + sz - 1)) sm ≠ 1)
    (hqB_ext : st_M_is_3 = false →
      let r' := cycShift (numIntervals_pos C) r0 t
      (unitNbs M.X (ivQ C r' (off + sz + 1)) \
        {ivP C r' (off + sz + 1), ivP C r' (off + sz + 2), ivQ C r' (off + sz)}).card ≤ 2 ∧
      (∀ sm, subRightSlot ctx pinL false (sz - 1) = some sm →
        dist (ivQ C r' (off + sz + 1)) sm = 1 ∨ sz = 1 ∨
        ¬ MergedAt C r' (off + sz - 1) ∨
        dist (mergedApex C r' (off + sz - 1)) sm ≠ 1)) :
    let s := subEffRawState ctx pinL (sz - 1)
    ∃ Fmi' : M1InFrontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In Fmi') ∧
      SoundJuncPool (.m1In Fmi')
        (.std (poolExtractRunToM1In (decide (2 ≤ sz)) s.prevPrev.hasR s.prev.hasR s.prev.hasL
          s.merged st_M_is_3 P)) ∧
      WinInv3 C nodeGeom r0 rule 2 (t + 1) (.m1In Fmi') := by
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
    hE_eq.symm le_rfl hEsep H W hdegB htriB st_M_is_3 false hst3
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
    have h1 : v ∈ extractPbCharged F sM false := by
      simpa only [PrepayExtractPbStep.nextFrontier, Bool.false_eq_true, ite_false, hSsM] using hc
    unfold extractPbCharged at h1
    simp only [Bool.not_false, ite_true, Finset.mem_insert, mem_insOpt_se] at h1
    rcases h1 with rfl | rfl | ht0 | hs0 | hr0 | hsm | hcF
    · exact Or.inl (H.hp.trans (by rw [hkm]))
    · exact Or.inr (Or.inl (H.hq.trans (by rw [hkm])))
    · exact Or.inr (Or.inr (Or.inl ht0))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hs0)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr0))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hsm)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hcF)))))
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
  have hp3_Wx : ivP C rt (off + sz + 3) ∈ Wx := by
    rw [mem_cleanWx_iff]
    refine ⟨by have := OuterMidCorner.blockOf_lt_length nodeGeom ht1; rw [OuterMidCorner.blockOf_succ] at this; exact this, ?_⟩
    show C.poly.v (intVert C rt (off + sz + 3)) = _
    rw [show off + sz + 3 = intLen C rt + 1 by omega]
  have hE_eq_v : C.poly.v (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) = ivP C rt (off + sz + 2) := by
    rw [← hlast]
  have htarget_of_cd : ∀ v, v ∈ F.charged ∪ runDeferred F ∪ insOpt sM ∅ →
      v ∈ insert (ivP C rt (off + sz + 2)) (insert S.qB (insert S.pB S.nextFrontier.charged)) ∪
        unitNbs M.X (ivP C rt (off + sz + 2)) := by
    intro v hv
    refine Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)))
    simp only [PrepayExtractPbStep.nextFrontier, Bool.false_eq_true, ite_false, hSsM]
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
  have hact := subRunWin_active_nbs ctx hsmall hsz hEsep hWx
    (fun _ h => absurd h (Finset.notMem_empty _)) (fun _ h => absurd h (Finset.notMem_empty _)) H W ht_prov
  have hqB_ext' : st_M_is_3 = false →
      ((unitNbs M.X S.qB ∩ insOpt S.sM F.charged) ∪
        (S.sM.elim ∅ fun sm =>
          if dist S.qB sm = 1 ∨ sm ∈ F.charged ∨ (∀ t0, F.tPrev = some t0 → dist t0 sm ≠ 1)
          then ∅ else {sm})).card ≤ 2 := by
    intro hf
    obtain ⟨hcard, hsm_ok⟩ := hqB_ext hf
    rw [hSqB, hSsM]
    have hempty : (sM.elim (∅ : Finset Plane) fun sm =>
        if dist (ivQ C rt (off + sz + 1)) sm = 1 ∨ sm ∈ F.charged ∨ (∀ t0, F.tPrev = some t0 → dist t0 sm ≠ 1)
        then ∅ else {sm}) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
      cases hs : sM with
      | none => rw [hs] at hu; exact Finset.notMem_empty _ hu
      | some sm =>
        rw [hs] at hu; simp only [Option.elim_some] at hu
        split_ifs at hu with hcond
        · exact Finset.notMem_empty _ hu
        · push Not at hcond
          obtain ⟨hnd, _, t0, ht0, hdt⟩ := hcond
          obtain ⟨h2, hm, rfl⟩ := ht_prov t0 ht0
          rcases hsm_ok sm hs with h1 | h1' | h3 | h4
          · exact hnd h1
          · omega
          · exact h3 hm
          · exact h4 hdt
    rw [hempty, Finset.union_empty]
    refine (Finset.card_le_card ?_).trans hcard
    intro v hv; obtain ⟨hnb, hch⟩ := Finset.mem_inter.mp hv
    refine Finset.mem_sdiff.mpr ⟨hnb, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    rcases mem_insOpt_se.mp hch with hsm | hcF
    · have hUsm := sub_rightSlot_mem ctx pinL false (by omega) hsm
      exact ⟨(sub_upper_not_adj_any_p ctx hsmall (k := off + sz + 1) (by omega) hUsm).2.symm,
        (sub_upper_not_adj_any_p ctx hsmall (k := off + sz + 2) (by omega) hUsm).2.symm,
        (sub_upper_ne_q ctx hsmall (by omega) hUsm).symm⟩
    · exact ⟨fun h => W.hfut_ch v (h ▸ ivP_mem_runFutureSet C rt (E := intLen C rt) (m := off + (sz - 1) + 1) (j := off + sz + 1) (by omega) (by omega)) hcF,
        fun h => W.hfut_ch v (h ▸ ivP_mem_runFutureSet C rt (E := intLen C rt) (m := off + (sz - 1) + 1) (j := off + sz + 2) (by omega) (by omega)) hcF,
        fun h => F.hq_not_ch (by rw [H.hq, hkm, ← h]; exact hcF)⟩
  obtain ⟨FM, hprocM, _, _, _, hcovM, hPM⟩ :=
    outer_extractRunToM1In_prepay_cov C (cycShift (numIntervals_pos C) r0 (t + 1))
      (by rw [hkm, next_intVert, next_intVert]; exact hlast.symm)
      W.hcov hP0 S (hSsM.symm ▸ hpend_done)
      (by rw [hkm, next_intVert, hSpB]) (by rw [hkm, next_intVert]; exact htriB)
      (by rw [hkm, next_intVert, ← hlast, hSqB])
      (by rw [hE_eq_v]; exact hpE_not_proc)
      (by rw [hE_eq_v]; exact hpE_not_chS)
      (by rw [hE_eq_v, hSqB]; exact fun h => by have hd := (ivQ_dists C rt (off + sz + 1)).2; rw [h, dist_self] at hd; norm_num at hd)
      (by
        rw [hE_eq_v]; intro x hx hd
        rcases Finset.mem_insert.mp hx with rfl | hxF
        · rfl
        · exfalso
          rcases H.hproc x hxF with hxA | ⟨i, hi, rfl | rfl⟩ | ⟨i, hi, hm, rfl⟩
          · exact (hEsep.hp (off + sz + 2) (by omega) (by omega) x hxA).2 hd
          · exact (interval_p_p_dist_gt_one C rt (j₁ := off + i + 1) (j₂ := off + sz + 2) (by omega) (by omega)).2.1 hd
          · exact (interval_p_q_dist_gt_one_left C rt ctx.hT (j₁ := off + i + 1) (j₂ := off + sz + 2) (by omega) (by omega)).2.1 hd
          · exact (sub_merged_far_p ctx hsmall (k := i) (j := off + sz + 2) (by omega) (by omega) hm).1 hd)
      (by
        rw [hE_eq_v, Finset.eq_empty_iff_forall_notMem]; intro v hv
        obtain ⟨hnb, hch⟩ := Finset.mem_inter.mp hv
        rw [hnbE] at hnb; simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
        rcases hnb with rfl | rfl | rfl
        · exact S.nextFrontier.hp_not_ch (by change S.pB ∈ S.nextFrontier.charged; rw [hSpB]; exact hch)
        · exact hWx_not_chS _ hp3_Wx hch
        · exact (S.nextFrontier.hq_sub S.qB rfl).2.2 (by rw [hSqB]; exact hch))
      (fun x hx hd => (S.hqB_only_qMpB x (Finset.mem_insert_of_mem hx) hd).resolve_right (fun h => S.hpB_fresh.1 (h ▸ hx)))
      ⟨fun s0 hs0 hd => by
        rw [hSqB] at hd
        obtain ⟨h2, hUs⟩ := hsPrev_mem s0 hs0
        have hfar := sub_upper_far_q_right ctx hsmall (i := ⟨sz - 2, by omega⟩) (k := off + sz + 1)
          (by dsimp only; omega) (by omega) hUs
        exact hfar.2.1 (by rw [dist_comm]; exact hd),
       fun u0 hu0 hd => by
        rw [hSqB] at hd; rw [H.hr] at hu0
        by_cases h0 : sz - 1 = 0
        · rw [ite_eq_left h0] at hu0
          cases hpL : pinL with
          | false =>
            exact sub_leftSlot_not_next ctx hsmall false false (i := 0) (by omega)
              (fun _ _ => Or.inl rfl) (hpL ▸ hu0) (by simpa only [show off + 0 + 2 = off + sz + 1 by omega] using hd)
          | true =>
            exact hr0_not_qB (by omega) hpL u0 hu0 (by simpa only [show off + 2 = off + sz + 1 by omega] using hd)
        · rw [ite_eq_right h0] at hu0; unfold subColLeftOpen at hu0; split_ifs at hu0
          exact sub_leftSlot_not_next ctx hsmall pinL false (i := sz - 1) (by omega)
            (fun _ h => absurd h h0) (by simpa only [show sz - 1 - 1 + 1 = sz - 1 by omega] using hu0)
            (by simpa only [show off + (sz - 1) + 2 = off + sz + 1 by omega] using hd),
       fun t0 ht0 hd => by
        rw [hSqB] at hd
        obtain ⟨h2, hm, rfl⟩ := ht_prov t0 ht0
        exact (sub_merged_far_q ctx (k := sz - 2) (j := off + sz + 1) (by omega) (by omega)
          (by simpa only [show off + (sz - 2) + 1 = off + sz - 1 by omega] using hm)
          (by omega) (by omega)).1 (by rw [dist_comm]; simpa only [show off + (sz - 2) + 1 = off + sz - 1 by omega] using hd)⟩
      hqB_ext' hrn
      (by
        rw [hE_eq_v]; intro x hx v hv
        rcases hx with (rfl | rfl | ht0) | rfl | rfl
        · have hv1 := hact.1 hv
          rcases Finset.mem_insert.mp hv1 with rfl | hv2
          · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hSpB ▸ Finset.mem_insert_self _ _)))
          · rcases Finset.mem_insert.mp hv2 with rfl | hcd
            · exact htarget_of_cd _ (Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_deferred (F := F)).mpr (Or.inr (Or.inl rfl)))))
            · exact htarget_of_cd v hcd
        · have hv1 := hact.2.1 rfl hv
          rcases Finset.mem_insert.mp hv1 with rfl | hv2
          · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hSpB ▸ Finset.mem_insert_self _ _)))
          · rcases Finset.mem_insert.mp hv2 with rfl | hcd
            · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (hSqB ▸ Finset.mem_insert_self _ _))
            · exact htarget_of_cd v hcd
        · exact htarget_of_cd v (hact.2.2 x ht0 hv)
        · rw [hSpB] at hv
          have hnbB' := (OuterChordBridge.deg4_tri_tri_unitNbs C (intVert C rt (off + sz + 1)) hdegB
            (by rw [prev_intVert_succ]; simpa only [hkm] using ctx.htri (sz - 1) (by omega)) htriB).2.2.2.2.2.2.2
          rw [prev_intVert_succ, next_intVert] at hnbB'; rw [hnbB'] at hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact htarget_of_cd _ (Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_deferred (F := F)).mpr (Or.inl (H.hp.trans (by rw [hkm])).symm))))
          · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
          · exact htarget_of_cd _ (Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_deferred (F := F)).mpr (Or.inr (Or.inl (H.hq.trans (by rw [hkm])).symm)))))
          · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (hSqB ▸ Finset.mem_insert_self _ _))
        · have hvX := (Finset.mem_filter.mp hv).1
          have hdv : dist (ivQ C rt (off + sz + 1)) v = 1 := by rw [← hSqB]; exact (Finset.mem_filter.mp hv).2
          by_cases hvP : v ∈ insert S.pB F.proc
          · rcases S.hqB_only_qMpB v hvP (by rw [dist_comm, hSqB]; exact hdv) with rfl | rfl
            · exact htarget_of_cd _ (Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_deferred (F := F)).mpr (Or.inr (Or.inl rfl)))))
            · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
          · have hvNotF : v ∉ F.proc := fun h => hvP (Finset.mem_insert_of_mem h)
            by_cases hvE' : v ∈ subEntryPending ctx pinL false
            · exact htarget_of_cd v (hpend_done hvE')
            · by_cases hvWx' : v ∈ Wx
              · rw [mem_cleanWx_iff] at hvWx'
                obtain ⟨_, hve⟩ := hvWx'
                have hv_eq : v = ivP C rt (off + sz + 3) := by
                  rw [hve]; show _ = C.poly.v (intVert C rt (off + sz + 3)); rw [show off + sz + 3 = intLen C rt + 1 by omega]
                exact Finset.mem_union_right _ (by rw [hnbE, hv_eq]; simp)
              · by_cases hvFut : v ∈ runFutureSet C rt (intLen C rt) (off + (sz - 1) + 1)
                · rcases ((mem_runFutureSet_iff C rt (intLen C rt) (off + (sz - 1) + 1)).mp hvFut).2 with ⟨j, hj1, hj2, rfl⟩ | ⟨j, hj1, hj2, rfl⟩
                  · have hj_cases : j = off + sz + 1 ∨ j = off + sz + 2 := by omega
                    rcases hj_cases with rfl | rfl
                    · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hSpB ▸ Finset.mem_insert_self _ _)))
                    · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
                  · have hj_eq : j = off + sz + 1 := by omega
                    subst hj_eq; rw [dist_self] at hdv; exact False.elim (zero_ne_one hdv)
                · have hnotW : v ∉ Wx ∪ runFutureSet C rt (intLen C rt) (off + (sz - 1) + 1) ∪ ∅ ∪ subEntryPending ctx pinL false := by
                    simp [hvWx', hvFut, hvE']
                  exact htarget_of_cd v (Finset.mem_union_left _ (W.hcompl v hvX hnotW hvNotF)))
  have hown1 : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) FM.proc := by
    rw [hprocM, OuterMidCorner.blockOf_succ]
    refine ownedBefore_insert C (ownedBefore_insert C (ownedBefore_insert C hown ?_) ?_) ?_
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
      rw [← hlast, hE_eq, intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le (intLen C rt),
        ← winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) ht]
    · rw [hSqB]
      refine Or.inr ⟨blockOf rule.la t, Nat.lt_succ_self _, OuterMidCorner.blockOf_lt_length nodeGeom ht, .q0, ?_⟩
      show OuterChordApply.LeftEndpoint C _ _ _ _ .q0 (qInt (C.poly.v (intVert C rt (off + sz + 1))) (C.poly.v (intVert C rt (off + sz + 2))))
      rw [intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le (off + sz + 1),
        intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le (off + sz + 2)]
      have hpos : winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + 1 ≤
          winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1) := by
        rw [winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) ht]; omega
      have hsub1 : winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1) - 1 =
          winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + (off + sz + 1) := by
        rw [winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) ht]; omega
      have hsub0 : winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1) =
          winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + (off + sz + 2) := by
        rw [winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) ht]; omega
      rw [← hsub1, ← hsub0]
      exact OuterChordApply.LeftEndpoint.q0 hpos (Or.inl (by rw [ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht]; exact htL))
  exact OuterWinInv3.winInv3_finish_nonM1_m1In ht ht1 hm1_next htL hown1 hcovM hPM

/-- **Unified `SubStripCtx` End-Defect Exit (`subRunWin_extract_endDefect_winInv3`, `E = off + sz + 2 = intLen C r - 1`):**
Extracts `SubRunReady` + `SubRunWinInv` (with `Wx = ProtectedWx`) at `k = sz - 1` via
`poolExtractRunToFrontier ... false 1` + `poolStepPlain13 0 et true false` into `WinInv3 ... 0 (t + 1) (.std F')`.
Covers `m5e`/`mnte` (`off = 0, sz = D - 3`) AND `doubleEnd` (`off = 1, sz = D - 4`). -/
theorem subRunWin_extract_endDefect_winInv3 {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
    {rule : RuleSpec} (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (ctx : SubStripCtx C (cycShift (numIntervals_pos C) r0 t) off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) (hsz : 1 ≤ sz)
    (hE_eq : off + sz + 3 = intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdegB : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (off + sz + 1))).card = 4)
    (htriB : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (off + sz + 1)))
    (hdef : EndDefectAt C (cycShift (numIntervals_pos C) r0 t) (off + sz + 2))
    {anchor base : Finset Plane} {F : RunFrontier M} {P : List DP10}
    (hEsep : SubEntrySep C (cycShift (numIntervals_pos C) r0 t)
      (off + sz + 2) ctx false false anchor)
    (hWx : SubRunWxSep C (cycShift (numIntervals_pos C) r0 t) ctx
      (off + sz + 2) (ProtectedWx C nodeGeom r0 rule t (off + sz)))
    (H : SubRunReady C (cycShift (numIntervals_pos C) r0 t) ctx false false anchor base (sz - 1) F)
    (W : SubRunWinInv C (cycShift (numIntervals_pos C) r0 t) ctx false false
      (off + sz + 2) (sz - 1) (ProtectedWx C nodeGeom r0 rule t (off + sz)) ∅ anchor F)
    (hown : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F.proc)
    (hP : AnchoredPrepay.SoundPool10Pre anchor (subEntryPending ctx false false) F base
      (subActivePending ctx false false (sz - 1)) P)
    (hpEnd_not_anchor : ivP C (cycShift (numIntervals_pos C) r0 t) (off + sz + 3) ∉ anchor)
    (hqEnd_not_anchor : ivQ C (cycShift (numIntervals_pos C) r0 t) (off + sz + 2) ∉ anchor)
    (et : Bool) (het : et = true ↔ isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (off + sz + 2))) :
    let s := ctx.subRawState (sz - 1)
    ∃ F' : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) et (.std F') ∧
      SoundJuncPool (.std F')
        (.std (poolStepPlain13 0 et true false
          (poolExtractRunToFrontier (decide (2 ≤ sz)) s.prevPrev.hasR s.prev.hasR s.prev.hasL
            s.merged false false 1 P))) ∧
      WinInv3 C nodeGeom r0 rule 0 (t + 1) (.std F') := by
  classical
  let rt := cycShift (numIntervals_pos C) r0 t
  let Wx := ProtectedWx C nodeGeom r0 rule t (off + sz)
  let sM := subRightSlot ctx false false (sz - 1)
  have hE_rt : off + sz + 3 = intLen C rt := hE_eq
  have hkm : off + (sz - 1) + 1 = off + sz := by omega
  have hP0 : PrefixPrepay.SoundPool10Pre F anchor (subEntryPending ctx false false) P :=
    AnchoredPrepay.SoundPool10Pre.to_anchor (subActivePending_end ctx false false hsz ▸ hP)
  obtain ⟨hrn, _, _, _, _, hpend_done, _, ht_prov⟩ :=
    subRunWin_end_flags ctx hsmall hsz (pinL := false) (pinR := false) (by simp) H W
  obtain ⟨hsPrev_mem, hrCur_mem⟩ := subRunWin_prev_mem ctx hsz H
  obtain ⟨⟨S, hSpB, hSqB, hSsM⟩⟩ := subRunWin_build_extractStep ctx hsmall hsz false
    rfl (by omega) hEsep H W hdegB htriB false false (fun h => by cases h)
  have hS_ch_cases : ∀ v ∈ S.nextFrontier.charged,
      v = ivP C rt (off + sz) ∨ v = ivQ C rt (off + sz) ∨ F.tPrev = some v ∨
      F.sPrev = some v ∨ F.rCur = some v ∨ sM = some v ∨ v ∈ F.charged := by
    intro v hc
    have h1 : v ∈ extractPbCharged F sM false := by
      simpa only [PrepayExtractPbStep.nextFrontier, Bool.false_eq_true, ite_false, hSsM] using hc
    unfold extractPbCharged at h1
    simp only [Bool.not_false, ite_true, Finset.mem_insert, mem_insOpt_se] at h1
    rcases h1 with rfl | rfl | ht0 | hs0 | hr0 | hsm | hcF
    · exact Or.inl (H.hp.trans (by rw [hkm]))
    · exact Or.inr (Or.inl (H.hq.trans (by rw [hkm])))
    · exact Or.inr (Or.inr (Or.inl ht0))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hs0)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr0))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hsm)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hcF)))))
  have hpE_not_proc : ivP C rt (off + sz + 2) ∉ S.nextFrontier.proc := by
    intro hx; rcases Finset.mem_insert.mp hx with he | hxF
    · rw [hSpB] at he
      have hd := C.edge_dist_one (intVert C rt (off + sz + 1)); rw [intVert_next] at hd
      change dist (ivP C rt (off + sz + 1)) (ivP C rt (off + sz + 2)) = 1 at hd
      rw [he, dist_self] at hd; norm_num at hd
    · rcases H.hproc _ hxF with hxA | ⟨i, hi, he | he⟩ | ⟨i, hi, hm, he⟩
      · exact (hEsep.hp (off + sz + 2) (by omega) le_rfl _ hxA).1 rfl
      · exact (interval_p_p_dist_gt_one C rt (j₁ := off + i + 1) (j₂ := off + sz + 2) (by omega) (by omega)).2.2 he.symm
      · exact (interval_p_q_dist_gt_one_left C rt ctx.hT (j₁ := off + i + 1) (j₂ := off + sz + 2) (by omega) (by omega)).2.2 he.symm
      · exact (sub_merged_far_p ctx hsmall (k := i) (j := off + sz + 2) (by omega) (by omega) hm).2 he.symm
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
    · exact (sub_upper_not_adj_any_p ctx hsmall (k := off + sz + 2) (by omega) (sub_rightSlot_mem ctx false false (by omega) hsm)).2 rfl
    · exact W.hfut_ch _ (ivP_mem_runFutureSet C rt (E := off + sz + 2) (m := off + (sz - 1) + 1) (j := off + sz + 2) (by omega) le_rfl) hcF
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
    · have hd := sub_upper_dist_q ctx (sub_rightSlot_mem ctx false false (by omega) hsm); dsimp only at hd
      exact (hWx.hq y hy (off + (sz - 1) + 1) (by omega) (by omega) (ctx.htri (sz - 1) (by omega))).1 hd
    · exact W.hWx_ch y hy hcF
  have hpE_only_pB : ∀ x ∈ S.nextFrontier.proc, dist x (ivP C rt (off + sz + 2)) = 1 → x = S.pB := by
    intro x hx hd
    rcases Finset.mem_insert.mp hx with rfl | hxF
    · rfl
    · exfalso
      rcases H.hproc x hxF with hxA | ⟨i, hi, rfl | rfl⟩ | ⟨i, hi, hm, rfl⟩
      · exact (hEsep.hp (off + sz + 2) (by omega) le_rfl x hxA).2 hd
      · exact (interval_p_p_dist_gt_one C rt (j₁ := off + i + 1) (j₂ := off + sz + 2) (by omega) (by omega)).2.1 hd
      · exact (interval_p_q_dist_gt_one_left C rt ctx.hT (j₁ := off + i + 1) (j₂ := off + sz + 2) (by omega) (by omega)).2.1 hd
      · exact (sub_merged_far_p ctx hsmall (k := i) (j := off + sz + 2) (by omega) (by omega) hm).1 hd
  have hpE_ext : (unitNbs M.X (ivP C rt (off + sz + 2)) ∩ (S.nextFrontier.charged \ ∅)).card ≤ 1 := by
    rw [Finset.sdiff_empty]
    let B := unitNbs M.X (ivP C rt (off + sz + 2)) ∩ S.nextFrontier.charged
    have hBsub : B ⊆ unitNbs M.X (ivP C rt (off + sz + 2)) := Finset.inter_subset_left
    have hdL : dist (ivP C rt (off + sz + 1)) (ivP C rt (off + sz + 2)) = 1 := by
      have := C.edge_dist_one (intVert C rt (off + sz + 1)); rwa [intVert_next] at this
    have hdR : dist (ivP C rt (off + sz + 2)) (ivP C rt (off + sz + 3)) = 1 := by
      have := C.edge_dist_one (intVert C rt (off + sz + 2)); rwa [intVert_next] at this
    have hn1 : ivP C rt (off + sz + 1) ∈ unitNbs M.X (ivP C rt (off + sz + 2)) :=
      Finset.mem_filter.mpr ⟨C.mem_X _, by rw [dist_comm]; exact hdL⟩
    have hn2 : ivP C rt (off + sz + 3) ∈ unitNbs M.X (ivP C rt (off + sz + 2)) :=
      Finset.mem_filter.mpr ⟨C.mem_X _, hdR⟩
    have hn3 : ivQ C rt (off + sz + 1) ∈ unitNbs M.X (ivP C rt (off + sz + 2)) := by
      have hd := (ivQ_dists C rt (off + sz + 1)).2
      rw [show off + sz + 1 + 1 = off + sz + 2 by omega] at hd
      exact Finset.mem_filter.mpr ⟨ivQ_mem_X C rt htriB, hd⟩
    have hnb1 : ivP C rt (off + sz + 1) ∉ B := fun h =>
      S.nextFrontier.hp_not_ch (by change S.pB ∈ S.nextFrontier.charged; rw [hSpB]; exact (Finset.mem_inter.mp h).2)
    have hnb2 : ivP C rt (off + sz + 3) ∉ B := fun h =>
      hWx_not_chS _ (Finset.mem_insert_self _ _) (Finset.mem_inter.mp h).2
    have hnb3 : ivQ C rt (off + sz + 1) ∉ B := fun h =>
      (S.nextFrontier.hq_sub S.qB rfl).2.2 (by rw [hSqB]; exact (Finset.mem_inter.mp h).2)
    have h12 : ivP C rt (off + sz + 1) ≠ ivP C rt (off + sz + 3) :=
      (interval_p_p_dist_gt_one C rt (j₁ := off + sz + 1) (j₂ := off + sz + 3) le_rfl (by omega)).2.2
    have h13 : ivP C rt (off + sz + 1) ≠ ivQ C rt (off + sz + 1) := fun h => by
      have hd := (ivQ_dists C rt (off + sz + 1)).1; rw [← h, dist_self] at hd; exact zero_ne_one hd
    have h23 : ivP C rt (off + sz + 3) ≠ ivQ C rt (off + sz + 1) :=
      (interval_p_q_dist_gt_one_left C rt ctx.hT (j₁ := off + sz + 1) (j₂ := off + sz + 3) le_rfl (by omega)).2.2.symm
    have hdef_rt : EndDefectAt C rt (off + sz + 2) := hdef
    rcases hdef_rt with h4 | ⟨htriE2, h5⟩
    · have hc := Finset.card_le_card (Finset.insert_subset hn1 (Finset.insert_subset hn2 (Finset.insert_subset hn3 hBsub)))
      rw [Finset.card_insert_of_notMem (by simp [h12, h13, hnb1]),
        Finset.card_insert_of_notMem (by simp [h23, hnb2]),
        Finset.card_insert_of_notMem hnb3] at hc
      change B.card ≤ 1; omega
    · have hn4 : ivQ C rt (off + sz + 2) ∈ unitNbs M.X (ivP C rt (off + sz + 2)) :=
        Finset.mem_filter.mpr ⟨ivQ_mem_X C rt htriE2, (ivQ_dists C rt (off + sz + 2)).1⟩
      have hnb4 : ivQ C rt (off + sz + 2) ∉ B := fun h =>
        hWx_not_chS _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (Finset.mem_inter.mp h).2
      have h14 : ivP C rt (off + sz + 1) ≠ ivQ C rt (off + sz + 2) :=
        (interval_p_q_dist_gt_one_right C rt ctx.hT (j₁ := off + sz + 1) (j₂ := off + sz + 2) le_rfl (by omega)).2.2
      have h24 : ivP C rt (off + sz + 3) ≠ ivQ C rt (off + sz + 2) := fun h => by
        have hd := (ivQ_dists C rt (off + sz + 2)).2
        rw [show off + sz + 2 + 1 = off + sz + 3 by omega] at hd
        rw [← h, dist_self] at hd; exact zero_ne_one hd
      have h34 : ivQ C rt (off + sz + 1) ≠ ivQ C rt (off + sz + 2) :=
        (ivQ_succ_dist_ge_one C rt ctx.hT (j := off + sz + 1) (by omega)).2
      have hc := Finset.card_le_card (Finset.insert_subset hn1 (Finset.insert_subset hn2 (Finset.insert_subset hn3 (Finset.insert_subset hn4 hBsub))))
      rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14, hnb1]),
        Finset.card_insert_of_notMem (by simp [h23, h24, hnb2]),
        Finset.card_insert_of_notMem (by simp [h34, hnb3]),
        Finset.card_insert_of_notMem hnb4] at hc
      change B.card ≤ 1; omega
  have htarget_of_cd : ∀ v, v ∈ F.charged ∪ runDeferred F ∪ insOpt sM ∅ →
      v ∈ insert (ivP C rt (off + sz + 2)) (insert S.qB (insOpt none (insert S.pB S.nextFrontier.charged))) := by
    intro v hv
    refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mem_insOpt_se.mpr (Or.inr (Finset.mem_insert_of_mem ?_))))
    simp only [PrepayExtractPbStep.nextFrontier, Bool.false_eq_true, ite_false, hSsM]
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
  have hact := subRunWin_active_nbs ctx hsmall hsz hEsep hWx
    (fun _ h => absurd h (Finset.notMem_empty _)) (fun _ h => absurd h (Finset.notMem_empty _)) H W ht_prov
  have hnn : C.poly.next (C.poly.next (intVert C rt (off + (sz - 1) + 1))) = intVert C rt (off + sz + 2) := by
    rw [hkm, next_intVert, next_intVert]
  obtain ⟨F1, hproc1, hch1, hp1, hq1, hs1, hpre1, hcov1, hP1⟩ :=
    outer_extractRunToFrontier_prepay_cov (end_ext := 1) C W.hcov hP0 S (hSsM.symm ▸ hpend_done) ∅
      (Finset.empty_subset _) (Finset.empty_subset _)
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
      (fun _ h => by cases h)
      (by rw [hnn]; exact hpE_only_pB)
      (by rw [hnn]; exact hpE_ext)
      (fun _ h => by cases h)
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
  rw [Finset.sdiff_empty] at hch1
  have hpEnd_not_F1 : ivP C rt (off + sz + 3) ∉ F1.proc ∧ ivP C rt (off + sz + 3) ∉ F1.charged := by
    refine ⟨?_, ?_⟩
    · rw [hproc1]; intro hx
      rcases Finset.mem_insert.mp hx with he | hx1
      · have hd := C.edge_dist_one (intVert C rt (off + sz + 2)); rw [intVert_next] at hd
        change dist (C.poly.v (intVert C rt (off + sz + 2))) (ivP C rt (off + sz + 3)) = 1 at hd
        rw [← he, dist_self] at hd; exact zero_ne_one hd
      · rcases Finset.mem_insert.mp hx1 with he | hxF
        · rw [hSpB] at he
          exact (interval_p_p_dist_gt_one C rt (j₁ := off + sz + 1) (j₂ := off + sz + 3) le_rfl (by omega)).2.2 he.symm
        · rcases H.hproc _ hxF with hxA | ⟨i, hi, he | he⟩ | ⟨i, hi, hm, he⟩
          · exact hpEnd_not_anchor hxA
          · exact (interval_p_p_dist_gt_one C rt (j₁ := off + i + 1) (j₂ := off + sz + 3) (by omega) (by omega)).2.2 he.symm
          · exact (interval_p_q_dist_gt_one_left C rt ctx.hT (j₁ := off + i + 1) (j₂ := off + sz + 3) (by omega) (by omega)).2.2 he.symm
          · exact (sub_merged_far_p ctx hsmall (k := i) (j := off + sz + 3) (by omega) (by omega) hm).2 he.symm
    · rw [hch1]; intro hc
      rcases Finset.mem_insert.mp hc with he | hcS
      · rw [hSpB] at he
        exact (interval_p_p_dist_gt_one C rt (j₁ := off + sz + 1) (j₂ := off + sz + 3) le_rfl (by omega)).2.2 he.symm
      · exact hWx_not_chS _ (Finset.mem_insert_self _ _) hcS
  have hqEnd_not_F1 : ivQ C rt (off + sz + 2) ∉ F1.proc ∧ ivQ C rt (off + sz + 2) ∉ F1.charged := by
    refine ⟨?_, ?_⟩
    · rw [hproc1]; intro hx
      rcases Finset.mem_insert.mp hx with he | hx1
      · have hd := (ivQ_dists C rt (off + sz + 2)).1; rw [he, dist_self] at hd; exact zero_ne_one hd
      · rcases Finset.mem_insert.mp hx1 with he | hxF
        · rw [hSpB] at he
          exact (interval_p_q_dist_gt_one_right C rt ctx.hT (j₁ := off + sz + 1) (j₂ := off + sz + 2) le_rfl (by omega)).2.2 he.symm
        · rcases H.hproc _ hxF with hxA | ⟨i, hi, he | he⟩ | ⟨i, hi, hm, he⟩
          · exact hqEnd_not_anchor hxA
          · exact (interval_p_q_dist_gt_one_right C rt ctx.hT (j₁ := off + i + 1) (j₂ := off + sz + 2) (by omega) (by omega)).2.2 he.symm
          · exact (interval_q_q_dist_gt_one C rt ctx.hT (j₁ := off + i + 1) (j₂ := off + sz + 2) (by omega) (by omega)).2.2 he.symm
          · exact (sub_merged_far_q ctx (k := i) (j := off + sz + 2) (by omega) (by omega) hm (by omega) (by omega)).2 he.symm
    · rw [hch1]; intro hc
      rcases Finset.mem_insert.mp hc with he | hcS
      · rw [hSpB] at he
        exact (interval_p_q_dist_gt_one_right C rt ctx.hT (j₁ := off + sz + 1) (j₂ := off + sz + 2) le_rfl (by omega)).2.2 he.symm
      · exact hWx_not_chS _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hcS
  have hcover_F1 : unitNbs M.X F1.pCur ⊆
      insert (ivP C rt (off + sz + 3)) (insert (ivQ C rt (off + sz + 2)) (F1.charged ∪ F1.deferred)) := by
    intro v hv; rw [hp1] at hv
    have hvX := (Finset.mem_filter.mp hv).1
    have hdv := (Finset.mem_filter.mp hv).2
    by_cases hvP : v ∈ F.proc
    · have hvS : v = S.pB := hpE_only_pB v (Finset.mem_insert_of_mem hvP) (by rw [dist_comm]; exact hdv)
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ (hch1 ▸ hvS ▸ Finset.mem_insert_self _ _)))
    · by_cases hvE' : v ∈ subEntryPending ctx false false
      · have hcd := htarget_of_cd v (hpend_done hvE')
        rcases Finset.mem_insert.mp hcd with rfl | hcd1
        · rw [dist_self] at hdv; exact False.elim (zero_ne_one hdv)
        · rcases Finset.mem_insert.mp hcd1 with rfl | hcd2
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _
              ((mem_frontierDeferred_se F1 _).mpr (Or.inr (Or.inl hq1)))))
          · rcases mem_insOpt_se.mp hcd2 with hnone | hc1
            · cases hnone
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ (hch1 ▸ hc1)))
      · by_cases hvWx' : v ∈ Wx
        · rcases Finset.mem_insert.mp hvWx' with rfl | hvWx1
          · exact Finset.mem_insert_self _ _
          · rcases Finset.mem_insert.mp hvWx1 with rfl | hvClean
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            · exfalso
              obtain ⟨_, hve⟩ := mem_cleanWx_iff.mp hvClean
              have hh := OuterCertRunner.dist_prev_next_ne_one C (intVert C rt (off + sz + 3))
              rw [show off + sz + 3 = (off + sz + 2) + 1 by omega, prev_intVert_succ, next_intVert] at hh
              exact hh (by
                have hv_eq : v = C.poly.v (intVert C rt (off + sz + 2 + 1 + 1)) := by
                  rw [hve, show off + sz + 2 + 1 + 1 = intLen C rt + 1 by omega]
                simpa only [ivP, hv_eq] using hdv)
        · by_cases hvFut : v ∈ runFutureSet C rt (off + sz + 2) (off + (sz - 1) + 1)
          · rcases ((mem_runFutureSet_iff C rt (off + sz + 2) (off + (sz - 1) + 1)).mp hvFut).2 with ⟨j, hj1, hj2, rfl⟩ | ⟨j, hj1, hj2, rfl⟩
            · have hj_cases : j = off + sz + 1 ∨ j = off + sz + 2 := by omega
              rcases hj_cases with rfl | rfl
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ (hch1 ▸ hSpB ▸ Finset.mem_insert_self _ _)))
              · rw [dist_self] at hdv; exact False.elim (zero_ne_one hdv)
            · have hj_eq : j = off + sz + 1 := by omega
              subst hj_eq
              exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _
                ((mem_frontierDeferred_se F1 _).mpr (Or.inr (Or.inl (hSqB ▸ hq1))))))
          · have hnotW : v ∉ Wx ∪ runFutureSet C rt (off + sz + 2) (off + (sz - 1) + 1) ∪ ∅ ∪ subEntryPending ctx false false := by
              simp [hvWx', hvFut, hvE']
            have hcd := htarget_of_cd v (Finset.mem_union_left _ (W.hcompl v hvX hnotW hvP))
            rcases Finset.mem_insert.mp hcd with rfl | hcd1
            · rw [dist_self] at hdv; exact False.elim (zero_ne_one hdv)
            · rcases Finset.mem_insert.mp hcd1 with rfl | hcd2
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _
                  ((mem_frontierDeferred_se F1 _).mpr (Or.inr (Or.inl hq1)))))
              · rcases mem_insOpt_se.mp hcd2 with hnone | hc1
                · cases hnone
                · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ (hch1 ▸ hc1)))
  obtain ⟨G, hGproc, _, hGq, hGs, _, hGpre_sub, hGcov, hGP⟩ :=
    OuterV10Corners.endpoint_final_step_exact C rt ctx.hT (m := off + sz) (by omega)
      hcov1 hP1 (hSqB ▸ hq1) (by simpa using hs1) hpre1 hpEnd_not_F1 hqEnd_not_F1 hcover_F1 et het
  have hlast : intVert C rt (off + sz + 3) = deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)) := by
    rw [cycShift_succ_se, hE_eq]; exact intVert_last C rt
  have het_match : et = (nodeGeom (rule.nodes[t]'ht)).tL := by
    have hprevE : C.poly.prev (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) = intVert C rt (off + sz + 2) := by
      rw [← hlast, prev_intVert_succ]
    cases het' : et with
    | true =>
      have htr := het.mp het'
      by_contra hne
      have hf : (nodeGeom (rule.nodes[t]'ht)).tL = false := by simpa using hne
      refine (hg.hmatch t ht).2.2.2.2.2.2.2.2 hf hnm1 ?_
      rw [← cycShift_succ_se, hprevE]; exact htr
    | false =>
      have hnt : ¬ isTriEdge M.X C (intVert C rt (off + sz + 2)) := fun h => by
        have := het.mpr h; rw [het'] at this; cases this
      by_contra hne
      have ht' : (nodeGeom (rule.nodes[t]'ht)).tL = true := by simpa using hne
      have htr := (hg.hmatch t ht).2.2.2.2.2.2.2.1 ht'
      rw [← cycShift_succ_se, hprevE] at htr
      exact hnt htr
  have hownG : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) G.proc := by
    rw [hGproc, hproc1, OuterMidCorner.blockOf_succ]
    refine ownedBefore_insert C (ownedBefore_insert C (ownedBefore_insert C hown ?_) ?_) ?_
    · rw [hSpB]
      exact Or.inr ⟨blockOf rule.la t, Nat.lt_succ_self _, OuterMidCorner.blockOf_lt_length nodeGeom ht, .deep,
        interval_p_leftDeep hg ht hnm1 (j := off + sz + 1) (by omega)⟩
    · refine Or.inr ⟨blockOf rule.la t, Nat.lt_succ_self _, OuterMidCorner.blockOf_lt_length nodeGeom ht, .p1, ?_⟩
      have hpos : winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + 1 ≤
          winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1) := by
        rw [winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) ht]; omega
      have hsub : winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1) - 1 =
          winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + (off + sz + 2) := by
        rw [winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) ht]; omega
      show OuterChordApply.LeftEndpoint C _ _ _ _ .p1 (C.poly.v (intVert C rt (off + sz + 2)))
      rw [intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le (off + sz + 2), ← hsub]
      exact OuterChordApply.LeftEndpoint.p1 hpos
    · refine Or.inl ?_
      unfold ivP
      rw [hE_eq, intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le (intLen C rt),
        ← winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) ht]
  obtain ⟨F', hc', hp', hi2⟩ := OuterV10Corners.winInv2_finish_nonM1_std_trim hg hcf ht hnm1 het_match
    hownG (by rwa [← hlast]) (by rw [hGq]; cases et <;> rfl) hGs hGpre_sub hGP
  refine ⟨F', hc', ?_, winInv3_of_winInv2_em_ne1 (by omega) hi2⟩
  simpa only [subEffRawState_false] using hp'

/-- **Unified `SubStripCtx` `Open6` Exit (`subRunWin_extract_open6`, arbitrary `U`, `pinR`):**
Extracts `SubRunReady` + `SubRunWinInv` + `AnchoredPrepay.SoundPool10Pre` at `k = sz - 1` into
`Open6Frontier M false`, `Open6Cov`, `OuterMidCorner.Open6Compl`, `p_nbs`, `q_proc`, and `SoundPool6`,
preserving `sM = subRightSlot ctx pinL pinR (sz - 1)` for BOTH `pinR = false` and `pinR = true` (`deg(u5) = 6`). -/
theorem subRunWin_extract_open6 (ctx : SubStripCtx C r off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) (hsz : 1 ≤ sz)
    {pinL pinR : Bool} (hpin : ¬ (pinL = true ∧ pinR = true))
    {E : ℕ} {Wx U anchor base : Finset Plane} {F : RunFrontier M} {P : List DP10}
    (hEsep : SubEntrySep C r E ctx pinL pinR anchor)
    (hWx : SubRunWxSep C r ctx E Wx) (hU : SubRunUSep C r ctx E U)
    (H : SubRunReady C r ctx pinL pinR anchor base (sz - 1) F)
    (W : SubRunWinInv C r ctx pinL pinR E (sz - 1) Wx U anchor F)
    (hP : AnchoredPrepay.SoundPool10Pre anchor (subEntryPending ctx pinL pinR) F base
      (subActivePending ctx pinL pinR (sz - 1)) P)
    (hpinR_ang : pinR = true → (ctx.U ⟨sz - 1, by omega⟩).card = 1 →
      ∀ w ∈ ctx.U ⟨sz - 1, by omega⟩, ∃ a : ℝ, 0 < a ∧ a < 2 * Real.pi / 3 ∧
        w = ivQ C r (off + (sz - 1) + 1) + uVec (walkAngle C (deg3Idx C r) (off + (sz - 1) + 1) + a)) :
    let s := subEffRawState ctx pinL (sz - 1)
    ∃ F' : Open6Frontier M false,
      F'.proc = F.proc ∧ F'.pM = ivP C r (off + sz) ∧ F'.qM = some (ivQ C r (off + sz)) ∧
      F'.sM = subRightSlot ctx pinL pinR (sz - 1) ∧
      Open6Cov C F' (intVert C r (off + sz)) ∧
      OuterMidCorner.Open6Compl F' (Wx ∪ runFutureSet C r E (off + sz) ∪ U) ∧
      (unitNbs M.X F'.pM ⊆ insert (ivP C r (off + sz + 1)) (insert (ivQ C r (off + sz)) F'.charged)) ∧
      (∀ x ∈ F'.proc, dist x (ivQ C r (off + sz)) = 1 → x = F'.pM ∨ x ∈ F'.charged) ∧
      (∀ y ∈ runFutureSet C r E (off + sz), y ∉ F'.proc ∧ y ∉ F'.charged ∧ F'.sM ≠ some y) ∧
      (∀ y ∈ Wx, y ∉ F'.charged ∧ F'.sM ≠ some y) ∧
      (∀ u ∈ U, u ∉ F'.proc ∧ u ∉ F'.charged ∧ F'.sM ≠ some u) ∧
      SoundPool6 F' (poolExtractRunToOpen6 (decide (2 ≤ sz)) s.prevPrev.hasR
        (subEffCol ctx pinL pinR (sz - 1)).hasR s.prev.hasL s.merged P) := by
  classical
  have hD : off + sz + 2 ≤ intLen C r := ctx.hM
  have hE_lo := W.hE_lo
  have hE_le := W.hE_le
  have hkm : off + (sz - 1) + 1 = off + sz := by omega
  have hP0 : PrefixPrepay.SoundPool10Pre F anchor (subEntryPending ctx pinL pinR) P :=
    AnchoredPrepay.SoundPool10Pre.to_anchor (subActivePending_end ctx pinL pinR hsz ▸ hP)
  obtain ⟨hrn, ht_eq, hs_eq, hr_eq, hsM_eq, hpend_done, _, ht_prov⟩ :=
    subRunWin_end_flags ctx hsmall hsz hpin H W
  obtain ⟨hsPrev_mem, hrCur_mem⟩ := subRunWin_prev_mem ctx hsz H
  let sM := subRightSlot ctx pinL pinR (sz - 1)
  have hsM_spec : ∀ u, sM = some u → u ∈ M.X ∧ u ∉ F.proc ∧
      (∀ x ∈ F.proc, dist x u = 1 → x = F.qPrev ∨ F.tPrev = some x ∨ u ∈ F.charged ∨
        (x ∈ anchor ∧ u ∈ subEntryPending ctx pinL pinR)) := fun u hu => by
    obtain ⟨huX, hu_np, hu_adj⟩ := subRunWin_sM_spec ctx hsmall hsz hEsep H hpinR_ang hu
    exact ⟨huX, hu_np, fun x hx hd => by
      rcases hu_adj x hx hd with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inr h3))⟩
  have hact := subRunWin_active_nbs ctx hsmall hsz hEsep hWx hU.hq hU.ht H W ht_prov
  have hcd_to_open : ∀ v, v ∈ F.charged ∪ runDeferred F ∪ insOpt sM ∅ →
      v ∈ insert F.pPrev (insert F.qPrev (insOpt sM (insOpt F.tPrev (insOpt F.sPrev (insOpt F.rCur F.charged))))) := by
    intro v hv
    simp only [Finset.mem_insert, mem_insOpt_se]
    rcases Finset.mem_union.mp hv with hcd | hsm
    · rcases Finset.mem_union.mp hcd with hc | hd
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hc)))))
      · rcases (mem_deferred (F := F)).mp hd with rfl | rfl | ht0 | hs0 | hr0 | hrn0
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inl ht0)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hs0))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr0)))))
        · rw [hrn] at hrn0; cases hrn0
    · rcases mem_insOpt_se.mp hsm with hsm | h0
      · exact Or.inr (Or.inr (Or.inl hsm))
      · exact False.elim (Finset.notMem_empty _ h0)
  obtain ⟨F', hF'p, hF'pM, hF'qM, hF'sM, hF'ch, hcov', hP'⟩ :=
    outer_extractRunToOpen6_prepay_cov C W.hcov hP0 sM hpend_done hs_eq hr_eq (fun h => ht_eq.symm.trans h)
      hsM_eq hsM_spec hrn (fun t0 ht0 v hv => hcd_to_open v (hact.2.2 t0 ht0 hv))
  have hF'ch_mem : ∀ v, v ∈ F'.charged →
      (F.tPrev = some v ∨ F.sPrev = some v ∨ F.rCur = some v ∨ v ∈ F.charged) ∧ sM ≠ some v := by
    intro v hv; rw [hF'ch] at hv
    obtain ⟨h1, hns⟩ := Finset.mem_sdiff.mp hv
    simp only [mem_insOpt_se] at h1
    exact ⟨h1, fun h => hns (mem_insOpt_se.mpr (Or.inl h))⟩
  have hcompl' : OuterMidCorner.Open6Compl F' (Wx ∪ runFutureSet C r E (off + sz) ∪ U) := by
    intro v hvX hvW hvP hvDef
    rw [mem_open6Deferred_se, hF'pM, hF'qM, hF'sM] at hvDef; push Not at hvDef
    have hvNotF : v ∉ F.proc := fun h => hvP (hF'p ▸ h)
    have hcd : v ∈ F.charged ∪ runDeferred F := by
      by_cases hvE : v ∈ subEntryPending ctx pinL pinR
      · rcases Finset.mem_union.mp (hpend_done hvE) with hcd | hsm
        · exact hcd
        · rcases mem_insOpt_se.mp hsm with hsm | h0
          · exact absurd hsm hvDef.2.2
          · exact False.elim (Finset.notMem_empty _ h0)
      · exact W.hcompl v hvX (by simp only [Finset.mem_union, not_or] at hvW ⊢; exact ⟨by simpa only [hkm] using hvW, hvE⟩) hvNotF
    rw [hF'ch]
    refine Finset.mem_sdiff.mpr ⟨?_, fun h => by rcases mem_insOpt_se.mp h with h1 | h0; exact hvDef.2.2 h1; exact Finset.notMem_empty _ h0⟩
    simp only [mem_insOpt_se]
    rcases Finset.mem_union.mp hcd with hc | hd
    · exact Or.inr (Or.inr (Or.inr hc))
    · rcases (mem_deferred (F := F)).mp hd with rfl | rfl | ht0 | hs0 | hr0 | hrn0
      · exact absurd rfl hvDef.1
      · exact absurd rfl hvDef.2.1
      · exact Or.inl ht0
      · exact Or.inr (Or.inl hs0)
      · exact Or.inr (Or.inr (Or.inl hr0))
      · rw [hrn] at hrn0; cases hrn0
  have hp_nbs' : unitNbs M.X F'.pM ⊆ insert (ivP C r (off + sz + 1)) (insert (ivQ C r (off + sz)) F'.charged) := by
    intro v hv; rw [hF'pM] at hv
    have hv1 := hact.1 hv
    rcases Finset.mem_insert.mp hv1 with rfl | hv2
    · exact Finset.mem_insert_self _ _
    · rcases Finset.mem_insert.mp hv2 with rfl | hcd
      · exact Finset.mem_insert_of_mem (H.hq ▸ hkm ▸ Finset.mem_insert_self _ _)
      · have hnsM : sM ≠ some v := fun hsm =>
          (sub_upper_not_adj_any_p ctx hsmall (k := off + sz) (by omega)
            (sub_rightSlot_mem ctx pinL pinR (by omega) hsm)).1 (by rw [← hkm, ← H.hp]; exact (Finset.mem_filter.mp hv).2)
        have hnp : v ≠ F.pPrev := fun h => by
          have hd := (Finset.mem_filter.mp hv).2; rw [h, dist_self] at hd; norm_num at hd
        by_cases hnq : v = F.qPrev
        · exact Finset.mem_insert_of_mem (hnq ▸ H.hq ▸ hkm ▸ Finset.mem_insert_self _ _)
        · refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
          rw [hF'ch]
          refine Finset.mem_sdiff.mpr ⟨?_, fun h => by rcases mem_insOpt_se.mp h with h1 | h0; exact hnsM h1; exact Finset.notMem_empty _ h0⟩
          simp only [mem_insOpt_se]
          rcases Finset.mem_union.mp hcd with hcd1 | hsm
          · rcases Finset.mem_union.mp hcd1 with hc | hd
            · exact Or.inr (Or.inr (Or.inr hc))
            · rcases (mem_deferred (F := F)).mp hd with rfl | rfl | ht0 | hs0 | hr0 | hrn0
              · exact absurd rfl hnp
              · exact absurd rfl hnq
              · exact Or.inl ht0
              · exact Or.inr (Or.inl hs0)
              · exact Or.inr (Or.inr (Or.inl hr0))
              · rw [hrn] at hrn0; cases hrn0
          · rcases mem_insOpt_se.mp hsm with hsm | h0
            · exact absurd hsm hnsM
            · exact False.elim (Finset.notMem_empty _ h0)
  have hq_proc' : ∀ x ∈ F'.proc, dist x (ivQ C r (off + sz)) = 1 → x = F'.pM ∨ x ∈ F'.charged := by
    intro x hx hd; rw [hF'p] at hx
    have hnsM : sM ≠ some x := fun hsm => (hsM_spec x hsm).2.1 hx
    by_cases hxp : x = F.pPrev
    · exact Or.inl (hxp.trans hF'pM.symm)
    · right; rw [hF'ch]
      refine Finset.mem_sdiff.mpr ⟨?_, fun h => by rcases mem_insOpt_se.mp h with h1 | h0; exact hnsM h1; exact Finset.notMem_empty _ h0⟩
      simp only [mem_insOpt_se]
      by_cases hactx : runIsActive F x
      · rcases hactx with rfl | rfl | ht0
        · exact absurd rfl hxp
        · rw [H.hq, hkm, dist_self] at hd; norm_num at hd
        · exact Or.inl ht0
      · by_cases hxA : x ∈ anchor
        · by_cases hsz1 : sz = 1
          · exact Or.inr (Or.inr (Or.inr (W.hq0_anchor.2 x hxA (by simpa only [hsz1] using hd))))
          · exact False.elim ((hEsep.hq (off + sz) (by omega) (by omega)
              (by simpa only [hkm] using ctx.htri (sz - 1) (by omega)) x hxA).2 hd)
        · exact Or.inr (Or.inr (Or.inr (W.hclosed_ch x hx hactx hxA)))
  have hfut' : ∀ y ∈ runFutureSet C r E (off + sz), y ∉ F'.proc ∧ y ∉ F'.charged ∧ F'.sM ≠ some y := by
    intro y hy
    have hy0 : y ∈ runFutureSet C r E (off + (sz - 1) + 1) := by simpa only [hkm] using hy
    have hy_not_proc : y ∉ F'.proc := by
      rw [hF'p]; intro hx
      rcases ((mem_runFutureSet_iff C r E (off + sz)).mp hy).2 with ⟨j, hj1, hj2, rfl⟩ | ⟨j, hj1, hj2, rfl⟩
      · rcases H.hproc _ hx with hxA | ⟨i, hi, he | he⟩ | ⟨i, hi, hm, he⟩
        · exact (hEsep.hp j (by omega) hj2 _ hxA).1 rfl
        · by_cases hij : off + i + 1 + 1 = j
          · have hd := C.edge_dist_one (intVert C r (off + i + 1)); rw [intVert_next, hij] at hd
            change dist (ivP C r (off + i + 1)) (ivP C r j) = 1 at hd
            rw [he, dist_self] at hd; norm_num at hd
          · exact (interval_p_p_dist_gt_one C r (j₁ := off + i + 1) (j₂ := j) (by omega) (by omega)).2.2 he.symm
        · by_cases hij : off + i + 1 + 1 = j
          · have hd := (ivQ_dists C r (off + i + 1)).2; rw [hij, he, dist_self] at hd; norm_num at hd
          · exact (interval_p_q_dist_gt_one_left C r ctx.hT (j₁ := off + i + 1) (j₂ := j) (by omega) (by omega)).2.2 he.symm
        · exact (sub_merged_far_p ctx hsmall (k := i) (j := j) (by omega) (by omega) hm).2 he.symm
      · rcases H.hproc _ hx with hxA | ⟨i, hi, he | he⟩ | ⟨i, hi, hm, he⟩
        · exact (hEsep.hq j (by omega) hj2
            (by simpa only [isTriEdge, ivQ, next_intVert] using ((mem_runFutureSet_iff C r E (off + sz)).mp hy).1)
            _ hxA).1 rfl
        · exact (interval_p_q_dist_gt_one_right C r ctx.hT (j₁ := off + i + 1) (j₂ := j) (by omega) (by omega)).2.2 he.symm
        · by_cases hij : off + i + 1 + 1 = j
          · exact (ivQ_succ_dist_ge_one C r ctx.hT (j := off + i + 1) (by omega)).2 (by rw [hij]; exact he.symm)
          · exact (interval_q_q_dist_gt_one C r ctx.hT (j₁ := off + i + 1) (j₂ := j) (by omega) (by omega)).2.2 he.symm
        · exact (sub_merged_far_q ctx (k := i) (j := j) (by omega) (by omega) hm (by omega) (by omega)).2 he.symm
    have hy_not_U : ∀ i : Fin sz, y ∉ ctx.U i := fun i hUi => by
      rcases ((mem_runFutureSet_iff C r E (off + sz)).mp hy).2 with ⟨j, hj1, hj2, rfl⟩ | ⟨j, hj1, hj2, rfl⟩
      · exact (sub_upper_not_adj_any_p ctx hsmall (k := j) (by omega) hUi).2 rfl
      · exact sub_upper_ne_q ctx hsmall (by omega) hUi rfl
    refine ⟨hy_not_proc, fun hc => ?_, fun hsm => ?_⟩
    · rcases (hF'ch_mem y hc).1 with ht0 | hs0 | hr0 | hcF
      · obtain ⟨h2, hm, rfl⟩ := ht_prov y ht0
        have heq : off + sz - 1 = off + (sz - 2) + 1 := by omega
        have hm' : MergedAt C r (off + (sz - 2) + 1) := by rwa [← heq]
        have hmem := ctx.hmerge_L ⟨sz - 2, by omega⟩ (by dsimp only; omega) hm'
        dsimp only at hmem
        rw [← heq] at hmem
        exact hy_not_U ⟨sz - 2, by omega⟩ hmem
      · exact hy_not_U ⟨sz - 2, by omega⟩ (hsPrev_mem y hs0).2
      · exact hy_not_U ⟨sz - 1, by omega⟩ (hrCur_mem y hr0)
      · exact W.hfut_ch y hy0 hcF
    · rw [hF'sM] at hsm
      exact hy_not_U ⟨sz - 1, by omega⟩ (sub_rightSlot_mem ctx pinL pinR (by omega) hsm)
  have hwx' : ∀ y ∈ Wx, y ∉ F'.charged ∧ F'.sM ≠ some y := by
    intro y hy
    refine ⟨fun hc => ?_, fun hsm => ?_⟩
    · rcases (hF'ch_mem y hc).1 with ht0 | hs0 | hr0 | hcF
      · obtain ⟨h2, hm, rfl⟩ := ht_prov y ht0
        exact (hWx.ht _ hy (sz - 2) (by omega) (by simpa only [show off + (sz - 2) + 1 = off + sz - 1 by omega] using hm)).2
          (by simp [show off + (sz - 2) + 1 = off + sz - 1 by omega])
      · have hd := sub_upper_dist_q ctx (hsPrev_mem y hs0).2
        dsimp only at hd
        exact (hWx.hq y hy (off + (sz - 2) + 1) (by omega) (by omega) (ctx.htri (sz - 2) (by omega))).1 hd
      · have hd := sub_upper_dist_q ctx (hrCur_mem y hr0)
        dsimp only at hd
        exact (hWx.hq y hy (off + (sz - 1) + 1) (by omega) (by omega) (ctx.htri (sz - 1) (by omega))).1 hd
      · exact W.hWx_ch y hy hcF
    · rw [hF'sM] at hsm
      have hd := sub_upper_dist_q ctx (sub_rightSlot_mem ctx pinL pinR (by omega) hsm)
      dsimp only at hd
      exact (hWx.hq y hy (off + (sz - 1) + 1) (by omega) (by omega) (ctx.htri (sz - 1) (by omega))).1 hd
  have hU' : ∀ u ∈ U, u ∉ F'.proc ∧ u ∉ F'.charged ∧ F'.sM ≠ some u := by
    intro u hu
    refine ⟨fun hx => Finset.disjoint_left.mp W.hU_disj (hF'p ▸ hx) hu, fun hc => ?_, fun hsm => ?_⟩
    · rcases (hF'ch_mem u hc).1 with ht0 | hs0 | hr0 | hcF
      · exact Finset.disjoint_left.mp W.hU_def hu ((mem_deferred (F := F)).mpr (Or.inr (Or.inr (Or.inl ht0))))
      · exact Finset.disjoint_left.mp W.hU_def hu ((mem_deferred (F := F)).mpr (Or.inr (Or.inr (Or.inr (Or.inl hs0)))))
      · exact Finset.disjoint_left.mp W.hU_def hu ((mem_deferred (F := F)).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr0))))))
      · exact W.hU_ch u hu hcF
    · rw [hF'sM] at hsm
      exact hU.hupper u hu ⟨sz - 1, by omega⟩ (sub_rightSlot_mem ctx pinL pinR (by omega) hsm)
  exact ⟨F', hF'p, hF'pM.trans (H.hp.trans (by rw [hkm])), hF'qM.trans (by rw [H.hq, hkm]), hF'sM,
    by simpa only [hkm] using hcov', hcompl', hp_nbs', hq_proc', hfut', hwx', hU', hP'⟩

end SubStripEngine

/-! ### Axiom Audit of All Public Theorems -/

#print axioms clean_v10_ctrl_interior_win
#print axioms clean_v10_ctrl_table_run_win
#print axioms clean_v10_ctrl_open6_run_win
#print axioms clean_v10_exec_ctrl_std_winInv3
#print axioms clean_v10_exec_ctrl_m1In_winInv3
#print axioms clean_v10_exec_ctrl_open6
#print axioms clean_v10_refute_single_ctrl
#print axioms soundDP10Pre_bridgeMid5ToRun
#print axioms soundPool10Pre_bridgeMid5ToRun
#print axioms soundDP10Pre_bridgeMidNtToRun
#print axioms soundPool10Pre_bridgeMidNtToRun
#print axioms subRunReady_step_raw_win
#print axioms sub_v10_ctrl_run_win
#print axioms subSoundPool10Pre_of_poolLeBool
#print axioms sub_init_fromFrontier_win
#print axioms sub_init_fromM1_win
#print axioms sub_init_fromMid5_win
#print axioms sub_init_fromMidNt_win
#print axioms subRunWin_extract_std_winInv3
#print axioms subRunWin_extract_m1In_winInv3
#print axioms subRunWin_extract_endDefect_winInv3
#print axioms subRunWin_extract_open6

end Erdos1066.Lower19_72.OuterV10SubExec
