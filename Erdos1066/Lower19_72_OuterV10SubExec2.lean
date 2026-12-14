module

public import Erdos1066.Lower19_72_OuterV10SubExec
public import Erdos1066.Lower19_72_OuterV10ExecWin
public import Erdos1066.Lower19_72_OuterClassifyGeom

@[expose] public section

/-!
# V10 Exact `SubStripCtx` Execution Bridges for All 5 Non-Clean Sub-Strip Families

Companion module to `Erdos1066/Lower19_72_OuterV10SubExec.lean` implementing complete,
trajectory-indexed (`ctrl : ℕ → ℕ`), exact-`qExt`/`uS`/`uR` `WinInv3` execution and
single-interval refutation bridges for all 5 non-clean sub-strip families:

1. **Section 0 — Shared Window & Entry Separation Helpers:**
   `subRunWxSep_cleanWx`, `subRunWxSep_protectedWx`, `subLeftSlot_of_sharedEntry`,
   `subEntrySep_of_preBodyStd`, `subEntrySep_of_m1Out`, `subEntrySep_of_plainMid1`.
2. **Section 1 — Family (a) `A5` / `Ant`:**
   `a5_ant_v10_std_winInv3`, `a5_ant_v10_std_m1In_winInv3`, `a5_ant_v10_m1_winInv3`,
   `a5_ant_v10_m1_m1In_winInv3`, `a5_ant_v10_refute_single` (`D = 3` direct + `D ≥ 4`).
3. **Section 2 — Family (b) `m5e` / `mnte`:**
   `end_defect_v10_std_winInv3`, `end_defect_v10_m1_winInv3`, `end_defect_v10_refute_single`
   (`D = 3` direct + `D ≥ 4`, `ProtectedWx`).
4. **Section 3 — Family (c) `doubleEnd` (`E5_5`, `E5_nt`, `Ent_5`, `Ent_nt`):**
   `double_defect_v10_std_winInv3`, `double_defect_v10_m1_winInv3`, `double_defect_v10_refute_single`
   (all `k = 0, 1, 2, ≥ 3`, both `.std` and `.m1`).
5. **Section 4 — Family (d) `m5i` (`deg(u5) ≤ 5` budget & `deg(u5) = 6` hexagon):**
   `m5i_v10_exec_std_winInv3`, `m5i_v10_exec_m1In_winInv3`, `m5i_v10_refute_single`.
6. **Section 5 — Family (e) `mnti` (`L4 ≥ 0`, `R4 ≥ 0`, `mode_dispatch`):**
   `mnti_v10_exec_mode_winInv3`, `mnti_v10_exec_std_winInv3`, `mnti_v10_refute_single`.
-/

namespace Erdos1066.Lower19_72.OuterV10SubExec2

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

/-! ## Section 0: Shared Window & Entry Separation Helpers -/

section SharedHelpers

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}

private lemma cycShift_succ_se2 {K : ℕ} (hK : 0 < K) (r0 : Fin K) (m : ℕ) :
    cycShift hK r0 (m + 1) = cycNext hK (cycShift hK r0 m) := by
  ext; simp [cycShift, cycNext, Nat.add_assoc]

private lemma mem_cleanWx_iff_se2 {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
    {rule : RuleSpec} {t : ℕ} {y : Plane} :
    y ∈ cleanWx C nodeGeom r0 rule t ↔
      blockOf rule.la t + 1 < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length ∧
      y = C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t)
        (intLen C (cycShift (numIntervals_pos C) r0 t) + 1)) := by
  unfold cleanWx
  split_ifs with h
  · simp [h]
  · simp [h]

private lemma cleanWx_mem_futureSel_se2 {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
    {rule : RuleSpec} (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : ℕ} (ht : t < rule.nodes.length) {y : Plane}
    (hy : y ∈ cleanWx C nodeGeom r0 rule t) :
    y ∈ futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t) := by
  obtain ⟨hnext, rfl⟩ := mem_cleanWx_iff_se2.mp hy
  refine (mem_futureSelSet_iff C _ _ _ _).mpr
    ⟨C.mem_X _, blockOf rule.la t + 1, hnext, .p1, Nat.le_succ _, ?_⟩
  have heq : intVert C (cycShift (numIntervals_pos C) r0 t)
      (intLen C (cycShift (numIntervals_pos C) r0 t) + 1) =
      shiftVert C (winBaseIdx C r0 rule.la)
        (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1) + 1) := by
    rw [intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le,
      ← Nat.add_assoc, ← winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) ht]
  rw [heq]
  exact OuterChordApply.RightEndpoint.p1 (ruleWindowGeom_block_len_pos hg hnext)

private lemma sub_fut_mem_futureSel_se2 {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
    {rule : RuleSpec} (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {E m : ℕ} (hE : E ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    {v : Plane} (hv : v ∈ runFutureSet C (cycShift (numIntervals_pos C) r0 t) E m) :
    v ∈ futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t) := by
  have hb := OuterMidCorner.blockOf_lt_length nodeGeom ht
  obtain ⟨hvX, ⟨j, hj1, hj2, rfl⟩ | ⟨j, hj1, hj2, rfl⟩⟩ := (mem_runFutureSet_iff C _ E m).mp hv
  · by_cases hj1' : j = 1
    · subst hj1'
      refine (mem_futureSelSet_iff C _ _ _ _).mpr ⟨hvX, blockOf rule.la t, hb, .p1, le_rfl, ?_⟩
      show OuterChordApply.RightEndpoint C _ _ _ _ .p1 (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) 1))
      rw [intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le 1]
      exact OuterChordApply.RightEndpoint.p1 (ruleWindowGeom_block_len_pos hg hb)
    · exact (mem_futureSelSet_iff C _ _ _ _).mpr ⟨hvX, blockOf rule.la t, hb, .deep, le_rfl,
        interval_p_rightDeep hg ht hnm1 (j := j) (by omega) (by omega)⟩
  · have htri : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j) := by
      simpa only [isTriEdge, ivQ, next_intVert] using hvX
    exact (mem_futureSelSet_iff C _ _ _ _).mpr ⟨hvX, blockOf rule.la t, hb, .deep, le_rfl,
      interval_q_rightDeep hg ht hnm1 (j := j) (by omega) (by omega) htri⟩

private lemma sub_tApex_ang_le {r : Fin (numIntervals C)} {off sz : ℕ}
    (ctx : SubStripCtx C r off sz) {k : ℕ} (hk1 : k + 1 < sz)
    (hm : MergedAt C r (off + k + 1)) :
    walkAngle C (deg3Idx C r) (off + k + 1) - walkAngle C (deg3Idx C r) (off + k + 1 + 1) ≤
      Real.pi / 3 := by
  have hcl : CleanAt C r (off + k + 1) := by
    simpa only [show off + (k + 1) = off + k + 1 by omega] using ctx.hclean (k + 1) (by omega) hk1
  have hang := (cleanAt_conc_le_600_of_merged hcl hm.1 hm.2).2
  rwa [← pi_div_three_eq_ddeg, intConc_eq_walkAngle_sub] at hang

private lemma sub_tApex_leftDeep {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
    {rule : RuleSpec} (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    {off sz : ℕ} (ctx : SubStripCtx C (cycShift (numIntervals_pos C) r0 t) off sz)
    {k : ℕ} (hk1 : k + 1 < sz) (hm : MergedAt C (cycShift (numIntervals_pos C) r0 t) (off + k + 1)) :
    OuterChordApply.LeftEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'(OuterMidCorner.blockOf_lt_length nodeGeom ht))
      .deep (mergedApex C (cycShift (numIntervals_pos C) r0 t) (off + k + 1)) := by
  have hD := ctx.hM
  have hstep := winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) ht
  have hb := OuterMidCorner.blockOf_lt_length nodeGeom ht
  have htr1 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (off + k + 1)) :=
    ctx.htri k (by omega)
  have htr2 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (off + k + 1 + 1)) := by
    simpa only [show off + (k + 1) + 1 = off + k + 1 + 1 by omega] using ctx.htri (k + 1) hk1
  have hang := sub_tApex_ang_le ctx hk1 hm
  have hsh := fun a => intVert_eq_shiftVert (C := C) (r0 := r0) (la := rule.la) (k := rule.nodes.length) ht.le a
  have h1 : winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + (off + k + 1) + 1 =
      winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + (off + k + 1 + 1) := by omega
  have h2 : winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + (off + k + 1) + 2 =
      winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + (off + k + 1 + 2) := by omega
  have htr1' : isTriEdge M.X C (shiftVert C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + (off + k + 1))) := by
    rwa [← hsh]
  have htr2' : isTriEdge M.X C (shiftVert C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + (off + k + 1) + 1)) := by
    rw [h1, ← hsh]; exact htr2
  have hang' : walkAngle C (winBaseIdx C r0 rule.la)
        (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + (off + k + 1)) -
      walkAngle C (winBaseIdx C r0 rule.la)
        (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + (off + k + 1) + 1) ≤
      Real.pi / 3 := by
    have hs0 := shiftVert_winOffExt_blockOf C r0 (la := rule.la) (k := rule.nodes.length) ht.le
    have hw1 := walkAngle_shift_diff C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t)) (off + k + 1)
    have hw2 := walkAngle_shift_diff C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t)) (off + k + 1 + 1)
    rw [hs0] at hw1 hw2
    rw [h1]; linarith
  have heq : mergedApex C (cycShift (numIntervals_pos C) r0 t) (off + k + 1) =
      qInt (C.poly.v (shiftVert C (winBaseIdx C r0 rule.la)
          (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + (off + k + 1))))
        (C.poly.v (shiftVert C (winBaseIdx C r0 rule.la)
          (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + (off + k + 1) + 1))) +
      qInt (C.poly.v (shiftVert C (winBaseIdx C r0 rule.la)
          (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + (off + k + 1) + 1)))
        (C.poly.v (shiftVert C (winBaseIdx C r0 rule.la)
          (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + (off + k + 1) + 2))) -
      C.poly.v (shiftVert C (winBaseIdx C r0 rule.la)
        (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + (off + k + 1) + 1)) := by
    rw [h1, h2, ← hsh, ← hsh, ← hsh]
    unfold mergedApex ivQ ivP; rfl
  rw [heq]
  exact OuterChordApply.LeftEndpoint.tApex
    (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + (off + k + 1))
    (by rw [ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht]; exact hhasT)
    (Nat.le_add_right _ _) (by rw [hstep]; omega)
    (by rw [ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht]; exact (hg.hmatch t ht).1)
    (by rw [ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht]; exact hnm1)
    htr1' htr2' hang'

private lemma sub_tApex_rightDeep {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
    {rule : RuleSpec} (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    {off sz : ℕ} (ctx : SubStripCtx C (cycShift (numIntervals_pos C) r0 t) off sz)
    {k : ℕ} (hk1 : k + 1 < sz) (hm : MergedAt C (cycShift (numIntervals_pos C) r0 t) (off + k + 1)) :
    OuterChordApply.RightEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'(OuterMidCorner.blockOf_lt_length nodeGeom ht))
      .deep (mergedApex C (cycShift (numIntervals_pos C) r0 t) (off + k + 1)) := by
  have hD := ctx.hM
  have hstep := winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) ht
  have htr1 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (off + k + 1)) :=
    ctx.htri k (by omega)
  have htr2 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (off + k + 1 + 1)) := by
    simpa only [show off + (k + 1) + 1 = off + k + 1 + 1 by omega] using ctx.htri (k + 1) hk1
  have hang := sub_tApex_ang_le ctx hk1 hm
  have hsh := fun a => intVert_eq_shiftVert (C := C) (r0 := r0) (la := rule.la) (k := rule.nodes.length) ht.le a
  have h1 : winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + (off + k + 1) + 1 =
      winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + (off + k + 1 + 1) := by omega
  have h2 : winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + (off + k + 1) + 2 =
      winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + (off + k + 1 + 2) := by omega
  have htr1' : isTriEdge M.X C (shiftVert C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + (off + k + 1))) := by
    rwa [← hsh]
  have htr2' : isTriEdge M.X C (shiftVert C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + (off + k + 1) + 1)) := by
    rw [h1, ← hsh]; exact htr2
  have hang' : walkAngle C (winBaseIdx C r0 rule.la)
        (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + (off + k + 1)) -
      walkAngle C (winBaseIdx C r0 rule.la)
        (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + (off + k + 1) + 1) ≤
      Real.pi / 3 := by
    have hs0 := shiftVert_winOffExt_blockOf C r0 (la := rule.la) (k := rule.nodes.length) ht.le
    have hw1 := walkAngle_shift_diff C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t)) (off + k + 1)
    have hw2 := walkAngle_shift_diff C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t)) (off + k + 1 + 1)
    rw [hs0] at hw1 hw2
    rw [h1]; linarith
  have heq : mergedApex C (cycShift (numIntervals_pos C) r0 t) (off + k + 1) =
      qInt (C.poly.v (shiftVert C (winBaseIdx C r0 rule.la)
          (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + (off + k + 1))))
        (C.poly.v (shiftVert C (winBaseIdx C r0 rule.la)
          (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + (off + k + 1) + 1))) +
      qInt (C.poly.v (shiftVert C (winBaseIdx C r0 rule.la)
          (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + (off + k + 1) + 1)))
        (C.poly.v (shiftVert C (winBaseIdx C r0 rule.la)
          (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + (off + k + 1) + 2))) -
      C.poly.v (shiftVert C (winBaseIdx C r0 rule.la)
        (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + (off + k + 1) + 1)) := by
    rw [h1, h2, ← hsh, ← hsh, ← hsh]
    unfold mergedApex ivQ ivP; rfl
  rw [heq]
  exact OuterChordApply.RightEndpoint.tApex
    (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t) + (off + k + 1))
    (by rw [ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht]; exact hhasT)
    (by omega) (by rw [hstep]; omega)
    (by rw [ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht]; exact (hg.hmatch t ht).1)
    (by rw [ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht]; exact hnm1)
    htr1' htr2' hang'

/-- Universal `SubRunWxSep` for `cleanWx` on ANY `SubStripCtx` with `hasT = true`. -/
lemma subRunWxSep_cleanWx {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
    {rule : RuleSpec} (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    {off sz : ℕ} (ctx : SubStripCtx C (cycShift (numIntervals_pos C) r0 t) off sz) :
    SubRunWxSep C (cycShift (numIntervals_pos C) r0 t) ctx
      (intLen C (cycShift (numIntervals_pos C) r0 t)) (cleanWx C nodeGeom r0 rule t) := by
  let rt := cycShift (numIntervals_pos C) r0 t
  have hlen_rt : intLen C (cycShift (numIntervals_pos C) r0 t) = intLen C rt := rfl
  have hD := ctx.hM
  refine ⟨?_, ?_, ?_⟩
  · intro y hy j hj1 hj2
    by_cases hD0 : j = intLen C rt
    · subst hD0
      obtain ⟨_, rfl⟩ := mem_cleanWx_iff_se2.mp hy
      intro he
      have hd := C.edge_dist_one (intVert C rt (intLen C rt))
      rw [intVert_next] at hd
      change dist (ivP C rt (intLen C rt)) (C.poly.v (intVert C rt (intLen C rt + 1))) = 1 at hd
      rw [he, dist_self] at hd; exact zero_ne_one hd
    · by_cases hD1 : j + 1 = intLen C rt
      · obtain ⟨_, rfl⟩ := mem_cleanWx_iff_se2.mp hy
        intro he
        have hd : dist (C.poly.v (C.poly.prev (intVert C rt (intLen C rt))))
            (C.poly.v (C.poly.next (intVert C rt (intLen C rt)))) = 0 := by
          rw [show intLen C rt = j + 1 by omega, prev_intVert_succ, next_intVert]
          show dist (ivP C rt j) (C.poly.v (intVert C rt (j + 1 + 1))) = 0
          rw [show j + 1 + 1 = intLen C rt + 1 by omega, he, dist_self]
        have h1 : C.poly.v (C.poly.prev (intVert C rt (intLen C rt))) ≠
            C.poly.v (C.poly.next (intVert C rt (intLen C rt))) :=
          fun h => C.poly.prev_ne_next (intVert C rt (intLen C rt)) (C.poly.v_inj h)
        have hge := M.hX (C.mem_X _) (C.mem_X _) h1
        linarith
      · exact (OuterGeomDischarge.deep_cleanWx_sep hcf ht hnm1
          (interval_p_leftDeep hg ht hnm1 (j := j) (by omega)) hy).2.2
  · intro y hy j hj1 hj2 htri_j
    exact (OuterGeomDischarge.deep_cleanWx_sep hcf ht hnm1
      (interval_q_leftDeep hg ht hnm1 (j := j) (by omega) htri_j) hy).2
  · intro y hy k hk1 hm
    exact (OuterGeomDischarge.deep_cleanWx_sep hcf ht hnm1
      (sub_tApex_leftDeep hg ht hnm1 hhasT ctx hk1 hm) hy).2

/-- Universal `SubRunWxSep` for `ProtectedWx` on ANY `SubStripCtx` with `off + sz + 3 = intLen C r`. -/
lemma subRunWxSep_protectedWx {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
    {rule : RuleSpec} (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    {off sz : ℕ} (ctx : SubStripCtx C (cycShift (numIntervals_pos C) r0 t) off sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg)
    (hE_eq : off + sz + 3 = intLen C (cycShift (numIntervals_pos C) r0 t))
    (_htriB : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) (off + sz + 1))) :
    SubRunWxSep C (cycShift (numIntervals_pos C) r0 t) ctx (off + sz + 2)
      (ProtectedWx C nodeGeom r0 rule t (off + sz)) := by
  let rt := cycShift (numIntervals_pos C) r0 t
  have hlen_rt : intLen C (cycShift (numIntervals_pos C) r0 t) = intLen C rt := rfl
  have hclean_wx := subRunWxSep_cleanWx hg hcf ht hnm1 hhasT ctx
  refine ⟨?_, ?_, ?_⟩
  · intro y hy j hj1 hj2
    rcases Finset.mem_insert.mp hy with rfl | hy1
    · by_cases hje : j = off + sz + 2
      · subst hje; intro he
        have hd := C.edge_dist_one (intVert C rt (off + sz + 2)); rw [intVert_next] at hd
        change dist (ivP C rt (off + sz + 2)) (ivP C rt (off + sz + 3)) = 1 at hd
        rw [he, dist_self] at hd; exact zero_ne_one hd
      · exact (interval_p_p_dist_gt_one C rt (j₁ := j) (j₂ := off + sz + 3) (by omega) (by omega)).2.2
    · rcases Finset.mem_insert.mp hy1 with rfl | hyC
      · by_cases hje : j = off + sz + 2
        · subst hje; intro he
          have hd := (ivQ_dists C rt (off + sz + 2)).1; rw [he, dist_self] at hd; exact zero_ne_one hd
        · exact (interval_p_q_dist_gt_one_right C rt ctx.hT (j₁ := j) (j₂ := off + sz + 2) (by omega) (by omega)).2.2
      · exact hclean_wx.hp y hyC j hj1 (by omega)
  · intro y hy j hj1 hj2 htri_j
    rcases Finset.mem_insert.mp hy with rfl | hy1
    · have h := interval_p_q_dist_gt_one_left C rt ctx.hT (j₁ := j) (j₂ := off + sz + 3) (by omega) (by omega)
      exact ⟨h.2.1, h.2.2⟩
    · rcases Finset.mem_insert.mp hy1 with rfl | hyC
      · have h := interval_q_q_dist_gt_one C rt ctx.hT (j₁ := j) (j₂ := off + sz + 2) (by omega) (by omega)
        exact ⟨h.2.1, h.2.2⟩
      · exact hclean_wx.hq y hyC j hj1 (by omega) htri_j
  · intro y hy k hk1 hm
    rcases Finset.mem_insert.mp hy with rfl | hy1
    · exact sub_merged_far_p ctx hsmall (k := k) (j := off + sz + 3) hk1 (by omega) hm
    · rcases Finset.mem_insert.mp hy1 with rfl | hyC
      · exact sub_merged_far_q ctx (k := k) (j := off + sz + 2) hk1 (by omega) hm (by omega) (by omega)
      · exact hclean_wx.ht y hyC k hk1 hm

/-- Standard `SharedEntry` alignment at column `0` (`off = 0`): whenever `ctx.subColState 0 = .st2`,
any shared vertex `F.sCur = some u` equals `subLeftSlot ctx false pinR 0`. -/
lemma subLeftSlot_of_sharedEntry {r : Fin (numIntervals C)} {sz : ℕ}
    (ctx : SubStripCtx C r 0 sz) (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) (hsz : 1 ≤ sz)
    (pinR : Bool) {F : Frontier M} (hsh : SharedEntry C r F)
    (hst2 : ∀ u, F.sCur = some u → ctx.subColState 0 = .st2) :
    ∀ u, F.sCur = some u →
      ctx.U ⟨0, by omega⟩ = v10Upper C r 1 ∧ subLeftSlot ctx false pinR 0 = some u := by
  intro u hu
  have hst0 := hst2 u hu
  obtain ⟨hv2, hu_eq, _⟩ := hsh u hu
  have hc_sub := (ctx.sub_colState_st2_iff hsmall (by omega : 0 < sz)).mp hst0
  have hc_full : (v10Upper C r 1).card = 2 := by
    by_contra hne
    unfold v10ColState at hv2
    split_ifs at hv2
  have hU_eq : ctx.U ⟨0, by omega⟩ = v10Upper C r 1 :=
    Finset.eq_of_subset_of_card_le (ctx.hU_sub ⟨0, by omega⟩) (by rw [hc_sub, hc_full])
  refine ⟨hU_eq, ?_⟩
  have heff : subEffCol ctx false pinR 0 = .st2 := by
    unfold subEffCol; simp [hst0]
  simp only [subLeftSlot, heff, V10ColState.hasL, dite_eq_left (by omega : 0 < sz), ↓reduceIte, hu_eq]
  congr 1
  -- Uniqueness of the maximum-angle point in the 2-element upper set `ctx.U ⟨0, _⟩ = v10Upper C r 1`.
  have hne : (ctx.U ⟨0, by omega⟩).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨A, hA⟩ := ctx.subChosenSpan_exists ⟨0, by omega⟩ hne
  have hAp_eq : apexUpper C r 0 = ctx.U ⟨0, by omega⟩ := by
    rw [hU_eq, v10Upper_eq (by omega)]
    unfold apexUpper; rfl
  have hτ0_le : ctx.τ ⟨0, by omega⟩ ≤ intConc C r 0 := ctx.hτ_le ⟨0, by omega⟩
  have hτ1_le : ctx.τ ⟨1, by omega⟩ ≤ intConc C r 1 := ctx.hτ_le ⟨1, by omega⟩
  have hSpanNE : Nonempty (SpanUpperAngles C r 0) :=
    ⟨⟨A.s, A.l, A.aR, A.aL, hAp_eq ▸ A.hs, hAp_eq ▸ A.hl, A.hs_rep, A.hl_rep,
      by linarith [A.hR_lo], by linarith [A.hL_hi], by rw [hAp_eq]; exact A.gap⟩⟩
  set B : SpanUpperAngles C r 0 := Classical.choice hSpanNE
  have hL_sub : ctx.subLeftPoint 0 = A.l := by
    unfold SubStripCtx.subLeftPoint; rw [dite_eq_left (by omega : 0 < sz), hA]; rfl
  have hL_v10 : v10LeftPoint C r 1 = B.l := by
    unfold v10LeftPoint v10ChosenSpan; rw [dite_eq_left hSpanNE]; rfl
  rw [hL_sub, hL_v10]
  by_contra hne_l
  have hdot_self : ∀ θ : ℝ, dot2 (uVec θ) (uVec θ) = 1 := fun θ => by
    rw [dot2_uVec_eq_cos, sub_self, Real.cos_zero]
  have hA_gap : Real.pi / 3 ≤ A.aL - A.aR := by
    have hg := A.gap; rw [hc_sub] at hg; norm_num at hg; linarith
  have hB_gap : Real.pi / 3 ≤ B.aL - B.aR := by
    have hg := B.gap; rw [hAp_eq, hc_sub] at hg; norm_num at hg; linarith
  have hA_ne : A.s ≠ A.l := fun h => by
    have hrep := A.hs_rep.symm.trans (h.trans A.hl_rep)
    have hcos : Real.cos (A.aL - A.aR) = 1 := by
      have hu : uVec (walkAngle C (deg3Idx C r) 1 + A.aL) =
          uVec (walkAngle C (deg3Idx C r) 1 + A.aR) := add_left_cancel hrep.symm
      have hd := dot2_uVec_eq_cos (walkAngle C (deg3Idx C r) 1 + A.aL) (walkAngle C (deg3Idx C r) 1 + A.aR)
      rw [hu, hdot_self] at hd
      simpa only [show walkAngle C (deg3Idx C r) 1 + A.aL - (walkAngle C (deg3Idx C r) 1 + A.aR) = A.aL - A.aR by ring] using hd.symm
    have hlt : Real.cos (A.aL - A.aR) < Real.cos 0 :=
      Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_rfl, Real.pi_pos.le⟩)
        (Set.mem_Icc.mpr ⟨by linarith [Real.pi_pos], by linarith [A.hR0, A.hLpi]⟩) (by linarith [Real.pi_pos])
    rw [Real.cos_zero] at hlt; linarith
  have hA_set : ctx.U ⟨0, by omega⟩ = {A.s, A.l} :=
    (Finset.eq_of_subset_of_card_le (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl; exact A.hs; exact A.hl)
      (by rw [Finset.card_pair hA_ne, hc_sub])).symm
  have hB_inA : B.l ∈ ({A.s, A.l} : Finset Plane) ∧ B.s ∈ ({A.s, A.l} : Finset Plane) :=
    ⟨hA_set ▸ hAp_eq ▸ B.hl, hA_set ▸ hAp_eq ▸ B.hs⟩
  have hBl_eq : B.l = A.s := by
    rcases Finset.mem_insert.mp hB_inA.1 with h | h
    · exact h
    · exact absurd (Finset.mem_singleton.mp h).symm hne_l
  have hD := ctx.hM
  have hpsi0 := walkAngle_interval_mem_psi C r 0 (k := 0) (by simpa only [cycShift_zero] using (show 0 < intLen C r by omega))
  have hpsi2 := walkAngle_interval_mem_psi C r 0 (k := 2) (by simpa only [cycShift_zero] using (show 2 < intLen C r by omega))
  simp only [winOff, cycShift_zero, Nat.zero_add] at hpsi0 hpsi2
  have hic0 : intConc C r 0 = walkAngle C (deg3Idx C r) 0 - walkAngle C (deg3Idx C r) 1 :=
    intConc_eq_walkAngle_sub C r 0
  have hic1 : intConc C r 1 = walkAngle C (deg3Idx C r) 1 - walkAngle C (deg3Idx C r) 2 :=
    intConc_eq_walkAngle_sub C r 1
  have hB_ne : B.s ≠ B.l := fun h => by
    have hrep := B.hs_rep.symm.trans (h.trans B.hl_rep)
    have hcos : Real.cos (B.aL - B.aR) = 1 := by
      have hu : uVec (walkAngle C (deg3Idx C r) 1 + B.aL) =
          uVec (walkAngle C (deg3Idx C r) 1 + B.aR) := add_left_cancel hrep.symm
      have hd := dot2_uVec_eq_cos (walkAngle C (deg3Idx C r) 1 + B.aL) (walkAngle C (deg3Idx C r) 1 + B.aR)
      rw [hu, hdot_self] at hd
      simpa only [show walkAngle C (deg3Idx C r) 1 + B.aL - (walkAngle C (deg3Idx C r) 1 + B.aR) = B.aL - B.aR by ring] using hd.symm
    have hT := ctx.hT
    have hB_hi : B.aL - B.aR ≤ 7 * Real.pi / 6 := by linarith [B.hL_hi, B.hR_lo]
    by_cases hle : B.aL - B.aR ≤ Real.pi
    · have hlt := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_rfl, Real.pi_pos.le⟩)
        (Set.mem_Icc.mpr ⟨by linarith [Real.pi_pos], hle⟩) (by linarith [Real.pi_pos])
      rw [Real.cos_zero] at hlt; linarith
    · have hgt : Real.pi < B.aL - B.aR := not_le.mp hle
      have hlt := Real.strictAntiOn_cos (a := 0) (b := 2 * Real.pi - (B.aL - B.aR))
        (Set.mem_Icc.mpr ⟨le_rfl, Real.pi_pos.le⟩)
        (Set.mem_Icc.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩) (by linarith [Real.pi_pos])
      rw [Real.cos_zero, Real.cos_two_pi_sub] at hlt; linarith
  have hBs_eq : B.s = A.l := by
    rcases Finset.mem_insert.mp hB_inA.2 with h | h
    · exact absurd (h.trans hBl_eq.symm) hB_ne
    · exact Finset.mem_singleton.mp h
  have hu1 : uVec (walkAngle C (deg3Idx C r) 1 + A.aL) = uVec (walkAngle C (deg3Idx C r) 1 + B.aR) :=
    add_left_cancel (A.hl_rep.symm.trans (hBs_eq.symm.trans B.hs_rep))
  have hu2 : uVec (walkAngle C (deg3Idx C r) 1 + B.aL) = uVec (walkAngle C (deg3Idx C r) 1 + A.aR) :=
    add_left_cancel (B.hl_rep.symm.trans (hBl_eq.trans A.hs_rep))
  have hcos1 : Real.cos (A.aL - B.aR) = 1 := by
    have hd := dot2_uVec_eq_cos (walkAngle C (deg3Idx C r) 1 + A.aL) (walkAngle C (deg3Idx C r) 1 + B.aR)
    rw [hu1, hdot_self] at hd
    simpa only [show walkAngle C (deg3Idx C r) 1 + A.aL - (walkAngle C (deg3Idx C r) 1 + B.aR) = A.aL - B.aR by ring] using hd.symm
  have hcos2 : Real.cos (B.aL - A.aR) = 1 := by
    have hd := dot2_uVec_eq_cos (walkAngle C (deg3Idx C r) 1 + B.aL) (walkAngle C (deg3Idx C r) 1 + A.aR)
    rw [hu2, hdot_self] at hd
    simpa only [show walkAngle C (deg3Idx C r) 1 + B.aL - (walkAngle C (deg3Idx C r) 1 + A.aR) = B.aL - A.aR by ring] using hd.symm
  have hsin1 : Real.sin (A.aL - B.aR) = 0 := by nlinarith [Real.sin_sq_add_cos_sq (A.aL - B.aR)]
  have hsin2 : Real.sin (B.aL - A.aR) = 0 := by nlinarith [Real.sin_sq_add_cos_sq (B.aL - A.aR)]
  have hcosS : Real.cos ((A.aL - A.aR) + (B.aL - B.aR)) = 1 := by
    rw [show (A.aL - A.aR) + (B.aL - B.aR) = (A.aL - B.aR) + (B.aL - A.aR) by ring,
      Real.cos_add, hcos1, hcos2, hsin1, hsin2]; ring
  have hτ_sum : ctx.τ ⟨0, by omega⟩ + ctx.τ ⟨1, by omega⟩ < Real.pi / 3 := by
    have h01 : ctx.τ ⟨0, by omega⟩ + ctx.τ ⟨1, by omega⟩ ≤ ctx.subConc 0 (sz + 1) := by
      unfold SubStripCtx.subConc
      have hne01 : (⟨0, by omega⟩ : Fin (sz + 1)) ≠ ⟨1, by omega⟩ := by intro h; cases h
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg
        (s := ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (sz + 1)))) (t := Finset.univ)
        (f := fun j : Fin (sz + 1) => if 0 ≤ j.val ∧ j.val < 0 + (sz + 1) then ctx.τ j else 0)
        (Finset.subset_univ _) (fun j _ _ => by split_ifs; exact ctx.hτ_nn j; exact le_rfl)
      rw [Finset.sum_pair hne01] at hsub
      simpa only [Nat.zero_le, Nat.zero_add, true_and, show (0 : ℕ) < sz + 1 by omega,
        show (1 : ℕ) < sz + 1 by omega, ↓reduceIte] using hsub
    have hpi := pi_div_three_eq_ddeg
    linarith
  have hS_lo : 2 * Real.pi / 3 ≤ (A.aL - A.aR) + (B.aL - B.aR) := by linarith
  have hS_hi : (A.aL - A.aR) + (B.aL - B.aR) < 11 * Real.pi / 6 := by
    have hT := ctx.hT; linarith [A.hL_hi, A.hR_lo, B.hL_hi, B.hR_lo]
  by_cases hle : (A.aL - A.aR) + (B.aL - B.aR) ≤ Real.pi
  · have hlt := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_rfl, Real.pi_pos.le⟩)
      (Set.mem_Icc.mpr ⟨by linarith [Real.pi_pos], hle⟩) (by linarith [Real.pi_pos])
    rw [Real.cos_zero] at hlt; linarith
  · have hgt : Real.pi < (A.aL - A.aR) + (B.aL - B.aR) := not_le.mp hle
    have hlt := Real.strictAntiOn_cos (a := 0) (b := 2 * Real.pi - ((A.aL - A.aR) + (B.aL - B.aR)))
      (Set.mem_Icc.mpr ⟨le_rfl, Real.pi_pos.le⟩)
      (Set.mem_Icc.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩) (by linarith [Real.pi_pos])
    rw [Real.cos_zero, Real.cos_two_pi_sub] at hlt; linarith

/-- Universal `SubEntrySep` and initialization side-conditions from `PreBodyStd` at `off = 0`. -/
lemma subEntrySep_of_preBodyStd {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
    {rule : RuleSpec} (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    {sz E : ℕ} (ctx : SubStripCtx C (cycShift (numIntervals_pos C) r0 t) 0 sz)
    (hsz : 1 ≤ sz) (hE_lo : sz + 2 ≤ E) (hE_le : E ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (pinR : Bool) (htri0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) 0))
    {F : Frontier M} (hpre : PreBodyStd C nodeGeom r0 rule t F) :
    let rt := cycShift (numIntervals_pos C) r0 t
    SubEntrySep C rt E ctx false pinR F.proc ∧
    (OuterStepBridge.FrontierCov C F (intVert C rt 0)) ∧
    (ivP C rt 1 ∉ F.proc ∧ ∀ x ∈ F.proc, dist x (ivP C rt 1) = 1 → x = ivP C rt 0) ∧
    (ivQ C rt 1 ∉ F.proc ∧ ∀ x ∈ F.proc, dist x (ivQ C rt 1) ≠ 1) ∧
    (unitNbs M.X (ivP C rt 0) ⊆ insert (ivP C rt 1) (insert (ivQ C rt 0) (F.charged ∪ F.deferred))) ∧
    (∀ v ∈ runFutureSet C rt E 0, v ∉ F.charged) ∧
    (∀ y ∈ cleanWx C nodeGeom r0 rule t, y ∉ F.charged) ∧
    (F.qCur.isSome = true → F.qCur = some (ivQ C rt 0)) ∧
    (F.qCur.isSome = false →
      ivQ C rt 0 ∉ F.charged ∧
      (∀ x ∈ F.proc, dist x (ivQ C rt 0) = 1 → x = ivP C rt 0) ∧
      (∀ q, F.qCur = some q → False)) := by
  let rt := cycShift (numIntervals_pos C) r0 t
  have hlen_rt : intLen C (cycShift (numIntervals_pos C) r0 t) = intLen C rt := rfl
  have hb := OuterMidCorner.blockOf_lt_length nodeGeom ht
  have h0 : intVert C rt 0 = deg3Idx C rt := intVert_zero C rt
  have ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = true := by
    by_contra hne
    exact (hg.hmatch t ht).2.2.2.2.2.2.1 (Bool.eq_false_iff.mpr hne) hnm1 (h0 ▸ htri0)
  have hcov0 : OuterStepBridge.FrontierCov C F (intVert C rt 0) := by rw [h0]; exact hpre.hcov
  have hP1eq : ivP C rt 1 = C.poly.v (C.poly.next (deg3Idx C rt)) := by rw [← h0, next_intVert]
  have hQ0eq : ivQ C rt 0 = qInt (C.poly.v (deg3Idx C rt)) (C.poly.v (C.poly.next (deg3Idx C rt))) := by
    rw [← h0, next_intVert]
  have hp1_sep : ivP C rt 1 ∉ F.proc ∧ ∀ x ∈ F.proc, dist x (ivP C rt 1) = 1 → x = ivP C rt 0 := by
    have h1 := hpre.hpNext_fr
    refine ⟨by rw [hP1eq]; exact h1.1, fun x hx hd => ?_⟩
    have := h1.2.2 x hx (by rwa [← hP1eq])
    exact this.trans (by rw [hpre.hcov.hpCur, ← h0])
  have hq_deep : ∀ j, 1 ≤ j → j < E → isTriEdge M.X C (intVert C rt j) →
      ivQ C rt j ∉ F.proc ∧ ∀ x ∈ F.proc, x ≠ ivQ C rt j ∧ dist x (ivQ C rt j) ≠ 1 := by
    intro j hj1 hj2 htr
    have hd := hpre.hdeep hb (ivQ_mem_X C rt htr) (interval_q_rightDeep hg ht hnm1 hj1 (by omega) htr)
    exact ⟨fun hx => (hd.2 _ hx).2.2 rfl, fun x hx => ⟨(hd.2 x hx).2.2, (hd.2 x hx).2.1⟩⟩
  have hU_not_proc : ∀ (i : Fin sz) (u : Plane), u ∈ ctx.U i → u ∉ F.proc := fun i u hu hxp => by
    have hd := sub_upper_dist_q ctx hu
    have hq := (hq_deep (0 + i.val + 1) (by omega) (by omega) (ctx.htri i.val i.isLt)).2 u hxp
    exact hq.2 (by rw [dist_comm]; exact hd)
  have hEsep : SubEntrySep C rt E ctx false pinR F.proc := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro j hj1 hj2 x hx
      have hd := hpre.hdeep hb (C.mem_X _) (interval_p_rightDeep hg ht hnm1 (j := j) (by omega) (by omega))
      exact ⟨(hd.2 x hx).2.2, (hd.2 x hx).2.1⟩
    · intro j hj1 hj2 htr x hx
      exact (hq_deep j (by omega) hj2 htr).2 x hx
    · intro k hk1 hm x hx
      have hd := hpre.hdeep hb hm.1 (sub_tApex_rightDeep hg ht hnm1 hhasT ctx hk1 hm)
      exact (hd.2 x hx).2.1
    · intro u hu
      obtain ⟨i, _, hUi⟩ := sub_entryPending_upper ctx false pinR hu
      exact hU_not_proc i u hUi
    · intro u hu
      exact hU_not_proc ⟨0, by omega⟩ u (sub_leftSlot_mem ctx false pinR (by omega) hu)
  have hp0_nbs : unitNbs M.X (ivP C rt 0) ⊆ insert (ivP C rt 1) (insert (ivQ C rt 0) (F.charged ∪ F.deferred)) := by
    obtain ⟨-, -, -, -, hnb0⟩ := OuterClose.deg3_unitNbs_of_tri_out C (intVert C rt 0)
      (by rw [h0]; exact deg3Idx_deg C rt) htri0
    intro v hv; rw [hnb0, next_intVert] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hcov0.hpPrev_ch))
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hfut_ch : ∀ v ∈ runFutureSet C rt E 0, v ∉ F.charged := fun v hv hc =>
    Finset.disjoint_left.mp hpre.hdisj hc (sub_fut_mem_futureSel_se2 hg ht hnm1 hE_le hv)
  have hWx_ch : ∀ y ∈ cleanWx C nodeGeom r0 rule t, y ∉ F.charged := fun y hy hc =>
    Finset.disjoint_left.mp hpre.hdisj hc (cleanWx_mem_futureSel_se2 hg ht hy)
  have hq_true : F.qCur.isSome = true → F.qCur = some (ivQ C rt 0) := by
    intro hs
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨htin, hqe⟩ := hcov0.hq_tri q hq
    have h := (tri_deg3_shared_apex M.hX C (intVert C rt 0) (by rw [h0]; exact deg3Idx_deg C rt) htin htri0).1
    rw [next_intVert] at h
    rw [hq, hqe, h]
  have hq_false : F.qCur.isSome = false →
      ivQ C rt 0 ∉ F.charged ∧
      (∀ x ∈ F.proc, dist x (ivQ C rt 0) = 1 → x = ivP C rt 0) ∧
      (∀ q, F.qCur = some q → False) := by
    intro hf
    have hqn : F.qCur = none := Option.not_isSome_iff_eq_none.mp (by simp [hf])
    have hq0 := (hpre.hqNext_fr ht ht0).2 hqn
    refine ⟨by rw [hQ0eq]; exact hq0.1, fun x hx hd => ?_, fun q hq => by rw [hqn] at hq; cases hq⟩
    have := hq0.2 x hx (by rwa [← hQ0eq])
    exact this.trans (by rw [hpre.hcov.hpCur, ← h0])
  have htri1 : isTriEdge M.X C (intVert C rt 1) := by simpa only [Nat.zero_add] using ctx.htri 0 (by omega)
  exact ⟨hEsep, hcov0, hp1_sep, ⟨(hq_deep 1 le_rfl (by omega) htri1).1, fun x hx => ((hq_deep 1 le_rfl (by omega) htri1).2 x hx).2⟩,
    hp0_nbs, hfut_ch, hWx_ch, hq_true, hq_false⟩

private lemma leftEndpoint_p1_eq_se2 {i₀ : Fin C.poly.verts.length} {aLo aHi : ℕ} {b : GeomBlockSpec} {x : Plane}
    (hx : OuterChordApply.LeftEndpoint C i₀ aLo aHi b .p1 x) : x = C.poly.v (shiftVert C i₀ (aHi - 1)) := by
  cases hx; rfl

private lemma leftEndpoint_q0_eq_se2 {i₀ : Fin C.poly.verts.length} {aLo aHi : ℕ} {b : GeomBlockSpec} {x : Plane}
    (hx : OuterChordApply.LeftEndpoint C i₀ aLo aHi b .q0 x) :
    x = qInt (C.poly.v (shiftVert C i₀ (aHi - 1))) (C.poly.v (shiftVert C i₀ aHi)) ∧
    (b.tL = true ∨ b.isAnc = true) := by
  cases hx with | q0 _ htr => exact ⟨rfl, htr⟩

private lemma qLeft_sep_right_se2 {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t ≤ rule.nodes.length) (ht_pos : 0 < t)
    (hl1 : intLen C (cycShift (numIntervals_pos C) r0 (t - 1)) = 1)
    (hnt : ¬ isTriEdge M.X C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t - 1))))
    {q : Plane} (hb2 : 1 < blockOf rule.la t)
    (hbl2 : blockOf rule.la t - 2 < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length)
    (hxL : OuterChordApply.LeftEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t - 2))
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t - 1))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t - 2]'hbl2) .q0 q)
    {j : ℕ} (hj : j < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length)
    (hbj : blockOf rule.la t ≤ j) {kR : OuterChordApply.EndKind} (hkR : kR ≠ .q0) {y : Plane}
    (hy : OuterChordApply.RightEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length j)
      (winOffExt C r0 rule.la rule.nodes.length (j + 1))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[j]'hj) kR y) :
    1 < dist q y ∧ dist q y ≠ 1 ∧ q ≠ y := by
  set blocks := ruleBlocks nodeGeom rule.la rule.ra rule.nodes
  set i₀ := winBaseIdx C r0 rule.la
  set off := winOffExt C r0 rule.la rule.nodes.length
  set b := blockOf rule.la t
  set r := cycShift (numIntervals_pos C) r0 t
  set iCur := deg3Idx C r
  have hsh_b : shiftVert C i₀ (off b) = iCur := shiftVert_winOffExt_blockOf C r0 ht
  have hxL_idx : OuterChordApply.LeftEndpoint C i₀ (off (b - 2)) (off (b - 2 + 1)) (blocks[b - 2]'hbl2) .q0 q := by
    rwa [show b - 2 + 1 = b - 1 by omega]
  obtain ⟨i', hi', kL', _, hib', hxL', hmax'⟩ := leftEndpoint_max_rep hg (show b - 2 < b by omega) (by omega) hxL_idx
  have hi'_ne : i' ≠ b - 1 := by
    intro heq
    have hbm1_lt : b - 1 < blocks.length := by omega
    have hbm1_eq : blockOf rule.la (t - 1) = b - 1 := by
      by_cases h1 : rule.la = 1 <;> simp [b, blockOf, h1]; omega
    have hstep1 : off b = off (b - 1) + 1 := by
      have h1 := winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) (t := t - 1) (by omega)
      rwa [hbm1_eq, show b - 1 + 1 = b by omega, hl1] at h1
    have hxL'' : OuterChordApply.LeftEndpoint C i₀ (off (b - 1)) (off b) (blocks[b - 1]'hbm1_lt) kL' q := by
      subst heq; rwa [show b - 1 + 1 = b by omega] at hxL'
    cases hk' : kL' with
    | p1 =>
      rw [hk'] at hxL''
      have heq1 := leftEndpoint_p1_eq_se2 hxL''
      obtain ⟨heq2, _⟩ := leftEndpoint_q0_eq_se2 hxL
      have hpos2 : off (b - 2) + 1 ≤ off (b - 1) := by
        have := ruleWindowGeom_block_len_pos hg hbl2; rwa [show b - 2 + 1 = b - 1 by omega] at this
      have hd1 := (qInt_dists (C.edge_dist_one (shiftVert C i₀ (off (b - 1) - 1)))).2
      rw [shiftVert_next, show off (b - 1) - 1 + 1 = off (b - 1) by omega, ← heq2] at hd1
      rw [show off b - 1 = off (b - 1) by omega] at heq1
      rw [heq1, dist_self] at hd1; exact zero_ne_one hd1
    | q0 =>
      rw [hk'] at hxL''
      obtain ⟨_, htr⟩ := leftEndpoint_q0_eq_se2 hxL''
      have htr_in := ruleWindowGeom_tri_of_tL hg hbm1_lt htr
      dsimp only at htr_in
      rw [show b - 1 + 1 = b by omega, hsh_b] at htr_in
      have hprev_eq : C.poly.prev iCur = deg3Idx C (cycShift (numIntervals_pos C) r0 (t - 1)) := by
        dsimp only [iCur, r]
        have h1 := OuterClose.intLen_eq_one_next_eq C (cycShift (numIntervals_pos C) r0 (t - 1)) hl1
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
  have hnm : OuterChordApply.NonModeledPair blocks i' j kL' kR := by
    unfold OuterChordApply.NonModeledPair
    have hne_adj : j ≠ i' + 1 := by omega
    simp only [hne_adj, ↓reduceIte]
    split_ifs with h3
    · intro h; exact hkR h.2
    · exact ⟨fun hq => hmax' (by omega) hq, fun hq => absurd hq hkR⟩
  exact hcf (by omega) hj hxL' hy hnm

/-- Universal `SubEntrySep` and initialization side-conditions from `WinInv3 ... (.m1 Fm)` at `off = 0`. -/
lemma subEntrySep_of_m1Out {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
    {rule : RuleSpec} (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    {sz E : ℕ} (ctx : SubStripCtx C (cycShift (numIntervals_pos C) r0 t) 0 sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg)
    (hsz : 1 ≤ sz) (hE_lo : sz + 2 ≤ E) (hE_le : E ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (pinR : Bool) (htri0 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) 0))
    (hpinR_q0 : pinR = true → sz = 1 → (ctx.U ⟨0, by omega⟩).card = 1 →
      ∀ u ∈ ctx.U ⟨0, by omega⟩, dist (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) u ≠ 1)
    {Fm : M1OutFrontier M} {em_in : ℕ}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hinv : WinInv3 C nodeGeom r0 rule em_in t (.m1 Fm)) :
    let rt := cycShift (numIntervals_pos C) r0 t
    let anchor := insert (ivQ C rt 0) Fm.proc
    SubEntrySep C rt E ctx false pinR anchor ∧
    (OuterStepBridge.M1OutCov C Fm (intVert C rt 0)) ∧
    (OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) Fm.proc) ∧
    (∀ v ∈ runFutureSet C rt E 0, v ∉ Fm.charged) ∧
    (∀ y ∈ cleanWx C nodeGeom r0 rule t, y ∉ Fm.charged) ∧
    (ivP C rt 1 ∉ Fm.proc ∧ ∀ x ∈ Fm.proc, dist x (ivP C rt 1) = 1 → x = ivP C rt 0) ∧
    (ivQ C rt 0 ∉ Fm.proc ∧ ivQ C rt 0 ∉ Fm.charged ∧
      ∀ x ∈ Fm.proc, dist x (ivQ C rt 0) = 1 → x = ivP C rt 0 ∨ Fm.qLeft = some x) ∧
    (ivQ C rt 1 ∉ Fm.proc ∧ ∀ x ∈ Fm.proc, dist x (ivQ C rt 1) ≠ 1) ∧
    (∀ q, Fm.qLeft = some q →
      q ≠ ivP C rt 1 ∧ dist (ivP C rt 1) q ≠ 1 ∧ q ≠ ivQ C rt 0 ∧ q ≠ ivQ C rt 1 ∧
      dist (ivQ C rt 1) q ≠ 1 ∧ q ∉ subEntryPending ctx false pinR ∧
      (∀ u, subLeftSlot ctx false pinR 0 = some u → q ≠ u) ∧
      (∀ y ∈ cleanWx C nodeGeom r0 rule t, q ≠ y) ∧ q ∉ runFutureSet C rt E 1) ∧
    (∀ u ∈ subEntryPending ctx false pinR, dist (ivQ C rt 0) u ≠ 1) := by
  let rt := cycShift (numIntervals_pos C) r0 t
  have hlen_rt : intLen C (cycShift (numIntervals_pos C) r0 t) = intLen C rt := rfl
  have hD := ctx.hM
  have hb := OuterMidCorner.blockOf_lt_length nodeGeom ht
  have h0 : intVert C rt 0 = deg3Idx C rt := intVert_zero C rt
  have ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = true := by
    by_contra hne
    exact (hg.hmatch t ht).2.2.2.2.2.2.1 (Bool.eq_false_iff.mpr hne) hnm1 (h0 ▸ htri0)
  have hnot : ∀ Fmi, (JuncFrontier.m1 Fm : JuncFrontier M) ≠ .m1In Fmi := fun _ h => nomatch h
  have hdisj := hinv.h2.hinv.hch_disj hnot
  have hm := hinv.h2.hinv.hm1 Fm rfl
  have hcov0 : OuterStepBridge.M1OutCov C Fm (intVert C rt 0) := by rw [h0]; exact hcov.1
  have hown0 : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) Fm.proc :=
    ownedBefore_step_of_mem C hb hinv.h2.hinv.hown (fun _ => ⟨.deep, by
      rw [shiftVert_winOffExt_blockOf C r0 ht.le, ← h0]
      exact interval_p_leftDeep hg ht hnm1 (by omega)⟩)
  have hpN := winInv_pNext_fresh hg hcf ht.le hb hcov hinv.h2.hinv.hown
    (fun _ h => nomatch h)
    (fun Fm' hF => by cases hF; exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.2.1⟩) (fun _ h => nomatch h)
  have hqN := winInv_qNext_fresh hg hcf ht.le hb
    (Or.inl (by rw [ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht]; exact ht0))
    hcov hinv.h2.hinv.hown (fun _ h => nomatch h) (fun _ h => nomatch h)
    (fun Fm' hF => by cases hF; exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1⟩) (fun _ h => nomatch h)
  have hstep := winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) ht
  have hP1eq : ivP C rt 1 = C.poly.v (C.poly.next (deg3Idx C rt)) := by rw [← h0, next_intVert]
  have hQ0eq : ivQ C rt 0 = qInt (C.poly.v (deg3Idx C rt)) (C.poly.v (C.poly.next (deg3Idx C rt))) := by
    rw [← h0, next_intVert]
  have hQ0_fut : ivQ C rt 0 ∈ futureSelSet C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length) (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t) := by
    refine (mem_futureSelSet_iff C _ _ _ _).mpr ⟨ivQ_mem_X C rt htri0, _, hb, .q0, le_rfl, ?_⟩
    show OuterChordApply.RightEndpoint C _ _ _ _ .q0 (qInt (C.poly.v (intVert C rt 0)) (C.poly.v (intVert C rt 1)))
    rw [intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le 0,
      intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le 1]
    exact OuterChordApply.RightEndpoint.q0 (by rw [hstep]; omega)
      (Or.inl (by rw [ruleBlocks_getElem_blockOf nodeGeom rule.la rule.ra rule.nodes ht]; exact ht0))
  have hqsep : ∀ q, Fm.qLeft = some q →
      ∀ (j : ℕ) (hj : j < (ruleBlocks nodeGeom rule.la rule.ra rule.nodes).length),
        blockOf rule.la t ≤ j → ∀ (kR : OuterChordApply.EndKind), kR ≠ .q0 → ∀ (y : Plane),
        OuterChordApply.RightEndpoint C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length j)
          (winOffExt C r0 rule.la rule.nodes.length (j + 1))
          ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[j]'hj) kR y →
        1 < dist q y ∧ dist q y ≠ 1 ∧ q ≠ y := by
    intro q hq j hj hbj kR hkR y hy
    obtain ⟨hb2, hbl2, hxL⟩ := hm.2.2.2.2.1 q hq
    exact qLeft_sep_right_se2 hg hcf ht.le hm.1 hm.2.1 hm.2.2.1 hb2 hbl2 hxL hj hbj hkR hy
  have hq_deep : ∀ j, 1 ≤ j → j < E → isTriEdge M.X C (intVert C rt j) →
      ivQ C rt j ∉ Fm.proc ∧ ∀ x ∈ Fm.proc, x ≠ ivQ C rt j ∧ dist x (ivQ C rt j) ≠ 1 := by
    intro j hj1 hj2 htr
    have hd := winInv_deep_dist_gt_one hg hcf ht hnm1 hcov hinv.h2.hinv hnot (ivQ_mem_X C rt htr)
      (interval_q_rightDeep hg ht hnm1 hj1 (by omega) htr)
    exact ⟨fun hx => (hd.2 _ hx).2.2 rfl, fun x hx => ⟨(hd.2 x hx).2.2, (hd.2 x hx).2.1⟩⟩
  have hU_not_proc : ∀ (i : Fin sz) (u : Plane), u ∈ ctx.U i → u ∉ Fm.proc := fun i u hu hxp => by
    have hd := sub_upper_dist_q ctx hu
    have hq := (hq_deep (0 + i.val + 1) (by omega) (by omega) (ctx.htri i.val i.isLt)).2 u hxp
    exact hq.2 (by rw [dist_comm]; exact hd)
  have hU_not_q0 : ∀ (i : Fin sz) (u : Plane), u ∈ ctx.U i → u ≠ ivQ C rt 0 := fun i u hu he =>
    sub_upper_ne_q ctx hsmall (k := 0) (by omega) hu he.symm
  have hEsep : SubEntrySep C rt E ctx false pinR (insert (ivQ C rt 0) Fm.proc) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro j hj1 hj2 x hx
      rcases Finset.mem_insert.mp hx with rfl | hxF
      · have h := interval_p_q_dist_gt_one_left C rt ctx.hT (j₁ := 0) (j₂ := j) (by omega) (by omega)
        exact ⟨h.2.2, h.2.1⟩
      · have hd := winInv_deep_dist_gt_one hg hcf ht hnm1 hcov hinv.h2.hinv hnot (C.mem_X _)
          (interval_p_rightDeep hg ht hnm1 (j := j) (by omega) (by omega))
        exact ⟨(hd.2 x hxF).2.2, (hd.2 x hxF).2.1⟩
    · intro j hj1 hj2 htr x hx
      rcases Finset.mem_insert.mp hx with rfl | hxF
      · have h := interval_q_q_dist_gt_one C rt ctx.hT (j₁ := 0) (j₂ := j) (by omega) (by omega)
        exact ⟨h.2.2, h.2.1⟩
      · exact (hq_deep j (by omega) hj2 htr).2 x hxF
    · intro k hk1 hm' x hx
      rcases Finset.mem_insert.mp hx with rfl | hxF
      · rw [dist_comm]
        exact (sub_merged_far_q ctx (k := k) (j := 0) hk1 (by omega) hm' (by omega) (by omega)).1
      · have hd := winInv_deep_dist_gt_one hg hcf ht hnm1 hcov hinv.h2.hinv hnot hm'.1
          (sub_tApex_rightDeep hg ht hnm1 hhasT ctx hk1 hm')
        exact (hd.2 x hxF).2.1
    · intro u hu hmem
      obtain ⟨i, _, hUi⟩ := sub_entryPending_upper ctx false pinR hu
      rcases Finset.mem_insert.mp hmem with rfl | hxF
      · exact hU_not_q0 i _ hUi rfl
      · exact hU_not_proc i _ hUi hxF
    · intro u hu hmem
      have hUi := sub_leftSlot_mem ctx false pinR (by omega) hu
      rcases Finset.mem_insert.mp hmem with rfl | hxF
      · exact hU_not_q0 ⟨0, by omega⟩ _ hUi rfl
      · exact hU_not_proc ⟨0, by omega⟩ _ hUi hxF
  have hqL_sep : ∀ q, Fm.qLeft = some q →
      q ≠ ivP C rt 1 ∧ dist (ivP C rt 1) q ≠ 1 ∧ q ≠ ivQ C rt 0 ∧ q ≠ ivQ C rt 1 ∧
      dist (ivQ C rt 1) q ≠ 1 ∧ q ∉ subEntryPending ctx false pinR ∧
      (∀ u, subLeftSlot ctx false pinR 0 = some u → q ≠ u) ∧
      (∀ y ∈ cleanWx C nodeGeom r0 rule t, q ≠ y) ∧ q ∉ runFutureSet C rt E 1 := by
    intro q hq
    have hq_p1 : 1 < dist q (ivP C rt 1) ∧ dist q (ivP C rt 1) ≠ 1 ∧ q ≠ ivP C rt 1 := by
      have hR : OuterChordApply.RightEndpoint C (winBaseIdx C r0 rule.la)
          (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
          (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
          ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'hb) .p1 (ivP C rt 1) := by
        show OuterChordApply.RightEndpoint C _ _ _ _ .p1 (C.poly.v (intVert C rt 1))
        rw [intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le 1]
        exact OuterChordApply.RightEndpoint.p1 (ruleWindowGeom_block_len_pos hg hb)
      exact hqsep q hq _ hb le_rfl .p1 (by intro h; cases h) _ hR
    have htri1 : isTriEdge M.X C (intVert C rt 1) := by simpa only [Nat.zero_add] using ctx.htri 0 (by omega)
    have hq_q1 : 1 < dist q (ivQ C rt 1) ∧ dist q (ivQ C rt 1) ≠ 1 ∧ q ≠ ivQ C rt 1 :=
      hqsep q hq _ hb le_rfl .deep (by intro h; cases h) _
        (interval_q_rightDeep hg ht hnm1 (j := 1) le_rfl (by omega) htri1)
    have hq_not_U : ∀ i : Fin sz, q ∉ ctx.U i := fun i hqi => by
      have hd := sub_upper_dist_q ctx hqi
      have hsep := hqsep q hq _ hb le_rfl .deep (by intro h; cases h) _
        (interval_q_rightDeep hg ht hnm1 (j := 0 + i.val + 1) (by omega) (by omega) (ctx.htri i.val i.isLt))
      exact hsep.2.1 (by rw [dist_comm]; exact hd)
    refine ⟨hq_p1.2.2, by rw [dist_comm]; exact hq_p1.2.1,
      by rw [hQ0eq]; exact hqN.2.1 Fm rfl q hq, hq_q1.2.2, by rw [dist_comm]; exact hq_q1.2.1,
      fun hP => by obtain ⟨i, _, hUi⟩ := sub_entryPending_upper ctx false pinR hP; exact hq_not_U i hUi,
      fun u hu he => hq_not_U ⟨0, by omega⟩ (he ▸ sub_leftSlot_mem ctx false pinR (by omega) hu),
      fun y hy he => by
        obtain ⟨hnext, rfl⟩ := mem_cleanWx_iff_se2.mp hy
        have hR : OuterChordApply.RightEndpoint C (winBaseIdx C r0 rule.la)
            (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
            (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1 + 1))
            ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t + 1]'hnext) .p1
            (C.poly.v (intVert C rt (intLen C rt + 1))) := by
          rw [intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le,
            ← Nat.add_assoc, ← winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) ht]
          exact OuterChordApply.RightEndpoint.p1 (ruleWindowGeom_block_len_pos hg hnext)
        exact (hqsep q hq _ hnext (Nat.le_succ _) .p1 (by intro h; cases h) _ hR).2.2 he,
      fun hfut => by
        obtain ⟨hvX, ⟨j, hj1, hj2, he⟩ | ⟨j, hj1, hj2, he⟩⟩ := (mem_runFutureSet_iff C rt E 1).mp hfut
        · exact (hqsep q hq _ hb le_rfl .deep (by intro h; cases h) _
            (interval_p_rightDeep hg ht hnm1 (j := j) (by omega) (by omega))).2.2 he
        · have htr : isTriEdge M.X C (intVert C rt j) := by
            rw [he] at hvX; simpa only [isTriEdge, ivQ, next_intVert] using hvX
          exact (hqsep q hq _ hb le_rfl .deep (by intro h; cases h) _
            (interval_q_rightDeep hg ht hnm1 (j := j) (by omega) (by omega) htr)).2.2 he⟩
  have hpend_q0 : ∀ u ∈ subEntryPending ctx false pinR, dist (ivQ C rt 0) u ≠ 1 := by
    intro u hu hd
    obtain ⟨⟨iv, hiv⟩, hslot, hUi⟩ := sub_entryPending_upper ctx false pinR hu
    by_cases hi0 : iv = 0
    · subst hi0
      unfold subSlotSet at hslot
      have hslot' : subLeftSlot ctx false pinR 0 = some u ∨ subRightSlot ctx false pinR 0 = some u := by
        cases hL : subLeftSlot ctx false pinR 0 <;> cases hR : subRightSlot ctx false pinR 0 <;>
          simp [insOpt, hL, hR] at hslot
        · exact Or.inr (hslot ▸ rfl)
        · exact Or.inl (hslot ▸ rfl)
        · rcases hslot with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
      rcases hslot' with hsL | hsR
      · unfold subEntryPending at hu
        exact (Finset.mem_sdiff.mp hu).2 (by simp [insOpt, hsL])
      · by_cases hsz1 : sz = 1
        · cases hpr : pinR
          · exact sub_rightSlot_not_prev ctx hsmall false false (i := 0) (by omega)
              (fun _ => Or.inl rfl) (hpr ▸ hsR) (by simpa only [Nat.zero_add] using hd)
          · by_cases hc2 : (ctx.U ⟨0, hiv⟩).card = 2
            · exact sub_rightSlot_not_prev ctx hsmall false true (i := 0) (by omega)
                (fun _ => Or.inr hc2) (hpr ▸ hsR) (by simpa only [Nat.zero_add] using hd)
            · have hle2 := ctx.sub_col_card_le_two hsmall ⟨0, hiv⟩
              have hpos : 0 < (ctx.U ⟨0, hiv⟩).card := Finset.card_pos.mpr ⟨u, hUi⟩
              exact hpinR_q0 hpr hsz1 (by omega) u hUi hd
        · have hsR' : subRightSlot ctx false false 0 = some u := by
            have heq : subEffCol ctx false pinR 0 = subEffCol ctx false false 0 := by
              unfold subEffCol; simp [show ¬(1 = sz) by omega]
            simpa only [subRightSlot, heq] using hsR
          exact sub_rightSlot_not_prev ctx hsmall false false (i := 0) (by omega)
            (fun _ => Or.inl rfl) hsR' (by simpa only [Nat.zero_add] using hd)
    · have hfar := sub_upper_far_q_left ctx hsmall (i := ⟨iv, hiv⟩) (k := 0) (by dsimp only; omega) hUi
      exact hfar.2.1 hd
  refine ⟨hEsep, hcov0, hown0,
    fun v hv hc => Finset.disjoint_left.mp hdisj hc (sub_fut_mem_futureSel_se2 hg ht hnm1 hE_le hv),
    fun y hy hc => Finset.disjoint_left.mp hdisj hc (cleanWx_mem_futureSel_se2 hg ht hy),
    ⟨by rw [hP1eq]; exact hpN.1, fun x hx hd => by
      have := hpN.2.2 x hx (by rwa [← hP1eq])
      simpa only [ivP, intVert_zero] using this⟩,
    ⟨by rw [hQ0eq]; exact hqN.1,
      fun hc => Finset.disjoint_left.mp hdisj hc hQ0_fut,
      fun x hx hd => by
        rw [hQ0eq] at hd
        rcases hqN.2.2 rfl x hx hd with h | ⟨Fm2, hEq, hx'⟩
        · exact Or.inl (by simpa only [ivP, intVert_zero] using h)
        · cases hEq; exact Or.inr hx'⟩,
    ⟨(hq_deep 1 le_rfl (by omega) (by simpa only [Nat.zero_add] using ctx.htri 0 (by omega))).1,
      fun x hx => ((hq_deep 1 le_rfl (by omega) (by simpa only [Nat.zero_add] using ctx.htri 0 (by omega))).2 x hx).2⟩,
    hqL_sep, hpend_q0⟩

/-- Local endpoint `PlainW` witness for `plainWint C r0 t ∪ cleanWx C nodeGeom r0 rule t`. -/
private lemma endpoint_plainW_se2 {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
    {rule : RuleSpec} (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false) :
    OuterMidCorner.PlainW C r0 t (plainWint C r0 t ∪ cleanWx C nodeGeom r0 rule t) := by
  apply OuterMidCorner.plainW_of_future hg ht hnm1
  intro y hy k hk hd
  by_cases he : k + 2 = intLen C (cycShift (numIntervals_pos C) r0 t)
  · obtain ⟨_, hye⟩ := mem_cleanWx_iff_se2.mp hy
    have hh := dist_prev_next_ne_one C (intVert C (cycShift (numIntervals_pos C) r0 t) (k + 2))
    rw [show k + 2 = k + 1 + 1 by omega, prev_intVert_succ, next_intVert] at hh
    exact False.elim (hh (by simpa only [ivP, ← he, hye] using hd))
  · exact False.elim ((OuterGeomDischarge.deep_cleanWx_sep hcf ht hnm1
      (interval_p_leftDeep hg ht hnm1 (j := k + 1) (by omega)) hy).2.1 hd)

/-- Universal `SubEntrySep` and initialization side-conditions from `PlainMid ... 1 F1` at `off = 1`.
Works uniformly for both `A5`/`Ant` (`E = intLen`, `cleanWx`) and `doubleEnd` (`E = intLen - 1`, `ProtectedWx`). -/
lemma subEntrySep_of_plainMid1 {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
    {rule : RuleSpec} (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    {sz E : ℕ} (ctx : SubStripCtx C (cycShift (numIntervals_pos C) r0 t) 1 sz)
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg)
    (hsz : 1 ≤ sz) (hE_lo : 1 + sz + 2 ≤ E) (hE_le : E ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (htri1 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) 1))
    (htri_E : ∀ j, 2 ≤ j → j < E → isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    {B F1 : Frontier M}
    (hbase : OuterMntiExec.PlainBase C nodeGeom r0 rule t B)
    (hmid : OuterMidCorner.PlainMid C r0 t (plainWint C r0 t ∪ cleanWx C nodeGeom r0 rule t) B 1 F1) :
    let rt := cycShift (numIntervals_pos C) r0 t
    SubEntrySep C rt E ctx false false F1.proc ∧
    (ivP C rt 2 ∉ F1.proc ∧ ∀ x ∈ F1.proc, dist x (ivP C rt 2) = 1 → x = ivP C rt 1) ∧
    (ivQ C rt 2 ∉ F1.proc ∧ ∀ x ∈ F1.proc, dist x (ivQ C rt 2) ≠ 1) ∧
    (unitNbs M.X (ivP C rt 1) ⊆ insert (ivP C rt 2) (insert (ivQ C rt 1) (F1.charged ∪ F1.deferred))) ∧
    (∀ v ∈ runFutureSet C rt E 1, v ∉ F1.charged) ∧
    (∀ y ∈ cleanWx C nodeGeom r0 rule t, y ∉ F1.charged) ∧
    (ivQ C rt 1 ∉ F1.charged ∧
      (∀ x ∈ F1.proc, dist x (ivQ C rt 1) = 1 → x = ivP C rt 1) ∧
      (∀ q, F1.qCur = some q →
        q = ivQ C rt 0 ∧
        q ≠ ivP C rt 2 ∧ q ≠ ivQ C rt 2 ∧
        dist (ivP C rt 2) q ≠ 1 ∧ dist (ivQ C rt 2) q ≠ 1 ∧
        q ∉ subEntryPending ctx false false ∧
        (∀ u, subLeftSlot ctx false false 0 = some u → q ≠ u) ∧
        (∀ y ∈ cleanWx C nodeGeom r0 rule t, q ≠ y) ∧
        q ∉ runFutureSet C rt E 2)) := by
  let rt := cycShift (numIntervals_pos C) r0 t
  have hlen_rt : intLen C (cycShift (numIntervals_pos C) r0 t) = intLen C rt := rfl
  have hb := OuterMidCorner.blockOf_lt_length nodeGeom ht
  have hW := endpoint_plainW_se2 hg hcf ht hnm1
  have hD := ctx.hM
  obtain ⟨hp2np, _, hp2only, hqid, hqp2, hq1p, hnb1⟩ :=
    OuterMntiExec.plainB_step_core hg ht hnm1 hbase hW (k := 0) (by omega) hmid
      (fun _ _ => (ivQ_succ_dist_ge_one C rt ctx.hT (j := 0) (by omega)).2)
  have hq1_res := hq1p htri1
  have hp_deep : ∀ j, 3 ≤ j → j ≤ E →
      ∀ x ∈ F1.proc, x ≠ ivP C rt j ∧ dist x (ivP C rt j) ≠ 1 := by
    intro j hj1 hj2 x hx
    rcases hmid.hproc x hx with hxB | ⟨i, hi1, hi2, rfl⟩
    · have hd := hbase.hdeep hb (C.mem_X _) (interval_p_rightDeep hg ht hnm1 (j := j) (by omega) (by omega))
      exact ⟨(hd.2 x hxB).2.2, (hd.2 x hxB).2.1⟩
    · have hi : i = 1 := by omega
      subst hi
      have h := interval_p_p_dist_gt_one C rt (j₁ := 1) (j₂ := j) (by omega) (by omega)
      exact ⟨h.2.2, h.2.1⟩
  have hq_deep : ∀ j, 2 ≤ j → j < E →
      ivQ C rt j ∉ F1.proc ∧ ∀ x ∈ F1.proc, x ≠ ivQ C rt j ∧ dist x (ivQ C rt j) ≠ 1 := by
    intro j hj1 hj2
    have htr := htri_E j hj1 hj2
    have hsep : ∀ x ∈ F1.proc, x ≠ ivQ C rt j ∧ dist x (ivQ C rt j) ≠ 1 := fun x hx => by
      rcases hmid.hproc x hx with hxB | ⟨i, hi1, hi2, rfl⟩
      · have hd := hbase.hdeep hb (ivQ_mem_X C rt htr) (interval_q_rightDeep hg ht hnm1 (j := j) (by omega) (by omega) htr)
        exact ⟨(hd.2 x hxB).2.2, (hd.2 x hxB).2.1⟩
      · have hi : i = 1 := by omega
        subst hi
        have h := interval_p_q_dist_gt_one_right C rt ctx.hT (j₁ := 1) (j₂ := j) (by omega) (by omega)
        exact ⟨h.2.2, h.2.1⟩
    exact ⟨fun hx => (hsep _ hx).1 rfl, hsep⟩
  have hU_not_proc : ∀ (i : Fin sz) (u : Plane), u ∈ ctx.U i → u ∉ F1.proc := fun i u hu hxp => by
    have hd := sub_upper_dist_q ctx hu
    have hq := (hq_deep (1 + i.val + 1) (by omega) (by omega)).2 u hxp
    exact hq.2 (by rw [dist_comm]; exact hd)
  have hEsep : SubEntrySep C rt E ctx false false F1.proc := by
    refine ⟨hp_deep, fun j hj1 hj2 _ => (hq_deep j (by omega) hj2).2, ?_, ?_, ?_⟩
    · intro k hk1 hm x hx
      rcases hmid.hproc x hx with hxB | ⟨i, hi1, hi2, rfl⟩
      · have hd := hbase.hdeep hb hm.1 (sub_tApex_rightDeep hg ht hnm1 hhasT ctx hk1 hm)
        exact (hd.2 x hxB).2.1
      · have hi : i = 1 := by omega
        subst hi; rw [dist_comm]
        exact (sub_merged_far_p ctx hsmall (k := k) (j := 1) hk1 (by omega) hm).1
    · intro u hu
      obtain ⟨i, _, hUi⟩ := sub_entryPending_upper ctx false false hu
      exact hU_not_proc i u hUi
    · intro u hu
      exact hU_not_proc ⟨0, by omega⟩ u (sub_leftSlot_mem ctx false false (by omega) hu)
  have hW_ch_not : ∀ v, v ∈ plainWint C r0 t ∪ cleanWx C nodeGeom r0 rule t →
      v ∉ B.charged → v ≠ ivP C rt 0 → v ∉ F1.charged := by
    intro v hvW hvB hvp0 hvch
    rcases hmid.hch v hvch with hB | ⟨hqB, _⟩ | ⟨_, hnotW⟩ | ⟨i, hi, he⟩ | ⟨i, hi, _⟩
    · exact hvB hB
    · rw [hbase.hq_none] at hqB; cases hqB
    · exact hnotW hvW
    · have hi0 : i = 0 := by omega
      subst hi0; exact hvp0 he
    · omega
  have hfut_ch : ∀ v ∈ runFutureSet C rt E 1, v ∉ F1.charged := by
    intro v hv
    obtain ⟨hvX, ⟨j, hj1, hj2, rfl⟩ | ⟨j, hj1, hj2, rfl⟩⟩ := (mem_runFutureSet_iff C rt E 1).mp hv
    · apply hW_ch_not _ (Finset.mem_union_left _ (mem_plainWint.mpr (Or.inl ⟨j, by omega, rfl⟩)))
        (hbase.hdeep hb hvX (interval_p_rightDeep hg ht hnm1 (j := j) (by omega) (by omega))).1
        (interval_p_p_dist_gt_one C rt (j₁ := 0) (j₂ := j) (by omega) (by omega)).2.2.symm
    · have htr : isTriEdge M.X C (intVert C rt j) := by simpa only [isTriEdge, ivQ, next_intVert] using hvX
      apply hW_ch_not _ (Finset.mem_union_left _ (mem_plainWint.mpr (Or.inr ⟨j, by omega, htr, rfl⟩)))
        (hbase.hdeep hb hvX (interval_q_rightDeep hg ht hnm1 (j := j) (by omega) (by omega) htr)).1
        (interval_p_q_dist_gt_one_right C rt ctx.hT (j₁ := 0) (j₂ := j) (by omega) (by omega)).2.2.symm
  have hWx_ch : ∀ y ∈ cleanWx C nodeGeom r0 rule t, y ∉ F1.charged := by
    intro y hy hc
    obtain ⟨hnext, hye⟩ := mem_cleanWx_iff_se2.mp hy
    have hfut : y ∈ futureSelSet C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) := by
      refine (mem_futureSelSet_iff C _ _ _ _).mpr ⟨C.mem_X _ |> fun h => hye ▸ h, blockOf rule.la t + 1,
        hnext, .p1, by rw [OuterMidCorner.blockOf_succ], ?_⟩
      rw [hye, intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le,
        ← Nat.add_assoc, ← winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) ht]
      exact OuterChordApply.RightEndpoint.p1 (ruleWindowGeom_block_len_pos hg hnext)
    have hp0_ne : y ≠ ivP C rt 0 := fun h => by
      have hR := OuterGeomDischarge.deep_cleanWx_sep hcf ht hnm1
        (interval_p_leftDeep hg ht hnm1 (j := 1) (by omega)) hy
      have hd := C.edge_dist_one (intVert C rt 0); rw [intVert_next] at hd
      change dist (ivP C rt 0) (ivP C rt 1) = 1 at hd
      exact hR.2.1 (by rw [dist_comm]; rw [h]; exact hd)
    have hnotB : y ∉ B.charged := fun hB => by
      have hfut_next : ∀ z, z ∈ cleanWx C nodeGeom r0 rule t → z ∈ B.charged → False := fun z hz hBz => by
        obtain ⟨hn', hze⟩ := mem_cleanWx_iff_se2.mp hz
        have hstep := winOffExt_blockOf_succ C r0 (la := rule.la) (k := rule.nodes.length) ht
        have hdist : dist (C.poly.v (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1)))) z = 1 := by
          rw [hze, cycShift_succ_se2, ← intVert_last C rt]
          have := C.edge_dist_one (intVert C rt (intLen C rt)); rwa [intVert_next] at this
        exact hbase.hjunc z hBz (by
          refine (mem_futureSelSet_iff C _ _ _ _).mpr ⟨hze ▸ C.mem_X _, blockOf rule.la t + 1, hn', .p1,
            by rw [OuterMidCorner.blockOf_succ], ?_⟩
          rw [hze, intVert_eq_shiftVert (la := rule.la) (k := rule.nodes.length) ht.le, ← Nat.add_assoc, ← hstep]
          exact OuterChordApply.RightEndpoint.p1 (ruleWindowGeom_block_len_pos hg hn')) hdist
      exact hfut_next y hy hB
    exact hW_ch_not y (Finset.mem_union_right _ hy) hnotB hp0_ne hc
  refine ⟨hEsep,
    ⟨hp2np, fun x hx hd => (hp2only x hx hd).trans hmid.hcov.hpCur⟩,
    ⟨(hq_deep 2 le_rfl (by omega)).1, fun x hx => ((hq_deep 2 le_rfl (by omega)).2 x hx).2⟩,
    fun v hv => by
      rcases hnb1 v hv with rfl | ⟨_, rfl⟩ | hcd
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hcd),
    hfut_ch, hWx_ch,
    hq1_res.2.1,
    fun x hx hd => (hq1_res.2.2.2 x hx hd).trans hmid.hcov.hpCur,
    fun q hq => by
      obtain ⟨rfl, htr0⟩ := hqid q hq
      have hq0_q2 := interval_q_q_dist_gt_one C rt ctx.hT (j₁ := 0) (j₂ := 2) le_rfl (by omega)
      refine ⟨rfl, (hqp2 _ hq).1, hq0_q2.2.2, (hqp2 _ hq).2, by rw [dist_comm]; exact hq0_q2.2.1,
        fun hP => by
          obtain ⟨i, _, hUi⟩ := sub_entryPending_upper ctx false false hP
          exact sub_upper_ne_q ctx hsmall (k := 0) (by omega) hUi rfl,
        fun u hu he => sub_upper_ne_q ctx hsmall (k := 0) (by omega)
          (sub_leftSlot_mem ctx false false (by omega) hu) he,
        fun y hy he => (OuterGeomDischarge.deep_cleanWx_sep hcf ht hnm1
          (interval_q_leftDeep hg ht hnm1 (j := 0) (by omega) htr0) hy).2.2 he,
        fun hfut => by
          obtain ⟨_, ⟨j, hj1, hj2, he⟩ | ⟨j, hj1, hj2, he⟩⟩ := (mem_runFutureSet_iff C rt E 2).mp hfut
          · exact (interval_p_q_dist_gt_one_left C rt ctx.hT (j₁ := 0) (j₂ := j) (by omega) (by omega)).2.2 he
          · exact (interval_q_q_dist_gt_one C rt ctx.hT (j₁ := 0) (j₂ := j) (by omega) (by omega)).2.2 he⟩⟩

/-- Helper: first plain step at `p_0 → p_1` from `.std Fs`, returning `PlainBase` + `PlainMid 1` + `OwnedBefore` + `SoundPool13`. -/
private lemma sub_plain_step0_std {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
    {rule : RuleSpec} (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (et0 : Bool) (ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = et0)
    (hD : 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card ≤ 4 + (if et0 then 1 else 0))
    (htri1 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) 1))
    {Fs : Frontier M} {P : List DP13} {tL_in : Bool} {em_in : ℕ}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in (.std Fs))
    (hP : SoundPool13 Fs P) (hinv : WinInv3 C nodeGeom r0 rule em_in t (.std Fs))
    (hem_in : em_in ≠ 1 ∨ t = 0) :
    ∃ B F1 : Frontier M,
      F1.qCur.isSome = et0 ∧
      OuterMntiExec.PlainBase C nodeGeom r0 rule t B ∧
      OuterMidCorner.PlainMid C r0 t (plainWint C r0 t ∪ cleanWx C nodeGeom r0 rule t) B 1 F1 ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F1.proc ∧
      SoundPool13 F1 (poolStepPlain13 1 et0 tL_in (tL_in && et0)
        (poolPrepNonM1 tL_in et0 (t == 0) em_in P)) := by
  classical
  let rt := cycShift (numIntervals_pos C) r0 t
  have hlen_rt : intLen C (cycShift (numIntervals_pos C) r0 t) = intLen C rt := rfl
  obtain ⟨F, -, -, -, -, hs_ne1, hs_t0, hqF, -, hPF, hpre⟩ :=
    winInv3_prep_nonM1_std hg hcf ht hnm1 ht0.symm rfl hcov hP hinv
  have hsF : F.sCur = none := hem_in.elim hs_ne1 hs_t0
  let e : ℕ → Bool := fun k => decide (isTriEdge M.X C (intVert C rt k))
  have he : ∀ k, k < intLen C rt → (e k = true ↔ isTriEdge M.X C (intVert C rt k)) := fun k _ => by simp [e]
  have he0 : e 0 = et0 := by
    cases het : et0 with
    | false =>
      have hnt := (hg.hmatch t ht).2.2.2.2.2.2.1 (ht0.trans het) hnm1
      simpa only [intVert_zero, e, decide_eq_false_iff_not] using hnt
    | true =>
      have htr := (hg.hmatch t ht).2.2.2.2.2.1 (ht0.trans het)
      simpa only [intVert_zero, e, decide_eq_true_eq] using htr
  have he1 : e 1 = true := (he 1 (by omega)).mpr htri1
  obtain ⟨F1, hm, ho, hP1⟩ := OuterMidCorner.left_defect_step0_std hg ht hnm1 (by omega) hpre hPF hsF
    tL_in hqF (endpoint_plainW_se2 hg hcf ht hnm1) he 1
    (plainK_ext_le (hg.hT_bound t ht hnm1) he (k := 0) (by omega)
      (by rw [Nat.zero_add, he0, he1]; cases et0 <;> simpa using hdeg1))
  have hbase : ∃ B : Frontier M, OuterMntiExec.PlainBase C nodeGeom r0 rule t B ∧
      OuterMidCorner.PlainMid C r0 t (plainWint C r0 t ∪ cleanWx C nodeGeom r0 rule t) B 1 F1 := by
    cases het : et0 with
    | false => exact OuterV10Corners.plainBase_of_std_nt_prefix hg ht hnm1 (ht0.trans het) (by omega) hpre hm
    | true => exact OuterV10Corners.plainBase_of_std_tri_prefix hpre ((he 0 (by omega)).mp (he0.trans het)) hm
  obtain ⟨B, hb, hmB⟩ := hbase
  have hq1 : F1.qCur.isSome = et0 := by
    cases het : et0 with
    | false =>
      cases hh : F1.qCur with
      | none => rfl
      | some q =>
        have htr := (hm.hcov.hq_tri q hh).1; rw [prev_intVert_succ] at htr
        have hh0 := (he 0 (by omega)).mpr htr; rw [he0, het] at hh0; cases hh0
    | true =>
      rw [hm.hq_some 0 rfl ((he 0 (by omega)).mp (he0.trans het))]; rfl
  refine ⟨B, F1, hq1, hb, hmB, ?_, ?_⟩
  · simpa only [OuterMidCorner.blockOf_succ] using ho
  · simpa only [he0] using hP1

/-- Helper: first plain step at `p_0 → p_1` from `.m1 Fm` (both `et0 = true` via `poolStepA5FromM1`
and `et0 = false` via `ant_from_m1_prepare_exact` + `left_defect_step0_std`). -/
private lemma sub_plain_step0_m1 {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
    {rule : RuleSpec} (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (et0 : Bool) (ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = et0)
    (hD : 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card ≤ 4 + (if et0 then 1 else 0))
    (htri1 : isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) 1))
    {Fm : M1OutFrontier M} {P : List DP14} {em_in : ℕ}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P) (hinv : WinInv3 C nodeGeom r0 rule em_in t (.m1 Fm)) :
    ∃ B F1 : Frontier M,
      F1.qCur.isSome = et0 ∧
      OuterMntiExec.PlainBase C nodeGeom r0 rule t B ∧
      OuterMidCorner.PlainMid C r0 t (plainWint C r0 t ∪ cleanWx C nodeGeom r0 rule t) B 1 F1 ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F1.proc ∧
      SoundPool13 F1 (if et0 then poolStepA5FromM1 P
        else poolStepPlain13 1 false false false (DPEval.poolChargeXp13 1 (poolCloseM1NonTri P))) := by
  classical
  let rt := cycShift (numIntervals_pos C) r0 t
  have hlen_rt : intLen C (cycShift (numIntervals_pos C) r0 t) = intLen C rt := rfl
  cases het : et0 with
  | true =>
    have ht0' : (nodeGeom (rule.nodes[t]'ht)).t0 = true := ht0.trans het
    have htr0 : isTriEdge M.X C (intVert C rt 0) := by
      rw [intVert_zero]; exact (hg.hmatch t ht).2.2.2.2.2.1 ht0'
    obtain ⟨F1, hbase, hmid, ho, hP1⟩ := OuterV10Corners.a5_from_m1_plainMid_exact hg hcf ht hnm1 ht0'
      (by omega) hcov hP hinv.h2 (endpoint_plainW_se2 hg hcf ht hnm1) (by simpa [het] using hdeg1) htri1
    have hq1 : F1.qCur.isSome = true := by rw [hmid.hq_some 0 rfl htr0]; rfl
    exact ⟨_, F1, hq1, hbase, hmid, by simpa only [OuterMidCorner.blockOf_succ] using ho, by simpa using hP1⟩
  | false =>
    have ht0' : (nodeGeom (rule.nodes[t]'ht)).t0 = false := ht0.trans het
    have hnt0 : ¬ isTriEdge M.X C (intVert C rt 0) := by
      rw [intVert_zero]; exact (hg.hmatch t ht).2.2.2.2.2.2.1 ht0' hnm1
    obtain ⟨F0, hq0, hs0, hpre0, hPF0⟩ := OuterV10Corners.ant_from_m1_prepare_exact hg hcf ht hnm1 ht0' hcov hP hinv.h2
    let e : ℕ → Bool := fun k => decide (isTriEdge M.X C (intVert C rt k))
    have he : ∀ k, k < intLen C rt → (e k = true ↔ isTriEdge M.X C (intVert C rt k)) := fun k _ => by simp [e]
    have he0 : e 0 = false := by simp [e, hnt0]
    have he1 : e 1 = true := (he 1 (by omega)).mpr htri1
    obtain ⟨F1, hm, ho, hP1⟩ := OuterMidCorner.left_defect_step0_std hg ht hnm1 (by omega) hpre0 hPF0 hs0
      false (by rw [hq0]; rfl) (endpoint_plainW_se2 hg hcf ht hnm1) he 1
      (plainK_ext_le (hg.hT_bound t ht hnm1) he (k := 0) (by omega)
        (by rw [Nat.zero_add, he0, he1]; simpa [het] using hdeg1))
    obtain ⟨B, hb, hmB⟩ := OuterV10Corners.plainBase_of_std_nt_prefix hg ht hnm1 ht0' (by omega) hpre0 hm
    have hq1 : F1.qCur.isSome = false := by
      cases hh : F1.qCur with
      | none => rfl
      | some q =>
        have htr := (hm.hcov.hq_tri q hh).1; rw [prev_intVert_succ] at htr
        exact False.elim (hnt0 htr)
    exact ⟨B, F1, hq1, hb, hmB, by simpa only [OuterMidCorner.blockOf_succ] using ho, by simpa [he0] using hP1⟩

end SharedHelpers

/-! ## Section 1: Family (a) — `A5` / `Ant` (`D = 3` Direct & `D ≥ 4` Exact `SubStripCtx`) -/

section FamilyA5Ant

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}

/-- Shared `D ≥ 4` `A5`/`Ant` core after the first plain step `p_0 → p_1`, producing `SubRunReady`,
`SubRunWinInv`, `OwnedBefore`, and `AnchoredPrepay.SoundPool10Pre` at `k = sz - 1` (`off = 1, sz = D - 3`). -/
private lemma a5_ant_v10_plainMid_run {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
    {rule : RuleSpec} (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    (hD : 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (ctx : SubStripCtx C (cycShift (numIntervals_pos C) r0 t) 1 (intLen C (cycShift (numIntervals_pos C) r0 t) - 3))
    (hsmall : ctx.subConc 0 (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 + 1) < 600 * ddeg)
    (hU_eq : ∀ i : Fin (intLen C (cycShift (numIntervals_pos C) r0 t) - 3),
      ctx.U i = v10Upper C (cycShift (numIntervals_pos C) r0 t) (1 + i.val + 1))
    (hdeg2 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 2)).card = 4)
    (htri : ∀ k, 1 ≤ k → k < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) k))
    {B F1 : Frontier M} {P1 : List DP13}
    (hbase : OuterMntiExec.PlainBase C nodeGeom r0 rule t B)
    (hmid : OuterMidCorner.PlainMid C r0 t (plainWint C r0 t ∪ cleanWx C nodeGeom r0 rule t) B 1 F1)
    (hown1 : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F1.proc)
    (hP1 : SoundPool13 F1 P1)
    (T : FixPoolTable) (hT : T.closedOK = true) (ctrl : ℕ → ℕ)
    (hinit : poolLeBool DP10.leBool (T.poolAt (ctrl 0))
      (poolInitRunFromFrontier F1.qCur.isSome false (ctx.subColState 0).hasL (ctx.subColState 0).qExt P1) = true)
    (hstep : ∀ k < intLen C (cycShift (numIntervals_pos C) r0 t) - 4,
      (ctrl k, ctrl (k + 1),
        (ctx.subRawBranch k).params (ctx.subRawState k) (ctx.subColState (k + 1))) ∈ T.edges) :
    let rt := cycShift (numIntervals_pos C) r0 t
    let sz := intLen C rt - 3
    ∃ nextBase : Finset Plane, ∃ G : RunFrontier M,
      SubEntrySep C rt (intLen C rt) ctx false false F1.proc ∧
      SubRunWxSep C rt ctx (intLen C rt) (cleanWx C nodeGeom r0 rule t) ∧
      SubRunReady C rt ctx false false F1.proc nextBase (sz - 1) G ∧
      SubRunWinInv C rt ctx false false (intLen C rt) (sz - 1) (cleanWx C nodeGeom r0 rule t) ∅ F1.proc G ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) G.proc ∧
      AnchoredPrepay.SoundPool10Pre F1.proc (subEntryPending ctx false false) G nextBase
        (subActivePending ctx false false (sz - 1)) (T.poolAt (ctrl (sz - 1))) := by
  let rt := cycShift (numIntervals_pos C) r0 t
  have hlen_rt : intLen C (cycShift (numIntervals_pos C) r0 t) = intLen C rt := rfl
  let sz := intLen C rt - 3
  have hsz_eq : intLen C (cycShift (numIntervals_pos C) r0 t) - 3 = sz := rfl
  have hsz : 1 ≤ sz := by omega
  have hWx := subRunWxSep_cleanWx hg hcf ht hnm1 hhasT ctx
  have hU := subRunUSep_empty ctx (intLen C rt) (fun i _ => hU_eq i)
  obtain ⟨hEsep, hp2_sep, hq2_sep, hp1_nbs, hfut_ch, hWx_ch, hq1_nc, hq1_only, hq1_cur⟩ :=
    subEntrySep_of_plainMid1 hg hcf ht hnm1 hhasT ctx hsmall hsz (by omega) le_rfl
      (htri 1 le_rfl (by omega)) (fun j hj1 hj2 => htri j (by omega) hj2) hbase hmid
  have hWx0 : ∀ y ∈ cleanWx C nodeGeom r0 rule t, ivP C rt 1 ≠ y ∧ ivQ C rt 1 ≠ y := fun y hy =>
    ⟨(OuterGeomDischarge.deep_cleanWx_sep hcf ht hnm1
        (interval_p_leftDeep hg ht hnm1 (j := 1) (by omega)) hy).2.2,
     (OuterGeomDischarge.deep_cleanWx_sep hcf ht hnm1
        (interval_q_leftDeep hg ht hnm1 (j := 1) (by omega) (htri 1 le_rfl (by omega))) hy).2.2⟩
  obtain ⟨F2, hR0, hW0, hown2, hP2⟩ := sub_init_fromFrontier_win hg ht hnm1 ctx hsmall hsz false
    (E := intLen C rt) (by omega) le_rfl hU
    (by rw [hU_eq ⟨0, by omega⟩]; simp only [Nat.add_zero, Finset.sdiff_self, Finset.empty_subset])
    hWx0 (fun _ h => absurd h (Finset.notMem_empty _))
    (htri 1 le_rfl (by omega)) hdeg2 hmid.hcov hP1 hmid.hpre hown1 hp1_nbs hWx_ch hfut_ch
    ⟨Finset.disjoint_empty_right _, fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _)⟩
    (fun u hu => by rw [hmid.hs] at hu; cases hu) hp2_sep hq2_sep hEsep false (fun h => by cases h)
    (fun _ => ⟨hq1_nc, hq1_only, fun q hq => by
      obtain ⟨_, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hq1_cur q hq
      exact ⟨h1, h2, h3, h4, h5, h6, h7, fun _ h => absurd h (Finset.notMem_empty _), h8⟩⟩)
  have hP2' : AnchoredPrepay.SoundPool10Pre F1.proc (subEntryPending ctx false false) F2 F1.proc
      (subActivePending ctx false false 0) (T.poolAt (ctrl 0)) :=
    subSoundPool10Pre_of_poolLeBool (by simpa only [subEffCol_false] using hinit) hP2
  obtain ⟨nextBase, G, hRG, hWG, hownG, hPG⟩ :=
    sub_v10_ctrl_run_win hg ht hnm1 hhasT ctx hsmall (by simp) T hT ctrl (L := sz - 1) (by omega)
      (fun k hk => by
        simpa only [subEffRawState_false, subEffCol_false] using hstep k (by omega))
      hEsep hR0 hW0 hWx hU hown2 hP2'
  exact ⟨nextBase, G, hEsep, hWx, hRG, hWG, hownG, hPG⟩

/-- **Exact V10 `A5`/`Ant` Standard-Entry Execution into `WinInv3` (`std` exit, `D = 3` and `D ≥ 4`).**
Uses exact `qExt ∈ {0, 1}`, exact `uS`/`uR`, exact `ctx.subRawBranch`, and arbitrary trajectory
controller `ctrl : ℕ → ℕ`. Supports both `em_out = 0` and `em_out = 1` (`leave_s`). -/
theorem a5_ant_v10_std_winInv3 {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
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
    {Fs : Frontier M} {P : List DP13} {tL_in : Bool} {em_in : ℕ}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in (.std Fs))
    (hP : SoundPool13 Fs P) (hinv : WinInv3 C nodeGeom r0 rule em_in t (.std Fs))
    (hem_in : em_in ≠ 1 ∨ t = 0)
    (P_out : List DP13) {em_out : ℕ} (hem2 : em_out ≠ 2) (leave_s : Bool)
    (hD3 : intLen C (cycShift (numIntervals_pos C) r0 t) = 3 →
      em_out = 0 ∧
      poolLeBool DP13.leBool P_out
        (poolStepPlain13 0 true true false
          (poolStepPlain13 0 true et0 false
            (poolStepPlain13 1 et0 tL_in (tL_in && et0)
              (poolPrepNonM1 tL_in et0 (t == 0) em_in P)))) = true)
    (hD4 : 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) →
      let rt := cycShift (numIntervals_pos C) r0 t
      let sz := intLen C rt - 3
      ∃ (ctx : SubStripCtx C rt 1 sz) (T : FixPoolTable) (ctrl : ℕ → ℕ),
        ctx.subConc 0 (sz + 1) < 600 * ddeg ∧
        (∀ i : Fin sz, ctx.U i = v10Upper C rt (1 + i.val + 1)) ∧
        T.closedOK = true ∧
        poolLeBool DP10.leBool (T.poolAt (ctrl 0))
          (poolInitRunFromFrontier et0 false (ctx.subColState 0).hasL (ctx.subColState 0).qExt
            (poolStepPlain13 1 et0 tL_in (tL_in && et0)
              (poolPrepNonM1 tL_in et0 (t == 0) em_in P))) = true ∧
        (∀ k < sz - 1,
          (ctrl k, ctrl (k + 1),
            (ctx.subRawBranch k).params (ctx.subRawState k) (ctx.subColState (k + 1))) ∈ T.edges) ∧
        (em_out ≠ 1 → leave_s = false ∨ subRightSlot ctx false false (sz - 1) = none) ∧
        (em_out = 1 → t + 1 < rule.nodes.length → leave_s = true →
          ∀ sm, subRightSlot ctx false false (sz - 1) = some sm →
            let r1 := cycShift (numIntervals_pos C) r0 (t + 1)
            v10ColState C r1 1 = .st2 ∧ sm = v10LeftPoint C r1 1 ∧ dist (ivQ C r1 2) sm ≠ 1) ∧
        (let s := ctx.subRawState (sz - 1)
         poolLeBool DP13.leBool P_out
          (poolExtractRunToFrontier (decide (2 ≤ sz)) s.prevPrev.hasR s.prev.hasR s.prev.hasL
            s.merged false leave_s 0 (T.poolAt (ctrl (sz - 1)))) = true)) :
    ∃ G : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std G) ∧
      SoundJuncPool (.std G) (.std P_out) ∧
      WinInv3 C nodeGeom r0 rule em_out (t + 1) (.std G) := by
  let rt := cycShift (numIntervals_pos C) r0 t
  have hlen_rt : intLen C (cycShift (numIntervals_pos C) r0 t) = intLen C rt := rfl
  by_cases h3 : intLen C rt = 3
  · obtain ⟨hem0, hle3⟩ := hD3 h3
    subst hem0
    obtain ⟨F, -, -, -, -, hs_ne1, hs_t0, hqF, -, hPF, hpre⟩ :=
      winInv3_prep_nonM1_std hg hcf ht hnm1 ht0.symm rfl hcov hP hinv
    have hsF : F.sCur = none := hem_in.elim hs_ne1 hs_t0
    let e : ℕ → Bool := fun k => if k = 0 then et0 else true
    have he : ∀ k, k < 3 → (e k = true ↔ isTriEdge M.X C (intVert C rt k)) := by
      intro k hk
      by_cases hk0 : k = 0
      · subst hk0; simp only [e, ite_true]
        cases het : et0 with
        | false =>
          have hnt := (hg.hmatch t ht).2.2.2.2.2.2.1 (ht0.trans het) hnm1
          exact iff_of_false (by decide) (by simpa only [intVert_zero] using hnt)
        | true =>
          have htr := (hg.hmatch t ht).2.2.2.2.2.1 (ht0.trans het)
          exact iff_of_true rfl (by simpa only [intVert_zero] using htr)
      · simp only [e, hk0, ite_false]; exact iff_of_true trivial (htri k (by omega) (by omega))
    obtain ⟨G, hGcov, hGP, hGinv2⟩ := OuterV10Corners.endpoint_three_std_exact hg hcf ht hnm1 h3
      hpre hPF hsF e he 1 0
      (by cases et0 <;> simpa [e] using hdeg1)
      (by have := hdeg_clean 2 le_rfl (by omega); simp [e]; omega)
    have hGP' : SoundJuncPool (.std G) (.std P_out) :=
      SoundPool13.of_poolLeBool (by
        simp only [e, hqF, ite_true, show (2 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 0 by decide, ite_false]
        exact hle3) hGP
    exact ⟨G, by simpa [e] using hGcov, hGP',
      winInv3_of_winInv2_em_ne1 (by decide) hGinv2⟩
  · have h4 : 4 ≤ intLen C rt := by omega
    obtain ⟨ctx, T, ctrl, hsmall, hU_eq, hTok, hinit, hstep, hem1, hsh, hexit⟩ := hD4 h4
    obtain ⟨B, F1, hq1, hbase, hmid, hown1, hP1⟩ :=
      sub_plain_step0_std hg hcf ht hnm1 et0 ht0 h4 hdeg1 (htri 1 le_rfl (by omega)) hcov hP hinv hem_in
    obtain ⟨_, G, hEsep, hWx, hRG, hWG, hownG, hPG⟩ :=
      a5_ant_v10_plainMid_run hg hcf ht hnm1 hhasT h4 ctx hsmall hU_eq
        (hdeg_clean 2 le_rfl (by omega)) htri hbase hmid hown1 hP1 T hTok ctrl
        (by rw [hq1]; exact hinit) hstep
    obtain ⟨F', hF'cov, hF'P, hF'inv⟩ :=
      subRunWin_extract_std_winInv3 hg hcf ht hnm1 ctx hsmall (by omega) false (by omega)
        (hdeg_clean (1 + (intLen C rt - 3) + 1) (by omega) (by omega))
        (htri (1 + (intLen C rt - 3) + 1) (by omega) (by omega))
        hEsep hWx hRG hWG hownG hPG leave_s hem2 hem1 hsh
    exact ⟨F', hF'cov, SoundPool13.of_poolLeBool (by simpa only [subEffRawState_false] using hexit) hF'P, hF'inv⟩

/-- **Exact V10 `A5`/`Ant` Standard-Entry Execution into `M1In` (`WinInv3`, `em_out = 2`, `D ≥ 4`).** -/
theorem a5_ant_v10_std_m1In_winInv3 {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
    {rule : RuleSpec} (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    (ht1 : t + 1 < rule.nodes.length) (hm1_next : (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true)
    (et0 : Bool) (ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = et0)
    (hD : 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card ≤ 4 + (if et0 then 1 else 0))
    (hdeg_clean : ∀ k, 2 ≤ k → k < intLen C (cycShift (numIntervals_pos C) r0 t) →
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) k)).card = 4)
    (htri : ∀ k, 1 ≤ k → k < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) k))
    {Fs : Frontier M} {P : List DP13} {tL_in : Bool} {em_in : ℕ}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in (.std Fs))
    (hP : SoundPool13 Fs P) (hinv : WinInv3 C nodeGeom r0 rule em_in t (.std Fs))
    (hem_in : em_in ≠ 1 ∨ t = 0)
    (ctx : SubStripCtx C (cycShift (numIntervals_pos C) r0 t) 1 (intLen C (cycShift (numIntervals_pos C) r0 t) - 3))
    (hsmall : ctx.subConc 0 (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 + 1) < 600 * ddeg)
    (hU_eq : ∀ i : Fin (intLen C (cycShift (numIntervals_pos C) r0 t) - 3),
      ctx.U i = v10Upper C (cycShift (numIntervals_pos C) r0 t) (1 + i.val + 1))
    (T : FixPoolTable) (hT : T.closedOK = true) (ctrl : ℕ → ℕ)
    (hinit : poolLeBool DP10.leBool (T.poolAt (ctrl 0))
      (poolInitRunFromFrontier et0 false (ctx.subColState 0).hasL (ctx.subColState 0).qExt
        (poolStepPlain13 1 et0 tL_in (tL_in && et0)
          (poolPrepNonM1 tL_in et0 (t == 0) em_in P))) = true)
    (hstep : ∀ k < intLen C (cycShift (numIntervals_pos C) r0 t) - 4,
      (ctrl k, ctrl (k + 1),
        (ctx.subRawBranch k).params (ctx.subRawState k) (ctx.subColState (k + 1))) ∈ T.edges)
    (hqB_ext : let rt := cycShift (numIntervals_pos C) r0 t; let sz := intLen C rt - 3
      (unitNbs M.X (ivQ C rt (1 + sz + 1)) \
        {ivP C rt (1 + sz + 1), ivP C rt (1 + sz + 2), ivQ C rt (1 + sz)}).card ≤ 2 ∧
      (∀ sm, subRightSlot ctx false false (sz - 1) = some sm →
        dist (ivQ C rt (1 + sz + 1)) sm = 1 ∨ sz = 1 ∨
        ¬ MergedAt C rt (1 + sz - 1) ∨ dist (mergedApex C rt (1 + sz - 1)) sm ≠ 1))
    (P_out : List DP13)
    (hexit : let sz := intLen C (cycShift (numIntervals_pos C) r0 t) - 3
      let s := ctx.subRawState (sz - 1)
      poolLeBool DP13.leBool P_out
        (poolExtractRunToM1In (decide (2 ≤ sz)) s.prevPrev.hasR s.prev.hasR s.prev.hasL
          s.merged false (T.poolAt (ctrl (sz - 1)))) = true) :
    ∃ Fmi' : M1InFrontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In Fmi') ∧
      SoundJuncPool (.m1In Fmi') (.std P_out) ∧
      WinInv3 C nodeGeom r0 rule 2 (t + 1) (.m1In Fmi') := by
  let rt := cycShift (numIntervals_pos C) r0 t
  have hlen_rt : intLen C (cycShift (numIntervals_pos C) r0 t) = intLen C rt := rfl
  obtain ⟨B, F1, hq1, hbase, hmid, hown1, hP1⟩ :=
    sub_plain_step0_std hg hcf ht hnm1 et0 ht0 hD hdeg1 (htri 1 le_rfl (by omega)) hcov hP hinv hem_in
  obtain ⟨_, G, hEsep, hWx, hRG, hWG, hownG, hPG⟩ :=
    a5_ant_v10_plainMid_run hg hcf ht hnm1 hhasT hD ctx hsmall hU_eq
      (hdeg_clean 2 le_rfl (by omega)) htri hbase hmid hown1 hP1 T hT ctrl
      (by rw [hq1]; exact hinit) hstep
  obtain ⟨Fmi', hFcov, hFP, hFinv⟩ :=
    subRunWin_extract_m1In_winInv3 hg ht hnm1 ht1 hm1_next ctx hsmall (by omega) false (by omega)
      (hdeg_clean (1 + (intLen C rt - 3) + 1) (by omega) (by omega))
      (htri (1 + (intLen C rt - 3) + 1) (by omega) (by omega))
      hEsep hWx hRG hWG hownG hPG (fun _ h => by cases h) false (fun h => by cases h) (fun _ => hqB_ext)
  exact ⟨Fmi', hFcov, SoundPoolM1In.of_poolLeBool (by simpa only [subEffRawState_false] using hexit) hFP, hFinv⟩

/-- **Exact V10 `A5`/`Ant` M1-Entry Execution into `WinInv3` (`std` exit, `D = 3` and `D ≥ 4`).**
Handles BOTH `et0 = true` (`A5`, `poolStepA5FromM1`) and `et0 = false` (`Ant`, `poolCloseM1NonTri` +
`poolChargeXp13 1` + `poolStepPlain13`). -/
theorem a5_ant_v10_m1_winInv3 {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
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
    {Fm : M1OutFrontier M} {P : List DP14} {em_in : ℕ}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P) (hinv : WinInv3 C nodeGeom r0 rule em_in t (.m1 Fm))
    (P_out : List DP13) {em_out : ℕ} (hem2 : em_out ≠ 2) (leave_s : Bool)
    (hD3 : intLen C (cycShift (numIntervals_pos C) r0 t) = 3 →
      em_out = 0 ∧
      poolLeBool DP13.leBool P_out
        (if et0 then
          poolStepPlain13 0 true true false (poolStepPlain13 0 true true false (poolStepA5FromM1 P))
         else
          poolStepPlain13 0 true true false
            (poolStepPlain13 0 true false false
              (poolStepPlain13 1 false false false (DPEval.poolChargeXp13 1 (poolCloseM1NonTri P))))) = true)
    (hD4 : 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) →
      let rt := cycShift (numIntervals_pos C) r0 t
      let sz := intLen C rt - 3
      let P1 := if et0 then poolStepA5FromM1 P
                else poolStepPlain13 1 false false false (DPEval.poolChargeXp13 1 (poolCloseM1NonTri P))
      ∃ (ctx : SubStripCtx C rt 1 sz) (T : FixPoolTable) (ctrl : ℕ → ℕ),
        ctx.subConc 0 (sz + 1) < 600 * ddeg ∧
        (∀ i : Fin sz, ctx.U i = v10Upper C rt (1 + i.val + 1)) ∧
        T.closedOK = true ∧
        poolLeBool DP10.leBool (T.poolAt (ctrl 0))
          (poolInitRunFromFrontier et0 false (ctx.subColState 0).hasL (ctx.subColState 0).qExt P1) = true ∧
        (∀ k < sz - 1,
          (ctrl k, ctrl (k + 1),
            (ctx.subRawBranch k).params (ctx.subRawState k) (ctx.subColState (k + 1))) ∈ T.edges) ∧
        (em_out ≠ 1 → leave_s = false ∨ subRightSlot ctx false false (sz - 1) = none) ∧
        (em_out = 1 → t + 1 < rule.nodes.length → leave_s = true →
          ∀ sm, subRightSlot ctx false false (sz - 1) = some sm →
            let r1 := cycShift (numIntervals_pos C) r0 (t + 1)
            v10ColState C r1 1 = .st2 ∧ sm = v10LeftPoint C r1 1 ∧ dist (ivQ C r1 2) sm ≠ 1) ∧
        (let s := ctx.subRawState (sz - 1)
         poolLeBool DP13.leBool P_out
          (poolExtractRunToFrontier (decide (2 ≤ sz)) s.prevPrev.hasR s.prev.hasR s.prev.hasL
            s.merged false leave_s 0 (T.poolAt (ctrl (sz - 1)))) = true)) :
    ∃ G : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std G) ∧
      SoundJuncPool (.std G) (.std P_out) ∧
      WinInv3 C nodeGeom r0 rule em_out (t + 1) (.std G) := by
  let rt := cycShift (numIntervals_pos C) r0 t
  have hlen_rt : intLen C (cycShift (numIntervals_pos C) r0 t) = intLen C rt := rfl
  by_cases h3 : intLen C rt = 3
  · obtain ⟨hem0, hle3⟩ := hD3 h3
    subst hem0
    cases het : et0 with
    | true =>
      have ht0' : (nodeGeom (rule.nodes[t]'ht)).t0 = true := ht0.trans het
      have htr0 : isTriEdge M.X C (intVert C rt 0) := by
        rw [intVert_zero]; exact (hg.hmatch t ht).2.2.2.2.2.1 ht0'
      obtain ⟨G, hGcov, hGP, hGinv2⟩ := OuterV10Corners.a5_from_m1_three_exact hg hcf ht hnm1 ht0' h3
        (by simpa [het] using hdeg1) (le_of_eq (hdeg_clean 2 le_rfl (by omega)))
        (fun j hj => by
          by_cases hj0 : j = 0
          · subst hj0; exact htr0
          · exact htri j (by omega) (by omega))
        hcov hP hinv.h2
      exact ⟨G, hGcov, SoundPool13.of_poolLeBool (by simpa [het] using hle3) hGP,
        winInv3_of_winInv2_em_ne1 (by decide) hGinv2⟩
    | false =>
      have ht0' : (nodeGeom (rule.nodes[t]'ht)).t0 = false := ht0.trans het
      obtain ⟨G, hGcov, hGP, hGinv2⟩ := OuterV10Corners.ant_from_m1_three_exact hg hcf ht hnm1 ht0' h3
        (by simpa [het] using hdeg1) (le_of_eq (hdeg_clean 2 le_rfl (by omega)))
        (htri 1 le_rfl (by omega)) (htri 2 (by omega) (by omega)) hcov hP hinv.h2
      exact ⟨G, hGcov, SoundPool13.of_poolLeBool (by simpa [het] using hle3) hGP,
        winInv3_of_winInv2_em_ne1 (by decide) hGinv2⟩
  · have h4 : 4 ≤ intLen C rt := by omega
    obtain ⟨ctx, T, ctrl, hsmall, hU_eq, hTok, hinit, hstep, hem1, hsh, hexit⟩ := hD4 h4
    obtain ⟨B, F1, hq1, hbase, hmid, hown1, hP1⟩ :=
      sub_plain_step0_m1 hg hcf ht hnm1 et0 ht0 h4 hdeg1 (htri 1 le_rfl (by omega)) hcov hP hinv
    obtain ⟨_, G, hEsep, hWx, hRG, hWG, hownG, hPG⟩ :=
      a5_ant_v10_plainMid_run hg hcf ht hnm1 hhasT h4 ctx hsmall hU_eq
        (hdeg_clean 2 le_rfl (by omega)) htri hbase hmid hown1 hP1 T hTok ctrl
        (by rw [hq1]; exact hinit) hstep
    obtain ⟨F', hF'cov, hF'P, hF'inv⟩ :=
      subRunWin_extract_std_winInv3 hg hcf ht hnm1 ctx hsmall (by omega) false (by omega)
        (hdeg_clean (1 + (intLen C rt - 3) + 1) (by omega) (by omega))
        (htri (1 + (intLen C rt - 3) + 1) (by omega) (by omega))
        hEsep hWx hRG hWG hownG hPG leave_s hem2 hem1 hsh
    exact ⟨F', hF'cov, SoundPool13.of_poolLeBool (by simpa only [subEffRawState_false] using hexit) hF'P, hF'inv⟩

/-- **Exact V10 `A5`/`Ant` M1-Entry Execution into `M1In` (`WinInv3`, `em_out = 2`, `D ≥ 4`).** -/
theorem a5_ant_v10_m1_m1In_winInv3 {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
    {rule : RuleSpec} (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    (ht1 : t + 1 < rule.nodes.length) (hm1_next : (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true)
    (et0 : Bool) (ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = et0)
    (hD : 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card ≤ 4 + (if et0 then 1 else 0))
    (hdeg_clean : ∀ k, 2 ≤ k → k < intLen C (cycShift (numIntervals_pos C) r0 t) →
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) k)).card = 4)
    (htri : ∀ k, 1 ≤ k → k < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) k))
    {Fm : M1OutFrontier M} {P : List DP14} {em_in : ℕ}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P) (hinv : WinInv3 C nodeGeom r0 rule em_in t (.m1 Fm))
    (ctx : SubStripCtx C (cycShift (numIntervals_pos C) r0 t) 1 (intLen C (cycShift (numIntervals_pos C) r0 t) - 3))
    (hsmall : ctx.subConc 0 (intLen C (cycShift (numIntervals_pos C) r0 t) - 3 + 1) < 600 * ddeg)
    (hU_eq : ∀ i : Fin (intLen C (cycShift (numIntervals_pos C) r0 t) - 3),
      ctx.U i = v10Upper C (cycShift (numIntervals_pos C) r0 t) (1 + i.val + 1))
    (T : FixPoolTable) (hT : T.closedOK = true) (ctrl : ℕ → ℕ)
    (hinit :
      let P1 := if et0 then poolStepA5FromM1 P
                else poolStepPlain13 1 false false false (DPEval.poolChargeXp13 1 (poolCloseM1NonTri P))
      poolLeBool DP10.leBool (T.poolAt (ctrl 0))
        (poolInitRunFromFrontier et0 false (ctx.subColState 0).hasL (ctx.subColState 0).qExt P1) = true)
    (hstep : ∀ k < intLen C (cycShift (numIntervals_pos C) r0 t) - 4,
      (ctrl k, ctrl (k + 1),
        (ctx.subRawBranch k).params (ctx.subRawState k) (ctx.subColState (k + 1))) ∈ T.edges)
    (hqB_ext : let rt := cycShift (numIntervals_pos C) r0 t; let sz := intLen C rt - 3
      (unitNbs M.X (ivQ C rt (1 + sz + 1)) \
        {ivP C rt (1 + sz + 1), ivP C rt (1 + sz + 2), ivQ C rt (1 + sz)}).card ≤ 2 ∧
      (∀ sm, subRightSlot ctx false false (sz - 1) = some sm →
        dist (ivQ C rt (1 + sz + 1)) sm = 1 ∨ sz = 1 ∨
        ¬ MergedAt C rt (1 + sz - 1) ∨ dist (mergedApex C rt (1 + sz - 1)) sm ≠ 1))
    (P_out : List DP13)
    (hexit : let sz := intLen C (cycShift (numIntervals_pos C) r0 t) - 3
      let s := ctx.subRawState (sz - 1)
      poolLeBool DP13.leBool P_out
        (poolExtractRunToM1In (decide (2 ≤ sz)) s.prevPrev.hasR s.prev.hasR s.prev.hasL
          s.merged false (T.poolAt (ctrl (sz - 1)))) = true) :
    ∃ Fmi' : M1InFrontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In Fmi') ∧
      SoundJuncPool (.m1In Fmi') (.std P_out) ∧
      WinInv3 C nodeGeom r0 rule 2 (t + 1) (.m1In Fmi') := by
  let rt := cycShift (numIntervals_pos C) r0 t
  have hlen_rt : intLen C (cycShift (numIntervals_pos C) r0 t) = intLen C rt := rfl
  obtain ⟨B, F1, hq1, hbase, hmid, hown1, hP1⟩ :=
    sub_plain_step0_m1 hg hcf ht hnm1 et0 ht0 hD hdeg1 (htri 1 le_rfl (by omega)) hcov hP hinv
  obtain ⟨_, G, hEsep, hWx, hRG, hWG, hownG, hPG⟩ :=
    a5_ant_v10_plainMid_run hg hcf ht hnm1 hhasT hD ctx hsmall hU_eq
      (hdeg_clean 2 le_rfl (by omega)) htri hbase hmid hown1 hP1 T hT ctrl
      (by rw [hq1]; exact hinit) hstep
  obtain ⟨Fmi', hFcov, hFP, hFinv⟩ :=
    subRunWin_extract_m1In_winInv3 hg ht hnm1 ht1 hm1_next ctx hsmall (by omega) false (by omega)
      (hdeg_clean (1 + (intLen C rt - 3) + 1) (by omega) (by omega))
      (htri (1 + (intLen C rt - 3) + 1) (by omega) (by omega))
      hEsep hWx hRG hWG hownG hPG (fun _ h => by cases h) false (fun h => by cases h) (fun _ => hqB_ext)
  exact ⟨Fmi', hFcov, SoundPoolM1In.of_poolLeBool (by simpa only [subEffRawState_false] using hexit) hFP, hFinv⟩

/-- **Single-Interval Exact V10 `A5`/`Ant` Tail Refutation (`D = 3` and `D ≥ 4`).** -/
theorem a5_ant_v10_refute_single {nodeGeom : ℕ → GeomBlockSpec} {nodeT0 : ℕ → Bool}
    {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    (hlen1 : rule.nodes.length = 1) (hnodeT0 : ∀ n, nodeT0 n = (nodeGeom n).t0)
    (hla_deg : rule.la = 1 → (unitNbs M.X (C.poly.v (C.poly.prev (deg3Idx C r0)))).card ≤ 4)
    (hra_deg : rule.ra = 1 →
      (unitNbs M.X (C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 1))))).card ≤ 4)
    (hnm1 : (nodeGeom (rule.nodes[0]'(by omega))).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[0]'(by omega))).hasT = true)
    (et0 : Bool) (ht0 : (nodeGeom (rule.nodes[0]'(by omega))).t0 = et0)
    (hD : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 0))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 0) 1)).card ≤ 4 + (if et0 then 1 else 0))
    (hdeg_clean : ∀ k, 2 ≤ k → k < intLen C (cycShift (numIntervals_pos C) r0 0) →
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 0) k)).card = 4)
    (htri : ∀ k, 1 ≤ k → k < intLen C (cycShift (numIntervals_pos C) r0 0) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 0) k))
    (P_out : List DP13)
    (hD3 : intLen C (cycShift (numIntervals_pos C) r0 0) = 3 →
      let init := initStartPool rule.la (nodeT0 (rule.nodes.getD 0 0))
      poolLeBool DP13.leBool P_out
        (poolStepPlain13 0 true true false
          (poolStepPlain13 0 true et0 false
            (poolStepPlain13 1 et0 init.2 (init.2 && et0)
              (poolPrepNonM1 init.2 et0 true 0 init.1)))) = true)
    (hD4 : 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 0) →
      let rt := cycShift (numIntervals_pos C) r0 0
      let sz := intLen C rt - 3
      let init := initStartPool rule.la (nodeT0 (rule.nodes.getD 0 0))
      ∃ (ctx : SubStripCtx C rt 1 sz) (T : FixPoolTable) (ctrl : ℕ → ℕ),
        ctx.subConc 0 (sz + 1) < 600 * ddeg ∧
        (∀ i : Fin sz, ctx.U i = v10Upper C rt (1 + i.val + 1)) ∧
        T.closedOK = true ∧
        poolLeBool DP10.leBool (T.poolAt (ctrl 0))
          (poolInitRunFromFrontier et0 false (ctx.subColState 0).hasL (ctx.subColState 0).qExt
            (poolStepPlain13 1 et0 init.2 (init.2 && et0)
              (poolPrepNonM1 init.2 et0 true 0 init.1))) = true ∧
        (∀ k < sz - 1,
          (ctrl k, ctrl (k + 1),
            (ctx.subRawBranch k).params (ctx.subRawState k) (ctx.subColState (k + 1))) ∈ T.edges) ∧
        (let s := ctx.subRawState (sz - 1)
         poolLeBool DP13.leBool P_out
          (poolExtractRunToFrontier (decide (2 ≤ sz)) s.prevPrev.hasR s.prev.hasR s.prev.hasL
            s.merged false false 0 (T.poolAt (ctrl (sz - 1)))) = true))
    (hclose : closeJuncPoolNonNeg (.std P_out) true rule.ra = true) :
    False :=
  winInv3_single_refute hg hcf hlen1 hnodeT0 hla_deg hra_deg (em_out := 0) hclose fun Fs hcov0 hP0 hinv0 => by
    obtain ⟨G, hGcov, hGP, hGinv⟩ :=
      a5_ant_v10_std_winInv3 hg hcf (t := 0) (by omega) hnm1 hhasT et0 ht0 hD hdeg1 hdeg_clean htri
        hcov0 hP0 hinv0 (Or.inr rfl) P_out (em_out := 0) (by decide) false
        (fun h3 => ⟨rfl, hD3 h3⟩)
        (fun h4 => by
          obtain ⟨ctx, T, ctrl, hsm, hU, hTok, hinit, hstep, hexit⟩ := hD4 h4
          exact ⟨ctx, T, ctrl, hsm, hU, hTok, hinit, hstep, fun _ => Or.inl rfl,
            fun h => absurd h (by decide), hexit⟩)
    exact ⟨.std G, hGcov, hGP, hGinv⟩

end FamilyA5Ant

/-! ## Section 2: Family (b) — `m5e` / `mnte` (`D = 3` Direct & `D ≥ 4` Exact `SubStripCtx`, `ProtectedWx`) -/

section FamilyEndDefect

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}

/-- **Exact V10 `m5e`/`mnte` Standard-Entry Execution into `WinInv3` (`D = 3` and `D ≥ 4`, `ProtectedWx`).**
Supports both `em_in = 0` and `em_in = 1` (`SharedEntry` at `D ≥ 4`) and arbitrary trajectory
controller `ctrl : ℕ → ℕ`. -/
theorem end_defect_v10_std_winInv3 {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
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
    {Fs : Frontier M} {P : List DP13} {tL_in : Bool} {em_in : ℕ}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in (.std Fs))
    (hP : SoundPool13 Fs P) (hinv : WinInv3 C nodeGeom r0 rule em_in t (.std Fs))
    (P_out : List DP13)
    (hD3 : intLen C (cycShift (numIntervals_pos C) r0 t) = 3 →
      (em_in ≠ 1 ∨ t = 0) ∧
      poolLeBool DP13.leBool P_out
        (poolStepPlain13 0 etL true false
          (poolStepPlain13 1 true true false
            (poolStepPlain13 0 true tL_in (tL_in && true)
              (poolPrepNonM1 tL_in true (t == 0) em_in P)))) = true)
    (hD4 : 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) →
      let rt := cycShift (numIntervals_pos C) r0 t
      let sz := intLen C rt - 3
      ∃ (ctx : SubStripCtx C rt 0 sz) (T : FixPoolTable) (ctrl : ℕ → ℕ),
        ctx.subConc 0 (sz + 1) < 600 * ddeg ∧
        (∀ i : Fin sz, ctx.U i = v10Upper C rt (i.val + 1)) ∧
        T.closedOK = true ∧
        poolLeBool DP10.leBool (T.poolAt (ctrl 0))
          (poolInitRunFromFrontier tL_in tL_in (ctx.subColState 0).hasL (ctx.subColState 0).qExt
            (poolPrepNonM1 tL_in true (t == 0) em_in P)) = true ∧
        (∀ k < sz - 1,
          (ctrl k, ctrl (k + 1),
            (ctx.subRawBranch k).params (ctx.subRawState k) (ctx.subColState (k + 1))) ∈ T.edges) ∧
        (let s := ctx.subRawState (sz - 1)
         poolLeBool DP13.leBool P_out
          (poolStepPlain13 0 etL true false
            (poolExtractRunToFrontier (decide (2 ≤ sz)) s.prevPrev.hasR s.prev.hasR s.prev.hasL
              s.merged false false 1 (T.poolAt (ctrl (sz - 1))))) = true)) :
    ∃ G : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) etL (.std G) ∧
      SoundJuncPool (.std G) (.std P_out) ∧
      WinInv3 C nodeGeom r0 rule 0 (t + 1) (.std G) := by
  let rt := cycShift (numIntervals_pos C) r0 t
  have hlen_rt : intLen C (cycShift (numIntervals_pos C) r0 t) = intLen C rt := rfl
  have ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = true := by
    by_contra hne
    exact (hg.hmatch t ht).2.2.2.2.2.2.1 (Bool.eq_false_iff.mpr hne) hnm1
      (by simpa only [intVert_zero] using htri 0 (by omega))
  obtain ⟨F, -, -, -, -, hs_ne1, hs_t0, hqF, hshF, hPF, hpre⟩ :=
    winInv3_prep_nonM1_std hg hcf ht hnm1 ht0.symm rfl hcov hP hinv
  by_cases h3 : intLen C rt = 3
  · obtain ⟨hem_in, hle3⟩ := hD3 h3
    have hsF : F.sCur = none := hem_in.elim hs_ne1 hs_t0
    let e : ℕ → Bool := fun k => if k = 2 then etL else true
    have he : ∀ k, k < 3 → (e k = true ↔ isTriEdge M.X C (intVert C rt k)) := by
      intro k hk
      by_cases hk2 : k = 2
      · subst hk2; simp only [e, ite_true]
        simpa only [show intLen C (cycShift (numIntervals_pos C) r0 t) - 1 = 2 by omega] using hetL
      · simp only [e, hk2, ite_false]; exact iff_of_true trivial (htri k (by omega))
    have hdeg2 : (unitNbs M.X (ivP C rt 2)).card ≤ 1 + 2 + (e 1).toNat + (e 2).toNat := by
      have hdef2 : EndDefectAt C rt 2 := by
        simpa only [show intLen C (cycShift (numIntervals_pos C) r0 t) - 1 = 2 by omega] using hdefect
      rcases hdef2 with h4 | ⟨htr2, h5⟩
      · simp only [e, show (1 : ℕ) ≠ 2 by decide, ite_false, ite_true, Bool.toNat_true]; omega
      · have het_t : etL = true := hetL.mpr (by
          simpa only [show intLen C (cycShift (numIntervals_pos C) r0 t) - 1 = 2 by omega] using htr2)
        simp only [e, show (1 : ℕ) ≠ 2 by decide, ite_false, ite_true, het_t, Bool.toNat_true]; omega
    obtain ⟨G, hGcov, hGP, hGinv2⟩ := OuterV10Corners.endpoint_three_std_exact hg hcf ht hnm1 h3
      hpre hPF hsF e he 0 1
      (by have := hdeg_clean 1 le_rfl (by omega); simp [e]; omega) hdeg2
    exact ⟨G, by simpa [e] using hGcov,
      SoundPool13.of_poolLeBool (by
        simp only [e, hqF, show (0 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 2 by decide, ite_false, ite_true]
        exact hle3) hGP,
      winInv3_of_winInv2_em_ne1 (by decide) hGinv2⟩
  · have h4 : 4 ≤ intLen C rt := by omega
    obtain ⟨ctx, T, ctrl, hsmall, hU_eq, hTok, hinit, hstep, hexit⟩ := hD4 h4
    let sz := intLen C rt - 3
    have hsz_eq : intLen C (cycShift (numIntervals_pos C) r0 t) - 3 = sz := rfl
    have hsz : 1 ≤ sz := by omega
    have hE_eq : 0 + sz + 3 = intLen C rt := by omega
    have hWx := subRunWxSep_protectedWx hg hcf ht hnm1 hhasT ctx hsmall hE_eq (htri (0 + sz + 1) (by omega))
    have hU := subRunUSep_empty ctx (0 + sz + 2) (fun i _ => by simpa only [Nat.zero_add] using hU_eq i)
    obtain ⟨hEsep, hcov0, hp1_sep, hq1_sep, hp0_nbs, hfut_ch, hWx_ch_clean, hq_true, hq_false⟩ :=
      subEntrySep_of_preBodyStd hg ht hnm1 hhasT ctx (E := 0 + sz + 2) hsz (by omega) (by omega) false
        (htri 0 (by omega)) hpre
    have hb := OuterMidCorner.blockOf_lt_length nodeGeom ht
    have hWx_ch : ∀ y ∈ ProtectedWx C nodeGeom r0 rule t (0 + sz), y ∉ F.charged := by
      intro y hy hc
      rcases Finset.mem_insert.mp hy with rfl | hy1
      · exact (hpre.hdeep hb (C.mem_X _) (interval_p_rightDeep hg ht hnm1 (j := 0 + sz + 3) (by omega) (by omega))).1 hc
      · rcases Finset.mem_insert.mp hy1 with rfl | hyC
        · by_cases htrE : isTriEdge M.X C (intVert C rt (0 + sz + 2))
          · exact (hpre.hdeep hb (ivQ_mem_X C rt htrE)
              (interval_q_rightDeep hg ht hnm1 (j := 0 + sz + 2) (by omega) (by omega) htrE)).1 hc
          · exact htrE (by simpa only [isTriEdge, ivQ, next_intVert] using F.hcharged_sub hc)
        · exact hWx_ch_clean y hyC hc
    have hWx0 : ∀ y ∈ ProtectedWx C nodeGeom r0 rule t (0 + sz), ivP C rt 0 ≠ y ∧ ivQ C rt 0 ≠ y := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy1
      · exact ⟨(interval_p_p_dist_gt_one C rt (j₁ := 0) (j₂ := 0 + sz + 3) (by omega) (by omega)).2.2,
          (interval_p_q_dist_gt_one_left C rt ctx.hT (j₁ := 0) (j₂ := 0 + sz + 3) (by omega) (by omega)).2.2⟩
      · rcases Finset.mem_insert.mp hy1 with rfl | hyC
        · exact ⟨(interval_p_q_dist_gt_one_right C rt ctx.hT (j₁ := 0) (j₂ := 0 + sz + 2) (by omega) (by omega)).2.2,
            (interval_q_q_dist_gt_one C rt ctx.hT (j₁ := 0) (j₂ := 0 + sz + 2) (by omega) (by omega)).2.2⟩
        · exact ⟨(OuterGeomDischarge.deep_cleanWx_sep hcf ht hnm1
              (interval_p_leftDeep hg ht hnm1 (j := 0) (by omega)) hyC).2.2,
            (OuterGeomDischarge.deep_cleanWx_sep hcf ht hnm1
              (interval_q_leftDeep hg ht hnm1 (j := 0) (by omega) (htri 0 (by omega))) hyC).2.2⟩
    have hsh_sub : ∀ u, F.sCur = some u → subLeftSlot ctx false false 0 = some u := fun u hu => by
      have hst2 : ∀ v, F.sCur = some v → ctx.subColState 0 = .st2 := fun v hv => by
        have hv2 := (hshF v hv).1
        have hc2 : (v10Upper C rt 1).card = 2 := by
          by_contra hne
          unfold v10ColState at hv2
          split_ifs at hv2
        exact (ctx.sub_colState_st2_iff hsmall (by omega)).mpr (by rw [hU_eq ⟨0, by omega⟩]; exact hc2)
      exact (subLeftSlot_of_sharedEntry ctx hsmall hsz false hshF hst2 u hu).2
    have hown0 : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F.proc :=
      ownedBefore_step_of_mem C hb hpre.hown (fun _ => ⟨.deep, by
        rw [shiftVert_winOffExt_blockOf C r0 ht.le, ← intVert_zero C rt]
        exact interval_p_leftDeep hg ht hnm1 (by omega)⟩)
    obtain ⟨F1, hR0, hW0, hown1, hP1⟩ := sub_init_fromFrontier_win hg ht hnm1 ctx hsmall hsz false
      (E := 0 + sz + 2) (by omega) (by omega) hU
      (by rw [hU_eq ⟨0, by omega⟩]; simp only [Nat.zero_add, Finset.sdiff_self, Finset.empty_subset])
      hWx0 (fun _ h => absurd h (Finset.notMem_empty _)) (htri 0 (by omega))
      (hdeg_clean 1 le_rfl (by omega)) hcov0 hPF hpre.hpre_empty hown0 hp0_nbs hWx_ch hfut_ch
      ⟨Finset.disjoint_empty_right _, fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _)⟩
      hsh_sub hp1_sep hq1_sep hEsep F.qCur.isSome hq_true
      (fun hf => by
        obtain ⟨h1, h2, h3⟩ := hq_false hf
        exact ⟨h1, h2, fun q hq => False.elim (h3 q hq)⟩)
    have hP1' : AnchoredPrepay.SoundPool10Pre F.proc (subEntryPending ctx false false) F1 F.proc
        (subActivePending ctx false false 0) (T.poolAt (ctrl 0)) :=
      subSoundPool10Pre_of_poolLeBool (by simpa only [hqF, subEffCol_false] using hinit) hP1
    obtain ⟨nextBase, G, hRG, hWG, hownG, hPG⟩ :=
      sub_v10_ctrl_run_win hg ht hnm1 hhasT ctx hsmall (by simp) T hTok ctrl (L := sz - 1) (by omega)
        (fun k hk => by simpa only [subEffRawState_false, subEffCol_false] using hstep k hk)
        hEsep hR0 hW0 hWx hU hown1 hP1'
    have hpEnd_na : ivP C rt (0 + sz + 3) ∉ F.proc := fun hx =>
      ((hpre.hdeep hb (C.mem_X _) (interval_p_rightDeep hg ht hnm1 (j := 0 + sz + 3) (by omega) (by omega))).2 _ hx).2.2 rfl
    have hqEnd_na : ivQ C rt (0 + sz + 2) ∉ F.proc := fun hx => by
      have htrE : isTriEdge M.X C (intVert C rt (0 + sz + 2)) := by
        simpa only [isTriEdge, ivQ, next_intVert] using F.hproc_sub hx
      exact ((hpre.hdeep hb (ivQ_mem_X C rt htrE)
        (interval_q_rightDeep hg ht hnm1 (j := 0 + sz + 2) (by omega) (by omega) htrE)).2 _ hx).2.2 rfl
    obtain ⟨F', hF'cov, hF'P, hF'inv⟩ :=
      subRunWin_extract_endDefect_winInv3 hg hcf ht hnm1 ctx hsmall hsz hE_eq
        (hdeg_clean (0 + sz + 1) (by omega) (by omega))
        (htri (0 + sz + 1) (by omega))
        (by simpa only [show intLen C (cycShift (numIntervals_pos C) r0 t) - 1 = 0 + sz + 2 by omega] using hdefect)
        hEsep hWx hRG hWG hownG hPG hpEnd_na hqEnd_na etL
        (by simpa only [show intLen C (cycShift (numIntervals_pos C) r0 t) - 1 = 0 + sz + 2 by omega] using hetL)
    exact ⟨F', hF'cov, SoundPool13.of_poolLeBool hexit hF'P, hF'inv⟩

/-- **Exact V10 `m5e`/`mnte` M1-Entry Execution into `WinInv3` (`D = 3` and `D ≥ 4`, `ProtectedWx`).** -/
theorem end_defect_v10_m1_winInv3 {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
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
    {Fm : M1OutFrontier M} {P : List DP14} {em_in : ℕ}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P) (hinv : WinInv3 C nodeGeom r0 rule em_in t (.m1 Fm))
    (selected : Bool)
    (hqb : 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) → selected = true →
      (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) \
        {ivP C (cycShift (numIntervals_pos C) r0 t) 0,
         ivP C (cycShift (numIntervals_pos C) r0 t) 1,
         ivQ C (cycShift (numIntervals_pos C) r0 t) 1}).card ≤
        if v10ColState C (cycShift (numIntervals_pos C) r0 t) 1 = .st2 then 1 else 2)
    (P_out : List DP13)
    (hD3 : intLen C (cycShift (numIntervals_pos C) r0 t) = 3 →
      poolLeBool DP13.leBool P_out
        (poolStepPlain13 0 etL true false
          (poolStepPlain13 1 true true false (poolStepA5FromM1 P))) = true)
    (hD4 : 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) →
      let rt := cycShift (numIntervals_pos C) r0 t
      let sz := intLen C rt - 3
      ∃ (ctx : SubStripCtx C rt 0 sz) (T : FixPoolTable) (ctrl : ℕ → ℕ),
        ctx.subConc 0 (sz + 1) < 600 * ddeg ∧
        (∀ i : Fin sz, ctx.U i = v10Upper C rt (i.val + 1)) ∧
        T.closedOK = true ∧
        poolLeBool DP10.leBool (T.poolAt (ctrl 0))
          (poolInitRunFromM1 selected (ctx.subColState 0).hasL (decide (ctx.subColState 0 = .st2))
            (ctx.subColState 0).qExt (if ctx.subColState 0 = .st2 then 1 else 2) P) = true ∧
        (∀ k < sz - 1,
          (ctrl k, ctrl (k + 1),
            (ctx.subRawBranch k).params (ctx.subRawState k) (ctx.subColState (k + 1))) ∈ T.edges) ∧
        (let s := ctx.subRawState (sz - 1)
         poolLeBool DP13.leBool P_out
          (poolStepPlain13 0 etL true false
            (poolExtractRunToFrontier (decide (2 ≤ sz)) s.prevPrev.hasR s.prev.hasR s.prev.hasL
              s.merged false false 1 (T.poolAt (ctrl (sz - 1))))) = true)) :
    ∃ G : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) etL (.std G) ∧
      SoundJuncPool (.std G) (.std P_out) ∧
      WinInv3 C nodeGeom r0 rule 0 (t + 1) (.std G) := by
  let rt := cycShift (numIntervals_pos C) r0 t
  have hlen_rt : intLen C (cycShift (numIntervals_pos C) r0 t) = intLen C rt := rfl
  have ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = true := by
    by_contra hne
    exact (hg.hmatch t ht).2.2.2.2.2.2.1 (Bool.eq_false_iff.mpr hne) hnm1
      (by simpa only [intVert_zero] using htri 0 (by omega))
  by_cases h3 : intLen C rt = 3
  · have hle3 := hD3 h3
    have hT := hg.hT_bound t ht hnm1
    have hW := OuterS3Exec.plainW_junc hg hcf ht hnm1 (OuterV10Corners.juncThirdSep_of_lastNt hg hcf ht hnm1)
    obtain ⟨F1, hbase, hmid, hown1, hP1⟩ := OuterV10Corners.a5_from_m1_plainMid_exact hg hcf ht hnm1 ht0
      (by omega) hcov hP hinv.h2 hW (by have := hdeg_clean 1 le_rfl (by omega); omega) (htri 1 (by omega))
    let e : ℕ → Bool := fun k => if k = 2 then etL else true
    have he : ∀ k, k < intLen C rt → (e k = true ↔ isTriEdge M.X C (intVert C rt k)) := by
      intro k hk
      by_cases hk2 : k = 2
      · subst hk2; simp only [e, ite_true]
        simpa only [show intLen C (cycShift (numIntervals_pos C) r0 t) - 1 = 2 by omega] using hetL
      · simp only [e, hk2, ite_false]; exact iff_of_true trivial (htri k (by omega))
    have hdeg2 : (unitNbs M.X (ivP C rt 2)).card ≤ 1 + 2 + (e 1).toNat + (e 2).toNat := by
      have hdef2 : EndDefectAt C rt 2 := by
        simpa only [show intLen C (cycShift (numIntervals_pos C) r0 t) - 1 = 2 by omega] using hdefect
      rcases hdef2 with h4 | ⟨htr2, h5⟩
      · simp only [e, show (1 : ℕ) ≠ 2 by decide, ite_false, ite_true, Bool.toNat_true]; omega
      · have het_t : etL = true := hetL.mpr (by
          simpa only [show intLen C (cycShift (numIntervals_pos C) r0 t) - 1 = 2 by omega] using htr2)
        simp only [e, show (1 : ℕ) ≠ 2 by decide, ite_false, ite_true, het_t, Bool.toNat_true]; omega
    obtain ⟨F2, hmid2, hown2, hP2⟩ := OuterMntiExec.plainB_step_mid hg ht hnm1 hbase hW (k := 0) (by omega)
      hmid hown1 hP1 he (fun _ _ => (ivQ_succ_dist_ge_one C rt hT (j := 0) (by omega)).2) 1
      (plainK_ext_le hT he (k := 1) (by omega) hdeg2)
    obtain ⟨G, hGcov, hGP, hGinv2⟩ := OuterMntiExec.plainB_stepLast_finish hg hcf ht hnm1 hbase hW
      (OuterS3Exec.plainWjunc_fut C nodeGeom r0 rule t) (k := 1) (by omega) hmid2 hown2 hP2 he
      (fun _ _ => (ivQ_succ_dist_ge_one C rt hT (j := 1) (by omega)).2)
    exact ⟨G, by simpa [e] using hGcov, SoundPool13.of_poolLeBool (by simpa [e] using hle3) hGP,
      winInv3_of_winInv2_em_ne1 (by decide) hGinv2⟩
  · have h4 : 4 ≤ intLen C rt := by omega
    obtain ⟨ctx, T, ctrl, hsmall, hU_eq, hTok, hinit, hstep, hexit⟩ := hD4 h4
    let sz := intLen C rt - 3
    have hsz_eq : intLen C (cycShift (numIntervals_pos C) r0 t) - 3 = sz := rfl
    have hsz : 1 ≤ sz := by omega
    have hE_eq : 0 + sz + 3 = intLen C rt := by omega
    have hWx := subRunWxSep_protectedWx hg hcf ht hnm1 hhasT ctx hsmall hE_eq (htri (0 + sz + 1) (by omega))
    have hU := subRunUSep_empty ctx (0 + sz + 2) (fun i _ => by simpa only [Nat.zero_add] using hU_eq i)
    obtain ⟨hEsep, hcov0, hown0, hfut_ch, hWx_ch_clean, hp1_sep, hq0_sep, hq1_sep, hqL_clean, hpend_q0⟩ :=
      subEntrySep_of_m1Out hg hcf ht hnm1 hhasT ctx (E := 0 + sz + 2) hsmall hsz (by omega) (by omega) false
        (htri 0 (by omega)) (fun h => by cases h) hcov hinv
    have hnot : ∀ Fmi, (JuncFrontier.m1 Fm : JuncFrontier M) ≠ .m1In Fmi := fun _ h => nomatch h
    have hb := OuterMidCorner.blockOf_lt_length nodeGeom ht
    have hm := hinv.h2.hinv.hm1 Fm rfl
    have hWx_ch : ∀ y ∈ ProtectedWx C nodeGeom r0 rule t (0 + sz), y ∉ Fm.charged := by
      intro y hy hc
      rcases Finset.mem_insert.mp hy with rfl | hy1
      · exact (winInv_deep_dist_gt_one hg hcf ht hnm1 hcov hinv.h2.hinv hnot (C.mem_X _)
          (interval_p_rightDeep hg ht hnm1 (j := 0 + sz + 3) (by omega) (by omega))).1 hc
      · rcases Finset.mem_insert.mp hy1 with rfl | hyC
        · by_cases htrE : isTriEdge M.X C (intVert C rt (0 + sz + 2))
          · exact (winInv_deep_dist_gt_one hg hcf ht hnm1 hcov hinv.h2.hinv hnot (ivQ_mem_X C rt htrE)
              (interval_q_rightDeep hg ht hnm1 (j := 0 + sz + 2) (by omega) (by omega) htrE)).1 hc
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
    have hqL_sep : ∀ q, Fm.qLeft = some q →
        q ≠ ivP C rt 1 ∧ dist (ivP C rt 1) q ≠ 1 ∧ q ≠ ivQ C rt 0 ∧ q ≠ ivQ C rt 1 ∧
        dist (ivQ C rt 1) q ≠ 1 ∧ q ∉ subEntryPending ctx false false ∧
        (∀ u, subLeftSlot ctx false false 0 = some u → q ≠ u) ∧
        (∀ y ∈ ProtectedWx C nodeGeom r0 rule t (0 + sz), q ≠ y) ∧ q ∉ runFutureSet C rt (0 + sz + 2) 1 := by
      intro q hq
      obtain ⟨h1, h2, h3, h4', h5, h6, h7, h8, h9⟩ := hqL_clean q hq
      obtain ⟨hb2, hbl2, hxL⟩ := hm.2.2.2.2.1 q hq
      refine ⟨h1, h2, h3, h4', h5, h6, h7, fun y hy he => ?_, h9⟩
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
    have hst2_iff : (ctx.subColState 0 = .st2) ↔ (v10ColState C rt 1 = .st2) := by
      rw [ctx.sub_colState_st2_iff hsmall (by omega), hU_eq ⟨0, by omega⟩]
      unfold v10ColState
      constructor
      · intro hc; change (v10Upper C rt 1).card = 2 at hc; simp [hc]
      · intro hv
        by_contra hne
        split_ifs at hv
    obtain ⟨F1, hR0, hW0, hown1, hP1⟩ := sub_init_fromM1_win hg ht hnm1 ctx hsmall hsz false
      (E := 0 + sz + 2) (by omega) (by omega) hU
      (by rw [hU_eq ⟨0, by omega⟩]; simp only [Nat.zero_add, Finset.sdiff_self, Finset.empty_subset])
      hWx0 (fun _ h => absurd h (Finset.notMem_empty _)) (htri 0 (by omega))
      (hdeg_clean 1 le_rfl (by omega)) hcov0 hP hown0 hWx_ch hfut_ch
      ⟨Finset.disjoint_empty_right _, fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _)⟩
      hp1_sep hq0_sep hq1_sep hqL_sep hEsep hpend_q0 selected
      (fun hs => by
        have hq4 := hqb h4 hs
        by_cases hc : ctx.subColState 0 = .st2
        · have hv : v10ColState C (cycShift (numIntervals_pos C) r0 t) 1 = .st2 := hst2_iff.mp hc
          simp only [hc, ↓reduceIte]; simpa only [hv, ↓reduceIte] using hq4
        · have hv : v10ColState C (cycShift (numIntervals_pos C) r0 t) 1 ≠ .st2 := fun h => hc (hst2_iff.mpr h)
          simp only [hc, ↓reduceIte]; simpa only [hv, ↓reduceIte] using hq4)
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
      · exact ((winInv_deep_dist_gt_one hg hcf ht hnm1 hcov hinv.h2.hinv hnot (C.mem_X _)
          (interval_p_rightDeep hg ht hnm1 (j := 0 + sz + 3) (by omega) (by omega))).2 _ hxF).2.2 rfl
    have hqEnd_na : ivQ C rt (0 + sz + 2) ∉ insert (ivQ C rt 0) Fm.proc := fun hx => by
      rcases Finset.mem_insert.mp hx with he | hxF
      · exact (interval_q_q_dist_gt_one C rt ctx.hT (j₁ := 0) (j₂ := 0 + sz + 2) (by omega) (by omega)).2.2 he.symm
      · have htrE : isTriEdge M.X C (intVert C rt (0 + sz + 2)) := by
          simpa only [isTriEdge, ivQ, next_intVert] using Fm.hproc_sub hxF
        exact ((winInv_deep_dist_gt_one hg hcf ht hnm1 hcov hinv.h2.hinv hnot (ivQ_mem_X C rt htrE)
          (interval_q_rightDeep hg ht hnm1 (j := 0 + sz + 2) (by omega) (by omega) htrE)).2 _ hxF).2.2 rfl
    obtain ⟨F', hF'cov, hF'P, hF'inv⟩ :=
      subRunWin_extract_endDefect_winInv3 hg hcf ht hnm1 ctx hsmall hsz hE_eq
        (hdeg_clean (0 + sz + 1) (by omega) (by omega))
        (htri (0 + sz + 1) (by omega))
        (by simpa only [show intLen C (cycShift (numIntervals_pos C) r0 t) - 1 = 0 + sz + 2 by omega] using hdefect)
        hEsep hWx hRG hWG hownG hPG hpEnd_na hqEnd_na etL
        (by simpa only [show intLen C (cycShift (numIntervals_pos C) r0 t) - 1 = 0 + sz + 2 by omega] using hetL)
    exact ⟨F', hF'cov, SoundPool13.of_poolLeBool hexit hF'P, hF'inv⟩

/-- **Single-Interval Exact V10 `m5e`/`mnte` Tail Refutation (`D = 3` and `D ≥ 4`).** -/
theorem end_defect_v10_refute_single {nodeGeom : ℕ → GeomBlockSpec} {nodeT0 : ℕ → Bool}
    {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    (hlen1 : rule.nodes.length = 1) (hnodeT0 : ∀ n, nodeT0 n = (nodeGeom n).t0)
    (hla_deg : rule.la = 1 → (unitNbs M.X (C.poly.v (C.poly.prev (deg3Idx C r0)))).card ≤ 4)
    (hra_deg : rule.ra = 1 →
      (unitNbs M.X (C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 1))))).card ≤ 4)
    (hnm1 : (nodeGeom (rule.nodes[0]'(by omega))).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[0]'(by omega))).hasT = true)
    (hD : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 0))
    (hdeg_clean : ∀ k, 1 ≤ k → k + 1 < intLen C (cycShift (numIntervals_pos C) r0 0) →
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 0) k)).card = 4)
    (htri : ∀ k, k + 1 < intLen C (cycShift (numIntervals_pos C) r0 0) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 0) k))
    (hdefect : EndDefectAt C (cycShift (numIntervals_pos C) r0 0)
      (intLen C (cycShift (numIntervals_pos C) r0 0) - 1))
    (etL : Bool)
    (hetL : etL = true ↔ isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 0)
      (intLen C (cycShift (numIntervals_pos C) r0 0) - 1)))
    (P_out : List DP13)
    (hD3 : intLen C (cycShift (numIntervals_pos C) r0 0) = 3 →
      let init := initStartPool rule.la (nodeT0 (rule.nodes.getD 0 0))
      poolLeBool DP13.leBool P_out
        (poolStepPlain13 0 etL true false
          (poolStepPlain13 1 true true false
            (poolStepPlain13 0 true init.2 (init.2 && true)
              (poolPrepNonM1 init.2 true true 0 init.1)))) = true)
    (hD4 : 4 ≤ intLen C (cycShift (numIntervals_pos C) r0 0) →
      let rt := cycShift (numIntervals_pos C) r0 0
      let sz := intLen C rt - 3
      let init := initStartPool rule.la (nodeT0 (rule.nodes.getD 0 0))
      ∃ (ctx : SubStripCtx C rt 0 sz) (T : FixPoolTable) (ctrl : ℕ → ℕ),
        ctx.subConc 0 (sz + 1) < 600 * ddeg ∧
        (∀ i : Fin sz, ctx.U i = v10Upper C rt (i.val + 1)) ∧
        T.closedOK = true ∧
        poolLeBool DP10.leBool (T.poolAt (ctrl 0))
          (poolInitRunFromFrontier init.2 init.2 (ctx.subColState 0).hasL (ctx.subColState 0).qExt
            (poolPrepNonM1 init.2 true true 0 init.1)) = true ∧
        (∀ k < sz - 1,
          (ctrl k, ctrl (k + 1),
            (ctx.subRawBranch k).params (ctx.subRawState k) (ctx.subColState (k + 1))) ∈ T.edges) ∧
        (let s := ctx.subRawState (sz - 1)
         poolLeBool DP13.leBool P_out
          (poolStepPlain13 0 etL true false
            (poolExtractRunToFrontier (decide (2 ≤ sz)) s.prevPrev.hasR s.prev.hasR s.prev.hasL
              s.merged false false 1 (T.poolAt (ctrl (sz - 1))))) = true))
    (hclose : closeJuncPoolNonNeg (.std P_out) etL rule.ra = true) :
    False :=
  winInv3_single_refute hg hcf hlen1 hnodeT0 hla_deg hra_deg (em_out := 0) hclose fun Fs hcov0 hP0 hinv0 => by
    obtain ⟨G, hGcov, hGP, hGinv⟩ :=
      end_defect_v10_std_winInv3 hg hcf (t := 0) (by omega) hnm1 hhasT hD hdeg_clean htri hdefect etL hetL
        hcov0 hP0 hinv0 P_out (fun h3 => ⟨Or.inr rfl, hD3 h3⟩) hD4
    exact ⟨.std G, hGcov, hGP, hGinv⟩

end FamilyEndDefect

/-! ## Section 3: Family (c) — `doubleEnd` (`intLen = k + 3`, ALL `k = 0, 1, 2, ≥ 3`, `.std` & `.m1`) -/

section FamilyDoubleEnd

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}

/-- Shared `k ≥ 2` (`D ≥ 5`, `off = 1, sz = k - 1 = D - 4 ≥ 1`) double-defect core after the first
plain step `p_0 → p_1`, covering BOTH `k = 2` (`sz = 1`) and `k ≥ 3` (`sz ≥ 2`) uniformly. -/
private lemma double_defect_v10_plainMid_exec {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
    {rule : RuleSpec} (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    (hD : 5 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (ctx : SubStripCtx C (cycShift (numIntervals_pos C) r0 t) 1 (intLen C (cycShift (numIntervals_pos C) r0 t) - 4))
    (hsmall : ctx.subConc 0 (intLen C (cycShift (numIntervals_pos C) r0 t) - 4 + 1) < 600 * ddeg)
    (hU_eq : ∀ i : Fin (intLen C (cycShift (numIntervals_pos C) r0 t) - 4),
      ctx.U i = v10Upper C (cycShift (numIntervals_pos C) r0 t) (1 + i.val + 1))
    (hdeg_clean : ∀ j, 2 ≤ j → j + 1 < intLen C (cycShift (numIntervals_pos C) r0 t) →
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4)
    (htri : ∀ j, 1 ≤ j → j + 1 < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (hdefect : EndDefectAt C (cycShift (numIntervals_pos C) r0 t)
      (intLen C (cycShift (numIntervals_pos C) r0 t) - 1))
    (etL : Bool)
    (hetL : etL = true ↔ isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t)
      (intLen C (cycShift (numIntervals_pos C) r0 t) - 1)))
    {B F1 : Frontier M} {P1 : List DP13}
    (hbase : OuterMntiExec.PlainBase C nodeGeom r0 rule t B)
    (hmid : OuterMidCorner.PlainMid C r0 t (plainWint C r0 t ∪ cleanWx C nodeGeom r0 rule t) B 1 F1)
    (hown1 : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) F1.proc)
    (hP1 : SoundPool13 F1 P1)
    (T : FixPoolTable) (hT : T.closedOK = true) (ctrl : ℕ → ℕ)
    (hinit : poolLeBool DP10.leBool (T.poolAt (ctrl 0))
      (poolInitRunFromFrontier F1.qCur.isSome false (ctx.subColState 0).hasL (ctx.subColState 0).qExt P1) = true)
    (hstep : ∀ j < intLen C (cycShift (numIntervals_pos C) r0 t) - 5,
      (ctrl j, ctrl (j + 1),
        (ctx.subRawBranch j).params (ctx.subRawState j) (ctx.subColState (j + 1))) ∈ T.edges)
    (P_out : List DP13)
    (hexit : let sz := intLen C (cycShift (numIntervals_pos C) r0 t) - 4
      let s := ctx.subRawState (sz - 1)
      poolLeBool DP13.leBool P_out
        (poolStepPlain13 0 etL true false
          (poolExtractRunToFrontier (decide (2 ≤ sz)) s.prevPrev.hasR s.prev.hasR s.prev.hasL
            s.merged false false 1 (T.poolAt (ctrl (sz - 1))))) = true) :
    ∃ G : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) etL (.std G) ∧
      SoundJuncPool (.std G) (.std P_out) ∧
      WinInv3 C nodeGeom r0 rule 0 (t + 1) (.std G) := by
  let rt := cycShift (numIntervals_pos C) r0 t
  have hlen_rt : intLen C (cycShift (numIntervals_pos C) r0 t) = intLen C rt := rfl
  let sz := intLen C rt - 4
  have hsz_eq : intLen C (cycShift (numIntervals_pos C) r0 t) - 4 = sz := rfl
  have hsz : 1 ≤ sz := by omega
  have hE_eq : 1 + sz + 3 = intLen C rt := by omega
  have hb := OuterMidCorner.blockOf_lt_length nodeGeom ht
  have hWx := subRunWxSep_protectedWx hg hcf ht hnm1 hhasT ctx hsmall hE_eq (htri (1 + sz + 1) (by omega) (by omega))
  have hU := subRunUSep_empty ctx (1 + sz + 2) (fun i _ => hU_eq i)
  obtain ⟨hEsep, hp2_sep, hq2_sep, hp1_nbs, hfut_ch, hWx_ch_clean, hq1_nc, hq1_only, hq1_cur⟩ :=
    subEntrySep_of_plainMid1 hg hcf ht hnm1 hhasT ctx (E := 1 + sz + 2) hsmall hsz (by omega) (by omega)
      (htri 1 le_rfl (by omega)) (fun j hj1 hj2 => htri j (by omega) (by omega)) hbase hmid
  have hW_ch_not : ∀ v, v ∈ plainWint C r0 t ∪ cleanWx C nodeGeom r0 rule t →
      v ∉ B.charged → v ≠ ivP C rt 0 → v ∉ F1.charged := by
    intro v hvW hvB hvp0 hvch
    rcases hmid.hch v hvch with hB | ⟨hqB, _⟩ | ⟨_, hnotW⟩ | ⟨i, hi, he⟩ | ⟨i, hi, _⟩
    · exact hvB hB
    · rw [hbase.hq_none] at hqB; cases hqB
    · exact hnotW hvW
    · have hi0 : i = 0 := by omega
      subst hi0; exact hvp0 he
    · omega
  have hWx_ch : ∀ y ∈ ProtectedWx C nodeGeom r0 rule t (1 + sz), y ∉ F1.charged := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy1
    · exact hW_ch_not _ (Finset.mem_union_left _ (mem_plainWint.mpr (Or.inl ⟨1 + sz + 3, by omega, rfl⟩)))
        (hbase.hdeep hb (C.mem_X _) (interval_p_rightDeep hg ht hnm1 (j := 1 + sz + 3) (by omega) (by omega))).1
        (interval_p_p_dist_gt_one C rt (j₁ := 0) (j₂ := 1 + sz + 3) (by omega) (by omega)).2.2.symm
    · rcases Finset.mem_insert.mp hy1 with rfl | hyC
      · intro hc
        have htrE : isTriEdge M.X C (intVert C rt (1 + sz + 2)) := by
          simpa only [isTriEdge, ivQ, next_intVert] using F1.hcharged_sub hc
        exact hW_ch_not _ (Finset.mem_union_left _ (mem_plainWint.mpr (Or.inr ⟨1 + sz + 2, by omega, htrE, rfl⟩)))
          (hbase.hdeep hb (ivQ_mem_X C rt htrE)
            (interval_q_rightDeep hg ht hnm1 (j := 1 + sz + 2) (by omega) (by omega) htrE)).1
          (interval_p_q_dist_gt_one_right C rt ctx.hT (j₁ := 0) (j₂ := 1 + sz + 2) (by omega) (by omega)).2.2.symm hc
      · exact hWx_ch_clean y hyC
  have hWx0 : ∀ y ∈ ProtectedWx C nodeGeom r0 rule t (1 + sz), ivP C rt 1 ≠ y ∧ ivQ C rt 1 ≠ y := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy1
    · exact ⟨(interval_p_p_dist_gt_one C rt (j₁ := 1) (j₂ := 1 + sz + 3) (by omega) (by omega)).2.2,
        (interval_p_q_dist_gt_one_left C rt ctx.hT (j₁ := 1) (j₂ := 1 + sz + 3) (by omega) (by omega)).2.2⟩
    · rcases Finset.mem_insert.mp hy1 with rfl | hyC
      · exact ⟨(interval_p_q_dist_gt_one_right C rt ctx.hT (j₁ := 1) (j₂ := 1 + sz + 2) (by omega) (by omega)).2.2,
          (interval_q_q_dist_gt_one C rt ctx.hT (j₁ := 1) (j₂ := 1 + sz + 2) (by omega) (by omega)).2.2⟩
      · exact ⟨(OuterGeomDischarge.deep_cleanWx_sep hcf ht hnm1
            (interval_p_leftDeep hg ht hnm1 (j := 1) (by omega)) hyC).2.2,
          (OuterGeomDischarge.deep_cleanWx_sep hcf ht hnm1
            (interval_q_leftDeep hg ht hnm1 (j := 1) (by omega) (htri 1 le_rfl (by omega))) hyC).2.2⟩
  obtain ⟨F2, hR0, hW0, hown2, hP2⟩ := sub_init_fromFrontier_win hg ht hnm1 ctx hsmall hsz false
    (E := 1 + sz + 2) (by omega) (by omega) hU
    (by rw [hU_eq ⟨0, by omega⟩]; simp only [Nat.add_zero, Finset.sdiff_self, Finset.empty_subset])
    hWx0 (fun _ h => absurd h (Finset.notMem_empty _))
    (htri 1 le_rfl (by omega)) (hdeg_clean 2 le_rfl (by omega)) hmid.hcov hP1 hmid.hpre hown1 hp1_nbs
    hWx_ch hfut_ch
    ⟨Finset.disjoint_empty_right _, fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _)⟩
    (fun u hu => by rw [hmid.hs] at hu; cases hu) hp2_sep hq2_sep hEsep false (fun h => by cases h)
    (fun _ => ⟨hq1_nc, hq1_only, fun q hq => by
      obtain ⟨rfl, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hq1_cur q hq
      refine ⟨h1, h2, h3, h4, h5, h6, fun y hy => ?_, fun _ h => absurd h (Finset.notMem_empty _), h8⟩
      rcases Finset.mem_insert.mp hy with rfl | hy1
      · exact (interval_p_q_dist_gt_one_left C rt ctx.hT (j₁ := 0) (j₂ := 1 + sz + 3) (by omega) (by omega)).2.2
      · rcases Finset.mem_insert.mp hy1 with rfl | hyC
        · exact (interval_q_q_dist_gt_one C rt ctx.hT (j₁ := 0) (j₂ := 1 + sz + 2) (by omega) (by omega)).2.2
        · exact h7 y hyC⟩)
  have hP2' : AnchoredPrepay.SoundPool10Pre F1.proc (subEntryPending ctx false false) F2 F1.proc
      (subActivePending ctx false false 0) (T.poolAt (ctrl 0)) :=
    subSoundPool10Pre_of_poolLeBool (by simpa only [subEffCol_false] using hinit) hP2
  obtain ⟨nextBase, G, hRG, hWG, hownG, hPG⟩ :=
    sub_v10_ctrl_run_win hg ht hnm1 hhasT ctx hsmall (by simp) T hT ctrl (L := sz - 1) (by omega)
      (fun j hj => by simpa only [subEffRawState_false, subEffCol_false] using hstep j (by omega))
      hEsep hR0 hW0 hWx hU hown2 hP2'
  have hpEnd_na : ivP C rt (1 + sz + 3) ∉ F1.proc := fun hx => by
    rcases hmid.hproc _ hx with hxB | ⟨i, hi1, hi2, he⟩
    · exact ((hbase.hdeep hb (C.mem_X _) (interval_p_rightDeep hg ht hnm1 (j := 1 + sz + 3) (by omega) (by omega))).2 _ hxB).2.2 rfl
    · have hi : i = 1 := by omega
      subst hi
      exact (interval_p_p_dist_gt_one C rt (j₁ := 1) (j₂ := 1 + sz + 3) (by omega) (by omega)).2.2 he.symm
  have hqEnd_na : ivQ C rt (1 + sz + 2) ∉ F1.proc := fun hx => by
    rcases hmid.hproc _ hx with hxB | ⟨i, hi1, hi2, he⟩
    · have htrE : isTriEdge M.X C (intVert C rt (1 + sz + 2)) := by
        simpa only [isTriEdge, ivQ, next_intVert] using B.hproc_sub hxB
      exact ((hbase.hdeep hb (ivQ_mem_X C rt htrE)
        (interval_q_rightDeep hg ht hnm1 (j := 1 + sz + 2) (by omega) (by omega) htrE)).2 _ hxB).2.2 rfl
    · have hi : i = 1 := by omega
      subst hi
      exact (interval_p_q_dist_gt_one_right C rt ctx.hT (j₁ := 1) (j₂ := 1 + sz + 2) (by omega) (by omega)).2.2 he.symm
  obtain ⟨F', hF'cov, hF'P, hF'inv⟩ :=
    subRunWin_extract_endDefect_winInv3 hg hcf ht hnm1 ctx hsmall hsz hE_eq
      (hdeg_clean (1 + sz + 1) (by omega) (by omega))
      (htri (1 + sz + 1) (by omega) (by omega))
      (by simpa only [show intLen C (cycShift (numIntervals_pos C) r0 t) - 1 = 1 + sz + 2 by omega] using hdefect)
      hEsep hWx hRG hWG hownG hPG hpEnd_na hqEnd_na etL
      (by simpa only [show intLen C (cycShift (numIntervals_pos C) r0 t) - 1 = 1 + sz + 2 by omega] using hetL)
  exact ⟨F', hF'cov, SoundPool13.of_poolLeBool hexit hF'P, hF'inv⟩

/-- **Exact V10 Double-Defect (`E5_5`, `E5_nt`, `Ent_5`, `Ent_nt`) Standard-Entry Execution into `WinInv3`.**
Covers ALL `k = D - 3`: `k = 0` (`D = 3`), `k = 1` (`D = 4`), `k = 2` (`D = 5, sz = 1`), and `k ≥ 3`
(`D ≥ 6, sz = k - 1`) with exact `qExt ∈ {0, 1}`, exact `uS`/`uR`, and arbitrary `ctrl : ℕ → ℕ`. -/
theorem double_defect_v10_std_winInv3 {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
    {rule : RuleSpec} (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    (et0 etL : Bool) (ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = et0)
    (hD : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card ≤ 4 + (if et0 then 1 else 0))
    (hdeg_clean : ∀ j, 2 ≤ j → j + 1 < intLen C (cycShift (numIntervals_pos C) r0 t) →
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4)
    (htri : ∀ j, 1 ≤ j → j + 1 < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (hdefect : EndDefectAt C (cycShift (numIntervals_pos C) r0 t)
      (intLen C (cycShift (numIntervals_pos C) r0 t) - 1))
    (hetL : etL = true ↔ isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t)
      (intLen C (cycShift (numIntervals_pos C) r0 t) - 1)))
    {Fs : Frontier M} {P : List DP13} {tL_in : Bool} {em_in : ℕ}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in (.std Fs))
    (hP : SoundPool13 Fs P) (hinv : WinInv3 C nodeGeom r0 rule em_in t (.std Fs))
    (hem_in : em_in ≠ 1 ∨ t = 0)
    (P_out : List DP13)
    (hK0 : intLen C (cycShift (numIntervals_pos C) r0 t) = 3 →
      poolLeBool DP13.leBool P_out
        (poolStepPlain13 0 etL true false
          (poolStepPlain13 1 true et0 false
            (poolStepPlain13 1 et0 tL_in (tL_in && et0)
              (poolPrepNonM1 tL_in et0 (t == 0) em_in P)))) = true)
    (hK1 : intLen C (cycShift (numIntervals_pos C) r0 t) = 4 →
      poolLeBool DP13.leBool P_out
        (poolStepPlain13 0 etL true false
          (poolStepPlain13 1 true true false
            (poolStepPlain13 0 true et0 false
              (poolStepPlain13 1 et0 tL_in (tL_in && et0)
                (poolPrepNonM1 tL_in et0 (t == 0) em_in P))))) = true)
    (hK2 : 5 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) →
      let rt := cycShift (numIntervals_pos C) r0 t
      let sz := intLen C rt - 4
      ∃ (ctx : SubStripCtx C rt 1 sz) (T : FixPoolTable) (ctrl : ℕ → ℕ),
        ctx.subConc 0 (sz + 1) < 600 * ddeg ∧
        (∀ i : Fin sz, ctx.U i = v10Upper C rt (1 + i.val + 1)) ∧
        T.closedOK = true ∧
        poolLeBool DP10.leBool (T.poolAt (ctrl 0))
          (poolInitRunFromFrontier et0 false (ctx.subColState 0).hasL (ctx.subColState 0).qExt
            (poolStepPlain13 1 et0 tL_in (tL_in && et0)
              (poolPrepNonM1 tL_in et0 (t == 0) em_in P))) = true ∧
        (∀ j < sz - 1,
          (ctrl j, ctrl (j + 1),
            (ctx.subRawBranch j).params (ctx.subRawState j) (ctx.subColState (j + 1))) ∈ T.edges) ∧
        (let s := ctx.subRawState (sz - 1)
         poolLeBool DP13.leBool P_out
          (poolStepPlain13 0 etL true false
            (poolExtractRunToFrontier (decide (2 ≤ sz)) s.prevPrev.hasR s.prev.hasR s.prev.hasL
              s.merged false false 1 (T.poolAt (ctrl (sz - 1))))) = true)) :
    ∃ G : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) etL (.std G) ∧
      SoundJuncPool (.std G) (.std P_out) ∧
      WinInv3 C nodeGeom r0 rule 0 (t + 1) (.std G) := by
  let rt := cycShift (numIntervals_pos C) r0 t
  have hlen_rt : intLen C (cycShift (numIntervals_pos C) r0 t) = intLen C rt := rfl
  have htri0_iff : et0 = true ↔ isTriEdge M.X C (intVert C rt 0) := by
    cases het : et0 with
    | false =>
      have hnt := (hg.hmatch t ht).2.2.2.2.2.2.1 (ht0.trans het) hnm1
      exact iff_of_false (by decide) (by simpa only [intVert_zero] using hnt)
    | true =>
      have htr := (hg.hmatch t ht).2.2.2.2.2.1 (ht0.trans het)
      exact iff_of_true rfl (by simpa only [intVert_zero] using htr)
  by_cases h3 : intLen C rt = 3
  · obtain ⟨F, -, -, -, -, hs_ne1, hs_t0, hqF, -, hPF, hpre⟩ :=
      winInv3_prep_nonM1_std hg hcf ht hnm1 ht0.symm rfl hcov hP hinv
    have hsF : F.sCur = none := hem_in.elim hs_ne1 hs_t0
    let e : ℕ → Bool := fun j => if j = 0 then et0 else if j = 1 then true else etL
    have he : ∀ j, j < 3 → (e j = true ↔ isTriEdge M.X C (intVert C rt j)) := by
      intro j hj
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
      · simpa [e] using htri0_iff
      · simp only [e, show (1 : ℕ) ≠ 0 by decide, ite_false, ite_true]
        exact iff_of_true trivial (htri 1 le_rfl (by omega))
      · simp only [e, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false]
        simpa only [show intLen C (cycShift (numIntervals_pos C) r0 t) - 1 = 2 by omega] using hetL
    have hdeg2 : (unitNbs M.X (ivP C rt 2)).card ≤ 1 + 2 + (e 1).toNat + (e 2).toNat := by
      have hdef2 : EndDefectAt C rt 2 := by
        simpa only [show intLen C (cycShift (numIntervals_pos C) r0 t) - 1 = 2 by omega] using hdefect
      rcases hdef2 with h4 | ⟨htr2, h5⟩
      · simp only [e, show (1 : ℕ) ≠ 0 by decide, ite_false, ite_true, show (2 : ℕ) ≠ 0 by decide,
          show (2 : ℕ) ≠ 1 by decide, Bool.toNat_true]; omega
      · have het_t : etL = true := hetL.mpr (by
          simpa only [show intLen C (cycShift (numIntervals_pos C) r0 t) - 1 = 2 by omega] using htr2)
        simp only [e, show (1 : ℕ) ≠ 0 by decide, ite_false, ite_true, show (2 : ℕ) ≠ 0 by decide,
          show (2 : ℕ) ≠ 1 by decide, het_t, Bool.toNat_true]; omega
    obtain ⟨G, hGcov, hGP, hGinv2⟩ := OuterV10Corners.endpoint_three_std_exact hg hcf ht hnm1 h3
      hpre hPF hsF e he 1 1 (by cases et0 <;> simpa [e] using hdeg1) hdeg2
    exact ⟨G, by simpa [e] using hGcov,
      SoundPool13.of_poolLeBool (by
        simp only [e, hqF, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
          show (2 : ℕ) ≠ 1 by decide, ite_false, ite_true]
        exact hK0 h3) hGP,
      winInv3_of_winInv2_em_ne1 (by decide) hGinv2⟩
  · by_cases h4 : intLen C rt = 4
    · obtain ⟨F, -, -, -, -, hs_ne1, hs_t0, hqF, -, hPF, hpre⟩ :=
        winInv3_prep_nonM1_std hg hcf ht hnm1 ht0.symm rfl hcov hP hinv
      have hsF : F.sCur = none := hem_in.elim hs_ne1 hs_t0
      let e : ℕ → Bool := fun j => if j = 0 then et0 else if j = 3 then etL else true
      have he : ∀ j, j < 4 → (e j = true ↔ isTriEdge M.X C (intVert C rt j)) := by
        intro j hj
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
        · simpa [e] using htri0_iff
        · simp only [e, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 3 by decide, ite_false]
          exact iff_of_true trivial (htri 1 le_rfl (by omega))
        · simp only [e, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 3 by decide, ite_false]
          exact iff_of_true trivial (htri 2 (by omega) (by omega))
        · simp only [e, show (3 : ℕ) ≠ 0 by decide, ite_false, ite_true]
          simpa only [show intLen C (cycShift (numIntervals_pos C) r0 t) - 1 = 3 by omega] using hetL
      obtain ⟨G, hGcov, hGP, hGinv2⟩ := OuterV10Corners.endpoint_four_std_exact hg hcf ht hnm1 h4
        hpre hPF hsF e he 1 0 1 (fun j hj => by
          rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
          · cases et0 <;> simpa [e] using hdeg1
          · have h2 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (1 + 1))).card = 4 :=
              hdeg_clean 2 le_rfl (by omega)
            simp only [e, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 3 by decide,
              show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 3 by decide, ite_false, ite_true, Bool.toNat_true]
            omega
          · have hdef3 : EndDefectAt C rt 3 := by
              simpa only [show intLen C (cycShift (numIntervals_pos C) r0 t) - 1 = 3 by omega] using hdefect
            rcases hdef3 with hd4 | ⟨htr3, hd5⟩
            · simp only [e, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≠ 3 by decide,
                show (3 : ℕ) ≠ 0 by decide, ite_false, ite_true, Bool.toNat_true]
              have hd4' : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (2 + 1))).card ≤ 4 := hd4
              omega
            · have het_t : etL = true := hetL.mpr (by
                simpa only [show intLen C (cycShift (numIntervals_pos C) r0 t) - 1 = 3 by omega] using htr3)
              simp only [e, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≠ 3 by decide,
                show (3 : ℕ) ≠ 0 by decide, ite_false, ite_true, het_t, Bool.toNat_true]
              have hd5' : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (2 + 1))).card ≤ 5 := hd5
              omega)
      exact ⟨G, by simpa [e] using hGcov,
        SoundPool13.of_poolLeBool (by
          simp only [e, hqF, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 3 by decide,
            show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 3 by decide, show (3 : ℕ) ≠ 0 by decide,
            ite_false, ite_true]
          exact hK1 h4) hGP,
        winInv3_of_winInv2_em_ne1 (by decide) hGinv2⟩
    · have h5 : 5 ≤ intLen C rt := by omega
      obtain ⟨ctx, T, ctrl, hsmall, hU_eq, hTok, hinit, hstep, hexit⟩ := hK2 h5
      obtain ⟨B, F1, hq1, hbase, hmid, hown1, hP1⟩ :=
        sub_plain_step0_std hg hcf ht hnm1 et0 ht0 (by omega) hdeg1 (htri 1 le_rfl (by omega)) hcov hP hinv hem_in
      exact double_defect_v10_plainMid_exec hg hcf ht hnm1 hhasT h5 ctx hsmall hU_eq hdeg_clean htri
        hdefect etL hetL hbase hmid hown1 hP1 T hTok ctrl (by rw [hq1]; exact hinit) hstep P_out hexit

/-- **Exact V10 Double-Defect (`E5_5`, `E5_nt`, `Ent_5`, `Ent_nt`) M1-Entry Execution into `WinInv3`.**
Covers ALL `k = 0, 1, 2, ≥ 3` and BOTH `et0 = true` (`E5_*`) and `et0 = false` (`Ent_*`). -/
theorem double_defect_v10_m1_winInv3 {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
    {rule : RuleSpec} (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    (et0 etL : Bool) (ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = et0)
    (hD : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 t))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) 1)).card ≤ 4 + (if et0 then 1 else 0))
    (hdeg_clean : ∀ j, 2 ≤ j → j + 1 < intLen C (cycShift (numIntervals_pos C) r0 t) →
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4)
    (htri : ∀ j, 1 ≤ j → j + 1 < intLen C (cycShift (numIntervals_pos C) r0 t) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (hdefect : EndDefectAt C (cycShift (numIntervals_pos C) r0 t)
      (intLen C (cycShift (numIntervals_pos C) r0 t) - 1))
    (hetL : etL = true ↔ isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t)
      (intLen C (cycShift (numIntervals_pos C) r0 t) - 1)))
    {Fm : M1OutFrontier M} {P : List DP14} {em_in : ℕ}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P) (hinv : WinInv3 C nodeGeom r0 rule em_in t (.m1 Fm))
    (P_out : List DP13)
    (hK0 : intLen C (cycShift (numIntervals_pos C) r0 t) = 3 →
      poolLeBool DP13.leBool P_out
        (if et0 then
          poolStepPlain13 0 etL true false (poolStepPlain13 1 true true false (poolStepA5FromM1 P))
         else
          poolStepPlain13 0 etL true false
            (poolStepPlain13 1 true false false
              (poolStepPlain13 1 false false false (DPEval.poolChargeXp13 1 (poolCloseM1NonTri P))))) = true)
    (hK1 : intLen C (cycShift (numIntervals_pos C) r0 t) = 4 →
      poolLeBool DP13.leBool P_out
        (if et0 then
          poolStepPlain13 0 etL true false
            (poolStepPlain13 1 true true false (poolStepPlain13 0 true true false (poolStepA5FromM1 P)))
         else
          poolStepPlain13 0 etL true false
            (poolStepPlain13 1 true true false
              (poolStepPlain13 0 true false false
                (poolStepPlain13 1 false false false (DPEval.poolChargeXp13 1 (poolCloseM1NonTri P)))))) = true)
    (hK2 : 5 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) →
      let rt := cycShift (numIntervals_pos C) r0 t
      let sz := intLen C rt - 4
      let P1 := if et0 then poolStepA5FromM1 P
                else poolStepPlain13 1 false false false (DPEval.poolChargeXp13 1 (poolCloseM1NonTri P))
      ∃ (ctx : SubStripCtx C rt 1 sz) (T : FixPoolTable) (ctrl : ℕ → ℕ),
        ctx.subConc 0 (sz + 1) < 600 * ddeg ∧
        (∀ i : Fin sz, ctx.U i = v10Upper C rt (1 + i.val + 1)) ∧
        T.closedOK = true ∧
        poolLeBool DP10.leBool (T.poolAt (ctrl 0))
          (poolInitRunFromFrontier et0 false (ctx.subColState 0).hasL (ctx.subColState 0).qExt P1) = true ∧
        (∀ j < sz - 1,
          (ctrl j, ctrl (j + 1),
            (ctx.subRawBranch j).params (ctx.subRawState j) (ctx.subColState (j + 1))) ∈ T.edges) ∧
        (let s := ctx.subRawState (sz - 1)
         poolLeBool DP13.leBool P_out
          (poolStepPlain13 0 etL true false
            (poolExtractRunToFrontier (decide (2 ≤ sz)) s.prevPrev.hasR s.prev.hasR s.prev.hasL
              s.merged false false 1 (T.poolAt (ctrl (sz - 1))))) = true)) :
    ∃ G : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) etL (.std G) ∧
      SoundJuncPool (.std G) (.std P_out) ∧
      WinInv3 C nodeGeom r0 rule 0 (t + 1) (.std G) := by
  let rt := cycShift (numIntervals_pos C) r0 t
  have hlen_rt : intLen C (cycShift (numIntervals_pos C) r0 t) = intLen C rt := rfl
  have hT := hg.hT_bound t ht hnm1
  by_cases h3 : intLen C rt = 3
  · cases het : et0 with
    | false =>
      have ht0' : (nodeGeom (rule.nodes[t]'ht)).t0 = false := ht0.trans het
      have hnt0 : ¬ isTriEdge M.X C (intVert C rt 0) := by
        rw [intVert_zero]; exact (hg.hmatch t ht).2.2.2.2.2.2.1 ht0' hnm1
      obtain ⟨F0, hq0, hs0, hpre0, hPF0⟩ := OuterV10Corners.ant_from_m1_prepare_exact hg hcf ht hnm1 ht0' hcov hP hinv.h2
      let e : ℕ → Bool := fun j => if j = 0 then false else if j = 1 then true else etL
      have he : ∀ j, j < 3 → (e j = true ↔ isTriEdge M.X C (intVert C rt j)) := by
        intro j hj
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
        · simp only [e, ite_true]; exact iff_of_false (by decide) hnt0
        · simp only [e, show (1 : ℕ) ≠ 0 by decide, ite_false, ite_true]
          exact iff_of_true trivial (htri 1 le_rfl (by omega))
        · simp only [e, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false]
          simpa only [show intLen C (cycShift (numIntervals_pos C) r0 t) - 1 = 2 by omega] using hetL
      have hdeg2 : (unitNbs M.X (ivP C rt 2)).card ≤ 1 + 2 + (e 1).toNat + (e 2).toNat := by
        have hdef2 : EndDefectAt C rt 2 := by
          simpa only [show intLen C (cycShift (numIntervals_pos C) r0 t) - 1 = 2 by omega] using hdefect
        rcases hdef2 with hd4 | ⟨htr2, hd5⟩
        · simp only [e, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
            ite_false, ite_true, Bool.toNat_true]; omega
        · have het_t : etL = true := hetL.mpr (by
            simpa only [show intLen C (cycShift (numIntervals_pos C) r0 t) - 1 = 2 by omega] using htr2)
          simp only [e, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
            ite_false, ite_true, het_t, Bool.toNat_true]; omega
      obtain ⟨G, hGcov, hGP, hGinv2⟩ := OuterV10Corners.endpoint_three_std_exact hg hcf ht hnm1 h3
        hpre0 hPF0 hs0 e he 1 1 (by simpa [e, het] using hdeg1) hdeg2
      exact ⟨G, by simpa [e] using hGcov,
        SoundPool13.of_poolLeBool (by simpa [e, hq0, het] using hK0 h3) hGP,
        winInv3_of_winInv2_em_ne1 (by decide) hGinv2⟩
    | true =>
      have ht0' : (nodeGeom (rule.nodes[t]'ht)).t0 = true := ht0.trans het
      have htr0 : isTriEdge M.X C (intVert C rt 0) := by
        rw [intVert_zero]; exact (hg.hmatch t ht).2.2.2.2.2.1 ht0'
      have hW := OuterS3Exec.plainW_junc hg hcf ht hnm1 (OuterV10Corners.juncThirdSep_of_lastNt hg hcf ht hnm1)
      obtain ⟨F1, hbase, hmid, hown1, hP1⟩ := OuterV10Corners.a5_from_m1_plainMid_exact hg hcf ht hnm1 ht0'
        (by omega) hcov hP hinv.h2 hW (by simpa [het] using hdeg1) (htri 1 le_rfl (by omega))
      let e : ℕ → Bool := fun j => if j = 2 then etL else true
      have he : ∀ j, j < intLen C rt → (e j = true ↔ isTriEdge M.X C (intVert C rt j)) := by
        intro j hj
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
        · simp only [e, show (0 : ℕ) ≠ 2 by decide, ite_false]; exact iff_of_true trivial htr0
        · simp only [e, show (1 : ℕ) ≠ 2 by decide, ite_false]; exact iff_of_true trivial (htri 1 le_rfl (by omega))
        · simp only [e, ite_true]
          simpa only [show intLen C (cycShift (numIntervals_pos C) r0 t) - 1 = 2 by omega] using hetL
      have hdeg2 : (unitNbs M.X (ivP C rt 2)).card ≤ 1 + 2 + (e 1).toNat + (e 2).toNat := by
        have hdef2 : EndDefectAt C rt 2 := by
          simpa only [show intLen C (cycShift (numIntervals_pos C) r0 t) - 1 = 2 by omega] using hdefect
        rcases hdef2 with hd4 | ⟨htr2, hd5⟩
        · simp only [e, show (1 : ℕ) ≠ 2 by decide, ite_false, ite_true, Bool.toNat_true]; omega
        · have het_t : etL = true := hetL.mpr (by
            simpa only [show intLen C (cycShift (numIntervals_pos C) r0 t) - 1 = 2 by omega] using htr2)
          simp only [e, show (1 : ℕ) ≠ 2 by decide, ite_false, ite_true, het_t, Bool.toNat_true]; omega
      obtain ⟨F2, hmid2, hown2, hP2⟩ := OuterMntiExec.plainB_step_mid hg ht hnm1 hbase hW (k := 0) (by omega)
        hmid hown1 hP1 he (fun _ _ => (ivQ_succ_dist_ge_one C rt hT (j := 0) (by omega)).2) 1
        (plainK_ext_le hT he (k := 1) (by omega) hdeg2)
      obtain ⟨G, hGcov, hGP, hGinv2⟩ := OuterMntiExec.plainB_stepLast_finish hg hcf ht hnm1 hbase hW
        (OuterS3Exec.plainWjunc_fut C nodeGeom r0 rule t) (k := 1) (by omega) hmid2 hown2 hP2 he
        (fun _ _ => (ivQ_succ_dist_ge_one C rt hT (j := 1) (by omega)).2)
      exact ⟨G, by simpa [e] using hGcov,
        SoundPool13.of_poolLeBool (by simpa [e, het] using hK0 h3) hGP,
        winInv3_of_winInv2_em_ne1 (by decide) hGinv2⟩
  · by_cases h4 : intLen C rt = 4
    · cases het : et0 with
      | false =>
        have ht0' : (nodeGeom (rule.nodes[t]'ht)).t0 = false := ht0.trans het
        have hnt0 : ¬ isTriEdge M.X C (intVert C rt 0) := by
          rw [intVert_zero]; exact (hg.hmatch t ht).2.2.2.2.2.2.1 ht0' hnm1
        obtain ⟨F0, hq0, hs0, hpre0, hPF0⟩ := OuterV10Corners.ant_from_m1_prepare_exact hg hcf ht hnm1 ht0' hcov hP hinv.h2
        let e : ℕ → Bool := fun j => if j = 0 then false else if j = 3 then etL else true
        have he : ∀ j, j < 4 → (e j = true ↔ isTriEdge M.X C (intVert C rt j)) := by
          intro j hj
          rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
          · simp only [e, ite_true]; exact iff_of_false (by decide) hnt0
          · simp only [e, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 3 by decide, ite_false]
            exact iff_of_true trivial (htri 1 le_rfl (by omega))
          · simp only [e, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 3 by decide, ite_false]
            exact iff_of_true trivial (htri 2 (by omega) (by omega))
          · simp only [e, show (3 : ℕ) ≠ 0 by decide, ite_false, ite_true]
            simpa only [show intLen C (cycShift (numIntervals_pos C) r0 t) - 1 = 3 by omega] using hetL
        obtain ⟨G, hGcov, hGP, hGinv2⟩ := OuterV10Corners.endpoint_four_std_exact hg hcf ht hnm1 h4
          hpre0 hPF0 hs0 e he 1 0 1 (fun j hj => by
            rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
            · simpa [e, het] using hdeg1
            · have h2 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (1 + 1))).card = 4 :=
                hdeg_clean 2 le_rfl (by omega)
              simp only [e, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 3 by decide,
                show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 3 by decide, ite_false, ite_true, Bool.toNat_true]
              omega
            · have hdef3 : EndDefectAt C rt 3 := by
                simpa only [show intLen C (cycShift (numIntervals_pos C) r0 t) - 1 = 3 by omega] using hdefect
              rcases hdef3 with hd4 | ⟨htr3, hd5⟩
              · simp only [e, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≠ 3 by decide,
                  show (3 : ℕ) ≠ 0 by decide, ite_false, ite_true, Bool.toNat_true]
                have hd4' : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (2 + 1))).card ≤ 4 := hd4
                omega
              · have het_t : etL = true := hetL.mpr (by
                  simpa only [show intLen C (cycShift (numIntervals_pos C) r0 t) - 1 = 3 by omega] using htr3)
                simp only [e, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≠ 3 by decide,
                  show (3 : ℕ) ≠ 0 by decide, ite_false, ite_true, het_t, Bool.toNat_true]
                have hd5' : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (2 + 1))).card ≤ 5 := hd5
                omega)
        exact ⟨G, by simpa [e] using hGcov,
          SoundPool13.of_poolLeBool (by simpa [e, hq0, het] using hK1 h4) hGP,
          winInv3_of_winInv2_em_ne1 (by decide) hGinv2⟩
      | true =>
        have ht0' : (nodeGeom (rule.nodes[t]'ht)).t0 = true := ht0.trans het
        have htr0 : isTriEdge M.X C (intVert C rt 0) := by
          rw [intVert_zero]; exact (hg.hmatch t ht).2.2.2.2.2.1 ht0'
        have hW := OuterS3Exec.plainW_junc hg hcf ht hnm1 (OuterV10Corners.juncThirdSep_of_lastNt hg hcf ht hnm1)
        obtain ⟨F1, hbase, hmid, hown1, hP1⟩ := OuterV10Corners.a5_from_m1_plainMid_exact hg hcf ht hnm1 ht0'
          (by omega) hcov hP hinv.h2 hW (by simpa [het] using hdeg1) (htri 1 le_rfl (by omega))
        let e : ℕ → Bool := fun j => if j = 3 then etL else true
        have he : ∀ j, j < intLen C rt → (e j = true ↔ isTriEdge M.X C (intVert C rt j)) := by
          intro j hj
          rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
          · simp only [e, show (0 : ℕ) ≠ 3 by decide, ite_false]; exact iff_of_true trivial htr0
          · simp only [e, show (1 : ℕ) ≠ 3 by decide, ite_false]; exact iff_of_true trivial (htri 1 le_rfl (by omega))
          · simp only [e, show (2 : ℕ) ≠ 3 by decide, ite_false]; exact iff_of_true trivial (htri 2 (by omega) (by omega))
          · simp only [e, ite_true]
            simpa only [show intLen C (cycShift (numIntervals_pos C) r0 t) - 1 = 3 by omega] using hetL
        obtain ⟨F2, hmid2, hown2, hP2⟩ := OuterMntiExec.plainB_step_mid hg ht hnm1 hbase hW (k := 0) (by omega)
          hmid hown1 hP1 he (fun _ _ => (ivQ_succ_dist_ge_one C rt hT (j := 0) (by omega)).2) 0
          (plainK_ext_le hT he (k := 1) (by omega) (by
            have h2 : (unitNbs M.X (C.poly.v (intVert C (cycShift (numIntervals_pos C) r0 t) (1 + 1)))).card = 4 :=
              hdeg_clean 2 le_rfl (by omega)
            simp only [e, show (1 : ℕ) ≠ 3 by decide, show (2 : ℕ) ≠ 3 by decide, ite_false, Bool.toNat_true]
            omega))
        have hdeg3 : (unitNbs M.X (ivP C rt 3)).card ≤ 1 + 2 + (e 2).toNat + (e 3).toNat := by
          have hdef3 : EndDefectAt C rt 3 := by
            simpa only [show intLen C (cycShift (numIntervals_pos C) r0 t) - 1 = 3 by omega] using hdefect
          rcases hdef3 with hd4 | ⟨htr3, hd5⟩
          · simp only [e, show (2 : ℕ) ≠ 3 by decide, ite_false, ite_true, Bool.toNat_true]; omega
          · have het_t : etL = true := hetL.mpr (by
              simpa only [show intLen C (cycShift (numIntervals_pos C) r0 t) - 1 = 3 by omega] using htr3)
            simp only [e, show (2 : ℕ) ≠ 3 by decide, ite_false, ite_true, het_t, Bool.toNat_true]; omega
        obtain ⟨F3, hmid3, hown3, hP3⟩ := OuterMntiExec.plainB_step_mid hg ht hnm1 hbase hW (k := 1) (by omega)
          hmid2 hown2 hP2 he (fun _ _ => (ivQ_succ_dist_ge_one C rt hT (j := 1) (by omega)).2) 1
          (plainK_ext_le hT he (k := 2) (by omega) hdeg3)
        obtain ⟨G, hGcov, hGP, hGinv2⟩ := OuterMntiExec.plainB_stepLast_finish hg hcf ht hnm1 hbase hW
          (OuterS3Exec.plainWjunc_fut C nodeGeom r0 rule t) (k := 2) (by omega) hmid3 hown3 hP3 he
          (fun _ _ => (ivQ_succ_dist_ge_one C rt hT (j := 2) (by omega)).2)
        exact ⟨G, by simpa [e] using hGcov,
          SoundPool13.of_poolLeBool (by simpa [e, het] using hK1 h4) hGP,
          winInv3_of_winInv2_em_ne1 (by decide) hGinv2⟩
    · have h5 : 5 ≤ intLen C rt := by omega
      obtain ⟨ctx, T, ctrl, hsmall, hU_eq, hTok, hinit, hstep, hexit⟩ := hK2 h5
      obtain ⟨B, F1, hq1, hbase, hmid, hown1, hP1⟩ :=
        sub_plain_step0_m1 hg hcf ht hnm1 et0 ht0 (by omega) hdeg1 (htri 1 le_rfl (by omega)) hcov hP hinv
      exact double_defect_v10_plainMid_exec hg hcf ht hnm1 hhasT h5 ctx hsmall hU_eq hdeg_clean htri
        hdefect etL hetL hbase hmid hown1 hP1 T hTok ctrl (by rw [hq1]; exact hinit) hstep P_out hexit

/-- **Single-Interval Exact V10 Double-Defect Tail Refutation (`k = 0, 1, 2, ≥ 3`).** -/
theorem double_defect_v10_refute_single {nodeGeom : ℕ → GeomBlockSpec} {nodeT0 : ℕ → Bool}
    {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    (hlen1 : rule.nodes.length = 1) (hnodeT0 : ∀ n, nodeT0 n = (nodeGeom n).t0)
    (hla_deg : rule.la = 1 → (unitNbs M.X (C.poly.v (C.poly.prev (deg3Idx C r0)))).card ≤ 4)
    (hra_deg : rule.ra = 1 →
      (unitNbs M.X (C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 1))))).card ≤ 4)
    (hnm1 : (nodeGeom (rule.nodes[0]'(by omega))).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[0]'(by omega))).hasT = true)
    (et0 etL : Bool) (ht0 : (nodeGeom (rule.nodes[0]'(by omega))).t0 = et0)
    (hD : 3 ≤ intLen C (cycShift (numIntervals_pos C) r0 0))
    (hdeg1 : (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 0) 1)).card ≤ 4 + (if et0 then 1 else 0))
    (hdeg_clean : ∀ j, 2 ≤ j → j + 1 < intLen C (cycShift (numIntervals_pos C) r0 0) →
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 0) j)).card = 4)
    (htri : ∀ j, 1 ≤ j → j + 1 < intLen C (cycShift (numIntervals_pos C) r0 0) →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 0) j))
    (hdefect : EndDefectAt C (cycShift (numIntervals_pos C) r0 0)
      (intLen C (cycShift (numIntervals_pos C) r0 0) - 1))
    (hetL : etL = true ↔ isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 0)
      (intLen C (cycShift (numIntervals_pos C) r0 0) - 1)))
    (P_out : List DP13)
    (hK0 : intLen C (cycShift (numIntervals_pos C) r0 0) = 3 →
      let init := initStartPool rule.la (nodeT0 (rule.nodes.getD 0 0))
      poolLeBool DP13.leBool P_out
        (poolStepPlain13 0 etL true false
          (poolStepPlain13 1 true et0 false
            (poolStepPlain13 1 et0 init.2 (init.2 && et0)
              (poolPrepNonM1 init.2 et0 true 0 init.1)))) = true)
    (hK1 : intLen C (cycShift (numIntervals_pos C) r0 0) = 4 →
      let init := initStartPool rule.la (nodeT0 (rule.nodes.getD 0 0))
      poolLeBool DP13.leBool P_out
        (poolStepPlain13 0 etL true false
          (poolStepPlain13 1 true true false
            (poolStepPlain13 0 true et0 false
              (poolStepPlain13 1 et0 init.2 (init.2 && et0)
                (poolPrepNonM1 init.2 et0 true 0 init.1))))) = true)
    (hK2 : 5 ≤ intLen C (cycShift (numIntervals_pos C) r0 0) →
      let rt := cycShift (numIntervals_pos C) r0 0
      let sz := intLen C rt - 4
      let init := initStartPool rule.la (nodeT0 (rule.nodes.getD 0 0))
      ∃ (ctx : SubStripCtx C rt 1 sz) (T : FixPoolTable) (ctrl : ℕ → ℕ),
        ctx.subConc 0 (sz + 1) < 600 * ddeg ∧
        (∀ i : Fin sz, ctx.U i = v10Upper C rt (1 + i.val + 1)) ∧
        T.closedOK = true ∧
        poolLeBool DP10.leBool (T.poolAt (ctrl 0))
          (poolInitRunFromFrontier et0 false (ctx.subColState 0).hasL (ctx.subColState 0).qExt
            (poolStepPlain13 1 et0 init.2 (init.2 && et0)
              (poolPrepNonM1 init.2 et0 true 0 init.1))) = true ∧
        (∀ j < sz - 1,
          (ctrl j, ctrl (j + 1),
            (ctx.subRawBranch j).params (ctx.subRawState j) (ctx.subColState (j + 1))) ∈ T.edges) ∧
        (let s := ctx.subRawState (sz - 1)
         poolLeBool DP13.leBool P_out
          (poolStepPlain13 0 etL true false
            (poolExtractRunToFrontier (decide (2 ≤ sz)) s.prevPrev.hasR s.prev.hasR s.prev.hasL
              s.merged false false 1 (T.poolAt (ctrl (sz - 1))))) = true))
    (hclose : closeJuncPoolNonNeg (.std P_out) etL rule.ra = true) :
    False :=
  winInv3_single_refute hg hcf hlen1 hnodeT0 hla_deg hra_deg (em_out := 0) hclose fun Fs hcov0 hP0 hinv0 => by
    obtain ⟨G, hGcov, hGP, hGinv⟩ :=
      double_defect_v10_std_winInv3 hg hcf (t := 0) (by omega) hnm1 hhasT et0 etL ht0 hD hdeg1
        hdeg_clean htri hdefect hetL hcov0 hP0 hinv0 (Or.inr rfl) P_out hK0 hK1 hK2
    exact ⟨.std G, hGcov, hGP, hGinv⟩

end FamilyDoubleEnd

/-! ## Section 4: Family (d) — `m5i` (`deg(u5) ≤ 5` Budget & `deg(u5) = 6` Hexagon) -/

section FamilyM5i

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}

private lemma dot2_comm_se2 (x y : Plane) : dot2 x y = dot2 y x := by
  unfold dot2; ring

private lemma dot2_neg_right_se2 (x y : Plane) : dot2 x (-y) = -dot2 x y := by
  unfold dot2; simp only [PiLp.neg_apply]; ring

private lemma dot2_add_right_se2 (x y z : Plane) : dot2 x (y + z) = dot2 x y + dot2 x z := by
  unfold dot2; simp only [PiLp.add_apply]; ring

private lemma left_edge_term_se2 {γ θm θk θa' : ℝ} (h2 : γ ≤ θm + Real.pi)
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

private lemma ivP_ne_se2 {r : Fin (numIntervals C)} {j₁ j₂ : ℕ}
    (h : j₁ < j₂) (h2 : j₂ ≤ intLen C r + 1) : ivP C r j₁ ≠ ivP C r j₂ := by
  have hD5 := intLen_add_five_le_verts_length C r
  intro heq
  have hidx : intVert C r j₁ = intVert C r j₂ := C.poly.v_inj heq
  have hsh : intVert C r j₂ = shiftVert C (intVert C r j₁) (j₂ - j₁) := by
    show shiftVert C (deg3Idx C r) j₂ = shiftVert C (shiftVert C (deg3Idx C r) j₁) (j₂ - j₁)
    rw [shiftVert_add]; congr 1; omega
  refine shiftVert_ne_self_of_pos_lt C (intVert C r j₁) (by omega : 1 ≤ j₂ - j₁) (by omega) ?_
  rw [← hsh]; exact hidx.symm

private lemma m5_u5_mem_X {r : Fin (numIntervals C)} {L4 : ℕ} {u5 : Plane}
    (d : M5CornerData C r L4 u5) : u5 ∈ M.X := by
  have hN : u5 ∈ unitNbs M.X (ivP C r (L4 + 1)) := by rw [d.hnbs]; simp
  exact (Finset.mem_filter.mp hN).1

/-- Universal left-side separation of the degree-5 corner vertex `u5` for ALL `1 ≤ L4`:
`1 < dist u5 (ivP C r j)` (`j < L4`), `1 < dist u5 (ivQ C r j)` (`j < L4`), and
`1 < dist u5 (mergedApex C r j)` (`1 ≤ j < L4`, `CleanAt C r j`, `MergedAt C r j`). -/
private lemma m5_u5_left_sep {r : Fin (numIntervals C)} {L4 : ℕ} {u5 : Plane}
    (hT : intTEff C r ≤ 5 * Real.pi / 6) (d : M5CornerData C r L4 u5)
    (htri : ∀ j < L4, isTriEdge M.X C (intVert C r j)) :
    (∀ j < L4, 1 < dist u5 (ivP C r j)) ∧
    (∀ j < L4, 1 < dist u5 (ivQ C r j)) ∧
    (∀ j, 1 ≤ j → j < L4 → CleanAt C r j → MergedAt C r j →
      1 < dist u5 (mergedApex C r j)) := by
  have hD := d.hlen
  have hpi := Real.pi_pos
  have huX := m5_u5_mem_X d
  obtain ⟨hu, hlo, hhi⟩ := m5_corner_sector d
  have hdpL : 1 < dist u5 (ivP C r L4) :=
    lt_of_le_of_ne (M.hX huX (C.mem_X _) d.hne.1) (m5_corner_boundary_nonadjacent d).1.symm
  have hp_sep : ∀ j < L4, 1 < dist u5 (ivP C r j) := by
    intro j hj
    refine one_lt_dist_of_dot_nonpos (le_of_lt hdpL) (ivP_ne_se2 (by omega) (by omega)) ?_
    have hed := edge_uVec_eq C (deg3Idx C r) L4
    have hub : u5 - ivP C r L4 = uVec (walkAngle C (deg3Idx C r) L4) +
        uVec (cornerAngle C (deg3Idx C r) L4 u5) := by
      conv_lhs => rw [hu]
      rw [← hed]; simp only [ivP, intVert, shiftVert]; abel
    have hsum := polyline_diff_eq_sum_Ico C (deg3Idx C r) (by omega : j ≤ L4)
    change ivP C r L4 - ivP C r j = _ at hsum
    rw [show ivP C r j - ivP C r L4 = -(ivP C r L4 - ivP C r j) by abel,
      dot2_neg_right_se2, hub, hsum]
    apply neg_nonpos.mpr
    rw [dot2_comm_se2, dot2_sum_left]
    refine Finset.sum_nonneg fun n hn => ?_
    obtain ⟨hn1, hn2⟩ := Finset.mem_Ico.mp hn
    rw [dot2_comm_se2, dot2_add_left, dot2_uVec_eq_cos, dot2_uVec_eq_cos]
    have h1 := interval_walkAngle_span C r hT (k₁ := n) (k₂ := L4) (by omega) (by omega)
    have h2 := interval_walkAngle_span C r hT (k₁ := L4) (k₂ := L4 + 1) (by omega) (by omega)
    have h3 := interval_walkAngle_span C r hT (k₁ := n) (k₂ := L4 + 1) (by omega) (by omega)
    exact left_edge_term_se2 (by linarith) hlo h1.1 h2.1 h3.2
  have hq_sep : ∀ j < L4, 1 < dist u5 (ivQ C r j) := fun j hj =>
    corner_nb_q_left C r hT (m := L4) (a := L4) (a' := L4 + 1) hu (by linarith) hlo
      (by omega) (by omega) hhi (by omega) le_rfl (le_of_lt hdpL) (by omega)
  have ht_sep : ∀ j, 1 ≤ j → j < L4 → CleanAt C r j → MergedAt C r j →
      1 < dist u5 (mergedApex C r j) := by
    intro j hj1 hjL hcl hm
    have hang := (cleanAt_conc_le_600_of_merged hcl hm.1 hm.2).2
    rw [← pi_div_three_eq_ddeg, intConc_eq_walkAngle_sub] at hang
    have huq : u5 ≠ ivQ C r (j + 1) := by
      by_cases he : j + 1 = L4
      · rw [he]; exact d.hne.2.2.2.1
      · intro heq
        have hd := hq_sep (j + 1) (by omega)
        rw [heq, dist_self] at hd; linarith
    have htrj1 : isTriEdge M.X C (intVert C r (j + 1)) := by
      by_cases he : j + 1 = L4
      · rw [he]; exact d.htriL
      · exact htri (j + 1) (by omega)
    have hdist : 1 ≤ dist u5 (ivQ C r (j + 1)) := M.hX huX (ivQ_mem_X C r htrj1) huq
    exact corner_sector_merged_left_sep (a := L4) (b := L4 + 1) (c := L4 + 1) (j := j)
      hT (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hu hlo hhi hdist hang
  exact ⟨hp_sep, hq_sep, ht_sep⟩

/-- `SubRunUSep` for `U = {u5}` on the left sub-strip `ctxL` of an `m5i` interval, plus `p_0`/`q_0` separation. -/
private lemma subRunUSep_m5i_left {r : Fin (numIntervals C)} {L4 R4 : ℕ} {u5 : Plane}
    (hL4 : 1 ≤ L4) (d : M5CornerData C r L4 u5)
    (ctxL : SubStripCtx C r 0 L4) (ctxR : SubStripCtx C r L4 R4)
    (hM5ctx : M5iSubCtx C r L4 R4 u5 ctxL ctxR)
    (htri : ∀ j < L4, isTriEdge M.X C (intVert C r j)) :
    SubRunUSep C r ctxL (intLen C r) {u5} ∧
    (ivP C r 0 ≠ u5 ∧ ivQ C r 0 ≠ u5 ∧ dist (ivQ C r 0) u5 ≠ 1) ∧
    (v10Upper C r 1 \ ctxL.U ⟨0, by omega⟩ ⊆ {u5}) := by
  have hT := ctxL.hT
  have huX := m5_u5_mem_X d
  obtain ⟨hpL, hqL, htL⟩ := m5_u5_left_sep hT d htri
  obtain ⟨hpR, hqR⟩ := m5_corner_far_right hT d
  have hU_spec := hM5ctx.2.2.1
  have hUsep : SubRunUSep C r ctxL (intLen C r) {u5} := by
    refine ⟨by intro x hx; rw [Finset.mem_singleton.mp hx]; exact huX, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu j hj1 hj2
      rw [Finset.mem_singleton.mp hu]
      by_cases h1 : j < L4
      · exact fun h => by have := hpL j h1; rw [h, dist_self] at this; linarith
      · by_cases h2 : j = L4
        · subst h2; exact d.hne.1.symm
        · by_cases h3 : j = L4 + 1
          · subst h3; exact d.hne.2.1.symm
          · by_cases h4 : j = L4 + 2
            · subst h4; exact d.hne.2.2.1.symm
            · exact fun h => by have := hpR j (by omega) hj2; rw [h, dist_self] at this; linarith
    · intro u hu j hj1 hj2
      rw [Finset.mem_singleton.mp hu]
      by_cases h1 : j < L4
      · exact fun h => by have := hqL j h1; rw [h, dist_self] at this; linarith
      · by_cases h2 : j = L4
        · subst h2; exact d.hne.2.2.2.1.symm
        · by_cases h3 : j = L4 + 1
          · subst h3; exact d.hne.2.2.2.2.symm
          · exact fun h => by have := hqR j (by omega) hj2; rw [h, dist_self] at this; linarith
    · intro u hu k hk
      rw [Finset.mem_singleton.mp hu]
      rw [Nat.zero_add, dist_comm]
      exact ne_of_gt (hqL (k + 1) (by omega))
    · intro u hu k hk hm
      rw [Finset.mem_singleton.mp hu]
      have hcl : CleanAt C r (k + 1) := by
        simpa only [Nat.zero_add] using ctxL.hclean (k + 1) (by omega) hk
      have hd := htL (k + 1) (by omega) (by omega) hcl (by simpa only [Nat.zero_add] using hm)
      exact ⟨fun h => by rw [Nat.zero_add] at h; rw [h, dist_self] at hd; linarith,
        by rw [Nat.zero_add, dist_comm]; exact ne_of_gt hd⟩
    · intro u hu i hmem
      rw [Finset.mem_singleton.mp hu] at hmem
      rw [hU_spec i] at hmem
      split_ifs at hmem with hi
      · have hd := sub_upper_dist_q ctxL (by rw [hU_spec i]; simp [hi]; exact hmem)
        rw [Nat.zero_add, dist_comm] at hd
        exact (ne_of_gt (hqL (i.val + 1) hi)) hd
      · exact (Finset.notMem_erase u5 _) hmem
    · intro i _ x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.mp hx
      rw [hU_spec i] at hx2
      split_ifs at hx2 with hi
      · exact False.elim (hx2 (by simpa only [Nat.zero_add] using hx1))
      · by_contra hne
        exact hx2 (Finset.mem_erase.mpr ⟨Finset.mem_singleton.not.mp hne, by simpa only [Nat.zero_add] using hx1⟩)
  have h0_sep : ivP C r 0 ≠ u5 ∧ ivQ C r 0 ≠ u5 ∧ dist (ivQ C r 0) u5 ≠ 1 := by
    have hp0 := hpL 0 (by omega)
    have hq0 := hqL 0 (by omega)
    exact ⟨fun h => by rw [h, dist_self] at hp0; linarith,
      fun h => by rw [h, dist_self] at hq0; linarith,
      by rw [dist_comm]; exact ne_of_gt hq0⟩
  have hU0 : v10Upper C r 1 \ ctxL.U ⟨0, by omega⟩ ⊆ {u5} := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.mp hx
    rw [hU_spec ⟨0, by omega⟩] at hx2
    split_ifs at hx2 with hi
    · exact False.elim (hx2 hx1)
    · by_contra hne
      exact hx2 (Finset.mem_erase.mpr ⟨Finset.mem_singleton.not.mp hne, hx1⟩)
  exact ⟨hUsep, h0_sep, hU0⟩

/-- Any left-flank upper neighbor `s ∈ (v10Upper C r L4).erase u5` is non-adjacent to BOTH
`ivP C r (L4 + 1)` and `ivQ C r (L4 + 1)`. Holds for ALL `deg(u5) ≤ 6` (both budget and hexagon!). -/
private lemma m5_left_upper_not_adj_qR {r : Fin (numIntervals C)} {L4 : ℕ} {u5 s : Plane}
    (hT : intTEff C r ≤ 5 * Real.pi / 6) (hL4 : 1 ≤ L4) (d : M5CornerData C r L4 u5)
    (hs : s ∈ (v10Upper C r L4).erase u5) :
    dist (ivP C r (L4 + 1)) s ≠ 1 ∧ dist (ivQ C r (L4 + 1)) s ≠ 1 := by
  have hD := d.hlen
  have hpi := Real.pi_pos
  obtain ⟨hs_ne_u5, hs_up⟩ := Finset.mem_erase.mp hs
  rw [v10Upper_eq hL4] at hs_up
  obtain ⟨hs_nb, hs_not⟩ := Finset.mem_sdiff.mp hs_up
  obtain ⟨hsX, hs_qL⟩ := Finset.mem_filter.mp hs_nb
  have hs_ne_pL : s ≠ ivP C r L4 := fun h => hs_not (by simp [h])
  have hs_ne_pC : s ≠ ivP C r (L4 + 1) := fun h => hs_not (by simp [h])
  have hs_ne_qR : s ≠ ivQ C r (L4 + 1) := fun h => hs_not (by simp [h])
  have hs_ne_qL : s ≠ ivQ C r L4 := fun h => by rw [h, dist_self] at hs_qL; exact zero_ne_one hs_qL
  have hs_ne_pR : s ≠ ivP C r (L4 + 2) := fun h => by
    have h1 := (interval_p_q_dist_gt_one_left C r hT (j₁ := L4) (j₂ := L4 + 2) le_rfl (by omega)).2.1
    rw [h] at hs_qL; exact h1 hs_qL
  have hnot_pC : dist (ivP C r (L4 + 1)) s ≠ 1 := fun hd => by
    have hmem : s ∈ unitNbs M.X (ivP C r (L4 + 1)) := Finset.mem_filter.mpr ⟨hsX, hd⟩
    rw [d.hnbs] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact hs_ne_pL rfl
    · exact hs_ne_pR rfl
    · exact hs_ne_qL rfl
    · exact hs_ne_qR rfl
    · exact hs_ne_u5 rfl
  refine ⟨hnot_pC, fun hd_qR => ?_⟩
  have hqLR_ne : ivQ C r L4 ≠ ivQ C r (L4 + 1) := fun he => by
    have h := m5_corner_apices_sep hT d; rw [he, dist_self] at h; linarith
  have hs_rhomb : s = ivQ C r L4 + ivQ C r (L4 + 1) - ivP C r (L4 + 1) :=
    (unit_common_nb_eq_or_rhombus
      (by simpa only [dist_comm] using (ivQ_dists C r L4).2)
      (by simpa only [dist_comm] using (ivQ_dists C r (L4 + 1)).1)
      hs_qL hd_qR hqLR_ne).resolve_left hs_ne_pC
  let θL := walkAngle C (deg3Idx C r) L4
  let θR := walkAngle C (deg3Idx C r) (L4 + 1)
  have hqL_vec : ivQ C r L4 - ivP C r (L4 + 1) = uVec (θL + 2 * Real.pi / 3) := by
    have h := qInt_eq_add_uVec_right (edge_uVec_eq C (deg3Idx C r) L4)
    change ivQ C r L4 = ivP C r (L4 + 1) + uVec (θL + 2 * Real.pi / 3) at h
    rw [h]; abel
  have hqR_vec : ivQ C r (L4 + 1) - ivP C r (L4 + 1) = uVec (θR + Real.pi / 3) := by
    have h := qInt_eq_add_uVec_left (edge_uVec_eq C (deg3Idx C r) (L4 + 1))
    change ivQ C r (L4 + 1) = ivP C r (L4 + 1) + uVec (θR + Real.pi / 3) at h
    rw [h]; abel
  have hs_vec : s - ivP C r (L4 + 1) = uVec (θL + 2 * Real.pi / 3) + uVec (θR + Real.pi / 3) := by
    rw [hs_rhomb, ← hqL_vec, ← hqR_vec]; abel
  have hdsq : dist (ivP C r (L4 + 1)) s ^ 2 =
      2 + 2 * Real.cos (Real.pi / 3 + (θL - θR)) := by
    rw [← dot2_self_eq_dist_sq, hs_vec, dot2_add_left, dot2_add_right_se2, dot2_add_right_se2,
      dot2_uVec_eq_cos, dot2_uVec_eq_cos, dot2_uVec_eq_cos, dot2_uVec_eq_cos,
      sub_self, sub_self, Real.cos_zero]
    rw [show θL + 2 * Real.pi / 3 - (θR + Real.pi / 3) = Real.pi / 3 + (θL - θR) by ring,
      show θR + Real.pi / 3 - (θL + 2 * Real.pi / 3) = -(Real.pi / 3 + (θL - θR)) by ring,
      Real.cos_neg]; ring
  obtain ⟨_, hlo, hhi⟩ := m5_corner_sector d
  have hsp := interval_walkAngle_span C r hT (k₁ := L4) (k₂ := L4 + 1) (by omega) (by omega)
  have hdiff_lo : 2 * Real.pi / 3 ≤ Real.pi / 3 + (θL - θR) := by dsimp [θL, θR]; linarith
  have hdiff_hi : Real.pi / 3 + (θL - θR) ≤ 7 * Real.pi / 6 := by dsimp [θL, θR]; linarith
  have hcos_le : Real.cos (Real.pi / 3 + (θL - θR)) ≤ -1 / 2 := by
    have hc23 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      rw [show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]; ring
    by_cases hle : Real.pi / 3 + (θL - θR) ≤ Real.pi
    · rw [← hc23]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hle hdiff_lo
    · rw [← hc23, ← Real.cos_two_pi_sub]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have hd_ge1 : 1 ≤ dist (ivP C r (L4 + 1)) s := M.hX (C.mem_X _) hsX hs_ne_pC.symm
  have hd_eq1 : dist (ivP C r (L4 + 1)) s = 1 := by nlinarith
  exact hnot_pC hd_eq1

/-- Exact hexagon-pinning characterization for `m5i` when `(unitNbs M.X u5).card = 6`.
Derives exact flank angles (`α_sL = π/3`, `α_rR = 2π/3`), proves `subRightSlot ctxL false true (L4 - 1) = some sL`
and `subLeftSlot ctxR true false 0 = some rR`, discharges `hpinR_ang`, `hpinR_q0`, `hr0_not_qB`, and
gives `unitNbs M.X u5 = {p_{L4+1}, q_{L4}, q_{L4+1}, sL, rR, wTop}`. -/
private lemma m5i_hex_pin_flanks {r : Fin (numIntervals C)} {L4 R4 : ℕ} {u5 : Plane}
    (hL4 : 1 ≤ L4) (hR4 : 1 ≤ R4) (hD_eq : intLen C r = L4 + R4 + 2)
    (d : M5CornerData C r L4 u5)
    (ctxL : SubStripCtx C r 0 L4) (hsmallL : ctxL.subConc 0 (L4 + 1) < 600 * ddeg)
    (ctxR : SubStripCtx C r L4 R4) (hsmallR : ctxR.subConc 0 (R4 + 1) < 600 * ddeg)
    (hM5ctx : M5iSubCtx C r L4 R4 u5 ctxL ctxR)
    (hdeg_clean : ∀ j, 1 ≤ j → j < intLen C r → j ≠ L4 + 1 → (unitNbs M.X (ivP C r j)).card = 4)
    (htri : ∀ j < intLen C r, isTriEdge M.X C (intVert C r j))
    (hdeg6 : (unitNbs M.X u5).card = 6) :
    dist u5 (ivQ C r L4) = 1 ∧ dist u5 (ivQ C r (L4 + 1)) = 1 ∧
    OuterLawA.mid5GapL C r (L4 + 1) u5 = 0 ∧ OuterLawA.mid5GapR C r (L4 + 1) u5 = 0 ∧
    intConc C r L4 = Real.pi / 3 ∧
    ∃ sL rR wTop : Plane,
      sL ∈ ctxL.U ⟨L4 - 1, by omega⟩ ∧ rR ∈ ctxR.U ⟨0, by omega⟩ ∧
      dist u5 sL = 1 ∧ dist u5 rR = 1 ∧
      subRightSlot ctxL false true (L4 - 1) = some sL ∧
      subLeftSlot ctxR true false 0 = some rR ∧
      ((ctxL.U ⟨L4 - 1, by omega⟩).card = 1 → ∀ w ∈ ctxL.U ⟨L4 - 1, by omega⟩,
        ∃ a : ℝ, 0 < a ∧ a < 2 * Real.pi / 3 ∧
          w = ivQ C r (0 + (L4 - 1) + 1) + uVec (walkAngle C (deg3Idx C r) (0 + (L4 - 1) + 1) + a)) ∧
      (L4 = 1 → (ctxL.U ⟨0, by omega⟩).card = 1 → ∀ w ∈ ctxL.U ⟨0, by omega⟩,
        dist (ivQ C r 0) w ≠ 1) ∧
      dist (ivQ C r (L4 + 2)) rR ≠ 1 ∧
      unitNbs M.X u5 = {ivP C r (L4 + 1), ivQ C r L4, ivQ C r (L4 + 1), sL, rR, wTop} := by
  have hT := ctxL.hT
  have hpi := Real.pi_pos
  have hhex_f := OuterLawA.m5i_deg_u5_six_hex_forcing (C := C) (r := r) (c := L4 + 1) (u5 := u5)
    (by omega) (by omega) hT (by simpa only [Nat.add_sub_cancel] using d.htriL) d.htriR
    (by simpa only [Nat.add_sub_cancel] using d.hnbs)
    (by simpa only [Nat.add_sub_cancel] using ⟨d.hne.1, d.hne.2.2.1, d.hne.2.2.2.1, d.hne.2.2.2.2⟩) hdeg6
  simp only [Nat.add_sub_cancel] at hhex_f
  have hgapL0 : OuterLawA.mid5GapL C r (L4 + 1) u5 = 0 := hhex_f.2.1.1
  have hgapR0 : OuterLawA.mid5GapR C r (L4 + 1) u5 = 0 := hhex_f.2.1.2.1
  have hconcL4 : intConc C r L4 = Real.pi / 3 := hhex_f.2.1.2.2
  obtain ⟨hLq, hRq, sL, rR, wTop, hsL_up, hrR_up, _, hsL_u, hrR_u, hnbs6⟩ :=
    m5i_u5_deg6_flanks_small_sides hT hL4 d.hlen d.htriL d.htriR d.hnbs
      ⟨d.hne.1, d.hne.2.2.1, d.hne.2.2.2.1, d.hne.2.2.2.2⟩ hdeg6
  have hsL_ne_u5 : sL ≠ u5 := fun h => by rw [h, dist_self] at hsL_u; exact zero_ne_one hsL_u
  have hrR_ne_u5 : rR ≠ u5 := fun h => by rw [h, dist_self] at hrR_u; exact zero_ne_one hrR_u
  have hsL_U : sL ∈ ctxL.U ⟨L4 - 1, by omega⟩ := by
    rw [hM5ctx.2.2.1 ⟨L4 - 1, by omega⟩]
    simp only [show L4 - 1 + 1 = L4 by omega, lt_self_iff_false, ↓reduceIte]
    exact Finset.mem_erase.mpr ⟨hsL_ne_u5, hsL_up⟩
  have hrR_U : rR ∈ ctxR.U ⟨0, by omega⟩ := by
    rw [hM5ctx.2.2.2.2 ⟨0, by omega⟩]
    simp only [↓reduceIte]
    exact Finset.mem_erase.mpr ⟨hrR_ne_u5, hrR_up⟩
  -- Exact coordinates of `u5` from `ivQ L4` and `ivQ (L4 + 1)`.
  obtain ⟨hu_sec, _, _⟩ := m5_corner_sector d
  have hγL : cornerAngle C (deg3Idx C r) L4 u5 = walkAngle C (deg3Idx C r) L4 + Real.pi / 3 := by
    have := OuterLawA.mid5GapL_succ C r L4 u5; linarith
  have hγR : cornerAngle C (deg3Idx C r) L4 u5 = walkAngle C (deg3Idx C r) (L4 + 1) + 2 * Real.pi / 3 := by
    have := OuterLawA.mid5GapR_succ C r L4 u5; linarith
  have hu5_qL : u5 = ivQ C r L4 + uVec (walkAngle C (deg3Idx C r) L4) := by
    have hqL_v : ivQ C r L4 = ivP C r (L4 + 1) + uVec (walkAngle C (deg3Idx C r) L4 + 2 * Real.pi / 3) :=
      qInt_eq_add_uVec_right (edge_uVec_eq C (deg3Idx C r) L4)
    have hvec : uVec (walkAngle C (deg3Idx C r) L4 + Real.pi / 3) -
        uVec (walkAngle C (deg3Idx C r) L4 + 2 * Real.pi / 3) =
        uVec (walkAngle C (deg3Idx C r) L4) := by
      ext i; fin_cases i
      · simp [uVec, Real.cos_add, show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
          Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three]; ring
      · simp [uVec, Real.sin_add, show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
          Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three]; ring
    rw [hqL_v, hu_sec, hγL]; rw [← hvec]; abel
  have hu5_qR : u5 = ivQ C r (L4 + 1) + uVec (walkAngle C (deg3Idx C r) (L4 + 1) + Real.pi) := by
    have hqR_v : ivQ C r (L4 + 1) = ivP C r (L4 + 1) + uVec (walkAngle C (deg3Idx C r) (L4 + 1) + Real.pi / 3) :=
      qInt_eq_add_uVec_left (edge_uVec_eq C (deg3Idx C r) (L4 + 1))
    have hvec : uVec (walkAngle C (deg3Idx C r) (L4 + 1) + 2 * Real.pi / 3) -
        uVec (walkAngle C (deg3Idx C r) (L4 + 1) + Real.pi / 3) =
        uVec (walkAngle C (deg3Idx C r) (L4 + 1) + Real.pi) := by
      ext i; fin_cases i
      · simp [uVec, Real.cos_add,
          show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
          Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three]; ring
      · simp [uVec, Real.sin_add,
          show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
          Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three]; ring
    rw [hqR_v, hu_sec, hγR]; rw [← hvec]; abel
  -- Exact angle of `sL` (`α_sL = π/3`).
  obtain ⟨αL, hsL_rep, hαL0, hαLpi, hαL_lo, hαL_hi⟩ := ctxL.hU_sector ⟨L4 - 1, by omega⟩ sL hsL_U
  have hτL_end : ctxL.τ ⟨L4 - 1 + 1, by omega⟩ = 0 := by
    rw [hM5ctx.2.1 ⟨L4 - 1 + 1, by omega⟩]
    have hnot : ¬ (L4 - 1 + 1 < L4) := by omega
    simp only [hnot, ↓reduceIte, hgapL0]
  have hτL_prev_lt : ctxL.τ ⟨L4 - 1, by omega⟩ < Real.pi / 3 :=
    sub_tau_lt_pi_div_three ctxL hsmallL ⟨L4 - 1, by omega⟩
  have hαL_eq : αL = Real.pi / 3 := by
    have hge : Real.pi / 3 ≤ αL := by linarith
    have hlt_pi : αL < Real.pi := by linarith
    by_contra hne
    have hgt : Real.pi / 3 < αL := lt_of_le_of_ne hge (Ne.symm hne)
    have hd := (one_lt_dist_add_uVec (ivQ C r L4)
      (x := walkAngle C (deg3Idx C r) L4) (y := walkAngle C (deg3Idx C r) L4 + αL)
      (by linarith) (by linarith)).1
    have hsL_rep' : sL = ivQ C r L4 + uVec (walkAngle C (deg3Idx C r) L4 + αL) := by
      simpa only [Nat.zero_add, show L4 - 1 + 1 = L4 by omega] using hsL_rep
    rw [← hu5_qL, ← hsL_rep'] at hd; linarith
  have hsL_exact : sL = ivQ C r L4 + uVec (walkAngle C (deg3Idx C r) L4 + Real.pi / 3) := by
    simpa only [Nat.zero_add, show L4 - 1 + 1 = L4 by omega, hαL_eq] using hsL_rep
  -- Exact angle of `rR` (`α_rR = 2π/3`).
  obtain ⟨αR, hrR_rep, hαR0, hαRpi, hαR_lo, hαR_hi⟩ := ctxR.hU_sector ⟨0, by omega⟩ rR hrR_U
  have hτR_start : ctxR.τ ⟨0, by omega⟩ = 0 := by
    rw [hM5ctx.2.2.2.1 ⟨0, by omega⟩]; simp only [↓reduceIte, hgapR0]
  have hτR_next_lt : ctxR.τ ⟨1, by omega⟩ < Real.pi / 3 :=
    sub_tau_lt_pi_div_three ctxR hsmallR ⟨1, by omega⟩
  have hαR_eq : αR = 2 * Real.pi / 3 := by
    have hle : αR ≤ 2 * Real.pi / 3 := by linarith
    have hpos : 0 < αR := by linarith
    by_contra hne
    have hlt : αR < 2 * Real.pi / 3 := lt_of_le_of_ne hle hne
    have hd := (one_lt_dist_add_uVec (ivQ C r (L4 + 1))
      (x := walkAngle C (deg3Idx C r) (L4 + 1) + αR)
      (y := walkAngle C (deg3Idx C r) (L4 + 1) + Real.pi)
      (by linarith) (by linarith)).1
    have hrR_rep' : rR = ivQ C r (L4 + 1) + uVec (walkAngle C (deg3Idx C r) (L4 + 1) + αR) := by
      simpa only [Nat.add_zero] using hrR_rep
    rw [← hrR_rep', ← hu5_qR, dist_comm] at hd; linarith
  have hrR_exact : rR = ivQ C r (L4 + 1) + uVec (walkAngle C (deg3Idx C r) (L4 + 1) + 2 * Real.pi / 3) := by
    simpa only [Nat.add_zero, hαR_eq] using hrR_rep
  -- `subRightSlot ctxL false true (L4 - 1) = some sL`.
  have hdot_self : ∀ θ : ℝ, dot2 (uVec θ) (uVec θ) = 1 := fun θ => by
    rw [dot2_uVec_eq_cos, sub_self, Real.cos_zero]
  have hRightSlot : subRightSlot ctxL false true (L4 - 1) = some sL := by
    have hle2 := ctxL.sub_col_card_le_two hsmallL ⟨L4 - 1, by omega⟩
    have hpos : 0 < (ctxL.U ⟨L4 - 1, by omega⟩).card := Finset.card_pos.mpr ⟨sL, hsL_U⟩
    by_cases hc2 : (ctxL.U ⟨L4 - 1, by omega⟩).card = 2
    · have hst2 : ctxL.subColState (L4 - 1) = .st2 :=
        (ctxL.sub_colState_st2_iff hsmallL (by omega : L4 - 1 < L4)).mpr hc2
      have heff : subEffCol ctxL false true (L4 - 1) = .st2 := by unfold subEffCol; simp [hst2]
      simp only [subRightSlot, dite_eq_left (by omega : L4 - 1 < L4), heff, V10ColState.hasR, ↓reduceIte]
      congr 1
      obtain ⟨A, hA⟩ := ctxL.subChosenSpan_exists ⟨L4 - 1, by omega⟩ (Finset.card_pos.mp hpos)
      have hRp : ctxL.subRightPoint (L4 - 1) = A.s := by
        unfold SubStripCtx.subRightPoint; rw [dite_eq_left (by omega : L4 - 1 < L4), hA]; rfl
      rw [hRp]
      have hAgap : Real.pi / 3 ≤ A.aL - A.aR := by
        have hg := A.gap; rw [hc2] at hg; norm_num at hg; linarith
      have hA_ne : A.s ≠ A.l := fun h => by
        have hrep := A.hs_rep.symm.trans (h.trans A.hl_rep)
        have hu := add_left_cancel hrep.symm
        have hcos : Real.cos (A.aL - A.aR) = 1 := by
          have hd := dot2_uVec_eq_cos (walkAngle C (deg3Idx C r) (0 + (L4 - 1) + 1) + A.aL)
            (walkAngle C (deg3Idx C r) (0 + (L4 - 1) + 1) + A.aR)
          rw [hu, hdot_self] at hd
          simpa only [show walkAngle C (deg3Idx C r) (0 + (L4 - 1) + 1) + A.aL -
            (walkAngle C (deg3Idx C r) (0 + (L4 - 1) + 1) + A.aR) = A.aL - A.aR by ring] using hd.symm
        have hlt := Real.strictAntiOn_cos (a := 0) (b := A.aL - A.aR) (Set.mem_Icc.mpr ⟨le_rfl, hpi.le⟩)
          (Set.mem_Icc.mpr ⟨by linarith, by linarith [A.hR0, A.hLpi]⟩) (by linarith)
        rw [Real.cos_zero] at hlt; linarith
      have hset : ctxL.U ⟨L4 - 1, by omega⟩ = {A.s, A.l} :=
        (Finset.eq_of_subset_of_card_le (by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl; exact A.hs; exact A.hl) (by rw [Finset.card_pair hA_ne, hc2])).symm
      rw [hset] at hsL_U
      rcases Finset.mem_insert.mp hsL_U with h | h
      · exact h.symm
      · exfalso
        have hAl_eq : A.l = sL := (Finset.mem_singleton.mp h).symm
        have hAl_rep : A.l = ivQ C r L4 + uVec (walkAngle C (deg3Idx C r) L4 + A.aL) := by
          simpa only [Nat.zero_add, show L4 - 1 + 1 = L4 by omega] using A.hl_rep
        have hu := add_left_cancel (hAl_rep.symm.trans (hAl_eq.trans hsL_exact))
        have hcos : Real.cos (A.aL - Real.pi / 3) = 1 := by
          have hd := dot2_uVec_eq_cos (walkAngle C (deg3Idx C r) L4 + A.aL)
            (walkAngle C (deg3Idx C r) L4 + Real.pi / 3)
          rw [hu, hdot_self] at hd
          simpa only [show walkAngle C (deg3Idx C r) L4 + A.aL -
            (walkAngle C (deg3Idx C r) L4 + Real.pi / 3) = A.aL - Real.pi / 3 by ring] using hd.symm
        have hAaR_lo : Real.pi / 3 ≤ A.aR := by linarith [A.hR_lo]
        have hlt := Real.strictAntiOn_cos (a := 0) (b := A.aL - Real.pi / 3) (Set.mem_Icc.mpr ⟨le_rfl, hpi.le⟩)
          (Set.mem_Icc.mpr ⟨by linarith, by linarith [A.hLpi]⟩) (by linarith)
        rw [Real.cos_zero] at hlt; linarith
    · have hc1 : (ctxL.U ⟨L4 - 1, by omega⟩).card = 1 := by omega
      have hne1L : ctxL.subColState (L4 - 1) ≠ .st1L := fun h1l => by
        have h1l' := (ctxL.sub_colState_st1L_iff (by omega : L4 - 1 < L4)).mp h1l
        have hsL_eq : sL = mergedApex C r (L4 - 1) := by
          have := Finset.card_le_one.mp hc1.le _ hsL_U _ h1l'.2.2
          simpa only [Nat.zero_add] using this
        have hcl : CleanAt C r (L4 - 1) :=
          ⟨by simpa only [show L4 - 1 + 1 = L4 by omega] using hdeg_clean L4 (by omega) (by omega) (by omega),
            by simpa only [show L4 - 1 + 1 = L4 by omega] using d.htriL, htri (L4 - 1) (by omega)⟩
        have hm : MergedAt C r (L4 - 1) := by
          simpa only [Nat.zero_add] using ctxL.sub_merged_of_mem_U (by omega : L4 - 1 < L4) (Or.inl rfl) h1l'.2.2
        have hsep := m5_last_merged_sep hT d hL4 hcl hm
        rw [← hsL_eq] at hsep; linarith
      have hhasR : (subEffCol ctxL false true (L4 - 1)).hasR = true := by
        cases hst : ctxL.subColState (L4 - 1) with
        | st0 =>
          have := (ctxL.sub_colState_st0_iff (by omega : L4 - 1 < L4)).mp hst; omega
        | st1L => exact absurd hst hne1L
        | st1R => unfold subEffCol; simp [hst, V10ColState.hasR]
        | st1X => unfold subEffCol; simp [hst, show L4 - 1 + 1 = L4 by omega, V10ColState.hasR]
        | st2 => unfold subEffCol; simp [hst, V10ColState.hasR]
        | st3 => exact absurd hst (ctxL.sub_colState_ne_st3 hsmallL (L4 - 1))
      simp only [subRightSlot, dite_eq_left (by omega : L4 - 1 < L4), hhasR, ↓reduceIte]
      congr 1
      have hmem := sub_rightSlot_mem ctxL false true (by omega : L4 - 1 < L4)
        (u := ctxL.subRightPoint (L4 - 1))
        (by simp only [subRightSlot, dite_eq_left (by omega : L4 - 1 < L4), hhasR, ↓reduceIte])
      exact Finset.card_le_one.mp hc1.le _ hmem _ hsL_U
  -- `subLeftSlot ctxR true false 0 = some rR`.
  have hLeftSlot : subLeftSlot ctxR true false 0 = some rR := by
    have hle2 := ctxR.sub_col_card_le_two hsmallR ⟨0, by omega⟩
    have hpos : 0 < (ctxR.U ⟨0, by omega⟩).card := Finset.card_pos.mpr ⟨rR, hrR_U⟩
    by_cases hc2 : (ctxR.U ⟨0, by omega⟩).card = 2
    · have hst2 : ctxR.subColState 0 = .st2 :=
        (ctxR.sub_colState_st2_iff hsmallR (by omega : 0 < R4)).mpr hc2
      have heff : subEffCol ctxR true false 0 = .st2 := by unfold subEffCol; simp [hst2]
      simp only [subLeftSlot, dite_eq_left (by omega : 0 < R4), heff, V10ColState.hasL, ↓reduceIte]
      congr 1
      obtain ⟨B, hB⟩ := ctxR.subChosenSpan_exists ⟨0, by omega⟩ (Finset.card_pos.mp hpos)
      have hLp : ctxR.subLeftPoint 0 = B.l := by
        unfold SubStripCtx.subLeftPoint; rw [dite_eq_left (by omega : 0 < R4), hB]; rfl
      rw [hLp]
      have hBgap : Real.pi / 3 ≤ B.aL - B.aR := by
        have hg := B.gap; rw [hc2] at hg; norm_num at hg; linarith
      have hB_ne : B.s ≠ B.l := fun h => by
        have hrep := B.hs_rep.symm.trans (h.trans B.hl_rep)
        have hu : uVec (walkAngle C (deg3Idx C r) (L4 + 1) + B.aL) =
            uVec (walkAngle C (deg3Idx C r) (L4 + 1) + B.aR) := by
          simpa only [Fin.val_mk, Nat.add_zero] using add_left_cancel hrep.symm
        have hcos : Real.cos (B.aL - B.aR) = 1 := by
          have hd := dot2_uVec_eq_cos (walkAngle C (deg3Idx C r) (L4 + 1) + B.aL)
            (walkAngle C (deg3Idx C r) (L4 + 1) + B.aR)
          rw [hu, hdot_self] at hd
          simpa only [show walkAngle C (deg3Idx C r) (L4 + 1) + B.aL -
            (walkAngle C (deg3Idx C r) (L4 + 1) + B.aR) = B.aL - B.aR by ring] using hd.symm
        have hlt := Real.strictAntiOn_cos (a := 0) (b := B.aL - B.aR) (Set.mem_Icc.mpr ⟨le_rfl, hpi.le⟩)
          (Set.mem_Icc.mpr ⟨by linarith, by linarith [B.hR0, B.hLpi]⟩) (by linarith)
        rw [Real.cos_zero] at hlt; linarith
      have hset : ctxR.U ⟨0, by omega⟩ = {B.s, B.l} :=
        (Finset.eq_of_subset_of_card_le (by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl; exact B.hs; exact B.hl) (by rw [Finset.card_pair hB_ne, hc2])).symm
      rw [hset] at hrR_U
      rcases Finset.mem_insert.mp hrR_U with h | h
      · exfalso
        have hBs_eq : B.s = rR := h.symm
        have hBs_rep : B.s = ivQ C r (L4 + 1) + uVec (walkAngle C (deg3Idx C r) (L4 + 1) + B.aR) := by
          simpa only [Nat.add_zero] using B.hs_rep
        have hu := add_left_cancel (hrR_exact.symm.trans (hBs_eq.symm.trans hBs_rep))
        have hcos : Real.cos (2 * Real.pi / 3 - B.aR) = 1 := by
          have hd := dot2_uVec_eq_cos (walkAngle C (deg3Idx C r) (L4 + 1) + 2 * Real.pi / 3)
            (walkAngle C (deg3Idx C r) (L4 + 1) + B.aR)
          rw [hu, hdot_self] at hd
          simpa only [show walkAngle C (deg3Idx C r) (L4 + 1) + 2 * Real.pi / 3 -
            (walkAngle C (deg3Idx C r) (L4 + 1) + B.aR) = 2 * Real.pi / 3 - B.aR by ring] using hd.symm
        have hBaL_hi : B.aL ≤ 2 * Real.pi / 3 := by linarith [B.hL_hi]
        have hlt := Real.strictAntiOn_cos (a := 0) (b := 2 * Real.pi / 3 - B.aR) (Set.mem_Icc.mpr ⟨le_rfl, hpi.le⟩)
          (Set.mem_Icc.mpr ⟨by linarith, by linarith [B.hR0]⟩) (by linarith)
        rw [Real.cos_zero] at hlt; linarith
      · exact (Finset.mem_singleton.mp h).symm
    · have hc1 : (ctxR.U ⟨0, by omega⟩).card = 1 := by omega
      have hne1R : ctxR.subColState 0 ≠ .st1R := fun h1r => by
        have h1r' := (ctxR.sub_colState_st1R_iff (by omega : 0 < R4)).mp h1r
        have hrR_eq : rR = mergedApex C r (L4 + 1) := by
          have := Finset.card_le_one.mp hc1.le _ hrR_U _ h1r'.2.2.2
          simpa only [Nat.add_zero] using this
        have hcl : CleanAt C r (L4 + 1) :=
          ⟨hdeg_clean (L4 + 2) (by omega) (by omega) (by omega), htri (L4 + 2) (by omega), d.htriR⟩
        have hm : MergedAt C r (L4 + 1) := by
          simpa only [Nat.add_zero] using ctxR.sub_merged_of_mem_U (by omega : 0 < R4) (Or.inr rfl) h1r'.2.2.2
        have hang := (cleanAt_conc_le_600_of_merged hcl hm.1 hm.2).2
        rw [← pi_div_three_eq_ddeg, intConc_eq_walkAngle_sub] at hang
        have hsep := m5_merged_right_sep hT d (j := L4 + 1) le_rfl (by omega) d.htriR hang
        rw [← hrR_eq] at hsep; linarith
      have hhasL : (subEffCol ctxR true false 0).hasL = true := by
        cases hst : ctxR.subColState 0 with
        | st0 =>
          have := (ctxR.sub_colState_st0_iff (by omega : 0 < R4)).mp hst; omega
        | st1R => exact absurd hst hne1R
        | st1L => unfold subEffCol; simp [hst, V10ColState.hasL]
        | st1X => unfold subEffCol; simp [hst, V10ColState.hasL]
        | st2 => unfold subEffCol; simp [hst, V10ColState.hasL]
        | st3 => exact absurd hst (ctxR.sub_colState_ne_st3 hsmallR 0)
      simp only [subLeftSlot, dite_eq_left (by omega : 0 < R4), hhasL, ↓reduceIte]
      congr 1
      have hmem := sub_leftSlot_mem ctxR true false (by omega : 0 < R4)
        (u := ctxR.subLeftPoint 0)
        (by simp only [subLeftSlot, dite_eq_left (by omega : 0 < R4), hhasL, ↓reduceIte])
      exact Finset.card_le_one.mp hc1.le _ hmem _ hrR_U
  -- Discharge `hpinR_ang`, `hpinR_q0`, and `dist (ivQ C r (L4 + 2)) rR ≠ 1`.
  have hpinR_ang : (ctxL.U ⟨L4 - 1, by omega⟩).card = 1 → ∀ w ∈ ctxL.U ⟨L4 - 1, by omega⟩,
      ∃ a : ℝ, 0 < a ∧ a < 2 * Real.pi / 3 ∧
        w = ivQ C r (0 + (L4 - 1) + 1) + uVec (walkAngle C (deg3Idx C r) (0 + (L4 - 1) + 1) + a) := by
    intro hc1 w hw
    have hw_eq : w = sL := Finset.card_le_one.mp hc1.le _ hw _ hsL_U
    refine ⟨Real.pi / 3, by linarith, by linarith, ?_⟩
    simpa only [Nat.zero_add, show L4 - 1 + 1 = L4 by omega, hw_eq] using hsL_exact
  have hpinR_q0 : L4 = 1 → (ctxL.U ⟨0, by omega⟩).card = 1 → ∀ w ∈ ctxL.U ⟨0, by omega⟩,
      dist (ivQ C r 0) w ≠ 1 := by
    intro hL1 hc1 w hw hd
    have hw_eq : w = sL := Finset.card_le_one.mp hc1.le _ hw _ (by
      simpa only [show (⟨L4 - 1, by omega⟩ : Fin L4) = ⟨0, by omega⟩ from Fin.ext (by omega)] using hsL_U)
    rw [hw_eq] at hd
    have hsL_q1 : dist (ivQ C r 1) sL = 1 := by
      simpa only [Nat.zero_add, show L4 - 1 + 1 = 1 by omega] using sub_upper_dist_q ctxL hsL_U
    have hsL_ne_p1 : sL ≠ ivP C r 1 := (sub_upper_not_adj_any_p ctxL hsmallL (k := 1) (by omega) hsL_U).2.symm
    have heq_m : sL = mergedApex C r 0 :=
      shared_upper_eq_mergedApex C r hT (j := 0) (by omega) hd hsL_q1 hsL_ne_p1
    obtain ⟨_, hqr, htc⟩ := merged_coordinates (C := C) (r := r) 0
    have hrep_m : mergedApex C r 0 = ivQ C r 1 +
        uVec (walkAngle C (deg3Idx C r) 1 + (2 * Real.pi / 3 + intConc C r 0)) := by
      have hθ : walkAngle C (deg3Idx C r) 1 + (2 * Real.pi / 3 + intConc C r 0) =
          walkAngle C (deg3Idx C r) 0 + 2 * Real.pi / 3 := by
        rw [intConc_eq_walkAngle_sub]; ring
      rw [hθ, htc, hqr]; abel
    have hsL1 : sL = ivQ C r 1 + uVec (walkAngle C (deg3Idx C r) 1 + Real.pi / 3) := by
      simpa only [hL1] using hsL_exact
    have hu := add_left_cancel (hsL1.symm.trans (heq_m.trans hrep_m))
    have hcos : Real.cos (Real.pi / 3 + intConc C r 0) = 1 := by
      have hd' := dot2_uVec_eq_cos (walkAngle C (deg3Idx C r) 1 + (2 * Real.pi / 3 + intConc C r 0))
        (walkAngle C (deg3Idx C r) 1 + Real.pi / 3)
      rw [← hu, hdot_self] at hd'
      simpa only [show walkAngle C (deg3Idx C r) 1 + (2 * Real.pi / 3 + intConc C r 0) -
        (walkAngle C (deg3Idx C r) 1 + Real.pi / 3) = Real.pi / 3 + intConc C r 0 by ring] using hd'.symm
    have hic0_nn : 0 ≤ intConc C r 0 := intConc_nonneg (by omega)
    have hic0_le : intConc C r 0 ≤ 5 * Real.pi / 6 := by
      have hs := interval_walkAngle_span C r hT (k₁ := 0) (k₂ := 1) (by omega) (by omega)
      rw [intConc_eq_walkAngle_sub]; exact hs.2
    by_cases hle : Real.pi / 3 + intConc C r 0 ≤ Real.pi
    · have hlt := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_rfl, hpi.le⟩)
        (Set.mem_Icc.mpr ⟨by linarith, hle⟩) (by linarith)
      rw [Real.cos_zero] at hlt; linarith
    · have hgt : Real.pi < Real.pi / 3 + intConc C r 0 := not_le.mp hle
      have hlt := Real.strictAntiOn_cos (a := 0) (b := 2 * Real.pi - (Real.pi / 3 + intConc C r 0))
        (Set.mem_Icc.mpr ⟨le_rfl, hpi.le⟩)
        (Set.mem_Icc.mpr ⟨by linarith, by linarith⟩) (by linarith)
      rw [Real.cos_zero, Real.cos_two_pi_sub] at hlt; linarith
  have hrR_not_next : dist (ivQ C r (L4 + 2)) rR ≠ 1 := by
    have hclR : CleanAt C r (L4 + 1) :=
      ⟨hdeg_clean (L4 + 2) (by omega) (by omega) (by omega), htri (L4 + 2) (by omega), d.htriR⟩
    exact m5_right_flank_not_adj_next hT d hclR hrR_up hrR_u
  exact ⟨hLq, hRq, hgapL0, hgapR0, hconcL4, sL, rR, wTop, hsL_U, hrR_U, hsL_u, hrR_u,
    hRightSlot, hLeftSlot, hpinR_ang, hpinR_q0, hrR_not_next, hnbs6⟩

/-- Separation of the left-run processed set (`F_L.proc`, with `SubRunReady ... anchorL`) and `u5`
from the right sub-strip `ctxR` of an `m5i` interval (`SubEntrySep`, `hpC_sep`, `hqC_sep`, `hu5_proc`). -/
private lemma m5i_subProcessed_right_sep {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
    {rule : RuleSpec} (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    {L4 R4 : ℕ} (hL4 : 1 ≤ L4) (hR4 : 1 ≤ R4)
    (hD_eq : intLen C (cycShift (numIntervals_pos C) r0 t) = L4 + R4 + 2)
    {u5 : Plane} (d : M5CornerData C (cycShift (numIntervals_pos C) r0 t) L4 u5)
    (ctxL : SubStripCtx C (cycShift (numIntervals_pos C) r0 t) 0 L4)
    (hsmallL : ctxL.subConc 0 (L4 + 1) < 600 * ddeg)
    (ctxR : SubStripCtx C (cycShift (numIntervals_pos C) r0 t) L4 R4)
    (hsmallR : ctxR.subConc 0 (R4 + 1) < 600 * ddeg)
    (htri : ∀ j < intLen C (cycShift (numIntervals_pos C) r0 t),
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (pinR_L pinL_R : Bool) {anchorL baseL : Finset Plane} {FL : RunFrontier M}
    (hRL : SubRunReady C (cycShift (numIntervals_pos C) r0 t) ctxL false pinR_L anchorL baseL (L4 - 1) FL)
    (hAnc_deep : ∀ {y : Plane}, y ∈ M.X →
      OuterChordApply.RightEndpoint C (winBaseIdx C r0 rule.la)
        (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
        (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
        ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'(OuterMidCorner.blockOf_lt_length nodeGeom ht))
        .deep y →
      ∀ x ∈ anchorL, x ≠ ivQ C (cycShift (numIntervals_pos C) r0 t) 0 → x ≠ y ∧ dist x y ≠ 1) :
    let rt := cycShift (numIntervals_pos C) r0 t
    SubEntrySep C rt (intLen C rt) ctxR pinL_R false (insert u5 FL.proc) ∧
    (∀ x ∈ FL.proc, dist x (ivP C rt (L4 + 1)) = 1 → x = ivP C rt L4 ∨ x = ivQ C rt L4) ∧
    (∀ x ∈ FL.proc, dist x (ivQ C rt (L4 + 1)) ≠ 1) ∧
    (∀ x ∈ FL.proc, dist x u5 = 1 → x = ivQ C rt L4) := by
  let rt := cycShift (numIntervals_pos C) r0 t
  have hlen_rt : intLen C (cycShift (numIntervals_pos C) r0 t) = intLen C rt := rfl
  have hT := ctxL.hT
  have huX := m5_u5_mem_X d
  obtain ⟨hpL_u5, hqL_u5, htL_u5⟩ := m5_u5_left_sep hT d (fun j hj => htri j (by omega))
  obtain ⟨hpR_u5, hqR_u5⟩ := m5_corner_far_right hT d
  have hu5_right : OuterChordApply.RightEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'(OuterMidCorner.blockOf_lt_length nodeGeom ht))
      .deep u5 :=
    (interval_u5_endpoints hg ht hnm1 (c := L4 + 1) (by omega) (by omega)
      (by simpa only [Nat.add_sub_cancel] using d.htriL) d.htriR (by rw [d.hnbs]; simp)
      (by simpa only [Nat.add_sub_cancel] using d.hne.1) d.hne.2.2.1
      (by simpa only [Nat.add_sub_cancel] using d.hne.2.2.2.1) d.hne.2.2.2.2).2
  have hqR_proc : ∀ j, L4 + 1 ≤ j → j < intLen C rt →
      ∀ x ∈ FL.proc, x ≠ ivQ C rt j ∧ dist x (ivQ C rt j) ≠ 1 := by
    intro j hj1 hj2 x hx
    rcases hRL.hproc x hx with hxA | ⟨i, hi, rfl | rfl⟩ | ⟨i, hi, hm, rfl⟩
    · by_cases hxq0 : x = ivQ C rt 0
      · subst hxq0
        have h := interval_q_q_dist_gt_one C rt hT (j₁ := 0) (j₂ := j) (by omega) hj2
        exact ⟨h.2.2, h.2.1⟩
      · exact hAnc_deep (ivQ_mem_X C rt (htri j hj2)) (interval_q_rightDeep hg ht hnm1 (by omega) hj2 (htri j hj2)) x hxA hxq0
    · have h := interval_p_q_dist_gt_one_right C rt hT (j₁ := 0 + i + 1) (j₂ := j) (by omega) hj2
      exact ⟨h.2.2, h.2.1⟩
    · by_cases heq : 0 + i + 1 = L4 ∧ j = L4 + 1
      · have hsep := m5_corner_apices_sep hT d
        rw [heq.1, heq.2]
        exact ⟨fun h => by rw [h, dist_self] at hsep; linarith, ne_of_gt hsep⟩
      · have h := interval_q_q_dist_gt_one C rt hT (j₁ := 0 + i + 1) (j₂ := j) (by omega) hj2
        exact ⟨h.2.2, h.2.1⟩
    · have h := sub_merged_far_q ctxL (k := i) (j := j) (by omega) hj2 hm (by omega) (by omega)
      exact ⟨h.2, h.1⟩
  have hpR_proc : ∀ j, L4 + 2 ≤ j → j ≤ intLen C rt →
      ∀ x ∈ FL.proc, x ≠ ivP C rt j ∧ dist x (ivP C rt j) ≠ 1 := by
    intro j hj1 hj2 x hx
    rcases hRL.hproc x hx with hxA | ⟨i, hi, rfl | rfl⟩ | ⟨i, hi, hm, rfl⟩
    · by_cases hxq0 : x = ivQ C rt 0
      · subst hxq0
        have h := interval_p_q_dist_gt_one_left C rt hT (j₁ := 0) (j₂ := j) (by omega) hj2
        exact ⟨h.2.2, h.2.1⟩
      · exact hAnc_deep (C.mem_X _) (interval_p_rightDeep hg ht hnm1 (by omega) hj2) x hxA hxq0
    · have h := interval_p_p_dist_gt_one C rt (j₁ := 0 + i + 1) (j₂ := j) (by omega) hj2
      exact ⟨h.2.2, h.2.1⟩
    · have h := interval_p_q_dist_gt_one_left C rt hT (j₁ := 0 + i + 1) (j₂ := j) (by omega) hj2
      exact ⟨h.2.2, h.2.1⟩
    · have h := sub_merged_far_p ctxL hsmallL (k := i) (j := j) (by omega) hj2 hm
      exact ⟨h.2, h.1⟩
  have htR_proc : ∀ k, k + 1 < R4 → MergedAt C rt (L4 + k + 1) →
      ∀ x ∈ FL.proc, dist x (mergedApex C rt (L4 + k + 1)) ≠ 1 := by
    intro k hk hm x hx
    rcases hRL.hproc x hx with hxA | ⟨i, hi, rfl | rfl⟩ | ⟨i, hi, hmL, rfl⟩
    · by_cases hxq0 : x = ivQ C rt 0
      · subst hxq0; rw [dist_comm]
        exact (sub_merged_far_q ctxR (k := k) (j := 0) hk (by omega) hm (by omega) (by omega)).1
      · exact (hAnc_deep hm.1 (sub_tApex_rightDeep hg ht hnm1 hhasT ctxR hk hm) x hxA hxq0).2
    · rw [dist_comm]
      exact (sub_merged_far_p ctxR hsmallR (k := k) (j := 0 + i + 1) hk (by omega) hm).1
    · rw [dist_comm]
      exact (sub_merged_far_q ctxR (k := k) (j := 0 + i + 1) hk (by omega) hm (by omega) (by omega)).1
    · have hgL := sub_tApex_ang_le ctxL (k := i) (by omega) hmL
      have hgR := sub_tApex_ang_le ctxR (k := k) hk hm
      have hsep := interval_tApex_tApex_dist_gt_one C rt hT (j₁ := 0 + i + 2) (j₂ := L4 + k + 2)
        (by omega) (by omega) (by omega)
        (by simpa only [Nat.zero_add, show i + 2 - 1 = i + 1 by omega] using hgL)
        (by simpa only [show L4 + k + 2 - 1 = L4 + k + 1 by omega] using hgR)
      exact hsep.2.1
  have hU_not_anchor : ∀ (i : Fin R4) (u : Plane), u ∈ ctxR.U i → u ∉ insert u5 FL.proc := by
    intro i u hu hmem
    rcases Finset.mem_insert.mp hmem with rfl | hxF
    · exact (sub_upper_not_adj_any_p ctxR hsmallR (k := L4 + 1) (by omega) hu).1
        (by have hnb : u ∈ unitNbs M.X (ivP C rt (L4 + 1)) := by rw [d.hnbs]; simp
            exact (Finset.mem_filter.mp hnb).2)
    · exact (hqR_proc (L4 + i.val + 1) (by omega) (by omega) u hxF).2
        (by rw [dist_comm]; exact sub_upper_dist_q ctxR hu)
  have hEsep : SubEntrySep C rt (intLen C rt) ctxR pinL_R false (insert u5 FL.proc) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro j hj1 hj2 x hx
      rcases Finset.mem_insert.mp hx with rfl | hxF
      · have h := hpR_u5 j hj1 hj2
        exact ⟨fun he => by rw [he, dist_self] at h; linarith, ne_of_gt h⟩
      · exact hpR_proc j hj1 hj2 x hxF
    · intro j hj1 hj2 _ x hx
      rcases Finset.mem_insert.mp hx with rfl | hxF
      · have h := hqR_u5 j hj1 hj2
        exact ⟨fun he => by rw [he, dist_self] at h; linarith, ne_of_gt h⟩
      · exact hqR_proc j (by omega) hj2 x hxF
    · intro k hk hm x hx
      rcases Finset.mem_insert.mp hx with rfl | hxF
      · exact ne_of_gt (m5_merged_right_sep hT d (j := L4 + k + 1) (by omega) (by omega)
          (htri (L4 + k + 1) (by omega)) (sub_tApex_ang_le ctxR hk hm))
      · exact htR_proc k hk hm x hxF
    · intro u hu
      obtain ⟨i, _, hUi⟩ := sub_entryPending_upper ctxR pinL_R false hu
      exact hU_not_anchor i u hUi
    · intro u hu
      exact hU_not_anchor ⟨0, by omega⟩ u (sub_leftSlot_mem ctxR pinL_R false (by omega) hu)
  have hpC_sep : ∀ x ∈ FL.proc, dist x (ivP C rt (L4 + 1)) = 1 → x = ivP C rt L4 ∨ x = ivQ C rt L4 := by
    intro x hx hd
    rcases hRL.hproc x hx with hxA | ⟨i, hi, rfl | rfl⟩ | ⟨i, hi, hmL, rfl⟩
    · exfalso
      by_cases hxq0 : x = ivQ C rt 0
      · subst hxq0
        exact (interval_p_q_dist_gt_one_left C rt hT (j₁ := 0) (j₂ := L4 + 1) (by omega) (by omega)).2.1 hd
      · exact (hAnc_deep (C.mem_X _) (interval_p_rightDeep hg ht hnm1 (j := L4 + 1) (by omega) (by omega)) x hxA hxq0).2 hd
    · by_cases hiL : 0 + i + 1 = L4
      · exact Or.inl (by rw [hiL])
      · exfalso
        exact (interval_p_p_dist_gt_one C rt (j₁ := 0 + i + 1) (j₂ := L4 + 1) (by omega) (by omega)).2.1 hd
    · by_cases hiL : 0 + i + 1 = L4
      · exact Or.inr (by rw [hiL])
      · exfalso
        exact (interval_p_q_dist_gt_one_left C rt hT (j₁ := 0 + i + 1) (j₂ := L4 + 1) (by omega) (by omega)).2.1 hd
    · exfalso
      exact (sub_merged_far_p ctxL hsmallL (k := i) (j := L4 + 1) (by omega) (by omega) hmL).1 hd
  have hu5_proc : ∀ x ∈ FL.proc, dist x u5 = 1 → x = ivQ C rt L4 := by
    intro x hx hd
    rcases hRL.hproc x hx with hxA | ⟨i, hi, rfl | rfl⟩ | ⟨i, hi, hmL, rfl⟩
    · exfalso
      by_cases hxq0 : x = ivQ C rt 0
      · subst hxq0; rw [dist_comm] at hd; exact (ne_of_gt (hqL_u5 0 (by omega))) hd
      · exact (hAnc_deep huX hu5_right x hxA hxq0).2 hd
    · exfalso
      by_cases hiL : 0 + i + 1 = L4
      · rw [hiL, dist_comm] at hd; exact (m5_corner_boundary_nonadjacent d).1 hd
      · rw [dist_comm] at hd; exact (ne_of_gt (hpL_u5 (0 + i + 1) (by omega))) hd
    · by_cases hiL : 0 + i + 1 = L4
      · rw [hiL]
      · exfalso; rw [dist_comm] at hd; exact (ne_of_gt (hqL_u5 (0 + i + 1) (by omega))) hd
    · exfalso
      have hcl : CleanAt C rt (0 + i + 1) := ctxL.hclean (i + 1) (by omega) (by omega)
      rw [dist_comm] at hd
      exact (ne_of_gt (htL_u5 (0 + i + 1) (by omega) (by omega) hcl hmL)) hd
  exact ⟨hEsep, hpC_sep, fun x hx => (hqR_proc (L4 + 1) le_rfl (by omega) x hx).2, hu5_proc⟩

/-- Shared `m5i` mid-corner + right-run executor: from `M5OpenInv`, `SoundPool6`, `OwnedBefore`,
and `SubRunReady` on `ctxL`, executes `sub_init_fromMid5_win` + `sub_v10_ctrl_run_win` on `ctxR`
for BOTH `deg(u5) ≤ 5` (budget, `pinL_R = false`) and `deg(u5) = 6` (hexagon, `pinL_R = true`). -/
private lemma m5i_v10_open_to_right_run {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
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
    (htri : ∀ j < intLen C (cycShift (numIntervals_pos C) r0 t),
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    (pinR_L pinL_R : Bool) {anchorL baseL : Finset Plane} {FL : RunFrontier M}
    (hRL : SubRunReady C (cycShift (numIntervals_pos C) r0 t) ctxL false pinR_L anchorL baseL (L4 - 1) FL)
    (hAnc_deep : ∀ {y : Plane}, y ∈ M.X →
      OuterChordApply.RightEndpoint C (winBaseIdx C r0 rule.la)
        (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
        (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
        ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'(OuterMidCorner.blockOf_lt_length nodeGeom ht))
        .deep y →
      ∀ x ∈ anchorL, x ≠ ivQ C (cycShift (numIntervals_pos C) r0 t) 0 → x ≠ y ∧ dist x y ≠ 1)
    {Fopen : Open6Frontier M false} {Popen : List DP6}
    (hFp_eq : Fopen.proc = FL.proc)
    (hFsM_eq : Fopen.sM = subRightSlot ctxL false pinR_L (L4 - 1))
    (hM5 : M5OpenInv C (cycShift (numIntervals_pos C) r0 t) L4 u5 (cleanWx C nodeGeom r0 rule t) Fopen)
    (hPopen : SoundPool6 Fopen Popen)
    (hownO : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) Fopen.proc)
    (adjL adjR sAdj rAdj : Bool) (extU5 : ℕ)
    (hAdjL : dist u5 (ivQ C (cycShift (numIntervals_pos C) r0 t) L4) = 1 → adjL = true)
    (hAdjR : dist u5 (ivQ C (cycShift (numIntervals_pos C) r0 t) (L4 + 1)) = 1 → adjR = true)
    (hSAdj : ∀ s, Fopen.sM = some s → dist u5 s = 1 → sAdj = true)
    (hRAdj : ∀ u, subLeftSlot ctxR pinL_R false 0 = some u → dist u5 u = 1 → rAdj = true)
    (hExtU5 : (unitNbs M.X u5 ∩ (Fopen.charged \ insOpt (subLeftSlot ctxR pinL_R false 0) ∅)).card ≤ extU5)
    (T_R : FixPoolTable) (hTR : T_R.closedOK = true) (ctrlR : ℕ → ℕ)
    (hinitR : poolLeBool DP10.leBool (T_R.poolAt (ctrlR 0))
      (poolBridgeMid5ToRun Fopen.sM.isSome (subEffCol ctxR pinL_R false 0).hasL
        adjL adjR sAdj rAdj extU5 (subEffCol ctxR pinL_R false 0).qExt Popen) = true)
    (hstepR : ∀ k < R4 - 1,
      (ctrlR k, ctrlR (k + 1),
        (ctxR.subRawBranch k).params (subEffRawState ctxR pinL_R k) (ctxR.subColState (k + 1))) ∈ T_R.edges) :
    let rt := cycShift (numIntervals_pos C) r0 t
    ∃ nextBase : Finset Plane, ∃ GR : RunFrontier M,
      SubEntrySep C rt (intLen C rt) ctxR pinL_R false (insert u5 Fopen.proc) ∧
      SubRunWxSep C rt ctxR (intLen C rt) (cleanWx C nodeGeom r0 rule t) ∧
      SubRunReady C rt ctxR pinL_R false (insert u5 Fopen.proc) nextBase (R4 - 1) GR ∧
      SubRunWinInv C rt ctxR pinL_R false (intLen C rt) (R4 - 1) (cleanWx C nodeGeom r0 rule t) ∅ (insert u5 Fopen.proc) GR ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) GR.proc ∧
      AnchoredPrepay.SoundPool10Pre (insert u5 Fopen.proc) (subEntryPending ctxR pinL_R false) GR nextBase
        (subActivePending ctxR pinL_R false (R4 - 1)) (T_R.poolAt (ctrlR (R4 - 1))) := by
  let rt := cycShift (numIntervals_pos C) r0 t
  have hlen_rt : intLen C (cycShift (numIntervals_pos C) r0 t) = intLen C rt := rfl
  have hT := ctxL.hT
  have hWxR := subRunWxSep_cleanWx hg hcf ht hnm1 hhasT ctxR
  have hU0R : v10Upper C rt (L4 + 1) \ ctxR.U ⟨0, by omega⟩ ⊆ {u5} := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.mp hx
    rw [hM5ctx.2.2.2.2 ⟨0, by omega⟩] at hx2
    simp only [↓reduceIte] at hx2
    by_contra hne
    exact hx2 (Finset.mem_erase.mpr ⟨Finset.mem_singleton.not.mp hne, hx1⟩)
  have hWx0R : ∀ y ∈ cleanWx C nodeGeom r0 rule t,
      ivP C rt L4 ≠ y ∧ ivQ C rt L4 ≠ y ∧ dist (ivQ C rt L4) y ≠ 1 ∧ u5 ≠ y ∧ dist u5 y ≠ 1 := by
    intro y hy
    have hp := OuterGeomDischarge.deep_cleanWx_sep hcf ht hnm1
      (interval_p_leftDeep hg ht hnm1 (j := L4) (by omega)) hy
    have hq := OuterGeomDischarge.deep_cleanWx_sep hcf ht hnm1
      (interval_q_leftDeep hg ht hnm1 (j := L4) (by omega) (htri L4 (by omega))) hy
    have hu := m5_corner_Wx_sep hg hcf ht hnm1 d y hy
    exact ⟨hp.2.2, hq.2.2, hq.2.1, hu.2, hu.1⟩
  obtain ⟨hEsepR, hpC_sep, hqC_sep, hu5_proc⟩ := m5i_subProcessed_right_sep hg ht hnm1 hhasT
    hL4 hR4 hD_eq d ctxL hsmallL ctxR hsmallR htri pinR_L pinL_R hRL hAnc_deep
  -- Note: rewrite `FL.proc` to `Fopen.proc` using `hFp_eq`
  have hEsepR' : SubEntrySep C rt (intLen C rt) ctxR pinL_R false (insert u5 Fopen.proc) := by
    rwa [hFp_eq]
  have hsM_sep : ∀ s, Fopen.sM = some s →
      dist (ivP C rt (L4 + 1)) s ≠ 1 ∧ dist (ivQ C rt (L4 + 1)) s ≠ 1 ∧
      s ∉ subEntryPending ctxR pinL_R false ∧ (∀ u, subLeftSlot ctxR pinL_R false 0 = some u → s ≠ u) := by
    intro s hs
    have hs_mem : s ∈ ctxL.U ⟨L4 - 1, by omega⟩ :=
      sub_rightSlot_mem ctxL false pinR_L (by omega : L4 - 1 < L4) (hFsM_eq.symm.trans hs)
    have hs_er : s ∈ (v10Upper C rt L4).erase u5 := by
      rw [hM5ctx.2.2.1 ⟨L4 - 1, by omega⟩] at hs_mem
      simpa only [show L4 - 1 + 1 = L4 by omega, lt_self_iff_false, ↓reduceIte] using hs_mem
    obtain ⟨hnp, hnq⟩ := m5_left_upper_not_adj_qR hT hL4 d hs_er
    have hs_not_UR : ∀ (i : Fin R4), s ∉ ctxR.U i := fun i hsi => by
      by_cases hi0 : i.val = 0
      · have hd := sub_upper_dist_q ctxR hsi
        rw [hi0, Nat.add_zero] at hd; exact hnq hd
      · have hfar := sub_upper_far_q_left ctxR hsmallR (i := i) (k := L4) (by omega) hsi
        have hdL : dist (ivQ C rt L4) s = 1 := by
          simpa only [Nat.zero_add, show L4 - 1 + 1 = L4 by omega] using sub_upper_dist_q ctxL hs_mem
        exact hfar.2.1 hdL
    exact ⟨hnp, hnq,
      fun hP => by obtain ⟨i, _, hUi⟩ := sub_entryPending_upper ctxR pinL_R false hP; exact hs_not_UR i hUi,
      fun u hu he => hs_not_UR ⟨0, by omega⟩ (he ▸ sub_leftSlot_mem ctxR pinL_R false (by omega) hu)⟩
  obtain ⟨F1, hR0, hW0, hown1, hP1⟩ := sub_init_fromMid5_win hg ht hnm1 ctxR hsmallR hR4 pinL_R d
    hWxR hU0R hWx0R hM5 hPopen hownO
    (by rwa [hFp_eq]) (by rwa [hFp_eq]) (by rwa [hFp_eq])
    hsM_sep hEsepR' adjL adjR sAdj rAdj extU5 hAdjL hAdjR hSAdj hRAdj hExtU5
  have hP1' : AnchoredPrepay.SoundPool10Pre (insert u5 Fopen.proc) (subEntryPending ctxR pinL_R false)
      F1 (insert u5 Fopen.proc) (subActivePending ctxR pinL_R false 0) (T_R.poolAt (ctrlR 0)) :=
    subSoundPool10Pre_of_poolLeBool hinitR hP1
  have hUR : SubRunUSep C rt ctxR (intLen C rt) ∅ :=
    subRunUSep_empty ctxR (intLen C rt) (fun i hi => by
      rw [hM5ctx.2.2.2.2 i]
      have hne0 : i.val ≠ 0 := by omega
      simp [hne0])
  obtain ⟨nextBase, GR, hRGR, hWGR, hownGR, hPGR⟩ :=
    sub_v10_ctrl_run_win hg ht hnm1 hhasT ctxR hsmallR (by simp) T_R hTR ctrlR (L := R4 - 1) (by omega)
      (fun k hk => by
        have hcol : subEffCol ctxR pinL_R false (k + 1) = ctxR.subColState (k + 1) := by
          unfold subEffCol; simp
        rw [hcol]; exact hstepR k hk)
      hEsepR' hR0 hW0 hWxR hUR hown1 hP1'
  exact ⟨nextBase, GR, hEsepR', hWxR, hRGR, hWGR, hownGR, hPGR⟩

private lemma poolLeBool_dp13_refl_se2 (P : List DP13) : poolLeBool DP13.leBool P P = true := by
  unfold poolLeBool; rw [List.all_eq_true]; intro d hd; rw [List.any_eq_true]
  refine ⟨d, hd, ?_⟩
  unfold DP13.leBool; rw [List.all_eq_true]; intro s _; simp

/-- Helper: prove `hExtU5` for the budget case (`deg(u5) ≤ 5`) from `M5OpenInv` and `m5i_ext_u5_actual_degree`. -/
private lemma m5i_budget_extU5_bound {r : Fin (numIntervals C)} {L4 R4 : ℕ} {u5 : Plane}
    (hT : intTEff C r ≤ 5 * Real.pi / 6) (hL4 : 1 ≤ L4) (hR4 : 1 ≤ R4)
    (d : M5CornerData C r L4 u5)
    (ctxL : SubStripCtx C r 0 L4) (ctxR : SubStripCtx C r L4 R4)
    (hM5ctx : M5iSubCtx C r L4 R4 u5 ctxL ctxR)
    (hdeg5 : (unitNbs M.X u5).card ≤ 5)
    {Wx : Finset Plane} {Fopen : Open6Frontier M false}
    (hFsM_eq : Fopen.sM = subRightSlot ctxL false false (L4 - 1))
    (hM5 : M5OpenInv C r L4 u5 Wx Fopen) :
    let adjL := decide (dist u5 (ivQ C r L4) = 1)
    let adjR := decide (dist u5 (ivQ C r (L4 + 1)) = 1)
    let sAdj := decide (∃ s, subRightSlot ctxL false false (L4 - 1) = some s ∧ dist u5 s = 1)
    let rAdj := decide (∃ u, subLeftSlot ctxR false false 0 = some u ∧ dist u5 u = 1)
    (unitNbs M.X u5 ∩ (Fopen.charged \ insOpt (subLeftSlot ctxR false false 0) ∅)).card ≤
      4 - (if adjL then 1 else 0) - (if adjR then 1 else 0) -
        (if sAdj then 1 else 0) - (if rAdj then 1 else 0) := by
  classical
  have hD := d.hlen
  let adjL := decide (dist u5 (ivQ C r L4) = 1)
  let adjR := decide (dist u5 (ivQ C r (L4 + 1)) = 1)
  let sAdj := decide (∃ s, subRightSlot ctxL false false (L4 - 1) = some s ∧ dist u5 s = 1)
  let rAdj := decide (∃ u, subLeftSlot ctxR false false 0 = some u ∧ dist u5 u = 1)
  let r0 := subLeftSlot ctxR false false 0
  let K : Finset Plane := unitNbs M.X u5 \ (Fopen.charged \ insOpt r0 ∅)
  have hsub : unitNbs M.X u5 ∩ (Fopen.charged \ insOpt r0 ∅) ⊆ unitNbs M.X u5 \ K := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_sdiff.mpr ⟨hx1, fun hK => (Finset.mem_sdiff.mp hK).2 hx2⟩
  have hpC_nb : ivP C r (L4 + 1) ∈ unitNbs M.X u5 := by
    have hnb : u5 ∈ unitNbs M.X (ivP C r (L4 + 1)) := by rw [d.hnbs]; simp
    exact Finset.mem_filter.mpr ⟨C.mem_X _, by rw [dist_comm]; exact (Finset.mem_filter.mp hnb).2⟩
  have hpC_K : ivP C r (L4 + 1) ∈ K := Finset.mem_sdiff.mpr ⟨hpC_nb, fun h => by
    have hfut : ivP C r (L4 + 1) ∈ runFutureSet C r (intLen C r) L4 :=
      (mem_runFutureSet_iff C r (intLen C r) L4).mpr ⟨C.mem_X _, Or.inl ⟨L4 + 1, by omega, by omega, rfl⟩⟩
    exact (hM5.future _ hfut).2.1 (Finset.mem_sdiff.mp h).1⟩
  have hqL_K : adjL = true → ivQ C r L4 ∈ unitNbs M.X u5 ∧ ivQ C r L4 ∈ K := by
    intro hL
    have hd : dist u5 (ivQ C r L4) = 1 := of_decide_eq_true hL
    have hnb : ivQ C r L4 ∈ unitNbs M.X u5 := Finset.mem_filter.mpr ⟨ivQ_mem_X C r d.htriL, hd⟩
    exact ⟨hnb, Finset.mem_sdiff.mpr ⟨hnb, fun h => (Fopen.hqM_spec _ hM5.qM).2.1 (Finset.mem_sdiff.mp h).1⟩⟩
  have hqR_K : adjR = true → ivQ C r (L4 + 1) ∈ unitNbs M.X u5 ∧ ivQ C r (L4 + 1) ∈ K := by
    intro hR
    have hd : dist u5 (ivQ C r (L4 + 1)) = 1 := of_decide_eq_true hR
    have hnb : ivQ C r (L4 + 1) ∈ unitNbs M.X u5 := Finset.mem_filter.mpr ⟨ivQ_mem_X C r d.htriR, hd⟩
    exact ⟨hnb, Finset.mem_sdiff.mpr ⟨hnb, fun h => by
      have hfut : ivQ C r (L4 + 1) ∈ runFutureSet C r (intLen C r) L4 :=
        (mem_runFutureSet_iff C r (intLen C r) L4).mpr ⟨ivQ_mem_X C r d.htriR, Or.inr ⟨L4 + 1, by omega, by omega, rfl⟩⟩
      exact (hM5.future _ hfut).2.1 (Finset.mem_sdiff.mp h).1⟩⟩
  have hs_props : ∀ s, subRightSlot ctxL false false (L4 - 1) = some s → dist u5 s = 1 →
      s ∈ unitNbs M.X u5 ∩ K ∧ s ≠ ivP C r (L4 + 1) ∧ s ≠ ivQ C r L4 ∧ s ≠ ivQ C r (L4 + 1) := by
    intro s hs hd
    have hs_mem := sub_rightSlot_mem ctxL false false (by omega : L4 - 1 < L4) hs
    have hsX : s ∈ M.X := apexUpper_mem_X (ctxL.hU_sub ⟨L4 - 1, by omega⟩ hs_mem)
    have hnb : s ∈ unitNbs M.X u5 := Finset.mem_filter.mpr ⟨hsX, hd⟩
    have hsK : s ∈ K := Finset.mem_sdiff.mpr ⟨hnb, fun h => (Fopen.hsM_spec s (hFsM_eq.trans hs)).2.2.1 (Finset.mem_sdiff.mp h).1⟩
    have hsup := ctxL.hU_sub ⟨L4 - 1, by omega⟩ hs_mem
    rw [show 0 + (L4 - 1) + 1 = L4 by omega, v10Upper_eq hL4] at hsup
    obtain ⟨hs_nbq, hs_not⟩ := Finset.mem_sdiff.mp hsup
    refine ⟨Finset.mem_inter.mpr ⟨hnb, hsK⟩, fun h => hs_not (by simp [h]),
      fun h => by have := (Finset.mem_filter.mp hs_nbq).2; rw [h, dist_self] at this; exact zero_ne_one this,
      fun h => hs_not (by simp [h])⟩
  have hr_props : ∀ u, r0 = some u → dist u5 u = 1 →
      u ∈ unitNbs M.X u5 ∩ K ∧ u ≠ ivP C r (L4 + 1) ∧ u ≠ ivQ C r L4 ∧ u ≠ ivQ C r (L4 + 1) := by
    intro u hu hd
    have hu_mem := sub_leftSlot_mem ctxR false false (by omega : 0 < R4) hu
    have huX : u ∈ M.X := apexUpper_mem_X (ctxR.hU_sub ⟨0, by omega⟩ hu_mem)
    have hnb : u ∈ unitNbs M.X u5 := Finset.mem_filter.mpr ⟨huX, hd⟩
    have huK : u ∈ K := Finset.mem_sdiff.mpr ⟨hnb, fun h => (Finset.mem_sdiff.mp h).2 (by simp [insOpt, hu])⟩
    have hsup : u ∈ v10Upper C r (L4 + 1) := by
      simpa only [Fin.val_mk, Nat.add_zero] using ctxR.hU_sub ⟨0, by omega⟩ hu_mem
    rw [v10Upper_eq (by omega)] at hsup
    obtain ⟨hu_nbq, hu_not⟩ := Finset.mem_sdiff.mp hsup
    refine ⟨Finset.mem_inter.mpr ⟨hnb, huK⟩, fun h => hu_not (by simp [h]),
      fun h => hu_not (by simp [h]),
      fun h => by have := (Finset.mem_filter.mp hu_nbq).2; rw [h, dist_self] at this; exact zero_ne_one this⟩
  have hbound := m5i_ext_u5_actual_degree (X := M.X) (u := u5) (pC := ivP C r (L4 + 1))
    (qL := ivQ C r L4) (qR := ivQ C r (L4 + 1)) (K := K) adjL adjR sAdj rAdj
    hpC_nb hpC_K hqL_K hqR_K
    (fun hsA => by
      obtain ⟨s, hs, hd⟩ := of_decide_eq_true hsA
      exact ⟨s, hs_props s hs hd⟩)
    (fun hrA => by
      obtain ⟨u, hu, hd⟩ := of_decide_eq_true hrA
      obtain ⟨h1, h2, h3, h4⟩ := hr_props u hu hd
      exact ⟨u, h1, h2, h3, h4, fun _ _ _ _ _ _ _ => trivial⟩)
    (fun hsA hrA => by
      obtain ⟨s, hs, hds⟩ := of_decide_eq_true hsA
      obtain ⟨u, hu, hdu⟩ := of_decide_eq_true hrA
      obtain ⟨hs1, hs2, hs3, hs4⟩ := hs_props s hs hds
      obtain ⟨hu1, hu2, hu3, hu4⟩ := hr_props u hu hdu
      have hs_mem := sub_rightSlot_mem ctxL false false (by omega : L4 - 1 < L4) hs
      have hs_er : s ∈ (v10Upper C r L4).erase u5 := by
        rw [hM5ctx.2.2.1 ⟨L4 - 1, by omega⟩] at hs_mem
        simpa only [show L4 - 1 + 1 = L4 by omega, lt_self_iff_false, ↓reduceIte] using hs_mem
      have hne_su : s ≠ u := fun he =>
        (m5_left_upper_not_adj_qR hT hL4 d hs_er).2
          (by simpa only [Nat.add_zero, he] using sub_upper_dist_q ctxR (sub_leftSlot_mem ctxR false false (by omega) hu))
      exact ⟨s, u, hs1, hu1, hs2, hs3, hs4, hu2, hu3, hu4, hne_su⟩)
    (fun h => by have := (ivQ_dists C r L4).2; rw [h, dist_self] at this; exact zero_ne_one this)
    (fun h => by have := (ivQ_dists C r (L4 + 1)).1; rw [h, dist_self] at this; exact zero_ne_one this)
    (fun h => by have := m5_corner_apices_sep hT d; rw [h, dist_self] at this; linarith)
  have hcard_le := (Finset.card_le_card hsub).trans hbound
  change (unitNbs M.X u5 ∩ (Fopen.charged \ insOpt r0 ∅)).card ≤
    4 - (if adjL then 1 else 0) - (if adjR then 1 else 0) -
      (if sAdj then 1 else 0) - (if rAdj then 1 else 0)
  omega

/-- Shared `m5i` left-side standard-entry runner into `M5OpenInv` + `SoundPool6` + `OwnedBefore`. -/
private lemma m5i_v10_std_left_open {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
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
    (hP : SoundPool13 Fs P) (hinv : WinInv3 C nodeGeom r0 rule em_in t (.std Fs))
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
    winInv3_prep_nonM1_std hg hcf ht hnm1 ht0.symm rfl hcov hP hinv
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
    exact (subLeftSlot_of_sharedEntry ctxL hsmallL hL4 pinR_L hshF hst2 u hu).2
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

/-- Shared `m5i` left-side M1-entry runner into `M5OpenInv` + `SoundPool6` + `OwnedBefore`. -/
private lemma m5i_v10_m1_left_open {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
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
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P) (hinv : WinInv3 C nodeGeom r0 rule em_in t (.m1 Fm))
    (selected : Bool)
    (hqb : selected = true →
      (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) \
        {ivP C (cycShift (numIntervals_pos C) r0 t) 0,
         ivP C (cycShift (numIntervals_pos C) r0 t) 1,
         ivQ C (cycShift (numIntervals_pos C) r0 t) 1}).card ≤
        if ctxL.subColState 0 = .st2 then 1 else 2)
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
  have hnot : ∀ Fmi, (JuncFrontier.m1 Fm : JuncFrontier M) ≠ .m1In Fmi := fun _ h => nomatch h
  have hm := hinv.h2.hinv.hm1 Fm rfl
  have hWxL := subRunWxSep_cleanWx hg hcf ht hnm1 hhasT ctxL
  obtain ⟨hUL, hU0_pq, hU0L⟩ := subRunUSep_m5i_left hL4 d ctxL ctxR hM5ctx (fun j hj => htri j (by omega))
  obtain ⟨hEsepL, hcov0, hown0, hfut_ch, hWx_ch, hp1_sep, hq0_sep, hq1_sep, hqL_sep, hpend_q0⟩ :=
    subEntrySep_of_m1Out hg hcf ht hnm1 hhasT ctxL (E := intLen C rt) hsmallL hL4 (by omega) le_rfl pinR_L
      (htri 0 (by omega)) hpinR_q0 hcov hinv
  have hu5_right : OuterChordApply.RightEndpoint C (winBaseIdx C r0 rule.la)
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
      (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
      ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'hb) .deep u5 :=
    (interval_u5_endpoints hg ht hnm1 (c := L4 + 1) (by omega) (by omega)
      (by simpa only [Nat.add_sub_cancel] using d.htriL) d.htriR (by rw [d.hnbs]; simp)
      (by simpa only [Nat.add_sub_cancel] using d.hne.1) d.hne.2.2.1
      (by simpa only [Nat.add_sub_cancel] using d.hne.2.2.2.1) d.hne.2.2.2.2).2
  have hu5_deep := winInv_deep_dist_gt_one hg hcf ht hnm1 hcov hinv.h2.hinv hnot (m5_u5_mem_X d) hu5_right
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
  obtain ⟨F1, hR0, hW0, hown1, hP1⟩ := sub_init_fromM1_win hg ht hnm1 ctxL hsmallL hL4 pinR_L
    (E := intLen C rt) (by omega) le_rfl hUL hU0L hWx0
    (fun u hu => by rw [Finset.mem_singleton.mp hu]; exact hU0_pq)
    (htri 0 (by omega)) hdeg1 hcov0 hP hown0 hWx_ch hfut_ch hU_init
    hp1_sep hq0_sep hq1_sep hqL_sep hEsepL hpend_q0 selected hqb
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
  -- Anchor deep separation for `insert (ivQ C rt 0) Fm.proc`:
  -- Every right-deep endpoint at `j ≥ L4 + 1` (since `L4 ≥ 1`, so `j ≥ 2`) is separated from `ivQ C rt 0` AND `Fm.proc`.
  -- Note: `m5i_subProcessed_right_sep` only queries `hAnc_deep` on `u5`, `ivP C rt j (j ≥ L4 + 1 ≥ 2)`,
  -- `ivQ C rt j (j ≥ L4 + 1 ≥ 2)`, and `mergedApex C rt (L4 + k + 1) (≥ 2)`.
  -- For `ivQ C rt 0`, we check it directly via `interval_p_q`, `interval_q_q`, `sub_merged_far_q`, and `hU0_pq`!
  -- Wait: here we return a slightly sharper `hAnc_deep` using `Fm.proc` + `ivQ C rt 0` directly:
  -- wait, `y` is arbitrary `.deep`, so `q0` is separated from ALL `.deep` endpoints of block `t` by `WindowChordFree`?
  -- Even simpler: `ivQ C rt 0` is separated from EVERY `RightEndpoint ... .deep y` of block `t`? NO: `q0` is adjacent to `p1` (which is `.p1`, not `.deep`) AND `q1` (which IS `.deep` at `j = 1`)!
  -- Good catch! So `q0` is NOT separated from `q1` (at `j = 1`), ONLY from `j ≥ 2`!
  -- Let's check: in `m5i_v10_open_to_right_run`, `hAnc_deep` is ONLY called on `y ∈ {u5, ivP (L4+1..D), ivQ (L4+1..D), mergedApex (L4+1..)}` — ALL have index `≥ L4 + 1 ≥ 2`!
  -- Let's make `hAnc_deep` in `m5i_subProcessed_right_sep` take `Fm.proc` + optional `q0`? OR just prove `hAnc_deep` for `x ∈ insert (ivQ C rt 0) Fm.proc` when `x ≠ ivQ C rt 0` + separate `q0` directly in `m5i_subProcessed_right_sep`!
  -- WAIT: for `q0` in `m5i_subProcessed_right_sep`, `y` is ONLY `u5`, `ivP j (j ≥ 2)`, `ivQ j (j ≥ 2)`, `mergedApex (L4+k+1 ≥ 2)` — ALL FOUR are ALREADY strictly separated from `ivQ C rt 0`!
  -- So in `m5i_v10_m1_left_open`, we can simply return `anchorL = insert (ivQ C rt 0) Fm.proc` and handle `x = ivQ C rt 0` inside `m5i_subProcessed_right_sep`!
  -- Wait: right here `hAnc_deep` has `∀ x ∈ anchorL, x ≠ ivQ C rt 0 → ...`! Let's update `hAnc_deep` in `m5i_subProcessed_right_sep` and `m5i_v10_open_to_right_run`!
  exact ⟨insert (ivQ C rt 0) Fm.proc, baseL, FL, Fopen, hRFL,
    fun {y} hyX hyR x hx hxq0 => by
      rcases Finset.mem_insert.mp hx with rfl | hxF
      · exact absurd rfl hxq0
      · exact ⟨((winInv_deep_dist_gt_one hg hcf ht hnm1 hcov hinv.h2.hinv hnot hyX hyR).2 x hxF).2.2,
          ((winInv_deep_dist_gt_one hg hcf ht hnm1 hcov hinv.h2.hinv hnot hyX hyR).2 x hxF).2.1⟩,
    hFp, hFsM, hM5, by rwa [hFp], by simpa only [subEffRawState_false] using hPO⟩

/-- **Exact V10 `m5i` Standard-Entry Execution into `WinInv3` (`std` exit, BOTH `deg(u5) ≤ 5` budget
and `deg(u5) = 6` hexagon, ALL `1 ≤ L4, 1 ≤ R4`, arbitrary `ctrlL`/`ctrlR`, `em_out ∈ {0, 1}`).** -/
theorem m5i_v10_std_std_winInv3 {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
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
    {Fs : Frontier M} {P : List DP13} {tL_in : Bool} {em_in : ℕ}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in (.std Fs))
    (hP : SoundPool13 Fs P) (hinv : WinInv3 C nodeGeom r0 rule em_in t (.std Fs))
    (hsh_in : em_in = 1 → t ≠ 0 → ctxL.subColState 0 = .st2)
    (P_out : List DP13) {em_out : ℕ} (hem2 : em_out ≠ 2) (leave_s : Bool)
    (hBudget : (unitNbs M.X u5).card ≤ 5 →
      let rt := cycShift (numIntervals_pos C) r0 t
      let adjL := decide (dist u5 (ivQ C rt L4) = 1)
      let adjR := decide (dist u5 (ivQ C rt (L4 + 1)) = 1)
      let sAdj := decide (∃ s, subRightSlot ctxL false false (L4 - 1) = some s ∧ dist u5 s = 1)
      let rAdj := decide (∃ u, subLeftSlot ctxR false false 0 = some u ∧ dist u5 u = 1)
      let extU5 := 4 - (if adjL then 1 else 0) - (if adjR then 1 else 0) -
        (if sAdj then 1 else 0) - (if rAdj then 1 else 0)
      ∃ (T_L : FixPoolTable) (ctrlL : ℕ → ℕ) (P_open : List DP6) (T_R : FixPoolTable) (ctrlR : ℕ → ℕ),
        T_L.closedOK = true ∧ T_R.closedOK = true ∧
        poolLeBool DP10.leBool (T_L.poolAt (ctrlL 0))
          (poolInitRunFromFrontier tL_in tL_in (ctxL.subColState 0).hasL (ctxL.subColState 0).qExt
            (poolPrepNonM1 tL_in true (t == 0) em_in P)) = true ∧
        (∀ k < L4 - 1,
          (ctrlL k, ctrlL (k + 1),
            (ctxL.subRawBranch k).params (ctxL.subRawState k) (ctxL.subColState (k + 1))) ∈ T_L.edges) ∧
        (let sL := ctxL.subRawState (L4 - 1)
         poolLeBool DP6.leBool P_open
          (poolExtractRunToOpen6 (decide (2 ≤ L4)) sL.prevPrev.hasR
            (ctxL.subColState (L4 - 1)).hasR sL.prev.hasL sL.merged (T_L.poolAt (ctrlL (L4 - 1)))) = true) ∧
        (P_open ≠ [] → poolLeBool DP10.leBool (T_R.poolAt (ctrlR 0))
          (poolBridgeMid5ToRun (ctxL.subColState (L4 - 1)).hasR (ctxR.subColState 0).hasL
            adjL adjR sAdj rAdj extU5 (ctxR.subColState 0).qExt P_open) = true) ∧
        (∀ k < R4 - 1,
          (ctrlR k, ctrlR (k + 1),
            (ctxR.subRawBranch k).params (ctxR.subRawState k) (ctxR.subColState (k + 1))) ∈ T_R.edges) ∧
        (em_out ≠ 1 → leave_s = false ∨ subRightSlot ctxR false false (R4 - 1) = none) ∧
        (em_out = 1 → t + 1 < rule.nodes.length → leave_s = true →
          ∀ sm, subRightSlot ctxR false false (R4 - 1) = some sm →
            let r1 := cycShift (numIntervals_pos C) r0 (t + 1)
            v10ColState C r1 1 = .st2 ∧ sm = v10LeftPoint C r1 1 ∧ dist (ivQ C r1 2) sm ≠ 1) ∧
        (let sR := ctxR.subRawState (R4 - 1)
         poolLeBool DP13.leBool P_out
          (poolExtractRunToFrontier (decide (2 ≤ R4)) sR.prevPrev.hasR sR.prev.hasR sR.prev.hasL
            sR.merged false leave_s 0 (T_R.poolAt (ctrlR (R4 - 1)))) = true))
    (hHex : (unitNbs M.X u5).card = 6 →
      let rt := cycShift (numIntervals_pos C) r0 t
      OuterLawA.mid5GapL C rt (L4 + 1) u5 = 0 → OuterLawA.mid5GapR C rt (L4 + 1) u5 = 0 → intConc C rt L4 = Real.pi / 3 →
      ∃ (T_L : FixPoolTable) (ctrlL : ℕ → ℕ) (P_open : List DP6) (T_R : FixPoolTable) (ctrlR : ℕ → ℕ),
        T_L.closedOK = true ∧ T_R.closedOK = true ∧
        poolLeBool DP10.leBool (T_L.poolAt (ctrlL 0))
          (poolInitRunFromFrontier tL_in tL_in (subEffCol ctxL false true 0).hasL
            (subEffCol ctxL false true 0).qExt (poolPrepNonM1 tL_in true (t == 0) em_in P)) = true ∧
        (∀ k < L4 - 1,
          (ctrlL k, ctrlL (k + 1),
            (ctxL.subRawBranch k).params (ctxL.subRawState k) (subEffCol ctxL false true (k + 1))) ∈ T_L.edges) ∧
        (let sL := ctxL.subRawState (L4 - 1)
         poolLeBool DP6.leBool P_open
          (poolExtractRunToOpen6 (decide (2 ≤ L4)) sL.prevPrev.hasR
            (subEffCol ctxL false true (L4 - 1)).hasR sL.prev.hasL sL.merged (T_L.poolAt (ctrlL (L4 - 1)))) = true) ∧
        (P_open ≠ [] → poolLeBool DP10.leBool (T_R.poolAt (ctrlR 0))
          (poolBridgeMid5ToRun true true true true true true 1
            (subEffCol ctxR true false 0).qExt P_open) = true) ∧
        (∀ k < R4 - 1,
          (ctrlR k, ctrlR (k + 1),
            (ctxR.subRawBranch k).params (subEffRawState ctxR true k) (ctxR.subColState (k + 1))) ∈ T_R.edges) ∧
        (em_out ≠ 1 → leave_s = false ∨ subRightSlot ctxR true false (R4 - 1) = none) ∧
        (em_out = 1 → t + 1 < rule.nodes.length → leave_s = true →
          ∀ sm, subRightSlot ctxR true false (R4 - 1) = some sm →
            let r1 := cycShift (numIntervals_pos C) r0 (t + 1)
            v10ColState C r1 1 = .st2 ∧ sm = v10LeftPoint C r1 1 ∧ dist (ivQ C r1 2) sm ≠ 1) ∧
        (let sR := subEffRawState ctxR true (R4 - 1)
         poolLeBool DP13.leBool P_out
          (poolExtractRunToFrontier (decide (2 ≤ R4)) sR.prevPrev.hasR sR.prev.hasR sR.prev.hasL
            sR.merged false leave_s 0 (T_R.poolAt (ctrlR (R4 - 1)))) = true)) :
    ∃ G : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std G) ∧
      SoundJuncPool (.std G) (.std P_out) ∧
      WinInv3 C nodeGeom r0 rule em_out (t + 1) (.std G) := by
  classical
  let rt := cycShift (numIntervals_pos C) r0 t
  have hlen_rt : intLen C (cycShift (numIntervals_pos C) r0 t) = intLen C rt := rfl
  by_cases hdeg6 : (unitNbs M.X u5).card = 6
  · obtain ⟨hLq, hRq, hgL0, hgR0, hconc, sL, rR, wTop, _, _, hsL_u, hrR_u, hRslot, hLslot,
        hpinR_ang, _, _, hnbs6⟩ :=
      m5i_hex_pin_flanks hL4 hR4 hD_eq d ctxL hsmallL ctxR hsmallR hM5ctx hdeg_clean htri hdeg6
    obtain ⟨T_L, ctrlL, P_open, T_R, ctrlR, hTL, hTR, hinitL, hstepL, hopen, hinitR, hstepR, hem1, hsh, hexit⟩ :=
      hHex hdeg6 hgL0 hgR0 hconc
    obtain ⟨anchorL, baseL, FL, Fopen, hRFL, hAnc, hFp, hFsM, hM5, hownO, hPO⟩ :=
      m5i_v10_std_left_open hg hcf ht hnm1 hhasT hL4 hR4 hD_eq d ctxL hsmallL ctxR hM5ctx
        (hdeg_clean 1 le_rfl (by omega) (by omega)) htri hcov hP hinv hsh_in true
        (fun _ => hpinR_ang) T_L hTL ctrlL hinitL hstepL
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
        T_R hTR ctrlR (by simpa only [hsM_is, hLhasL] using hinitR hPne) hstepR
    obtain ⟨G, hGcov, hGP, hGinv⟩ :=
      subRunWin_extract_std_winInv3 hg hcf ht hnm1 ctxR hsmallR hR4 true (by omega)
        (hdeg_clean (L4 + R4 + 1) (by omega) (by omega) (by omega))
        (htri (L4 + R4 + 1) (by omega)) hEsepR hWxR hRGR hWGR hownGR hPGR leave_s hem2 hem1 hsh
    exact ⟨G, hGcov, SoundPool13.of_poolLeBool hexit hGP, hGinv⟩
  · have hdeg5 : (unitNbs M.X u5).card ≤ 5 := by have := M.deg_le_six (m5_u5_mem_X d); omega
    obtain ⟨T_L, ctrlL, P_open, T_R, ctrlR, hTL, hTR, hinitL, hstepL, hopen, hinitR, hstepR, hem1, hsh, hexit⟩ :=
      hBudget hdeg5
    obtain ⟨anchorL, baseL, FL, Fopen, hRFL, hAnc, hFp, hFsM, hM5, hownO, hPO⟩ :=
      m5i_v10_std_left_open hg hcf ht hnm1 hhasT hL4 hR4 hD_eq d ctxL hsmallL ctxR hM5ctx
        (hdeg_clean 1 le_rfl (by omega) (by omega)) htri hcov hP hinv hsh_in false
        (fun h => by cases h) T_L hTL ctrlL (by simpa only [subEffCol_false] using hinitL)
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
      SoundPool6.of_poolLeBool (by simpa only [subEffCol_false] using hopen) hPO
    have hPne : P_open ≠ [] := fun h => by rcases hPO' with ⟨d0, hd0, _⟩; rw [h] at hd0; cases hd0
    have hExtB := m5i_budget_extU5_bound ctxL.hT hL4 hR4 d ctxL ctxR hM5ctx hdeg5 hFsM hM5
    obtain ⟨nextBase, GR, hEsepR, hWxR, hRGR, hWGR, hownGR, hPGR⟩ :=
      m5i_v10_open_to_right_run hg hcf ht hnm1 hhasT hL4 hR4 hD_eq d ctxL hsmallL ctxR hsmallR hM5ctx
        htri false false hRFL hAnc hFp hFsM hM5 hPO' hownO adjL adjR sAdj rAdj extU5
        (fun h => decide_eq_true h) (fun h => decide_eq_true h)
        (fun s hs hd => decide_eq_true ⟨s, hFsM.symm.trans hs, hd⟩) (fun u hu hd => decide_eq_true ⟨u, hu, hd⟩) hExtB
        T_R hTR ctrlR (by simpa only [hsM_is, subEffCol_false] using hinitR hPne)
        (fun k hk => by simpa only [subEffRawState_false] using hstepR k hk)
    obtain ⟨G, hGcov, hGP, hGinv⟩ :=
      subRunWin_extract_std_winInv3 hg hcf ht hnm1 ctxR hsmallR hR4 false (by omega)
        (hdeg_clean (L4 + R4 + 1) (by omega) (by omega) (by omega))
        (htri (L4 + R4 + 1) (by omega)) hEsepR hWxR hRGR hWGR hownGR hPGR leave_s hem2 hem1 hsh
    exact ⟨G, hGcov, SoundPool13.of_poolLeBool (by simpa only [subEffRawState_false] using hexit) hGP, hGinv⟩

/-- **Exact V10 `m5i` Standard-Entry Execution into `M1In` (`WinInv3`, `em_out = 2`, BOTH `deg(u5) ≤ 5`
budget and `deg(u5) = 6` hexagon, ALL `1 ≤ L4, 1 ≤ R4`).** -/
theorem m5i_v10_std_m1In_winInv3 {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
    {rule : RuleSpec} (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    (ht1 : t + 1 < rule.nodes.length) (hm1_next : (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true)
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
    {Fs : Frontier M} {P : List DP13} {tL_in : Bool} {em_in : ℕ}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in (.std Fs))
    (hP : SoundPool13 Fs P) (hinv : WinInv3 C nodeGeom r0 rule em_in t (.std Fs))
    (hsh_in : em_in = 1 → t ≠ 0 → ctxL.subColState 0 = .st2)
    (hqB_ext : let rt := cycShift (numIntervals_pos C) r0 t
      (unitNbs M.X (ivQ C rt (L4 + R4 + 1)) \
        {ivP C rt (L4 + R4 + 1), ivP C rt (L4 + R4 + 2), ivQ C rt (L4 + R4)}).card ≤ 2 ∧
      (∀ sm, subRightSlot ctxR false false (R4 - 1) = some sm →
        dist (ivQ C rt (L4 + R4 + 1)) sm = 1 ∨ R4 = 1 ∨
        ¬ MergedAt C rt (L4 + R4 - 1) ∨ dist (mergedApex C rt (L4 + R4 - 1)) sm ≠ 1))
    (P_out : List DP13)
    (hBudget : (unitNbs M.X u5).card ≤ 5 →
      let rt := cycShift (numIntervals_pos C) r0 t
      let adjL := decide (dist u5 (ivQ C rt L4) = 1)
      let adjR := decide (dist u5 (ivQ C rt (L4 + 1)) = 1)
      let sAdj := decide (∃ s, subRightSlot ctxL false false (L4 - 1) = some s ∧ dist u5 s = 1)
      let rAdj := decide (∃ u, subLeftSlot ctxR false false 0 = some u ∧ dist u5 u = 1)
      let extU5 := 4 - (if adjL then 1 else 0) - (if adjR then 1 else 0) -
        (if sAdj then 1 else 0) - (if rAdj then 1 else 0)
      ∃ (T_L : FixPoolTable) (ctrlL : ℕ → ℕ) (P_open : List DP6) (T_R : FixPoolTable) (ctrlR : ℕ → ℕ),
        T_L.closedOK = true ∧ T_R.closedOK = true ∧
        poolLeBool DP10.leBool (T_L.poolAt (ctrlL 0))
          (poolInitRunFromFrontier tL_in tL_in (ctxL.subColState 0).hasL (ctxL.subColState 0).qExt
            (poolPrepNonM1 tL_in true (t == 0) em_in P)) = true ∧
        (∀ k < L4 - 1,
          (ctrlL k, ctrlL (k + 1),
            (ctxL.subRawBranch k).params (ctxL.subRawState k) (ctxL.subColState (k + 1))) ∈ T_L.edges) ∧
        (let sL := ctxL.subRawState (L4 - 1)
         poolLeBool DP6.leBool P_open
          (poolExtractRunToOpen6 (decide (2 ≤ L4)) sL.prevPrev.hasR
            (ctxL.subColState (L4 - 1)).hasR sL.prev.hasL sL.merged (T_L.poolAt (ctrlL (L4 - 1)))) = true) ∧
        (P_open ≠ [] → poolLeBool DP10.leBool (T_R.poolAt (ctrlR 0))
          (poolBridgeMid5ToRun (ctxL.subColState (L4 - 1)).hasR (ctxR.subColState 0).hasL
            adjL adjR sAdj rAdj extU5 (ctxR.subColState 0).qExt P_open) = true) ∧
        (∀ k < R4 - 1,
          (ctrlR k, ctrlR (k + 1),
            (ctxR.subRawBranch k).params (ctxR.subRawState k) (ctxR.subColState (k + 1))) ∈ T_R.edges) ∧
        (let sR := ctxR.subRawState (R4 - 1)
         poolLeBool DP13.leBool P_out
          (poolExtractRunToM1In (decide (2 ≤ R4)) sR.prevPrev.hasR sR.prev.hasR sR.prev.hasL
            sR.merged false (T_R.poolAt (ctrlR (R4 - 1)))) = true))
    (hHex : (unitNbs M.X u5).card = 6 →
      let rt := cycShift (numIntervals_pos C) r0 t
      OuterLawA.mid5GapL C rt (L4 + 1) u5 = 0 → OuterLawA.mid5GapR C rt (L4 + 1) u5 = 0 → intConc C rt L4 = Real.pi / 3 →
      ∃ (T_L : FixPoolTable) (ctrlL : ℕ → ℕ) (P_open : List DP6) (T_R : FixPoolTable) (ctrlR : ℕ → ℕ),
        T_L.closedOK = true ∧ T_R.closedOK = true ∧
        poolLeBool DP10.leBool (T_L.poolAt (ctrlL 0))
          (poolInitRunFromFrontier tL_in tL_in (subEffCol ctxL false true 0).hasL
            (subEffCol ctxL false true 0).qExt (poolPrepNonM1 tL_in true (t == 0) em_in P)) = true ∧
        (∀ k < L4 - 1,
          (ctrlL k, ctrlL (k + 1),
            (ctxL.subRawBranch k).params (ctxL.subRawState k) (subEffCol ctxL false true (k + 1))) ∈ T_L.edges) ∧
        (let sL := ctxL.subRawState (L4 - 1)
         poolLeBool DP6.leBool P_open
          (poolExtractRunToOpen6 (decide (2 ≤ L4)) sL.prevPrev.hasR
            (subEffCol ctxL false true (L4 - 1)).hasR sL.prev.hasL sL.merged (T_L.poolAt (ctrlL (L4 - 1)))) = true) ∧
        (P_open ≠ [] → poolLeBool DP10.leBool (T_R.poolAt (ctrlR 0))
          (poolBridgeMid5ToRun true true true true true true 1
            (subEffCol ctxR true false 0).qExt P_open) = true) ∧
        (∀ k < R4 - 1,
          (ctrlR k, ctrlR (k + 1),
            (ctxR.subRawBranch k).params (subEffRawState ctxR true k) (ctxR.subColState (k + 1))) ∈ T_R.edges) ∧
        (let sR := subEffRawState ctxR true (R4 - 1)
         poolLeBool DP13.leBool P_out
          (poolExtractRunToM1In (decide (2 ≤ R4)) sR.prevPrev.hasR sR.prev.hasR sR.prev.hasL
            sR.merged false (T_R.poolAt (ctrlR (R4 - 1)))) = true)) :
    ∃ Fmi' : M1InFrontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In Fmi') ∧
      SoundJuncPool (.m1In Fmi') (.std P_out) ∧
      WinInv3 C nodeGeom r0 rule 2 (t + 1) (.m1In Fmi') := by
  classical
  let rt := cycShift (numIntervals_pos C) r0 t
  have hlen_rt : intLen C (cycShift (numIntervals_pos C) r0 t) = intLen C rt := rfl
  by_cases hdeg6 : (unitNbs M.X u5).card = 6
  · obtain ⟨hLq, hRq, hgL0, hgR0, hconc, sL, rR, wTop, _, _, hsL_u, hrR_u, hRslot, hLslot,
        hpinR_ang, _, hrR_not_next, hnbs6⟩ :=
      m5i_hex_pin_flanks hL4 hR4 hD_eq d ctxL hsmallL ctxR hsmallR hM5ctx hdeg_clean htri hdeg6
    obtain ⟨T_L, ctrlL, P_open, T_R, ctrlR, hTL, hTR, hinitL, hstepL, hopen, hinitR, hstepR, hexit⟩ :=
      hHex hdeg6 hgL0 hgR0 hconc
    obtain ⟨anchorL, baseL, FL, Fopen, hRFL, hAnc, hFp, hFsM, hM5, hownO, hPO⟩ :=
      m5i_v10_std_left_open hg hcf ht hnm1 hhasT hL4 hR4 hD_eq d ctxL hsmallL ctxR hM5ctx
        (hdeg_clean 1 le_rfl (by omega) (by omega)) htri hcov hP hinv hsh_in true
        (fun _ => hpinR_ang) T_L hTL ctrlL hinitL hstepL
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
        T_R hTR ctrlR (by simpa only [hsM_is, hLhasL] using hinitR hPne) hstepR
    obtain ⟨Fmi', hFcov, hFP, hFinv⟩ :=
      subRunWin_extract_m1In_winInv3 hg ht hnm1 ht1 hm1_next ctxR hsmallR hR4 true (by omega)
        (hdeg_clean (L4 + R4 + 1) (by omega) (by omega) (by omega))
        (htri (L4 + R4 + 1) (by omega)) hEsepR hWxR hRGR hWGR hownGR hPGR
        (fun _ _ u0 hu0 => by
          have hu_eq : u0 = rR := Option.some.inj (hu0.symm.trans hLslot)
          rw [hu_eq]; exact hrR_not_next)
        false (fun h => by cases h)
        (fun _ => ⟨hqB_ext.1, fun sm hsm => by
          by_cases hR1 : R4 = 1
          · exact Or.inr (Or.inl hR1)
          · have hsm' : subRightSlot ctxR false false (R4 - 1) = some sm := by
              have heq : subEffCol ctxR true false (R4 - 1) = subEffCol ctxR false false (R4 - 1) := by
                unfold subEffCol; simp [show R4 - 1 ≠ 0 by omega]
              simpa only [subRightSlot, heq] using hsm
            exact hqB_ext.2 sm hsm'⟩)
    exact ⟨Fmi', hFcov, SoundPoolM1In.of_poolLeBool hexit hFP, hFinv⟩
  · have hdeg5 : (unitNbs M.X u5).card ≤ 5 := by have := M.deg_le_six (m5_u5_mem_X d); omega
    obtain ⟨T_L, ctrlL, P_open, T_R, ctrlR, hTL, hTR, hinitL, hstepL, hopen, hinitR, hstepR, hexit⟩ :=
      hBudget hdeg5
    obtain ⟨anchorL, baseL, FL, Fopen, hRFL, hAnc, hFp, hFsM, hM5, hownO, hPO⟩ :=
      m5i_v10_std_left_open hg hcf ht hnm1 hhasT hL4 hR4 hD_eq d ctxL hsmallL ctxR hM5ctx
        (hdeg_clean 1 le_rfl (by omega) (by omega)) htri hcov hP hinv hsh_in false
        (fun h => by cases h) T_L hTL ctrlL (by simpa only [subEffCol_false] using hinitL)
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
      SoundPool6.of_poolLeBool (by simpa only [subEffCol_false] using hopen) hPO
    have hPne : P_open ≠ [] := fun h => by rcases hPO' with ⟨d0, hd0, _⟩; rw [h] at hd0; cases hd0
    have hExtB := m5i_budget_extU5_bound ctxL.hT hL4 hR4 d ctxL ctxR hM5ctx hdeg5 hFsM hM5
    obtain ⟨nextBase, GR, hEsepR, hWxR, hRGR, hWGR, hownGR, hPGR⟩ :=
      m5i_v10_open_to_right_run hg hcf ht hnm1 hhasT hL4 hR4 hD_eq d ctxL hsmallL ctxR hsmallR hM5ctx
        htri false false hRFL hAnc hFp hFsM hM5 hPO' hownO adjL adjR sAdj rAdj extU5
        (fun h => decide_eq_true h) (fun h => decide_eq_true h)
        (fun s hs hd => decide_eq_true ⟨s, hFsM.symm.trans hs, hd⟩) (fun u hu hd => decide_eq_true ⟨u, hu, hd⟩) hExtB
        T_R hTR ctrlR (by simpa only [hsM_is, subEffCol_false] using hinitR hPne)
        (fun k hk => by simpa only [subEffRawState_false] using hstepR k hk)
    obtain ⟨Fmi', hFcov, hFP, hFinv⟩ :=
      subRunWin_extract_m1In_winInv3 hg ht hnm1 ht1 hm1_next ctxR hsmallR hR4 false (by omega)
        (hdeg_clean (L4 + R4 + 1) (by omega) (by omega) (by omega))
        (htri (L4 + R4 + 1) (by omega)) hEsepR hWxR hRGR hWGR hownGR hPGR
        (fun _ h => by cases h) false (fun h => by cases h) (fun _ => hqB_ext)
    exact ⟨Fmi', hFcov, SoundPoolM1In.of_poolLeBool (by simpa only [subEffRawState_false] using hexit) hFP, hFinv⟩

/-- **Exact V10 `m5i` M1-Entry Execution into `WinInv3` (`std` exit, BOTH `deg(u5) ≤ 5` budget
and `deg(u5) = 6` hexagon, ALL `1 ≤ L4, 1 ≤ R4`, `em_out ∈ {0, 1}`).** -/
theorem m5i_v10_m1_std_winInv3 {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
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
    {Fm : M1OutFrontier M} {P : List DP14} {em_in : ℕ}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P) (hinv : WinInv3 C nodeGeom r0 rule em_in t (.m1 Fm))
    (selected : Bool)
    (hqb : selected = true →
      (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) \
        {ivP C (cycShift (numIntervals_pos C) r0 t) 0,
         ivP C (cycShift (numIntervals_pos C) r0 t) 1,
         ivQ C (cycShift (numIntervals_pos C) r0 t) 1}).card ≤
        if ctxL.subColState 0 = .st2 then 1 else 2)
    (P_out : List DP13) {em_out : ℕ} (hem2 : em_out ≠ 2) (leave_s : Bool)
    (hBudget : (unitNbs M.X u5).card ≤ 5 →
      let rt := cycShift (numIntervals_pos C) r0 t
      let adjL := decide (dist u5 (ivQ C rt L4) = 1)
      let adjR := decide (dist u5 (ivQ C rt (L4 + 1)) = 1)
      let sAdj := decide (∃ s, subRightSlot ctxL false false (L4 - 1) = some s ∧ dist u5 s = 1)
      let rAdj := decide (∃ u, subLeftSlot ctxR false false 0 = some u ∧ dist u5 u = 1)
      let extU5 := 4 - (if adjL then 1 else 0) - (if adjR then 1 else 0) -
        (if sAdj then 1 else 0) - (if rAdj then 1 else 0)
      ∃ (T_L : FixPoolTable) (ctrlL : ℕ → ℕ) (P_open : List DP6) (T_R : FixPoolTable) (ctrlR : ℕ → ℕ),
        T_L.closedOK = true ∧ T_R.closedOK = true ∧
        poolLeBool DP10.leBool (T_L.poolAt (ctrlL 0))
          (poolInitRunFromM1 selected (ctxL.subColState 0).hasL (decide (ctxL.subColState 0 = .st2))
            (ctxL.subColState 0).qExt (if ctxL.subColState 0 = .st2 then 1 else 2) P) = true ∧
        (∀ k < L4 - 1,
          (ctrlL k, ctrlL (k + 1),
            (ctxL.subRawBranch k).params (ctxL.subRawState k) (ctxL.subColState (k + 1))) ∈ T_L.edges) ∧
        (let sL := ctxL.subRawState (L4 - 1)
         poolLeBool DP6.leBool P_open
          (poolExtractRunToOpen6 (decide (2 ≤ L4)) sL.prevPrev.hasR
            (ctxL.subColState (L4 - 1)).hasR sL.prev.hasL sL.merged (T_L.poolAt (ctrlL (L4 - 1)))) = true) ∧
        (P_open ≠ [] → poolLeBool DP10.leBool (T_R.poolAt (ctrlR 0))
          (poolBridgeMid5ToRun (ctxL.subColState (L4 - 1)).hasR (ctxR.subColState 0).hasL
            adjL adjR sAdj rAdj extU5 (ctxR.subColState 0).qExt P_open) = true) ∧
        (∀ k < R4 - 1,
          (ctrlR k, ctrlR (k + 1),
            (ctxR.subRawBranch k).params (ctxR.subRawState k) (ctxR.subColState (k + 1))) ∈ T_R.edges) ∧
        (em_out ≠ 1 → leave_s = false ∨ subRightSlot ctxR false false (R4 - 1) = none) ∧
        (em_out = 1 → t + 1 < rule.nodes.length → leave_s = true →
          ∀ sm, subRightSlot ctxR false false (R4 - 1) = some sm →
            let r1 := cycShift (numIntervals_pos C) r0 (t + 1)
            v10ColState C r1 1 = .st2 ∧ sm = v10LeftPoint C r1 1 ∧ dist (ivQ C r1 2) sm ≠ 1) ∧
        (let sR := ctxR.subRawState (R4 - 1)
         poolLeBool DP13.leBool P_out
          (poolExtractRunToFrontier (decide (2 ≤ R4)) sR.prevPrev.hasR sR.prev.hasR sR.prev.hasL
            sR.merged false leave_s 0 (T_R.poolAt (ctrlR (R4 - 1)))) = true))
    (hHex : (unitNbs M.X u5).card = 6 →
      let rt := cycShift (numIntervals_pos C) r0 t
      OuterLawA.mid5GapL C rt (L4 + 1) u5 = 0 → OuterLawA.mid5GapR C rt (L4 + 1) u5 = 0 → intConc C rt L4 = Real.pi / 3 →
      ∃ (T_L : FixPoolTable) (ctrlL : ℕ → ℕ) (P_open : List DP6) (T_R : FixPoolTable) (ctrlR : ℕ → ℕ),
        T_L.closedOK = true ∧ T_R.closedOK = true ∧
        poolLeBool DP10.leBool (T_L.poolAt (ctrlL 0))
          (poolInitRunFromM1 selected (subEffCol ctxL false true 0).hasL
            (decide (subEffCol ctxL false true 0 = .st2)) (subEffCol ctxL false true 0).qExt
            (if subEffCol ctxL false true 0 = .st2 then 1 else 2) P) = true ∧
        (∀ k < L4 - 1,
          (ctrlL k, ctrlL (k + 1),
            (ctxL.subRawBranch k).params (ctxL.subRawState k) (subEffCol ctxL false true (k + 1))) ∈ T_L.edges) ∧
        (let sL := ctxL.subRawState (L4 - 1)
         poolLeBool DP6.leBool P_open
          (poolExtractRunToOpen6 (decide (2 ≤ L4)) sL.prevPrev.hasR
            (subEffCol ctxL false true (L4 - 1)).hasR sL.prev.hasL sL.merged (T_L.poolAt (ctrlL (L4 - 1)))) = true) ∧
        (P_open ≠ [] → poolLeBool DP10.leBool (T_R.poolAt (ctrlR 0))
          (poolBridgeMid5ToRun true true true true true true 1
            (subEffCol ctxR true false 0).qExt P_open) = true) ∧
        (∀ k < R4 - 1,
          (ctrlR k, ctrlR (k + 1),
            (ctxR.subRawBranch k).params (subEffRawState ctxR true k) (ctxR.subColState (k + 1))) ∈ T_R.edges) ∧
        (em_out ≠ 1 → leave_s = false ∨ subRightSlot ctxR true false (R4 - 1) = none) ∧
        (em_out = 1 → t + 1 < rule.nodes.length → leave_s = true →
          ∀ sm, subRightSlot ctxR true false (R4 - 1) = some sm →
            let r1 := cycShift (numIntervals_pos C) r0 (t + 1)
            v10ColState C r1 1 = .st2 ∧ sm = v10LeftPoint C r1 1 ∧ dist (ivQ C r1 2) sm ≠ 1) ∧
        (let sR := subEffRawState ctxR true (R4 - 1)
         poolLeBool DP13.leBool P_out
          (poolExtractRunToFrontier (decide (2 ≤ R4)) sR.prevPrev.hasR sR.prev.hasR sR.prev.hasL
            sR.merged false leave_s 0 (T_R.poolAt (ctrlR (R4 - 1)))) = true)) :
    ∃ G : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std G) ∧
      SoundJuncPool (.std G) (.std P_out) ∧
      WinInv3 C nodeGeom r0 rule em_out (t + 1) (.std G) := by
  classical
  let rt := cycShift (numIntervals_pos C) r0 t
  have hlen_rt : intLen C (cycShift (numIntervals_pos C) r0 t) = intLen C rt := rfl
  by_cases hdeg6 : (unitNbs M.X u5).card = 6
  · obtain ⟨hLq, hRq, hgL0, hgR0, hconc, sL, rR, wTop, _, _, hsL_u, hrR_u, hRslot, hLslot,
        hpinR_ang, hpinR_q0, _, hnbs6⟩ :=
      m5i_hex_pin_flanks hL4 hR4 hD_eq d ctxL hsmallL ctxR hsmallR hM5ctx hdeg_clean htri hdeg6
    obtain ⟨T_L, ctrlL, P_open, T_R, ctrlR, hTL, hTR, hinitL, hstepL, hopen, hinitR, hstepR, hem1, hsh, hexit⟩ :=
      hHex hdeg6 hgL0 hgR0 hconc
    obtain ⟨anchorL, baseL, FL, Fopen, hRFL, hAnc, hFp, hFsM, hM5, hownO, hPO⟩ :=
      m5i_v10_m1_left_open hg hcf ht hnm1 hhasT hL4 hR4 hD_eq d ctxL hsmallL ctxR hM5ctx
        (hdeg_clean 1 le_rfl (by omega) (by omega)) htri hcov hP hinv selected hqb true
        (fun _ => hpinR_ang) (fun _ => hpinR_q0) T_L hTL ctrlL hinitL hstepL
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
        T_R hTR ctrlR (by simpa only [hsM_is, hLhasL] using hinitR hPne) hstepR
    obtain ⟨G, hGcov, hGP, hGinv⟩ :=
      subRunWin_extract_std_winInv3 hg hcf ht hnm1 ctxR hsmallR hR4 true (by omega)
        (hdeg_clean (L4 + R4 + 1) (by omega) (by omega) (by omega))
        (htri (L4 + R4 + 1) (by omega)) hEsepR hWxR hRGR hWGR hownGR hPGR leave_s hem2 hem1 hsh
    exact ⟨G, hGcov, SoundPool13.of_poolLeBool hexit hGP, hGinv⟩
  · have hdeg5 : (unitNbs M.X u5).card ≤ 5 := by have := M.deg_le_six (m5_u5_mem_X d); omega
    obtain ⟨T_L, ctrlL, P_open, T_R, ctrlR, hTL, hTR, hinitL, hstepL, hopen, hinitR, hstepR, hem1, hsh, hexit⟩ :=
      hBudget hdeg5
    obtain ⟨anchorL, baseL, FL, Fopen, hRFL, hAnc, hFp, hFsM, hM5, hownO, hPO⟩ :=
      m5i_v10_m1_left_open hg hcf ht hnm1 hhasT hL4 hR4 hD_eq d ctxL hsmallL ctxR hM5ctx
        (hdeg_clean 1 le_rfl (by omega) (by omega)) htri hcov hP hinv selected hqb false
        (fun h => by cases h) (fun h => by cases h) T_L hTL ctrlL (by simpa only [subEffCol_false] using hinitL)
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
      SoundPool6.of_poolLeBool (by simpa only [subEffCol_false] using hopen) hPO
    have hPne : P_open ≠ [] := fun h => by rcases hPO' with ⟨d0, hd0, _⟩; rw [h] at hd0; cases hd0
    have hExtB := m5i_budget_extU5_bound ctxL.hT hL4 hR4 d ctxL ctxR hM5ctx hdeg5 hFsM hM5
    obtain ⟨nextBase, GR, hEsepR, hWxR, hRGR, hWGR, hownGR, hPGR⟩ :=
      m5i_v10_open_to_right_run hg hcf ht hnm1 hhasT hL4 hR4 hD_eq d ctxL hsmallL ctxR hsmallR hM5ctx
        htri false false hRFL hAnc hFp hFsM hM5 hPO' hownO adjL adjR sAdj rAdj extU5
        (fun h => decide_eq_true h) (fun h => decide_eq_true h)
        (fun s hs hd => decide_eq_true ⟨s, hFsM.symm.trans hs, hd⟩) (fun u hu hd => decide_eq_true ⟨u, hu, hd⟩) hExtB
        T_R hTR ctrlR (by simpa only [hsM_is, subEffCol_false] using hinitR hPne)
        (fun k hk => by simpa only [subEffRawState_false] using hstepR k hk)
    obtain ⟨G, hGcov, hGP, hGinv⟩ :=
      subRunWin_extract_std_winInv3 hg hcf ht hnm1 ctxR hsmallR hR4 false (by omega)
        (hdeg_clean (L4 + R4 + 1) (by omega) (by omega) (by omega))
        (htri (L4 + R4 + 1) (by omega)) hEsepR hWxR hRGR hWGR hownGR hPGR leave_s hem2 hem1 hsh
    exact ⟨G, hGcov, SoundPool13.of_poolLeBool (by simpa only [subEffRawState_false] using hexit) hGP, hGinv⟩

/-- **Exact V10 `m5i` M1-Entry Execution into `M1In` (`WinInv3`, `em_out = 2`, BOTH `deg(u5) ≤ 5`
budget and `deg(u5) = 6` hexagon, ALL `1 ≤ L4, 1 ≤ R4`).** -/
theorem m5i_v10_m1_m1In_winInv3 {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
    {rule : RuleSpec} (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    (ht1 : t + 1 < rule.nodes.length) (hm1_next : (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true)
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
    {Fm : M1OutFrontier M} {P : List DP14} {em_in : ℕ}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P) (hinv : WinInv3 C nodeGeom r0 rule em_in t (.m1 Fm))
    (selected : Bool)
    (hqb : selected = true →
      (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) \
        {ivP C (cycShift (numIntervals_pos C) r0 t) 0,
         ivP C (cycShift (numIntervals_pos C) r0 t) 1,
         ivQ C (cycShift (numIntervals_pos C) r0 t) 1}).card ≤
        if ctxL.subColState 0 = .st2 then 1 else 2)
    (hqB_ext : let rt := cycShift (numIntervals_pos C) r0 t
      (unitNbs M.X (ivQ C rt (L4 + R4 + 1)) \
        {ivP C rt (L4 + R4 + 1), ivP C rt (L4 + R4 + 2), ivQ C rt (L4 + R4)}).card ≤ 2 ∧
      (∀ sm, subRightSlot ctxR false false (R4 - 1) = some sm →
        dist (ivQ C rt (L4 + R4 + 1)) sm = 1 ∨ R4 = 1 ∨
        ¬ MergedAt C rt (L4 + R4 - 1) ∨ dist (mergedApex C rt (L4 + R4 - 1)) sm ≠ 1))
    (P_out : List DP13)
    (hBudget : (unitNbs M.X u5).card ≤ 5 →
      let rt := cycShift (numIntervals_pos C) r0 t
      let adjL := decide (dist u5 (ivQ C rt L4) = 1)
      let adjR := decide (dist u5 (ivQ C rt (L4 + 1)) = 1)
      let sAdj := decide (∃ s, subRightSlot ctxL false false (L4 - 1) = some s ∧ dist u5 s = 1)
      let rAdj := decide (∃ u, subLeftSlot ctxR false false 0 = some u ∧ dist u5 u = 1)
      let extU5 := 4 - (if adjL then 1 else 0) - (if adjR then 1 else 0) -
        (if sAdj then 1 else 0) - (if rAdj then 1 else 0)
      ∃ (T_L : FixPoolTable) (ctrlL : ℕ → ℕ) (P_open : List DP6) (T_R : FixPoolTable) (ctrlR : ℕ → ℕ),
        T_L.closedOK = true ∧ T_R.closedOK = true ∧
        poolLeBool DP10.leBool (T_L.poolAt (ctrlL 0))
          (poolInitRunFromM1 selected (ctxL.subColState 0).hasL (decide (ctxL.subColState 0 = .st2))
            (ctxL.subColState 0).qExt (if ctxL.subColState 0 = .st2 then 1 else 2) P) = true ∧
        (∀ k < L4 - 1,
          (ctrlL k, ctrlL (k + 1),
            (ctxL.subRawBranch k).params (ctxL.subRawState k) (ctxL.subColState (k + 1))) ∈ T_L.edges) ∧
        (let sL := ctxL.subRawState (L4 - 1)
         poolLeBool DP6.leBool P_open
          (poolExtractRunToOpen6 (decide (2 ≤ L4)) sL.prevPrev.hasR
            (ctxL.subColState (L4 - 1)).hasR sL.prev.hasL sL.merged (T_L.poolAt (ctrlL (L4 - 1)))) = true) ∧
        (P_open ≠ [] → poolLeBool DP10.leBool (T_R.poolAt (ctrlR 0))
          (poolBridgeMid5ToRun (ctxL.subColState (L4 - 1)).hasR (ctxR.subColState 0).hasL
            adjL adjR sAdj rAdj extU5 (ctxR.subColState 0).qExt P_open) = true) ∧
        (∀ k < R4 - 1,
          (ctrlR k, ctrlR (k + 1),
            (ctxR.subRawBranch k).params (ctxR.subRawState k) (ctxR.subColState (k + 1))) ∈ T_R.edges) ∧
        (let sR := ctxR.subRawState (R4 - 1)
         poolLeBool DP13.leBool P_out
          (poolExtractRunToM1In (decide (2 ≤ R4)) sR.prevPrev.hasR sR.prev.hasR sR.prev.hasL
            sR.merged false (T_R.poolAt (ctrlR (R4 - 1)))) = true))
    (hHex : (unitNbs M.X u5).card = 6 →
      let rt := cycShift (numIntervals_pos C) r0 t
      OuterLawA.mid5GapL C rt (L4 + 1) u5 = 0 → OuterLawA.mid5GapR C rt (L4 + 1) u5 = 0 → intConc C rt L4 = Real.pi / 3 →
      ∃ (T_L : FixPoolTable) (ctrlL : ℕ → ℕ) (P_open : List DP6) (T_R : FixPoolTable) (ctrlR : ℕ → ℕ),
        T_L.closedOK = true ∧ T_R.closedOK = true ∧
        poolLeBool DP10.leBool (T_L.poolAt (ctrlL 0))
          (poolInitRunFromM1 selected (subEffCol ctxL false true 0).hasL
            (decide (subEffCol ctxL false true 0 = .st2)) (subEffCol ctxL false true 0).qExt
            (if subEffCol ctxL false true 0 = .st2 then 1 else 2) P) = true ∧
        (∀ k < L4 - 1,
          (ctrlL k, ctrlL (k + 1),
            (ctxL.subRawBranch k).params (ctxL.subRawState k) (subEffCol ctxL false true (k + 1))) ∈ T_L.edges) ∧
        (let sL := ctxL.subRawState (L4 - 1)
         poolLeBool DP6.leBool P_open
          (poolExtractRunToOpen6 (decide (2 ≤ L4)) sL.prevPrev.hasR
            (subEffCol ctxL false true (L4 - 1)).hasR sL.prev.hasL sL.merged (T_L.poolAt (ctrlL (L4 - 1)))) = true) ∧
        (P_open ≠ [] → poolLeBool DP10.leBool (T_R.poolAt (ctrlR 0))
          (poolBridgeMid5ToRun true true true true true true 1
            (subEffCol ctxR true false 0).qExt P_open) = true) ∧
        (∀ k < R4 - 1,
          (ctrlR k, ctrlR (k + 1),
            (ctxR.subRawBranch k).params (subEffRawState ctxR true k) (ctxR.subColState (k + 1))) ∈ T_R.edges) ∧
        (let sR := subEffRawState ctxR true (R4 - 1)
         poolLeBool DP13.leBool P_out
          (poolExtractRunToM1In (decide (2 ≤ R4)) sR.prevPrev.hasR sR.prev.hasR sR.prev.hasL
            sR.merged false (T_R.poolAt (ctrlR (R4 - 1)))) = true)) :
    ∃ Fmi' : M1InFrontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In Fmi') ∧
      SoundJuncPool (.m1In Fmi') (.std P_out) ∧
      WinInv3 C nodeGeom r0 rule 2 (t + 1) (.m1In Fmi') := by
  classical
  let rt := cycShift (numIntervals_pos C) r0 t
  have hlen_rt : intLen C (cycShift (numIntervals_pos C) r0 t) = intLen C rt := rfl
  by_cases hdeg6 : (unitNbs M.X u5).card = 6
  · obtain ⟨hLq, hRq, hgL0, hgR0, hconc, sL, rR, wTop, _, _, hsL_u, hrR_u, hRslot, hLslot,
        hpinR_ang, hpinR_q0, hrR_not_next, hnbs6⟩ :=
      m5i_hex_pin_flanks hL4 hR4 hD_eq d ctxL hsmallL ctxR hsmallR hM5ctx hdeg_clean htri hdeg6
    obtain ⟨T_L, ctrlL, P_open, T_R, ctrlR, hTL, hTR, hinitL, hstepL, hopen, hinitR, hstepR, hexit⟩ :=
      hHex hdeg6 hgL0 hgR0 hconc
    obtain ⟨anchorL, baseL, FL, Fopen, hRFL, hAnc, hFp, hFsM, hM5, hownO, hPO⟩ :=
      m5i_v10_m1_left_open hg hcf ht hnm1 hhasT hL4 hR4 hD_eq d ctxL hsmallL ctxR hM5ctx
        (hdeg_clean 1 le_rfl (by omega) (by omega)) htri hcov hP hinv selected hqb true
        (fun _ => hpinR_ang) (fun _ => hpinR_q0) T_L hTL ctrlL hinitL hstepL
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
        T_R hTR ctrlR (by simpa only [hsM_is, hLhasL] using hinitR hPne) hstepR
    obtain ⟨Fmi', hFcov, hFP, hFinv⟩ :=
      subRunWin_extract_m1In_winInv3 hg ht hnm1 ht1 hm1_next ctxR hsmallR hR4 true (by omega)
        (hdeg_clean (L4 + R4 + 1) (by omega) (by omega) (by omega))
        (htri (L4 + R4 + 1) (by omega)) hEsepR hWxR hRGR hWGR hownGR hPGR
        (fun _ _ u0 hu0 => by
          have hu_eq : u0 = rR := Option.some.inj (hu0.symm.trans hLslot)
          rw [hu_eq]; exact hrR_not_next)
        false (fun h => by cases h)
        (fun _ => ⟨hqB_ext.1, fun sm hsm => by
          by_cases hR1 : R4 = 1
          · exact Or.inr (Or.inl hR1)
          · have hsm' : subRightSlot ctxR false false (R4 - 1) = some sm := by
              have heq : subEffCol ctxR true false (R4 - 1) = subEffCol ctxR false false (R4 - 1) := by
                unfold subEffCol; simp [show R4 - 1 ≠ 0 by omega]
              simpa only [subRightSlot, heq] using hsm
            exact hqB_ext.2 sm hsm'⟩)
    exact ⟨Fmi', hFcov, SoundPoolM1In.of_poolLeBool hexit hFP, hFinv⟩
  · have hdeg5 : (unitNbs M.X u5).card ≤ 5 := by have := M.deg_le_six (m5_u5_mem_X d); omega
    obtain ⟨T_L, ctrlL, P_open, T_R, ctrlR, hTL, hTR, hinitL, hstepL, hopen, hinitR, hstepR, hexit⟩ :=
      hBudget hdeg5
    obtain ⟨anchorL, baseL, FL, Fopen, hRFL, hAnc, hFp, hFsM, hM5, hownO, hPO⟩ :=
      m5i_v10_m1_left_open hg hcf ht hnm1 hhasT hL4 hR4 hD_eq d ctxL hsmallL ctxR hM5ctx
        (hdeg_clean 1 le_rfl (by omega) (by omega)) htri hcov hP hinv selected hqb false
        (fun h => by cases h) (fun h => by cases h) T_L hTL ctrlL (by simpa only [subEffCol_false] using hinitL)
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
      SoundPool6.of_poolLeBool (by simpa only [subEffCol_false] using hopen) hPO
    have hPne : P_open ≠ [] := fun h => by rcases hPO' with ⟨d0, hd0, _⟩; rw [h] at hd0; cases hd0
    have hExtB := m5i_budget_extU5_bound ctxL.hT hL4 hR4 d ctxL ctxR hM5ctx hdeg5 hFsM hM5
    obtain ⟨nextBase, GR, hEsepR, hWxR, hRGR, hWGR, hownGR, hPGR⟩ :=
      m5i_v10_open_to_right_run hg hcf ht hnm1 hhasT hL4 hR4 hD_eq d ctxL hsmallL ctxR hsmallR hM5ctx
        htri false false hRFL hAnc hFp hFsM hM5 hPO' hownO adjL adjR sAdj rAdj extU5
        (fun h => decide_eq_true h) (fun h => decide_eq_true h)
        (fun s hs hd => decide_eq_true ⟨s, hFsM.symm.trans hs, hd⟩) (fun u hu hd => decide_eq_true ⟨u, hu, hd⟩) hExtB
        T_R hTR ctrlR (by simpa only [hsM_is, subEffCol_false] using hinitR hPne)
        (fun k hk => by simpa only [subEffRawState_false] using hstepR k hk)
    obtain ⟨Fmi', hFcov, hFP, hFinv⟩ :=
      subRunWin_extract_m1In_winInv3 hg ht hnm1 ht1 hm1_next ctxR hsmallR hR4 false (by omega)
        (hdeg_clean (L4 + R4 + 1) (by omega) (by omega) (by omega))
        (htri (L4 + R4 + 1) (by omega)) hEsepR hWxR hRGR hWGR hownGR hPGR
        (fun _ h => by cases h) false (fun h => by cases h) (fun _ => hqB_ext)
    exact ⟨Fmi', hFcov, SoundPoolM1In.of_poolLeBool (by simpa only [subEffRawState_false] using hexit) hFP, hFinv⟩

/-- **Single-Interval Exact V10 `m5i` Tail Refutation (BOTH `deg(u5) ≤ 5` budget and `deg(u5) = 6` hex).** -/
theorem m5i_v10_refute_single {nodeGeom : ℕ → GeomBlockSpec} {nodeT0 : ℕ → Bool}
    {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    (hlen1 : rule.nodes.length = 1) (hnodeT0 : ∀ n, nodeT0 n = (nodeGeom n).t0)
    (hla_deg : rule.la = 1 → (unitNbs M.X (C.poly.v (C.poly.prev (deg3Idx C r0)))).card ≤ 4)
    (hra_deg : rule.ra = 1 →
      (unitNbs M.X (C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 1))))).card ≤ 4)
    (hnm1 : (nodeGeom (rule.nodes[0]'(by omega))).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[0]'(by omega))).hasT = true)
    {L4 R4 : ℕ} (hL4 : 1 ≤ L4) (hR4 : 1 ≤ R4)
    (hD_eq : intLen C (cycShift (numIntervals_pos C) r0 0) = L4 + R4 + 2)
    {u5 : Plane} (d : M5CornerData C (cycShift (numIntervals_pos C) r0 0) L4 u5)
    (ctxL : SubStripCtx C (cycShift (numIntervals_pos C) r0 0) 0 L4)
    (hsmallL : ctxL.subConc 0 (L4 + 1) < 600 * ddeg)
    (ctxR : SubStripCtx C (cycShift (numIntervals_pos C) r0 0) L4 R4)
    (hsmallR : ctxR.subConc 0 (R4 + 1) < 600 * ddeg)
    (hM5ctx : M5iSubCtx C (cycShift (numIntervals_pos C) r0 0) L4 R4 u5 ctxL ctxR)
    (hdeg_clean : ∀ j, 1 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 0) → j ≠ L4 + 1 →
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 0) j)).card = 4)
    (htri : ∀ j < intLen C (cycShift (numIntervals_pos C) r0 0),
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 0) j))
    (hBudget : (unitNbs M.X u5).card ≤ 5 →
      let rt := cycShift (numIntervals_pos C) r0 0
      let init := initStartPool rule.la (nodeT0 (rule.nodes.getD 0 0))
      let adjL := decide (dist u5 (ivQ C rt L4) = 1)
      let adjR := decide (dist u5 (ivQ C rt (L4 + 1)) = 1)
      let sAdj := decide (∃ s, subRightSlot ctxL false false (L4 - 1) = some s ∧ dist u5 s = 1)
      let rAdj := decide (∃ u, subLeftSlot ctxR false false 0 = some u ∧ dist u5 u = 1)
      let extU5 := 4 - (if adjL then 1 else 0) - (if adjR then 1 else 0) -
        (if sAdj then 1 else 0) - (if rAdj then 1 else 0)
      ∃ (T_L : FixPoolTable) (ctrlL : ℕ → ℕ) (P_open : List DP6) (T_R : FixPoolTable) (ctrlR : ℕ → ℕ),
        T_L.closedOK = true ∧ T_R.closedOK = true ∧
        poolLeBool DP10.leBool (T_L.poolAt (ctrlL 0))
          (poolInitRunFromFrontier init.2 init.2 (ctxL.subColState 0).hasL (ctxL.subColState 0).qExt
            (poolPrepNonM1 init.2 true true 0 init.1)) = true ∧
        (∀ k < L4 - 1,
          (ctrlL k, ctrlL (k + 1),
            (ctxL.subRawBranch k).params (ctxL.subRawState k) (ctxL.subColState (k + 1))) ∈ T_L.edges) ∧
        (let sL := ctxL.subRawState (L4 - 1)
         poolLeBool DP6.leBool P_open
          (poolExtractRunToOpen6 (decide (2 ≤ L4)) sL.prevPrev.hasR
            (ctxL.subColState (L4 - 1)).hasR sL.prev.hasL sL.merged (T_L.poolAt (ctrlL (L4 - 1)))) = true) ∧
        (P_open ≠ [] → poolLeBool DP10.leBool (T_R.poolAt (ctrlR 0))
          (poolBridgeMid5ToRun (ctxL.subColState (L4 - 1)).hasR (ctxR.subColState 0).hasL
            adjL adjR sAdj rAdj extU5 (ctxR.subColState 0).qExt P_open) = true) ∧
        (∀ k < R4 - 1,
          (ctrlR k, ctrlR (k + 1),
            (ctxR.subRawBranch k).params (ctxR.subRawState k) (ctxR.subColState (k + 1))) ∈ T_R.edges) ∧
        (let sR := ctxR.subRawState (R4 - 1)
         closeJuncPoolNonNeg (.std (poolExtractRunToFrontier (decide (2 ≤ R4))
          sR.prevPrev.hasR sR.prev.hasR sR.prev.hasL sR.merged false false 0
            (T_R.poolAt (ctrlR (R4 - 1))))) true rule.ra = true))
    (hHex : (unitNbs M.X u5).card = 6 →
      let rt := cycShift (numIntervals_pos C) r0 0
      let init := initStartPool rule.la (nodeT0 (rule.nodes.getD 0 0))
      OuterLawA.mid5GapL C rt (L4 + 1) u5 = 0 → OuterLawA.mid5GapR C rt (L4 + 1) u5 = 0 → intConc C rt L4 = Real.pi / 3 →
      ∃ (T_L : FixPoolTable) (ctrlL : ℕ → ℕ) (P_open : List DP6) (T_R : FixPoolTable) (ctrlR : ℕ → ℕ),
        T_L.closedOK = true ∧ T_R.closedOK = true ∧
        poolLeBool DP10.leBool (T_L.poolAt (ctrlL 0))
          (poolInitRunFromFrontier init.2 init.2 (subEffCol ctxL false true 0).hasL
            (subEffCol ctxL false true 0).qExt (poolPrepNonM1 init.2 true true 0 init.1)) = true ∧
        (∀ k < L4 - 1,
          (ctrlL k, ctrlL (k + 1),
            (ctxL.subRawBranch k).params (ctxL.subRawState k) (subEffCol ctxL false true (k + 1))) ∈ T_L.edges) ∧
        (let sL := ctxL.subRawState (L4 - 1)
         poolLeBool DP6.leBool P_open
          (poolExtractRunToOpen6 (decide (2 ≤ L4)) sL.prevPrev.hasR
            (subEffCol ctxL false true (L4 - 1)).hasR sL.prev.hasL sL.merged (T_L.poolAt (ctrlL (L4 - 1)))) = true) ∧
        (P_open ≠ [] → poolLeBool DP10.leBool (T_R.poolAt (ctrlR 0))
          (poolBridgeMid5ToRun true true true true true true 1
            (subEffCol ctxR true false 0).qExt P_open) = true) ∧
        (∀ k < R4 - 1,
          (ctrlR k, ctrlR (k + 1),
            (ctxR.subRawBranch k).params (subEffRawState ctxR true k) (ctxR.subColState (k + 1))) ∈ T_R.edges) ∧
        (let sR := subEffRawState ctxR true (R4 - 1)
         closeJuncPoolNonNeg (.std (poolExtractRunToFrontier (decide (2 ≤ R4))
          sR.prevPrev.hasR sR.prev.hasR sR.prev.hasL sR.merged false false 0
            (T_R.poolAt (ctrlR (R4 - 1))))) true rule.ra = true)) :
    False := by
  by_cases hdeg6 : (unitNbs M.X u5).card = 6
  · obtain ⟨_, _, hgL0, hgR0, hconc, _⟩ :=
      m5i_hex_pin_flanks hL4 hR4 hD_eq d ctxL hsmallL ctxR hsmallR hM5ctx hdeg_clean htri hdeg6
    obtain ⟨TL, cL, Po, TR, cR, h1, h2, h3, h4, h5, h6, h7, hcl⟩ := hHex hdeg6 hgL0 hgR0 hconc
    let sR := subEffRawState ctxR true (R4 - 1)
    let P_out := poolExtractRunToFrontier (decide (2 ≤ R4)) sR.prevPrev.hasR sR.prev.hasR sR.prev.hasL
      sR.merged false false 0 (TR.poolAt (cR (R4 - 1)))
    exact winInv3_single_refute hg hcf hlen1 hnodeT0 hla_deg hra_deg (em_out := 0) (P_end := .std P_out) hcl
      fun Fs hcov0 hP0 hinv0 => by
        obtain ⟨G, hGcov, hGP, hGinv⟩ :=
          m5i_v10_std_std_winInv3 hg hcf (t := 0) (by omega) hnm1 hhasT hL4 hR4 hD_eq d ctxL hsmallL ctxR hsmallR
            hM5ctx hdeg_clean htri hcov0 hP0 hinv0 (fun _ h => absurd rfl h) P_out (em_out := 0) (by decide) false
            (fun h5' => by omega)
            (fun _ _ _ _ => ⟨TL, cL, Po, TR, cR, h1, h2, h3, h4, h5, h6, h7,
              fun _ => Or.inl rfl, fun h => absurd h (by decide), poolLeBool_dp13_refl_se2 P_out⟩)
        exact ⟨.std G, hGcov, hGP, hGinv⟩
  · have hdeg5 : (unitNbs M.X u5).card ≤ 5 := by have := M.deg_le_six (m5_u5_mem_X d); omega
    obtain ⟨TL, cL, Po, TR, cR, h1, h2, h3, h4, h5, h6, h7, hcl⟩ := hBudget hdeg5
    let sR := ctxR.subRawState (R4 - 1)
    let P_out := poolExtractRunToFrontier (decide (2 ≤ R4)) sR.prevPrev.hasR sR.prev.hasR sR.prev.hasL
      sR.merged false false 0 (TR.poolAt (cR (R4 - 1)))
    exact winInv3_single_refute hg hcf hlen1 hnodeT0 hla_deg hra_deg (em_out := 0) (P_end := .std P_out) hcl
      fun Fs hcov0 hP0 hinv0 => by
        obtain ⟨G, hGcov, hGP, hGinv⟩ :=
          m5i_v10_std_std_winInv3 hg hcf (t := 0) (by omega) hnm1 hhasT hL4 hR4 hD_eq d ctxL hsmallL ctxR hsmallR
            hM5ctx hdeg_clean htri hcov0 hP0 hinv0 (fun _ h => absurd rfl h) P_out (em_out := 0) (by decide) false
            (fun _ => ⟨TL, cL, Po, TR, cR, h1, h2, h3, h4, h5, h6, h7,
              fun _ => Or.inl rfl, fun h => absurd h (by decide), poolLeBool_dp13_refl_se2 P_out⟩)
            (fun h6' => absurd h6' hdeg6)
        exact ⟨.std G, hGcov, hGP, hGinv⟩

end FamilyM5i

/-! ## Section 5: Family (e) — `mnti` (All `L4 ≥ 0, R4 ≥ 0`, `forbid_33` & `only_33` Mode Dispatch) -/

section FamilyMnti

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}

private lemma mnti_wA_mem_X {r : Fin (numIntervals C)} {L4 : ℕ} {wA wB : Plane}
    (d : OuterMntiM1Geom.MntiCornerData C r L4 wA wB) : wA ∈ M.X :=
  (Finset.mem_filter.mp d.hA).1

private lemma mnti_wB_mem_X {r : Fin (numIntervals C)} {L4 : ℕ} {wA wB : Plane}
    (d : OuterMntiM1Geom.MntiCornerData C r L4 wA wB) : wB ∈ M.X :=
  (Finset.mem_filter.mp d.hB).1

private lemma uVec_add_pi_se2 (a : ℝ) : uVec (a + Real.pi) = -uVec a := by
  ext i; fin_cases i <;> simp [uVec]

/-- Universal left-side separation of both `mnti` corner neighbors `wA` and `wB` from boundary
vertices `p_j` (`j < L4`, and `j ≤ L4` for `wB`) and left merged apices `mergedApex C r j` (`1 ≤ j < L4`). -/
private lemma mnti_wA_wB_left_sep {r : Fin (numIntervals C)} {L4 : ℕ} {wA wB : Plane}
    (hT : intTEff C r ≤ 5 * Real.pi / 6) (d : OuterMntiM1Geom.MntiCornerData C r L4 wA wB) :
    (∀ j < L4, 1 < dist wA (ivP C r j)) ∧
    (∀ j ≤ L4, 1 < dist wB (ivP C r j)) ∧
    (∀ j, 1 ≤ j → j < L4 → CleanAt C r j → MergedAt C r j →
      1 < dist wA (mergedApex C r j) ∧ 1 < dist wB (mergedApex C r j)) := by
  have hD := d.hlen
  have hpi := Real.pi_pos
  have hwAX := mnti_wA_mem_X d
  have hwBX := mnti_wB_mem_X d
  obtain ⟨huA, _, hmidA, hhiA⟩ := mnti_data_sectorA d
  obtain ⟨huB, hloB, hhi1B, hhiB⟩ := mnti_data_sectorB d
  have hdpA_L : 1 < dist wA (ivP C r L4) := by
    have hsp := interval_walkAngle_span C r hT (k₁ := L4) (k₂ := L4 + 2) (by omega) (by omega)
    have hpL : ivP C r L4 = ivP C r (L4 + 1) + uVec (walkAngle C (deg3Idx C r) L4 + Real.pi) := by
      have hed := edge_uVec_eq C (deg3Idx C r) L4
      rw [uVec_add_pi_se2, ← hed]; simp only [ivP, intVert, shiftVert]; abel
    have h := (one_lt_dist_add_uVec (ivP C r (L4 + 1))
      (x := cornerAngle C (deg3Idx C r) L4 wA) (y := walkAngle C (deg3Idx C r) L4 + Real.pi)
      (by linarith) (by linarith)).1
    rwa [← huA, ← hpL] at h
  have hpA_sep : ∀ j < L4, 1 < dist wA (ivP C r j) := by
    intro j hj
    refine one_lt_dist_of_dot_nonpos (le_of_lt hdpA_L) (ivP_ne_se2 (by omega) (by omega)) ?_
    have hed := edge_uVec_eq C (deg3Idx C r) L4
    have hub : wA - ivP C r L4 = uVec (walkAngle C (deg3Idx C r) L4) +
        uVec (cornerAngle C (deg3Idx C r) L4 wA) := by
      conv_lhs => rw [huA]
      rw [← hed]; simp only [ivP, intVert, shiftVert]; abel
    have hsum := polyline_diff_eq_sum_Ico C (deg3Idx C r) (by omega : j ≤ L4)
    change ivP C r L4 - ivP C r j = _ at hsum
    rw [show ivP C r j - ivP C r L4 = -(ivP C r L4 - ivP C r j) by abel,
      dot2_neg_right_se2, hub, hsum]
    apply neg_nonpos.mpr
    rw [dot2_comm_se2, dot2_sum_left]
    refine Finset.sum_nonneg fun n hn => ?_
    obtain ⟨hn1, hn2⟩ := Finset.mem_Ico.mp hn
    rw [dot2_comm_se2, dot2_add_left, dot2_uVec_eq_cos, dot2_uVec_eq_cos]
    have h1 := interval_walkAngle_span C r hT (k₁ := n) (k₂ := L4) (by omega) (by omega)
    have h2 := interval_walkAngle_span C r hT (k₁ := L4) (k₂ := L4 + 2) (by omega) (by omega)
    have h3 := interval_walkAngle_span C r hT (k₁ := n) (k₂ := L4 + 2) (by omega) (by omega)
    exact left_edge_term_se2 (by linarith) hmidA h1.1 h2.1 h3.2
  have hdpB_L1 : 1 < dist wB (ivP C r (L4 + 1)) :=
    lt_of_le_of_ne (M.hX hwBX (C.mem_X _) d.hneB.2.2) d.cross_nonadjacent.2.1.symm
  have hpB_sep : ∀ j ≤ L4, 1 < dist wB (ivP C r j) := by
    intro j hj
    refine one_lt_dist_of_dot_nonpos (le_of_lt hdpB_L1) (ivP_ne_se2 (by omega) (by omega)) ?_
    have hed := edge_uVec_eq C (deg3Idx C r) (L4 + 1)
    have hub : wB - ivP C r (L4 + 1) = uVec (walkAngle C (deg3Idx C r) (L4 + 1)) +
        uVec (cornerAngle C (deg3Idx C r) (L4 + 1) wB) := by
      conv_lhs => rw [huB]
      rw [← hed]; simp only [ivP, intVert, shiftVert]; abel
    have hsum := polyline_diff_eq_sum_Ico C (deg3Idx C r) (by omega : j ≤ L4 + 1)
    change ivP C r (L4 + 1) - ivP C r j = _ at hsum
    rw [show ivP C r j - ivP C r (L4 + 1) = -(ivP C r (L4 + 1) - ivP C r j) by abel,
      dot2_neg_right_se2, hub, hsum]
    apply neg_nonpos.mpr
    rw [dot2_comm_se2, dot2_sum_left]
    refine Finset.sum_nonneg fun n hn => ?_
    obtain ⟨hn1, hn2⟩ := Finset.mem_Ico.mp hn
    rw [dot2_comm_se2, dot2_add_left, dot2_uVec_eq_cos, dot2_uVec_eq_cos]
    have h1 := interval_walkAngle_span C r hT (k₁ := n) (k₂ := L4 + 1) (by omega) (by omega)
    have h2 := interval_walkAngle_span C r hT (k₁ := L4 + 1) (k₂ := L4 + 2) (by omega) (by omega)
    have h3 := interval_walkAngle_span C r hT (k₁ := n) (k₂ := L4 + 2) (by omega) (by omega)
    exact left_edge_term_se2 (by linarith) hloB h1.1 h2.1 h3.2
  have ht_sep : ∀ j, 1 ≤ j → j < L4 → CleanAt C r j → MergedAt C r j →
      1 < dist wA (mergedApex C r j) ∧ 1 < dist wB (mergedApex C r j) := by
    intro j hj1 hjL hcl hm
    have hang := (cleanAt_conc_le_600_of_merged hcl hm.1 hm.2).2
    rw [← pi_div_three_eq_ddeg, intConc_eq_walkAngle_sub] at hang
    have hdistA : 1 ≤ dist wA (ivQ C r (j + 1)) := by
      by_cases he : j + 1 = L4
      · rw [he]; exact M.hX hwAX (ivQ_mem_X C r d.htriA) d.hneA.2.1
      · exact le_of_lt (mnti_data_hwA_qL hT d (by omega))
    have hdistB : 1 ≤ dist wB (ivQ C r (j + 1)) := le_of_lt (mnti_data_hwB_qL hT d (by omega))
    exact ⟨corner_sector_merged_left_sep (a := L4) (b := L4 + 2) (c := L4 + 1) (j := j)
        hT (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) huA hmidA hhiA hdistA hang,
      corner_sector_merged_left_sep (a := L4) (b := L4 + 2) (c := L4 + 2) (j := j)
        hT (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) huB hloB hhiB hdistB hang⟩
  exact ⟨hpA_sep, hpB_sep, ht_sep⟩

/-- Shared right merged-apex separation for any corner neighbor in the `mnti` sector
(`θ_{L4+2} + 2π/3 ≤ γ ≤ θ_{L4} + π/3`), discharging both `wA` (`c = L4 + 1`) and `wB` (`c = L4 + 2`). -/
private lemma mnti_corner_merged_right_sep {r : Fin (numIntervals C)} {L4 j : ℕ} {wA wB : Plane}
    (hT : intTEff C r ≤ 5 * Real.pi / 6) (d : OuterMntiM1Geom.MntiCornerData C r L4 wA wB)
    (hj : L4 + 2 ≤ j) (hjD : j + 1 < intLen C r)
    (_htriJ : isTriEdge M.X C (intVert C r j))
    (hang : walkAngle C (deg3Idx C r) j - walkAngle C (deg3Idx C r) (j + 1) ≤ Real.pi / 3) :
    1 < dist wA (mergedApex C r j) ∧ 1 < dist wB (mergedApex C r j) := by
  have hpi := Real.pi_pos
  have hD := d.hlen
  let θ := fun n => walkAngle C (deg3Idx C r) n
  have hcore : ∀ (u : Plane) (c : ℕ) (γ : ℝ), L4 + 1 ≤ c → c ≤ j →
      u = ivP C r c + uVec γ →
      θ (L4 + 2) + 2 * Real.pi / 3 ≤ γ → γ ≤ θ L4 + Real.pi / 3 →
      1 ≤ dist u (ivQ C r j) → 1 < dist u (mergedApex C r j) := by
    intro u c γ hc1 hcj hu hlo hhi hdist
    have hedge : ∀ n, ivP C r (n + 1) - ivP C r n = uVec (θ n) :=
      fun n => edge_uVec_eq C (deg3Idx C r) n
    have hq : ivQ C r j = ivP C r j + uVec (θ j + Real.pi / 3) :=
      qInt_eq_add_uVec_left (hedge j)
    have ht : mergedApex C r j - ivQ C r j = uVec (θ (j + 1) + Real.pi / 3) := by
      have h := qInt_eq_add_uVec_left (hedge (j + 1))
      change ivQ C r (j + 1) = ivP C r (j + 1) + uVec (θ (j + 1) + Real.pi / 3) at h
      unfold mergedApex; rw [h]; abel
    have htne : mergedApex C r j ≠ ivQ C r j := fun he => by
      have h := OuterV10Geom.mergedApex_dist_left C r j; rw [he, dist_self] at h; exact zero_ne_one h
    refine one_lt_dist_of_dot_nonpos hdist htne ?_
    have hdiff : u - ivQ C r j =
        -(∑ n ∈ Finset.Ico c j, uVec (θ n)) + uVec γ - uVec (θ j + Real.pi / 3) := by
      have hsum := polyline_diff_eq_sum_Ico C (deg3Idx C r) hcj
      change ivP C r j - ivP C r c = _ at hsum
      rw [hu, hq, ← hsum]; abel
    rw [hdiff, dot2_sub_left, dot2_add_left, ht]
    have hsum : 0 ≤ dot2 (∑ n ∈ Finset.Ico c j, uVec (θ n)) (uVec (θ (j + 1) + Real.pi / 3)) := by
      rw [dot2_sum_left]
      refine Finset.sum_nonneg fun n hn => ?_
      obtain ⟨hn1, hn2⟩ := Finset.mem_Ico.mp hn
      have hb := interval_walkAngle_span C r hT (k₁ := n) (k₂ := j + 1) (by omega) hjD
      rw [dot2_uVec_eq_cos]
      exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by dsimp [θ]; linarith) (by dsimp [θ]; linarith)
    have hc1' : dot2 (uVec γ) (uVec (θ (j + 1) + Real.pi / 3)) ≤ 1 / 2 := by
      rw [dot2_uVec_eq_cos, ← Real.cos_pi_div_three]
      have h1 := interval_walkAngle_span C r hT (k₁ := L4 + 2) (k₂ := j + 1) (by omega) hjD
      have h2 := interval_walkAngle_span C r hT (k₁ := L4) (k₂ := j + 1) (by omega) hjD
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by dsimp [θ]; linarith) (by dsimp [θ]; linarith)
    have hc2 : 1 / 2 ≤ dot2 (uVec (θ j + Real.pi / 3)) (uVec (θ (j + 1) + Real.pi / 3)) := by
      rw [dot2_uVec_eq_cos,
        show θ j + Real.pi / 3 - (θ (j + 1) + Real.pi / 3) = θ j - θ (j + 1) by ring,
        ← Real.cos_pi_div_three]
      have h1 := interval_walkAngle_span C r hT (k₁ := j) (k₂ := j + 1) (by omega) hjD
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by dsimp [θ]; linarith) (by linarith) hang
    have hn : dot2 (-(∑ n ∈ Finset.Ico c j, uVec (θ n))) (uVec (θ (j + 1) + Real.pi / 3)) =
        -dot2 (∑ n ∈ Finset.Ico c j, uVec (θ n)) (uVec (θ (j + 1) + Real.pi / 3)) := by
      unfold dot2; simp only [PiLp.neg_apply]; ring
    linarith
  obtain ⟨huA, _, hmidA, hhiA⟩ := mnti_data_sectorA d
  obtain ⟨huB, hloB, _, hhiB⟩ := mnti_data_sectorB d
  have hdistA : 1 ≤ dist wA (ivQ C r j) := le_of_lt (mnti_data_hwA_qR hT d hj (by omega))
  have hdistB : 1 ≤ dist wB (ivQ C r j) := by
    by_cases he : j = L4 + 2
    · rw [he]; exact M.hX (mnti_wB_mem_X d) (ivQ_mem_X C r d.htriB) d.hneB.2.1
    · exact le_of_lt (mnti_data_hwB_qR hT d (by omega) (by omega))
  exact ⟨hcore wA (L4 + 1) _ le_rfl (by omega) huA hmidA hhiA hdistA,
    hcore wB (L4 + 2) _ (by omega) hj huB hloB hhiB hdistB⟩

/-- `SubRunUSep` for `U = {wA, wB}` on the left sub-strip `ctxL` (`1 ≤ L4`) of an `mnti` interval,
plus `p_0`/`q_0` separation and `v10Upper C r 1 \ ctxL.U 0 ⊆ {wA, wB}`. -/
private lemma subRunUSep_mnti_left {r : Fin (numIntervals C)} {L4 : ℕ} {wA wB : Plane}
    (hL4 : 1 ≤ L4) (d : OuterMntiM1Geom.MntiCornerData C r L4 wA wB)
    (ctxL : SubStripCtx C r 0 L4) (hLctx : MntiLeftCtx C r L4 wA ctxL) :
    SubRunUSep C r ctxL (intLen C r) {wA, wB} ∧
    (∀ u ∈ ({wA, wB} : Finset Plane), ivP C r 0 ≠ u ∧ ivQ C r 0 ≠ u ∧ dist (ivQ C r 0) u ≠ 1) ∧
    (v10Upper C r 1 \ ctxL.U ⟨0, by omega⟩ ⊆ {wA, wB}) := by
  have hT := ctxL.hT
  have hD := d.hlen
  have hwAX := mnti_wA_mem_X d
  have hwBX := mnti_wB_mem_X d
  obtain ⟨hpAL, hpBL, htL⟩ := mnti_wA_wB_left_sep hT d
  have hwA_ne_pA : wA ≠ ivP C r (L4 + 1) := fun h => by
    have hd := (Finset.mem_filter.mp d.hA).2; rw [h, dist_self] at hd; exact zero_ne_one hd
  have hwB_ne_pB : wB ≠ ivP C r (L4 + 2) := fun h => by
    have hd := (Finset.mem_filter.mp d.hB).2; rw [h, dist_self] at hd; exact zero_ne_one hd
  have hUsep : SubRunUSep C r ctxL (intLen C r) {wA, wB} := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl; exact hwAX; exact hwBX
    · intro u hu j hj1 hj2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · by_cases h1 : j < L4
        · exact fun h => by have := hpAL j h1; rw [h, dist_self] at this; linarith
        · by_cases h2 : j = L4
          · subst h2; exact d.hneA.1.symm
          · by_cases h3 : j = L4 + 1
            · subst h3; exact hwA_ne_pA.symm
            · by_cases h4 : j = L4 + 2
              · subst h4; exact d.hneA.2.2.symm
              · exact fun h => by have := mnti_data_hwA_pR hT d (by omega) hj2; rw [h, dist_self] at this; linarith
      · by_cases h1 : j ≤ L4
        · exact fun h => by have := hpBL j h1; rw [h, dist_self] at this; linarith
        · by_cases h2 : j = L4 + 1
          · subst h2; exact d.hneB.2.2.symm
          · by_cases h3 : j = L4 + 2
            · subst h3; exact hwB_ne_pB.symm
            · exact fun h => by have := mnti_data_hwB_pR hT d (by omega) hj2; rw [h, dist_self] at this; linarith
    · intro u hu j hj1 hj2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      by_cases hnt : j = L4 + 1
      · subst hnt; intro h
        have huX : u ∈ M.X := by rcases hu with rfl | rfl; exact hwAX; exact hwBX
        exact d.hnt (by simpa only [isTriEdge, ivQ, next_intVert, h] using huX)
      · rcases hu with rfl | rfl
        · by_cases h1 : j < L4
          · exact fun h => by have := mnti_data_hwA_qL hT d (by omega : j + 1 ≤ L4); rw [h, dist_self] at this; linarith
          · by_cases h2 : j = L4
            · subst h2; exact d.hneA.2.1.symm
            · exact fun h => by have := mnti_data_hwA_qR hT d (by omega) hj2; rw [h, dist_self] at this; linarith
        · by_cases h1 : j ≤ L4
          · exact fun h => by have := mnti_data_hwB_qL hT d h1; rw [h, dist_self] at this; linarith
          · by_cases h2 : j = L4 + 2
            · subst h2; exact d.hneB.2.1.symm
            · exact fun h => by have := mnti_data_hwB_qR hT d (by omega) hj2; rw [h, dist_self] at this; linarith
    · intro u hu k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rw [Nat.zero_add, dist_comm]
      rcases hu with rfl | rfl
      · exact ne_of_gt (mnti_data_hwA_qL hT d (by omega : k + 1 + 1 ≤ L4))
      · exact ne_of_gt (mnti_data_hwB_qL hT d (by omega : k + 1 ≤ L4))
    · intro u hu k hk hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      have hcl : CleanAt C r (k + 1) := by simpa only [Nat.zero_add] using ctxL.hclean (k + 1) (by omega) hk
      have hsep := htL (k + 1) (by omega) (by omega) hcl (by simpa only [Nat.zero_add] using hm)
      rcases hu with rfl | rfl
      · exact ⟨fun h => by rw [Nat.zero_add] at h; rw [h, dist_self] at hsep; linarith,
          by rw [Nat.zero_add, dist_comm]; exact ne_of_gt hsep.1⟩
      · exact ⟨fun h => by rw [Nat.zero_add] at h; rw [h, dist_self] at hsep; linarith,
          by rw [Nat.zero_add, dist_comm]; exact ne_of_gt hsep.2⟩
    · intro u hu i hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · rw [hLctx.2 i] at hmem
        split_ifs at hmem with hi
        · have hd := sub_upper_dist_q ctxL (by rw [hLctx.2 i]; simp [hi]; exact hmem)
          rw [Nat.zero_add, dist_comm] at hd
          exact (ne_of_gt (mnti_data_hwA_qL hT d (by omega : i.val + 1 + 1 ≤ L4))) hd
        · exact (Finset.notMem_erase _ _) hmem
      · have hd := sub_upper_dist_q ctxL hmem
        rw [Nat.zero_add, dist_comm] at hd
        exact (ne_of_gt (mnti_data_hwB_qL hT d (by omega : i.val + 1 ≤ L4))) hd
    · intro i _ x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.mp hx
      rw [hLctx.2 i] at hx2
      split_ifs at hx2 with hi
      · exact False.elim (hx2 (by simpa only [Nat.zero_add] using hx1))
      · by_contra hne
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
        exact hx2 (Finset.mem_erase.mpr ⟨hne.1, by simpa only [Nat.zero_add] using hx1⟩)
  have h0_sep : ∀ u ∈ ({wA, wB} : Finset Plane), ivP C r 0 ≠ u ∧ ivQ C r 0 ≠ u ∧ dist (ivQ C r 0) u ≠ 1 := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · have hp0 := hpAL 0 (by omega)
      have hq0 := mnti_data_hwA_qL hT d (by omega : 0 + 1 ≤ L4)
      exact ⟨fun h => by rw [h, dist_self] at hp0; linarith,
        fun h => by rw [h, dist_self] at hq0; linarith, by rw [dist_comm]; exact ne_of_gt hq0⟩
    · have hp0 := hpBL 0 (by omega)
      have hq0 := mnti_data_hwB_qL hT d (by omega : 0 ≤ L4)
      exact ⟨fun h => by rw [h, dist_self] at hp0; linarith,
        fun h => by rw [h, dist_self] at hq0; linarith, by rw [dist_comm]; exact ne_of_gt hq0⟩
  have hU0 : v10Upper C r 1 \ ctxL.U ⟨0, by omega⟩ ⊆ {wA, wB} := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.mp hx
    rw [hLctx.2 ⟨0, by omega⟩] at hx2
    split_ifs at hx2 with hi
    · exact False.elim (hx2 hx1)
    · by_contra hne
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
      exact hx2 (Finset.mem_erase.mpr ⟨hne.1, hx1⟩)
  exact ⟨hUsep, h0_sep, hU0⟩

/-- Separation of left-run processed vertices (`FL.proc`, `1 ≤ L4`) from any right merged apex
`mergedApex C rt (L4 + 1 + k + 1)` (`k + 1 < R4`). -/
private lemma mnti_left_tR_sep {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
    {rule : RuleSpec} (hg : RuleWindowGeom C nodeGeom r0 rule)
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    {L4 R4 : ℕ} (hL4 : 1 ≤ L4) (_hR4 : 1 ≤ R4)
    (ctxL : SubStripCtx C (cycShift (numIntervals_pos C) r0 t) 0 L4)
    (ctxR : SubStripCtx C (cycShift (numIntervals_pos C) r0 t) (L4 + 1) R4)
    (hsmallR : ctxR.subConc 0 (R4 + 1) < 600 * ddeg)
    {anchorL baseL : Finset Plane} {FL : RunFrontier M}
    (hRL : SubRunReady C (cycShift (numIntervals_pos C) r0 t) ctxL false false anchorL baseL (L4 - 1) FL)
    (hAnc_deep : ∀ {y : Plane}, y ∈ M.X →
      OuterChordApply.RightEndpoint C (winBaseIdx C r0 rule.la)
        (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t))
        (winOffExt C r0 rule.la rule.nodes.length (blockOf rule.la t + 1))
        ((ruleBlocks nodeGeom rule.la rule.ra rule.nodes)[blockOf rule.la t]'(OuterMidCorner.blockOf_lt_length nodeGeom ht))
        .deep y →
      ∀ x ∈ anchorL, x ≠ ivQ C (cycShift (numIntervals_pos C) r0 t) 0 → x ≠ y ∧ dist x y ≠ 1) :
    ∀ k, k + 1 < R4 → MergedAt C (cycShift (numIntervals_pos C) r0 t) (L4 + 1 + k + 1) →
      ∀ x ∈ FL.proc, dist x (mergedApex C (cycShift (numIntervals_pos C) r0 t) (L4 + 1 + k + 1)) ≠ 1 := by
  let rt := cycShift (numIntervals_pos C) r0 t
  have hT := ctxL.hT
  have hD : L4 + 1 + R4 + 2 ≤ intLen C (cycShift (numIntervals_pos C) r0 t) := ctxR.hM
  have hD_rt : L4 + 1 + R4 + 2 ≤ intLen C rt := ctxR.hM
  intro k hk hm x hx
  rcases hRL.hproc x hx with hxA | ⟨i, hi, rfl | rfl⟩ | ⟨i, hi, hmL, rfl⟩
  · by_cases hxq0 : x = ivQ C rt 0
    · subst hxq0; rw [dist_comm]
      exact (sub_merged_far_q ctxR (k := k) (j := 0) hk (by omega) hm (by omega) (by omega)).1
    · exact (hAnc_deep hm.1 (sub_tApex_rightDeep hg ht hnm1 hhasT ctxR hk hm) x hxA hxq0).2
  · rw [dist_comm]
    exact (sub_merged_far_p ctxR hsmallR (k := k) (j := 0 + i + 1) hk (by omega) hm).1
  · rw [dist_comm]
    exact (sub_merged_far_q ctxR (k := k) (j := 0 + i + 1) hk (by omega) hm (by omega) (by omega)).1
  · have hgL := sub_tApex_ang_le ctxL (k := i) (by omega) hmL
    have hgR := sub_tApex_ang_le ctxR (k := k) hk hm
    have hsep := interval_tApex_tApex_dist_gt_one C rt hT (j₁ := 0 + i + 2) (j₂ := L4 + 1 + k + 2)
      (by omega) (by omega) (by omega)
      (by simpa only [Nat.zero_add, show i + 2 - 1 = i + 1 by omega] using hgL)
      (by simpa only [show L4 + 1 + k + 2 - 1 = L4 + 1 + k + 1 by omega] using hgR)
    exact hsep.2.1

/-- Shared `mnti` left-side (`1 ≤ L4`) standard-entry runner into `MntiOpenInv` + `SoundPool6` + `OwnedBefore`. -/
private lemma mnti_v10_std_left_open_ge1 {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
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
    (hP : SoundPool13 Fs P) (hinv : WinInv3 C nodeGeom r0 rule em_in t (.std Fs))
    (hsh_in : em_in = 1 → t ≠ 0 → ctxL.subColState 0 = .st2)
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
    winInv3_prep_nonM1_std hg hcf ht hnm1 ht0.symm rfl hcov hP hinv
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
    have hst2 : ∀ v, F.sCur = some v → ctxL.subColState 0 = .st2 := fun v hv => by
      by_cases hem1 : em_in = 1
      · by_cases ht0' : t = 0
        · exact absurd hv (by rw [hs_t0 ht0']; simp)
        · exact hsh_in hem1 ht0'
      · exact absurd hv (by rw [hs_ne1 hem1]; simp)
    exact (subLeftSlot_of_sharedEntry ctxL hsmallL hL4 false hshF hst2 u hu).2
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

/-- Shared `mnti` left-side (`1 ≤ L4`) M1-entry runner into `MntiOpenInv` + `SoundPool6` + `OwnedBefore`. -/
private lemma mnti_v10_m1_left_open_ge1 {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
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
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P) (hinv : WinInv3 C nodeGeom r0 rule em_in t (.m1 Fm))
    (selected : Bool)
    (hqb : selected = true →
      (unitNbs M.X (ivQ C (cycShift (numIntervals_pos C) r0 t) 0) \
        {ivP C (cycShift (numIntervals_pos C) r0 t) 0,
         ivP C (cycShift (numIntervals_pos C) r0 t) 1,
         ivQ C (cycShift (numIntervals_pos C) r0 t) 1}).card ≤
        if ctxL.subColState 0 = .st2 then 1 else 2)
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
  have hnot : ∀ Fmi, (JuncFrontier.m1 Fm : JuncFrontier M) ≠ .m1In Fmi := fun _ h => nomatch h
  have hm := hinv.h2.hinv.hm1 Fm rfl
  have hWxL := subRunWxSep_cleanWx hg hcf ht hnm1 hhasT ctxL
  obtain ⟨hUL, hU0_pq, hU0L⟩ := subRunUSep_mnti_left hL4 d ctxL hLctx
  obtain ⟨hEsepL, hcov0, hown0, hfut_ch, hWx_ch, hp1_sep, hq0_sep, hq1_sep, hqL_sep, hpend_q0⟩ :=
    subEntrySep_of_m1Out hg hcf ht hnm1 hhasT ctxL (E := intLen C rt) hsmallL hL4 (by omega) le_rfl false
      htri0 (fun h => by cases h) hcov hinv
  have hR := mnti_corner_right_endpoints hg ht hnm1 d
  have hU_init : Disjoint Fm.proc {wA, wB} ∧ (∀ u ∈ ({wA, wB} : Finset Plane), u ∉ Fm.charged) ∧
      (∀ u ∈ ({wA, wB} : Finset Plane), Fm.qLeft ≠ some u) := by
    refine ⟨Finset.disjoint_right.mpr (fun u hu hx =>
        ((winInv_deep_dist_gt_one hg hcf ht hnm1 hcov hinv.h2.hinv hnot (hR u hu).1 (hR u hu).2).2 _ hx).2.2 rfl),
      fun u hu => (winInv_deep_dist_gt_one hg hcf ht hnm1 hcov hinv.h2.hinv hnot (hR u hu).1 (hR u hu).2).1,
      fun u hu hq => by
        obtain ⟨hb2, hbl2, hxL⟩ := hm.2.2.2.2.1 u hq
        exact (qLeft_sep_right_se2 hg hcf ht.le hm.1 hm.2.1 hm.2.2.1 hb2 hbl2 hxL hb le_rfl
          (by intro h; cases h) (hR u hu).2).2.2 rfl⟩
  have hWx0 : ∀ y ∈ cleanWx C nodeGeom r0 rule t,
      ivP C rt 0 ≠ y ∧ ivQ C rt 0 ≠ y ∧ dist (ivQ C rt 0) y ≠ 1 := fun y hy => by
    have hp := OuterGeomDischarge.deep_cleanWx_sep hcf ht hnm1 (interval_p_leftDeep hg ht hnm1 (j := 0) (by omega)) hy
    have hq := OuterGeomDischarge.deep_cleanWx_sep hcf ht hnm1 (interval_q_leftDeep hg ht hnm1 (j := 0) (by omega) htri0) hy
    exact ⟨hp.2.2, hq.2.2, hq.2.1⟩
  obtain ⟨F1, hR0, hW0, hown1, hP1⟩ := sub_init_fromM1_win hg ht hnm1 ctxL hsmallL hL4 false
    (E := intLen C rt) (by omega) le_rfl hUL hU0L hWx0 hU0_pq
    htri0 hdeg1 hcov0 hP hown0 hWx_ch hfut_ch hU_init
    hp1_sep hq0_sep hq1_sep hqL_sep hEsepL hpend_q0 selected hqb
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
      · exact ⟨((winInv_deep_dist_gt_one hg hcf ht hnm1 hcov hinv.h2.hinv hnot hyX hyR).2 x hxF).2.2,
          ((winInv_deep_dist_gt_one hg hcf ht hnm1 hcov hinv.h2.hinv hnot hyX hyR).2 x hxF).2.1⟩,
    hFp, hFsM, hMnti, by simpa only [OuterMidCorner.blockOf_succ, hFp] using hownFL,
    by simpa only [subEffRawState_false, subEffCol_false] using hPO⟩

/-- Shared `mnti` `R4 = 0` Phase-A + R0 executor with compressed `P_mid` (`L4 ≥ 0`, any `L0 : Bool`). -/
private lemma mnti_v10_open_to_R0 {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
    {rule : RuleSpec} (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    {L4 : ℕ} (hD : intLen C (cycShift (numIntervals_pos C) r0 t) = L4 + 3) {wA wB : Plane}
    (d : OuterMntiM1Geom.MntiCornerData C (cycShift (numIntervals_pos C) r0 t) L4 wA wB)
    {L0 : Bool} {Fopen : Open6Frontier M L0} {P_open : List DP6}
    (hI : MntiOpenInv C (cycShift (numIntervals_pos C) r0 t) L4 wA wB (cleanWx C nodeGeom r0 rule t) Fopen)
    (hownO : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) Fopen.proc)
    (hP_open : SoundPool6 Fopen P_open)
    (lowA lowB : Bool)
    (hlowA : lowA = true → (OuterMntiM1Geom.mntiOutA C (cycShift (numIntervals_pos C) r0 t) L4 wA wB).card ≤ 2)
    (hlowB : lowB = true → (OuterMntiM1Geom.mntiOutB C (cycShift (numIntervals_pos C) r0 t) L4 wA wB).card ≤ 2)
    (P_mid : List DPMidNt)
    (hmid : let rt := cycShift (numIntervals_pos C) r0 t
      let aqL := decide (dist wA (ivQ C rt L4) = 1)
      let sa := decide (∃ s, Fopen.sM = some s ∧ dist wA s = 1)
      let aw := decide (dist wA wB = 1)
      let eHi := 4 - (if aqL then 1 else 0) - (if sa then 1 else 0) - (if aw then 1 else 0)
      let extWa := if lowA then min (2 - (if sa then 1 else 0)) eHi else eHi
      poolLeBool DPMidNt.leBool P_mid (poolBridgeMidNtStepA L0 Fopen.sM.isSome aqL sa extWa P_open) = true) :
    let rt := cycShift (numIntervals_pos C) r0 t
    let aw := decide (dist wA wB = 1)
    let aqR := decide (dist wB (ivQ C rt (L4 + 2)) = 1)
    let eHi := 4 - (if aw then 1 else 0) - (if aqR then 1 else 0)
    let extWb := if lowB then min 2 eHi else eHi
    P_mid ≠ [] ∧
    ∃ G : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std G) ∧
      SoundJuncPool (.std G) (.std (poolBridgeMidNtToR0 aw aqR extWb P_mid)) ∧
      OuterDispatch.WinInv2 C nodeGeom r0 rule 0 (t + 1) (.std G) := by
  let rt := cycShift (numIntervals_pos C) r0 t
  have hlen_rt : intLen C (cycShift (numIntervals_pos C) r0 t) = intLen C rt := rfl
  have htL : (nodeGeom (rule.nodes[t]'ht)).tL = true := by
    by_contra hne
    have hprev : C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) rt)) = intVert C rt (L4 + 2) := by
      rw [← intVert_last C rt, hD, prev_intVert_succ]
    exact (hg.hmatch t ht).2.2.2.2.2.2.2.2 (Bool.eq_false_iff.mpr hne) hnm1 (hprev ▸ d.htriB)
  let aqL := decide (dist wA (ivQ C rt L4) = 1)
  let sa := decide (∃ s, Fopen.sM = some s ∧ dist wA s = 1)
  let aw := decide (dist wA wB = 1)
  let aqR := decide (dist wB (ivQ C rt (L4 + 2)) = 1)
  obtain ⟨A, hpA, hwA, hcovA, hcomplA, hownA, hPA⟩ :=
    mnti_open_stepA hg hcf ht hnm1 d hI hownO hP_open aqL sa aw lowA
      decide_eq_true_iff.symm decide_eq_true_iff.symm decide_eq_true_iff.symm hlowA
  have hpA' : A.nextFrontier.pA = ivP C rt (L4 + 1) := hpA
  have hwA' : A.nextFrontier.wA = wA := hwA
  have hPmid : SoundPoolMidNt A.nextFrontier P_mid := SoundPoolMidNt.of_poolLeBool hmid hPA
  have hPmid_ne : P_mid ≠ [] := fun h => by rcases hPmid with ⟨d0, hd0, _⟩; rw [h] at hd0; cases hd0
  have hf := mnti_stepA_right_fresh (hg.hT_bound t ht hnm1) d hI A hpA hwA
  have hpB := hf.1 (ivP C rt (L4 + 2))
    ((mem_runFutureSet_iff C rt _ _).mpr ⟨C.mem_X _, Or.inl ⟨L4 + 2, by omega, by omega, rfl⟩⟩)
  have hpD := hf.1 (ivP C rt (L4 + 3))
    ((mem_runFutureSet_iff C rt _ _).mpr ⟨C.mem_X _, Or.inl ⟨L4 + 3, by omega, by omega, rfl⟩⟩)
  have hqB := hf.1 (ivQ C rt (L4 + 2))
    ((mem_runFutureSet_iff C rt _ _).mpr ⟨ivQ_mem_X C rt d.htriB, Or.inr ⟨L4 + 2, by omega, by omega, rfl⟩⟩)
  obtain ⟨G, hGcov, hGP, hGinv2⟩ := mnti_R0_finish_after_stepA hg hcf ht hnm1 htL hD A
    (by simpa only [hwA] using d) hcovA (by simpa only [hwA, hD] using hcomplA) hownA hPmid
    aw aqR lowB (by simpa only [hwA] using (decide_eq_true_iff (p := dist wA wB = 1)).symm)
    decide_eq_true_iff.symm (by simpa only [hwA] using hlowB) hpB hpD hf.2 hqB
  exact ⟨hPmid_ne, G, hGcov, hGP, hGinv2⟩

/-- Shared `mnti` `1 ≤ R4` Phase-A + Phase-B + right-run executor (`L4 ≥ 0`, any `L0 : Bool`). -/
private lemma mnti_v10_open_to_right_run {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
    {rule : RuleSpec} (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    {L4 R4 : ℕ} (hR4 : 1 ≤ R4) (hD_eq : intLen C (cycShift (numIntervals_pos C) r0 t) = L4 + R4 + 3)
    {wA wB : Plane} (d : OuterMntiM1Geom.MntiCornerData C (cycShift (numIntervals_pos C) r0 t) L4 wA wB)
    (ctxR : SubStripCtx C (cycShift (numIntervals_pos C) r0 t) (L4 + 1) R4)
    (hsmallR : ctxR.subConc 0 (R4 + 1) < 600 * ddeg)
    (hRctx : MntiRightCtx C (cycShift (numIntervals_pos C) r0 t) L4 R4 wB ctxR)
    {L0 : Bool} {Fopen : Open6Frontier M L0} {P_open : List DP6}
    (hI : MntiOpenInv C (cycShift (numIntervals_pos C) r0 t) L4 wA wB (cleanWx C nodeGeom r0 rule t) Fopen)
    (hownO : OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) Fopen.proc)
    (hP_open : SoundPool6 Fopen P_open)
    (hOpen_tR : ∀ k, k + 1 < R4 → MergedAt C (cycShift (numIntervals_pos C) r0 t) (L4 + 1 + k + 1) →
      ∀ x ∈ Fopen.proc, dist x (mergedApex C (cycShift (numIntervals_pos C) r0 t) (L4 + 1 + k + 1)) ≠ 1)
    (lowA lowB : Bool)
    (hlowA : lowA = true → (OuterMntiM1Geom.mntiOutA C (cycShift (numIntervals_pos C) r0 t) L4 wA wB).card ≤ 2)
    (hlowB : lowB = true → (OuterMntiM1Geom.mntiOutB C (cycShift (numIntervals_pos C) r0 t) L4 wA wB).card ≤ 2)
    (P_mid : List DPMidNt)
    (hmid : let rt := cycShift (numIntervals_pos C) r0 t
      let aqL := decide (dist wA (ivQ C rt L4) = 1)
      let sa := decide (∃ s, Fopen.sM = some s ∧ dist wA s = 1)
      let aw := decide (dist wA wB = 1)
      let eHi := 4 - (if aqL then 1 else 0) - (if sa then 1 else 0) - (if aw then 1 else 0)
      let extWa := if lowA then min (2 - (if sa then 1 else 0)) eHi else eHi
      poolLeBool DPMidNt.leBool P_mid (poolBridgeMidNtStepA L0 Fopen.sM.isSome aqL sa extWa P_open) = true)
    (T_R : FixPoolTable) (hTR : T_R.closedOK = true) (ctrlR : ℕ → ℕ)
    (hinitR : P_mid ≠ [] →
      let rt := cycShift (numIntervals_pos C) r0 t
      let aw := decide (dist wA wB = 1)
      let aqR := decide (dist wB (ivQ C rt (L4 + 2)) = 1)
      let ra := decide (∃ u, subLeftSlot ctxR false false 0 = some u ∧ dist wB u = 1)
      let eHi := 4 - (if aw then 1 else 0) - (if aqR then 1 else 0) - (if ra then 1 else 0)
      let extWb := if lowB then min (2 - (if ra then 1 else 0)) eHi else eHi
      poolLeBool DP10.leBool (T_R.poolAt (ctrlR 0))
        (poolBridgeMidNtToRun (ctxR.subColState 0).hasL aw aqR ra extWb (ctxR.subColState 0).qExt P_mid) = true)
    (hstepR : ∀ k < R4 - 1,
      (ctrlR k, ctrlR (k + 1),
        (ctxR.subRawBranch k).params (ctxR.subRawState k) (ctxR.subColState (k + 1))) ∈ T_R.edges) :
    let rt := cycShift (numIntervals_pos C) r0 t
    ∃ anchor nextBase : Finset Plane, ∃ GR : RunFrontier M,
      SubEntrySep C rt (intLen C rt) ctxR false false anchor ∧
      SubRunWxSep C rt ctxR (intLen C rt) (cleanWx C nodeGeom r0 rule t) ∧
      SubRunReady C rt ctxR false false anchor nextBase (R4 - 1) GR ∧
      SubRunWinInv C rt ctxR false false (intLen C rt) (R4 - 1) (cleanWx C nodeGeom r0 rule t) ∅ anchor GR ∧
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la t + 1) GR.proc ∧
      AnchoredPrepay.SoundPool10Pre anchor (subEntryPending ctxR false false) GR nextBase
        (subActivePending ctxR false false (R4 - 1)) (T_R.poolAt (ctrlR (R4 - 1))) := by
  let rt := cycShift (numIntervals_pos C) r0 t
  have hlen_rt : intLen C (cycShift (numIntervals_pos C) r0 t) = intLen C rt := rfl
  have hT := ctxR.hT
  let aqL := decide (dist wA (ivQ C rt L4) = 1)
  let sa := decide (∃ s, Fopen.sM = some s ∧ dist wA s = 1)
  let aw := decide (dist wA wB = 1)
  let aqR := decide (dist wB (ivQ C rt (L4 + 2)) = 1)
  let ra := decide (∃ u, subLeftSlot ctxR false false 0 = some u ∧ dist wB u = 1)
  let extWb := if lowB then
      min (2 - (if ra then 1 else 0)) (4 - (if aw then 1 else 0) - (if aqR then 1 else 0) - (if ra then 1 else 0))
    else 4 - (if aw then 1 else 0) - (if aqR then 1 else 0) - (if ra then 1 else 0)
  obtain ⟨A, hpA, hwA, hcovA, hcomplA, hownA, hPA⟩ :=
    mnti_open_stepA hg hcf ht hnm1 d hI hownO hP_open aqL sa aw lowA
      decide_eq_true_iff.symm decide_eq_true_iff.symm decide_eq_true_iff.symm hlowA
  have hpA' : A.nextFrontier.pA = ivP C rt (L4 + 1) := hpA
  have hwA' : A.nextFrontier.wA = wA := hwA
  have hPmid : SoundPoolMidNt A.nextFrontier P_mid := SoundPoolMidNt.of_poolLeBool hmid hPA
  have hPmid_ne : P_mid ≠ [] := fun h => by rcases hPmid with ⟨d0, hd0, _⟩; rw [h] at hd0; cases hd0
  obtain ⟨hfut_ch, hwB_fresh⟩ := mnti_stepA_right_fresh hT d hI A hpA hwA
  have hWx_ch := mnti_stepA_Wx_fresh hg hcf ht hnm1 d hI A
  have hWxR := subRunWxSep_cleanWx hg hcf ht hnm1 hhasT ctxR
  have hU0R : v10Upper C rt (L4 + 2) \ ctxR.U ⟨0, by omega⟩ ⊆ {wB} := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.mp hx
    rw [hRctx.2 ⟨0, by omega⟩] at hx2
    simp only [↓reduceIte] at hx2
    by_contra hne
    exact hx2 (Finset.mem_erase.mpr ⟨Finset.mem_singleton.not.mp hne, hx1⟩)
  have hWx0R : ∀ y ∈ cleanWx C nodeGeom r0 rule t,
      ivP C rt (L4 + 1) ≠ y ∧ wA ≠ y ∧ wB ≠ y ∧ dist wB y ≠ 1 := fun y hy => by
    obtain ⟨ha, _, hb, hwb⟩ := mnti_data_Wx_sep hg hcf ht hnm1 d y hy
    have hp := OuterGeomDischarge.deep_cleanWx_sep hcf ht hnm1
      (interval_p_leftDeep hg ht hnm1 (j := L4 + 1) (by omega)) hy
    exact ⟨hp.2.2,
      fun he => ha (by rw [← he]; exact (Finset.mem_filter.mp d.hA).2),
      fun he => hb (by rw [← he]; exact (Finset.mem_filter.mp d.hB).2), hwb⟩
  have hcomplR : OuterMidCorner.MidNtCompl A.nextFrontier
      (insert wB (cleanWx C nodeGeom r0 rule t ∪ runFutureSet C rt (intLen C rt) (L4 + 1))) := by
    intro v hvX hvW hvP hvPA hvWA
    apply hcomplA v hvX _ hvP hvPA hvWA
    simp only [Finset.mem_insert, Finset.mem_union, not_or] at hvW ⊢
    refine ⟨fun h => hvWA (h.trans hwA.symm), hvW.1, hvW.2.1, fun hf => ?_⟩
    obtain ⟨_, ⟨j, hj1, hj2, rfl⟩ | ⟨j, hj1, hj2, rfl⟩⟩ := (mem_runFutureSet_iff C rt (intLen C rt) L4).mp hf
    · by_cases hj : j = L4 + 1
      · exact hvPA (hj ▸ hpA.symm)
      · exact hvW.2.2 ((mem_runFutureSet_iff C rt (intLen C rt) (L4 + 1)).mpr ⟨hvX, Or.inl ⟨j, by omega, hj2, rfl⟩⟩)
    · by_cases hj : j = L4 + 1
      · subst hj; exact d.hnt (by simpa only [isTriEdge, ivQ, next_intVert] using hvX)
      · exact hvW.2.2 ((mem_runFutureSet_iff C rt (intLen C rt) (L4 + 1)).mpr ⟨hvX, Or.inr ⟨j, by omega, hj2, rfl⟩⟩)
  have hpA_cov : unitNbs M.X A.nextFrontier.pA ⊆
      insert (ivP C rt (L4 + 2)) (insert A.nextFrontier.wA A.nextFrontier.charged) := by
    intro v hv
    change v ∈ unitNbs M.X A.pA at hv
    rw [hpA, mnti_data_neighborsA d] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    have hch_def : A.nextFrontier.charged = insert Fopen.pM (insOpt Fopen.qM (insOpt Fopen.sM Fopen.charged)) := rfl
    rcases hv with rfl | rfl | rfl | hv4
    · refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
      rw [hch_def]; change C.poly.v (intVert C rt L4) ∈ _; rw [← hI.cov.hpM]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
      rw [hch_def, hI.qM]; exact Finset.mem_insert_of_mem (by simp [insOpt])
    · rw [hv4, ← hwA']; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hwA_cov : unitNbs M.X A.nextFrontier.wA ⊆
      insert wB (insert A.nextFrontier.pA (insert A.nextFrontier.wA A.nextFrontier.charged)) := by
    intro v hv
    have hvX := (Finset.mem_filter.mp hv).1
    have hdv := (Finset.mem_filter.mp hv).2
    by_cases hwhere : v ∈ insert A.wA (insert wB (cleanWx C nodeGeom r0 rule t ∪
        runFutureSet C rt (intLen C rt) L4)) ∨ v ∈ A.nextFrontier.proc
    · rcases mnti_stepB_known hg hcf ht hnm1 A (by simpa only [hwA] using d) hcovA hwB_fresh
          A.wA (Or.inr (Or.inl rfl)) v hv hwhere with rfl | rfl | rfl | rfl | rfl | hc
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      · exact Finset.mem_insert_self _ _
      · exact False.elim (d.cross_nonadjacent.1 (by change dist A.wA _ = 1 at hdv; rwa [hwA] at hdv))
      · exact False.elim ((ne_of_gt (mnti_data_hwA_qR hT d le_rfl (by omega)))
          (by change dist A.wA _ = 1 at hdv; rwa [hwA] at hdv))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hc))
    · push Not at hwhere
      have hc := hcomplA v hvX (by simpa only [hwA] using hwhere.1) hwhere.2
        (fun h => hwhere.2 (h ▸ A.nextFrontier.hpA_mem))
        (fun h => hwhere.2 (h ▸ A.nextFrontier.hwA_mem))
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hc))
  have hpB_sep : ∀ x ∈ A.nextFrontier.proc, dist x (ivP C rt (L4 + 2)) = 1 → x = ivP C rt (L4 + 1) := by
    intro x hx hd
    have hmem : x ∈ unitNbs M.X (ivP C rt (L4 + 2)) :=
      Finset.mem_filter.mpr ⟨A.nextFrontier.hproc_sub hx, by rwa [dist_comm]⟩
    rw [mnti_data_neighborsB d] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · rfl
    · exact absurd hx (hfut_ch _ ((mem_runFutureSet_iff C rt (intLen C rt) (L4 + 1)).mpr
        ⟨C.mem_X _, Or.inl ⟨L4 + 3, by omega, by omega, rfl⟩⟩)).1
    · exact absurd hx (hfut_ch _ ((mem_runFutureSet_iff C rt (intLen C rt) (L4 + 1)).mpr
        ⟨ivQ_mem_X C rt d.htriB, Or.inr ⟨L4 + 2, by omega, by omega, rfl⟩⟩)).1
    · exact absurd hx hwB_fresh.1
  have hqB_fresh : ivQ C rt (L4 + 2) ∉ A.nextFrontier.proc ∧ ivQ C rt (L4 + 2) ∉ A.nextFrontier.charged :=
    hfut_ch _ ((mem_runFutureSet_iff C rt (intLen C rt) (L4 + 1)).mpr
      ⟨ivQ_mem_X C rt d.htriB, Or.inr ⟨L4 + 2, by omega, by omega, rfl⟩⟩)
  have hqB_sep : ∀ x ∈ A.nextFrontier.proc, dist x (ivQ C rt (L4 + 2)) ≠ 1 :=
    mnti_right_apex_no_proc hT (by simpa only [show A.nextFrontier.wA = wA from hwA] using d) hcovA hqB_fresh
  have hwB_proc : ∀ x ∈ A.nextFrontier.proc, dist x wB = 1 → x = wA := by
    intro x hx hd
    by_cases hxw : x = A.nextFrontier.wA
    · exact hxw.trans hwA
    · exfalso
      have hxp : x ≠ A.nextFrontier.pA := fun he =>
        d.cross_nonadjacent.2.1 (by rw [dist_comm, ← hpA', ← he]; exact hd)
      have hh := hcovA.hcov_inner x hx hxp hxw (Finset.mem_filter.mpr ⟨mnti_wB_mem_X d, hd⟩)
      simp only [Finset.mem_insert] at hh
      rcases hh with h | h | h
      · exact hwB_fresh.1 (h ▸ A.nextFrontier.hpA_mem)
      · exact hwB_fresh.1 (h ▸ A.nextFrontier.hwA_mem)
      · exact hwB_fresh.2 h
  have hproc_qR : ∀ j, L4 + 3 ≤ j → j < intLen C rt → isTriEdge M.X C (intVert C rt j) →
      ∀ x ∈ A.nextFrontier.proc, x ≠ ivQ C rt j ∧ dist x (ivQ C rt j) ≠ 1 := by
    intro j hj1 hj2 htr x hx
    have hf := hfut_ch _ ((mem_runFutureSet_iff C rt (intLen C rt) (L4 + 1)).mpr
      ⟨ivQ_mem_X C rt htr, Or.inr ⟨j, by omega, hj2, rfl⟩⟩)
    refine ⟨fun he => hf.1 (he ▸ hx), fun hd => ?_⟩
    by_cases hxp : x = A.nextFrontier.pA
    · exact (interval_p_q_dist_gt_one_right C rt hT (j₁ := L4 + 1) (j₂ := j) (by omega) hj2).2.1
        (by change dist (ivP C rt (L4 + 1)) (ivQ C rt j) = 1; rw [← hpA', ← hxp]; exact hd)
    · by_cases hxw : x = A.nextFrontier.wA
      · exact (ne_of_gt (mnti_data_hwA_qR hT d (by omega) hj2)) (by rw [← hwA', ← hxw]; exact hd)
      · have hh := hcovA.hcov_inner x hx hxp hxw (Finset.mem_filter.mpr ⟨ivQ_mem_X C rt htr, hd⟩)
        simp only [Finset.mem_insert] at hh
        rcases hh with h | h | h
        · exact hf.1 (h ▸ A.nextFrontier.hpA_mem)
        · exact hf.1 (h ▸ A.nextFrontier.hwA_mem)
        · exact hf.2 h
  have hU_not_anchor : ∀ (i : Fin R4) (u : Plane), u ∈ ctxR.U i → u ∉ insert wB A.nextFrontier.proc := by
    intro i u hu hmem
    rcases Finset.mem_insert.mp hmem with rfl | hxF
    · by_cases hi0 : i.val = 0
      · have h0 : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [h0, hRctx.2 ⟨0, by omega⟩] at hu; simp only [↓reduceIte] at hu
        exact (Finset.notMem_erase _ _) hu
      · have hd := sub_upper_dist_q ctxR hu
        rw [dist_comm] at hd
        exact (ne_of_gt (mnti_data_hwB_qR hT d (by omega) (by omega))) hd
    · have hd := sub_upper_dist_q ctxR hu
      by_cases hi0 : i.val = 0
      · rw [hi0, Nat.add_zero] at hd; exact hqB_sep u hxF (by rwa [dist_comm])
      · exact (hproc_qR (L4 + 1 + i.val + 1) (by omega) (by omega) (ctxR.htri i.val i.isLt) u hxF).2
          (by rwa [dist_comm])
  have hEsepR : SubEntrySep C rt (intLen C rt) ctxR false false (insert wB A.nextFrontier.proc) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro j hj1 hj2 x hx
      rcases Finset.mem_insert.mp hx with rfl | hxF
      · have h := mnti_data_hwB_pR hT d hj1 hj2
        exact ⟨fun he => by rw [he, dist_self] at h; linarith, ne_of_gt h⟩
      · have hf := hfut_ch _ ((mem_runFutureSet_iff C rt (intLen C rt) (L4 + 1)).mpr
          ⟨C.mem_X _, Or.inl ⟨j, by omega, hj2, rfl⟩⟩)
        refine ⟨fun he => hf.1 (by simpa only [← he] using hxF), fun hd => ?_⟩
        by_cases hxp : x = A.nextFrontier.pA
        · exact (interval_p_p_dist_gt_one C rt (j₁ := L4 + 1) (j₂ := j) (by omega) hj2).2.1
            (by change dist (ivP C rt (L4 + 1)) (ivP C rt j) = 1; rw [← hpA', ← hxp]; exact hd)
        · by_cases hxw : x = A.nextFrontier.wA
          · exact (ne_of_gt (mnti_data_hwA_pR hT d hj1 hj2)) (by rw [← hwA', ← hxw]; exact hd)
          · have hh := hcovA.hcov_inner x hxF hxp hxw (Finset.mem_filter.mpr ⟨C.mem_X _, hd⟩)
            simp only [Finset.mem_insert] at hh
            rcases hh with h | h | h
            · exact hf.1 (h ▸ A.nextFrontier.hpA_mem)
            · exact hf.1 (h ▸ A.nextFrontier.hwA_mem)
            · exact hf.2 h
    · intro j hj1 hj2 htr x hx
      rcases Finset.mem_insert.mp hx with rfl | hxF
      · have h := mnti_data_hwB_qR hT d hj1 hj2
        exact ⟨fun he => by rw [he, dist_self] at h; linarith, ne_of_gt h⟩
      · exact hproc_qR j hj1 hj2 htr x hxF
    · intro k hk hm x hx
      have hang := sub_tApex_ang_le ctxR hk hm
      have htrJ : isTriEdge M.X C (intVert C rt (L4 + 1 + k + 1)) := ctxR.htri k (by omega)
      have hsepAB := mnti_corner_merged_right_sep hT d (j := L4 + 1 + k + 1) (by omega) (by omega) htrJ hang
      rcases Finset.mem_insert.mp hx with rfl | hxF
      · exact ne_of_gt hsepAB.2
      · change x ∈ insert A.pA (insert A.wA Fopen.proc) at hxF
        rcases Finset.mem_insert.mp hxF with rfl | hx1
        · rw [hpA, dist_comm]
          exact (sub_merged_far_p ctxR hsmallR (k := k) (j := L4 + 1) hk (by omega) hm).1
        · rcases Finset.mem_insert.mp hx1 with rfl | hxO
          · rw [hwA]; exact ne_of_gt hsepAB.1
          · exact hOpen_tR k hk hm x hxO
    · intro u hu
      obtain ⟨i, _, hUi⟩ := sub_entryPending_upper ctxR false false hu
      exact hU_not_anchor i u hUi
    · intro u hu
      exact hU_not_anchor ⟨0, by omega⟩ u (sub_leftSlot_mem ctxR false false (by omega) hu)
  have hExtWB : (unitNbs M.X wB ∩ (A.nextFrontier.charged \ insOpt (subLeftSlot ctxR false false 0) ∅)).card ≤ extWb := by
    let B := A.nextFrontier.charged \ insOpt (subLeftSlot ctxR false false 0) ∅
    have hpB_not : ivP C rt (L4 + 2) ∉ B := fun h =>
      (hfut_ch _ ((mem_runFutureSet_iff C rt (intLen C rt) (L4 + 1)).mpr
        ⟨C.mem_X _, Or.inl ⟨L4 + 2, by omega, by omega, rfl⟩⟩)).2 (Finset.mem_sdiff.mp h).1
    have hqB_not : ivQ C rt (L4 + 2) ∉ B := fun h => hqB_fresh.2 (Finset.mem_sdiff.mp h).1
    have hwA_not : wA ∉ B := fun h => (hwA' ▸ A.nextFrontier.hwA_not_ch) (Finset.mem_sdiff.mp h).1
    have hs_out : ra = true → ∃ s ∈ OuterMntiM1Geom.mntiOutB C rt L4 wA wB, s ∉ B := by
      intro hra
      obtain ⟨u, hu, hdu⟩ := of_decide_eq_true hra
      have hu_mem := sub_leftSlot_mem ctxR false false (by omega : 0 < R4) hu
      have hu_er : u ∈ (v10Upper C rt (L4 + 2)).erase wB := by
        rw [hRctx.2 ⟨0, by omega⟩] at hu_mem; simpa only [↓reduceIte] using hu_mem
      have hu_up := (Finset.mem_erase.mp hu_er).2
      rw [v10Upper_eq (by omega)] at hu_up
      obtain ⟨hu_nbq, hu_not⟩ := Finset.mem_sdiff.mp hu_up
      have huX := (Finset.mem_filter.mp hu_nbq).1
      have hu_ne_wA : u ≠ wA := fun he =>
        (ne_of_gt (mnti_data_hwA_qR hT d le_rfl (by omega)))
          (by rw [← he, dist_comm]; exact (Finset.mem_filter.mp hu_nbq).2)
      refine ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨huX, hdu⟩, ?_⟩,
        fun h => (Finset.mem_sdiff.mp h).2 (by simp [insOpt, hu])⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hu_not (by simp [h]),
        fun h => by have := (Finset.mem_filter.mp hu_nbq).2; rw [h, dist_self] at this; exact zero_ne_one this,
        hu_ne_wA⟩
    exact mnti_right_mode_budget d aqR aw ra lowB
      (fun h => of_decide_eq_true h) (fun h => of_decide_eq_true h)
      hpB_not hqB_not hwA_not hs_out hlowB
  obtain ⟨F1, hR0, hW0, hown1, hP1⟩ := sub_init_fromMidNt_win hg ht hnm1 ctxR hsmallR hR4 d
    hWxR hU0R hWx0R hcovA hwA hcomplR hPmid
    (by simpa only [OuterMidCorner.blockOf_succ] using hownA)
    hpA_cov hwA_cov hWx_ch hfut_ch hwB_fresh hpB_sep hqB_sep hwB_proc hEsepR
    aw aqR ra extWb
    (fun h => decide_eq_true (by rwa [dist_comm]))
    (fun h => decide_eq_true h)
    (fun u hu hd => decide_eq_true ⟨u, hu, hd⟩) hExtWB
  have hP1' : AnchoredPrepay.SoundPool10Pre (insert wB A.nextFrontier.proc) (subEntryPending ctxR false false)
      F1 (insert wB A.nextFrontier.proc) (subActivePending ctxR false false 0) (T_R.poolAt (ctrlR 0)) :=
    subSoundPool10Pre_of_poolLeBool (by simpa only [subEffCol_false] using hinitR hPmid_ne) hP1
  have hUR : SubRunUSep C rt ctxR (intLen C rt) ∅ :=
    subRunUSep_empty ctxR (intLen C rt) (fun i hi => by
      rw [hRctx.2 i]
      have hne0 : i.val ≠ 0 := by omega
      simp [hne0])
  obtain ⟨nextBase, GR, hRGR, hWGR, hownGR, hPGR⟩ :=
    sub_v10_ctrl_run_win hg ht hnm1 hhasT ctxR hsmallR (by simp) T_R hTR ctrlR (L := R4 - 1) (by omega)
      (fun k hk => by simpa only [subEffRawState_false, subEffCol_false] using hstepR k hk)
      hEsepR hR0 hW0 hWxR hUR hown1 hP1'
  exact ⟨insert wB A.nextFrontier.proc, nextBase, GR, hEsepR, hWxR, hRGR, hWGR, hownGR, hPGR⟩

/-- **Exact V10 `mnti` Standard-Entry Execution into `WinInv3` (fixed `(lowA, lowB)`, `.std` exit,
ALL `L4 ≥ 0, R4 ≥ 0`, with `Open6` and `MidNt` compression hooks).** -/
theorem mnti_v10_std_mode_winInv3 {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
    {rule : RuleSpec} (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    {L4 R4 : ℕ} (hD_eq : intLen C (cycShift (numIntervals_pos C) r0 t) = L4 + R4 + 3)
    {wA wB : Plane} (d : OuterMntiM1Geom.MntiCornerData C (cycShift (numIntervals_pos C) r0 t) L4 wA wB)
    (hdeg_clean : ∀ j, 1 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4)
    (htri : ∀ j < intLen C (cycShift (numIntervals_pos C) r0 t), j ≠ L4 + 1 →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    {Fs : Frontier M} {P : List DP13} {tL_in : Bool} {em_in : ℕ}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in (.std Fs))
    (hP : SoundPool13 Fs P) (hinv : WinInv3 C nodeGeom r0 rule em_in t (.std Fs))
    (lowA lowB : Bool)
    (hlowA : lowA = true → (OuterMntiM1Geom.mntiOutA C (cycShift (numIntervals_pos C) r0 t) L4 wA wB).card ≤ 2)
    (hlowB : lowB = true → (OuterMntiM1Geom.mntiOutB C (cycShift (numIntervals_pos C) r0 t) L4 wA wB).card ≤ 2)
    (P_open : Bool → List DP6) (P_mid : List DPMidNt) (P_out : List DP13)
    {em_out : ℕ} (hem2 : em_out ≠ 2) (leave_s : Bool)
    (hLeft0 : L4 = 0 →
      poolLeBool DP6.leBool (P_open false)
        (poolFrontierToOpen6L0 tL_in (poolPrepNonM1 tL_in true (t == 0) em_in P)) = true)
    (hLeft1 : 1 ≤ L4 →
      let rt := cycShift (numIntervals_pos C) r0 t
      ∃ (ctxL : SubStripCtx C rt 0 L4) (T_L : FixPoolTable) (ctrlL : ℕ → ℕ),
        ctxL.subConc 0 (L4 + 1) < 600 * ddeg ∧ MntiLeftCtx C rt L4 wA ctxL ∧
        (em_in = 1 → t ≠ 0 → ctxL.subColState 0 = .st2) ∧
        T_L.closedOK = true ∧
        poolLeBool DP10.leBool (T_L.poolAt (ctrlL 0))
          (poolInitRunFromFrontier tL_in tL_in (ctxL.subColState 0).hasL (ctxL.subColState 0).qExt
            (poolPrepNonM1 tL_in true (t == 0) em_in P)) = true ∧
        (∀ k < L4 - 1,
          (ctrlL k, ctrlL (k + 1),
            (ctxL.subRawBranch k).params (ctxL.subRawState k) (ctxL.subColState (k + 1))) ∈ T_L.edges) ∧
        (let sL := ctxL.subRawState (L4 - 1)
         poolLeBool DP6.leBool (P_open (ctxL.subColState (L4 - 1)).hasR)
          (poolExtractRunToOpen6 (decide (2 ≤ L4)) sL.prevPrev.hasR
            (ctxL.subColState (L4 - 1)).hasR sL.prev.hasL sL.merged (T_L.poolAt (ctrlL (L4 - 1)))) = true))
    (hMid : let rt := cycShift (numIntervals_pos C) r0 t
      let aqL := decide (dist wA (ivQ C rt L4) = 1)
      let aw := decide (dist wA wB = 1)
      ∀ has_sL sa : Bool, (L4 = 0 → has_sL = false) → (sa = true → has_sL = true) → P_open has_sL ≠ [] →
        let eHi := 4 - (if aqL then 1 else 0) - (if sa then 1 else 0) - (if aw then 1 else 0)
        let extWa := if lowA then min (2 - (if sa then 1 else 0)) eHi else eHi
        poolLeBool DPMidNt.leBool P_mid
          (poolBridgeMidNtStepA (decide (L4 = 0)) has_sL aqL sa extWa (P_open has_sL)) = true)
    (hRight0 : R4 = 0 →
      let rt := cycShift (numIntervals_pos C) r0 t
      let aw := decide (dist wA wB = 1)
      let aqR := decide (dist wB (ivQ C rt (L4 + 2)) = 1)
      let eHi := 4 - (if aw then 1 else 0) - (if aqR then 1 else 0)
      let extWb := if lowB then min 2 eHi else eHi
      em_out = 0 ∧ (P_mid ≠ [] → poolLeBool DP13.leBool P_out (poolBridgeMidNtToR0 aw aqR extWb P_mid) = true))
    (hRight1 : 1 ≤ R4 →
      let rt := cycShift (numIntervals_pos C) r0 t
      let aw := decide (dist wA wB = 1)
      let aqR := decide (dist wB (ivQ C rt (L4 + 2)) = 1)
      ∃ (ctxR : SubStripCtx C rt (L4 + 1) R4) (T_R : FixPoolTable) (ctrlR : ℕ → ℕ),
        ctxR.subConc 0 (R4 + 1) < 600 * ddeg ∧ MntiRightCtx C rt L4 R4 wB ctxR ∧
        T_R.closedOK = true ∧
        (P_mid ≠ [] →
          let ra := decide (∃ u, subLeftSlot ctxR false false 0 = some u ∧ dist wB u = 1)
          let eHi := 4 - (if aw then 1 else 0) - (if aqR then 1 else 0) - (if ra then 1 else 0)
          let extWb := if lowB then min (2 - (if ra then 1 else 0)) eHi else eHi
          poolLeBool DP10.leBool (T_R.poolAt (ctrlR 0))
            (poolBridgeMidNtToRun (ctxR.subColState 0).hasL aw aqR ra extWb (ctxR.subColState 0).qExt P_mid) = true) ∧
        (∀ k < R4 - 1,
          (ctrlR k, ctrlR (k + 1),
            (ctxR.subRawBranch k).params (ctxR.subRawState k) (ctxR.subColState (k + 1))) ∈ T_R.edges) ∧
        (em_out ≠ 1 → leave_s = false ∨ subRightSlot ctxR false false (R4 - 1) = none) ∧
        (em_out = 1 → t + 1 < rule.nodes.length → leave_s = true →
          ∀ sm, subRightSlot ctxR false false (R4 - 1) = some sm →
            let r1 := cycShift (numIntervals_pos C) r0 (t + 1)
            v10ColState C r1 1 = .st2 ∧ sm = v10LeftPoint C r1 1 ∧ dist (ivQ C r1 2) sm ≠ 1) ∧
        (let sR := ctxR.subRawState (R4 - 1)
         poolLeBool DP13.leBool P_out
          (poolExtractRunToFrontier (decide (2 ≤ R4)) sR.prevPrev.hasR sR.prev.hasR sR.prev.hasL
            sR.merged false leave_s 0 (T_R.poolAt (ctrlR (R4 - 1)))) = true)) :
    ∃ G : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std G) ∧
      SoundJuncPool (.std G) (.std P_out) ∧
      WinInv3 C nodeGeom r0 rule em_out (t + 1) (.std G) := by
  classical
  let rt := cycShift (numIntervals_pos C) r0 t
  have hlen_rt : intLen C (cycShift (numIntervals_pos C) r0 t) = intLen C rt := rfl
  have hb := OuterMidCorner.blockOf_lt_length nodeGeom ht
  have hfinish : ∀ {L0 : Bool} (hL0 : L0 = decide (L4 = 0)) {Fopen : Open6Frontier M L0},
      (L4 = 0 → Fopen.sM.isSome = false) →
      MntiOpenInv C rt L4 wA wB (cleanWx C nodeGeom r0 rule t) Fopen →
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) Fopen.proc →
      SoundPool6 Fopen (P_open Fopen.sM.isSome) →
      (∀ (hR1 : 1 ≤ R4) (ctxR : SubStripCtx C rt (L4 + 1) R4), ctxR.subConc 0 (R4 + 1) < 600 * ddeg →
        ∀ k, k + 1 < R4 → MergedAt C rt (L4 + 1 + k + 1) →
          ∀ x ∈ Fopen.proc, dist x (mergedApex C rt (L4 + 1 + k + 1)) ≠ 1) →
      ∃ G : Frontier M,
        JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std G) ∧
        SoundJuncPool (.std G) (.std P_out) ∧
        WinInv3 C nodeGeom r0 rule em_out (t + 1) (.std G) := by
    intro L0 hL0 Fopen hL0_sM hI hownO hPO hOpen_tR
    have hPne : P_open Fopen.sM.isSome ≠ [] := fun h => by rcases hPO with ⟨d0, hd0, _⟩; rw [h] at hd0; cases hd0
    have hsa_imp : decide (∃ s, Fopen.sM = some s ∧ dist wA s = 1) = true → Fopen.sM.isSome = true := fun h => by
      obtain ⟨s, hs, _⟩ := of_decide_eq_true h; rw [hs]; rfl
    have hmid' := hMid Fopen.sM.isSome (decide (∃ s, Fopen.sM = some s ∧ dist wA s = 1)) hL0_sM hsa_imp hPne
    by_cases hR0 : R4 = 0
    · obtain ⟨hem0, hdomR0⟩ := hRight0 hR0
      obtain ⟨hPmid_ne, G, hGcov, hGP, hGinv2⟩ := mnti_v10_open_to_R0 hg hcf ht hnm1 (by omega) d
        hI hownO hPO lowA lowB hlowA hlowB P_mid (by simpa only [hL0] using hmid')
      exact ⟨G, hGcov, SoundPool13.of_poolLeBool (hdomR0 hPmid_ne) hGP,
        hem0 ▸ winInv3_of_winInv2_em_ne1 (by decide) hGinv2⟩
    · have hR1 : 1 ≤ R4 := by omega
      obtain ⟨ctxR, T_R, ctrlR, hsmallR, hRctx, hTR, hinitR, hstepR, hem1, hsh, hexit⟩ := hRight1 hR1
      obtain ⟨anchor, nextBase, GR, hEsepR, hWxR, hRGR, hWGR, hownGR, hPGR⟩ :=
        mnti_v10_open_to_right_run hg hcf ht hnm1 hhasT hR1 hD_eq d ctxR hsmallR hRctx
          hI hownO hPO (hOpen_tR hR1 ctxR hsmallR) lowA lowB hlowA hlowB P_mid
          (by simpa only [hL0] using hmid') T_R hTR ctrlR hinitR hstepR
      obtain ⟨G, hGcov, hGP, hGinv⟩ :=
        subRunWin_extract_std_winInv3 hg hcf ht hnm1 ctxR hsmallR hR1 false (by omega)
          (hdeg_clean (L4 + 1 + R4 + 1) (by omega) (by omega))
          (htri (L4 + 1 + R4 + 1) (by omega) (by omega))
          hEsepR hWxR hRGR hWGR hownGR hPGR leave_s hem2 hem1 hsh
      exact ⟨G, hGcov, SoundPool13.of_poolLeBool (by simpa only [subEffRawState_false] using hexit) hGP, hGinv⟩
  by_cases hL0 : L4 = 0
  · subst hL0
    have ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = true := by
      by_contra hne
      exact (hg.hmatch t ht).2.2.2.2.2.2.1 (Bool.eq_false_iff.mpr hne) hnm1 (by simpa only [intVert_zero] using d.htriA)
    obtain ⟨F0, -, -, -, -, -, -, hqF, -, hPF, hpre⟩ :=
      winInv3_prep_nonM1_std hg hcf ht hnm1 ht0.symm rfl hcov hP hinv
    obtain ⟨Fopen, hFp, hFs, hI, hownO, hPO⟩ := mnti_L0_std_open hg hcf ht hnm1 d hpre hPF
    have hPO' : SoundPool6 Fopen (P_open Fopen.sM.isSome) := by
      rw [hFs, Option.isSome_none]; exact SoundPool6.of_poolLeBool (by simpa only [hqF] using hLeft0 rfl) hPO
    exact hfinish rfl (fun _ => by rw [hFs]; rfl) hI hownO hPO' (fun hR1 ctxR _ k hk hm x hx => by
      rw [hFp] at hx
      exact ((hpre.hdeep hb hm.1 (sub_tApex_rightDeep hg ht hnm1 hhasT ctxR hk hm)).2 x hx).2.1)
  · have hL1 : 1 ≤ L4 := by omega
    obtain ⟨ctxL, T_L, ctrlL, hsmallL, hLctx, hsh_in, hTL, hinitL, hstepL, hopen⟩ := hLeft1 hL1
    obtain ⟨anchorL, baseL, FL, Fopen, hRFL, hAnc, hFp, hFsM, hI, hownO, hPO⟩ :=
      mnti_v10_std_left_open_ge1 hg hcf ht hnm1 hhasT hL1 d ctxL hsmallL hLctx
        (hdeg_clean 1 le_rfl (by omega)) (htri 0 (by omega) (by omega))
        hcov hP hinv hsh_in T_L hTL ctrlL hinitL hstepL
    have hsM_is : Fopen.sM.isSome = (ctxL.subColState (L4 - 1)).hasR := by
      rw [hFsM, sub_rightSlot_isSome ctxL false false (by omega : L4 - 1 < L4), subEffCol_false]
    have hPO' : SoundPool6 Fopen (P_open Fopen.sM.isSome) := by
      rw [hsM_is]; exact SoundPool6.of_poolLeBool hopen hPO
    exact hfinish (by simp [hL0]) (fun h => absurd h hL0) hI hownO hPO' (fun hR1 ctxR hsmallR k hk hm x hx => by
      rw [hFp] at hx
      exact mnti_left_tR_sep hg ht hnm1 hhasT hL1 hR1 ctxL ctxR hsmallR hRFL hAnc k hk hm x hx)

/-- **Exact V10 `mnti` M1-Entry Execution into `WinInv3` (fixed `(lowA, lowB)`, `.std` exit,
ALL `L4 ≥ 0, R4 ≥ 0`, with `Open6` and `MidNt` compression hooks).** -/
theorem mnti_v10_m1_mode_winInv3 {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
    {rule : RuleSpec} (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    {L4 R4 : ℕ} (hD_eq : intLen C (cycShift (numIntervals_pos C) r0 t) = L4 + R4 + 3)
    {wA wB : Plane} (d : OuterMntiM1Geom.MntiCornerData C (cycShift (numIntervals_pos C) r0 t) L4 wA wB)
    (hdeg_clean : ∀ j, 1 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4)
    (htri : ∀ j < intLen C (cycShift (numIntervals_pos C) r0 t), j ≠ L4 + 1 →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    {Fm : M1OutFrontier M} {P : List DP14} {em_in : ℕ}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P) (hinv : WinInv3 C nodeGeom r0 rule em_in t (.m1 Fm))
    (selected : Bool)
    (lowA lowB : Bool)
    (hlowA : lowA = true → (OuterMntiM1Geom.mntiOutA C (cycShift (numIntervals_pos C) r0 t) L4 wA wB).card ≤ 2)
    (hlowB : lowB = true → (OuterMntiM1Geom.mntiOutB C (cycShift (numIntervals_pos C) r0 t) L4 wA wB).card ≤ 2)
    (P_open : Bool → List DP6) (P_mid : List DPMidNt) (P_out : List DP13)
    {em_out : ℕ} (hem2 : em_out ≠ 2) (leave_s : Bool)
    (hLeft0 : L4 = 0 → poolLeBool DP6.leBool (P_open false) (poolM1OutToOpen6L0 P) = true)
    (hLeft1 : 1 ≤ L4 →
      let rt := cycShift (numIntervals_pos C) r0 t
      ∃ (ctxL : SubStripCtx C rt 0 L4) (T_L : FixPoolTable) (ctrlL : ℕ → ℕ),
        ctxL.subConc 0 (L4 + 1) < 600 * ddeg ∧ MntiLeftCtx C rt L4 wA ctxL ∧
        (selected = true →
          (unitNbs M.X (ivQ C rt 0) \ {ivP C rt 0, ivP C rt 1, ivQ C rt 1}).card ≤
            if ctxL.subColState 0 = .st2 then 1 else 2) ∧
        T_L.closedOK = true ∧
        poolLeBool DP10.leBool (T_L.poolAt (ctrlL 0))
          (poolInitRunFromM1 selected (ctxL.subColState 0).hasL (decide (ctxL.subColState 0 = .st2))
            (ctxL.subColState 0).qExt (if ctxL.subColState 0 = .st2 then 1 else 2) P) = true ∧
        (∀ k < L4 - 1,
          (ctrlL k, ctrlL (k + 1),
            (ctxL.subRawBranch k).params (ctxL.subRawState k) (ctxL.subColState (k + 1))) ∈ T_L.edges) ∧
        (let sL := ctxL.subRawState (L4 - 1)
         poolLeBool DP6.leBool (P_open (ctxL.subColState (L4 - 1)).hasR)
          (poolExtractRunToOpen6 (decide (2 ≤ L4)) sL.prevPrev.hasR
            (ctxL.subColState (L4 - 1)).hasR sL.prev.hasL sL.merged (T_L.poolAt (ctrlL (L4 - 1)))) = true))
    (hMid : let rt := cycShift (numIntervals_pos C) r0 t
      let aqL := decide (dist wA (ivQ C rt L4) = 1)
      let aw := decide (dist wA wB = 1)
      ∀ has_sL sa : Bool, (L4 = 0 → has_sL = false) → (sa = true → has_sL = true) → P_open has_sL ≠ [] →
        let eHi := 4 - (if aqL then 1 else 0) - (if sa then 1 else 0) - (if aw then 1 else 0)
        let extWa := if lowA then min (2 - (if sa then 1 else 0)) eHi else eHi
        poolLeBool DPMidNt.leBool P_mid
          (poolBridgeMidNtStepA (decide (L4 = 0)) has_sL aqL sa extWa (P_open has_sL)) = true)
    (hRight0 : R4 = 0 →
      let rt := cycShift (numIntervals_pos C) r0 t
      let aw := decide (dist wA wB = 1)
      let aqR := decide (dist wB (ivQ C rt (L4 + 2)) = 1)
      let eHi := 4 - (if aw then 1 else 0) - (if aqR then 1 else 0)
      let extWb := if lowB then min 2 eHi else eHi
      em_out = 0 ∧ (P_mid ≠ [] → poolLeBool DP13.leBool P_out (poolBridgeMidNtToR0 aw aqR extWb P_mid) = true))
    (hRight1 : 1 ≤ R4 →
      let rt := cycShift (numIntervals_pos C) r0 t
      let aw := decide (dist wA wB = 1)
      let aqR := decide (dist wB (ivQ C rt (L4 + 2)) = 1)
      ∃ (ctxR : SubStripCtx C rt (L4 + 1) R4) (T_R : FixPoolTable) (ctrlR : ℕ → ℕ),
        ctxR.subConc 0 (R4 + 1) < 600 * ddeg ∧ MntiRightCtx C rt L4 R4 wB ctxR ∧
        T_R.closedOK = true ∧
        (P_mid ≠ [] →
          let ra := decide (∃ u, subLeftSlot ctxR false false 0 = some u ∧ dist wB u = 1)
          let eHi := 4 - (if aw then 1 else 0) - (if aqR then 1 else 0) - (if ra then 1 else 0)
          let extWb := if lowB then min (2 - (if ra then 1 else 0)) eHi else eHi
          poolLeBool DP10.leBool (T_R.poolAt (ctrlR 0))
            (poolBridgeMidNtToRun (ctxR.subColState 0).hasL aw aqR ra extWb (ctxR.subColState 0).qExt P_mid) = true) ∧
        (∀ k < R4 - 1,
          (ctrlR k, ctrlR (k + 1),
            (ctxR.subRawBranch k).params (ctxR.subRawState k) (ctxR.subColState (k + 1))) ∈ T_R.edges) ∧
        (em_out ≠ 1 → leave_s = false ∨ subRightSlot ctxR false false (R4 - 1) = none) ∧
        (em_out = 1 → t + 1 < rule.nodes.length → leave_s = true →
          ∀ sm, subRightSlot ctxR false false (R4 - 1) = some sm →
            let r1 := cycShift (numIntervals_pos C) r0 (t + 1)
            v10ColState C r1 1 = .st2 ∧ sm = v10LeftPoint C r1 1 ∧ dist (ivQ C r1 2) sm ≠ 1) ∧
        (let sR := ctxR.subRawState (R4 - 1)
         poolLeBool DP13.leBool P_out
          (poolExtractRunToFrontier (decide (2 ≤ R4)) sR.prevPrev.hasR sR.prev.hasR sR.prev.hasL
            sR.merged false leave_s 0 (T_R.poolAt (ctrlR (R4 - 1)))) = true)) :
    ∃ G : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std G) ∧
      SoundJuncPool (.std G) (.std P_out) ∧
      WinInv3 C nodeGeom r0 rule em_out (t + 1) (.std G) := by
  classical
  let rt := cycShift (numIntervals_pos C) r0 t
  have hlen_rt : intLen C (cycShift (numIntervals_pos C) r0 t) = intLen C rt := rfl
  have hnot : ∀ Fmi, (JuncFrontier.m1 Fm : JuncFrontier M) ≠ .m1In Fmi := fun _ h => nomatch h
  have hfinish : ∀ {L0 : Bool} (hL0 : L0 = decide (L4 = 0)) {Fopen : Open6Frontier M L0},
      (L4 = 0 → Fopen.sM.isSome = false) →
      MntiOpenInv C rt L4 wA wB (cleanWx C nodeGeom r0 rule t) Fopen →
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) Fopen.proc →
      SoundPool6 Fopen (P_open Fopen.sM.isSome) →
      (∀ (hR1 : 1 ≤ R4) (ctxR : SubStripCtx C rt (L4 + 1) R4), ctxR.subConc 0 (R4 + 1) < 600 * ddeg →
        ∀ k, k + 1 < R4 → MergedAt C rt (L4 + 1 + k + 1) →
          ∀ x ∈ Fopen.proc, dist x (mergedApex C rt (L4 + 1 + k + 1)) ≠ 1) →
      ∃ G : Frontier M,
        JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std G) ∧
        SoundJuncPool (.std G) (.std P_out) ∧
        WinInv3 C nodeGeom r0 rule em_out (t + 1) (.std G) := by
    intro L0 hL0 Fopen hL0_sM hI hownO hPO hOpen_tR
    have hPne : P_open Fopen.sM.isSome ≠ [] := fun h => by rcases hPO with ⟨d0, hd0, _⟩; rw [h] at hd0; cases hd0
    have hsa_imp : decide (∃ s, Fopen.sM = some s ∧ dist wA s = 1) = true → Fopen.sM.isSome = true := fun h => by
      obtain ⟨s, hs, _⟩ := of_decide_eq_true h; rw [hs]; rfl
    have hmid' := hMid Fopen.sM.isSome (decide (∃ s, Fopen.sM = some s ∧ dist wA s = 1)) hL0_sM hsa_imp hPne
    by_cases hR0 : R4 = 0
    · obtain ⟨hem0, hdomR0⟩ := hRight0 hR0
      obtain ⟨hPmid_ne, G, hGcov, hGP, hGinv2⟩ := mnti_v10_open_to_R0 hg hcf ht hnm1 (by omega) d
        hI hownO hPO lowA lowB hlowA hlowB P_mid (by simpa only [hL0] using hmid')
      exact ⟨G, hGcov, SoundPool13.of_poolLeBool (hdomR0 hPmid_ne) hGP,
        hem0 ▸ winInv3_of_winInv2_em_ne1 (by decide) hGinv2⟩
    · have hR1 : 1 ≤ R4 := by omega
      obtain ⟨ctxR, T_R, ctrlR, hsmallR, hRctx, hTR, hinitR, hstepR, hem1, hsh, hexit⟩ := hRight1 hR1
      obtain ⟨anchor, nextBase, GR, hEsepR, hWxR, hRGR, hWGR, hownGR, hPGR⟩ :=
        mnti_v10_open_to_right_run hg hcf ht hnm1 hhasT hR1 hD_eq d ctxR hsmallR hRctx
          hI hownO hPO (hOpen_tR hR1 ctxR hsmallR) lowA lowB hlowA hlowB P_mid
          (by simpa only [hL0] using hmid') T_R hTR ctrlR hinitR hstepR
      obtain ⟨G, hGcov, hGP, hGinv⟩ :=
        subRunWin_extract_std_winInv3 hg hcf ht hnm1 ctxR hsmallR hR1 false (by omega)
          (hdeg_clean (L4 + 1 + R4 + 1) (by omega) (by omega))
          (htri (L4 + 1 + R4 + 1) (by omega) (by omega))
          hEsepR hWxR hRGR hWGR hownGR hPGR leave_s hem2 hem1 hsh
      exact ⟨G, hGcov, SoundPool13.of_poolLeBool (by simpa only [subEffRawState_false] using hexit) hGP, hGinv⟩
  by_cases hL0 : L4 = 0
  · subst hL0
    obtain ⟨Fopen, hFp, hFs, hI, hownO, hPO⟩ := mnti_L0_m1_open hg hcf ht hnm1 d hcov hinv.h2 hP
    have hPO' : SoundPool6 Fopen (P_open Fopen.sM.isSome) := by
      rw [hFs, Option.isSome_none]; exact SoundPool6.of_poolLeBool (hLeft0 rfl) hPO
    exact hfinish rfl (fun _ => by rw [hFs]; rfl) hI hownO hPO' (fun hR1 ctxR _ k hk hm x hx => by
      rw [hFp] at hx
      exact ((winInv_deep_dist_gt_one hg hcf ht hnm1 hcov hinv.h2.hinv hnot hm.1
        (sub_tApex_rightDeep hg ht hnm1 hhasT ctxR hk hm)).2 x hx).2.1)
  · have hL1 : 1 ≤ L4 := by omega
    obtain ⟨ctxL, T_L, ctrlL, hsmallL, hLctx, hqb, hTL, hinitL, hstepL, hopen⟩ := hLeft1 hL1
    obtain ⟨anchorL, baseL, FL, Fopen, hRFL, hAnc, hFp, hFsM, hI, hownO, hPO⟩ :=
      mnti_v10_m1_left_open_ge1 hg hcf ht hnm1 hhasT hL1 d ctxL hsmallL hLctx
        (hdeg_clean 1 le_rfl (by omega)) (htri 0 (by omega) (by omega))
        hcov hP hinv selected hqb T_L hTL ctrlL hinitL hstepL
    have hsM_is : Fopen.sM.isSome = (ctxL.subColState (L4 - 1)).hasR := by
      rw [hFsM, sub_rightSlot_isSome ctxL false false (by omega : L4 - 1 < L4), subEffCol_false]
    have hPO' : SoundPool6 Fopen (P_open Fopen.sM.isSome) := by
      rw [hsM_is]; exact SoundPool6.of_poolLeBool hopen hPO
    exact hfinish (by simp [hL0]) (fun h => absurd h hL0) hI hownO hPO' (fun hR1 ctxR hsmallR k hk hm x hx => by
      rw [hFp] at hx
      exact mnti_left_tR_sep hg ht hnm1 hhasT hL1 hR1 ctxL ctxR hsmallR hRFL hAnc k hk hm x hx)

/-- **Exact V10 `mnti` Standard-Entry Execution into `M1In` (`WinInv3`, `em_out = 2`,
fixed `(lowA, lowB)`, ALL `L4 ≥ 0, 1 ≤ R4`).** -/
theorem mnti_v10_std_m1In_mode_winInv3 {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
    {rule : RuleSpec} (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    (ht1 : t + 1 < rule.nodes.length) (hm1_next : (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true)
    {L4 R4 : ℕ} (hR4 : 1 ≤ R4) (hD_eq : intLen C (cycShift (numIntervals_pos C) r0 t) = L4 + R4 + 3)
    {wA wB : Plane} (d : OuterMntiM1Geom.MntiCornerData C (cycShift (numIntervals_pos C) r0 t) L4 wA wB)
    (hdeg_clean : ∀ j, 1 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4)
    (htri : ∀ j < intLen C (cycShift (numIntervals_pos C) r0 t), j ≠ L4 + 1 →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    {Fs : Frontier M} {P : List DP13} {tL_in : Bool} {em_in : ℕ}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in (.std Fs))
    (hP : SoundPool13 Fs P) (hinv : WinInv3 C nodeGeom r0 rule em_in t (.std Fs))
    (lowA lowB : Bool)
    (hlowA : lowA = true → (OuterMntiM1Geom.mntiOutA C (cycShift (numIntervals_pos C) r0 t) L4 wA wB).card ≤ 2)
    (hlowB : lowB = true → (OuterMntiM1Geom.mntiOutB C (cycShift (numIntervals_pos C) r0 t) L4 wA wB).card ≤ 2)
    (P_open : Bool → List DP6) (P_mid : List DPMidNt) (P_out : List DP13)
    (hLeft0 : L4 = 0 →
      poolLeBool DP6.leBool (P_open false)
        (poolFrontierToOpen6L0 tL_in (poolPrepNonM1 tL_in true (t == 0) em_in P)) = true)
    (hLeft1 : 1 ≤ L4 →
      let rt := cycShift (numIntervals_pos C) r0 t
      ∃ (ctxL : SubStripCtx C rt 0 L4) (T_L : FixPoolTable) (ctrlL : ℕ → ℕ),
        ctxL.subConc 0 (L4 + 1) < 600 * ddeg ∧ MntiLeftCtx C rt L4 wA ctxL ∧
        (em_in = 1 → t ≠ 0 → ctxL.subColState 0 = .st2) ∧
        T_L.closedOK = true ∧
        poolLeBool DP10.leBool (T_L.poolAt (ctrlL 0))
          (poolInitRunFromFrontier tL_in tL_in (ctxL.subColState 0).hasL (ctxL.subColState 0).qExt
            (poolPrepNonM1 tL_in true (t == 0) em_in P)) = true ∧
        (∀ k < L4 - 1,
          (ctrlL k, ctrlL (k + 1),
            (ctxL.subRawBranch k).params (ctxL.subRawState k) (ctxL.subColState (k + 1))) ∈ T_L.edges) ∧
        (let sL := ctxL.subRawState (L4 - 1)
         poolLeBool DP6.leBool (P_open (ctxL.subColState (L4 - 1)).hasR)
          (poolExtractRunToOpen6 (decide (2 ≤ L4)) sL.prevPrev.hasR
            (ctxL.subColState (L4 - 1)).hasR sL.prev.hasL sL.merged (T_L.poolAt (ctrlL (L4 - 1)))) = true))
    (hMid : let rt := cycShift (numIntervals_pos C) r0 t
      let aqL := decide (dist wA (ivQ C rt L4) = 1)
      let aw := decide (dist wA wB = 1)
      ∀ has_sL sa : Bool, (L4 = 0 → has_sL = false) → (sa = true → has_sL = true) → P_open has_sL ≠ [] →
        let eHi := 4 - (if aqL then 1 else 0) - (if sa then 1 else 0) - (if aw then 1 else 0)
        let extWa := if lowA then min (2 - (if sa then 1 else 0)) eHi else eHi
        poolLeBool DPMidNt.leBool P_mid
          (poolBridgeMidNtStepA (decide (L4 = 0)) has_sL aqL sa extWa (P_open has_sL)) = true)
    (hRight1 :
      let rt := cycShift (numIntervals_pos C) r0 t
      let aw := decide (dist wA wB = 1)
      let aqR := decide (dist wB (ivQ C rt (L4 + 2)) = 1)
      ∃ (ctxR : SubStripCtx C rt (L4 + 1) R4) (T_R : FixPoolTable) (ctrlR : ℕ → ℕ),
        ctxR.subConc 0 (R4 + 1) < 600 * ddeg ∧ MntiRightCtx C rt L4 R4 wB ctxR ∧
        ((unitNbs M.X (ivQ C rt (L4 + 1 + R4 + 1)) \
          {ivP C rt (L4 + 1 + R4 + 1), ivP C rt (L4 + 1 + R4 + 2), ivQ C rt (L4 + 1 + R4)}).card ≤ 2 ∧
         (∀ sm, subRightSlot ctxR false false (R4 - 1) = some sm →
          dist (ivQ C rt (L4 + 1 + R4 + 1)) sm = 1 ∨ R4 = 1 ∨
          ¬ MergedAt C rt (L4 + 1 + R4 - 1) ∨ dist (mergedApex C rt (L4 + 1 + R4 - 1)) sm ≠ 1)) ∧
        T_R.closedOK = true ∧
        (P_mid ≠ [] →
          let ra := decide (∃ u, subLeftSlot ctxR false false 0 = some u ∧ dist wB u = 1)
          let eHi := 4 - (if aw then 1 else 0) - (if aqR then 1 else 0) - (if ra then 1 else 0)
          let extWb := if lowB then min (2 - (if ra then 1 else 0)) eHi else eHi
          poolLeBool DP10.leBool (T_R.poolAt (ctrlR 0))
            (poolBridgeMidNtToRun (ctxR.subColState 0).hasL aw aqR ra extWb (ctxR.subColState 0).qExt P_mid) = true) ∧
        (∀ k < R4 - 1,
          (ctrlR k, ctrlR (k + 1),
            (ctxR.subRawBranch k).params (ctxR.subRawState k) (ctxR.subColState (k + 1))) ∈ T_R.edges) ∧
        (let sR := ctxR.subRawState (R4 - 1)
         poolLeBool DP13.leBool P_out
          (poolExtractRunToM1In (decide (2 ≤ R4)) sR.prevPrev.hasR sR.prev.hasR sR.prev.hasL
            sR.merged false (T_R.poolAt (ctrlR (R4 - 1)))) = true)) :
    ∃ Fmi' : M1InFrontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In Fmi') ∧
      SoundJuncPool (.m1In Fmi') (.std P_out) ∧
      WinInv3 C nodeGeom r0 rule 2 (t + 1) (.m1In Fmi') := by
  classical
  let rt := cycShift (numIntervals_pos C) r0 t
  have hlen_rt : intLen C (cycShift (numIntervals_pos C) r0 t) = intLen C rt := rfl
  have hb := OuterMidCorner.blockOf_lt_length nodeGeom ht
  obtain ⟨ctxR, T_R, ctrlR, hsmallR, hRctx, hqB_ext, hTR, hinitR, hstepR, hexit⟩ := hRight1
  have hfinish : ∀ {L0 : Bool} (hL0 : L0 = decide (L4 = 0)) {Fopen : Open6Frontier M L0},
      (L4 = 0 → Fopen.sM.isSome = false) →
      MntiOpenInv C rt L4 wA wB (cleanWx C nodeGeom r0 rule t) Fopen →
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) Fopen.proc →
      SoundPool6 Fopen (P_open Fopen.sM.isSome) →
      (∀ k, k + 1 < R4 → MergedAt C rt (L4 + 1 + k + 1) →
        ∀ x ∈ Fopen.proc, dist x (mergedApex C rt (L4 + 1 + k + 1)) ≠ 1) →
      ∃ Fmi' : M1InFrontier M,
        JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In Fmi') ∧
        SoundJuncPool (.m1In Fmi') (.std P_out) ∧
        WinInv3 C nodeGeom r0 rule 2 (t + 1) (.m1In Fmi') := by
    intro L0 hL0 Fopen hL0_sM hI hownO hPO hOpen_tR
    have hPne : P_open Fopen.sM.isSome ≠ [] := fun h => by rcases hPO with ⟨d0, hd0, _⟩; rw [h] at hd0; cases hd0
    have hsa_imp : decide (∃ s, Fopen.sM = some s ∧ dist wA s = 1) = true → Fopen.sM.isSome = true := fun h => by
      obtain ⟨s, hs, _⟩ := of_decide_eq_true h; rw [hs]; rfl
    have hmid' := hMid Fopen.sM.isSome (decide (∃ s, Fopen.sM = some s ∧ dist wA s = 1)) hL0_sM hsa_imp hPne
    obtain ⟨anchor, nextBase, GR, hEsepR, hWxR, hRGR, hWGR, hownGR, hPGR⟩ :=
      mnti_v10_open_to_right_run hg hcf ht hnm1 hhasT hR4 hD_eq d ctxR hsmallR hRctx
        hI hownO hPO hOpen_tR lowA lowB hlowA hlowB P_mid
        (by simpa only [hL0] using hmid') T_R hTR ctrlR hinitR hstepR
    obtain ⟨Fmi', hFcov, hFP, hFinv⟩ :=
      subRunWin_extract_m1In_winInv3 hg ht hnm1 ht1 hm1_next ctxR hsmallR hR4 false (by omega)
        (hdeg_clean (L4 + 1 + R4 + 1) (by omega) (by omega))
        (htri (L4 + 1 + R4 + 1) (by omega) (by omega))
        hEsepR hWxR hRGR hWGR hownGR hPGR
        (fun _ h => by cases h) false (fun h => by cases h) (fun _ => hqB_ext)
    exact ⟨Fmi', hFcov, SoundPoolM1In.of_poolLeBool (by simpa only [subEffRawState_false] using hexit) hFP, hFinv⟩
  by_cases hL0 : L4 = 0
  · subst hL0
    have ht0 : (nodeGeom (rule.nodes[t]'ht)).t0 = true := by
      by_contra hne
      exact (hg.hmatch t ht).2.2.2.2.2.2.1 (Bool.eq_false_iff.mpr hne) hnm1 (by simpa only [intVert_zero] using d.htriA)
    obtain ⟨F0, -, -, -, -, -, -, hqF, -, hPF, hpre⟩ :=
      winInv3_prep_nonM1_std hg hcf ht hnm1 ht0.symm rfl hcov hP hinv
    obtain ⟨Fopen, hFp, hFs, hI, hownO, hPO⟩ := mnti_L0_std_open hg hcf ht hnm1 d hpre hPF
    have hPO' : SoundPool6 Fopen (P_open Fopen.sM.isSome) := by
      rw [hFs, Option.isSome_none]; exact SoundPool6.of_poolLeBool (by simpa only [hqF] using hLeft0 rfl) hPO
    exact hfinish rfl (fun _ => by rw [hFs]; rfl) hI hownO hPO' (fun k hk hm x hx => by
      rw [hFp] at hx
      exact ((hpre.hdeep hb hm.1 (sub_tApex_rightDeep hg ht hnm1 hhasT ctxR hk hm)).2 x hx).2.1)
  · have hL1 : 1 ≤ L4 := by omega
    obtain ⟨ctxL, T_L, ctrlL, hsmallL, hLctx, hsh_in, hTL, hinitL, hstepL, hopen⟩ := hLeft1 hL1
    obtain ⟨anchorL, baseL, FL, Fopen, hRFL, hAnc, hFp, hFsM, hI, hownO, hPO⟩ :=
      mnti_v10_std_left_open_ge1 hg hcf ht hnm1 hhasT hL1 d ctxL hsmallL hLctx
        (hdeg_clean 1 le_rfl (by omega)) (htri 0 (by omega) (by omega))
        hcov hP hinv hsh_in T_L hTL ctrlL hinitL hstepL
    have hsM_is : Fopen.sM.isSome = (ctxL.subColState (L4 - 1)).hasR := by
      rw [hFsM, sub_rightSlot_isSome ctxL false false (by omega : L4 - 1 < L4), subEffCol_false]
    have hPO' : SoundPool6 Fopen (P_open Fopen.sM.isSome) := by
      rw [hsM_is]; exact SoundPool6.of_poolLeBool hopen hPO
    exact hfinish (by simp [hL0]) (fun h => absurd h hL0) hI hownO hPO' (fun k hk hm x hx => by
      rw [hFp] at hx
      exact mnti_left_tR_sep hg ht hnm1 hhasT hL1 hR4 ctxL ctxR hsmallR hRFL hAnc k hk hm x hx)

/-- **Exact V10 `mnti` M1-Entry Execution into `M1In` (`WinInv3`, `em_out = 2`,
fixed `(lowA, lowB)`, ALL `L4 ≥ 0, 1 ≤ R4`).** -/
theorem mnti_v10_m1_m1In_mode_winInv3 {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
    {rule : RuleSpec} (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    (ht1 : t + 1 < rule.nodes.length) (hm1_next : (nodeGeom (rule.nodes[t + 1]'ht1)).isM1 = true)
    {L4 R4 : ℕ} (hR4 : 1 ≤ R4) (hD_eq : intLen C (cycShift (numIntervals_pos C) r0 t) = L4 + R4 + 3)
    {wA wB : Plane} (d : OuterMntiM1Geom.MntiCornerData C (cycShift (numIntervals_pos C) r0 t) L4 wA wB)
    (hdeg_clean : ∀ j, 1 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4)
    (htri : ∀ j < intLen C (cycShift (numIntervals_pos C) r0 t), j ≠ L4 + 1 →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    {Fm : M1OutFrontier M} {P : List DP14} {em_in : ℕ}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) false (.m1 Fm))
    (hP : SoundPoolM1Out Fm P) (hinv : WinInv3 C nodeGeom r0 rule em_in t (.m1 Fm))
    (selected : Bool)
    (lowA lowB : Bool)
    (hlowA : lowA = true → (OuterMntiM1Geom.mntiOutA C (cycShift (numIntervals_pos C) r0 t) L4 wA wB).card ≤ 2)
    (hlowB : lowB = true → (OuterMntiM1Geom.mntiOutB C (cycShift (numIntervals_pos C) r0 t) L4 wA wB).card ≤ 2)
    (P_open : Bool → List DP6) (P_mid : List DPMidNt) (P_out : List DP13)
    (hLeft0 : L4 = 0 → poolLeBool DP6.leBool (P_open false) (poolM1OutToOpen6L0 P) = true)
    (hLeft1 : 1 ≤ L4 →
      let rt := cycShift (numIntervals_pos C) r0 t
      ∃ (ctxL : SubStripCtx C rt 0 L4) (T_L : FixPoolTable) (ctrlL : ℕ → ℕ),
        ctxL.subConc 0 (L4 + 1) < 600 * ddeg ∧ MntiLeftCtx C rt L4 wA ctxL ∧
        (selected = true →
          (unitNbs M.X (ivQ C rt 0) \ {ivP C rt 0, ivP C rt 1, ivQ C rt 1}).card ≤
            if ctxL.subColState 0 = .st2 then 1 else 2) ∧
        T_L.closedOK = true ∧
        poolLeBool DP10.leBool (T_L.poolAt (ctrlL 0))
          (poolInitRunFromM1 selected (ctxL.subColState 0).hasL (decide (ctxL.subColState 0 = .st2))
            (ctxL.subColState 0).qExt (if ctxL.subColState 0 = .st2 then 1 else 2) P) = true ∧
        (∀ k < L4 - 1,
          (ctrlL k, ctrlL (k + 1),
            (ctxL.subRawBranch k).params (ctxL.subRawState k) (ctxL.subColState (k + 1))) ∈ T_L.edges) ∧
        (let sL := ctxL.subRawState (L4 - 1)
         poolLeBool DP6.leBool (P_open (ctxL.subColState (L4 - 1)).hasR)
          (poolExtractRunToOpen6 (decide (2 ≤ L4)) sL.prevPrev.hasR
            (ctxL.subColState (L4 - 1)).hasR sL.prev.hasL sL.merged (T_L.poolAt (ctrlL (L4 - 1)))) = true))
    (hMid : let rt := cycShift (numIntervals_pos C) r0 t
      let aqL := decide (dist wA (ivQ C rt L4) = 1)
      let aw := decide (dist wA wB = 1)
      ∀ has_sL sa : Bool, (L4 = 0 → has_sL = false) → (sa = true → has_sL = true) → P_open has_sL ≠ [] →
        let eHi := 4 - (if aqL then 1 else 0) - (if sa then 1 else 0) - (if aw then 1 else 0)
        let extWa := if lowA then min (2 - (if sa then 1 else 0)) eHi else eHi
        poolLeBool DPMidNt.leBool P_mid
          (poolBridgeMidNtStepA (decide (L4 = 0)) has_sL aqL sa extWa (P_open has_sL)) = true)
    (hRight1 :
      let rt := cycShift (numIntervals_pos C) r0 t
      let aw := decide (dist wA wB = 1)
      let aqR := decide (dist wB (ivQ C rt (L4 + 2)) = 1)
      ∃ (ctxR : SubStripCtx C rt (L4 + 1) R4) (T_R : FixPoolTable) (ctrlR : ℕ → ℕ),
        ctxR.subConc 0 (R4 + 1) < 600 * ddeg ∧ MntiRightCtx C rt L4 R4 wB ctxR ∧
        ((unitNbs M.X (ivQ C rt (L4 + 1 + R4 + 1)) \
          {ivP C rt (L4 + 1 + R4 + 1), ivP C rt (L4 + 1 + R4 + 2), ivQ C rt (L4 + 1 + R4)}).card ≤ 2 ∧
         (∀ sm, subRightSlot ctxR false false (R4 - 1) = some sm →
          dist (ivQ C rt (L4 + 1 + R4 + 1)) sm = 1 ∨ R4 = 1 ∨
          ¬ MergedAt C rt (L4 + 1 + R4 - 1) ∨ dist (mergedApex C rt (L4 + 1 + R4 - 1)) sm ≠ 1)) ∧
        T_R.closedOK = true ∧
        (P_mid ≠ [] →
          let ra := decide (∃ u, subLeftSlot ctxR false false 0 = some u ∧ dist wB u = 1)
          let eHi := 4 - (if aw then 1 else 0) - (if aqR then 1 else 0) - (if ra then 1 else 0)
          let extWb := if lowB then min (2 - (if ra then 1 else 0)) eHi else eHi
          poolLeBool DP10.leBool (T_R.poolAt (ctrlR 0))
            (poolBridgeMidNtToRun (ctxR.subColState 0).hasL aw aqR ra extWb (ctxR.subColState 0).qExt P_mid) = true) ∧
        (∀ k < R4 - 1,
          (ctrlR k, ctrlR (k + 1),
            (ctxR.subRawBranch k).params (ctxR.subRawState k) (ctxR.subColState (k + 1))) ∈ T_R.edges) ∧
        (let sR := ctxR.subRawState (R4 - 1)
         poolLeBool DP13.leBool P_out
          (poolExtractRunToM1In (decide (2 ≤ R4)) sR.prevPrev.hasR sR.prev.hasR sR.prev.hasL
            sR.merged false (T_R.poolAt (ctrlR (R4 - 1)))) = true)) :
    ∃ Fmi' : M1InFrontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In Fmi') ∧
      SoundJuncPool (.m1In Fmi') (.std P_out) ∧
      WinInv3 C nodeGeom r0 rule 2 (t + 1) (.m1In Fmi') := by
  classical
  let rt := cycShift (numIntervals_pos C) r0 t
  have hlen_rt : intLen C (cycShift (numIntervals_pos C) r0 t) = intLen C rt := rfl
  have hnot : ∀ Fmi, (JuncFrontier.m1 Fm : JuncFrontier M) ≠ .m1In Fmi := fun _ h => nomatch h
  obtain ⟨ctxR, T_R, ctrlR, hsmallR, hRctx, hqB_ext, hTR, hinitR, hstepR, hexit⟩ := hRight1
  have hfinish : ∀ {L0 : Bool} (hL0 : L0 = decide (L4 = 0)) {Fopen : Open6Frontier M L0},
      (L4 = 0 → Fopen.sM.isSome = false) →
      MntiOpenInv C rt L4 wA wB (cleanWx C nodeGeom r0 rule t) Fopen →
      OwnedBefore C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
        (ruleBlocks nodeGeom rule.la rule.ra rule.nodes) (blockOf rule.la (t + 1)) Fopen.proc →
      SoundPool6 Fopen (P_open Fopen.sM.isSome) →
      (∀ k, k + 1 < R4 → MergedAt C rt (L4 + 1 + k + 1) →
        ∀ x ∈ Fopen.proc, dist x (mergedApex C rt (L4 + 1 + k + 1)) ≠ 1) →
      ∃ Fmi' : M1InFrontier M,
        JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.m1In Fmi') ∧
        SoundJuncPool (.m1In Fmi') (.std P_out) ∧
        WinInv3 C nodeGeom r0 rule 2 (t + 1) (.m1In Fmi') := by
    intro L0 hL0 Fopen hL0_sM hI hownO hPO hOpen_tR
    have hPne : P_open Fopen.sM.isSome ≠ [] := fun h => by rcases hPO with ⟨d0, hd0, _⟩; rw [h] at hd0; cases hd0
    have hsa_imp : decide (∃ s, Fopen.sM = some s ∧ dist wA s = 1) = true → Fopen.sM.isSome = true := fun h => by
      obtain ⟨s, hs, _⟩ := of_decide_eq_true h; rw [hs]; rfl
    have hmid' := hMid Fopen.sM.isSome (decide (∃ s, Fopen.sM = some s ∧ dist wA s = 1)) hL0_sM hsa_imp hPne
    obtain ⟨anchor, nextBase, GR, hEsepR, hWxR, hRGR, hWGR, hownGR, hPGR⟩ :=
      mnti_v10_open_to_right_run hg hcf ht hnm1 hhasT hR4 hD_eq d ctxR hsmallR hRctx
        hI hownO hPO hOpen_tR lowA lowB hlowA hlowB P_mid
        (by simpa only [hL0] using hmid') T_R hTR ctrlR hinitR hstepR
    obtain ⟨Fmi', hFcov, hFP, hFinv⟩ :=
      subRunWin_extract_m1In_winInv3 hg ht hnm1 ht1 hm1_next ctxR hsmallR hR4 false (by omega)
        (hdeg_clean (L4 + 1 + R4 + 1) (by omega) (by omega))
        (htri (L4 + 1 + R4 + 1) (by omega) (by omega))
        hEsepR hWxR hRGR hWGR hownGR hPGR
        (fun _ h => by cases h) false (fun h => by cases h) (fun _ => hqB_ext)
    exact ⟨Fmi', hFcov, SoundPoolM1In.of_poolLeBool (by simpa only [subEffRawState_false] using hexit) hFP, hFinv⟩
  by_cases hL0 : L4 = 0
  · subst hL0
    obtain ⟨Fopen, hFp, hFs, hI, hownO, hPO⟩ := mnti_L0_m1_open hg hcf ht hnm1 d hcov hinv.h2 hP
    have hPO' : SoundPool6 Fopen (P_open Fopen.sM.isSome) := by
      rw [hFs, Option.isSome_none]; exact SoundPool6.of_poolLeBool (hLeft0 rfl) hPO
    exact hfinish rfl (fun _ => by rw [hFs]; rfl) hI hownO hPO' (fun k hk hm x hx => by
      rw [hFp] at hx
      exact ((winInv_deep_dist_gt_one hg hcf ht hnm1 hcov hinv.h2.hinv hnot hm.1
        (sub_tApex_rightDeep hg ht hnm1 hhasT ctxR hk hm)).2 x hx).2.1)
  · have hL1 : 1 ≤ L4 := by omega
    obtain ⟨ctxL, T_L, ctrlL, hsmallL, hLctx, hqb, hTL, hinitL, hstepL, hopen⟩ := hLeft1 hL1
    obtain ⟨anchorL, baseL, FL, Fopen, hRFL, hAnc, hFp, hFsM, hI, hownO, hPO⟩ :=
      mnti_v10_m1_left_open_ge1 hg hcf ht hnm1 hhasT hL1 d ctxL hsmallL hLctx
        (hdeg_clean 1 le_rfl (by omega)) (htri 0 (by omega) (by omega))
        hcov hP hinv selected hqb T_L hTL ctrlL hinitL hstepL
    have hsM_is : Fopen.sM.isSome = (ctxL.subColState (L4 - 1)).hasR := by
      rw [hFsM, sub_rightSlot_isSome ctxL false false (by omega : L4 - 1 < L4), subEffCol_false]
    have hPO' : SoundPool6 Fopen (P_open Fopen.sM.isSome) := by
      rw [hsM_is]; exact SoundPool6.of_poolLeBool hopen hPO
    exact hfinish (by simp [hL0]) (fun h => absurd h hL0) hI hownO hPO' (fun k hk hm x hx => by
      rw [hFp] at hx
      exact mnti_left_tR_sep hg ht hnm1 hhasT hL1 hR4 ctxL ctxR hsmallR hRFL hAnc k hk hm x hx)

/-- **Auto-Mode-Dispatched V10 `mnti` Standard-Entry Execution into `WinInv3` (ALL `L4 ≥ 0, R4 ≥ 0`):**
Automatically splits on `is33 ↔ IsOnly33` into `forbid_33` (`lowA ≠ lowB`, with exact `mntiOutA`/`mntiOutB ≤ 2`)
and `only_33` (`lowA = false, lowB = false, ¬(aqL ∧ aw), ¬(aqR ∧ aw)`). -/
theorem mnti_v10_std_dispatch_winInv3 {nodeGeom : ℕ → GeomBlockSpec} {r0 : Fin (numIntervals C)}
    {rule : RuleSpec} (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    {t : ℕ} (ht : t < rule.nodes.length) (hnm1 : (nodeGeom (rule.nodes[t]'ht)).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[t]'ht)).hasT = true)
    {L4 R4 : ℕ} (hD_eq : intLen C (cycShift (numIntervals_pos C) r0 t) = L4 + R4 + 3)
    {wA wB : Plane} (d : OuterMntiM1Geom.MntiCornerData C (cycShift (numIntervals_pos C) r0 t) L4 wA wB)
    (is33 : Bool) (h33 : is33 = true ↔ OuterMntiM1Geom.IsOnly33 C (cycShift (numIntervals_pos C) r0 t) L4 wA wB)
    (hdeg_clean : ∀ j, 1 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4)
    (htri : ∀ j < intLen C (cycShift (numIntervals_pos C) r0 t), j ≠ L4 + 1 →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j))
    {Fs : Frontier M} {P : List DP13} {tL_in : Bool} {em_in : ℕ}
    (hcov : JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) tL_in (.std Fs))
    (hP : SoundPool13 Fs P) (hinv : WinInv3 C nodeGeom r0 rule em_in t (.std Fs))
    (P_open : Bool → List DP6) (P_out : List DP13)
    {em_out : ℕ} (hem2 : em_out ≠ 2) (leave_s : Bool)
    (hLeft0 : L4 = 0 →
      poolLeBool DP6.leBool (P_open false)
        (poolFrontierToOpen6L0 tL_in (poolPrepNonM1 tL_in true (t == 0) em_in P)) = true)
    (hLeft1 : 1 ≤ L4 →
      let rt := cycShift (numIntervals_pos C) r0 t
      ∃ (ctxL : SubStripCtx C rt 0 L4) (T_L : FixPoolTable) (ctrlL : ℕ → ℕ),
        ctxL.subConc 0 (L4 + 1) < 600 * ddeg ∧ MntiLeftCtx C rt L4 wA ctxL ∧
        (em_in = 1 → t ≠ 0 → ctxL.subColState 0 = .st2) ∧
        T_L.closedOK = true ∧
        poolLeBool DP10.leBool (T_L.poolAt (ctrlL 0))
          (poolInitRunFromFrontier tL_in tL_in (ctxL.subColState 0).hasL (ctxL.subColState 0).qExt
            (poolPrepNonM1 tL_in true (t == 0) em_in P)) = true ∧
        (∀ k < L4 - 1,
          (ctrlL k, ctrlL (k + 1),
            (ctxL.subRawBranch k).params (ctxL.subRawState k) (ctxL.subColState (k + 1))) ∈ T_L.edges) ∧
        (let sL := ctxL.subRawState (L4 - 1)
         poolLeBool DP6.leBool (P_open (ctxL.subColState (L4 - 1)).hasR)
          (poolExtractRunToOpen6 (decide (2 ≤ L4)) sL.prevPrev.hasR
            (ctxL.subColState (L4 - 1)).hasR sL.prev.hasL sL.merged (T_L.poolAt (ctrlL (L4 - 1)))) = true))
    (hMode :
      let rt := cycShift (numIntervals_pos C) r0 t
      let aqL := decide (dist wA (ivQ C rt L4) = 1)
      let aw := decide (dist wA wB = 1)
      let aqR := decide (dist wB (ivQ C rt (L4 + 2)) = 1)
      ∀ lowA lowB : Bool,
        (is33 = true → lowA = false ∧ lowB = false ∧ ¬ (aqL = true ∧ aw = true) ∧ ¬ (aqR = true ∧ aw = true)) →
        (is33 = false → lowA ≠ lowB) →
        ∃ P_mid : List DPMidNt,
          (∀ has_sL sa : Bool, (L4 = 0 → has_sL = false) → (sa = true → has_sL = true) → P_open has_sL ≠ [] →
            let eHi := 4 - (if aqL then 1 else 0) - (if sa then 1 else 0) - (if aw then 1 else 0)
            let extWa := if lowA then min (2 - (if sa then 1 else 0)) eHi else eHi
            poolLeBool DPMidNt.leBool P_mid
              (poolBridgeMidNtStepA (decide (L4 = 0)) has_sL aqL sa extWa (P_open has_sL)) = true) ∧
          (R4 = 0 →
            let eHi := 4 - (if aw then 1 else 0) - (if aqR then 1 else 0)
            let extWb := if lowB then min 2 eHi else eHi
            em_out = 0 ∧ (P_mid ≠ [] → poolLeBool DP13.leBool P_out (poolBridgeMidNtToR0 aw aqR extWb P_mid) = true)) ∧
          (1 ≤ R4 →
            ∃ (ctxR : SubStripCtx C rt (L4 + 1) R4) (T_R : FixPoolTable) (ctrlR : ℕ → ℕ),
              ctxR.subConc 0 (R4 + 1) < 600 * ddeg ∧ MntiRightCtx C rt L4 R4 wB ctxR ∧
              T_R.closedOK = true ∧
              (P_mid ≠ [] →
                let ra := decide (∃ u, subLeftSlot ctxR false false 0 = some u ∧ dist wB u = 1)
                let eHi := 4 - (if aw then 1 else 0) - (if aqR then 1 else 0) - (if ra then 1 else 0)
                let extWb := if lowB then min (2 - (if ra then 1 else 0)) eHi else eHi
                poolLeBool DP10.leBool (T_R.poolAt (ctrlR 0))
                  (poolBridgeMidNtToRun (ctxR.subColState 0).hasL aw aqR ra extWb (ctxR.subColState 0).qExt P_mid) = true) ∧
              (∀ k < R4 - 1,
                (ctrlR k, ctrlR (k + 1),
                  (ctxR.subRawBranch k).params (ctxR.subRawState k) (ctxR.subColState (k + 1))) ∈ T_R.edges) ∧
              (em_out ≠ 1 → leave_s = false ∨ subRightSlot ctxR false false (R4 - 1) = none) ∧
              (em_out = 1 → t + 1 < rule.nodes.length → leave_s = true →
                ∀ sm, subRightSlot ctxR false false (R4 - 1) = some sm →
                  let r1 := cycShift (numIntervals_pos C) r0 (t + 1)
                  v10ColState C r1 1 = .st2 ∧ sm = v10LeftPoint C r1 1 ∧ dist (ivQ C r1 2) sm ≠ 1) ∧
              (let sR := ctxR.subRawState (R4 - 1)
               poolLeBool DP13.leBool P_out
                (poolExtractRunToFrontier (decide (2 ≤ R4)) sR.prevPrev.hasR sR.prev.hasR sR.prev.hasL
                  sR.merged false leave_s 0 (T_R.poolAt (ctrlR (R4 - 1)))) = true))) :
    ∃ G : Frontier M,
      JuncCov C (deg3Idx C (cycShift (numIntervals_pos C) r0 (t + 1))) true (.std G) ∧
      SoundJuncPool (.std G) (.std P_out) ∧
      WinInv3 C nodeGeom r0 rule em_out (t + 1) (.std G) := by
  let rt := cycShift (numIntervals_pos C) r0 t
  cases his : is33 with
  | true =>
    have honly := h33.mp his
    have hfb := mnti_only33_flag_bounds d honly
      (aqL := decide (dist wA (ivQ C rt L4) = 1)) (aqR := decide (dist wB (ivQ C rt (L4 + 2)) = 1))
      (aw := decide (dist wA wB = 1))
      decide_eq_true_iff.symm decide_eq_true_iff.symm decide_eq_true_iff.symm
    have hnaL : ¬ (decide (dist wA (ivQ C rt L4) = 1) = true ∧ decide (dist wA wB = 1) = true) := by
      rintro ⟨h1, h2⟩; have := hfb.1; simp [h1, h2] at this
    have hnaR : ¬ (decide (dist wB (ivQ C rt (L4 + 2)) = 1) = true ∧ decide (dist wA wB = 1) = true) := by
      rintro ⟨h1, h2⟩; have := hfb.2; simp [h1, h2] at this
    obtain ⟨P_mid, hMid, hR0, hR1⟩ := hMode false false (fun _ => ⟨rfl, rfl, hnaL, hnaR⟩) (fun h => by rw [his] at h; cases h)
    exact mnti_v10_std_mode_winInv3 hg hcf ht hnm1 hhasT hD_eq d hdeg_clean htri hcov hP hinv
      false false (fun h => by cases h) (fun h => by cases h) P_open P_mid P_out hem2 leave_s
      hLeft0 hLeft1 hMid hR0 hR1
  | false =>
    have hnot33 : ¬ OuterMntiM1Geom.IsOnly33 C rt L4 wA wB := fun h => by
      have := h33.mpr h; rw [his] at this; cases this
    rcases OuterMntiM1Geom.not_isOnly33_iff.mp hnot33 with hA | hB
    · obtain ⟨P_mid, hMid, hR0, hR1⟩ := hMode true false (fun h => by rw [his] at h; cases h) (fun _ => by decide)
      exact mnti_v10_std_mode_winInv3 hg hcf ht hnm1 hhasT hD_eq d hdeg_clean htri hcov hP hinv
        true false (fun _ => hA) (fun h => by cases h) P_open P_mid P_out hem2 leave_s
        hLeft0 hLeft1 hMid hR0 hR1
    · obtain ⟨P_mid, hMid, hR0, hR1⟩ := hMode false true (fun h => by rw [his] at h; cases h) (fun _ => by decide)
      exact mnti_v10_std_mode_winInv3 hg hcf ht hnm1 hhasT hD_eq d hdeg_clean htri hcov hP hinv
        false true (fun h => by cases h) (fun _ => hB) P_open P_mid P_out hem2 leave_s
        hLeft0 hLeft1 hMid hR0 hR1

/-- **Single-Interval Exact V10 `mnti` Tail Refutation (ALL `L4 ≥ 0, R4 ≥ 0`, `forbid_33` & `only_33`):**
Plugs directly into `CertRule_Tails_Mnti` (`mntiR_open6_dom_L0`, `mntiR_open6_dom_ge1`,
`mntiR_phaseA_dom`, `mntiR_close_R0`, `mntiR_phaseB_dom`, `mntiR_step_mem`, `mntiR_close_ge1`). -/
theorem mnti_v10_refute_single {nodeGeom : ℕ → GeomBlockSpec} {nodeT0 : ℕ → Bool}
    {r0 : Fin (numIntervals C)} {rule : RuleSpec}
    (hg : RuleWindowGeom C nodeGeom r0 rule)
    (hcf : WindowChordFree C (winBaseIdx C r0 rule.la) (winOffExt C r0 rule.la rule.nodes.length)
      (ruleBlocks nodeGeom rule.la rule.ra rule.nodes))
    (hlen1 : rule.nodes.length = 1) (hnodeT0 : ∀ n, nodeT0 n = (nodeGeom n).t0)
    (hla_deg : rule.la = 1 → (unitNbs M.X (C.poly.v (C.poly.prev (deg3Idx C r0)))).card ≤ 4)
    (hra_deg : rule.ra = 1 →
      (unitNbs M.X (C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C) r0 1))))).card ≤ 4)
    (hnm1 : (nodeGeom (rule.nodes[0]'(by omega))).isM1 = false)
    (hhasT : (nodeGeom (rule.nodes[0]'(by omega))).hasT = true)
    {L4 R4 : ℕ} (hD_eq : intLen C (cycShift (numIntervals_pos C) r0 0) = L4 + R4 + 3)
    {wA wB : Plane} (d : OuterMntiM1Geom.MntiCornerData C (cycShift (numIntervals_pos C) r0 0) L4 wA wB)
    (is33 : Bool) (h33 : is33 = true ↔ OuterMntiM1Geom.IsOnly33 C (cycShift (numIntervals_pos C) r0 0) L4 wA wB)
    (hdeg_clean : ∀ j, 1 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 0) →
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 0) j)).card = 4)
    (htri : ∀ j < intLen C (cycShift (numIntervals_pos C) r0 0), j ≠ L4 + 1 →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 0) j))
    (P_open : Bool → List DP6)
    (hLeft0 : L4 = 0 →
      let init := initStartPool rule.la (nodeT0 (rule.nodes.getD 0 0))
      poolLeBool DP6.leBool (P_open false)
        (poolFrontierToOpen6L0 init.2 (poolPrepNonM1 init.2 true true 0 init.1)) = true)
    (hLeft1 : 1 ≤ L4 →
      let rt := cycShift (numIntervals_pos C) r0 0
      let init := initStartPool rule.la (nodeT0 (rule.nodes.getD 0 0))
      ∃ (ctxL : SubStripCtx C rt 0 L4) (T_L : FixPoolTable) (ctrlL : ℕ → ℕ),
        ctxL.subConc 0 (L4 + 1) < 600 * ddeg ∧ MntiLeftCtx C rt L4 wA ctxL ∧
        T_L.closedOK = true ∧
        poolLeBool DP10.leBool (T_L.poolAt (ctrlL 0))
          (poolInitRunFromFrontier init.2 init.2 (ctxL.subColState 0).hasL (ctxL.subColState 0).qExt
            (poolPrepNonM1 init.2 true true 0 init.1)) = true ∧
        (∀ k < L4 - 1,
          (ctrlL k, ctrlL (k + 1),
            (ctxL.subRawBranch k).params (ctxL.subRawState k) (ctxL.subColState (k + 1))) ∈ T_L.edges) ∧
        (let sL := ctxL.subRawState (L4 - 1)
         poolLeBool DP6.leBool (P_open (ctxL.subColState (L4 - 1)).hasR)
          (poolExtractRunToOpen6 (decide (2 ≤ L4)) sL.prevPrev.hasR
            (ctxL.subColState (L4 - 1)).hasR sL.prev.hasL sL.merged (T_L.poolAt (ctrlL (L4 - 1)))) = true))
    (hMode :
      let rt := cycShift (numIntervals_pos C) r0 0
      let aqL := decide (dist wA (ivQ C rt L4) = 1)
      let aw := decide (dist wA wB = 1)
      let aqR := decide (dist wB (ivQ C rt (L4 + 2)) = 1)
      ∀ lowA lowB : Bool,
        (is33 = true → lowA = false ∧ lowB = false ∧ ¬ (aqL = true ∧ aw = true) ∧ ¬ (aqR = true ∧ aw = true)) →
        (is33 = false → lowA ≠ lowB) →
        ∃ P_mid : List DPMidNt,
          (∀ has_sL sa : Bool, (L4 = 0 → has_sL = false) → (sa = true → has_sL = true) → P_open has_sL ≠ [] →
            let eHi := 4 - (if aqL then 1 else 0) - (if sa then 1 else 0) - (if aw then 1 else 0)
            let extWa := if lowA then min (2 - (if sa then 1 else 0)) eHi else eHi
            poolLeBool DPMidNt.leBool P_mid
              (poolBridgeMidNtStepA (decide (L4 = 0)) has_sL aqL sa extWa (P_open has_sL)) = true) ∧
          (R4 = 0 → P_mid ≠ [] →
            let eHi := 4 - (if aw then 1 else 0) - (if aqR then 1 else 0)
            let extWb := if lowB then min 2 eHi else eHi
            closeJuncPoolNonNeg (.std (poolBridgeMidNtToR0 aw aqR extWb P_mid)) true rule.ra = true) ∧
          (1 ≤ R4 →
            ∃ (ctxR : SubStripCtx C rt (L4 + 1) R4) (T_R : FixPoolTable) (ctrlR : ℕ → ℕ),
              ctxR.subConc 0 (R4 + 1) < 600 * ddeg ∧ MntiRightCtx C rt L4 R4 wB ctxR ∧
              T_R.closedOK = true ∧
              (P_mid ≠ [] →
                let ra := decide (∃ u, subLeftSlot ctxR false false 0 = some u ∧ dist wB u = 1)
                let eHi := 4 - (if aw then 1 else 0) - (if aqR then 1 else 0) - (if ra then 1 else 0)
                let extWb := if lowB then min (2 - (if ra then 1 else 0)) eHi else eHi
                poolLeBool DP10.leBool (T_R.poolAt (ctrlR 0))
                  (poolBridgeMidNtToRun (ctxR.subColState 0).hasL aw aqR ra extWb (ctxR.subColState 0).qExt P_mid) = true) ∧
              (∀ k < R4 - 1,
                (ctrlR k, ctrlR (k + 1),
                  (ctxR.subRawBranch k).params (ctxR.subRawState k) (ctxR.subColState (k + 1))) ∈ T_R.edges) ∧
              (let sR := ctxR.subRawState (R4 - 1)
               closeJuncPoolNonNeg (.std (poolExtractRunToFrontier (decide (2 ≤ R4))
                sR.prevPrev.hasR sR.prev.hasR sR.prev.hasL sR.merged false false 0
                  (T_R.poolAt (ctrlR (R4 - 1))))) true rule.ra = true))) :
    False := by
  let rt := cycShift (numIntervals_pos C) r0 0
  have hrun_mode : ∀ (lowA lowB : Bool),
      (lowA = true → (OuterMntiM1Geom.mntiOutA C rt L4 wA wB).card ≤ 2) →
      (lowB = true → (OuterMntiM1Geom.mntiOutB C rt L4 wA wB).card ≤ 2) →
      (is33 = true → lowA = false ∧ lowB = false ∧
        ¬ (decide (dist wA (ivQ C rt L4) = 1) = true ∧ decide (dist wA wB = 1) = true) ∧
        ¬ (decide (dist wB (ivQ C rt (L4 + 2)) = 1) = true ∧ decide (dist wA wB = 1) = true)) →
      (is33 = false → lowA ≠ lowB) → False := by
    intro lowA lowB hlowA hlowB h33m hn33m
    obtain ⟨P_mid, hMid, hR0, hR1⟩ := hMode lowA lowB h33m hn33m
    by_cases hR0z : R4 = 0
    · by_cases hPmid_e : P_mid = []
      · -- Even if `P_mid = []`, `mnti_v10_std_mode_winInv3` yields `SoundPool13 G []`, impossible!
        have hclose_nil : closeJuncPoolNonNeg (.std []) true rule.ra = true := by
          unfold closeJuncPoolNonNeg poolCloseRightAnchor13NonNeg
          cases rule.ra <;> simp
        exact winInv3_single_refute hg hcf hlen1 hnodeT0 hla_deg hra_deg (em_out := 0) (P_end := .std []) hclose_nil
          fun Fs hcov0 hP0 hinv0 => by
            obtain ⟨G, hGcov, hGP, hGinv⟩ :=
              mnti_v10_std_mode_winInv3 hg hcf (t := 0) (by omega) hnm1 hhasT hD_eq d hdeg_clean htri
                hcov0 hP0 hinv0 lowA lowB hlowA hlowB P_open P_mid [] (em_out := 0) (by decide) false
                hLeft0 (fun h1 => by
                  obtain ⟨ctxL, TL, cL, h1', h2', h3', h4', h5', h6'⟩ := hLeft1 h1
                  exact ⟨ctxL, TL, cL, h1', h2', fun _ h => absurd rfl h, h3', h4', h5', h6'⟩)
                hMid (fun _ => ⟨rfl, fun hne => absurd hPmid_e hne⟩) (fun h1 => by omega)
            exact ⟨.std G, hGcov, hGP, hGinv⟩
      · let aw := decide (dist wA wB = 1)
        let aqR := decide (dist wB (ivQ C rt (L4 + 2)) = 1)
        let eHi := 4 - (if aw then 1 else 0) - (if aqR then 1 else 0)
        let extWb := if lowB then min 2 eHi else eHi
        let P_out := poolBridgeMidNtToR0 aw aqR extWb P_mid
        exact winInv3_single_refute hg hcf hlen1 hnodeT0 hla_deg hra_deg (em_out := 0) (P_end := .std P_out)
          (hR0 hR0z hPmid_e) fun Fs hcov0 hP0 hinv0 => by
            obtain ⟨G, hGcov, hGP, hGinv⟩ :=
              mnti_v10_std_mode_winInv3 hg hcf (t := 0) (by omega) hnm1 hhasT hD_eq d hdeg_clean htri
                hcov0 hP0 hinv0 lowA lowB hlowA hlowB P_open P_mid P_out (em_out := 0) (by decide) false
                hLeft0 (fun h1 => by
                  obtain ⟨ctxL, TL, cL, h1', h2', h3', h4', h5', h6'⟩ := hLeft1 h1
                  exact ⟨ctxL, TL, cL, h1', h2', fun _ h => absurd rfl h, h3', h4', h5', h6'⟩)
                hMid (fun _ => ⟨rfl, fun _ => poolLeBool_dp13_refl_se2 P_out⟩) (fun h1 => by omega)
            exact ⟨.std G, hGcov, hGP, hGinv⟩
    · have hR1p : 1 ≤ R4 := by omega
      obtain ⟨ctxR, TR, cR, hsmallR, hRctx, hTR, hinitR, hstepR, hcl⟩ := hR1 hR1p
      let sR := ctxR.subRawState (R4 - 1)
      let P_out := poolExtractRunToFrontier (decide (2 ≤ R4)) sR.prevPrev.hasR sR.prev.hasR sR.prev.hasL
        sR.merged false false 0 (TR.poolAt (cR (R4 - 1)))
      exact winInv3_single_refute hg hcf hlen1 hnodeT0 hla_deg hra_deg (em_out := 0) (P_end := .std P_out) hcl
        fun Fs hcov0 hP0 hinv0 => by
          obtain ⟨G, hGcov, hGP, hGinv⟩ :=
            mnti_v10_std_mode_winInv3 hg hcf (t := 0) (by omega) hnm1 hhasT hD_eq d hdeg_clean htri
              hcov0 hP0 hinv0 lowA lowB hlowA hlowB P_open P_mid P_out (em_out := 0) (by decide) false
              hLeft0 (fun h1 => by
                obtain ⟨ctxL, TL, cL, h1', h2', h3', h4', h5', h6'⟩ := hLeft1 h1
                exact ⟨ctxL, TL, cL, h1', h2', fun _ h => absurd rfl h, h3', h4', h5', h6'⟩)
              hMid (fun h0 => absurd h0 hR0z)
              (fun _ => ⟨ctxR, TR, cR, hsmallR, hRctx, hTR, hinitR, hstepR,
                fun _ => Or.inl rfl, fun h => absurd h (by decide), poolLeBool_dp13_refl_se2 P_out⟩)
          exact ⟨.std G, hGcov, hGP, hGinv⟩
  cases his : is33 with
  | true =>
    have honly := h33.mp his
    have hfb := mnti_only33_flag_bounds d honly
      (aqL := decide (dist wA (ivQ C rt L4) = 1)) (aqR := decide (dist wB (ivQ C rt (L4 + 2)) = 1))
      (aw := decide (dist wA wB = 1))
      decide_eq_true_iff.symm decide_eq_true_iff.symm decide_eq_true_iff.symm
    have hnaL : ¬ (decide (dist wA (ivQ C rt L4) = 1) = true ∧ decide (dist wA wB = 1) = true) := by
      rintro ⟨h1, h2⟩; have := hfb.1; simp [h1, h2] at this
    have hnaR : ¬ (decide (dist wB (ivQ C rt (L4 + 2)) = 1) = true ∧ decide (dist wA wB = 1) = true) := by
      rintro ⟨h1, h2⟩; have := hfb.2; simp [h1, h2] at this
    exact hrun_mode false false (fun h => by cases h) (fun h => by cases h)
      (fun _ => ⟨rfl, rfl, hnaL, hnaR⟩) (fun h => by rw [his] at h; cases h)
  | false =>
    have hnot33 : ¬ OuterMntiM1Geom.IsOnly33 C rt L4 wA wB := fun h => by
      have := h33.mpr h; rw [his] at this; cases this
    rcases OuterMntiM1Geom.not_isOnly33_iff.mp hnot33 with hA | hB
    · exact hrun_mode true false (fun _ => hA) (fun h => by cases h) (fun h => by rw [his] at h; cases h) (fun _ => by decide)
    · exact hrun_mode false true (fun h => by cases h) (fun _ => hB) (fun h => by rw [his] at h; cases h) (fun _ => by decide)

end FamilyMnti

/-! ## Section 6: Axiom Audit (`#print axioms` on Every Public Declaration) -/

#print axioms subRunWxSep_cleanWx
#print axioms subRunWxSep_protectedWx
#print axioms subLeftSlot_of_sharedEntry
#print axioms subEntrySep_of_preBodyStd
#print axioms subEntrySep_of_m1Out
#print axioms subEntrySep_of_plainMid1
#print axioms a5_ant_v10_std_winInv3
#print axioms a5_ant_v10_std_m1In_winInv3
#print axioms a5_ant_v10_m1_winInv3
#print axioms a5_ant_v10_m1_m1In_winInv3
#print axioms a5_ant_v10_refute_single
#print axioms end_defect_v10_std_winInv3
#print axioms end_defect_v10_m1_winInv3
#print axioms end_defect_v10_refute_single
#print axioms double_defect_v10_std_winInv3
#print axioms double_defect_v10_m1_winInv3
#print axioms double_defect_v10_refute_single
#print axioms m5i_v10_std_std_winInv3
#print axioms m5i_v10_std_m1In_winInv3
#print axioms m5i_v10_m1_std_winInv3
#print axioms m5i_v10_m1_m1In_winInv3
#print axioms m5i_v10_refute_single
#print axioms mnti_v10_std_mode_winInv3
#print axioms mnti_v10_m1_mode_winInv3
#print axioms mnti_v10_std_m1In_mode_winInv3
#print axioms mnti_v10_m1_m1In_mode_winInv3
#print axioms mnti_v10_std_dispatch_winInv3
#print axioms mnti_v10_refute_single

end Erdos1066.Lower19_72.OuterV10SubExec2
