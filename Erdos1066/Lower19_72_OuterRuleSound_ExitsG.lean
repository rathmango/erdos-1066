module

public import Erdos1066.Lower19_72_OuterRuleSound_Exits
import all Erdos1066.Lower19_72_OuterV10ExecWin
import all Erdos1066.Lower19_72_OuterV10SubExec

@[expose] public section

set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
set_option autoImplicit false

/-!
# `G`-variants of the V2 clean-strip executors

Identical to `clean_v10_exec_ctrl_std_v2` / `clean_v10_exec_ctrl_m1In_v2`, except that the
`intLen = 3` exit hypothesis may be discharged through any DP10 pool `G0` dominating the
initial run pool (used for the `ch2B` `D = 3` node, whose certificate stores the table pool).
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

end Erdos1066.Lower19_72.OuterRuleSound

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

/-- V2 trajectory-indexed clean-strip execution (`.std` exit, `em_out ∈ {0, 1}`). -/
theorem clean_v10_exec_ctrl_std_v2G {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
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
      (intLen C r = 3 → ∃ G0 : List DP10,
        poolLeBool DP10.leBool G0 (poolInitRunFromFrontier tL_in tL_in c1L.hasL c1L.qExt P13') = true ∧
        poolLeBool DP13.leBool P_out
          (poolExtractRunToFrontier false false c1L.hasR c1L.hasL false c1L.is3 leave_s 0 G0) = true) ∧
      (4 ≤ intLen C r →
        poolLeBool DP10.leBool (T.poolAt (ctrl 0))
          (poolInitRunFromFrontier tL_in tL_in c1.hasL c1.qExt P13') = true))
    (hinit_m1 : ∀ Fm P14, Jf = .m1 Fm → Jp = .m1 P14 →
      let r := cycShift (numIntervals_pos C) r0 t
      let c1 := effectiveFirst (v10ColState C r 1)
      let c1L := effectiveLast c1
      let qb := if v10ColState C r 1 = .st2 then 1 else 2
      (intLen C r = 3 → ∃ G0 : List DP10,
        poolLeBool DP10.leBool G0 (poolInitRunFromM1 selected c1L.hasL (decide (v10ColState C r 1 = .st2)) c1L.qExt qb P14) = true ∧
        poolLeBool DP13.leBool P_out
          (poolExtractRunToFrontier false false c1L.hasR c1L.hasL false c1L.is3 leave_s 0 G0) = true) ∧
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
        obtain ⟨G0, hG0a, hG0b⟩ := (hinit_std Fs P13 rfl rfl).1 hlen3
        obtain ⟨d0, hd0, hs0⟩ := hP1
        rw [hq_tL] at hd0
        obtain ⟨w0, hw0, hdw0⟩ := List.any_eq_true.mp (List.all_eq_true.mp hG0a d0 hd0)
        have hs0' := PrefixPrepay.SoundDP10Pre.mono_leBool hdw0 hs0
        obtain ⟨F', hcov', hP', hinv'⟩ := runWin_extract_std_v2 hg hcf ht hnm1 hhasT hS hE1 hL1
          (by change RunWinInv C r (intLen C r) 1 _ ∅ F0.proc F1; rw [hlen3]; exact hW1)
          hU0 hO1 (by change 1 + 2 = intLen C r; omega) sM (fun sm hsm => by dsimp only [sM] at hsm; split at hsm <;> [cases hsm; exact hsm]) hpend1 ⟨w0, hw0, hs0'⟩
          false false c1L.hasL false c1L.is3 leave_s
          (by rw [hL1.hs]; rfl)
          (by rw [hL1.hr]; simp [firstLeftSlot, c1L]; cases v10ColState C r 1 <;> rfl)
          (fun h => by rw [hL1.ht] at h; simp at h)
          (fun _ => by dsimp only [c1L]; cases v10ColState C r 1 <;> rfl)
          hem2 hleave (by simpa only [show intLen C r - 2 = 1 by omega] using hshared_out)
        refine ⟨F', hcov', hmono13 (F' := F') hP' ?_, hinv'⟩
        rw [hsM_eq]; exact hG0b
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
        obtain ⟨G0, hG0a, hG0b⟩ := (hinit_m1 Fm P14 rfl rfl).1 hlen3
        obtain ⟨d0, hd0, hs0⟩ := hP1
        obtain ⟨w0, hw0, hdw0⟩ := List.any_eq_true.mp (List.all_eq_true.mp hG0a d0 hd0)
        have hs0' := PrefixPrepay.SoundDP10Pre.mono_leBool hdw0 hs0
        obtain ⟨F', hcov', hP', hinv'⟩ := runWin_extract_std_v2 hg hcf ht hnm1 hhasT hS hE1 hL1
          (by change RunWinInv C r (intLen C r) 1 _ ∅ _ F1; rw [hlen3]; exact hW1)
          hU0 hO1 (by change 1 + 2 = intLen C r; omega) sM (fun sm hsm => by dsimp only [sM] at hsm; split at hsm <;> [cases hsm; exact hsm]) hpend1 ⟨w0, hw0, hs0'⟩
          false false c1L.hasL false c1L.is3 leave_s
          (by rw [hL1.hs]; rfl)
          (by rw [hL1.hr]; simp [firstLeftSlot, c1L]; cases v10ColState C r 1 <;> rfl)
          (fun h => by rw [hL1.ht] at h; simp at h)
          (fun _ => by dsimp only [c1L]; cases v10ColState C r 1 <;> rfl)
          hem2 hleave (by simpa only [show intLen C r - 2 = 1 by omega] using hshared_out)
        refine ⟨F', hcov', hmono13 (F' := F') hP' ?_, hinv'⟩
        rw [hsM_eq]; exact hG0b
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
theorem clean_v10_exec_ctrl_m1In_v2G {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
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
      (intLen C r = 3 → ∃ G0 : List DP10,
        poolLeBool DP10.leBool G0 (poolInitRunFromFrontier tL_in tL_in c1L.hasL c1L.qExt P13') = true ∧
        poolLeBool DP13.leBool P_out
          (poolExtractRunToM1In false false c1L.hasR c1L.hasL false c1L.is3 G0) = true) ∧
      (4 ≤ intLen C r →
        poolLeBool DP10.leBool (T.poolAt (ctrl 0))
          (poolInitRunFromFrontier tL_in tL_in c1.hasL c1.qExt P13') = true))
    (hinit_m1 : ∀ Fm P14, Jf = .m1 Fm → Jp = .m1 P14 →
      let r := cycShift (numIntervals_pos C) r0 t
      let c1 := effectiveFirst (v10ColState C r 1)
      let c1L := effectiveLast c1
      let qb := if v10ColState C r 1 = .st2 then 1 else 2
      (intLen C r = 3 → ∃ G0 : List DP10,
        poolLeBool DP10.leBool G0 (poolInitRunFromM1 selected c1L.hasL (decide (v10ColState C r 1 = .st2)) c1L.qExt qb P14) = true ∧
        poolLeBool DP13.leBool P_out
          (poolExtractRunToM1In false false c1L.hasR c1L.hasL false c1L.is3 G0) = true) ∧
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
        obtain ⟨G0, hG0a, hG0b⟩ := (hinit_std Fs P13 rfl rfl).1 hlen3
        obtain ⟨d0, hd0, hs0⟩ := hP1
        rw [hq_tL] at hd0
        obtain ⟨w0, hw0, hdw0⟩ := List.any_eq_true.mp (List.all_eq_true.mp hG0a d0 hd0)
        have hs0' := PrefixPrepay.SoundDP10Pre.mono_leBool hdw0 hs0
        obtain ⟨Fmi', hcov', hP', hinv'⟩ := OuterRuleSound.runWin_extract_m1In_v2 hg hcf ht hnm1 hhasT ht1 hm1_next hdm_next hS hE1 hL1
          (by change RunWinInv C r (intLen C r) 1 _ ∅ F0.proc F1; rw [hlen3]; exact hW1)
          hO1 (by change 1 + 2 = intLen C r; omega) sM (fun sm hsm => by dsimp only [sM] at hsm; split at hsm <;> [cases hsm; exact hsm]) hpend1 ⟨w0, hw0, hs0'⟩
          false false c1L.hasL false c1L.is3
          (by rw [hL1.hs]; rfl)
          (by rw [hL1.hr]; simp [firstLeftSlot, c1L]; cases v10ColState C r 1 <;> rfl)
          (fun h => by rw [hL1.ht] at h; simp at h)
          (fun _ => his3) (fun h => hqB_helper (m := 1) (by omega) (his3.symm.trans h))
        refine ⟨Fmi', hcov', hmonoM1 (wB := m1ActualB C (cycShift (numIntervals_pos C) r0 (t + 1))) (Fmi' := Fmi') hP' ?_, hinv'⟩
        rw [hsM_eq]; exact hG0b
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
        obtain ⟨G0, hG0a, hG0b⟩ := (hinit_m1 Fm P14 rfl rfl).1 hlen3
        obtain ⟨d0, hd0, hs0⟩ := hP1
        obtain ⟨w0, hw0, hdw0⟩ := List.any_eq_true.mp (List.all_eq_true.mp hG0a d0 hd0)
        have hs0' := PrefixPrepay.SoundDP10Pre.mono_leBool hdw0 hs0
        obtain ⟨Fmi', hcov', hP', hinv'⟩ := OuterRuleSound.runWin_extract_m1In_v2 hg hcf ht hnm1 hhasT ht1 hm1_next hdm_next hS hE1 hL1
          (by change RunWinInv C r (intLen C r) 1 _ ∅ _ F1; rw [hlen3]; exact hW1)
          hO1 (by change 1 + 2 = intLen C r; omega) sM (fun sm hsm => by dsimp only [sM] at hsm; split at hsm <;> [cases hsm; exact hsm]) hpend1 ⟨w0, hw0, hs0'⟩
          false false c1L.hasL false c1L.is3
          (by rw [hL1.hs]; rfl)
          (by rw [hL1.hr]; simp [firstLeftSlot, c1L]; cases v10ColState C r 1 <;> rfl)
          (fun h => by rw [hL1.ht] at h; simp at h)
          (fun _ => his3) (fun h => hqB_helper (m := 1) (by omega) (his3.symm.trans h))
        refine ⟨Fmi', hcov', hmonoM1 (wB := m1ActualB C (cycShift (numIntervals_pos C) r0 (t + 1))) (Fmi' := Fmi') hP' ?_, hinv'⟩
        rw [hsM_eq]; exact hG0b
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
