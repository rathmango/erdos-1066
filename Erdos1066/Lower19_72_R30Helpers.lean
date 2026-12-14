module

public import Erdos1066.Lower19_72_OuterClassify
public import Erdos1066.Lower19_72_OuterV10SubExec2
import all Erdos1066.Lower19_72_OuterClassify
import all Erdos1066.Lower19_72_OuterV10SubExec2

public section

namespace Erdos1066.Lower19_72.OuterClassify
alias r30_hReal_le_three_of_lt_1200 := hReal_le_three_of_lt_1200
alias r30_effectiveFirst_ne_st1L := effectiveFirst_ne_st1L
alias r30_sub_colState_zero_ne_st1L := sub_colState_zero_ne_st1L
alias r30_endKind_a5_ant_geom := endKind_a5_ant_geom
alias r30_endKind_m5e_mnte_geom := endKind_m5e_mnte_geom
alias r30_doubleEnd_family_doubleDefect := doubleEnd_family_doubleDefect
alias r30_frozenNormalize_fields := frozenNormalize_fields
alias r30_frozenNormalize_params := frozenNormalize_params
alias r30_effectiveFirst_ne_st3 := effectiveFirst_ne_st3
alias r30_effectiveLast_ne_st3 := effectiveLast_ne_st3
alias r30_effectiveFirst_st2_iff := effectiveFirst_st2_iff
alias r30_sub_pinR_last_transition := sub_pinR_last_transition
alias r30_sub_pinL_init_eq := sub_pinL_init_eq
alias r30_sub_pinL_transition_cap0 := sub_pinL_transition_cap0
alias r30_subConc_le_cleanConc := subConc_le_cleanConc
end Erdos1066.Lower19_72.OuterClassify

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

alias r30_m5_u5_mem_X := m5_u5_mem_X

lemma r30_m5i_hex_pin_flanks {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
    {r : Fin (numIntervals C)} {L4 R4 : ℕ} {u5 : Plane}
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
      sL ∈ ctxL.U ⟨L4 - 1, Nat.sub_lt hL4 Nat.zero_lt_one⟩ ∧ rR ∈ ctxR.U ⟨0, hR4⟩ ∧
      dist u5 sL = 1 ∧ dist u5 rR = 1 ∧
      subRightSlot ctxL false true (L4 - 1) = some sL ∧
      subLeftSlot ctxR true false 0 = some rR ∧
      ((ctxL.U ⟨L4 - 1, Nat.sub_lt hL4 Nat.zero_lt_one⟩).card = 1 →
        ∀ w ∈ ctxL.U ⟨L4 - 1, Nat.sub_lt hL4 Nat.zero_lt_one⟩,
        ∃ a : ℝ, 0 < a ∧ a < 2 * Real.pi / 3 ∧
          w = ivQ C r (0 + (L4 - 1) + 1) + uVec (walkAngle C (deg3Idx C r) (0 + (L4 - 1) + 1) + a)) ∧
      (L4 = 1 → (ctxL.U ⟨0, hL4⟩).card = 1 → ∀ w ∈ ctxL.U ⟨0, hL4⟩,
        dist (ivQ C r 0) w ≠ 1) ∧
      dist (ivQ C r (L4 + 2)) rR ≠ 1 ∧
      unitNbs M.X u5 = {ivP C r (L4 + 1), ivQ C r L4, ivQ C r (L4 + 1), sL, rR, wTop} :=
  m5i_hex_pin_flanks hL4 hR4 hD_eq d ctxL hsmallL ctxR hsmallR hM5ctx hdeg_clean htri hdeg6

end Erdos1066.Lower19_72.OuterV10SubExec2
