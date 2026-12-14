module

public import Erdos1066.Lower19_72_OuterRuleSound_Ch2B
public import Erdos1066.Lower19_72_CertRule_Ch2A
import all Erdos1066.Lower19_72_OuterClassify

@[expose] public section

set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

/-!
# Step 5 (family 4 helper): `Ch2A` strip geometry

* `c2P1x` / `twoBang_postAllowed`: after a `2!!` step at `kb` the sub-strip starting at `kb + 3`
  is defect-free (second clause of `Ch2ANoTwoBangDisjoint`), which yields the post-phase guards
  of the frozen `ch2B` synchronisation at every later step.
* `ch2A_cls_normal`: exact class identification of the final cap-2 state (saturation-guarded
  branch), copied from the frozen single-interval refutation.
-/

namespace Erdos1066.Lower19_72.OuterClassify
open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.GeomBook
open Erdos1066.Lower19_72.CertCheck
open Erdos1066.Lower19_72.OuterCertFast
open Erdos1066.Lower19_72.OuterCertRunner
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.OuterWindowBridge
open Erdos1066.Lower19_72.OuterWindowTrans
open Erdos1066.Lower19_72.OuterWindowExec
open Erdos1066.Lower19_72.OuterWindowSound
open Erdos1066.Lower19_72.OuterChordCert
open Erdos1066.Lower19_72.OuterChordWindow
open Erdos1066.Lower19_72.OuterNodeSpec
open Erdos1066.Lower19_72.OuterDecomp
open Erdos1066.Lower19_72.OuterInterval
open Erdos1066.Lower19_72.OuterTurnBridge
open Erdos1066.Lower19_72.OuterPentagonCredits
open Erdos1066.Lower19_72.OuterCrossJunc
open Erdos1066.Lower19_72.OuterClassifyBase
open Erdos1066.Lower19_72.OuterClassifyFine
open Erdos1066.Lower19_72.OuterV6Classes
open Erdos1066.Lower19_72.OuterGeomDischarge
open Erdos1066.Lower19_72.OuterCleanRun
open Erdos1066.Lower19_72.OuterMergedT
open Erdos1066.Lower19_72.OuterV10Geom
open Erdos1066.Lower19_72.OuterV10Exact
open Erdos1066.Lower19_72.OuterV10Traj
open Erdos1066.Lower19_72.OuterV10Exec
open Erdos1066.Lower19_72.OuterV10ExecRun
open Erdos1066.Lower19_72.OuterRunFix
open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPRun (DP10 State10)
open Erdos1066.Lower19_72.DPBridge
open Erdos1066.Lower19_72.DPCorner
open Erdos1066.Lower19_72.DPRuleCheck hiding poolCloseS13
open Erdos1066.Lower19_72.DPEval
open Erdos1066.Lower19_72.OuterM1Credits
open Erdos1066.Lower19_72.OuterLawA
open Erdos1066.Lower19_72.OuterMntiM1Geom
open Erdos1066.Lower19_72.OuterMntiPack
open Erdos1066.Lower19_72.OuterClose
open Erdos1066.Lower19_72.OuterStripGeo
open Erdos1066.Lower19_72.OuterColGeo
open Erdos1066.Lower19_72.OuterChord
open Erdos1066.Lower19_72.OuterCornerGeo
open Erdos1066.Lower19_72.OuterExactOffset
open Erdos1066.Lower19_72.OuterIntraSep
open Erdos1066.Lower19_72.OuterV10CornerCompose
open Erdos1066.Lower19_72.OuterV10Corners
open Erdos1066.Lower19_72.OuterV10ExecWin
open Erdos1066.Lower19_72.OuterV10SubExec
open Erdos1066.Lower19_72.OuterV10SubExec2
open Erdos1066.Lower19_72.OuterClassifyGeom hiding effectiveFirst effectiveLast effectiveLast_compatible effectiveLast_transition effectiveLast_branches
open Erdos1066.Lower19_72.CertRuleNat
open Erdos1066.Lower19_72.CertRuleFast
open Erdos1066.Lower19_72.CertRuleTails
open Erdos1066.Lower19_72.CertRuleClean01
open Erdos1066.Lower19_72.CertRule
open Erdos1066.Lower19_72.OuterRuleSound


section Ch2ASync

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X} {r : Fin (numIntervals C)}

/-- Generalised copy of the frozen `ch2B_post_sync_build`: any `600`-credit disjoint from the
sub-strip at `Lm + 2` together with a defect-free sub-strip gives the post synchronisation. -/
private lemma post_sync_gen {Lm Rm lo len : ℕ} (hS : CleanStrip C r)
    (hD : intLen C r = Lm + Rm + 3) (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hcred : IntCreditV9 C r lo len (600 * ddeg)) (hdisj : lo + len ≤ Lm + 2)
    (htot0 : ∀ (sz : ℕ) (ctxP : SubStripCtx C r (Lm + 2) sz),
      1 ≤ sz → Lm + 2 + sz + 2 = intLen C r →
      (∀ j : Fin (sz + 1), ctxP.τ j = intConc C r (Lm + 2 + j.val)) →
      (∀ i : Fin sz, ctxP.U i = v10Upper C r (Lm + 2 + i.val + 1)) →
      (ctxP.subRawState (sz - 1)).total = 0)
    (hRm : 2 ≤ Rm) :
    Nonempty (Ch2BPostSync C r Lm Rm) := by
  let sz := Rm - 1
  let ctxP : SubStripCtx C r (Lm + 2) sz :=
    SubStripCtx.ofCleanWin (intTEff_le_five_pi_div_six hT) (off := Lm + 2) (sz := sz) (by omega)
      (fun j hj => cleanAt_of_cleanStrip hS (by omega))
  have hU_eq : ∀ i : Fin sz, ctxP.U i = v10Upper C r (Lm + 2 + i.val + 1) := fun _ => rfl
  have hsmallP : ctxP.subConc 0 (sz + 1) < 600 * ddeg :=
    subStrip_subConc_lt_of_disjoint_credit hS hT hcred hdisj (fun _ => rfl)
  have htotP_end : (ctxP.subRawState (sz - 1)).total = 0 :=
    htot0 sz ctxP (by omega) (by omega) (fun _ => rfl) (fun _ => rfl)
  have htotP : ∀ j < sz, (ctxP.subRawState j).total = 0 := fun j hj => by
    have := ctxP.subRawState_total_mono hsmallP (show j ≤ sz - 1 by omega) (by omega); omega
  have hno3_post : ∀ rm, 1 ≤ rm → rm < Rm → v10ColState C r (Lm + rm + 2) ≠ .st3 := by
    intro rm h1 hlt h3
    have hcard := (v10ColState_st3_iff hS (by omega : 1 ≤ Lm + rm + 2) (by omega)).mp h3
    have hle2 := ctxP.sub_col_card_le_two hsmallP ⟨rm - 1, by omega⟩
    have hU : ctxP.U ⟨rm - 1, by omega⟩ = v10Upper C r (Lm + rm + 2) := by
      change v10Upper C r (Lm + 2 + (rm - 1) + 1) = _; congr 1; omega
    rw [hU] at hle2; omega
  have hcol_st2 : ∀ j < sz, (ctxP.subColState j = .st2 ↔ v10ColState C r (Lm + 2 + j + 1) = .st2) := by
    intro j hj
    rw [ctxP.sub_colState_st2_iff hsmallP hj, v10ColState_st2_iff (Lm + 2 + j + 1)]
    rfl
  have hcol_st0 : ∀ j < sz, (ctxP.subColState j = .st0 ↔ v10ColState C r (Lm + 2 + j + 1) = .st0) := by
    intro j hj
    rw [ctxP.sub_colState_st0_iff hj, v10ColState_st0_iff]
    rfl
  have hcol_eq : ∀ j, 1 ≤ j → j + 1 < sz → ctxP.subColState j = v10ColState C r (Lm + 2 + j + 1) := by
    intro j hj1 hj2
    unfold SubStripCtx.subColState v10ColState
    simp only [show j < sz by omega, ↓reduceDIte, hj1, hj2, true_and, hU_eq ⟨j, by omega⟩,
      show Lm + 2 + j + 1 - 1 = Lm + 2 + j by omega]
  have hcol_st1L : ∀ j, 1 ≤ j → j < sz →
      (ctxP.subColState j = .st1L ↔ v10ColState C r (Lm + 2 + j + 1) = .st1L) := by
    intro j hj1 hj2
    unfold SubStripCtx.subColState v10ColState
    simp only [hj2, ↓reduceDIte, hj1, true_and, hU_eq ⟨j, hj2⟩,
      show Lm + 2 + j + 1 - 1 = Lm + 2 + j by omega]
    split_ifs <;> simp
  have hcol_st1R : ∀ j, 1 ≤ j → j + 1 < sz →
      (ctxP.subColState j = .st1R ↔ v10ColState C r (Lm + 2 + j + 1) = .st1R) := fun j hj1 hj2 => by
    rw [hcol_eq j hj1 hj2]
  have hsub_add0 : ∀ j, j + 1 < sz → (frozenEntry (ctxP.subRawState j) (j + 2) (ctxP.subColState (j + 1))).add = 0 := by
    intro j hj
    have hbr := ctxP.subRawBranch_spec hsmallP hj
    have ht0 : (ctxP.subRawState (j + 1)).total = 0 := htotP (j + 1) hj
    by_cases hc0 : ctxP.subColState (j + 1) = .st0
    · rw [hc0]; unfold frozenEntry; simp [frozenMulti]
    · have ha : (ctxP.subRawBranch j).addTele = 0 := by
        change (frozenAdvance (ctxP.subRawState j) (j + 2) (ctxP.subColState (j + 1))
          (ctxP.subRawBranch j)).total = 0 at ht0
        unfold frozenAdvance FrozenState.total runDefect at ht0
        simp only [hc0, ↓reduceIte] at ht0; omega
      have hle := frozenEntry_add_le_branch hbr.1
      omega
  have hsub_ext_eq : ∀ j (hj : j + 1 < sz),
      ctxP.subMergedExternal ⟨j, by omega⟩ hj = mergedExternal C r (Lm + 2 + j + 1) := by
    intro j hj; unfold SubStripCtx.subMergedExternal mergedExternal mergedSupport
    simp only [hU_eq ⟨j, by omega⟩, hU_eq ⟨j + 1, hj⟩, Nat.add_assoc]
  have h22_budget_two : ∀ rm, 2 ≤ rm → rm < Rm →
      v10ColState C r (Lm + rm + 1) = .st2 → v10ColState C r (Lm + rm + 2) = .st2 →
      (v10RawBranch C r (Lm + rm)).budget = .two ∧ (v10RawBranch C r (Lm + rm)).set60 = false := by
    intro rm hrm2 hrmR hprev2 hc2
    set j := rm - 2
    have hj1 : j + 1 < sz := by omega
    have hm_eq : Lm + rm + 1 = Lm + 2 + j + 1 := by omega
    have hm2_eq : Lm + rm + 2 = Lm + 2 + (j + 1) + 1 := by omega
    have hp2 : ctxP.subColState j = .st2 := (hcol_st2 j (by omega)).mpr (by rw [← hm_eq]; exact hprev2)
    have hc2P : ctxP.subColState (j + 1) = .st2 := (hcol_st2 (j + 1) hj1).mpr (by rw [← hm2_eq]; exact hc2)
    have hbrP := ctxP.subRawBranch_spec hsmallP hj1
    have hbrV := v10RawBranch_spec hS (n := Lm + rm) (by omega)
    have ht0 : (ctxP.subRawState (j + 1)).total = 0 := htotP (j + 1) hj1
    have hadd0 := hsub_add0 j hj1
    rw [hc2P] at hadd0
    have hp_raw : (ctxP.subRawState j).prev = .st2 := (ctxP.subRawState_prev j).trans hp2
    have hbdP : (ctxP.subRawBranch j).budget = .two := by
      have hb := hbrP.1; unfold frozenBranches at hb; dsimp only at hb
      simp only [hp_raw, hc2P, reduceCtorEq, and_self, ↓reduceIte, hadd0,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with hEq | hEq | hEq
      · rw [hEq]
      · exfalso
        change (frozenAdvance (ctxP.subRawState j) (j + 2) (ctxP.subColState (j + 1))
          (ctxP.subRawBranch j)).total = 0 at ht0
        unfold frozenAdvance FrozenState.total runDefect at ht0
        rw [hc2P, hEq] at ht0; simp at ht0
      · exfalso
        change (frozenAdvance (ctxP.subRawState j) (j + 2) (ctxP.subColState (j + 1))
          (ctxP.subRawBranch j)).total = 0 at ht0
        unfold frozenAdvance FrozenState.total runDefect at ht0
        rw [hc2P, hEq] at ht0; simp at ht0
    have hrtP : (ctxP.subRouteAt j).budget = .two := by rw [← hbrP.2.1]; exact hbdP
    unfold SubStripCtx.subRouteAt at hrtP
    simp only [hj1, ↓reduceDIte, hp2, hc2P, and_self, ↓reduceIte] at hrtP
    have hmrg : MergedAt C r (Lm + 2 + j + 1) := by
      by_contra hnm; simp [hnm] at hrtP
    simp only [hmrg, ↓reduceIte] at hrtP
    have hle2 : (ctxP.subMergedExternal ⟨j, by omega⟩ hj1).card ≤ 2 := by
      by_contra hgt; simp [hgt] at hrtP
    have hbdV : (v10RawBranch C r (Lm + rm)).budget = .two := by
      have h1 := congrArg V10Route.budget hbrV.2
      change (v10RawBranch C r (Lm + rm)).budget = (v10RouteAt C r (Lm + rm + 1)).budget at h1
      rw [h1]; unfold v10RouteAt
      have hprev2' : v10ColState C r (Lm + 2 + j + 1) = .st2 := by rw [← hm_eq]; exact hprev2
      have hc2' : v10ColState C r (Lm + 2 + j + 1 + 1) = .st2 := by
        rw [show Lm + 2 + j + 1 + 1 = Lm + rm + 2 by omega]; exact hc2
      rw [hm_eq]
      simp only [hprev2', hc2', and_self, hmrg, ↓reduceIte]
      rw [← hsub_ext_eq j hj1]; simp [hle2]
    exact ⟨hbdV, frozenBranches_budget_two_set60_loc hbrV.1 hbdV⟩
  refine ⟨⟨ctxP, hsmallP, htotP, hno3_post, hcol_st2, hcol_eq, ?_, ?_⟩⟩
  · intro rm hrm2 hrmR p1x hp1x
    set j := rm - 2
    have hj1 : j + 1 < sz := by omega
    have hm1_eq : Lm + rm + 1 = Lm + 2 + j + 1 := by omega
    have hm2_eq : Lm + rm + 2 = Lm + 2 + (j + 1) + 1 := by omega
    set sE := v10EffectiveState C r 2 (Lm + rm)
    set cStep := if Lm + rm < intLen C r - 4 then v10ColState C r (Lm + rm + 2)
      else effectiveLast (v10ColState C r (Lm + rm + 2))
    set bStep := if Lm + rm < intLen C r - 4 then v10RawBranch C r (Lm + rm)
      else frozenFinishBranch sE (v10RawBranch C r (Lm + rm))
    have hcStep_ne3 : cStep ≠ .st3 := by
      dsimp only [cStep]; split_ifs
      · exact hno3_post rm (by omega) hrmR
      · exact effectiveLast_ne_st3 (hno3_post rm (by omega) hrmR)
    have hcStep_st2 : cStep = .st2 ↔ v10ColState C r (Lm + rm + 2) = .st2 := by
      dsimp only [cStep]; split_ifs
      · rfl
      · exact effectiveLast_st2_iff _
    have hsE_f := v10_effective_state_ge2_fields (C := C) (r := r) (cap := 2) (n := Lm + rm) (by omega)
    have hsE_prev : sE.prev = v10ColState C r (Lm + rm + 1) :=
      hsE_f.1.trans (v10RawState_prev (Lm + rm))
    have hsE_prevPrev : sE.prevPrev = v10ColState C r (Lm + rm) := by
      rw [hsE_f.2.1, show Lm + rm = (Lm + rm - 1) + 1 by omega, v10RawState_prevPrev,
        show Lm + rm - 1 + 1 = Lm + rm by omega]
    have hsE_reqNext : sE.reqNext = (v10RawState C r (Lm + rm)).reqNext := hsE_f.2.2
    unfold ch2B_postAllowed
    rw [ite_eq_right (show ¬ rm < 2 by omega)]
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.not_eq_false',
      decide_eq_true_eq, decide_eq_false_iff_not]
    refine ⟨⟨⟨⟨hcStep_ne3, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · -- Conjunct 2: ¬ (p1x = true ∧ cStep = .st2)
      by_cases hp1 : p1x = true
      · right; intro hc2
        have hc2_raw := hcStep_st2.mp hc2
        have hc2P : ctxP.subColState (j + 1) = .st2 := (hcol_st2 (j + 1) hj1).mpr (by rw [← hm2_eq]; exact hc2_raw)
        have hox_pos : 0 < (ctxP.subRawState j).inOneX.val := hp1x.mp hp1
        have hadd := hsub_add0 j hj1
        rw [hc2P] at hadd
        unfold frozenEntry at hadd; simp [frozenMulti, hox_pos] at hadd
      · left; cases p1x <;> simp_all
    · -- Conjunct 3: ¬ (3 ≤ rm ∧ sE.reqNext = false ∧ sE.prevPrev = .st2 ∧ sE.prev = .st1L ∧ cStep = .st2)
      by_cases h3 : 3 ≤ rm
      · by_cases hrn : sE.reqNext = true
        · left; left; left; right; exact hrn
        · by_cases hpp : sE.prevPrev = .st2
          · by_cases hp1l : sE.prev = .st1L
            · right; intro hc2
              have hc2_raw := hcStep_st2.mp hc2
              have hc2P : ctxP.subColState (j + 1) = .st2 := (hcol_st2 (j + 1) hj1).mpr (by rw [← hm2_eq]; exact hc2_raw)
              have hpp_raw : v10ColState C r (Lm + rm) = .st2 := hsE_prevPrev ▸ hpp
              have hp1l_raw : v10ColState C r (Lm + rm + 1) = .st1L := hsE_prev ▸ hp1l
              have hppP : ctxP.subColState (j - 1) = .st2 :=
                (hcol_st2 (j - 1) (by omega)).mpr (by rw [show Lm + 2 + (j - 1) + 1 = Lm + rm by omega]; exact hpp_raw)
              have hp1lP : ctxP.subColState j = .st1L :=
                (hcol_st1L j (by omega) (by omega)).mpr (by rw [← hm1_eq]; exact hp1l_raw)
              have hreq_f : (v10RawState C r (Lm + rm)).reqNext = false := by
                rw [← hsE_reqNext]; cases h : sE.reqNext; rfl; exact absurd h hrn
              have hreqP_f : (ctxP.subRawState j).reqNext = false := by
                have hjm1 : j = (j - 1) + 1 := by omega
                have hbrP := ctxP.subRawBranch_spec hsmallP (n := j - 1) (by omega)
                have hbrV := v10RawBranch_spec hS (n := Lm + rm - 1) (by omega)
                have hreqV_eq : (v10RawBranch C r (Lm + rm - 1)).uR = false := by
                  have h1 : (v10RawState C r ((Lm + rm - 1) + 1)).reqNext = false := by
                    simpa [show Lm + rm - 1 + 1 = Lm + rm by omega] using hreq_f
                  rw [v10RawState_succ (Lm + rm - 1)] at h1
                  unfold frozenAdvance at h1; dsimp only at h1
                  rwa [frozenBranch_reqNext_eq_uR hbrV.1] at h1
                have hrouteV_uR : (v10RouteAt C r (Lm + rm)).uR = false := by
                  have h1 := congrArg V10Route.uR hbrV.2
                  change (v10RawBranch C r (Lm + rm - 1)).uR = (v10RouteAt C r (Lm + rm - 1 + 1)).uR at h1
                  rw [show Lm + rm - 1 + 1 = Lm + rm by omega] at h1
                  rw [← h1]; exact hreqV_eq
                have hrouteP_uR : (ctxP.subRouteAt (j - 1)).uR = false := by
                  unfold SubStripCtx.subRouteAt
                  have hj_lt : j - 1 + 1 < sz := by omega
                  rw [dite_eq_left hj_lt]
                  have hm_eq0 : Lm + 2 + (j - 1) + 1 = Lm + rm := by omega
                  have hj1_eq : j - 1 + 1 = j := by omega
                  have hj2_eq : j - 1 + 2 = j + 1 := by omega
                  have hext := hsub_ext_eq (j - 1) hj_lt
                  rw [hm_eq0] at hext
                  rw [hm_eq0]
                  simp only [hj1_eq, hj2_eq, hppP, hp1lP, hc2P, hj1, frozenMulti,
                    reduceCtorEq, and_self, and_false, false_and,
                    true_or, decide_true, ↓reduceIte]
                  unfold v10RouteAt at hrouteV_uR
                  by_cases hmrg : MergedAt C r (Lm + rm)
                  · simp only [hmrg, hpp_raw, hp1l_raw, hc2_raw, frozenMulti, reduceCtorEq,
                      and_self, and_false, false_and, true_or, decide_true,
                      ↓reduceIte] at hrouteV_uR ⊢
                    have hLP := (subSpan_eq_v10Span_of_card2 hS ctxP hU_eq (i := j + 1) hj1
                      (by rw [← ctxP.sub_colState_st2_iff hsmallP hj1]; exact hc2P)).1
                    rw [show Lm + 2 + (j + 1) + 1 = Lm + rm + 2 by omega] at hLP
                    rw [hext, hLP]; exact hrouteV_uR
                  · simp only [hmrg, ↓reduceIte]
                have hbrP_uR : (ctxP.subRawBranch (j - 1)).uR = false := by
                  have := congrArg V10Route.uR hbrP.2.1; exact this.trans hrouteP_uR
                rw [hjm1]
                change (frozenAdvance (ctxP.subRawState (j - 1)) (j - 1 + 2)
                  (ctxP.subColState (j - 1 + 1)) (ctxP.subRawBranch (j - 1))).reqNext = false
                unfold frozenAdvance; dsimp only
                rw [frozenBranch_reqNext_eq_uR hbrP.1]; exact hbrP_uR
              have hadd := hsub_add0 j hj1
              have hpP_raw : (ctxP.subRawState j).prev = .st1L := (ctxP.subRawState_prev j).trans hp1lP
              have hppP_raw : (ctxP.subRawState j).prevPrev = .st2 := by
                have hjm1 : j = (j - 1) + 1 := by omega
                rw [hjm1]
                change (frozenAdvance (ctxP.subRawState (j - 1)) (j - 1 + 2)
                  (ctxP.subColState (j - 1 + 1)) (ctxP.subRawBranch (j - 1))).prevPrev = .st2
                unfold frozenAdvance; dsimp only; rw [ctxP.subRawState_prev (j - 1), hppP]
              have harP : (ctxP.subRawState j).atR.val ≠ 2 := by
                have hat0 := (subRawState_cap0_inv ctxP hsmallP (by omega : j < sz) (htotP j (by omega))).2.2.2.2
                simp [hat0]
              rw [hc2P] at hadd; unfold frozenEntry at hadd
              simp only [hpP_raw, hppP_raw, hreqP_f, show frozenMulti .st2 = true from rfl,
                true_and, and_true] at hadd
              split_ifs at hadd
            · left; right; exact hp1l
          · left; left; right; exact hpp
      · left; left; left; left; exact h3
    · -- Conjunct 4: ¬ (sE.prev = .st2 ∧ cStep = .st2 ∧ ¬ (bStep.budget = .two ∧ bStep.set60 = false))
      by_cases hp2 : sE.prev = .st2
      · by_cases hc2 : cStep = .st2
        · right
          have hprev2_raw : v10ColState C r (Lm + rm + 1) = .st2 := hsE_prev ▸ hp2
          have hc2_raw : v10ColState C r (Lm + rm + 2) = .st2 := hcStep_st2.mp hc2
          have h22 := h22_budget_two rm hrm2 hrmR hprev2_raw hc2_raw
          have hbStep_eq : bStep = v10RawBranch C r (Lm + rm) := by
            dsimp only [bStep]; split_ifs with hlt
            · rfl
            · exact frozenFinishBranch_of_ne_st1L
                (v10RawBranch_spec hS (n := Lm + rm) (by omega)).1 (by rw [hc2_raw]; decide)
          rw [hbStep_eq]; exact h22
        · left; right; exact hc2
      · left; left; exact hp2
    · -- Conjunct 5: ¬ (3 ≤ rm ∧ sE.prevPrev = .st2 ∧ sE.prev = .st1R ∧ cStep = .st2 ∧ ¬ (bStep.budget = .two ∧ bStep.uS = true))
      by_cases h3 : 3 ≤ rm
      · by_cases hpp : sE.prevPrev = .st2
        · by_cases hp1r : sE.prev = .st1R
          · by_cases hc2 : cStep = .st2
            · right
              have hpp_raw : v10ColState C r (Lm + rm) = .st2 := hsE_prevPrev ▸ hpp
              have hp1r_raw : v10ColState C r (Lm + rm + 1) = .st1R := hsE_prev ▸ hp1r
              have hc2_raw : v10ColState C r (Lm + rm + 2) = .st2 := hcStep_st2.mp hc2
              have hppP : ctxP.subColState (j - 1) = .st2 :=
                (hcol_st2 (j - 1) (by omega)).mpr (by rw [show Lm + 2 + (j - 1) + 1 = Lm + rm by omega]; exact hpp_raw)
              have hp1rP : ctxP.subColState j = .st1R :=
                (hcol_st1R j (by omega) hj1).mpr (by rw [← hm1_eq]; exact hp1r_raw)
              have hc2P : ctxP.subColState (j + 1) = .st2 :=
                (hcol_st2 (j + 1) hj1).mpr (by rw [← hm2_eq]; exact hc2_raw)
              have hbrP := ctxP.subRawBranch_spec hsmallP hj1
              have hbrV := v10RawBranch_spec hS (n := Lm + rm) (by omega)
              have ht0 : (ctxP.subRawState (j + 1)).total = 0 := htotP (j + 1) hj1
              have hadd0 := hsub_add0 j hj1
              rw [hc2P] at hadd0
              have hpP_raw : (ctxP.subRawState j).prev = .st1R := (ctxP.subRawState_prev j).trans hp1rP
              have hppP_raw : (ctxP.subRawState j).prevPrev = .st2 := by
                have hjm1 : j = (j - 1) + 1 := by omega
                rw [hjm1]
                change (frozenAdvance (ctxP.subRawState (j - 1)) (j - 1 + 2)
                  (ctxP.subColState (j - 1 + 1)) (ctxP.subRawBranch (j - 1))).prevPrev = .st2
                unfold frozenAdvance; dsimp only; rw [ctxP.subRawState_prev (j - 1), hppP]
              have hbdP : (ctxP.subRawBranch j).budget = .two ∧ (ctxP.subRawBranch j).uS = true := by
                have hb := hbrP.1; unfold frozenBranches at hb; dsimp only at hb
                simp only [hpP_raw, hppP_raw, hc2P, reduceCtorEq, and_self, false_and, ↓reduceIte, hadd0,
                  List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
                rcases hb with hEq | hEq
                · rw [hEq]; exact ⟨rfl, rfl⟩
                · exfalso
                  change (frozenAdvance (ctxP.subRawState j) (j + 2) (ctxP.subColState (j + 1))
                    (ctxP.subRawBranch j)).total = 0 at ht0
                  unfold frozenAdvance FrozenState.total runDefect at ht0
                  rw [hc2P, hEq] at ht0; simp at ht0
              have hrtP : (ctxP.subRouteAt j).budget = .two ∧ (ctxP.subRouteAt j).uS = true := by
                rw [← hbrP.2.1]; exact hbdP
              unfold SubStripCtx.subRouteAt at hrtP
              simp only [hj1, ↓reduceDIte, hp1rP, hc2P, hppP, show 1 ≤ j by omega, and_self,
                reduceCtorEq, false_and, ↓reduceIte] at hrtP
              have hmrg : MergedAt C r (Lm + 2 + j + 1) := by
                by_contra hnm; simp [hnm] at hrtP
              simp only [hmrg, ↓reduceIte] at hrtP
              have hstar : (ctxP.subMergedExternal ⟨j, by omega⟩ hj1).card ≤ 2 ∨
                  dist (mergedApex C r (Lm + 2 + j + 1)) (ctxP.subRightPoint (j - 1)) = 1 := by
                by_contra hns; simp [hns] at hrtP
              have hRP := (subSpan_eq_v10Span_of_card2 hS ctxP hU_eq (i := j - 1) (by omega)
                (by rw [← ctxP.sub_colState_st2_iff hsmallP (by omega)]; exact hppP)).2
              rw [show Lm + 2 + (j - 1) + 1 = Lm + rm by omega] at hRP
              have hstarV : (mergedExternal C r (Lm + rm + 1)).card ≤ 2 ∨
                  dist (mergedApex C r (Lm + rm + 1)) (v10RightPoint C r (Lm + rm)) = 1 := by
                rw [← hRP, hm1_eq, ← hsub_ext_eq j hj1]; exact hstar
              have hrtV : (v10RouteAt C r (Lm + rm + 1)).budget = .two ∧
                  (v10RouteAt C r (Lm + rm + 1)).uS = true ∧
                  (v10RouteAt C r (Lm + rm + 1)).uR = false := by
                unfold v10RouteAt
                rw [hm1_eq] at *
                simp only [hmrg, show v10ColState C r (Lm + 2 + j + 1) = .st1R from hm1_eq ▸ hp1r_raw,
                  show v10ColState C r (Lm + 2 + j + 1 + 1) = .st2 by
                    rw [show Lm + 2 + j + 1 + 1 = Lm + rm + 2 by omega]; exact hc2_raw,
                  show v10ColState C r (Lm + 2 + j + 1 - 1) = .st2 by
                    rw [show Lm + 2 + j + 1 - 1 = Lm + rm by omega]; exact hpp_raw,
                  and_self, reduceCtorEq, false_and, ↓reduceIte]
                rw [show Lm + 2 + j + 1 - 1 = Lm + rm by omega]
                simp [hstarV]
              have hbrV_eq : (v10RawBranch C r (Lm + rm)).budget = .two ∧
                  (v10RawBranch C r (Lm + rm)).uS = true ∧
                  (v10RawBranch C r (Lm + rm)).uR = false := by
                have h1 := hbrV.2
                exact ⟨(congrArg V10Route.budget h1).trans hrtV.1,
                  (congrArg V10Route.uS h1).trans hrtV.2.1,
                  (congrArg V10Route.uR h1).trans hrtV.2.2⟩
              have hbStep_eq : bStep = v10RawBranch C r (Lm + rm) := by
                dsimp only [bStep]; split_ifs
                · rfl
                · simp [frozenFinishBranch, hbrV_eq.2.2]
              rw [hbStep_eq]; exact ⟨hbrV_eq.1, hbrV_eq.2.1⟩
            · left; right; exact hc2
          · left; left; right; exact hp1r
        · left; left; left; right; exact hpp
      · left; left; left; left; exact h3
  · intro rm hrm2 hrmR _ _
    by_cases h22 : (v10RawState C r (Lm + rm)).prev = .st2 ∧ v10ColState C r (Lm + rm + 2) = .st2
    · exact (h22_budget_two rm hrm2 hrmR (v10RawState_prev (Lm + rm) ▸ h22.1) h22.2).2
    · exact frozenBranches_non22_set60_false (hno3_post rm (by omega) hrmR) h22
        (v10RawBranch_spec hS (n := Lm + rm) (by omega)).1

/-- `p1x` flag sequence of the frozen `ch2B` post phase, started at offset `Lm`. -/
noncomputable def c2P1x (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (Lm : ℕ) : ℕ → Bool
  | 0 => false
  | rm + 1 => CertRuleTails.ch2B_nextP1x rm (c2P1x C r Lm rm) (c2St C r (Lm + rm))
      (c2Col C r (Lm + rm))

/-- **Post-`2!!` guards.** After a `2!!` step at `kb` whose right sub-strip is defect-free, the
frozen `ch2B` post-phase guard holds at every later cap-2 step. -/
theorem twoBang_postAllowed (hS : CleanStrip C r)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    {kb : ℕ} (hkb : IsTwoBangStep C r kb)
    (hpart2 : ¬ ∃ (sz : ℕ) (ctxP : SubStripCtx C r (kb + 3) sz), 1 ≤ sz ∧
        (∀ j : Fin (sz + 1), ctxP.τ j = intConc C r (kb + 3 + j.val)) ∧
        (∀ i : Fin sz, ctxP.U i = v10Upper C r (kb + 3 + i.val + 1)) ∧
        (ctxP.subRawState (sz - 1)).total = 1)
    {rm : ℕ} (hrm2 : 2 ≤ rm) (hlt : kb + 1 + rm < intLen C r - 3) :
    CertRuleTails.ch2B_postAllowed rm (c2P1x C r (kb + 1) rm) (c2St C r (kb + 1 + rm))
      (c2Col C r (kb + 1 + rm)) (c2Br C r (kb + 1 + rm)) = true := by
  classical
  obtain ⟨Rm, hD⟩ : ∃ Rm, intLen C r = (kb + 1) + Rm + 3 := ⟨intLen C r - kb - 4, by omega⟩
  have hRm2 : 2 ≤ Rm := by omega
  have hcred := isTwoBangStep_intCredit hS (intTEff_le_five_pi_div_six hT) hkb
  have hps : Ch2BPostSync C r (kb + 1) Rm := Classical.choice (post_sync_gen hS hD hT hcred
    (by omega)
    (fun sz ctxP hsz hlen hτ hU => by
      have hsmall := subStrip_subConc_lt_of_disjoint_credit hS hT hcred (le_refl _) hτ
      have hle := ctxP.sub_raw_total_le_one hsmall (show sz - 1 < sz by omega)
      have hne : (ctxP.subRawState (sz - 1)).total ≠ 1 := fun h1 =>
        hpart2 ⟨sz, ctxP, hsz, hτ, hU, h1⟩
      omega) hRm2)
  have hp1x_sync : ∀ m : ℕ, 2 ≤ m → m < Rm →
      (c2P1x C r (kb + 1) m = true ↔ 0 < (hps.ctxP.subRawState (m - 2)).inOneX.val) := by
    intro m hm2 hmR
    induction hm2 with
    | refl =>
      change CertRuleTails.ch2B_nextP1x 1 _ _ _ = true ↔ _
      unfold CertRuleTails.ch2B_nextP1x
      simp only [show (1 : ℕ) ≤ 1 by omega, ↓reduceIte, Bool.false_eq_true]
      simp [SubStripCtx.subRawState, frozenInit]
    | @step m hle ih =>
      have hm_lo : 2 ≤ m := hle
      have hm_lt : m < Rm := by omega
      have hih := ih hm_lt
      have hkn : kb + 1 + m < intLen C r - 4 := by omega
      change CertRuleTails.ch2B_nextP1x m (c2P1x C r (kb + 1) m) (c2St C r (kb + 1 + m))
        (c2Col C r (kb + 1 + m)) = true ↔ _
      rw [c2St_le (by omega), c2Col_lt hkn]; unfold CertRuleTails.ch2B_nextP1x
      simp only [show ¬ m ≤ 1 by omega, ↓reduceIte]
      have hprev_eq : ((v10EffectiveState C r 2 (kb + 1 + m)).prev = .st2) ↔
          (hps.ctxP.subRawState (m - 2)).prev = .st2 := by
        rw [(v10_effective_state_fields (C := C) (r := r) 2 (kb + 1 + m)).2.2.2.2.2, v10RawState_prev,
          hps.ctxP.subRawState_prev (m - 2), hps.hcol_st2 (m - 2) (by omega),
          show kb + 1 + 2 + (m - 2) + 1 = kb + 1 + m + 1 by omega]
      have hc_eq : v10ColState C r (kb + 1 + m + 2) = hps.ctxP.subColState (m - 1) := by
        have h1 : kb + 1 + 2 + (m - 1) + 1 = kb + 1 + m + 2 := by omega
        rw [← h1, hps.hcol_eq (m - 1) (by omega) (by omega)]
      have hstep_ox : ((hps.ctxP.subRawState (m + 1 - 2)).inOneX.val) =
          (frozenNextOneX (hps.ctxP.subRawState (m - 2)) (m - 2 + 2) (hps.ctxP.subColState (m - 1))).val := by
        rw [show m + 1 - 2 = (m - 2) + 1 by omega]
        change (frozenAdvance (hps.ctxP.subRawState (m - 2)) (m - 2 + 2)
          (hps.ctxP.subColState (m - 2 + 1)) (hps.ctxP.subRawBranch (m - 2))).inOneX.val = _
        unfold frozenAdvance; dsimp only; rw [show m - 2 + 1 = m - 1 by omega]
      change _ ↔ 0 < (hps.ctxP.subRawState (m + 1 - 2)).inOneX.val
      rw [hstep_ox, hc_eq]
      unfold frozenNextOneX
      by_cases h1x : hps.ctxP.subColState (m - 1) = .st1X
      · have hfm : frozenMulti (hps.ctxP.subRawState (m - 2)).prev = true ↔
            (hps.ctxP.subRawState (m - 2)).prev = .st2 := by
          have hne3 : (hps.ctxP.subRawState (m - 2)).prev ≠ .st3 := by
            rw [hps.ctxP.subRawState_prev]; exact hps.ctxP.sub_colState_ne_st3 hps.hsmallP (m - 2)
          cases hp : (hps.ctxP.subRawState (m - 2)).prev <;> simp_all [frozenMulti]
        simp only [h1x, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq, hprev_eq, hih]
        by_cases hfm' : frozenMulti (hps.ctxP.subRawState (m - 2)).prev = true
        · simp only [hfm', ↓reduceIte]
          have hst2 := hfm.mp hfm'
          constructor
          · intro _; split_ifs <;> decide
          · intro _; exact Or.inl hst2
        · simp only [hfm']
          have hnst2 : (hps.ctxP.subRawState (m - 2)).prev ≠ .st2 := mt hfm.mpr hfm'
          simp [hnst2]
      · simp [h1x]
  have h := hps.hpost_allowed rm hrm2 (by omega) (c2P1x C r (kb + 1) rm)
    (hp1x_sync rm hrm2 (by omega))
  have hkle : kb + 1 + rm ≤ intLen C r - 4 := by omega
  rw [c2St_le hkle]
  simpa only [c2Col, c2Br] using h

end Ch2ASync

section Ch2ACls

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X} {r : Fin (numIntervals C)}

/-- **Class identification, saturation-guarded branch** (copied from the frozen
`refute_ch2A_normal`): the auxiliary sequence of the legacy `ch2A` tables identifies the exact
geometric subclass at the final cap-2 state. -/
theorem ch2A_cls_normal {cls : Ch2ACls} (hS : CleanStrip C r) (hD4 : 4 ≤ intLen C r)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hno3 : ∀ m < intLen C r - 2, v10ColState C r (m + 1) ≠ .st3)
    (htot : (v10RawState C r (intLen C r - 3)).total ≤ 2)
    (hcls : Ch2AClsMatches C r cls)
    (hguard_all : ∀ k < intLen C r - 3,
      (v10RawState C r k).rClosed + (v10RawState C r k).rTele = 2 →
      (v10RawBranch C r k).addTele = 0 → (v10RawBranch C r k).set60 = false) :
    ∃ auxSeq : ℕ → ℕ, auxSeq 0 = 0 ∧
      (∀ k, auxSeq (k + 1) =
        if k < intLen C r - 4 then
          CertRuleTails.ch2A_nextAux k (v10EffectiveState C r 2 k) (v10EffectiveState C r 2 (k + 1))
            (v10ColState C r (k + 2)) (v10RawBranch C r k) (auxSeq k)
        else
          CertRuleTails.ch2A_nextAux (intLen C r - 4) (v10EffectiveState C r 2 (intLen C r - 4)) (c2SF C r)
            (effectiveLast (v10ColState C r (intLen C r - 4 + 2)))
            (frozenFinishBranch (v10EffectiveState C r 2 (intLen C r - 4))
              (v10RawBranch C r (intLen C r - 4))) (auxSeq k)) ∧
      (∀ k ≤ intLen C r - 3, auxSeq k < 3) ∧
      cls = CertRuleTails.ch2A_clsOf (intLen C r - 3) (c2SF C r) (auxSeq (intLen C r - 3)) := by
  set L := intLen C r - 3
  set n := intLen C r - 4
  have hn_def : intLen C r - 4 = n := rfl
  have hL_eq : L = n + 1 := by omega
  have hL_add : L + 3 = intLen C r := by omega
  have htot_all : ∀ k ≤ L, (v10RawState C r k).total ≤ 2 := fun k hk =>
    (v10RawState_total_mono hS hk (by omega)).trans htot
  have htot_nz : (v10RawState C r L).total ≠ 0 := by
    cases cls <;> (have h1 := hcls.1; change (v10RawState C r L).total = _ at h1; omega)
  have hflags := cleanStrip_intervalFlags hS (by omega)
  have hg := single_ruleWindowGeom (C := C) (r := r) (by omega)
    (cleanStrip_intTEff_nonneg hS (by omega))
    (by have hd := ddeg_pos; push_cast at hT ⊢; linarith) hflags
  have hreal := hReal_le_three_of_lt_1200 hS (by omega) hT
  have hinit2 := ch2A_init_dom (effectiveFirst (v10ColState C r 1))
    (effectiveFirst_ne_st1L _) (effectiveFirst_ne_st3 (hno3 0 (by omega)))
  have hinit_cnt : Cap2CntInv (frozenInit (effectiveFirst (v10ColState C r 1))) := by
    have hne3 := effectiveFirst_ne_st3 (hno3 0 (by omega))
    cases hc : effectiveFirst (v10ColState C r 1) <;> simp_all [frozenInit, V10ColState.is3, Cap2CntInv]
  have hinit_ag : -1 ≤ (frozenInit (effectiveFirst (v10ColState C r 1))).age := by
    simp [frozenInit]
  have htr_all : ∀ k < L,
      (v10RawBranch C r k, v10EffectiveState C r 2 (k + 1)) ∈
        frozenTransitions 2 (v10EffectiveState C r 2 k) (k + 2) (v10ColState C r (k + 2)) :=
    fun k hk => v10_effective_transition_of_total hS (by omega) (htot_all k (by omega))
      (htot_all (k + 1) (by omega)) (hguard_all k hk)
  let sF := frozenNormalize 2 (frozenAdvance (v10EffectiveState C r 2 n) (n + 2)
    (effectiveLast (v10ColState C r (n + 2))) (frozenFinishBranch (v10EffectiveState C r 2 n) (v10RawBranch C r n)))
  obtain ⟨auxSeq, haux_zero, haux_succ⟩ : ∃ auxSeq : ℕ → ℕ, auxSeq 0 = 0 ∧
      ∀ k, auxSeq (k + 1) =
        if k < n then
          ch2A_nextAux k (v10EffectiveState C r 2 k) (v10EffectiveState C r 2 (k + 1))
            (v10ColState C r (k + 2)) (v10RawBranch C r k) (auxSeq k)
        else
          ch2A_nextAux n (v10EffectiveState C r 2 n) sF
            (effectiveLast (v10ColState C r (n + 2)))
            (frozenFinishBranch (v10EffectiveState C r 2 n) (v10RawBranch C r n)) (auxSeq k) :=
    ⟨Nat.rec 0 fun k acc =>
      if k < n then
        ch2A_nextAux k (v10EffectiveState C r 2 k) (v10EffectiveState C r 2 (k + 1))
          (v10ColState C r (k + 2)) (v10RawBranch C r k) acc
      else
        ch2A_nextAux n (v10EffectiveState C r 2 n) sF
          (effectiveLast (v10ColState C r (n + 2)))
          (frozenFinishBranch (v10EffectiveState C r 2 n) (v10RawBranch C r n)) acc,
      rfl, fun _ => rfl⟩
  let ctrl : ℕ → ℕ := fun k =>
    if k ≤ n then ch2A_ctrl k (v10EffectiveState C r 2 k) (auxSeq k)
    else ch2A_ctrl L sF (auxSeq L)
  have hinv : ∀ k ≤ n, ch2A_ctrl k (v10EffectiveState C r 2 k) (auxSeq k) < ch2A_N ∧
      (Cap2CntInv (v10EffectiveState C r 2 k) ∧ -1 ≤ (v10EffectiveState C r 2 k).age ∧ auxSeq k < 3) := by
    intro k hk; induction k with
    | zero =>
      rw [haux_zero, v10_effective_init_eq (htot_all 0 (by omega))]
      exact ⟨hinit2.1, hinit_cnt, hinit_ag, by omega⟩
    | succ j ih =>
      obtain ⟨hlt, hcnt, hag, hax⟩ := ih (by omega)
      have hst := ch2A_step_mem hlt (hno3 (j + 1) (by omega)) hcnt hag hax (htr_all j (by omega))
      have hax_eq : auxSeq (j + 1) = ch2A_nextAux j (v10EffectiveState C r 2 j)
          (v10EffectiveState C r 2 (j + 1)) (v10ColState C r (j + 2)) (v10RawBranch C r j) (auxSeq j) := by
        rw [haux_succ]; simp only [show j < n by omega, ↓reduceIte]
      rw [hax_eq]; exact ⟨hst.1, hst.2.1⟩
  have hfin_eq_L : v10EffectiveState C r 2 L =
      frozenNormalize 2 (frozenAdvance (v10EffectiveState C r 2 n) (n + 2)
        (v10ColState C r (n + 2)) (v10RawBranch C r n)) := by
    have htr_n := htr_all n (by omega)
    unfold frozenTransitions at htr_n; split_ifs at htr_n
    · simp only [List.mem_map, List.mem_filter] at htr_n
      obtain ⟨b0, _, hp⟩ := htr_n; obtain ⟨rfl, hs⟩ := Prod.mk.inj hp
      rw [hL_eq]; exact hs.symm
    · simp at htr_n
  have hfin_raw : (v10RawBranch C r n, frozenNormalize 2 (frozenAdvance (v10EffectiveState C r 2 n) (n + 2)
      (v10ColState C r (n + 2)) (v10RawBranch C r n))) ∈
      frozenTransitions 2 (v10EffectiveState C r 2 n) (n + 2) (v10ColState C r (n + 2)) := by
    rw [← hfin_eq_L, hL_eq]; exact htr_all n (by omega)
  have hfin_props := finish_last_state_props hfin_raw
  obtain ⟨hlt_n, hcnt_n, hag_n, hax_n⟩ := hinv n le_rfl
  have hfin_step := ch2A_step_mem hlt_n (effectiveLast_ne_st3 (hno3 (n + 1) (by omega)))
    hcnt_n hag_n hax_n hfin_props.1
  have hax_L_eq : auxSeq L = ch2A_nextAux n (v10EffectiveState C r 2 n) sF
      (effectiveLast (v10ColState C r (n + 2)))
      (frozenFinishBranch (v10EffectiveState C r 2 n) (v10RawBranch C r n)) (auxSeq n) := by
    rw [hL_eq, haux_succ]; simp only [lt_self_iff_false, ↓reduceIte]
  have hno60_of_tot1 : ∀ k ≤ L, (v10RawState C r k).total ≤ 1 → (v10RawState C r k).has60 = false := by
    intro k hk hle
    unfold FrozenState.total runDefect at hle
    cases h : (v10RawState C r k).has60
    · rfl
    · simp [h] at hle; omega
  have hz0_raw : (v10RawState C r 0).total = 0 := by
    have hne3 := hno3 0 (by omega)
    cases hc : v10ColState C r 1 <;>
      first | exact absurd hc hne3 | simp [v10RawState, frozenInit, FrozenState.total, runDefect, hc, V10ColState.is3]
  have hage_linear_tot1 : ∀ k₁ k₂, k₁ < k₂ → k₂ ≤ L →
      (v10RawState C r k₁).total = 0 → (v10RawState C r (k₁ + 1)).total = 1 →
      (v10RawState C r k₂).total = 1 → IsPipe2Step C r k₁ →
      (v10RawState C r k₂).age = min 3 ((k₂ - (k₁ + 1) : ℕ) : ℤ) := by
    intro k₁ k₂ hk12 hk2L h0 h1 h1_end hp2
    have hage0 := (hp2.age_zero hS (by omega)).1
    have hind : ∀ m, k₁ + 1 ≤ m → m ≤ k₂ → (v10RawState C r m).age = min 3 ((m - (k₁ + 1) : ℕ) : ℤ) := by
      intro m hlo hhi
      induction hlo with
      | refl => simpa using hage0
      | @step j hle ih =>
        have hj_lo : k₁ + 1 ≤ j := hle
        have hj_hi : j + 1 ≤ k₂ := hhi
        have hj1 : (v10RawState C r j).total = 1 := by
          have hlo1 := v10RawState_total_mono hS hj_lo (show j + 3 ≤ intLen C r by omega)
          have hhi1 := v10RawState_total_mono hS (show j ≤ k₂ by omega) (show k₂ + 3 ≤ intLen C r by omega)
          omega
        have hj1' : (v10RawState C r (j + 1)).total = 1 := by
          have hlo1 := v10RawState_total_mono hS (show k₁ + 1 ≤ j + 1 by omega) (show (j + 1) + 3 ≤ intLen C r by omega)
          have hhi1 := v10RawState_total_mono hS hj_hi (show k₂ + 3 ≤ intLen C r by omega)
          omega
        have hstep := v10_raw_same_total_age_step hS (show j + 4 ≤ intLen C r by omega)
          (hno3 (j + 1) (by omega)) (by rw [v10RawState_prev j]; exact hno3 j (by omega))
          (by omega) (by omega) (hno60_of_tot1 j (by omega) (by omega))
          (clean_v10_raw_branch_set60_false_of_le1 hS (show j + 4 ≤ intLen C r by omega) (by omega))
        have hih := ih (by omega)
        change (v10RawState C r (j + 1)).age = min 3 (((j + 1) - (k₁ + 1) : ℕ) : ℤ)
        rw [hstep, hih]; omega
    exact hind k₂ (by omega) le_rfl
  have hage_linear_tot2 : ∀ k₂ m, k₂ + 1 ≤ m → m ≤ L →
      (v10RawState C r k₂).total = 1 → (v10RawState C r (k₂ + 1)).total = 2 →
      IsPipe2Step C r k₂ →
      (v10RawState C r m).age = min 3 ((m - (k₂ + 1) : ℕ) : ℤ) := by
    intro k₂ m hlo hhi h1 h2 hp2
    have hage0 := (hp2.age_zero hS (by omega)).1
    have hh6_k21 : (v10RawState C r (k₂ + 1)).has60 = false :=
      v10_raw_step_total_jump_of_pipe2 hS (by omega) hp2 (hno60_of_tot1 k₂ (by omega) (by omega))
    have hind : ∀ j, k₂ + 1 ≤ j → j ≤ m →
        (v10RawState C r j).age = min 3 ((j - (k₂ + 1) : ℕ) : ℤ) ∧ (v10RawState C r j).has60 = false := by
      intro j hlo' hhi'
      induction hlo' with
      | refl => exact ⟨by simpa using hage0, hh6_k21⟩
      | @step i hle ih =>
        have hi_lo : k₂ + 1 ≤ i := hle
        have hi_hi : i + 1 ≤ m := hhi'
        obtain ⟨hih_ag, hih_60⟩ := ih (by omega)
        have hi2 : (v10RawState C r i).total = 2 := by
          have hlo1 := v10RawState_total_mono hS hi_lo (show i + 3 ≤ intLen C r by omega)
          have hhi1 := htot_all i (by omega); omega
        have hi2' : (v10RawState C r (i + 1)).total = 2 := by
          have hlo1 := v10RawState_total_mono hS (show k₂ + 1 ≤ i + 1 by omega) (show (i + 1) + 3 ≤ intLen C r by omega)
          have hhi1 := htot_all (i + 1) (by omega); omega
        have hsum2 : (v10RawState C r i).rClosed + (v10RawState C r i).rTele = 2 := by
          unfold FrozenState.total runDefect at hi2; simp [hih_60] at hi2; omega
        have hno60_i : (v10RawBranch C r i).set60 = false := by
          by_cases hc0 : v10ColState C r (i + 2) = .st0
          · have hb := (v10RawBranch_spec hS (n := i) (by omega)).1
            rw [hc0] at hb
            unfold frozenBranches at hb; simp only [↓reduceIte, List.mem_singleton] at hb
            rw [hb]
          · have ha0 : (v10RawBranch C r i).addTele = 0 := by
              change (frozenAdvance (v10RawState C r i) (i + 2) (v10ColState C r (i + 2)) (v10RawBranch C r i)).total = 2 at hi2'
              unfold frozenAdvance FrozenState.total runDefect at hi2'
              simp only [hc0, ↓reduceIte] at hi2'
              have : (v10RawState C r i).rClosed + ((v10RawState C r i).rTele + (v10RawBranch C r i).addTele) ≤ 2 := by omega
              omega
            exact hguard_all i (by omega) hsum2 ha0
        have hh6_next : (v10RawState C r (i + 1)).has60 = false := by
          change (frozenAdvance (v10RawState C r i) (i + 2) (v10ColState C r (i + 2)) (v10RawBranch C r i)).has60 = false
          unfold frozenAdvance; simp [hih_60, hno60_i]
        have hstep := v10_raw_same_total_age_step hS (show i + 4 ≤ intLen C r by omega)
          (hno3 (i + 1) (by omega)) (by rw [v10RawState_prev i]; exact hno3 i (by omega))
          (by omega) (by omega) hih_60 hno60_i
        change (v10RawState C r (i + 1)).age = min 3 (((i + 1) - (k₂ + 1) : ℕ) : ℤ) ∧ (v10RawState C r (i + 1)).has60 = false
        exact ⟨by rw [hstep, hih_ag]; omega, hh6_next⟩
    exact (hind m hlo le_rfl).1
  have haux_spec : ∀ k ≤ L,
      ((v10RawState C r k).total = 0 → auxSeq k = 0) ∧
      ((v10RawState C r k).total = 1 →
        (1 ≤ auxSeq k ↔ ∃ k₁ < k, (v10RawState C r k₁).total = 0 ∧ (v10RawState C r (k₁ + 1)).total = 1 ∧ IsPipe2Step C r k₁) ∧
        (auxSeq k = 2 ↔ ∃ k₁ < k, (v10RawState C r k₁).total = 0 ∧ (v10RawState C r (k₁ + 1)).total = 1 ∧ IsPipe2Step C r k₁ ∧ k₁ = 1 ∧ v10ColState C r 1 = .st2)) ∧
      ((v10RawState C r k).total = 2 →
        (auxSeq k ≠ 0 ↔ ∃ k₁ k₂, k₁ + 3 ≤ k₂ ∧ k₂ < k ∧
          (v10RawState C r k₁).total = 0 ∧ (v10RawState C r (k₁ + 1)).total = 1 ∧
          (v10RawState C r k₂).total = 1 ∧ (v10RawState C r (k₂ + 1)).total = 2 ∧
          IsPipe2Step C r k₁ ∧ IsPipe2Step C r k₂) ∧
        (auxSeq k = 2 ↔ ∃ k₁ k₂, k₁ + 3 ≤ k₂ ∧ k₂ < k ∧
          (v10RawState C r k₁).total = 0 ∧ (v10RawState C r (k₁ + 1)).total = 1 ∧
          (v10RawState C r k₂).total = 1 ∧ (v10RawState C r (k₂ + 1)).total = 2 ∧
          IsPipe2Step C r k₁ ∧ IsPipe2Step C r k₂ ∧ k₁ = 1 ∧ v10ColState C r 1 = .st2)) := by
    intro k hk; induction k with
    | zero =>
      rw [haux_zero]
      exact ⟨fun _ => rfl, fun h1 => by omega, fun h2 => by omega⟩
    | succ j ih =>
      obtain ⟨ih0, ih1, ih2⟩ := ih (by omega)
      have htot_j : (v10EffectiveState C r 2 j).total = (v10RawState C r j).total :=
        v10_effective_state_total (htot_all j (by omega))
      have hage_j : (v10EffectiveState C r 2 j).age = (v10RawState C r j).age :=
        (v10_effective_state_fields (C := C) (r := r) 2 j).2.2.1
      have hlb_j : (v10EffectiveState C r 2 j).leftBusy = (v10RawState C r j).leftBusy :=
        (v10_effective_state_fields (C := C) (r := r) 2 j).1
      set bP2 : Bool := decide ((v10EffectiveState C r 2 j).prev = .st2) &&
        decide ((if j < n then v10ColState C r (j + 2) else effectiveLast (v10ColState C r (j + 2))) = .st2) &&
        decide ((if j < n then v10RawBranch C r j else frozenFinishBranch (v10EffectiveState C r 2 j) (v10RawBranch C r j)).budget = .absent) &&
        decide ((v10EffectiveState C r 2 j).inOneX.val = 0)
      have hstep_aux : auxSeq (j + 1) =
          if (v10RawState C r (j + 1)).total = 0 then 0
          else if (v10RawState C r (j + 1)).total = 1 then
            if (v10RawState C r j).total = 0 then (if bP2 = true then (if j = 1 ∧ !(v10RawState C r j).leftBusy then 2 else 1) else 0) else auxSeq j
          else
            if (v10RawState C r j).total = 1 then
              (if 1 ≤ auxSeq j ∧ bP2 = true ∧ 2 ≤ (v10RawState C r j).age then (if auxSeq j = 2 then 2 else 1) else 0)
            else if (v10RawState C r j).total = 2 then auxSeq j else 0 := by
        rw [haux_succ]
        by_cases hjn : j < n
        · have h1 := v10_effective_state_total (C := C) (r := r) (cap := 2) (htot_all (j + 1) (by omega))
          dsimp only [bP2]
          simp only [hjn, ↓reduceIte, ch2A_nextAux, htot_j, h1, hage_j, hlb_j]
        · have hj_eq : j = n := by omega
          subst hj_eq
          have h1 : sF.total = (v10RawState C r (n + 1)).total := by
            rw [hfin_props.2.1, ← hfin_eq_L, hL_eq]
            exact v10_effective_state_total (htot_all (n + 1) (by omega))
          dsimp only [bP2]
          simp only [lt_self_iff_false, ↓reduceIte, ch2A_nextAux, htot_j, h1, hage_j, hlb_j]
      have hp2_j : bP2 = true ↔ IsPipe2Step C r j :=
        v10_isPipe2_iff_bool (C := C) (r := r) (cap := 2) (k := j)
          (if j < n then v10ColState C r (j + 2) else effectiveLast (v10ColState C r (j + 2)))
          (if j < n then v10RawBranch C r j else frozenFinishBranch (v10EffectiveState C r 2 j) (v10RawBranch C r j))
          (by split_ifs <;> simp) (by split_ifs <;> simp) (v10RawBranch_spec hS (by omega)).1
      refine ⟨fun h0 => by rw [hstep_aux]; simp [h0], fun h1 => ?_, fun h2 => ?_⟩
      · rw [hstep_aux]; simp only [h1, one_ne_zero, ↓reduceIte]
        by_cases hj0 : (v10RawState C r j).total = 0
        · simp only [hj0, ↓reduceIte]
          have hunique : ∀ k₁ < j + 1, (v10RawState C r k₁).total = 0 → (v10RawState C r (k₁ + 1)).total = 1 → k₁ = j := by
            intro k₁ hk1 h0k h1k; by_contra hne
            have := v10RawState_total_mono hS (show k₁ + 1 ≤ j by omega) (show j + 3 ≤ intLen C r by omega); omega
          constructor
          · by_cases hp : IsPipe2Step C r j
            · rw [hp2_j.mpr hp]; simp only [↓reduceIte]
              exact ⟨fun _ => ⟨j, Nat.lt_succ_self _, hj0, h1, hp⟩, fun _ => by split_ifs <;> omega⟩
            · have hpf : bP2 = false := by
                cases hb : bP2; rfl; exact absurd (hp2_j.mp hb) hp
              rw [hpf]; simp only [Bool.false_eq_true, ↓reduceIte]
              exact ⟨fun h => by omega, fun ⟨k₁, hk1, h0k, h1k, hpk⟩ => absurd (hunique k₁ hk1 h0k h1k ▸ hpk) hp⟩
          · by_cases hp : IsPipe2Step C r j
            · rw [hp2_j.mpr hp]; simp only [↓reduceIte]
              by_cases hj1 : j = 1
              · subst hj1
                have hlb1 : (!(v10RawState C r 1).leftBusy) = true ↔ v10ColState C r 1 = .st2 := by
                  rw [v10_raw_branch_at_k0_busy hS (by omega) hj0 (hno3 0 (by omega)) (hno3 1 (by omega))]
                  cases v10ColState C r 1 <;> decide
                simp only [true_and]
                constructor
                · intro h2v
                  have hlt : (!(v10RawState C r 1).leftBusy) = true := by split_ifs at h2v with h; exact h; omega
                  exact ⟨1, by omega, hj0, h1, hp, rfl, hlb1.mp hlt⟩
                · rintro ⟨k₁, hk1, h0k, h1k, _, rfl, hc1⟩
                  have hlt := hlb1.mpr hc1
                  simp [hlt]
              · simp only [hj1, false_and, ↓reduceIte]
                exact ⟨fun h => by omega, fun ⟨k₁, hk1, h0k, h1k, _, hk1_eq, _⟩ => absurd (hunique k₁ hk1 h0k h1k ▸ hk1_eq) hj1⟩
            · have hpf : bP2 = false := by
                cases hb : bP2; rfl; exact absurd (hp2_j.mp hb) hp
              rw [hpf]; simp only [Bool.false_eq_true, ↓reduceIte]
              exact ⟨fun h => by omega, fun ⟨k₁, hk1, h0k, h1k, hpk, _, _⟩ => absurd (hunique k₁ hk1 h0k h1k ▸ hpk) hp⟩
        · have hj1 : (v10RawState C r j).total = 1 := by
            have hmon := v10RawState_total_mono hS (show j ≤ j + 1 by omega) (show (j + 1) + 3 ≤ intLen C r by omega)
            omega
          simp only [hj0, ↓reduceIte]
          obtain ⟨ih1a, ih1b⟩ := ih1 hj1
          rw [ih1a, ih1b]
          constructor
          · constructor
            · rintro ⟨k₁, hk1, h0k, h1k, hp⟩; exact ⟨k₁, by omega, h0k, h1k, hp⟩
            · rintro ⟨k₁, hk1, h0k, h1k, hp⟩
              have hne : k₁ ≠ j := fun h => hj0 (h ▸ h0k)
              exact ⟨k₁, by omega, h0k, h1k, hp⟩
          · constructor
            · rintro ⟨k₁, hk1, h0k, h1k, hp, e1, e2⟩; exact ⟨k₁, by omega, h0k, h1k, hp, e1, e2⟩
            · rintro ⟨k₁, hk1, h0k, h1k, hp, e1, e2⟩
              have hne : k₁ ≠ j := fun h => hj0 (h ▸ h0k)
              exact ⟨k₁, by omega, h0k, h1k, hp, e1, e2⟩
      · rw [hstep_aux]; simp only [h2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
        by_cases hj1 : (v10RawState C r j).total = 1
        · simp only [hj1, ↓reduceIte]
          obtain ⟨ih1a, ih1b⟩ := ih1 hj1
          have hunique2 : ∀ k₂ < j + 1, (v10RawState C r k₂).total = 1 → (v10RawState C r (k₂ + 1)).total = 2 → k₂ = j := by
            intro k₂ hk2 h1k h2k; by_contra hne
            have := v10RawState_total_mono hS (show k₂ + 1 ≤ j by omega) (show j + 3 ≤ intLen C r by omega); omega
          constructor
          · constructor
            · intro hnz
              have hcond : 1 ≤ auxSeq j ∧ bP2 = true ∧ 2 ≤ (v10RawState C r j).age := by
                by_contra hnc; rw [ite_eq_right hnc] at hnz; exact hnz rfl
              obtain ⟨k₁, hk1, h0k, h1k, hp1⟩ := ih1a.mp hcond.1
              have hp2 := hp2_j.mp hcond.2.1
              have hag := hage_linear_tot1 k₁ j hk1 (by omega) h0k h1k hj1 hp1
              exact ⟨k₁, j, by omega, Nat.lt_succ_self _, h0k, h1k, hj1, h2, hp1, hp2⟩
            · rintro ⟨k₁, k₂, h12, hk2, h0k, h1k, h1k2, h2k2, hp1, hp2⟩
              have hk2_eq := hunique2 k₂ hk2 h1k2 h2k2; subst hk2_eq
              have hax1 := ih1a.mpr ⟨k₁, by omega, h0k, h1k, hp1⟩
              have hag := hage_linear_tot1 k₁ k₂ (by omega) (by omega) h0k h1k hj1 hp1
              have hcond : 1 ≤ auxSeq k₂ ∧ bP2 = true ∧ 2 ≤ (v10RawState C r k₂).age :=
                ⟨hax1, hp2_j.mpr hp2, by rw [hag]; omega⟩
              rw [ite_eq_left hcond]; split_ifs <;> decide
          · constructor
            · intro heq2
              have hcond : 1 ≤ auxSeq j ∧ bP2 = true ∧ 2 ≤ (v10RawState C r j).age := by
                by_contra hnc; rw [ite_eq_right hnc] at heq2; cases heq2
              rw [ite_eq_left hcond] at heq2
              have hax2 : auxSeq j = 2 := by split_ifs at heq2 with h; exact h; cases heq2
              obtain ⟨k₁, hk1, h0k, h1k, hp1, e1, e2⟩ := ih1b.mp hax2
              have hp2 := hp2_j.mp hcond.2.1
              have hag := hage_linear_tot1 k₁ j hk1 (by omega) h0k h1k hj1 hp1
              exact ⟨k₁, j, by omega, Nat.lt_succ_self _, h0k, h1k, hj1, h2, hp1, hp2, e1, e2⟩
            · rintro ⟨k₁, k₂, h12, hk2, h0k, h1k, h1k2, h2k2, hp1, hp2, e1, e2⟩
              have hk2_eq := hunique2 k₂ hk2 h1k2 h2k2; subst hk2_eq
              have hax2 := ih1b.mpr ⟨k₁, by omega, h0k, h1k, hp1, e1, e2⟩
              have hag := hage_linear_tot1 k₁ k₂ (by omega) (by omega) h0k h1k hj1 hp1
              have hcond : 1 ≤ auxSeq k₂ ∧ bP2 = true ∧ 2 ≤ (v10RawState C r k₂).age :=
                ⟨by omega, hp2_j.mpr hp2, by rw [hag]; omega⟩
              rw [ite_eq_left hcond, ite_eq_left hax2]
        · simp only [hj1, ↓reduceIte]
          by_cases hj0 : (v10RawState C r j).total = 0
          · simp only [hj0, show (0 : ℕ) ≠ 2 by decide, ↓reduceIte]
            constructor
            · exact ⟨(fun h => absurd rfl h), (fun ⟨k₁, k₂, h12, hk2, _, _, h1k2, _, _, _⟩ => by
                have := v10RawState_total_mono hS (show k₂ ≤ j by omega) (show j + 3 ≤ intLen C r by omega); omega)⟩
            · exact ⟨(fun h => by cases h), (fun ⟨k₁, k₂, h12, hk2, _, _, h1k2, _, _, _, _, _⟩ => by
                have := v10RawState_total_mono hS (show k₂ ≤ j by omega) (show j + 3 ≤ intLen C r by omega); omega)⟩
          · have hj2 : (v10RawState C r j).total = 2 := by have := htot_all j (by omega); omega
            simp only [hj2, ↓reduceIte]
            obtain ⟨ih2a, ih2b⟩ := ih2 hj2
            rw [ih2a, ih2b]
            constructor
            · constructor
              · rintro ⟨k₁, k₂, h12, hk2, a, b, c, d, e, f⟩; exact ⟨k₁, k₂, h12, by omega, a, b, c, d, e, f⟩
              · rintro ⟨k₁, k₂, h12, hk2, a, b, c, d, e, f⟩
                have hne : k₂ ≠ j := fun h => by rw [h] at c; omega
                exact ⟨k₁, k₂, h12, by omega, a, b, c, d, e, f⟩
            · constructor
              · rintro ⟨k₁, k₂, h12, hk2, a, b, c, d, e, f, g, h⟩; exact ⟨k₁, k₂, h12, by omega, a, b, c, d, e, f, g, h⟩
              · rintro ⟨k₁, k₂, h12, hk2, a, b, c, d, e, f, g, h⟩
                have hne : k₂ ≠ j := fun h => by rw [h] at c; omega
                exact ⟨k₁, k₂, h12, by omega, a, b, c, d, e, f, g, h⟩
  have htot_sF : sF.total = (v10RawState C r L).total := by
    rw [hfin_props.2.1, ← hfin_eq_L]; exact v10_effective_state_total (htot_all L le_rfl)
  have hfl_L := v10_effective_state_flanks (C := C) (r := r) (cap := 2) (n := L) (cols := L + 1) (htot_all L le_rfl)
  have hlf_sF : (!sF.leftBusy) = (v10RawState C r L).leftFree (intLen C r - 2) := by
    have h1 : (v10RawState C r L).leftFree (intLen C r - 2) = !(v10RawState C r L).leftBusy := by
      unfold FrozenState.leftFree; simp [show 2 ≤ intLen C r - 2 by omega]
    rw [h1, hfin_props.2.2.1, ← hfin_eq_L, (v10_effective_state_fields (C := C) (r := r) 2 L).1]
  have hrf_sF : (decide (sF.prev = .st2) && (decide (sF.total = 0) || decide (2 ≤ sF.age))) =
      (v10RawState C r L).rightFree (intLen C r - 2) := by
    have hcols : intLen C r - 2 = L + 1 := by omega
    rw [hcols, ← hfl_L.2, hfin_eq_L]
    unfold FrozenState.rightFree
    rw [decide_eq_true (show 2 ≤ L + 1 by omega), Bool.true_and, decide_eq_decide.mpr hfin_props.2.2.2.2.1,
      hfin_props.2.1, hfin_props.2.2.2.1]
  have hage_sF : sF.age = (v10RawState C r L).age := by
    rw [hfin_props.2.2.2.1, ← hfin_eq_L]; exact (v10_effective_state_fields (C := C) (r := r) 2 L).2.2.1
  have hprev2_sF : sF.prev = .st2 ↔ v10ColState C r (intLen C r - 2) = .st2 := by
    rw [hfin_props.2.2.2.2.1, ← hfin_eq_L, (v10_effective_state_fields (C := C) (r := r) 2 L).2.2.2.2.2,
      v10RawState_prev L, show L + 1 = intLen C r - 2 by omega]
  have hcls_eq : cls = ch2A_clsOf L sF (auxSeq L) := by
    unfold ch2A_clsOf; dsimp only
    have hprev2_dec : decide (sF.prev = .st2) = decide (v10ColState C r (intLen C r - 2) = .st2) :=
      decide_eq_decide.mpr hprev2_sF
    rw [hrf_sF, hlf_sF, htot_sF, hage_sF, hprev2_dec]
    have hd2b_iff : (v10RawState C r L).total = 2 →
        (auxSeq L ≠ 0 ↔ ∃ k₁ k₂, V10Ch2AD2b C r k₁ k₂) ∧
        (auxSeq L = 2 ↔ ∃ k₁ k₂, V10Ch2AD2b C r k₁ k₂ ∧ k₁ = 1 ∧ v10ColState C r 1 = .st2) := fun ht2 => by
      obtain ⟨ha, hb⟩ := (haux_spec L le_rfl).2.2 ht2
      refine ⟨ha.trans ⟨fun ⟨k₁, k₂, h12, hk2, a, b, c, d, e, f⟩ => ⟨k₁, k₂, h12, by omega, a, b, c, d, e, f⟩,
        fun ⟨k₁, k₂, h12, hk2, a, b, c, d, e, f⟩ => ⟨k₁, k₂, h12, by omega, a, b, c, d, e, f⟩⟩,
        hb.trans ⟨fun ⟨k₁, k₂, h12, hk2, a, b, c, d, e, f, g, h⟩ => ⟨k₁, k₂, ⟨h12, by omega, a, b, c, d, e, f⟩, g, h⟩,
          fun ⟨k₁, k₂, ⟨h12, hk2, a, b, c, d, e, f⟩, g, h⟩ => ⟨k₁, k₂, h12, by omega, a, b, c, d, e, f, g, h⟩⟩⟩
    have huniq_d2b : ∀ {k₁ k₂ k₁' k₂'}, V10Ch2AD2b C r k₁ k₂ → V10Ch2AD2b C r k₁' k₂' → k₁ = k₁' ∧ k₂ = k₂' := by
      intro a1 a2 b1 b2 ha hb
      obtain ⟨ha12, ha2L, ha0, ha1, ha1', ha2', _, _⟩ := ha
      obtain ⟨hb12, hb2L, hb0, hb1, hb1', hb2', _, _⟩ := hb
      constructor
      · by_contra hne; rcases lt_or_gt_of_ne hne with h | h
        · have hmon := v10RawState_total_mono hS (show a1 + 1 ≤ b1 by omega) (show b1 + 3 ≤ intLen C r by omega); omega
        · have hmon := v10RawState_total_mono hS (show b1 + 1 ≤ a1 by omega) (show a1 + 3 ≤ intLen C r by omega); omega
      · by_contra hne; rcases lt_or_gt_of_ne hne with h | h
        · have hmon := v10RawState_total_mono hS (show a2 + 1 ≤ b2 by omega) (show b2 + 3 ≤ intLen C r by omega); omega
        · have hmon := v10RawState_total_mono hS (show b2 + 1 ≤ a2 by omega) (show a2 + 3 ≤ intLen C r by omega); omega
    have hisR1_iff : ∀ {k₁ k₂}, V10Ch2AD2b C r k₁ k₂ →
        ((decide (2 ≤ L) && decide ((v10RawState C r L).age = 1) && decide (v10ColState C r (intLen C r - 2) = .st2)) = true ↔
          5 ≤ intLen C r ∧ k₂ = intLen C r - 5 ∧ v10ColState C r (intLen C r - 2) = .st2) := by
      intro k₁ k₂ hd2b
      obtain ⟨_, hk2L, _, _, h1_2, h2_2, _, hp2_2⟩ := hd2b
      have hag := hage_linear_tot2 k₂ L (by omega) le_rfl h1_2 h2_2 hp2_2
      simp only [Bool.and_eq_true, decide_eq_true_eq, hag]
      constructor
      · rintro ⟨⟨h2L, hag1⟩, hst2⟩; exact ⟨by omega, by omega, hst2⟩
      · rintro ⟨h5, hk2e, hst2⟩; exact ⟨⟨by omega, by omega⟩, hst2⟩
    unfold Ch2AClsMatches at hcls; dsimp only at hcls
    rw [show v10RawState C r (intLen C r - 3) = v10RawState C r L from rfl] at hcls
    cases cls with
    | r01 =>
      have h1 : (v10RawState C r L).total = 1 := hcls.1
      simp [h1]
    | mid_ov1x =>
      obtain ⟨ht2, hlf, hrf, hnd⟩ := hcls
      have hax0 : auxSeq L = 0 := Classical.byContradiction fun hne => hnd ((hd2b_iff ht2).1.mp hne)
      simp [ht2, hax0, hlf, hrf]
    | R_ov1x =>
      obtain ⟨ht2, hlf, hrf, hnd⟩ := hcls
      have hax0 : auxSeq L = 0 := Classical.byContradiction fun hne => hnd ((hd2b_iff ht2).1.mp hne)
      simp [ht2, hax0, hlf, hrf]
    | L_ov1x =>
      obtain ⟨ht2, hlf, hrf, hnd⟩ := hcls
      have hax0 : auxSeq L = 0 := Classical.byContradiction fun hne => hnd ((hd2b_iff ht2).1.mp hne)
      simp [ht2, hax0, hlf, hrf]
    | LR_ov1x =>
      obtain ⟨ht2, hlf, hrf, hnd⟩ := hcls
      have hax0 : auxSeq L = 0 := Classical.byContradiction fun hne => hnd ((hd2b_iff ht2).1.mp hne)
      simp [ht2, hax0, hlf, hrf]
    | mid_d2b =>
      obtain ⟨ht2, hlf, hrf, hd⟩ := hcls
      have hax_nz : auxSeq L ≠ 0 := (hd2b_iff ht2).1.mpr hd
      simp [ht2, hax_nz, hlf, hrf]
    | R_d2b_1tau =>
      obtain ⟨ht2, hlf, hrf, k₁, k₂, hd, hr1⟩ := hcls
      have hax_nz : auxSeq L ≠ 0 := (hd2b_iff ht2).1.mpr ⟨k₁, k₂, hd⟩
      have hr1t := (hisR1_iff hd).mpr hr1
      simp [ht2, hax_nz, hlf, hrf, hr1t]
    | R_d2b_02tau =>
      obtain ⟨ht2, hlf, hrf, k₁, k₂, hd, hnr1⟩ := hcls
      have hax_nz : auxSeq L ≠ 0 := (hd2b_iff ht2).1.mpr ⟨k₁, k₂, hd⟩
      have hr1f : (decide (2 ≤ L) && decide ((v10RawState C r L).age = 1) && decide (v10ColState C r (intLen C r - 2) = .st2)) = false := by
        cases h : (decide (2 ≤ L) && decide ((v10RawState C r L).age = 1) && decide (v10ColState C r (intLen C r - 2) = .st2))
        · rfl
        · exact absurd ((hisR1_iff hd).mp h) hnr1
      simp [ht2, hax_nz, hlf, hrf, hr1f]
    | L_d2b_1tau =>
      obtain ⟨ht2, hlf, hrf, k₁, k₂, hd, hl1⟩ := hcls
      have hax2 : auxSeq L = 2 := (hd2b_iff ht2).2.mpr ⟨k₁, k₂, hd, hl1⟩
      simp [ht2, hax2, hlf, hrf]
    | L_d2b_02tau =>
      obtain ⟨ht2, hlf, hrf, k₁, k₂, hd, hnl1⟩ := hcls
      have hax_nz : auxSeq L ≠ 0 := (hd2b_iff ht2).1.mpr ⟨k₁, k₂, hd⟩
      have hax_ne2 : auxSeq L ≠ 2 := fun h2 => by
        obtain ⟨k₁', k₂', hd', hl1'⟩ := (hd2b_iff ht2).2.mp h2
        obtain ⟨rfl, rfl⟩ := huniq_d2b hd hd'; exact hnl1 hl1'
      simp [ht2, hax_nz, hax_ne2, hlf, hrf]
    | LR_d2b_TT =>
      obtain ⟨ht2, hlf, hrf, k₁, k₂, hd, hl1, hr1⟩ := hcls
      have hax2 : auxSeq L = 2 := (hd2b_iff ht2).2.mpr ⟨k₁, k₂, hd, hl1⟩
      have hr1t := (hisR1_iff hd).mpr hr1
      simp [ht2, hax2, hlf, hrf, hr1t]
    | LR_d2b_TF =>
      obtain ⟨ht2, hlf, hrf, k₁, k₂, hd, hl1, hnr1⟩ := hcls
      have hax2 : auxSeq L = 2 := (hd2b_iff ht2).2.mpr ⟨k₁, k₂, hd, hl1⟩
      have hr1f : (decide (2 ≤ L) && decide ((v10RawState C r L).age = 1) && decide (v10ColState C r (intLen C r - 2) = .st2)) = false := by
        cases h : (decide (2 ≤ L) && decide ((v10RawState C r L).age = 1) && decide (v10ColState C r (intLen C r - 2) = .st2))
        · rfl
        · exact absurd ((hisR1_iff hd).mp h) hnr1
      simp [ht2, hax2, hlf, hrf, hr1f]
    | LR_d2b_FT =>
      obtain ⟨ht2, hlf, hrf, k₁, k₂, hd, hnl1, hr1⟩ := hcls
      have hax_nz : auxSeq L ≠ 0 := (hd2b_iff ht2).1.mpr ⟨k₁, k₂, hd⟩
      have hax_ne2 : auxSeq L ≠ 2 := fun h2 => by
        obtain ⟨k₁', k₂', hd', hl1'⟩ := (hd2b_iff ht2).2.mp h2
        obtain ⟨rfl, rfl⟩ := huniq_d2b hd hd'; exact hnl1 hl1'
      have hr1t := (hisR1_iff hd).mpr hr1
      simp [ht2, hax_nz, hax_ne2, hlf, hrf, hr1t]
    | LR_d2b_FF =>
      obtain ⟨ht2, hlf, hrf, k₁, k₂, hd, hnl1, hnr1⟩ := hcls
      have hax_nz : auxSeq L ≠ 0 := (hd2b_iff ht2).1.mpr ⟨k₁, k₂, hd⟩
      have hax_ne2 : auxSeq L ≠ 2 := fun h2 => by
        obtain ⟨k₁', k₂', hd', hl1'⟩ := (hd2b_iff ht2).2.mp h2
        obtain ⟨rfl, rfl⟩ := huniq_d2b hd hd'; exact hnl1 hl1'
      have hr1f : (decide (2 ≤ L) && decide ((v10RawState C r L).age = 1) && decide (v10ColState C r (intLen C r - 2) = .st2)) = false := by
        cases h : (decide (2 ≤ L) && decide ((v10RawState C r L).age = 1) && decide (v10ColState C r (intLen C r - 2) = .st2))
        · rfl
        · exact absurd ((hisR1_iff hd).mp h) hnr1
      simp [ht2, hax_nz, hax_ne2, hlf, hrf, hr1f]

  have haux_lt : ∀ k ≤ L, auxSeq k < 3 := by
    intro k hk
    rcases Nat.lt_or_ge k (n + 1) with hlt | hge
    · exact (hinv k (by omega)).2.2.2
    · have hkL : k = L := by omega
      rw [hkL, hax_L_eq]; exact hfin_step.2.1.2.2
  exact ⟨auxSeq, haux_zero, haux_succ, haux_lt, hcls_eq⟩

end Ch2ACls

section Ch2AMach

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X} {r : Fin (numIntervals C)}

/-- A `set60` branch away from `.st3` is the `2!!` branch of a `(.st2, .st2)` pair. -/
lemma frozenBranches_set60 {s : FrozenState} {k : ℕ} {c : V10ColState} {b : FrozenBranch}
    (hb : b ∈ frozenBranches s k c) (hc3 : c ≠ .st3) (h6 : b.set60 = true) :
    s.prev = .st2 ∧ c = .st2 ∧ b.budget = .three := by
  by_cases h22 : s.prev = .st2 ∧ c = .st2
  · refine ⟨h22.1, h22.2, ?_⟩
    unfold frozenBranches at hb; dsimp only at hb
    simp only [h22.1, h22.2, reduceCtorEq, and_self, ↓reduceIte] at hb
    by_cases he0 : (frozenEntry s k .st2).add = 0
    · simp only [he0, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · simp at h6
      · simp at h6
      · rfl
    · simp only [he0, ↓reduceIte, List.append_nil, List.mem_singleton] at hb
      rw [hb] at h6; simp at h6
  · have := frozenBranches_non22_set60_false hc3 h22 hb
    rw [this] at h6; cases h6

/-- A geometric `set60` raw branch is a `2!!` step. -/
theorem set60_isTwoBang (hS : CleanStrip C r) {j : ℕ} (hj : j + 4 ≤ intLen C r)
    (hc3 : v10ColState C r (j + 2) ≠ .st3)
    (h6 : (v10RawBranch C r j).set60 = true) : IsTwoBangStep C r j := by
  obtain ⟨hbr, hbr_r⟩ := v10RawBranch_spec hS (n := j) hj
  obtain ⟨hp, hc2, hb3⟩ := frozenBranches_set60 hbr hc3 h6
  have hcol1 : v10ColState C r (j + 1) = .st2 := (v10RawState_prev j).symm.trans hp
  have hbud3 : (v10RouteAt C r (j + 1)).budget = .three := by
    rw [← hbr_r]; exact hb3
  unfold v10RouteAt at hbud3
  simp only [hcol1, hc2, and_self, ↓reduceIte] at hbud3
  by_cases hm : MergedAt C r (j + 1)
  · simp only [hm, ↓reduceIte] at hbud3
    by_cases hle2 : (mergedExternal C r (j + 1)).card ≤ 2
    · simp [hle2] at hbud3
    · have hle3 := mergedExternal_le_three hS (by omega : 1 ≤ j + 1) (by omega) hm
      exact ⟨by omega, hcol1, hc2, hm, by omega⟩
  · simp [hm] at hbud3

/-- Budget-`two` branches never touch the `atR` register. -/
lemma frozenBranches_two_atR {s : FrozenState} {k : ℕ} {c : V10ColState} {b : FrozenBranch}
    (hb : b ∈ frozenBranches s k c) (h2 : b.budget = .two) : b.atR.val = 0 := by
  unfold frozenBranches at hb; dsimp only at hb
  split_ifs at hb <;>
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
  all_goals rcases hb with rfl | rfl | rfl <;> first | rfl | (simp at h2)

lemma frozenEntry_busy_mono (s : FrozenState) (k : ℕ) (c : V10ColState)
    (h : s.leftBusy = true) : (frozenEntry s k c).busy = true := by
  unfold frozenEntry; dsimp only; split_ifs <;> simp [h]

/-- Left-busy is absorbing along frozen branches. -/
lemma frozenBranches_busy_mono {s : FrozenState} {k : ℕ} {c : V10ColState} {b : FrozenBranch}
    (hb : b ∈ frozenBranches s k c) (h : s.leftBusy = true) : b.busy = true := by
  have he := frozenEntry_busy_mono s k c h
  unfold frozenBranches at hb; dsimp only at hb
  split_ifs at hb <;>
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
  all_goals rcases hb with rfl | rfl | rfl <;> simp [he]

theorem raw_leftBusy_mono (hS : CleanStrip C r) {j₁ j₂ : ℕ} (h12 : j₁ ≤ j₂)
    (hend : j₂ + 3 ≤ intLen C r) (h : (v10RawState C r j₁).leftBusy = true) :
    (v10RawState C r j₂).leftBusy = true := by
  induction h12 with
  | refl => exact h
  | @step j hle ih =>
    have hb := (v10RawBranch_spec hS (n := j) (by omega)).1
    exact frozenBranches_busy_mono hb (ih (by omega))

/-- Saturated cap-2 normalisation commutes with a zero-increment advance. -/
lemma normalize_advance_sat (s : FrozenState) (k : ℕ) (c : V10ColState) (b : FrozenBranch)
    (hc : c ≠ .st0) (hsum : s.rClosed + s.rTele = 2) (ha : b.addTele = 0) :
    frozenNormalize 2 (frozenAdvance (frozenNormalize 2 s) k c b) =
      frozenNormalize 2 (frozenAdvance s k c b) := by
  obtain ⟨pp, p, mg, rq, rc, rt, h6, lb, ox, ag, ar⟩ := s
  simp only at hsum
  have hcases : (rc = 2 ∧ rt = 0) ∨ (rc = 1 ∧ rt = 1) ∨ (rc = 0 ∧ rt = 2) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [frozenNormalize, frozenAdvance, frozenNextOneX, hc, ha]

/-- A positive closed counter before a non-zero column was already a defect two steps earlier. -/
theorem raw_rClosed_pos_prev (hS : CleanStrip C r) {j : ℕ}
    (h3 : v10ColState C r 1 ≠ .st3) (hc1 : v10ColState C r (j + 1) ≠ .st0)
    (hpos : 0 < (v10RawState C r j).rClosed) :
    2 ≤ j ∧ 1 ≤ (v10RawState C r (j - 2)).total := by
  have h0 : (v10RawState C r 0).rClosed = 0 := rfl
  cases j with
  | zero => omega
  | succ i =>
    have h1 : (v10RawState C r (i + 1)).rClosed = (v10RawState C r i).rClosed := by
      rw [v10RawState_succ]; unfold frozenAdvance; simp [hc1]
    cases i with
    | zero => omega
    | succ m =>
      refine ⟨by omega, ?_⟩
      rw [h1, v10RawState_succ] at hpos
      unfold frozenAdvance at hpos; dsimp only at hpos
      change 1 ≤ (v10RawState C r m).total
      split_ifs at hpos
      · omega
      · unfold FrozenState.total; omega

end Ch2AMach

end Erdos1066.Lower19_72.OuterClassify
