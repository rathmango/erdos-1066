module

public import Erdos1066.Lower19_72_R31Short

@[expose] public section

open G3bRoute Erdos1066.Lower19_72
-- DirectClean lines 11–15
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
-- DirectClean lines 28–104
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
open Erdos1066.Lower19_72.OuterNodeSpec
open Erdos1066.Lower19_72.CertRuleTails
open Erdos1066.Lower19_72.OuterRuleSound
-- DirectClean lines 158–235
open G3b R30 Erdos1066.Lower19_72.OuterClassify
open Erdos1066.Lower19_72.CertRuleS3
open Erdos1066.Lower19_72.CertRuleFast
open Erdos1066.Lower19_72.OuterMntiM1Geom
open Erdos1066.Lower19_72.OuterCornerGeo
open Erdos1066.Lower19_72.OuterMergedTExec
open Erdos1066.Lower19_72.DPPeriodicity
set_option maxHeartbeats 3600000
set_option linter.unusedVariables false
attribute [local irreducible] s3_table s3L_gidOf s3R_gidOf s3_open6 s3_midNt poolLeBool
namespace Steps
noncomputable section
variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
  {I em : Fin (numIntervals C) → ℕ}
  {r0 r : Fin (numIntervals C)} {rule : RuleSpec}
  {t eid pid_in pid_out em_in em_out : ℕ} {is_first : Bool}
variable (X : ContextB C CertData.nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
local notation "cid" => v10DPCanon (rule.nodes[t]'X.ht)
variable {L4 R4 totL cls : ℕ}

def lclass (n a : ℕ) := if n = 359 ∨ n = 361 then 1 else if n = 353 ∧ a = 1 then 2 else 0

def ntOpen (i n a b : ℕ) (s : Bool) :=
  if n = 0 then s3_o6L0 i else s3_open6 i a b s

theorem qext {c : V10ColState} (h : c ≠ .st3) :
    (if c == .st1X then 1 else 0) = c.qExt := by
  cases c <;> first | rfl | exact (h rfl).elim

theorem stepNt (hr : r = cycShift (numIntervals_pos C) r0 t) (hs : cid ∈ S)
    {wA wB : Plane}
    (hfam : IntervalNodeFamily C r .mnti)
    (hD : intLen C r = L4 + R4 + 3) (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (d : MntiCornerData C r L4 wA wB)
    (hlfS : em_in = 1 → 2 ≤ L4 ∧ LFreeAt C r)
    (hrfS : em_out = 1 → 2 ≤ R4 ∧ RFreeAt C r (intLen C r - 3))
    (ha : totL ≤ 1) (hb : cls ≤ 2) (hab : ¬ (cls = 2 ∧ totL = 0))
    (hl0 : L4 = 0 → totL = 0 ∧ cls = 0)
    (hl : 1 ≤ L4 → ∃ ctxL : SubStripCtx C r 0 L4, MntiLeftCtx C r L4 wA ctxL ∧
      (ctxL.subConc 0 (L4+1) < 600*ddeg → ntLeft ctxL (s3_edgeIid.get eid) totL cls pid_in t em_in))
    (hr0 : R4 = 0 → totL = 1 ∧
      ((cid = 359 ∧ cls = 1) ∨ (cid = 353 ∧ cls = 2) ∨ (cid = 352 ∧ cls = 0)))
    (hr1 : 1 ≤ R4 → ∃ ctxR : SubStripCtx C r (L4+1) R4, MntiRightCtx C r L4 R4 wB ctxR ∧
      (ctxR.subConc 0 (R4+1) < 600*ddeg → ntRight ctxR (s3_edgeIid.get eid) totL cls pid_out em_out)) :
    StepGoal C CertData.nodeGeom r0 rule t pid_in pid_out em_in em_out := by
  classical
  subst hr
  obtain ⟨hi,ho,he⟩ := ends X hs
  obtain ⟨_,_,_,⟨P0,qa,h0,_,_,_,hzero⟩,_,_,_,_,hmid,hmid0,hbr,hclose,_⟩ :=
    s3_edge_sound X.heid X.hspec (isS hs)
  let i := s3_edgeIid.get eid
  let O := ntOpen i L4 totL cls
  intro F hcov hP hinv
  have hd := ddeg_pos
  have hT_56 : intTEff C (cycShift (numIntervals_pos C) r0 t) ≤ 5 * Real.pi / 6 :=
    intTEff_le_five_pi_div_six hT
  have hdeg_clean : ∀ j, 1 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) →
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4 := by
    cases hfam with
    | mnti _ _ _ _ hdeg4 _ =>
      intro j hj1 hj2; have h4 := hdeg4 ⟨j - 1, by omega⟩
      simpa only [show j - 1 + 1 = j by omega] using h4
  have htri : ∀ j < intLen C (cycShift (numIntervals_pos C) r0 t), j ≠ L4 + 1 →
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j) := by
    cases hfam with
    | mnti _ e _ _ _ hnt =>
      intro j hj hjne
      have he_eq : e.val = L4 + 1 := by
        by_contra hne
        exact absurd (hnt.2 ⟨L4 + 1, by omega⟩ (fun h => hne (congrArg Fin.val h).symm)) d.hnt
      have hne' : (⟨j, hj⟩ : Fin (intLen C (cycShift (numIntervals_pos C) r0 t))) ≠ e :=
        fun h => by have := congrArg Fin.val h; dsimp only at this; omega
      exact hnt.2 ⟨j, hj⟩ hne'
  have htriF : isTriEdge M.X C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) := by
    simpa only [← intVert_zero] using htri 0 (by omega) (by omega)
  have htriLast : isTriEdge M.X C (C.poly.prev (deg3Idx C
      (cycNext (numIntervals_pos C) (cycShift (numIntervals_pos C) r0 t)))) := by
    rw [intLastEdge_eq]
    exact htri (intLen C (cycShift (numIntervals_pos C) r0 t) - 1) (by omega) (by omega)
  have hcleanL : ∀ j < L4, CleanAt C (cycShift (numIntervals_pos C) r0 t) j := fun j hj =>
    ⟨hdeg_clean (j + 1) (by omega) (by omega), htri (j + 1) (by omega) (by omega),
      htri j (by omega) (by omega)⟩
  have hcleanR : ∀ j, 1 ≤ j → j ≤ R4 →
      CleanAt C (cycShift (numIntervals_pos C) r0 t) (L4 + 1 + j) := fun j hj1 hj2 =>
    ⟨hdeg_clean (L4 + 1 + j + 1) (by omega) (by omega),
     htri (L4 + 1 + j + 1) (by omega) (by omega), htri (L4 + 1 + j) (by omega) (by omega)⟩
  have hsum_le := mnti_subConc_sum_le hT_56 hD htriF htriLast d hcleanL hcleanR
  have hnm1 : (CertData.nodeGeom (rule.nodes[t]'X.ht)).isM1 = false := by
    by_contra h
    exact (X.hg.hm1_nt t X.ht (by simpa using h)).2.2 htriF
  have hhasT := X.hasT_of (nz hs) hnm1
  have hnmE : ¬ IsM1Edge C (cycShift (numIntervals_pos C) r0 t) := fun h => by
    have := h.1; omega
  have hnot_m1In := X.not_m1In hnm1 hinv
  have hLeft0 : L4 = 0 → ∀ P13, (poolGet pid_in).1 = .std P13 →
      poolLeBool DP6.leBool (O false)
        (poolFrontierToOpen6L0 (poolGet pid_in).2
          (poolPrepNonM1 (poolGet pid_in).2 true (t == 0) em_in P13)) = true := by
    intro hz P13 hp
    rw [h0] at hp
    have hp' : P0 = P13 := JuncPool.std.inj hp
    subst P13
    rw [X.hfirst] at hzero
    simp only [O,ntOpen,hz, ↓reduceIte,h0]
    exact hzero
  have hLeft1 : 1 ≤ L4 →
      ∃ (ctxL : SubStripCtx C (cycShift (numIntervals_pos C) r0 t) 0 L4) (T_L : FixPoolTable)
        (ctrlL : ℕ → ℕ),
        ctxL.subConc 0 (L4 + 1) < 600 * ddeg ∧
        MntiLeftCtx C (cycShift (numIntervals_pos C) r0 t) L4 wA ctxL ∧
        (em_in = 1 → t ≠ 0 → ctxL.subColState 0 = .st2 ∧ 2 ≤ L4) ∧
        (∀ P14, (poolGet pid_in).1 = JuncPool.m1 P14 → false = true →
          em_in = 2 ∧ (CertRule.poolGet pid_in).1 = .m1 P14 ∧
          IsM1Edge C (cycShift (numIntervals_pos C) r0 (t - 1)) ∧
          OuterM1Credits.m1Delta C (cycShift (numIntervals_pos C) r0 (t - 1)) ≤ Real.pi / 3 ∧
          ∃ sOpt : Option Plane,
            (∀ s, sOpt = some s → ∀ h0 : 0 < L4, s ∈ ctxL.U ⟨0, h0⟩) ∧
            (cornerUpperR_gen C (cycShift (numIntervals_pos C) r0 (t - 1)) \
              (match sOpt with | none => ∅ | some s => {s})).card ≤ 1) ∧
        T_L.closedOK = true ∧
        (∀ P13, (poolGet pid_in).1 = .std P13 →
          poolLeBool DP10.leBool (T_L.poolAt (ctrlL 0))
            (poolInitRunFromFrontier (poolGet pid_in).2 (poolGet pid_in).2
              (ctxL.subColState 0).hasL (ctxL.subColState 0).qExt
              (poolPrepNonM1 (poolGet pid_in).2 true (t == 0) em_in P13)) = true) ∧
        (∀ P14, (poolGet pid_in).1 = JuncPool.m1 P14 →
          poolLeBool DP10.leBool (T_L.poolAt (ctrlL 0))
            (poolInitRunFromM1 false (ctxL.subColState 0).hasL
              (decide (ctxL.subColState 0 = .st2)) (ctxL.subColState 0).qExt
              (if ctxL.subColState 0 = .st2 then 1 else 2) P14) = true) ∧
        (∀ k < L4 - 1,
          (ctrlL k, ctrlL (k + 1),
            (ctxL.subRawBranch k).params (ctxL.subRawState k) (ctxL.subColState (k + 1))) ∈
              T_L.edges) ∧
        poolLeBool DP6.leBool
          (O (ctxL.subColState (L4 - 1)).hasR)
          (poolExtractRunToOpen6 (decide (2 ≤ L4)) (ctxL.subRawState (L4 - 1)).prevPrev.hasR
            (ctxL.subColState (L4 - 1)).hasR (ctxL.subRawState (L4 - 1)).prev.hasL
            (ctxL.subRawState (L4 - 1)).merged (T_L.poolAt (ctrlL (L4 - 1)))) = true := by
    intro hL1
    obtain ⟨ctxL,hLctx,hbL⟩ := hl hL1
    have hsmallL : ctxL.subConc 0 (L4 + 1) < 600 * ddeg := by
      have heqL : ctxL.subConc 0 (L4 + 1) =
          (SubStripCtx.ofMntiLeft hT_56 hL1 d hcleanL).subConc 0 (L4 + 1) := by
        unfold SubStripCtx.subConc; apply Finset.sum_congr rfl; intro j _
        simp only [hLctx.1 j]; rfl
      have hnnR : 0 ≤ if hR : 1 ≤ R4 then
          (SubStripCtx.ofMntiRight hT_56 hR hD d hcleanR).subConc 0 (R4 + 1) else 0 := by
        split_ifs with hR; exact subStrip_subConc_nonneg _; exact le_rfl
      simp only [hL1, ↓reduceDIte] at hsum_le; push_cast at hT; linarith
    let p := ntLPath ctxL i pid_in t em_in
    refine ⟨ctxL,p.table,id,hsmallL,hLctx,fun h _ => leftShare ctxL hsmallL hLctx.2 (hlfS h),
      fun _ h => (noM1 hi h).elim,p.closed,?_,fun _ h => (noM1 hi h).elim,
      fun k hk => p.edge k hk,?_⟩
    · intro P13 hp
      rw [id_eq, startEq hi hp, p.atRun 0 (Nat.zero_le _)]
      exact initLPath X hs ctxL hL1 hsmallL
    · rw [id_eq,p.atRun (L4-1) (le_refl _)]
      unfold O ntOpen
      rw [ite_eq_right (by omega)]
      exact hbL hsmallL
  obtain ⟨L0,hL0eq,Fopen,hL0_sM,hI,hownO,hPO,hOpen_tR⟩ :=
    mnti_open_v2 X.hg X.hcf X.ht hnm1 hhasT d hdeg_clean htri hcov hP hinv hnot_m1In
      false O hLeft0 (fun _ _ h => (noM1 hi h).elim) hLeft1
  obtain ⟨_,hR0c,hR1c⟩ :=
    mnti_run_v2 X.hg X.hcf X.ht hnm1 hhasT hD d hL0eq hL0_sM hI hownO
      O hPO (fun h => hOpen_tR h) false false (fun h => by cases h) (fun h => by cases h)
      (s3_midNt i totL cls)
      (by
        intro rt aqL aw has_sL sa hz hsa _
        by_cases z : L4 = 0
        · obtain ⟨h1,h2⟩ := hl0 z
          have h3 := hz z
          have h4 : sa = false := by cases sa; rfl; simp [h3] at hsa
          simp only [O,ntOpen,z, ↓reduceIte,decide_true,h1,h2,h3,h4,Bool.false_eq_true, Nat.sub_zero]
          exact hmid0 aw aqL
        · simp only [O,ntOpen,ite_eq_right z,decide_eq_false z,Bool.false_eq_true, ↓reduceIte]
          exact hmid totL cls aw aqL has_sL sa ha hb hsa)
  by_cases z : R4 = 0
  · obtain ⟨hz,hcls⟩ := hr0 z
    have hem0 : em_out = 0 := he.resolve_right (fun h => by have := (hrfS h).1; omega)
    obtain ⟨G,hGcov,hGP,hGinv2⟩ := hR0c z
    subst em_out
    refine ⟨.std G, by rw [ho]; exact hGcov, ?_,
      winInv3V2_of_winInv3_std_ne1 (by decide) (winInv3_of_winInv2_em_ne1 (by decide) hGinv2)⟩
    rw [ho]
    rw [hz] at hGP
    exact SoundPool13.of_poolLeBool (hclose cls _ _ hcls) hGP
  · have hR1 : 1 ≤ R4 := by omega
    obtain ⟨ctxR,hRctx,hbR⟩ := hr1 hR1
    have hsmallR : ctxR.subConc 0 (R4 + 1) < 600 * ddeg := by
      have heqR : ctxR.subConc 0 (R4 + 1) =
          (SubStripCtx.ofMntiRight hT_56 hR1 hD d hcleanR).subConc 0 (R4 + 1) := by
        unfold SubStripCtx.subConc; apply Finset.sum_congr rfl; intro j _
        simp only [hRctx.1 j]; rfl
      have hnnL : 0 ≤ if hL : 1 ≤ L4 then
          (SubStripCtx.ofMntiLeft hT_56 hL d hcleanL).subConc 0 (L4 + 1) else 0 := by
        split_ifs with hL; exact subStrip_subConc_nonneg _; exact le_rfl
      simp only [hR1, ↓reduceDIte] at hsum_le; push_cast at hT; linarith
    have hcR0_3 := ctxR.sub_colState_ne_st3 hsmallR 0
    have hra : ∀ (dp : Decidable (∃ u, subLeftSlot ctxR false false 0 = some u ∧
        dist wB u = 1)), @decide _ dp = true → (ctxR.subColState 0).hasL = true := by
      intro dp h
      obtain ⟨u, hu, _⟩ := @of_decide_eq_true _ dp h
      have hi := sub_leftSlot_isSome ctxR false false (by omega : 0 < R4)
      rw [hu, subEffCol_false] at hi
      exact hi.symm
    let q := rightPath ctxR false ((s3_table i).poolAt (initialR totL cls (ctxR.subColState 0)))
    obtain ⟨anchor,nextBase,GR,hEsep,hWx,hRG,hWG,hown,hPG⟩ :=
      hR1c hR1 ctxR hsmallR hRctx q.table q.closed id
        (by
          intro ra eHi extWb
          rw [id_eq, q.atRun 0 (Nat.zero_le _)]
          have hh := (hbr totL cls (decide (dist wA wB = 1)) (decide (dist wB (ivQ C (cycShift (numIntervals_pos C) r0 t) (L4+2)) = 1)) ra (ctxR.subColState 0) ha hb hab hcR0_3 (hra _)).2.2
          rw [qext hcR0_3] at hh
          exact hh)
        (fun k hk => q.edge k hk)
    rw [id_eq,q.atRun (R4-1) (le_refl _)] at hPG
    have hcard : em_out = 1 → 2 ≤ R4 ∧ (ctxR.U ⟨R4 - 1, by omega⟩).card = 2 := by
      intro h
      refine ⟨(hrfS h).1, rightShare (u := wB) ctxR hsmallR (by omega) ?_ (hrfS h) _⟩
      exact hRctx.2
    specialize hbR hsmallR
    unfold ntRight exitBound at hbR
    exact mnti_exitB X hnm1 hnmE hR1 hD d ctxR hsmallR hRctx
      (hdeg_clean (L4+1+R4+1) (by omega) (by omega))
      (htri (L4+1+R4+1) (by omega) (by omega)) hEsep hWx hRG hWG hown hPG hcard ho
      (subEffRawState_false ctxR (R4-1)) (fun h => by rw [h] at hbR; exact hbR)
      (fun h => by rw [h] at hbR; exact hbR) (fun h => by omega)
