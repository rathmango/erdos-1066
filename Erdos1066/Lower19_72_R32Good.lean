module

public import Erdos1066.Lower19_72_R32Pipes

@[expose] public section

open G3bRoute Erdos1066.Lower19_72
set_option autoImplicit false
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
open G3b R30 Erdos1066.Lower19_72.OuterClassify
open Erdos1066.Lower19_72.CertRuleS3
open Erdos1066.Lower19_72.CertRuleFast
open Erdos1066.Lower19_72.OuterMntiM1Geom
open Erdos1066.Lower19_72.OuterCornerGeo
open Erdos1066.Lower19_72.OuterMergedTExec
open Erdos1066.Lower19_72.DPPeriodicity
namespace Steps
noncomputable section
variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
  {I em : Fin (numIntervals C) → ℕ}
  {r0 r : Fin (numIntervals C)} {rule : RuleSpec}
  {t eid pid_in pid_out em_in em_out : ℕ} {is_first : Bool}
namespace Corner
attribute [local irreducible] s3L_gidOf s3R_gidOf s3_gFS s3_gMeta s3_table s3_open6
variable {off N k a : ℕ}

def Good5 (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (n : ℕ) : Prop :=
  (IntervalNodeFamily C r .m5i ∧
    ∃ (L4 R4 : ℕ) (u5 : Plane) (ctxL : SubStripCtx C r 0 L4) (ctxR : SubStripCtx C r L4 R4) (lf rf : Bool),
      (n = 353 → NoZero ctxL) ∧ (n = 354 → NoZero ctxR) ∧
      1 ≤ L4 ∧ 1 ≤ R4 ∧ intLen C r = L4 + R4 + 2 ∧
      OuterV10CornerCompose.M5CornerData C r L4 u5 ∧ M5iSubCtx C r L4 R4 u5 ctxL ctxR ∧
      (ctxL.subRawState (L4 - 1)).total + (ctxR.subRawState (R4 - 1)).total = 1 ∧
      lf = (decide (2 ≤ L4) && (ctxL.subRawState (L4 - 1)).leftFree L4) ∧
      rf = (decide (3 ≤ R4) && (ctxR.subRawState (R4 - 1)).rightFree R4) ∧
      n ≠ 355 ∧
      ((n = 359 ∨ n = 361) ↔ lf = true) ∧
      ((n = 357 ∨ n = 361) ↔ rf = true) ∧
      ((n = 352 ∨ n = 353 ∨ n = 354) →
        lf = false ∧ rf = false ∧
        (n = 353 ↔ 4 ≤ L4 ∧ L1TauAt C r) ∧
        (n = 354 ↔ ¬ (4 ≤ L4 ∧ L1TauAt C r) ∧ 3 ≤ R4 ∧
          ctxR.SubIsPipe2Step (R4 - 3) ∧ RFreeAt C r (intLen C r - 3))) ∧
      (lf = true → 2 ≤ L4 ∧ LFreeAt C r) ∧
      (rf = true → 2 ≤ R4 ∧ RFreeAt C r (intLen C r - 3)))

def GoodNt (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (n : ℕ) : Prop :=
  (IntervalNodeFamily C r .mnti ∧
    ∃ (L4 R4 : ℕ) (wA wB : Plane) (totL totR : ℕ) (lf rf : Bool),
      (R4 = 2 → totL = 1 → rf = false) ∧
      intLen C r = L4 + R4 + 3 ∧ MntiCornerData C r L4 wA wB ∧
      totL + totR = 1 ∧
      (L4 = 0 → totL = 0 ∧ lf = false) ∧
      (1 ≤ L4 → ∃ ctxL : SubStripCtx C r 0 L4, MntiLeftCtx C r L4 wA ctxL ∧
        (n = 353 → NoZero ctxL) ∧
        (ctxL.subRawState (L4 - 1)).total = totL ∧
        lf = (decide (2 ≤ L4) && (ctxL.subRawState (L4 - 1)).leftFree L4)) ∧
      (R4 = 0 → totR = 0 ∧ rf = false) ∧
      (1 ≤ R4 → ∃ ctxR : SubStripCtx C r (L4 + 1) R4, MntiRightCtx C r L4 R4 wB ctxR ∧
        (n = 354 → NoZero ctxR) ∧
        (ctxR.subRawState (R4 - 1)).total = totR ∧
        rf = (decide (2 ≤ R4) && (ctxR.subRawState (R4 - 1)).rightFree R4)) ∧
      n ≠ 355 ∧
      ((n = 359 ∨ n = 361) ↔ lf = true) ∧
      ((n = 357 ∨ n = 361) ↔ rf = true) ∧
      ((n = 352 ∨ n = 353 ∨ n = 354) →
        lf = false ∧ rf = false ∧
        (n = 353 ↔ 4 ≤ L4 ∧ L1TauAt C r) ∧
        (n = 354 ↔ ¬ (4 ≤ L4 ∧ L1TauAt C r) ∧
          ∃ ctxR : SubStripCtx C r (L4 + 1) R4, MntiRightCtx C r L4 R4 wB ctxR ∧
            3 ≤ R4 ∧ ctxR.SubIsPipe2Step (R4 - 3) ∧ RFreeAt C r (intLen C r - 3))) ∧
      (lf = true → 2 ≤ L4 ∧ LFreeAt C r) ∧
      (rf = true → 2 ≤ R4 ∧ RFreeAt C r (intLen C r - 3)))

variable {L R n b : ℕ} {u v : Plane}

theorem geom5 (hfam : IntervalNodeFamily C r .m5i) (hl : 1 ≤ L) (hr : 1 ≤ R)
    (hD : intLen C r = L+R+2) (d : M5CornerData C r L u) :
    CleanAt C r 0 ∧ CleanAt C r (L+R) := by
  have hdeg_clean : ∀ j, 1 ≤ j → j < intLen C r → j ≠ L + 1 →
      (unitNbs M.X (ivP C r j)).card = 4 := by
    cases hfam with
    | m5i _ c _ _ h5 _ =>
      intro j hj1 hj2 hjne
      have hc_eq : c.val = L := by
        by_contra hne
        have h4 := h5.2 ⟨L, by omega⟩ (fun h => hne (congrArg Fin.val h).symm)
        change (unitNbs M.X (ivP C r (L + 1))).card = 4 at h4
        have h5' := d.hdeg; omega
      have hne' : (⟨j - 1, by omega⟩ :
          Fin (intLen C r - 1)) ≠ c := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      have h4 := h5.2 ⟨j - 1, by omega⟩ hne'
      simpa only [show j - 1 + 1 = j by omega] using h4
  have htri : ∀ j < intLen C r,
      isTriEdge M.X C (intVert C r j) := by
    cases hfam with
    | m5i _ _ _ _ _ htri' => intro j hj; exact htri' ⟨j, hj⟩
  constructor <;> exact ⟨hdeg_clean _ (by omega) (by omega) (by omega),
    htri _ (by omega),htri _ (by omega)⟩

theorem geomNt (hfam : IntervalNodeFamily C r .mnti)
    (hD : intLen C r = L+R+3) (d : MntiCornerData C r L u v) :
    (4 ≤ L → CleanAt C r 0) ∧ (3 ≤ R → CleanAt C r (L+1+R)) := by
  have hdeg_clean : ∀ j, 1 ≤ j → j < intLen C r →
      (unitNbs M.X (ivP C r j)).card = 4 := by
    cases hfam with
    | mnti _ _ _ _ hdeg4 _ =>
      intro j hj1 hj2; have h4 := hdeg4 ⟨j - 1, by omega⟩
      simpa only [show j - 1 + 1 = j by omega] using h4
  have htri : ∀ j < intLen C r, j ≠ L + 1 →
      isTriEdge M.X C (intVert C r j) := by
    cases hfam with
    | mnti _ e _ _ _ hnt =>
      intro j hj hjne
      have he_eq : e.val = L + 1 := by
        by_contra hne
        exact absurd (hnt.2 ⟨L + 1, by omega⟩ (fun h => hne (congrArg Fin.val h).symm)) d.hnt
      have hne' : (⟨j, hj⟩ : Fin (intLen C r)) ≠ e :=
        fun h => by have := congrArg Fin.val h; dsimp only at this; omega
      exact hnt.2 ⟨j, hj⟩ hne'
  constructor <;> intro h <;> exact ⟨hdeg_clean _ (by omega) (by omega),
    htri _ (by omega) (by omega),htri _ (by omega) (by omega)⟩

theorem samePipe {x y : SubStripCtx C r (L+1) R}
    (hx : MntiRightCtx C r L R v x) (hy : MntiRightCtx C r L R v y)
    (hp : x.SubIsPipe2Step k) : y.SubIsPipe2Step k := by
  have hU : x.U = y.U := funext fun i => (hx.2 i).trans (hy.2 i).symm
  have he (j : ℕ) : x.subColState j = y.subColState j := by
    unfold SubStripCtx.subColState; rw [hU]
  exact ⟨hp.1,(he k).symm.trans hp.2.1,(he (k+1)).symm.trans hp.2.2.1,hp.2.2.2⟩

theorem class2 {x : SubStripCtx C r off N} :
    leftClass x = 2 ↔ leftTau x = true := by
  unfold leftClass
  by_cases h : leftFlag x = true
  · simp [h,leftTau]
  · simp [h]

theorem good5Fit (hs : n ∈ S) (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (h : Good5 C r n) : Fit5 C r n := by
  obtain ⟨hf,L,R,u,l,y,lf,rf,nl,nr,rest⟩ := h
  refine ⟨hf,L,R,u,l,y,lf,rf,?_,rest⟩
  obtain ⟨hl,hr,hD,d,hm,ht,hfl,hfr,hne,lli,rri,hff,_⟩ := rest
  have hd := ddeg_pos
  have hnnL := subStrip_subConc_nonneg l
  have hnnR := subStrip_subConc_nonneg y
  have hsl : l.subConc 0 (L+1) < 600*ddeg := by push_cast at hT; linarith [hm.1]
  have hsr : y.subConc 0 (R+1) < 600*ddeg := by push_cast at hT; linarith [hm.1]
  obtain ⟨cl,cr⟩ := geom5 hf hl hr hD d
  rw [leftFlag_eq] at hfl
  rw [rightFlag_eq y hsr ht] at hfr
  subst lf rf
  apply (labelIff hs hne (lli.trans (leftClass_one l).symm) rri).mpr
  intro hi
  obtain ⟨hfl,_,h1,h2⟩ := hff hi
  rw [class2,lTauGeo l hsl hm.2.2.1 (fun _ => cl),rTauGeo y hsr hm.2.2.2.2 hD (fun _ => cr) ht]
  have h1' : n = 353 ↔ leftClass l = 2 := by
    rw [class2,lTauGeo l hsl hm.2.2.1 (fun _ => cl)]
    exact ⟨fun e => ⟨hfl,h1.mp e,nl e⟩,fun e => h1.mpr e.2.1⟩
  refine ⟨⟨fun e => ⟨hfl,h1.mp e,nl e⟩,fun e => h1.mpr e.2.1⟩,?_⟩
  constructor
  · intro e
    obtain ⟨hn,hp⟩ := h2.mp e
    exact ⟨fun h => hn (h1.mp (h1'.mpr h)),hp,nr e⟩
  · rintro ⟨hn,hp,_⟩
    exact h2.mpr ⟨fun e => hn (h1'.mp (h1.mpr e)),hp⟩


theorem ntSmall (hfam : IntervalNodeFamily C r .mnti)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hD : intLen C r = L+R+3) (d : MntiCornerData C r L u v)
    (hL1 : 1 ≤ L) (ctxL : SubStripCtx C r 0 L) (hLctx : MntiLeftCtx C r L u ctxL) :
    ctxL.subConc 0 (L+1) < 600*ddeg := by
  have hd := ddeg_pos
  have hT_56 : intTEff C r ≤ 5 * Real.pi / 6 :=
    intTEff_le_five_pi_div_six hT
  have hdeg_clean : ∀ j, 1 ≤ j → j < intLen C r →
      (unitNbs M.X (ivP C r j)).card = 4 := by
    cases hfam with
    | mnti _ _ _ _ hdeg4 _ =>
      intro j hj1 hj2; have h4 := hdeg4 ⟨j - 1, by omega⟩
      simpa only [show j - 1 + 1 = j by omega] using h4
  have htri : ∀ j < intLen C r, j ≠ L + 1 →
      isTriEdge M.X C (intVert C r j) := by
    cases hfam with
    | mnti _ e _ _ _ hnt =>
      intro j hj hjne
      have he_eq : e.val = L + 1 := by
        by_contra hne
        exact absurd (hnt.2 ⟨L + 1, by omega⟩ (fun h => hne (congrArg Fin.val h).symm)) d.hnt
      have hne' : (⟨j, hj⟩ : Fin (intLen C r)) ≠ e :=
        fun h => by have := congrArg Fin.val h; dsimp only at this; omega
      exact hnt.2 ⟨j, hj⟩ hne'
  have htriF : isTriEdge M.X C (deg3Idx C r) := by
    simpa only [← intVert_zero] using htri 0 (by omega) (by omega)
  have htriLast : isTriEdge M.X C (C.poly.prev (deg3Idx C
      (cycNext (numIntervals_pos C) r))) := by
    rw [intLastEdge_eq]
    exact htri (intLen C r - 1) (by omega) (by omega)
  have hcleanL : ∀ j < L, CleanAt C r j := fun j hj =>
    ⟨hdeg_clean (j + 1) (by omega) (by omega), htri (j + 1) (by omega) (by omega),
      htri j (by omega) (by omega)⟩
  have hcleanR : ∀ j, 1 ≤ j → j ≤ R →
      CleanAt C r (L + 1 + j) := fun j hj1 hj2 =>
    ⟨hdeg_clean (L + 1 + j + 1) (by omega) (by omega),
     htri (L + 1 + j + 1) (by omega) (by omega), htri (L + 1 + j) (by omega) (by omega)⟩
  have hsum_le := mnti_subConc_sum_le hT_56 hD htriF htriLast d hcleanL hcleanR
  have heqL : ctxL.subConc 0 (L + 1) =
      (SubStripCtx.ofMntiLeft hT_56 hL1 d hcleanL).subConc 0 (L + 1) := by
    unfold SubStripCtx.subConc; apply Finset.sum_congr rfl; intro j _
    simp only [hLctx.1 j]; rfl
  have hnnR : 0 ≤ if hR : 1 ≤ R then
      (SubStripCtx.ofMntiRight hT_56 hR hD d hcleanR).subConc 0 (R + 1) else 0 := by
    split_ifs with hR; exact subStrip_subConc_nonneg _; exact le_rfl
  simp only [hL1, ↓reduceDIte] at hsum_le; push_cast at hT; linarith

theorem ntRFlag (y : SubStripCtx C r (L+1) R) {rf : Bool}
    (hsm : y.subConc 0 (R+1) < 600*ddeg)
    (ht : a + (y.subRawState (R-1)).total = 1)
    (hr : rf = (decide (2 ≤ R) && (y.subRawState (R-1)).rightFree R))
    (hex : R = 2 → a = 1 → rf = false) :
    rf = rightFlag y a := by
  refine hr.trans (rightFlag_nt y hsm ht ?_)
  rintro ⟨h2,ha,hc⟩
  have hz : (y.subRawState (R-1)).total = 0 := by omega
  have hf := hex h2 ha
  rw [hr] at hf
  simp [FrozenState.rightFree,y.subRawState_prev,hc,hz,show 2 ≤ R by omega] at hf

theorem cls2iff (h : n = 353 → a = 1) : lclass n a = 2 ↔ n = 353 := by
  by_cases he : n = 353
  · simp [lclass,he,h he]
  · simp [lclass,he]; split <;> decide

theorem cls1iff : (n = 359 ∨ n = 361) ↔ lclass n a = 1 := by
  unfold lclass
  split_ifs <;> simp_all

theorem inBase (hs : n ∈ S) (hne : n ≠ 355) (h357 : n ≠ 357)
    (h : ¬(n = 359 ∨ n = 361)) : n = 352 ∨ n = 353 ∨ n = 354 := by
  simp only [S,List.mem_cons,List.not_mem_nil,or_false] at hs
  omega


theorem ntFit (hs : n ∈ S) (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (h : GoodNt C r n) (h357 : n ≠ 357) : FitNt C r n := by
  obtain ⟨hf,L,R,u,v,a,b,lf,rf,hex,hD,d,hsum,hl0,hl,hr0,hr,hne,lli,rri,hff,hfl,hfr⟩ := h
  obtain ⟨cl,cr⟩ := geomNt hf hD d
  have h353 : n = 353 → a = 1 := by
    intro hn
    obtain ⟨hf0,_,ht,_⟩ := hff (Or.inr (Or.inl hn))
    have h4 := ht.mp hn
    obtain ⟨l,hc,hz,he,he'⟩ := hl (by omega)
    have hsl := ntSmall hf hT hD d (by omega) l hc
    rw [leftFlag_eq] at he'
    have hTau := (lTauGeo l hsl hc.2 cl).mpr ⟨he'.symm.trans hf0,h4,hz hn⟩
    simp only [leftTau,Bool.and_eq_true,beq_iff_eq,he] at hTau
    exact hTau.1.1.2
  have hclass : lclass n a = 2 ↔ n = 353 := cls2iff h353
  have hone : (n = 359 ∨ n = 361) ↔ lclass n a = 1 := cls1iff
  refine ⟨hf,L,R,u,v,a,b,lf,rf,hD,d,hsum,hl0,?_,hr0,?_,hne,lli,rri,hff,hfl,hfr⟩
  · intro hL
    obtain ⟨l,hc,hz,he,he'⟩ := hl hL
    refine ⟨l,hc,?_,he,he'⟩
    intro _ hsl
    rw [leftFlag_eq] at he'
    by_cases hf' : lf = true
    · exact ((leftClass_one l).mpr (he'.symm.trans hf')).trans (hone.mp (lli.mpr hf')).symm
    have hlf : leftFlag l = false := Bool.eq_false_iff.mpr (fun e => hf' (he'.trans e))
    have hbase : n = 352 ∨ n = 353 ∨ n = 354 :=
      inBase hs hne h357 (fun e => hf' (lli.mp e))
    have hiff : leftClass l = 2 ↔ n = 353 := by
      rw [class2,lTauGeo l hsl hc.2 cl]
      have ht := (hff hbase).2.2.1
      exact ⟨fun e => ht.mpr e.2.1,fun e => ⟨hlf,ht.mp e,hz e⟩⟩
    by_cases h : n = 353
    · exact (hiff.mpr h).trans (hclass.mpr h).symm
    have h2 := (leftCaps l).1
    have h1 := leftClass_one l
    have hle : lclass n a ≤ 2 := by unfold lclass; split_ifs <;> omega
    have hn : leftClass l ≠ 1 := fun h => by rw [h1.mp h] at hlf; contradiction
    have h1b : lclass n a ≠ 1 := fun e => hf' (lli.mp (hone.mpr e))
    have h2b := mt hiff.mp h
    have h2c := mt hclass.mp h
    clear * - h1b h2b h2c hn hle h2
    omega
  · intro hR
    obtain ⟨y,hc,hz,he,he'⟩ := hr hR
    refine ⟨y,hc,?_,he,he'⟩
    intro _ hsr
    have ht : a + (y.subRawState (R-1)).total = 1 := by omega
    have hr' := ntRFlag y hsr ht he' hex
    rw [hr'] at rri
    apply (labelIff hs hne hone rri).mpr
    intro hb
    refine ⟨hclass.symm,?_⟩
    obtain ⟨_,_,htl,htr⟩ := hff hb
    rw [rTauGeo y hsr hc.2 (by omega) cr ht]
    constructor
    · intro e
      obtain ⟨hn,z,hc',h3,hp,hrf⟩ := htr.mp e
      exact ⟨fun h => hn (htl.mp (hclass.mp h)),⟨h3,samePipe hc' hc hp,hrf⟩,hz e⟩
    · rintro ⟨hn,⟨h3,hp,hrf⟩,_⟩
      exact htr.mpr ⟨fun h => hn (hclass.mpr (htl.mpr h)),y,hc,h3,hp,hrf⟩
