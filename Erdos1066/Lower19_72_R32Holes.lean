module

public import Erdos1066.Lower19_72_R32Order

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

variable {L R n : ℕ} {u v : Plane}
theorem ntSmallR (hfam : IntervalNodeFamily C r .mnti)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hD : intLen C r = L+R+3) (d : MntiCornerData C r L u v)
    (hR1 : 1 ≤ R) (ctxR : SubStripCtx C r (L+1) R) (hRctx : MntiRightCtx C r L R v ctxR) :
    ctxR.subConc 0 (R+1) < 600*ddeg := by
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
  have heqR : ctxR.subConc 0 (R + 1) =
      (SubStripCtx.ofMntiRight hT_56 hR1 hD d hcleanR).subConc 0 (R + 1) := by
    unfold SubStripCtx.subConc; apply Finset.sum_congr rfl; intro j _
    simp only [hRctx.1 j]; rfl
  have hnnL : 0 ≤ if hL : 1 ≤ L then
      (SubStripCtx.ofMntiLeft hT_56 hL d hcleanL).subConc 0 (L + 1) else 0 := by
    split_ifs with hL; exact subStrip_subConc_nonneg _; exact le_rfl
  simp only [hR1, ↓reduceDIte] at hsum_le; push_cast at hT; linarith

def BadL (l : SubStripCtx C r 0 L) :=
  4 ≤ L ∧ (l.subRawState (L-1)).total = 1 ∧ l.SubIsPipe2Step 1 ∧
    ∃ i, 3 ≤ i ∧ i < L ∧ l.subColState i = .st0

def BadR (y : SubStripCtx C r off R) :=
  5 ≤ R ∧ (y.subRawState (R-1)).total = 1 ∧ y.SubIsPipe2Step (R-3) ∧
    y.subColState (R-1) = .st2 ∧ ∃ i, 1 ≤ i ∧ i < R-3 ∧ y.subColState i = .st0

theorem pipeTotal (x : SubStripCtx C r off N) (hsm : x.subConc 0 (N+1) < 600*ddeg)
    (hp : x.SubIsPipe2Step k) : (x.subRawState (N-1)).total = 1 := by
  have hk := hp.1
  have ha := (jump x hsm hp).2.1
  have hb := x.subRawState_total_mono hsm (n₁ := k+1) (n₂ := N-1) (by omega) (by omega)
  have hle := x.sub_raw_total_le_one hsm (n := N-1) (by omega)
  omega

theorem badLeft (l : SubStripCtx C r 0 L) (hsm : l.subConc 0 (L+1) < 600*ddeg)
    (hU : ∀ i : Fin L, l.U i = if i.val + 1 < L then v10Upper C r (i.val + 1)
      else (v10Upper C r (i.val+1)).erase u)
    (h : 4 ≤ L ∧ L1TauAt C r) (hz : ¬NoZero l) : BadL l := by
  have hL := h.1
  have hu (j : ℕ) (hj : j ≤ 2) : l.U ⟨j,by omega⟩ = apexUpper C r j := by
    rw [hU]; dsimp only; rw [ite_eq_left (by omega),v10Upper_succ]
  have hst (j : ℕ) (hj : j ≤ 2) (hc : 2 ≤ (apexUpper C r j).card) :
      l.subColState j = .st2 := by
    rw [l.sub_colState_st2_iff hsm (by omega)]; rw [← hu j hj] at hc
    have := l.sub_col_card_le_two hsm ⟨j,by omega⟩
    omega
  obtain ⟨_,_,_,h1,h2,hd⟩ := h.2.2
  have hp : l.SubIsPipe2Step 1 := by
    refine ⟨by omega,hst 1 (by decide) h1,hst 2 (by decide) h2,fun hm => ?_⟩
    rw [← hu 1 (by decide),← hu (1+1) (by decide)] at hd
    exact Finset.disjoint_left.mp hd (l.hmerge_L ⟨1,by omega⟩ (by dsimp; omega) hm)
      (l.hmerge_R ⟨1,by omega⟩ (by dsimp; omega) hm)
  refine ⟨hL,pipeTotal l hsm hp,hp,?_⟩
  unfold NoZero at hz
  push Not at hz
  obtain ⟨i,hi,hi',hc⟩ := hz
  refine ⟨i,?_,hi',hc⟩
  have h1' := hp.2.1
  have h2' : l.subColState 2 = .st2 := hp.2.2.1
  by_contra! hbad
  interval_cases i <;> simp_all only [reduceCtorEq]

theorem badRight (y : SubStripCtx C r off R) (hsm : y.subConc 0 (R+1) < 600*ddeg)
    (hU : ∀ i : Fin R, y.U i = if i.val = 0 then (v10Upper C r (off+1)).erase u
      else v10Upper C r (off+i.val+1))
    (hd : intLen C r = off+R+2)
    (h : 3 ≤ R ∧ y.SubIsPipe2Step (R-3) ∧ RFreeAt C r (intLen C r-3))
    (hz : ¬NoZero y) : BadR y := by
  obtain ⟨hR,hp,hf⟩ := h
  have hc := (y.sub_colState_st2_iff hsm (by omega : R-1 < R)).mpr
    (rightShare y hsm hd hU ⟨by omega,hf⟩ _)
  unfold NoZero at hz
  push Not at hz
  obtain ⟨i,hi,hi',he⟩ := hz
  have hl : i < R-3 := by
    by_contra! hbad
    have hh : i = R-3 ∨ i = R-3+1 ∨ i = R-1 := by omega
    rcases hh with rfl|rfl|rfl
    · rw [hp.2.1] at he; contradiction
    · rw [hp.2.2.1] at he; contradiction
    · rw [hc] at he; contradiction
  exact ⟨by omega,pipeTotal y hsm hp,hp,hc,i,hi,hl,he⟩


def Shape5 (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (n : ℕ) : Prop :=
  ∃ (L R : ℕ) (u : Plane) (l : SubStripCtx C r 0 L) (y : SubStripCtx C r L R),
    1 ≤ L ∧ 1 ≤ R ∧ intLen C r = L+R+2 ∧ M5CornerData C r L u ∧ M5iSubCtx C r L R u l y ∧
    (l.subRawState (L-1)).total + (y.subRawState (R-1)).total = 1 ∧
    ((n = 353 ∧ BadL l) ∨ (n = 354 ∧ BadR y))

theorem early {s : FrozenState} {c : V10ColState} {b : FrozenBranch}
    (hc : c ≠ .st3) (hp : s.prev ≠ .st3) (hk : k ≤ 1) (hx : s.inOneX.val ≤ 1)
    (hb : b ∈ frozenBranches s (k+2) c) (hf : b.busy = false) : b.addTele = 0 := by
  have he : (frozenEntry s (k+2) c).busy = false :=
    by
      apply Bool.eq_false_iff.mpr
      intro e
      simp only [frozenBranches,hc,hp,e,↓reduceIte,Bool.true_or] at hb
      split_ifs at hb <;> simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hb <;>
        (repeat' first | subst b | cases_type Or) <;> contradiction
  have he0 : (frozenEntry s (k+2) c).add = 0 := by
    simp only [frozenEntry,hc,↓reduceIte] at he ⊢
    split_ifs at he ⊢
    · rename_i h
      simp [show s.inOneX.val = 1 by omega] at he
    · simp [show k + 2 < 5 by omega] at he
    · rfl
  simp only [frozenBranches,hc,hp,he0,he,↓reduceIte,show k+2 < 4 by omega,show k+2 < 5 by omega,
    decide_true,Bool.or_true] at hb
  split_ifs at hb <;> simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hb <;>
    (repeat' first | subst b | cases_type Or) <;> first | rfl | contradiction

theorem freeLong (l : SubStripCtx C r 0 L) (hL : 1 ≤ L) (hsm : l.subConc 0 (L+1) < 600*ddeg)
    (ht : (l.subRawState (L-1)).total = 1) (hf : leftFlag l = true) : 4 ≤ L := by
  simp only [leftFlag,Bool.and_eq_true,Bool.not_eq_true'] at hf
  obtain ⟨k,hk,hz,ho,_⟩ := l.sub_exists_defect_jump hsm (by omega) ht
  by_contra! h
  have hnb := l.subRawState_leftBusy_mono hsm (n₁ := k+1) (by omega) (by omega) hf.2
  have hx : (l.subRawState k).inOneX.val ≤ 1 := by
    by_contra! h'
    obtain ⟨j,hj,_,_,_,_,he⟩ := l.subRawState_oneX_origin hsm (by omega : k < L) (by omega)
    have := he (by have := (l.subRawState k).inOneX.isLt; omega)
    omega
  have hp : (l.subRawState k).prev ≠ .st3 := by rw [l.subRawState_prev]; exact l.sub_colState_ne_st3 hsm k
  have he := early (l.sub_colState_ne_st3 hsm (k+1)) hp (by omega : k ≤ 1) hx
    (l.subRawBranch_spec hsm (by omega : k+1 < L)).1 hnb
  have he' := totalAdd l hsm (by omega : k+1 < L)
  omega


def ShapeNt (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (n : ℕ) : Prop :=
  ∃ (L R : ℕ) (u v : Plane), intLen C r = L+R+3 ∧ MntiCornerData C r L u v ∧
    ((n = 353 ∧ ∃ l : SubStripCtx C r 0 L, MntiLeftCtx C r L u l ∧ BadL l) ∨
     (n = 354 ∧ ∃ y : SubStripCtx C r (L+1) R, MntiRightCtx C r L R v y ∧ BadR y) ∨
     ((n = 357 ∨ n = 361) ∧ 2 ≤ L ∧ (n = 361 → 4 ≤ L) ∧ R = 2 ∧
       ∃ (l : SubStripCtx C r 0 L) (y : SubStripCtx C r (L+1) R),
         MntiLeftCtx C r L u l ∧ MntiRightCtx C r L R v y ∧
         (l.subRawState (L-1)).total = 1 ∧ (y.subRawState (R-1)).total = 0 ∧
         y.subColState (R-1) = .st2))

theorem focus5 (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (h : Arm5 C r n) (hg : ¬Good5 C r n) : Shape5 C r n := by
  obtain ⟨hf,L,R,u,l,y,lf,rf,rest⟩ := h
  have hn : ¬((n = 353 → NoZero l) ∧ (n = 354 → NoZero y)) :=
    fun e => hg ⟨hf,L,R,u,l,y,lf,rf,e.1,e.2,rest⟩
  obtain ⟨hl,hr,hD,d,hm,ht,_,_,_,_,_,hff,_⟩ := rest
  refine ⟨L,R,u,l,y,hl,hr,hD,d,hm,ht,?_⟩
  have hnnL := subStrip_subConc_nonneg l
  have hnnR := subStrip_subConc_nonneg y
  have hsl : l.subConc 0 (L+1) < 600*ddeg := by push_cast at hT; linarith [hm.1]
  have hsr : y.subConc 0 (R+1) < 600*ddeg := by push_cast at hT; linarith [hm.1]
  by_cases hL : n = 353 → NoZero l
  · have hR : ¬(n = 354 → NoZero y) := fun e => hn ⟨hL,e⟩
    push Not at hR
    have hy := ((hff (Or.inr (Or.inr hR.1))).2.2.2.mp hR.1).2
    exact Or.inr ⟨hR.1,badRight y hsr hm.2.2.2.2 hD hy hR.2⟩
  · push Not at hL
    exact Or.inl ⟨hL.1,badLeft l hsl hm.2.2.1 ((hff (Or.inr (Or.inl hL.1))).2.2.1.mp hL.1) hL.2⟩

theorem focusNt (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (h : ArmNt C r n) (hg : ¬GoodNt C r n) : ShapeNt C r n := by
  obtain ⟨hf,L,R,u,v,a,b,lf,rf,hD,d,hs,hl0,hl,hr0,hr,hne,lli,rri,hff,hfl,hfr⟩ := h
  refine ⟨L,R,u,v,hD,d,?_⟩
  by_cases hex : R = 2 → a = 1 → rf = false
  · by_contra hn
    apply hg
    refine ⟨hf,L,R,u,v,a,b,lf,rf,hex,hD,d,hs,hl0,?_,hr0,?_,hne,lli,rri,hff,hfl,hfr⟩
    · intro hL
      obtain ⟨l,hc,ht,he⟩ := hl hL
      refine ⟨l,hc,fun e => ?_,ht,he⟩
      by_contra hz
      have hsl := ntSmall hf hT hD d hL l hc
      exact hn (Or.inl ⟨e,l,hc,badLeft l hsl hc.2 ((hff (Or.inr (Or.inl e))).2.2.1.mp e) hz⟩)
    · intro hR
      obtain ⟨y,hc,ht,he⟩ := hr hR
      refine ⟨y,hc,fun e => ?_,ht,he⟩
      by_contra hz
      obtain ⟨_,z,hc',h3,hp,hrf⟩ := (hff (Or.inr (Or.inr e))).2.2.2.mp e
      have hsr := ntSmallR hf hT hD d hR y hc
      exact hn (Or.inr (Or.inl ⟨e,y,hc,badRight y hsr hc.2 (by omega)
        ⟨h3,samePipe hc' hc hp,hrf⟩ hz⟩))
  · push Not at hex
    obtain ⟨hR,ha,hrf⟩ := hex
    have hf' : rf = true := by cases rf <;> first | rfl | contradiction
    have hL : 1 ≤ L := by by_contra! he; have := (hl0 (by omega)).1; omega
    obtain ⟨l,hlc,htl,heL⟩ := hl hL
    obtain ⟨y,hy,htr,he⟩ := hr (by omega)
    have h2 : 2 ≤ L := by
      by_contra! he'
      have hone : L = 1 := by omega
      subst L
      have h0 := shortTotal l (ntSmall hf hT hD d hL l hlc)
      rw [show 1-1 = (0 : ℕ) by rfl] at htl
      omega
    have hsr := ntSmallR hf hT hD d (by omega) y hy
    have h4 : n = 361 → 4 ≤ L := by
      intro hn
      rw [leftFlag_eq] at heL
      exact freeLong l hL (ntSmall hf hT hD d hL l hlc) (htl.trans ha) (heL.symm.trans (lli.mp (Or.inr hn)))
    exact Or.inr (Or.inr ⟨rri.mpr hf',h2,h4,hR,l,y,hlc,hy,htl.trans ha,by omega,
      (y.sub_colState_st2_iff hsr (by omega)).mpr (rightShare y hsr (by omega) hy.2 (hfr hf') _)⟩)


theorem lengths5 (h : Shape5 C r n) :
    (n = 353 ∧ 7 ≤ intLen C r) ∨ (n = 354 ∧ 8 ≤ intLen C r) := by
  obtain ⟨L,R,u,l,y,hL,hR,hD,_,_,_,h⟩ := h
  rcases h with ⟨hn,hz⟩|⟨hn,hz⟩
  · have := hz.1
    omega
  · have := hz.1
    omega

theorem lengthsNt (h : ShapeNt C r n) :
    (n = 353 ∧ 7 ≤ intLen C r) ∨ (n = 354 ∧ 8 ≤ intLen C r) ∨
    (n = 357 ∧ 7 ≤ intLen C r) ∨ (n = 361 ∧ 9 ≤ intLen C r) := by
  obtain ⟨L,R,u,v,hD,_,h⟩ := h
  rcases h with ⟨hn,l,_,hz⟩|⟨hn,y,_,hz⟩|⟨hn,hL,h4,hR,_⟩
  · have := hz.1
    omega
  · have := hz.1
    omega
  · rcases hn with he|he
    · omega
    · have := h4 he; omega
