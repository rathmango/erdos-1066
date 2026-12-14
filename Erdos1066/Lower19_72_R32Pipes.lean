module

public import Erdos1066.Lower19_72_R32Carried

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

variable (x : SubStripCtx C r off N)
variable (hsm : x.subConc 0 (N+1) < 600*ddeg)

include hsm in
theorem totalAdd (hk : k+1 < N) :
    (x.subRawState (k+1)).total = (x.subRawState k).total + (x.subRawBranch k).addTele := by
  obtain ⟨hb,_,h60⟩ := x.subRawBranch_spec hsm hk
  exact after_total hb h60 (x.subRawState_has60_false hsm (by omega))

include hsm in
theorem pipeIff (hk : k+1 < N) :
    pipe (x.subColState k) (x.subColState (k+1)) (x.subRawBranch k) = true ↔
      x.SubIsPipe2Step k := by
  classical
  simp only [pipe,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',SubStripCtx.SubIsPipe2Step,hk,
    true_and]
  have hb := congrArg V10Route.budget (x.subRawBranch_spec hsm hk).2.1
  change (x.subRawBranch k).budget = _ at hb
  rw [hb]
  by_cases h : x.subColState k = .st2 ∧ x.subColState (k+1) = .st2
  · by_cases hm : MergedAt C r (off+k+1)
    · simp [SubStripCtx.subRouteAt,hk,hm,h]; split <;> decide
    · simp [SubStripCtx.subRouteAt,hk,hm,h,FrozenBudget.exists]
  · tauto

include hsm in
theorem pair (hk : k+1 < N) (hp : x.subColState k = .st2)
    (hc : x.subColState (k+1) = .st2) :
    ((x.subRawBranch k).budget = .two ∧ (x.subRawBranch k).addTele = 0) ∨
    ((x.subRawBranch k).budget = .absent ∧ (x.subRawBranch k).addTele = 1) := by
  obtain ⟨hb,_,h60⟩ := x.subRawBranch_spec hsm hk
  have he := (x.subRawState_prev k).trans hp
  have hz := frozenEntry_two_zero _ (k+2) (x.subRawState_oneXValid k) (Or.inl he)
  simp only [frozenBranches,hc,he,and_self,reduceCtorEq,↓reduceIte,hz,List.mem_append,
    List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with h|h|h
  · rw [h]; exact Or.inl ⟨rfl,rfl⟩
  · rw [h]; exact Or.inr ⟨rfl,rfl⟩
  · rw [h] at h60; cases h60

include hsm in
theorem jump (hp : x.SubIsPipe2Step k) :
    (x.subRawState k).total = 0 ∧ (x.subRawState (k+1)).total = 1 ∧
    (x.subRawState (k+1)).age = 0 := by
  have hb := (pipeIff x hsm hp.1).mpr hp
  have ha : (x.subRawBranch k).addTele = 1 := by
    rcases pair x hsm hp.1 hp.2.1 hp.2.2.1 with ⟨h,_⟩|h
    · simp [pipe,h,FrozenBudget.exists] at hb
    · exact h.2
  have he := totalAdd x hsm hp.1
  have ht := x.sub_raw_total_le_one hsm hp.1
  have hz : (x.subRawState k).total = 0 := by omega
  exact ⟨hz,by omega,(x.sub_pipe2_jump_age_eq hsm hp.1 hz hp).2.1⟩

theorem nc_step {j : ℕ} :
    nc x a (j+1) = 1 ↔ nc x a j = 1 ∧ x.subColState (j+1) ≠ .st0 ∧
      ((x.subRawBranch j).addTele > 0 →
        pipe (x.subColState j) (x.subColState (j+1)) (x.subRawBranch j) = true) := by
  rw [nc,nextNC]
  generalize pipe _ _ _ = f
  cases f <;> simp [ite_eq_iff] <;> grind

def NoZero (x : SubStripCtx C r off N) := ∀ j, 1 ≤ j → j < N → x.subColState j ≠ .st0

include hsm in
theorem nc_spec {j : ℕ} (hj : j < N) :
    nc x a j = 1 ↔ a = 0 ∧ (∀ i, 1 ≤ i → i ≤ j → x.subColState i ≠ .st0) ∧
      (∀ i < j, (x.subRawBranch i).addTele > 0 → x.SubIsPipe2Step i) := by
  induction j with
  | zero => simp [nc]; intros; omega
  | succ j ih =>
    rw [nc_step,ih (by omega),pipeIff x hsm hj]
    constructor
    · rintro ⟨⟨ha,hz,hp⟩,hn,hq⟩
      refine ⟨ha,?_,?_⟩
      · intro i hi hi'
        rcases eq_or_lt_of_le hi' with rfl|hi'
        · exact hn
        · exact hz i hi (by omega)
      · intro i hi
        rcases eq_or_lt_of_le (show i ≤ j by omega) with rfl|hi
        · exact hq
        · exact hp _ hi
    · rintro ⟨ha,hz,hp⟩
      exact ⟨⟨ha,fun i hi hi' => hz i hi (by omega),fun i hi => hp i (by omega)⟩,
        hz _ (by omega) le_rfl,hp _ (by omega)⟩

include hsm in
theorem nc_pipe (hp : x.SubIsPipe2Step k) :
    nc x 0 (N-1) = 1 ↔ NoZero x := by
  have hk := hp.1
  rw [nc_spec x hsm (by omega)]
  obtain ⟨h0,h1,_⟩ := jump x hsm hp
  constructor
  · exact fun h i hi hi' => h.2.1 i hi (by omega)
  intro hz
  refine ⟨rfl,fun i hi hi' => hz i hi (by omega),?_⟩
  intro i hi ha
  have he := totalAdd x hsm (k := i) (by omega)
  rcases lt_trichotomy i k with hl|rfl|hr
  · have := x.subRawState_total_mono hsm (n₁ := i+1) (n₂ := k) (by omega) (by omega)
    omega
  · exact hp
  · have := x.subRawState_total_mono hsm (n₁ := k+1) (n₂ := i) (by omega) (by omega)
    have := x.sub_raw_total_le_one hsm (n := i+1) (by omega)
    omega

include hsm in
theorem nc_jump {j : ℕ} (hj : j < N) (hn : nc x a j = 1)
    (ht : (x.subRawState j).total = 1) :
    ∃ i < j, x.SubIsPipe2Step i ∧ (x.subRawState j).age = min 3 ((j-(i+1) : ℕ) : ℤ) := by
  obtain ⟨i,hi,h0,h1,_⟩ := x.sub_exists_defect_jump hsm hj ht
  have he := totalAdd x hsm (k := i) (by omega)
  have hp := ((nc_spec x hsm hj).mp hn).2.2 i hi (by omega)
  exact ⟨i,hi,hp,x.subRawState_age_from_zero hsm (by omega) hj h1 (jump x hsm hp).2.2⟩

theorem l1_stable {j : ℕ} (hj : 2 ≤ j) :
    l1 x j = 3 ↔ l1 x 2 = 3 := by
  induction hj with
  | refl => rfl
  | @step j hj ih =>
    change 2 ≤ j at hj
    rw [← ih,l1,nextL]
    simp only [Bool.and_eq_true,beq_iff_eq,show min 4 j + 2 ≠ 2 by omega,
      show min 4 j + 2 ≠ 3 by omega,false_and,↓reduceIte]
    split <;> omega

include hsm in
theorem l1_spec (hN : 3 ≤ N) :
    l1 x (N-1) = 3 ↔ x.subColState 0 = .st2 ∧ x.SubIsPipe2Step 1 := by
  rw [l1_stable x (by omega)]
  have he : l1 x 2 = 3 ↔ l1 x 1 = 2 ∧ x.SubIsPipe2Step 1 := by
    rw [← pipeIff x hsm (by omega : 1+1 < N)]
    have h3 : l1 x 1 ≠ 3 := by
      rw [l1,nextL,l1]
      simp [ite_eq_iff]
    rw [l1]
    simp [nextL,h3]
  rw [he]
  have hfirst : l1 x 1 = 2 ↔ x.subColState 0 = .st2 ∧
      x.subColState 1 = .st2 ∧ (x.subRawBranch 0).budget.exists = true ∧
      (x.subRawBranch 0).budget.value = 2 ∧ (x.subRawBranch 0).addTele = 0 := by
    rw [l1,nextL,l1]
    simp [ite_eq_iff]
  rw [hfirst]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  rintro ⟨h0,hp⟩
  have hz := (jump x hsm hp).1
  have he0 := totalAdd x hsm (k := 0) (by omega)
  rcases pair x hsm (by omega : 0+1 < N) h0 hp.2.1 with ⟨hb,ha⟩|⟨_,ha⟩
  · rw [hb]; exact ⟨⟨h0,hp.2.1,rfl,rfl,ha⟩,hp⟩
  · change (x.subRawState 1).total = (x.subRawState 0).total + (x.subRawBranch 0).addTele at he0; omega

include hsm in
theorem leftTauIff : leftTau x = true ↔
    leftFlag x = false ∧ 4 ≤ N ∧ x.subColState 0 = .st2 ∧ x.SubIsPipe2Step 1 ∧ NoZero x := by
  simp only [leftTau,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨⟨hf,hN⟩,_⟩,hn⟩,hl⟩
    obtain ⟨h0,hp⟩ := (l1_spec x hsm (by omega)).mp hl
    exact ⟨hf,hN,h0,hp,(nc_pipe x hsm hp).mp hn⟩
  rintro ⟨hf,hN,h0,hp,hz⟩
  have hm := x.subRawState_total_mono hsm (n₁ := 2) (n₂ := N-1) (by omega) (by omega)
  have ht := x.sub_raw_total_le_one hsm (n := N-1) (by omega)
  have h2 := (jump x hsm hp).2.1
  change (x.subRawState 2).total = 1 at h2
  exact ⟨⟨⟨⟨hf,hN⟩,by omega⟩,(nc_pipe x hsm hp).mpr hz⟩,(l1_spec x hsm (by omega)).mpr ⟨h0,hp⟩⟩

include hsm in
theorem rightTauIff (ht : a + (x.subRawState (N-1)).total = 1) :
    rightTau x a = true ↔ 3 ≤ N ∧ x.subColState (N-1) = .st2 ∧ x.SubIsPipe2Step (N-3) ∧ NoZero x := by
  simp only [rightTau,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,beq_iff_eq,
    x.subRawState_prev]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨_,hN⟩,hn⟩,hc⟩,ha⟩,_⟩,_⟩
    have h0 := ((nc_spec x hsm (by omega : N-1 < N)).mp hn).1
    subst a
    obtain ⟨i,hi,hp,he⟩ := nc_jump x hsm (by omega : N-1 < N) hn (by omega)
    rw [ite_eq_left rfl] at ha
    have : i = N-3 := by omega
    subst i
    exact ⟨hN,hc,hp,(nc_pipe x hsm hp).mp hn⟩
  rintro ⟨hN,hc,hp,hz⟩
  have hj := jump x hsm hp
  have hm := x.subRawState_total_mono hsm (n₁ := N-3+1) (n₂ := N-1) (by omega) (by omega)
  have ha := x.subRawState_age_from_zero hsm (by omega) (by omega : N-1 < N) hj.2.1 hj.2.2
  have ha1 : (x.subRawState (N-1)).age = 1 := by omega
  have ha0 : a = 0 := by omega
  subst a
  have hrf : rightFlag x 0 = false := by simp [rightFlag,ha1]
  have hp' : x.subColState (N-2) = .st2 := by rw [show N-2 = N-3+1 by omega]; exact hp.2.2.1
  refine ⟨⟨⟨⟨⟨⟨hrf,hN⟩,(nc_pipe x hsm hp).mpr hz⟩,hc⟩,ha1⟩,?_⟩,?_⟩
  · rw [show N-1 = N-2+1 by omega,x.subRawState_prevPrev]
    exact hp'
  · rw [show N-1 = N-2+1 by omega]
    change (x.subRawBranch (N-2)).budget.exists = true
    rw [show N-1 = N-2+1 by omega] at hc
    have he := totalAdd x hsm (k := N-2) (by omega)
    have h2 : (x.subRawState (N-2)).total = 1 := by
      rw [show N-2 = N-3+1 by omega]
      exact hj.2.1
    rcases pair x hsm (by omega : N-2+1 < N) hp' hc with ⟨hb,_⟩|⟨_,h⟩
    · rw [hb]; rfl
    · rw [show N-1 = N-2+1 by omega] at ht; omega


variable {u : Plane} {L R : ℕ}
variable (l : SubStripCtx C r 0 L) (x : SubStripCtx C r off R)

theorem lTauGeo (hsm : l.subConc 0 (L+1) < 600*ddeg)
    (hU : ∀ i : Fin L, l.U i = if i.val + 1 < L then v10Upper C r (i.val + 1)
      else (v10Upper C r (i.val+1)).erase u)
    (hc : 4 ≤ L → CleanAt C r 0) :
    leftTau l = true ↔ leftFlag l = false ∧ (4 ≤ L ∧ L1TauAt C r) ∧ NoZero l := by
  rw [leftTauIff l hsm]
  by_cases hL : 4 ≤ L
  · have hu (j : ℕ) (hj : j ≤ 2) : l.U ⟨j,by omega⟩ = apexUpper C r j := by
      rw [hU]; dsimp only; rw [ite_eq_left (by omega),v10Upper_succ]
    have hst (j : ℕ) (hj : j ≤ 2) :
        l.subColState j = .st2 ↔ 2 ≤ (apexUpper C r j).card := by
      rw [l.sub_colState_st2_iff hsm (by omega),← hu j hj]
      have := l.sub_col_card_le_two hsm ⟨j,by omega⟩
      omega
    have hd : ¬ MergedAt C r (0+1+1) ↔ Disjoint (apexUpper C r 1) (apexUpper C r 2) := by
      rw [← hu 1 (by decide),← hu 2 (by decide)]
      constructor
      · exact l.sub_not_merged_disjoint (i := ⟨1,by omega⟩) (by dsimp; omega)
      · intro h he
        exact Finset.disjoint_left.mp h (l.hmerge_L ⟨1,by omega⟩ (by dsimp; omega) he)
          (l.hmerge_R ⟨1,by omega⟩ (by dsimp; omega) he)
    have hc' (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 3) : CleanAt C r i := by
      simpa using l.hclean i hi (by omega)
    simp only [SubStripCtx.SubIsPipe2Step,hst 0 (by decide),hst 1 (by decide),hst 2 (by decide),
      hd,L1TauAt,LFreeAt,FreePairAt,hc hL,hc' 1 (by decide) (by decide),
      hc' 2 (by decide) (by decide),hc' 3 (by decide) (by decide),show 1+1 < L by omega]
    tauto
  · simp [hL]

theorem rTauGeo (hsm : x.subConc 0 (R+1) < 600*ddeg)
    (hU : ∀ i : Fin R, x.U i = if i.val = 0 then (v10Upper C r (off+1)).erase u
      else v10Upper C r (off+i.val+1))
    (hd : intLen C r = off+R+2)
    (hc : 3 ≤ R → CleanAt C r (off+R))
    (ht : a + (x.subRawState (R-1)).total = 1) :
    rightTau x a = true ↔ (3 ≤ R ∧ x.SubIsPipe2Step (R-3) ∧ RFreeAt C r (intLen C r-3)) ∧ NoZero x := by
  rw [rightTauIff x hsm ht]
  by_cases hR : 3 ≤ R
  · have hu : x.U ⟨R-1,by omega⟩ = apexUpper C r (intLen C r-3) := by
      rw [hU]; dsimp only; rw [ite_eq_right (by omega),v10Upper_succ]
      rw [show off+(R-1) = intLen C r-3 by omega]
    have he : x.subColState (R-1) = .st2 ↔ RFreeAt C r (intLen C r-3) := by
      rw [x.sub_colState_st2_iff hsm (by omega),hu]
      have hle := x.sub_col_card_le_two hsm ⟨R-1,by omega⟩
      rw [hu] at hle
      have hc' := x.hclean (R-1) (by omega) (by omega)
      rw [show off+(R-1) = intLen C r-3 by omega] at hc'
      exact ⟨fun h => ⟨by omega,hc',by rw [show intLen C r-3+1 = off+R by omega]; exact hc hR,h.ge⟩,
        fun h => le_antisymm hle h.2.2.2⟩
    rw [he]; tauto
  · simp [hR]
