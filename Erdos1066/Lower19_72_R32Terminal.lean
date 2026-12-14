module

public import Erdos1066.Lower19_72_R32CornerEnd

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

variable (X : ContextB C CertData.nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
local notation "cid" => v10DPCanon (rule.nodes[t]'X.ht)
local notation "iid" => s3_edgeIid.get eid

variable (l : SubStripCtx C r 0 N) (x : SubStripCtx C r off N)


local notation "rr" => cycShift (numIntervals_pos C) r0 t

def AtExit (x : SubStripCtx C r off N) (hex : Bool) (a cls eid pout eo n : ℕ) :=
  let g := gr x hex a cls (N-1)
  g < s3_NG →
  s3CidIdx n ≠ idx cls (rightFlag x a) (rightTau x a) →
    exitBound pout eo N (subEffRawState x hex (N-1)) ((s3_table (s3_edgeIid.get eid)).poolAt g)

theorem terminalLower (hs : cid ∈ S) (hN : 1 ≤ N) (hsm : x.subConc 0 (N+1) < 600*ddeg)
    (hex : Bool) (cls : ℕ) (P : List DP10)
    (ht : a + (x.subRawState (N-1)).total = 1)
    (hc : cls ≤ 2) (hnot : ¬ (cls = 2 ∧ a = 0))
    (hstart : poolLeBool DP10.leBool
      ((s3_table iid).poolAt (initialR a cls (subEffCol x hex false 0))) P = true)
    : gr x hex a cls (N-1) < s3_NG ∧
      poolLeBool DP10.leBool ((s3_table iid).poolAt (gr x hex a cls (N-1)))
        ((rightPath x hex P).run (N-1)) = true := by
  let p := rightPath x hex P
  let g := gr x hex a cls
  obtain ⟨hiid,_,_,_,_,_,_,_,_,_,hbr,_,he⟩ := s3_edge_sound X.heid X.hspec (isS hs)
  have h0 := (hbr a cls false false false _ (by omega) hc hnot
      (subEffCol_ne_st3 x hsm hex false 0) (by simp)).2.1
  change initialR a cls (subEffCol x hex false 0) < s3_NG at h0
  rw [← firstR x hsm hex a cls] at h0 hstart
  have hb (k) (hk : k < N) := bound x true hex hsm hk ht.le
  obtain ⟨hg,hed⟩ := prefixEdges (N := N-1) (T := s3_table iid) (g := g) (p := p.param) h0 (by
    intro j hj hjg
    have hj' : (if hex then subEffRawState x true else x.subRawState) j = subEffRawState x hex j := by
      cases hex <;> simp [subEffRawState_false]
    dsimp only [p,rightPath]
    rw [hj']
    exact (s3R_step_mem iid (hb j (by omega)) hc (min_le_left _ _) (nc_le x a j)
      hjg (x.sub_colState_ne_st3 hsm (j+1)) (rmem x hex cls hsm ht.le (by omega : j+1 < N))).2)
  have hlow := runLower (s3_closedOK hiid) (g := g) (P := p) (N := N-1) hstart hed
  exact ⟨hg,hlow⟩

theorem terminalExit (hs : cid ∈ S) (hN : 1 ≤ N) (hsm : x.subConc 0 (N+1) < 600*ddeg)
    (hex : Bool) (cls : ℕ) (P : List DP10)
    (ht : a + (x.subRawState (N-1)).total = 1)
    (hc : cls ≤ 2) (hnot : ¬ (cls = 2 ∧ a = 0))
    (hstart : poolLeBool DP10.leBool
      ((s3_table iid).poolAt (initialR a cls (subEffCol x hex false 0))) P = true)
    (hne : cid ≠ 355)
    (gate : AtExit x hex a cls eid pid_out em_out cid) :
    exitBound pid_out em_out N (subEffRawState x hex (N-1)) ((rightPath x hex P).run (N-1)) := by

  by_cases h : s3CidIdx cid = idx cls (rightFlag x a) (rightTau x a)
  · exact rightPaths X x hs hN hsm hex cls P ht hc hnot hstart hne h
  obtain ⟨hg,hl⟩ := terminalLower X x hs hN hsm hex cls P ht hc hnot hstart
  exact exitLower hl (gate hg h)


section
variable {L R : ℕ} (l : SubStripCtx C r 0 L) (x : SubStripCtx C r L R)
theorem capped5 (hs : cid ∈ S) (hL : 1 ≤ L) (hR : 1 ≤ R)
    (hD : intLen C r = L+R+2) {u : Plane}
    (d : M5CornerData C r L u) (hM5 : M5iSubCtx C r L R u l x)
    (hfam : IntervalNodeFamily C r .m5i)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (ht : (l.subRawState (L-1)).total + (x.subRawState (R-1)).total = 1)
    (hne : cid ≠ 355)

    (gate : AtExit x (decide ((unitNbs M.X u).card = 6)) (l.subRawState (L-1)).total
      (leftClass l) eid pid_out em_out cid) :
    bound5 l x u pid_in pid_out t em_in em_out := by
  have hd := ddeg_pos
  have hnnL := subStrip_subConc_nonneg l
  have hnnR := subStrip_subConc_nonneg x
  have hsmallL : l.subConc 0 (L + 1) < 600 * ddeg := by push_cast at hT; linarith [hM5.1]
  have hsmallR : x.subConc 0 (R + 1) < 600 * ddeg := by push_cast at hT; linarith [hM5.1]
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
  let hex := decide ((unitNbs M.X u).card = 6)
  have hp : hex = true → (subEffCol l false true (L-1)).hasR = true ∧
      (subEffCol x true false 0).hasL = true := by
    intro h
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hsl,hsr,_⟩ :=
      r30_m5i_hex_pin_flanks hL hR hD d l hsmallL x hsmallR hM5 hdeg_clean htri (of_decide_eq_true h)
    rw [← sub_rightSlot_isSome l false true (by omega : L-1 < L),
      ← sub_leftSlot_isSome x true false hR,hsl,hsr]
    exact ⟨rfl,rfl⟩
  obtain ⟨hc,hn⟩ := leftCaps l
  intro _
  exact terminalExit X x hs hR hsmallR hex (leftClass l) _ ht hc hn
    (bridge X l x hs hL hR hsmallL hsmallR u hex hp) hne gate


end

def Gate5 (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (n eid pout eo : ℕ) : Prop :=
  ∀ (L R : ℕ) (u : Plane) (l : SubStripCtx C r 0 L) (y : SubStripCtx C r L R),
    1 ≤ L → 1 ≤ R → intLen C r = L+R+2 → M5CornerData C r L u → M5iSubCtx C r L R u l y →
    (l.subRawState (L-1)).total + (y.subRawState (R-1)).total = 1 →
    AtExit y (decide ((unitNbs M.X u).card = 6)) (l.subRawState (L-1)).total
      (leftClass l) eid pout eo n

theorem terminal5 (hs : cid ∈ S) (h : Miss5 C rr cid) (hg : Gate5 C rr cid eid pid_out em_out) :
    StepGoal C CertData.nodeGeom r0 rule t pid_in pid_out em_in em_out := by
  apply corner5 X hs h.1
  intro L R u l y lf rf hab
  obtain ⟨hL,hR,hD,d,hm,ht,_,_,hne,_⟩ := hab
  exact capped5 X l y hs hL hR hD d hm h.1.1 (selected X hs).1.1 ht hne (hg L R u l y hL hR hD d hm ht)


theorem terminalLowerL (hs : cid ∈ S) (hN : 1 ≤ N) (hsm : l.subConc 0 (N+1) < 600*ddeg) (hex : Bool) :
    gl l hex (N-1) < s3_OFFR ∧
    poolLeBool DP10.leBool ((s3_table iid).poolAt (gl l hex (N-1)))
      ((leftPath l pid_in t em_in hex).run (N-1)) = true := by
  let p := leftPath l pid_in t em_in hex
  let g := gl l hex
  have he : ∀ j, (if hex then subEffCol l false true else l.subColState) j =
      subEffCol l false hex j := by intro j; cases hex <;> simp [subEffCol_false]
  have h1 : subEffCol l false hex 0 ≠ .st1L := by
    have hh := r30_sub_colState_zero_ne_st1L l hN
    simp only [subEffCol]; split_ifs <;> simp_all
  obtain ⟨h0,hstart⟩ := initLeft X hs _ (subEffCol_ne_st3 l hsm false hex 0) h1
  rw [← firstL l hsm hex] at h0
  have hi := (s3_edge_sound X.heid X.hspec (isS hs)).1
  have ht := l.sub_raw_total_le_one hsm (n := N-1) (by omega)
  have hb (k) (hk : k < N) := bound l false hex hsm hk (a := 0) (by omega)
  obtain ⟨hg,hed⟩ := prefixEdges (N := N-1) (T := s3_table iid) (g := g) (p := p.param) h0 (by
    intro j hj hjg
    dsimp only [p,leftPath]
    rw [he]
    exact (s3L_step_mem iid (hb j (by omega)) (min_le_left _ _) (l1_le l j) (nc_le l 0 j)
      hjg (subEffCol_ne_st3 l hsm false hex (j+1)) (lmem l hex hsm (by omega : j+1 < N))).2)
  have hlow := runLower (s3_closedOK hi) (g := g) (P := p) (N := N-1) (by
    dsimp only [p,g,leftPath]
    rw [firstL l hsm hex,he]
    exact hstart) hed
  exact ⟨hg,hlow⟩

def AtOpen (l : SubStripCtx C r 0 N) (eid : ℕ) :=
  let s := l.subRawState (N-1)
  let g := gl l false (N-1)
  g < s3_OFFR → leftClass l ≠ 2 →
    poolLeBool DP6.leBool (s3_open6 (s3_edgeIid.get eid) 1 2 (l.subColState (N-1)).hasR)
      (poolExtractRunToOpen6 (decide (2 ≤ N)) s.prevPrev.hasR (l.subColState (N-1)).hasR
        s.prev.hasL s.merged ((s3_table (s3_edgeIid.get eid)).poolAt g)) = true

theorem terminalOpen (hs : cid ∈ S) (hN : 2 ≤ N) (hsm : l.subConc 0 (N+1) < 600*ddeg)
    (ht : (l.subRawState (N-1)).total = 1) (gate : AtOpen l eid) :
    ntLeft l iid 1 2 pid_in t em_in := by
  unfold ntLeft ntLPath
  simp only [show N ≠ 1 by omega,↓reduceIte]
  by_cases he : leftClass l = 2
  · have hb := leftPaths X l hs (by omega) hsm false
    rw [ht,he,subEffCol_false] at hb
    exact hb
  obtain ⟨hg,hl⟩ := terminalLowerL X l hs (by omega) hsm false
  exact liftLower (fun h => openMono h) hl (gate hg he)

def GateNt (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (n eid pout eo : ℕ) : Prop :=
  (n = 353 → ∀ (L : ℕ) (u v : Plane) (l : SubStripCtx C r 0 L),
    intLen C r = L+0+3 → MntiCornerData C r L u v → MntiLeftCtx C r L u l →
    4 ≤ L → (l.subRawState (L-1)).total = 1 → AtOpen l eid) ∧
  (∀ (L R : ℕ) (u v : Plane) (y : SubStripCtx C r (L+1) R) (a cls : ℕ),
    intLen C r = L+R+3 → MntiCornerData C r L u v → MntiRightCtx C r L R v y →
    1 ≤ R → a + (y.subRawState (R-1)).total = 1 →
    cls ≤ 2 → ¬(cls = 2 ∧ a = 0) → ((n = 359 ∨ n = 361) ↔ cls = 1) →
    AtExit y false a cls eid pout eo n)

theorem terminalNt (hs : cid ∈ S) (h : MissNt C rr cid) (hg : GateNt C rr cid eid pid_out em_out) :
    StepGoal C CertData.nodeGeom r0 rule t pid_in pid_out em_in em_out := by
  have hn := lengthsNt h.2.2
  obtain ⟨hf,L,R,u,v,a,b,lf,rf,hD,d,hsum,hl0,hl,hr0,hr,hne,lli,rri,hff,hfl,hfr⟩ := h.1
  have hR0 : R = 0 → cid = 353 ∧ a = 1 ∧ 4 ≤ L := by
    intro hz
    obtain ⟨hb,hrf⟩ := hr0 hz
    have hnr : ¬(cid = 357 ∨ cid = 361) := fun e => Bool.false_ne_true (hrf.symm.trans (rri.mp e))
    have h354 : cid ≠ 354 := by
      intro he
      obtain ⟨_,_,_,h3,_⟩ := (hff (Or.inr (Or.inr he))).2.2.2.mp he
      omega
    have he : cid = 353 := by
      rcases hn with hh|hh|hh|hh
      · exact hh.1
      · exact (h354 hh.1).elim
      · exact (hnr (Or.inl hh.1)).elim
      · exact (hnr (Or.inr hh.1)).elim
    exact ⟨he,by omega,((hff (Or.inr (Or.inl he))).2.2.1.mp he).1⟩
  obtain ⟨cls,hcls,hnot,hiff,hzero,h0,hpos⟩ : ∃ cls : ℕ, cls ≤ 2 ∧ ¬(cls = 2 ∧ a = 0) ∧
      ((cid = 359 ∨ cid = 361) ↔ cls = 1) ∧ (R = 0 → cls = 2) ∧
      (L = 0 → a = 0 ∧ cls = 0) ∧
      (1 ≤ L → ∃ l : SubStripCtx C rr 0 L, MntiLeftCtx C rr L u l ∧
        (l.subConc 0 (L+1) < 600*ddeg → ntLeft l iid a cls pid_in t em_in)) := by
    by_cases hrz : R = 0
    · obtain ⟨he,ha,h4⟩ := hR0 hrz
      obtain ⟨l,hlc,ht,_⟩ := hl (by omega)
      refine ⟨2,by decide,by omega,by omega,fun _ => rfl,by omega,fun _ => ⟨l,hlc,fun hsm => ?_⟩⟩
      rw [ha]
      exact terminalOpen X l hs (by omega) hsm (ht.trans ha)
        (hg.1 he L u v l (by omega) d hlc h4 (ht.trans ha))
    have h1 : L ≤ 1 → ¬(cid = 359 ∨ cid = 361) := fun h e => by have := (hfl (lli.mp e)).1; omega
    by_cases hz : L = 0
    · have := h1 (by omega)
      exact ⟨0,by decide,by simp,by omega,by omega,fun _ => ⟨(hl0 hz).1,rfl⟩,by omega⟩
    obtain ⟨l,hlc,ht,he⟩ := hl (by omega)
    by_cases hone : L = 1
    · have := h1 (by omega)
      subst L
      refine ⟨0,by decide,by simp,by omega,by omega,by omega,fun _ => ⟨l,hlc,fun hsm => ?_⟩⟩
      have h0 : a = 0 := ht.symm.trans (shortTotal l hsm)
      rw [h0]
      exact shortL X hs l hsm
    obtain ⟨hcl,hbn⟩ := leftCaps l
    rw [ht] at hbn
    rw [leftFlag_eq] at he
    rw [he] at lli
    refine ⟨leftClass l,hcl,hbn,lli.trans (leftClass_one l).symm,by omega,by omega,
      fun _ => ⟨l,hlc,fun hsm => ?_⟩⟩
    have hb := leftPaths X l hs (by omega) hsm false
    rw [ht,subEffCol_false] at hb
    unfold ntLeft ntLPath
    simp only [hone,↓reduceIte]
    exact hb
  refine stepNt X rfl hs hf hD (selected X hs).1.1 d ?_ ?_
    (totL := a) (cls := cls) (by omega) hcls hnot h0 hpos ?_ ?_
  · intro h1
    rcases in1 X hs h1 with h | (h | h)
    · exact hfl (lli.mp h)
    · obtain ⟨h4,hτ⟩ := (hff (Or.inr (Or.inl h))).2.2.1.mp h
      exact ⟨by omega,hτ.1⟩
    · exact (hne h).elim
  · intro h1
    rcases out1 X hs h1 with h | (h | h)
    · exact hfr (rri.mp h)
    · obtain ⟨_,_,_,h3,_,hfR⟩ := (hff (Or.inr (Or.inr h))).2.2.2.mp h
      exact ⟨by omega,hfR⟩
    · exact (hne h).elim
  · intro h
    exact ⟨(hR0 h).2.1,Or.inr (Or.inl ⟨(hR0 h).1,hzero h⟩)⟩
  intro h
  obtain ⟨y,hy,he,_⟩ := hr h
  refine ⟨y,hy,fun hsm => ?_⟩
  have ht : a + (y.subRawState (R-1)).total = 1 := he.symm ▸ hsum
  have hb := terminalExit X y hs h hsm false cls
    ((s3_table iid).poolAt (initialR a cls (y.subColState 0))) ht hcls hnot (by
      rw [subEffCol_false]; exact assocRefl _) hne (hg.2 L R u v y a cls hD d hy h ht hcls hnot hiff)
  rw [subEffRawState_false] at hb
  exact hb


def TerminalChecks : Prop := ∀ {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (I em : Fin (numIntervals C) → ℕ) (r0 : Fin (numIntervals C)) (rule : RuleSpec)
    (t eid pin pout ei eo : ℕ) (f : Bool)
    (X : ContextB C CertData.nodeGeom I em r0 rule t eid pin pout ei eo f),
    let r := cycShift (numIntervals_pos C) r0 t
    let n := v10DPCanon (rule.nodes[t]'X.ht)
    n ∈ S → (Miss5 C r n → Gate5 C r n eid pout eo) ∧ (MissNt C r n → GateNt C r n eid pout eo)

theorem ofTerminalChecks (g : TerminalChecks) : CornerLeft := by
  constructor <;> intro M C I em r rule t id a b c d f X hs h
  · exact terminal5 X hs h ((g C I em r rule t id a b c d f X hs).1 h)
  · exact terminalNt X hs h ((g C I em r rule t id a b c d f X hs).2 h)

theorem allChecks (hc : R32.CleanChecks) (g : TerminalChecks) :
    R30.OnS ∧ G3bRoute.AllSteps ∧ G3bRoute.ExactGeom :=
  combinedChecks hc (ofTerminalChecks g).1 (ofTerminalChecks g).2
