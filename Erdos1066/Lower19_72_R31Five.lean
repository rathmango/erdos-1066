module

public import Erdos1066.Lower19_72_R31Clean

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
namespace Steps
noncomputable section
variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
  {I em : Fin (numIntervals C) → ℕ}
  {r0 r : Fin (numIntervals C)} {rule : RuleSpec}
  {t eid pid_in pid_out em_in em_out : ℕ} {is_first : Bool}
variable (X : ContextB C CertData.nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
local notation "cid" => v10DPCanon (rule.nodes[t]'X.ht)
variable {L4 R4 off : ℕ}

def leftPath (ctx : SubStripCtx C r 0 L4) (pin t ei : ℕ) (hex : Bool) : Path :=
  let col := if hex then subEffCol ctx false true else ctx.subColState
  ⟨start pin t ei (col 0), fun k => (ctx.subRawBranch k).params (ctx.subRawState k) (col (k+1)), L4-1⟩

def toOpen (ctx : SubStripCtx C r 0 L4) (pin t ei : ℕ) (hex : Bool) :=
  let c := if hex then subEffCol ctx false true (L4-1) else ctx.subColState (L4-1)
  let s := ctx.subRawState (L4-1)
  poolExtractRunToOpen6 (decide (2 ≤ L4)) s.prevPrev.hasR c.hasR s.prev.hasL s.merged
    ((leftPath ctx pin t ei hex).run (L4-1))

def rightPath (ctx : SubStripCtx C r off R4) (hex : Bool) (P : List DP10) : Path :=
  let s := if hex then subEffRawState ctx true else ctx.subRawState
  ⟨P, fun k => (ctx.subRawBranch k).params (s k) (ctx.subColState (k+1)), R4-1⟩

def exitBound (pout eo n : ℕ) (s : FrozenState) (P : List DP10) :=
  poolLeBool DP13.leBool (poolGetStd13 pout)
    (poolExtractRunToFrontier (decide (2 ≤ n)) s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged
      false (eo == 1) 0 P) = true

open Classical in
def mid5 (l : SubStripCtx C r 0 L4) (a : SubStripCtx C r L4 R4)
    (u : Plane) (hex : Bool) (P : List DP6) :=
  if hex then poolBridgeMid5ToRun true true true true true true 1 (subEffCol a true false 0).qExt P
  else
    let al := decide (dist u (ivQ C r L4) = 1)
    let ar := decide (dist u (ivQ C r (L4+1)) = 1)
    let sl := decide (∃ s, subRightSlot l false false (L4-1) = some s ∧ dist u s = 1)
    let sr := decide (∃ s, subLeftSlot a false false 0 = some s ∧ dist u s = 1)
    let ext := 4 - (if al then 1 else 0) - (if ar then 1 else 0) - (if sl then 1 else 0) -
      (if sr then 1 else 0)
    poolBridgeMid5ToRun (l.subColState (L4-1)).hasR (a.subColState 0).hasL
      al ar sl sr ext (a.subColState 0).qExt P

def bound5 (l : SubStripCtx C r 0 L4) (a : SubStripCtx C r L4 R4)
    (u : Plane) (pin pout t ei eo : ℕ) : Prop :=
  let hex := decide ((unitNbs M.X u).card = 6)
  let P := toOpen l pin t ei hex
  P ≠ [] → exitBound pout eo R4 (subEffRawState a hex (R4-1))
    ((rightPath a hex (mid5 l a u hex P)).run (R4-1))

theorem Path.edgeLeft (p q : Path) (k : ℕ) (h : k < p.len) :
    (k,k+1,p.param k) ∈ (p.both q).edges :=
  List.mem_append.mpr (Or.inl (p.edge k h))
theorem Path.edgeRight (p q : Path) (k : ℕ) (h : k < q.len) :
    (p.len+1+k,p.len+1+(k+1),q.param k) ∈ (p.both q).edges :=
  List.mem_append.mpr (Or.inr (q.mem _ _ h))

theorem leftShare {u : Plane} (ctx : SubStripCtx C r 0 L4)
    (hsmall : ctx.subConc 0 (L4+1) < 600*ddeg)
    (hu : ∀ i : Fin L4, ctx.U i = if i.val + 1 < L4 then v10Upper C r (i.val + 1)
      else (v10Upper C r (i.val+1)).erase u)
    (hf : 2 ≤ L4 ∧ LFreeAt C r) : ctx.subColState 0 = .st2 ∧ 2 ≤ L4 := by
  obtain ⟨h2,hLF⟩ := hf
  have hU : ctx.U ⟨0,by omega⟩ = apexUpper C r 0 := by
    rw [hu]; dsimp only; rw [ite_eq_left (by omega), v10Upper_succ]
  have hle := ctx.sub_col_card_le_two hsmall ⟨0,by omega⟩
  refine ⟨(ctx.sub_colState_st2_iff hsmall (by omega)).mpr ?_,h2⟩
  rw [hU] at hle ⊢
  have := hLF.2.2; omega

theorem rightShare {u : Plane} (ctx : SubStripCtx C r off R4)
    (hsmall : ctx.subConc 0 (R4+1) < 600*ddeg)
    (hd : intLen C r = off + R4 + 2)
    (hu : ∀ i : Fin R4, ctx.U i = if i.val = 0 then (v10Upper C r (off+1)).erase u
      else v10Upper C r (off + i.val + 1))
    (hf : 2 ≤ R4 ∧ RFreeAt C r (intLen C r-3)) :
    ∀ h : R4-1 < R4, (ctx.U ⟨R4-1,h⟩).card = 2 := by
  intro h
  obtain ⟨h2,hRF⟩ := hf
  have hU : ctx.U ⟨R4-1,h⟩ = apexUpper C r (intLen C r - 3) := by
    rw [hu]; dsimp only
    rw [ite_eq_right (by omega), v10Upper_succ, show off + (R4-1) = intLen C r - 3 by omega]
  have hle := ctx.sub_col_card_le_two hsmall ⟨R4-1,h⟩
  rw [hU] at hle ⊢
  have := hRF.2.2.2; omega

theorem step5 (hr : r = cycShift (numIntervals_pos C) r0 t) (hs : cid ∈ S)
    {u5 : Plane} (hfam : IntervalNodeFamily C r .m5i) (hL4 : 1 ≤ L4) (hR4 : 1 ≤ R4)
    (hD : intLen C r = L4 + R4 + 2) (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (d : M5CornerData C r L4 u5)
    (ctxL : SubStripCtx C r 0 L4) (ctxR : SubStripCtx C r L4 R4)
    (hM5 : M5iSubCtx C r L4 R4 u5 ctxL ctxR)
    (hlfS : em_in = 1 → 2 ≤ L4 ∧ LFreeAt C r)
    (hrfS : em_out = 1 → 2 ≤ R4 ∧ RFreeAt C r (intLen C r - 3))
    (hb : bound5 ctxL ctxR u5 pid_in pid_out t em_in em_out) :
    StepGoal C CertData.nodeGeom r0 rule t pid_in pid_out em_in em_out := by
  classical
  subst hr
  obtain ⟨hi,ho,he⟩ := ends X hs
  intro F hcov hP hinv
  have hd := ddeg_pos
  have hnnL := subStrip_subConc_nonneg ctxL
  have hnnR := subStrip_subConc_nonneg ctxR
  have hsmallL : ctxL.subConc 0 (L4 + 1) < 600 * ddeg := by push_cast at hT; linarith [hM5.1]
  have hsmallR : ctxR.subConc 0 (R4 + 1) < 600 * ddeg := by push_cast at hT; linarith [hM5.1]
  have hdeg_clean : ∀ j, 1 ≤ j → j < intLen C (cycShift (numIntervals_pos C) r0 t) → j ≠ L4 + 1 →
      (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) j)).card = 4 := by
    cases hfam with
    | m5i _ c _ _ h5 _ =>
      intro j hj1 hj2 hjne
      have hc_eq : c.val = L4 := by
        by_contra hne
        have h4 := h5.2 ⟨L4, by omega⟩ (fun h => hne (congrArg Fin.val h).symm)
        change (unitNbs M.X (ivP C (cycShift (numIntervals_pos C) r0 t) (L4 + 1))).card = 4 at h4
        have h5' := d.hdeg; omega
      have hne' : (⟨j - 1, by omega⟩ :
          Fin (intLen C (cycShift (numIntervals_pos C) r0 t) - 1)) ≠ c := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      have h4 := h5.2 ⟨j - 1, by omega⟩ hne'
      simpa only [show j - 1 + 1 = j by omega] using h4
  have htri : ∀ j < intLen C (cycShift (numIntervals_pos C) r0 t),
      isTriEdge M.X C (intVert C (cycShift (numIntervals_pos C) r0 t) j) := by
    cases hfam with
    | m5i _ _ _ _ _ htri' => intro j hj; exact htri' ⟨j, hj⟩
  have htri0 : isTriEdge M.X C (deg3Idx C (cycShift (numIntervals_pos C) r0 t)) := by
    have := htri 0 (by omega); rwa [intVert_zero] at this
  have hnm1 : (CertData.nodeGeom (rule.nodes[t]'X.ht)).isM1 = false := by
    by_contra h
    exact (X.hg.hm1_nt t X.ht (by simpa using h)).2.2 htri0
  have hhasT := X.hasT_of (nz hs) hnm1
  have hnmE : ¬ IsM1Edge C (cycShift (numIntervals_pos C) r0 t) := fun h => by
    have := h.1; omega
  have hnot_m1In := X.not_m1In hnm1 hinv
  have hsh_in : em_in = 1 → t ≠ 0 → ctxL.subColState 0 = .st2 :=
    fun h _ => (leftShare ctxL hsmallL hM5.2.2.1 (hlfS h)).1
  have hcard : em_out = 1 → (ctxR.U ⟨R4-1,by omega⟩).card = 2 :=
    fun h => rightShare ctxR hsmallR hD hM5.2.2.2.2 (hrfS h) _
  unfold bound5 at hb
  by_cases hdeg6 : (unitNbs M.X u5).card = 6
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hLslot, _, _, hr0ne, _⟩ :=
      r30_m5i_hex_pin_flanks hL4 hR4 hD d ctxL hsmallL ctxR hsmallR hM5 hdeg_clean htri hdeg6
    rw [decide_eq_true hdeg6] at hb
    let p := leftPath ctxL pid_in t em_in true
    let P := toOpen ctxL pid_in t em_in true
    let q := rightPath ctxR true (mid5 ctxL ctxR u5 true P)
    obtain ⟨anchor, nextBase, GR, hEsep, hWx, hRG, hWG, hown, hPG, hPne⟩ :=
      m5i_run_hex_v2 X.hg X.hcf X.ht hnm1 hhasT hL4 hR4 hD d ctxL hsmallL ctxR hsmallR hM5
        hdeg_clean htri hcov hP hinv hnot_m1In hsh_in false (fun _ h => (noM1 hi h).elim) hdeg6
        (p.both q) (p.closedBoth q) id (fun k => p.len+1+k) P
        (by
          intro P13 h
          rw [startEq hi h,id_eq,p.left q 0 (Nat.zero_le _)]
          exact assocRefl _)
        (fun _ h => (noM1 hi h).elim)
        (fun k hk => p.edgeLeft q k hk)
        (by rw [id_eq,p.left q (L4-1) (le_refl _)]; exact assocRefl _)
        (by
          intro _
          rw [p.right q 0 (Nat.zero_le _)]
          exact assocRefl _)
        (fun _ k hk => p.edgeRight q k hk)
    rw [p.right q (R4-1) (le_refl _)] at hPG
    have hx := hb hPne
    unfold exitBound at hx
    exact m5i_exitB X hnm1 hnmE hL4 hR4 hD d ctxL ctxR hsmallR hM5 hdeg_clean htri true hEsep hWx
      hRG hWG hown hPG
      (fun _ _ u0 hu0 => by have := hLslot.symm.trans hu0; cases this; exact hr0ne)
      hcard ho rfl (fun h => by rw [h] at hx; exact hx) (fun h => by rw [h] at hx; exact hx)
      (fun h => by omega)
  · have hdeg5 : (unitNbs M.X u5).card ≤ 5 := by
      have := M.deg_le_six (r30_m5_u5_mem_X d); omega
    rw [decide_eq_false hdeg6] at hb
    let p := leftPath ctxL pid_in t em_in false
    let P := toOpen ctxL pid_in t em_in false
    let q := rightPath ctxR false (mid5 ctxL ctxR u5 false P)
    obtain ⟨anchor, nextBase, GR, hEsep, hWx, hRG, hWG, hown, hPG, hPne⟩ :=
      m5i_run_budget_v2 X.hg X.hcf X.ht hnm1 hhasT hL4 hR4 hD d ctxL hsmallL ctxR hsmallR hM5
        hdeg_clean htri hcov hP hinv hnot_m1In hsh_in false (fun _ h => (noM1 hi h).elim) hdeg5
        (p.both q) (p.closedBoth q) id (fun k => p.len+1+k) P
        (by
          intro P13 h
          rw [startEq hi h,id_eq,p.left q 0 (Nat.zero_le _)]
          exact assocRefl _)
        (fun _ h => (noM1 hi h).elim)
        (fun k hk => p.edgeLeft q k hk)
        (by rw [id_eq,p.left q (L4-1) (le_refl _)]; exact assocRefl _)
        (by
          intro rt al ar sl sr ext _
          rw [p.right q 0 (Nat.zero_le _)]
          exact assocRefl _)
        (fun _ k hk => p.edgeRight q k hk)
    rw [p.right q (R4-1) (le_refl _)] at hPG
    have hx := hb hPne
    unfold exitBound at hx
    exact m5i_exitB X hnm1 hnmE hL4 hR4 hD d ctxL ctxR hsmallR hM5 hdeg_clean htri false hEsep hWx
      hRG hWG hown hPG
      (fun _ h => by cases h)
      hcard ho rfl (fun h => by rw [h] at hx; exact hx) (fun h => by rw [h] at hx; exact hx)
      (fun h => by omega)
