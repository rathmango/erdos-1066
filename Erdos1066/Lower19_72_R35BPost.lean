module

public import Erdos1066.Lower19_72_R35BGeom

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
variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
  {I em : Fin (numIntervals C) → ℕ}
  {r0 r : Fin (numIntervals C)} {rule : RuleSpec}
  {t eid pid_in pid_out em_in em_out : ℕ} {is_first : Bool}
namespace B35
open Clean34 R33
open Erdos1066.Lower19_72.CertRuleNat
open Erdos1066.Lower19_72.OuterV6Classes
open Erdos1066.Lower19_72.GeomPentagon
noncomputable section
local notation "N" => intLen C r - 3
local notation "m" => bAnc C r
variable {n : ℕ}

theorem subJump {off sz : ℕ} {ctx : SubStripCtx C r off sz}
    (hs : ctx.subConc 0 (sz+1) < 600*ddeg) {i : ℕ} (hp : ctx.SubIsPipe2Step i) :
    (ctx.subRawState i).total = 0 ∧ (ctx.subRawState (i+1)).total = 1 ∧
    (ctx.subRawState (i+1)).age = 0 := by
  obtain ⟨hi,h1,h2,hn⟩ := hp
  have hb := ctx.subRawBranch_spec hs hi
  have hx := (ctx.subRawState_prev i).trans h1
  have h0 := frozenEntry_two_zero (ctx.subRawState i) (i+2) (ctx.subRawState_oneXValid i) (Or.inl hx)
  have hm : (ctx.subRouteAt i).budget = .absent := by
    unfold SubStripCtx.subRouteAt; simp [dite_eq_left hi,hn]
  have hr := congrArg V10Route.budget hb.2.1
  change (ctx.subRawBranch i).budget = _ at hr
  rw [hm] at hr
  have ht := hb.1
  simp only [frozenBranches,hx,h2,and_self,reduceCtorEq,↓reduceIte,h0,
    List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at ht
  have ha : (ctx.subRawBranch i).addTele = 1 ∧ (ctx.subRawBranch i).age = 0 := by
    rcases ht with h|h|h
    · rw [h] at hr; contradiction
    · rw [h]; exact ⟨rfl,rfl⟩
    · rw [h] at hr; contradiction
  have he : (ctx.subRawState (i+1)).total = (ctx.subRawState i).total + 1 := by
    change (frozenAdvance (ctx.subRawState i) (i+2) (ctx.subColState (i+1)) (ctx.subRawBranch i)).total = _
    simp only [FrozenState.total,frozenAdvance,h2,runDefect,ctx.subRawState_has60_false hs (by omega : i < sz),
      hb.2.2,ha.1,reduceCtorEq,Bool.or_self,Bool.false_eq_true,↓reduceIte]
    omega
  have := ctx.sub_raw_total_le_one hs hi
  exact ⟨by omega,by omega,ha.2⟩

theorem postAge (u : Setup C r true) (ht : intTEff C r < ((1200 : ℤ) : ℝ)*ddeg)
    (h : Anchored C r n) {k} (hk : k < N) (hm : m+2 ≤ k) (hp : Hit C r k)
    {sz} (ctx : SubStripCtx C r (m+2) sz) (hz : m+2+sz+2 = intLen C r)
    (hτ : ∀ j : Fin (sz+1), ctx.τ j = intConc C r (m+2+j.val))
    (hu : ∀ i : Fin sz, ctx.U i = v10Upper C r (m+2+i.val+1)) :
    (ctx.subRawState (sz-1)).total = 1 ∧ (ctx.subRawState (sz-1)).age = min 3 ((N-(k+1):ℕ):ℤ) := by
  have hs := subStrip_subConc_lt_of_disjoint_credit u.hs ht (anchorCredit h) le_rfl hτ
  let i := k-(m+2)
  have hi : i+1 < sz := by unfold i; omega
  have he : m+2+i = k := by unfold i; omega
  obtain ⟨a,b,c⟩ := (hitIff u (by omega) hk).mp hp
  have h1 (j) (hj : j < sz) : ctx.subColState j = .st2 ↔ v10ColState C r (m+2+j+1) = .st2 := by
    rw [ctx.sub_colState_st2_iff hs hj,hu,v10ColState_st2_iff]
  have hx : ctx.SubIsPipe2Step i := by
    refine ⟨hi,(h1 _ (by omega)).mpr ?_,(h1 _ hi).mpr ?_,?_⟩
    · rwa [he]
    · rwa [← Nat.add_assoc,he]
    · rwa [he]
  obtain ⟨_,ha,hb⟩ := subJump hs hx
  have hle : sz-1 < sz := by omega
  have hc := ctx.subRawState_total_mono hs (n₁ := i+1) (by omega) hle
  have hd := ctx.sub_raw_total_le_one hs hle
  exact ⟨by omega,by rw [SubStripCtx.subRawState_age_from_zero hs (by omega) hle ha hb,
    show sz-1-(i+1) = N-(k+1) by omega]⟩

theorem postExists (u : Setup C r true) (ht : intTEff C r < ((1200 : ℤ) : ℝ)*ddeg)
    (h : Anchored C r n) {k} (hk : k < N) (hm : m+2 ≤ k) (hp : Hit C r k) :
    ∃ sz ctx, BPost C r sz ctx := by
  let sz := N-(m+2)+1
  have hz : m+2+sz+2 = intLen C r := by unfold sz; omega
  obtain ⟨ctx,hτ,hu⟩ := SubStripCtx.exists_ofCleanWin (intTEff_le_five_pi_div_six ht) hz.le
    (fun j hj => cleanAt_of_cleanStrip u.hs (by omega))
  exact ⟨sz,ctx,by omega,hz,hτ,hu,(postAge u ht h hk hm hp ctx hz hτ hu).1⟩

theorem uniquePost (u : Setup C r true) (ht : intTEff C r < ((1200 : ℤ) : ℝ)*ddeg)
    (h : Anchored C r n) {j k} (hj : m+2 ≤ j) (hjk : j < k) (hk : k < N)
    (hp : Hit C r j) (hq : Hit C r k) : False := by
  obtain ⟨sz,ctx,_,hz,hτ,hu,_⟩ := postExists u ht h hk (by omega) hq
  have hs := subStrip_subConc_lt_of_disjoint_credit u.hs ht (anchorCredit h) le_rfl hτ
  have jump (l) (hl : m+2 ≤ l) (he : l < N) (hh : Hit C r l) :
      ctx.SubIsPipe2Step (l-(m+2)) := by
    obtain ⟨a,b,c⟩ := (hitIff u (by omega) he).mp hh
    have h1 (i) (hi : i < sz) : ctx.subColState i = .st2 ↔ v10ColState C r (m+2+i+1) = .st2 := by
      rw [ctx.sub_colState_st2_iff hs hi,hu,v10ColState_st2_iff]
    refine ⟨by omega,(h1 _ (by omega)).mpr ?_,(h1 _ (by omega)).mpr ?_,?_⟩
    · rwa [Nat.add_sub_of_le hl]
    · rwa [← Nat.add_assoc,Nat.add_sub_of_le hl]
    · rwa [Nat.add_sub_of_le hl]
  have hp' := (subJump hs (jump j hj (by omega) hp)).2.1
  have hq' := (subJump hs (jump k (by omega) hk hq)).1
  have := ctx.subRawState_total_mono hs (n₁ := j-(m+2)+1) (n₂ := k-(m+2)) (by omega) (by omega)
  omega
