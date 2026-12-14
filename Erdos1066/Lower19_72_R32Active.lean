module

public import Erdos1066.Lower19_72_R32Good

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
local notation "rr" => cycShift (numIntervals_pos C) r0 t
local notation "iid" => s3_edgeIid.get eid
theorem active357 (hs : cid ∈ S) (h : GoodNt C rr cid) (hc : cid = 357) :
    StepGoal C CertData.nodeGeom r0 rule t pid_in pid_out em_in em_out := by
  obtain ⟨hf,L,R,u,v,a,b,lf,rf,hex,hD,d,hsum,hl0,hl,hr0,hr,hne,lli,rri,hff,hfl,hfr⟩ := h
  have hrTrue := rri.mp (Or.inl hc)
  have hfR := hfr hrTrue
  have hR := hfR.1
  obtain ⟨cls,hcls,hn,hn1,h0,hpos⟩ : ∃ cls : ℕ, cls ≤ 2 ∧ ¬(cls = 2 ∧ a = 0) ∧ cls ≠ 1 ∧
      (L = 0 → a = 0 ∧ cls = 0) ∧
      (1 ≤ L → ∃ l : SubStripCtx C rr 0 L, MntiLeftCtx C rr L u l ∧
        (l.subConc 0 (L+1) < 600*ddeg → ntLeft l iid a cls pid_in t em_in)) := by
    by_cases hz : L = 0
    · exact ⟨0,by decide,by simp,by decide,fun _ => ⟨(hl0 hz).1,rfl⟩,by omega⟩
    obtain ⟨l,hlc,_,ht,he⟩ := hl (by omega)
    by_cases hone : L = 1
    · subst L
      refine ⟨0,by decide,by simp,by decide,by omega,fun _ => ⟨l,hlc,fun hsm => ?_⟩⟩
      have h0 : a = 0 := ht.symm.trans (shortTotal l hsm)
      rw [h0]
      exact shortL X hs l hsm
    obtain ⟨hcl,hbn⟩ := leftCaps l
    rw [ht] at hbn
    rw [leftFlag_eq] at he
    have hn : leftClass l ≠ 1 := by
      intro h
      have hh := lli.mpr (he.trans ((leftClass_one l).mp h))
      omega
    refine ⟨leftClass l,hcl,hbn,hn,by omega,fun _ => ⟨l,hlc,fun hsm => ?_⟩⟩
    have hb := leftPaths X l hs (by omega) hsm false
    rw [ht,subEffCol_false] at hb
    unfold ntLeft ntLPath
    simp only [hone,↓reduceIte]
    exact hb
  refine stepNt X rfl hs hf hD (selected X hs).1.1 d ?_ (fun _ => hfR)
    (totL := a) (cls := cls) (by omega) hcls hn h0 hpos (by omega) ?_
  · intro h
    have := in1 X hs h
    omega
  intro h
  obtain ⟨y,hy,_,he,he'⟩ := hr h
  refine ⟨y,hy,fun hsm => ?_⟩
  have ht : a + (y.subRawState (R-1)).total = 1 := he.symm ▸ hsum
  have hr' := ntRFlag y hsm ht he' hex
  rw [hr'] at rri
  have hliff : (cid = 359 ∨ cid = 361) ↔ cls = 1 := by omega
  have hi := activeIdx (rt := rightTau y a) hliff rri (Or.inr (Or.inl hc))
  have hb := rightPaths X y hs (by omega) hsm false cls
    ((s3_table iid).poolAt (initialR a cls (y.subColState 0))) ht hcls hn (by
      rw [subEffCol_false]; exact assocRefl _) hne hi
  rw [subEffRawState_false] at hb
  exact hb

theorem good5 : Covers Good5 := by
  intro M C I em r rule t id a b c d f X hs h
  exact fit5Step X hs (good5Fit hs (selected X hs).1.1 h)

theorem goodNt : Covers GoodNt := by
  intro M C I em r rule t id a b c d f X hs h
  by_cases he : v10DPCanon (rule.nodes[t]'X.ht) = 357
  · exact active357 X hs h he
  exact fitNtStep X hs (ntFit hs (selected X hs).1.1 h he)
