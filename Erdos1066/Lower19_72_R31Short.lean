module

public import Erdos1066.Lower19_72_R31Five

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
attribute [local irreducible] s3_table s3A_gidOf s3B_gidOf s3L_gidOf s3R_gidOf s3_open6
  poolLeBool poolExtractRunToFrontier poolExtractRunToOpen6
set_option maxHeartbeats 650000
namespace Steps
noncomputable section
variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
  {I em : Fin (numIntervals C) → ℕ}
  {r0 r : Fin (numIntervals C)} {rule : RuleSpec}
  {t eid pid_in pid_out em_in em_out : ℕ} {is_first : Bool}
variable (X : ContextB C CertData.nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
local notation "cid" => v10DPCanon (rule.nodes[t]'X.ht)
variable {L4 R4 totL cls off : ℕ}

def lstate (c : V10ColState) : FrozenState :=
  ⟨.st0,c,false,false,0,0,false,c != .st2,⟨0,by decide⟩,0,⟨0,by decide⟩⟩
def initialL (c : V10ColState) := s3L_gidOf 0 (lstate c) (if c == .st2 then 1 else 0) 1
def seedL (i : ℕ) (c : V10ColState) := (s3_table i).poolAt (initialL c)

def rstate (a : ℕ) (c : V10ColState) : FrozenState :=
  ⟨.st0,c,false,false,a,0,false,false,⟨0,by decide⟩,0,⟨0,by decide⟩⟩

def initialR (a b : ℕ) (c : V10ColState) :=
  s3R_gidOf b 0 (rstate a c) (if a == 0 then 1 else 0)

def ntLPath (ctx : SubStripCtx C r 0 L4) (i pin t ei : ℕ) : Path :=
  let p := leftPath ctx pin t ei false
  {p with start := if L4 = 1 then seedL i (ctx.subColState 0) else p.start}

def ntLeft (ctx : SubStripCtx C r 0 L4) (i a b pin t ei : ℕ) :=
  let s := ctx.subRawState (L4-1)
  poolLeBool DP6.leBool (s3_open6 i a b (ctx.subColState (L4-1)).hasR)
    (poolExtractRunToOpen6 (decide (2 ≤ L4)) s.prevPrev.hasR (ctx.subColState (L4-1)).hasR
      s.prev.hasL s.merged ((ntLPath ctx i pin t ei).run (L4-1))) = true
def ntRight (ctx : SubStripCtx C r (L4+1) R4) (i a b pout eo : ℕ) :=
  let P := (s3_table i).poolAt (initialR a b (ctx.subColState 0))
  exitBound pout eo R4 (ctx.subRawState (R4-1)) ((rightPath ctx false P).run (R4-1))

theorem initLeft (hs : cid ∈ S) (c : V10ColState) (h3 : c ≠ .st3) (h1 : c ≠ .st1L) :
    initialL c < s3_OFFR ∧ poolLeBool DP10.leBool (seedL (s3_edgeIid.get eid) c)
      (start pid_in t em_in c) = true := by
  obtain ⟨_,_,_,⟨P,qa,hp,_,_,hl,_⟩,_⟩ := s3_edge_sound X.heid X.hspec (isS hs)
  obtain ⟨_,h,hp'⟩ := hl c h3 h1
  refine ⟨h,?_⟩
  rw [X.hfirst] at hp'
  simp only [start,input,poolGetStd13,hp]
  exact hp'

theorem initLPath (hs : cid ∈ S) (ctx : SubStripCtx C r 0 L4) (hL : 1 ≤ L4)
    (hsmall : ctx.subConc 0 (L4+1) < 600*ddeg) :
    poolLeBool DP10.leBool (ntLPath ctx (s3_edgeIid.get eid) pid_in t em_in).start
      (start pid_in t em_in (ctx.subColState 0)) = true := by
  dsimp only [ntLPath]
  split
  · exact (initLeft X hs _ (ctx.sub_colState_ne_st3 hsmall 0)
      (r30_sub_colState_zero_ne_st1L ctx hL)).2
  · exact assocRefl _

theorem shortTotal (ctx : SubStripCtx C r off 1)
    (hsmall : ctx.subConc 0 (1+1) < 600*ddeg) : (ctx.subRawState 0).total = 0 := by
  rw [SubStripCtx.subRawState]
  have hn := ctx.sub_colState_ne_st3 hsmall 0
  cases h : ctx.subColState 0 <;> first | rfl | exact (hn h).elim

theorem shortL (hs : cid ∈ S) (ctx : SubStripCtx C r 0 1)
    (hsmall : ctx.subConc 0 (1+1) < 600*ddeg) :
    ntLeft ctx (s3_edgeIid.get eid) 0 0 pid_in t em_in := by
  let c := ctx.subColState 0
  have hg := (initLeft X hs c (ctx.sub_colState_ne_st3 hsmall 0)
    (r30_sub_colState_zero_ne_st1L ctx (by decide))).1
  have hx := (s3_edge_sound X.heid X.hspec (isS hs)).2.2.2.2.2.2.1
    0 (if c == .st2 then 1 else 0) 1 (lstate c) (by rfl) (by decide)
    (by split <;> decide) (by decide) rfl (show 0+0 ≤ 1 by decide) hg
  exact hx

theorem shortR (hs : cid ∈ S) (ctx : SubStripCtx C r (L4+1) 1)
    (hsmall : ctx.subConc 0 (1+1) < 600*ddeg)
    (hcls : (cid = 359 ∧ cls = 1) ∨ (cid = 353 ∧ cls = 2) ∨ (cid = 352 ∧ cls = 0)) :
    ntRight ctx (s3_edgeIid.get eid) 1 cls pid_out em_out := by
  let c := ctx.subColState 0
  have hn : c ≠ .st3 := ctx.sub_colState_ne_st3 hsmall 0
  have hcl : cls ≤ 2 := by omega
  have hidx : s3CidIdx cid = (if cls == 1 then 5 else if cls == 2 then 1 else 0) := by
    rcases hcls with ⟨h,h'⟩|⟨h,h'⟩|⟨h,h'⟩ <;> rw [h,h'] <;> decide
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hbr,_,he⟩ := s3_edge_sound X.heid X.hspec (isS hs)
  have hg := (hbr 1 cls false false false c (by decide) hcl (by omega) hn (by simp)).2.1
  have hx := he cls 0 0 (rstate 1 c) (by rfl) hcl (by decide) (by decide) rfl hg
    (by omega) (by
      simp only [show decide (1 ≤ 0) = false by decide, show decide (2 ≤ 0) = false by decide,
        Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact hidx)
  have hc : (rstate 1 c).prev.is3 = false := by
    change c.is3 = false
    cases h : c <;> first | rfl | exact (hn h).elim
  rw [hc] at hx
  unfold ntRight exitBound
  change poolLeBool DP13.leBool (poolGetStd13 pid_out)
    (poolExtractRunToFrontier false false c.hasR c.hasL false false (em_out == 1) 0
      ((s3_table (s3_edgeIid.get eid)).poolAt (initialR 1 cls c))) = true
  exact hx
