module

public import Erdos1066.Lower19_72_R35ALocal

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
namespace A35
open Clean34 R33
open Corner.Repair
attribute [local irreducible] s3A_gidOf s3_gFS s3_gMeta s3_gKc s3_table table links
noncomputable section

variable (X : ContextB C CertData.nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
local notation "cid" => v10DPCanon (rule.nodes[t]'X.ht)
local notation "rr" => cycShift (numIntervals_pos C) r0 t
local notation "iid" => s3_edgeIid.get eid
local notation "pp" => cleanPath C rr pid_in t em_in

theorem past (hs : cid ∈ S) (u : Setup C rr false) {j z} (h : Walk C rr false j z)
    (hj : j ≤ intLen C rr - 3) :
    poolLeBool DP10.leBool (fast iid (z j)) ((pp).run j) = true := by
  have hn := u.ha rfl
  have hd := u.hd
  obtain ⟨hi,_,_,⟨P,qa,hp,hinit,_⟩,_⟩ := s3_edge_sound X.heid X.hspec (isS hs)
  obtain ⟨_,hentry⟩ := hinit _ (r30_effectiveFirst_ne_st3 (hn 0 (by omega)))
    (r30_effectiveFirst_ne_st1L _)
  have ha (k) (hk : k ≤ j) : z k < s3_NA := (h.2.1 k hk).2
  have he : fast iid (z j) = (s3_table iid).poolAt (z j) := by
    rw [s3_table,CertRuleFastV2.mkFixTableV2_poolAt (lt_trans (ha j le_rfl) (by decide : s3_NA < s3_NG))]
    rfl
  rw [he]
  refine runLower (s3_closedOK hi) (g := z) ?_ ?_
  · rw [h.1]
    rw [X.hfirst] at hentry
    simp only [cleanPath,start,input,poolGetStd13,hp]
    exact hentry
  · intro k hk
    have hg := ha k (by omega)
    have hx := h.2.2 k hk
    rw [links,ite_eq_left hg,noReset hn (by omega)] at hx
    obtain ⟨hy,h1,h2,h3,h4,h5,h6⟩ := va hg
    have he := (s3A_step_mem iid h1 h2 h3 h4 h5 h6
      (show (da (z k)).g < s3_NA by rwa [hy]) (nextNo hn (by omega : k < intLen C rr-3)) hx).2
    unfold AState.g at hy
    rw [hy] at he
    exact he

theorem close (hs : cid ∈ S) (h : ArmA C rr cid) {L : List DP10}
    (hl : poolLeBool DP10.leBool L ((pp).run (intLen C rr-3)) = true)
    (he : finish (st C rr (intLen C rr-3)) pid_out em_out L = true) :
    StepGoal C CertData.nodeGeom r0 rule t pid_in pid_out em_in em_out := by
  rw [st,ite_eq_right (Nat.lt_irrefl _)] at he
  exact cleanA X hs h (exitLower hl he)

theorem through (hs : cid ∈ S) (u : Setup C rr false) {j z} (h : Walk C rr false j z)
    (hj : j ≤ intLen C rr - 3) (d : ℕ) :
    poolLeBool DP10.leBool (Replay (cleanParam C rr) j (fast iid (z j)) d)
      ((pp).run (j+d)) = true :=
  replayLower (P := pp) d (past X hs u h hj)
