module

public import Erdos1066.Lower19_72_R33Gate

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
variable {off N k a : ℕ}

namespace Repair
attribute [local irreducible] s3L_gidOf s3R_gidOf s3_gFS s3_gMeta s3_table s3_open6
variable (X : ContextB C CertData.nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
local notation "cid" => v10DPCanon (rule.nodes[t]'X.ht)
local notation "iid" => s3_edgeIid.get eid
variable (l : SubStripCtx C r 0 N) (x : SubStripCtx C r off N)
theorem leftDecode (hs : cid ∈ S) (hsm : l.subConc 0 (N+1) < 600*ddeg) (hex : Bool)
    (hn : 5 ≤ N) (hb : BadL l) (h0 : l.subColState 0 = .st2) :
    let g := gl l hex (N-1)
    g < s3_OFFR ∧ s3_gPh.get g = 2 ∧ s3_gKc.get g = 4 ∧ s3_gMeta.get g = 6 ∧
      s3_gFS.get g = ctrl l false hex 0 (N-1) ∧ (s3_gFS.get g).reqNext = false := by
  obtain ⟨_,ht,hp,j,hj,hj',hz⟩ := hb
  have he := (l1_spec l hsm (by omega)).mpr ⟨h0,hp⟩
  have hnc : nc l 0 (N-1) = 0 := by
    have h := nc_le l 0 (N-1)
    have h' : nc l 0 (N-1) ≠ 1 := fun e => (nc_pipe l hsm hp).mp e j (by omega) hj' hz
    omega
  have hg := (terminalLowerL X l hs (by omega) hsm hex).1
  obtain ⟨hp',hk,hs',hm,hr⟩ := r33_L (bound l false hex hsm (by omega : N-1 < N)
    (a := 0) (by omega)) (min_le_left _ _) (l1_le l _) (nc_le l _ _) hg
  refine ⟨hg,hp',hk.trans (by omega),by unfold gl; omega,hs',?_⟩
  rw [gl,hs']
  change (l.subRawState (N-1)).reqNext = false
  apply Bool.eq_false_iff.mpr
  intro h
  have := (l.subRawState_reqNext hsm (by omega) h).1
  omega

theorem exactCap (hs : cid ∈ S) (hc : cid = 353) (hsm : l.subConc 0 (N+1) < 600*ddeg)
    (hex : Bool) (hn : 5 ≤ N) (hb : BadL l) (h0 : l.subColState 0 = .st2) :
    Cap l hex iid ↔ holes (gl l hex (N-1)) iid = false := by
  obtain ⟨hg,hp,hk,hm,hf,hr⟩ := leftDecode X l hs hsm hex hn hb h0
  have hi := (Edge.restrict X.heid X.hspec (Or.inl hc)).1
  rw [hc] at hi
  have h := rowL hg hi hp hk hm hr
  have hl : (ctrl l false hex 0 (N-1)).prev.hasL = (l.subRawState (N-1)).prev.hasL := by
    rw [l.subRawState_prev]; exact subEffCol_hasL_last l hex _
  rw [checkL,hf,hl] at h
  rw [← Bool.not_eq_true',← h]
  unfold Cap
  rw [decide_eq_true (by omega : 2 ≤ N)]
  exact Iff.rfl
