module

public import Erdos1066.Lower19_72_R33Arm
public import Erdos1066.Lower19_72_R33Tree3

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
local notation "rr" => cycShift (numIntervals_pos C) r0 t
variable (l : SubStripCtx C r 0 N)
def RealCap (l : SubStripCtx C r 0 N) (hex : Bool) (i pin t ei : ℕ) : Prop :=
    poolLeBool DP6.leBool (s3_open6 i 1 2 (subEffCol l false hex (N-1)).hasR)
      (toOpen l pin t ei hex) = true

theorem treeEntry (hs : cid ∈ S) (hsm : l.subConc 0 (N+1) < 600*ddeg)
    (hex : Bool) (hn : 5 ≤ N) (hb : BadL l) (h0 : l.subColState 0 = .st2)
    (hh : holes (gl l hex (N-1)) iid = true)
    (htree : tree iid (N-3) 3815 (fast iid 3815) = true) :
    RealCap l hex iid pid_in t em_in := by
  let p := leftPath l pid_in t em_in hex
  let g := gl l hex
  have he : ∀ j, (if hex then subEffCol l false true else l.subColState) j =
      subEffCol l false hex j := by intro j; cases hex <;> simp [subEffCol_false]
  have h1 : subEffCol l false hex 0 ≠ .st1L := by simp [subEffCol,h0]
  obtain ⟨hinit,hstart⟩ := initLeft X hs _ (subEffCol_ne_st3 l hsm false hex 0) h1
  rw [← firstL l hsm hex] at hinit
  have hi := (s3_edge_sound X.heid X.hspec (isS hs)).1
  have ht := hb.2.1
  have hbd (k) (hk : k < N) := bound l false hex hsm hk (a := 0) (by omega)
  have step (j : ℕ) (hj : j < N-1) (hjg : g j < s3_OFFR) :
      s3_OFFL ≤ g (j+1) ∧ g (j+1) < s3_OFFR ∧ (g j,g (j+1),p.param j) ∈ (s3_table iid).edges := by
    dsimp only [p,leftPath]
    rw [he]
    exact s3L_step_mem iid (hbd j (by omega)) (min_le_left _ _) (l1_le l j) (nc_le l 0 j)
      hjg (subEffCol_ne_st3 l hsm false hex (j+1)) (lmem l hex hsm (by omega : j+1 < N))
  obtain ⟨hbound,hed⟩ := boundedPrefixes (N := N-1) (T := s3_table iid) (g := g) (p := p.param)
    hinit (fun j hj hjg => (step j hj hjg).2)
  have hlow := runLower (s3_closedOK hi) (g := g) (P := p) (N := 2) (by
    dsimp only [p,g,leftPath]
    rw [firstL l hsm hex,he]
    exact hstart) (fun j hj => hed j (by omega))
  have hc : g 2 = 3815 := by
    have h := secondAll (step 1 (by omega) (hbound _ (by omega))).1 (hbound _ (by omega))
    have hl1 := (l1_stable l (by omega : 2 ≤ N-1)).mp
      ((l1_spec l hsm (by omega)).mpr ⟨h0,hb.2.2.1⟩)
    obtain ⟨hp,hk,_,hm,_⟩ := r33_L (hbd 2 (by omega)) (min_le_left _ _) (l1_le l 2) (nc_le l 0 2)
      (hbound 2 (by omega))
    simp only [g,gl,second] at h ⊢
    rw [hp,hk,hm] at h
    simpa [hl1] using h
  have hfast : ((s3_table iid).poolAt (g 2)) = fast iid 3815 := by
    rw [hc,s3_table,CertRuleFastV2.mkFixTableV2_poolAt (by decide : 3815 < s3_NG)]; rfl
  rw [hfast] at hlow
  have hcut := treeSound (P := p) (g := g) (j := 2) (d := N-3) (i := iid)
    (by rw [hc]; exact htree) hlow (fun j hj => hed j (by omega))
    (by rw [show 2 + (N-3) = N-1 by omega]; exact hh)
  obtain ⟨_,_,_,_,hf,_⟩ := leftDecode X l hs hsm hex hn hb h0
  have hl : (ctrl l false hex 0 (N-1)).prev.hasL = (l.subRawState (N-1)).prev.hasL := by
    rw [l.subRawState_prev]; exact subEffCol_hasL_last l hex _
  unfold g at hcut
  rw [show 2 + (N-3) = N-1 by omega,cut,hf,hl] at hcut
  unfold RealCap toOpen
  dsimp only
  have heq : (if hex then subEffCol l false true (N-1) else l.subColState (N-1)) =
      subEffCol l false hex (N-1) := by cases hex <;> simp [subEffCol_false]
  rw [heq,decide_eq_true (by omega : 2 ≤ N)]
  exact hcut

theorem viaCap (hs : cid ∈ S) (hsm : l.subConc 0 (N+1) < 600*ddeg)
    (hex : Bool) (hn : 1 ≤ N) (hc : Cap l hex iid) : RealCap l hex iid pid_in t em_in := by
  have he : (if hex then subEffCol l false true (N-1) else l.subColState (N-1)) =
      subEffCol l false hex (N-1) := by cases hex <;> simp [subEffCol_false]
  unfold RealCap toOpen
  dsimp only
  rw [he]
  exact liftLower (fun h => openMono h) (terminalLowerL X l hs hn hsm hex).2 hc

theorem leftFine (hs : cid ∈ S) (hc : cid = 353) (hsm : l.subConc 0 (N+1) < 600*ddeg)
    (hex : Bool) (hn : 5 ≤ N) (hb : BadL l) (h0 : l.subColState 0 = .st2)
    (hnc : ¬ RealCap l hex iid pid_in t em_in) :
    7 ≤ N ∧ holes (gl l hex (N-1)) iid = true ∧ ¬ Cap l hex iid := by
  have hi := (Edge.restrict X.heid X.hspec (Or.inl hc)).1
  rw [hc] at hi
  have hcap : ¬ Cap l hex iid := fun h => hnc (viaCap X l hs hsm hex (by omega) h)
  have hh := Bool.eq_true_of_not_eq_false (mt (exactCap X l hs hc hsm hex hn hb h0).mpr hcap)
  refine ⟨?_,hh,hcap⟩
  by_contra! h
  apply hnc
  apply treeEntry X l hs hsm hex hn hb h0 hh
  rcases (show N = 5 ∨ N = 6 by omega) with rfl|rfl
  · exact List.all_eq_true.mp shortTwo _ hi
  · exact List.all_eq_true.mp shortThree _ hi
