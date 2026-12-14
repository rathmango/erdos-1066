module

public import Erdos1066.Lower19_72_R32Local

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

def codeKind (g : ℕ) := (s3_gCode.get g - 20000000000000) / 400000
def matchesL (g : ℕ) := codeKind g == 30 || codeKind g == 38

def checkL (g i : ℕ) :=
  let s := s3_gFS.get g
  poolLeBool DP6.leBool (s3_open6 i 1 2 s.prev.hasR)
    (poolExtractRunToOpen6 true s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged ((s3_table i).poolAt g))

def gateL (g : ℕ) :=
  if matchesL g then
    let s := s3_gFS.get g
    s3_fsBound s && s3_gCode.get g == s3L_rawCode (codeKind g / 8) s 3 0 &&
      (s.reqNext || (List.range s3_Ninp).all (checkL g))
  else true

def failedG := 4143
def failedI := 0
theorem gateFailure : gateL failedG = false := by decide +kernel

theorem witnessed :
    failedG < s3_OFFR ∧ s3_OFFL ≤ failedG ∧ failedI < s3_Ninp ∧
    s3_gMeta.get failedG = 6 ∧ s3_gKc.get failedG = 4 ∧
    (s3_gFS.get failedG).reqNext = false ∧ (s3_gFS.get failedG).total = 1 ∧
    checkL failedG failedI = false := by decide +kernel

attribute [local irreducible] s3L_gidOf s3R_gidOf s3_gFS s3_gMeta s3_table s3_open6
open Local
variable (X : ContextB C CertData.nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
local notation "cid" => v10DPCanon (rule.nodes[t]'X.ht)
local notation "rr" => cycShift (numIntervals_pos C) r0 t
local notation "iid" => s3_edgeIid.get eid
variable {L R : ℕ} (l : SubStripCtx C r 0 L) (x : SubStripCtx C r L R)

def Cap (l : SubStripCtx C r 0 L) (hex : Bool) (i : ℕ) :=
  let s := l.subRawState (L-1)
  let c := subEffCol l false hex (L-1)
  let g := gl l hex (L-1)
  poolLeBool DP6.leBool (s3_open6 i 1 2 c.hasR)
    (poolExtractRunToOpen6 (decide (2 ≤ L)) s.prevPrev.hasR c.hasR s.prev.hasL s.merged
      ((s3_table i).poolAt g)) = true

theorem capFour (hs : cid ∈ S) (hL : L = 4) (hsm : l.subConc 0 (L+1) < 600*ddeg)
    (hh : BadL l) (h0 : l.subColState 0 = .st2) (hf : leftFlag l = false)
    (hex : Bool) : Cap l hex iid := by
  subst L
  obtain ⟨_,ht,hp,j,hj,hj',hz⟩ := hh
  have he : j = 3 := by omega
  subst j
  have h2 : l.subColState 2 = .st2 := hp.2.2.1
  have hl := (l1_spec l hsm (by decide)).mpr ⟨h0,hp⟩
  have hn : nc l 0 3 = 0 := by simp [nc,nextNC,hz]
  have hpp : (l.subRawState 3).prevPrev = .st2 := (l.subRawState_prevPrev 2).trans h2
  have hpr := (l.subRawState_prev 3).trans hz
  have hc : subEffCol l false hex 3 = .st0 := by simp [subEffCol,hz]
  have hf' : (l.subRawState 3).leftBusy = true := by simpa [leftFlag] using hf
  have hx : (l.subRawState 3).inOneX = 0 := by
    by_contra he
    have := l.subRawState_oneXValid 3 (Nat.pos_of_ne_zero fun h => he (Fin.ext h))
    rw [hpr] at this; contradiction
  have hj := jump l hsm hp
  have hag : (l.subRawState 3).age = 1 :=
    l.subRawState_age_from_zero hsm (by decide) (by decide) hj.2.1 hj.2.2
  obtain ⟨hb,_,_⟩ := l.subRawBranch_spec hsm (by decide : 2+1 < 4)
  simp only [hz,frozenBranches,↓reduceIte,List.mem_singleton] at hb
  have hm : (l.subRawState 3).merged = false := by
    change (l.subRawBranch 2).budget.exists = false
    rw [hb]; rfl
  have hr : (l.subRawState 3).reqNext = false := by
    change (l.subRawBranch 2).reqNext = false
    rw [hb]
  have hat : (l.subRawState 3).atR = 0 := by
    change (if l.subColState 3 = .st0 then (0 : Fin 3) else (l.subRawBranch 2).atR) = _
    rw [hz,ite_eq_left rfl]
  have hs' : ctrl l false hex 0 3 = zL := by
    change (l.subRawState 3).total = 1 at ht
    simp only [ctrl,project,state,clip,hpp,hc,hz,hf',hx,hag,hm,hr,hat,Bool.false_eq_true,
      reduceCtorEq,false_and,↓reduceIte]
    simp only [FrozenState.total] at ht
    simp only [FrozenState.total,ht,zero_add]
    rfl
  have hg : gl l hex 3 = gL := by
    change l1 l 3 = 3 at hl
    rw [gl,hs',hl,hn]
    rfl
  unfold Cap
  simp only [show 4-1 = 3 by decide,hpp,hpr,hc,hm,hg]
  exact directAll (s3_edge_sound X.heid X.hspec (isS hs)).1

theorem upgrade (hs : cid ∈ S) (hsm : l.subConc 0 (L+1) < 600*ddeg)
    (hex : Bool) {u : Plane}
    (hU : ∀ i : Fin L, l.U i = if i.val + 1 < L then v10Upper C r (i.val + 1)
      else (v10Upper C r (i.val+1)).erase u)
    (hc : 4 ≤ L → CleanAt C r 0) (h : 4 ≤ L ∧ L1TauAt C r)
    (hf : leftFlag l = false) (gate : 5 ≤ L → BadL l → Cap l hex iid) :
    (l.subRawState (L-1)).total = 1 ∧
    poolLeBool DP6.leBool (s3_open6 iid 1 2 (subEffCol l false hex (L-1)).hasR)
      (toOpen l pid_in t em_in hex) = true := by
  have h4 := h.1
  by_cases hz : NoZero l
  · have he := (lTauGeo l hsm hU hc).mpr ⟨hf,h,hz⟩
    have ht := he
    simp only [leftTau,Bool.and_eq_true,beq_iff_eq] at ht
    have hb := leftPaths X l hs (by omega) hsm hex
    rw [class2.mpr he,ht.1.1.2] at hb
    exact ⟨ht.1.1.2,hb⟩
  have hh := badLeft l hsm hU h hz
  have hcap : Cap l hex iid := by
    by_cases h5 : 5 ≤ L
    · exact gate h5 hh
    exact capFour X l hs (by omega) hsm hh (leftShare l hsm hU ⟨by omega,h.2.1⟩).1 hf hex
  have he : (if hex then subEffCol l false true (L-1) else l.subColState (L-1)) =
      subEffCol l false hex (L-1) := by cases hex <;> simp [subEffCol_false]
  refine ⟨hh.2.1,?_⟩
  unfold toOpen
  dsimp only
  rw [he]
  exact liftLower (fun h => openMono h) (terminalLowerL X l hs (by omega) hsm hex).2 hcap
