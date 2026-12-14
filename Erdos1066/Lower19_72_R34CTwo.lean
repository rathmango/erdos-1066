module

public import Erdos1066.Lower19_72_R34CScan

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
namespace End34
attribute [local irreducible] s3_table s3L_gidOf s3R_gidOf s3_open6 s3_midNt poolLeBool
theorem lastPair {n d : ℕ} (y : SubStripCtx C r off 2)
    (hs : y.subConc 0 (2+1) < 600*ddeg) (ht : (y.subRawState 1).total = 0)
    (he : y.subColState 1 = .st2) (hn : n = 357 ∨ n = 361) (hd : d ≤ 2)
    (hf : (n = 359 ∨ n = 361) ↔ d = 1) :
    EndOK y (high n) 1 (midR 0 d) := by
  intro w a b hb
  have hp := List.all_eq_true.mp (scanner hn hd hf w) _ (colsMem (y.sub_colState_ne_st3 hs 0))
  have hm := List.all_eq_true.mp (List.all_eq_true.mp hp a (bitsMem _)) b (bitsMem _)
  have hg : (b && !(y.subColState 0).hasL) = false := by
    cases b
    · rfl
    · rw [hb rfl]; rfl
  rw [hg,Bool.false_or] at hm
  obtain ⟨ag,hstep⟩ := actual y true false hs (by decide : 0+1 < 2) (a := 1) (by change 1 + (y.subRawState 1).total ≤ 1; omega)
  have h0 : project true 1 0 (state y true false 0) = rstate 1 (y.subColState 0) := by
    have h3 := y.sub_colState_ne_st3 hs 0
    simp only [state,↓reduceIte,project,subEffRawState,subEffCol_false,SubStripCtx.subRawState,frozenInit]
    cases h : y.subColState 0 <;> first | exact (h3 h).elim | rfl
  rw [h0,show col y true false (0+1) = .st2 from he] at hstep
  have hbnd := List.all_eq_true.mp hm _ hstep
  have hs0 : state y true false 0 = y.subRawState 0 := subEffRawState_false y 0
  have hs1 : state y true false 1 = y.subRawState 1 := subEffRawState_false y 1
  rw [hs0,hs1,← he] at hbnd
  exact hbnd

variable (X : ContextB C CertData.nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
local notation "cid" => v10DPCanon (rule.nodes[t]'X.ht)
local notation "rr" => cycShift (numIntervals_pos C) r0 t
local notation "iid" => s3_edgeIid.get eid

private theorem exclude {n : ℕ} (h : n = 357 ∨ n = 361) :
    n ≠ 353 ∧ n ≠ 354 ∧ n ≠ 355 := by omega

theorem threshold (hs : cid ∈ S) (h : ArmNt C rr cid) (hc : cid = 357 ∨ cid = 361) :
    StepGoal C CertData.nodeGeom r0 rule t pid_in pid_out em_in em_out := by
  obtain ⟨hf,L,R,u,v,a,b,lf,rf,hD,d,hsum,hl0,hl,hr0,hr,hne,lli,rri,hff,hfl,hfr⟩ := h
  have hrTrue := rri.mp hc
  by_cases hex : R = 2 → a = 1 → rf = false
  · apply goodNt C I em r0 rule t eid pid_in pid_out em_in em_out is_first X hs
    refine ⟨hf,L,R,u,v,a,b,lf,rf,hex,hD,d,hsum,hl0,?_,hr0,?_,hne,lli,rri,hff,hfl,hfr⟩
    · intro hL
      obtain ⟨l,hlc,ht,he⟩ := hl hL
      exact ⟨l,hlc,fun e => ((exclude hc).1 e).elim,ht,he⟩
    · intro hR
      obtain ⟨y,hy,ht,he⟩ := hr hR
      exact ⟨y,hy,fun e => ((exclude hc).2.1 e).elim,ht,he⟩
  push Not at hex
  obtain ⟨rfl,rfl,_⟩ := hex
  have hL : 1 ≤ L := Nat.pos_of_ne_zero fun h => Nat.one_ne_zero (hl0 h).1
  obtain ⟨l,hlc,htl,heL⟩ := hl hL
  obtain ⟨y,hy,htr,_⟩ := hr (by decide)
  have hT := (selected X hs).1.1
  have hsl := ntSmall hf hT hD d hL l hlc
  have h2 : 2 ≤ L := by
    by_contra! he
    have hone : L = 1 := by clear * - hL he; omega
    subst L
    have h0 := shortTotal l hsl
    rw [show 1-1 = (0 : ℕ) by rfl] at htl
    exact Nat.one_ne_zero (htl.symm.trans h0)
  rw [leftFlag_eq] at heL
  have hiff : (cid = 359 ∨ cid = 361) ↔ leftClass l = 1 := by
    rw [heL] at lli
    exact lli.trans (leftClass_one l).symm
  obtain ⟨hi,ho,hp⟩ := (fields X.heid X.hspec).2 hc
  have hd := (leftCaps l).1
  have hlb := leftPaths X l hs hL hsl false
  rw [htl,subEffCol_false] at hlb
  refine flex X (cls := leftClass l) rfl hs hf hD hT d ?_ (fun _ => hfr hrTrue) h2
    (s3_open6 iid 1 (leftClass l)) (midR iid (leftClass l))
    ⟨l,hlc,fun _ => hlb⟩ ?_ ?_ (fun e => (by cases e)) ?_
  · intro h1
    rcases in1 X hs h1 with h | (h | h)
    · exact hfl (lli.mp h)
    · exact ((exclude hc).1 h).elim
    · exact (hne h).elim
  · intro s w a b hb
    obtain ⟨_,_,_,_,_,_,_,_,hm,_⟩ := s3_edge_sound X.heid X.hspec (isS hs)
    exact hm 1 _ w a s b le_rfl hd hb
  · intro c w a b _ _
    exact assocRefl _
  · refine fun _ => ⟨y,hy,fun hsm => ?_⟩
    have he : y.subColState 1 = .st2 :=
      (y.sub_colState_st2_iff hsm (by decide)).mpr
        (rightShare y hsm (by omega) hy.2 (hfr hrTrue) _)
    rw [hi,ho,hp]
    refine lastPair y hsm ?_ he hc hd hiff
    change (y.subRawState 1).total = b at htr
    exact htr.trans (show b = 0 by clear * - hsum; omega)
