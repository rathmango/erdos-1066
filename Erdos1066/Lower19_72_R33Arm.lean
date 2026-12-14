module

public import Erdos1066.Lower19_72_R33Exit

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
theorem pass354Five (hs : cid ∈ S) (hc : cid = 354) (h : Arm5 C rr cid) :
    StepGoal C CertData.nodeGeom r0 rule t pid_in pid_out em_in em_out := by
  apply corner5 X hs h
  intro L R u l x lf rf hab
  obtain ⟨hL,hR,hD,d,hM5,ht,hfl,_,_,_,_,hff,_⟩ := hab
  obtain ⟨hlf,_,_,hτ⟩ := hff (Or.inr (Or.inr hc))
  obtain ⟨_,hr,hpipe,hfree⟩ := hτ.mp hc
  have hfam := h.1
  have hT := (selected X hs).1.1
  have hd := ddeg_pos
  have hnnL := subStrip_subConc_nonneg l
  have hnnR := subStrip_subConc_nonneg x
  have hsmallL : l.subConc 0 (L + 1) < 600 * ddeg := by push_cast at hT; linarith [hM5.1]
  have hsmallR : x.subConc 0 (R + 1) < 600 * ddeg := by push_cast at hT; linarith [hM5.1]
  have hdeg_clean : ∀ j, 1 ≤ j → j < intLen C rr → j ≠ L + 1 →
      (unitNbs M.X (ivP C rr j)).card = 4 := by
    cases hfam with
    | m5i _ c _ _ h5 _ =>
      intro j hj1 hj2 hjne
      have hc_eq : c.val = L := by
        by_contra hne
        have h4 := h5.2 ⟨L, by omega⟩ (fun h => hne (congrArg Fin.val h).symm)
        change (unitNbs M.X (ivP C rr (L + 1))).card = 4 at h4
        have h5' := d.hdeg; omega
      have hne' : (⟨j - 1, by omega⟩ :
          Fin (intLen C rr - 1)) ≠ c := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      have h4 := h5.2 ⟨j - 1, by omega⟩ hne'
      simpa only [show j - 1 + 1 = j by omega] using h4
  have htri : ∀ j < intLen C rr,
      isTriEdge M.X C (intVert C rr j) := by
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
  have ha := pipeTotal x hsmallR hpipe
  have hz : (l.subRawState (L-1)).total = 0 := by omega
  rw [leftFlag_eq] at hfl
  have hcls : leftClass l = 0 := by
    have h1 := leftCaps l
    have h2 : leftClass l ≠ 1 := by rw [ne_eq,leftClass_one,← hfl,hlf]; decide
    omega
  have hlast := (x.sub_colState_st2_iff hsmallR (by omega : R-1 < R)).mpr
    (rightShare x hsmallR hD hM5.2.2.2.2 ⟨by omega,hfree⟩ _)
  have hb := bridge X l x hs hL hR hsmallL hsmallR u hex hp
  rw [hz,hcls] at hb
  intro _
  exact right354 X x hs hc hsmallR hex _ hr hpipe hlast hb

theorem pass354Nt (hs : cid ∈ S) (hc : cid = 354) (h : ArmNt C rr cid) :
    StepGoal C CertData.nodeGeom r0 rule t pid_in pid_out em_in em_out := by
  apply cornerNt X hs h
  intro L R u v a b lf rf hab
  obtain ⟨hD,d,hsum,_,_,_,hr,_,_,_,hff,_⟩ := hab
  obtain ⟨hlf,_,_,hτ⟩ := hff (Or.inr (Or.inr hc))
  obtain ⟨_,z,hz,hr3,hpipe,hfree⟩ := hτ.mp hc
  obtain ⟨y,hy,hb,_⟩ := hr (by omega)
  have h1 := pipeTotal y (ntSmallR h.1 (selected X hs).1.1 hD d (by omega) y hy)
    (samePipe hz hy hpipe)
  have ha : a = 0 := by omega
  have hcls : lclass cid a = 0 := by rw [hc]; rfl
  constructor
  · intro hL l _ ht he hsm
    refine solveL X l hs hL hsm ht ?_
    rw [leftFlag_eq] at he
    rw [hcls]
    have h1 := leftCaps l
    have h2 : leftClass l ≠ 1 := by rw [ne_eq,leftClass_one,← he,hlf]; decide
    omega
  · intro hR y hy _ _ hsm
    have hlast := (y.sub_colState_st2_iff hsm (by omega : R-1 < R)).mpr
      (rightShare y hsm (by omega) hy.2 ⟨by omega,hfree⟩ _)
    have ht := right354 X y hs hc hsm false
      ((s3_table iid).poolAt (initialR 0 0 (y.subColState 0))) hr3 (samePipe hz hy hpipe)
      hlast (by rw [subEffCol_false]; exact assocRefl _)
    rw [subEffRawState_false] at ht
    rw [hcls,ha]
    exact ht
