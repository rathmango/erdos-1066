module

public import Erdos1066.Lower19_72_R33Open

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

namespace Repair
variable (X : ContextB C CertData.nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
local notation "cid" => v10DPCanon (rule.nodes[t]'X.ht)
local notation "iid" => s3_edgeIid.get eid

local notation "rr" => cycShift (numIntervals_pos C) r0 t
variable {L R : ℕ} (l : SubStripCtx C r 0 L) (x : SubStripCtx C r L R)

def Window (l : SubStripCtx C r 0 L) (hex : Bool) (i pin t ei : ℕ) :=
  7 ≤ L ∧ BadL l ∧ l.subColState 0 = .st2 ∧ holes (gl l hex (L-1)) i = true ∧
  ¬ Cap l hex i ∧ ¬ RealCap l hex i pin t ei

theorem refineOpen (hs : cid ∈ S) (h353 : cid = 353) (hsm : l.subConc 0 (L+1) < 600*ddeg)
    (hex : Bool) {u : Plane}
    (hU : ∀ i : Fin L, l.U i = if i.val + 1 < L then v10Upper C r (i.val + 1)
      else (v10Upper C r (i.val+1)).erase u)
    (hc : 4 ≤ L → CleanAt C r 0) (h : 4 ≤ L ∧ L1TauAt C r)
    (hf : leftFlag l = false) (gate : ¬ Window l hex iid pid_in t em_in) :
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

  refine ⟨hh.2.1,?_⟩
  have h0 := (leftShare l hsm hU ⟨by omega,h.2.1⟩).1
  by_cases h5 : 5 ≤ L
  · change RealCap l hex iid pid_in t em_in
    by_contra he
    obtain ⟨hn,hg,hbad⟩ := leftFine X l hs h353 hsm hex h5 hh h0 he
    exact gate ⟨hn,hh,h0,hg,hbad,he⟩
  exact viaCap X l hs hsm hex (by omega) (capFour X l hs (by omega) hsm hh h0 hf hex)
theorem fine353 (hs : cid ∈ S) (hL : 1 ≤ L) (hR : 1 ≤ R)
    (hD : intLen C r = L+R+2) {u : Plane}
    (d : M5CornerData C r L u) (hM5 : M5iSubCtx C r L R u l x)
    (hfam : IntervalNodeFamily C r .m5i)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (ht : (l.subRawState (L-1)).total + (x.subRawState (R-1)).total = 1)
    (hc : cid = 353) (h : 4 ≤ L ∧ L1TauAt C r) (hf : leftFlag l = false)
    (hr : (decide (3 ≤ R) && (x.subRawState (R-1)).rightFree R) = false)
    (hg : ¬ Window l (decide ((unitNbs M.X u).card = 6)) iid pid_in t em_in) :
    bound5 l x u pid_in pid_out t em_in em_out := by
  have hd := ddeg_pos
  have hnnL := subStrip_subConc_nonneg l
  have hnnR := subStrip_subConc_nonneg x
  have hsmallL : l.subConc 0 (L + 1) < 600 * ddeg := by push_cast at hT; linarith [hM5.1]
  have hsmallR : x.subConc 0 (R + 1) < 600 * ddeg := by push_cast at hT; linarith [hM5.1]
  have hdeg_clean : ∀ j, 1 ≤ j → j < intLen C r → j ≠ L + 1 →
      (unitNbs M.X (ivP C r j)).card = 4 := by
    cases hfam with
    | m5i _ c _ _ h5 _ =>
      intro j hj1 hj2 hjne
      have hc_eq : c.val = L := by
        by_contra hne
        have h4 := h5.2 ⟨L, by omega⟩ (fun h => hne (congrArg Fin.val h).symm)
        change (unitNbs M.X (ivP C r (L + 1))).card = 4 at h4
        have h5' := d.hdeg; omega
      have hne' : (⟨j - 1, by omega⟩ :
          Fin (intLen C r - 1)) ≠ c := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      have h4 := h5.2 ⟨j - 1, by omega⟩ hne'
      simpa only [show j - 1 + 1 = j by omega] using h4
  have htri : ∀ j < intLen C r,
      isTriEdge M.X C (intVert C r j) := by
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
  obtain ⟨ha,hl⟩ := refineOpen X l hs hc hsmallL hex hM5.2.2.1
    (fun _ => (geom5 hfam hL hR hD d).1) h hf hg
  rw [rightFlag_eq x hsmallR ht,ha] at hr
  rw [ha] at ht
  intro _
  exact rightPaths X x hs hR hsmallR hex 2 _ ht (by decide) (by decide)
    (bridge2 X l x hs hL hR hsmallR u hex hp hl) (by omega) (by rw [hc,hr]; rfl)



def Focus5 (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (i pin t ei : ℕ) : Prop :=
  ∃ (L R : ℕ) (u : Plane) (l : SubStripCtx C r 0 L) (y : SubStripCtx C r L R),
    intLen C r = L+R+2 ∧ 1 ≤ R ∧ M5CornerData C r L u ∧ M5iSubCtx C r L R u l y ∧
    Window l (decide ((unitNbs M.X u).card = 6)) i pin t ei

def FocusNt (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (i pin t ei : ℕ) : Prop :=
  ∃ (L R : ℕ) (u v : Plane) (l : SubStripCtx C r 0 L), intLen C r = L+R+3 ∧
    MntiCornerData C r L u v ∧ MntiLeftCtx C r L u l ∧ Window l false i pin t ei

theorem fine5 (hs : cid ∈ S) (h : Arm5 C rr cid) (hc : cid = 353) (hg : ¬Focus5 C rr iid pid_in t em_in) :
    StepGoal C CertData.nodeGeom r0 rule t pid_in pid_out em_in em_out := by
  apply corner5 X hs h
  intro L R u l y lf rf hab
  obtain ⟨hL,hR,hD,d,hm,ht,hl,hr,_,_,_,hff,_⟩ := hab
  obtain ⟨hfl,hfr,hτ,_⟩ := hff (Or.inr (Or.inl hc))
  rw [leftFlag_eq] at hl
  refine fine353 X l y hs hL hR hD d hm h.1 (selected X hs).1.1 ht hc (hτ.mp hc)
    (hl.symm.trans hfl) (hr.symm.trans hfr) ?_
  intro hbad
  exact hg ⟨L,R,u,l,y,hD,hR,d,hm,hbad⟩

theorem fineNt (hs : cid ∈ S) (h : ArmNt C rr cid) (hc : cid = 353) (hg : ¬FocusNt C rr iid pid_in t em_in) :
    StepGoal C CertData.nodeGeom r0 rule t pid_in pid_out em_in em_out := by
  apply cornerNt X hs h
  intro L R u v a b lf rf hab
  obtain ⟨hD,d,hsum,hl0,hl,hr0,hr,hne,lli,rri,hff,hfl,hfr⟩ := hab
  obtain ⟨hfl',hfr',hτ,_⟩ := hff (Or.inr (Or.inl hc))
  have h4 := hτ.mp hc
  have cl := (geomNt h.1 hD d).1
  have hu (l : SubStripCtx C rr 0 L) (hlc : MntiLeftCtx C rr L u l)
      (he : lf = (decide (2 ≤ L) && (l.subRawState (L-1)).leftFree L))
      (hsm : l.subConc 0 (L+1) < 600*ddeg) :=
    refineOpen X l hs hc hsm false hlc.2 cl h4 (by rw [leftFlag_eq] at he; exact he.symm.trans hfl')
      (by intro hbad; exact hg ⟨L,R,u,v,l,hD,d,hlc,hbad⟩)
  have ha : a = 1 := by
    obtain ⟨l,hlc,ht,he⟩ := hl (by omega)
    exact ht.symm.trans (hu l hlc he (ntSmall h.1 (selected X hs).1.1 hD d (by omega) l hlc)).1
  have hcls : lclass cid a = 2 := by rw [hc,ha]; rfl
  constructor
  · intro hL l hlc ht he hsm
    have hb := (hu l hlc he hsm).2
    rw [subEffCol_false] at hb
    rw [hcls,ha]
    unfold ntLeft ntLPath
    simp only [show L ≠ 1 by omega,↓reduceIte]
    exact hb
  · intro hR y hy ht he hsm
    have htotal : a + (y.subRawState (R-1)).total = 1 := ht.symm ▸ hsum
    refine solveR X hs y hR hsm htotal hne ?_
    have hf : rightFlag y a = false := by
      rw [← rightFlag_eq y hsm htotal]
      have hb := he.symm.trans hfr'
      simp only [hR,decide_true,Bool.true_and] at hb
      rw [hb,Bool.and_false]
    rw [hcls,hc,hf]
    rfl
