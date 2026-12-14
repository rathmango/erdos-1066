module

public import Erdos1066.Lower19_72_R34CLeft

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
attribute [local irreducible] s3L_gidOf s3R_gidOf s3_gFS s3_gMeta s3_table s3_open6 s3_midNt poolLeBool
variable (X : ContextB C CertData.nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
local notation "cid" => v10DPCanon (rule.nodes[t]'X.ht)
local notation "iid" => s3_edgeIid.get eid
local notation "rr" => cycShift (numIntervals_pos C) r0 t

theorem safeOpen (hs : cid ∈ S) {s : Bool} {P : List DP6} (h : Ready iid s P) :
    ∃ O : Bool → List DP6, poolLeBool DP6.leBool (O s) P = true ∧
      ∀ t w a b : Bool, (b = true → t = true) →
        poolLeBool DPMidNt.leBool (s3_midNt iid 1 2 w) (nt t (O t) w a b) = true := by
  obtain ⟨_,_,_,_,_,_,_,_,hm,_⟩ := s3_edge_sound X.heid X.hspec (isS hs)
  rcases h with h|⟨Q,hl,hm',_⟩
  · exact ⟨s3_open6 iid 1 2,h,fun t w a b h => hm 1 2 w a t b le_rfl le_rfl h⟩
  refine ⟨fun t => if t = s then s3_open6 iid 1 2 t ++ Q else s3_open6 iid 1 2 t, by simpa using hl,?_⟩
  intro t w a b hb
  dsimp only
  by_cases he : t = s
  · subst t
    rw [ite_eq_left rfl]
    have he := List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp hm' w (bitsMem _)) a (bitsMem _)) b (bitsMem _)
    have hg : (b && !s) = false := by cases b; rfl; rw [hb rfl]; rfl
    rw [hg,Bool.false_or] at he
    exact joinBound (hm 1 2 w a s b le_rfl le_rfl hb) he
  rw [ite_eq_right he]
  exact hm 1 2 w a t b le_rfl le_rfl hb

def seed (i : ℕ) (c : V10ColState) (_ _ _ : Bool) := (s3_table i).poolAt (initialR 1 2 c)

theorem passNt (hs : cid ∈ S) (h : ArmNt C rr cid) (hc : cid = 353) :
    StepGoal C CertData.nodeGeom r0 rule t pid_in pid_out em_in em_out := by
  obtain ⟨hf,L,R,u,v,a,b,lf,rf,hD,d,hsum,_,hl,_,hr,hne,_,_,hff,_⟩ := h
  obtain ⟨hfl,hfr,hτ,_⟩ := hff (Or.inr (Or.inl hc))
  have h4 := hτ.mp hc
  have hT := (selected X hs).1.1
  have h2 : 2 ≤ L := le_trans (by decide : 2 ≤ 4) h4.1
  have hL : 1 ≤ L := le_trans (by decide : 1 ≤ 2) h2
  obtain ⟨l,hlc,ht,he⟩ := hl hL
  have hsm := ntSmall hf hT hD d hL l hlc
  rw [leftFlag_eq] at he
  obtain ⟨ha,hu⟩ := ready X l hs hc hsm false hlc.2 (geomNt hf hD d).1 h4 (he.symm.trans hfl)
  rw [subEffCol_false] at hu
  obtain ⟨O,ho,hm⟩ := safeOpen X hs hu
  have hb : b = 0 := by clear * - ht ha hsum; omega
  refine flex X (cls := 2) rfl hs hf hD hT d (fun _ => ⟨h2,h4.2.1⟩) ?_ h2
    O (seed iid) ⟨l,hlc,fun _ => ho⟩ hm ?_ (fun _ => ⟨hc,rfl⟩) ?_
  · intro e
    exact (Nat.zero_ne_one (((fields X.heid X.hspec).1 hc).1.symm.trans e)).elim
  · intro c w a b h3 hguard
    obtain ⟨_,_,_,_,_,_,_,_,_,_,hbr,_⟩ := s3_edge_sound X.heid X.hspec (isS hs)
    have h := (hbr 1 2 w a b c le_rfl le_rfl (by decide) h3 hguard).2.2
    rw [qext h3] at h
    exact h
  intro hR
  obtain ⟨y,hy,hty,hey⟩ := hr hR
  refine ⟨y,hy,fun hsr _ _ _ _ => ?_⟩
  have ht' : 1 + (y.subRawState (R-1)).total = 1 := by rw [hty,hb,Nat.add_zero]
  have hf' : rightFlag y 1 = false := by
    rw [← rightFlag_eq y hsr ht']
    have hh := hey.symm.trans hfr
    by_cases h3 : 3 ≤ R
    · simpa [h3,show 2 ≤ R by omega] using hh
    simp [h3]
  have hx := rightPaths X y hs hR hsr false 2
    ((s3_table iid).poolAt (initialR 1 2 (y.subColState 0))) ht' le_rfl (by decide)
    (by rw [subEffCol_false]; exact assocRefl _) hne (by rw [hc,hf']; rfl)
  rw [subEffRawState_false] at hx
  exact hx

end End34
end Repair
end Corner

namespace R34
open Corner Corner.Repair Corner.Repair.End34

theorem need5 : R33.Need5 := by
  intro M C I em r rule t e a b i o f X _ _ _ hs h hc _ _
  exact passFive X hs h.1.1 hc

theorem needNt : R33.NeedNt := by
  intro M C I em r rule t e a b i o f X _ _ _ hs h hn _ _
  by_cases hc : v10DPCanon (rule.nodes[t]'X.ht) = 353
  · exact passNt X hs h.1.1 hc
  have hlabels := sharpNt h
  exact threshold X hs h.1.1 (by omega)

theorem corners : Covers Arm5 ∧ Covers ArmNt :=
  sharp.mpr (R33.cornerIff.mpr ⟨need5,needNt⟩)

theorem reduced : R30.OnS ↔ R33.Clean := by
  rw [R33.reduced]
  exact ⟨And.left,fun h => ⟨h,need5,needNt⟩⟩

theorem combined (h : R33.Clean) :
    R30.OnS ∧ G3bRoute.AllSteps ∧ G3bRoute.ExactGeom :=
  R33.combined h need5 needNt
