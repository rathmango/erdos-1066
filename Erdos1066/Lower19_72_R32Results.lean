module

public import Erdos1066.Lower19_72_R32Examples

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
attribute [local irreducible] s3B_gidOf s3_gFS s3_gMeta


namespace R32

variable (X : ContextB C CertData.nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
local notation "cid" => v10DPCanon (rule.nodes[t]'X.ht)
local notation "rr" => cycShift (numIntervals_pos C) r0 t

theorem lastIff (hs : cid ∈ S) (h : Anchored C rr cid)
    (h3 : v10ColState C rr (intLen C rr - 2) = .st3) :
    routeB C rr cid ↔ lastB C rr cid := by
  have hd := bSize X h.2 h.1.2.1 (has3 h.1)
  obtain ⟨_,_,_,⟨_,_,_,_,hb,_⟩,_⟩ := s3_edge_sound X.heid X.hspec (isS hs)
  exact ⟨needLastB hd h3 (hb _ (r30_effectiveFirst_ne_st1L (v10ColState C rr 1))).2.1,
    closeB h.1.1 hd h3⟩

theorem fiveIff (hs : cid ∈ S) (h : Anchored C rr cid) (hd : intLen C rr = 5) :
    routeB C rr cid ↔ ¬ Interior C rr :=
  ⟨fun htr hi => interiorBlock X hs hi htr, fiveRoute h hd (selected X hs).1.1⟩

def MissThree (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (n : ℕ) : Prop :=
  Three C r n ∧ 6 ≤ intLen C r ∧ ¬ routeA C r n
def MissBang (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (n : ℕ) : Prop :=
  Bang C r n ∧ 7 ≤ intLen C r ∧ ¬ routeA C r n
def BlockedB (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (n : ℕ) : Prop :=
  Anchored C r n ∧ Interior C r ∧
    ((intLen C r = 5 ∧ n = 352) ∨ 6 ≤ intLen C r)
def MissB (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (n : ℕ) : Prop :=
  Anchored C r n ∧ ¬ Interior C r ∧ 6 ≤ intLen C r ∧
    ((v10ColState C r (intLen C r - 2) = .st3 ∧ ¬ lastB C r n) ∨
     (v10ColState C r (intLen C r - 2) ≠ .st3 ∧ ¬ routeB C r n))

theorem remainingB (hs : cid ∈ S) (h : Anchored C rr cid) :
    ¬ routeB C rr cid ↔ BlockedB C rr cid ∨ MissB C rr cid := by
  constructor
  · intro hn
    have hd := bSize X h.2 h.1.2.1 (has3 h.1)
    have h4 : intLen C rr ≠ 4 := fun he => hn (fourRoute h he)
    by_cases hi : Interior C rr
    · left
      refine ⟨h,hi,?_⟩
      by_cases h5 : intLen C rr = 5
      · exact Or.inl ⟨h5,(fiveShape h h5 (selected X hs).1.1).1⟩
      · exact Or.inr (by omega)
    have h5 : intLen C rr ≠ 5 := fun he => hn ((fiveIff X hs h he).mpr hi)
    right
    refine ⟨h,hi,by omega,?_⟩
    by_cases h3 : v10ColState C rr (intLen C rr - 2) = .st3
    · exact Or.inl ⟨h3,fun hlast => hn ((lastIff X hs h h3).mpr hlast)⟩
    · exact Or.inr ⟨h3,hn⟩
  · rintro (⟨_,hi,_⟩|⟨_,_,_,⟨h3,hn⟩|⟨_,hn⟩⟩)
    · exact interiorBlock X hs hi
    · exact fun htr => hn ((lastIff X hs h h3).mp htr)
    · exact hn

theorem passThree : Covers (fun C r n => Three C r n ∧ routeA C r n) := by
  intro M C I em r0 rule t eid pin pout ei eo f X hs h
  exact rescueA X hs h.1.1 h.2

theorem passBang : Covers (fun C r n => Bang C r n ∧ routeA C r n) := by
  intro M C I em r0 rule t eid pin pout ei eo f X hs h
  exact rescueA X hs h.1.1 h.2

theorem passB : Covers (fun C r n => Anchored C r n ∧ routeB C r n) := by
  intro M C I em r0 rule t eid pin pout ei eo f X hs h
  exact rescueB X hs h.1 h.2

theorem passShort : Covers (fun C r n => Anchored C r n ∧
    (intLen C r ≤ 4 ∨ (intLen C r = 5 ∧ ¬ Interior C r))) := by
  intro M C I em r0 rule t eid pin pout ei eo f X hs h
  obtain ⟨ha,hl⟩ := h
  refine rescueB X hs ha ?_
  rcases hl with h4|⟨h5,hi⟩
  · exact fourRoute ha (le_antisymm h4 (bSize X ha.2 ha.1.2.1 (has3 ha.1)))
  · exact (fiveIff X hs ha h5).mpr hi

def CleanLeft : Prop := Covers MissThree ∧ Covers MissBang ∧ Covers BlockedB ∧ Covers MissB

theorem cleanIff : Covers Three ∧ Covers Bang ∧ Covers Anchored ↔ CleanLeft := by
  constructor
  · rintro ⟨h3,hb,ha⟩
    exact ⟨fun C I em r rule t id a b c d f X hs h => h3 C I em r rule t id a b c d f X hs h.1,
      fun C I em r rule t id a b c d f X hs h => hb C I em r rule t id a b c d f X hs h.1,
      fun C I em r rule t id a b c d f X hs h => ha C I em r rule t id a b c d f X hs h.1,
      fun C I em r rule t id a b c d f X hs h => ha C I em r rule t id a b c d f X hs h.1⟩
  · rintro ⟨h3,hb,hi,hm⟩
    refine ⟨?_,?_,?_⟩ <;> intro M C I em r rule t id a b c d f X hs h
    · by_cases hr : routeA C (cycShift (numIntervals_pos C) r t) (v10DPCanon (rule.nodes[t]'X.ht))
      · exact rescueA X hs h.1 hr
      exact h3 C I em r rule t id a b c d f X hs ⟨h,rawFive h,hr⟩
    · by_cases hr : routeA C (cycShift (numIntervals_pos C) r t) (v10DPCanon (rule.nodes[t]'X.ht))
      · exact rescueA X hs h.1 hr
      exact hb C I em r rule t id a b c d f X hs ⟨h,bangLength h,hr⟩
    · by_cases hr : routeB C (cycShift (numIntervals_pos C) r t) (v10DPCanon (rule.nodes[t]'X.ht))
      · exact rescueB X hs h hr
      exact ((remainingB X hs h).mp hr).elim (hi C I em r rule t id a b c d f X hs)
        (hm C I em r rule t id a b c d f X hs)

theorem reduced : R30.OnS ↔ CleanLeft ∧ Covers Arm5 ∧ Covers ArmNt := by
  rw [families,← cleanIff]
  tauto

theorem onS (h : CleanLeft) (h5 : Covers Arm5) (hn : Covers ArmNt) : R30.OnS :=
  reduced.mpr ⟨h,h5,hn⟩
theorem exactGeom (h : CleanLeft) (h5 : Covers Arm5) (hn : Covers ArmNt) : G3bRoute.ExactGeom :=
  R31.exactGeom (onS h h5 hn)

end R32
