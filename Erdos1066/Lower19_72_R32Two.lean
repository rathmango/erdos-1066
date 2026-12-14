module

public import Erdos1066.Lower19_72_R32Shapes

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


def BLink (x y : BState) (p : RunColParams) (c : V10ColState) : Prop :=
  (y.g,p) ∈ s3B_step x.k x.s x.ph x.dis x.lag x.prev x.l1 x.r1 c

theorem initOK (c : V10ColState) : (initB c).ok := by
  unfold BState.ok initB
  refine ⟨rfl,Nat.zero_le _,?_,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,?_,Nat.zero_le _⟩
  · dsimp only [BState.active]; split <;> omega
  · dsimp only; split <;> omega

theorem initGate (c : V10ColState) : BGate (initB c) := by
  simp only [BGate,initB]
  split_ifs <;> simp_all

def firstTwo (m : Bool) : BState :=
  ⟨1,⟨.st2,.st2,m,false,0,1,m,true,0,0,if m then 1 else 0⟩,0,0,0,0,0,0⟩

theorem firstTwoEdge (m : Bool) :
    BLink (initB .st2) (firstTwo m) (pairP m) .st2 := by
  cases m
  · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))

theorem firstTripleEdge (e : V10ColState) :
    BLink (initB e) (after3 (initB e)) (tripleParam (initial e) false) .st3 :=
  tripleEdge (initB e) (initGate e) false (by simp)

def following (phase : ℕ) (f : V10ColState) (m : Bool) : BState :=
  ⟨2,⟨.st3,f,m,false,0,0,false,true,0,if !m && f.hasL then 0 else 1,0⟩,phase,0,0,0,0,0⟩

def Finish (x : BState) (p : RunColParams) (c : V10ColState) : Prop :=
  ∃ y : BState, y.ok ∧ BLink x y p c ∧ 1 ≤ y.k ∧ y.active ∧ s3CidIdx 352 = y.idx

theorem followOK (f : V10ColState) (m : Bool) (ph : ℕ) (hph : ph = 2 ∨ ph = 3) :
    (following ph f m).ok ∧ 1 ≤ (following ph f m).k ∧
    (following ph f m).active ∧ s3CidIdx 352 = (following ph f m).idx := by
  have ha : (following ph f m).active := by
    rcases hph with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have hok : s3_fsBound (following ph f m).s = true := by
    unfold following; dsimp only; split <;> rfl
  refine ⟨⟨hok,by exact (by decide : 2 ≤ (4:ℕ)),Or.inr ha,Nat.zero_le _,Nat.zero_le _,
    Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩,by exact (by decide : 1 ≤ (2:ℕ)),ha,?_⟩
  cases f <;> cases m <;> rcases hph with rfl|rfl <;> rfl

theorem followTriple (e f : V10ColState) (hf : f ≠ .st3) (m : Bool) (hm : m = true → f.hasL = true) :
    Finish (after3 (initB e)) (fromThree e f m) f := by
  let ph := if e == .st3 then 3 else 2
  have hph : ph = 2 ∨ ph = 3 := by unfold ph; split <;> omega
  obtain ⟨ho,hs⟩ := followOK f m ph hph
  refine ⟨_,ho,?_,hs⟩
  by_cases h : e = .st3
  · subst e
    cases f <;> cases m <;> first | contradiction |
      exact List.mem_cons_self .. | exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  · have he : (e == .st3) = false := beq_eq_false_iff_ne.mpr h
    simp only [BLink,ph,after3,initB,initial,he]
    cases e <;>
    cases f <;> cases m <;> first | contradiction |
      exact List.mem_cons_self .. | exact List.mem_cons_of_mem _ (List.mem_cons_self ..)

def switched : BState := ⟨1,⟨.st3,.st2,false,false,0,0,false,true,0,0,0⟩,2,0,0,0,0,0⟩

theorem switchedStart :
    switched.ok ∧ BLink (initB .st3) switched (fromThree .st0 .st2 false) .st2 := by
  exact ⟨⟨rfl,by exact (by decide : 1 ≤ (4:ℕ)),Or.inr (Or.inr (Or.inr (Or.inl rfl))),
    Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩,
    List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩

theorem switchedEnd (m : Bool) : Finish switched (fromTwo m) .st2 := by
  let y : BState := ⟨2,⟨.st2,.st2,m,false,0,0,false,true,0,0,0⟩,3,0,0,0,0,0⟩
  have ha : y.active := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  refine ⟨y,⟨rfl,by exact (by decide : 2 ≤ (4:ℕ)),Or.inr ha,Nat.zero_le _,Nat.zero_le _,
    Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩,?_,by exact (by decide : 1 ≤ (2:ℕ)),ha,?_⟩
  · cases m
    · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · cases m <;> rfl
