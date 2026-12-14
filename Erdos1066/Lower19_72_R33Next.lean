module

public import Erdos1066.Lower19_72_R33Five
public import Erdos1066.Lower19_72_R32Aligned
public import Erdos1066.Lower19_72_R33Focus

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
namespace R33
open Corner.Repair
attribute [local irreducible] s3B_gidOf s3_table s3_gFS

def successor (y : BState) (c : V10ColState) (m : Bool) : BState :=
  if c = .st3 then after3 y else
    ⟨min 4 (y.k+1),⟨.st3,c,m,false,0,0,false,y.s.leftBusy,0,
      if !m && c.hasL then 0 else 1,0⟩,
      if y.ph = 2 then 3 else 2,y.dis,0,0,y.l1,0⟩

def parameter (c : V10ColState) (m : Bool) :=
  s3_rcpOf .st2 .st3 c false m false false (if m then 3 else 0) c.qExt (c.is3 && m)

structure AtTriple (y : BState) : Prop where
  ok : y.ok
  k : 1 ≤ y.k
  ph : y.ph = 1 ∨ y.ph = 10 ∨ y.ph = 2
  prev : y.s.prev = .st3
  pp : y.s.prevPrev.hasR = true
  merged : y.s.merged = false
  req : y.s.reqNext = false
  age : y.s.age = 0

theorem afterTriple {x : BState} (h : x.ok) (hg : BGate x) (hr : x.s.prev.hasR = true) :
    AtTriple (after3 x) := by
  refine ⟨after3_ok x h hg.2,?_,?_,rfl,hr,rfl,rfl,rfl⟩
  · change 1 ≤ min 4 (x.k+1); omega
  · simp only [after3]; split_ifs <;> omega

theorem nonThree {y : BState} (hy : AtTriple y)
    (c : V10ColState) (hc : c ≠ .st3) (m : Bool) (hm : m = true → c.hasL = true) :
    BLink y (successor y c m) (parameter c m) c := by
  have ha : (if y.ph >= 1 || y.s.total > 0 then min 2 (y.s.age+1) else 0) = (1:ℤ) := by
    have hp := hy.ph
    simp [show y.ph ≥ 1 by omega,hy.age]
  unfold BLink
  rw [s3B_step,successor,ite_eq_right hc]
  have hn : (c == .st3) = false := beq_eq_false_iff_ne.mpr hc
  simp only [hn,hy.prev,hy.req,show (V10ColState.st3 == .st1R) = false by rfl,
    beq_self_eq_true,Bool.or_true,Bool.not_true,Bool.and_false,Bool.false_and,
    Bool.false_eq_true,↓reduceIte,ha,hy.merged]
  have he (u a b : Bool) (z w : ℕ) :
      s3_rcpOf y.s.prevPrev .st3 c false u a b z w false =
      s3_rcpOf .st2 .st3 c false u a b z w false := by
    simp only [s3_rcpOf,hy.pp]; rfl
  rcases hy.ph with hp|hp|hp <;>
    simp only [hp,Nat.reduceBEq,beq_self_eq_true,Bool.false_or,Bool.true_or,Bool.false_eq_true,
      ↓reduceIte,he] <;>
    cases c <;> cases m <;> first | contradiction |
       exact List.mem_cons_self .. | exact List.mem_cons_of_mem _ (List.mem_cons_self ..)

theorem successorEdge {y : BState} (hy : AtTriple y)
    (c : V10ColState) (m : Bool) (hm : m = true → c.hasL = true)
    (hg : c = .st3 → BGate y) :
    BLink y (successor y c m) (parameter c m) c := by
  by_cases h : c = .st3
  · subst c
    rw [successor,ite_eq_left rfl]
    have he : parameter .st3 m = tripleParam y.s m := by
      simp only [parameter,tripleParam,s3_rcpOf,hy.pp,hy.prev,hy.merged]
      rfl
    rw [he]
    exact tripleEdge y (hg rfl) m (fun _ => by rw [hy.prev]; rfl)
  exact nonThree hy c h m hm

theorem successorOK {y : BState} (hy : AtTriple y)
    (c : V10ColState) (m : Bool) (hg : c = .st3 → BGate y) :
    let z := successor y c m
    z.ok ∧ 1 ≤ z.k ∧ z.active ∧ z.idx = index (!y.s.leftBusy) false (y.l1 == 4) false := by
  have h1 := hy.k
  unfold successor
  split
  · rename_i hc
    refine ⟨after3_ok y hy.ok (hg hc).2,?_,?_,?_⟩
    · change 1 ≤ min 4 (y.k+1); omega
    · simp only [BState.active,after3]; split_ifs <;> omega
    · rw [R32.afterIndex]
      simp [R32.leftFlag,show ¬ y.k+2 < 3 by omega]
  · obtain ⟨_,_,_,hd,_,_,hl,_⟩ := hy.ok
    dsimp only
    refine ⟨⟨?_,min_le_left _ _,?_,hd,Nat.zero_le _,Nat.zero_le _,hl,Nat.zero_le _⟩,
      by omega,?_,?_⟩
    · split <;> rfl
    · right; simp only [BState.active]; split <;> omega
    · simp only [BState.active]; split <;> omega
    · cases c <;> cases m <;> split_ifs <;> rfl
