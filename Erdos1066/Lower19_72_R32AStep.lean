module

public import Erdos1066.Lower19_72_R32Stamp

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


theorem no3Stamp {s ns : FrozenState} {col : ℕ} {c : V10ColState}
    {p : RunColParams} {tx s60 : Bool} {te add : ℕ} {age : ℤ}
    (h : (ns,p,tx,te,add,s60,age) ∈ s3_frozenNo3 3 false s col c) :
    ns.prevPrev = s.prev ∧ ns.prev = c ∧ p.tKm2Ex = s.merged ∧ ns.merged = p.tEx := by
  unfold s3_frozenNo3 at h
  have h := removeGuard (removeGuard (removeGuard (removeGuard h)))
  by_cases he : c = .st0
  · subst c
    rw [ite_eq_left (by rfl : (V10ColState.st0 == .st0) = true)] at h
    obtain ⟨_,he⟩ := singleGuard h
    obtain ⟨rfl,rfl,_⟩ := Prod.mk.inj he
    exact ⟨rfl,rfl,rfl,rfl⟩
  rw [ite_eq_right (mt beq_iff_eq.mp he)] at h
  obtain ⟨⟨t,te',us,ur,rn,add',s60',ag,fl,natR⟩,_,he⟩ := List.mem_filterMap.mp h
  obtain ⟨_,he⟩ := filterGuard he
  obtain ⟨rfl,rfl,_⟩ := Prod.mk.inj he
  exact ⟨rfl,rfl,rfl,rfl⟩

private theorem leftBound {a b k : ℕ} {s : Bool}
    (ht : ¬ a + max b k > 3) :
    (if a + b == 3 then (3,0,false) else (a,b,s)).1 ≤ 3 :=
  (limitCounters (s := s) le_rfl ht).1

private theorem rightBound {a b k : ℕ} {s : Bool}
    (ht : ¬ a + max b k > 3) :
    (if a + b == 3 then (3,0,false) else (a,b,s)).2.1 ≤ 3 :=
  (limitCounters (s := s) le_rfl ht).2

theorem AStamp (x y : AState) (hy : y.ok) (hg : y.g < s3_NA)
    {p : RunColParams} {c : V10ColState}
    (h : (y.g,p) ∈ s3A_step x.k x.s x.ba x.fa x.l1 x.nc x.c1 c) :
    Stamp x.s y.s c p := by
  unfold s3A_step at h
  obtain ⟨⟨ns,q,tx,te,add,s60,age⟩,hm,he⟩ := List.mem_filterMap.mp h
  have hs := no3Stamp hm
  obtain ⟨htot,he⟩ := filterGuard he
  obtain ⟨hg',rfl⟩ := Prod.mk.inj he
  obtain ⟨h1,h2,h3⟩ := AFields y hy hg hg' (leftBound htot) (rightBound htot)
  exact ⟨h1.trans hs.1,h2.trans hs.2.1,hs.2.2.1,Or.inl (h3.trans hs.2.2.2)⟩
