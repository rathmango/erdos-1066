module

public import Erdos1066.Lower19_72_R34LPaid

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
variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
  {I em : Fin (numIntervals C) → ℕ}
  {r0 r : Fin (numIntervals C)} {rule : RuleSpec}
  {t eid pid_in pid_out em_in em_out : ℕ} {is_first : Bool}
namespace Clean34
open R33
noncomputable section

def Safe3 (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (n : ℕ) :=
  NoBang C r ∧ (n = 357 ∨ n = 359 ∨ n = 361 ∨ OuterPair C r)

def SafeBang (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (n : ℕ) :=
  Separated C r ∨ Isolated C r ∧ (OuterPair C r ∨ n = RawLabel C r)

def SafeB (C : OuterBoundary M.X) (r : Fin (numIntervals C)) :=
  OuterPair C r ∧ (ClearTail C r ∨ intLen C r ≤ bM1 C r + 5)

theorem setupA {n} (h : ArmA C r n) (hd : 4 ≤ intLen C r)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg) : Setup C r false :=
  ⟨h.1,hd,small h.1 h.2.1 hT,fun _ => h.2.2.1⟩

theorem setupB {n} (h : Anchored C r n) (hd : 4 ≤ intLen C r)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg) : Setup C r true :=
  ⟨h.1.1,hd,small h.1.1 h.1.2.1 hT,fun e => by contradiction⟩

theorem safeBangRoute (u : Setup C r false)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg) {n} (hs : n ∈ S)
    (h : Bang C r n) (hp : SafeBang C r n) : routeA C r n := by
  rcases hp with hp|⟨hi,ho|he⟩
  · exact separated u hT hs h hp
  · exact (paidRoute u h hi).mpr (bangOutside u hs h ho)
  · exact (paidRoute u h hi).mpr he

theorem safeBTrack (u : Setup C r true)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg) {n}
    (h : Anchored C r n) (hp : SafeB C r) : Track C r n := by
  rcases hp with ⟨ho,ht|hl⟩
  · exact outerB u hT h ho ht
  · exact nearB u hT h ho hl

theorem pass3 : Covers (fun C r n => Three C r n ∧ Safe3 C r n) := by
  intro M C I em r rule t id a b c d f X hs h
  have u := setupA h.1.1 (by have := rawFive h.1; omega) (selected X hs).1.1
  exact rescueA X hs h.1.1 (calmThree u h.1 h.2.1 h.2.2)

theorem passBang : Covers (fun C r n => Bang C r n ∧ SafeBang C r n) := by
  intro M C I em r rule t id a b c d f X hs h
  have ht := (selected X hs).1.1
  have u := setupA h.1.1 (by have := bangLength h.1; omega) ht
  exact rescueA X hs h.1.1 (safeBangRoute u ht hs h.1 h.2)

theorem passB : Covers (fun C r n => Anchored C r n ∧ SafeB C r) := by
  intro M C I em r rule t id a b c d f X hs h
  have ht := (selected X hs).1.1
  have u := setupB h.1 (bSize X h.1.2 h.1.1.2.1 (has3 h.1.1)) ht
  exact passTrack X hs h.1 (safeBTrack u ht h.1 h.2)

def Gap3 (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (n : ℕ) :=
  Three C r n ∧ 6 ≤ intLen C r ∧ ¬ Safe3 C r n ∧ (DeadA C r ∨ EndA C r n)
def GapBang (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (n : ℕ) :=
  Bang C r n ∧ 7 ≤ intLen C r ∧ ¬ SafeBang C r n ∧ (DeadA C r ∨ EndA C r n)
def GapB (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (n : ℕ) :=
  Anchored C r n ∧ 6 ≤ intLen C r ∧ ¬ SafeB C r ∧ (DeadB C r ∨ EndB C r n)
def Inner (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (n : ℕ) :=
  GapB C r n ∧ Interior C r
def Plain (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (n : ℕ) :=
  GapB C r n ∧ ¬ Interior C r

def Rest := Covers Gap3 ∧ Covers GapBang ∧ Covers Inner ∧ Covers Plain

theorem gapB {n} (h : Anchored C r n) (hl : 6 ≤ intLen C r)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg) (hn : ¬ Track C r n) : GapB C r n := by
  have u := setupB h (by omega) hT
  exact ⟨h,hl,fun hp => hn (safeBTrack u hT h hp),(missB u hT h).mp hn⟩

theorem reduced : R30.OnS ↔ Rest := by
  constructor
  · intro h
    have hv (P : Family) : Covers P := fun C I e r rule t id a b c d f X hs _ =>
      h C I e r rule t id a b c d f X hs
    exact ⟨hv _,hv _,hv _,hv _⟩
  · rintro ⟨h3,hb,hi,hm⟩
    apply R34.reduced.mpr
    refine ⟨?_,?_,?_,?_⟩ <;> intro M C I em r rule t id a b c d f X hs h
    · obtain ⟨h,hl,hn⟩ := h
      have u := setupA h.1 (by omega) (selected X hs).1.1
      exact h3 C I em r rule t id a b c d f X hs
        ⟨h,hl,fun hp => hn (calmThree u h hp.1 hp.2),(missA u).mp hn⟩
    · obtain ⟨h,hl,hn⟩ := h
      have ht := (selected X hs).1.1
      have u := setupA h.1 (by omega) ht
      exact hb C I em r rule t id a b c d f X hs
        ⟨h,hl,fun hp => hn (safeBangRoute u ht hs h hp),(missA u).mp hn⟩
    · exact hi C I em r rule t id a b c d f X hs
        ⟨gapB h.1.1 h.2.1 (selected X hs).1.1 h.2.2,h.1.2.1⟩
    · obtain ⟨ha,hn,hl,he⟩ := h
      have ht := (selected X hs).1.1
      have u := setupB ha (by omega) ht
      refine hm C I em r rule t id a b c d f X hs ⟨gapB ha hl ht ?_,hn⟩
      intro htr
      have hp := (plainIff u _ hn).mpr ((trackIff u _).mp htr)
      exact he.elim (fun e => e.2 ((R32.lastIff X hs ha e.1).mp hp)) (fun e => e.2 hp)

theorem cleanIff : R33.Clean ↔ Rest := R34.reduced.symm.trans reduced
theorem combined (h : Rest) :
    R30.OnS ∧ G3bRoute.AllSteps ∧ G3bRoute.ExactGeom :=
  R34.combined (cleanIff.mpr h)
