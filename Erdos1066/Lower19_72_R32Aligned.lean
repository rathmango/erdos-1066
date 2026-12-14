module

public import Erdos1066.Lower19_72_R32Sharp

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

def leftFlag (x : BState) := !(x.s.leftBusy || decide (x.k + 2 < 3))

theorem afterIndex (x : BState) :
    (after3 x).idx = index (leftFlag x) false (x.l1 == 4) false := by
  have h : ((if x.ph == 0 then (if x.l1 == 4 then 4 else 0) else x.l1) == 4) = (x.l1 == 4) := by
    cases hx : (x.l1 == 4) <;> cases hp : (x.ph == 0) <;> first | rfl | exact hx
  simp only [BState.idx,after3,leftFlag,h,show (V10ColState.st3 == .st2) = false by rfl,
    Bool.false_and,show ((0:ℕ) == 2) = false by rfl]

open Classical in
def Aligned (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : Prop :=
  let j := intLen C r - 4
  let lag := if j = 0 then 0 else (v10RawState C r (j-1)).total
  ∃ x : ℕ → BState, prefixB C r x ∧ Fits (x j).s (v10EffectiveState C r 3 j) ∧
    ((x j).ph = 0 ∨ (x j).ph = 1) ∧
    (if (x j).ph == 0 then (x j).lag else (x j).prev) ≤ lag ∧
    ∀ lf, BStarFlanks C r lf false →
      leftFlag (x j) = lf ∧
      (lf = false → ((x j).l1 == 4) = decide (4 ≤ bAnc C r ∧ L1TauAt C r))

theorem alignedLast {n : ℕ} (h : Anchored C r n)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hd : 4 ≤ intLen C r) (h3 : v10ColState C r (intLen C r - 2) = .st3)
    (ha : Aligned C r) : lastB C r n := by
  classical
  let j := intLen C r - 4
  have h3' : v10ColState C r (intLen C r - 3 + 1) = .st3 := by
    rwa [show intLen C r - 3 + 1 = intLen C r - 2 by omega]
  have hl : (if j = 0 then 0 else (v10RawState C r (j-1)).total) ≤ 1 := by
    split
    · exact Nat.zero_le _
    · exact tripleGate h.1.1 hT (by omega) h3' (by unfold j at *; omega)
  obtain ⟨x,hx,hfit,hph,hlag,hflags⟩ := ha
  refine ⟨x,hx,hfit,⟨hph,?_⟩,?_⟩
  · have hle := le_trans hlag hl
    split at hle
    · rename_i he; rw [ite_eq_left he]; exact decide_eq_true hle
    · rename_i he; rw [ite_eq_right he]; exact decide_eq_true (by omega)
  · obtain ⟨lf,hf,hn⟩ := finalIndex h hT hd h3
    obtain ⟨heq,hbit⟩ := hflags lf hf
    rw [afterIndex,hn,labelIdx,heq]
    cases lf
    · rw [hbit rfl]
    · rfl

theorem passAligned : Covers (fun C r n => Anchored C r n ∧
    v10ColState C r (intLen C r - 2) = .st3 ∧ Aligned C r) := by
  intro M C I em r rule t eid a b c d f X hs h
  obtain ⟨ha,h3,hp⟩ := h
  exact rescueB X hs ha ((lastIff X hs ha h3).mpr (alignedLast ha (selected X hs).1.1
    (bSize X ha.2 ha.1.2.1 (has3 ha.1)) h3 hp))

end R32
