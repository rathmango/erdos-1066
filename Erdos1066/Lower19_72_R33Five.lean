module

public import Erdos1066.Lower19_72_R33Merge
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
open LocalTriple
attribute [local irreducible] s3B_gidOf s3_table s3_gFS

theorem pairFive (hd : intLen C r = 5) (h : R32.FiveBlock C r) :
    Track C r 352 := by
  obtain ⟨h3,hq,hcases⟩ := h
  let e := effectiveFirst (v10ColState C r 1)
  let f := effectiveLast (v10ColState C r 3)
  let y := after3 (initB e)
  have he : e.hasR = true := by
    unfold e
    rcases hcases with ⟨ha,_⟩|⟨ha|ha,_⟩ <;> rw [ha] <;> rfl
  have hp : corrected C r 0 = tripleParam (initial e) true := by
    rw [corrected,cleanParam,hd,ite_eq_left (by decide),hq]
    change merged.params (effectivePrefix 0 (frozenInit (v10ColState C r 1))) (v10ColState C r 2) = _
    rw [h3]; rfl
  have ht : corrected C r 1 =
      reset (lastP (v10ColState C r 1) .st3 (v10ColState C r 3) merged (v10RawBranch C r 1)) true true := by
    rw [corrected,ite_eq_left ⟨h3,by rw [hq]; rfl⟩]
    have h : cleanParam C r 1 = lastP (v10ColState C r 1) (v10ColState C r 2)
        (v10ColState C r 3) (v10RawBranch C r 0) (v10RawBranch C r 1) := by
      rw [cleanParam,hd,ite_eq_right (by decide)]; rfl
    rw [h,h3,hq]
  have hy := after3_ok _ (initOK e) (initGate e).2
  have hfin : Finish y (corrected C r 1) f := by
    rw [ht]
    rcases hcases with ⟨ha,hc,hu⟩|⟨ha,hc,hu⟩
    · unfold y e f
      rw [ha,hu]
      rcases hc with hc|hc <;> rw [hc] <;>
        exact followTriple .st3 _ (by decide) false (by simp)
    · have hg : BGate y := by
        unfold y e
        rcases ha with ha|ha <;> rw [ha] <;> exact ⟨Or.inr rfl,rfl⟩
      refine ⟨after3 y,after3_ok _ hy hg.2,?_,?_,?_,?_⟩
      · unfold f
        rw [hc,hu]
        have hh := tripleEdge y hg false (by simp)
        unfold y e at hh ⊢
        rcases ha with ha|ha <;> rw [ha] at hh ⊢ <;> exact hh
      · exact (by decide : 1 ≤ (2:ℕ))
      · unfold y e
        rcases ha with ha|ha <;> rw [ha] <;> exact Or.inr (Or.inr (Or.inl rfl))
      · unfold y e
        rcases ha with ha|ha <;> rw [ha] <;> rfl
  obtain ⟨z,hz,hfinal,hk,hact,hidx⟩ := hfin
  let x := fun k : ℕ => if k = 0 then initB e else if k = 1 then y else z
  unfold Track
  rw [hd]
  refine ⟨x,rfl,?_,?_,hk,hact,hidx⟩
  · intro k _
    dsimp only [x]; split_ifs <;> first | exact initOK e | exact hy | exact hz
  intro k hk
  rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
  · rw [hp,nextCol,hd,ite_eq_left (by decide),show 0+2 = (2:ℕ) by decide,h3]
    exact tripleEdge _ (initGate e) true (fun _ => he)
  · rw [nextCol,hd,ite_eq_right (by decide)]
    exact hfinal

theorem short : Covers (fun C r n => Anchored C r n ∧ intLen C r ≤ 5) := by
  intro M C I em r0 rule t eid pin pout ei eo f X hs h
  obtain ⟨ha,hd⟩ := h
  by_cases h4 : intLen C (cycShift (numIntervals_pos C) r0 t) ≤ 4
  · exact R32.passShort C I em r0 rule t eid pin pout ei eo f X hs ⟨ha,Or.inl h4⟩
  have h5 : intLen C (cycShift (numIntervals_pos C) r0 t) = 5 := by omega
  by_cases hi : Interior C (cycShift (numIntervals_pos C) r0 t)
  · have ht := (fiveShape ha h5 (selected X hs).1.1).1
    apply passTrack X hs ha
    rw [ht]
    exact pairFive h5 ((R32.fiveBlock ha h5 (selected X hs).1.1).mp hi)
  exact rescueB X hs ha ((R32.fiveIff X hs ha h5).mpr hi)
