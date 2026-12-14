module

public import Erdos1066.Lower19_72_R32AStep
public import Erdos1066.Lower19_72_R32Exit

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


private theorem mapEq {α β : Type} {l : List α} {leB : β → β → Bool} {f g : α → β}
    (h : ∀ x ∈ l, f x = g x) : paretoMap leB f l = paretoMap leB g l := by
  unfold paretoMap
  generalize ([] : List β) = a
  induction l generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,List.foldl_cons,h x (List.mem_cons_self ..)]
    exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) _

theorem terminalFields :
    (terminal C r).prevPrev = (v10EffectiveRawState C r (intLen C r - 4)).prev ∧
    (terminal C r).prev = nextCol C r (intLen C r - 4) ∧
    (terminal C r).merged = (cleanParam C r (intLen C r - 4)).tEx := by
  have hn (s : FrozenState) : (frozenNormalize 3 s).prevPrev = s.prevPrev ∧
      (frozenNormalize 3 s).merged = s.merged := by
    unfold frozenNormalize
    split_ifs <;> dsimp only <;> split_ifs <;> exact ⟨rfl,rfl⟩
  unfold terminal
  dsimp only
  rw [(hn _).1,(hn _).2,frozenNormalize_prev,cleanParam,ite_eq_right (Nat.lt_irrefl _),
    nextCol,ite_eq_right (Nat.lt_irrefl _)]
  exact ⟨frozenNormalize_prev _ _,rfl,rfl⟩

theorem prevActual (s : ℕ → FrozenState)
    (hi : (s 0).prev = effectiveFirst (v10ColState C r 1))
    (hp : ∀ k < intLen C r - 3, Stamp (s k) (s (k+1)) (nextCol C r k) (cleanParam C r k))
    {k : ℕ} (hk : k ≤ intLen C r - 4) :
    (s k).prev = (v10EffectiveRawState C r k).prev := by
  cases k with
  | zero => exact hi
  | succ k =>
    rw [(hp k (by omega)).2.1,nextCol,ite_eq_left (by omega)]
    cases k <;> rfl

theorem alternativeExit (P : Path) (j : ℕ) {last : FrozenState} {m : Bool}
    {L : List DP10} (hl : poolLeBool DP10.leBool L (P.run (j+1)) = true)
    (he : poolLeBool DP13.leBool (poolGetStd13 pid_out)
      (poolExtractRunToFrontier true last.prevPrev.hasR last.prev.hasR last.prev.hasL m
        last.prev.is3 (em_out == 1) 0 L) = true)
    (hm : m = (P.param j).tEx ∨ Closed3 (P.param j)) :
    poolLeBool DP13.leBool (poolGetStd13 pid_out)
      (poolExtractRunToFrontier true last.prevPrev.hasR last.prev.hasR last.prev.hasL
        (P.param j).tEx last.prev.is3 (em_out == 1) 0 (P.run (j+1))) = true := by
  have h := exitLower hl he
  rcases hm with rfl|hc
  · exact h
  have heq : poolExtractRunToFrontier true last.prevPrev.hasR last.prev.hasR last.prev.hasL
      m last.prev.is3 (em_out == 1) 0 (P.run (j+1)) =
      poolExtractRunToFrontier true last.prevPrev.hasR last.prev.hasR last.prev.hasL
      (P.param j).tEx last.prev.is3 (em_out == 1) 0 (P.run (j+1)) := by
    unfold poolExtractRunToFrontier
    apply mapEq
    intro d hmem
    have hv := clearRun hc hmem true last.prevPrev.hasR last.prev.hasR last.prev.hasL
      last.prev.is3 (em_out == 1) 0
    cases m <;> cases (P.param j).tEx
    · rfl
    · exact hv
    · exact hv.symm
    · rfl
  rw [heq] at h
  exact h

theorem transferEnd (hd : 4 ≤ intLen C r) (s : ℕ → FrozenState)
    (hi : (s 0).prev = effectiveFirst (v10ColState C r 1))
    (hp : ∀ k < intLen C r - 3, Stamp (s k) (s (k+1)) (nextCol C r k) (cleanParam C r k))
    {L : List DP10}
    (hl : poolLeBool DP10.leBool L
      ((cleanPath C r pid_in t em_in).run (intLen C r - 3)) = true)
    (he : extract (s (intLen C r - 3)) L pid_out em_out) :
    cleanBound C r pid_in pid_out t em_in em_out := by
  let j := intLen C r - 4
  have hj : intLen C r - 3 = j+1 := by unfold j; omega
  obtain ⟨h1,h2,_,hm⟩ := hp j (by omega)
  obtain ⟨h3,h4,h5⟩ := terminalFields (C := C) (r := r)
  have hpp : (s (j+1)).prevPrev = (terminal C r).prevPrev :=
    h1.trans ((prevActual s hi hp (le_refl j)).trans h3.symm)
  have hc : (s (j+1)).prev = (terminal C r).prev := h2.trans h4.symm
  rw [hj] at he hl
  unfold extract at he
  rw [hpp,hc] at he
  unfold cleanBound
  dsimp only
  rw [hj,h5]
  exact alternativeExit (cleanPath C r pid_in t em_in) j (last := terminal C r)
    (m := (s (j+1)).merged) (pid_out := pid_out) (em_out := em_out) hl he hm
