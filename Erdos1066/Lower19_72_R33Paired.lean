module

public import Erdos1066.Lower19_72_R33Zero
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
def Replay (p : ℕ → RunColParams) (j : ℕ) (P : List DP10) : ℕ → List DP10
  | 0 => P
  | d+1 => (Replay p j P d).map (advance (p (j+d)))

theorem replayLower {P : Path} {j : ℕ} {Q : List DP10} (d : ℕ)
    (hl : poolLeBool DP10.leBool Q (P.run j) = true) :
    poolLeBool DP10.leBool (Replay P.param j Q d) (P.run (j+d)) = true := by
  induction d with
  | zero => exact hl
  | succ d ih =>
    rw [Replay,Nat.add_succ,Path.run]
    exact mapLower ih _

theorem compose {P Q R : List DP10} (h : poolLeBool DP10.leBool P Q = true)
    (h' : poolLeBool DP10.leBool Q R = true) : poolLeBool DP10.leBool P R = true := by
  refine List.all_eq_true.mpr fun d hd => ?_
  obtain ⟨v,hv,hvd⟩ := List.any_eq_true.mp (List.all_eq_true.mp h' _ hd)
  obtain ⟨u,hu,huv⟩ := List.any_eq_true.mp (List.all_eq_true.mp h _ hv)
  exact List.any_eq_true.mpr ⟨u,hu,Corner.hitTrans huv hvd⟩

def Allow (T : FixPoolTable) (g : ℕ → ℕ) (p : ℕ → RunColParams) (k : ℕ) (q : RunColParams) :=
  q = p k ∨
  (q = reset (p k) true true ∧ (p k).stKm1Is3 = true ∧ (p k).tKm2Ex = true ∧
   0 < k ∧ Closed3 (p (k-1)) ∧
   ((p k).tEx = false ∨ ∃ j ≤ k, poolLeBool DP10.leBool (T.poolAt (g (k+1)))
       (Replay p j (T.poolAt (g j)) (k+1-j)) = true))

theorem transfer {T : FixPoolTable} {g : ℕ → ℕ} {P : Path} {N : ℕ}
    (ht : T.closedOK = true) (h0 : poolLeBool DP10.leBool (T.poolAt (g 0)) P.start = true)
    (he : ∀ k < N, ∃ q, (g k,g (k+1),q) ∈ T.edges ∧ Allow T g P.param k q) :
    poolLeBool DP10.leBool (T.poolAt (g N)) (P.run N) = true := by
  induction N using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact h0
    | succ k =>
      have prev (j : ℕ) (hj : j ≤ k) := ih j (by omega) (fun m hm => he m (by omega))
      obtain ⟨q,hq,h⟩ := he k (by omega)
      have std : poolLeBool DP10.leBool (T.poolAt (g (k+1))) ((P.run k).map (advance q)) = true := by
        refine List.all_eq_true.mpr fun d hd => ?_
        obtain ⟨d,hmem,rfl⟩ := List.mem_map.mp hd
        obtain ⟨w,hw,hl⟩ := List.any_eq_true.mp (List.all_eq_true.mp (prev k le_rfl) d hmem)
        have hc : checkFixEdge T.poolAt (g k) (g (k+1)) q = true := List.all_eq_true.mp ht _ hq
        obtain ⟨z,hz,hz'⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc w hw)
        exact List.any_eq_true.mpr ⟨z,hz,cutStep _ hl hz'⟩
      rcases h with rfl|⟨rfl,hp,_,hk,hc,hz|⟨j,hj,hr⟩⟩
      · exact std
      · rw [Path.run]
        have hmap : (P.run k).map (advance (reset (P.param k) true true)) =
            (P.run k).map (advance (P.param k)) := by
          apply List.map_congr_left
          intro d hd
          apply zeroAdvance _ _ _ hp hz
          have he : P.run k = (P.run (k-1)).map (advance (P.param (k-1))) := by
            conv => lhs; rw [show k = k-1+1 by omega,Path.run]
          rw [he] at hd
          obtain ⟨w,_,rfl⟩ := List.mem_map.mp hd
          exact fun _ _ hm => clearAdvance hc hm
        rwa [← hmap]
      · have hl := replayLower (k+1-j) (prev j hj)
        rw [show j+(k+1-j) = k+1 by omega] at hl
        exact compose hr hl
