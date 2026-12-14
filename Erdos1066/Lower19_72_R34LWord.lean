module

public import Erdos1066.Lower19_72_R34LMonitor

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

theorem capStep (s : FrozenState) (k : ℕ) (c : V10ColState) :
    frozenTransitions 3 s (min 4 k + 2) c = frozenTransitions 3 s (k+2) c := by
  have h1 : frozenEntry s (min 4 k + 2) c = frozenEntry s (k+2) c := by
    simp only [frozenEntry,show (min 4 k + 2 < 5) ↔ k + 2 < 5 by omega,
      show (min 4 k + 2 < 3) ↔ k + 2 < 3 by omega]
  have h2 : frozenBranches s (min 4 k + 2) c = frozenBranches s (k+2) c := by
    simp only [frozenBranches,h1,show (min 4 k + 2 < 5) ↔ k + 2 < 5 by omega,
      show (min 4 k + 2 < 4) ↔ k + 2 < 4 by omega]
  have h3 : frozenNextOneX s (min 4 k + 2) c = frozenNextOneX s (k+2) c := by
    simp only [frozenNextOneX,show (min 4 k + 2 - 1 ≤ 2) ↔ k + 2 - 1 ≤ 2 by omega]
  have h4 : frozenAdvance s (min 4 k + 2) c = frozenAdvance s (k+2) c := by
    funext b; simp only [frozenAdvance,h3]
  unfold frozenTransitions
  rw [h2,h4]

theorem small (hS : CleanStrip C r) (hD : 3 ≤ intLen C r)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg) : hReal C r ≤ 3 := by
  by_contra h4
  have hge := (cleanStrip_le_hReal_iff (cleanStrip_family hS (by omega)) 4).mp (by omega)
  push_cast at hge hT
  linarith

def st (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (k : ℕ) :=
  if k < intLen C r - 3 then v10EffectiveState C r 3 k else terminal C r

def br (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (k : ℕ) :=
  if k < intLen C r - 4 then v10RawBranch C r k
  else frozenFinishBranch (v10EffectiveState C r 3 k) (v10RawBranch C r k)

def beginCol (C : OuterBoundary M.X) (r : Fin (numIntervals C)) :=
  effectiveFirst (v10ColState C r 1)

theorem initialState (hS : CleanStrip C r) (hd : 4 ≤ intLen C r) (hh : hReal C r ≤ 3) :
    st C r 0 = frozenInit (beginCol C r) := by
  rw [st,ite_eq_left (by omega)]
  exact (v10_effective_trace hS (L := 0) (by omega) hh).initial

theorem transition (hS : CleanStrip C r) (hh : hReal C r ≤ 3)
    {k : ℕ} (hk : k < intLen C r - 3) :
    (br C r k,st C r (k+1)) ∈ frozenTransitions 3 (st C r k) (min 4 k + 2) (nextCol C r k) := by
  have hx := (v10_effective_trace hS (L := k+1) (by omega) hh).step k (by omega)
  rw [capStep,st,st,ite_eq_left hk,br,nextCol]
  by_cases hi : k < intLen C r - 4
  · rw [ite_eq_left hi,ite_eq_left hi,ite_eq_left (by omega)]
    exact hx
  rw [ite_eq_right hi,ite_eq_right hi,ite_eq_right (by omega),terminal,
    show intLen C r-4 = k by omega]
  exact OuterV10ExecRun.effectiveLast_transition (frozenFinishBranch_transition hx)

theorem sameParam {k : ℕ} (hk : k < intLen C r - 3) :
    (br C r k).params (st C r k) (nextCol C r k) = cleanParam C r k := by
  rw [br,st,ite_eq_left hk,cleanParam,nextCol]
  split
  · rw [v10EffectiveState,frozenNormalize_params]
  · rfl

theorem correctParam {k : ℕ} (hk : k < intLen C r - 3) :
    par (st C r k) (br C r k) (nextCol C r k) false = corrected C r k := by
  simp only [par,Bool.false_eq_true,↓reduceIte,sameParam hk]
  rw [st,ite_eq_left hk]
  cases k with
  | zero =>
    have hm : (v10EffectiveState C r 3 0).merged = false := by
      unfold v10EffectiveState frozenNormalize
      split_ifs <;> dsimp only <;> split_ifs <;> rfl
    simp [hm,corrected]
  | succ k =>
    obtain ⟨_,hp,hm⟩ := priorFields (C := C) (r := r) k
    rw [hp,hm,corrected]

def NoTriple (C : OuterBoundary M.X) (r : Fin (numIntervals C)) :=
  ∀ m < intLen C r - 2, v10ColState C r (m+1) ≠ .st3

theorem nextNo (ha : NoTriple C r) {k : ℕ} (hk : k < intLen C r - 3) :
    nextCol C r k ≠ .st3 := by
  have hn := ha (k+1) (by omega)
  unfold nextCol
  split
  · exact hn
  · exact r30_effectiveLast_ne_st3 hn

theorem noReset (ha : NoTriple C r) {k : ℕ} (hk : k < intLen C r - 3) :
    corrected C r k = cleanParam C r k := by
  cases k with
  | zero => rfl
  | succ k => rw [corrected,ite_eq_right (fun h => ha (k+1) (by omega) h.1)]

theorem noInterior (ha : ¬ Interior C r) {k : ℕ} (hk : k < intLen C r - 3) :
    corrected C r k = cleanParam C r k := by
  cases k with
  | zero => rfl
  | succ k => rw [corrected,ite_eq_right (fun h => ha ⟨k,by omega,h⟩)]
