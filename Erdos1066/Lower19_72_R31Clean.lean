module

public import Erdos1066.Lower19_72_R31Path

@[expose] public section

open G3bRoute Erdos1066.Lower19_72
-- DirectClean lines 11–15
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
-- DirectClean lines 28–104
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
-- DirectClean lines 158–235
open G3b R30 Erdos1066.Lower19_72.OuterClassify
open Erdos1066.Lower19_72.CertRuleS3
open Erdos1066.Lower19_72.CertRuleFast
open Erdos1066.Lower19_72.OuterMntiM1Geom
open Erdos1066.Lower19_72.OuterCornerGeo
open Erdos1066.Lower19_72.OuterMergedTExec
open Erdos1066.Lower19_72.DPPeriodicity
set_option maxHeartbeats 3600000
set_option linter.unusedVariables false
namespace Steps
noncomputable section
variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
  {I em : Fin (numIntervals C) → ℕ}
  {r0 r : Fin (numIntervals C)} {rule : RuleSpec}
  {t eid pid_in pid_out em_in em_out : ℕ} {is_first : Bool}
variable (X : ContextB C CertData.nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
local notation "cid" => v10DPCanon (rule.nodes[t]'X.ht)

def input (pin t ei : ℕ) := poolPrepNonM1 (poolGet pin).2 true (t == 0) ei (poolGetStd13 pin)
def start (pin t ei : ℕ) (c : V10ColState) :=
  poolInitRunFromFrontier (poolGet pin).2 (poolGet pin).2 c.hasL c.qExt (input pin t ei)

theorem ends (hs : cid ∈ S) :
    (poolGet pid_in).1 = .std (poolGetStd13 pid_in) ∧
    poolGet pid_out = (.std (poolGetStd13 pid_out), true) ∧
    (em_out = 0 ∨ em_out = 1) := by
  obtain ⟨_, he, ⟨_, ho⟩, ⟨_, _, hi, _⟩, _⟩ := s3_edge_sound X.heid X.hspec (isS hs)
  exact ⟨by rw [poolGetStd13, hi], by rw [poolGetStd13, ho], he⟩

theorem startEq {pin : ℕ} (hi : (poolGet pin).1 = .std (poolGetStd13 pin))
    {P : List DP13} (hp : (poolGet pin).1 = .std P) : P = poolGetStd13 pin :=
  JuncPool.std.inj (hp.symm.trans hi)

theorem noM1 {pin : ℕ} (hi : (poolGet pin).1 = .std (poolGetStd13 pin))
    {P} (hp : (poolGet pin).1 = .m1 P) : False := by rw [hi] at hp; cases hp

def terminal (C : OuterBoundary M.X) (r : Fin (numIntervals C)) :=
  let k := intLen C r - 4
  let s := v10EffectiveState C r 3 k
  frozenNormalize 3 (frozenAdvance s (k+2) (effectiveLast (v10ColState C r (k+2)))
    (frozenFinishBranch s (v10RawBranch C r k)))

def cleanParam (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (k : ℕ) :=
  if k < intLen C r - 4 then
    (v10RawBranch C r k).params (v10EffectiveRawState C r k) (v10ColState C r (k+2))
  else
    let s := v10EffectiveState C r 3 k
    (frozenFinishBranch s (v10RawBranch C r k)).params s (effectiveLast (v10ColState C r (k+2)))

def cleanPath (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (pin t ei : ℕ) : Path :=
  ⟨start pin t ei (effectiveFirst (v10ColState C r 1)), cleanParam C r, intLen C r - 3⟩

def cleanBound (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (pin pout t ei eo : ℕ) : Prop :=
  let s := terminal C r
  poolLeBool DP13.leBool (poolGetStd13 pout)
    (poolExtractRunToFrontier true s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged s.prev.is3
      (eo == 1) 0 ((cleanPath C r pin t ei).run (intLen C r - 3))) = true

theorem cleanStep (hr : r = cycShift (numIntervals_pos C) r0 t)
    (hs : cid ∈ S) (hS : CleanStrip C r) (hD : 4 ≤ intLen C r)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hlf : em_in = 1 → LFreeAt C r ∧ v10ColState C r 1 = .st2)
    (hb : cleanBound C r pid_in pid_out t em_in em_out) :
    StepGoal C CertData.nodeGeom r0 rule t pid_in pid_out em_in em_out := by
  obtain ⟨hi,ho,he⟩ := ends X hs
  let p := cleanPath C r pid_in t em_in
  have hp : p.len = intLen C r - 3 := rfl
  refine step_clean_ctrlB X hr hS (by omega) hT (nz hs) hlf (cap := 3) p.table p.closed
    id ?_ ?_ ho ?_ (fun _ h => (noM1 hi h).elim) ?_
  · intro k hk
    have h := p.edge k (by omega)
    change (k,k+1,cleanParam C r k) ∈ p.table.edges at h
    rw [cleanParam, ite_eq_left hk] at h
    exact h
  · intro _
    have h := p.edge (intLen C r - 4) (by omega)
    change (_,_,cleanParam C r (intLen C r - 4)) ∈ p.table.edges at h
    rw [cleanParam, ite_eq_right (Nat.lt_irrefl _)] at h
    exact h
  · intro P hP
    refine ⟨fun h => by omega, fun _ => ?_⟩
    rw [startEq hi hP, id_eq, p.atRun 0 (by omega)]
    exact assocRefl _
  · intro _
    dsimp only [id]
    rw [show intLen C r - 4 + 1 = intLen C r - 3 by omega, p.atRun _ (by omega)]
    unfold cleanBound at hb
    exact ⟨fun h => by rw [h] at hb; exact hb, fun h => by rw [h] at hb; exact hb,
      fun h => by omega⟩

theorem smallRaw (h : intLen C r ≤ 3) :
    (v10RawState C r (intLen C r - 3)).total ≠ 3 := by
  rw [Nat.sub_eq_zero_of_le h, v10RawState]
  cases v10ColState C r 1 <;> decide

theorem bFirst (hd : 3 ≤ intLen C r) (h : v10ColState C r 1 = .st3) :
    bM1 C r = 0 := by
  classical
  have he : ∃ m, m < intLen C r - 2 ∧ v10ColState C r (m+1) = .st3 := ⟨0, by omega, h⟩
  rw [bM1, dite_eq_left he]
  exact Nat.eq_zero_of_le_zero (Nat.find_min' he ⟨by omega, h⟩)

theorem bSize (h : S3Canon1B C r cid) (hd : 3 ≤ intLen C r)
    (hx : ∃ m, m < intLen C r - 2 ∧ v10ColState C r (m+1) = .st3) : 4 ≤ intLen C r := by
  by_contra hn
  obtain ⟨m,hm,h3⟩ := hx
  have hm0 : m = 0 := by omega
  subst m
  have hb := bFirst hd h3
  have hz : bDisj C r = 0 := by simp [bDisj,bPrev,bLag,hb]
  obtain ⟨_,_,hfl,_⟩ := h
  rcases hfl with ⟨h,_⟩ | ⟨_,sz,ctx,⟨h1,h2,_⟩,_⟩ | ⟨_,_,ht,_⟩
  · omega
  · omega
  · exact smallRaw (by omega) ht

theorem bNoFirst (hs : cid ∈ S) (hd : 3 ≤ intLen C r) (h : S3Canon1B C r cid)
    (he : em_in = 1) : v10ColState C r 1 ≠ .st3 := by
  classical
  intro h3
  have hb := bFirst hd h3
  have ha : bAnc C r ≤ 1 := by unfold bAnc; rw [hb]; split <;> omega
  obtain ⟨lf,rf,hfl,hl⟩ := h
  have hf : lf = false := by
    rcases hfl with ⟨_,h,_⟩ | ⟨_,_,_,_,h,_⟩ | ⟨_,_,_,h,_⟩ <;>
      simp [h,show ¬2 ≤ bAnc C r by omega]
  have hm := in1 X hs he
  rw [hl, hf] at hm
  simp only [show ¬ (4 ≤ bAnc C r ∧ L1TauAt C r) by omega, decide_false] at hm
  cases rf <;> simp [s3Cid] at hm
  split at hm <;> omega
