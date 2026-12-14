module

public import Erdos1066.Lower19_72_R31Frozen
public import Erdos1066.Lower19_72_R31Decode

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
attribute [local irreducible] s3B_gidOf s3_gFS s3_gMeta

theorem BState.decode (x : BState) (h : x.ok) (hg : x.g < s3_OFFL) :
    s3_gFS.get x.g = x.s := by
  obtain ⟨hs,hk,hph,hd,hl,hp,h1,h2⟩ := h
  exact (r31B_decode (phB := x.ph) hs hk hph hd hl hp h1 h2 hg).2.2.1

def after3 (x : BState) : BState :=
  ⟨min 4 (x.k+1),
    ⟨x.s.prev,.st3,false,false,0,0,false,x.s.leftBusy || decide (x.k+2 < 3),
      ⟨0,by decide⟩,0,⟨0,by decide⟩⟩,
    if x.ph == 0 then 1 else if x.prev > x.dis then 10 else 2,
    if x.ph == 0 then x.lag else if x.prev > x.dis then x.prev else x.dis,
    0, if x.ph == 0 then min 2 x.s.total else 0,
    if x.ph == 0 then (if x.l1 == 4 then 4 else 0) else x.l1,0⟩

theorem after3_ok (x : BState) (hx : x.ok)
    (h : (if x.ph == 0 then decide (x.lag ≤ 1) else decide (x.prev < 2)) = true) :
    (after3 x).ok := by
  obtain ⟨_,_,_,hd,_,_,hl,_⟩ := hx
  refine ⟨by rfl, min_le_left _ _, ?_, ?_, by exact Nat.zero_le _, ?_, ?_, by exact Nat.zero_le _⟩
  · simp only [after3, BState.active]; split_ifs <;> omega
  · dsimp only [after3]; split_ifs at h ⊢ <;> simp only [decide_eq_true_eq] at h <;> omega
  · dsimp only [after3]; split <;> omega
  · dsimp only [after3]; split_ifs <;> omega

private theorem pass {α : Type} {x : α} {l : List α} {b : Bool}
    (h : x ∈ (if b then [] else l)) : x ∈ l := by
  cases b
  · exact h
  · cases h

private theorem passNot {α : Type} {x : α} {l : List α} {b : Bool}
    (h : x ∈ (if !b then [] else l)) : b = true ∧ x ∈ l := by
  cases b
  · cases h
  · exact ⟨rfl,h⟩

theorem after3_eq (x : BState) {g : ℕ} {p : RunColParams}
    (h : (g,p) ∈ s3B_step x.k x.s x.ph x.dis x.lag x.prev x.l1 x.r1 .st3) :
    g = (after3 x).g ∧
    (if x.ph == 0 then decide (x.lag ≤ 1) else decide (x.prev < 2)) = true := by
  unfold s3B_step at h
  have h := pass (pass (pass (pass h)))
  obtain ⟨gate,h⟩ := passNot h
  refine ⟨?_,?_⟩
  swap
  · cases hp : (x.ph == 0) <;> simp only [hp, Bool.false_eq_true, ↓reduceIte] at gate ⊢ <;> exact gate
  cases hp : (x.ph == 0) <;>
    cases hpv : (x.s.prev == .st2 || x.s.prev == .st1R || x.s.prev == .st3) <;>
    simp only [hp,hpv,Bool.false_eq_true, ↓reduceIte,List.map_cons,List.map_nil,
      List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h <;>
    simp only [after3,BState.g,hp,Bool.false_eq_true, ↓reduceIte] <;>
    first | exact h.1 | exact h.elim (fun t => t.1) (fun t => t.1)

/-- Stored merged bit after any certified B transition into the triple column. -/
theorem tripleReset (x y : BState) (hx : x.ok) (hy : y.ok) (hg : y.g < s3_OFFL)
    {p : RunColParams}
    (h : (y.g,p) ∈ s3B_step x.k x.s x.ph x.dis x.lag x.prev x.l1 x.r1 .st3) :
    y.s.merged = false := by
  obtain ⟨he,hgate⟩ := after3_eq x h
  rw [← y.decode hy hg,he,(after3 x).decode (after3_ok x hx hgate) (he ▸ hg)]
  rfl

theorem terminalMerge (h : (v10RawBranch C r (intLen C r-4)).budget.exists = true) :
    (terminal C r).merged = true := by
  have hn (s : FrozenState) : (frozenNormalize 3 s).merged = s.merged := by
    unfold frozenNormalize
    split_ifs <;> dsimp only <;> split_ifs <;> rfl
  unfold terminal
  dsimp only
  rw [hn]
  unfold frozenAdvance frozenFinishBranch
  split <;> first | rfl | exact h

/-- A conditional obstruction to pointwise use of the B controller. It does not assert
existence of such geometry, failure of the pool bound, or failure of StepGoal. -/
theorem lastMerged3 {n : ℕ} (hd : 4 ≤ intLen C r)
    (h3 : v10ColState C r (intLen C r-2) = .st3)
    (hm : (v10RawBranch C r (intLen C r-4)).budget.exists = true)
    (ht : traceB C r n)
    (hg : (initB (effectiveFirst (v10ColState C r 1))).g < s3_OFFL) : False := by
  obtain ⟨x,hx,ok,steps,_,_,hmatch,_⟩ := ht
  let g := fun k => (x k).g
  have h0 : g 0 < s3_OFFL := by dsimp only [g]; rw [hx]; exact hg
  have hpref := prefixEdges (N := intLen C r - 3) (p := cleanParam C r) (T := s3_table 0) h0 (by
    intro k hk hg
    obtain ⟨hsb,k4,ph,dis,lag,prev,l4,r2⟩ := ok k (by omega)
    exact (s3B_step_mem 0 (phB := (x k).ph) hsb k4 ph dis lag prev l4 r2 hg (steps k hk)).2)
  have hh := steps (intLen C r-4) (by omega)
  rw [nextCol,ite_eq_right (Nat.lt_irrefl _),show intLen C r-4+2 = intLen C r-2 by omega,h3,
    show intLen C r-4+1 = intLen C r-3 by omega] at hh
  have hf := tripleReset _ _ (ok (intLen C r-4) (by omega)) (ok _ le_rfl) hpref.1 hh
  rw [hmatch.2.2.2.1,terminalMerge hm] at hf
  cases hf


variable (X : ContextB C CertData.nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
local notation "cid" => v10DPCanon (rule.nodes[t]'X.ht)
local notation "rr" => cycShift (numIntervals_pos C) r0 t

theorem guarded (hs : cid ∈ S) (ha : Anchored C rr cid)
    (h3 : v10ColState C rr (intLen C rr-2) = .st3)
    (hm : (v10RawBranch C rr (intLen C rr-4)).budget.exists = true) :
    ¬ traceB C rr cid := by
  intro ht
  obtain ⟨_,_,_,⟨_,_,_,_,hb,_⟩,_⟩ := s3_edge_sound X.heid X.hspec (isS hs)
  exact lastMerged3 (bSize X ha.2 ha.1.2.1 (has3 ha.1)) h3 hm ht
    (hb _ (r30_effectiveFirst_ne_st1L (v10ColState C rr 1))).2.1
