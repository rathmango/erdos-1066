module

public import Erdos1066.Lower19_72_R32Routes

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


theorem rawTriple {k : ℕ} (hS : CleanStrip C r) (hk : k+4 ≤ intLen C r)
    (hc : v10ColState C r (k+2) = .st3)
    (hm : (v10RawBranch C r k).budget.exists = true) :
    (v10RawState C r k).prev.hasR = true ∧
    (v10RawBranch C r k).budget = .three ∧ (v10RawBranch C r k).uS = false ∧
    (v10RawBranch C r k).uR = false ∧ (v10RawBranch C r k).closeNow = true := by
  have h := (v10RawBranch_spec hS hk).1
  rw [hc] at h
  generalize v10RawState C r k = s at *
  generalize v10RawBranch C r k = b at *
  cases he : s.prev.hasR <;>
    simp only [frozenBranches,he,Bool.false_eq_true,reduceCtorEq,↓reduceIte,List.mem_cons,
      List.not_mem_nil,or_false] at h
  · subst b; cases hm
  · rcases h with rfl|rfl
    · exact ⟨rfl,rfl,rfl,rfl,rfl⟩
    · cases hm

theorem finalClosed (hS : CleanStrip C r) (hd : 4 ≤ intLen C r)
    (h3 : v10ColState C r (intLen C r - 2) = .st3)
    (hm : (v10RawBranch C r (intLen C r - 4)).budget.exists = true) :
    let p := cleanParam C r (intLen C r-4)
    Closed3 p ∧ p.tEx = true ∧ p.te = 3 ∧ p.qExtK = 1 ∧ p.uS = false := by
  have h3' : v10ColState C r (intLen C r - 4 + 2) = .st3 := by
    rwa [show intLen C r - 4 + 2 = intLen C r-2 by omega]
  obtain ⟨_,hb,hs,hr,hc⟩ := rawTriple hS (by omega) h3' hm
  simp only [cleanParam,ite_eq_right (Nat.lt_irrefl _),h3',frozenFinishBranch,hr,
    Bool.false_eq_true,↓reduceIte,FrozenBranch.params,hb,hs,hc,Closed3]
  exact ⟨⟨trivial,by simp [V10ColState.sOp,FrozenBudget.exists],rfl,trivial⟩,rfl,rfl,rfl,trivial⟩

theorem actualClosed (hS : CleanStrip C r) (hd : 4 ≤ intLen C r)
    (h3 : v10ColState C r (intLen C r - 2) = .st3)
    (hm : (v10RawBranch C r (intLen C r - 4)).budget.exists = true)
    {d : DP10} (hdp : d ∈ (cleanPath C r pid_in t em_in).run (intLen C r - 3)) :
    (∀ k v, (k,v) ∈ d → Cleared k) ∧
    ∀ l, extractRunToFrontier true (terminal C r).prevPrev.hasR true true false true l 0 d =
      extractRunToFrontier true (terminal C r).prevPrev.hasR true true true true l 0 d := by
  rw [show intLen C r - 3 = intLen C r - 4 + 1 by omega, Path.run] at hdp
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hdp
  have hf := (finalClosed hS hd h3 hm).1
  refine ⟨fun _ _ h => clearAdvance hf h,fun l => clearVector _ _ _ _ _ _ _ ?_⟩
  exact fun _ _ h _ => clearAdvance hf h

theorem internalNext {k : ℕ} (hm : (v10RawBranch C r k).budget.exists = true) :
    (cleanParam C r (k+1)).tKm2Ex = true := by
  have hn (s : FrozenState) : (frozenNormalize 3 s).merged = s.merged := by
    unfold frozenNormalize
    split_ifs <;> dsimp only <;> split_ifs <;> rfl
  have he : (v10EffectiveRawState C r (k+1)).merged = true := by
    cases k <;> exact hm
  unfold cleanParam
  split
  · exact he
  · exact (hn _).trans he

theorem noInternal {n k : ℕ} (hk : k < intLen C r - 4)
    (h3 : v10ColState C r (k + 2) = .st3)
    (hm : (v10RawBranch C r k).budget.exists = true)
    (hinit : (initB (effectiveFirst (v10ColState C r 1))).g < s3_OFFL) :
    ¬ routeB C r n := by
  rintro ⟨x,hx,ok,steps,_⟩
  let g := fun k => (x k).g
  have h0 : g 0 < s3_OFFL := by dsimp only [g]; rw [hx]; exact hinit
  have hpref := boundedPrefixes (N := intLen C r - 3) (p := cleanParam C r) (T := s3_table 0) h0 (by
    intro j hj hg
    obtain ⟨hsb,k4,ph,dis,lag,prev,l4,r2⟩ := ok j (by omega)
    exact (s3B_step_mem 0 (phB := (x j).ph) hsb k4 ph dis lag prev l4 r2 hg (steps j hj)).2)
  have h := steps k (by omega)
  rw [nextCol,ite_eq_left hk,h3] at h
  have hr := tripleReset (x k) (x (k+1)) (ok k (by omega)) (ok _ (by omega))
    (hpref.1 _ (by omega)) h
  have hs := BStamp (x (k+1)) (x (k+1+1)) (ok _ (by omega)) (ok _ (by omega))
    (hpref.1 _ (by omega)) (steps (k+1) (by omega))
  have he := hs.2.2.1
  rw [internalNext hm,hr] at he
  cases he

variable (X : ContextB C CertData.nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
local notation "cid" => v10DPCanon (rule.nodes[t]'X.ht)
local notation "rr" => cycShift (numIntervals_pos C) r0 t

def Interior (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : Prop :=
  ∃ k < intLen C r - 4, v10ColState C r (k+2) = .st3 ∧ (v10RawBranch C r k).budget.exists = true

theorem interiorBlock (hs : cid ∈ S) (h : Interior C rr) : ¬ routeB C rr cid := by
  obtain ⟨k,hk,h3,hm⟩ := h
  obtain ⟨_,_,_,⟨_,_,_,_,hb,_⟩,_⟩ := s3_edge_sound X.heid X.hspec (isS hs)
  exact noInternal hk h3 hm (hb _ (r30_effectiveFirst_ne_st1L (v10ColState C rr 1))).2.1
