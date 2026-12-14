module

public import Erdos1066.Lower19_72_R33Successor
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

theorem tripleAge {s : FrozenState} {k : ℕ} {b : FrozenBranch}
    (h : b ∈ frozenBranches s k .st3) : b.age = 0 := by
  cases he : s.prev.hasR <;>
    simp only [frozenBranches,he,reduceCtorEq,Bool.false_eq_true,↓reduceIte,
      List.mem_cons,List.not_mem_nil,or_false] at h
  · subst b; rfl
  · rcases h with rfl|rfl <;> rfl

theorem afterAge {s : FrozenState} {k : ℕ} {c : V10ColState} {b : FrozenBranch}
    (hp : s.prev = .st3) (ha : s.age = 0) (h : b ∈ frozenBranches s k c) : b.age ≤ 1 := by
  by_cases h3 : c = .st3
  · subst c; rw [tripleAge h]; decide
  have he : (frozenEntry s k c).age ≤ 1 := by
    simp only [frozenEntry,h3,↓reduceIte,FrozenState.ageStep,ha]
    split_ifs <;> simp
  simp only [frozenBranches,hp,h3,↓reduceIte] at h
  split_ifs at h <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at h <;>
    (first | subst b | rcases h with rfl|rfl) <;> first | exact he | exact (by decide : (0:ℤ) ≤ 1)

open Classical in
theorem penultIndex {n k : ℕ} (h : Anchored C r n)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hd : intLen C r = k+5) (h3 : v10ColState C r (k+2) = .st3) :
    ∃ lf, BStarFlanks C r lf false ∧
      n = s3Cid lf false (decide (4 ≤ bAnc C r ∧ L1TauAt C r)) false := by
  have ha := tripleAdjacent (m := k+1) h.1.1 hT (by omega) h3
  have hb : k ≤ bAnc C r := by unfold bAnc; split <;> omega
  obtain ⟨ha',lf,rf,hf,he⟩ := h
  have hr : rf = false := by
    rcases hf with ⟨_,_,hr⟩|⟨_,sz,ctx,⟨hh,hj,_,_,ht⟩,_⟩|⟨_,_,ht,_,hr⟩
    · rw [show intLen C r - 3 = k+2 by omega,h3] at hr
      simpa using hr
    · rw [show sz-1 = 0 by omega,SubStripCtx.subRawState] at ht
      cases hx : ctx.subColState 0 <;> rw [hx] at ht <;> contradiction
    have h1 := (v10RawBranch_spec (n := k) ha'.1 (by omega)).1
    rw [h3] at h1
    have h2 := (v10RawBranch_spec (n := k+1) ha'.1 (by omega)).1
    have hp : (v10RawState C r (k+1)).prev = .st3 := h3
    have ha : (v10RawState C r (k+1)).age = 0 := tripleAge h1
    have hl : (v10RawState C r (intLen C r-3)).age ≤ 1 := by
      rw [show intLen C r-3 = k+1+1 by omega]
      exact afterAge hp ha h2
    simpa [FrozenState.rightFree,ht,show ¬ 2 ≤ (v10RawState C r (intLen C r-3)).age by omega] using hr
  subst rf
  refine ⟨lf,hf,?_⟩
  simpa [show ¬ bAnc C r + 2 ≤ intLen C r - 5 by omega] using he

open Classical in
def Penult (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : Prop :=
  let j := intLen C r - 4
  ∃ x : ℕ → BState,
    x 0 = initB (effectiveFirst (v10ColState C r 1)) ∧
    (∀ k ≤ j, (x k).ok) ∧
    (∀ k < j, BLink (x k) (x (k+1)) (corrected C r k) (nextCol C r k)) ∧
    (v10ColState C r (intLen C r-2) = .st3 →
      (x j).ph = 1 ∧ (x j).prev ≤ (v10RawState C r (j-1)).total) ∧
    ∀ lf, BStarFlanks C r lf false →
      (!(x j).s.leftBusy) = lf ∧
      (lf = false → ((x j).l1 == 4) = decide (4 ≤ bAnc C r ∧ L1TauAt C r))

theorem landing {x y : BState} (hx : x.ok) (hy : y.ok) (hg : y.g < s3_OFFL)
    {p : RunColParams} (h : BLink x y p .st3) (hr : x.s.prev.hasR = true) :
    AtTriple y := by
  obtain ⟨he,hgate⟩ := after3_eq x h
  have hu := BState.unique (after3 x) y (after3_ok x hx hgate) hy he.symm hg
  rw [← hu]
  refine ⟨after3_ok x hx hgate,?_,?_,rfl,hr,rfl,rfl,rfl⟩
  · change 1 ≤ min 4 (x.k+1); omega
  · simp only [after3]; split_ifs <;> omega

theorem penultTrack {n k : ℕ} (h : Anchored C r n)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hd : intLen C r = k+5) (h3 : v10ColState C r (k+2) = .st3)
    (hm : (v10RawBranch C r k).budget.exists = true)
    (hinit : (initB (effectiveFirst (v10ColState C r 1))).g < s3_OFFL)
    (ha : Penult C r) : Track C r n := by
  classical
  unfold Penult at ha
  rw [show intLen C r-4 = k+1 by omega] at ha
  obtain ⟨x,hx,ok,steps,hgate,he⟩ := ha
  let g := fun j => (x j).g
  have h0 : g 0 < s3_OFFL := by dsimp only [g]; rw [hx]; exact hinit
  have hb := boundedPrefixes (N := k+1) (p := corrected C r) (T := s3_table 0) (g := g)
    h0 (by
      intro j hj hg
      obtain ⟨hsb,k4,ph,dis,lag,prev,l4,r2⟩ := ok j (by omega)
      exact (s3B_step_mem 0 (phB := (x j).ph) hsb k4 ph dis lag prev l4 r2 hg (steps j hj)).2)
  have hp : (x k).s.prev = (v10EffectiveRawState C r k).prev := by
    cases k with
    | zero => rw [hx]; rfl
    | succ j =>
      rw [(BStamp (x j) (x (j+1)) (ok j (by omega)) (ok _ (by omega))
        (hb.1 _ (by omega)) (steps j (by omega))).2.1,nextCol,ite_eq_left (by omega)]
      cases j <;> rfl
  have hr := (flags h.1.1 (by omega) h3 hm).2.1
  have hm' := steps k (by omega)
  rw [nextCol,ite_eq_left (by omega),h3] at hm'
  have ht := landing (ok k (by omega)) (ok _ le_rfl) (hb.1 _ le_rfl) hm' (by rw [hp]; exact hr)
  have hg : nextCol C r (k+1) = .st3 → BGate (x (k+1)) := by
    intro hv
    rw [nextCol,ite_eq_right (by omega)] at hv
    have hf : v10ColState C r (k+1+2) = .st3 := by
      by_contra hn; exact r30_effectiveLast_ne_st3 hn hv
    obtain ⟨ph,hl⟩ := hgate (by rw [show intLen C r-2 = k+1+2 by omega]; exact hf)
    have hl' := tripleGate h.1.1 hT (m := k+2) (by omega) hf (k := k) (by omega)
    rw [Nat.add_sub_cancel] at hl
    refine ⟨Or.inr ph,?_⟩
    rw [ph,ite_eq_right (by decide)]
    exact decide_eq_true (by omega)
  obtain ⟨z,hz,hok,hk,hact,hidx⟩ := actualSuccessor h.1.1 (by omega) h3 hm ht hg
  obtain ⟨lf,hfl,hn⟩ := penultIndex h hT hd h3
  obtain ⟨hl,htau⟩ := he lf hfl
  let y := fun j => if j ≤ k+1 then x j else z
  have hpre (j) (hj : j ≤ k+1) : y j = x j := ite_eq_left hj
  have hlast : y (k+2) = z := ite_eq_right (by omega)
  unfold Track
  rw [show intLen C r-3 = k+2 by omega]
  refine ⟨y,(hpre _ (by omega)).trans hx,?_,?_,?_,?_,?_⟩
  · intro j hj
    by_cases hle : j ≤ k+1
    · rw [hpre _ hle]; exact ok _ hle
    rw [show j = k+2 by omega,hlast]; exact hok
  · intro j hj
    by_cases hle : j < k+1
    · rw [hpre _ hle,hpre _ (by omega)]; exact steps _ hle
    rw [show j = k+1 by omega,hlast,hpre _ le_rfl]; exact hz
  · rw [hlast]; exact hk
  · rw [hlast]; exact hact
  · rw [hlast,hidx,hl,hn,labelIdx]
    cases lf
    · rw [htau rfl]
    · rfl
