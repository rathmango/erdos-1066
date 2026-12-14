module

public import Erdos1066.Lower19_72_R32Transfer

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

def routeA (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (n : ℕ) : Prop :=
  let N := intLen C r - 3
  ∃ x : ℕ → AState,
    x 0 = initA (effectiveFirst (v10ColState C r 1)) ∧
    (∀ k ≤ N, (x k).ok) ∧
    (∀ k < N, ((x (k+1)).g,cleanParam C r k) ∈
      s3A_step (x k).k (x k).s (x k).ba (x k).fa (x k).l1 (x k).nc (x k).c1 (nextCol C r k)) ∧
    1 ≤ (x N).k ∧ (x N).s.total = 3 ∧ s3CidIdx n = (x N).idx

def routeB (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (n : ℕ) : Prop :=
  let N := intLen C r - 3
  ∃ x : ℕ → BState,
    x 0 = initB (effectiveFirst (v10ColState C r 1)) ∧
    (∀ k ≤ N, (x k).ok) ∧
    (∀ k < N, ((x (k+1)).g,cleanParam C r k) ∈
      s3B_step (x k).k (x k).s (x k).ph (x k).dis (x k).lag (x k).prev (x k).l1 (x k).r1 (nextCol C r k)) ∧
    1 ≤ (x N).k ∧ (x N).active ∧ s3CidIdx n = (x N).idx

variable (X : ContextB C CertData.nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
local notation "cid" => v10DPCanon (rule.nodes[t]'X.ht)


local notation "rr" => cycShift (numIntervals_pos C) r0 t
theorem boundedPrefixes {N limit : ℕ} {p : ℕ → RunColParams} {T : FixPoolTable} {g : ℕ → ℕ}
    (h0 : g 0 < limit)
    (hs : ∀ k < N, g k < limit → g (k+1) < limit ∧ (g k,g (k+1),p k) ∈ T.edges) :
    (∀ j ≤ N, g j < limit) ∧ ∀ k < N, (g k,g (k+1),p k) ∈ T.edges := by
  exact ⟨fun j hj => (prefixEdges (N := j) (T := T) (p := p) h0
    (fun k hk => hs k (by omega))).1, (prefixEdges h0 hs).2⟩
theorem boundA (hs : cid ∈ S) (h : ArmA C rr cid) (ht : routeA C rr cid) :
    cleanBound C rr pid_in pid_out t em_in em_out := by
  obtain ⟨hS,hD,hn,lf,rf,hli,_,_,hl,_,htau,_,hd⟩ := h
  have hd4 : 4 ≤ intLen C rr := by
    rcases hd with ⟨he,_⟩|⟨k,hk,_⟩
    · by_contra hn; exact smallRaw (by omega) he
    · have := hk.1; omega
  obtain ⟨x,hx,ok,steps,hk,htot,hidx⟩ := ht
  let i := s3_edgeIid.get eid
  let N := intLen C rr - 3
  let g := fun k => (x k).g
  obtain ⟨hi,_,_,⟨P,qa,hp,hinit,_⟩,hex,_⟩ := s3_edge_sound X.heid X.hspec (isS hs)
  obtain ⟨hg0,hentry⟩ := hinit _ (r30_effectiveFirst_ne_st3 (hn 0 (by omega)))
    (r30_effectiveFirst_ne_st1L _)
  have h0 : g 0 < s3_NA := by dsimp only [g]; rw [hx]; exact hg0
  have hpref := boundedPrefixes (N := N) (p := cleanParam C rr) (T := s3_table i) h0 (by
    intro k hk hg
    obtain ⟨hsb,k4,b6,f4,l3,n1⟩ := ok k (by omega)
    have hc : nextCol C rr k ≠ .st3 := by
      have h := hn (k+1) (by unfold N at hk; omega)
      unfold nextCol; split
      · exact h
      · exact r30_effectiveLast_ne_st3 h
    exact s3A_step_mem i hsb k4 b6 f4 l3 n1 hg hc (steps k hk))
  refine transferEnd hd4 (fun k => (x k).s) (L := (s3_table i).poolAt (g N)) ?_ ?_ ?_ ?_
  · rw [hx]; rfl
  · intro k hh
    exact AStamp (x k) (x (k+1)) (ok _ (by omega)) (hpref.1 _ (by omega)) (steps k hh)
  · refine runLower (s3_closedOK hi) (g := g) (P := cleanPath C rr pid_in t em_in) ?_ hpref.2
    dsimp only [g,cleanPath]
    rw [hx]
    rw [X.hfirst] at hentry
    simp only [start,input,poolGetStd13,hp]
    exact hentry
  · obtain ⟨hsb,k4,b6,f4,l3,n1⟩ := ok N le_rfl
    exact (hex _ _ _ _ _ _ (x N).c1 hsb k4 hk b6 f4 l3 n1 htot (hpref.1 N le_rfl) hidx)


theorem rescueA (hs : cid ∈ S) (h : ArmA C rr cid) (ht : routeA C rr cid) :
    StepGoal C CertData.nodeGeom r0 rule t pid_in pid_out em_in em_out :=
  cleanA X hs h (boundA X hs h ht)

theorem boundB (hs : cid ∈ S) (h : Anchored C rr cid) (ht : routeB C rr cid) :
    cleanBound C rr pid_in pid_out t em_in em_out := by
  have hx3 := has3 h.1
  obtain ⟨⟨hS,hD,m,lf,rf,_,_,hli,_,_,hl,_,htau,_⟩,hc⟩ := h
  have hd4 := bSize X hc hD hx3
  obtain ⟨x,hx,ok,steps,hk,hact,hidx⟩ := ht
  let i := s3_edgeIid.get eid
  let N := intLen C rr - 3
  let g := fun k => (x k).g
  obtain ⟨hi,_,_,⟨P,qa,hp,_,hinit,_⟩,_,hex,_⟩ := s3_edge_sound X.heid X.hspec (isS hs)
  obtain ⟨_,hg0,hentry⟩ := hinit _ (r30_effectiveFirst_ne_st1L (v10ColState C rr 1))
  have h0 : g 0 < s3_OFFL := by dsimp only [g]; rw [hx]; exact hg0
  have hpref := boundedPrefixes (N := N) (p := cleanParam C rr) (T := s3_table i) h0 (by
    intro k hk hg
    obtain ⟨hsb,k4,ph,dis,lag,prev,l4,r2⟩ := ok k (by omega)
    exact (s3B_step_mem i (phB := (x k).ph) hsb k4 ph dis lag prev l4 r2 hg (steps k hk)).2)
  refine transferEnd hd4 (fun k => (x k).s) (L := (s3_table i).poolAt (g N)) ?_ ?_ ?_ ?_
  · rw [hx]; rfl
  · intro k hh
    exact BStamp (x k) (x (k+1)) (ok k (by omega)) (ok _ (by omega)) (hpref.1 _ (by omega)) (steps k hh)
  · refine runLower (s3_closedOK hi) (g := g) (P := cleanPath C rr pid_in t em_in) ?_ hpref.2
    dsimp only [g,cleanPath]
    rw [hx]
    rw [X.hfirst] at hentry
    simp only [start,input,poolGetStd13,hp]
    exact hentry
  · obtain ⟨hsb,k4,ph,dis,lag,prev,l4,r2⟩ := ok N le_rfl
    have he := hex _ (x N).ph _ _ _ _ _ _ hsb k4 hact dis lag prev l4 r2 (hpref.1 N le_rfl) hidx
    rw [decide_eq_true hk] at he
    exact he


theorem rescueB (hs : cid ∈ S) (h : Anchored C rr cid) (ht : routeB C rr cid) :
    StepGoal C CertData.nodeGeom r0 rule t pid_in pid_out em_in em_out :=
  cleanB X hs h (boundB X hs h ht)
