module

public import Erdos1066.Lower19_72_R31Families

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
attribute [local irreducible] s3_table s3A_gidOf s3B_gidOf s3L_gidOf s3R_gidOf s3_open6
  poolLeBool poolExtractRunToFrontier poolExtractRunToOpen6
set_option maxHeartbeats 650000
namespace Steps
noncomputable section
variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
  {I em : Fin (numIntervals C) → ℕ}
  {r0 r : Fin (numIntervals C)} {rule : RuleSpec}
  {t eid pid_in pid_out em_in em_out : ℕ} {is_first : Bool}
variable (X : ContextB C CertData.nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
local notation "cid" => v10DPCanon (rule.nodes[t]'X.ht)

/-- Fields required at extraction. Bookkeeping counters may differ from the raw state. -/
def Matches (s f : FrozenState) : Prop :=
  s.prevPrev.hasR = f.prevPrev.hasR ∧ s.prev.hasR = f.prev.hasR ∧
  s.prev.hasL = f.prev.hasL ∧ s.merged = f.merged ∧ s.prev.is3 = f.prev.is3

def index (l r a b : Bool) : ℕ :=
  if l && r then 6 else if l then 5 else if r then 4 else if a && b then 3
  else if b then 2 else if a then 1 else 0

theorem labelIdx (l r a b : Bool) : s3CidIdx (s3Cid l r a b) = index l r a b := by
  cases l <;> cases r <;> cases a <;> cases b <;> decide

structure AState where
  k : ℕ
  s : FrozenState
  ba : ℕ
  fa : ℕ
  l1 : ℕ
  nc : ℕ
  c1 : Bool

structure BState where
  k : ℕ
  s : FrozenState
  ph : ℕ
  dis : ℕ
  lag : ℕ
  prev : ℕ
  l1 : ℕ
  r1 : ℕ

def initial (c : V10ColState) : FrozenState :=
  ⟨.st0,c,false,false,0,0,false,c != .st2,⟨0,by decide⟩,0,⟨0,by decide⟩⟩

def initA (c : V10ColState) : AState :=
  ⟨0,initial c,0,0,if c == .st2 then 1 else 0,1,c == .st2⟩
def initB (c : V10ColState) : BState :=
  ⟨0,initial c,if c == .st3 then 1 else 0,0,0,0,if c == .st2 then 1 else 0,0⟩

def AState.g (x : AState) := s3A_gidOf x.k x.s x.ba x.fa x.l1 x.nc x.c1
def BState.g (x : BState) := s3B_gidOf x.k x.s x.ph x.dis x.lag x.prev x.l1 x.r1
def AState.ok (x : AState) := s3_fsBound x.s = true ∧ x.k ≤ 4 ∧ x.ba ≤ 6 ∧
  x.fa ≤ 4 ∧ x.l1 ≤ 3 ∧ x.nc ≤ 1
def BState.active (x : BState) :=
  x.ph = 1 ∨ x.ph = 10 ∨ x.ph = 2 ∨ x.ph = 3 ∨ x.ph = 4 ∨ x.ph = 5
def BState.ok (x : BState) := s3_fsBound x.s = true ∧ x.k ≤ 4 ∧ (x.ph = 0 ∨ x.active) ∧
  x.dis ≤ 1 ∧ x.lag ≤ 2 ∧ x.prev ≤ 2 ∧ x.l1 ≤ 4 ∧ x.r1 ≤ 2

def AState.idx (x : AState) :=
  index (!x.s.leftBusy) (x.s.prev == .st2 && decide (2 ≤ x.s.age))
    (x.nc == 1 && x.l1 == 3)
    (x.nc == 1 && x.s.prev == .st2 && decide (x.s.age = 1) && x.s.prevPrev == .st2 && x.s.merged)
def BState.idx (x : BState) :=
  index (!x.s.leftBusy) (x.s.prev == .st2 && (decide (2 ≤ x.s.age) ||
    (x.ph == 3 && x.s.prevPrev != .st3 && decide (1 ≤ x.s.age))))
    (x.l1 == 4) (x.r1 == 2)

def nextCol (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (k : ℕ) :=
  if k < intLen C r - 4 then v10ColState C r (k+2) else effectiveLast (v10ColState C r (k+2))

def traceA (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (n : ℕ) : Prop :=
  let N := intLen C r - 3
  ∃ x : ℕ → AState,
    x 0 = initA (effectiveFirst (v10ColState C r 1)) ∧
    (∀ k ≤ N, (x k).ok) ∧
    (∀ k < N, ((x (k+1)).g,cleanParam C r k) ∈
      s3A_step (x k).k (x k).s (x k).ba (x k).fa (x k).l1 (x k).nc (x k).c1 (nextCol C r k)) ∧
    1 ≤ (x N).k ∧ (x N).s.total = 3 ∧ Matches (x N).s (terminal C r) ∧ s3CidIdx n = (x N).idx

def traceB (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (n : ℕ) : Prop :=
  let N := intLen C r - 3
  ∃ x : ℕ → BState,
    x 0 = initB (effectiveFirst (v10ColState C r 1)) ∧
    (∀ k ≤ N, (x k).ok) ∧
    (∀ k < N, ((x (k+1)).g,cleanParam C r k) ∈
      s3B_step (x k).k (x k).s (x k).ph (x k).dis (x k).lag (x k).prev (x k).l1 (x k).r1 (nextCol C r k)) ∧
    1 ≤ (x N).k ∧ (x N).active ∧ Matches (x N).s (terminal C r) ∧ s3CidIdx n = (x N).idx

theorem prefixEdges {N limit : ℕ} {p : ℕ → RunColParams} {T : FixPoolTable} {g : ℕ → ℕ}
    (h0 : g 0 < limit)
    (hs : ∀ k < N, g k < limit → g (k+1) < limit ∧ (g k,g (k+1),p k) ∈ T.edges) :
    g N < limit ∧ ∀ k < N, (g k,g (k+1),p k) ∈ T.edges := by
  have h : ∀ j ≤ N, g j < limit := by
    intro j
    induction j with
    | zero => exact fun _ => h0
    | succ j ih => exact fun hj => (hs j hj (ih (by omega))).1
  exact ⟨h N le_rfl, fun k hk => (hs k hk (h k (by omega))).2⟩

def extract (s : FrozenState) (P : List DP10) (pout eo : ℕ) : Prop :=
  poolLeBool DP13.leBool (poolGetStd13 pout)
    (poolExtractRunToFrontier true s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged s.prev.is3
      (eo == 1) 0 P) = true

theorem matchExit {s f : FrozenState} {P : List DP10} (h : Matches s f)
    (he : extract s P pid_out em_out) : extract f P pid_out em_out := by
  obtain ⟨a,b,c,d,e⟩ := h
  unfold extract at *
  rwa [a,b,c,d,e] at he

theorem viaControl (hr : r = cycShift (numIntervals_pos C) r0 t)
    (hs : cid ∈ S) (hS : CleanStrip C r) (hD : 4 ≤ intLen C r)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hlf : em_in = 1 → LFreeAt C r ∧ v10ColState C r 1 = .st2)
    (T : FixPoolTable) (hT' : T.closedOK = true) (g : ℕ → ℕ)
    (h0 : poolLeBool DP10.leBool (T.poolAt (g 0))
      (start pid_in t em_in (effectiveFirst (v10ColState C r 1))) = true)
    (hp : ∀ k < intLen C r - 3, (g k,g (k+1),cleanParam C r k) ∈ T.edges)
    (he : extract (terminal C r) (T.poolAt (g (intLen C r-3))) pid_out em_out) :
    StepGoal C CertData.nodeGeom r0 rule t pid_in pid_out em_in em_out := by
  obtain ⟨hi,ho,hout⟩ := ends X hs
  refine step_clean_ctrlB X hr hS (by omega) hT (nz hs) hlf (cap := 3) T hT' g
    ?_ ?_ ho ?_ (fun _ h => (noM1 hi h).elim) ?_
  · intro k hk
    have h := hp k (by omega)
    rw [cleanParam,ite_eq_left hk] at h
    exact h
  · intro _
    have h := hp (intLen C r-4) (by omega)
    rw [cleanParam,ite_eq_right (Nat.lt_irrefl _)] at h
    exact h
  · intro P h
    rw [startEq hi h]
    exact ⟨fun h => by omega,fun _ => h0⟩
  · intro _
    dsimp only
    rw [show intLen C r-4+1 = intLen C r-3 by omega]
    unfold extract at he
    exact ⟨fun h => by rw [h] at he; exact he,fun h => by rw [h] at he; exact he,fun h => by omega⟩

local notation "rr" => cycShift (numIntervals_pos C) r0 t
theorem frozenA (hs : cid ∈ S) (h : ArmA C rr cid) (ht : traceA C rr cid) :
    StepGoal C CertData.nodeGeom r0 rule t pid_in pid_out em_in em_out := by
  obtain ⟨hS,hD,hn,lf,rf,hli,_,_,hl,_,htau,_,hd⟩ := h
  have hd4 : 4 ≤ intLen C rr := by
    rcases hd with ⟨he,_⟩|⟨k,hk,_⟩
    · by_contra hn; exact smallRaw (by omega) he
    · have := hk.1; omega
  have hf : em_in = 1 → LFreeAt C rr ∧ v10ColState C rr 1 = .st2 := by
    intro h1
    have hL : LFreeAt C rr := (in1 X hs h1).elim (fun h => hl (hli.mp h)) (fun h => (htau h).1)
    refine ⟨hL,c01_col_st2_of_card ?_ (hn 0 (by omega))⟩
    rw [v10Upper_succ]; exact hL.2.2
  obtain ⟨x,hx,ok,steps,hk,htot,hmatch,hidx⟩ := ht
  let i := s3_edgeIid.get eid
  let N := intLen C rr - 3
  let g := fun k => (x k).g
  obtain ⟨hi,_,_,⟨P,qa,hp,hinit,_⟩,hex,_⟩ := s3_edge_sound X.heid X.hspec (isS hs)
  obtain ⟨hg0,hentry⟩ := hinit _ (r30_effectiveFirst_ne_st3 (hn 0 (by omega)))
    (r30_effectiveFirst_ne_st1L _)
  have h0 : g 0 < s3_NA := by dsimp only [g]; rw [hx]; exact hg0
  have hpref := prefixEdges (N := N) (p := cleanParam C rr) (T := s3_table i) h0 (by
    intro k hk hg
    obtain ⟨hsb,k4,b6,f4,l3,n1⟩ := ok k (by omega)
    have hc : nextCol C rr k ≠ .st3 := by
      have h := hn (k+1) (by unfold N at hk; omega)
      unfold nextCol; split
      · exact h
      · exact r30_effectiveLast_ne_st3 h
    exact s3A_step_mem i hsb k4 b6 f4 l3 n1 hg hc (steps k hk))
  refine viaControl X rfl hs hS hd4 (selected X hs).1.1 hf (s3_table i) (s3_closedOK hi) g ?_ hpref.2 ?_
  · dsimp only [g]
    rw [hx]
    rw [X.hfirst] at hentry
    simp only [start,input,poolGetStd13,hp]
    exact hentry
  · obtain ⟨hsb,k4,b6,f4,l3,n1⟩ := ok N le_rfl
    exact matchExit hmatch (hex _ _ _ _ _ _ (x N).c1 hsb k4 hk b6 f4 l3 n1 htot hpref.1 hidx)

theorem frozenB (hs : cid ∈ S) (h : Anchored C rr cid) (ht : traceB C rr cid) :
    StepGoal C CertData.nodeGeom r0 rule t pid_in pid_out em_in em_out := by
  have hx3 := has3 h.1
  obtain ⟨⟨hS,hD,m,lf,rf,_,_,hli,_,_,hl,_,htau,_⟩,hc⟩ := h
  have hd4 := bSize X hc hD hx3
  have hf : em_in = 1 → LFreeAt C rr ∧ v10ColState C rr 1 = .st2 := by
    intro h1
    have hL : LFreeAt C rr :=
      (in1 X hs h1).elim (fun h => (hl (hli.mp h)).2) (fun h => (htau h).2.1)
    refine ⟨hL,c01_col_st2_of_card ?_ (bNoFirst X hs hD hc h1)⟩
    rw [v10Upper_succ]; exact hL.2.2
  obtain ⟨x,hx,ok,steps,hk,hact,hmatch,hidx⟩ := ht
  let i := s3_edgeIid.get eid
  let N := intLen C rr - 3
  let g := fun k => (x k).g
  obtain ⟨hi,_,_,⟨P,qa,hp,_,hinit,_⟩,_,hex,_⟩ := s3_edge_sound X.heid X.hspec (isS hs)
  obtain ⟨_,hg0,hentry⟩ := hinit _ (r30_effectiveFirst_ne_st1L (v10ColState C rr 1))
  have h0 : g 0 < s3_OFFL := by dsimp only [g]; rw [hx]; exact hg0
  have hpref := prefixEdges (N := N) (p := cleanParam C rr) (T := s3_table i) h0 (by
    intro k hk hg
    obtain ⟨hsb,k4,ph,dis,lag,prev,l4,r2⟩ := ok k (by omega)
    exact (s3B_step_mem i (phB := (x k).ph) hsb k4 ph dis lag prev l4 r2 hg (steps k hk)).2)
  refine viaControl X rfl hs hS hd4 (selected X hs).1.1 hf (s3_table i) (s3_closedOK hi) g ?_ hpref.2 ?_
  · dsimp only [g]
    rw [hx]
    rw [X.hfirst] at hentry
    simp only [start,input,poolGetStd13,hp]
    exact hentry
  · obtain ⟨hsb,k4,ph,dis,lag,prev,l4,r2⟩ := ok N le_rfl
    have he := hex _ (x N).ph _ _ _ _ _ _ hsb k4 hact dis lag prev l4 r2 hpref.1 hidx
    rw [decide_eq_true hk] at he
    exact matchExit hmatch he
