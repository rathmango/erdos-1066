module

public import Erdos1066.Lower19_72_R33Paired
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
def Paired (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (n i : ℕ) : Prop :=
  let N := intLen C r - 3
  ∃ (x : ℕ → BState) (q : ℕ → RunColParams),
    x 0 = initB (effectiveFirst (v10ColState C r 1)) ∧
    (∀ k ≤ N, (x k).ok) ∧
    (∀ k < N, BLink (x k) (x (k+1)) (q k) (nextCol C r k)) ∧
    (∀ k < N, Allow (s3_table i) (fun j => (x j).g) (cleanParam C r) k (q k)) ∧
    1 ≤ (x N).k ∧ (x N).active ∧ s3CidIdx n = (x N).idx

theorem oldRoute {n i : ℕ} (h : routeB C r n) : Paired C r n i := by
  obtain ⟨x,hx,hok,hs,h⟩ := h
  exact ⟨x,cleanParam C r,hx,hok,hs,fun _ _ => Or.inl rfl,h⟩

def Match (s y : FrozenState) (c : V10ColState) (p : RunColParams) : Prop :=
  y.prevPrev = s.prev ∧ y.prev = c ∧ (y.merged = p.tEx ∨ Closed3 p)

theorem matchAllow {T : FixPoolTable} {g : ℕ → ℕ} {p : ℕ → RunColParams} {k : ℕ}
    {q : RunColParams} {s y : FrozenState} {c : V10ColState}
    (h : Stamp s y c q) (ha : Allow T g p k q) : Match s y c (p k) := by
  rcases ha with rfl|⟨rfl,_⟩ <;> exact ⟨h.1,h.2.1,h.2.2.2⟩
theorem prevPaired (s : ℕ → FrozenState)
    (hi : (s 0).prev = effectiveFirst (v10ColState C r 1))
    (hp : ∀ k < intLen C r - 3, Match (s k) (s (k+1)) (nextCol C r k) (cleanParam C r k))
    {k : ℕ} (hk : k ≤ intLen C r - 4) :
    (s k).prev = (v10EffectiveRawState C r k).prev := by
  cases k with
  | zero => exact hi
  | succ k =>
    rw [(hp k (by omega)).2.1,nextCol,ite_eq_left (by omega)]
    cases k <;> rfl

theorem pairedEnd (hd : 4 ≤ intLen C r) (s : ℕ → FrozenState)
    (hi : (s 0).prev = effectiveFirst (v10ColState C r 1))
    (hp : ∀ k < intLen C r - 3, Match (s k) (s (k+1)) (nextCol C r k) (cleanParam C r k))
    {L : List DP10}
    (hl : poolLeBool DP10.leBool L
      ((cleanPath C r pid_in t em_in).run (intLen C r - 3)) = true)
    (he : extract (s (intLen C r - 3)) L pid_out em_out) :
    cleanBound C r pid_in pid_out t em_in em_out := by
  let j := intLen C r - 4
  have hj : intLen C r - 3 = j+1 := by unfold j; omega
  obtain ⟨h1,h2,hm⟩ := hp j (by omega)
  obtain ⟨h3,h4,h5⟩ := terminalFields (C := C) (r := r)
  have hpp : (s (j+1)).prevPrev = (terminal C r).prevPrev :=
    h1.trans ((prevPaired s hi hp (le_refl j)).trans h3.symm)
  have hc : (s (j+1)).prev = (terminal C r).prev := h2.trans h4.symm
  rw [hj] at he hl
  unfold extract at he
  rw [hpp,hc] at he
  unfold cleanBound
  dsimp only
  rw [hj,h5]
  exact alternativeExit (cleanPath C r pid_in t em_in) j (last := terminal C r)
    (m := (s (j+1)).merged) (pid_out := pid_out) (em_out := em_out) hl he hm

variable (X : ContextB C CertData.nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
local notation "cid" => v10DPCanon (rule.nodes[t]'X.ht)


local notation "rr" => cycShift (numIntervals_pos C) r0 t
theorem pairBound (hs : cid ∈ S) (h : Anchored C rr cid) (ht : Paired C rr cid (s3_edgeIid.get eid)) :
    cleanBound C rr pid_in pid_out t em_in em_out := by
  have hx3 := has3 h.1
  obtain ⟨⟨hS,hD,m,lf,rf,_,_,hli,_,_,hl,_,htau,_⟩,hc⟩ := h
  have hd4 := bSize X hc hD hx3
  obtain ⟨x,q,hx,ok,steps,hallow,hk,hact,hidx⟩ := ht
  let i := s3_edgeIid.get eid
  let N := intLen C rr - 3
  let g := fun k => (x k).g
  obtain ⟨hi,_,_,⟨P,qa,hp,_,hinit,_⟩,_,hex,_⟩ := s3_edge_sound X.heid X.hspec (isS hs)
  obtain ⟨_,hg0,hentry⟩ := hinit _ (r30_effectiveFirst_ne_st1L (v10ColState C rr 1))
  have h0 : g 0 < s3_OFFL := by dsimp only [g]; rw [hx]; exact hg0
  have hpref := boundedPrefixes (N := N) (p := q) (T := s3_table i) h0 (by
    intro k hk hg
    obtain ⟨hsb,k4,ph,dis,lag,prev,l4,r2⟩ := ok k (by omega)
    exact (s3B_step_mem i (phB := (x k).ph) hsb k4 ph dis lag prev l4 r2 hg (steps k hk)).2)
  refine pairedEnd hd4 (fun k => (x k).s) (L := (s3_table i).poolAt (g N)) ?_ ?_ ?_ ?_
  · rw [hx]; rfl
  · intro k hh
    exact matchAllow (BStamp (x k) (x (k+1)) (ok k (by omega)) (ok _ (by omega)) (hpref.1 _ (by omega)) (steps k hh)) (hallow k hh)
  · refine transfer (s3_closedOK hi) (g := g) (P := cleanPath C rr pid_in t em_in) ?_
      (fun k hk => ⟨q k,hpref.2 k hk,hallow k hk⟩)
    dsimp only [g,cleanPath]
    rw [hx]
    rw [X.hfirst] at hentry
    simp only [start,input,poolGetStd13,hp]
    exact hentry
  · obtain ⟨hsb,k4,ph,dis,lag,prev,l4,r2⟩ := ok N le_rfl
    have he := hex _ (x N).ph _ _ _ _ _ _ hsb k4 hact dis lag prev l4 r2 (hpref.1 N le_rfl) hidx
    rw [decide_eq_true hk] at he
    exact he


theorem rescue (hs : cid ∈ S) (h : Anchored C rr cid) (ht : Paired C rr cid (s3_edgeIid.get eid)) :
    StepGoal C CertData.nodeGeom r0 rule t pid_in pid_out em_in em_out :=
  cleanB X hs h (pairBound X hs h ht)
