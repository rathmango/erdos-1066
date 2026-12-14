module

public import Erdos1066.Lower19_72_R32Last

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


def prefixB (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (x : ℕ → BState) : Prop :=
  let j := intLen C r - 4
  x 0 = initB (effectiveFirst (v10ColState C r 1)) ∧
    (∀ k ≤ j, (x k).ok) ∧
    (∀ k < j, ((x (k+1)).g,cleanParam C r k) ∈
      s3B_step (x k).k (x k).s (x k).ph (x k).dis (x k).lag (x k).prev (x k).l1 (x k).r1 (nextCol C r k))

def lastB (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (n : ℕ) : Prop :=
  let j := intLen C r - 4
  ∃ x : ℕ → BState, prefixB C r x ∧ Fits (x j).s (v10EffectiveState C r 3 j) ∧
    BGate (x j) ∧ s3CidIdx n = (after3 (x j)).idx

theorem closeB {n : ℕ} (hS : CleanStrip C r) (hd : 4 ≤ intLen C r)
    (h3 : v10ColState C r (intLen C r - 2) = .st3) (h : lastB C r n) : routeB C r n := by
  let j := intLen C r - 4
  obtain ⟨x,⟨hx,hok,hstep⟩,hfit,hgate,hidx⟩ := h
  let y := fun k => if k ≤ j then x k else after3 (x j)
  have he : y (j+1) = after3 (x j) := ite_eq_right (by omega)
  have hpre (k : ℕ) (hk : k ≤ j) : y k = x k := ite_eq_left hk
  unfold routeB
  rw [show intLen C r-3 = j+1 by unfold j; omega]
  refine ⟨y,(hpre _ (Nat.zero_le _)).trans hx,?_,?_,?_,?_,?_⟩
  · intro k hk
    by_cases hle : k ≤ j
    · rw [hpre _ hle]; exact hok _ hle
    · rw [show k = j+1 by omega,he]
      exact after3_ok (x j) (hok j le_rfl) hgate.2
  · intro k hk
    by_cases hlt : k < j
    · rw [hpre (k+1) hlt,hpre k (by omega)]
      exact hstep k hlt
    rw [show k = j by omega,he,hpre j le_rfl]
    exact actualTripleEdge hS hd h3 (x j) hfit hgate
  · rw [he]; change 1 ≤ min 4 ((x j).k+1); omega
  · rw [he]
    simp only [after3,BState.active]
    split_ifs <;> omega
  · rw [he]; exact hidx

theorem BState.unique (x y : BState) (hx : x.ok) (hy : y.ok)
    (h : x.g = y.g) (hg : y.g < s3_OFFL) : x = y := by
  obtain ⟨sx,kx,px,dx,lx,vx,ax,bx⟩ := hx
  obtain ⟨sy,ky,py,dy,ly,vy,ay,by'⟩ := hy
  have h1 := r31B_decode (phB := x.ph) sx kx px dx lx vx ax bx (show x.g < s3_OFFL by rw [h]; exact hg)
  have h2 := r31B_decode (phB := y.ph) sy ky py dy ly vy ay by' hg
  unfold BState.g at h
  dsimp only at h1 h2
  rw [h] at h1
  obtain ⟨_,k1,s1,p1,d1,l1,v1,a1,b1⟩ := h1
  obtain ⟨_,k2,s2,p2,d2,l2,v2,a2,b2⟩ := h2
  suffices x.k = y.k ∧ x.s = y.s ∧ x.ph = y.ph ∧ x.dis = y.dis ∧ x.lag = y.lag ∧
      x.prev = y.prev ∧ x.l1 = y.l1 ∧ x.r1 = y.r1 by
    cases x; cases y; exact BState.mk.injEq .. |>.mpr this
  exact ⟨k1.symm.trans k2,s1.symm.trans s2,p1.symm.trans p2,d1.symm.trans d2,
    l1.symm.trans l2,v1.symm.trans v2,a1.symm.trans a2,b1.symm.trans b2⟩

theorem priorFields (k : ℕ) :
    (v10EffectiveState C r 3 (k+1)).prevPrev = (v10EffectiveRawState C r k).prev ∧
    (v10EffectiveState C r 3 (k+1)).prev = v10ColState C r (k+2) ∧
    (v10EffectiveState C r 3 (k+1)).merged = (v10RawBranch C r k).budget.exists := by
  have hn (s : FrozenState) : Fits (frozenNormalize 3 s) s := by
    unfold frozenNormalize
    split_ifs <;> dsimp only <;> split_ifs <;> exact ⟨rfl,rfl,rfl⟩
  unfold v10EffectiveState
  rw [(hn _).1,(hn _).2.1,(hn _).2.2]
  cases k with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ k => cases k <;> exact ⟨rfl,rfl,rfl⟩

theorem needLastB {n : ℕ} (hd : 4 ≤ intLen C r)
    (h3 : v10ColState C r (intLen C r - 2) = .st3)
    (hinit : (initB (effectiveFirst (v10ColState C r 1))).g < s3_OFFL)
    (h : routeB C r n) : lastB C r n := by
  let j := intLen C r - 4
  have hj : intLen C r - 3 = j+1 := by unfold j; omega
  obtain ⟨x,hx,ok,steps,_,_,hidx⟩ := h
  let g := fun k => (x k).g
  have h0 : g 0 < s3_OFFL := by dsimp only [g]; rw [hx]; exact hinit
  have hpref := boundedPrefixes (N := intLen C r - 3) (p := cleanParam C r) (T := s3_table 0) h0 (by
    intro k hk hg
    obtain ⟨hsb,k4,ph,dis,lag,prev,l4,r2⟩ := ok k (by omega)
    exact (s3B_step_mem 0 (phB := (x k).ph) hsb k4 ph dis lag prev l4 r2 hg (steps k hk)).2)
  have hs (k : ℕ) (hk : k < intLen C r - 3) :=
    BStamp (x k) (x (k+1)) (ok k (by omega)) (ok _ (by omega)) (hpref.1 _ (by omega)) (steps k hk)
  have hlast := steps j (by omega)
  have hn : nextCol C r j = .st3 := by
    rw [nextCol,ite_eq_right (Nat.lt_irrefl _),show j + 2 = intLen C r - 2 by omega,h3]; rfl
  rw [hn] at hlast
  obtain ⟨he,hgate⟩ := after3_eq (x j) hlast
  have hy := BState.unique (x (j+1)) (after3 (x j)) (ok _ (by omega))
    (after3_ok _ (ok j (by omega)) hgate) he (he ▸ hpref.1 (j+1) (by omega))
  refine ⟨x,⟨hx,fun k hk => ok k (by omega),fun k hk => steps k (by omega)⟩,?_,⟨?_,hgate⟩,?_⟩
  · change Fits (x j).s (v10EffectiveState C r 3 j)
    by_cases hz : j = 0
    · rw [hz,hx,v10EffectiveState,v10EffectiveRawState,v10RawState]
      cases v10ColState C r 1 <;> exact ⟨rfl,rfl,rfl⟩
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hz
    have hk' : k < intLen C r - 4 := by omega
    obtain ⟨ha,hb,_⟩ := hs k (by omega)
    rw [nextCol,ite_eq_left hk'] at hb
    obtain ⟨hc,hd',he'⟩ := priorFields (C := C) (r := r) k
    rw [hk]
    refine ⟨ha.trans ((prevActual (fun k => (x k).s) (by rw [hx]; rfl) hs (le_of_lt hk')).trans hc.symm),
      hb.trans hd'.symm,?_⟩
    have hm := (hs (k+1) (by omega)).2.2.1
    rw [← hm,he']
    unfold cleanParam
    rw [ite_eq_right (by omega)]
    exact (priorFields (C := C) (r := r) k).2.2
  · by_contra hph
    have hp : ((x j).ph == 0 || (x j).ph == 1) = false := by simpa using hph
    unfold s3B_step at hlast
    rw [ite_eq_left (by simp [hp])] at hlast
    cases hlast
  · rw [hj,hy] at hidx
    exact hidx
