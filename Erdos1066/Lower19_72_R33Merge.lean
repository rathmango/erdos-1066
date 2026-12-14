module

public import Erdos1066.Lower19_72_R33Check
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
theorem mergedTransfer {i : ℕ} (hi : i < s3_Ninp) (x y : BState)
    (hx : x.ok) (hg : s3_OFFB ≤ x.g ∧ x.g < s3_OFFL)
    (hy : y.g < s3_OFFL)
    (h3 : x.s.prev = .st3) (hr : x.s.prevPrev.hasR = true)
    (p : RunColParams) (ht : p.tEx = true)
    (hrp : real (reset p true true) = p)
    (hed : (x.g,y.g,reset p true true) ∈ (s3_table i).edges) :
    poolLeBool DP10.leBool ((s3_table i).poolAt y.g)
      (((s3_table i).poolAt x.g).map (advance p)) = true := by
  obtain ⟨hs,k,ph,dis,lag,prev,l1,r1⟩ := hx
  have hf : s3_gFS.get x.g = x.s := (r33_B (phB := x.ph) hs k ph dis lag prev l1 r1 hg.2).2.2.1
  obtain ⟨a,ha,he⟩ := adjOf hed
  have hh := cleanCheckAll hg.1 hg.2
  simp only [cleanCheck,touched,hf,h3,hr,beq_self_eq_true,Bool.and_self,↓reduceIte] at hh
  have hw := List.all_eq_true.mp hh _ ha
  have ha' : (s3_rcps.get a).tEx = true := by rw [← he]; exact ht
  simp only [ha',Bool.not_true,Bool.false_or] at hw
  have h := List.all_eq_true.mp hw i (List.mem_range.mpr hi)
  change tr x.g y.g a i = true at h
  rw [tr,← he,hrp] at h
  rw [s3_table,CertRuleFastV2.mkFixTableV2_poolAt (lt_trans hy (by decide : s3_OFFL < s3_NG)),
    CertRuleFastV2.mkFixTableV2_poolAt (lt_trans hg.2 (by decide : s3_OFFL < s3_NG))]
  exact h

def corrected (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : ℕ → RunColParams
  | 0 => cleanParam C r 0
  | k+1 =>
    if v10ColState C r (k+2) = .st3 ∧ (v10RawBranch C r k).budget.exists = true then
      reset (cleanParam C r (k+1)) true true else cleanParam C r (k+1)

theorem flags {k : ℕ} (hs : CleanStrip C r) (hk : k < intLen C r - 4)
    (h3 : v10ColState C r (k+2) = .st3)
    (hm : (v10RawBranch C r k).budget.exists = true) :
    let p := cleanParam C r (k+1)
    Closed3 (cleanParam C r k) ∧ (v10EffectiveRawState C r k).prev.hasR = true ∧
    p.stKm1Is3 = true ∧ p.tKm2Ex = true ∧ real (reset p true true) = p := by
  obtain ⟨hr,hb,_,hu,hclose⟩ := rawTriple hs (by omega) h3 hm
  have hd := effectiveSlots (C := C) (r := r) k
  rw [v10EffectiveState,frozenNormalize_prev,hr] at hd
  have hp : (v10EffectiveRawState C r (k+1)).prev = .st3 := by
    have hh := (priorFields (C := C) (r := r) k).2.1
    rw [v10EffectiveState,frozenNormalize_prev,h3] at hh
    exact hh
  have hn : (v10EffectiveRawState C r (k+1)).merged = true := by cases k <;> exact hm
  obtain ⟨_,hp',hn'⟩ := priorFields (C := C) (r := r) k
  rw [h3] at hp'
  rw [hm] at hn'
  refine ⟨?_,hd,?_,internalNext hm,?_⟩
  · simp only [cleanParam,ite_eq_left hk,h3,Closed3,FrozenBranch.params,hm,hclose,hu]
    simp [V10ColState.sOp,V10ColState.rOp]
  · unfold cleanParam
    split <;> simp only [FrozenBranch.params,hp,hp'] <;> rfl
  · unfold cleanParam
    split <;> simp only [FrozenBranch.params,hp,hp',hn,hn',V10ColState.sOp,V10ColState.rOp,
      Bool.not_true,Bool.and_false] <;> rfl

def Track (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (n : ℕ) : Prop :=
  let N := intLen C r - 3
  ∃ x : ℕ → BState, x 0 = initB (effectiveFirst (v10ColState C r 1)) ∧
    (∀ k ≤ N, (x k).ok) ∧
    (∀ k < N, BLink (x k) (x (k+1)) (corrected C r k) (nextCol C r k)) ∧
    1 ≤ (x N).k ∧ (x N).active ∧ s3CidIdx n = (x N).idx

theorem matchCorrected {k : ℕ} {s y : FrozenState}
    (h : Stamp s y (nextCol C r k) (corrected C r k)) :
    Match s y (nextCol C r k) (cleanParam C r k) := by
  cases k with
  | zero => exact ⟨h.1,h.2.1,h.2.2.2⟩
  | succ k =>
    rw [corrected] at h
    split at h <;> exact ⟨h.1,h.2.1,h.2.2.2⟩

theorem trackSound {n i : ℕ} (hi : i < s3_Ninp) (hs : CleanStrip C r)
    (hinit : s3_OFFB ≤ (initB (effectiveFirst (v10ColState C r 1))).g ∧
      (initB (effectiveFirst (v10ColState C r 1))).g < s3_OFFL)
    (h : Track C r n) : Paired C r n i := by
  obtain ⟨x,hx,ok,steps,hex⟩ := h
  let N := intLen C r - 3
  let g := fun k => (x k).g
  have h0 : s3_OFFB ≤ g 0 ∧ g 0 < s3_OFFL := by dsimp only [g]; rw [hx]; exact hinit
  have edge (k : ℕ) (hk : k < N) (hg : g k < s3_OFFL) :
      s3_OFFB ≤ g (k+1) ∧ g (k+1) < s3_OFFL ∧
        (g k,g (k+1),corrected C r k) ∈ (s3_table i).edges := by
    obtain ⟨hsb,k4,ph,dis,lag,prev,l4,r2⟩ := ok k (by omega)
    exact s3B_step_mem i (phB := (x k).ph) hsb k4 ph dis lag prev l4 r2 hg (steps k hk)
  have hb := boundedPrefixes (N := N) (p := corrected C r) (T := s3_table i) (g := g)
    h0.2 (fun k hk hg => (edge k hk hg).2)
  have stamps (k) (hk : k < N) := matchCorrected (BStamp (x k) (x (k+1))
    (ok k (by omega)) (ok _ (by omega)) (hb.1 _ (by omega)) (steps k hk))
  refine ⟨x,corrected C r,hx,ok,steps,?_,hex⟩
  intro k hk
  cases k with
  | zero => exact Or.inl rfl
  | succ k =>
    rw [corrected]
    split
    · rename_i h
      obtain ⟨h3,hm⟩ := h
      obtain ⟨hc,hr,hp,ht,he⟩ := flags hs (by omega) h3 hm
      refine Or.inr ⟨rfl,hp,ht,by omega,hc,?_⟩
      cases hm' : (cleanParam C r (k+1)).tEx with
      | false => exact Or.inl rfl
      | true =>
        have hh := stamps k (by omega)
        have h3' : (x (k+1)).s.prev = .st3 := by rw [hh.2.1,nextCol,ite_eq_left (by omega),h3]
        have hr' : (x (k+1)).s.prevPrev.hasR = true := by
          rw [hh.1,prevPaired (fun j => (x j).s) (by rw [hx]; rfl) stamps (by omega)]
          exact hr
        have hh' := hb.2 (k+1) hk
        rw [corrected,ite_eq_left ⟨h3,hm⟩] at hh'
        refine Or.inr ⟨k+1,le_rfl,?_⟩
        rw [show k+1+1-(k+1) = 1 by omega]
        exact mergedTransfer hi _ _ (ok _ (by omega))
          ⟨(edge k (by omega) (hb.1 _ (by omega))).1,hb.1 _ (by omega)⟩
          (hb.1 _ (by omega)) h3' hr' _ hm' he hh'
    · exact Or.inl rfl

variable (X : ContextB C CertData.nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
local notation "cid" => v10DPCanon (rule.nodes[t]'X.ht)
local notation "rr" => cycShift (numIntervals_pos C) r0 t

theorem passTrack (hs : cid ∈ S) (h : Anchored C rr cid) (ht : Track C rr cid) :
    StepGoal C CertData.nodeGeom r0 rule t pid_in pid_out em_in em_out := by
  obtain ⟨hi,_,_,⟨_,_,_,_,hb,_⟩,_⟩ := s3_edge_sound X.heid X.hspec (isS hs)
  obtain ⟨h1,h2,_⟩ := hb _ (r30_effectiveFirst_ne_st1L (v10ColState C rr 1))
  exact rescue X hs h (trackSound hi h.1.1 ⟨h1,h2⟩ ht)
