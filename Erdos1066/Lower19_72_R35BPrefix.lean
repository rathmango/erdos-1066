module

public import Erdos1066.Lower19_72_R35BEngine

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
namespace B35
open Clean34 R33
open Erdos1066.Lower19_72.CertRuleNat
open Corner.Repair
noncomputable section
theorem prePrev (s : ℕ → FrozenState) {j}
    (hi : (s 0).prev = effectiveFirst (v10ColState C r 1))
    (hp : ∀ k < j, Match (s k) (s (k+1)) (nextCol C r k) (cleanParam C r k))
    {k : ℕ} (hk : k ≤ intLen C r - 4) (hj : k ≤ j) :
    (s k).prev = (v10EffectiveRawState C r k).prev := by
  cases k with
  | zero => exact hi
  | succ k =>
    rw [(hp k (by omega)).2.1,nextCol,ite_eq_left (by omega)]
    cases k <;> rfl

theorem past {i j : ℕ} (hi : i < s3_Ninp) (hs : CleanStrip C r)
    (hinit : s3_OFFB ≤ (initB (effectiveFirst (v10ColState C r 1))).g ∧
      (initB (effectiveFirst (v10ColState C r 1))).g < s3_OFFL)
    (hj : j ≤ intLen C r - 3) {x : ℕ → BState}
    (hx : x 0 = initB (effectiveFirst (v10ColState C r 1)))
    (ok : ∀ k ≤ j, (x k).ok)
    (steps : ∀ k < j, BLink (x k) (x (k+1)) (corrected C r k) (nextCol C r k))
    (he : poolLeBool DP10.leBool ((s3_table i).poolAt (x 0).g)
      (cleanPath C r pid_in t em_in).start = true) (d : ℕ) :
    poolLeBool DP10.leBool (Replay (cleanParam C r) j ((s3_table i).poolAt (x j).g) d)
      ((cleanPath C r pid_in t em_in).run (j+d)) = true := by
  let N := j
  have hjN : N ≤ intLen C r - 3 := hj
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
  apply replayLower (P := cleanPath C r pid_in t em_in)
  refine transfer (s3_closedOK hi) (g := g) he ?_
  intro k hk
  refine ⟨corrected C r k,hb.2 k hk,?_⟩
  change Allow (s3_table i) g (cleanParam C r) k (corrected C r k)
  cases k with
  | zero => exact Or.inl rfl
  | succ k =>
    rw [corrected]
    split
    · rename_i h
      obtain ⟨h3,hm⟩ := h
      obtain ⟨hc,hr,hp,ht,he⟩ := R33.flags hs (by omega) h3 hm
      refine Or.inr ⟨rfl,hp,ht,by omega,hc,?_⟩
      cases hm' : (cleanParam C r (k+1)).tEx with
      | false => exact Or.inl rfl
      | true =>
        have hh := stamps k (by omega)
        have h3' : (x (k+1)).s.prev = .st3 := by rw [hh.2.1,nextCol,ite_eq_left (by omega),h3]
        have hr' : (x (k+1)).s.prevPrev.hasR = true := by
          rw [hh.1,prePrev (fun j => (x j).s) (by rw [hx]; rfl) stamps (by omega) (by omega)]
          exact hr
        have hh' := hb.2 (k+1) hk
        rw [corrected,ite_eq_left ⟨h3,hm⟩] at hh'
        refine Or.inr ⟨k+1,le_rfl,?_⟩
        rw [show k+1+1-(k+1) = 1 by omega]
        exact mergedTransfer hi _ _ (ok _ (by omega))
          ⟨(edge k (by omega) (hb.1 _ (by omega))).1,hb.1 _ (by omega)⟩
          (hb.1 _ (by omega)) h3' hr' _ hm' he hh'
    · exact Or.inl rfl
