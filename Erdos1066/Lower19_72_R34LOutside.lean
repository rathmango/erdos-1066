module

public import Erdos1066.Lower19_72_R34LAnchor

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
namespace Clean34
open R33

noncomputable section
def ClearTail (C : OuterBoundary M.X) (r : Fin (numIntervals C)) :=
  ∀ i < intLen C r-3, ¬ RiskAt C r i

theorem labelB (u : Setup C r true) (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    {n} (h : Anchored C r n) (ho : OuterPair C r) : n = 352 := by
  have hd := u.hd
  have limits : ∀ m, m < intLen C r-2 → v10ColState C r (m+1) = .st3 →
      (2 ≤ m → ¬ LFreeAt C r) ∧
      (m+2 ≤ intLen C r-3 → ¬ RFreeAt C r (intLen C r-3)) := by
    intro m hm h3
    constructor
    · intro hm2 hf
      have hu := v10Upper_card_le_three u.hs (by decide : 1 ≤ (1:ℕ)) (by omega)
      have h2 := mt (v10ColState_st2_iff 1).mpr ho.1
      have ha : 2 ≤ (v10Upper C r 1).card := by rw [v10Upper_succ]; exact hf.2.2
      have h3' := (v10ColState_st3_iff u.hs (by decide : 1 ≤ (1:ℕ)) (by omega)).mpr (by omega)
      have hs := tripleAdjacent u.hs hT (by omega) h3
      rw [bFirst (by omega) h3'] at hs
      omega
    · intro hm2 hf
      let j := intLen C r-3
      have hj : j+1 = intLen C r-2 := by unfold j; omega
      have hu := v10Upper_card_le_three u.hs (by omega : 1 ≤ j+1) (by omega)
      have h2 : v10ColState C r (j+1) ≠ .st2 := hj.symm ▸ ho.2
      have he := mt (v10ColState_st2_iff _).mpr h2
      have ha : 2 ≤ (v10Upper C r (j+1)).card := by rw [v10Upper_succ]; exact hf.2.2.2
      have h3' := (v10ColState_st3_iff u.hs (by omega : 1 ≤ j+1) (by omega)).mpr (by omega)
      have hs := tripleAdjacent u.hs hT (by omega) h3'
      have hb : bM1 C r ≤ m := by
        by_contra e
        exact (earliest h).2.2 _ (by omega) h3
      unfold j at hs
      omega
  obtain ⟨_,_,m,lf,rf,hm,h3,hl,hr,_,hlf,hrf,htl,htr⟩ := h.1
  have hm3 : v10ColState C r (m+1) = .st3 := by
    apply (v10ColState_st3_iff u.hs (by omega) (by omega)).mpr
    have hu := v10Upper_card_le_three u.hs (by omega : 1 ≤ m+1) (by omega)
    rw [v10Upper_succ] at hu ⊢
    have := h3.2.2; omega
  obtain ⟨a,b⟩ := limits m hm hm3
  have h1 : ¬ (n = 359 ∨ n = 361) := fun e => a (hlf (hl.mp e)).1 (hlf (hl.mp e)).2
  have h2 : ¬ (n = 357 ∨ n = 361) := fun e => b (hrf (hr.mp e)).1 (hrf (hr.mp e)).2
  have h3 : ¬ (n = 353 ∨ n = 355) := fun e => a (by have := (htl e).1; omega) (htl e).2.1
  have h4 : ¬ (n = 354 ∨ n = 355) := by
    intro e
    have hx := (htr e).2.2
    rw [show intLen C r-5+2 = intLen C r-3 by have := (htr e).1; omega] at hx
    exact b (by have := (htr e).1; omega) hx
  obtain ⟨l,r',_,he⟩ := h.2
  have hmem : n ∈ ([352,353,354,355,357,359,361] : List ℕ) := by rw [he]; exact s3Cid_mem _ _ _ _
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
  omega

theorem outerB (u : Setup C r true) (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    {n} (h : Anchored C r n) (ho : OuterPair C r) (ht : ClearTail C r) : Track C r n := by
  have hd := u.hd
  have hm := (earliest h).1
  obtain ⟨x,hx,hi⟩ := runB u hT h le_rfl ht
  unfold RI at hi
  have hph : x.ph ≠ 0 := by
    rcases (show intLen C r-3 = bM1 C r ∨ bM1 C r < intLen C r-3 by omega) with h' | h'
    · rw [(hi.first h').1]; decide
    · exact hi.active h'
  refine (trackIff u n).mpr ⟨x,hx,hph,?_⟩
  obtain ⟨h1,h2⟩ := hi.ext ho.1
  have hp : (st C r (intLen C r-3)).prev ≠ .st2 := by
    rw [(endRaw u).2.2.2]
    exact mt beq_iff_eq.mpr (by rw [finalTwo,decide_eq_false ho.2]; decide)
  have hr := hi.endR hp
  rw [labelB u hT h ho]
  simp [Right.idx,h1,h2,hp,hr,index,s3CidIdx]

theorem nearB (u : Setup C r true) (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    {n} (h : Anchored C r n) (ho : OuterPair C r) (hs : intLen C r ≤ bM1 C r + 5) :
    Track C r n := outerB u hT h ho (fun _ hi hr => by have := hr.1; omega)
