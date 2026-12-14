module

public import Erdos1066.Lower19_72_R34LSound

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

attribute [local irreducible] s3B_gidOf s3A_gidOf s3_gFS s3_gMeta s3_gKc table
noncomputable section
theorem traceScan {B : Bool} (u : Setup C r B) (z : ℕ → ℕ)
    (h0 : z 0 = initG B (beginCol C r))
    (hs : ∀ k < intLen C r - 3, Good k (z k) (st C r k) → Band B (z k) →
      (z (k+1),corrected C r k) ∈ links (z k) (nextCol C r k))
    {k : ℕ} (hk : k ≤ intLen C r - 3) :
    Good k (z k) (st C r k) ∧ Band B (z k) ∧ scan C r B k = some (mark (z k)) := by
  induction k with
  | zero =>
    rw [h0,scan,u.base.2.1]
    exact ⟨u.base.1,u.base.2.2,rfl⟩
  | succ k ih =>
    obtain ⟨hg,hb,he⟩ := ih (by omega)
    obtain ⟨hm,ht⟩ := u.one hk hg hb he
    have hj := (hopIff hg.1).mpr (hs k hk hg hb)
    rw [hm,hj]
    exact ⟨(ht _ hj).1,(ht _ hj).2,rfl⟩

theorem routeIff (u : Setup C r false) (n : ℕ) :
    routeA C r n ↔ accept C r false n := by
  let N := intLen C r - 3
  have hn := u.ha rfl
  change routeA C r n ↔ ∃ x : Left, scan C r false N = some (.inl x) ∧
    x.total = 3 ∧ s3CidIdx n = x.idx (st C r N)
  constructor
  · rintro ⟨x,h0,ok,step,_,ht,hi⟩
    have hx := traceScan u (fun i => (x i).g) (by rw [h0]; rfl) (by
      intro i h _ hb
      have ha : (x i).g < s3_NA := hb
      rw [links,ite_eq_left ha,readA (ok _ (by omega)) ha,noReset hn h]
      exact step _ h) (k := N) le_rfl
    have ha : (x N).g < s3_NA := hx.2.1
    have hd := readA (ok N le_rfl) ha
    have he := agreement hx.1
    have hh := hx.2.2
    rw [ite_eq_left ha,hd] at he
    rw [mark,ite_eq_left ha,hd] at hh
    exact ⟨_,hh,ht,hi.trans he⟩
  · rintro ⟨l,hl,ht,hi⟩
    obtain ⟨z,hz,he⟩ := (walkIff u le_rfl _).mp hl
    have ha (i) (h : i ≤ N) : z i < s3_NA := (hz.2.1 i h).2
    have he' := agreement (hz.2.1 N le_rfl).1
    rw [ite_eq_left (ha N le_rfl)] at he'
    rw [mark,ite_eq_left (ha N le_rfl),Sum.inl.injEq] at he
    subst l
    refine ⟨fun i => da (z i),?_,fun i h => (va (ha i h)).2,?_,?_,ht,hi.trans he'.symm⟩
    · change da (z 0) = initA (beginCol C r)
      rw [hz.1]; exact readA (initAOK _) u.base.2.2
    · intro i h
      have hh := hz.2.2 i h
      rw [links,ite_eq_left (ha i (by omega)),noReset hn h,← (va (ha (i+1) h)).1] at hh
      exact hh
    · have hd := u.hd
      change 1 ≤ s3_gKc.get (z N)
      rw [(hz.2.1 N le_rfl).1.2.1]
      unfold N; omega

theorem trackIff (u : Setup C r true) (n : ℕ) :
    Track C r n ↔ accept C r true n := by
  let N := intLen C r - 3
  change Track C r n ↔ ∃ x : Right, scan C r true N = some (.inr x) ∧
    x.ph ≠ 0 ∧ s3CidIdx n = x.idx (st C r N)
  constructor
  · rintro ⟨x,h0,ok,step,_,ht,hi⟩
    have hx := traceScan u (fun i => (x i).g) (by rw [h0]; rfl) (by
      intro i h hg hb
      have ha : s3_OFFB ≤ (x i).g := hb
      rw [links,ite_eq_right (not_lt.mpr ha),readB (ok _ (by omega)) hg.1]
      exact step _ h) (k := N) le_rfl
    have ha : s3_OFFB ≤ (x N).g := hx.2.1
    have hd := readB (ok N le_rfl) hx.1.1
    have he := agreement hx.1
    have hh := hx.2.2
    rw [ite_eq_right (not_lt.mpr ha),hd] at he
    rw [mark,ite_eq_right (not_lt.mpr ha),hd] at hh
    refine ⟨_,hh,?_,hi.trans he⟩
    change (x N).ph ≠ 0
    change (x N).active at ht
    unfold BState.active at ht; omega
  · rintro ⟨l,hl,ht,hi⟩
    obtain ⟨z,hz,he⟩ := (walkIff u le_rfl _).mp hl
    have ha (i) (h : i ≤ N) : s3_OFFB ≤ z i := (hz.2.1 i h).2
    have hv (i) (h : i ≤ N) := vb (ha _ h) (hz.2.1 i h).1.1
    have he' := agreement (hz.2.1 N le_rfl).1
    rw [ite_eq_right (not_lt.mpr (ha N le_rfl))] at he'
    rw [mark,ite_eq_right (not_lt.mpr (ha N le_rfl)),Sum.inr.injEq] at he
    subst l
    refine ⟨fun i => db (z i),?_,fun i h => (hv i h).2,?_,?_,?_,hi.trans he'.symm⟩
    · change db (z 0) = initB (beginCol C r)
      rw [hz.1]; exact readB (initOK _) u.base.1.1
    · intro i h
      have hh := hz.2.2 i h
      rw [links,ite_eq_right (not_lt.mpr (ha i (by omega))),← (hv (i+1) h).1] at hh
      exact hh
    · have hd := u.hd
      change 1 ≤ s3_gKc.get (z N)
      rw [(hz.2.1 N le_rfl).1.2.1]
      unfold N; omega
    · exact (hv N le_rfl).2.2.2.1.resolve_left ht

theorem plainIff (u : Setup C r true) (n : ℕ) (hi : ¬ Interior C r) :
    routeB C r n ↔ accept C r true n := by
  rw [← trackIff u]
  constructor
  · rintro ⟨x,h0,ho,h,he⟩
    refine ⟨x,h0,ho,fun k hk => ?_,he⟩
    rw [noInterior hi hk]; exact h k hk
  · rintro ⟨x,h0,ho,h,he⟩
    refine ⟨x,h0,ho,fun k hk => ?_,he⟩
    rw [← noInterior hi hk]; exact h k hk
