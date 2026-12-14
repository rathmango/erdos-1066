module

public import Erdos1066.Lower19_72_R34LReset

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
open Classical in
theorem base352 {n} (h : Three C r n) (he : n = 352) : n = RawLabel C r := by
  have hi : ∀ l r a b : Bool, s3Cid l r a b = 352 → s3Cid l r false false = 352 := by decide
  have hx := h.2.2
  unfold cid1A at hx
  exact he.trans (hi _ _ _ _ (hx.symm.trans he)).symm

theorem passReset : Covers (fun C r n => Three C r n ∧ NoBang C r ∧ Reset C r ∧ n = 352) := by
  intro M C I em r rule t id a b c d f X hs h
  obtain ⟨h,hb,hr,he⟩ := h
  have u := setupA h.1 (by have := rawFive h; omega) (selected X hs).1.1
  exact rescueA X hs h.1 ((resetIff u h hb hr).mpr (base352 h he))

theorem passSingle : Covers (fun C r n => Anchored C r n ∧ Single C r ∧ OuterPair C r) := by
  intro M C I em r rule t id a b c d f X hs h
  obtain ⟨h,hl,ho⟩ := h
  have ht := (selected X hs).1.1
  have u := setupB h (bSize X h.2 h.1.2.1 (has3 h.1)) ht
  exact passTrack X hs h (singleTrack u ht h hl ho)

def Drift (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (n : ℕ) :=
  let N := intLen C r-3
  ∃ x, scan C r false N = some (.inl x) ∧ x.total = 3 ∧ s3CidIdx n ≠ x.idx (st C r N)

def Need3 (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (n : ℕ) :=
  Three C r n ∧ 6 ≤ intLen C r ∧ ¬ Safe3 C r n ∧
    ((DeadA C r ∧ ¬ NoBang C r) ∨ Drift C r n) ∧
    (NoBang C r → Reset C r → (n = 353 ∨ n = 354 ∨ n = 355) ∧ n ≠ RawLabel C r)

def NeedBang (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (n : ℕ) :=
  GapBang C r n ∧ (Isolated C r → Drift C r n ∧ n ≠ RawLabel C r)

def NeedB (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (n : ℕ) :=
  Anchored C r n ∧ 6 ≤ intLen C r ∧ ¬ SafeB C r ∧
    ((DeadB C r ∧ ¬ Single C r) ∨ EndB C r n)

def LeftOver := Covers Need3 ∧ Covers NeedBang ∧
  Covers (fun C r n => NeedB C r n ∧ Interior C r) ∧
  Covers (fun C r n => NeedB C r n ∧ ¬ Interior C r)

theorem trim3 (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg) {n} (hs : n ∈ S)
    (g : Gap3 C r n) : Need3 C r n := by
  obtain ⟨h,hl,hp,hx⟩ := g
  have u := setupA h.1 (by omega) hT
  have hn := (missA u).mpr hx
  refine ⟨h,hl,hp,?_,?_⟩
  · rcases hx with hd|⟨x,hx,ht,he⟩
    · left
      refine ⟨hd,?_⟩
      intro hb
      obtain ⟨i,hi,_,_,_,_,_,hd⟩ := hd
      obtain ⟨x,hx,_⟩ := calmRun u hb (k := i+1) hi
      rw [hx] at hd; contradiction
    · have h3 := ht.elim id (fun e => e.trans ((endRaw u).1.trans h.2.1))
      exact .inr ⟨x,hx,h3,he.resolve_left (not_not.mpr h3)⟩
  · intro hb hr
    have hne := mt (resetIff u h hb hr).mpr hn
    refine ⟨?_,hne⟩
    have h0 : n ≠ 352 := fun e => hne (base352 h e)
    have hf : ¬ (n = 357 ∨ n = 359 ∨ n = 361 ∨ OuterPair C r) := fun e => hp ⟨hb,e⟩
    simp only [S,List.mem_cons,List.not_mem_nil,or_false] at hs
    clear * - hf h0 hs
    omega

theorem trimBang (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg) {n}
    (g : GapBang C r n) : NeedBang C r n := by
  refine ⟨g,?_⟩
  intro hi
  obtain ⟨h,hl,_,hx⟩ := g
  have u := setupA h.1 (by omega) hT
  have hn := (missA u).mpr hx
  obtain ⟨x,he,_,_,hp⟩ := isolatedRun u h hi
  exact ⟨⟨x,he,hp.tot,fun e => hn ((routeIff u n).mpr ⟨x,he,hp.tot,e⟩)⟩,
    mt (paidRoute u h hi).mpr hn⟩

theorem trimB (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg) {n}
    (g : GapB C r n) : NeedB C r n := by
  obtain ⟨h,hl,hp,hx⟩ := g
  have u := setupB h (by omega) hT
  exact ⟨h,hl,hp,hx.imp_left (fun hd => ⟨hd,fun ht => survives u hT h ht hd⟩)⟩

theorem finalIff : R30.OnS ↔ LeftOver := by
  constructor
  · intro h
    have hv (P : Family) : Covers P := fun C I e r rule t id a b c d f X hs _ =>
      h C I e r rule t id a b c d f X hs
    exact ⟨hv Need3,hv NeedBang,hv (fun C r n => NeedB C r n ∧ Interior C r),
      hv (fun C r n => NeedB C r n ∧ ¬ Interior C r)⟩
  · rintro ⟨h3,hb,hi,hm⟩
    apply reduced.mpr
    refine ⟨?_,?_,?_,?_⟩ <;> intro M C I em r rule t id a b c d f X hs h
    · exact h3 C I em r rule t id a b c d f X hs (trim3 (selected X hs).1.1 hs h)
    · exact hb C I em r rule t id a b c d f X hs (trimBang (selected X hs).1.1 h)
    · exact hi C I em r rule t id a b c d f X hs ⟨trimB (selected X hs).1.1 h.1,h.2⟩
    · exact hm C I em r rule t id a b c d f X hs ⟨trimB (selected X hs).1.1 h.1,h.2⟩

theorem finalClean : R33.Clean ↔ LeftOver := R34.reduced.symm.trans finalIff
theorem finalCombined (h : LeftOver) :
    R30.OnS ∧ G3bRoute.AllSteps ∧ G3bRoute.ExactGeom :=
  R34.combined (finalClean.mpr h)
