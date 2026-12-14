module

public import Erdos1066.Lower19_72_R34LResults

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
def NoLag (C : OuterBoundary M.X) (r : Fin (numIntervals C)) :=
  ∀ i < intLen C r-3, nextCol C r i = .st3 → ageLag C r i = 0

def Single (C : OuterBoundary M.X) (r : Fin (numIntervals C)) :=
  NoLag C r ∧ ∀ i < intLen C r-3, RiskAt C r i → ∀ j < i, ¬ RiskAt C r j

theorem noDebit {k} {x : Right} (h : RI C r k x) (hn : ¬ RiskAt C r k)
    (hm : bM1 C r + 2 ≤ k) :
    debit x (st C r k) (nextCol C r k) (br C r k) = false := by
  apply Bool.eq_false_iff.mpr
  intro hh
  apply hn
  refine ⟨hm,?_⟩
  simp only [debit,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at hh
  rcases hh with (((⟨⟨ha,hc⟩,hb⟩|⟨ha,hc⟩)|⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,_⟩)|⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,_⟩,_⟩)
  · exact ⟨hc,.inl ⟨ha,hb⟩⟩
  · exact ⟨hc,.inr (.inl (h.ox ha))⟩
  · exact ⟨hc,.inr (.inr ⟨ha,.inl ⟨hb,hd⟩⟩)⟩
  · exact ⟨hc,.inr (.inr ⟨ha,.inr ⟨hb,hd⟩⟩)⟩

theorem freshStep (u : Setup C r true) (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    {n} (h : Anchored C r n) (hl : NoLag C r) {k} (hk : k < intLen C r-3)
    {x z : Right} (hx : RI C r k x) (hn : ¬ RiskAt C r k)
    (hz : nextR (min 4 k) x (st C r k) (nextCol C r k) (br C r k) (st C r (k+1)) = some z)
    (hd : x.dis + x.post = 0) : z.dis + z.post = 0 := by
  have hd' : x.dis = 0 := by omega
  unfold RI at hx
  simp only [nextR, Id.run, pure] at hz
  by_cases hc : nextCol C r k = .st3
  · have h3 := (tripleAt k).mp hc
    have ha := tripleAdjacent (m := k+1) u.hs hT (by omega) h3
    have he : ¬ k+1 < bM1 C r := fun hlt => (earliest h).2.2 _ hlt h3
    have hl' := hl k hk hc
    rcases (show k+1 = bM1 C r ∨ k = bM1 C r by omega) with hm|hm
    · obtain ⟨hp,hg,_⟩ := hx.before (by omega)
      simp only [hc,beq_self_eq_true,hp,hg,hl',Nat.zero_le,decide_true,Bool.and_true,↓reduceIte,
        Option.some.injEq] at hz
      subst z; rfl
    · obtain ⟨hp,hg⟩ := hx.first hm
      simp only [hc,beq_self_eq_true,hp,hg,hl',Nat.zero_le,decide_true,Bool.and_true,↓reduceIte,
        Nat.reduceBEq,Bool.false_and,Bool.false_eq_true,Option.some.injEq] at hz
      subst z; simp [hd']
  simp only [beq_eq_false_iff_ne.mpr hc,Bool.false_eq_true,↓reduceIte] at hz
  by_cases hp : x.ph = 0
  · simp only [hp,beq_self_eq_true,↓reduceIte,Option.some.injEq] at hz
    subst z; rfl
  simp only [beq_eq_false_iff_ne.mpr hp,Bool.false_eq_true,↓reduceIte] at hz
  by_cases he : x.ph = 1 ∨ x.ph = 10 ∨ x.ph = 2
  · have hh : (x.ph == 1 || x.ph == 10 || x.ph == 2) = true := by simpa [or_assoc] using he
    simp only [hh,↓reduceIte,Option.some.injEq] at hz
    subst z; exact hd'
  have hm : bM1 C r + 2 ≤ k := by
    by_contra e
    rcases (show k < bM1 C r ∨ k = bM1 C r ∨ k = bM1 C r + 1 by omega) with h'|h'|h'
    · exact hp (hx.before h').1
    · exact he (.inl (hx.first h').1)
    · exact he (.inr (hx.near h').symm)
  have hh : (x.ph == 1 || x.ph == 10 || x.ph == 2) = false := by simpa [or_assoc,and_assoc] using he
  have no := noDebit hx hn hm
  unfold debit at no
  simp only [hh,Bool.false_eq_true,↓reduceIte,no,noPost60 u hT h hk hm hc,Nat.add_zero,hd,
    Nat.not_lt_zero,Option.some.injEq] at hz
  subst z; exact hd

theorem fresh (u : Setup C r true) (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    {n} (h : Anchored C r n) (hl : NoLag C r) {k} (hk : k ≤ intLen C r-3)
    (hn : ∀ i < k, ¬ RiskAt C r i) :
    ∃ x, scan C r true k = some (.inr x) ∧ RI C r k x ∧ x.dis + x.post = 0 := by
  induction k with
  | zero => exact ⟨_,rfl,startInv u h,rfl⟩
  | succ k ih =>
    obtain ⟨x,hx,hi,hd⟩ := ih (by omega) (fun i hh => hn i (by omega))
    obtain ⟨z,hz,hin⟩ := anchorStep u hT h hk hi (hn k (by omega))
    refine ⟨z,?_,hin,freshStep u hT h hl hk hi (hn k (by omega)) hz hd⟩
    rw [scan,hx,Option.bind_some,advanceMark,hz]; rfl

theorem survives (u : Setup C r true) (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    {n} (h : Anchored C r n) (hl : Single C r) : ¬ DeadB C r := by
  rintro ⟨k,hk,x,hx,_,hr,hs,_⟩
  obtain ⟨z,hz,_,hd⟩ := fresh u hT h hl.1 (le_of_lt hk) (hl.2 k hk hr)
  have he : x = z := Sum.inr.inj (Option.some.inj (hx.symm.trans hz))
  subst z
  have := hs.2.2.1; omega

theorem singleTrack (u : Setup C r true) (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    {n} (h : Anchored C r n) (hl : Single C r) (ho : OuterPair C r) : Track C r n := by
  by_contra hn
  obtain ⟨_,_,_,_,_,he⟩ := ((missB u hT h).mp hn).resolve_left (survives u hT h hl)
  exact he ho
