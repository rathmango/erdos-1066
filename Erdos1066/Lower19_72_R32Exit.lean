module

public import Erdos1066.Lower19_72_R32Reach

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


private def both (y : State13) (v : ℤ) (l r : State13 × ℤ) :=
  let u := if l.1 == y then max v l.2 else v
  if r.1 == y then max u r.2 else u

private theorem both_le {y : State13} {v u : ℤ} {l r : State13 × ℤ} (h : v ≤ u)
    (hl : l.1 = y → l.2 ≤ u) (hr : r.1 = y → r.2 ≤ u) : both y v l r ≤ u := by
  simp only [both,beq_iff_eq]
  split_ifs <;> simp_all only [max_le_iff,and_self]

private theorem both_ge (y : State13) (v : ℤ) (l r : State13 × ℤ) :
    v ≤ both y v l r ∧ (l.1 = y → l.2 ≤ both y v l r) ∧ (r.1 = y → r.2 ≤ both y v l r) := by
  simp only [both,beq_iff_eq]
  split_ifs <;> simp_all

variable {a b c e f g m : Bool} {z : ℕ} {d w : DP10}
private theorem pbLower (F : (State10 × ℤ) → Bool → State13 × ℤ)
    (y : State13) (d : DP10) (u : ℤ) :
    let v := d.foldl (fun q kv => both y q (F kv false) (F kv true)) u
    u ≤ v ∧ ∀ kv ∈ d, ∀ x, (F kv x).1 = y → (F kv x).2 ≤ v := by
  induction d generalizing u with
  | nil => exact ⟨le_rfl,by simp⟩
  | cons kv d ih =>
    obtain ⟨hu,hf,ht⟩ := both_ge y u (F kv false) (F kv true)
    obtain ⟨h,h'⟩ := ih (both y u (F kv false) (F kv true))
    refine ⟨le_trans hu h,?_⟩
    intro r hr x hx
    rcases List.mem_cons.mp hr with rfl | hr
    · cases x
      · exact le_trans (hf hx) h
      · exact le_trans (ht hx) h
    · exact h' _ hr _ hx

private theorem pbUpper (F : (State10 × ℤ) → Bool → State13 × ℤ)
    (y : State13) (d : DP10) (u v : ℤ) (h : u ≤ v)
    (hh : ∀ kv ∈ d, ∀ x, (F kv x).1 = y → (F kv x).2 ≤ v) :
    d.foldl (fun q kv => both y q (F kv false) (F kv true)) u ≤ v := by
  induction d generalizing u with
  | nil => exact h
  | cons kv d ih =>
    exact ih _ (both_le h (hh _ (by simp) false) (hh _ (by simp) true))
      (fun r hr => hh _ (List.mem_cons_of_mem _ hr))

theorem pbMono (h : DP10.leBool w d = true) :
    DP13.le (extractRunToPb a b c e m f g w) (extractRunToPb a b c e m f g d) := by
  intro y
  unfold extractRunToPb
  rw [DP13.get_ofFn,DP13.get_ofFn]
  let F := fun kv : State10 × ℤ => extractRunToPbEntry a b c e m f g kv.1 kv.2
  obtain ⟨hn,hh⟩ := pbLower F y d NEG
  refine pbUpper F y w _ _ hn ?_
  rintro ⟨k,v⟩ hv x hx
  by_cases hgt : NEG < v
  · have h' := List.all_eq_true.mp h _ hv
    simp only [Bool.or_eq_true,decide_eq_true_eq,not_le.mpr hgt,false_or,List.any_eq_true,
      Bool.and_eq_true] at h'
    obtain ⟨⟨k',u⟩,hu,he,hle⟩ := h'
    dsimp only at he hle
    subst k'
    have hm : (F (k,v) x).1 = (F (k,u) x).1 ∧ (F (k,v) x).2 ≤ (F (k,u) x).2 := by
      simp only [F,extractRunToPbEntry,not_le.mpr hgt,not_le.mpr (lt_of_lt_of_le hgt hle),
        decide_false,Bool.false_or]
      split <;> dsimp only <;> exact ⟨rfl,by omega⟩
    exact le_trans hm.2 (hh _ hu x (hm.1.symm.trans hx))
  · have hneg : (F (k,v) x).2 = NEG := by simp [F,extractRunToPbEntry,le_of_not_gt hgt]
    rw [hneg]; exact hn

theorem endMono {w d : DP13} (h : DP13.le w d) :
    DP13.le (stepPbToEnd z w) (stepPbToEnd z d) := by
  intro y
  unfold stepPbToEnd
  rw [DP13.get_ofFn,DP13.get_ofFn]
  generalize DP13.stateBoolPairs = l
  let F := fun (D : DP13) (q : ℤ) (sb : State13 × Bool) =>
    let r := stepPbToEndEdge sb.1 (D.get sb.1) z sb.2
    max q (if r.1 == y then r.2 else NEG)
  suffices ∀ u v : ℤ, NEG ≤ u → u ≤ v → l.foldl (F w) u ≤ l.foldl (F d) v from this NEG NEG le_rfl le_rfl
  induction l with
  | nil => exact fun _ _ _ h => h
  | cons sb tl ih =>
    intro u v hu hv
    refine ih _ _ (le_trans hu (le_max_left _ _)) ?_
    have hle := h sb.1
    by_cases hn : w.get sb.1 ≤ NEG
    · simp only [F,stepPbToEndEdge,hn,decide_true,Bool.true_or,↓reduceIte,ite_self]
      exact le_trans (max_le hv (le_trans hu hv)) (le_max_left _ _)
    have hn' : ¬ d.get sb.1 ≤ NEG := by omega
    simp only [F,stepPbToEndEdge,hn,hn',decide_false,Bool.false_or]
    split_ifs <;> omega

theorem exitLower {L P : List DP10} {out : List DP13}
    (h : poolLeBool DP10.leBool L P = true)
    (he : poolLeBool DP13.leBool out (poolExtractRunToFrontier a b c e m f g z L) = true) :
    poolLeBool DP13.leBool out (poolExtractRunToFrontier a b c e m f g z P) = true := by
  let F := extractRunToFrontier a b c e m f g z
  refine poolLeBool_paretoMap_of_forall (List.all_eq_true.mpr fun d hd => ?_)
  obtain ⟨w,hw,hle⟩ := List.any_eq_true.mp (List.all_eq_true.mp h d hd)
  have hm : DP13.le (F w) (F d) := endMono (pbMono hle)
  have hp : ∃ y ∈ paretoMap DP13.leBool F L, DP13.le y (F d) :=
    soundPool_paretoMap (SA := fun x => x = w)
      (fun x y hxy hy s => le_trans (DP13.le_of_leBool hxy s) (hy s))
      (by intro x hx; subst x; exact hm) ⟨w,hw,rfl⟩
  obtain ⟨y,hy,hy'⟩ := hp
  obtain ⟨r,hr,hl⟩ := List.any_eq_true.mp (List.all_eq_true.mp he y hy)
  exact List.any_eq_true.mpr ⟨r,hr,List.all_eq_true.mpr fun s _ =>
    decide_eq_true (le_trans (DP13.le_of_leBool hl s) (hy' s))⟩
