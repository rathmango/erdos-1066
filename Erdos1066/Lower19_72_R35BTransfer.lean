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
variable {B : Book} {L : Lower} {i o b : ℕ}
theorem togetherMem {e : Entry} {xs : List Arc} {ys : List ℕ}
    (h : together B.atlas e xs ys = true) {a} (ha : a ∈ xs) :
    ∃ j, move B.atlas e a j = true := by
  induction xs generalizing ys with
  | nil => cases ha
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons j ys =>
      obtain ⟨hm,ht⟩ := Bool.and_eq_true_iff.mp h
      rcases List.mem_cons.mp ha with rfl|ha
      · exact ⟨j,hm⟩
      · exact ih ht ha

theorem lowerMove {g j : ℕ} {p : RunColParams} {P : List DP10}
    (hs : Sound B L o b) (hg : g < B.size)
    (hp : poolLeBool DP10.leBool (L.dec g) P = true)
    (hm : j = 0 ∨ (p,j) ∈ (B.graph.get g).moves) :
    poolLeBool DP10.leBool (L.dec j) (P.map (advance p)) = true := by
  rcases hm with rfl|hm
  · rw [hs.1]; simp [poolLeBool,DP10.leBool,AssocDP.leBool]
  have hh := (Bool.and_eq_true_iff.mp (hs.2 g hg)).1
  have he := checkPoolStepFast_sound (List.all_eq_true.mp hh _ hm)
  apply List.all_eq_true.mpr
  intro d hd
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hd
  obtain ⟨w,hw,hvw⟩ := List.any_eq_true.mp (List.all_eq_true.mp hp v hv)
  obtain ⟨z,hz,hwz⟩ := List.any_eq_true.mp (List.all_eq_true.mp he w hw)
  exact List.any_eq_true.mpr ⟨z,hz,cutStep p hvw hwz⟩

def At (B : Book) (L : Lower) (r : Row) (P : List DP10) :=
  ∃ i < B.atlas.count, (B.atlas.rows.get i).row = r ∧
    poolLeBool DP10.leBool (L.dec (B.proj.get (B.atlas.rows.get i).g)) P = true

theorem step {r : Row} {a : Arc} {P : List DP10}
    (hc : Complete B) (hs : Sound B L o b) (ht : At B L r P) (ha : a ∈ arcs r) :
    At B L (next r a) (P.map (advance (a.2.1.params r.s a.1))) := by
  obtain ⟨i,hi,rfl,hp⟩ := ht
  have h := hc.1.2 _ hi
  simp only [rowCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  have hq := hc.2.2 _ h.1.1
  simp only [checkProj,Bool.and_eq_true,decide_eq_true_eq] at hq
  obtain ⟨j,hj⟩ := togetherMem (B := B) h.2 ha
  simp only [move,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq,List.any_eq_true] at hj
  refine ⟨j,hj.1.1,hj.1.2,lowerMove hs hq.1.1 hp ?_⟩
  rcases hj.2 with h|⟨⟨p,k⟩,hm,hk,he⟩
  · exact .inl (by rw [h,hc.2.1])
  dsimp only at hk he
  subst k p
  have H := List.all_eq_true.mp hq.2 _ hm
  simp only [Bool.or_eq_true,beq_iff_eq,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at H
  rcases H with h|⟨⟨p,k⟩,hm,hk,he⟩
  · exact .inl h
  dsimp only at hk he
  subst k p; exact .inr hm

theorem endBound {r : Row} {P : List DP10}
    (hc : Complete B) (hs : Sound B L o b) (ht : At B L r P)
    (he : B.n ∈ labels r.s r.x) : A35.finish r.s o b P = true := by
  obtain ⟨i,hi,rfl,hp⟩ := ht
  have h := hc.1.2 _ hi
  simp only [rowCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hm,hf⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h.1.2 _ he)
  have hq := hc.2.2 _ h.1.1
  simp only [checkProj,hm,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at hq
  have hout := (Bool.and_eq_true_iff.mp (hs.2 _ hq.1.1)).2
  rw [hq.1.2,of_decide_eq_true hf] at hout
  exact exitLower hp (checkPoolExtractFrontierFast_sound hout)

noncomputable section
def aux (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (m : ℕ) : ℕ → Aux
 | 0 => initAux (beginCol C r,decide (m=0))
 | k+1 => go (min 4 k) (st C r k) (aux C r m k) (nextCol C r k) (br C r k) (decide (m=k+1))
def actual (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (m k : ℕ) : Row :=
  ⟨min 4 k,st C r k,aux C r m k⟩
structure Legal (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (m : ℕ) : Prop where
  first : m = 0 → beginCol C r = .st3
  link : ∀ k < intLen C r-3, allow (st C r k) (aux C r m k)
    (nextCol C r k) (br C r k) (decide (m=k+1)) = true

theorem across {m} (hc : Complete B) (hs : Sound B L o b) (u : Setup C r true)
    (hl : Legal C r m) (he : entry B L pid_in (t == 0) em_in = true)
    {k} (hk : k ≤ intLen C r - 3) :
    At B L (actual C r m k) ((cleanPath C r pid_in t em_in).run k) := by
  induction k with
  | zero =>
    have h2 : beginCol C r ≠ .st1L := r30_effectiveFirst_ne_st1L _
    have hmem : (beginCol C r,decide (m=0)) ∈ initialCols := by
      by_cases hm : m = 0
      · rw [hl.first hm,decide_eq_true hm]; decide
      rw [decide_eq_false hm]
      cases eq : beginCol C r <;> first | exact (h2 eq).elim | decide
    have hh := List.all_eq_true.mp hc.1.1 _ hmem
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
    refine ⟨_,hh.1,?_,?_⟩
    · rw [hh.2,actual,initialState u.hs u.hd u.hh]; rfl
    · have H := List.all_eq_true.mp he _ hmem
      change poolLeBool DP10.leBool _ (start pid_in t em_in (beginCol C r)) = true
      simpa only [start,input,show ((if (t==0) then 0 else 1 : ℕ) == 0) = (t==0) by cases (t==0) <;> rfl] using H
  | succ k ih =>
    let a : Arc := (nextCol C r k,br C r k,st C r (k+1),decide (m=k+1))
    have hm : nextCol C r k ∈ colList := by cases nextCol C r k <;> decide
    have ha : a ∈ arcs (actual C r m k) :=
      List.mem_flatMap.mpr ⟨_,hm,List.mem_flatMap.mpr ⟨_,transition u.hs u.hh hk,
        List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨by cases decide (m=k+1) <;> decide,hl.link k hk⟩,rfl⟩⟩⟩
    have hx := step hc hs (ih (by omega)) ha
    simp only [next,a,actual,sameParam (show k < intLen C r-3 from hk),
      show min 4 (min 4 k+1) = min 4 (k+1) by omega] at hx
    rw [Path.run]
    exact hx

theorem certificate {m} (hc : Complete B) (ht : Certified B pid_in em_in em_out (t==0) pid_out)
    (u : Setup C r true) (hl : Legal C r m)
    (he : B.n ∈ labels (st C r (intLen C r-3)) (aux C r m (intLen C r-3))) :
    cleanBound C r pid_in pid_out t em_in em_out := by
  obtain ⟨L,hi,hs⟩ := ht
  have hx := endBound hc hs (across hc hs u hl hi (k := intLen C r-3) le_rfl) he
  simp only [actual,st,ite_eq_right (Nat.lt_irrefl _)] at hx
  exact hx
