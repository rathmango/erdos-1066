module

public import Erdos1066.Lower19_72_R32Source
public import Erdos1066.Lower19_72_R31Guard
public import Erdos1066.Lower19_72_R31Steps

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


def Closed3 (p : RunColParams) : Prop :=
  p.closeTNow = true ∧ p.sKm1Op = false ∧ p.rKOp = false ∧ p.uR = false

def Cleared (s : State10) : Prop :=
  s.xt = false ∧ s.ct = false ∧ s.cs = false ∧ s.cr = false ∧ s.crPre = false

variable {p : RunColParams} {d w : DP10} {k : State10} {v : ℤ}

theorem closedReach (hp : Closed3 p) (hm : (k,v) ∈ stepColP p d) (hv : NEG < v) :
    Cleared k := by
  obtain ⟨s,sc,ch,u,_,_,h,_⟩ := r32_source p.stKm1Is3 p.tKm2Ex p.tEx p.uS p.uR
    p.sKm2Op p.sKm1Op p.rKm1Op p.rKOp p.closeTNow p.te p.qExtK d hm hv
  obtain ⟨hc,hs,hr,hu⟩ := hp
  dsimp only [DPRun.DP10.stepColEntry] at h
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · contradiction
  injection h with he
  rw [← (Prod.mk.inj he).1]
  simp [Cleared,hs,hr,hu]

theorem clearAdvance (hp : Closed3 p) (hm : (k,v) ∈ advance p d) : Cleared k := by
  obtain ⟨hm,hv⟩ := List.mem_filter.mp hm
  exact closedReach hp hm (lt_trans (by decide : NEG < NEG/2) (of_decide_eq_true hv))

theorem clearEntry (a b c e f g x : Bool) (k : State10) (v : ℤ)
    (hc : NEG < v → Cleared k) :
    extractRunToPbEntry a b c e false f g k v x =
    extractRunToPbEntry a b c e true f g k v x := by
  by_cases h : NEG < v
  · obtain ⟨hxt,hct,hcs,hcr,_⟩ := hc h
    simp [extractRunToPbEntry,hxt,hct,hcs,hcr]
  · simp [extractRunToPbEntry,le_of_not_gt h]

theorem clearVector (a b c e f g : Bool) (z : ℕ)
    (hc : ∀ k v, (k,v) ∈ d → NEG < v → Cleared k) :
    extractRunToFrontier a b c e false f g z d =
    extractRunToFrontier a b c e true f g z d := by
  unfold extractRunToFrontier extractRunToPb
  congr 2
  funext y
  suffices ∀ u : ℤ, d.foldl (fun acc kv =>
      let t0 := extractRunToPbEntry a b c e false f g kv.1 kv.2 false
      let t1 := extractRunToPbEntry a b c e false f g kv.1 kv.2 true
      let a1 := if t0.1 == y then max acc t0.2 else acc
      if t1.1 == y then max a1 t1.2 else a1) u =
    d.foldl (fun acc kv =>
      let t0 := extractRunToPbEntry a b c e true f g kv.1 kv.2 false
      let t1 := extractRunToPbEntry a b c e true f g kv.1 kv.2 true
      let a1 := if t0.1 == y then max acc t0.2 else acc
      if t1.1 == y then max a1 t1.2 else a1) u from this NEG
  induction d with
  | nil => intro u; rfl
  | cons kv tl ih =>
    intro u
    obtain ⟨k,v⟩ := kv
    simp only [List.foldl_cons,clearEntry a b c e f g _ k v (hc k v (by simp))]
    exact ih (fun s v h => hc s v (List.mem_cons_of_mem _ h)) _

theorem clearRun {P : Path} {j : ℕ} (hp : Closed3 (P.param j))
    (hd : d ∈ P.run (j+1)) (a b c e f g : Bool) (z : ℕ) :
    extractRunToFrontier a b c e false f g z d =
    extractRunToFrontier a b c e true f g z d := by
  rw [Path.run] at hd
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp hd
  exact clearVector _ _ _ _ _ _ _ fun _ _ hm _ => clearAdvance hp hm

theorem monoStep (p : RunColParams) (h : DP10.leBool w d = true)
    (hm : (k,v) ∈ stepColP p w) (hv : NEG < v) :
    ∃ u, (k,u) ∈ stepColP p d ∧ v ≤ u := by
  obtain ⟨s,sc,ch,u,hsc,hch,hstep,hu⟩ := r32_source p.stKm1Is3 p.tKm2Ex p.tEx p.uS p.uR
    p.sKm2Op p.sKm1Op p.rKm1Op p.rKOp p.closeTNow p.te p.qExtK w hm hv
  have hgt : NEG < sc := by
    by_contra! hn
    simp only [DPRun.DP10.stepColEntry,hn,↓reduceIte] at hstep
    contradiction
  have hsc' := List.all_eq_true.mp h _ hsc
  simp only [Bool.or_eq_true,decide_eq_true_eq,not_le.mpr hgt,false_or,List.any_eq_true,
    Bool.and_eq_true] at hsc'
  obtain ⟨⟨s',u'⟩,hs',he,hle⟩ := hsc'
  dsimp only at he hle
  subst s'
  have he' := r32_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ (u'-sc) _ _ _ hstep (by omega)
  rw [show sc + (u'-sc) = u' by omega] at he'
  obtain ⟨u'',hmem,hval⟩ := r32_image _ _ _ _ _ _ _ _ _ _ _ _ _ hs' hch he' (by omega)
  exact ⟨u'',hmem,by omega⟩

theorem cutStep (p : RunColParams) (h : DP10.leBool w d = true)
    {z : DP10} (hz : DP10.leShiftBool 0 z (stepColP p w) = true) :
    DP10.leBool z (advance p d) = true := by
  refine List.all_eq_true.mpr ?_
  rintro ⟨k,v⟩ hm
  have h' := List.all_eq_true.mp hz _ hm
  simp only [List.any_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,add_zero] at h'
  obtain ⟨⟨k',v'⟩,hm',⟨he,hgt⟩,hle⟩ := h'
  dsimp only at he hgt hle
  subst k'
  obtain ⟨u,hu,hv⟩ := monoStep p h hm' (lt_trans (by decide : NEG < NEG/2) hgt)
  rw [Bool.or_eq_true]; right; exact List.any_eq_true.mpr ⟨(k,u),
    List.mem_filter.mpr ⟨hu,decide_eq_true (lt_of_lt_of_le hgt hv)⟩, by simp [le_trans hle hv]⟩

theorem runLower {T : FixPoolTable} (ht : T.closedOK = true)
    {g : ℕ → ℕ} {P : Path} (h0 : poolLeBool DP10.leBool (T.poolAt (g 0)) P.start = true)
    {N : ℕ} (h : ∀ j < N, (g j,g (j+1),P.param j) ∈ T.edges) :
    poolLeBool DP10.leBool (T.poolAt (g N)) (P.run N) = true := by
  induction N with
  | zero => exact h0
  | succ j ih =>
    rw [Path.run]
    refine List.all_eq_true.mpr fun d hd => ?_
    obtain ⟨d,hmem,rfl⟩ := List.mem_map.mp hd
    obtain ⟨w,hw,hl⟩ := List.any_eq_true.mp
      (List.all_eq_true.mp (ih fun i hh => h i (by omega)) d hmem)
    have hc : checkFixEdge T.poolAt (g j) (g (j+1)) (P.param j) = true :=
      List.all_eq_true.mp ht _ (h j (by omega))
    obtain ⟨z,hz,he⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc w hw)
    exact List.any_eq_true.mpr ⟨z,hz,cutStep _ hl he⟩
