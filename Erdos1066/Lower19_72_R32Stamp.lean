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


attribute [local irreducible] s3_gCode s3A_gidOf
private def clampAge (s : FrozenState) := {s with age := max (-1) (min 2 s.age)}

private theorem clampAge_code (s : FrozenState) : s3_fsCode (clampAge s) = s3_fsCode s := by
  have h : s3_ageIdx (max (-1) (min 2 s.age)) = s3_ageIdx s.age := by
    unfold s3_ageIdx
    split_ifs <;> simp only [beq_iff_eq] at * <;> omega
  simp only [s3_fsCode,clampAge,h]
  rfl

private theorem fields {s y : FrozenState} (hy : s3_fsBound y = true)
    (hc : s.rClosed ≤ 3) (ht : s.rTele ≤ 3) {a b : ℕ}
    (h : a * 400000 + s3_fsCode s = b * 400000 + s3_fsCode y) :
    y.prevPrev = s.prevPrev ∧ y.prev = s.prev ∧ y.merged = s.merged := by
  have hb : s3_fsBound (clampAge s) = true := by
    unfold s3_fsBound
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    dsimp only [clampAge]
    exact ⟨⟨⟨hc,ht⟩,by omega⟩,by omega⟩
  have he : y = clampAge s := by
    apply r32_inj hy hb
    have h1 := r32_bound hb
    have h2 := r32_bound hy
    rw [← clampAge_code s] at h
    omega
  rw [he]
  exact ⟨rfl,rfl,rfl⟩

theorem BFields (y : BState) (hy : y.ok) (hg : y.g < s3_OFFL)
    {k ph dis lag prev l1 r1 : ℕ} {s : FrozenState}
    (h : s3B_gidOf k s ph dis lag prev l1 r1 = y.g)
    (hc : s.rClosed ≤ 3) (ht : s.rTele ≤ 3) :
    y.s.prevPrev = s.prevPrev ∧ y.s.prev = s.prev ∧ y.s.merged = s.merged := by
  have h1 : y.g < s3_NG := lt_trans hg (by decide : s3_OFFL < s3_NG)
  have h2 : s3B_gidOf k s ph dis lag prev l1 r1 < s3_NG := h.symm ▸ h1
  unfold BState.g at h h1
  unfold s3B_gidOf at h h1 h2
  have he := bsearchT16_24_sound h2
  rw [h,bsearchT16_24_sound h1] at he
  unfold s3B_rawCode at he
  rw [Nat.add_assoc,Nat.add_assoc,Nat.add_left_cancel_iff] at he
  exact fields hy.1 hc ht he.symm

theorem AFields (y : AState) (hy : y.ok) (hg : y.g < s3_NA)
    {k ba fa l1 nc : ℕ} {c1 : Bool} {s : FrozenState}
    (h : s3A_gidOf k s ba fa l1 nc c1 = y.g)
    (hc : s.rClosed ≤ 3) (ht : s.rTele ≤ 3) :
    y.s.prevPrev = s.prevPrev ∧ y.s.prev = s.prev ∧ y.s.merged = s.merged := by
  have h1 : y.g < s3_NG := lt_trans hg (by decide : s3_NA < s3_NG)
  have h2 : s3A_gidOf k s ba fa l1 nc c1 < s3_NG := h.symm ▸ h1
  unfold AState.g at h h1
  unfold s3A_gidOf at h h1 h2
  have he := bsearchT16_24_sound h2
  rw [h,bsearchT16_24_sound h1] at he
  exact fields hy.1 hc ht (by unfold s3A_rawCode at he; exact he.symm)

def Stamp (s y : FrozenState) (c : V10ColState) (p : RunColParams) : Prop :=
  y.prevPrev = s.prev ∧ y.prev = c ∧ p.tKm2Ex = s.merged ∧
    (y.merged = p.tEx ∨ Closed3 p)

theorem removeGuard {α : Type} {x : α} {l : List α} {b : Bool}
    (h : x ∈ (if b then [] else l)) : x ∈ l := by
  cases b
  · exact h
  · cases h

private theorem branch {α : Type} {x : α} {l r : List α} {b : Bool}
    (h : x ∈ (if b then l else r)) : (b = true ∧ x ∈ l) ∨ x ∈ r := by
  cases b
  · exact Or.inr h
  · exact Or.inl ⟨rfl,h⟩

theorem singleGuard {α : Type} {x y : α} {b : Prop} [Decidable b]
    (h : x ∈ (if b then [] else [y])) : ¬ b ∧ y = x := by
  split at h
  · contradiction
  · exact ⟨by assumption,(List.mem_singleton.mp h).symm⟩

theorem filterGuard {α : Type} {x y : α} {b : Prop} [Decidable b]
    (h : (if b then none else some y) = some x) : ¬ b ∧ y = x := by
  split at h
  · contradiction
  · exact ⟨by assumption,Option.some.inj h⟩

theorem limitCounters {a b limit k : ℕ} {s : Bool} (hl : limit ≤ 3)
    (ht : ¬ a + max b k > limit) :
    let t := if a + b == limit then (limit,0,false) else (a,b,s)
    t.1 ≤ 3 ∧ t.2.1 ≤ 3 := by
  dsimp only
  split <;> dsimp only <;> omega

theorem BStamp (x y : BState) (hx : x.ok) (hy : y.ok) (hg : y.g < s3_OFFL)
    {p : RunColParams} {c : V10ColState}
    (h : (y.g,p) ∈ s3B_step x.k x.s x.ph x.dis x.lag x.prev x.l1 x.r1 c) :
    Stamp x.s y.s c p := by
  by_cases h3 : c = .st3
  · subst c
    obtain ⟨he,hgate⟩ := after3_eq x h
    have heq : y.s = (after3 x).s := by
      rw [← y.decode hy hg,he,(after3 x).decode (after3_ok x hx hgate) (he ▸ hg)]
    rw [heq]
    unfold s3B_step at h
    have h := removeGuard (removeGuard (removeGuard (removeGuard h)))
    have h := removeGuard h
    cases hp : (x.ph == 0) <;>
      cases hv : (x.s.prev == .st2 || x.s.prev == .st1R || x.s.prev == .st3) <;>
      simp only [hp,hv,Bool.false_eq_true, ↓reduceIte,List.map_cons,List.map_nil,
        List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h <;>
      first | (rcases h with ⟨_,rfl⟩; exact ⟨rfl,rfl,rfl,Or.inl rfl⟩)
            | (rcases h with ⟨_,rfl⟩ | ⟨_,rfl⟩
               · exact ⟨rfl,rfl,rfl,Or.inr ⟨rfl,by simp [s3_rcpOf],rfl,rfl⟩⟩
               · exact ⟨rfl,rfl,rfl,Or.inl rfl⟩)
  unfold s3B_step at h
  have h := removeGuard (removeGuard (removeGuard (removeGuard h)))
  simp only [show (c == .st3) = false from beq_eq_false_iff_ne.mpr h3,
    Bool.false_eq_true,↓reduceIte] at h
  rcases branch h with ⟨_,h⟩ | h
  · obtain ⟨⟨tx,te,rn⟩,_,he⟩ := List.mem_map.mp h
    obtain ⟨hg',rfl⟩ := Prod.mk.inj he
    obtain ⟨h1,h2,h3⟩ := BFields y hy hg hg' (by exact Nat.zero_le _) (by exact Nat.zero_le _)
    exact ⟨h1,h2,rfl,Or.inl h3⟩
  rcases branch h with ⟨_,h⟩ | h
  · obtain ⟨⟨tx,te,us,ur,rn,ag⟩,_,he⟩ := List.mem_map.mp h
    obtain ⟨hg',rfl⟩ := Prod.mk.inj he
    obtain ⟨h1,h2,h3⟩ := BFields y hy hg hg' (by exact Nat.zero_le _) (by exact Nat.zero_le _)
    exact ⟨h1,h2,rfl,Or.inl h3⟩
  rcases branch h with ⟨hz,h⟩ | h
  · have hc := beq_iff_eq.mp hz
    subst c
    obtain ⟨htot,he⟩ := singleGuard h
    obtain ⟨hg',rfl⟩ := Prod.mk.inj he
    have hcap : (if x.ph == 0 then 3 else 1 - x.dis) ≤ 3 := by split <;> omega
    obtain ⟨h1,h2,h3⟩ := BFields y hy hg hg' (le_trans (le_of_not_gt htot) hcap) (Nat.zero_le _)
    exact ⟨h1,h2,rfl,Or.inl h3⟩
  obtain ⟨⟨tx,te,us,ur,rn,add,s60,ag,fl,natR,nl,nr⟩,_,he⟩ := List.mem_filterMap.mp h
  obtain ⟨htot,he⟩ := filterGuard he
  obtain ⟨hg',rfl⟩ := Prod.mk.inj he
  have hcap : (if x.ph == 0 then 3 else 1 - x.dis) ≤ 3 := by split <;> omega
  have hcnt := limitCounters (s := (x.s.has60 || s60) && !decide (x.s.rTele + add ≥ 2)) hcap htot
  obtain ⟨h1,h2,h3⟩ := BFields y hy hg hg' hcnt.1 hcnt.2
  exact ⟨h1,h2,rfl,Or.inl h3⟩
