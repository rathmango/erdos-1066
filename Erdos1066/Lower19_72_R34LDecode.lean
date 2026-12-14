module

public import Erdos1066.Lower19_72_R34LValid
public import Erdos1066.Lower19_72_R34LWord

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
theorem va {g : ℕ} (hg : g < s3_NA) : (da g).g = g ∧ (da g).ok := by
  have h := (Bool.and_eq_true_iff.mp (allValid (Nat.zero_le g) (lt_trans hg (by decide)))).1
  simp only [valid,ite_eq_left hg,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

theorem vb {g : ℕ} (hl : s3_OFFB ≤ g) (hg : g < s3_OFFL) : (db g).g = g ∧ (db g).ok := by
  have h := (Bool.and_eq_true_iff.mp (allValid (Nat.zero_le g) hg)).1
  simp only [valid,ite_eq_right (not_lt.mpr hl),Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

theorem readA {x : AState} (hx : x.ok) (hg : x.g < s3_NA) : da x.g = x := by
  obtain ⟨hs,k,b,f,l,n⟩ := hx
  obtain ⟨_,hk,hy,hb,hf,hl,hn,hc⟩ := r32_A hs k b f l n hg
  exact (AState.mk.injEq ..).mpr ⟨hk,hy,hb,hf,hl,hn,hc⟩

theorem readB {x : BState} (hx : x.ok) (hg : x.g < s3_OFFL) : db x.g = x := by
  obtain ⟨hs,k,p,d,l,v,a,b⟩ := hx
  obtain ⟨_,hk,hy,hp,hd,hl,hv,ha,hb⟩ := r31B_decode (phB := x.ph) hs k p d l v a b hg
  exact (BState.mk.injEq ..).mpr ⟨hk,hy,hp,hd,hl,hv,ha,hb⟩

theorem unique {g j j' : ℕ} {c : V10ColState} {p : RunColParams} (hg : g < s3_OFFL)
    (h : (j,p) ∈ links g c) (h' : (j',p) ∈ links g c) : j = j' := by
  have ht := (Bool.and_eq_true_iff.mp (allValid (Nat.zero_le g) hg)).2
  have hd := List.all_eq_true.mp ht c (allCols c)
  have he := List.all_eq_true.mp (List.all_eq_true.mp hd _ h) _ h'
  exact (of_decide_eq_true he).resolve_left (not_not_intro rfl)

theorem hopIff {g j : ℕ} {c : V10ColState} {p : RunColParams} (hg : g < s3_OFFL) :
    hop g c p = some j ↔ (j,p) ∈ links g c := by
  unfold hop
  cases he : (links g c).find? (fun a => decide (a.2 = p)) with
  | none =>
    refine ⟨(fun h => by cases h),fun h => ?_⟩
    have h' := List.find?_eq_none.mp he _ h
    simp at h'
  | some a =>
    have ha := List.mem_of_find?_eq_some he
    have h' := List.find?_some he
    have hp : a.2 = p := of_decide_eq_true h'
    subst p
    simp only [Option.map_some,Option.some.injEq]
    constructor
    · rintro rfl
      exact ha
    · exact fun h => unique hg (show (a.1,a.2) ∈ links g c from ha) h

def startL (c : V10ColState) : Left :=
  ⟨0,0,if c == .st2 then 1 else 0,true,c == .st2,false,c != .st2,0,0⟩
def startR (c : V10ColState) : Right :=
  ⟨if c == .st3 then 1 else 0,0,0,0,if c == .st2 then 1 else 0,0,c != .st2,0,0,false,0⟩
def firstMark (B : Bool) (c : V10ColState) : Left ⊕ Right :=
  if B then .inr (startR c) else .inl (startL c)

def Good (k g : ℕ) (s : FrozenState) :=
  g < s3_OFFL ∧ s3_gKc.get g = min 4 k ∧ s ∈ table.get g

theorem initialGood (B : Bool) (c : V10ColState) (hc : c ≠ .st1L) (ha : B = false → c ≠ .st3) :
    Good 0 (initG B c) (frozenInit c) ∧
    mark (initG B c) = firstMark B c ∧
    (if B then s3_OFFB ≤ initG B c else initG B c < s3_NA) := by
  unfold Good
  cases B <;> cases c <;> first | contradiction | decide +kernel

theorem initAOK (c : V10ColState) : (initA c).ok := by
  cases c <;> unfold AState.ok <;> decide
