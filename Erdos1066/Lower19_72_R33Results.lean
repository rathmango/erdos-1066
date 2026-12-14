module

public import Erdos1066.Lower19_72_R33End
public import Erdos1066.Lower19_72_R33Seven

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
namespace R33
open Corner.Repair

def Blocked (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (n : ℕ) : Prop :=
  R32.BlockedB C r n ∧ 6 ≤ intLen C r ∧ ¬ Track C r n

def Clean : Prop := Covers R32.MissThree ∧ Covers R32.MissBang ∧ Covers Blocked ∧ Covers R32.MissB

theorem cleanIff : R32.CleanLeft ↔ Clean := by
  constructor
  · rintro ⟨h3,hb,hi,hm⟩
    exact ⟨h3,hb,fun C I em r rule t id a b c d f X hs h => hi C I em r rule t id a b c d f X hs h.1,hm⟩
  · rintro ⟨h3,hb,hi,hm⟩
    refine ⟨h3,hb,?_,hm⟩
    intro M C I em r rule t id a b c d f X hs h
    by_cases h5 : intLen C (cycShift (numIntervals_pos C) r t) ≤ 5
    · exact short C I em r rule t id a b c d f X hs ⟨h.1,h5⟩
    by_cases ht : Track C (cycShift (numIntervals_pos C) r t) (v10DPCanon (rule.nodes[t]'X.ht))
    · exact passTrack X hs h.1 ht
    exact hi C I em r rule t id a b c d f X hs ⟨h,by omega,ht⟩

theorem size5 {i pin t ei : ℕ} (h : Focus5 C r i pin t ei) : 10 ≤ intLen C r := by
  obtain ⟨L,R,u,l,y,hd,hr,_,_,hl,_⟩ := h
  omega

theorem sizeNt {i pin t ei : ℕ} (h : FocusNt C r i pin t ei) : 10 ≤ intLen C r := by
  obtain ⟨L,R,u,v,l,hd,_,_,hl,_⟩ := h
  omega

theorem cover5 : Covers (fun C r n => Arm5 C r n ∧ (n = 354 ∨ (n = 353 ∧ intLen C r ≤ 9))) := by
  intro M C I em r rule t id a b c d f X hs h
  rcases h with ⟨h,hc|⟨hc,hl⟩⟩
  · exact pass354Five X hs hc h
  exact fine5 X hs h hc (fun e => by have := size5 e; omega)

theorem coverNt : Covers (fun C r n => ArmNt C r n ∧ (n = 354 ∨ (n = 353 ∧ intLen C r ≤ 9))) := by
  intro M C I em r rule t id a b c d f X hs h
  rcases h with ⟨h,hc|⟨hc,hl⟩⟩
  · exact pass354Nt X hs hc h
  exact fineNt X hs h hc (fun e => by have := sizeNt e; omega)

section
variable (X : ContextB C CertData.nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
local notation "cid" => v10DPCanon (rule.nodes[t]'X.ht)
local notation "iid" => s3_edgeIid.get eid
local notation "rr" => cycShift (numIntervals_pos C) r0 t

theorem sevenForced (hs : cid ∈ S) (hc : cid = 353) {L : ℕ} (l : SubStripCtx C r 0 L)
    (hex : Bool) (hsm : l.subConc 0 (L+1) < 600*ddeg) (hw : Window l hex iid pid_in t em_in)
    (hle : L ≤ 7) : sevenBad iid = true := by
  obtain ⟨hL,hb,h0,hh,_,hn⟩ := hw
  have hi := (Edge.restrict X.heid X.hspec (Or.inl hc)).1
  rw [hc] at hi
  apply Bool.eq_true_of_not_eq_false
  intro hf
  apply hn
  apply treeEntry X l hs hsm hex (by omega) hb h0 hh
  rw [show L-3 = 4 by omega,sevenMask hi,hf]
  rfl

theorem ten5 (hs : cid ∈ S) (hc : cid = 353) (h : Focus5 C rr iid pid_in t em_in)
    (hle : intLen C rr ≤ 10) : sevenBad iid = true := by
  obtain ⟨L,R,u,l,y,hd,hr,_,hm,hw⟩ := h
  have hT := (selected X hs).1.1
  have hdg := ddeg_pos
  have hnn := subStrip_subConc_nonneg y
  have hsm : l.subConc 0 (L+1) < 600*ddeg := by push_cast at hT; linarith [hm.1]
  exact sevenForced X hs hc l _ hsm hw (by omega)

theorem tenNt (hs : cid ∈ S) (hc : cid = 353) (ha : ArmNt C rr cid)
    (h : FocusNt C rr iid pid_in t em_in) (hle : intLen C rr ≤ 10) : sevenBad iid = true := by
  obtain ⟨L,R,u,v,l,hd,d,hm,hw⟩ := h
  have hl := hw.1
  have hsm := Corner.ntSmall ha.1 (selected X hs).1.1 hd d (by omega) l hm
  exact sevenForced X hs hc l _ hsm hw (by omega)

theorem passTen (hs : cid ∈ S) (hc : cid = 353) (ha : Arm5 C rr cid ∨ ArmNt C rr cid)
    (hle : intLen C rr ≤ 10) (hi : sevenBad iid = false) :
    StepGoal C CertData.nodeGeom r0 rule t pid_in pid_out em_in em_out := by
  rcases ha with ha|ha
  · apply fine5 X hs ha hc
    intro h
    exact Bool.false_ne_true (hi.symm.trans (ten5 X hs hc h hle))
  · apply fineNt X hs ha hc
    intro h
    exact Bool.false_ne_true (hi.symm.trans (tenNt X hs hc ha h hle))
end

def Need5 : Prop := ∀ {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (I em : Fin (numIntervals C) → ℕ) (r0 : Fin (numIntervals C)) (rule : RuleSpec)
    (t eid pin pout ei eo : ℕ) (f : Bool)
    (X : ContextB C CertData.nodeGeom I em r0 rule t eid pin pout ei eo f),
    let r := cycShift (numIntervals_pos C) r0 t
    let n := v10DPCanon (rule.nodes[t]'X.ht)
    let i := s3_edgeIid.get eid
    n ∈ S → Still5 C r n i → n = 353 → Focus5 C r i pin t ei →
      (intLen C r ≤ 10 → sevenBad i = true) →
      StepGoal C CertData.nodeGeom r0 rule t pin pout ei eo

def NeedNt : Prop := ∀ {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (I em : Fin (numIntervals C) → ℕ) (r0 : Fin (numIntervals C)) (rule : RuleSpec)
    (t eid pin pout ei eo : ℕ) (f : Bool)
    (X : ContextB C CertData.nodeGeom I em r0 rule t eid pin pout ei eo f),
    let r := cycShift (numIntervals_pos C) r0 t
    let n := v10DPCanon (rule.nodes[t]'X.ht)
    let i := s3_edgeIid.get eid
    n ∈ S → StillNt C r n i → n ≠ 354 → (n = 353 → FocusNt C r i pin t ei) →
      (n = 353 → intLen C r ≤ 10 → sevenBad i = true) →
      StepGoal C CertData.nodeGeom r0 rule t pin pout ei eo

theorem cornerIff : Needs Still5 ∧ Needs StillNt ↔ Need5 ∧ NeedNt := by
  constructor
  · rintro ⟨h5,hn⟩
    exact ⟨fun C I em r rule t id a b c d f X hs h _ _ _ => h5 C I em r rule t id a b c d f X hs h,
      fun C I em r rule t id a b c d f X hs h _ _ _ => hn C I em r rule t id a b c d f X hs h⟩
  · rintro ⟨h5,hn⟩
    constructor <;> intro M C I em r rule t id a b c d f X _ _ hs h
    · rcases (sharp5 h).1 with hc|hc
      · by_cases hu : Focus5 C (cycShift (numIntervals_pos C) r t) (s3_edgeIid.get id) a t c
        · exact h5 C I em r rule t id a b c d f X hs h hc hu (ten5 X hs hc hu)
        exact fine5 X hs h.1.1 hc hu
      exact pass354Five X hs hc h.1.1
    · by_cases hc : (v10DPCanon (rule.nodes[t]'X.ht)) = 354
      · exact pass354Nt X hs hc h.1.1
      by_cases hf : (v10DPCanon (rule.nodes[t]'X.ht)) = 353 →
          FocusNt C (cycShift (numIntervals_pos C) r t) (s3_edgeIid.get id) a t c
      · exact hn C I em r rule t id a b c d f X hs h hc hf
          (fun he => tenNt X hs he h.1.1 (hf he))
      push Not at hf
      exact fineNt X hs h.1.1 hf.1 hf.2

theorem reduced : R30.OnS ↔ Clean ∧ Need5 ∧ NeedNt := by
  rw [Corner.Repair.reduced,cleanIff,cornerIff]

theorem combined (h : Clean) (h5 : Need5) (hn : NeedNt) :
    R30.OnS ∧ G3bRoute.AllSteps ∧ G3bRoute.ExactGeom := by
  obtain ⟨a,b⟩ := cornerIff.mpr ⟨h5,hn⟩
  exact Corner.Repair.combined (cleanIff.mpr h) a b
