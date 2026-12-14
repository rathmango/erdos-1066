module

public import Erdos1066.Lower19_72_R31Five

@[expose] public section

open G3bRoute Erdos1066.Lower19_72
-- DirectClean lines 11–15
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
-- DirectClean lines 28–104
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
-- DirectClean lines 158–235
open G3b R30 Erdos1066.Lower19_72.OuterClassify
open Erdos1066.Lower19_72.CertRuleS3
open Erdos1066.Lower19_72.CertRuleFast
open Erdos1066.Lower19_72.OuterMntiM1Geom
open Erdos1066.Lower19_72.OuterCornerGeo
open Erdos1066.Lower19_72.OuterMergedTExec
open Erdos1066.Lower19_72.DPPeriodicity
set_option maxHeartbeats 3600000
set_option linter.unusedVariables false
namespace Steps
noncomputable section
variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
  {I em : Fin (numIntervals C) → ℕ}
  {r0 r : Fin (numIntervals C)} {rule : RuleSpec}
  {t eid pid_in pid_out em_in em_out : ℕ} {is_first : Bool}
variable (X : ContextB C CertData.nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
local notation "cid" => v10DPCanon (rule.nodes[t]'X.ht)

def ArmA (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (n : ℕ) : Prop :=
  (CleanStrip C r ∧ 3 ≤ intLen C r ∧ (∀ m < intLen C r - 2, v10ColState C r (m + 1) ≠ .st3) ∧
    ∃ lf rf : Bool,
      ((n = 359 ∨ n = 361) ↔ lf = true) ∧
      ((n = 357 ∨ n = 361) ↔ rf = true) ∧
      ((n = 352 ∨ n = 353 ∨ n = 354 ∨ n = 355) → lf = false ∧ rf = false) ∧
      (lf = true → LFreeAt C r) ∧
      (rf = true → RFreeAt C r (intLen C r - 3)) ∧
      ((n = 353 ∨ n = 355) → L1TauAt C r) ∧
      ((n = 354 ∨ n = 355) → 5 ≤ intLen C r ∧ R1TauAt C r (intLen C r - 5)) ∧
      (((v10RawState C r (intLen C r - 3)).total = 3 ∧
        lf = (v10RawState C r (intLen C r - 3)).leftFree (intLen C r - 2) ∧
        rf = (v10RawState C r (intLen C r - 3)).rightFree (intLen C r - 2) ∧
        ((n = 352 ∨ n = 353 ∨ n = 354 ∨ n = 355) →
          ((n = 353 ∨ n = 355) ↔
            ∃ k₁ k₂ k₃, V10S3Pipe2Triple C r k₁ k₂ k₃ ∧ k₁ = 1 ∧ v10ColState C r 1 = .st2) ∧
          ((n = 354 ∨ n = 355) ↔
            ∃ k₁ k₂ k₃, V10S3Pipe2Triple C r k₁ k₂ k₃ ∧ 5 ≤ intLen C r ∧
              k₃ = intLen C r - 5 ∧ v10ColState C r (intLen C r - 2) = .st2))) ∨
       (∃ k_b, IsTwoBangStep C r k_b ∧ n ≠ 353 ∧ n ≠ 354 ∧ n ≠ 355 ∧
         ((2 ≤ k_b ∧ 1 ≤ (v10RawState C r (k_b - 2)).total ∧
           lf = !(v10RawState C r (k_b - 2)).leftBusy ∧
           rf = (decide (k_b + 3 ≤ intLen C r - 3) && decide (v10ColState C r (intLen C r - 2) = .st2))) ∨
          ∃ (sz : ℕ) (ctx : SubStripCtx C r (k_b + 3) sz),
            1 ≤ sz ∧ (∀ j : Fin (sz + 1), ctx.τ j = intConc C r (k_b + 3 + j.val)) ∧
            (∀ i : Fin sz, ctx.U i = v10Upper C r (k_b + 3 + i.val + 1)) ∧
            (ctx.subRawState (sz - 1)).total = 1 ∧
            lf = (decide (2 ≤ k_b) && decide (v10ColState C r 1 = .st2)) ∧
            rf = (decide (k_b + 3 + sz + 2 = intLen C r) && (ctx.subRawState (sz - 1)).rightFree sz)))))

def ArmB (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (n : ℕ) : Prop :=
  (CleanStrip C r ∧ 3 ≤ intLen C r ∧
    ∃ (m_anc : ℕ) (lf rf : Bool), m_anc < intLen C r - 2 ∧ Col3At C r m_anc ∧
      ((n = 359 ∨ n = 361) ↔ lf = true) ∧
      ((n = 357 ∨ n = 361) ↔ rf = true) ∧
      ((n = 352 ∨ n = 353 ∨ n = 354 ∨ n = 355) →
        lf = false ∧ rf = false ∧
        ((n = 353 ∨ n = 355) ↔ 4 ≤ m_anc ∧ L1TauAt C r) ∧
        ((n = 354 ∨ n = 355) ↔ m_anc + 2 ≤ intLen C r - 5 ∧ R1TauAt C r (intLen C r - 5))) ∧
      (lf = true → 2 ≤ m_anc ∧ LFreeAt C r) ∧
      (rf = true → m_anc + 2 ≤ intLen C r - 3 ∧ RFreeAt C r (intLen C r - 3)) ∧
      ((n = 353 ∨ n = 355) → 4 ≤ m_anc ∧ L1TauAt C r) ∧
      ((n = 354 ∨ n = 355) → m_anc + 2 ≤ intLen C r - 5 ∧ R1TauAt C r (intLen C r - 5)))

def Arm5 (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (n : ℕ) : Prop :=
  (IntervalNodeFamily C r .m5i ∧
    ∃ (L4 R4 : ℕ) (u5 : Plane) (ctxL : SubStripCtx C r 0 L4) (ctxR : SubStripCtx C r L4 R4) (lf rf : Bool),
      1 ≤ L4 ∧ 1 ≤ R4 ∧ intLen C r = L4 + R4 + 2 ∧
      OuterV10CornerCompose.M5CornerData C r L4 u5 ∧ M5iSubCtx C r L4 R4 u5 ctxL ctxR ∧
      (ctxL.subRawState (L4 - 1)).total + (ctxR.subRawState (R4 - 1)).total = 1 ∧
      lf = (decide (2 ≤ L4) && (ctxL.subRawState (L4 - 1)).leftFree L4) ∧
      rf = (decide (3 ≤ R4) && (ctxR.subRawState (R4 - 1)).rightFree R4) ∧
      n ≠ 355 ∧
      ((n = 359 ∨ n = 361) ↔ lf = true) ∧
      ((n = 357 ∨ n = 361) ↔ rf = true) ∧
      ((n = 352 ∨ n = 353 ∨ n = 354) →
        lf = false ∧ rf = false ∧
        (n = 353 ↔ 4 ≤ L4 ∧ L1TauAt C r) ∧
        (n = 354 ↔ ¬ (4 ≤ L4 ∧ L1TauAt C r) ∧ 3 ≤ R4 ∧
          ctxR.SubIsPipe2Step (R4 - 3) ∧ RFreeAt C r (intLen C r - 3))) ∧
      (lf = true → 2 ≤ L4 ∧ LFreeAt C r) ∧
      (rf = true → 2 ≤ R4 ∧ RFreeAt C r (intLen C r - 3)))

def ArmNt (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (n : ℕ) : Prop :=
  (IntervalNodeFamily C r .mnti ∧
    ∃ (L4 R4 : ℕ) (wA wB : Plane) (totL totR : ℕ) (lf rf : Bool),
      intLen C r = L4 + R4 + 3 ∧ MntiCornerData C r L4 wA wB ∧
      totL + totR = 1 ∧
      (L4 = 0 → totL = 0 ∧ lf = false) ∧
      (1 ≤ L4 → ∃ ctxL : SubStripCtx C r 0 L4, MntiLeftCtx C r L4 wA ctxL ∧
        (ctxL.subRawState (L4 - 1)).total = totL ∧
        lf = (decide (2 ≤ L4) && (ctxL.subRawState (L4 - 1)).leftFree L4)) ∧
      (R4 = 0 → totR = 0 ∧ rf = false) ∧
      (1 ≤ R4 → ∃ ctxR : SubStripCtx C r (L4 + 1) R4, MntiRightCtx C r L4 R4 wB ctxR ∧
        (ctxR.subRawState (R4 - 1)).total = totR ∧
        rf = (decide (2 ≤ R4) && (ctxR.subRawState (R4 - 1)).rightFree R4)) ∧
      n ≠ 355 ∧
      ((n = 359 ∨ n = 361) ↔ lf = true) ∧
      ((n = 357 ∨ n = 361) ↔ rf = true) ∧
      ((n = 352 ∨ n = 353 ∨ n = 354) →
        lf = false ∧ rf = false ∧
        (n = 353 ↔ 4 ≤ L4 ∧ L1TauAt C r) ∧
        (n = 354 ↔ ¬ (4 ≤ L4 ∧ L1TauAt C r) ∧
          ∃ ctxR : SubStripCtx C r (L4 + 1) R4, MntiRightCtx C r L4 R4 wB ctxR ∧
            3 ≤ R4 ∧ ctxR.SubIsPipe2Step (R4 - 3) ∧ RFreeAt C r (intLen C r - 3))) ∧
      (lf = true → 2 ≤ L4 ∧ LFreeAt C r) ∧
      (rf = true → 2 ≤ R4 ∧ RFreeAt C r (intLen C r - 3)))

def Three (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (n : ℕ) : Prop :=
  ArmA C r n ∧ (v10RawState C r (intLen C r - 3)).total = 3 ∧ n = cid1A C r

def Bang (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (n : ℕ) : Prop :=
  ArmA C r n ∧ (v10RawState C r (intLen C r - 3)).total ≠ 3 ∧
  ∃ k, IsTwoBangStep C r k ∧ n ≠ 353 ∧ n ≠ 354 ∧ n ≠ 355

def Anchored (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (n : ℕ) : Prop :=
  ArmB C r n ∧ S3Canon1B C r n

theorem has3 {n} (h : ArmB C r n) :
    ∃ m, m < intLen C r - 2 ∧ v10ColState C r (m+1) = .st3 := by
  obtain ⟨hS,_,m,_,_,hm,hc,_⟩ := h
  refine ⟨m,hm,(v10ColState_st3_iff hS (by omega) (by omega)).mpr ?_⟩
  have hle := v10Upper_card_le_three hS (by omega : 1 ≤ m+1) (by omega)
  rw [v10Upper_succ] at hle ⊢
  have := hc.2.2; omega

local notation "rr" => cycShift (numIntervals_pos C) r0 t

theorem selected (hs : cid ∈ S) : CornerSem C rr cid ∧ S3Canon C rr cid := by
  have h := X.selected rr
  rw [X.hI t X.ht] at h
  exact h (X.hnosink _ (List.getElem_mem X.ht)) hs

theorem splitArms (hs : cid ∈ S) :
    Three C rr cid ∨ Bang C rr cid ∨ Anchored C rr cid ∨ Arm5 C rr cid ∨ ArmNt C rr cid := by
  obtain ⟨⟨_,_,_,h⟩,hcanon⟩ := selected X hs
  change ArmA C rr cid ∨ ArmB C rr cid ∨ Arm5 C rr cid ∨ ArmNt C rr cid at h
  rcases h with a|b|c
  · by_cases ht : (v10RawState C rr (intLen C rr - 3)).total = 3
    · exact Or.inl ⟨a, ht, (hcanon a.1).1 a.2.2.1 ht⟩
    right; left
    refine ⟨a,ht,?_⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,h⟩ := a
    obtain ⟨k,hk,h1,h2,h3,_⟩ := h.resolve_left (fun e => ht e.1)
    exact ⟨k,hk,h1,h2,h3⟩
  · exact Or.inr (Or.inr (Or.inl ⟨b,(hcanon b.1).2 (has3 b)⟩))
  · exact Or.inr (Or.inr (Or.inr c))

abbrev Family := ∀ {M : MinimalCounterexample19_72} (C : OuterBoundary M.X),
    Fin (numIntervals C) → ℕ → Prop

def Covers (P : Family) : Prop := ∀ {M : MinimalCounterexample19_72} (C : OuterBoundary M.X)
    (I em : Fin (numIntervals C) → ℕ) (r0 : Fin (numIntervals C)) (rule : RuleSpec)
    (t eid pin pout ei eo : ℕ) (f : Bool)
    (X : ContextB C CertData.nodeGeom I em r0 rule t eid pin pout ei eo f),
    v10DPCanon (rule.nodes[t]'X.ht) ∈ S →
    P C (cycShift (numIntervals_pos C) r0 t) (v10DPCanon (rule.nodes[t]'X.ht)) →
    StepGoal C CertData.nodeGeom r0 rule t pin pout ei eo

theorem families : OnS ↔ Covers Three ∧ Covers Bang ∧ Covers Anchored ∧ Covers Arm5 ∧ Covers ArmNt := by
  constructor
  · intro h
    have h' (P : Family) : Covers P := fun C I e r rule t id a b c d f x hs _ =>
      h C I e r rule t id a b c d f x hs
    exact ⟨h' _,h' _,h' _,h' _,h' _⟩
  · rintro ⟨a,b,c,d,e⟩ M C I em r0 rule t eid pin pout ei eo f X hs
    rcases splitArms X hs with h|h|h|h|h
    · exact a C I em r0 rule t eid pin pout ei eo f X hs h
    · exact b C I em r0 rule t eid pin pout ei eo f X hs h
    · exact c C I em r0 rule t eid pin pout ei eo f X hs h
    · exact d C I em r0 rule t eid pin pout ei eo f X hs h
    · exact e C I em r0 rule t eid pin pout ei eo f X hs h

theorem cleanA (hs : cid ∈ S) (h : ArmA C rr cid)
    (hb : cleanBound C rr pid_in pid_out t em_in em_out) :
    StepGoal C CertData.nodeGeom r0 rule t pid_in pid_out em_in em_out := by
  obtain ⟨hS,hD,hn,lf,rf,hli,_,_,hl,_,ht,_,hd⟩ := h
  have hd4 : 4 ≤ intLen C rr := by
    rcases hd with ⟨he,_⟩|⟨k,hk,_⟩
    · by_contra hn; exact smallRaw (by omega) he
    · have := hk.1; omega
  refine cleanStep X rfl hs hS hd4 (selected X hs).1.1 ?_ hb
  intro h1
  have hL : LFreeAt C rr := (in1 X hs h1).elim (fun h => hl (hli.mp h)) (fun h => (ht h).1)
  refine ⟨hL,c01_col_st2_of_card ?_ (hn 0 (by omega))⟩
  rw [v10Upper_succ]; exact hL.2.2

theorem cleanB (hs : cid ∈ S) (h : Anchored C rr cid)
    (hb : cleanBound C rr pid_in pid_out t em_in em_out) :
    StepGoal C CertData.nodeGeom r0 rule t pid_in pid_out em_in em_out := by
  have hx := has3 h.1
  obtain ⟨⟨hS,hD,m,lf,rf,_,_,hli,_,_,hl,_,ht,_⟩,hc⟩ := h
  refine cleanStep X rfl hs hS (bSize X hc hD hx) (selected X hs).1.1 ?_ hb
  intro h1
  have hL : LFreeAt C rr :=
    (in1 X hs h1).elim (fun h => (hl (hli.mp h)).2) (fun h => (ht h).2.1)
  refine ⟨hL,c01_col_st2_of_card ?_ (bNoFirst X hs hD hc h1)⟩
  rw [v10Upper_succ]; exact hL.2.2
