module

public import Erdos1066.Lower19_72_R35ATransfer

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
namespace A35
open Clean34 R33
open Erdos1066.Lower19_72.CertRuleNat
open Erdos1066.Lower19_72.OuterV6Classes
open Erdos1066.Lower19_72.GeomPentagon
noncomputable section
def hits (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (k : ℕ) :=
  free2 (st C r k) (nextCol C r k) (br C r k)

theorem previous {k} (hk : k < intLen C r-3) (h : 1 ≤ k) :
    (st C r k).prev = v10ColState C r (k+1) := by
  cases k with
  | zero => omega
  | succ k => rw [st,ite_eq_left hk,(priorFields k).2.1]

theorem pipe (u : Setup C r false) {k} (hk : k < intLen C r-3) (h : 1 ≤ k) :
    hits C r k = true ↔ IsPipe2Step C r k := by
  have hc : nextCol C r k = .st2 ↔ v10ColState C r (k+2) = .st2 := by
    rw [nextCol]
    split
    · rfl
    · cases v10ColState C r (k+2) <;> decide
  have ha : ∀ (b : FrozenBranch) (s : FrozenState), b ∈ frozenBranches s (k+2) .st2 →
      s.prev = .st2 → b.uR = false := by
    intro b s hb hp
    simp only [frozenBranches,hp,and_self,reduceCtorEq,↓reduceIte] at hb
    split_ifs at hb <;> simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hb <;>
      (repeat' first | subst b | cases_type Or) <;> rfl
  have H : v10ColState C r (k+1) = .st2 → v10ColState C r (k+2) = .st2 →
      br C r k = v10RawBranch C r k ∧ (v10RawState C r k).inOneX = 0 := by
    intro h1 h2
    have hp := (v10RawState_prev (C := C) (r := r) k).trans h1
    have hb := (v10RawBranch_spec u.hs (n := k) (by omega)).1
    rw [h2] at hb
    have hh := ha _ _ hb hp
    refine ⟨by simp [br,frozenFinishBranch,hh],?_⟩
    by_contra hn
    have hx := v10RawState_oneXValid (C := C) (r := r) k (Nat.pos_of_ne_zero fun he => hn (Fin.ext he))
    rw [hp] at hx; contradiction
  simp only [hits,free2,Bool.and_eq_true,beq_iff_eq,previous hk h,hc,IsPipe2Step]
  exact ⟨fun ⟨⟨h1,h2⟩,hb⟩ => ⟨h1,h2,by rwa [← (H h1 h2).1],(H h1 h2).2⟩,
    fun ⟨h1,h2,hb,_⟩ => ⟨⟨h1,h2⟩,by rwa [(H h1 h2).1]⟩⟩

theorem allTotal (u : Setup C r false) {k} (hk : k ≤ intLen C r-3) :
    (st C r k).total = (v10RawState C r k).total := by
  rcases lt_or_eq_of_le hk with h|rfl
  · exact priorTotal u h
  exact (endRaw u).1

theorem first (u : Setup C r false) {k n} (hk : 1 ≤ k) (h : n ≠ 357) (h' : n ≠ 354) :
    (aux C r n k).first = decide (v10ColState C r 1 = .st2) := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have hh : (st C r 0).prev = effectiveFirst (v10ColState C r 1) := by
        rw [initialState u.hs u.hd u.hh]; rfl
      rw [aux]
      simp [go,bne_iff_ne.mpr h,bne_iff_ne.mpr h',hh]
      cases v10ColState C r 1 <;> rfl
    | succ k =>
      have hi := ih (by omega)
      rw [aux]
      simp only [go,bne_iff_ne.mpr h,bne_iff_ne.mpr h',Bool.true_and,beq_iff_eq,ite_eq_right
        (show min 4 (k+1) ≠ 0 by omega),hi]

theorem leftFlag (u : Setup C r false) {n k} (hn : n = 353 ∨ n = 355)
    (h1 : v10ColState C r 1 = .st2) (hp : IsPipe2Step C r 1)
    (hl : 2 ≤ k) (hk : k ≤ intLen C r-3) : (aux C r n k).pl = true := by
  have he := (pipe u (k := 1) (by omega) le_rfl).mpr hp
  have h0 := first u (n := n) (k := 1) le_rfl (by omega) (by omega)
  simp [h1] at h0
  induction hl with
  | refl =>
    rw [show 2 = 1+1 from rfl,aux]
    unfold hits at he
    rcases hn with rfl|rfl <;> simp [go,h0,he]
  | step h ih =>
    rw [aux]
    have hi := ih (by omega)
    rcases hn with rfl|rfl <;> simp [go,hi]

theorem cannotPay (u : Setup C r false) (ht : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    {i j k} (h6 : IsTwoBangStep C r i) (hij : i+3 ≤ j) (hjk : j+3 ≤ k)
    (hk : k < intLen C r-3) (hp : IsPipe2Step C r j) (hq : IsPipe2Step C r k) : False := by
  have hb := isTwoBangStep_intCredit u.hs (intTEff_le_five_pi_div_six ht) h6
  have hf := IntCreditV9.twoFree (hp.freePairAt u.hs (by omega))
    (hq.freePairAt u.hs (by omega)) hjk (by omega)
  have hs := hb.append hf hij
  have hu := concCredit_le_cleanConc hs.choose_spec.2
  rw [cleanStrip_cleanConc_eq (cleanStrip_family u.hs (by omega))] at hu
  push_cast at ht
  linarith [ddeg_pos,arccos_five_sixths_gt_335_ddeg]
